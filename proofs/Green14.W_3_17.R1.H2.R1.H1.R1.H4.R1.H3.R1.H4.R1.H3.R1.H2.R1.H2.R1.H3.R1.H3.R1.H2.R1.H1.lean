import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 3 of the center.
The branching certificate has 165315 leaves before up to 8 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 188 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
The red-triple pass uses the padding to defer masking until all differences have been checked.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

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
def choices : Nat := 0x5c421d09028013d138b4561a028a018201106824370c0787a242601866081709c1c1c1212852051181c1414187f8a02afd7c87615007bc05fc0c0e0cdea200d0bc4227160583f0818bda0c2d123c5f0fb763a8682b7e08ddc3f46bbc5222520d46c3270bcde0507a0dc782a719048a387d225dae5170ec9c9d220c1bef21c8f9d6e97390092466e3798cd52aba0aea21e8e898475539886db4f929c0d769b6890535f1fc967b4cb354c5c6a2dc9e632eb89c8a34827122b0213395add5a210b0d643321b2b22b2e1a0bc3213562a06c330ea9355a697ed228aa586c734b4582832a1f99e672f9795e5939b00dccb34214c07740b157aca5b1c8b6972d1f188b959ab8c4c932984cc71359f4e8b55d949846f5d1d8e06d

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
theorem closed0 : ClosedState (140 - 4) 279 (0x50008100000000000000000000000000000000, 0x800800840400000000000000000000000000000000) :=
  (br 158
(br 141
(br 169
(br 182
(k 6 12 0x1e9600fb21e1721f6bd0d4301ea296120684a3accc47af981a69eb5f154b02f5f216e40d05fabe9647150cc1ea35f66b83e7cc24024351cc9557b590331b0901)
(br 189
(k 7 10 0x14564660df60deb5f03e6663a2a1164a6b1ae1564d4432386a3a218870a2f5bdd1628af7857c072fec518fbe1335905164135461cb3160d81da2871ad32b30a01c6c15454050d895aebd6401e9c7f49a178dc399bd80a0c57c36095dc256b7b3301)
(k 8 11 0x1d6b517de4d166a0bc28f58aa581b1f314434240f992807a8c583e6d2d66ab20940b87eb59a8086b3643c245482f0fd2fd6b0bdd951659ce5fa1eb20352cbd0e851eb590f17052f4bd4b1721a078f98486b550bfae144346c245117c552c17cbfc6b0da5739aac8288dbd8d90f0900fd2fd6b1ce5fa1eb20b0a01e1a1b092e451094b02ab5d7bd83612025be45feb4b59008e7634681c1cd794804ec8f989a1700f5e5159150f0533)))
(br 171
(k 8 11 0x295af85da882b38631d00b340be79240f2480fcf03b8b385f0102e1e9fcd2b05af0f602cd5f719c0db3b180f672f900aca0297c86a3333b18e8a2489223ea7a12cce6a5f2248497b331ba5d82bdb3b1808350f02887eb059cd67c672a8e7671222ebe022480f671bb282b910dcbc1b95a447e4f5452f34947b1ce0f03cbe59c14190a2be67351d0258ba52841fbce39d2cdb1020a66f61ce56967bcfd7fd17c6db192af430f3dfb87395a5825337b7fd9f506a967b1f5013b)
(br 173
(k 8 12 0x17d6bc241e04988496708149154702a921f15dd795229535a61774a07ef1b670074280e16a24a0ee94a9711c4673b07af330f17cf63531050669237124ec02af972156fed6fc35e5c857dfba8ae57d24029280a97e9f8a481f892a8c9b386ca8849b8477b0ab0a00ee2aa2a4bdcab9ff7f6bd050bccd66a761e2e476375f3396eeb3bc3cccc12a7c85c64510348517dd4524ccaf672bcdc240b0e3ba2f510ed1c078cc873710faf05007b8ba4af8055167356959)
(k 7 13 0x1cebd0dc770606b3b35e7324d6009a41baa45d2d24c90b20a9264b59d8920b01fa6b3e2a784055f30d4353fa9080bb3d605d7cce02b2289521b83ac5d473524ad7c3af340a2ece977a0766b1611c240b82eabd61cedf2eb5f33c59aac87390f58173539cec3b71a90674f53ba5050f252f9))))
(br 145
(br 156
(br 147
(br 175
(k 7 13 0x27d1e114457fe748f48c8244ed54641d48a382607db7a10fecec74659448aab580e4700f7a134b0dc8293859470b84c61053f065377101a0ec4f42691b05070769647051be9b8bb5c89680f46cb52c0de27aaa3ef60e80ef68da883a8e739160e0dafe4554641700c87b85f6f424fd202765b7a109dce763d610525)
(br 173
(k 7 12 0x36760d839280e12c5e47a10bc54c80a00f32fa1370941d3ce4026c37200e3efd2ce0a36684e6125b34273e94f0aa6c89c551f739f498494658c033513b4f39d051c11d550417eca95ce9e4a2fc50f49c92874a7dc9c612ba47dc25a167070979c143c4b1780d170c8729e03d555051c1b01ea19d3d6fd55040bc9f21fd0bc9eba77e5f8daa8c839f58e63faaa9e4b2591)
(k 7 10 0x2e4ac1f414adfc52878191d2dc14ad940f85b8dc896a58078f8d8b41f55410e71b2b07aa3223203657ce06cac1c14940a2aa3a28a38583b6501ba53b1d2761f65411ec3e193d25b1)))
(br 127
(k 7 13 0x961f1ce0a691719434aa87f667513d250d60cb286b3a59686dc3e489225a7aa604cf3a4c3d9ca63f11f00e6f8a19c147319ce7de1f4b0647f61f6d8dc9153550140b0dc7d2cb4f4949c1922e7a632441ec98910f52b670acdc9c9407c849c2f3d01be9190260f72f1f6553df)
(br 117
(k 7 12 0x3d2b1489ec60834e1547d7e4bc4171f30f2504fd39290a42b22839e80553325173d05e0e728ae608e8a2e01c6d043db43903a7c0aa0e371f3d25b1094128da08292517094dc068d91c12ac593be320e77f0de937c140fdfc5be57e33251702edf0fb361b2555065470d2d1f3d53)
(br 107
(k 7 12 0x569a30132f39122aa07c959d68ad6056fa0e0ada07d17b58e96b4791a307bbe12c9e3220e868bdac4aa66e0f4940bc5342649e92ef8d613828169041dcf42291e92a9882094aca76e0f901f2a62b3d04a5a7386d0515b4348a4b4822f1ce5a8e016cee75500fa7fc7eaaa781b5fc881b4f5e72d2519c0c16f25711541f7404bde371695e74105a30f)
(k 7 12 0x510b06d85aa87a97da2f2518aaa4b038bc2597b293d88489e93825c88961a5a033227a03d093b28954c518a2bb03f46665a73aa9461f644b4aa3fa1579d1c1383a44253689f9c7504535c807276728c2884bde853b0fa7494497be8c1c04bdf1637cad1f3a082922390114b645954c741177c64bc2f06b7d5306620bfabed1c8a38190b52bed410725371b)))))
(br 131
(br 157
(br 174
(k 7 12 0x488d85c0dc8857ce9603b85575b81da789346f0aaa96214ca3d348bed67673a454c07241e9da945615d88aa1e9e087a7394889e7ce36821527e362c87fb630a00803aea95f1ce36825a8593b7f03f9cd38dd2bc9821b5305)
(k 7 11 0x14e45ce1754d022e8285832d88e8cbb127829d8011307428e0ac86b1328d545d3c09f242f4b2d4c7404a33045e6218ea98a91f1e759053f235621bd1891012445da20d8aa2e1fc86d2c740aa617d2c3a14a7fa760bce5a02a5fcec6f9c2fb2594549d8a2ca36a63a8137439ea57ce74301152e2391a53e00f49513fd3be71b0541))
(br 177
(k 8 14 0x25d8808330d1021b8206e0e9ea2150c2899c78e8d886091eb856b123d607d241e0403c1e8c955407d18d8b86ff6b1231e4a0bbfa59682d1b2e4bc2f6b0595f7850670727c1085552f17811305f8106f464aaa07d0a6e5e2168cd60013f075517c083b10a6ea25e0714f567075525c107f601672440f938fcbcdc5907a4a17bfd89d974753c00756a41344c01b10f49614086025a0f851b0fcbe10ec61474ec0b9680773a18ea980357c04757401e0f734617dc760bf15fc6ce283dcc28316144ee4a3593f043593b1d7905)
(br 147
(br 173
(k 7 12 0x5c2a8c84cbc07c4388e37e0e7f915519062c893b9d550494628c85c60c680d0b7381ae75f9a112cfe4192cf199ee2fe06f8d0e0b03d79c07a08b5c6942cb8a1c1ea166ec09dc85fbf14026ff372411b1c45cb41fe7bcef13b90f0705)
(br 175
(k 7 10 0x25047db8e96a584c2acd9221d81bd52f5f76b076ca3a572764e144ec5f9db583e13944ed957dc740a236763a5cc383d9107f2763aaa4a320e8fec1cf727feb2158c8f6142e4ed64b917074179f5219734e361ee1c59404ee4072765a10172d070f90b4169788432b1b3ff143721e29774272fbf3bb705)
(k 7 12 0x260ec179c0ac6c262682978560502b1d19027cd0aadb82b285f959d86f8ad6037b765a103f90d0f503fcdf16041c0753f41c0ce7d087c190f908b20f50b2323e064130507b7c50323f60f679d9cafb8b74b208b253b74b92f8702ed207bbf8c5913483aa8c8690725f4263b70d360b4ac80f5383856072fb7c5064f40fdbfc8c742873b0525)))
(k 8 12 0x12cbc9417d09440ae3d220bbd2ca1a027aa60650c5e205041c0434232caa61f8f42fb839c996c40792e3c134fabe2aa0e2597929385180f0e55192e41f135aa8997807390073927b11527a244aca201e849c193d65531d08b1903a4e820e4a0ccaa0f9466628e161c7105ef0a0eaa3fa822e4aa265e0853b5303ff853b39c7ec50474219d89c85531475204e8e16e439d8b630a079857ef6fa341050f1b09a56129359c03a1f2f39c518a07b7883929b84e0f4bc0f92a4f474071e929ba984a33a684a0737a317))))
(br 126
(k 8 13 0x28cbd3c51a7b59721386d735159050039c93d884e1e80e10c893b2a981a096161a10c8b282103f683210a586851192f396d026eb80d8812e3406c47c6d7306a01b12917aa2097ae00839c842ff62028d6049e0c7421d06a5620199aacb9a8832d94d4747c1ad28973565035a51d05415301605cf8a14d059826b1a0a8154811b026b51590f9a80a7e4173a32f906b0607ca419015067ec40cac8350d5946474196b02a98b212e9e0e5e02ee410e8534d4e604f4209b782f4fe9b90705a379)
(br 116
(br 160
(k 8 11 0x6e392f1a81c1e482360e351786a0dc3ea360bcdc1bb7d87d46d7dc1dfdecc154dc0dafbd3838d40aa426faa39036bee0e5e2a45f716838d80d87faaa9c552f37b32f5122459b908373906edb1606d06f205a37da6e1fe0e03d48160bd7dcdd1648dfaa40dce42f0ff5f7076f700e36179bd9a79819cf41db4056360b63c5e720ea979275199e48b9aa409de55409dfe5da365a02e9e2711b5f707837f)
(br 118
(k 7 13 0x1d8d938a36684e831b5f74d2e54e1610c2fba6aabc8a66d10d7dc6710a1e825a3601bee5568de53428de6e704146f25a5f76f702d36c2aaa788bee5603d465ae237da0e20d345f7a902b1b5f73905d82163354c3b57dc6d9c2e5341ffbe8c6d7dde41cbc23dc3d4bc5ca3dcbce41785aa42e42de4af0417b87e3e2158fabe84f1075503b0f2b2d1be7)
(br 90
(k 8 10 0x2e437244ac5c3705c36a79a588a44d1b86dcc1b8b85dbf97a8d83aa92248b9aa4c109b3ee363799b83c3819fd20f46f203ea6f62789a9e228c1c7f5e4190f922e63c838daa8f62a40ef23fa1b5355382548e7221567dc5537071b870a225e1c640dd983dc68cb8924ede23ea79aca158971f0dc5cb1369580ba78b07a41e68e5d5e5f7ed074f036bee1b8bef76972107f32e1e47f4371b5f7078739)
(k 7 11 0x2e0e1545e4420a6891245345dcc5914c5cacd4551546c2aa68aa6e43ae42c26b683d0acdc6d4e47b40d86f6a29aa838375391a702d1b5aa0d620d81ee2e7b6ded19a835f706db69c0b5cc2d2b4b056a72d1be739d1))))
(br 176
(br 96
(k 8 13 0x33eee0a785f7731e49c7953082e605632f24e1bb686e0772fa60fe88dc6405e332ef2f6a6ca3a27a441bdd1821f14f2f0a6e21c4dcf23238b7c53ea821a278e3220dee81f14f2f0e71d4139c3c8dd4dc5ec35941f14883e25e0e9040ba98be5060ed4de5ec35fd1c790b80bc5f7cdc0748abf60ec77a54d46f23212f221a0f0a30d17373ca083717923a3be07ba28a416d0f482178ba9bdb586b03cedbe537b00e4cf39dc184704f7f3b8de72f905)
(k 7 11 0x1c7747f53d1e0b87b171fd2f06bbb2055c25177b1dad1250be60439c3db4252f91d411b1cc36a8cf42fa36454417e36445e2ed639fb4952c2468d3c39d146c6e0697ca0a38790dd3cf65e1792e3893ccbebee1b02252ec3a2988a22bc938c85ebc84a1e53042f24e3a82366680090a98af5313b28e8952c2106d3c40dd387f8d4f1e700fb537905f3ce8246bd868c14f2f471f))
(br 174
(k 8 13 0x3d97c383dafce9813bc8c9cef67f20589ebfd3e083d0f57699a7ba7d3711bfc53379a448318cf5fc31bf8f20f7d01753298b0f5d303d6729dedff043053cf706458a616f37e22fac32414d4f1017672f522c7d0f22e14bec7d082ce5ea45e9f683a758bdd3c177b2f09e9cdd541557c415c286e8bda154bdc33f6e9c7f8b81fb939b8aaf2322ef4c2f8aa97b80e6a69eb365a0bb9d55fdc0e6669ead12d2ad3bd85f90f0c54f50f5d8cc0234c3d1e3bda29f4ca72f755411b)
(k 7 11 0x139076241a9822afba8c9753793059a9e7b0f23207f387919039aacbbcbda98eb280d8c93c104350c363a2f270749e2093d8a8ce4550a28236b105a7a289247b3d5f70362e4f278381)))))))
(br 157
(br 131
(br 129
(br 109
(k 7 11 0x10ad634928251c605a419acb58332517e05260c5d0946e1f8aeb591e2ac09960a2ed22664a93461fc5d658317424a31829e2e8ec18283b8525b11069252b599e33d947a3fe3f20250c2611efa37091bbb005cf0f11ac253703f2d33e17ae0e71f91ebf9d2b7651d1283285c19520697881b7ee20a760d90a07a824f63c3daa8b84355139153)
(br 103
(k 7 10 0x9ea0fb1f30d80ac7d5623e273afaa9753c1cc6d4c01aa236a63e20a29ea0d1b5f1457424a901b825f5a50a9d50ec7f7479c3309f5fa7b529d0c0d27c4b4f4a9f24190641a4999740bc7c494a9e73b0bc46b3cbc54aca154bc5cc4fb9b3cd33b1f9535105)
(k 7 10 0x3291a8619d49ce39ec4ec235ff9dcc8554894516553411d09412bce28a26218ab84f55103715042379ea474140a61a86215a56223cdc51530d1b2d013534301ee5a360a00541e77300a1f21f35327d0602c7e4cf1442d954ec474240bdcc02e144c8155cf0948683305742492aa99a78739a53d412c1a8c7cd5448b07ac91430d2d17)))
(br 124
(br 97
(k 7 10 0x17258e70d1b01aaa13ce152fac0354c4b250b0121a01918f014035947d76029daf802056e8022c594243614245954a51531d25165770179d050c194340a1206553d714c3ec340a020eedc770953e5e4b101a0205b7534b3f9)
(k 8 12 0x4cdcbb2cbc83c89ac8a38506848f9b280d370963ea0b868820a7fa05cdc823e6421ce1a12c602eab0204b63e7b12501f3854b0d8de830d091f0099bbb86f460f4ddbd9412cdddc259bd18253b9bb78d9370a71b1fd2540825299d829fe90860bbdb90c3fd1b06f46250ef9d7d8c10dbc54c02a1c291e39c150d7e0c0441848b2438f04a2eaa0052220da79c9439d65a43773d88a769010418da74786848d9065392842a9c9eabe026e8bfceb2760775f219d809ce251b4103c8d2f703fe163f221964e71b3b530551))
(br 119
(br 97
(k 7 10 0x168606c3952362440f17d771284a390683c6947f40363eecaee0247e40dc790d954c02d4c344313cc6c5f587dda51ba7b09424251b0f055650f12887913b77d9e914c0683c4bc5cc58bbec8a6e9688069da9876ef62ca14c1ee1f2298a7d23e603c5dc03594ed4ec47e4b10344391776351012054305e202aa14a055f4689e602ec92d482b5f2a89e67f8d431be7)
(k 8 13 0xd891069d80fab89d8d956740a0203d230e158ab22021edb2e900bb7a713871a4ee2461c87a50ab2226a602ca3e6029468fd279b741a1534a1af61f8710e4a13fc94434615dbec6084dd93ec423cf722fa176373ea1325770104a690364b6212bb809fe8608987c5286bdc3821490aa576203604139177011f36310c733bcec0dc515c3c6c9e15c94244952425b13b0ec4201b1ff254963122aadf7162764fa458c7fc6313d2277d2caee4080a420d92212051976f02caa6022044b221288f25390942e9c21aa814251ca446f74810d8751))
(br 109
(br 189
(k 7 10 0x7cbe5d04ae2692f974488fe9764887a84a53719d02909fe8922c5fc623f20b1854f5f0d8ff85d9d35c620a253fd831744f25176742a9fc816620aa20d64a549524ae2128aad3530bdd037717732456a905a9868b764a9c88856b0ffbb620557fdd1f953e71d)
(k 8 13 0x6eb9c0d74d83493329c881e21224a93464183c5cf62328cabe27d1b87f0788aa3643ce07f7fd1eb2b58aa205245c86454e340167c4ac629448ae8ddbd94c6275746e43460dc34878ac57484432488635afaaebfc1848b5898911f9b2a88649ea7f8d6ca3a2a8265ea0fcb3d233a098481409848154452a459f3a053fd0123e651756eb10bb0e55c93d27c7e4748448bf809912183530b))
(k 7 9 0x4f0f982ec9213186f4f1f05c170505e270ef623c4f1f50f9c583b4fb1028e8538d8be1c590903e2172f04f51ba7591302fb2aa4be1c87428cd553c0f06c41acafa480b1f9234bd4c4f0d86517c2e9c1b2fee83e25f2f593b0551)))))
(br 151
(br 173
(br 169
(k 5 9 0x6ebd08f09510af08370dc1ba1575fef2c84530bcdef45c370729a37bd4f)
(k 8 15 0x22b79442428c38f2b6f641a78bae7085c20bb8574a605452429322108ba2e41a7906054ffca4cc2c04418f944334f02eba530116a41a7b998a93f8e589a539e8a0287945063e1cb2d84815fc10a8b2843020a26602051e10d2105d3514542c1745c545d01024291745693500bc435e42e7c8307d6c390a94c681b0a82514a7ce2063c0242e3c34dcb4e703f022641806c7c0a89a8439e5bd063e1230f3a07a63e1cf77136f4871cccaf306a29e0422a520212943157102e42a61350d3a815d0197))
(br 125
(k 8 11 0x14703cd47e0d6f6a44508b1a15515a4d43c9acb82ab4a29680222c7fcd4799f01d79356b07a800d99c4f2d61680484e43cc687894f3848f5a2d64bd0b8ab9202008bd211702402d70a03fd919345ac86b5912f240bbd013303902f26169a5200d5f4b590960bd0944d4763428a19b2289a92c743ad7c02961359915d0862e258e80bf0908e14986842677ab2179af4bd17a1bc2660421a8e4bc9021cb2fb1701376d)
(br 107
(k 8 15 0x1a5dd4477048c0809fe80a11a7e29e21a95b2e05454c8401502a60209f01697710b78bd532f44f96b4a5ddc07ec92091963f7a3023c979a981e9777215107721510d7215302ef40474708aca71a084e4ddb4f41a40f1e635479c076345fc0cba8a990853510a67e20bea5e6a6a21632f448ad3060d57441bf8dd1c0eae88e2d3739152a60adae612e8602c932cf26a228453503c4b5fd1c8d4892e2291cb79c4d03ecfcc2dbd6d390a6166d0529)
(br 101
(k 7 12 0x19de81dafebbc7e85bd268b2a88bd3b1dc773b651dc1e9fe3a3bb182054d464c04d44eca62444887ea2d44eddd94e73bb1a489e408a62762d4443afaca7cb8e747409683b83106a63181706fe8e076a28320d1c3b1d53650ec1da8a98913b83813573027060c9973517b283bc92583ca8ac92e3a6a8e07616033aa601b166a0793f1357f47004e47d0d43ec798365e729)
(br 95
(k 7 13 0x6a364b0760a131aac9ce107ce6f98b0798d866b2130ccf26a7e0f27fce11c343e24508fcef2be622879bd80525f38a2910146bce6d5906e49cb2f4d64933012906a364b2a4a91b098a9050e9a9f816a8879dcda121d852921b6146d5f771965f50f90a52477bd33013d)
(k 8 15 0x739fe9aadc739cef26a17d4372474098da0a068cc1e0343c5ac29b29ade4d56453014cc73876da5fad6020328cb16215379351d1a2260ccfc73b5b682807ba9b2853653f302f868ff83ddacbf41153cc5ed7c6108a475af8a6bad7a207b80f70deb33355903cf271b2cf3c222847e7795f31143cc32826d7c674e585acb0476545e97919a9bd80a759981e22d17a7f219dfb6a5805828913b9d2f5adb61c079d380a7e36db96f0a02a1d743502887d19720e057d64e71d9026e17d65a2a67397d57a6379474f7351))))))
(br 171
(br 173
(br 174
(k 7 11 0x1c97ee2a21c404844f97f0326cf7a1c59c1c5f64da4a5099c834c99168a6a919f1b9e822bec88ddac1cf1609b88f98dc7d796522cfa1bfce44f889bea7fb3878e21c44d4b162d696a53e1c25e200edbf8497f7116a7a23c7f4131bdb7d9163)
(br 144
(k 6 9 0x3c26a46e1ae2079c4116d62c05a59f01e84a2bf9af3cd40f0178b1d3767a128a358cecf078cb16126e1e2005ac8e9d0008dbfb882286a38018f1b950cb1e4fb19cfc465417d0991)
(k 8 13 0x38b1a0c8a7c10c351c0f148849b8359f888b1f22370279e003023ee139109323ce0270e0361c7c910110e0a0684dbb18f989d2132881cf0ce449106c141b09e91039e3860413223fec6a20738a24c0e7881cf2053b22c64887b3a0be93e0789b85ed29c6a45eb38128b3e11f02ce1fcf5173cd404a285a02114cf815fd004437aa203c14021b96b3a0b481a43dc6a40f50bb3b2a041017f633912aba1c58d0594003031e00a1d3a82c66b7d9100420ce88220898394fb2099c0f08811b4e88213397dcf97)))
(br 119
(br 209
(k 8 14 0x7cc34250e01e3e626d1408148e0900f14f36d04c7ce1edc7b278ff40d3d803d3d46c94125a3e63e073a7a899289391811b0342409052753c488eb6f50fe903db41b3d81bcfd1757e7953d403c62ca63621bddd9229f0ea273851693710c09968f98491ff2dc25b1e9513b0340d826db6ba7ec896a2c0f9f3cfb180835a94f93e03c24018f13f0a87b23fa1d8a71f61d9084886a1bd81a0f1a501a365d03c24488fca1ecf480fa7a9d87627cbc58f7dc7b03c3e5b43747ed8c09b11ff034439103c43370f1e9510341b74a886a1b0902b7f3b43e71d)
(br 191
(k 6 10 0x5a120513efa0f8f9b192245cfb84458fd9d9a49d0b4148440cb93efa696351244532139c73f2909ce178bfa049f75977947e5f4740748a6b5237029dbbf969ec5321916d)
(br 203
(k 6 11 0x4a1233a25013fd05a02168f93aa907c95ed8c4bce814f60150c551f2d670a1cf1df48763febd0fc97b26246744a4245843220962c2521a96351)
(k 8 13 0x4587a7c07d781ed20edfe93e0f3fdcf4a8171b4349e12944cf171d031d7a97ba8829ad48510d22f117084bbb61a726e1b9a47609696f404ae51fd0bc28784087be8941588635cf5eb04a1e1e61ac59d8fc8e8096f547142527da47611e374f3fbbd932145a434ff39c0f0dda794fe1a424947e59c915e9521e0689421d387e628de869c9bb684a21ce9539e00352fe2444c94ece507fb96037a0d30a1a2507d0d85393721d9))))
(br 191
(br 89
(br 169
(k 6 9 0xbc54f54b50ec3f40deabfb80fdb52b0343ecd6a41bc594bc03bca1207425962c3c43e8fbd65e726e1b272533308b7e3f64a93a09bfb513a09bf114ac21959391)
(k 8 13 0x5e97f8fd97d53c07e8a98b2fcd08605a907a662fccebd644ecd48f27d8c0f2105c371ce5eea612d210327227613de4096fb83e0f984f486f9a4f8de2c79034dcf67c47922c372b5feb1161e215f399b22a6ca5a01b918117898bd59353d816c9f090eca9f2e0dc840243e73f48f1fb03e405b7e3012563322b1867bfa9813393721e10d4bd59279d8911d922cf53210579e0acd67c1e95d5ee5723267e248922560bc4c0696848d52f4f3765af))
(k 7 10 0x9b6ac80d2d090da123a0ec0eb2bcaf983cdec3fff096ed20af53d50acd6a4951ac09932b9103a16f2848472f39376d17084c60f4dca6ca14c43a948b2cb83931f08488247cd4c17899bb2d78596504b3f9229685490a29a8e88b431648b1fb93833b1f))
(br 197
(br 101
(k 8 15 0x69fc098d9ca04530de3220f137650ca1f2e13e6b6a22868e3224fa449f19f85fc674fe056426e72122a73e0253cc098f3765af0b4519305bcf4a11752fe13ca32609909c83aca86760ca1fce1443cbc1a9681bc04ace52c0663ea012b00256428b4b0024f1f507c44cb4178c78ac6ae79f5fb9305a3600b3df9c4f8fe86c2d4f89f1f9cf7b535a5116a52f703ea6b3e1a8ca6f06d9c4cb409e893e1aafe9264c008bcd4bb198990a8b7889f3fb0744b210103c0ad2ef64c351f9511725)
(k 8 13 0x1b424098d8244fdcaa7f619b792a5825440b4da6e123a10e14095f1377a144958cda66021b474690d4bde7c04a7c040f05510150c07d79b466ce92a58609a87f90c3697b9637601132d670255fb095ac0412ccc25095ac8405bc2517aa6128fc9f882521011d0735e16928561692886ffed20946e5a578967cfed9c15d784a097813f14f1158664ace3f20982b9f27cb5a52e2444c06e684d7922850fc82fbd092f44c964c130d722e197036bc15a46f41e09a6d520f814b9290a88114d4943c4716894210ac342b2f39376d17))
(k 7 10 0xac85f44a1aebc4a6e0ac42de094ac2521510959ef41ccb8216bafcf204ca086457acf97122c6cfaf24c91211b816afdc8b1928912d103520a26b6a3925a50028e48b159f1eb1433b1f49)))))
(br 176
(br 170
(br 101
(k 6 9 0x69a74290873a43c210c350600b348594c10ff220d1b8d07f35208836a1a2351d3a660f484920276116523b49124513d27b86a1b8b0f25)
(br 96
(k 6 8 0x6aae1725c54305fd3a669e208541da0868413bb506c4103f634536d0d8b1d0ac3b0f36e876a60ee75ba91490109d994690a7c07a8d21e61fda7be9435713b05)
(k 8 13 0xa60a80a821e0148a6a029f80b8687db6805418d7301a6a1b5cc0f52927d042f141a7f9414418681e49149f980743cd21a6a3ca3f28a8420a23682761d8ac4b0fb6d4bce84c83d5a4a40d515a426514a61f6dae60de6e620a997883f634042a6a2e63c87c4029ae8892a2520146c8e8276fe1d87a03e2368a2587a94b482d46d153252920f88d3609acc91624d2876e20a1e4a661cde407b4b8899354b908ec15e080f051b2513)))
(br 178
(k 7 13 0x43328565c22878ca935e1463f6661bc3b682ecbb99c2709991af215e6f1cf592361c179b78cc81170149a317e4ecc8c907b8b2cb810e5e75c4563fe7d78493345dfe354c1ec69cdb4849d0bf1b037a082673a0f6740f42792420f655302151730e21e8203c3dc3d8d1f813b)
(br 114
(br 174
(k 7 12 0x1ddab34022f4bd4fd6f501fd99eb06c00a8e0f6f297a28fae65da05ef09007ace986e2c023e12d7d8225f58c11ba2f8fea892fac719b8f5991825e20571e5f1fd0b2ff2472fe993f836a5fe3041457f4c3f5c477af8510fdd30491fb0f4d609fb828af8db06d7b40a8783fee21e9d982338289fbec9c7bc3c0be0a782acb2c9a6c15181490533)
(br 160
(k 8 14 0xbe3fa00aa23a59d3038af8bac8f2bf17886d3f70fd388e8682b4183ec1e43f434dfa431a056ec0d2f6902a172102e1a1f6da1205f170fd1fd0ece220c5d1f7e02b3fbd99368ec3f74c1702ed21ff5d8ed47049f1c4144fb48ef3c6c1260c1587e90c684f87d9c60da4413b00bb9c582fc5b99fb87d8114bc62dcc45b99ddab6869989b591319e428317da7322892e24a887b9d8be1b6081e1765d6449010d8d1f)
(k 8 12 0xa2468b80b8e96a3e1a07f4bfc1a035447c288e99bfa384c81d510d21730909ea2074cc122e0a0990f52108f823c8f41e3607486fdcd4413411a2a213064e9b4474865c7d9407ee428a8e106a21e011e43f17452353c241983d1a0bb4a28a838f085c07e99a4cc8e238de9343c7105ef82fe6546a782d188a292681499829d8067cb42822b211a4152e82a68ec3c5d2780dc59982e128a5a8563b8b1d0a2760ae61a34b1a7300dd15ab98a43ec413b536d)))
(k 7 12 0x1db79a08f8b3c6c962095e25eb84a76dea01ea24a04ade61f5e5ee0a4ea18053f4bae8511da088133002bb0e03a833a008568d0e5c655e884050f80a8619484254ebc34092a2148b90d78291b04f4c494d0762905c3dbccdc946c9480a02b48a89926a0c532117017215351736d2f))))
(br 126
(br 169
(br 107
(k 8 13 0x3c51de8e12906f05254267cc056f3a30f4d097350f8d001d9148022b7a0744d33296b2b01e3a0500b7bb206fca1980de86e1e0dc3c1bf2806f68446b5af7645407fb79a34468fd9ad4c370f3d1ac0ae5a5d1908010ede97a0fa108a660864ba1bd1d1500b5f373d1ac1e53ae028fc4b17a04b719a79030e106078b79a68782a884b1f40d352597b5a04259584a280a1a84bb50d0fe864b3343f58f46b0bcc854c97024d6ff421a0a5fa4258788d45e625b584d0f055f31d73)
(k 8 13 0xd6359586a03442f5999a96e26d6098d406a6828780d7ad1e66b20cc3c74243acfed02b240ceb045eb18ea7b986b1ae146b1ae14bf40fe94d07d26a8c382407f6febd64f0b73f34d0f091134d6b51597300951e1009918f6b21a3001bb2577a6619b5809920f6704c1ad440d5f4b2b324026163522d61ff8790ac80233648513517a6696d60218d3ff2f764d43c745403c3f971a1944d47427a1808d72101ec18d4893a174e048753a1e20d8741))
(br 173
(k 8 11 0x78253a4b807ef842ce6f40500fd050b414b87a687e028049d410b1360d0903f414d67c4303dbdc1f83f52fb2674d0142cc107e87c2a05358d007828b852b2a21f09d2c85d0ea29f2e013c2c3c415030ea28213c2eb27ee62d4549b19c682ed2338280a28c68a2d2b21026ab32e01564fc05e4424173382e0fd10fbe6417c5054106b6983454cc04e14253b6246c08330685c0b9d2360524296b910121)
(br 175
(k 7 12 0x7403c564d40201d0f701e1a331ff593534c1227ac9fb9a88084f5941212cf6742c03a431a7a304bfc075fc2d1a1aa21335010869a843223a9d035219181971f00a1632c523d0510f21738d012fe0eb581e0a166a04323032e01600c7d87f8021f67a03edac12e67e2e2761c0d02e1b0e27d2e048b8681aa26a13d950c746b97881e51098fca34a59f0541)
(k 7 11 0xa43a0775c561a163f03fa11d351500205f4ec81e232afa8870f1074d47f69421828aa081e07fb5293501ad46d474d5ce340ca3ae66a7f2227c540d45484e7020a8b11d0b024298d22c01210b3501d17733f0f183))))
(br 116
(br 196
(k 7 11 0xbcdc35998336b931ac0645b4359a9021635c8a987f550b4b2168d8491f164552ce44d6986c248b8553c42780b369e4451145242e48e69782a4db04f626a5808510fa4ac80f1447d24d31437a0f17162ce3e7a152d35250293fb5859bfd8792e08522f048946c6b12e2d25dfdaca41e2539e7)
(br 191
(k 8 12 0xf1072414d04d027b62c2c7d0f10a30e5e6eda3fa040f0d5c43f7900797b87882a0a68d6810a5c43f7903c5073e8caf1a8411fbe87888baf05efa1e26e5f81647cc1db7aa8bfe0c090235d387daf1f979b82f6b0bc1407e7be899678485e0afe1e216a605adee9e605a12861f8e41aa18485b02def7e05faa19754e27ee4c97bd7a8c35998830eda9a02aa78809513559eb332081e204dfa9bfc881b45e3824c878a98582f9739106731601436368b4e4a4178788052d1b537de7)
(br 173
(k 6 11 0x9101852980b4d14b3c8201e3339ea762014a434b39290a822e207b4552f0d4da0253c4eb35515912c259a87f4941209722d6d3151826b020217829980a2d79)
(k 8 12 0x1702a605a77620f2500b418fac0802708057ec35a514d7a22d7f4ec1ede234c36a25906c00b89a9687b92a483e9b82d4c912454cfc46d00aa20280a9afa81e0977f7a371ceda1ea64a0dc16a62454cfc44d5e8fa370ddac370b530792a48b8915139c73a229a5c97cd2f00cf0a36fa5bce0a178dc0f390e5fc5abfd8e46efa0e4bc49354d252914e7b4380145852ff4e5a4a06cb424250ef9c15040f0177e48c0c18209c9483f9c2f2083e59330d33314a4af41ece4a155040f376d15))))
(br 191
(br 175
(br 89
(k 8 14 0xd44dd381e79eb0f130441a71f7af9c384bc595274a5b82043ecdebc266b24f8825e21ae08dc37335fc179f0f12ff1f90d1cfb0f70d1050f10688f47cbe89fa26a5e20789e81b47cbeb479c3ff590c43cfb13e6a167843c4bc44f9a8711fb0d17d43c6940de58779d3dc7f1fc841a8687d96a7f0f100a16359f1f92f70420e859a9044faf06c2e27e69a21a5a3e03c52c3fafc3c4d40743dd9a6a470d11a420ad1e1aca372202f960a07ac87e0bb68e80f1054f2f)
(k 6 10 0xd67f0a20d947c078ff844203a1a1f621e74101fe12fd1a80a8234c1874a35b81ad51590514b71d6d00d431d3f17))
(k 8 12 0x3fd786c9abc90635061e222c15a8b481b3595c69a839196147cc0d0f9062e8a5a4ca440dcf9582d068ba29f837c8170deb218d11a421e17d83e650d2f983f0d168178403edf23e236318c6178d0adf40f6bb286c5cfa0f3851af0af967e11ea25af220cfecd22785cfd140f03c423e67581e0aa23f41a3122bd512457b0a235163a661ae14a503cad1eae03e6fe5fe48f5923aa48958ba2832eca7c8f41e0561f6210f164669ea20e817a798ea197a562e6e0dc8448c9de821b7cf2a2c0fbeb4fd03b7bae39c1d6f9e501ff0d391ab9fac0d79c3ec9a218b0f416d))
(k 7 11 0x7381eda1a488e71d17bae0f6d0d4300f6dd903e65a2c50c7402ca362985312d2839c7e62c3f6439c3c5153b1651d35410041ac587b9c01a026b3e004d496c405de9ca10d142197eacc58781e068d696b20d47cc48a1869686a03b203d0c0f59656d15002a603a961a9692d88da144021a9692d8ab8669f8de8a217b5cfd4c696d170b101669a8b11f034d46d432d153d))))))))
(br 169
(br 117
(br 116
(k 8 14 0x12b38240dc7cc4f1332540aa8d425346c451c2807811f50f7040f69bc29a2ce09eaa3a217b84a08f981ac283c950207c5229e228d057c424cc6c1cf3885c1a707d52e28ec6ec092b85ca7d12d1b2c429c7d42b2607d4408fad383b9e2c0de9c1dcf630a34415af4f133550ac6614e0c95026ab27680fedf80e9aaa01d043fa362084a069c1297dc64039b81b8fedd8c85d5417b8bfc2507ac69c65ed0f89b80baa9b8fe43e2a62c484eecea25f0e1dd5c2e0f5dd3d4351fd0d604410901)
(br 111
(br 119
(k 7 12 0x29d0c7f538ae8e03dc855fb1fd195ffc2fb97f9a271c2ecba424615cd462e8a1d15cbee028635c1c078390aefb203e6caa33f96d8070f07cddf67a442b9a8c5e1c340383c5ac0660d0745850f0b5076b10e0e1f4618ddc03a6b583a06fb3d30e1eca04f317b83946a6665a198e80d1787731b)
(br 133
(k 7 11 0xcc0f1995895cc1fb5d26439285e0d1f95fb2440e1685b7fa56068cd3c407258503fe8f7331ffc340d470434f519996ffe1a7e7a2e1dc362f8700baf98ad0cfc0bada3868c819f088e1e05c7cdac94047af9736b07c295dd2238b50d3f175ba3)
(k 8 13 0x2aca03c147382f2839055f745b982c41c34b4022c4642e2c43dc02ae0a7a0c67701a5a1e07d8ab85cf428abecfe7a1cafbb9998478717e400d3c39824301e1467da488f88d82b548f89782d2b02e0e9eb9817070e87a561e01cf6c5bc41501ed3a3e5ac61c58a196946030a008488fea19699869b825e14340ba23bb4415ab4350e28828b9e89e16d3f2c02a1466b62f4625c640347f67ff332d170911b330ee6617b8f982833634f0323f613cfe43f333631d517353)))
(br 151
(k 8 12 0x11a00c882a0080a2e7a0e0285ce60380739d905cf454cc35d880a58a38d70e3e22c474870d6a44d8305330c91f1324cd45cc239e8a851050a8e1e9385453c33b1a33b0a227c2b28323a6c9627a548f8810e1436d41f436141ce428fa72c431b003d22b9e89ea34eca8e29c5e55870a29f462a87c4662f3a12c74b22a6e03aefd26488e5bc290c662e7a037062e318216b1ac6b3f110c39e8dc2183517300a7a9da353)
(br 156
(br 91
(k 7 12 0x14f44a546150dd1d1b4102ace2b804e74b0f53f92742a0173f3295182e7afe154fd02b260a9581d1b4101707cce948f54c3d78c0f04a36720559c07cc143a72360e5306c9c94bf8083604adf6363a06f74588d962563f22c46c2f0a0a589dca6027aa200e5a362f01f30f1fcf46c94208072f17559d45)
(k 7 12 0x3c0f213b877673454c012aa0962209a2a7ae07909dc3d4fe400ce93cc1499c65530f51f3e32c44f0f9815cceea22381b3a8a1461e3ee7701ece53208ee531043c3d4fe4011dd9c8228ca3e70f004f54f8c28c3c7dc0514d3f5cc004f645dd4416dfd1c4e8351cbd17a40109d297fe3288ee0f28d3f4079487729db1dc1f27c651670a23628aaa08ee208512f8b0f456f))
(br 96
(k 8 13 0xbae17278299d3301d8b02eb8979d0a3c2d7144ac14cc43ce8b8b7514f730dc3ff05f5cf54c5bdf8399f9dc184bd38343a6614a283aa67a15a6b580aea80e426adb86e2ca329851352b050f02ee62a544bee0050594228b864f420b2dfbcfa84bc8aa4573a05850742e0de1552325e1157d4d1365646425e761504028b3a20cc7e45ea2521a28a5e7192ece455919e1a700b3f2590560b0b6e228ab0a5905add5939064078fca08e80eb111434410147035512b051b77)
(k 8 12 0x6c1dac764e8351f91d0f00a02d3f085668857660e361d928560bf842b0aecc6c22bf92838b9e887410954a17dd14ac208d83e67f25071700283928b89e62ad3c382502d38a704b4ffeade6279a788dc1c6d45cc0e4ad7dc6e13cc87cb07f3d25ce47dc6ecdc20e01c372d4e62c7cc4b12ce5fc94a42f053afe70d15e2e29519ba8112a28043a364882b27887ea6523366097f802134fe47434d42f87007511b06f4c00a8e0a1c2f0bf4d825628c3c353d5305a9))))))
(br 132
(br 113
(br 126
(k 8 12 0x70b0db90a37217f8ba782889c342c7407d41abe4e1707d41aa2b216dbe4a603eabf729e00f12ffdd107d21abe04fc6be4f9b7010342f658fa88f15035457d641f506ef7ba72c044d078b76e53e4752c0381a1606816be65185e3bba00cbc7ca6805eb8083a5e719ba0d1d09a1a032f9602c02cbff75fc06dc5f10566f191ed13774a909cc69105a686afa1817cc9ee43405dcee805a6af9a180e9385ee40b13c0bafb3d0210bcb5b83a89781384ec67d391bafa169aa95f05)
(br 111
(k 7 12 0x2b5f4b19615af98597d0ee42701cb94f15b24c275b410e96fb2b5fe41e3d1c3404ebe5ca996e831f21a2f81a589ec283dc6c534b1d06f460852ba7478350c2b4b150b9694f502c13e5af91e8e1a8ab202ff438f25f68165175c59bb8f17c5f4529a5d3952070d73f90b03a9807b911e3d9613a0a286c380793214e75489d7cac06c2816bea6076dc85a34105)
(br 156
(k 8 13 0xb9450d00e7f971882a2023614c7428af80a5801ee4fe4a25e2680f712e14ec9b421ea8af828250500e0b0a0149d9c288d8360a8207f434771649b0d6b1b456f03403ea5f3b20c5a88e81ab208a0e1a8e4b8f11c0d970423bba2a4a609f9cad7cce0ea09630b426a89d5201504a62b070729a4b82c1e84470340d01970f53f903e63a59034be532080f196217a792e9b6ebb4045f055105e3e60b87cc045f238d16b0b0d4543)
(k 7 11 0x2cd38fa81f16fa7966c41a0858b511d03ea720d591b00d45590ea586ea903c380e06c1e2c7325efc25c6f641dfc070032f225610e05a7d50435e970701a1f625d6caf9c05ff2e2f59690f45fe17c6fb4044ca69bb7f0e238012b970d91a943))))
(br 125
(br 110
(k 8 12 0xd629dd675af95848eb5f1d885eb67ad05f93911d90a0247cd62be71999b9882f06dc82f068fa83ebd6a203c47d42f2ff17c4340f145cf88210f15f303c4334282915e7ca8c8f5afae8144eccccf5a2dcdcc4cb15ae9a1163dfae33b95d1d0bf220b9accc7381722be7487a667619bb410c8f5b3d681dc29ba668603c4dd7cc4ef05f7d2be511725e84e43969f23a0342c0ddd377ac6590af47d4dd06af999dadd435d0101b72036457c03ccf9c5f0485f6b3391a905f211f500b0f025be5d7721a079d772247ac7fabe662f944cb3757d0c850b89a5f6b33015d45)
(k 7 12 0xd7852ba70bf271e17e1434af0072baf0d4509082057ae5ff0b4e00e735bba6e807cb0be9f66b0aec57c465ebac7be1434ed12e5f2f8c28683902ff7f3ef3385a6eeae8080420e1a8a12086cf4e17ccc8204a28680a38911b8ec086142e866629cdc85915f0155))
(br 109
(br 119
(k 8 12 0x1bd5fbbe28e142f961553c54ea201c24ba1a32c5551e9039511467d43926f4c3ae8872386944241b24555d62880e1a120361d74bc57e40725d3427aff1ac7e6068e84875af8aa946910beaa169a1bf82430537d46376bfd0c6ce6b41d0a34e02e9c361c31a68d74ddf9435d8fd0a26f1b0a20e910a20e74946464c0b4d5507436027210de9870902f86f485c3bafa8c3ae8f9800b519300b5193d375c8d6aa81239d46b70403dc24351c4b838070bfedf7574857725c974da9437f)
(k 8 14 0x3642f9d98998d601f65dd743b82c74318fd17ee48917d0842c6e00b7f93ad04b391407596062fbdaa71f52105c39ba8624e440faf685f39a717c343f40f101e2fb22422447d41a1696ba4e01696ba2e8ffa4c18a3f53c371dd89e80697f15dcb270c53c37b13d510c4d95d172ba2514b582183aed88ba1c8697f1933a4ffeb40f91fc4ecc53e168c0660e1172c3a2b91435515abe19914dd5f434b1222956afe486619a98281e276819ee97faf85f91eb4b0be2fafcbe84f928d7e440fdb0e2457c40ae457fb401c1796292ffdd435d17))
(br 133
(k 8 12 0x9ae61f7208b1ffa78703c40bf8e4e447d4eb5386aca8817af99a1c5c5d218871616e96ba3ea03ffd63d4b330915f7717c3ea5f55d87002cf61d75449c0a2bee6ba0931f573511cfa6b68c17ddd0c55ad07cc66870259e99c79b2d7d745d3c0bb9c6c0d4305c01d440717331b770339117122aa8e39d163fd07dd9ed07331bad410f43d69097da2d86c3893270b91ff870f1d2b64fd0944f95b6b85a3087a3218d92c5c270d80e01d97b3d203d4e8fce00f721e93270d4109)
(k 8 13 0x3b866a20a3b8f56e038f409b7512700fb8bf44e03d8ae546b414850e9075d0d90f51378bde34291fa1fd35b429e3a6c4c12897aa903c2a784d1805b70660a520a2660a0490c963a2dd0d3cf42e8121ee0a05f5b429f462e5b80a03dc0b9081fbe1d742a82d6d1848d6aa9ba5f0d82810f69d74ebb0ea228c772ff6958897a10eec4747712f23530e01f645deca889cade7054341)))))
(br 162
(br 126
(br 97
(k 8 12 0x5ba186a0510a04e7afe166a1a593f027651ae143e410e58432f9a2cbef0abf8a02cd40a134527f93502f0abe1a7a0867f20927c8131e67f90db71905bf49059425b5e34f62c0d69e3d228a0b2885173d0a228c7db2a6c1f507fa5939088605f6bf237deea59c84de9bf9768603fcbd61c2f535d352c34432f89721a0a160220f5c172100f515f196d70b90827a117d4506161a6a4690620d7efc75c3508406ec2191431c69abd0877a6207d41765869a8d62701214b15)
(br 118
(k 7 13 0xf9af9be81f35f35f976dc83d7c173df4e144a534511663e5df1abe53c38152ff46934bd176431a4d5f1438505159210075c3ed9b6c21e54d0b98f747f8c8298f70afaf1fe0216173aefe7d4a8436a2bae43f4214d00f9f30fbab82b72166a5da1869722ec2c9a8d01b72939519c1)
(k 8 11 0x2457c5c1987cc5cd42f8ba78295112d5c488f68e142e022c857454b082030e1e802a222a58a30113003464187850d50e2e051268597e8d64a31fc5b4d2ff03595a3334381abf8586a2e08485f0d1721a6a1de26c7d9de3ff72210d4b07d42f8ca18918f01f3d9d75f0b8510cd7c84511457cc4352d64df058d43317ee52c48af884d6b14ac7acbd1097fa182fb431700a47dc2f4d5d725ca586baf7bc4d3785430d0115)))
(br 151
(k 7 12 0x7a01190482762823c7b788fed0a7b0e1d0640910c75bc407aee8e330a02ca04c5f4b8529c864b0d10c963ad1e8e02c425f64284a1868096e17003e63f796b12ff09430d2d1921a288050c434b1d1500eb789380b05170107a5e600824431d0273d0b057f0f5ac090df85488d8260cdf0f90bc019121651953)
(br 171
(k 7 12 0x5202530e59c8a3987a1e88a42d6fa39df88b2b22048055129138363204e7e20f90c9bcedc0e96b7c05042901a8edf190a4054c2f35807a0ec8f40d969384a2838398fa8b3de50910b0e5910474e32c82588e1b6b1e45a18e8c80d8f17dc218f1d0953f34109016537)
(br 116
(k 7 10 0x2f850b53014fc150022b0a0130a02a600a08b1850a89a0abb1444d052f0124e1791672104f2f850146c7684854dc57ad41402d180a162d7f0170db7982bea9887850d9821b054107)
(k 8 13 0x21cbc0bf5943d630a1d09c6c07d183e8684e1ef460a9ae033e60680ade1b3f19306c6090e7dc7f21ade682006840b458c6fe17b85df68d4c02e9e2fe578a7413f9870bb5f75784ecb20969fca18680bb79968da28ed2f3b46c115044315a12c41f465a85a1fe7a1a7686c079e95e7da30de50af87ed3b4bced1b09c27010b4541516a0ff5f73e93a286b29b80ba9d183a3702f162c874bc7f91531973)))))
(br 107
(br 182
(br 90
(k 7 11 0x128ae6099e84a0e2a858e41544c86eb4f2c83072ce44a9e592ff690ba322e8a8431917454740387f961cc9f77256128a1a548742384a28453d0c68d3ccc091993c0589e0826360bf425144303fb0a1f1131987)
(k 7 11 0x26962a82d04a0417b84928d826abda0e2a82af58316904af8aa58aa9e205a364b090430263d53e52caa2bdb2221c2aba5485485a568bca1208486ba10e145f4b31086a456442fc57ae8610c8e8a871684845eba1845eba18a83a305ae95cb45092f300ff27092ec08382598824ac11e54241c0383c2d3b9b22ff090fbd748a18279be97d2d82875d390d))
(br 192
(br 133
(k 7 10 0xd1503448d184a1e35959a9981a2fad06afa04f97d0d4b34c3339ae5f5acbc0befa1a9617817f9f9a1834ccd4557428da53d43e60bca90f982b732ff35699b1366a2f71a26a863ad0ad1354b331742fd2f8704b5f9105820e085869c1159a9ae0f13bf9f78489a82dcc10b493e8839272b45722077d0d09)
(br 196
(k 6 10 0x4a155780a6709c0544120d60a4e14414a47f3586252358d62c9823e67e60b526baa0bfcbe20a0a8963a0509c0434e435a2ca442ef9e8383e8080127590fd01e868e82a024e42df91)
(k 8 12 0x54f1ad00a0284838070503c76b64c0089805ddad28cce1a854140f0350c7406d480b79891addb4109c1382127ef110d0fde1a7251c881a4fcfbcfa1a160e85f2f28ee414428e9f83a00f461e0ace10ae49610c9c273912dac745f5c82808331d1a61a19a590c045f20e15720a2b3e605564070860f258fd9980d358b1d10d724b12c740bf221a962f9a67d0d35150105f0d390bc1c0f03f5407ecfcc9cbc4d415bcc21434745f478828431d2c9f807da184e963a2fa3c414041d06a1e0ace01b063a21808350f0515935d)))
(br 187
(k 8 11 0x90e684520d74cdd1ae089c3dc290a4fc43b907540527a1b700dab4157d43e5920bc7e25f7330bc038a2565faa0b6e7a39eb41c8bce84fe20907a3035332b03e656120660d351d00e1a17ccc42d25ec182ae8a82b0acd60e4a1a91c35250d456a41a86a8e1a8ad4a18732f04aaa821296d6806af81a6a2aba06c3dc42cd9da1ee19e6c609a87b97fb486a0f70d66c7cc17b92f9c21a397860b7997f9a9982517e97c3816a91829e2208ee5a560e0842b41884fcfbc8301d046b2bd9e70d0945)
(k 8 13 0x1de4c07424317f02c4cf54c075480e03d4a18070d0a80e7a07f4f10d072701c247ac0e5a22dbdc07932a55fac13f10d4f112b984a28178cc287e8a4388ad643c0814014bee972f5004fc1d3ed7d40087cc847e398155910c040a420050ceb593f04c798fe2f5048fd3c7540a85e430ccbeabe8a42bd00b350d27881450aac9fad88d45a19641601a6a02a889643012f50358f30d47aaa4430d436157c8410abe0a0d4f434642424c8456f407d82cd4b22a4d42701433f1d5d))))
(br 102
(br 182
(k 7 11 0x1584c098f8b79954bc0250c12bb8c69ed42f004c406ec8843bec8864d621256438bc4ce4a90c4132f01680bbc78ee863aca0b45e2672021af4f9451142f90ddf645a21c6484f546132201d3912bba080351d462c4712ef90c0e9cb243d2f0bc1d179cc2988c874969c851252545ee5bda1163dd1e00afb84e454723fc865a1a120484387191a240a88811f32ded671307)
(k 7 11 0x776722826457300384e8a29388d084e60ea6038e705689acee8607b81ee0a59133b07b224307cd0e1ce8e35d70d094519009b1198e85895dd8cc1407a0a56ae5200e5300b42561ee017bedd449c12f3aa41982805930907a32ec5fa10c778c3b83e5420ee7b71d80bf41c17be8d0408bade7330675a3fa39ccd1d041f9b980fb20979c0386c7b8be9f2ae73807331fd4109450f))
(br 97
(br 182
(k 8 14 0x10cf4645ed8b2404bd59472622a81ca1c7957b41c07d4052c004c5553c4468850c00a1c788610c04c5544303e80ae8ade9341297db22016ba43090b95d4b1506220bbec84e32cc4548409c8f21a0bbda807da1ec8d743259095810bea5ae9c80fc550f64158b0d76527210704e0e10c54c417ac390d742c045bc780b0bfaedea91310855f3977430be725ba582fdc9fc8bf0686ba09c3e421af9e848c8683117434549e0916e8f3104827986a5ae809d442a9a098f943192f)
(k 7 13 0xee426239848ca98e60a999dc62760967aae008bd1ff51272c5c605805a1b4dde7e6638f94d039e3036e50c3b590e7160b4d09143e3215f02fbb869e848c83f350141cbd01e9a7fe3a7646a593fd70d9bd3321155d))
(k 8 13 0x33831589dceced2a834dc042c9d81a8f457300e3bc9812bace01d0e0132c3424164bd1e16da4350e13a28a4e738021f8094ac9ac53ec253ff072356608e0efe8d016a4fc050943d9004228688a7a012ff0026a00a188ab3ae73ca8b206a297908450704d94450dc076410bb84d1c81da53c071d976c4f77c588384f2f1d898b20903f7f07055d01458b2802726e53310b19)))))))
(br 151
(br 133
(br 114
(br 125
(k 7 10 0x26c3229a30a43c084749c539a26b9c08d1d0fd21e70cf1d3b043b51f303ec34857dc9c34d44523e2343f419c8a36fc84138b814bfaa8fa6d1bc8133d71bce1948644a4122321a8603ff423fd0d1f13403534f21f25203534eb796319b1a25c887a650f211d270f1)
(br 160
(k 6 11 0xbbfaa68c036324f8b9ebbe6801a1fa5642bee09c84059e8139d8581ea436a1a0f5ce2d4c3b0ad9e4eeef20d23f1919efea91f3d3051a17f671f9e4e3989c51f597459a98d1783)
(br 195
(k 7 9 0x46a947a1e24183c79c3ca187a3641dc99eb267b34749c3b9e40e908789383c8ff8fec01210f129510ef9a148d7bf537919e4e53122a9a7e7830f28614a3f4427034fe53ea09a1a4f1e4882c26c893a18e83d831723a4b2c81f31d4327090f119)
(br 209
(k 7 11 0x5379d1431903c4cdcb0e90d1928bcdc8867b07f63251795908320cbfc6325f590c343c422f443fd47caa86bc8f8b907c6e0cf62a435e51ccd1e83e642830270f10d20f04831b1f01af2a31cef3060378d062c81f8f084ac35e59a4e321203c3e085e4654c07a88791fe72900fcd21418679d885e57dc0f5301f69633ca4c7b232c7c3c8d33544cdd1210f1271d)
(k 8 12 0x3b9e80bc1916f2a6e605f7d91fd73e8879e71f0c1d926a4de544432fb85121e0c68b94817dc84ac4314c36d45f79367bc83186daa4c8d010f53e1ea1e7878821e975e693877791833205869539f060b8273f33ca70d1b831a63ea12c4f551290b27fa1fea8d1998389dd480b0f507ec886bcbfa39060645e8c469e85c3b9e8c8f20eed3062f47ca1e8173c9ea981a0b9ec18530867fa321f0f1334218f98b8a6324207434cdd133cf23e034745cf41ee78696cc6b3c3c5cf064e0271fc11dc5e0c5b79a37f09)))))
(br 110
(br 164
(k 7 15 0xeea42d4fa5eaa66e1ae23c80a435e5fc074a23d0d793db2a9858cd05ef21f6520534f6a2b37008f14f32fd3da829a775bf87d98a9317c7ecac35e59a4e3ca368ce4052ca3a09530ca0435e6a77f0876ce4a40748594dc218d270f1)
(br 159
(k 6 10 0x178542ddaf445e150d0565e471b0356e1b16fd229c7d5aaa28ef603e4e772f0ae68be28d456420e468c04a37b0831f27cd07a27a3159d)
(k 8 12 0x42862f3b4605c7417d745e754c1dfa5442a28c2b3a7b013b1ce5205e1d4d4602ea63a0239c6d1e344e8788870f151f08a30920c8d6f9878e6f5818c26d4349d875321c052f3ce29de42dfc9d0a72275f3bcbe86a381fcbc35e49d0d22b79e7150bdcf9aaa0b705c843c5759a3a1de440b1b87881bd4486445f0f1cd9d19629017bf43210f115012701aa60dd184184e6f3814e1b6e4e2a00f72c349ed4fe418c9ed69c24106125f96f3106be7f398deb0f12d)))
(br 113
(br 94
(k 7 11 0x77cd02165086043d6b533b8811b0bd19b9460d34e1a67a99f81790a985f46bee0be9ee3fe408f815a75cc88a72c805bfd38690c85465e4ef21388613b9ca6ca5e138e80751c681b1f506c0410d9453a73fd01c790b2f0d7f4705927078183)
(br 102
(k 7 10 0x3a9ea1f500852a328906b3720682f0da314e1a41c3ac88607c1d2302025183ec88bc35e4430e4360d1c9c1679c090f1270b24e47c0847a7e78305ef227533f19a2f523c848f3d6b1077215938918f6b056ee725e034dc278347df)
(br 126
(k 5 7 0x138788a85f7792f04e0229afb8e814c2c349c7edfc1)
(br 90
(k 7 10 0x74bee609af7e3c519386ebee1f5344d6bdf07043d3908788875f7510be64e4d8170e878c3c697dee4164d6f2a67e865690e29dfc340917830073d6fbbbd9363041e1c5300efe4e0212ff39075f70d7947)
(k 7 12 0x14804afb9fc8e87e07f23b7ba6faf81d270754d46160a5e4dea09c54bfc1d1f5f74328c773d0122e1d371ce7b3f6f87f2ff0e404d390dff043a4f064887d060a42c0707c2d954c5183afb8860de7e2bea2907e97f80b391f043397f1727f2fb224ef28e078903720681abee1204f83062c8a307138a67e1af28e2fb8a9270ec1809c1d94a3395f77937c095f70f1438f)))))
(br 111
(k 7 12 0x3343e63f0b8549c0f8fc9d3ca38e7078869693b187e173b8210101ade8e03e43fec603c46c16de5a06c3c4fc9cf41f802359fab85cf41b00f720116878a040706cfc8706a39de5ba20391c0f983834b45c058091e8e23c343d1b2d1f278301b2d3fd0f60e06ee4029a16908f9809cbc1a8e11e8e1a5af24691e5a36de0b8d24e23c9d1c2701027938f2d83a3)
(k 8 12 0x20c2a860ff50d1c39ca45407815539c27770a2668e811b0570dc11061a0dce483071b8101f1fe8dc1a384e80ea44849c3c4350c03cc93270bced1aa8a90a811021a3a07d4f92fc8f68910ba714481570d9d09c2a0a813df8eb817222e3a0ac9abe626af8b79fdd9d435d011c6a639c00eb801336b3d835720c5c1e5bc79430ec3b770ede69d1ce92fbb7cbc9d05ea2244370751a717cc1bb8d380e5fd28e1be7adee906ce347517f11f50369d01cb37dd2175ba37b)))))
(br 129
(br 177
(k 8 17 0x1a79c050f17300362520d8f606c7fc04158400802361d6504c1351689489e5f2707c4f02760723093e4a2271f706523858e434328e634be850c2f130e41ec4a90bc4c3d1d8c20cc2b283d0ff270781026ca1e26e0764eb20430161b11d00212144d4740c732bf3e10bb2635f217042c143c5744f01426726903e1302813852c87c64a6c433cd46283829389f0507d646605e40b25e676e61fcd4263c9e8333d8eb98f801b93c8433d4f1909e3db28e87b1d6b1223d87e41d960404d973c65070593b7f0b056153)
(br 162
(k 7 11 0x46f38c3237a1223aba792709e3a06afe3a470647d51059fb07fcf05710324e12a614d1c1f14d1c2413848d8d414c4ea219474f0f24e5c89cb919530514c06abafe1606abaff3e4e3ac60a84c0a8e9a80dc351c6a2a02008022ed7cc2ae41fce5e79ca70fe692f702cbde4d75d271be3251530529)
(k 7 11 0x120210c540cb624e763d4f048e8509dd88ca136d83218c740ec6dc41584f54dece7069e705270154c0ca5e23a27308860bedc14654d8c19e6a2e4ac2ba105275f75885e61f02c859aa89380ac2a67603eb2116ca3e2c41a1ea4d151d3514c471f1913403968192b215f7298b71b0ac3d4758688e865939e7052979)))
(br 125
(br 173
(k 7 10 0x52149980aba9a05f4b29010bd0d292d3711c2d370de512d337b00a5c4a2be5ddf4b03cc1ba581771555f049e593ac414b48ba1ae80ce82e0bafb8d409d3f78ce27387aa38068f99450c3707f0b0db74b00539dd0a2f603dcdc24351c29172d79)
(k 8 15 0x73824c75745d83587cb7b9fe83cccfeb1d790151c0691cd509792d0f12708d2d0e9eccc2e9aa5c0fe68cc2184bc96cf80fe6839cd2b12cdd7cba4f620e89dbe01ca58ebc93afb87906bd2931d0d58e844f6276008719366821aeb880ef8008fa880a4880ae8eb356689a470505cb5e49c134ad3a0f15f1643a9d5d096f29d0fcc9a790babe7ca07174043c67ec43b2e8cf3525807887da5e68965b878282e5af2bee00f35258ebc85e6e004dc38834067406ebe963f9bbf5213801390d4cf348d0431a0965afae2661e208d0f1351d0728e350579e729))
(br 173
(br 117
(br 163
(k 7 10 0x5f702e040085b7c140b5442451108df2f563054908e1600139510500f512fd2bc09981e08ebf63f349210b6e3070a760713b8301204b49ddf370288696848195f7051bc3d03df84640e58d3c0d2d514779)
(br 207
(k 6 10 0x7c0fb19fe83e3e6190b400ac2c7bea6239d8f8839df03e6caa60f99dc282aafb8865a0a195bc469fd8ca3bc81d8f99082d1ff07c7cd8cdf8333)
(br 75
(k 7 10 0x3b8a23305010009ea8d3827b8bff8ff40107c53d47a51c03a881e530bde5944d215f7066bee6f007c55f70f984711c04ed4594009dc1bf88830f7319060720b4ea2762982119a4842a6162a851e9470e414ec0402bc9a8288132f1f3796514c0579215f77fb)
(k 7 12 0x3bc99405f9ecaf2bee18cdca7be28906ffe0cd45060207d950617da88f984f470a28ef20299b19d80e6501d7dc09e7a8e9d37df18443f4800c3f4b28f989f213630ee0213fa51c37060a7016f50f8bb81f1f14f09e1f06e394fa74779034cd44ec6104c7c010bc7fa4df37cf2cade1d8763706191d2df8517eb8c2f11c7c4a7854f0934f4779036768333517f11f5))))
(br 109
(k 7 11 0xa9199744b09c65020667aa285090b9b87201c1a726e148dc815d170e92f8730a0a7609c24dc6e0c0ee443f10b4b00737835525c2406c1c430dcf2e5bad2269c8090b1fca9826869d89a721485af8283b5f4e534196fbd64f916e0d7d5f914b3b42fc28689707dd4307d91ed1bc4d290d875d9d)
(k 7 13 0x141a828df05178308fbe0e63c07b12737c81871b0a45cdcc104d3fb511637ff06b22fba2e1c970424b51593905e931f505f1b620e64c8d4a8b62f332858270b469b252721a0e63f6c56417c6a5c076587472c4b12103e772b600e1abee035965e1c244d0b27f66f27c397f11f52700e4d2f5f70579)))
(br 177
(br 113
(k 8 11 0x902684420085f42d7b154c681ca1af80201e04f4d510e2b78938691c979521eb7887abe2c43dd94728fbe2fc741b652447f25f07a3b2e18484042c039ff46c121845faca4ba88c202431a016ca8e0042c177d4cb912f8ab21347a6adf051632e0f92c4b10b2c49cb1973d1d0be2f8b8289a1ca346c8285af8e80ae81ea694c0f5fd4f9c2c0f47d4fc43a148f54d631a0f81ea39cf38c23d07b8c23f024e06d0e0f8e86832c39ea885e0e67f6271f1d43027651f0cb6253c5599779)
(br 109
(br 126
(k 7 10 0x12ee049bf3a1db104bb112f633a5e878ab948b202434259c8d2269cd8ce82587caf67d5623aae4e028b94b0361c0be4fae3bb1439d102be1f3236f4269c8731a0b134eec4758411a1e286722f8be5f9247b61c05a98be1e2873a02d7c14278117)
(k 8 12 0x14ef83db10b007b126ab857b12930835c1ec49aae15ec4a4007d73d1bb16185152ee811c41762be7645a444aa587881e209c3c5ff63c05d88658d45878a1aa4175e8071fb11489db161330329ff80eaf627a292f49db16185102c25e81c8fa184e84764e2baf432c584c9507b13d6f13701fc2cffccc024bcd7ade29e3f8bcd7a2e7a4e9442f3468b2337f172901dbe40c68ec1d828b2bd9d0b6153))
(k 6 9 0x134bdc21d869e777c11c6f7cdc630f85c652d0f635bea62383e06b1702e661a716258b8ab9ccc2364d3b)))
(k 0 0 0x0))))))
(br 159
(br 177
(br 171
(k 7 13 0x14c048a1b82ec8ceca8e439b35f043ef193d86a45009460f11f0d41a19804191f8868a4391bd8d3b2d0d1c3b238ce5a0083ea415c4390baa4a3079ce449d115a44eb4a5644dc843d838f6392f1140386a440739014706896b38382891199d1b)
(br 176
(k 7 12 0x3366c9e0aa285dc5228385d9937e84f05054bf5412e323e2de608a32019d99061013b050c19905d3c14d4010551435c405cbfdbcc1a3053c141da4051712533491d99a2e8ba5e2e83ac8a86a15450f)
(br 131
(k 7 11 0x5a31ec0a33531ec0a2db10439281704051706ed2636b8dd437f9d19042978852f7fc1670b9f80941e1ccea20941c5ded3cb9258d7557b0e44f55c102d4f5071b029eb8edbef14469821b07332d0bf829e0a1764458a1842bbae48871334d7f9d01)
(k 7 12 0x9e13ec4453d93cbce44893c8a320e4363fb17b4702e9e117346403d54cc1699a48dc4ba4a9bd928022a1980a0fe165e4c9a81bd30059afe4d91250a9099a668a81bbfb9362c2f268008fda4892ce53bf9125064660b46d9c141c4c164022a1e207d53c8ae6054dce607710142e02e09f801150be3fe0d05017044683fc1e0a2e0c852023700b1701919d215d))))
(br 173
(br 132
(k 8 12 0x30d8891ad537b054ddb0ac61c24575a448d6922baa6b218c761a63cdddc2f48d68178fe9e81e64e176100bb31cdc72c9154af9235aba9e3209a872217f2286ee1058c9b0860a9e9119611341a1b9c82c289ec0bf194505541a72c526e97235a2180b8721f78518721a7a6c0845f9ad7deb27c8fabe430fa430f22ba02015715fa1c8839c78c98c272fd0e45dc05ea29e0dd3f4658c190651c27a39786c278bc5444fd95591ad047af8ef970ea2349968632318423ea10e59968602245dd52087960259214b5d45)
(br 162
(k 7 12 0x27e1aa6fe39470a86e2f0a8a6299393414e617841630b4fe17bea982838989e0ff2242021501c157401ec4086841d4c1584208d85d22f0b1800a3b49b8424513c10b5a2978020063df4337f479177)
(k 8 14 0x1c005f6b54e0ad398f010d470b256a28c97854b3b480ac88041f97a7b4807ad35a99b8b8452508a0e19ad88a1a81f39b8bf88d07493325630715ba953026c958c93c56707b108b2208a4a05076303e6120805ed3307b14d0256305646b423a984565238958c1cdc27d8825b1025bf92b19992286ee0092c4f2f025633305610332f4501792a7b384a8a05a0e2505336306e070f50093c0705b1ad397b)))
(br 133
(br 197
(k 7 10 0x9f9a4a0199d5302a1a9d270f15d01ef606c0d35e88ca9d681e3352cf6190d03c1ccd35a9033937b04ac64e0799a1f96719a96352103c58c7c8f1a4e41b9c9791c013d8538dc787c071397e6928720f19d1977)
(k 8 12 0x8e8254812879d38d96b85771906647410f2b415a90190f9593bbe6854aea58a648d4803d446e45dd0413a986e126b2e722ee333a0a80a86832019d275d09c1e20882348cce9bbb878820a38780cbba188f5af6027932b4640798c90c8bb81e146bc347b104845d03cd0c641b3d83d4646a674ec001219d275d0279d5d56a98cd248f6e75a4a01e20f4a6693a829212248978a8a9675cc1284a321fcd277763))
(br 129
(k 6 8 0x7b5905404dc1cd880a2600415743c4136664a09a9bd8ba1e2c618cd727011ec1e29e0bc5c02d482f5a06c1585ec610f1533d)
(k 8 13 0xa03c6740571a7016dc1583c146c3f9e824abb44f58c1e4a2993a0d45c143ea42c87866a62c833072f0028e5482b880b6e01e2ce2899828dbba18b14714ca5cd2500f975927736a425176a6b18712e3feb24ee6bb8f84ebbe854c1c9bbb80e4dddec5bc068175502eab42bf206bfcac8f81ea983c941eb182599e3dcf55c2e07a88299d681ddaf34bc19b186ea609a6a9ea2f0f25132c425806a6749d0789521e4eb481e22ea75a40456cfd880da902fa93713cd2915)))))
(br 163
(br 173
(br 156
(br 117
(k 7 12 0xa9a0d710fc509d9b85127f9c4ec630f253913e124b8b454259b8fa1e9f250b012f20a998015bc3f8bca029242a5e6209cbe88e1622c0f7a1055c4bcc727602f4db787ae283c7203e10d3aada80a10b79cdf89d558b2507)
(k 7 12 0x24b4129982838026e1b8056e9c92820828829e321380a4ace1042aa7cff87986e3b3ff0dcf4041e7412a384b04858120e5a00506cbcdf41cb4319b859391f42c3c0f87a4cc604afd175ee318fb8392b389b59037470b08f1e144955455970703b51252f4f1926c5a06e8e160e51c45aa928382e7a6843951072f4f27cc5316847d7107053f79))
(br 171
(br 117
(k 8 12 0xa212f2411e43cb1a6c1e036f21206c141266a2048f9681cdd8388e5a16a040505f47901e521c66c84e44d9c9c41b67208fe149cbc83afb807e59f141c2f3369d7d1047a0253f5e5fd8c1c3141df403bec998c3c944f1540410a4cc68e1e87ccc7020e64cc64a3e1e45f73886cf3da0e3ce7a188b1c92a044c39d5c0f258854414218104ba717da897e5ea45e9821397f25333b)
(br 109
(k 6 8 0x941c0701dc471038dc187637128bacf720fa41b8ecf7b41dcf3a01f0f32d7d0dda41765e6ce41cfaf0f1)
(k 8 12 0x6ad23b0b43503c183e62c88e4384f79d7880a091457d4471f3300e4305ef0f1b09e0bdc8e051b2d7d0051b04e7b4802979e7d78788050071b092d7d01f39075f718a26df40d96bfb183839bf384bee1f38b06f31f9077d0f257900b5e2ec1c1e239d1febb6fd050f30a0957ec3cd3d06749703fcfed0a4ea6d023e60dcf6ec529c83c420e283f79021da0451c5ef5d828373ce284197e86ec38b5f20dcf38a4086e79c5cf1bfb13a8b2e9e716cd6406ebe829723c967467e28bee253d3185ea738bf6c63553b794f19)))
(br 186
(br 101
(k 7 12 0x4ba78678313de44f0d9bcd9e104b4343c47b2c80419dbde53ce4670d9e424e9d3decbcd1c2f0d85d1743d66c1e20968687b4f03c4b5fc2789fde7ee27a7a879bb078f69ede723c9ecbcc242d3c853aa96bd8a8662ab384f2f0bc62978d3a15360ec7fc3d55ec0e51d3c2f17bc381e591ed3d55e406fda1203d9c337b4f52d1b25)
(br 111
(k 8 13 0x4dafc83657afcdd87885a0b46eec1397ed21cce371eccc790fc6fbcbc33a783cf787cefcc4e3380f17d2fb9b2d1365a1961a8e0505bda144363fd1e3776970f69e5e7ee9e20f2c60a9b16d0e5e618dec05670f1ed3c0fccd968318c849390f25eac60b7619cbd50e5e6215ed3c3f07a36ce5b9ea082ce1e139689fe27b18c618d6ed6bfc3f06d9c7e6ec43f6cb8854f19851671ff7979fba7a82f670066c1261404517b4f304369b139365fe6086d7e69b954b968ce41054cef376de031a9968789f88f17e080b3a0143c5a36ce1043c514f1441b9b2d7b2f7)
(k 7 12 0x30414b27e20b389e051912f3a020ce4bc39c9780db38041b3f0f1010dd9cafb864390ee0c62dcd09fbc8284d3900ace363a4fa62f7dc82f4f1900a3eecef2037429ea2f7b2505f7234ee4b4f62a260040099bd828020b5fd9c099b83c6c02f3872f1a742dd887854f05ece1ef64a15f0ef627abc6457895bc3b55019d61)))
(k 8 13 0x10d0bb60a1621cfe40f3db07aa6ff9e0159c829a1e20b4244105014641768620fbcbd9c14fde405c08bc17a6f3c25ec1d82827dc829f8553a138d73e1c8021a150b0f10fc051fbc8304c11f999f093149a0047e67c143c53a42ba0ba4e17898583301710d8e7019d0830685327c109182020a162649d3407e6ca7ea632a085ecf9e1e219c04279df384dec2e859c4360b42e90acf3602122ec04143c40ecffd0667a05767a033a05e16261f82802979826ec0d81017b21001057b0871933a0825397380ce8cf4301b6f01067cf1b2d090f1a561))))
(br 177
(br 171
(k 6 9 0x1ff40f9841cd3a183b89d876370241c0705a6e073d1f25c761f08b3b2fbb8ab9495e5f700ae276c20200e7ad2039d872075f719)
(br 186
(k 8 13 0x148120fb38761f5d270361d090136785c513cec1d1f610b452049449c81288bb2e2a8989c2e9084a167a291f17e7e20dd087c1f6f1020a19c753d5417dd742fbae9fb8e8bb8a0d87412252dd7610107e4a134b8093fae6a887609144763e7a03b9b391f291ae6627fb386e17f59d3e7646b8ec04f40113102bfa1babc4279297fa7f84f493d51617b0c125148161f929b86b87ab1584ee141f4d8613d8103f2f2ab0a7b383b130fbc84e0dfb8a0a7e9713a8602ba320cdec1d27e3a0202fb9008ea182ae82d430a70d2d470933407dcb34b92d791315)
(br 131
(k 8 13 0x1a71419c742419c53f03a323e0f5447ef617414672eee8161e202d4cbfc0db38430ff8eae87e88f679501e2a65d1f012bcf604e123a0f86c12b2175650a2c9d9ec14fc4e84bbae205defa7990dcbb8a1b9bfcba2eee8e9c91a4e9b87880eb80e84b16140ea79d87c3f0aa9ece5d18ab22aa753c42aa94474ec64066a2863a00b2f1da98cd4415ec22d342fba686b88434d06e345d01b4f16b9db7a8363ffba014ccba1a72015bd5820a30a21cd9d8e8582bcf54f3d1a2e87443050b0f1017f)
(k 7 11 0xa6fe539e3c8f2723c9aa6829848f862bf886a1f4be8a983ef2321617df642fb8ec58351d007640f107e3201395925c68351d06403b20543f415d959017a9a8e8a8351d014b4d02a0a84815633f0f19f07c0818d3d10c964e3a3e020fd0c1e938e8271f5900f3e91d0119215d))))
(br 129
(k 7 12 0x18404012e801611424e125602c9eb45c92838e825377b14c06e7c24fe390700f8e87f1d0d0b271820b3eba1e220802d6cf8abc80a89c1c7409526b42602f11b2539617b13e4f0b9079f328ea0816d692805ad2ecf8abc9d8168788f63afe3d8a8e4109e4144c01f1d0b270740b3e1e20167de574038190b9f79ad29)
(br 125
(k 7 12 0x94764dec262767d740b5e53a24c7dec94073d8071d799fad3340969e2cf9a120177a4d1d06a3a0961e2351dd79f5d01fca00ddbc34b51c267c2abd8247b132507007e96bc8074fcc351cdc2c1f985a741b85e69389616815ed3a12d7c0567cd0b447057925ad630a11d5d6684b5d9d03c427ce3c81e00c29e53a138965f63cd08eae8047b50d0b1d3702c0a2d79ad9f29)
(k 7 12 0xfe390e45e26274f46e4e838173f5a27433c3c46ea207891cd7360f2d03a3ee0f4ea0be89d3d0058a720e44257ce1e5fc396ff458389d43373b007bca184ce40f0053321868bce4ac3647dce41c03af2068da19c82b1b6b375f777)))))
(br 173
(br 133
(br 111
(k 7 12 0x36650c79e4e33c3d7dc0d66c5e3e605cb45d8fafb81ae7bf9349c3417330ce661ae0c2d651f35f53f11cc351948b63b98d0650dad039681ebee11d1e70e07c993ad8bb3280e165a01c8f0e1065a0f9e4e067433905a0ecb9ebef1e01cbc244b46c0f351f30e706633300f4e2f8725)
(k 8 13 0x8e23978e74703fa1e4aaa00d65552f4e83a49d4c351c643f2fb80d15350254f07236440783454d47c0c6765a891d97f8d354711a69a441e6766a2a0e6c61c6643cd494cea40beea21e0387d3b917f1ce913b1397dce51c0faa88644f3a245f43e60397f74ff510cc389e1f34383c7c3d1cc3c33f4b19992bb807dd23f6631d36aa61a320c66607a2c3e60799bd92663195525037bfdaa381a3207ecc6669e7e0d874a49fc351c07f4cc360d91172dad0fc1787e3e61f86a18c92c0680f9d99d482e1f2115355d))
(br 115
(br 113
(k 7 10 0x730eddc4ebbe7a3420c9a1d1a3be7e280f33fb1d27f7422b415cc21cfed05dc67a81e7b3422191dcc10d0e7f682ee5ea00fec7e9fdecd09dc2082895cedd8c01e3c97a1e915a0a9d7301c8e9d1f53)
(k 8 13 0x351f023f487b2b786f476318c24c7d1c7d59603e716ca1cc7a0bfa43dde4c0963255105e1e0b998972fa118287974d848c18f2e4334713c65cbc39c3c94288fa92f0f3aaa3e035e5094e8091f3650d4943c0963a90b4304cc3e5c0be2c62c5b28269d60c98798219a8b192d687a20a0c9d275f4bef279e0853f151d90ffecbd21283cd823ecea08781f59721c9425e904b8282c6eece399755a1accc477353013b97311d440054fd2b4fcefd7bcbeb7247e9633f))
(k 8 12 0x10638da84f2601c661c0074f93f05618d13aee23c65873c7b0fc3e21f8c22f30541b1fc9f87aad9deec1404bd85392d68c2b60fc5f457257767012034256c3b29c9766b454b58c0760a30c3b1bd81218504208384c38159c288288496b186f9e1297b02429c96b42b92bb968ad2fd0567330a4b904c33095115a3ee0a2fa4aeeae04b0b3ac8787b47066ce1225d1e127b0253a4e8243dc661c184259c097b0271f4711c2ef79363f2f3a04f231e1232b23095ace061bb4fde30074fb2df4803a7cacb0b89f83f1f1190553)))
(br 177
(br 133
(k 8 14 0x4305c786afb8174b25b9016bee254704e1d09e3c340ef584f1e29832d2fe96433501aae0682535eb218b9683d5519e4e324686c06afba18432f06a382a478686ab48b89c6cb4241c354080a8ca192c6ca6816e602c3484d57dd7425835c4218c84a123f238380947025a79c07c3c03d357c950332cf09c4234f38154587afb869ad483f10d754399a8cb48409a8f81f4b07b16d943193b007690d73dfc1683c080d164651c172d392777)
(br 125
(k 5 9 0x5d053199801f6bee21355d0710d679ad4878e8016e44c1c2fba5807bdc848b92ff3335a9cd)
(k 8 14 0xc51ea9828a98a6b2ba6a1304f91dacb08288e13d466853d174f00eca1db983ec20f700b1314e283dc14309d87f5d12e3e7725d7594658fec7c28ae9db988b2502e16beec2a63a00e0b074863e595423b816c2763bf64ee77b0b48138f8386a531944ebeeba1f94c09ee434ec89d541c941303e0e4ebeec218435d93b17dc1dec8393bbe2ac82c898d2bb0a097d3ae3e2181c69a917dddcf42c92aa4ba77d90baa22ea58bee86e69e288133d3fb0a2e61ee2584aaa2a4342759971fcd19)))
(br 175
(br 133
(br 185
(k 6 10 0x3e4e5c8b82ec10d9ff86a0b068e717dc5c362d9a1ea2583f16694717409cbc59471904e3a5d351f6504313a38cce8fa1a81c7c7bad25)
(k 8 12 0x2b4120511d5d56f484f95fc58f9d81f2fd2b412738fe885d351757dc069791cffa48413d7d51eabff22c754b7e03f16afa8b9b80397b28bea2e6e8d696fc8405afe942513cdc0ea1978a95458dcc2e8c8511a8d232ba1f880f13fb03ec2d3e3212c6488d43a4351ccda91f0178cb49aae816c64351c158576a1a01a3e632d21646734d45a12424e1753c33849380913b38baa22e9f8b8129953c47869aa886a0d4564e12ce3f1f05b0d4703b0d471f1028b3b7713f6a2513e4fdaa39fd681a8f86a861aba034d147cb489d1c0563f121270d3509193d))
(k 8 13 0x5117dd5a1705117a228d6928510778b678ee8b282fbbbe882a18511446c6e4a261a21a59471648e4b81d96f2c35d18f9191cc3e47594668c8550b1dac928f80ebdb9862b9a78c80c82db8651b7b611648f90337ebeae604d449c1dea25e3214a0ee71b164e71b2f10071bddbf17772596905613b01eeb5fd1c4ab23d8e814a40945d84308c82802a18c82516f9fb5ee5b33174f3d3f))
(br 171
(k 8 13 0xe30bb5f739cf014052bcd00b4fc744a24a66c6104593343e57dce40f8eb287d3f12fb8823e64a1e18cd991190293317349687b054bf86a189121247663c651c488523afe81353b071a90e4ddcc528c9d849839c8513503c09e81919a56967252bee0690fd13fcfc545cc3dd28658c0b6bd5a43e3d85c04b1f55fb934f1f5110e961dc5a7c64f41eccd441edcd443ca4940743f9a5d4b1a4108f8e8b21f25059518f0fc09a868b49e886c649ac824e3c86b277b20fcf83940f08391fb3d06a563940afb908c82d670c82d2b032beed2423480d471963092745)
(k 7 11 0xa9631d05c8492b1e68c2051a81f1de2ac9f8cb1fb6680d471bd5564238692c0f5ab3cd413594d50ea4035a686909a8788159fc2b6540869aafbae8694716a4c2d0b4ac353347e6a59c03dda51c6a3200de8969592b183af341bce6a2d01a833be2563f61a07c383447ec64341f317695f7210945))))))))))))
(br 164
(br 147
(br 151
(br 169
(br 113
(k 8 11 0x6e0b431dc2eb201dbc10838874305d66343e6140b25eaa6e0743f4748ea1cbe3469014bfc0baa9780c1dece307b8d63f14b0b207d8687c909385b59058130503a39d7c430d598b0f98503a058b02e3a39c34142edca41706f2f5103dd0d1c349787b07470303c41203a384d513bc84e97b2f8721c4e04d0d7f3585948179a4121a167b07053d05e17d8c68b1438482e42d6d4c1729054d0152e2a8aa0a0606b4c269444d8765552f07a3)
(k 7 11 0xa36476b20591bb702c5b0a0aae522c85aae4e0ec7d4055f510e03075480abea1f211e1c0b6e072060f620f996402db9e8b858a3aa8a69a1c9d80a1e9fc47d405194fe23ea1f41402bffa3e5ec83b47076fe23b64e614af62238391f91dc28471f9175b07a37b))
(br 173
(br 113
(k 8 14 0x5fde72905273120439b392f04eb287090d4173c238543dc4708e1ee5e6ffe166c51a290a514591f302e3e65fa7ff6519e490919e1a1b08f3ff59392f5113908720346ab28709154062a17252b10b00ce41458b3ed402a985589b10b1fc7fd312f362d9788b629b9b500c4ce4bd340d9547c470927f67e211d5785738a21ce36a2d5fc7d421b18d01417a7d8a51ecb9e01a8e5e0351c0c03973907)
(k 8 14 0x9b9e052763e108b9c9a803869c819780ece5441ca8869a805c34e4ff40700e1a72de068e05bb5076f10849622d8e7cb0796c1c01d3ec3ddc0b8ff81f1ff07c7d5fc4048780f0726e7a7d81f0f1c81fb0b03a34729a3b5b1f36510a5e2d828242db2b78bb3ff87cd94cf4fb24ca68d5b589fe9084745112473b072ca0e2273d3ec7d41d30eca5e47cb00e4f41d1c3d899309e8e29d1cbcc124362a2f602c3c031f89fd88e4e0f8aa2da68b8aa026fc1e1cad8382f7adeca077625aa223a359e4fb2d9083b289992c172d11c96170503c1369ed4260739032915))
(br 133
(br 185
(br 110
(k 7 12 0xb04ebeae722d4cbf2b1d39c0767fa060f10fb1b9781387d9582e86da9cf16a63aca1d6d20dcfe1f657ce1ad48a81fc3dbcc3c624043b74e696687d81abff581783e7adfc3ec0a9990f382b45819a7b50d0a26a66cd7739)
(k 8 12 0x3554430e5ae0a91c3cc870690eb25e0725e4e86422254c2c641aa56137543c9c0b25e574fce07e2d4d948f01b1e4e0422ba70de7390303413ddb9ca62b0ee2b0879d443c740d117b607db3c9dce5e13765ce07938bfcf2fe2d4c75940e8f5b2a21737467a1ea8b2190f8cf668ea8c79380f9657dbfc3482d165e4705c3e0b87cfe42123d3973d61afe2be73903eccf0bf559417ea9c82b0b0843f9c0fa91535))
(br 189
(k 6 9 0x298724ea20e49c752c2047cfc871d03054ee0fc34075462dcd4c1d49872930e6d434078ee681d409f80eac87eb641d0f65cf2735)
(k 8 12 0xf09276504e6502b7a9fe960a62e198fa7f9a9ed4411d4c4e1a033d9f807c3ec35ffc7b3f0bd4445b483485ef7121fa8b51770ac7e24e32074540ad452489237847a32ee1590f1a0bcbc73c0f9bff8430fc97b8bd445c145a2ca327a0745c23cdd1c17a88e8cb9a981aa8ac8431f30a848352f72491c5c2c95817daa18f982ed20fea6cfb37a97c3807d7453eda41a2b2471fb8f0432f1fb1d392041b9787d8c5b51942ff391fb1f92b0d192721)))
(br 129
(k 8 13 0x43d48031f01410a1a78ca98050f16938158101d0b2f30718b05b98f80b05615301e59169a815d086a1c0c590b21db7610741bb7572dc54149cec3503c3e3a0f8b10ac342c130f150303c323d00c0fb1f89c81f6570fb70218fb9c8583aef09878a82808714e40c07818721903c0c364c169ae78330e0e34d2fd50f79c4d0cbb2779e1864c5cee973ab8a720a87829380799b3cb26a03a90321f0651c3aca09c4809dbb0861b719055329)
(k 7 13 0x12dcc7416e1e3a1f267de9380f1458c80f1434b08b07a89a87f390e272861a9ffd7639a895a58e87f2eb0788eb0d11d0c21af83b7696720a0cb261c5f4fc417c3d69c342c2b958787d0ffeaaef5f2b4b030d4234b01e6a0d4ad2c7407520280f93907f0fb390721f6567e2960721a3a690964319096563a0a421c61f31d0f90061f603ec0cbc0313b70f0099ca5db8439f5172d272915)))))
(br 116
(br 145
(br 118
(k 8 13 0x20ab8aece1b7446428746e4b9193bef20c610c938ec01ab864f4fec37b99ceee338c203cbcd5dbc778e96d552f1907a31040e5bc1ca4ee06f949b92cb0c181a49eba219076d2982f067a2c55c5cb0ac83629dc8c9d857733b80781fdefe365282d34dd3907a3850171adbca41c61531cc4d368614fb0f07a309a5ee7033426f28433d20e731342f170fe853b581e2b65071b612703203078fa1ea0e2b852725a0a41c6127bb77b7)
(br 160
(k 8 11 0x2cec10684ec426e05a37b23d87232ca1195236170f762ae06d5464f41db40e686240f8d9841fd546e4c1ea1daa22d1b2ccbce41ddc01ee47e3e1447dcc00755b9492cc2b08a91f02ee619cb4aa3f07573d830324219d24320e3b18407190cede733d1d9fd82b1cc19524206dbc2e06dbfd541c7c449c872d63b06c0dd9df887207a8dd3ec155968403c5b32f521c1b2d4f307b727)
(br 90
(k 8 12 0x28d86e42709e20f46ce0dddc265341cef469e05c07433700e4e2641e8d355454a6821aaeaad4dc4c8789ada0f0e3382eaab905cfc0c03d19ec53850a3850baaa7899e2d05c3f943551553c43d855bfd02eaa9f30bab1ea6e0a4830bb0ea8aa4d071fd1462e038a30b03b396e9c490e1366d55855b8b906019994d07a34f052da537b6b03f060b865dc67bb8d31fc93c7b41e8c419ec6c147de7e0e3be0d46c37213a8d9cb40ee1f6078f14f303f83138fe86ff1fd077f0dd0c0a60d470a03f5466d854f107c4e30d1829076d1fd4d8719c173f1069a07b90339)
(k 7 10 0x3b771df3c0fa481d327706ab24e5639c3d415f39b9354c07e83e214d3534f9c0f56986afa13a69c87213b48ac1c05c1c476e0b8a22159356beb39ce60eda456ee270990783052f6ef6205b9d4c6aa98aa16099554d2654e1eada0e1b86d077f51991b584317da593c4478381b03e7ed00c5f616f590c59033a606362dc0cb31f4e138c55916bb887076ddd39d1))))
(br 169
(br 113
(k 6 9 0xf60e5186c144081f18f601cbe8ca3030178fd83d1828f9810e2e5ea2433d0216d56cb16b072fa34f009977b0ee7205291384d09a359)
(k 8 12 0x15c050b05f0e0d82a1802839489cb4438381983884bdac033a17f1cc2836ae0e0b460b802a1a0805290f985057332ed3f50ba235e16c4f4178380b4bd41e0405da41c257e405e1f65237770525a0e725e8a441a11381e22b770b41c16dc210d92907390b57f10f1e720e12006ae03eefe5f0a0e0b46ce2c803e32147cd040bcccb10343ab9e81601c26a68c073b8ee162de4399839dcbce434a4c1c4c9a4579307336b297b))
(br 173
(br 163
(k 8 14 0xa858289c8cbb852892ecbc0b090060902858a59c2159c3e17ce153cbc3bc3cd0414fc34cd3854f2f19210929f6e9054d7da1fdbc1fe0a82aaa2e614ce150c829fb8520c82832aade61f80a3226bf82abda692dae28a54dcf0bc07c2a3fc056ff2187e5a3602a461f9bb02c3f2af32f03faaa3e9b320c827bfb7fa788ae190653d48f02fc5ef194f13f72843f49049af7b91f8cb78b9c5293907)
(k 8 11 0x196142eca4cb0ace09aaabe23224b64215f10b9e98f084e70a7e1957c46401c780a34e3fd165e33269e148c244f590e1205670830a42a482cee33c96a400a0ea9efa10179f9dcc2b99fa78521cc2d522915153d228ab9859c290a55c1c81cbc77dc82a1d8450a7a8a43e6095bdfd4570973c1c878a7b9f8b99f99878a235a247cc0290b399e006165ed639c4806dfeed8414fc0f101814095919e5e054f1953))
(k 8 14 0x5959878424ca241cef621de2433ecddc197325530640707caca40c81c9453622a13ca11241c945362138173302f43194f3d0c376029994a99f83e3087a1f33535893c0b309df622a9442aa185e682fb9043979f89ea882f34c2cfed0d3c05125a437a5c4d849ab280a356edc8556893e69c6add3fbc50777f920624e43bdbecfed540daa829d86a3eb2325e82bb285b322e4b6846614834cbee4b687bcac052ceb92f154cc6997f79683d88196907816b483d541c10d569c551550cd4ac07c50dd69b35a9cd1583))))
(br 186
(br 171
(br 145
(k 8 12 0x3a863291e461f194922e19e464a1c97d1a781d1b1a412a049f155409c6d547c075446c0dcfed9d563c2a9b8e42c9ce886e5e06b741c8bc3676a2551d43190560d9c948e90eb283a721cc4a18460dcb8c53fb03d95541c94dd8fbd81c92d18a33fb2288b664b93ecbd40c8e856812fd949725e3c4e7a74e3c09b6fafd1fb92cb807be9282f02aa3e06438170d2f0745a21476ec6c1fd168a5390a6fd6ec1b554305)
(k 8 13 0x2895b141f3f1cd2242890c3fb27362315660c0cb643eafc94a73c195bce425cf0e419cfc54f09ea26514432f49053c7d1c99b38787a20b798a521e8d949be8f4721e049763ee920e2b38721266d3c9720e28cd8d183d1bd75c279e97a5d0c1ea0878b1779e8876e5a19081b15703ff3d25f64e4a4364e4a47a0bead22e348c8a5950c033023f27a12f6da048471704a18193d06e979ca194828b747e45cfc417d97b0698336848a4a2172d078721445147930f0b32f390e4231269f67a27bf25cfa345))
(br 111
(br 169
(k 7 11 0x2dcb7a1411c76e4e38edc16abd89e88f3907a736210bc6aff2f4bda90a0ccbdc6cae0b46068b42e1a564420ea5fc65a170061eae4e5d8e557f978b63f36b468a0fc99405b4a5c0d81a08a72f14bab9e89712fcabe2b625ed40bb2046b69b0146c7e4179a081bed1bd80691c0aca3d0b114a2d721e5c8497a319)
(k 8 11 0x1d430195906b7a388e8f03e7a25e5a420673c9e338653f1b519d72bbcf4508a3e61173df4bb06c14bb0288b9ecace1e72841bb7d26d0e051900f628d8fc82d412167b1a32c407ec9c24c2b15a5642899e8ec59a321de5b6211e68a81383486ea01a5eaded28e3a84ee60bd51c3415c9dd4d25e5a0682d0b63e40d5f32fb31470e231b21f20fe63e4375f3b32f4d1470e234f308c1f0d1363fa0d2f43b94583))
(br 101
(br 179
(k 7 11 0x2a876ac590df20d8e9c88f2b250921fb7c8fdb34b30356559962a22a38114347ecea8e72046df5fa06e7e4fdc1b2f72501a7e15686ae043c0c0423a0db7cd58fd906a3006b7a3954851455ab590629fdc786e5c1d55cd19)
(k 7 10 0x148ebf95712148a82fe9fd96c3dcdf09e8ec945907e2a1e0f494b91fc0d58865cd597239d5b7a78453f045bf52b3987b621661198313c4f3913d1c2a2789e721509b934f13c4f73ab00d14973c0540eec854f11c1fdacbd83fa2ae9a782f73fb23814ddbd8a81cdd88597b0463fa2a9791c07f554bdbd3c3e955bc0fc347ece9b139e4d1c2a8591c33aaab8bbb16f15030fa3))
(br 131
(k 7 12 0x1d843ac82878b70ec206ddbe41ee9f2b2167145c141a4cb6f42348891d02869dd71aa9fde298a158fd9d8cd58179fd83c16766141d07564eeac1406e33d798ec9f1564660c190c5ef051ba175282e7d5807e83df560a7b0fa3)
(k 8 13 0x23d180d81b7f4f326c3b6bd81a0b97d9de1fccfc9071ee5e28cbec153681f465efee099a30f251b4bd340ce4a570a87d1e9818035fcd6da3a51b3c22c1b4806aca3835d5eb8ca423ada3204badb783a42ca68b5b6bd8193689b465e9e86146de06208b52f214168d3c26a268c15e8c170d05d64bd02068a0195560c3d5c0c541bd55640caaa516f037760c056d1b41a43595149d0c112df8a730deaad20e9648943b18306f55651aeca3a3e86f0d55056d0b0556798fd8b56d652f09f62018061eaa16d05a3195d)))))
(br 179
(br 131
(br 145
(k 8 11 0xe9c81bc78ebadb83ab2b16dd462e39c6d0426cfed2c07b978d9368e0351c207fdf3ec1df79497c381bd5739d5545910e3e7e20ac3dce33a596de84595b912e33fbc521c1b9782b2f738deaa24ec74644091d640d0d8c81f61357c4acee1dce41fd7565072fe0c837dea561df8c594fd38c659686dc13e5ba72b201e7c6720d1901f62597a9dba7207dbadbe28431d03ebe42b07f4431dd544ac98a2b1901e1ee92762681fce3bb3c7d0f39a305)
(k 6 10 0x6cac2b39c5590870939c654e8c0788565e320ad3e41416edf20f7086fea54703dd5d64143c05f46179dac8c81d3b05533f))
(br 126
(k 8 12 0x59518295b8e8a81f014648403067afa87c9a8e80fe79a815643c4390a8d4cfc1ac08ae0a0a10f7590fd081591d4740fb050f721518cb68ea44a8c0ac75d4850c752b81f0d6f1065f5d869184859017f95b2acea9783c40c0d0328685c3ec6e5f6a4487881e32a68fe5689754b0321f6935a88fa3cf18b762f084a90cb2886fe1faea0ef3f74224bfd640fb75069650f5fc3ec3477cf4f33545)
(br 171
(br 145
(k 7 12 0x2cdbab81822aca895cd4393497ea03fe7c57e373fbc533c892b3b5185e3396407ee78ac74d514640e9a82b1d01a5e1d8eb283fb3451564750428b663a720968a73123219d5ca30e59e2bc51905430c51d05fa62b86ac85f1dcd191039e0e57cac0c11476ec03634c5cf4f359351f)
(k 8 13 0x6a87ee2ac82bc506b8ab39aa31647a38c242b2ca1db84232da01844878b74679b59afee66d7aa8ac9a8d207f9c876b21643a069651c69ac979c9530242a3190ac0b9a8d306978c9c82b0325e7326698943102060847ec645d829cf59354f31020634564666c7cc50c5833687ea58b41f21518c50fc5a60c8d065a484da9e60f7442e5d9778a108fd8f99a68ac8d242a3199b021c536e883aa583a59350fd19e30945))
(k 7 11 0xb432a303c6f692117e1e5f865a60d1418a314d4ea961fb9a3218a690fd1243e0c4b1d78c490ea0b869a8ccd90a28b25087d97e1701e1f6ae8a074034fef15643f41643dc8baa4232da560774a3a0bc640ec1fa3a8a6aca35465ac1ae686a8a2a0d50e668a878463a84b9e6a8a21cbc25233ad58f8350563f6ea42115a41a9d5143e0cb716464269181a6a75456d09a9))))
(br 102
(k 8 13 0xe7518592f369587a0190907aa0d30646e3520287c197b03e6ac3fe287e0c2979c3c1f4179c1e2a746c20527e3883e8c1deab6d4976028f6527e0b276b919ab0a5e7532941e252f387d1b0ad83a3354624da7333c21b748dbf4a50a48f541a95aac10cec28a1b5d5a9b8d483a0734efea933014411d430ee0c2899e59017bc66c68c208b21d19376d07b7f29519aa0ec646ecf398f064398c8e819374717d9e0a863a43ca23f56ee03b00a563aa6330600a66590f0654e8c0a2e212f3a98c904519c8862be705ab61a1)
(k 8 13 0xe60641f3f3d148090346b4d3d148b80b4d048cb685ab8805db426d42d4c1e06c6d1d48225541d8e8683b1d4d19ab0121e0484d177389b12fea953a3610a945588053f09a1ea0f10179c55d7a8bdc3f55b7d2b087eab7302a17521f460780a14a8c640784a2ae85184a6902760b2f6ead752da0149a6fb01c1801a2c1b9826b5c66c43aeb8ea568a0783f0fa5a30128a46d28032f0969aea56daba09a16e70fe968c02a6a0ead840f0461fa0ca121e9ad3015655c8781c187a0fb10e75094d6da99957))))))
(br 137
(br 175
(br 114
(k 8 13 0x8cce2ec947ccb28c9c241448cc5430933e684375c48270f75d889862f12ee9d364a1388b418f49b21cb4909010196f53ff0bc89042127e25fa03e4212029247e80f8a8e283f2e32fc84ac1543544c4bf5ac6d17e97f428cda4e48da11826360f104da6f0e185eed38bef16f31b5ae66f099b42108112fde1496f95f802c2586a7e71f10dd15901b77e908d644707aefd23ff2a745440103fa2024649c3484550327ff96c92a43e2551ad7acb0dd10b08c0d66847afa228e49dcbf27c31d)
(br 103
(k 8 13 0x409763e2dd1301fd27ca1a1c242ff130f11870219b7d844b7f90c4c7c401feb6937f16f951f38f61d0263fa5de88891a538bfca3990f8a68239e121e2362049a2628826c28d8982f740943d74ca31b1acdf9d5401c0861193da388e0911c0c1e23fa0dc243730c87b66b812034ae29f20da88294bfd4ed606e3f21f668eba184f3869ce0686d442aeda242a86f38c9ec065e006bfb1fa10adea7fe49cb00623a15bd4ffc6b84a49991e40c281ffddeb848296d7bd123)
(br 169
(k 5 7 0xcc33877b11c3a0163f3a227870900d6b0b0d66f12f37b01)
(br 70
(k 6 10 0x19d9a1341e3760be1a1bbb2381621f3aa8e8c8c5516182c1875c34191b118e80b1ea8cfec8e068bd7c2700bd10d5b2683c6ee1c242a57dc546c304c5f7fd196c99f33a426235f11fb0b03)
(k 8 15 0x6185ed10bda34e51a7a8fb83ec873d80cbdc5d8481a070a3461dce0f1179c643dd8043410f75c40dc84779d54640fe83a360d17c38090d016100ca7005542161c24871930c0c35c4498cb379c1d0f101d4d08613551b0c2021d049012ee1c84244943bd8bbe9030d7128c308bcc44040661a0242623580fb19211d0f1738cf3d21c4c5d84c0cbc471ee1c061a7380626aa163f65ea06c241b0c84c04187b6e21a0b032fd)))))
(br 151
(br 112
(k 8 14 0x2f75db437019b737390326e232b0bf6a389582e1b214241c440decc17bd6d06aa717ad9b4cbd04be835d3d98bd0f51523f62f43d4ac3f41752be97faf8885868520be2a52bd2a4079302a5316d6da0525fad60357cccd9b90de6a2e22b201b93076b0134971b58232aa4998880e237762232eef63b8a40b848234908c2b3517c709b069a8b8ade8351527c303ba5350044f5a4357dc4231aa683be15c8234d5e8b88e0445cf5242c3938526491107a3)
(br 109
(k 7 11 0x10c43099ed54249380343f45c444e77192a47717b8e2e5fe0c81faaf363b9864e10cb21fa229230ddd96766abe10c44090ae22aa1b7b3318e8f432ec6d6f543848222387fc76eef60292b4fd6f515f7411933523)
(k 8 11 0x19609f2c5427344557cec112304e2150c44ac179721a866e1208622be05e22866e321464605e2207893afa4848511780fef688aa9982226d191bdc39862701d4287e90b72bb43110a71d8f8a140add91a18982b8db2c740443f45c058ba6cc31b2b196d11d3b5f0118b05a180593596f70c8cd73437098d40dd942430d7c34d6f4072f4ac6e0d63e66a7b3b6d0ec3317e944769346009d9b91fb0462e3d99f0806e5ee13a23f2216e765ac1ffdbc7f903f5fff459404af867c22174594bf47b3b491159)))
(br 169
(k 8 14 0x17a098bd356f5d717a165e17cd4bd0920c049183852693644454888a62dac45b5816237ab2007ecdab9aaf8d75723012b036850ffc8d6405986bf9235ac9a8178d998d6b2f65e809d80905c0be5fe5e2f92d2b235c4e127b013701c268d45faa099c8721fa2dd1cbe42dc85f65a411548460b9ac58292b2e41f65ac2be481f31b772a40e038d824354d6b7b01e8c230223a09cac2415de8a9a840b495902b91a415bd559307c320c05d5455340d71f9936505f261f62e0543dc3517c9bd0111f96ca947dc1bfc7e4444d07936b0b03)
(br 171
(k 7 11 0x138b618c22f30257b0f5184bce6c1a92958c207cbdc0b48080dbdb381e8cd183da37b03057bb7b00781c33d81999020d66d03de15a1806eed7c65841f37b01001ab864e70c176370a15a1536be32c23a22074d406cac7f604cafac3b1d355102325044b7012fc0818aebb158a13b1d35c3cd)
(br 173
(k 7 11 0x460557c8ebb066e40c3ff30803710bc1a73361ea30817232e40c0bd7c0cce6c0d40c5c663e25e6007764602524065f3203676720b19e4667832761ae3020814909335d85db49adc41981e2d22fd19c33733602c3f605256413f187dcf04e6a9b6a35a4c7a4d710fa4a4d390e4db1643f77227bb0f50a90f71717233b5172b233719b5d97986b0b810311)
(k 8 13 0xd91fb49830033517bd04e860b86b7b87ae0ac9c27510ac4e86047723383c3690130c6cb5ee41d82d444d436b06a1aa8c58d21602ebe03cc81e1a4c18e70563b35518b0acd216025a3ae490a4652f30064c5f0ef73443af801490902ebe6a037271d191ae12350121046021ac0eb5ec8bf179a05d7c04d41daf837271d19003b23709cac1980a484a1801170cd00ecdc80792d205c0c01e040ccc1700e073400cbf60405270c3301daf938c83727091d6111))))))
(br 145
(br 127
(br 116
(br 102
(k 7 10 0x660e2ec1ca5523e2982b2923039ce2c83888b95714572522e40c9ce744351ba66030707d430d441d3cc8e042bf394c0601ee3eaae460a00f512303d480ed5dcc3de0c07bab85c031911c7)
(k 8 12 0x648c94c03fa86561fa460ae7f68168bdae40c533b8119e9b85c83f688357a71181d9e58439c96c44191bef9dc175cc1853890930702c7cb0a639d10af1c1cd5e0e047b20ceeae37d0ceeb91f06e43551a8c88d3b8815c0f85cc2ed569c6f138cf512ab9919b8731100a3200e3dcc05297714e064e736e044cc538b4454c0188b74e4553d85372044ec08e88154f7402d4805a114ecc469c2c1569cdc08aa99808e3aa8140c1c0c8888517eb354d))
(br 101
(k 8 13 0xdc081b0311b9490fec4f51730278e4f47b498307052460c9a342361bc0c320eaf11df05c5c892b62236af53073021d0e5c2811cedc1c949283999bd86481031b0708c550e8cd7bb83603aeb1e0941d54815b9524a469e05a360e1246c2841d3744a53fb1100f6e038dc08450de9c1c1b2339c47aa5488f5383b9cb9236f0d8fc928184a6fd17e84bce750940fb03657061294e18452924889ca58d103abe1a7212f38eeea0373fb438f2dd54671b071927)
(br 166
(k 8 12 0x290c833ba3d9442e17cac5f1d191b05c014e5dc66bc0f6529306775701415868190d395f0446c02b281b1939b7271926a4f0226a3b81ab8a20315ea26a52114e411352040c17d14e4b70327e88129ca28129ca29a96e9ea24e046cce913928257729839dbb293df82203bb8811b12c949ce408ef94d34663c110b67707ba13b835706a765309e7706a2e62bcd42ef7def44115271c258ebbab86a2e52660d21728c1b986f81db9ec5b11290453911276f)
(br 171
(k 7 13 0x5087cbd812e4bd9dab8649a9da8b9817eb0f6ae171d290640d9a8141d028cd782e06c74289c828c8382215c03ee7c4fec640e8cf08236672be278551d028cdb83b050646e22364e862bcd41d5bab8ae525b812a29a88a255ba7a8938139c97a95e10ce41c074906e0ee6219adde2094ed8a1ae9c467c41d92df84a6e4e7f60d8ea6e038967527391d198f)
(k 7 11 0x961a9423d835706f355f0d8360e2e09a5507c702283d0e885f7c64148d92c124ec155c5b948b8396b06c6e1fd6849289393b08a720e06baa561aa2a68c9383dc18534b51730c7994b2912c5c06774a2991b00a475e0148c6b142ca6b0773e20fcb7d82a6ba938c7190367675050743a9)))))
(br 117
(br 101
(k 8 13 0x927f62242ce880e1c93c56c44968fa8039096959988a49f83da905ca43d0941283b983e6a43c2f30fd93c1e03f2f073944a4c18bb3d073d13d330520e2c85266262e07cd6e6e0e4b4ac3c477c02eb62236045242f5e4384d73890cc1fb1711135320c8321072538605b6f253d07dc920957f44f1cef9ec183d880607ef8409c34e16db97eb7e843705e5a7366260934ee21b07811df03c56ca6e0252d2f9708f7572d1b390777)
(br 116
(br 113
(k 5 7 0x6c2f870114d530da818537550ae01c6f44813706b6d2f4d5503)
(k 8 14 0x2f334d0da226e5d8cc06ed25eb0aaa36066467e09b66221369dad540c1baaac84195e882d4ac3ebbe235ea419071200dbecde302bea0aa6e46649dc2fdf036512424c1e88eeca1351e656388fa88c28ee26888ee136146e23d61dcdca7259ce88065e522c60c00e1e1f2d158c0b69a20a77f2444f55ce70d40226cd5642aafc90e40aaf68811a56edaaa5e6f0a05eaebea15c282b5fb2baa4f41101cac08f68bcdca41de277d24cc0d96b3817afd94aa41ab46241aef8889b36aa97c2a98b8550dc8c1b11e8b5807b44879c1ac2a9c480791d48a91b6d8141))
(br 96
(k 7 12 0xa983594b69c83957a817d16f92983056e61ada4dc2b4d01c3c414c8041e8686e475ea63586b23af13664709346ee6028781b3d26b583b686b232b8526b1783a90735e0700e7a24ada3cc52ae1e924856b190642d2b06fbe52052df8f94d15cfc85238dad8b88814a38b842948646e840cb8819599c4e468876ccdedc0b43a6f6614873a21d711b0777)
(k 8 12 0x2b1b65c190477044116d4d03523178373164ea0306d048937cac4da9a0757f4377448cd1176f983290448206c2ea639036689fc282eaf06e601bed1a8ff836df22e1bb32af4b3f98b34bb5390390d67e332bfa11b7ce8c1948363d2bc6b831e9186d3d01c2357c18c911df7357205323683abc5c1b07b02465301a36810d13d076b6d41a903b5eadf164bea0e04a767392094920e2e036af420d6226e25d5c1b173907297733))))
(br 112
(br 116
(br 192
(k 8 12 0x11e3f623cbd7440a07c7f4672a855c3073a65a378e0b46c0bda0e0b9d15511154140a3710f52e6d55444a90fe88f03d543d4bd71c05aa93e4141c0322911b9344b46c2d8f39a7069851710a148b9fc8c86b3285b98ae0a6145c36ea8c888ae4f0a7ef27c38c81ee2f9c28b838ae4f28d9cb436d0ad413c19c807cc7bead4817c5518380cc7993832b613958ef438c9488dc847b3ae49c54b3ae40785a321cbf62fd1078a639e8730ba385173f2f)
(br 177
(k 7 11 0x7d8e5990bedc41c0bcaf9ca729e64e202e7e5e5615d1f421fe0e5ea00a0b2fbed1325f646206640b0506d022fb39a7172778730a2e7e5e0d8392fb05f683646014998107058362bc79cd397228ee4ef28e145cfcbdfdc2fb11e0fda0aa0e374e00785173f2f2f5b30a71b8f11784605cfcbdac124fc7c2e222e47c1b71c7d3)
(br 187
(k 7 12 0x248382314e0dbb455a75fb077f7b308f07b32f5812cc0fea918518fa4aa4ae0f8e1f8ae0f7410515c02c2921855b8baa90a038171103be815be9ce9dbdc80ff4c8382987c892225fa31cf407a385173f2f)
(br 197
(k 8 13 0xe710326ef265b41c17df68ae9ba7118ce0b9f978361545f61b07ed118c70706e040d83828ae734e05c1b195505cfcbdfdecc4787f82781037a2c911a7007f838daaf38ae07d8326a87a83aa82e7e5e17d806e3c63c1fb4550370b755541c6e9c10b3805c28b9f8160d83aa97d997a81b423ce5eaaa670465f67e08f4441051b007191b05c0f719210873ffc28b9f97be84600e36da0d939c853e886e5c173f11077a091e5a360e00e5ea391be709e7e478e0859c173f2fd3)
(k 8 11 0xda2316108715f3070f50ab020d8afb45563f380f7190b885173f2f2f5102460882e7e2dd3e4b4bca72045e408fd085e1f0f907eda810bcb445fdc47838c76d40d38ae190b8fc572d2f2f5b3046710f51c62c3882d2f390f51c471070ff021c71fb0bc21c7a18b8f10567e1c6e4173f1139c1c6d57e5da0f8e9f7a6154bec1579f1c0bd1ed0d12fd94a147f48c09ce6dc3616e2eda1fca7aa885173f2f7d)))))
(br 101
(br 186
(br 102
(k 7 11 0x8fed29c3dc036857e586835703a2226e387d27815f101e1d1120e043307907638e1f20bdc7f45a1d03c4e06f287f4d12f5c726c3a07b620f7f93b54f065a4a295242e43cbed064e1ffcabda09d627e299a73d816f0a10f2503f1c0f77c37275509d0605ccd309f2d36ff6184dd32d5f105a0f0045b1e3a617ad985a9b4e1b8d32dd102d0f7d308fb3272f5810d39)
(k 8 12 0x1a3b63c1a5ea0ef4fb76879c7834ab4e09cf4818309b0607e93070225b90771397a8272f51ce3869a61397e96413afaa5cbd63c3cc042060dfdc47e387f48f254d17d8232512e1e6b9a731c1f6fa73605187dc919281f6e25e3c0ddbe71c37cd08566f021a5ea0060413d43ce0c810f2fd07f6e483d100f7d32ae389bd33b954943d04e9f6b7027fa0550f250fc451452e9c09bd380687f97aa1c5ee0bdca7b9253441e373f7f72fb6f))
(k 8 12 0xb5f2689a231f79c4473c180f72fd14e6a51af9987f7722299570fef6626e18639f998577215829394dc35b1bfa21260dbe6620caee4ee1e89b4e23a90b9392903581331fb986a9b8742362983bcde938e53061078e8149a903a0ed99bbb8082b39418eb526a8943ad084a5203ed7cace70c5b67892570d95819251095c6be38798e72510e885cf45283cc5fa548b909ce39250f05607d39c81fda13500fa1a5754d1127))
(br 91
(k 8 14 0xab9485ca30f0360f060682381099236fb47a700f07832f05c410f05e0c40b69bc4083b99e97d8221cc3e4220bc1e8c3c519185e0c1030a5f62f6f3bdb40bed041dccf5fdc4cba84cb99eb88990f50701b3dc90410fbf078f100e1e03c1cf5bdf4cc93243d06008eae60b95dbc3585b69eaf8d1a11b41c03c6dca0b8fe8387e172fc7088172f254da90022e0389e4a81a300e4f92931e8c0e9b4041c8d9da8d0435174dc3)
(k 7 11 0x73d186a7f7698815b5f1705f91928387e6252b1ceae724e209d451f4ed82d868d68e9402868d45d340581e8c0e4955c2517ce7449c5b0441c079f701d353af4ed87f61d07ea320838fe947d3b21aacc20a9d08221ad1add2a680eb6c4652ae006942f17e7dd3e464b77196e1e6228e8016508ab88a15c98bfc62ccfec3cc751d1927078006cc6c1c117440157392783778f))))
(br 107
(br 192
(br 116
(k 7 11 0x140df1d546705070c7c30c25a22e208b54bea0d8153c59c0a56c44050b53dd02b328884e51c2a48662adc94f59a89f21587c4dd6f8f5a7880f8c7b861db24a78b384c8feea83e216a6045b4de1c1875430ea82d3c436a6195b4dd5420e14ac2b0ac0b1ce79906270fd4f16706da93d374f2f)
(br 131
(k 7 11 0xee1aa814c702f50b671baa8141c138e8b76393a784e09c744724c92980211274b0aabe60449d7c15d4c703a29b89d70c1271d9cea0eaa1869e21663845c4c708baa5817c449dd417740aa0e6675c709fac09d0c746453050d10e278aacd84e3a0e83aa60feaa3a87ba987c85f870dca6aa23922f814c7445464e9e22f8d828750be7e63e4ea34f2f)
(k 7 11 0x10611731d482520026bd63382d194600aa83682029015b57f58b63a6aa9330753231e8d6c0d070270d1d0371c1b83978074286a093ea41141ca41b2b8a4d41b37c1c3ab68ac8a1d5bc4a6451d271911431d451852a927c70d04eea0a30e55072f4f029068d839683a11351f)))
(br 182
(br 116
(k 7 10 0x18eaa2dd2cb7555f9023a215e382c2072d54551b07ed07f8a1b4fcf4196297ff0392f5112fd972103e23e1b4f46dc5853f870a442a7890a525ea13e7546c4f11b4a6dcb707c7c420484f421c585cb552f)
(k 8 11 0x11abc1b0741a906d410d0bebc07e383802074344e06e3c41cb406a385f01068e8bc65dc0d8396e1b270924e356cc1fe14d78839688a18270704eee0aa5e4ab7074f04097b8d83968f847011783a004750c13e28441d542b1b0ea0a2ef5e272fc54f14a833b8682b835b06c1c06db98a0d88a49396825530eaa67e60362adb97a98be00eaa5f6eee1f21686c1383aa85f8700f9bf507552f11c961))
(br 177
(k 8 12 0x104b478600d4998118461fa3fad3a94315e5ecb08cbf54979280bc31c41fad3a95f1f17c51b3aa8511f2f6100e2146c0e22860e7851b071f0075518fda37ce03ee8070927edf266530d612d0464a118d80baf0ac9d7c05e1aa45f2b29b082846eca18450d884291f2777005ef290161b28d5dcc19ec954a56c0d82d78148e8143ec02a49593e19a82f210bcfc4307b814b2360d86a3f0d9582a8ff9a811d1639530236e2660bc5e3a6028da98920c2725ea420bce4fc2b3750e05071b6713)
(k 7 14 0x475e1b27d483a03a78555b02be9845d30d3f0dad81cb4440d9a81ddd0c049229fe9a94aa49c551524e820d96838f853b70aab7751104f8aa34f16e863ad9d2c5ba9aa825e70cf8e0e365a29827b77505610d40707e8fe81597a7e98921a93c0a56726380eaa870820ee7051b13))))
(br 102
(br 182
(k 8 12 0x3ac2409dc034cd0a3a47612d004660ace5848f2d4b14a72428384701b0a3aee2380e87f83aa88a18810701c04012bc9c747c01cbc54487038021d1c81d85070da514a08434ace40e4e1584339c28ef3b08c8b1251038a07202558103c76849c530048c638683d484a530430100fb13b1d390760e4a4e04e3a3e06954b11d3bc7614103e3a28103d61c21aa8abda0e2a83e22d3963f38511f123042afc9ca79845c789ce981fd1f67e516730e05a5ea4f9d5552f13)
(br 177
(k 8 12 0x73b0847092663eee0e4958404233390a68ab84291afac8a95142808b1a32a49d9d0c39e14ac159cb9c548e8f89ce10c57cf420af9c1e14eca6c20a2e47c3fa18433913c681f272b77035d0a889c148ef39c9460ea8a6819d09491e570f9395e19a8668739c0f124ae14460a1982f3361b90e71f10acbcccaa3e0c38e560715cc2720bd340f0e153d3460e40f46ae0ace0767211d10723e208d44ac1407815913)
(k 8 12 0x56339c968c9773504e3a01c76a4738fe9ce554703be7b11d6141058f4d18e3113babb390409c7c4ed720725ea850e7b1a11df624e3e276531d04e760e43cce78539dbe8d05841408342490781027352b0cc1f1c53072561f1d30adce6783856725ea5e738820eaa18534184ecbce41069e7dc6ff4f1078708c6111dc807cfa6168cb701cf46fa3576715c0701c57e73bef39c2bf783d183be785410513)))
(br 182
(k 8 12 0x13c9c57e2803a78b2ea8b78fb258b35f75271902347413b9986d0713c32fa4055e0357d662127197705b97dd45f4f327578c88a181281d3c4b5f89f1e17d0c653cc9c2f8cab812cbc9c649f5e0724e0e04ebe32ee023e0ea8e854305feb2bd0d1d0421808c83f750691ced0685ba78649c5bbb89c05d50e3c5b944431f272bc86325e2384e9e1d49c6427daf58eb1e18a32ea0f905bd5e0bd464050c0c9399c25412dc192f5bf5045c41d5429ac4055e076114d2ceddbd4eb67274b61)
(k 7 9 0x276104bb1610109c0ef449d0c00c2801850057ceca6c20a0393b0f83b9831dd50d442a57dd47c9c10c7c0256215658e226843927b13b614f01f0acea424eee01ffa157a89488f251581486afdfc57390fb27c335)))))))
(br 153
(br 127
(br 166
(br 125
(k 7 11 0x34ee48c830b4a6ccbda10480b5ea7ca1808330d00c0139c0dbd5401b78248c04c1800eb95dea18386a3303c3e2333b0acd30f07c5348c230313023288d43ea40b0ed94b706a8a86218567fe00cc92c8efc094dbd31)
(br 185
(k 7 15 0x1b11b89a8e8111b0e4c4276e004009bd2c6b7618b6cec199bd340c8c3589022b612dc43b1b39e70060226ae027ba11b7172628a075bc4d739ae4d2dde98808b813b70672d5db79925f1198808021a98a2806f9e84627276a20d67e36e4480e86133b087de5d93d5bc177398808df5b1119)
(k 7 11 0x188856f01bd0028b0603c941c9fc941c0f1fea156c443943dc3e48a2503c8a01830353103f1493113f5dbc043117262128b7aca0de812780c1810fbc27d0b780c180e79f11b0f55bbb01e0445246405d944528d08261896d5ceef40fd8745c89a8807b8f8898c9d9160c5b19276321280626e4d98458f0ed08453b5b571173)))
(br 151
(br 181
(k 7 11 0x14f3ffb21b8fcef81db826818bdc3c3543258014303c52c7d26879485d8186a5ee1e1aa192cf55c03cac3b7203d7d4161f9e10a9e17f93d04db96f8794808dbd2cbd430149170be55370aa6e1bc5a181e235a14be6e7381a59626b162be0be861bb13706b6f07033ddf19)
(k 7 11 0x2a0541cf41ec689206e67420b1569bd0d27a229c8d3032ddae8a144f41b07d9ace4fc4b4450e52cb743d90067a12dc4064539015134b219bc580d41a1ea7a0f1710b290e23887e8279e9ac591a0d4f4ac2ef40d4af643896d7e6b16055c400c3cc8c6a57be5200e353d570490f91e87b8e76e258d5145c25858060e0668a8657351bd41e67323150fa9))
(br 116
(k 7 11 0x5a52b1039292d06e53be02c543c94054eccc1d8a918190aef82a5a07064186e24c1b48061506e2a4a1ee6144f42dbd0545a02cf5443dbe00e9c145fc1b433335076a2058a91c181b4334c865bce560ef7c219a85743232b05423158ec1d919ba887d48032d03e32e4b57085492d5b8434901170dc2b8b0ac033ddf1911)
(k 8 13 0x14868ef8c80684004a45c2f99c6c641903c39454b575b08ad74b8b814320e088df0712c070f573d12c2e12d065e61e87a8b98171925e6a31608ef8b61e5217c1e9657038a8bd0fd032ea9a2f43f5a607a68756fb0c8ea96355b5700e9dd09a8d8114910692325e8a8c56f08b5d32a105db2df5b29012341e0e87520229632419cc3287d48a8a92d87b8446c020888708e6c023f208eb85803614452fdbd170a9682281a454911596e4a22e150f0709))))
(br 162
(br 181
(br 97
(k 7 11 0x114120d4fc4e3e1480cddba9380bdc9885827090f0d05e1b1f2d0e41b1f0b42409eb0dc27004bd4363e5c9724e131e5d8c4022b89f2324eba96062522e0c5cc07e9bb58c8172916eea8e2e81fb752119274300e4b76c9d9c0424e2fb98d848be326e0e41d9205ea1f2734d0b74d4ba5014dd4b3906e320921277509c864b5d61)
(br 112
(k 8 12 0x4f4c4b12e957c09d192df48b0c5f452868782da7dd282eadafc585d0d3abea596a1ec5826fbbe6e16e94a38f01e3f12dd281f1e3e51aee78d51ce98325e8215f58f1d30ff01a1202d387216835bc39a71b0b4bc2d7f714a1a5eb660928f1a3090490d1f01f293461cef9f82d47ddbc73be01f2927e207c948690be838311f0008badd1a861404e3f760103c5d5d8068e3cd6c2e68c1e9f66f8014ba307adafaab817a9c0e6213df02eb746320fdcc2eed52cf45aef845b54b270cc1e9309f6e8e3c0701cc4a325ae8962d13294d)
(br 133
(k 6 10 0x960d52ccc061427cc7802b61a1895cf435290d42bad8420f8f09270094316ea86787e87d256c1f884d4432d2917)
(br 109
(k 6 11 0x2186202706665a3e16b5425988b56c5c4905a923e5704dce3a968214931172905c3a8dc64340f96c7fc36174c43cc29174b0175d31df00d1f752d270ba4e0b47d245d17a3)
(k 8 11 0x19ee40bef9f898ae1763f1e09c7d6c341f51c288e239f8b541f1f81a8eb62e120688f9b3687b81b869387eec430970a16f7c6c0b9e89c34dcc4640c57c2b9f99a480bb083ba82fa18c8be2eba05c17330f0962eda0dddb38286e898d80d9c8347d2c1702eb61f50f71a2960d9a81b39131f490170f76106a079dd93b247dd4b70c21ee64ddc280289998b8136484e3e1ee07cf42f71733027091fbb1b672d)))))
(br 169
(br 151
(k 7 11 0x4e26af47d0664c5a0e06075de0843d8b4bb58d02a8f10c6484930b075d0344f0d2fa7087da5ec81ead817b50fb5f3e84f3d39a18e63d518b000c38b8963b6a09e3c008bad8963a1a4203d2f7fbed0f898a3ff0d0b37)
(k 8 12 0x3c19f083d6d5c509b8d83a751b94a064e28df42396a8c5182de33d271f74103c06171a4150f01fb1f7bf270d4502c3d34879b80beb858272f2d0543dd41c268196a6e1470e820829b462d03730a38523325040a30e5fda6e002b7f78fb8a16f93a31681838987328e96f40f064849c578d12c270d22cc91d01b9819272137132e605d1aa50575ef4041af4f0f326b8285c4d921607d8721c0c34d7432106b0103a30031551c299203570f01b2605c3ea460d0500d410345e1c4d43750b075d))
(br 179
(br 187
(k 7 13 0x1b874030e9141c451b988018387b86e621b87d0313c241c37317f34703f61ee0f8438f9087b8120315c5d15740fdd180f9cf05c4f0722f58f3031f1fb0f701f8fd8f8182e128a0e0b87d4509a0609870d73c3501c98f98a480aae86a034531290ea0a0423a4f75b7009751d278f85d4fa361)
(k 7 10 0xd74f08f09434500fbdf0103e292d17c1f62fb4b0303f64d00c96521a0382e52028a62184611d1875d3c8a1141b6a0cb7c1f54b87096ba3f3177bc6e02631a0c20e30eba78091683a28451d0d42e5a2eb098e78ba2e84237ae84733d1b0879a79140664c1f3c63d003423d0f33169))
(k 8 11 0x264f7010284b0312d16d40e2976a5a8dc04c6342283f10f30861404c5a445002925aa29880fd1498985a6f424c1d3c0184f215d01690031300c365b07e290b05e6929a2666e617414bb0269f772060f9ca529323f693490333174611fb00ce53c1c3e8c14c689e0eebb08132cc2d121ee603c7c07d243c4c01807661e3602e340b690496b87dfe3c41d7befc4450997ad9878480b8d185a418b3292de150fbd0783))))
(br 112
(br 192
(br 186
(br 166
(k 7 12 0x7f64aa2f1a71b37e17af285510c2978868fe8ce5f85abf9afe9cea3fbb2138f0aa02478d8411547ef944128c078dc7f81b393fd508f8feec80d8feaa96b1e2607c340106de55d8507f44d54557c41fd1a24a2a97e42998fd10e3fa1992e5d380d5723d7e40a6de3f493cb1fd1fcd325cdf92e98b9a11296b3f63789e26fe65a831b59f7bf5f323)
(br 124
(k 6 8 0x3442e17c434852f3463c240b97e9625217c46c5f15517c28371e2611e1ba60bd554398fa70bd4479cc7f82207cd89fe90666a11b1f)
(k 8 13 0x1624502b9b3f312705db79e8c8725222003262b310aa2eba1385c25b4bf17f1e35fa10a47723f03f1f3f20f9251ea98ff3f701eeb7228b95257155f304e2a139f81fedb9092faaa1a6a827036e47f7e7ee05794ac9706efd52e5992f70f004179fbe59721acf1ac4e2226614992eb79852af9898aa6326da17332bf9303dc332e64d3e40f72f3490fa300f5529dbcd6a079631fe7ee0a93d7cc4c1bd887109cbd47ecde285b21a72223e06b6f0f9f9625e4e38d185fd1c67f4f439d91131df)))
(br 154
(k 7 11 0x4e0a1a5271f1101fa024b324054349c243e1f520889c114cb240572c0f72f7170f8b6a5398455c9c3c870bf32ae08e489f20697a8994f92657c7f4052d740a4445c148884732ae05492b1830885d1720de8081e11c9c3)
(br 202
(k 7 11 0x77a1c2bd2a7c82d00f7d32d13d515c07a482633474a3601f014f9c309a585a0054a3fa063df3ee9f20b444564e36046944f660036e5a271e15823f7c5a4e56620ad464bb92e5a2152d132f09c1b5bd28a1272b050ec9395848178ec8887fa4e3644403d4bfd1f5e64e5623c9c21033c3c615db88d298849ef172369980d0806d3e694456c0a614175ba331c30d)
(br 210
(k 7 10 0x28d874230f4d5c6184f4d7e412c444ca704d33a7869ee1526213df04d2c1b1461d310733fb67dd4cc9fb84db9af88136b19937425fa9e3863fa174156f70f3c4c4330a311a961ad8a3a96198cd837e18095211e1ad952c3311b0d)
(k 7 11 0x4d98a3c9b0926c4c04c977c96264c537874e0264a99df0e76e04cffd337204d3dc4a1e787a628cae169384946ba0b42d0f7110224b1692d88980888b112ff116220bd4467dc4f7cdcc4bc148990f520220f3a93129c7f27687c74c4f7c0522a4e561d82a3f61de7d481725fe562208d49887f20c4225fb721580acfe4c46445544f7c23cac5c959891e264e152d2fd5)))))
(br 187
(br 101
(k 8 12 0x1727fba60c74d1fbbe19e4fb7f71b0c427a7966fd2314a37b30aebe9652822620a4449e3c1588b0c1fccac449c0fe6fa225637310d391242f7570a92ffa50d85dcf54809cf54b7f938c67dc4511c24a9313d3512c5d5493ba839c18d85ee5f612796460dec434c31b00cdbfc7ef2c5b4efef6617e3f71eed394311bdf86847cf11246ff5f153c7865e514abf6529ea4afc36ccbd437a4b941bd24cb2baf8c796e04ab88ede1a5ea099492103f6927e4e1fd1894bedf4069270624e1b7a8653eb7856f46191953da4a0bec8ede0bf4cc936f51b21d307)
(br 125
(k 8 13 0x477e0e07f7e0e1ce9cc971a0cbc1b97bfb871abadb257c5b6480d475d83e9d49984606e3f61ee0517197660dd96f55c0717ba65f2a40d5883d9abd394601f4ea4ccc45bb3836aa8fc1c35bf0c4a4c9a9171539605f7655cb01b7618aade839522fd9953c2ea0565252d4af9aabae8aa263699c178b88efc2308dfdc3a8bafd480d3fb8eabf523bcbc1b93ecbcbd40d7d074705ea1a01a5ea0e5e0bd4365c07b9381f6626a528ac75a95f5709)
(k 8 14 0x3f1f724be83848368883b38c304a5ee1ef921720e1ee1122867844d41fe87c8687badc17dc97d149c1381c35967a0d43de8c24130249c3301c44048397b92cf41983d1b3ab8be670774c2e4378c3a0bebea0dcbf72c343dcc428d7ca39b5b0385f28e6d6c0f862df841edbef989985e0d5fdc3af2af9f42fd28db55d6c0f6fdcc492b01abf524e3e8bc4607b9a9880697be83f0d2f507090bf96062ca572f52554a9379f8384e1387d8bf521f83ba82f75f0c434d57407b954333f2f1317)))
(br 182
(br 159
(k 7 10 0x81b103ecb10731390075d450fc075d09d885f01df49cc4ac7300e2706d209818af84cbcac04c3e209aabe97ea829131675202ebf66ba1ae2158b3b515989c85b0849cbb03fcfb3fa7ade228d98f131390711)
(k 7 10 0x198491136b78d26d07c440adb42213c64e07c446c0d2b64e12092236609c11b32f53e953a60eba0202a56520b8880107d8563f92ec28bb680cb4a7d80fb2f52f9f4ac9cc4a507aafc3108d98bafa2ec444f132e8391d8da1f6be73be98ec8ea8f7598ba1cb9cc57c5d7d8b027b6bf39ceafee0c5a445065a446cc5d39c8f39315f17455137d214b))
(br 177
(br 84
(k 5 8 0x6c9d5c6a5460226a33a92eef9ce0e6222e73ccab9ce3627c8d60fb15f38b30d1701c3)
(br 72
(k 7 12 0xc3548ac1303b623e1623e5a11e1bfe838158fa8cbfc317f86a35b07bd013df04ce799c32b023be09a670ea42a962363e1627ee0f70b8f9777d46148398f102a569f77e1c932921eb860ee20b10883ef8111cafc560e5a3e01f7c5a2617e0e4635c325)
(k 7 12 0x6187d8ac12ef8b4054a4af0c1cc30492de72b04bbe0b8bfc0d1f0bec4cb415454af0c1cbd43a8e6e21a87dd4811868492e659185a134e0223fbe119b203862d1b17838c33904c35c30fb0c33acd873112371a9000898223f4e1bdf0bd1e47822363e5a478466f47d38135f1118de183bfb98604f0c3ec0884f7c996aa5cb415c3072f5b3)))
(br 173
(k 6 9 0xa903824ccc5cb36b064ba0927076d03f66b13c7982fc60b549251c6a56c179a483998882488be80b88b8d489e49938b3389f89c84917110731)
(br 159
(k 7 12 0xff00a6272b10707d053105f61ef625616342e2768ae19312847c3574d66e20331ffaa970ff11502fb3fa2b84eb11f3907112c42b1633fa390711056d5039784f7d23132500ff78fc4c48b6ac50e2be560e61a18a2c3145af8179fbb3357111a9)
(k 8 12 0x1f5f038dd8f888d81f2fe8fa7e2204b68382edbd147c2ec7c440ba29a23ee2b6d58849383205c1c440b8641c9c27d95807472145df79cc409be83eca50117d55132506d755fa94b11e6a0523657ce23c3d41c04c44942f1043e360e1621b1f3682e1f11070331f178d4440e4afef661ce62560b82e662385e5fe12068f838b12f0230a9218948984a0447c0aea978341eccbd449d88170701e6c36222f4ac150b811711f073102219d0c2862528f13d32d)))))))
(br 107
(br 187
(br 133
(k 7 10 0x214853523849a67e0ce12ca04b9b680e65e7e12b6ae368b411eb88e5e034bd5c0e869f4cf36120e2a4a99b1f2a49654afcd574cf33c342f711e6caece126e40d473700de34738c06b9cdd480d2f57d9092703549550d6a4220aa0e5a2388c5cec868481121352731)
(br 97
(k 7 12 0x9b91f87c83dd6e0f87c41f889c83f850f9d90a2ba0e66c11072b0c90f9a908ba8fc83ffa887c1bdc8fe143e42883e290a3f1b7246222e60472462520ea039bd4a885d3ea046e0e7e03fa95d17e563709076d3d0097561192c2ba2a424f4394fc9261fe309788e3ad49edb852bad48ba52038a519ce535d5844417dd4bdc93611f27)
(k 8 13 0x188073706f961a17835d43dc24036c2ce17c3fa5eba1543fa9aea1ef9205b741b858c4185cafa6e1ee3081bc29f8599978981a51a14d435068aa09a14d4ccac1a87b86a66ce10c7cc1ee33752d0ba1fa0aeb8e3b72482a0a918230a561c25fb46275b81f3a3515d310540c4a5476e038c454fc5be01edc06ab8ab680724d1a8998131fd0d8ea1fa0fe82307e958d8ff8070d2f705615898d9787b829460d45fa07b8bf52552ba056725e756127087511f9782e97d18aa3e3f651b682897b09c8383e33858bbba01c5fa1601546a4a3612f134f)))
(br 177
(k 8 11 0x12e3ee03f752c30fd17aba13976f12c5a056537a62a4e1eb8a31c83802560e83f3271f0647e603ae0ca09cf9b787b82f6f099fd9ae35d95bc07153c0cc3f5235c570c17e8d70d24041585801232ae18b41c2d27450c3994d007d765bd0a943d710e8a124e5483dc1d07b9ff85407cc256d15cdb4490cc375f505a664a0b43dc023f62604a02920e37cf4168cf7c2b1cb6b9804b26af72fd1f01495b11)
(br 182
(k 8 12 0x19e004e48b1095f398948560021a2b3ad4e2de8213d085145a908741d396788a10809598938ca0340f7873ff3853cf431027640841c0131cb2db2de818dfec832424e084bfa1fd49e8621fb38c630a0f71ec384e8ae6da0621625ec842efd8643496421c4735b1498ef80687bc0885193161871843143021314305e4ec2320e7722755c9258e84910e5fa24c2aa4857425c8d7410a489c650c18a4a581927df0111)
(br 169
(k 7 12 0x3ae8038fd9e95875a9186ca1d43686fe630dd744085957554145957482260ed60580b93a31861632e4cea0ecb7a10e3fb321863f6ae46390748a22c9858a930d5d6d92ea085c5c351ae85fe2e1ba8828a0ee6548263aaeb5832a91fb27)
(br 181
(k 7 12 0xeb98337117898fd82901b30df7a174570a1c4a5d5ac1c005c68c7a074bfa7f63f0d97529016b00a2d33df0c93fbe105a667e0b4cf7dcd6c2d10d362d0adbec042ea58b4194305ece25ae86b6c9c93d46b1fd8fdb8dd584742d45270b4388cc733ec2869594600c2ae85a8a28c24a9052331)
(k 7 12 0x28f8ca37f16f10804ca5bc2915056a6f44fae008c38aa901d9e0bdbc5d61c5a307ca3610047bae4e9e0150103eaa0f877a04896ba4e8a6b83405554e32622948588a1f1775c1c429bd75ccb1ff0a47c8c1594d480a65f741a2791b8854da978a9293303e9e0523493159e2340614009182c9707655da30453fd11b544507cf08daa37c8c1cac0500a1a5645392731))))))
(br 102
(br 187
(k 8 12 0xc21b9c86628b383898a739038214bc3dd84dc2413861479c9788c610708c05eaa23f6308886839b8480f9885f548f93959a8e807d901c4c6a0d614ec6104cac850243dc699a8fa49982b130378987ba48ace43089838291335672d0bf4565f04ccc271c81c393b1d10a199db08a333308d90cc4d85470b720667a38cf444ac61184665ee76ae7e28e140f9c2bbd441ee1844407eab9e958482f71d838222b28948bb4301ee260951270121ee248883b0733a36705)
(k 8 15 0xd4b1f05a921ee0cb680612fd36c287c7bcec11618a20ece3204935331f061ef09838d31f149ab396861abb3986217bd846416c409cac24c301f119029db0d881c58438b0adb99d888e81db4c282c614a70d44124ad0c1de1af8c8850b4cd241270c2d2bcb19eb80b69c1d2443032921ee57623e02068265e1043408b0a7987ee9a37c3fdda2086a1838548f89630ac210ac362821090a2e49c45842431036140d094b1d00e3e0889c2403ade24e2204b49852f888f9ce37f25bc44bb9ca614c464a9410137))
(br 182
(k 8 11 0x688c242e91dbec5d8d4b0a9a1412c4a4045d011b11961c901e2b0644424108436a5e0d9b54b57235d1bc4b15d88761e1d4864b0905f1a73842ea9e6e31911612702103e5ec24e9e58851b107ab91e5103d5c9c24259e897ce12c867a1088b4c4f34f12f04ee66d022c3c21082711611fb0d193104e122dc1202826284e1a209ac9e045d49d0c847315844026c4f4e6da166285bba9382445846109e61a17e7e9e60343dc622b984fdf61ce343090f07)
(k 7 10 0x657f41aaf83e4a766d0093d6d0c3623f10d405253b065b56d5c549ae0faccbd0af7a5743638652020029a521db083bd90f0c2de6dbd0da12e60e2780f43a901ea939ba9142fc7c3cac2407da580fb4d0f5d04d0f3b6127)))))))
(br 169
(br 117
(br 151
(br 197
(k 7 12 0x71521fa54978571133057b111548b1110fd0fcc29582a1aec55c150fc3587cac547c2ae66589ae14ec11edd922e1507762ae1dcb111850e8c9b83204814155961c0a5e2e3b11c3217c95313c08d8c28230cd542c6ba90251c54b12ef241d037d22ad3a3f18c82f3e1023c6d608fc6cbb70377632ee134442b529b8366f0489ad3a707b15703)
(k 7 12 0x2c9bc289a2c8ff8bc8c017eac3bbc29b80b909ba980993557240746cdddc0c640440f2446a6b58588d2662ac9818ac1c19909b9ff8220844614060f10765703eea7842eb137d9150ae853b01809a8a9878856649d832d55442e0aa69a1645415e1278aa2a8a8876f119a8e480aa6ad885470ae58b9bb98760cc14299ff97d49e175b15c2e048231fd054fcb00e063bb14da3))
(br 116
(br 112
(k 7 11 0x2a838d11b731545407afd86b5b58c2881234108c4d11aa8a8585e209185e2091bfb82ba607f48c5e9b523980fe319889040cc6ce44b6b0fa4d1f838392fb311d112c1f99918a94829f4f44123629c1dceaa69804aa4619868afd80f47c6aa15445c651b4dd97ab85d93e7446c43dd97853978d82f4d575519)
(k 8 12 0xdc7cc07410a86e2f7305fc60f706c0de99a836e52f33570212f670b0440447ce141ba723efa22f331b05e9a198db3948461b89a7f61fd1108e040dc3c46c46120b14d07885c28857314a888553170723ba98ee6f0a2c6ed9c64be1c294b86a1add8532e5625c4355a73709aaa5305484ec054ef7429353306d9c0a8fc852af13554ec8d64149c8148fc8ffaed340cceeb1eb570b8886f020901))
(br 111
(br 186
(k 7 12 0xee15518196505acf9d99bb9a8c150ba8ce75e65e05614460a90e2f03c6e14068ff919b817657510e238bde6c5c19379788d1407fc5ee5a87008da08fc8ea14f7e56751cc5fe2d37431b256371b1d48e5c2b97815c34f50546de2b8bc7323450bec5e0ae7f25e06d04af0e17cd5c171ef7e217804360686c5eaf3f2fa0aede1a1bd380d15e9dbc412f71b15c8a6f2f4d03)
(k 7 13 0x1dc8235d183643cac0fa91ac7d0f73571528239a984641f3958dcc86b852088a230235f14d35c285a2e08d642391818a87522868ccd84710464e451b991c33ce36078b1a30bf94731fb4d2c60c54a09d4652b6b575b0e6461101e20b8688c3d14078b9a98176503cf411da8e4450d7337af))
(br 96
(br 171
(k 5 9 0x7a290dd769725c6c3706e52a22cab8642b9da5c3f36e15876ce231be107)
(br 181
(k 7 12 0x3586e0a435b7be7a9c95d7826958b82939268f5ac51f289a161e5184dc51c94d88381917a90829344666c02589623f668b581e52ae021699717589ca290f8f90e5149c852eaae5ea9a14852dea450dd5257149182a519d37faae3594999f8b137159462933163cece231b5b)
(k 7 11 0x20b58416b1f76f0d16b293301b832b731cee65f8787e8534d1543a050a87dd829390e41c02c168c52b6763583b2306cd6bc06c3e0c17919d5366426da814329b935a47526b58416902882ea1e0e1981e2f5210ac6b751ac040a87856d74e3a8752f65028563e5340f534142a3ab59f837071b5ba9)))
(br 91
(br 176
(k 7 10 0xd20ee6006e62a6e0e8b7e1164fc54265a41dcc5203d1878675ad18d607ad94807bf2d56c1fc8ed665cd3421298063b902d603660d6161a26da8d6eab61bcceafe81990751d02bf8053b0836607021dc870ff756b073d)
(k 8 11 0x1f6521447aae29c907252359cc52361adcb0a1e83f17311ee067a36ae35844973929b30b21025ef627aae0894f08384d83358165541efc070b0f076073900f7e02eaab6169b460384daf038077f0a09a060e1557ef242c070fe0c1469f84353f03b7f3e71b390440e9aaee602b7e1f61ceffa363badc3766077a2d67e7217ed60e08c72e60f155ae64d16d81f2d16d8d63f246175b4d29c3))
(k 6 9 0x4d750fd09aea3fe2e00a9a028387d181d7479dacee16c11071f94d082028b8fc8560fbe70f290058ac3c7fc8c820723fe3f20fd450ae1e0d41b6672038346a234d0373))))))
(br 112
(br 192
(br 111
(k 8 11 0x1e87a82043a2224e0d89b1709cfcfbc5d1ca3ee0efa5485e0bc147dc99530b13a30548bb484e23361185dca13816be4100e5e5a3f6ae8a0d67a2940efa6d89add186b3d5185a4e8202168f42b9693835264bc178bc7982f174f15b12e1e278f0162207b1a3670340db71a2b22159cd66c09968a99b188b964bc098580390b5d4936138f526c26e604cbdf48c1caff4ac0369cbe1e820697ec406aeb442d1314b46fad608c1abfd1977fa9ee2f7318605e6cb66161a5ea3f60b4bca101f96b1650de55715)
(br 116
(k 7 11 0x2f6e53dc8fca35e89d9c05af9965863201c047f42d03c427396714eb2c319d12ec0468ce4b41de17722161eee8c6421f2c672d393f2f05e42986ae9f37605f0b467e0cb0ba75527c8083e228c3c54e9f25c835ac43d42e8cbc64142baea6c0755187a64606957cb25dd8310b51932334b55033396734c0b1f1572d2f15)
(br 126
(br 125
(k 7 12 0x29d9c3ae58e94eae29d5edc17c55f2c75590636e02ab97f82b9f9baccaf81b85cc6dc7517f8be17cfcfbcfa37b303ab8686aaf882c046aaf880d4f90b5701daa1fb859abaf882b94b2ecd331ee1ea165ea658bdc0123dd6e0e1a0bdc2cd7955442838a3172c988b2265d52f240b0e31fb0bcb072adf497c2c3447bdd8755f15f59572f)
(k 7 13 0xb20f42c0e320355cce0b92cb203868cb28962b896020bd649632ca3a04e1faea0b859860578f73d0a45c3d42cbd406a7ca5c350c40e1a2fca27cb3c566071d0ea07171fd3540bb3354165e200b0d3d0f5072f1105e5519146324e017855cbe816aa326205c34c31568d3e4045cbe83d0b5517c05e5a7c808c34f9675705))
(k 8 12 0x73113582fc91325e0de50575f3387f785f99324ddcc5411e8814bad981c74688d8698b94803aa82d18099c1578cce0e01017b8587aae48a998a51919c5c3fa149ac0656dcc5223a22a8d4463a09f202b61547e41c15bf0c1d6d8f450909385a09e4e8c1cd18fe8745cc286a5f5717c5c14040ac6c0a1b97838d1a50b05e8f53c38a70688f1ac80e038280e5f4603e18c80de35085535c30dc392b055d3b705b0a5e0e51d489b2a9ae1998b7232c59671d1b0d5c0694a8586589ac3f329e359a71531))))
(br 182
(br 84
(k 7 10 0x2704e963201022021922a0ad9bad499807d280da12b2702b97f95aa434042401a428b3959072078a38bc641c76f4e109ffcccbfc552c1cb161f7522b0b3102b8a868788091660222cbfc17b331150d0b5d)
(br 204
(k 7 13 0x310f50c4ac8505c241c4283ae80f50179f92fb178b10ff0f43d4bd4241c23dc579405c54c4bd742c43473750700d07153105434c543794188688f715552f5d0e42a8a9789e585812098570945174231315cb04e1209c24fc2dcaaaeba2a1a1e06432c7d93c781a06b78138cc7da163cc4038a84846260bc15d30d5d5904f1e0bfcac0d8cc798974010a4025515134b)
(br 72
(k 7 11 0x1082de1108070f062c52f36a90d287a8d51b039580540684b6739886c3f62c01e1feca390161fe620e01ccc0b31a9005de87f83ae82c8b4e43d41c9681f97e58587f823158b138f101c03ae84c3c0af8cc4265d594fb)
(br 228
(k 8 12 0x1141c242604cbc2c3984862420f42a20a2872420b090702c1fe16e2a660072c3ea133f2042122b1ef521a068155789880dbd003961d0bebc594241c0e53e4bc4cb4451745713151142a8982f555d150b1d40b39019478f9f902a460b88a150f52f8f75923c17b38572f15132d7f71145d098a82a89909cc17455541c2c770173f15c54241cba2fc720e054cc0b87a8e6de94840f5065070ff0843d5742c3401a1fe0ed2054bc0aa3dc1c343ec17034543c8f0734a52a3dc1c34848f0685ac82b9fc868178a9885e1962b7a650d0907057152f132d2f5)
(k 6 10 0x264517454072f71161e275591d52c08827a25222822ae4e178b82bae868a8ea963a92c17983ec1c34840383fa50227e0f421fe0150de5072b0750709bf0f2f5)))))
(br 187
(br 125
(k 8 14 0xabc76e0e196aeab9203992423f15d92be6485e65bfb83d9d488ea901d51d3ecce5e5ea17be8384507152b6fee7d1528e2a78d6d7e6c0fb0be64a92f4ad6ca7179f43e8697a83ab8480fc2d3e40ff95f43f32d56ce141c5f0e6169f202d7caa2f9232eec354b8680a659a978196be3ca0e3e85efa6177aaa528ac6ac5a96a420c7fd6cbd2a8a7051aeb2ea7e73216beaeba1782f6700fbb31f715db858071f769d486bb72908c34e597ab8b4821783f3548a72c8cfc107965eaeb75513)
(k 8 11 0x131104ec8c30b54822471f414120fd346026dc111fb94811e11f98ba588497b8b4f40885aa42a888241e8d5c5bae85e2603e61f20f70b6dd947aa309171522635838122ea8d363eb7838124e17898b82046ccc51c0b7e1875071f44ede2847b0a03d18d8491e07b84823c308f2c144d04fc1700e0ae1a0e22ba5e4709cde0be1a2f360bc5d7f7b303447834ce0e9f65ea1781f65b0d5f0ac47077d570945))
(br 177
(br 84
(k 7 10 0x6a873c33930c30dce655c020d6b24b5d1af0c9c3ec271cd320ae662b42048ba424eb24b0a1e7730d43f304f393e195812056f4c3b31862e2e9ff9ae655cb10b8640aab65fe995d15010b)
(k 8 12 0x3ab99877a2b0b4329580b7f860e39dccc3bd0ae122b8644cac6a87fafc17ae84c0fb0ac5e60087d84869082f0684968272b056ff0c1cbd41a9cc5c19271522a660b1d715055d43497a2838482f0fb30c5a0cc98385e16261ccb11f729898260b03693130700e0b1f71add6a564130e626160541505c98983968350fb05435170b23c3f2fb004aa231b081276f09e3e9c1f0dfdc77098e7864788fd95925cb415354398f27c30702e0ec30bca6179547dc4c2cbd6cc01dcf863201cac2e8a85de8ba02cb44cfc19958162e83c7880a898d52f55d074fb21d3))
(br 197
(br 173
(k 6 10 0x133e862358885aa402f15fd0ff5f97aa7d82f025bc2e265891cb1150e445fdc5502c4cbd6cc11c6432ccdfe457840ff11c331524c443d4874c13c249c09b111c13db86c64b101317d07)
(k 8 13 0x15a9472221583ec9c0903ec8fb32f50c5f40643d4c4bba60e022ba020fd747d09070212f3588a86414e89f98831290d2b1b30211531654083e58585ea478022605ae86c5d148478427217d0278f770ae210502208c58231fa3f13f304484640aede9c54c4326dc55757d2c0704c161883f408fb8485e260e1482c0564cc4398fb81726260efef66098ac0a988aa2629434241c29058068fb8485e551307b32f5007471f8560715310720e0b13d32d))
(k 8 12 0x130a329137d0278f7704f1e5ed29887d4b130fb0263200f93ffb33129032c4c564cc42ce8c24b30503b3e6598aebf262abb7a6486b93130422e1f702ad7266222160bc3a0ea422a7fe7282e4c724fbd3021a527d9ca0b6a8e63c74c3d40042a7fe93310be62e1200a7fe3ee0e4bc0a17a7dc9898263242c1522ecac82f13a30265e5afee13fe120161a2a63b2772dd1e2f132f5b30e7ca708fca43989c6405e7e6cc172f30d2102a3ee03d4564ce6162e4143927a37d07))))))
(br 107
(br 182
(br 125
(k 7 10 0x12c0421bae020b70d2d570844e02228608eae10cacb9cbaf0d15cb42427648043ae0e1a865482c8c05744b0332fb0cd7d2c26af4fec42eba5c850c042aae8cc33af590976e02b21850d432d31)
(br 133
(k 6 10 0x57aa410a02570d0139fda6868bc64450c2716e7713808880302ba03d947a08f5c0d2f0bd5c1c06a38649e607ab93896548864f12b0bfc1eeb9cb0daf09)
(k 8 13 0x42848eb2852099bc1d6df857aee0e84b2e28127510e1c14bb9ca04f4648e8aa0788d968882917ec536e39c2e280d813d0291b2d113f0189fd97e285d27110638a2e8a5527a1793c3a8603c7143111598b00d0621d0d5fd85549e8271d1e885591165211545d648aa2653188fc8b65e20447e4a4e60c4310d870c554f42c6401baeee6498807ed00e064c5bd75d2e1abaca0230326f5cb0dd7437705baec931474084fd211e8a5b2134f42dac8a91fd10f54859452d2085947a2cf64a5dc19271101)))
(br 192
(br 113
(k 8 12 0xea0a09b356f5f29988751d0a8011d034570c6203f4ac277509d14450c2f0144ece1e8bc0c544bc154c4c06a99d45183dca331533a986560a1a9d427531d0aeb62da1803cdabe1cbc14d6c4f366a8a12098b20ee980557374757cd428dbdc041f12f835640bd5a61a022a0680dd70365fbc97d31d4310bca2f52dcdde503546192cb26750b2f51532475971d00d0bd717cbfc5f2bb74bdc15541d04fcb0897f8318b164453d74c2291ee2ff37838149fc8280f93f91d310b0d2f5d)
(br 125
(k 7 10 0x6a0d4de68a6a958e6eb5215cac5719ca514069bcd14d52ba9105321183e1a1843012a85e2a4ccd46af590c8cacc43501a06d4d795c17a7e8df608c7cf45cc0b7d1fb0bc2b579af2a284810b28087fe62648c94f93a614c92f4ffd7ec042c00846fe7a667a901e9fa3241c3f331c322948068091805eba5c055430ef546026a03f53e20d691660c07c305575d)
(br 133
(k 7 10 0x572f014eb8684e6a8635d7a27015d11017b9f2c284628d3c41a6b520bdaeb6ae10c3446518e67e5e0e2f59403c7ee140f6dad8a9352b731cab7475e07e6a435594bdc6565ab8754ba91fb2709)
(br 109
(k 7 11 0xa57414eb8988621ba8a35b00f0ec3295d03f4ac61948fe952326e415b58ff94f588854aeb584290ae80b5dbd0aeba62ca270995d18c58c95d0b0ab920883e75f0ca4741300588aaae852660a4650bbd04dac7fc7e408e644eba119887e80b2aebaaa136504cf42f5bd6e0f9c329d705)
(k 7 13 0x8286c334d74720d43ad1c32e85e21c38b44dac3a9a8561a1e80b53a3870f47424590485e262d111521f20ac84440247cd6e395743dc3e40b02c7ec9315f2888798a0e88de8111fb299e8a6298530508a7dafa90454978330503c4bdca92f4f7025532eb74628c6aad88879481128c7ed5c0887d480f11292767)))))
(br 162
(k 7 11 0x450e6a6fa0a84c03286ea4527771887d86203212a6189fcbf83153eb08aee31433940c87c87e873e58b08e657634438f8834132f4c4148a21cb60164aeba82664ae83d0131530b034524700a87fdea181210808a309089fc3846de6ba2e8ba86002c25fefc4375c8c1f8497a28865e90d7408b0e162dd70e3d90b2f097507)
(br 177
(br 179
(k 7 11 0x11424092f70ba1f203425142b03e4e5fcc0561a8a137eae228251c1fae81f69302297fb48145d01d52b2108a0e2b045d7071597f87f071597be18c81a03812dee8a7503f41f6014d44675d52ba9)
(k 7 14 0x568603ae85ea2a180683a28480b2d808bd0d075dd90ea0206cbdd9c054bdc840d83eb81bd710d4802ee3b872b60d8388a1807bd5d06c5d0101ee36ce26076141ee05a3e61d8507bb38543383a284b28568d06c5a048125aee0e0ac24d604cad4c2cf4659ce8621190880a0aef4099b5b578ba0e2a0d4875e024bea7e20e01386ae428bf521ca180b0d1c84cd83f2bd075b4573))
(k 8 14 0x9b99aca5be4292fb0b43e6dc2a53edcf42eafa88804b5a9d1865750096514e189c1402475940485642ca1ee0564221e5c5e12cb0a1f2021851f30565a1ee2f74c723aca29110123a1cf783f1d06c157d5921d67f4333acd81f64e01f4c37ab6e7a089260f46ce3a82f757dbe180fd2babcad0c750915d9200bd355c95915c1574540ad7847b7178388e0fd1c0715d71782b7e5495c4e54d787e8ee7286038442aba01aebae069785486f19381a273bc77c2858ce8ea95b9b03f5b0d5700d4f13f9a381b52438234f10dbfaf0945)))))
(br 102
(br 113
(k 7 12 0x12e3a054304e1ee1235cd197216181ff90d89dcf4e745b9c28c345b99d89aa60b222ee3d13b38ee4104d1a18a6a987880e629a77fd397384da50f18b1020110c77b44b10c04a7871dce627593901f24e770d027ce0234e853107552137)
(k 8 14 0xb222126e4e1dd1813c1958ec0bcccb44c089b848591ff1787a5e83e43cac760aae01e040683c614240247cc1bedc125fb7617b821c289f7998782821c284877863a825889c05ba2265210e57778883dc24264e16a09b80504838a315c4c0a76eed0c9c440b444f51a0f4b41ddc3c4048e83bb1050660a0982b773f757290474787c87b8051374db809c988ab938c39304dd2a10afbf6667746438761f304c42a1b7c8c3a32fdbb050b16f971a182475043d9c048ff9465180eee821e20131e03a3938a70ebb85a2ff01ce43bd09627a270d09413701))
(br 97
(br 182
(k 8 12 0x7aae1210c2504291388682ce014de9784f8a8abf2d0c4319db98a58a809b10167fed9016baae52326848e57270ee4204a88b404e1aee72868209b62a9430becb0d0d758c286a18cb0d4b01c2cc36c42d55742880b5dcb23259b25e9989c4b05f61b0b6286622a0205e9e60498abd0c1749c636e1789e61a75094b16e625d15e9612598c4af03ec9a629e687160486218a88fc809b1189e806aaae90c542cb717d6e2faddde3c658681aaaba09d2c24e53b4010dd71d8bdc4f2f432119)
(br 162
(k 7 11 0xcba812e3c3a93a18087d867932f5d41ddc00e324eea5315c1ebb80a0848d90b0141c0349a1e85c790e05024bd0c654cc41087cacc648c815731eabc58860791cc83d15c4473bd29c5814c649eedae420443515570f4d02a64d087838622b80edebae078ffb241953015bd570545e87ab8ffb264c0820e1f76c9750b5d)
(k 7 11 0xacee12036204b98ce5491e3fe61ab8093813e1af82709e3e53413e18272177cb04eea3ba7c4e4270d09d357d0c00286aad301c4f1f29a00fb6f121275f5d0eaae03574ea4e1232258d43fa916222db01a35af25c04ac009f9da18108c9386aae0fec40bbd015d15)))
(br 77
(br 151
(k 6 9 0x35d5c2ca404038280861cb2ee226e1ddfcca0bdcdad4c64b70426e2dcdd3def400ae8026ed1d72f49a071c6b2015d6b15)
(k 8 12 0x14320e5e81e114575d356c07d7822ab8045546b609e6f5ee61acf4d9279ac73d75b28c2a20b386597ab905143c1c24210821fb4207b1e220c84d781ddc17a17ae0a0a9156c210f6340aeba8c429a02865eb8ade9ac2c040080a008aeb80115bb230420219d34150c0528c261c1d743700f734d05ae8a3010221e77670b2462a28ee46b010b2462a3f23fe23c14a68520eba3ee085376c5190a982a07889bdd8116719d5c0084815044b0430bbd0112cb4235915d7005c38ca982a0a9fb85b6a6e044b45c94e8e1c5c8f993db65305672f13))
(k 8 12 0x55708ab62a0206e4e1fa22978c83d478428602ee16e941604e9b1e28f956d1413c796cdc1e80bb8572757851c39649c642083e6b6ae59157300415008fb8191116a1c05eb809b82a138084e0a9782baf060f7500f2706e1fe7b0e2b8af9615e9d051e8615f5c8d141c2405828645c84a280b05150439fbbe9b817fd1886d5349c146573f87090c838428d0a557d75181219214d0380ff8aeb9ac2c057402ab81ff2705dd73d570100425ac8d70b015d0865a03ed4a5d594b15c661e93809b8a80af1ac87a278716c45c39ea980b055d1931)))))))
(br 151
(br 173
(br 117
(br 207
(k 6 9 0x3b4d230aa9a0605d14178ec871f4d231140e47f25ea769a423e603c0c8a046be20ae982a13dc2e2555364c4684404453904901179185507034d216f03fb17450bb07b10319)
(k 8 13 0x3b0793408d3c1e9aca33d1c074d210e32627881a933510c865070f1c823cf0383d3ec7d4892689a020929a02878ff8764d21c3fa424bb816767aa21541e6da4a680f037700ecbf48c7fc1ee1e0bf48d347cc1d87876773d03b0f2491a6803df9e800e991a6a7d82fd2391bf8a8b28ee3fa4806453902a162347edcaca30cd851498041424a897c2a699e1869d0a9a9f64396134129226918d21341f7c1d9980e0f015348d464c611d80c11a88063b854d0ec49513d21009f0dda68393d0719b1))
(br 112
(k 8 12 0x16216138a805ef42c239c866171107011962e2c41e4c2721156f02c3891fde0d391c4ee1704edfc6220e3201e4c1f6f59514521e0bf0a0a090a81223e4ca91fd04811a7cc282808fa2baa88407e21eb12fd0b2c55e4c55bc110073f90399f74f9c3050102bc988b573ff1ffb10e40b650f152900bd6d5541fb439a72c4173fd45868589fea2c34545c8a41f7148aa0f62160a23ce443d8ae41c9731e6b629170b2f194d)
(k 7 11 0x196a2294508c293fb0845222118461fa0a0532657230ae6f651080252ba2a32d3ecb6212884f896c7fcd4a51430d55748a4b8bd4c5314cbc229a87fc14d3c42cbd3dc38a98e2075d975b0549ee1c80fba0ffd4c2cbc5d9729194d17)))
(br 133
(br 185
(br 112
(k 7 12 0x1e4e3a0749c54371342c1dc34dc9ab21c4dc169605878881d5709c64591e822466689a221f9c93e8c782b864bd945701d1c4d39e7e45a8b349739ba2720271ff595ce889a3fd5707a7713908c88855196583c575b85ec9db8ff8649c569c2fb1ba2c27cd17c25809c8e8e73947017a2168381e9a38bb8882ddfff4597ae0f03febeb727151f)
(br 107
(k 7 15 0x2dc350d53dc7fc5ee2f01ff2fe6a58e7552d17a1e20bd36e417b87ce684230c04544d11043ce723fe6bd60321e24203e44396bd0211f3054b44d190d0022a9603fd1d0a8687c884d6fc4194491c270c89a66debff8a97feb85c89d34d4bdc192f4300588abf4215f50f1002226e3f2084deaca078c480f449949c575c2ccd534bd7403e61b3e2860043c406afe6a58168525886aa5a136e44d1ff351f)
(k 7 11 0x1e2a96108c8db0a969d65d0a8ba3a1797411150d4b02f214308642963203c4408ad44d7f1f08464bdb90d1dc0f044849c74d43c42189c5426a18c97a1dc15a77104e2b7a860443c4088789c4e57d2c3b0c83b1dd10461d68eb83cbd271535cd)))
(br 181
(br 97
(k 7 12 0x5573c238465dc17d1f2e3651d8a878036e535cc21009e80fbd27f805af878854eca196534095c81b1f21e1f27482fd94310d64fec7f90081b1f242ca2e1341e2b223c0c394325ec80267f51f6ca078cd92c648400d347742a90f27)
(k 8 13 0x3d0f85425e689a064e2da14f60b61e2120fa68b81f05faae09150f01e0626b7f349dbd9401a86ca0b16d245cde420b63e1211e1a3e6a03d49d15c8f819ecfc7701c07a7711f8e749139084771b44845f034852c1785edea10e8bbef9e84e9a1e8032f1aea80fc86ff5256c04b45243d0f4349e3c3c42737ddf34159be23dd9ebbbd8154bcac844d593d81e207881ba6c7cd0a425fe3f217cd41597f8687e80ac3f63e534b9092f431719))
(br 197
(k 8 11 0x40ebb983c5a87881751691943c078e8fc1bb343d96a6f40bfbae3ad11f0c83a03e2c108e8fd8681f621cf00b10eb8e8090265178423f21f51175332ca2025bd5a2289b20326258fc8e842808e86a395117006c28bc84dc37c7e5c47b090727f2812189197703ea2a15cfc321207296420f01a320f23472961e23a0650f91f98e8780dcbc3464845c008259437b2a8874df19cd04b010ac3fc50647e3f61a724d83f24839687e178cefc080e6f8c8df0701edeae1b81acddf197f30ac1f8783df819dfa9650327)
(k 7 13 0x1a938154b054d544067b02f9a92f340103271d003c527454c04bd83c5dc640ffc3ef454079f891e298c8122182464dc741d2dc8e1d15205c61d19032701e0245fa011928a481dcf0431d0747f4bd42fd09074a3966e0bd443d954c0a8ff9440f117d8dcbdc2f728a491c4d0242f0fb3719271721))))
(br 129
(br 197
(k 8 12 0x3e37a124f0221203485be320110e122dd5c143c6c079486e0743d749c0503c37be2d014920c9249c050f0d110b7aff13c7e5444f1901265cb198fa987881247ccc441f537b00f291cea423db8e971dbb45ac1e222a3d8224fdf19081dfa9103aea606b029220422939ee04525bd4cc116be88f8011510fc6320f007509fc8247cb415023afc879d0a1c6443da8ffe8700efad511d11fdf2703)
(br 181
(br 162
(k 7 12 0xf63ea1d2f11f03bb203e5ee845573c21b8fa52019cc7c2c8e3b72c81c98b2035d00d03b700d64dc543c0181e75ee5fb1f02d0f300c3c2f07f4fc40ff0fb83e47d5ec7ccc01ac83e0ff8fd0599fd006b2b63e1e7a2920e81f018e9120e87c87e81dd103cc648564570ff84d030f32d04262cfe80626eac9879ef8592900e068e1b9247c3707d255c3c9c07c6c04260265ea65d0561)
(br 117
(k 6 10 0x11ac8fa874cc2683ccc1f40ec42f73302f71fd333b491f162063202359d9b11b2df590b72f7d93981878a94d07952d61aea4afb20bf43c2f76b0753684cc541bc55d5ea1f3361)
(k 8 14 0x240901c021cfde3e2b23200a7fa0243dd949c5205ee760ac20ccb47c3c6c0ac9868b8e9c6484210a7d95cb5948be071f0a871d3908cac81a8f101eccb41cda232d6194a6c41087993ef9720ed883a4e364a42d6f938f86a9383e1db12900fd8c98685aa45417ef8b93f900eb70e1082f8c34653403868e4bf601c34075fb6ff0123e259165bd466b94f909c66b9b70257a0e81a5fb27c8fd880d3371db9c6028161a5ee2959150f03)))
(k 7 12 0x9e14c11db93828dc6c15084214d164870357ec494f95b8f8793818a6f603ea9db828266e3604f441ff8690a462a0177c35c3a92987238d64845a014e3152b1cef9381ca683ed5203ecaf9c543c00410d0ac8b4ac1fce53370300400a49c81393124143c01002924603f5d7407d8a815e317d9c819383e1a8e8a26502dfd1c19428e77d0643ec613f10b21f78b6e0105530f129)))
(br 125
(br 181
(br 97
(k 8 14 0xf143032f60a53e433a1064192114c49ba3571434d03c4388788583b650f0ba1e20b89c278fb1ae14274b370a43c845d0180f352f0ba2e9c71f65e6f65428072b2e87aa8d119d0807558910bb2e2869a5ea2583bb164bd8b22c48cbb037b4d0063f7a32b6413ae8c81e13b7894908ff8334708e66c93b384520cc0c97b376258214be3064aa471727b706a56215741721078680f5d75ac80a389a8137b2e39a6b2e1980171170d435f)
(br 113
(k 8 13 0x5e355f05cb2f63586a134bfc439b0d5fcd10ab210c0443590f15d10c10aa8b84e173dac806cba1821b58580fbeab9a6e17e97c6bb700d5f570c96fdf15ded543269f7edc2abfb84c5f5d2c4038dd57269d7e5c46481f16f17df3d8b7372684cd10f6ab934f3f22dcdc26688ab934ebf2d22dc5c06b5f11b83aa87989a5e0bdbef80aa6e5f928ef67f20d6be5fabb108aaf629c3ccaa03c57edd2c0f359e303)
(br 185
(k 8 12 0x4b1380a1e002d6271f709d2c370f0f30df5900b581ff590f8503c41bd9db9c41b879096e1f3378056f7f7027b77ff0b5bdbe4271ff4d1706b4b375b83fe0b8263e56374d0043780d8b8e69920bc2fa70f94d0d6e24ff0e29a1f2be138333d66b58fa6aa687db82e06a68c9710ae717f90afbe7f2e34da7053efd9b8962ff2e35f19ad66a938390587c967aa1f6ede1f41cb5dbd98270787a90827fc877c6b7f90dfbfc61ea0d7be27b7a14d1640f8fbd88a9570b157df1f16b711ff03)
(k 7 11 0xd63256217be38b988e4e05a591ff1702f0a237b03db1648bd5704878185e8595ec401ab8243f34f60023f63377d7dc42d16c3c4242faab823cd37cdea5340fbd176f6505c354ac6e2e1e05c7cf64373d80755030dc5c370dc1717f4f44e0e06de8e3843d87cf65af543d2b0b21))))
(br 185
(k 8 13 0x4f70b239302cd2cf7112cac119c404233506aba0075c8c5c1af2864f7dc98588c0d340966b713317a1ea479a0f10d22e15af62c1e0961ffb5e14045c10d2d443247f4ffc047484dc238be9c03c84acbd4bd0e416c3711c62c03d3ec84af4c15858691e958267242fa1c80f212b5f03e701e96004dc5c4b6184bd130c9666d60fcd0d7be1c46bdf4d2b06a9b86268781d48ba2ea6833ebceec67c4ebae87880e4d2f412cfcce57cac2691872be779a0adf40787daf835ed81e3ee1f76601905393d07908213d078de8721d01a5e7f22c5642313e34d0327)
(k 5 6 0x35078ee680ddcc76f6a41623e3a0615ec42bd8a886a4b1dcd27)))
(br 117
(k 8 12 0x922e573d37dcc05692eec91f0ac0dac918b885c903ff92922a48c232789beb6134b402570a2e42b08f9b28056b2de0af947ce1594648080107055370707cc377f4ac10a5fadedf2008f9a78a48036ee1c55010acbf61402e865585013fd612100f349d89e9620cf25cc7cb707ccd84741d09376360d0e79261553240d0c3d23a2ec3c414fe54c07883dbb052f52c8aa05eabaa17adac61c1dd955564dc21828b3761341554ae140de5e6eee64b6c69391bd5bcf417d386d240d324f40d039a74fce8e738733726898039793e5cede733d550319)
(br 182
(br 201
(k 7 9 0x172f034740e86808490300cf409e3cc3dc023b1f60b70e1a1e87c46c5d86964592f035662fa8731606d9cfca381d382ded86bdfd52937cf492248c22d8bed8927ff1253dc0ba48fbda80ebba18eeb20d804175561d5658508f590d01a02360e63c5e09edddfa2061ca5c5d0d1d4b)
(br 159
(k 8 13 0x1bc32c2ac88f770f44e1b0e034042f00d3fb2d4bd356c4d2987171bc0340d2f53937a38082917878c38d85f5b0134ff1b0aeddf405dbd949768948b70d2a9e8be037445f3fb3f3026362eafa7f8a729b75f9710a70f347da7f8fec29b70f42917cf905e26179f96901a156ce9dc438e98132915bedb8552f5154fec5aaa97a69fc8715f05e260d83be81a2aa9c070d3fb16a5e68b2f4d870301c14fde369fe0bfdb0e556f03f2d76fa20398f2ad388637c3869e84386af80d9743653fbcd)
(k 7 12 0x779cd6294343c4139fd5ac0f114f267f67e6738121e2deb20e892b658a68651d00bb8495b065bb17eed8bb0300b794a72ee9609214a7e9fd9f98eedeb3161241c0ed9b5824838fc8b81e2591338437b2405acf42c870b85fa1782f3fb3f3590f105cafd7da7f8432f52a57cfec2f2586c7fc15535cc276bb71d61)))
(br 162
(k 8 12 0x87a503ec225a78ad8865221c8559898f1654a132d410dabf886e31a1aa4e420f61f7c3f9614d02e86017653f9430cb4a1a420363a05e338b0e7824c348564295f48fd10d870a4141ec790cb93082e867f23a16a62191e219fd82564431d02cca43afa16be07ea182ae8967d0477d0d10e4e3ddf07004b21784f4e07099a31fbe9a17c13870505c393d0e4ba052908f931fbe294e52c170e2d6528f0d0b03)
(k 8 12 0xbc9b350be14164d65d923561c093fd02e2cbd4c0e858971d4302f551d02b085e85595d1c2d601f4c0be3005c50e420042cee005c50e42960717f36a9c958710ff1adbc2b390b0870ff1adc67f4713907df00272aa83858b79e8581a17c3805a70de7f61bc6b20681a7f61967e5a42a97aa9c5bc7954fecb90514f725e7f201f72f130b03c3efa681826a1d3897430d0091b1c82c3421ef9be7a6a02dad257c5f2580bd48e4341adbcf42c3907df03cd))))))))
(br 159
(br 117
(br 116
(br 181
(br 94
(k 7 11 0x19b98f55c033b8ae1eca05eae611b07100c2eccfefee1597a928c2309581e61250f6c5360c4d1184b4d53334b26e00e9a56095fdc5ea66a68185a2bdd9bb7803a69586b4d398d1cd5d8a818b12f119b8ff9481ab78a9837bb408a7592b8514fda0a838a3bb2f0319)
(br 166
(k 5 5 0x1c17061d878431666cd458cd803150f234d)
(k 8 13 0x2b0788235900cd14d918ff8067e03c46c6a320094607881f0a119b94acb3afcb7989b4b118560f3285e731c43ee38adb78564db89a8ff82f0f51597aa68067e0a41ee5a03818d829bb07b89b33870bb1f0df44a4339a1a809fbf68375b1641c019e8dc946287e4617f5670bc6401086b776529a019f8595305e06179b8ff85e3200cbc6a7e5fe1654c462c40c463fe178c8370de9dc4539b9299216d88c2fea588fc86a11ac94a6b3846033f5f901c370de9dc4056b65e23373f2c41f9670bc64018d447367e1c51e3362d8fb89ba14b294dedb5)))
(k 7 11 0xcd521e24a6552a63b112ee0479a2b5207fa61b26c4a9849a6e686ed20a1354dc33ba98993bb0f54161e4a5229ac41e2129cc02530936f4c83d8a6d18a6991dd5403c482669c1ec4553401ec45f1201ece046c43d8804fc1cc8c03079900399070e5074d2b55024bff918f8153f03c32583))
(br 131
(k 7 10 0x2bcbd41c94840d29cd18316241d3d60ec4670ce73368114c7216d94526f762220c6c2253050450607881e25ebb60ce0c19dd87885283bff2043fbb2f50f91629a1b9482537a87ec1b783b8326ca42941b49763bc507736c515889c8080788081e8c3f834f)
(br 101
(br 181
(k 7 12 0x6741b0cc32d331573433d88ce3f332a41fa697b54a913435c40a4ccbc330d399b2c4b16730cccb1032c7346d6c01dd8cc2903d9564970bf7dc0fc0ec4546885d942b29599b056062d0fd8c3bb052665acd391b039651ebb87a1e148f6c5bc1c0a6ec1b14e9e6ec6bc14e6c0f9c28ccb4a4320ccb455cd67c9)
(k 7 12 0x6d6ccd03666cd0f25290b166928dabe0c40a98c98b0f15e479b5258b3407acc7cf25dc148ff93c1e024cdb78929a237079a1481ffc51e8364b92e923b9b279cd191205439990e6266dc40b3a79b496f131493464a2c9f9021fb1a39ade391b83b107))
(br 96
(k 8 14 0x4d3b831ac0e35e07ef1b94f080eebc0f7e376506bcd07df81a6e536e1b9f81e0782b36b615c14040e9a01c146ea4b15180a520e4a41451dc4ec0408d64a4371cb88536e028d83bb803c4bdc76971ba103729e15b8e238d88e256375e0c85444cb95833d38fc5547621f98a9b0e56e688069c7dc7e44d44cb9483825a6a6ce415a9d34451b9f838114e68c1529bb115365e9ee03536321596a38869185266675906cb65c193b5b11)
(k 8 13 0x54449cbb8233be6928060bb288ae60540ca4440929a22b9b7a87e819db0a81c190615eeca40a47fdc429250dd082b968af3601e961b39b329c904bf69cd19440e64e8d9c0aeaba651bf9d80cb31b8304d8d9cd889b7d06ff06df5c47dce444a41c0222ff1d80d5e0dcc259c811d11f9094011f95126c8c3914c229b120461e1f91ff1729c3146ce2643ca6a328c44fc03c8c7a51730447a49170e2d3470603d2c1a87928a60f053540d711129a933)))))
(br 127
(br 133
(k 6 9 0xa213a0c1380a18a813ac9a2aa438fedde3c09c4744271543190324e0ad4832ee279441557b3902327609f0c578048ea400a48034e0aa68550f725078309c968333827d119111f)
(br 125
(k 8 11 0x13846221559c158ff80c8e0c26c1800ebb881e1b87dfbc26958ddbca4190333ebae07f49dd48ce3385632e23395ee20df5ecd7c17b70e2321b852b6a10108c9767070a49d34450c4b05222148382fb079b0305fb129011f04e320bf4bfa16216dd9401aa8c8882b2fd0780f62218c86a0443cc8ea60c2bcacb95b8386b71d307883e3ff04615348c1583e17edd88919b8aa230de4655b7032913)
(k 8 13 0x2fc0c78a40473e6a45c08f3e6a4125bd5dc079902dea93624f5f110c1e31e3e02b278103702ef1e036760a86219023ba9b788353b1f106c0c4c0701c7f64a1ce882f8d86c08f809859b8e2760984d03344dcbceec17e9fd8a7a3360d73d4c9a10d56c770b83958c9099bc08130505c29a696c553713d12900f0200dbdb635130d1972b432041bcfefa6c5926d85673a23e7a0dc4c27f9b8f8b229e88533fb0987acd80e0e784353f9d544958353d81271119)))
(br 162
(br 181
(br 133
(k 6 10 0x15351dc7743190542b9e9341696350f4275b2e5a31e321a28c04330a08f07d11f09c16075d03)
(k 8 11 0x5818b77601c0c0a59c504e614d2d0ba02d9c57016dca44c0c01ede3e061ee0190c212fae80611c289ac8a82c9bc1c0c01e6c03e88d818f984168d80c61bb00794f781814052d33133f164611847fc7a308798520849c279fd0f31740a8701ad87add852a682d4c1333ac8260736322e9dc4e1cb08038f4284e2a2eb0b7d810add181e61f987dc09eda5ad948c25e630e2dd806c502917a303cc2e4eb23387247036f1acd81a5306d9c0601f2b6290d372d01))
(k 7 11 0x114ee1dc5d225875c0461066142e9e0380f0a8b06114058060e0a030600113052114934772e916268da400a265d0f7149f914ee2e810aeac8a82a8b061e106160a5d014057f0160d46c27753))
(br 112
(br 177
(br 116
(k 7 12 0x10a5f3067bd9c2e7e0ac0543cf2f544f08855c4fc8c0225e7e056863c74c53828541097ccfcbc38a7b811d50f5a10a60a15994d0332fb050bd444463981e234f66160423f27cea822e20034eaa8f00a993f2f2f54fb0233f2fb0d81b810a802460df68b13f7006669dfdc3347801a70daa97ad982a25d303d110f50a149e56a95832e50a9942325994d07)
(k 8 13 0x9c270d1904e8a09d5446022a01c641100edf6a3810109c1c938ce1c781b3f03d1ff1a87aceae088b809985601f999e80d086e2b5b1102d6f14b0542c4d058270f70b8367e721a02f4c9a460cc6c150135c3011b301002e24600858360a82302026b526b80125114022a05c7e5ead30cc13e280d9c08fd82a6188f2da713c2b2ded2501a5ea0543df4c1eb15c40d39b381b1163b222b2962588a966727a220e3e05e7e0e006aab7908fc1cbd40680220404aa00a7d97a9083e9816158bc165fe995f5d))
(br 197
(br 129
(k 6 10 0xf0883640808020e6883601330b88a4e223e07dbc4f7193813c08f80ae808d9d38020cc44810cc477e7b4e61507066a61988881874f2f03e150f09e3e2a6112313)
(k 8 12 0x100a7ffb7588044c011f02e222c47f2e31adc50e2242004442baf85dab88b880242ba324444c5441108aeba0449c1e09d0e0181079a222423e8ade006a4ede36623a23e548395fd5482c440f465880aed1052f11bb008986488aa802422a8be9d74559c149bfc56722284525df93988a720e01b028a03ac4779f508a6f1b307be8888f83a454055411038088bd45502e21aae1097ae811a70aa2a0e278220887a95ca369162161187bb2f1319))
(br 192
(k 8 12 0x116702e227e064440045ca4cc0c811d0838a88b7e18016881e52a3250270107d4b0c545885d3e542229aa5e606ca3a7394f907f361b715b045d52b014a7cadd0da938b5229c68c05d42de1a5ea03ecc38add1d386c1c447c119625e588a948038798bc59dddb8ff82d05aa88c5ede17b385f32305cbcfcbb03d69c9b15838354ac02af987a9fca1eecbc64441f928199432662ed8892979c453398716723c64a75229ecc715a98a1ea3f6221602955713799420bb51107a313)
(k 7 12 0x77011d8a40f938131709c0ae849d6c01171f3f0013f5b0b82f97da8a70b5500bd980b887e0e1aba1767e460feecbc4c542704e1e613ad8f82f97da813f797aa85f570540435740b02e9c1fdd97898c88809b385d8992885bc4405d9ac413592901f59270a6162604dcc592707c1f1315174662e227e07c8c03e0e42de2a07c84072debf63f1f1127450f))))
(br 107
(k 8 12 0x54a986192a9948a969016c2a953a301fd9b3f1182da319b382d6705f367e19530027e01da47f23256220b421ac814afd8f808a8b232226e2dc420ff94ac849999e8292d2c889f878d204435078c2225a6607c4e6ab251a79f8214ee2e84c7ed94456404fbda5469e3204ebab22a175a4220f4d54c052cc2b391742c345d230cc33b3026de3308ad9a80a0a8e4341995974d4bfc3f42e9a8ba460284f5d23044d43f461a98447e47fc13c7ecbec1187a8362c3092a054c61111f0183)
(k 7 11 0x2640809030e10e3213113f0276e1f00a1ee54999e809958287c443c3bb480f6210d640bc7ccd0e2614666ce21ac829f80ce0effa3090ce7bec40f88cfdf620a0890201e070e3c85076560a86204d44d646401f072d04f866a9ea4a1a654af8f9a83e4f51981019838f866c25a8e0650c0761050183))))))
(br 117
(br 181
(br 131
(k 8 11 0x7502e0c3a8fc8ebb29a5d874026e258140af64dc713aa697aed83607e1fce4f91d0cc33a503f1d0fe707e670f4f907e6601138ff0ec0b8339c266e6c8713fba7f83dd3e4269a5ea1f20ea37bb4089f2338986e751fb0f870eb8a2b0a4dc3383012fd0751928cfc53760ffbc75bbc503f1fd750fcdc1f91f99d878520dcd81ef8a0865ea1b4b2b0101b2b3308602ea0a03e7f42293380e64f3992011fd751d39)
(br 101
(k 8 13 0x33670ec99eab82bbfab3887642d5781d244940852492d0556f92b0a43c648fc8844d1fe9496f097e8492bb24b40937852b33605a0eafa706fa70708ebc9483095fd16c6703ab85393c27f61e87e43206a6f3d492101ca41b2ce3f63f20f47ec495b2100eae53c21e94632036ce86a31f90074da70de20e3652bfb7606efea1911a370621493b04c2f72d84f642681d180fb9c8dc1ca401dd81b2d3308c0eaf59493f)
(k 8 12 0x10604d9c0265c060cbd413350665a5fd0267e24ffbb6f0390e5dccc4d0e49a3f2860e1f8e3b303dd8980e00eef4ee212c1f763601e27664d9d41d355ca4670291367bb06624cd81367c5393653404067c326ceaf460bfa7f736bb1d424750ae145795b3a18092b2bfb76629dc299c73aa887bb2f03131901f81b7838ae3847e43b268bb6e95d9f869c7e0e86017be8d09f838481497ef08ec570c83729c5e0e9a53763f1315)))
(br 177
(br 186
(k 7 12 0x571121ca1d3b894659a18d836433a82a661f83929333b02ac9bfc87454de07862a8aa0612cb819871540cbc4ca30472e0315090722b3319cbdc331459cbc0f91c9db085216dbca79b0f5d5260243fc2cd38266d7f4fec0e8fc4f45386cbf735443905fa36e251929d82d2c8523abfa074e42adf2193f1f)
(k 8 13 0xa4e5343989093a2006df25a5e160a2ae013d0027ab61f806842a8587f4205a3ec122f0fa48ae0ff10d2cf41fd0801399929132b0162897b3816a6388199ca7f865440b1318a0b2f897f1541a0982c133f04d44bcad841b8cc46861c6346eb3010567226ee07e3447e46c1c8fcc8775e5256388e57e09f27366920723f32529a0a84a151305415131f04c0c28808ce33a7c88ebc39049466915131f90bc3))
(br 173
(br 187
(k 6 10 0xe719e941c80a169a02e4c9405b38167e77861a64c12c98a44ddc3b0940f90aa8c98c20390e4bedfc94ec7e40dbf8964d9c2487cc2fa1be1c4903133f07)
(br 192
(k 7 10 0x290065e16027b6727f1b67271a56106a4a150243513b30050b1add813375e1841423090c24a7624c2e256c0b07c8e670c13ff15c419f15c419d26eebe69c62b592642025c437c7d8d6de2935f22f1850120607d9c0d8fa082a065a06dc4ce2aa081f04e281dd8fb8e217b383e460bc4c3e09039b07)
(k 7 15 0x6160245449124243ede0e03bb85293204ec0099c82279d90b08dbcf44801179cd93cef0c409dacc49c0b14c51b006e23b00736520342ee064a50ecbc69c27fa7a8927ee2907cbf4b2991271614971d87fdd82f854f03f921d3c5241b7133338014b87aacc3b7d039b0739)))
(k 8 13 0x9201d3f3390f0154c429c8132f51c87928dd8450928550ab26664a128f83b0c54ec07f42d60ace484075d9078e9c90b084207e201d0b78d11b2643a7e66d6028ea3ff078e909ce181f9c265370d4c0dccdac0f0e9c86e238bcd36c503feea3a7202130c20207800cd9c83c7fc8411c05c4009c90d38679a9e8821e3703a66008181e827237421e92e722c8b34fc20725f6fee11e4c39ddd3164723fe448e69dc41f4e2b3391f71b077729))))
(br 127
(br 125
(k 7 11 0x650089c1909a4e521a837ab82e4c8e0c4c0a48c2691a1898241c071384e002865608e642b074dbd2901f5704732072904d95344c8081c3b130b046219357a0e52a10249cae0f0c13b3824e9c34ce0613a58f819570389a4e06429672cd7dc40bbd02c118389ca534050c850c848b98510d5cb993003c5070b99323578300e9a5203b4d8543191311)
(k 8 13 0x61c783a520222deb4309ab830c1d241604afeaf882906cfdc3ccbf4596187b805a48881e34148e82f58f09431f0d465138480d1f04838218e8262ddc0b0564e3e0104e9e04b3e24e56138e9de18269ae28ac1b1d072a159b296616c345f35651341f3b270fd5901d01b317e84b617c13ddd39c887ce33827095f350fd087367e2963252c121303a0203b3fb5f01a1578766707430b0ec248be148ff4d636328927fa3e724d0f5bb09c27531dc31119))
(br 112
(br 129
(k 8 12 0x38c64121f5903f665a221bc1c1341008e3eefb46120e0cc8c4c5420525460e9b0a59f727c88822a3070757e29c31b01ef96263e1e30c4c35838ba4e5209802e14bc4c8403c1402fa54c256f0c179a167fc7fe16c3d5364f39628bf1f7025243c1e8ca300f461601dd91f0a8383e4e5218a1e6034bc56e8c16eed361b8632229a159863605a3e225d015d36cd080bd9b3c3010d51c95e19383e086fc1fe0a9597a82a1cc78152f509205361b1fb30a34f91f902c544e05402ba0746c7f65341c0583e0b2b61815056189a720f960221f1672f2d1383)
(br 125
(k 8 11 0x1abe169aab85f64e20c34418692d7c042b968382cafad89c0585fca4d1021a5eb060e2682d5b6f05b362f670b2030622120b59c26939485b06026ec55cb2c841ab99cbcb41c5da5851b3906ae5e5a222605f4d4b03b420bdd5c2c521e2203d340785d281e8c058889617ac95807e9de8029a0f06ba0ac2b2f54fb01d7a25d302c07a314d98561597a84e07d301c17d8bd4042ece0c0693e426c9b3002d559f660c6285d18c93329074dc3)
(br 113
(k 7 11 0xace3590ec0ed0acc582c070c3db4f9186b74a13650849d340f90852b8a1c7cba967a0e41c0e51c1c7c075d01c01cb1314b8627ae80223f74e1607051789a6d180e0be724e3ab6c07276fc301ee2200b6c4f8609c3dd460e3e0174202270229a0eba05f7396591383)
(k 8 12 0x2d4d0b016889785d981aa6e18e54d115b0ae1f35739381e937140f97a8b9936f2c879281796c28f4365f47dc9fe1389b73261e22390700e5a0f30856f093ff02d116530c220511fd28509215b36c11016e201f3c229242de024b59cf46181c7703cc3d5020586f6fb0683e2f4d185dd7748242ea586a5a7a01cccb3772901e8d5c270b41c14d0812291e838ae4e7ee02f0c1b07b32043dc0799c84a5a81a31f8301))))
(br 102
(br 177
(br 113
(k 7 12 0x1c445979166baa1866a5e209ee9861864e571f7aa760ae2c2b613704ba1eeb882521619a91e478e92e30c4e280713813b086778b309b8435903eca185fde34289aa18e81aaf8ea8295c28721c4722259bba180a15902849a9097a8c29fa56c35f01c612f10c07a361828c22f52068c40b2888c21305e372f58900e9f2e327c55967)
(k 7 10 0xee134970c090703b860d4cc17b3c38984483a1f30a1f6101c3383a4d1849460ec74d15961053f18625c92130b460380a5202e187fe472489c2544198380b524447f4291d3529cca9b4791c0d7bd2614247c1586ea7093910a3a364cc140276f5a7d76709076101))
(k 7 11 0x6a0147e41c01fbc147dc073869fe4a57f83a48c33573857f97b8bc141e4cc3002efd83f69eafe4a0e7619875862159c3e0bd9e1c4c0b20f46921228d4419964ed841451834e40e066c2760d63ee3bc31243f23b07a3050e7613b1d413f1ceb21c872860343e25fa1598b2ec0219f1456b210c7c4758439e940e7600ec212130bb6187007e3615919113f37))
(br 177
(br 109
(k 8 15 0x3b8ba2e9e8c8222a61938390d6103300e570b860370d854325ae8a8e98517d74640713e40e390d610642a1c8bb1f6ca30832617101529c3309594e6c0d534bd41930928c39696042ba7a068d6cc2399054c20f0adebae049741909aba2b860151f6ca9b611ff02a4325ae8a2150e40e1fd0948724f866d9d24d3887c85f0539613b03f4325aecb81aa7c497daae2a8d6cc2d25afe875090c223d64d9581c851942cc24b5d8d00e5d70f64a4c327309f837154bc6145f03f6874c7ab292d0a6a4d8308fee582f53de9850d03bb7ab672ca40ff2775431f)
(k 6 10 0x15ec2015841ee309d87c9c04d5f57595d258d45461088fed7230894ec16595743b5b570ec0961885d4b95d070865e352f80597aaf9dd782a2eafddbd461085764cc33b2719))
(k 6 9 0x193160fccf42c73e48e92f50101fab63f307c53fc764ec20ba0357d0c0444540e38f6111270bac223d84440729013f)))))))))))))
(br 170
(br 153
(br 157
(br 151
(br 169
(k 6 10 0x2431aa6830e12b9f1b9e8b805a99521f61423f6a64205b66be1b83177301acffc04ac08fc266093d039f27c026e2a1b86efa127c27a699fa3)
(br 129
(k 3 6 0x3a27c6c26355773)
(br 134
(k 7 9 0x17295335029044ad7c2886a98b96896198be68210d949920bb2614dc295185d4c1ae2c710b03fea242526582a434666020cc5c08ca85f0fba94b07c13172d0398fbe998297d17a303)
(br 124
(k 7 11 0x6afa3e221f694a430c18c2058b888111706c04a403652836517069291b01852b01f2b29055a40561a5517110aae252fa0605e7d060b94a28018d4491a46a247d24088145b85fa3fc20fb29462c5dcc0bbed181f4047f240d08814c101172953)
(k 8 11 0x9e0fd54c04292be2a3741b9fca9c3cd2f24a40dc8524124fa304b06b8924cc8305c448c01ba6ffa5fa21837054c2c041104b7107fe66422a19809481094998432128c29213307d29015f490725226ca67caca30523a01215319a3f93490a7c334cc2e52968b1a2991ad615cf8199fc8681f0da7710526610cbc54c1d04c8c7fc4f00d3908464528d4c2429a184b0d07a83c4734a116dee3197886d4811392b5f0b35)))))
(br 131
(k 8 15 0x34b9cfcc90c7c421bfdd8da084c1f813d6346cfdcc2464a38863601b1a069d8db9a08e8288da0882123a8b807673333f5b9446d04120333f5b8d2a2368207886c2475171f199022ea0d8fe4876215dd41b41731d0526c17130fcead6468ec491fcb1d8a789e0d8b81b0906c5c0d8485e14ac06c7d2c1f1f103a970a7604a868492e6d9222ea098b70eb98fc43b145a428b7da2dcd3cc51491b412d)
(br 141
(k 4 5 0x3254c0be6b59a80b6b01)
(br 116
(br 176
(k 6 9 0x2e1b4842b3b3302c0b0d80cb62f12153039b2853332e0e2ff7820fd0b2104f41633b22c034b2549)
(k 8 13 0x1b50a49370038b2d076728b0730a01cdbecc9494600e5ca3019b0face0043bc90ef45247d4604a922953172d1105c66cbcd803d101b35cd01998390da5f340da08280c7c404e68072f373214ccc2e036d03862c7d4c1b41d10037d5307d855314a08b96b989229037a716418d382589c858225994a0c293b0d4720525f72e06377dab06a2fc10d80dc187a801c2d0906920b94a7d97a81720d3fc41691b092291b6f7d305e06fa5a4ba2c4bc2968168d949d8160a4b46e0c42a7d85219525fec6c723721432b))
(br 111
(k 7 10 0x444151a980b1502c6e05c69e846c4470450d47548d8824de8eb8ea22b4836144755cfc690a23a4557416b8a21a5446f84cc030accd11cb6646c54b5db416c69b46c2d1d544a96d9b03f1d1fb57951773)
(br 176
(k 8 15 0x6485d943256c84a417730d49b0103bcb0f70b876174b55819de9e92084a44b88d2b2286908a60048c0547cb114342c03007337646cd8011f4f076c68a9608852428309963413bab490da2e0a883bac61a82e07360208680e2c41b35f0edc4353f3ff0ed255c1c65e644bccc69b4468ae5420d5a7e64ec6dcccc172081b35cd036660a02e4236043ba5202a64c9d41b35037320a4f112428313cec4fdd014943)
(k 7 11 0x5571ae970117073351d03b15a4e48a54906ec45f07ce9c1f3a5c94b3845cb44a9f8837c23b0302e10896e23ed09b2c76252097933612c3cc17c45f1a1355f0d8b8069fcd281b4f52bc92d49011f)))))))
(br 162
(br 131
(k 7 12 0xfd26ec41b10467e6223492660283e868fa584c258f82e3f172963e669206ccd9c440d84e963e330363e822586d9ec4b41484f420f90b401d3d43fc4777ce8370a827b6209cb5260976aeb8d7104373b9138fcdc44741e8a126c753b264f1a07a4e0fdbe8c3cda41049c7c0ddbe345a413db14f)
(br 151
(br 124
(k 8 13 0x113d2350612c7c45cc1a4be96fa8d29001a971a3f4f6a22cfa3f4a42aedae0131a1a351f432340343ea7f23e221e8353f907fd8c7a3f620223efa8d29334929417a4838148dd38d234c281a8e3494d281e7c0e63e2224938e2520a43d41487a97fd287e0e1a2f7d0302e468ade82e2231a34088ba482e164e0734b3e0d6e42e0b99827111f7d096fab58d294500b1f7308b431f9f78738bd18d01487a86d285e051304206050a48e1f2f077d53)
(br 194
(k 7 12 0x27807b43e2098292c00f687c40a860d12c279f8260246e200801b1af35281f4f05414b12c444048c8d088036266924581a9fc90c34449e02632225ff0506a1a1250a230d5fcdff4c1f1301a6afa02a6258390d034bfc29a53545)
(br 180
(k 7 11 0x29330496229a52180a352c664192e4a5a4fc3f81c041a94a2c6831ab80292463707cc62f814bf8fe434d4e4b701202ae01a8f4e32d20606a1a0a54a5fea7013920da5149c270a8320f424541929c564c25b5ed81834809385423d293c271d3d376d)
(k 8 13 0xa6376d047376d950a40fb277f0d400ed4fe5d68efa3ad4e031a00d01471ac680a02a38130681d4c6e024e054149e428e9f8020e9bb680547014078d368d80ec6a954cd62d44000ebbfa98de348409202a71a05e3201279bb6c5a188a053d68a22821475ce862c22949f8dc8531d470be7f0d0528a248523fe1f0deb21885ef3e96abe334392129452d4dca65fe031a114bf4ae290c8294535064133f105c7d17e94803ef10cdc6484047d1b88d21531fc0d1c9c00a980d1d255160c90809b8be47036d4b))))
(br 141
(k 5 7 0x250c2c754cd40742d4c0d43a990b532701)
(br 116
(k 6 9 0x104b46d038c66d219506c359b0530b2703a78220700a08c16164c6082a985b6bf89e9b1b423cb0b13c02c283206db4600db52c1c8e3d69b4b10aa629a788b985032f2d7d)
(br 111
(k 8 12 0x8d33418ae4ec603a4f361b53036822b828373d1d1474a7f036d0459f0fab55a4b1518083f3d162923ec6004b4d203e42931a05dcd46dab60498d0a63a16420587dbf82286946125361a5a7f36a0bfc35fc1685b621d0da57d271100300ed42981cc96be88b8d430865390cfdc4fd397cc8733da460173e10795f57cc00c6a182090be8189b2fb00fb276d4d80a3803a10593e00e7c2381be97ab7886023ecd968687e2d208469f17ab785cc9b6ab8d74301050508d2933e3eb3206a3a34032d1b07)
(k 8 12 0x1d2fb274584f23990009fd8be845118085b181605c58461790806013f7d530028a13e4c2d45bd09e921688c3683621f4b47d210342d4e340311c2712c3d4066c1a8686a963a0044b273545000c586d281c16d242da49c836e36a078d0649fca5da822b786d285e0efa01cff22dc0c5f4b1a9fc8521ac7c8527fa25adc353fa1457d272d09ca6139ab340f8c8725f35010746bb6d9db41413ed8ce05c043ebe92532d4311))))))
(br 177
(br 174
(k 7 11 0xe61cc4c99076303096888981b4934acc1b4f302a9269d3078b02c6d13016a6690705b1f09a58897fcc2fe02636920121eb82390d23487ae08e5442c8b428b31304c37169260859680b2739d58d2348ab1b2d13d547dc1db9612b07a8b1242c4424c482c01a4c5b1956612ba9)
(br 183
(k 7 13 0x1b886030583f511189cb7f86d391b87216263a8923995db41480ba9c85e26f706a9ee01d2f1e5351f0d12c1a8faaecce42f0c02f6f70d0b055a4b437133a6072e115cdb41c4b9880b07530921623120d2e2490d2e2dffd605822d2491b8980ff6907950005ac45c492162702c226375a9)
(br 111
(br 179
(k 7 12 0xb310046ba4e7c1c22cab98ea01cc93faf52da00c4c050764e7c493ad4b188a02d15cc9f070048a3632e7c8e49036901d0d1a4631f985b0f51cd9c9e0858010dc3edbf4051f702d451f73fbfe805f79864c496917fc146900c143ecfe7e62284f1f0a8168b2615e4c049505b39f2b)
(k 7 12 0x532380751c999ae692336e4490101f00c5a9b2cb8cd4903f5533ff11410cb66c039a921a0caa67fe0265a012b49c10b045571862a029209221cd95ee58dcdd40f764a603dc2a4517731fb114853fa8a8675db402b9f618fe8961a922a1917c0705bf80e03e580e9f73e4f89216578228cffdae27cad2e2d49308d8003de6600e5a48a8267bc7d456cb49570369))
(br 102
(br 179
(k 6 8 0x6201a05a99563022cccf98985a40a48a62fe72002625218b08c26b92e72633e3081f2d13ab2b)
(br 169
(k 4 7 0xd63d05a3d0f722b98b86b430982e6b3119)
(br 189
(k 7 12 0x2321f1983244afe82d0eeaa250f475c4304c3f962a67c00cfe199a48ab2d6112a2253032266169039d5110fe726acae1a49f98008c8261f49cb03a8607465ac1f49d10490f71fb90491f2d0a44516afdb7f8561247e7dc670b47d7ecbcc73ab33067ab2d617fd02af7cb8b44c491f1865185b2951e1bf9a87eaa3011cd1207c4d869f65f2d331561d2d6171)
(k 7 10 0xa984c39a48012b29c300f98f804a4acc40b98b53071f056a62602b01b903310004a4b4c4ac004c62d4d965c0d6321733e334e06620640c4c009322b6f0a4cf0c260a5fc299f0025256626a0aca467612d69))))
(br 210
(br 84
(k 7 10 0x310ed2c5b2a2ff91234caf5b7f8161cba89260858333b0921ea166a3042c010f82ede92612d95c301ea160b70c309d82dfcc189493a161eb36185bfd863082dfcd17320ee84c207a85ca95801750c4ac24858616b3b11a9)
(br 66
(k 7 12 0x59d73423858ce5eb836600446155bcd70c119a988462612a6a254d5bf0c4949a8c7c27820c5a4133b3392e0c8fd92ede16b9dc8c3953512e0edee04da4089d862d2999554c7881e986a0697885502cd74c3d4149d4766a7204a999ae19d8088ac4d541274d5407aaa9ae185e0815c070ca31f099d8991318cb9d40dfc9730cea976f9d)
(br 75
(k 7 12 0x4b8ea0f984ec750dc06763a813033b7f0dc37b35f37f70cd13973a8eb660c65ceafe5ea25c4c75046266169af707cc24b899de98798618fe87e8dcc10ddfdecc0323a5cea0bfe0276973a8099d9c8131f03bf10349da59c8311f037f77f2fb07d2e759d1240f809d84283bad86aa0d2d3a8033197d3b9)
(k 8 13 0x1d4058080b016fd13cc2760ec3f46e1bd9bfb8ea3a9f88c2532488efe765ea1e60c43fa1fa37304377f7b307c0d009d9d52f3a3a8660fba926461628c7cc211899de9dc86b288040595b298204f047dee41270dd41615b2b78161acbf41e63a9fd9f88a63fb652f50e5fdecc09e08bc4609d9c80c656f027824c81dc81319b58163f15114d94133b0c4a23b0f302c0b3f114d94133b3fb2f507625cd9c95606feefe13386ea2b87c267614cffc116aa1eb86d6490bd335))))
(br 84
(br 228
(k 8 14 0xda2ff862329ca57adbfc4cb186272016fe672ffa6ff45a181f0b0926a6d3a9ca7c1270424e087a85a249a9c858e6db2b8604faa13d56d161a886321ea1a09c0d7f33199c1473139a9c84319371d04f3f613ea8059687a89f6fd05803161384ede66fd0d42c3d5543404e5a1a86350d744ce72279b8b82d3906a02df89ced849126ffa16732a12662161242f0c3d7042300b01c33082ce9581f608bb22e09c5b6f72b3a8e868566d3a849111258c0516c3d4ac2f04118270b052b9da9)
(k 8 15 0x19524310326206d20317f33943132c7526aa6cd5954c959388ba9194d58b4c9598624d48927f307aa2c039b4c8bfe4598ca95b7e986a939401f285a733622dbce5427992b4fb093121258c4e09f5ccb36016740732560ac9cd21858c612b31957fd4ff0ab08a489ea4c2398e6de6302b0b4901c309c15a674c2b0d1c8b8724a95e0895c3256a436cf8b4ac0cc43e409d0c6752064070cc2760c5bfc00e2c039b4c989589200732c64c9593d4815857321dcaa4808736d31c30fb))
(k 7 11 0x61a5cea731849c29cfed2e0680859d475270f309613cd13f04cd60837319f0566efeebe6028ea5f31d4349f2963a9b48d3ccc330cedc81f07c042c7329b682b232701f2923189ea5d40c84cac0995a9cba18da032861b16a90aa2e0b7044c0b30a78750b192b2f)))))))
(br 182
(br 116
(k 7 10 0x13cc042725f6021f9783e246fa05efa9e3095928960a51643259887dab07c4ca10f0a195e687d31116da2bab07d4f91f4becc52c0e5c27c83d62c6d951b456368db16fef661b65456b32f501b6d8b0dbb236c59bf52e568606dab5f90be7e431088acda9e22e0c65c4b9a096bf25ea3684f94b5f92f037d55)
(br 96
(k 7 12 0xeec46d8446f692e3e21b6861406938444993d8b08487ea0762f1b18fd2798d9628d0849c13c79962ff2da62323a02a62038e111311902262132f9a2484e09072357fc12484248936810a4cb958c888cd552388d2ff0fd10a1215bb2347c06735bc4660b8b557bafc8561abe606c653e403f4348636165cc4042749c0e93b7b081c938e82f6d17314f)
(br 186
(k 7 11 0x52b52fb1793e2e4ae1217a87d414d3ccfd7e47df4349f0eb1f049fb86d09027ac35f40c2be656b5ed252309f2b2ff1174e22ed7b65c59c588ff4fb17b8da34dbcdbdb176a4a36308bc6145a7ed4030d32a00c6e2ed4bfc3e8fa42162da123ea2cc67c0c3a1a8e008ab1103f57d8b530a45306908b1279f2b1f0acfa3e868db460fda4936cb6cf988318ea08de174f6155)
(br 196
(k 7 13 0xda36a7f848d84f004a71b19310488a5ff0a755191f40cc42fa9c6c7d03090d210532703ab01727e0601692901547cbdc0e84034912e3603f23fa1f53d0aa8c9384f02b4e0742509a4033d196d31027a10be9527490d006ae492309c0093bf98d84cf8b109278397f71b02f9398862fee324f5561)
(br 206
(k 7 13 0xfa09036cfa7b97f813ecbfda67d1c0522151b4a7d83d4bfdf4c40c23a780c5ff46a7cfe43acaa7e9c04a798c2fa3083f43e8486caf59183a0e83a22125ff1d63ac23e8fa020681a3a8e007e908086bec6853af818195f3238eb698a580762d3e4a5c80d7fb44f93e9ee1a22824c29f2546d38310d37e818824353dc040c40c09450d4708b164a01abe02458d2ff1b)
(k 7 12 0x99f12342366fa0c436548c0a486cce217cbfe242f98846545ff0ae3acd1106697fafc9c85fda668698bea585f0559f9b3718d0c91d610343a0325d2cc62c4fa281222612ff94601c59ac6d0072f1604f3011b66d9c6908521b0e49cdb3e634e37b9466b09c86cc399ac0121b3710bfeaa1fa84b6612a7997d2e2c5ff95ebb5))))))
(br 137
(k 7 11 0x64213d5f2993989a80caa938a64a22d26a6186763230cec7a0fda909c398b14dae04939fe8e2d616226a3a148a64a08dcc3b6b0ecce520a2e293671dde876935335cd0389db5888172333de80657ce4ac9c17e998c10b935301)
(br 132
(br 131
(k 6 9 0x751903b0bec7c351c3b138d80dc99d8779d8d9ed8a081bef0749c34f789e4c219385dd40ec740ea4cec03f79ed88da08283a97fe9b3b1bcf407932f474f)
(br 166
(k 7 10 0xa4cf6c779486e640edfd2c2c03329993b1b4106416da18c15d41246d042b1d53e2b430da32360e83a166d4b00e9f6d158280c985f1984f5f1f065b45f0be860a17c3d44365bf893529616020561602030666936808d8bd0b36a8c760a82755b)
(k 8 11 0x634010685852368aa584f8d2081711972d44510aadcdb4f4037433606e25c63a5b86c2d9daf808c9723a8192b5f0a38d5f5b0ee4c04142b0da0a820291c07c467365c1d82a0827d72482fd085852a12153132425602b752862ae34bd6306090a980ad8ab8d31827daa08865e8688c55bfca246c056c55d98840127c684f8d630823a4f5393071121d1904b935c85e5cea1268a96a32703111f)))
(br 127
(br 197
(k 7 12 0x1d4559d849353a9f898ccc5109098d234869154901cb825998a8928d172d3102d28838991a63620ae5c63750b66b8d319982d6900ed256261142c5a01cb8450b02e8a5a975100c4b2d2f4d5a4c4a41897a253fb062af7606692ae196935019f0aba3cc670bbfc9fd843570cc96037f90c432537606692ae648cb4cb976172d11)
(br 202
(k 7 11 0x762a0178631650166524e18166524988a809451db9de80dab9d8365a750d202de1d8ce45ba80a1802057722a66054b402061fc6b2ba122435ab95cc9d8982dcb7339715056139701033ac020085cb451249acbdeb2e69cd514c4a400bfc91a252fd0072e338264397186060292325c8259980e5c0cc7e50a1ee1d35570cb982b430ac4cd95882dd110c96aed649312911)
(k 7 12 0xe9a888349d8d600a488ab9481287b826ccd25fe41efc23fb1102197ec288994132194808b85301006267610c0602086570a67352ac8533a1cb888c811b89883ff3306266d22ed36010918c6de8bd31b115)))
(br 116
(k 7 10 0x372e0dbbd546411491f44a6d19e5d2c198de198facc8d8239909e46fa7e0da5eb2a0fc1dfc13cda7e5f61f97beaa8bd6703bd16d1b97ab06caa2a8ad160bd36fabe292178076d0f8da2f425e8452614251a4311f769958aa2f7d292d)
(br 111
(k 7 11 0x443e83b682b49046a407fb6a3938c60c784d2220b8d1d72095da5b424e58565ee0ad2447cb2d4bdda41aab828a92b08f9654959888ea96d0d279f0b50d67cc5a409e4c1db4368b88d18da07e4c4fb2b2704e1f72b03efa139597ba489f3106c1c6da12f422930a06e947d07472d)
(br 151
(k 8 12 0xb86d2fb228138d8c95da67c6d0221ea0cb493d18454706526da046a65d2c2dc345cb40a85c01d1c55a4b4709fd9c214af5a4565c7e01c54ae0fcfa0f2615cd33e56da66386ecca13fc27f61c2925f619ac5c6ee5c6881a99332d3f1464fd09fc93e5f6044b53e8a4e3e01e8c07ea65d2c95159686316a561a4e055b72f8ca4c572ba16d0472703ea1feae1f9b84bd49331527815cfdaa91c079719699fa7)
(k 6 11 0x2e750ac94440bed2c41ab736d04bcfd593813d59fb18084351410eb9423f7564e63083560d96d8838b1257080b495269466b1bb1f817ab0961ea7f2558acbec11cb47fa2174527111f)))))))))))
(br 157
(br 131
(br 124
(br 102
(k 8 13 0x1563f20c0f73f4ff0fe8c21c68a29b7d0d01a3b106123ee0944cbc53d4130f371362e288488e28a7a8433f03506a20563ef1ee0f63090944cdc28899d8f884a2ac683f2889be801024350c137d02a9789eab48264a6e1f8871209bfc8a2921f9882569832b2ac3a5682805db0105eae26770a12f7449ed00205ed0697f83709214150c129b924513bad0ed1fd8520c55888fe8b899690901a3e014b2b5f00b566e8893b431d10b561d2ac891dafb3f10040682a8a483ae52dc3a0a1453e051f1254f341)
(br 82
(k 7 13 0xc9414705f6e13cc0fed7e5c47f2835f111f0bd4752c750157c113111f245c5f0dd1d5dce47417dbebbee720fe97e88a186f5f218287543470105e6e750a2a1756301175950a2eac7361f825aff5ab65428ba9058d5c48b5c910fb430109)
(k 8 12 0x31d3b707981d0103bb7dba83c55c5c1453c5bbd6077ba735ab2be00b4c0cb9301855f139078a1882278abc9171043f47f4412b40a02a78a62e1eba609811312141d2b1a6b724251317375508e2266c623e9e2788aebe0995e1424bcb70e96e2badc3e1e617a93cc37ad1d7529dd226d3c47c1fd937c23e0fedbe6dc830de3d45ba78c9b74045d7c01192011f1a4de348f9db9080306129120f87a8fe8c9110ab924a6e3acbc1f2baf9cd58ad2f1d854b)))
(br 109
(br 118
(k 6 9 0x66569fc8ad537d10c56eec7f9c89d589dcf962330a5d5bc0bf4ee343ab7e98168d0f104193439d16e1d5f1972686729e08852078a990653cb0b31)
(br 98
(br 81
(k 6 11 0x9b247ac3a15b361da102ca431a3890b6c6770d65b29750741a6fb17ce6c2e74148e9284a2626ec448d18f99369e68309)
(k 8 14 0x13a4f0fc8e2503ff373af60c7229e683090517b1467e7f7120d2a26b7b47065cda4545ee740fd7e5369e683090f926c3acdd093746258a62b9d1f4fdd3c4a3146d669634f5146f62e12a74267b2909ea1220dad3c93310224210a98c6ee31a8dae447ec770fdac8d236d49b9106a7881fafab591a9e23aa7cd0aa123417475ea7ee0fdec5ca711edd543e49d2787e1f87f4444a9d0c51dec0364421b5cd8f98912b8309db2fd00d915d8a33612b2094dc12ce89b474ec9844a79a0c3f491245bed373a76377b1373a13fb5372637092244cce8259fd7ff1333a3fadf655419f))
(br 110
(k 7 12 0x7eb6e0f913b6e5fa64c28252b2b63d5ba4e9571a5b9291b1ea4e96f1a3b932df753d7c078c48748e17d1f3b2639d17c639d13ade1d7b029d91258e77263455538344f932240a5fe3486920d83483a76b9107f1fd0f5076749120e7dd8caa13dd3b06341a789f1ea9fa0e93a9fba4a660e812a99deacc7921fcbec1d4f305f63faad437b75)
(br 102
(k 7 11 0xc51ca633021534723fc74224843490a39feaac3a76198ac330ec789a497244da0e140ec29b83a2509b857f0d69ea3beda79c6a9848519d0533adf23b8df2fa03674ee444e8a4c67fa196868f561a732d2a3763e91fe729f1d41)
(k 8 13 0x1fd2743affe18cff43a821c964752366e4d2212245d4ad2b4ad26dbd7cff40e97d9369fa69cbc9051759b1d6442443026443a828e37bb4eb2387475bd8eb6eed9fd7ff11c3b96234a2eb360ebb77d5f30b256be01133917b225050c225bfcff4e13e4c4191430fd1fd244c953bb4a78f1854d922ea1bc51c4a094ed1212993ba12ccc78c28593b9b03fa9c48443e4b2ea1eba60885e231470e869965f03abe286489225e34e2b47f121113c96143b0fb07f6df264c8874494f753755)))))
(br 118
(br 119
(k 7 11 0x276647c43f0f15abe3a0e83adf60f1074351d5c5be98244c52aa4fca22881dc29f83f33b7026e61da48ff27f6951991f1009f78798493fd3315614fc1fb7c87c43fefb70e2ae077deae0d49510f0bf5a1da181e21b8887121e43c437103e626becfc403cb64b5a9e60782fb3b0f968a5427ceeb43b43997f1d1b)
(br 129
(k 7 14 0x18e98d3130f11243ccab7853d314dec0f298e9880f0d574715c2407ea81aae2a5cc0f117d4791d35e987822fa0b31590f29ea85548131f727a8a504dfd3d44304c28763f312d4cc8f88332b9647dc3fa234993f8ae4b523ee2a6651a3fa0984a99a9d51f12a5a65509b7c8f23bef0f0591f59914df4c43c878733b4301f9cca981f2630f3ba91d1b)
(k 7 11 0x1d87dd0a1d1175a130f1b0495f394e82cbbe641e920923e3322487b48da882a57e55bc79570746c1521ef61d1b251ec152be3a1aae03dca21e01f97f0fad218fe83a91d1b3b47234690f3183a0bb7d863510a23eed5599d5775)))
(br 115
(k 6 9 0x4a19ea8b9f898199f98957368e0763a66754b01e23b3acd8d33f1301d730fa8ccfcc48c1289a6c3103aea631887a8fe9363126c621eba61888b25133755)
(br 103
(k 6 9 0xa57eb495541d470dc6f2ad7d1c2990aef56ea961761a8e0a21a5b759b1fa828af88cfc6c240f89b84ceab48d8b74789b8514f51b5513)
(k 8 13 0x1b9295a2e1301ee8e820ea7f6aa086aaea0393bdd07e4fec279abddbaa580aa1efee560cc77ba863743e267527e363c8d1793ac8c533ca7a88875c7e91d880da8c68a2833b0d15c07942ee5e2c603f5fd5a0dc975477b06c2895cde46ea0be1f3279b18370f57230b11f106af87d46cfc241e98c2452d88bc406e98461e65f01bd65f6ae34dfd5a0dc94701abe6ed68218d224ed0c05f51fb1f133892ace289afb3f104a3e24300fab25ad076449ff93d4531a5592d4a7983b1fb01e772a05f61e85ab06ad95239a7a8ef3274c3ce66607d5c4552fb07d7b6ac43b1997f1b411d))))))
(br 176
(br 112
(br 101
(k 7 12 0x1de1f1009a9072f32194657302d258c1e879de9222a0dce6459024356c2fd008c621411229223b99ddfa86520878976520b99fb87b8820451c00ce8443ccec5b1fb8791bb5035570f99250210f950941e179bbb1bad2848a4808b9062fa7d066a05f6fe5f0fb0965965839731)
(br 119
(k 6 11 0x5597d8d8237b1241197db18089d3b1283f9f3db48050f2adc47b697f90940a5f63608e1b4b92660473268adb68ca3d631dc043f65834477b1b09025237b13)
(br 125
(k 7 13 0xfd2444e60fd2422d6dd4a4e6de08c353d9b046ea0c61ee1e6aae010901729690daaee677aed2403cd7c7e1e4c9b4ea521b55dcdbfc2bcb892033a0fc3f490f001994f5290fd365773710421a368da1f6009099213fe958c952c6d3c816319295cf9e99812bd9f89805b99f9b47b334c6161f61f8c91f76d9f31)
(k 7 12 0x3a8d29b0057b351b06d6f5a5c933098c42adc400b2494fe46f7f9330cd6f7501b4a25b3a38ee035a1b67c6d0f091d4261ef9556368a5a7253f7331b4c4a40497dd409471ecd43fc998c65dcd5c6d00b244fb698992016e24901316f0924a24a84043a88ca92e6d313306a1e3aca8c424971317))))
(br 132
(k 8 12 0x294b0146c02ab9dcd20dded334b02a4b181b516d054230e915ec06a28493d1c07c4b6b2ae472799a6fb6e90c278579aca09e930a678d218f8577303b91cd290a99a5cb84977148235bcb322923e324ac922a020690d07a7ccc6c3247c091fb0d11c0d218d998e93c090d8ee31924cc8ced1dc340d0f3076927791122ffe149b72f750c041ae1e12ae1442466431b0869e6d010541)
(br 102
(br 118
(k 7 11 0xbb99dc199f88134f12b47c5fc2379532e6291f30f0265cdb62c7f8d21530942b904cc83128f8cc9061444c8b33250f18a48825ff1044c0d2b663efa53441a97fbc3e650c8307a94ada1a41f9a187ad2878869f13e4abe124a49f250f43f2497f27e247c664ccec3b0827f32079565e27708286771a062d28d0fc97bb5c4c9ed0c07e63e2873266766a1a62d321d03d4ab8b0f2571)
(br 97
(k 7 10 0x3e21d869a8198fa834d43b8fa84ab853970351c12066ae3e20f869ab982899879471f7b03e111f110c34d4a40784812c58f88761a6a7ea0f8879035de347c0d0357c0d1f50901a3ea27e66240f887929da0d0e7323e2fe662fa44ab1f117fb4090d4341)
(k 7 13 0x3d8bd664d48266005da4a664d4491249eb3282664a0f83b1f0345c7f06a099a389b0681a8e069a8fc5c7b06a084814ccb481f11ec474406909a4248b1c5fec0cc7c4a66494d40427722991e447440d2f12cbe680f8834254404c9544129ae89483f17c487e2202949993307c44c945c29894766a7eab2388ac4907a9b4576a13e66d332489324a3fa16ea648a4a0a3877410901)))
(br 92
(br 232
(k 6 10 0x750989e8e0fc768f5991ba87da1044c7c41077405d48c0f4d9d4430057c01752ff3506a1e0091809bb87a085b5700ba8661fabb87ea1e761d84357098f893c0b3107f063b0f4905)
(br 242
(k 7 15 0x249e8e0088d2357cea27d7ed4016f3950feda1f60253c4415f4db2c41008f85a3868004bfd7e6466a345fefe5f02c10979c6b886810eaa66240fe80b8ba9a93205eeae7e1e03c5441928b80c4bd4de2662a590c45c02be920084ca3abb98027ea760045c013f553017956f0540403eccbd4595f048e35a2d8f50d5dd410d1c079e84ab80443134105)
(br 252
(k 7 12 0x3a9924f4709882010829ee3c8f883ba07d822af8abf47c2ecd1c340784b7462082efca20ee8082f985f684a3e22646005d410616628a18bac2a090104f35f3a52cc43dddf51d0d3503c3ad2b18add3af100f471aa1ec6ae3f50081605a99897f81e05808fd405a99880b490a5570f7563b318cbfe1fa87ea5ee1fa9d8c75a661f94cc7740b1305)
(k 8 13 0x41008630fb002f60084802bf2a8e058eaee009d9361f8989e60b94c8d77e50777404842cc4c7c4948c024043890a7f7d4694d944f71ea4f802be008024a565ff3226cac01717500ad990a7f94161587d89f6b3710d35042e6531c53f41527dcf5c31770c524d73b89fa4f14f5cef1fa15189320ff59a49e83e60ae5b449e13dc51292b6449a41dd5dd4a61b6dcc6831fa27a48c4ffc0b6a84a9f9913ecadb30ead56f395710f05))))
(br 82
(br 242
(k 7 14 0x82048540438e59e43987e8e6e21cdb43ec2f50b0414f33f910f7c421b8efa87f794469e9cc7eafe120745c1d1f1fa888751f98e8731dd11158c34c1e68a9a883350b812e61507d4828a114f2110abd8b31f0c5cc2a6a411d0827f275092413f9a70a6413f9245d50c0fa08442abe028e23524369faa98028211d5c7ea013b05)
(br 222
(k 7 11 0x49040a8798e32202104022a105b415255cdd4248c2f8087605e5462f32e11a3e3199a56b190a0c553cc155f754b0f39a07eb36d95900888022a1d50cb201228485f07f2df287361e50c23d4fe7bd7ecc090f9873750e662f2ff21a2bf647ab7c9fc8fa798e9a8e628a48ee39bc862a20ac18e86f0f0543ea1d025058c628a0eddc91490147)
(k 8 11 0x1258d4012582c98bc9a87931228051cbfc350d50c357f0f26a2221882209f9af9e47fad470d43b458161fe1ab8af82ee84f70047e2c3ba510475090541202861e454129601fb87dbf98bc91603edfd2c5b0823bdf4a126a9e63a81e1618c571aee158e6173e004acea194adb40f2de4531730045422c56e6622e17060cd4b65310cd2b65290533122c5858731e7662c56636d0fbb3)))
(br 72
(br 222
(k 7 12 0x8e238f884f470997812c580992a49fb8f88891253dc020bfd262d7c07987b3412a4c58f8812c587b8cc8712100fa487b90c2ba49fc49dc882b879ce2c0fa5007c5ccaf8f863cb044fd0dd4d4094f5dc7513cf4451520878115b1889ec641c7a835cd279643cc088583f3b89914913c20e2d9404e2e0e266409c4844ecda388ec2c95757323)
(k 7 11 0x62cb21a4a5ec4f0fd5643c44b286341693abb871690d4ac2f30b04c651f490130f65133126312ad23f0f16c2d245438b494c189f11c7745e47050595b0ad8ccc02cbfd7c7cd46318c1e641ee9987c8c94430048a218f9e88e0084c8c6ea7a82601d743411fa8692dec84999ab293b))
(br 62
(br 222
(k 7 12 0x1d69c863a82e156df23e174f472f07c44f34c9d4bc010ea3a1e9f07eadf20f375805657c01389d4010057cea5fe1e4c47ea3e2866a10c7c250fd4ec43713326d143698bc81299806641dc69b6457c3c863a549398f92a2e00fa54690894cc4690a0c7c73ad15754b0c40132b36ea24808f8da754d8c449011703173d11cf3449631523)
(k 7 12 0x76251f986d4198e8846351783bcb56a1e6877248b83111151488615086d252dfef60c4d449511124188a48f8ee2fb23254c008f9922e93560b80fd5643e96be0edc50c493f3ef03bc91f0bec83b4ff599564ac612aca2e3f5770f))
(k 6 8 0xaa388e3e20cef39a0e99aaee610fb49e22e1d43cc4f12f9cd817335f218aa587b07545cc21a784af62e0fba087b1ee9ccc2513164bea41431523))))))))
(br 185
(br 151
(br 169
(k 6 9 0x5816fe8bad1665a0094cf24d9940eb5f4ad057242db6565e43ec02808542ec907df5cf33e45822c66bf5a2a0601ab41d0ae4803ad5932404ac51796b)
(br 134
(k 7 14 0x15a569b94c1163e6be2a565a0371ff5f151e4740d75a570a01765418f8b22a56be5a0f87935884cc57352c1d6faa2b21fc56228b1d3505c59510f8983a3f88b711c5ac6f212b1503324a60e484c96b3254c64909acde14170316c56a7f9167e61f60742a7fe238552484516b3301)
(br 124
(k 8 13 0x36fa2182213550229ea362e0081a731a8f802efa227e220e2c22ca3e3e2a60f992020361f1218b10c146cc862d942190c682f137d3706c1f05554362e0d80832d997a82b3e192d6d210b2d6a595c281962cc9111f3505432435947d2c1f6b7ac608a945bc089f884ff0fb41b28f8b82149649ae43759063e2e02be1c4fa69110081f5c45c447c711a3422fb88ff8e213f45dfe42ab48d4fe5bc540c2b45fac0ca5fa1f69fe831f45)
(k 8 13 0x14a6e42c94b04890a48a84b198a87f242102abeb733146beb76b805d96ba7e8b80aac99b580ab7b82ac2b04540c8e1a4bc90b0103c5315af82bb307a87f9b037114c112b2100f565334bfa08b2b7b9266b6b87e21e1e62885c3ea63d7f11407d3fd960c1f716f20bfaca23c8a2422a0cdc5961b0c92bcfd0862e514f55f01690f2fe7d01e7e6459f0d139b30ac6c48886361ea07fccc2b5f397101e2af2d60cb6656244ac7fa73fd8d879179925fc3c47f1583af2668d251334539218d35))))
(br 141
(k 5 9 0x14c93580a1e4aaa19f340ec7cc3b856b0781ea6b26a02e46336b01)
(br 156
(br 193
(k 7 11 0x490086f0f19bd83a4f87c492ce115b4d71148605e16908b5b7522c9525ef440e8199227db43c92129fbb3836a2f5da43681878757d044664a92f60667eed602ae649169fd71b400cfcccf85aee619f454601c5a4801570ea7ee4b01c58df3e1c4ce8dac5416d9451be9164bc292097845b650f1f)
(br 207
(k 7 13 0xeb0ab20cc6d0457648431b411d06c0dea87f416b4cde883fe1d03379d1648394fd45a4ea9ae0da7f2feade0da7fec17f533cb01d6511348b35736aef6208080a0ea58867b066f736c909ac86d9b0b5bc2606648b219cdb5808a8820108293265a83c734a1e42c013b431e48b0fa31f)
(k 7 11 0x670825916a98f8826607d81d37210b2eab735d368602d5f1177505baa6ede0dc373f715336b0100f25390125fd544946e2c168dbe8981719e7cd65a0181ece168b8fa971a495edbc2d1f0ac862cb5dbc7b2187d4c0b5bf546f0597d6f179b6b0100f216909b17016b0110b404954c7f242d358031e4e5fc390a65a07164a0f2a2da0bc0c693732403d1532d7d13a1)))
(br 116
(br 196
(k 7 10 0x726afe710b02d1503e25c6640bb30b1d1390367f43893b34416a185cbc2a00c725e0d5bc4862b320d82d653703ce6cc8436a19f406df4b43cab8041cbfa8cbd0816e88d82dd333402fe7205e5afa4bbf81cc81b06df61400e086db42f501f151cd2f97b36b)
(k 8 12 0x5a6b01e4b8186a1e21625c3cd1672fe0a36eda3586b2f0e30a0a365afa050c28dbe9683c85bf87b97036065afad60e43c01836637150936d25afa1554225b881764f7eb4968d234d083765b30f8b25110b4e20b4e53ed4235c725a1cd0839850bc1e2389ccdccbe8994909416a49780f4101ee25a0aff6093329e603e6400526663c74cfa0603dc4e403c94b40bcb594657db3378b194410f104ae24bbc869993b3900f255b25c7b4199037f21))
(k 8 13 0x2bdd8be2367c0e5fe5dac6e84010bf4022a4681d359bd10046700af8d23632bcabad96200b580219f0801335f150b47b35d16302d0f517df081edf43d54d94170254b169f982d71214902d0b47f43ae24362020e24a923867ec58c28c95e44688dbb7b25c0e6d93c211c797b01cd86d9225c065f63c8d6270447019926b0aca015b036c9324fef841bc74d4797b06a07a7f8ff81ef604a7f25ade5fa649fdb282eb101a11f)))))
(br 104
(br 156
(br 173
(br 207
(k 6 9 0xab03385573f09224b1b787915310d8fe800909fe802da24b7803573607ef31244878e60f7f31224fd44bc8581e0f517da4e58920098cff4493cb785a41ab1f)
(k 8 13 0x11237171cd3c6d791cc1b8bb4cf9dc7306e622e330e62e33e13b8daf2fa13d14f2298a67fe39bcbe9dc6d1bcfdac3580808b7b5879399f95022fa6527ccaa26d314f13f102449848399b4f95188d6020e4de0a0c5f40c1cb7804629e7e20dd12421e4fcdb3e2b804da3996bea7d8fa83702e2484009b92a633f369127e2092c7223702e25fedf43c9f8d2796d9fcb09f1b991dc0227dfc92372a822241e3480d086b890ff121f32078ee0fdf90a8fa06496325))
(br 125
(k 6 9 0xb726fad60f40c1f91e88ac6d23188ba6d73e04266c607e692131370313f699f7305cc600e482d8ebcb29920758c0fb3f6b075e6841d1e4fdcc7b25814b22d4911)
(br 119
(k 6 10 0x608dd540a1981987e080c1664d15b0339f6d299dc040f0f8cf24229d956e63497f4229da26becfc469659ec34b99921f56fe0e73e52d3cc81869ab491b)
(br 191
(k 7 11 0x1243c0853d258c04b1cd86c1c61a05217b16466054f310cade16c34639337889e1ee319b0221a14435952e3b1b1f2acda3a8ea0d2f105a1a1fa396f08a3f114524b46c3690988b8751708c8a32c35a43ca8474440e8ec8eadec01a7e3ea8a12218761a224eceb821b05075566d0357)
(k 8 11 0x248ec347187406078d82b38069fc9a40f243b9d808451f70c67f9251f9b84853c913e5a961dcb4243b0580fb0f7f06c3b0d7d1fe7c0c2896808bbaacb5ec095fcfb361b033247555cda7a48f801b5cf8189bb49addc89530f71214c743ec790b110188fed09b92aea0e9a4ea8a1e06216ca8883dbc348692d8f311d5055b29087e59924a921f83687c2844143103062220c43c31110ff0da633e3a8de54b467008010d6fc93d17)))))
(br 151
(br 96
(k 6 9 0xfc15e4108db5e3166e22e35120f8582f705793f10f22a378fad9122f4880af2084f483735313e724188421b58b370018d21145dd272c069c80690d78c581f735305e66f115791d)
(br 206
(k 7 12 0xf2d80d117d044e60fc441b9f878ab58cb2d03aa3658d771a41d0d1b5962897d44687ef581ede7e236ea8c98d1d17192da0f21fae71a03af2ca491112a7e8d0f150dd9646add19086e0f07e1e6da1044791c25e66eda7a0dd26a21d1a4510f3f731a4a2211a4795b6da39f)
(br 216
(br 66
(k 6 8 0x8a23e7a3d8334f5120c7dcc28bb8da0cccb85015b2102e0e8c4502c3ccf97989f553d0315)
(k 8 12 0x78a9dc3f9f01747062992e357913e3e236a7881e7d1b67c0c7d53ec830b74f19334514035ce2c51229ebcb796e20c0c7d4144d5e48d1bcf46c6db74f1333f103579970f61a7163e2a2e63c8a9f8e6dbaa0def22a1f5b0fc3f074bc44b0ff4c3d402858731d8d0f15303b1a3f450939f358da3f737d0fca35fb07ee610d197993e7a2987ee6a3b70b031546f079868018a9fa5f4c19a780cbc0683aa266418f9abc9fc80d8d228329fd83ade2f20a26f1079bca78bfb9a8a60d62c390d79d3eb))
(k 8 13 0x1fa995f133a608c3f57e242317dacc06a7de98050d08abea06e5a5afca865730631f4918e8ddc034e41faf207434dc85f41e5fcdb61627c349f0357ce6340697d8bc2f7f70df4c1dc02a7acfc86d98bfd7c1b47dc6d850d1b52e7e2c2f07eaa235bc3fa1f0d01222453cc7db2829d9b280a9eafe8a2923ee0e61b3e5e29ea00cbce5017211f9e5bcfc43cb78fd6cc91d0d857d013db52e9f6426e084446b379500235b7b8b4372f5b32fc6803090f87ee6469b68c06606e67e6d159fa7b5))))
(br 171
(br 96
(k 5 8 0xfd887458968747504f217f8db301092124053ef2c891e89347621d224490ff4163)
(br 101
(k 8 12 0x650d7d630021b2a0bec2fb955717c040951ac71604ca846b1c58015195491922364c053c9f4696d0d38fa8d006cade093468d630103c410a4c6e49fcda839254688a5fe2784f8db30108d2133d388d213f9c90ecea0f64c01cbd197f92e75eb957f08d5f917fda85feb4d9c80608a5fe9e201afcafba8d42d598a121c92358c0721eeafe03950d0060e4947b4246a4d3846b1a48410d032ff1ba5)
(k 7 12 0x1f58c2fa4ca8be519069c28d8d422f117fbe84f0164a49fcda91a0b89e0342c902faab12094641a775cabf94203a22a3a11d655fc00b2a630f550bfc80d9b3f90311b426349a52940940e8e9c46d1803a3a1010ea2ffa50755173519069c751d48c6f0deb9507d93a30074641b513c1103a56309)))
(k 8 14 0xc86443f9fb5a701abfd613ed403a56308d0fd5f3e8755b7f1b4c63aadd2cd8410d03d6d7f036940c830ff547f1f520a2ab86a904bfdfc5a0fe7c0697fd287e4f97f6943f7fa7031b0957f15c363acdd2818570dda82bd88686e94b407f621a2a023548d0fd89005f40d9505f6ae010025f65884d38b123476b6aec905b62027f36a076f20e9286c46bd8240736b61dcab240ed880bf802006842d17c3d40e9fd8be034296353f90036500b7848360105474bee947c1d075420200db3d39d4b6c58c01748541f82964055f51aab87924c6801493b1f5b4311))))
(br 95
(br 203
(br 156
(k 7 13 0xef962e0df352c02e441ede06ca0292c0f03ab19606c619c44b32e0783f91105e0635a59584b3f95b8f30360a06b6f452f031f5072c613f4dc1ecb965a142223b04476fea4ff670963e0ac441f0f6f0ee2ea2ca0445a5103d9e8c2a22e8c763ec64a016ac0782b3a080a2181e1a28f2ded6413173f)
(br 151
(k 6 10 0x5aca079f81e6b3b83f6b3befe9587917e9f89a41b0565a356f650040d9680595440d44c9f6e2c6165cc1e7e3ea03e6341e0fe441e1f62242f8d6577cb)
(br 116
(k 7 13 0x5a3f0b47eb6054d47e3ea410ec97558365afa0fdf56c651d83b354bd386c1dcbbc9562d3f1f50ecf3620cf0a5a072e21e00c2cbcdfc32614965a1f87c59288802968fa9042465c7d4834e028d876f222576288f89798378b116c7125a4aee0d65a5e20e5de405cb403067e6984ca9c996507b7be9c580f03c0f2f56320ecd3fc377d4fb096220f7f252b)
(k 7 11 0xb6ce4a20cff47beb65294ec02318650fdacbf43b33015e56c2dc69ac7762864a88da56332c12bfbfacd800d5cac892a1ec351612a5d99596600d0816aafaed4fe2b951222db5044469692d284196a7e8255fb8b2b631f235421685a820f81fe03962b634377))))
(br 221
(br 191
(k 8 14 0x57063f13fb01ee20ebcb28f22b510ae342b6900626348363ea1d019146b83d94d256120b8d20be2d940c1b07a28eb6537ad08adeab00a7f63a0243cee034ac5d457cb40e87deb42c89b788312b258d57c71330d23606106065e60e883032f36f119745e65c0dd2c07b781d684187b280d037acb4631d51097535c08a7e61f615c1848b75a1eda1f98fc4f2048fa8740f70247d419848e83a9eefee0282f5a1e4142e260451f51587b9323a2fd0f0745c288e99848fb819acbdab41e4146c4c07828365a13aa1e57d40e999883a1213353f)
(br 173
(k 7 9 0xce6a2c9f86b019b06537b12d0fcd63487efe4a1e01f73f115c6c64ad61e56c391a624793887de2c943eb40f1f881e3ea620096f101d8968b209aa9446b00d8e6c030d2966e5a348631ff510f2577)
(k 8 13 0x261231075e56ecdd68780f96903ade21e223a875050f27e23aeac7a82de52f53eafa8179b4968a21e4a326b4123aee3f508b0f2503e0c9f0058cda8306935031d65e22d8c34b43c255a0f6a201564fc3cc410e14f21e33b4803c3ddbc07b78f9b297e81db120dac042ca9c791b87d85a09756b09fa3e6590f3f111503ee02bcd680f99f310a213620b494d200467692d3705a4b3eee2284a9feab2bdd440a21212b38fbd6b684504a123ef5a0c645e50918cd4c4fc3c67192df5ea0eed2ce1d3fb09fe3a67011bc5a2633f113d)))
(br 239
(br 191
(k 8 12 0xc41ecb57d482260f9848ab36d68f6120fe7c3b2ac353fafb3d04cad4b0fc27ac3f098da3fad104453f09233ff330130607c85e6099ff813af06bea146555a1657cc474bfe2e0fd3268a8d6eb40ea0848991f14d8987b1a9f98bc83fad1b43d3eb4664a368ad849163365c7ebea025b47e3ea26164d57fdac1696e091f5208fd820a8c9a0cb73d83a2f572a3f50ea9603075ec0e968481d33416377)
(br 173
(k 6 11 0x1e66c049b96d88da0947dd8c129996de43f002663ea5b07eb2288fc2495aeb46201c58da4b59c023ea1c6125b620cb22c68226c712d632577)
(k 8 13 0x2b48d6b591a951922f572afa895a5dcd7049dc890e81656630634956ee188e89444254eddc145a4aa0eebbbb2a08316d02c0b09831af064184ab4623c8df6222ca2a0766aee00800b89d9ab59fa83247de7eb40fbcf98848a54b6675a00aff9d84b250b426c479588753f6b1109441371ae028b431442b691132276008dc9591750c6564a96093632b259f013d73790489b1026c64ace1d0c60918b7a8cfc617512d773d)))
(br 230
(br 191
(k 8 13 0x45411f8219a8b415cf83e504275c059d4ac3c22c25d4048ea0bbb180d80e7c1a81958359f1acac1a818820afe5fe11f58ea2082a184801c8b581b2d1fcfd6cc81d028b2f603ad007b69a83e682061043c410f903d8c74d7104368f9ec882c61e5a12b61e4140e866b27ef601a2f6f2d4b818361fb8836460307e664379353103f07e5e091f91f302d8cb3061a8072e2d00cf2b61660c8532b595c7986a01cb8065abea0d8361fb8998dc3f230b40c7d4774113)
(br 173
(k 6 9 0x6a430fad8010048c34d89d64ace10cb5058ddc3582f250f9903f710f156823f795bad1b441b89e4fc4771f50866a6dcb31)
(br 197
(k 7 14 0x2b5b9fad0dc1f71e5ae7cc42d09d88269f0331dc90c12b4ff35ccd68c69718cb43c9a8c61ba2849f988783ee5b0310fd96aadc4ab7902555b89add9f88d6021d5ac1e7e079763f55bcb2863648fb96da44404a6ea31606a1a9fb9592cf83c09805940487d8d0407929a59c63752d77)
(k 7 13 0xfe0c0f250030612ad07e1e623f53ff04ff318784855a7f805096d0fad3b8227ebb207894d78306a03f3f4bcb4b101095683f8adac3cc479026c4550564a261e221a9fa82b17fe7d1a0decdddac31830ea0fb8625e656ee17d4c5a4443a826641570b66562607c914c43c5c0b73e1e120aa3e228487d689f07413afb2f10753cc010e85a3e131f363774165))))
(br 194
(br 191
(k 7 11 0x368fa875c6d615878562e329b4721c5fc3c4791e43c42dd71106d030fb0788787e18c34061201898158680c25b41e307160f39a9620c4c0c17dbc8f9aecb07e2a565ff170f30860a0fd01282350304c0f8c9978143c4288481d09419d23)
(k 7 11 0x1e658301e63031c9281ef787a7c6932c1848690f2261e1e44c5d9409928d7634607f66d67a221daff87ad912346b60ad473e094b45622d23c8eadb910027a761c4f444112d8b64b46d60243a8e8945d9412bc88b27f84b8d18018ee48fe3ab58fe7732633d0fad03c3cbf8ae0c388783cb587b28a8fd4791ac44075de1f2e21e7aa331))
(br 191
(k 7 11 0x18c18158dc183c43c429fbe8090bfe860d959aa88ee821ac630a0f3f8d1dd3256ad8417763752ac770d6b3deea22343f40ec883f56b11d91ddaf56e24507e2706761d8fe1302d15d70ac3c260c11426344512a1a1b0184c88561322c3a2b09836b6d)
(k 8 12 0x4b6b3b000b5c183c255a31153ff095773b09d2b27656b44ff770f04425b59d9faec846ec8da5b950f03c20c682f3a525776306d00c6ec64b5ad74601e4a121ae346b7d00412008fc4c9444bfe34546b61f444916d6b07e368eb5822979ca9d83a979d280fd27fb1c58752b99250fad01e1e21e5aedb3e08a8d3f0f27db5acc4371f893e0b4fc40222fa319b2020883cfc43f5170c6a21fa9f897b8288fbdd81e7e2de4a19c3c3f5d73b773d)))))))
(br 194
(br 77
(br 116
(br 162
(k 5 7 0x17ac4b4440107ca8359906ab7061a40ae61e117f0842d1189)
(k 8 12 0x44feda212202461e5fd545412202ded72304a920f9d978221e75cec0a95c187ae9829c050dffc6a10cae6c538591f135439f10339e8f8cd8793502a182b172fd3000bf97da5800bf9acd8514f1697a789c8155c5bdc392b6663c43b3587ac48389fefbdf4c39ad072de55b39512eb2249d8570620c771e2128ec561e721286a76a7a93c4fdc050ac05bc59556f70b2aa1f1003560540544b29e25e2ff821293cc20e9ca84a12e98adbdc0084b2e768052cbeced2acbec15a75517bf84b9085a4a223b7d244410ff12dfc0f8bad03))
(k 7 12 0x1460601b2b79620205f64293923e1181b4564323735b9b2c41ed895808480e886b2d6035643cd57fc1d5b4542d1f08c6d0243c1c9688b7ca82ea308946d60204a2e92104743f247eb5a27854170ac557c35849469ea219a1a96054840e5c14c85067f1cb0841f5307c2e8a055bc3e067e20a6ca3eb6154090d1705c54acb4153f03a2e0fca352235888a80a09a30131))
(br 41
(br 116
(k 8 13 0xeeb43b1288803950a6423b14c6306117f01047dff0556269c0c45a221e214e44389ea8c2b4911210fd4ed061fe00c8c01918aa2f3fa20882178229ea2f3faffecd10460a98b9a91214cad493069e2417113fb0072e35d1006461216954bc7d94025a7bb23150d47f4f11259c66cb8d5e4e416c487895a088045e0569c5eaafe06962a81441090a8078bf828557f0305ece232b5553ddfdc519693c4107afe560605cb49e2081cfe8412d1040d3ddffc1d96904018f89544b39251f0f)
(br 151
(k 8 13 0x1063e1543ec939f28e0f2c3c8a9063eb65ff02fb1f0ea581e461ce7c1f5b0057fcbfe949f2d97fc1a87cf4069ab98fd47425cfda81f0301db566a5829be8e9a8687e0e9a9781d0fa86b4c1d03557f3f916c01aa80355cb0078a81aaadbf8b617fd2dac1e4552e7ed69c22aa8790d4b27c9eec10d393010fd230dacb7f10fd6c011d03ad002460f444c19f0e60cd41e06d9f150307b3e72960222e4283652b)
(k 7 12 0x2c454588a85c044198d9431a48ec5365c905d620ed8c4292023e08c2b637302b62021214c14055500823730b3a22ce4a99aaff86d12c44170f8781d154e81e120f8181f494f636f0250f8b90557241128dac04013f5ad)))
(br 50
(br 156
(k 7 11 0x1004bec3e2860b42e0fd4745a124e80a1831170047c0c344f098725a0b819782e64804c907e81d112f1170d01ea77f0227f6d10410f1f1d2f1c103e3a0745c011f110355055653ad78834751ffd36df6048687e82600cd8186b019d23)
(br 116
(k 7 13 0x33adcbc122e0b4bc123e01346797d1522c55094122f1f2080355157f07ea769ea00cbc12bf9f4566cbc401958912304fd1148908ec0df41662f06561ea1048d6608beca825838b02aaa106861eba60f126c551f0f883ef241c1155560fbd9640dfd94045ac4b161a45476252b154121500cbc55154557f74f7057f0f)
(k 8 13 0x9376a1150b8b1156302d7b9500b95bd846072b363fe480eaf8b84a0945cad241db1011f0472a10dcc17043235b152b9b0542c48d04ac04240103c0f4ff017736507d9fd9aaff865b5083cb07cfc41f5b0305ff55003052f2a9a8b8aa351f3f90aa2a418fd3bf8006ed2ee26600926ca0f230fe1a5ae080f7f30d7443c54c6d1f88335cb07d6c045945c35151d794306d213d0f872211504403d5559a2f06ca0f2b31)))
(br 59
(br 156
(k 8 12 0x16cca2a3f56b0fd46b159f0fe5e9d08c240684cfb98823f53b0795b0f2b69ea358413369150c61a133e1ada62431004011f1fe6d6e468c090089b7fbc1006740ba844cc61f988182fff0b98311f0845c3ea25492f10043a8a9f8894252d000b78fc54fc4bfe62008fc4bff221fa0084c2f2d391104c7ea3047c7ea5e31ce83fa31fa90424251fa90420a2dcadf2098bd3a7fa20918fa7f9160b8fd4bc419d01b1623096d0f)
(br 116
(k 7 12 0x21294953eeab095c40fcbc44212b03e224a0fd4cf20fcbd3c445889282f0f8e09e42f032b651703b6521410493cc190883032b01ee22b0fde407cf880c1f79651079a3ccf8855712f1491115182a67ea048057f0f02788ecbc5ff04ab1f818411fb86b32fe1e2a605c3e5e00cac260c2fa97fc652cd7f4ac5c2d1f1173)
(br 151
(k 8 15 0x12c268e7c0126a010d07c7054c0218d2f0a9f89aa283e0f8fa83e7e25b790176f0f9f888b6ff179ad818aa2ff8b82f351f3f97f00c9e25ff0d47c9f2301f7f1cb2d97fcfe40f90da0aa789987cfc41a8fad81f6bfe5ff4a0451a08b376e7c2f83f5671a6b0aa5e2018e52e7ed40692dbc15cb07d4603dc454fc41b554543eb6ff4e28d4c057904679150f23e66f1f5b08428d3e4c924639a8d4c02a7bce5859535ff431cc3f50a9099a1e4725e1173832b)
(k 6 8 0x6320cc631cd893920434e4e92a4808f85623056e6c60462a562db9cd804240f3683387828534ff056a61ab26a015ff))))
(k 8 12 0xd4c426b209848121ffc4d9c133384a12a346338439b0913a975a00c43351d0db3639e5ac988fed319c3c45503131501e6fc907ea608bc84d88e88bd3c45616e555f903251302d6f150146d155f50de2a05304fe213960540cac419fd9443fbb284f5653fb289a8f20bcc854db474c45c09aa800e6d8d9222ea0be060ae6f4d540f12f15b360fe4472404e885cc434b403aa6fe04c982ff0f13943cc1bf86c59c241bc889884cd47c22c3d54092cb68056700e9789fc8ac347fc10d1097f0f153353f5)))))
(br 203
(br 77
(br 151
(k 6 10 0x5182a4202e1f2116ccb57103eb5bd94890886b510540634078aa8d9484b40540484ad02a02420023e22a3656f02a42a32e3f)
(br 116
(k 8 15 0x1120543d12208822ee67e1041b2b1709600a1c48f8831b0bc157583e5f4e2f51446c846bad2d1120b879089ee67eca044ac08d58fa8c55c4a095635d19f86b374482a9fcd691242225afa0225b42990fc221e2770734fb95257545706d2294863e122aad789413b132390f0ddf416d9cf46e142ca41211941f2f02d687c58050f3b87f03f5425b8b0f218906a03cf454011fa11fd6c0d968361e37b32b25)
(k 7 11 0x16c16b28060940d6e6c2d1b197241a8ff4de9d05ae289eb2141808f810bf8f84b1f02593a5f63e571a036664804b26963e9e034220882022085feb084ac047e55dc4f01e9eea3f044b403f52dd408bfa9683e0f818ab1f4f5b9b03e146845cb4108ee64b682360a853651fc9ad)))
(br 59
(br 151
(k 7 13 0x2e430f88ade15a8b2856c60acd6a215210a3236505484063408912a3260466c84c631b48170ad2a2a431a08915213fd07c0f8fe5ec7c4be0fa28f98021fc818891f5f22b786b6f0ac8af60ac354642a2ca5a07dbc6b13d8c1521519716468ac803590f153f)
(br 116
(k 8 16 0x1a26ab20fe5120acbc1b1f130436a603652d0ec5e1dc48ab10d8f84465c8901e9f68b2b1125a0892d28d392c841ebf65e652b88c62d15bb928f82a8199cb4430f6de467e08846552b2f988b0887b8928a85a0f1cc2d893f7002f66305aeeceab4f50eef60f6ca2d879fe9081092bdb1aad550413e5c7e5e0507e5e09f2e5e054f1d507fd606e5c7e5e564110641d0958566e22d325653069c596d0bbc480fdc5b5429bf8651fb8baf921284422b4ff0f2517)
(br 156
(k 7 11 0x7c07828bba8fc8b2d0ce33a8d18ce2a00cb4b63ec6de0352c07ea5ba8b41f07c0c558fa7ad81fcd07c0c12d1a7b1cd81f7b015444d8f9ee5c18ddd44b40f8f999d046c6f224a6111fc9)
(k 8 12 0x4691a2ab611a792fa592e634a81cd814d2c072e5f6831b648de830865f63fd5d912832b0eceb2220c7f5d65a42023e10445b508322fe1095ca801a31ed058c8d50800b3a0b1a18217f2340b4ac444e8965f6512b8d01b30b4e68964912449680d087248baed444c8bf875469095ca86f01218032d6482d459171b4e364880da8117d096369404b9a5a9fa12c588d3ff0449ff2f393212b631f77))))
(br 50
(br 156
(k 6 10 0x7bff87dd8c959c0b4459c543389805671b4119cea9710c65098ce22aa5a09a08fc5c7b325d421bd93e5c329fd8aa2aafcb882b12aa9fc914b41b411f)
(k 8 12 0x910fe4b41a8db2402fe1765b36418d8598b96809580107e3cdfc00bfd88360b8095a18009fc9789d54e20bf8ac415098d0c128c93f97d3248b638d4ada842b309e034248cabf8222248654e1195c25a0dc58088fea7404858cac7ddc3f0008ab890c68230f90d948da7b525c16c84441e7efe0048445b283ec7c4483c8454acc40dbe85f2e19654fa7e00444948926df43f0fd3c7541ff587e5e5616856221f87928b80f054125c32d39e4fec970f2ca7f62206e5c650ed9cb4bc224bc8407c588836564a3e168ca33879f88b0f159162b11251513))
(k 8 12 0x55300a6213590ad1b0fc4d9c2504b5ace1884a26b2a34601355334b02d11ad05e5a26ce0067e6213591504a01edea342145bc19445bdd47f2a089bf26b43f0a25a179f85f2e045f4fc53c40fdae84ac2b03fa10fdc58ac3c0fdc59b928981590c68de512d022de66a8cb988b8223b0361351228ad03dc5951a2a328ec19784fec9b1544dc57e42a97abacfe506225a096cb2a1580c2b4b2b6566c0fe4b44725d40ad3a158dc6b18360fe4b72444c90b46eb407c5806372b13251f))))
(br 221
(br 77
(br 137
(k 4 6 0xeea21443c9401316050f596d)
(br 173
(k 7 11 0x3b89e2c9fd4463fa1fad013d616d695ab7361f87d4b617e8888a694b807bf97f812024bf5169c95dc6d1ac250f2dad1b0d65a26daeb446a7bb80812bb8b625ad0f0d67f6279f8d24a0943ddc2d1104b162d21891327e6d73130514f079684f0f83603132e6d31)
(br 125
(k 6 10 0xb42d0d42fd2d5b9b2c42202120d25fa011139d68da891625a6e0bf4b4446d1b5d215484565fafe22c84ab134959ff8b2e61e260a24205c865c7e1e35cad1a376d31)
(k 8 13 0xd16704362021f9b40889a7e82dad13f5b1e61d01efe56235447e0c4e5b57d43e46d0246c628a07c0724448a61e042a66e55879589855c4a99920e87c87d6889530a25a1e623480f98f90f1122401324fc57d4178a2bea1793c1e9e32e75d503c9464ba8ebbb28b8da17ed580787c899f95a311d1d4833fb06f0f1fd96b28f8230904f59ad04b7803c7ccac59693c848d8172d310123e60562e5a1f21b4fec776959135173))))
(br 137
(k 4 6 0x7bfc5a982c8fe5443c9404a1eb26e536d)
(br 125
(k 6 9 0x35030d5ce6c0aa072a2b0f135681e81b688a6d8d0a2d20a2428a5a15cb803333c9f87988d14ff31897033a9e59407b2879676901ecfc25fa1643368819880f67133f11)
(br 173
(k 7 10 0x1231b384a188e626b204c959c2d03c1b6d168faac41b2509511b416ca8782d9526df5cc2f04dbe4da1f9be4dabea7e203eb40f13251706c5697e86365090632fd65112d0459c5df84e96563251f)
(br 107
(k 8 13 0x316941857890a2cad4c16b4bb9b810a9bbc68452122cac22b485153229091656115a428a9914843fc595efef2822f2826a6420f90af54bd445dd0f1563f6905a621f63486f17e8fdbc43cac440c5454cda9f468455104db4133f0f0c9673fb1ac9fa359799f889e8ad2d3682d0956b782dad1f881b96d6ea82fd1f8885a12563619a6aa2050885f6d1d310117d0f90dcbcc7e2018f219545566d537d12f1647d93d5f4df540fc45943f6b2b1373)
(k 6 10 0x4f45160292faa0f9537b1b00a62135904c3f9587753693c8d84868b3888c7c23a8264aa20d8387454c29a79fd828f09780f1f301edf2de125faca5a1dd8c4b9b75731f))))))
(br 137
(k 4 6 0xda1acaca6165ac1e4a6d35)
(br 151
(k 7 11 0x164ac5a154840d90969b8562d0f01cd9958023a431a0b5943a01f2ca2890cb851212d368b9e84f511f802908b96b991a371a405a2e42d2ca22025952e3f0f05dcc540854402da970429e0f2da3)
(br 116
(k 7 11 0x370f06f665601f2121e0143d95041a4860c27fcc992421e358821eca2a1de240b5f44a6db337034e48b968884a04a43163f607c856ca25b30e2589590cc879e8599920842691f41b90c5b296820cc9082eca0662e7b6e0aa2f562dd1082b70f278fc82d07cc87c9f8048a9453f5a21a4414fd21b7056b351596d73)
(k 7 12 0x7b621bd68a36b11021857b31a423d4151bb8588a9a85a105fcbfc0fe8bdcd50c031685f19b430f469732ff2b1b003a36b06ba38902b65170064b46056be24a821e1a4b47d41731bad9903635008f8430acbcb4218a9a80e9e8ad046c588a9462202121540c0f9684803c3e475046c6b01ad5b02cb28fbb807a08d80f4155adc9))))))))))))
(br 163
(br 145
(br 131
(k 7 11 0x7f23a08279a0929681fcacf4529ff8f4ed047410afe763a01f2a203b7a14f428f7a14ec03879d1a08283b491c80715c7e82db54f32511a1789d9c81063f49e6de159c9e928e9b80d9d8281397a7a384c9d8365f0f88e8c8429da5a7d780eeb8fcc6c0ae3fc6cb2be2989e6964f81d3b159c8de48869e1257c1dc28256f230564a3b5f5b0232b6f3d05019d)
(k 8 13 0x367a105e62407d187b0ac0dbc20bd80f044f0199b2baaf08aa82f27a4a00839894eb45ec0940cdc4f79a3031c68ed5dec0ea4c6e793b25dec6427ce9e68d0c2900c521e3283a026e0d444f0cbca81de47ddc3ac7dcaf4b29039012757cee180790a0837c2a7955e4791ec9e0ae5c0ce7440b40cac0fc7cb4f31207c9eba603392f092ce10a080203dd043c0c0c839f4a3b91f80fbb7d183b1b8541790513))
(br 129
(br 162
(br 181
(k 8 14 0xe8b9050740ca41c606668e02de40601a38e8f6b20115002f8c369c0c6411d6e8c37a4849c12f70bc0f0381a38a83e205190900a16124b6240d96be898235903c8586829c7dc1fe9216f606016062f11d3ac9886a0310d7f0b030f1a34200c2c9c1387948e801c26d4bc38884b97d291c5246c0365ee12355f06c6a01330b9077d030d2d1f0238900fa9c7e9781d8fd230b0ff09c710b0f61)
(k 7 11 0x1f2a14be853120542d891fdb43e858b4a40bec2c997d7fa30511ac67f448f803d268449896318c3ff210dafa3e9b94d6c4cbe81e5e603dbdfd268c241c00e3af63ee0f03c36004248c09a79780211ccc13237f14c1c168d840540c6e4e033492d01a7207b2818f8350d2381471998070d1f1ec8c0c13a38e8ab18119a80f339031f0060e1c42c8c54b90933e2d85012931))
(br 147
(k 7 10 0x75461b0363e2207f2c14e888c3ef651a780af4d821686448ef3ff80fef1f71b071722a23460a261120e3500f50b3e838180f8186ad11da107b071f491511003591109f0b195f40c7c27c7c0c031d152931)
(br 182
(k 8 11 0x18a381289aa8f93c07dbc1c62b208eaa1891b080801048385222149882503b180e223b611d0ac76022fa3e92b7838153684436cf88b497da3070905afa04b169f622d55f41c16be95898651f13e8e2a10b3e2ada033b20e2203e551796be82b3e526206234e419d19280c849858c52561ed8c526212a8e5e66b0db164a358946b448da4a7efda3e8a328c7dc3e8e5e66b0d104066b0ee24612555070fa0919185120f3b08da3a509819971853fcac9412c583e979b8cfdfb405a065fefa1a019c5120197d8c219e35507111b)
(br 187
(k 8 12 0x8dd8ccb22901c05839981f07ccc1d24774614826fe21881c592fd3ff0663e09029652454238e95e9ec201f1f9636114a0815885670f978983ba37b09c6761092d018d44cded842900e3e290e54a9513fcffc4e76c2823a28d443b41046f629088fe255241e8c469983f3ef288c6668230d3cc429f9955fc7455593b61051b004858a70d040fe1646de01d8c2419aa8a4c662033417b23131513f860700eaa03b1b780e97d824440ec31b01c0763149880b0bed54540f709131f03)
(k 6 9 0x3ef86523a888221d664a484185d44494310c49206410c61fe573e06c3e06cfcca34f52bca50f0c260288621cc8ac020cc2b414f51d1b613b)))))
(br 125
(br 151
(k 8 13 0x2b84969b9b46d1b5fd5420ca48880f0300dc401cb846ab8781f887a8f74445b2ab859abc9486d0c66d03a7e10632d7b710249b869682311cd07d0d4bb19b40c2401cbbc838da18c0c3c6314e6817f865c3f32763148428481869a37b6d370532ef33e0df3407801dbcb5f4f64c01df4f5c41ea39b49f293703003972979bd0124e19634db0b0106f090b35003c24ddbd94b403468094935046869ed24cc1942434966e0be1a3e01df5bc0cb58c0100c9c08de4d402163eacd7a2590dc4b4a41329c04a38d4bf2609c247dc0c50c58f40d95376d0f1)
(br 166
(k 6 8 0x258709dbd97a112f4a4e13bcd391d44ea32f42493cfb182b3338833295ab4fc33e5215dbb420b01ca12b1263f2ae2bd3b0f)
(br 181
(k 8 12 0x3a2f4f2df9a96668080226cff43d015f0b496ce060de2ae19d5cbf78428d8c534e14bcdd8edec25c1c5af60ed9f340788599a76e203a1f2710f15f02c7a1dd0de9e50c1de687b5516818da3bbd0b413f54206aa2d7b0371ed3f4af8c07b797de6929e44c130470f279d1b5ec26d9cd5739a0c6ffeca1bc3c9c233788ec667bb0afb621564f7ae0697bb68185e37878667a36bd8cf9a3281c5cbe93833ad4bdf44c0f9978661f30d570f12d05a169b43c424cfa8e756c3686a742d033d19c9285cd0109)
(k 8 12 0x1e793b142063701e06c60727f344bf859d928508164f3e060780bcd03c0c942b80d575fb01aae1ee2755dac0c23cd9f63090dc01eb8f66603c42ddee9a7e100cb52a9bde99a0281ecf5b5fcfaaa064a79086095fd59c3d80c2e4cec2372f947b0192b18039b1b97a1e220bc948f8f601a5adf26670c99a0173e158b5f7940bed5f4940d8c23918ac27370081a0f12d0463f7ed07bae2f70d036d0907))))
(br 169
(br 151
(k 7 10 0x2143d0240c3aae6e1b82581bca35ac1bf085503790706e8e3487a0e4680899f2ec90c28f2023c27a0eaf46f60f6210d97c3c421159e819167d038238d9c8267cdc01dadec8d0141cf4014f41c0721a37919)
(br 116
(k 7 12 0xa30300507a3790b28c1201828033d2b01746169e88ab822520788090a0300a3767018788048141e8c10d19dbc8c811018bc641280d928241f96141f4940309070dc6601002120622ae193d07a04b587a4cbea2c941c168dcf2ae23461e5163c95b58790711297b)
(k 7 13 0x1460e0d93828ae021e5ac0e1e41c0757291e47957a37b0421b06c741bc280f18775e320423707929e8024e10a8207ab8420b010068e24dfc063f98785616aef61041464f42095dec0b4d8937f27671e4790519a3073bc023849437adbfa86f5b0b64b5ff1e64b8fcc2d2f77f97b15c024e1b9bd42d570ae6e0200617d23c81f32f7035767a309c07893e5fd51e60a1d191109)))
(br 173
(br 117
(br 124
(k 6 10 0x3b8630fe08c620c9b783838b3ab888890700358f847c2c334d8198fff08fa15f4443c404c6c51091bc111b04a7a8fb863090ff04614dc250a1772508c5a5422f84e2ee31890f)
(k 8 13 0x47070da081311037da0f2e1a83f2e0223f2e1eb360941c3b05ca8356714bf878c408d84628e031ab99bb877861e3135050119b18aec7769084ee1408b38a55c00f2e1eb7608423c23b15ebe4114fa3524026ffe3e3c3673657988cac8611853c4529ced8774130b7b18114b290c2de03878821610ef0ce66408861114ff67072c2c62cce4a43b388121e239991c400d25bcf5fd66c21310108f366f19c188461202430a1bc2567471bcc66701610c6bfac308f366f0f4041c8d31514f))
(br 109
(k 8 11 0x11c323f74f12a8048881d244903b8b781acb0fa0e1ea0696812620385a22018bcc2186968076f314703097fd281dbc246cdc610ee7fe1853c408a4b79e8c2b61ea2f80c19c3d56c01afa92de7a1336304860a21a5a7ce80590b0821090707d2dc2848982d1ff38c110f34fd13cbec610981c610384c841f6144c0e127ee9e2112ee33b0d3867bb0b7779fe87b6224f411db085091115e4213fc85217d09074904f666e08b8b78261f03f373fe13a3fec2773ff290f1)
(br 113
(k 7 12 0x12e6209212615b0a61ea052be1eb67373a01e643c40380f673608409b306e640feca50c26732e1242429d45251e34c5e42d8c21eb760387c413bb0f10c5e41405f2f47619d04c01d1e5cc5e53c26c447c971300747973103)
(k 8 13 0x38a2094910a123e65a184240f9bb8120e01e34498b252d043850a6becfc4923b88e49077f050f08509af1a87741026364e0a42a78a72f87980e038135e230a0f88bc0a1781103a3d7d9f88123e6015f5762f0be145d848fa48d968788571798121e0a4f9d0d4771de82260a02492e08f83a7bc82d9a93c1541dfc049aca8797b81e9604c947161888aec14d90a2fab8d807852f092d03))))
(br 117
(br 185
(br 131
(k 6 9 0x3b3a8462384baf2f52108c762588ebcaf75cb03b7faf0e41e82363a4e842de3707133338991ff239b0f11d49b2181496e24c9081d4b1b3901)
(k 8 14 0xf10fbc48039711bafbbd100401e13c88dbb1b5700e3ee0f03f841e66f84fec0a6361e35e7086cf20f763e22208831a0d996ae4babd43fe3d510100f1b57a10eba20d97c50407c6872eaaec64e85afa3b0725c3611276374246913c21b630f4563b07430ec3b041398db3c911b1239630ec1c7ddcaf0431213b4b5f3e1e0edc4208084b0c8ed79088baf1b39c31f4796b03c40f1213cc481e239042f20e664ef3482af06c3edd88a24b744211d90a0c87de65c158d8441b892d2f13))
(br 131
(k 7 11 0x47318ea321e992ea1eaa81e619d5c1e63f207ce4f51c57928ebc27f65780f6bf848411c7c4bfbb21c9e92badd847256bc3c1b1fc9684ec7410cab0a7fa07ccad8cce0cc25999d63fce43b9f1d01)
(br 113
(k 6 12 0x627e219d0c03338ff08260915f9a0df2bb1de6ad95e1e2feb3602784acaf314901212bbdd831bb3f100eab8f824ac6200d24cf762bcea72357ffe13d)
(k 8 13 0xc101213e1024047fcbb6f6301f9e10d57f4946200848e870bf997f5d4bb00928ee860089b383507ee4cef49b398d5c0665a3fe2563035252d6700702cad5d8f84fec0f3ca3c85b39f88f257344afca0ad8c4217c3760b4bf4356684a578d96b380f7097e87a2bcf41e25a0f03fd8d5be10f2860f1af7bb03cec840f118831af4be688d3d1b81a1e25d825bb3d06c3c4fc426c337ff17e8788ff80617e8ff99f347bc23b2d63491f))))
(k 8 13 0x842c3e4b09c0da19d8213b097640495a4c286a21d7b38129fd80a5c0c0431fd012b853380ce40490872354b09c3295c299d0cf7347509b492349d640a120ad642bcec6c740ac207f65b25c6b17d6c7f43d5645f019b05eea00f266cadac8065cac04265972b1dc29d44b908ed7c750e74430c564338f826b200634d60743d900495ac92c58070ed0c7584dc0310d7c673503a378510d7cb9678d0610f518f18ce124e00e0f55967af0f1)))))))
(br 154
(br 169
(br 156
(br 147
(k 6 9 0x7a052f62e148ca566c410964a9100c3cf4411eca8823f165ec3b195b5701bc443ec5c14820880a030fb5eb38053d1927)
(br 132
(k 7 11 0x204e03372b4e03f247c46e8e82ba76e80a1807d938c81d1932c0a859380a39b60c9c9b6138f402fe160cbe818689e14d3d1c0bbe98c1e8593819782ad6ca5f40fe85f16f30d479500abfec8bfa54156300c9c14cdaf410c98b32b5b27010b2300f294ab783d952700fb271924c722b1d6465f7d290105)
(k 7 12 0x2b95792e61920296d60d70f90b7f27096ae00ad8aec62be4998b664b99ac01f9470e87c83ec2dfc9dbc2918c633e8ec68a39922e0638fb5733035b693d7b00567570c7c20fb1d8b65216d5d9282f61ad7aca359e96c09398f4e9048f4e6ae0f74c508f9add7a7e6676f9511cdf920c9ef2a888a111670fb27170f)))
(br 111
(k 7 12 0x2eaf00d5c3c450089b453c8cec95254b188aae0115e1f2113d95e8a2e2bb4441969068a2e6b1535e0b83e6060945d155c3c547b20f442e533c8cb2803e60c0d3a169503a1f60b6fea010fb95110117bc3e843ec396183e0c256ce741f9830b0847fae1192b08a6b793040f9118042e0ea49c0b8cadc418c8888317005d391ceac82391cd81f30f57031506e2e9d4573)
(k 8 12 0x3cafa819395b0f24e3a1666a9b570089d0fb10939583f92b492ad60a8844a0fd6c2474dee55ac0c251480d1d410a87ad90ff4cd32dabc945cc90461acf62c955c0c3c1ec0d5c52f20f216ae45b984203e643d5b0b1cc03162b0616dac18dac42f61e13bc83ad303a321a0bc3f7041d698021b16196cc6a97f8cb67821949c3d4ae0d0ea45e8641d7303a024f060040a160081927052b9d007dd08a992572b286540c74a52d7521e1a42d4215e2dce0ccc294e84e10959432aa90f07e62e22b98030ed0914190127836fc3)))
(br 147
(br 179
(k 7 14 0x6904401f23a96235a0af3424543b16ecb5211244560039b215eb2896a401f74a1e06223e129041d8ea44563203c2c17bf87d8180b81fd2eb2fce81e6f030fb03e540ce08195f30650e74ac16b4144ec50a58e954644a8ac3d4b72dc5c15af8cce81ea950bc3b437f07adee32b390561ab08552cd0f55232549a8b235a58570603a965f3e111fac0d23210945)
(k 7 12 0x610189d61ab0c2f605ccc25d68e8a888e60c9d8727a1a4f5bc0f3281e653fa38073a6fab02e617b0cc4b452b474547b01d3f031f08401e5f606423e090399798ea5d68ab788ca8613b0090187d4c187e0280eac4e829587e0f4c20b56bea1f80b563ea3287ee63a03ba214acbd860b7ea80c224a565ec1482a18be9d61ab5b1157))
(br 171
(k 8 14 0x68f8020e9780fb124ac04350c0cb1bd93c318f818573b3d88d1d017dafd9948924e56020a2b4649e0e93d0c0609cec2b11186be3fa180828032904e534205ac6aeaf0ac9c7c13a5a28290f315facef3407fa32ca1935a56922232d263421892af662295a1f8d995b194bd9c83e0b803631f07c8a28ae60039b3855c7d8ca4348bb0878ad11329bc1169e6527224c6812ce4a53cc936615a728e9d95010114b2af48cc2a8eb0e494a0723b16875e022c34a07486340fb18484ac15b281d2b11ad273700295d9abca44ea6cac0f95d98391f212783)
(br 177
(k 6 9 0x5c2b124ff5e3e0ac521f8ba4806e605dec894f1327115e082a18f60442d16063f52005cb6f0b0447c2b291363f2b7301a97ecc4272567f27c3)
(br 179
(k 8 12 0x109ca74390761d8295ce821084740b3a225e83ea50c05edc441874a062242bd03256a9251f0844a10c64441fc46dc6e25170e3010e8683e9e01d21190d47119d63aedcbc1095a18253bfbd4c656be0b3ac23f8028887d82087dbf818784aa11d8193b5b182863385dbc00dbc15fcca253dcd02b191d2551c12cb766564a02d2b5b0b43ec5c06226e122021d0012fad95a18c80c03fc2c0cbc07859180f0fb0760fb03efed7c49c1950223af04057cd8607d85f195b432b059dad)
(k 6 10 0x509480d69840a6b426eb50c64074041586756c2f4cea40164d680ac27a336bc89330f9935a64a75843c294953a648eb089d7d4485561c9ad37))))))
(br 156
(br 147
(br 169
(br 113
(k 8 13 0x3d8e85f2ff0247d5646c1587aaa8452f0be5fe030e9146c3792aa837a7964065e0e84eb2361bd1c05ad928b3c645304071b51551f593146d63d0d6360f50956c1c0bce56418a7a8e82f1f503298b0c54211fa41564d1dbf8c3da4d1c3971a186ba36f09c2564277482474359ae048fd9e8d7260e8a1a13873c6510981ef1ad89c3d229083d0389e7f93b5b2993a4f421d89d07e3155175fa6ac038c7a4276f344ab0f67c0d07364efa4de1890c26bf34207abf3e070905)
(br 133
(k 6 9 0xa3950aba61b0a444556507007aaa83d1a78a1a3047a307e9030348e068f45c3d0370afe225a309)
(br 145
(k 7 12 0x1f2e37b01f35b04da44407b97983e4f45c3905e0fdf4144e843dac87b0f9175b05c11130fc0c110110f57d45aabd83948038b95c0c039fc857670a45cbec0f1dd0828339b09805bf8a856dbd3e8c0a3231ea3847179d16c177d116f0223d29b39466f9298bf4819460236e2e52047446f174701e5f6ae0a4e1ec7423b78f63a3600fb9ebe839284e8eaa3a4de8e1463efde6f290541)
(k 8 11 0x447a1ea0851590d15913a100c9f05072900e9e15e640e064a80f57ff1f47dc1c168c5905d9ea5888193a08948368e0780d5c149c09a785b2f2382c88988224fa21f42c8893b784c5c0c4727c2c87aab9489fa105f782ae4e04e14c157a30503a460eaa82b91cbee8c394305413f0115700e07bfc8255c14f43e8380aae03d572cad88807f480e7f21ea0a8e1282527ef196a12b6174600c9fa146ae0607aae66ff23440c8559e30f5165a56c6932869d72a4cc9403f3c2d5d1691107297b))))
(br 129
(k 8 12 0x2b96590690fa2e883e2a1a060b272fa6905007cd64155c194143fd160e0035bab2f025d3610eeac9e0a261f4622554320508a523ed1f18052931025032f00c144d4c0a87c742b8f8fa07290b6af46b209f3147150075f51c7dc34062be28fab82ae0a0167d2fd23b78b20b7e9477b150471cd7d456290b0d1f310303c1883ee4140b3daac0c4c44911284c51a9ac874ab1a4b2ab230ab0fb0afbfebf45587db7f82215d585978114883dbc1f02b26520a8163e22621a0618844d2558358227dbc0cac37a3859c157095d30f5610f0527)
(br 134
(k 6 11 0x2ca9837a18f807ad8560e52b21d117b08b0d4b1c83103e49d2c440740ef585fb372a056de924e0e98a588e68a80f7b0a431531901f3195302f13670f4fa3)
(br 119
(k 5 8 0x9e03607250f01e4a1a5fc4aaa03cec74651d807acad18785261690527ab)
(br 174
(k 8 12 0x15d580ec3e32ca3494d5a980ea58a8138b818520b5622228061cb380b4581816ac3e8c5588ad245bb43e21e4628e652cab518da8802bfd180dbfd189eac0fa0b564ed201fbbfd28453d7d1bab5301d7b1a6adf40ebd9c82cb7875ec3e8187d5705ab5b0a30f57d270388a387d03d624078dc5a991408a520e0641f7401becd8079ec58193d9ebe8da9d581fcf664b712018063da7a8146e2e8c124afde0645007f48d8281e0b09d1c07a9fcb8c8aae07561fe451a58755c07abe8ae6d6c2624824adebdca34fdd32d46df4038b077b1155)
(k 7 12 0x190f6a611046541106419aba35b9b07b155588ab85122bd81d22a98c8d8028fa8668ccd151a222190985bd09bc51878fce81e22060ecaca30f03ec2bdb0ae1eafa220b560c821258143a222a48807df43d43a2213e5f63e1e0600fb0f51d110782d5a3802a98c80f0fb3e8d207d87a45fc2903e3a326901c3d945701d0d0fb3e8280ebe87a8167f0f031f41ea0f1311ab5527))))))
(br 169
(br 187
(br 137
(k 3 5 0x9c2812563b59)
(br 117
(k 7 13 0x3fd28de72a09547d308a7add398dbf80773035701d3e07dbf84a1164a9f1b9928d6c0887f8ac1e141a68e55031f7036fe208195abf288a158458181c7dc767aae01c8c07450b7660f92b17007032311d55044ea08ec4e8264d6c4b46161d812a2a8b983d5317003991b41a9082661322c05576314c0cdff241f2a3415b29)
(br 107
(k 8 12 0xa30a50a04c0ede4c6f2b95809135308f465b80591ca8160e25a39301c149e87da98656c84f436e1482c3e4aeaca3116421487da985087d8a10fb4ff10db83e4ac03eca47a12d1f783a51af42ca3470f7013362709c2526c74bdc04cd84d7c42c272913e4e04cda3db8ca4f7074a105c3027a61b01cdc2c9b38472316824ae17d4299091b02f55031690411c6d04cc551566c822deb083b267090745)
(k 7 11 0x33a78056722a8805674101cd472d720a07d50a7a3b1d4100e572712b2600b3eb42774611cef1f5428e815059c0bebde2d473336473571de6682128a3619c2c08838b63903f2f130b7f19c4f339788a13170a0a31f7e50051f73d51f7b382d5184ae6128aae0982a8fa8123e60e8a0762acfd97d8aa1ea3a0df4a368e03dc4ca36f05ab4103))))
(br 137
(k 5 8 0x14812329fef04090fd0b0d65b1c8489373025ad6402561444cf6013b)
(br 132
(br 207
(k 8 13 0x303dc6f855f00d1c5c0ba3905ec4b0ed640eaf80d074db251c0c541941d4c110449c7609cacfaa6be10c15041d137463bb901a03d1f180f8636029a726de063217bd2132164edea5ec28cc05de8a5076c473f81385f7ed82e091ac17d2337d017b50b01a8e13858028bb794be918526b5e8520b27419302cd60fc8de5f208c93958416914736d561b59d8a10ff07d850908a121e9192b06756a37d5301)
(br 217
(k 7 12 0x2f5f45c0cbecc830d7c5aca40fb023cb61ed85de80bbd9905105f3e4179b7dbda1010228cb588ca88e2b0bfc321994be8d22b052d2fa1ea059cc0b6b95070d5212b34d7a01fabe021180f9013f300546cede0076d0c842c950064101d90172ace0e1560bf40c051c1180858013fcd09442dc0c0237c633d251946ce14846160228c960de3196f007a34701464230b097d27)
(k 7 13 0x3b14895a30fa0263296b0450167c46785d6e64a836dee4a9d81051c5236c93fd052660dbfb8c64122e58538603b77a11ccc14be81da4336b1adbdc0d80c8dbeaf84e09cff2fa36c9470306d147dc02807360e1b016d66676053b20b69016fa21272b08427ab084ac010324fd209e8c2429337d533d)))
(br 197
(br 112
(br 91
(k 6 8 0x27f840bf0c982bf08a8fb87b0973154214547dc34238aa5b582905958293ff6b9d80fc98f5c54069685711557b1f76906b3f9b95f51d521f4258b5b2953)
(k 8 12 0x4995c54f609fb1f711e3190548e0201455aa978b82f1713e5869d13b15c0a168a8ab412acf6aa34857110ff4596e88fb88b250fb560aa62609c2721033c6098bb5c980f9691a7242fb095a4e7ae329aa224e56de2867ce11101f22f266488a229ff8fc5dcca607a81f5fcf54052c0fbad86b585655bf8444700f90ff7fa107da355a387a9fc8a3ab32819936b0190d3f11e304552558ce3ee51c9a397d93f48d60287e1a2e23a8c5a044bc2b0d0b2709))
(k 6 11 0x5857332b11c331d27e8252b0903f62e15c5c0fbabaa46ccd15cc384cc0387c8bc98328d9af0bca290595829333b012a557688127f3300f322e8ad2144144a14eb85c25c953))
(k 5 8 0x440c1db955c3b470042c0090476b652d21482572ab8a44547eb73)))))
(br 151
(br 179
(k 7 13 0x12c022de8f2619a30445631812171bc3cd2428df444c7268e022fa2b0d056ae5e5a2a0561615cf868091f17954b4fc0c7ea088fd43c630423a11d8c0cfcc07454bfec6d6518bfea318e7f46542496507eae074547e8e084b42b3f4903a5f034472aa581f18b25f09191137)
(br 134
(k 6 10 0x24872320927a9666239a0e964cdd903a3bb850cb3124202911759968e2e034612c44111d0d252085a44ff1248784445c544f3f37)
(br 129
(k 6 10 0xc87a248162d3d150c8884f8ab484212434152f2d7d03e160a9692407dc342dacf41e52060c20a6500ac2fa7a0aec67a0f4543e920f117b)
(k 8 14 0x8a16dee8c057360fb0d258a8fd4a417c48e4c057340ce43f53597a0ac3b9ee0fb7af08b8e12bc93d1101a1b370295f4b0296f3280f3297d0d194079b7b49785f95f02f461bccc2e22458d6fa69290d052ae5e7a0603f904a4b788e68a8518d8480fa6e5222aa11ccc12362e0ae3b8f9feb18088f5f4ca3e5200f65111f0a80f1f5a36f034507203da44211ce58c2a8bcdd956e8c51854843b9e82cd2c60372788d8bea82ac294c5d6c0373fb55c91f01b851f3172b65117b2d))))
(br 145
(br 179
(br 132
(k 7 12 0x9e690787615c14f4ac0ac0c9e3e27d1819e9309d81f1daf88c08b781ad83e128fccb6de02e08784f2fd08d645fe118567efda08df644dee406f463b2f4f2642228edc3c088b80fa53ed1b780d2fb1f0347032651d9588c2b03057a6158bf461597d533240c95e09e811b08282cae4ad7c640af6cb23e23b781c98ed2b0eb4b7d913701)
(br 182
(k 7 10 0xff158032d570c856922446474911223a0781cfe8c60fa106d251c7d06566004069fec6564a02bdb2d4b0982b0305ab616958ba482d4b0985a06ae034b4960d25afa068e00c8e01ea1f63a9155e31911)
(k 8 13 0x7c220fdc8225a06298191d9259ca6aa27d9cb40fb9287f0fb1321f0cb9bea98ded20c9bc0fa9bc15fcca0c8aec64a560faaa1d0f502c69298239fcb7a4be968ac440cf47ea104c61f30f703ec776ea30208186c7d6640fb5500c508fc8fa83dc9551d28c52828d9461ea8fa45197d8f81a3bf82d2b1421eeb7518283f23a4aa3b281f61492ab6923b01f65a5622528411dcccf801d1d287ee16fe379a64c6b32b250f)))
(br 175
(k 8 14 0x10a05610102f329170c9286118404448b8fa520eee4590161259d5b064c90b9925ea1f2154c91fd1928e1a1ea0a4b482363e22a8342d1a5046dcc3b002c98925c10e65b9a03e23afa3b00ce82e1f192e612e09980a26067a09805130e6565aca27584ec06d847eca114e08612b73250f04c071583fb65a0983e64a38074f111c4a0836148265e0e63e368eca22b242f13112d7d04c820991c098b8896b48465503f70ebeaa80b243b4fddf41f12b1b2537)
(br 171
(k 7 10 0x78061d3903e546113cf6720f63064590ea1584184646c0a7b391b8083b49056920bc3ec7665297b1847600d1c52ca1e088227608b483623e5892561d14b29b9681fbd28e4518b0f0e4042b044dc653d8443f243ea8801b2bda74e45115ca4c2a30f6325)
(k 7 11 0x4da45c06cb405cb445f4769213dbc11dbee425611b254044b47dd6c5da4dc4f0081858df5a496747ea1bd6c160156c2d9780f16064a882b6124e40e5b651b2d04c0e033f274032f52743e447478847a53faa7d9c93b2a208411b477f3b07eb3271132391b1fabf8360a45e06de0d80c7ec1b398b250f))))
(k 3 5 0xe5128b0f5ff)))))
(br 166
(br 169
(br 177
(br 113
(k 7 12 0xac01dbc0c090122e1615484360e56d21575c0245c7ec2d4c031167c0fcc840645ad943b115ac63b2114455f32b0394c0be36128a1574c02b7af81c5b988a2283802eb9f98de06450127)
(br 176
(k 6 10 0x2a02a66006ae3ea12e6274501f6e67608a01270a865275f6fd276642df2966ca16264546b8af29ac3fe81b661ea0365352b)
(k 8 12 0xb8fd43387806018789cfd7a2a0267c452b0840084b28a8fd41895b997a5e809cc7ea5e8ad0c2808ad7272a00c04e49c03f4fd672a07ec5b982a11456e7ae39b58730ec989165115ccac5c45006122a4ebfa19c2404b28a8fd40a914adcf941c9580a3603c4e0a1d0ac5cfd7b42ae6db4c11bfeaf9b76603b7b2601a98721145c0dcc39e5874547eb16048547ea03e526ce03e4240c24c7d425149dfc349082459878a81e7ea1f9b6997fd276cdcc3f8b601391f9272b0b)))
(br 187
(br 176
(k 5 7 0x451594809651500d2a37e959087ea762282a761dca80a91a7b82ad3320541f2d2052b9f)
(k 8 13 0xec1f806afca69070172b998a8fd45300b6f663f1b267c2521f60550fbb7b3001c98eb79f8530fb08c1c242c06cccec10c987ea77421660f263b0b95013b2270ca0e3f50555f943f500197e85cff4019083998a801998ac282aaf42228e10fb93299f1ca129d02c3f10d08a82a6f0480b09030d03f20fcabf293a1f8845684018aa749d0fb35948b3070b932749d0ae2be49984c0c55a4730fd4038aabf282a3f50547eb0a1fabd080da187ea6611b7cf87ea130fb29095b3070b052b))
(k 7 12 0x1ad3e359486ba314b7c83ba3022d652020ed5c1fc3ee7ed653d607d83b533581c0090938580520236d3322f4a43ee7c010381f980b7842071905939580384858760010965530fba905202af066021b6d20237333e2f89c0b41014011b027011dafa182464ad6c3b13852084120216d6228cc21809ba373222d7cf8290dcc82cace67413958ec0be6627055b533f5)))
(br 151
(br 177
(k 8 12 0x15805868fd835af13e680d9ad7c5a28f60d42737818132367f174e328ba2d6033720fb2a28521cb08086b01948237b6101e03293085994fc7b05316a603e6a528b5e065143acd517341c8c88c193b818194f93ba280938e8a3690669aa2865947ea07d185802230181b7f31c6fe1600d4865149c243d9f8149a8080601185ecfda414796f65ff350c2f67e14cc11f91ff1c6542fb881808581ceb8088c05f192b4f901032705)
(k 7 11 0x2bccc609a819484e00be12b276304e96578d80b33759a94a29ece4530d70529298084253273f52f4d2052693313eaa062a32a296839054a67c00c54a4849c0a474a30945052e26691829174515af07b01c982a0ac601f0f30fed69f231503293f0f))
(br 145
(br 177
(k 7 12 0xb6b984ee5206a3e8a4e018031b3f09e975e0fdcc114d406525730938e9c8163f04c3f535af1100c0f8186c2b0c2e2765e97c2d2c044baf9d01f9af938921602309f87ea2b939a8273797fcd5bec1a9d8921606d9c009f9af93f783b271d0be01099842c613b092023b274f05)
(k 7 12 0x765601cf85f19985dc12dfd4c2c10858073e028211f032b270112d3f5e3f500a691dabc1903236fe2f4ec1424ca8893e68ce5f02fa586d847f0b5313e6f030327e6be30b393808369faf9d5b00dceed80cbd8fd4ecd41a81d9a948ee681b294fced7bb807981abc75d08ff4d7349f02d3e0157c3617d7e54e1b990595808969faf9d2739))
(k 7 12 0x1195af0f5905793078447457cd06a72064466cbd3086475223895808564e12202220658c088bcc1f2a763b5eee084bc4050847434108ee08052f104612050e8683b820232e4c2c979828451244809d87f5b2700f2f121152421202e4c295b11af535ff))))
(br 151
(br 169
(br 147
(k 5 8 0x2c81e82ecab948b227c155c9cf60f9823d381874349f10ca447070519)
(br 175
(k 7 11 0x2c0cb98a473014fc48e197b004b4a101c6484028980a0e16fa3986407ddb80a470cbd9f88a10346634843d04e123f1f917fc0a010fd8d7265e601744178289d985bf88e029cc596511c47650117192f6a11acf400d382594640b3f58b)
(k 8 13 0x950059f4aaf8ec8867587c4d49f4a8293f4c1782a544c13faf96f604e7e0e1300dbf86a3d38c8273f0440efa03c58bea729c267c5407e64e2901570a57a0485f59356df8dac4e17a52d62f53c47d293ff3315005c6419c61f223ea9393ca709dc8cc98391b01a9e61fbf9fc814809f9917a20548c02ff4fb6060cb4b3d0106bab864f7942405f2cb41ef64421a036940f163a2f62c420904eeb2186a380b28213305b6b1622cfdc3e24622c210c8a4bfdbcc008b57e45f2ffb54b1f4a59f047cb430b41d47a503c5868a8068384df410eab2407e18b1137)))
(br 181
(br 184
(k 8 13 0x1bdc453912dc42584b3929456ffeb0797b16a380bd4ccbe5a2a14a2a5816a5a28b7160c99f916d9abc6caf4b71a7b50d4230d4967b530d5e4740e52c7514192d832534e1ec8c0ebd936b26a0eea6710d114e52fac13c4345b59533c80d9ca5a297fbf80fd254cf28e2f0cafa23bfb3cc6c0d23071e4f6190f22a7b1786a1aac842b57686a3e23a5ef5fe1183b8685f6b166e790fd0469ea4b1e5ec035c4dc7153191f43)
(br 204
(br 116
(k 5 7 0x17d85ad11b0152d032fb5096061fbc9c87e2d05)
(br 186
(k 6 9 0x452ff032db50bfc39429b5032ded1b0048ff58fe51c2d85a521ea0f4fc04293ca5fe5b6a061a07e5ea67902a193f0305)
(k 8 12 0x1869685a8a7b172062f2e414fc0f88d8af4f14b05ee06d79cfb8790d4f11ec149ca28f89a8293d9a8321a27a1a3e7e062591c0090d1d454baf03a5ea17fc34247b793503c868e9a88e0a07a1a3e067e7f2fe12c297f18c691f8d79b953ec1a85879354b07e525a0b52c3f0081845190583e29e887f4a4d4bfc3d4340b53ecbfc3f470452ded2bcbfc6c16afc82f86914b4fe4af2ff4bb5a508e4fb0d929350f50d0213c949a8be0be528a5a96dfe04814961f82921530a5143f79357feb)))
(br 180
(k 5 8 0x334a0a514b4248c984fc0f34b4e1a0351f943050ff12642493f7086fe61240445357f390b)
(br 188
(k 6 8 0x1317cd201d1594b40155cb4056103a8e5917cb594230291f72f050b3f05426228c813391b08a9b114bfdbcc13394b1ec610ff1ecfdc7b1f123af)
(br 208
(k 7 10 0xc7c3c34797b00e6eb2228fc43ea09f6920faa5a06419a539114b41901584fda406a58e600a9466920647514e40c97824b79869183873e10fa9b6b60ee32cadb1d37af0613f0c87d43fbd80e613f00c653c4fc43580aff830ec9f81a7f7a50340a0e07ebc2a679431d0b)
(k 7 11 0xda40300e3c49c024348ebc08a1e07f9093829453cb49a80526602453f36686d787d88e1145cae193511c259491c2130964fde40210d25f5949aa29380c8e896528b5e7200680818c8f2179819fafa8321c69d6e029e201a1202bfe14b263364e9c3438e7e8f2d31e735b21a1ea32884fdc79598021f272521ba9672194141c4523abc2297a824f26a0bcf64fcfe479431d0b))))))
(br 177
(k 7 10 0x4818f87e613880dec0d5fca51407578453ff078589d8c03c079f858933f0093bf818296ff04b29af07fb216668ee024efe8a725781c00f323f227b979bf982f99028985807af01c07ba67efe6fe1716a60c30a1b9e9f82d3701bd92a7101947a709c1c2606049b8081a8162939d10f6193f2f04e7e35097f4569)
(br 185
(k 8 13 0xaf0fb0004fc144e4c2c05115335e27007cbc9a8a8269304c14fc2c3c1e8280475b5a2b48af7119a4727047eb053f790024e06801a7593f0300caf4b0025fb3309cd3d66a8a720143c06afe8a72160a115033c8357f53a29c9380a45699f1147e630045a22d782ce40112d15a624030e994186656a7e0a1145ba58a849153f12d4f803130b6307a018082915a425a288b6a0fd143ad14d47ef2fe3c899cbe804b0f93945eb350430e868c83a4716a5da9a41908b729601d21eb4535cd015af30575c05b88fa18388688a72962deb018d)
(br 193
(k 7 11 0x11292191fa845f08dd26e64508d3371075143f5711ae2374703a038b0743d3301b89142c56f46b0491f0c9fb280f6a27e0ae6faa602606725ff00b2a49334dc23bea9d4a13031500d7da505a060e924ae194bb54527)
(k 7 11 0x11d5324804b2a98c801005bcfc4a11d151fd1a5335524055bcfc4391d0b0d3aa1d192700c868e814028580a9aff908d20022ade178022aa215c1f5e8d1d04cd25a84ce51a7f7a029140543a8a031a3c81abfc985b6a12dfd4a0cda80a29c8190916a726abf9fb4938358b074041902804fd437468612f332be8e608f16fab58d7f3f533d))))))
(br 169
(br 141
(k 5 7 0x16296b096192af16b2e66e04e120204e12163a39a845204e036e1fdacd1d7090b0553)
(br 116
(k 7 12 0x11009aa640a1e444e40154c4b932700acc8164c8c17cc8154dcc0bbc83f93015e4a4442c00c2c8cde6b50bc14b7f82f930b0f60601ed239903da3990f25e1e4bd7e40fc0cbecfdc0fcbec0cd36fa91cc85828380a070050b2707806e607931bca803fdfef2c82163706929031b8337b5373054b52f06c4cd19640c141c2f028e404be3390327930bc7ee6e518d4f63f79117d)
(br 111
(br 186
(br 118
(k 5 10 0x3d518faeb4fb50c28031f70b0c87b50c28646c0204ecf267957)
(k 8 14 0xc8b2d02d571aebe2c8d2ff6f301d67af15cb42d47b50e57d039903eaebe53ad5c0fad3858ae32c7f2fa163ad5c00e9dfc019d0b3f707fa7218583ea8f775abccf691837b5234e50de84b7b40ae5fe3ea4703991b28c270109d140309c048a9f60551c320cb2806fe2bdfcfbca054a3450b0551c320051c3207f85b280197fbef2bfd8a3530028e6e28c04f623804ae2a060c806168afe39609c0c3208e3ee57031504e6e02b608e07f9ea8dec472b8a8180b27010645c927463d030b454108c19431d0d))
(k 7 12 0x13bf94227d506419271d09b17670a82a51d0c280667008022a8e006d4a37f01fa0081d1c798755c32b60537d2d3d1068c164596906a395f2c3a11c6d05ec035780687c40d41a5105fc0d5c541d1973))
(k 5 9 0x8050f13807ddb86d1a4fb6ce00fab166e2b89c1d7b79))))
(k 8 13 0x1a86363a235e03b2671671bc6bb8c20bcc847b1a016ec3a160344bce6d0a42ff1a0021205990354a3589d0c742cd45d812c2046ec2d6408d84240425a184b0b2f74285909611daf535ff04eee229e8c2007829fb0bfa99dca4099f86199005134aa2dcc099f8385822c983f07057f270fa301d150eb7d4b07425149c074549d1c130cd0f0e8a81604252fe1b1f45273504527350457f2711c6c0c0daec5e0ac2133f1179)))))))))
(br 173
(br 162
(br 141
(k 7 12 0x35bd8e612a75e04e12a6da0a95e222eebd4c0bb0b2709536d050a64969172376b2e52444a9c899b5d979a643517826230991690054ddb2ec8c04b5a897626a75e044dc02642b7a9ff89ee9fe3f3e308151092fd6b536d59)
(br 159
(br 131
(br 109
(k 8 13 0x9d371a6240dc7dc0d1ca5a38371914ce81a11cf81f86b49bc08c59f17f8e626946b08c0a9d00a7e7a6b9f1760a14c9e042c38e29a433e29a64624245d6cf12054d7f0473a6b07dc6588ff9c1532fb0153a52830b1760a9a3491c11c8ce80b53245a604dc37c58e4389cd88915dc5122ba489bb4c4908532447dc539b470283869373142c489bc491267245745d8ff3900261ff77b69a2076c2d4c06cb47c1bbb36e44dc815d2f50810b7f07c137181b5f769a015c46f13820fd4c3f5d9f11)
(k 7 12 0x3397b1c6c4c330be4345c0223666ce962e84119b103f9bb195306c0b132f9051340fd4d273f4a29858e3120dd2c2448e4c4891b8891235d9b9504689b11ad4c1c33c9829ad8f46417879b3d893842919f8640bfb4892ffc167134f))
(br 126
(br 129
(k 7 10 0xdd120ca0a1617e04dc633798146317f8029b1f3911e6b2312420da3ee0a9f488634f897302736571220265172242fd0bb102c178927110234f3dd10b7f3205435323282858062440a1e60280c7dd3d4ca04c3cc0736857d07)
(br 201
(k 8 12 0x11ed6290a6fc206d5237e95086020021b669d1f5db026411233a0396fa13e547d2725481db245f4057cdc4aeea64369971c2a050172df41c3487e90c4119c044f2080a5f92163dc072df41c808727d2ff4aee88b6f301fb2234a45bcdfc91214bd50cd401fb10139a14780252278042759195f89104694f0e41a10b32265ea0fafc808da13888a86293831a293a7b83d4343eed9cce85f7d0237f2f1a73282ff019d050b)
(br 84
(k 7 13 0x6e18d3cb245072ffa5918dc406240e207c32a0acf827cae99f4c61631c4b98198908a0cb846d8bdb9f1f4dc588c9c419e1895717232c602df40fd064fce249c3703fe1e6178907336160a55dc4371621a3e9c85d980888ed1f5021a6e0961bd9808a80187819f03ede63989a5)
(k 7 12 0x398fa6e18df4014aeec48b1110b3741313dcc2b808885816dd09ddb770cce6119f27f8ff80cbf8333a7718e7d3f408cfd99fd879889db4c829732c4442dc69c63149cc6e004e62b3e36801dfab6e3838871ff07fcfebd263998024cc7b8d47c26efd4fec1c17ca8a24278cb4b99126e8ff8021e8c9ba7e67f60c87cbbf091218e25dc917371cb))))
(br 171
(k 8 13 0x27828c9ca97c871db03f3458f956b00233098194f0bc4040da7a92d163e54013384ebff0885041080a49c49d45bf630453fb0235e3da3d3f0800b18464edc1ec45aff7d2f02803b11824a9ca48223ee028e360e0b51695255d6d60663d1d3ad23480e4889be889b8089790842394884239b110236c6824a8e516b107b5ea11101482278148c051491c05488f65aae66c6e208e425f2910b22d651e884442123c65a4dc209984121850c68641190c7c20d6045e360823f6c6692bcdc39db218f4589)
(br 116
(br 186
(k 7 12 0x1f44ac280fb444beabe44151b42a00616fe44be9fba67b489912302d6dc71b0b5372d2540887f8fdd3216062c4bb9fd399b5f53203fcfe7ee0db1ea4603990b872f0477e1185c23c11f45d97bf81ea7f2fb030b05)
(br 181
(k 7 15 0x3229057100aa6508b1570c97c4bc400d08a52d1ece5089b4b47af98965a076a1494c270d54cbfc6db386aa76b4a9a0843f433718902301136460a7765e06ff7da1fc170f5290ce19532ec1edd87f8217f8103b1050b02c2d8900c3f70b02ddcc780d7814da9796a680a4bcb4fdcde603fe3c3229917d37)
(k 7 13 0x6b23996d34840c99fb8d2c5050b23329990b448591534a1c2fcbe60512672215ea77e0514b0553db0b12923990569415204872f3f702a020a918065f3205d2d0600762410ff259398a520a160a8c67ee31da5bcc4ab6c7d55e2596da9b80c9fb8158cd3121130e5e1c57eff02159121)))
(br 181
(k 8 15 0x360f34b1a87e470f71c0c0af1fd7d528ff94bd84485a6ec6b77201b2d4d42d082c14e6c1b008fff0948b88f2fd0a68a7a11464595fd14e856c2e4e25a1c0202e9c4707031c4db02dc43d66c0100e16078a00624270b8108967db01d4ce544b88062f0d96a966e5b621c51c0bf081aaba693a7d86a0d534bd42693ae69c36091e517115ac4d271b58fc2ae168151d7d40069c9f5f4717c01171149c663cd6c37464008cafdc845350c93c78015b038535b038cf84169bb59482f8589bb6ce18c2dc426d28190d0285a98da2d37b143)
(k 6 10 0x23c04551424a389f12c607a1f703208685ae51508e927289b11ec27035fd1c4d8b524c121c753))))))
(br 169
(br 166
(br 200
(k 7 12 0x7b079981e12d6042e626b585296348bed7722e1421fb34a6cc87ae9c22916c2a297301c80ad8593ed8052f666e7c2012b61662a464080908581c9c22839f195d64062ac73941534048133f6ce455b0f93)
(br 192
(br 224
(k 6 11 0x2bcb65795e7e65be30a5ec153ff07e575b0b6ce1961400e96f64cb6263f605b1ff2f3053ffb90015dbd2985dc10157d3dc2c8167fc450d1a45305aff00b5e134f72f7004260604c88b8c7134f)
(k 8 13 0x290a33bf8918f60380ac61e4f1f90675b03804079f35d0b6220945001c7a114a98b81e359495ee62a1277a09a9a7ba445314c530d1706a82d63f37e01c7e7de0387dc15930038ea7a60b62e5e2156709ef32132d60f15028fb8bd0fddc8039fb03fc7e43e4c008bdf1c0aa62616298a6298a62e0f2f7aff114095319c0f4105214f1d78d6028a024054c7fc53096ae25d7a297ba7b80f410221e8a06c8a01090071d4c7e44ce38231315033ab9aa3f94130b0903a5))
(k 8 13 0x5b09536339df8d60a7baaf1fb0a6d63f23982d095391bf0704c29dd81f23f24e2d8424eaddeed81ac1c0dcc4f358fcc585d2f700248d4d6c7fc5ee9ee16cfc19d4d6c240c29b8c9c13a9dd82754c849d3dc012463ee530f0fc010fa8d63c108284302de4e073fe07eb61e27358fcbf8270854c7ec5ea9b485bbd16c9cbd0b6a64e5ee0677a7fe29b5893bd271ff4f70d605c049d043593a294209531f9bf0b)))
(br 126
(br 186
(k 8 11 0x3c6e79950399f395dd0a4872f7018637f012055f317f80a5ee9a03e5990879917b8fc804afcbf8182747fe1c1a3f20fdc353a066e5aca8055ac380132c38147e52a479bd36b907ef620207cafa008130e2ff4a84f92fc82a178f7010303f2dfa0540efee2c49ca8048fcb7e8bc62c142e4bf2065f62321c2c61c8b230117b8fc8053f0bd43ea8f27c8637f8f701030d3f701fb17bbf8984f92fc9725f92fb0503990b)
(br 206
(br 194
(k 6 10 0x67c10440c9cc60023f23fe0036612150345819be9cbdeb6699f49c270ab1a7b8684d84df98bdc1637e6123fe3f2004540e64026b287008fc8d34d6289b679f4f71ff09c3f2c404240f150339)
(k 8 12 0xed5f2548b0a40227b81caaf9f43409aca1c5b42839bd1758809ca09c040680f2c7887e5574f7024304266d1407e9ee13330e5ee09c045ee39096036a04813c986b6a128a138086ca801b30de6b6279b09847d0afe3838d5d7c3d45745150d6b6b123f940d4363e84240d3401ab82e1fd010342c56e166c0206b1e9b4209d64642fad80458d0819330eae12018bc4036500c3dc16434649c435c8291ff1ae54345703011504e7a6b819f))
(br 181
(k 7 11 0xfbbeab8fa0200abeaf82a6a06ae0b6fa06029a0d252277d1ac35abbe8d60fd6df4067c9b006ae2700c4ee4b34d96a4ebe138269ee17f56e443ef28e40c05376c0b76adb5f4d1347e0fdf957c260c9384e02fa6e5896342028fe07966cce44c7d0e47e2b17f270b)
(k 8 13 0x4d104dc1a4db5bb53706b9558cf8df961402646540d0fa922be6e095b5ed00434de8402a0206006d6567c6fcb1e12ad6639f002da93caa692a7d08602be6e3209c347209c3479004a215271f52f4276ce4c9f2dfc413978802ca359264f3a8214d3cf23492b264eb6138a64a93bf881380cfade280b621636e547d00c0a260c90e1647e40732afca02fc20abf9a9f43302cc93326014be36a7d145422913db954d02f37d0524d8e722998c2621c7f3050189a680f056da4e5664930156396c8332269a638931f990a9bf8a6fa9ee05b150f578b0b73))))
(br 116
(br 186
(k 7 13 0x2c57e446d4bcb499a50ca5e0f50316c73ccbcfdc3fc0a00a46032f990b2641fb07f849ad994bcfdc05e2fb035b1e594fdc1402918527f51f905e2fb0503990b7f019684fdfb4dc0bec43fc49979fb82317bf85e030f5050b7d0f20a1388c05a64154c6e02c16bccbc47afc98f3239016a643bc8933f731e648c147e40b4254e46fcb502c145abf96aca05058094f10148ebe4cb53795)
(br 201
(k 7 11 0xa50837e1e6d4731e015e4649c17da8414f74cdf8b50963d2a9841bf9115f2a2084db58512b6b1f42001ed3eaf9abe3c64af08557b82d2fe34f7b548ad98e837e6e6d8cafe0f52f415275887f843c788d3dc008488c0c2d43979fb81542836e9cfea1fe4ebf647320040c0081c99e4e45fde89c7f1b7327fbcb2fd6c654153050b)
(k 8 12 0x2642548e66fc02a9829850155c8c72b5db17e12b500ccc4c84c3d2808c7cc234799afea68e12dc9caafe446d829269903638fe499fb83f036d8c74d5ec9cc8519305230245f828fdc01828d25f329a01fbf8182a7bbea9858297d05bb11382f2d79b50525a721380c148bdd3dc460393052ce019fbcd2a68fa0501f3623e8143d28404e40f6c2c4b4bc05230037207260a4463d67014fde42c0182d5e2c4bcb534066e42f3f008b4fdc17806bf252de6917d3711)))
(br 111
(br 186
(br 182
(k 7 12 0xca3f21fe161f5579ca463e87d0b0ff459780b0ff03f2171617cc0c5f32323c6c1943fc2d42e52f7d3f700c3ec5978fa395f46cbfdbcc4aa392a4709a3f25a36134b427af2fb51264e0f2c41ed887f8f2635e83fe6f1faddc80b8b0f2f30f36a003d241bbb1e51629a09db376fa22115e463c58797e24df5bcc13ec45f43fc95b527650d)
(br 194
(k 6 11 0x116060502f9dd918035d919fbf685b0309d2f303afd1161eca08362271f729dd868021180dbc15f47958b18b69ff05b27621180cfdd3205d5c036f0567)
(k 8 12 0xfa1180afa5aa3bc833daa3942fb2625514060e59c997d1de1e4bccde6fa1afe68e2c55e776951911e009147fc07a297b8fca5406a4dde8e2d3e81d0d2922016bcc7f54a0412709d9db3275e73ee43847878f0295e5e7f25285a8fddf4026f57a3c7a788631f91f576950d07d55e0a1964e448efc0527c8c030674d2f11af993e3eb32256d43cdfc893e72379863650d246fd2b3f6006432f11bfa7e651c045631f948869625fbe22d594b5c105c6c42da96b7e0abf97af89685ab5a282ea75e589621f74111e228a2d423052f152a98f6479365f61b67797de5)))
(k 8 12 0x1ff954a395fc41a57f3ef3e80fc8d91f5ea76a0a89c8b13ed80aab9c64e3ee82047024f2608f0693a7ba666d4c2c16dfccafe54d09f272a20dfc883db113403422c5346f5e00658d2be9b8fe03eec503b17d0b2940b27fd880f0aa7f845b5058dc3fe3d349c02bbfcb3bc9e89bdb6b9f047afea859c4b479a3d16d43cb3867af0f2ce7afe1ad14f36bca24c6b03794bcc2ba847949cfff2f1a7b80ae6a5fede7ca074a9a286cc698b0f40fa57d0af8fdb2bc5b6aa54d375b11))
(k 6 9 0x790b0695b370dc790b078b0793903f76c3c87ed2ad87b79079f052aba7d83d37b10d63c9c011683926790352f74f7a51b80527baed22be2ddb5b4d)))))
(br 163
(br 129
(br 166
(k 7 11 0x13e156d75d62256cf644f58ba3fa2208c5a11808730f0a09cc70e1a295c4a6361d2ce047d2fec6130b030900f3307f6f5728591818a8578d8cd7c49517899f3f63fa4a802d2afe513c3fd1b72ad20a656beec8c27cac8895fb909fda44d3c389e04cff4d333bb230b05)
(br 181
(k 8 14 0x4590312424ad93848bb00c1666ce3cdc8981de5e5af20597ba3ee401e65e5a16ce4780870b18185a05afa0e4d035b2ec5b5fd2f909e919c7b8716d640142c0c4c590b336b6009643cd7464198287bbb0104e0a0798c846c10d84acb08077d0544e163c8f2bfa00d0c495e1789ed8af590081a5a01816031689806bdd7ec130087d0709db79e8904c468f0055e1a173ee05879ef16c792fb3ddde28170233c6c0b0d2ddf76ff064f6036fa0bbb030f6bfa1959204818fd0343cc0400818265e5a9f216e6c3626808237baf711f)
(br 186
(k 8 12 0x460bc23df500cbedfcc101979858285a011f40c54046fa608342c147e406ba06f2a26d3cbd1c11898662f11be82b080193afd9043ca39c8022d150b201c516c48f98a3050b8a5e05818852f5089c1af01e2a397d3f74f1073c21cb18e1372987df141799b94d6d3d41b1049f23f24cd28062a2d899a513e085433e293692b2fe13383de5e65ee01efa92211f47d3704ff0f2f5495b0630b7f1364297b788b60f007762a5f6fa02f38f76f17d03fc37c50b4d0c63ea2714ffc995b082997d1798166317606fafe1e5eaaf1f76f09)
(br 131
(k 8 12 0xdb1b7caa6270921415340088c17b388c4f6f3c232e805231300a4e131911cbb01e90b0815d1f70858f672eed80aeb2eb8c481684815340b47dc4c4e9505d8f19b0478a07984c098291b48fb84611a3cbb8208c0615976f3c4701a057d0059c8c6f1fd43cc11d3977049c17b380a46261609b07985b0acf9fb65795ecee312fe0719b1b09176469e6088e32608375f0dcdf763612b2118719b4709b230933d1f6c67a49748118302ca6ede2901a5)
(k 7 11 0x248a403272f1245203cc3fc9c1436c5e6a6124282a68496f40800b2a48a65453102de92160fa461201978460bb79e07990432f58460af3124dbac031521c4fc10995b018526d42134d45f2fcbec78270a23f3c1a1f10b030905f858705caf9ed9f73c0e0407e6c4fc103fd20644823cf13047d2030a12132165ee030503e81d2e785b858981215d)))))
(br 144
(br 109
(k 8 13 0x53091f91ff00f7e0485a26ec05b381085924c17111bb2249fa2fb9b02d125a1133614c7e4b47fc04968f807bf0242d13767ee9e2448f63ee01fe11bf908894a5fcf18c27f848153426df53c446420e9202a24179c48bb05118588b8b780a5d8fb81fa54904d4c30bd9127fee2524a8182deb2a1ff67c5ef224351ff0fcd809828fc8068fe888247cb4012fa22160c1132109012ce229a30c1421484ce131f9e0b6ce227789bbdb)
(k 8 12 0x7d24374a0a5c109c31b386065c694453423f0424327b070ce1ed241390efcb7823c3034460f8212385ec32221609944217b1345ea321347bc50788a741b04f66e31904e3ea3fb610138f9378a481ffe2a889376dea1fdb0c284b3ac811e1bd85d84a08c97607036262ee142444897703ccf60f50f7762189a0b419ed45bef1426846e32a1f86ce0a2247c2887d4c82f6036265e03f2334dc306c4c1438dbcbc2f350cc5f8207c4997297bd2b3c61891b09672d))
(br 179
(br 109
(br 81
(k 7 11 0x2e86eca2057422c35f06e22362d8ba1fc2f0cc50e5241e0c242483844024f53fc495b3fd044dd3461208815d02c0c7dc3fd0ce731207dc0ff3ff2dafd8445b1d38a7fe12163ddb02cc6114921)
(k 8 11 0x370dc5b4f7174123f23fe184f4c311812ceb776106121606628227f64ff05a229a182ceb602f0e0c24628ff8098100f8c1e69fa01fe1606412e97a912408597d908160b41c37114d0c1675b072c3061207f07fe08fe061216427ee9e213fc6404834cf9d7f610c509830c50983cf44e1826a7f8c826a7fadb3888120c212b67fa0c2ce731200f8c095b0ce1306043a7130523879858113fd009810ff0b3d21db))
(k 7 13 0x5d11f04b220834b42f8f90671b7848184f5b2f83e062044d5fde7880766b201a7ae8ba2eac9a81b1c8188753018889eb31b8b2a6c28e2041437879a7a08c98611f8c0142cb48e23af987982d6161af85a0f818ff9089e38cbcb45d030143cd342781bc99796e085a06120bdc24c305014d48e014125ee178123e9238c255c8e612d1b67))
(br 124
(br 194
(k 7 11 0x1824b0907ace5e0bd9c1400997ae090828861a02c25287129a10f2de00b129ace00d08bb2f67d98982637809c2ae708a85e52868fb188800e08a87680e08482a9604d9c2097cc11f91ff16eec04170c5384812023042454036bceec0f286ce7f23f20a0f9322601812f22a0f4421fe0bbcf37f133f70253ee0a99672f07)
(br 204
(k 7 9 0x3d2338055c1bf58630d0e2fee374a3e1120342637706c0dadb384db7f580b081ba544808a876cbc379e06d66ee67889b8980a378d8895faafa8092f0a2123776057b02454049781f470283ea2f7091b6707)
(k 7 13 0x18d1237770c69a89c37b10410b798653760481808225fcbd84ee2ee270d9c045340d9bc48f82bbc89b0c5422430f955cc29a22b61e6ecee2278f0d8c377183f935e7acc2dea0c34a9b260da243fd4ddd136705f3762f9047c5703004c2b3dd87c37098240c890363e6e0255c0cbd4032788c3b6296f54fd0c367114f8df941847fc7e467bbdd0165)))
(br 119
(k 8 11 0x4c13037b0eeae25414063632098ee0a4f67194bb2100610cfe8799ec7ade30eeca40433828018713c857400b3242a79080b081e10a02794f0932a6381cf05d81078f29ec602cac4bb815036ce7b870f404238fe8ce0f92305bb01f67794f077d10a448a69c04328a404008485576940860277b38982801990921002120c61e062a278de670f05c300a1f5d1e45e699bb07905670f1e48e054f070b)
(br 114
(k 7 10 0x1922695740ce13b72a2ec4bb895050360a2b84b391244b78a4ae5101112120519c30238509019f6dbee1424040181a021209e9b850104f850105215d102890f424044426c48541193654ae2153c041414c070409ac80400c5b3c2815670309c30b)
(br 185
(k 5 7 0x17414030fffbf140897c8132fea5bd807050a9ffdd84d4f9118e312479b)
(br 81
(k 7 11 0x4ce90adda6d0200c244d0502b8bde42cdae80484485062604c0a42ba04a0c00fa41485092167db18a121347dcd6226e11d7c9a16d944f83b0e0c241117a8c28e40987760a17985e2c61ecbcf3c8599092149294431102b9e9900c157417c242b0611c371)
(k 7 11 0x174266c218104c9b5d1f904237130235321611ef0eec0283b0c0c295851c2f8bd7042411b0c085d9b0badf604cda047e45f03574099b278f90206112c786024341eecfdd3c42de184438a4b84d63fb57b8c867090b6c509c3830063081e627760a068bafa137d206218fb1e3e9198abb0a260ffe159c240169d1ec2138121db)))))))))
(br 157
(br 144
(k 8 12 0x9bc78a405532037624c89980529170b2429230e05337103d041ac85440f3f530526be30a4054117051050f489989b9829298dc5fad61487e24fb672481359169b8781f137134044d07acd893221f87998881be53e8032a22826010ce19d084a2ed80b2a02516ff3c08899043d19da41964404b32a09be8cb7e126e5f8143b59eec3ae3cbe60863d0d7f5cb22022d03e4104c283e4133cb233098f458977)
(br 129
(br 131
(k 6 8 0xa61217089a71046626360a33e6c029189a783ea03646121182ca81b0908c3653ab82adac9022302695bb372e9220533e049111490b62ff1f9036230908dd89921915301)
(k 8 12 0x3c570a59919f4a8f7d0f1b08c27c285c0ca736e60cc0be91e49f0ab60293d040d66ccc00b3c2d3e3c1220b49e92b9982a16abbc85c44168b8cc2ba6cc82f73315d1f9e04742f312fa0bc398f19b13c2e5e221c7fc036f90f0b73130041f5273e04011526c853ff0b93c4cd0826161e1210e0292215f63c2682c05fc42789a08a19f26534056640a5e2650b5b21006912798dbc3184cd82785c389b980217115d))
(br 124
(k 7 12 0x637702bb3bcad8a59f44b98c6ee120d83602c206f6d4a91176f241891b89802004a48200ad8f2537f0025241a56106e1e2b9ed6ef2221bbbb28c209882c29a229062413184a4098da09bb48c61114a4301610f3821e4266c96398c2d2072f252225e3054c39dbbc87fc5ee2f05130b)
(br 119
(k 7 13 0x3c422600ae802c2254016703ef2abf63811b80287ec091625dc288d80200442a252b1998e5528d804241146e54a5488357f89638f77005842448c4ea7c380ae839f7878ef22184242b7663a789be802005769413aba9e021e42b764f13210c2ae4087f812797880a290f13730b)
(k 7 12 0x14cba1481f00c24cf9d9b5da506ed20f8537e1f95309e7b63089666b62913614e153c242a818f130061230ce8a629ada7ae908490c21a5e61c87acd81f5273c1b1f022204dcceebf012074a1cc24175d9f05c267308a688b1220404008a8260109034c2ad848540a42ba3197426e600d8f8101110b35)))))
(br 153
(br 109
(k 8 12 0x23c9d3416a606fb61fa03690274d053339e0b530dc939501b48cf1f534371f4d42d4c4290a3589dbd5bc3f406d242ba07c9d8a0240c4f13f322d047322d3f74f51485a2e3ea60e1247e0bc50469a651d22e1427ff021f91ff116b7764981d3205efdf4c26811f0b5310a1212427042ddd86619a9b3c0c27c4caed87fe018c8033ff24c28816b416f224c5952969c309ba577a48d60fa4968b6d207981f49930a45c2c44ad85d0f30b88f6f024bf43d66c2da98063e018b9687dcf33e248f0b812711)
(br 115
(k 7 11 0x2d4cfc694102c1f411f87e41215d0d27e047367f2a1f8999e4988fcfa50f24c239bb7893c12d43cf6c3f046832abb7f1272a20ddd2b493b08873f0416f699500369059f89e1806061170f3f7d02ea6160fa952a24d843f26a4878091271fa3e67814fdd3c41f17532707)
(k 8 14 0x601a38d402b397d40b1f52d00e0589812255cd86e203a48282383be83ea24e582bdf32067e30d6c3885898160e5a66185a4031682c1c2d0193801eb91f47032719c1a49f6c06bea39416ce3ea5a1ee0520a033f11226690bc29a103859699888124703e8382e6c3627090bc058f99899f97682176125d270073f13848d8410b130502e1b1f41c0ba48cc4cfccf08e1ee0f8351f491f3a508f026e4e060241c170f82c1f0b83816049380d1f2153eee41f175f5172125c8f8fa87b80e5281c2f0b13332d53)))
(br 179
(k 7 12 0x1cce168612d1847d51ece0571f513025bfa3b7849685b050126a259f51c0c448247d4b59eec44610178a1843dcb4443202984fd4c036125ac244807b9cf0123523bfa98c84488ae844ad82b09fac849b79265a1201ede120c838fc0d109aae88935771f4ae1253ec7d407fa69240487fabad809b919c2a1f358f1145)
(br 129
(k 7 12 0x1eb24500b030711136e60155c890573c0b0a95c15cc3c08dcc0b07054f00be93981c154c1680b949685998920529fa5aae2b86e92fa23c0c0a1776222621d8c0c61fa9efbd61509ee61643c9e0e0a2c8053322965f4030a8142c45740442ccc11b90d85c290161bbb1104c36a60a08c0f89055961)
(k 8 13 0x450aae844260282c130c82d3d0407948072faa7d9042426088ae0199898a8bb094507e2c6070bb5b1101f507d67e4bec6c1c24c2039bb114b0d8144d9c26445b1868141c24c2061330897882070a444159c29017bfb9b185222662a26160571304c24f6136b61215c7d40927eefaae5226ce2376098610f29912070eb7d57308988b3ac8b6214aeb61bd6c3ea3957d46c572f070945652d)))))))))
(br 157
(br 178
(br 151
(br 109
(k 8 14 0x11abb0210b2eca2f39d08c9fa468bf452e22fa76bc23079a88a9081490ec9063890ad817ee3c85478414604222bdbc5f511521493320c23908fc57d43ad1c11f64a63f63ad1f85fec842e91c2a0aa7d90a4e581263d53fc843889fa429febe20fbff7b213f48525be4a45c4932944026156db50606e8fc20fd8bcd2426d7f2a3a6025fee163c24beb84dadf4fb1bc3fd125be156c853c14d94895b1490a0c290a73a42830b20c6f099748453bec20374fb217d126bc37cdc862432b7842a22248c6f5e7a08e6e49218d77)
(br 133
(k 6 10 0x84aa118bf631c8fe9536a66042b27b510fc45c32a6892422a166a0b91c0ba68a93af61947ccde135e1a80c7b770d45b7b33df)
(br 100
(k 7 11 0x1844c368fa95c249e063af507d57f77c89153966e3fa68eb54bc976765c9d6d4f510de130333fb1ff195bc0e5c199bc0f7c7caf1b463df3f88fa8a2119c2129daf085b72c6f87d53fc3fe578de8fd20226623df615b7b)
(k 8 13 0x3eb3aa22e8664f85149212f507caf8a819dbcb82b5e0a30267be263681e28bbd7848123cc181e63c525ea6f11f30f23fe0f70d0250266a26a369be6d3f88fa865af36e58831f5b7b0daf2369c4df830831f0acb82fbe6d93015719702ae3bf6a1a107bf020243f6da2a6603e7f20fb8cb81fcb78bef8881870a0c42a32e0e6bfaa3be01242a2da1063e11cdc9a9d5197cf37c6db71bfa6831f02e6591c0824235e47f42ffd34751334f))))
(br 144
(br 171
(k 7 11 0x347dbe43f4366a042020da259e3c4a260031e361128e020031e369d679303602672a48dc40de4203963e832ed8bfade026caccac79b80d74a16ed142404ce8a2660696872868ca3e667091ca364a54cec3811d3c5be3f64223c5fa3f69f04b1e47db630141)
(k 7 11 0x29370016b85330a45c8901e9a397840b172104d336784d0ff3947ded4fdac25cc052266e2fd6b04c3c0f824237b8702426b20a46ed60593e41b8fb96dc52404cc4424b8853e102a02730243f6a62e05404870370d15011f0028e0050c545c0043454226692420a8a620b98b801198d4262a920ca8f908246f70e121f8128a87330f4da9))
(br 193
(br 93
(k 7 11 0x4b5a06e2213c8c09bfa0979b0ef827d5d6878dbe132815c0f6eb494088094b58336103ef8a04cacf84f105864c85cc1c3d2024f00f7c70cb927bf7f31e08e01e19719c8f03df4fb0575f0261b8711edeaa3d302008481f77d0bfa1f7016589410937d38c48009fcc7d4bfa414700d5c4161db2577)
(br 48
(br 109
(k 7 11 0x23f4d68449e04d75842b4e2660614aeb58661313a155d09666264204a7f2662221c876f21a9490bbbe00f846d9cafc28eda25fef7e3c54ae9f489df4fb03881a4edb94942264e7c178f09c825490364a3ee09ea92be21e041247e9e1db0bf9321cbe2523edf088461711fb4177)
(k 8 14 0x1e63e0efd2ce04a7aee3e060a50c1473d43ccfeb5a018f985ec3f0bc4997ad9684887258f2db1ea5d1fa49704aee7a3e36c5e47a78f28ee7aa29e02a66aa0341ee334106fe97730a7a38417756b3ee820b0c382897a787f4c0a241214f1870f323c874f23c1f553303130121f110e549410826620c381f7d106540e3ddc369989b0f521061c5ac2362095a8a309dcad09c7b88209d587877674b2d1529a370d81bf18dd388a092086c38331107125339ebb86d3dad0357))
(br 33
(br 119
(k 6 9 0x19c8633773081f61548d8a9491121fb10f6cbf44339194bfa611121fe8f3eee0204aa4e60a90821f869e044a097713)
(br 131
(k 5 8 0x240fe9ea67be3f7b07e466f09a78f65d27c6fad9b649256f2301)
(br 71
(k 7 12 0x90fcde9e02606ce090cf2e9e10e1b0981b38da1236a7dfcc78da24ef89ecb238db5204c7cd8568fabd8246d3ec07e6626168fc25cc0cd1d7f43f4944912213f8cb6b7e448242eb43ca392444279365c22999fd4ad834d9d7f4e536d7f51c1f40f6d25dc0da380371490661fa13d7f51e24030bad25)
(k 7 11 0x131cceef6090efca1321c67369e2485d1ff0663fe920247d51ebfaee02048125a03c241f95246479b0999818338f0129fc8899a4808a822f0b9856e99edcd3c01b78044b81806366f8a44a26088099801214f491cc3c37efe63c01a5df424cd8077d3ec5fd07103db4925771f))))
(br 243
(br 43
(k 7 13 0x52d60f1960fc0c026642114906f033373065db07d978f0071e4abfa737702577bb003673f90d84f8422b7b28ee02923e0fd3c37a480b4f909ae93e095ddbc8c058404a29be060798467772d0376b1123c4aee02ae194db5273004f607dc059ddc04d2454008bdc7cc24772741315495fb2141)
(br 73
(k 7 11 0x3e6a4119c3bd7c8cf5ea105dd3feec4133f1877ab0f2d02407ba8bd8360d89a0c3841551047ec0fbb812f3760f0541e60572c4117ebd919981996611dcc29ea175ac33ab985df8c611135ea20afe8412fd4ff77bb01)
(br 23
(k 8 14 0x13208027bde407babc7997983c33d595a1bc65a27a8123ffdf98de1e60a9fe9981819a788fa8617b20d7a81fd06d387bc3835511477425134f0d482057ef7947997983c33d58378cb40fa7a81fafb07982a7fa66060127eae098f867288d80ba71fd89a0c3847a7d8954461dd09a78114904b25db18625dc07b43380c6d797f07af2006fb1e3fad895242c61339e6241f56c4a718cf846fbf9753ec44df23c95dc5d149c6335b73db12e9a1b53ed3c4d03a99b)
(k 8 14 0x26104346720d58794799798373f904dd88968a203eae6a2de134f15c3313030da3ea1844c2151af504c3de1ce3021016fb0f8998bff511dd9c7701df70a3c6145deec759b9523fa675ea12e660f095dc44bbef8f8ee820cc0c12b5808aa7f8730b54b68db1f75a845527304ade67773d0220211a926e0ba7078870b9d009334fa90f7ed03eaa2128a82bba0de7a3e20a88d952ae093b6ee478dc048685d684d3d0ad4f6812a4b957eee024347b33ad132424da91dc0ded9ba175a10936a7b43947c6cad579f72345))))
(br 43
(k 7 11 0x22ce55a0968776707f3c670fd59a607e6c263fa669e12c577f938a0ccc11cfe4e21f8499da84fff78fa9ca04d9f84ce4c1f84e7818df7701e2a1a3795ccc77cf453845d6b13442088227f2e28349106921b6ae3fe6f03235743fff4b38091ff417701)
(br 53
(k 6 12 0xee5d0657f87009747b1e99f128a0f4cc0c7dc19f084401d6845ac62cf8c2b6e62fd1482efb63b8bf45237ccd8412a5abb88d66e0cc0927b7a3812259687a06ae024b43d031b79)
(br 88
(k 6 9 0x1de0c047b870945f11487ec23fae20cc9e9213d263f43ba49ffb38ab2d07fee1514f7910f520261c9e5ee8f00585741980802ae198f8092fd0072c71331503)
(br 68
(k 7 11 0x981208b3956825a288120faa8b784d3c1b418773d090301be9db006fe12a6898832f0e048c3b654cb83e7a04751ab19a7897e928c3b781228ed85487019eab8253303cd3c7b6113dff0945fbbed95219b98a8e6773d45)
(k 7 13 0x21c520faf884f4925fa63c1f2fd0127a3cc4b0861e9449532e0f9e8d8773d30898bb2d0ce1c06ae708bad608aa52420c4813b6ee02208061b25036c23fa00849443bda84a8f1b82eb44da93d09666095dd9c2d04b5eea22d9fbc81e49995dd06241b129a61b1fd4ecb819b5808a882d31846636198189e7f80b732a73ec77db21c1e654f2c495aa93d45)))))))))
(br 200
(br 171
(k 7 12 0x1cf7c125965c018d0439f24544926a200c1ef9be9f63ea03f6423faa484907cafbf880803812393ec32b78047cbb2e0c2df29fbf960181eff603e1206ca448a2897fb002ba03650024751e197127066b0de277e3c090240601650240d87b1e02579306c9e13f1e7a02caa21120921016741)
(br 176
(k 6 12 0x8a044a5c4e10e31a3f618471331fb67b98115b33f65e41113c27634ffa4fb0f50151235c48a92420969eebe026462a0999008818a8b7c61ea0aa8914121609b710315974d)
(k 8 12 0x122e8b8df0fd760c12261bf1e8312047336f4f0121a5a379ac92022d5ac922780f7c06a58669e02e4d9e07360a90227635c41583490a5ac05740a808cc296b102662688c20da9b815010f55138927069226426f84e91f5b89bf122048d9e479051a6d931ac6d1b0d67e6d6fb509144093f09e67be1fdadb40304cdae806449c74c1c787ac6b20ccc3ccdf617f1ac61935591e2f725d2c090b334d137303889b58d6493f0d6125afa1ac6b3f1090b0e2d62246b710161df11)))
(br 207
(br 176
(k 7 13 0x30b3f3681597009b50b4ff3281147e45ee6601990015309004542cca7e3cb6a68156d0130f1f61361d3f48d1047ec223625e1c99331311a46b888d6f8749012104402cfc4c2101610891387134053c2902a02426108d21813349df)
(br 181
(k 5 9 0x18aa5dc42532a68d61f9240fe9f87e3eed6fa399c83f5fd1e794329fb0a6ed85fd7989)
(br 191
(k 6 12 0x854f21c243e0fb7c82ab25587c90eab4fd1ec12198568f9fd8fead3e3ecad0da13b60fd86246c368fccc7b2ad0584abad5720481bf4497e49bf9024bdb0b13)
(k 8 12 0x925934656b1344dbf024417f70266c094d0b13156429f87e260fcf6aa021b531047ef3120924fd238d13a151fb0564c15010b07a168916a9a891b02485c7d918f51202c221d341fc2502a6490b0c2e31226420125a9a137a42bca0da96d7b6024542f718244c2c93106ae2432a65345583638df980b59376c04a6df802004a47cc046a6c2027f123ee1120b1fb3302e4c890f57ea6024200dc7d91be806e2d64d0db6d4de50129b7e0480409130bb5ad))))
(br 214
(k 7 13 0x55890b403097307a9b5200c03552599aaeb4e51fd844d448dab52249b26abe5ad086a46c4905216d6248734f37d847d64c250bc0c4112a7e784a20c2841170db6e119fc28fe84ba636867d4908e27e23ea0a948424ab22a59f2e2830481998d62f40d58985d6b00b33834901216126fc16ba08fac094314efc090b612107aa62e87e0d8fa9f8895aeb40a5452421dfa901)
(k 8 14 0xdfa90842c05ae94c35efb88c22d369121253e430b891a6ef871a997089ad6b0b5494494cbc2a9a169e2071addb44b59beee3ea7e219415494d113d63fc08bc2a42019d32e279f9b489df15a3f8fe5ea43020b534bc33018a85bf8800968d67eca35b680ca1ff136e29f1a6ef87e14c01376be3084ab4933005842efe429c48c25144b59beee3bc19f8c78ee3b843bfd6810cc55040fe93b622385fd1249a69ac7f5fa490838b5ed83f13fd3d43efc6b89ad19fb68933c650fbf7725)))))))
(br 194
(br 176
(br 203
(br 174
(k 7 11 0x4bb74cc4fb303f69ee8b5b01e00c7d94a9fa1fa08a9ff6b160553fc971799047edfc00c7ec0fd9ea5fb4fdc0053fdbed4e1cfb36333ccf33af1163e201efe9ee8b051170209b0ec21799053f16d4b3cf13)
(br 207
(k 7 11 0x18e0c71ed463daa68c72f3409bdc10a7b8c7e93d01437bafc091805cb1fec011f27b998ae0805815acec6882099f87e206c38821044cfc153dc3f8b287f1333f1fb0f00863ec3f53dd3fc00908fdb187e630010d05676f71c3f838b)
(br 119
(k 6 9 0x7f1a3f600c587eab09e2601c7bd11419dda260a1e0a1e90513c509e27d08aba1051357a9a6805af09e0a260121)
(k 8 12 0x12ede1f898c411af04c7e35056bd3408d592f8e156c733bd0040513832642226d5e205bc047ed331a5796607eace7fc073c85fc47d4319f981f91b99061e63f608c0401829322a6a5e2319e80103446df2a31972d47e602a038f7a7e22047ec119f8472e41a3b781533af0cf954ce989e6e084ce04041ba689e5e80e398bf8e58198a9f9e40887f81ffc20c62d3fc1145bfe88b4f722f1dbf43f0fc443f6f403d4cc442287ee7908c5c713e7469154d8f))))
(br 147
(k 7 11 0x477b22c0d470902a626a258b736112b66aae0229a6a62094fec1226b2094dc129ba747d4511828efe09b3fe95b8918c94cc63ab0844b9e9e1ce5c2df4b192e5b08c2ac73605c3e03e65ee1e126a04a0ab88397369880ab385cfc09411303)
(br 175
(k 8 12 0x993300c7ecd2204849e10b083f5b206f440adf09853d420c081f5b10a79877c81000dfc4874e672c81411701001471787c33c3814245c21015c4269f99d6ccebc0b64fd4f4d6d0045b4fc7310fe1733d3c3f612103f5b3ff0b316b3388793c3f2788c75f14117bd0052f74f30805dd314bc5c5ad29c53c4006853e3c08e1c061227e38060a820820a1e1b7a4c7414f02fc13f615b4d13)
(br 182
(k 6 10 0x211fb27802c2459ff82511e1df03f69fe13e043e6f420f0812578ca62fe200a08c5b5251708226592040585a420c588b1f1250f)
(br 210
(k 8 13 0xd8dbd398230680c240a10c0b49362f4540ac7990adc101899be030231e113234c08269e37a004540a017bdfcc693f30c6072c450144c028204da4945c44adb140fadc580209c5de881137334c06409198a781369102d2024104c9e09a04040bbec206ba62086a740357d3b022756d9e34338b96c83c37a1f987e6ff6194d465af1f9f88653f9cc83d56c9900a675e0cc144d0534459a4242a18828272e04c2413053f8303e205575787ee07e8298203cf13250f)
(k 6 8 0x14ffcdf6120dbe0162ef53c630d4047329a0a82261e048c69e16e2c45f79f98da69671164ac61e4581ab6348c45c9e22c7c4630d0f6f745))))))
(br 156
(br 182
(k 7 12 0xd28a11c34152f2d13c4f3f13e5c238682a5e5ade162ca6f87ecf8842557630732a6312c6b0d623621a5a4f0d32a63810104b314969ebb64a151b6aa004e4db558f810c51f55f92047c46dc0aa9182d1512b1e1223c3fe07b423cfc0c3ea549b629e2c654b4bc4c9f096427f1cb00c9e1343fc11ed02434b421089a4063c05c552cca0f2931)
(br 188
(k 6 11 0x3137c4d641fbc8b1673c861713ccdb18d33fb04916810cedf67f74e2f07c4aa46266f98a793a2f53d9c13a3f6394fbd930967ee45aa89732e2022091c34a3978c11f1230cc9e415545)
(br 180
(k 8 11 0x2960088c2401336d22e2d48c170d6f7450399b5b0e6546d3104a460484a4639a88fc8f415c34b4558de4024bc43d636f001d89689fbec604881e9a52048c79155b9b1ec121500c9fbe01a8e090abc96988611ffb8430978adef8a51ca78722f7a081bd1e9ff8b87ac2d203264c9fec9a264044f31030b70224c3424005570440aa91803631b4c4353d4068a8635b81a72f10343fc00a68aa23057b40c318053dc055e4b44701b50d4bdb)
(k 8 13 0x6b1f88931e31942b618df4ab1f93fd6dc43c35b68dadee35956004469eda5e2068016d030ff4eed8823ff0c596411700409c78bce4138b4f930a29e478ce1e5a4149bd096520e6943c07bfcd8d6691ae846d5b2747208d3c2f277a0b85b6622020fd9a5164d9c8c2018e4ffc1a5540d2c348ffc969ea2fa112d6ca49b1afa4960f2bfa1e6016d8fd85a819798b6cc440fe5e3f7d200d5472920034b4f555710f132c48116a48f2522862c3a4bc308fdd79bc92403717f0f6325))))
(br 174
(k 8 12 0x5897880a034b06dbd3ff03f77a2e07eef53d6326348d79ee2136d425df9789a26a7d39b9241f2d9b6b5631244d1a48c4d2f371330404cfc3d244480887a7134103c4b630b44de5fc4b1e4794b2040244b184c169c132587917f8fcaac177409ee1e3feab0523a5611546b33848c25a08ed405a5124d7d3024d8b6cc1f0121180a7b87d858c1ba6838f0926c47ebc24be9365e62d092ff021b69a7f1fb2100736588b45e61c292ff025e224b28ca1fd2279abc079c8552f037f03c372d4d4b1311)
(br 180
(br 151
(k 8 14 0x931528c787f11523d44bf4638f85e22ae63d98e03d20a8408082ac66d03db0044605404da07263e9b98ea67fe418e13f97f8c7bd3f92ea7881a29847033f97f1150c5ea7e87f6c7e13f106d694fd70bf8e58ba9b084dabd4b1ff948b8556ece80c510198a3f107d6c8e4c6e07c42a216dfd3ada10e3a9a780516d3f7c5a2da0c29ad908ba5202c202d8486978810c7d387f906e15d8090d514b2d0857a5b6d79)
(k 8 13 0xf23cb191e632dcd8d679570822e6baf0f2bea3cc78a615d3e4b433f495cbcec429d89e47c299e4bcc792d431109e7e08c25b4b10889ee63392f758c392a8119a848353358884e62ab6044bdc28848542267b9c7b1cd815b11ac6b216d27467a54f015d1e402635e429a79ec3f099b5b037a7090bbb69f2171556a8f2e91ca8c127ca243cbf9ed387bba20962224e8419ddb274bc5cc8d8c5893ab6a62776cba0d21ff5d9fe9089a7eab53dd0c7b65d1b85b3f294bfa3d2153a714c81372044481a5230161))
(br 182
(k 8 12 0x4197a2623b1ca41445e612810964f01c7bd02897ebf8848038e9b1e24b2c24e39b63c520a800c797883ff1d36d43171d34248ab1e545d009db8f149898e81130690d1c8483101c72f185102025d2d404bfdc78a4c440aa99e858f1a69ccf19e12154f7409190e3085ca4bc4d940e15f98a1bfde595e62ca8199789a6c780a8b98826c25296421086b26a58c27965079481787ec4d2a9b6206202217b42d2f137d0b5950f897995e024bc4cb461314d8f11)
(br 160
(k 8 13 0xdb6d3186b3635ab831c3fef5bdcfe0e6151e7f21130267e21ac240fc42fe66271e2207eb61554efe0156e9426e3be07e229216cfd4dacdf16c1316c048dc4274073c9d8d4904eadc68084d4c85842da3d4c005a57f1cb1a7128d5b71df049a7b50049f1e0d54f6a03fd4f6a133f1092fa27f0c7a8802e9fe7d37eafda84d24130015b6f70d5f63d4f1ef49d1b6ffb4e67bf800a487e93a4ebfe8615333d6a92faff71e023018d9d5b2131)
(br 126
(k 7 11 0x2f892290156e74844f0d44eabc53d5404c282a9d21675b9b13b4a5b4189720ce90b1831d280a4392e95556ece90a788567275566c049d0452c368852c00ce843e3de89d011490a5c7c8019d00fd0136de89d011490a5af8da98c4ea780b8343f49b8e150849e619d015531)
(k 8 12 0x1fcafb55f12bc1fa2de95e43de279e58c9b16814ebd36c4243c94860d790936c50c4404b994d5703408697b642be2036a08ecd6a43089a7571569e02feaa3f8239d714180508d2d3bb608e74797f890be96119067694858d840d33cd4291081adfe11430a407dc5fd6d8c09a9210a986af29e21e4342f4d3f91c48a27bc83d21145354e9dfc19bfe815717f00128cea7e586a5286aa24b8432c4ff5b49c7bd07ec655312a9230a9ad8f2524213fc098518ea64ffa72f1024554f9d4db531))))))))
(br 202
(br 74
(br 174
(k 7 10 0x1631e716db3852824255a84c61379e02638f0c6ce03efe145ea8c789bb8411323c12fa6edfc20dd89ed811eac14ab04eee1de69584229046c011303c07bf8a11b8ba50c56329db05ad)
(k 8 13 0x11de4140197014e245df028f78d8280504770ee82d210584fc410baff1e59a4cb82609d6c4c0802efd6834d2b0833050cc06b434d29ddbcd044093dc6a020c43fe3f2ab081692b5b4067cc8127b83fe6b27ca36a6655746f988835a8a0a57705eb594b42ecc8c2ad653f00a62ad6d799f0b41674edfea59525d4286ee04abb80afa49e440814043682c23f92a1499a483d889688e9ef23d85e6a8a622789617d2e6e540ff2e963559311366a33a58779743015d8d))
(br 66
(br 182
(k 7 11 0x13ec4b5d1b44c1bad0c41877d3c079a5989b40436b7b8965db305ddf4b95db5f01200a0b484fbd10b6831010050ef600a0883096a242629fbe8e2083e3bd9808279c57d66ef2a4184241bf8e58a4c634871454a124113c4fd2ab44f4bb3010455ac60010063c63eb76c2788402977e2cd3cc01d38b1325)
(br 174
(k 7 10 0x2b404211e47f0fef3429e21dde5bc3c212913136871b1826a0fab46cbc4292b56c07ebfab58c4f208618779138f0ee363bbf80279134bdb2c463772f4ca0dcea096250bb863774193228c214805615b4cab802d6d0855c3a08b5846c1fb080a8729137905a3e31bb81b2fb4390ebb4f707e90e3ec2498b65209814291b0fad49a5)
(br 184
(k 8 12 0x4fca821e157404621dc06be76c438900fd080a55dc4f1a9898431cc4efb618df82780bb836630a0040a1bdb611fd224dbb53f8a17706d85bfd7c4bc43b8085dd9310936a5d95448188f83ee23ba299dfc31228451f1b0c7cfb5f95b50959d015ddb4b136ba10bb8611ff1deac00505dc7c6c2e8fcc8295d04ff4d0f577a05856c2900296350455135bb4f71143f4293c8298b451f3103d41fa3b83f1470fd5f1741213dcde6ba93a19f95a5)
(k 7 11 0x411bfcbc4105dda5bf1ea523c23ad9f88f4138800a0c7edefd6c48772d4daf23ba0c98c2995d0774122b4b7e244d37d844129082361895c5220b0afcc89a29351ad1e293096858d69dc3b808ee611b41930c5146d7947a59f))))
(br 114
(k 7 10 0xfa32edc78a17d11f3685db97026ef1208e628a02e02524d9371e10d36030bcabb3e42962ce410f25a225f837fcba6f3c1f4263772512f0a5702404d297f88a1f08882ee863619ddc4d97e9024bcdc2ae8088a279163d434a2878572e97c79428a49e4bb2e1497c47452ed2cd81fa510c29493308e293345029172fd5d4b318d)
(br 82
(br 184
(k 7 10 0x524287d050c34902ba4211097811705a865ddb77069816126ddc2c61c9736bb42020c2fe1047d2e8625aeed8816100336bb4ab600a1dc15bc3bc980aff5802bb2a04809792d12c9212f2c526e1970b2e20d6461b74b5d0131)
(k 7 10 0x1f47e09202bb2f9e5697447478792d432ef285220841a1572b4a53dc0c5ec128a41470ee8a1dd95e4b6967c56bd85a122b51e5b2a568ad2d955725c4a84c790c0496d68d897592b4195dc1e131e2955a2e525a625688e3f956c7b85a2b4b43fc6d124d25a5e30a5698492b13b8292d31650472fcaa5cc4da2d4b0137))
(k 7 10 0x11424cb88f45898109e29b12d5c63d605af22388fca8a628625cc5763410fd29226096a24902d0fad7913bf2517e420d25b5b2a0b6555c1692b6a1203e7fa128496d68d825d752d6419ef88f2e9e1267d0925c7969892e08ba1859787023161f4263c1f0847cc67bb292d1337)))))
(br 210
(br 74
(br 176
(k 8 12 0xad33257b06d0413d4cc6c57ddbd80f892d783ca885c53cf1b971387025177b067c08dcb8578d8f892f9e4a263aeec0d97355918e1a0f531e640b9844433c7304966c4b89988174492b1b320411737b4c686834d9dfe7c080897eb09bbf8e5fb0604019d0cf330125c4c953caf37c4ac21881b6706ebc4c268d419a6ccef8cf4c99928635e3f25ee17a0265ee1e9b327e8d065772687d7ca84d992e807a69debc4eac004c77c0fd357c01c199004c11325ad05)
(br 174
(k 6 8 0x18eed2efea502efe07e441ab05a56111382639841fd59028d80f4f734cbdc5567dddf8993a8b0c6fa006762ca4134586305a50f18a004fddff053abf89ad)
(br 184
(k 8 14 0x1122265dfc02d88a2834a2f91225ca8ff89635bb2765c01bd7ca0bdf93dcbdc7b00dd89e06c849a672efe31cfc40065d256c4b9a94d2988552f10b8a7bb0bbf836254169c2596904408681407ae958412f83d6ee0021b76971512e633a3940680a7bdd8922d82e9a532eab11431042a9890a2fb9b010bf81275024ecdd280d589a4e80d4e8097e80d4e80c2a4802520080d5b002b70a9229a509e6209a621a03cb2e015821ea069f6fc6713cbe9b019d955d)
(k 6 10 0x554462fdf4050155e64fd2e31b143ea6a762c2c5355e677c0076d660057436fa5e21f506fc37c16b4ad001adc104c6e8462d6dfc2841ad578981))))
(br 98
(br 176
(br 174
(k 7 14 0x34ad533da2bc8bd39919e06af066361304f3f4abe300dbc01b4abcc96a0fcccde0ab69fa1a4041f102d786922dfec7c469055b00fd30f507c6c3d0fd01ccd78b7a8d3332b803b34e97c6d5e579449e33f4d16b3032b407ed680f4c144c3cc678084c19b489d6f30faf87)
(br 144
(k 6 8 0x7b9d02805e54484de111330240f8a825140294988b8138701413874d0f0218d348481e330577)
(br 184
(k 7 11 0x48faa3dc7372e083fa1bf5bfb80218807ac01879d18433ad80262dea2d8774380b08026376ab0c44390808f89e0513f7c821877cee036057406557c4cf289e1e6188ee5d011f006ac019743)
(k 8 13 0x811f91669df003963f5f084019fdecc86004558e3782e980a0174ed403008163cd344f0089e0abe036128a3ea7e0285f81730153407ec5c4efcc80f5b098638fe8de0a22dce243f4090399024023ba28836f0480a813303690818b731320a9a6283717120c45c477cd44c8069906adcd840a747c0c6c3510206ce8f8de2a064f3133c1167f08153133e05a434c5f94815d990197))))
(br 174
(k 8 11 0x2642226f3d66af77eb1769f14c8086c611843d41b81112bcafeb0de9dded46ff11bdb6a01824078ff80356c20b4a5a8fabf14881331f53e145dbeb09080f7d18604443ee7afc67df8020337c7e86140f40ab976c2ee260137e63ee07e5a6c4930a6c89226bc4030f300df55d8c4f4091336025f86daf99bda9163e20aef6deb726c3cc4f51eebc52608879d38bed540f30f88074ed30513ad)
(br 184
(br 126
(k 6 10 0x184459504f4920614c206d2ad89f2b36278d44f973132d0218b292c255949662205866c34012dffa1619b2545561319d154ee4f2760463b48841087e8ff9029d9706ebe9d95318501)
(k 8 12 0x57004122204ad0b942616bddc2909edea9fa27437942d8a555ccc4178ce86ebec22fe7c566af0450218df804bf8afb06544aceedd397e408892aaf7730f5da8b68526ca402d790a3eee2861495570918e7e2318c692855b14988014f103f42375f12a375f00ac69b4e002f6c67717cddfdd8694048093c04407b40d0a7b63d7944f0f3062032e06a620bf486bd649e0484465908531ebca93011f0a10577ab43))
(br 182
(k 8 12 0x213b8eb130271342957d01e26308bcc8ac608ca84f01098addb1f513c30a780af95a2089aab2813a14abe9f8278085d944f378623ef5a040436920a882bf618afc8629ee0c657aca65c40a84046113224c4158b10226308ee1ea4540ca8610fab2e042a62d20179aab0f5c495a24802c29f641816302601610c2186543d6ec625223be0650fab2e14ae12ee0213f8e5a48a454870fab2c24c4099fc47d4012911af)
(k 6 9 0x17e0063d53f52e0954d5f2574cfc82fa008c422184bcc27aa8153dd8c6158e289a00cec5ef8774932efc18e95f50475975265c574b836bfdf8981)))))
(br 82
(br 176
(k 7 11 0x559bf45d8ae06626a01feca62e3a692a526fd069317304534d77c0502e5159352083b90d9a55364a9882a16c877c4ae59045e0406340063eb736408d8515f1a82a0a4fc44d0cd6f841107ec3d947c0cc40bb1b9692770629252054c469174fc4694a806639641811701970a40245cfc429e11241eca9a0d2020529df03e33491140a091721144330577af)
(br 182
(k 8 12 0xfd6985ec122a80b9fb7d740c2d4b95024df1137eb42af585b5b2aae40a9486363088da75290d5b6600ed55b2a568546f092b463b102eca56a5948896859c29087aa5611749f62201d6c0808430910c46bc01afa5d5e1840436458195e8d31dd65d954b00c4b01efabd3ec7d4005771c2184d786303638577c4a908aa436508d4915df02a80aee3cb84309af7fb31c92617f1cb07c61010179703c7069b34329c860205e5dbe0612a92175f4b152931)
(br 184
(br 126
(k 6 10 0x12a2fe7c44bc3820f2af8a5d56cd2a024b97e008ff93a14f2cbd98175f14b89d014b9531096b2185bc6329019b)
(k 8 13 0x21ecc7f4977e0c6bf941acd81a98a4984bc4204cc82c616d790e63ca13bb66230a08cefdfc0025e29b111f0aec6124398d28310da576c0294496008025e22ec06cd363fa08cbedbf812002b600efc09dc3306d058d8401438be96049a98d2d3812c7dfecc20bf9788312f157ad40fab8040a6cc7d2e6218d7bff285f2d18ad6549d4f88025f91686a204c54c31799f12f112e5697ac090a8235605441104125e2be20c6636616cd8feed883ca0225ab663a51f0528ff119743))
(k 4 7 0x105666318883d602f10149975dcf))))
(br 176
(k 8 12 0x1b06c7d536012360246dbd43f4048ddd8cf236046c7ccc0cc7cc53c2681fdeb3306c7d6642f8cde784d1f2895c114309e2d3339b033af31fd1b1f1590cd32023be3e624ce083e64c99cd817b9e848331f1fd1b030c47a4d00d7e40dc5a3463b94c6d4c14d9fbf689a3ff204979b171353c29499907f41297525bc492900c17cc3ce6e5c5f3c049906f842f8d81fd5f6f50fd304867790c62365ee2bb04571b0305)
(k 7 13 0x5f12f110477db04c2ee5905bfd265ceb0ae9f62712136026605e84168086c7ca5131119e44ad489a71b19e3e2f713a1013114904c132f5576377250ae0d8ff87e89e2c8f98f8b2508287d4bdc092df272a947fc2e5a3e07cb50c449b26c0bdc5ea3eff4e20a18d882bf1452451576308a86eb0881402f2afc26bddc0b8244d948aa68a243528d82d8aa1df98842cda6831b3bf5d8d)))))
(br 114
(br 174
(br 242
(k 7 11 0x2fdb6ce4133d2401004528dafcd087d52d083c96daf28494a262204ccfb4998182d8231f799331b450674a18ccd6de41b0084c0827eec60f4d2fc37fafcce781fc10dc699a4d499e24a248169093039e44b3c4c228247cd20f44849a904f6c137dcf1ba10fabfa0cd1fa7fe01804a91b2fd1f59e923e19c6d047f00a361181a7e8037f2f5576377)
(k 8 12 0x4104d9980eda95245289872b3bc84888225bc402260306ffcf8f09837bfb848fee3e205a51ba100c5fd04c7c821f76d122b8afda05a54fd0fd6377005a56f711431813ef8b67a4e987e808adbc863a501e6c61fa929a00b4aae0103a91259e2494850edc0879091e694b44449168cb0267a9c6ba51b037b6a5637703369030ee368a33c6c26f22958c018d8047c0119f02294bfc3ea8a36661349a9b5))
(br 190
(k 8 13 0x772f1bf0cb6a215dcbc76da42083bc9bec7d091c1dc0462fa92891248f9b05abe8dbb974270bb72e17896a7f3086ae2be6e3d7f4479fb89b6a0bdd0c4f3bc7902ba5e343b61342084b1cbc686967c1272c526218c7a8434c8d8124fc5de040411af850bb2ea5295bf46da181149a52f19b8d1324226ad594c5348018bb4cf84c9788b9a422ecbc908d21a4825e21e9a316343f8db4bb8fb8d234a684d3f731cbc4854c19f86044787e8811b15f2e1fadfa31e64bc484348d29ee2a654d49a9)
(br 206
(br 176
(k 7 14 0x257f3218d168a2480868d28d4589f458f992e34cfa2ccccb01990da12c71a48bde772358c340d0829a5ee1f922cba490fd1a40c14bc4127ac035f90118e18212154f74501998114d0180f68060fe81fba68b3307e29a223e22b89a626314c92021a0a69a1e57a48ba5ee1f91243f4060a7ee126f429cf83f5324de9e98c1e795b46315062a60a114db5)
(br 180
(k 7 11 0x5015be46d835e0352cc45085b7d730900c6b1b23c1fb5eee5d1341fe3bd38171103f6366cc4fdc006627a22b9a387aca1dcc41ad36be6846b29a715fca5d3b84614398f43fe1a08a684d27b87f6848e1fa976a077bd9312c6fb6f317f8363cc72bd32130bca0243b84b1ef5a42784a681f17789a12f1)
(k 7 12 0xfd0352c1e07efc1faba0d81b2303f57ebeadf242e0bb8492d04423b7c8fbb863770884836a69f888e318fad8420084534a4c4bf134a409264061574fdc0fd31c6f704536be4cb4e0bf7d2684b1c235f210b2c28dee2287e8229a976a00b5f7e2488832b1df4fc41947cbdd6cc41f175844bf1068424ab05772f1)))
(k 8 13 0x5f9081fb16052f11037ee5b500fd01215d29c590fac581b4b31d7f4e66248098c68860154d0190f2ae8d24f0b897ca633e0184200f2c89595b0154d21224414d5b4f714e11f681c59984d53248080248c0c7dc315324828892317b137ec101f13347049640236dfa008012ff02e0817f99c08146c34c4815340507e89f1f5028fe91859348147f40fe998243304ac82e0fd051b1f100a9aba3f869739f00f690905c15340cbc41cd251b7a14dccc73e007ca663c8a84f53054db5a9))))
(br 226
(br 90
(br 182
(k 8 13 0x2341fe0216925130230977afbf18c131258ea405da4c6f457b4bb8625d04d5f0e0530e271ea1286c97315795e279289d383c8493cc425348a44e14168992e2d310b449efaf4b218b1b45a3689425368b47ec2d044629b61496424b4226478c24a0944d2cdfad1c3161a52cb4449709e924b52c654d7809cb09ea5aaf8f093be6d29314d1b4548ab1f842d729522ac708b4813f15b4c5537a0a5a422d611e34849798459c2d3789ea2caee469946d4698abc27a9c2c8da58fa95e04614af4b2ff7fb8f023be11d2d0ada654fb2348bdf292195)
(k 7 11 0x2048d2a65f2821955d05a120df1b0826a1977952a631a0058d49bd15ec72bc154cf29b52024a8a7cacb827cbabd36a4af4aaa52f1b9e6781b7f029ad1b7d0038f0a6b46e2c1e4b445379467d7842277e3b85b630cf134f3d790260601cc8570981dd82702288513d134f49a925))
(br 182
(br 200
(k 7 13 0x2f477213591e1f5758478f0d2b554eb3ac3415556f53ad5b1ea3aebceb5503ea969f2a89e6279c7bac377f456e995a5f71eb7e646f6f2815311adc35e31c2b3e63a688ad6d28d05f662044c502b254a293f7c3cc047a78fe1310544798e38453446a49084f652342422ef261544c27efa5cc409023be8d3108604e16d015d)
(br 190
(k 4 5 0x152651028218cbb48854d8d)
(br 192
(k 6 9 0x368daaa2511a9e6d09d991a6d1146c6d045546d2a9289d088d091145458ec8bcc441852c5e62221c27d9f6a4d492b1849a9af0a43fa57848425f150a48f6d13c07be97c731)
(br 208
(k 7 10 0xee3087e1cba135797a620c67c50d48c6f45db2aaddda4125db524ac62bcdebca23405744715e1a130e04d04531ea177ac75c3f6800597ad04531eb4e0982513eb23872d7895dc2614248a82501eb4b21)
(k 7 12 0x21d422f5a6a463b115e7a09abda4c6824f84d665204d641287deb44397012a7ac9712818af8d0be5f325a91a45db318abe7e1d7e410c986b81041698136d98098c11cdad33e234a484c4341286c27b635c08015f12abe7c5792c68af046ce1c003664b3ebd6931d4f6807ed98c55f1a0ffc254bbd10366205844c239572c5262af21690c5251357b58296b63bf)))))
(br 174
(k 8 12 0x1259e2936c43dda493edb3c83e2949a5610f2063c87a836c0684249e9ad6df5160052696044401a299e0439e3f0233efd4b6602af27d1608f9f038b01b4f54ec7beeda958ddc0c7b65234cfd28114a58f6d7e06c1b6f55be518c22308277645290f38b1b61ea810b70a00cede8030f50cdb48a52fb5a758032fb07d46c9e2bf222f688a00815327a3cb1b3ceb0065f64f15f9134c600c6e67b794992781f31f724828a5268d89e7913034fd6f500c0981dd99f024f3b43bb181a287988d125a403124b6be60fd63a5045639d8b09e64f15f91b7b53413cf87a9)
(br 190
(k 6 10 0x114fa00d29421958c5d99db3f1dc017d0ba021b13cc65e04559327f3e0553b2e9b520045e9dc04fc43b80a0c08828a085953c853298e3ea29318d)
(br 206
(k 8 14 0x319dc07edea59c3a4b4de8a66d13c9ee6d047865c49af0f22a00e38166536a43f0fc6c9d1f9b404950db2afa1b5340732be6005a44cd49f84ca689a9eebf20a8fea040c536b4310fd05df13452a96d5f06c29e541422e98687ea743e8d8fc0d1c4ec3816be7c1fd2adbec499bdc219f25d34045e9261fa0febe95e9a03d60623fb3e24097885f309af878f5086b2eb12e6204d7c3afc881334392e9e188c2ca1f49b0bca156384407b404989023159124da0125faba77310c33a2181010d0bb2a306ad3c9581058d)
(k 7 10 0x10c4af19b6134e1030a02ba0faa795090fb2abae61029e09a709b2eba631a18863ca0c32679310834213dcd8469279e4c263b74e00b2a62bb3e0c77349bd0f2c617887e1fae73e1e4558e054da9))))))
(br 206
(br 118
(k 6 10 0x1863422c4c953e1862d3e0f8c687e8ba9ee3fe13abb1b2a0ef1a2561ab22c959f0fbbe09e1eb264a1f43cffe03ccd2b96c54189ad)
(br 190
(k 6 7 0x81079d493e63a046c770ee83021a5e22542431010498101970050674108088a8d03df504bb0fc88f56953f2a44f319737)
(br 82
(k 7 10 0x3687842c622869a1010ef172a319f11c27bca8da62b2024c61c6b4998c2b484c44f98a7b8422ea7bc0b4809b8419d0c42423bd87e12b20c7531e6012ef1e67f59b02ebada3b9885b69156d3c22181018d)
(k 8 13 0x137c3cdbb2a4486c019d9b2244f30bed3c4dc57cf8bb1b3b0e08bbf5a07ecf8371a00802d30fd18c469087ae0d481fabc245f8187234c6026fda0574c54e9f59a65f17f7d5ba4689714136fab766c144cead3cb1096ad2e95016fb00127dd49537fa64d8dafc80127dd4b0437db3206cf665849995218d6857c4c98484adf04a6f5e26b207dec26024269e7822ec26761c1b8944c87314f1f1))))
(br 182
(k 8 12 0x6dc5bd27c7dc8f046caf58091e62ffa19f2a624a895cf652586d09234db8e4ac0c280ae87d613292c1f61f141adbd4cc01616967c2899080053d50457bef5bfe9744af58bc33edc3712257ff0f84b8a26ee0aade6d2013693190ef86f31325bf37c32bbb4ca8c5a11638a0fb87cabed68ca3287f8e5ed02469450d265e51bf02ba021a0bf1a439f2a438690f3438f880247041b34f321c682115af0dbfa9)
(br 174
(k 7 10 0xdb89132fcaf6ff2fcdff1e22e244ddc16da44987ab18b77f122fe2566078aa09c7daf6256c4980b6e30c7dc4b1c5d685b27eb18c63e213ed273d7e09eb363ed34d662cb2c3eb6439b2897fb631f118f3e2c0bf741327879a4812d34599a9)
(k 7 12 0x10c02e0aec6831a1976353e622acbd017ff639121fa106ef7958b448890f32e87e842bd17a2a438b2f626ff4c17cdfee6cab1f1081954f7009955969559ba037e78204812b206683ba0237521765d3e27654dfe07e863b686062033a062033b2abb1a12634349fcf88d9534c18950829332693f102024f9709d013f8e58a401418d21a9cf))))))))))
(br 159
(br 132
(br 178
(br 109
(br 126
(k 7 11 0x6b02e1f22d9fd87fd7c0c45c3e72c54ad8c59e29b0dcfa148446eaa24fb4936ff069180b88afa5cab88bea610552f56108c438fa8589e05f1aad3b78bea21c2c8555a70f301faed171380b1fb2f507caf81ff9ba4c2f51563ed6c934a87fa2f51563ed6dfc77ec1707c87216d5654bd4bcc1542c7ec922715cb210270d0b3ac163eafa59364d858fabe4604274adbf8580b5b8904f90b2ffbf55ad)
(k 8 12 0x2f5215b0b66e2218f84412177314c618a42b7520b888f82aa2614dc21530deaa1b410135fe9e7c07fc8634d3b8bfaa5bdec8d840ffc980f393271544323170179385076e24290a5a78711f52dbd80d7f5480bcba7033103b6d690462e05c98894730a7d908a41ff90862a885c99384e30c98c2f6c6058168e09c2c0c2c8f982eda10625bd5421a084e0636224893b1bcde14375f033d21f3781a58456f10aa75d985be3ec6d0f9235bad))
(k 7 12 0x1d6be07cd7ca2ba621386f5ff8b98818a8ee186bc61630dad2389fc47d405dbcda9ab6630e5782e62b2318d21ba58517f11f505d6cc53dec1f2e80f74304ea6c30e0beb68613aeac8c6274f190195baf2244eaf77032b6222d8bd5724f15f0eee2e40c0f319111f03236278658eb44f0ca540cadab81fae1126a2424eba5c8540f84f72de067b3145))
(br 194
(br 151
(k 8 12 0x24c2a0f97e841c3bd805841381dc827010baa38e0a74efead1f4f0460205278da349244ede060a69f8e20c0d1403151269224d3437836920cf405fc72c0327c78890100a1dade46025e61c405a40500c3fd236e809ff8b84185523175d01612908dc701106bb08c6f5dcb016110637ab4ffc56aeb080dc82a7b014addd1bc1f5f0550fd6f50f80f2c692ad691808b853c2bd87f16f5225842e02116bf8e011f4f5b)
(br 156
(k 7 11 0xd3360cca89d6418dbd36329e4495c1927ca89ec68a0860317f887db6a96448bbba05e317123193d3aa82fb27c97dbed36175bed36bf24da2c633f7186d7b4453688302aa462d8275b810d01)
(k 8 13 0x294949c1b94a18298b51f9bb1dad808225dc68336b5e0895c45af14f6a23205721a023f525a83fd3fb0f365895213716c278328abf666596f840d710015b450b895411552a5a8fb74172f5b4f01f014f229390c680d01a95d0c64d814654c2718dec6310216cbe364c9c653c31adaa44a0c979810dff9bd742e979cfcd8a58d548824b8a3faa41fd8c21276f50557f1cb304aab71ee5f5a72ec77ba9e2095453af828636f23810161)))
(br 202
(br 74
(k 6 8 0x763362c21b46414613d809cbe3574653c468c231853b102c244d6a091aba020656c7fe774f8277718896bb1a2545)
(br 82
(k 6 9 0xba072e2ead4efcaa59f0c402af892c31a53b2080cb857c4202a563fe940aac85731014b5d8d)
(k 8 13 0x43a88b330c380ae9b8030634a9601f038bb35d001167ac079da9740cc52d3dcdd7c27c794b3e1890f4a4312ade2798c783e65808d9ba3843ae9b88a410290ebb4a188313b5f02c57c0584629e6e18a2843c7b87990ea2166ee0f9bac9670ebeba971a14a02279152c6309c663ddc1b80b0836c0e3d4a0027efb66e375a4a00a4f3b13d16242faf88bbca2e814954f4b8d0455d3d8ae1b19594381169cffb6a6202f8ebeba0fa62df20f3ad030c35a9513861c7314f372f)))
(br 210
(br 82
(k 7 11 0x254b60f8a5015f0c6491ff808ffdc8324d9dd8ae8210102f32edfc62de024631864190524c5d5b0b6230e2560577c6034ac31a032d29a0047e3453088c75be36b114620c5a423a60c807bc12a031b060060d6e06e4310296a810161a9)
(k 8 15 0x8a2ac5c4845ad2501d82d2b089e622a8960555404ed763440902bff0f9010c61c4511bb2023f7ed13c7c417c0584ba3105a900a622c4c45498818a95e1844a221ee03ff0ec36256ac8175b0ad553746d898bd8ad03023c6d60636fad03b94534c25548a830c08c437d98a3abcdd5217c17cfd088beb6de023d618b7daf8ac685d590226ea9155f9b511336450dcc411ade626e234dea4fdc468c24ade548adaf68589b9fdd66214e5f0fd8d030e590c08690fd31375d1026e0c2f67ee8b89ad550ba5498ac881a911262bb616f050123))
(br 226
(k 8 13 0x10e031b08a335e3856c0657cfccec8701851314f218b045ad63578aa17fa78aa06629a0da454b590692fd36e392e5f23955bd3c2c45411c73103950533b268a6a42df09367c312c8828a268544d110c29ab61766c2181174c434040b1a134a9b3011855ab623d5a568ee7b164ddb52b19280c5556431877b0ad6f450a91597176de8e4aaa98818616fb758c29fa932e8c25d8715b3e246d98ad6fb0dabfd72a1b7aebe3d418b79b417da51a626d950ba626d8bed2b4da0be9a49cad385f955d3155013723)
(k 6 9 0x4393e021f127c1df8465ae9080c686800b0c68287b871a5da206b55404dc2ec05841b4a62c6389ad25))))))
(br 117
(br 202
(br 156
(k 7 13 0x2ded9b8550c0f9b82c3fa58c081fb1150311407f4de9d3ec457f91143ea30adf4a386859dd033d8c4a789e8a8e115dc9e2299968322c4f42ade331dfa40cbc07f99886093ba0e5ece728182847012c8632147cd4e6e01c82039305a3fa6e9fa2082d1fd37a1e3184611873dcffc9112cc801852bf6b486d6711c05441790a3fa668a2288a224d861632f133891b)
(br 151
(k 7 10 0x6e1bb8d39340306ed2db6e12cdc07e9cded405c8a7dfc1b0ee7c238d9b8386e0068e6f6a00d2d3efe0d8373e0d9b83a7d8fa88a330cc336da244b37a771014359146a682e30998dad801c3fcbc034b370d437a77102a6a8d4d00a66031bb1)
(k 8 15 0x13d8c1b10e923b9b27d8825570b837bb62d887e1bb586e2e0bc7984b333594807369bd8a18880600f7607625927858ab81249617b4254b6f037020392a8c9840afed886e0c1f04a925fa0d84b7f12694955d8c4b293318c37b1208c607710c65241b708a5d80a38da1bb8962f0dc447f06f760e4086c1bdda5d2d883186c9776660a33814374b4f204864702833bb08e0f229b1b012b1bf9981b9b674b0161)))
(br 192
(br 174
(k 6 10 0x5b4826d26c41c169b888f87308818b20117006da05fc2937f01889989b7f5199763e4388d88997601cdd3c499161)
(br 163
(k 7 11 0x1469c1fe160a1531061c50b110c6664f0a9b252a7c81f712324d9c4db0a988c68368a98831aac48541c0b46db19886b882616061870dbb0bc2c15c4db40f43fe4cc662aa149683889b802a2d321498c8e25c41180c542c0cea29ebca16847ca2a1b67ec5a5d8e32a14d3f4e3cafa0b1100afa179869bee2b79a2d5463998907ad)
(br 185
(k 6 12 0x1ccd8c3082a986b398b8cdb49b1c46d019bab82f316db4cc04c663fe315c5be68454b8ad9360fc22e04b0f5bb169bb58019b02f31ff33bb6111)
(br 119
(k 4 5 0x1b6a431918c7d71215)
(br 207
(br 31
(k 7 12 0x319b44c3181423d2368c66de96b330c43e9e0227e9323152da2150cdeca36f58543f2f370227e6d5306b523688b38b81f91c883991c88fee2491034463fa08cfcc6022207f0b764f2f0c466230561)
(br 20
(k 8 14 0x2a4461b4446b15cd6173088979bda8c6154c4dc1f8d1a83105cb4451aa90d711520a06b6db5a946978595219831998c5ffb42ab0aa7ae2418ccdac549b952ed3fb2a7ac5c198fe805844417150ca621a595135a5a8d6a418ccdac2e6db08897c8836888465f30674c19a70227e1e60c8334e44844fcfeefd78417308fb82229c4bfe8320ce9c331ff6d0468629914bcfc0894cfc3124ccdb73fefec43c886d3375b581fb91890a95a0a1b55cd661118fb022c619b681191650aa2d2f1b13c2f02b08c1673699d3832089958c176dad4fd07)
(k 5 6 0x30b488a1f93f1a594570460ac2c605c142a6b6d)))
(k 5 9 0x711f120cc723120a60f5a030b4b8eecc8d6a4145915))))))
(br 182
(br 186
(k 7 11 0x168a895124484b87f8feb5a9865bf448cb16199844f1f1fb0cb7e8b03fc0ff7fb03fd5625bc0ffc1032aa8343fd1e7d8c0f97e8efd2611f452250f507d7730a7d8c2b631d8988ee8a329ffc148b852ee0fc3fec47c771f6c47dcb44412a236226589892a25336d)
(br 178
(k 7 11 0x4dc56c7101540d3b886d6ed40993ec7d482ee0993ec35ca9483e899f91207ec9f6afb595715b1103f5b6915e23109f76ab6d2e22d8581b38e98461baf08ed29f72b52011a7b28d29f63ea6238b18d20c2d37e6d85da8c617110d22e611f75bad)
(br 194
(k 7 10 0x3287ed56ce2b7030dd9b4a562409289888430945fe960fa83eabf2461297da86908e7ef16462f1f116c110c23ee1fa7715b86d4833b53ff867811f71c4a95b4f72045acfb6c958c250b85771b111ad)
(br 210
(k 8 11 0x9e319880faa398a063d40ff87e9463ad2b49e0a98bfd89e3140daf695e08f4e636a1312a1fa112621fa4ba7102de135f3ad5517cd5e2186c3edfabf30135f3ad55011af14315ed352ad1850231137fb0227a6b15f4a23d6b19fb8f88228b662d26335869a9568e928d38c75a625e68e03362622a34cc434e9d4818d983ef2ad207dec58eb60430a7d86917062c6016135ad87a15c7d8ec46315e5787a8fedd8ad1f72d29110d)
(k 7 12 0xc75a2d8c63f1635b4c1fad9dd3ec08a9f6d2b75b2a1fab44f189dc3e83ee3eab112b484ac75a2544ad352ffe0623e71a631f0b6d26b2b55456b49ac3443988623f1604a1ea2bedc7f1eb0e0963412c3b287dfb400c088e62450da511c130c49f4e6dd68fa95bd6116b4346d4f88474f898a7d9d696aa204c4811b102d211aded95b523)))))
(br 177
(k 7 12 0xe650ee61bf7f0a863bf89018dfbfc4c683bbf83b31050ab4d48e63fc6a2430add4c08062d20a81a9711de442c4c4ca89470c4e20a0e36205c49138919cc032283830b8b4d49f8b10899bb12c5247c1c124cda6a46300400a7918d266e20337f9101496125)
(br 174
(k 7 12 0xc21c216235a176337111130dae732315fd5a38d49cc184ff207af498a0a0ccd6d6a5c4456c0ae22164958d684fda918a50fd2d5fcd4897177016ce491cdc5858c3bb18ee2224d8899b113d58c7111df90934f5637303f622a1373233e2d880f50c3634ed326d2526fec61765f60cc3d74dc44704ad6d07)
(k 7 12 0x1123ba91531a0fd6c1fb0cf856b68fd6c4541a9b50ef3e0fd6c83526b4a264475a184313048c6b12a669033e15b11a9710088fcb88339bb7a9186b422a2c0352820c5c51a1da26b6c4492a5c427d8dfc22b485361c5a93f0d33e89ad5b0b08a7e01ffca0544b18ee49bf896c467c3f8d0c2b66d089129fd22704111db68110315b1ad07))))))
(br 177
(br 102
(k 7 12 0x12c47cc20228065645ff5dc0b4e4dc308cc898c780200815dc19028738e62862c4e64a370c6444c0d2926fd99350631a004bcc1325004caa71984e04131880415a5c6a4638096226339122745190ce192c47cca2c47c193139471623e4ac7030078a310507)
(br 112
(k 7 12 0x1fb22c958c4d92d880169a92c4c6071228e58c080891218f24491811f772a4c68103fbfe8fdc84941502d48584a63070194f871982a032226245cd52489230254d3952bee2028541c9bc09080a588aa04fd740371fb7181b90141626f7169372a4571ff3b81010977101b2f734e54af81491811224248a6978c83739c731)
(br 107
(k 7 11 0x42ce016fe22f3210191032431a02db3c3816353c1dc923e61230b6291ff02ab6292110ab6293f5d01c505b5d1906e26190424a10adb3a78ba95206442456d74840acad4837cb77016902543dd6dc634373917c592917d7464912e82309e593491179909b81a5f05f5b4f117c6abea29331026a46244915f514af8374fb10a1e661244ffd6c91291ff5d710131)
(k 8 12 0xc40f928380e07c1f67072540e283f05007faa83c49b86f02266c419e9d36420713064661c69d3cb927a80b092b184a350dc0bc664ec0086a6656a5c418cf8c24a0bd3c1a0982a66a42da412a780a21801237f6108602ee27805230680d4b880a05e9efec217464c438b489f960469ece1c4bccdd6ea42c450ec66095564d629e1d808ba0a0e17c3f4857718849011c53c8b526b1a066c69e04a6e9f620338f2d0280847b393a7b08218cacd7c21a56346e07710dc85dc0c9b88135453105f2f4f4f815591a814b94f8d5d39))))
(br 182
(br 107
(br 82
(k 8 12 0x7f43fb4d11638a4c46440ad8cca607e0ebada1b471af9528ede2a1365d525d11c1f1c17ea5bdde77948c988180c26622b67e01f3492fd2389652622a5a0078f73f030c418ad86531294308e85afd1b4ba0ffca4c595bc65641843ee7e5c9488854a3855a47289bb634caad88c886b16c86a55a0c2e221cb0a90f7215b690be91235b656a3b8ad88c08058fd98ebe3f005e3856a4872d75b4c72148463819522b961b42385b04c326de185bd0a4b2109a0ba91d27ff0b8eb6025b7adb053f4b9611102fb7979d48a83793f56c39236bf525fcca9c1c7293101)
(br 90
(k 6 10 0x620cac8309f898c53c1f8982fadae84c3dc0cad8194fd2931065644418a784b6704cfc0ccc31338fc1f83dd4c378ccfdb462261887cce039fa7865a78981ee22c849b0a29311987)
(br 98
(k 6 12 0x56818314f1f309e7e6613cfccf0e348da0e18eb6293117e049563b69026d5f9b5214152371cc405ad6a4ae63c2b6f680a94989b554110295d113fb2bfac0fed4a385fa9159101)
(k 8 13 0x132fb04c624f4b10c8113550065d2fb0b46c31e14caa61b61445541b0653fb89002064fc7530aa062a808aa5a220b9c7135512e01c71b15575b7b41c0c4b51f308b28afaf3855511c6c218085f113fb11203d60457c4e04202be622a960c60412c04c454198baaa1682a3f10f3c6fec3f0f95f5006875d07fd2c61558f35b002afd952911ed04c7d0fc7f57456826223fa471b062b6186d7ac1080ae802610c898263111c1fe8501ad554f191))))
(br 112
(br 186
(k 8 12 0x3e2d8a8941e8f83d1f0f507ade9e0371c0cdc978b52e2b4278f1a70bc1a328e62722e7a4196b09d1c09a783e638ea62b8644b8c87a3e1ed6a385b1f4592b181fe3d31c2aba588b35f31164b4e1997aa84fc7ed1305c8fe8f52e328e27e3854c5b46d3b9ac45845d985af9364bc41fe9fd0f32c417b3854b47745002138ca7d819278f1484ad38cd898c98320c85387ff4809b207df50e710ffbbb108e67e9027018f150daceafc619c33a39c9b7a471b3ab999e84ba7dcaa2c8b0c65c4a3943fcb53418942e56db17d5b11)
(br 178
(k 7 11 0x19fa4678517cc7d53190b632d60afc35a568799c807dbc331e622fd4801e90460211d78cf88697d1c8dd6a381931018b8cbafd48e21898c33abb482efeb604313589c54139f981f0f3006149f63ea079863e36b02bc64e778f1483e0646d5f54db90643e918047f49ad60e35fdb54d275b11)
(br 194
(k 7 11 0x4e5e0d27e5e262c44f6a5d1037e6136c5734e064197d552f2e40ca6d8f689888b65722c47b3118540434daa2c6dd304fb56908a6acc4ea40a95da403fe044c4e22126ec9e7493c928a0e25bb9db2c43fe058eb40b772de8a148236f474080813f6d884e97474082ddc899624e5e320af962ad38325e0fec64e36f5fb11531)
(br 202
(k 8 13 0x525a9f31031472f5699ff63c0a98810c0afed8b9317d0c65d74154f89721e63d03f478f711e1572035a1ff44702afaffa631e03bb4caedaf863af98beae816c3ff847adf215d3cc191b0f3ad2f12a473117ddc27915dc0fe8011563a5a7db6be0083fc3d09c7bd215194731b50636616cc40a98a5a7c158b0227795db5f5d001152ccf51c00437673e4a31a4cb63d0c49e6238d8798620c6c4660a53e6e47c47cb01dbada7)
(br 210
(k 7 12 0x7e3e2268bec855f3551304abe63f707ebe63e237804133f55ad04776954c69c25a9062aa266da7c412d38556f5f3b31544eb6d417ad9881b13b8472f72f808a698e155f959f72067e4c69c0111fc70c98cbd4815d6d622302066058e15315d04740ad808d2620b15f3db8123b18473d0acf883d31889788d2349883d1115c2ad20215caa2d8103e1e6b94763b3ad0d)
(k 7 11 0x1bcfee4f3b307e570c4551fed263ad0b73169042d34fb5988ca8269714e22aa0892a6808a7a9291c2b160953cc2db48196b63ad17cffa1dda422ad88a7dca85a3104ba60aafe581531c78b053210aa1ea2d11131142a228525a235a2c4642a8ce3819b115314d2f))))))
(k 8 12 0x39111f8f4505ee5ece027ed1110a1a8e0e0b6231ead9101033672f0bb2897b3c39644cc7169226d408080e03a7a86648d6c083fa1f8fa3a2a084e56887220f984e220eaa23868912712a0408a3fe0f3316f1141e71e5eb22b4941f54711c10d7e4a28ee21a08b764a1bec65afcf49469c510d470711f262fad95b0223fa5b247c497fe4e8f22021b41c30e397a836aaa5c1d02254f5097ed0705230c2972615b11911fd1144b8cafa0e6218aa40ec215e1fd279dd8c6d4af91132f8719)))
(br 112
(br 192
(br 176
(k 6 12 0x7de641c02cc8580312fdb5719701e671c0b9983f0c858982a98350c455c402e26b60a2d8a8942da40b0d495290d56dc444254d52e3fa0662e7e058c9781f171591)
(k 8 12 0x2dfc4d8239ba1dbb525002672221d16a125070150b7f06ae53905432290bb500765191b417191124c326d1591310bb11db00557e57cc476c8c0e08a2c13f14fed46d398d242588c593b911a700eda2aa2c5c85f16d444bc2c36884870725196022a0c800afeab8676c36c7ec942c46444c2c4c42304e34adda868a8591ee509c2c3fa04c5c8f670c82e76c640798fdaba7cba514bc310b7c6d609602b63117138ac884597815942d6b02c4bdb4de08c7beaf9833f49782b1e5bca0e3622a0ab1e1feb5110b07ad))
(k 8 14 0x189625893d6827b111162e2490fb83fc155a88f150ff0b0d6da358e6c6fc1cad16a463973096bfa2345822c7833a71f7f569cb94157a44658f6d684cc618b5bc64e162262854da08822231fe53f858c984db6fc1c9406ff77472fecab94e4110728e5fd9518c1711e5070c6b50da9fa459305c446369ad0da19472d45427ad02e33c262173e1a4e60941bd7d6c3419c08c4d45c45c435b68695b18cf8442c99094ff6020507a9))
(k 8 14 0x9102a3e64880832c73f14f11522b961c949880d5529beb2a4a95b2849b7f291fd113f0631b8e493306915310188a8894821cd888d49e7e07e371dc40c3720a02218ac991826029c57d44a07f6ff25a66568439289ab64db4ad388c25b12c9a7b38029980705ad31c0a26da8202d9ad49ff5830ad99802ad2908c35eb07e2665e7f120c5c40e5f51c40eb60e353c2522218813a91f901eb4131906da9136705084221698a7c4cb881fb990700282001a143979a7b8a16db55b0ba9c753))))))
(br 163
(br 117
(br 186
(br 94
(br 182
(k 7 11 0x1fe0fc58620363e5ace61064292d275128206c44feedf412e5fda531107e0f96f68a858898b3b01f03c50a2de9e22e14b41fe5bcdf40fa7dc58792815dfe415ed111315c1674e065e62a26ce8fa9511316d)
(br 174
(k 7 13 0x9a26ee8e25e226d3c8c4c8781bd44271e30a9d054261fba18b874e618fe4e2be2618027f22b70dc774bc430d395b0a6d278493fce1916dfa0ee64be6c303f33169f6184ed5a1f6ff0f23bf05ee369d1e4bc6f3090a0be1cb21e67ba0f82a923087dc40f96a09e44cc29321e66be2049bf0fc323e509a35afee280fbf819366c1e9ff89bda1e2680197f28add353b89fb89a21b52f10b)
(k 7 11 0x1864e9c30c99082a08b94030b12e3713261b4c43eb6f20fc2c77062253402a7786bc0bc4142a1e893b0fe0f1443f5fd4d050821e0fc82bfa9a2a178608c0c231b7941430cbccec516d9d1b4210b110fb8a991044d3f2f10f98c626b4151852b3a0e2af314cbc47f4310f91df82a16fe3087f943c9e83d0b4d118d)))
(br 81
(br 169
(k 7 10 0x843ee2c9444d5704c0c0496a08411078ca35acf2603ee13ca950a5473116c267c9902f4d6b09250ffcb60c91c84414fd1078c5b0928d6bc81a11cc45709003090d9f14fb13a627fe18282570907aa22d31ed37)
(br 174
(k 7 12 0x10f7628a78b40db88225e628a7841931253fce25a0e4437e89c518424cb96867514f1847f264737e93775f34e0086e10cb85e5e21f806be4b423cb87e5e9f0a0048d764f9d05b6f55fd0fcffc9747e8235fd519304605b7aafe862a7a8246c467fee2019a7a51b178856f123499b04ff2fd2b89fe92a207e4c2495b02f7d374ff3f0934f52d410f)
(k 8 12 0x11b19fa5c1063ec2896904bede4bb0042219d240579e52d046922f3f20d680361a2f8f7bb3f04739bb970671fb97f6834b4ddf4093143f5b1064de441035c4e5490032d1f97835e6b4004242a460fc80c170c0d0a82d0a91c34bcc0a88f9419d44b4bb169f97f69b85821954b87e1798448427f87a4292798f94fbbe871c15f8834a1103e464108212f3cac602d97493ff04692a5ed772544f1f678d)))
(br 185
(k 7 12 0x61a646c909df16ec0fbe8ecb4da2d6b5065a8af23c34d25ce436b0d349739ff19b03f2605dcd8cdf43d446b50600267050b02d117d05d6a698a12e1eafa220543471f694cbcb4da6e3ee15a77366d9d)
(br 68
(k 7 12 0x2669d649b144a5997699859251fd03fbb2d097b52ff296669c5d9693607da12471b08e1f226d1d3c12a8c38c10b267944d395bde7dcde60dafd3c407c7cdd7da6e5a5e0551c02b3e3e8e0607e223e11a3fb4a3d098706c09470442a3e5a1a026346125079958d1e4953f41fc1812618d0fc516dad0f920c3b14a13ca118d0dbcb5a1351a99a5258fb05)
(br 55
(br 263
(br 78
(k 5 7 0x28a18a2665fa144251c08898da661b704261420837393f8761)
(br 243
(k 6 10 0x538d0cc94628c95e97630067fa6700c66bdeec019fe99c0319e110b820c833c13ce7c9ff846798fd07cbf5442d410258528904cf2604845e417c38851b2d376d)
(k 8 12 0x499d942d602d353e384f4099c9dd687f8da2f30c64c115b064f41bb697e4a24f842f14bc430ee80b5e11c8cc6743f3052e156f919c3dc9324dbe4670f7cfb1e9b43c4323b7403438680644bfe806720cbc90eda592f0b447310eebc30c391f74146d2780c118f51351eb322bc4435861f8628eaf052310dba5282c43ed6e82803d33b8dc34034688e59372f19c27a8c18fc996d23bfbcf110d362c89b7442a9c2d5f109239ba1459c063099d3928d8da1851c9e60da7a1236fa1a339bcc7f2031243d3ff2992e2ded372fb3)))
(k 8 15 0x7085123012a21f6f55fd03f8a3b3ff2084643a89040d1f2f11043c11a1ccc3e144cc06d3ec1edf23e925fa03ff145b1f9314ffc5b9306d3d1b64ccc1b8eedeabfa1f9ff904245b1fe5013063fa107706930a0354e621cabf36a0dcc8821a12164bc590d1f47059111321c2412819647c6452b041b91cfc38158411de44723510320cafe924444c3f19d448221c36a25fa06d447e0453cc262d98b6c2998a20da7f0e1f84f32d9f51b1b47e470a438c8429788e3f4514903dd051c24429187e0c848541bcf894d1c34511f978f80bcdcfc830e05613f7))
(br 42
(br 263
(k 8 14 0x11f74140597f90f4a1a22c949e622c974d3a13d1c0959ad2f15eb28f5618343f2383385af05230664a1841f3fd63338063201fee2c6bfb760bf6bdc17eb184b8abfaa227f86719e08bf497156302fd512333c985a6e169768ef3c20090dbb8706cb5041310f0a662084b6a7e9760511cb41fe12833288725e24afeaf09e3e57b0cfd383e0f83e5fa920b2384f230fce47fc1610f04f1f4730cd88e198283f9b18812db0e36867ba9b4f852fb)
(k 7 11 0xddb51a2388e461617898a21369ea28e2c8c88206dd8475a60cb87e6d2f850901e2a4100aa2118a97e81b8fb10efa5f60ddd81b0902d6823099721cbe14cc3106cbf416c19047f0a2c8c89b2f10f76590d471f0cc3e2f106ec0a1fa7825ad0161))
(k 7 11 0x46035a119fc82a16978983747f8d82b80e58576d133826d01852304f6d85214c2578f31b47e225e1200d2e5f60da4b0a6095c240a360dee80a0a95e0ba60197d918852d214fcbccc01928061201a395a03230cd760c42c0c23ad050b4129b84984429f99978490997a7)))))))
(br 194
(br 156
(k 7 11 0x716301e466325c46b7363102a1b91a38fc2256e6c272eb212c575f53d0a8de212308c2363099f9020a8fda0808b19285e9f2189025e20fcd91807f9bc089aa8180f69e048eaa0623e570306e6221470d00f03250f419df43ffb4dcbcb40ecbc46eaa018683b1baa83446bf612c94222d85277127f6448e4a7259ba3837230901)
(br 166
(k 7 11 0x4a13c620a253b011f6bf8317f153b0c6fe4a1e258af234f5066a20fe548c1423098487f630b47f2a2b06154ce0a018121882b7c80abfb3788ff918995533c48622a08c544c0040c343382404030f7012de23fe460ec01a7c88d7c6d44311e9886ce0a1ea57831893fb0932313090afbb168c53e46718a5544312305046264da64972a31155fd4d)
(br 151
(k 7 10 0x3caa98c38984f423d39c4c6213b8113408a6a18027b4bcb402266e00c5423a8902463ca244d237f3f90ec9a08f4de694794485426aa9180a02ed8f2a21364c8c0d64c8c56d436e9a06969c0474e0ff0508c553412cbccdc242379439f)
(k 7 13 0x19e4624978ff02004f4579e82523234f6d69c18e26350c8113204253f90057d40ce9c145f1227a89b3607c878c69f430ab064d4f81e4a81a72309bf82084a042347870764d230107133118082d2b0819a710b4f1fa0ca48da01570799f10d387ac609536bc7c52d78145df087a4202c2319346e1ccfa183f9505a5e9a1b8860426cd9c25e22490861c54b251311))))
(br 202
(br 114
(k 6 9 0x10b2e09c48d33e0046d2b1a027b6c64aee0ee7c798d31051050ab4894290620a15db3bc3)
(k 8 14 0x46961c0de142406341d97895a6e085334128c38c2034a4a0dc051c8d0ee1fd8d1297880243928251b8f70951a8f4a0a0378613250c49e0343a38060de344adea0ee14070e0631a0992c295c3cc052c0616ff33618660ce1c7c694947f48e00992ddb38662f530f6cc3293b014b0264a50e14043ba184d665c23bacc30a793381b3f0c385c125809982ee80a0c67f74c30313bc3dddb0dd1c9f1bbe8061bc067c56809bcb81b8bcd3681016105202ee0966602631a1a1895a4a0629e03b53f83725ad47013251b88912099bd69f81b59972f))
(br 210
(br 74
(k 7 11 0x8957637f0450ddc89113d644d3bf84215ced8e942776d127686626d811b199e76958403d5d4ac63f807b182d2b09292e4c9d8276258c144d9e8092d681dd7c83d57e1e8b6787605e2760a1d8a87ca8046ecccc20cc1423b75e015442aad691853a153b4dc3)
(br 98
(k 7 13 0x274bfeb1f62477189b826e7484338af556f13b7f0041f4d224ee9584439d98c006fe74847f8331007bfbd2be8c65fd005be50dde340ae7a0f63772944083e1c7fc0f3b0fb09284a9bc5f46f13b891f47dcf117884fb595371261fa7ead8614fd6325ad0772a25126637f678153557ca8785236c0d2ad23b0c61205af4dc3)
(k 7 12 0x18c621df5e784e9ded80176d3546bf0c025dc1fc0d6b486218f580111ad7d0035a2b604c4ecdc471681425f945e25ea1dd1cbedfc2398d281b98eca5c25e6f6dfc9d0c536969c15406045a11e94c7ac07f6c7f41137044ef4a08cba1c681b25218432543cf31a07aae1f63257700aab9982af31a6214a0aa20672b06255a4313b4d15c335)))
(br 114
(k 7 11 0x83492504d8dcf142264a2201f028dcf18c09ad4892f1633d18c3c95dc0d22a9b3e1348c153b3cc698912056560c124de2923950142bb60ec3ee4b4ff182af5db37d7cd280ced94a924a7ee2085bdb570c84125492f14dc3)
(k 8 12 0x1caf2631a1b63fa978dcf0777e01ed8229a04c4de511792502d4d250ec0cda4ee549b5a77085ed2d0329ada626e129ff4860033b9e7592bf8760ec97ae94096958c274958c3795eb21bb8af0ed5c8f4a276346fd61ba19881b4fcabda64a095dcdc4c0f8816240f4f89e2fde714106864c3e2494971f8636f51880885014f37ad0631acf12622ad309283f36cf8631a3689b63775692bc88b0034a22cf250dec31a7a04401318d2644db4cfd555f86093378661254d069a54ad69b413405b4c4770fd846d314f37b523))))))
(br 132
(br 186
(br 109
(k 8 11 0xdf046c25c0c36929b8dd38bbba085b49b2fc8c3dab63691a1f27a234c60c8c095c84709510efbb33b0976470951b0a1382097944686d2cda7883b313685720cfe87987618b69ffa0ca43d2357412819962361425747dc1846c612325095675b8d7109c9525d3c6201f27a47771a1180c7d972549043ed5d0e54e60f68d87d12f6919bb788213ae8612712b7d8235d9b0835a1361575b4471826f3d610e95f1ad30976153c2325d7411033155)
(br 113
(k 7 13 0x8493262e87aace6c29de4bb2eafc519c9704bc975b4af17a5c852156c6f3dbb25caf0898f258fb0953f53c417a3a5cfe66cdb0e056dfeea94955fde0259c569ea0dd86ed6df8bbcada0a25d871e01ade8f5a5d031745cc79745d979b184b95ddd0bb1a00e3c94108798cf064e976f4f)
(k 7 12 0xaf5d9b5640612ede595cc28f2a29e11c8c095bd5c06f274e8e12062a11abd0e24c7fc15f83de3fe1e13d43cec6ebb90c1376821b5548e062b90a570f5025512097b84b0b8a6e8bf45d87c8bf41ee9204ab87804c2f2afdb4145114b1a11e3c5397c62554941087993b78252e908278c792bb8552761dd4f67)))
(br 202
(br 74
(k 6 10 0x30c0da0b08c82b49714da3213ab4bace0a3b8237a51d8412b1bb84f86320ef41637730b3a78a58d056e7fafed8a4ec05671861e6569ea0846b78318d29435d01)
(k 8 13 0x6e0cf86ad25510ae1b190159d04077166e4a92b1e33e4d86c963c8701a5a384a5f111abe0ee344a36085814dc3c6aed28da18c7894b1a186955a4a2361d74dc5d27891a527186f0a51079b78ba46d9a576d2c04770a84f472b5b59c12e4ebb1a44d68c97803590ae062a2f8db1a4b91ab62fca8975d2759061a58d61c395ac3031930ca52184b4f35d8d05d97cf61a7c412ec693e2ec69fb98604a9cbb1bb69e21767c5d368c634a43bc692e062e52d743d416f010d))
(br 210
(k 7 12 0x195d97cf2bc9b861746417484313b5b1760c063461012a384818a8125682b38621284b027a0555d8d31830c48d8115bca870619b8d5d2046f31bfbcf10945d8d2fb19c309290a10b0c6b7a7ead809180cd7a6a2415e028fe8c8069584622ad3c1dad84baa98c180aec6802d2b085b01ad25dd)
(k 7 12 0x57b08245784ac95a0a0c424545698416ac0627fe3d2d86c685d83cf0c589ad251745d77528ab5a6e020ba331a065640618a79b8369884862062bc248d67894159c3b984140756678629a07662ba6e204859e250c53431373ff0231a136373c4a18b5b2a1d989b9e82ec2584624daec695a4a308c28f54fd7295a4d5d375b0123b5))))
(br 147
(br 156
(br 186
(br 129
(k 7 11 0x67067a447330501e6211982371e94f1f4150b039b08567238280a3219fa40f8c77a098c0f912fe244a0979e284f5100c5571015f4bed2401464bcc84198c117997a9d3d1cb2d64488b25a113c62d08c97a89e5f6b6de0469ea4a1501e6510c9570a9e0dd9cb4252842c0cbc256851f66e97ddc88985230513)
(k 8 16 0x90a48e0a031504cee8282a5e60d8896800393152f30897968581f0f18bc61fb930258cc500075f773d241e3c5930b405f0f49458c7dc3d10714895fc9912c75ee4a17d8410f091798fa4739025c2318fb928573d116d670943a78d1db453cb8aa5ce2a6c9404b594e4adab211e3c17f134e8e14f12de4aaa0df124a0279e63f61bd3cb97a781737fbaa5c52792813bf01b4a7f90f504e8412da0a32036dd11be828b4064bdac1bf94bec39a1056d0647f61b16dbc318fbb3a2c0f27a8bdc99550d6fea2d9ae85befc142deaa9e058925ab))
(k 8 12 0x55f23da8970d1420bba72046064b9ca3818a7e8625f6062a168346723090b014971f88259019633f05dd710fc4b97a7815dd2adba82239bc267e0a722386218afe9bc43f2f55907e2ae858e6c304fcbc4c629e17122087eb20bcc405a5cbc4d3c329782a0d0122a672f0b2d3703b44a844c0527ead80a4fd63022d63b1258ed48c02eeb8859130d8a1a50500cd28d82ee8133b5f8dcbce401d7881efe558655c2ae840f36f4f0239fe90466d9f6f27d5c0d8c3f1b66e1144e2874afab383e5e151fb130b25))
(br 174
(br 171
(k 7 15 0x1f2fd66248b5092d63f958c04efd3c462dfd3acc558fb10a032fb05fe28aa3e1e9b00a02efd8d80c7dcbee7e5f41edfa2462dfa240b5c6517f0f544dfce7884f55502c7d8018fbc581f0f4d806051f77d2fbd30139fd0f0fa1e3ee2084f1403278f97a83b3876130874fd9b27b182f1fd555f2854f0fbca899b0719)
(k 8 13 0x5e38e0c16e43bcbd542f510ec3ee53f49bee46419a788229dbc661c3605f8fb97d9bfb8051f71998a5b6f16c031f7e94f30e91f72f4db93f16a1fb27a80b2f3f70cc5f97abffbcbdc491120b8acf6f1f7670bc4dc108ec6064da1c0a3205e7ee2f7c5006107167e4bedf42f4d67090474fd1f4bee6c130d9fb8132f0d97b83f0300eec039b0071e2897a7b789b19099360619e6c28979b7a7aa8f81a8d85a3e7d236ab837b181cb4544902d490b42fa40957670165a2a2600e4b03670b206133f1f11))
(br 184
(k 7 10 0x6a0fcc9563b63064c6420286d06cb59c24441ab386a19090f81ab8b389e32c6ee064228606fb905195d13c7c4ba1c0a325288e46ce068a848382a01fdb9432f1825e8e224bc430ff9e207c5fcbd69d1c5b06aa29212b2871931)
(k 7 12 0x130269a2209bb81cbb9b464c4279f94e3219cb4ab15455ed11b3a08267efa1ad3c1304968581c9f8544c32760f59c5e6239c845b41c368fed40badbcafa0d815033197031a56d4c8768f4e0157463ba7208804f288f2e320265c092d15310b0398f05a7897872a8c83e2200d9c3119470ba062a1882da3eee4fd74143e834ce5a9725ca5676d09079f))))
(br 112
(br 182
(br 186
(br 174
(k 7 11 0xada89af9aa80f6f0253ec390e52d671fa7a872de09aaf497804e2da82df48bb1f73ffb51cdf86d1f70ab661e5a813c538e9804e28fba680f878fd84d55d9b3e902439055563dc3b1b47dc39055543e7e53ee2e9cb507e6fb50904787a87bcb8a0a879fb87ee72fa0547c1527a8bdcb319e4c677d6f098bed)
(br 181
(k 6 8 0x33a6126132a4e026542d4d6d0b5b3950551f7b38b0e21a03e4be2c178aa87f9161ee2daa6858096d0046d7f3afd01e7ebea2a8fc2f76d16b381b7843fcf4124bccfce56d5b0dace3f0fbb7d)
(k 7 12 0x4c2cfc509f9c80647fd35a310aa2f7a70fc163b0d1f2f30bc2fcb0defa1a728e01f3da83085ed6d5d8174ede021d38a1607be9b46285b581602eec8f945dbe9c9f8162f7168010b0b4f79472ce121f715161784ede550092f4705eaa171ee1fe01ff8a160321f77d1061fe20907d23ee178a5e6394f502c02cbcd6c633dbb18812396da70fa720ccfd3d4276f0fc5d71550f15)))
(br 194
(br 156
(k 8 12 0xb31cc7836e0407a55409aaa58323fd03137c8cf1f0874aac080afe82040432aafea11d54976a7a0fdd24b8f50267e3e21f9025e21355230fc15cf701fe5febe11c5b6a0caaa585513032aa39110fc1fa7ef18ce18ffe97d87e136a09c64133fa1e92f0c44fc09382db7e284732b7968526203fdbdb702021a04e09ebc56ed41fab39f04e9ee9a1344c4e26812fea113d0ff0b97f55f3012b6023d0e6cc13846038a0254372318fbada7983d0f907dd6c4f6c12b971413e2a7b9420f0c44e221fe397ded)
(k 6 8 0x10602192043e408c8e37fd098aaba2a3ee1262dbfe8acf829154db507d1f8f1f44c2ccfc4dac3104e1231b50c57455118018fed0fc962d2f134d11))
(k 7 10 0x9a7711c4712df936b462129dc6302a965369063692d4dad0ec32625e0c69c31a503f55cf1094bc6b42ccc694310c6969c8110a190acb98ae8378a404b47f5a1ae22eab44b12f6d7c3b93f5b1e0774a62968e005dcb31fba7ca14fafc6eb4947704a96225e2fa7d5a0ee5ff4a2ce7d765c004c5755afa0b301315d081013faddb0d39)))
(br 192
(br 174
(k 7 12 0x118325e18a1fb130b02e4c09e3cae12097765e3907ec2c4f6c4408c7df3d6aa50057a6ccfe5e7eeb50b1cb262aa9c5923330aa2ae285a962c7c1ca4893b5bf058ceb50d88c3f2fe5090700449a505849dac782c1c63054b6160fc2c3fbf072305400f488d6c4dc7a943f7e56335c3)
(k 7 11 0x2af289cb402d28460481282be61557c51e5bcafa1c4541f97834242c02694d4529a9c862052b4622a0ba7e5f1b50226ace12173e26dc446254a4d4358a9684639454d5a40f1889535153b01c11846be2133f0d59c24130fd8a08cfc5b010f5bb0783901310510423189a92c00d387e1a126ab2a6bd218a0e7e353ff150bc3))
(br 177
(k 7 11 0x1886a55ca720b9f12846012d23b95711ca6a7236c3515b3054464f30237fd4f36f70022a0db3bf019fa76d7c242b160489c631510809cb3f88010926c976c092700457a5fc2f0c3f8fe0a168fe7e2a1605cf8c3d3156ccc30927eee530dc42dfc16898550b0e63e9c1fe193c550f23bf2507)
(br 187
(k 7 13 0x5ace0097de5850247cfc770ce0989cfeb42e0400b416b03849f8195bdc6547605838ae18067851ff69fbbf892398b07186fe8b3530c6a618de6fa0fca0275a078b04e2307dcbeb471077d03ec31c41cffc178a82f2d670e35b57d208871abaded7f0b04d8650942de720fc5e31e39029541c0eecfd20e5e30c2c3f30dbc2f1550723bf25)
(k 7 12 0xb6be69c39850b439853966df42707a8247605b887f80487f908627609c84444a90819691dbbe7c084e04d7f9eee09ceeb4190b47c09092dee2db01009f085b3864e204d9c322b52c076f8c016e26a5a0bdf5169666221b614719b0fdc17b84f282dfc15f36b8a39a7bf0725)))))
(br 102
(br 182
(k 8 11 0x120bd51e9486065640bdd9eb426d6848338488ab44cb4bc1f84847f68da479fba7881ade1202460be1212d395a5e320338fd84969e961c20a395a3f711d1ead6f0902407ad281213ee94fdd3c4de4a1febbc82044630a328f4e02720ed2a96978980230a1c0ff696a7a91d0421d3d59c08be89411117764b8a31045b614646292864193f104ce30864392edf4db0a7f0e03c661138bc70a7e0bdc5eb52ff76b39685cc78677d36c2f68b98f08fed2ed5a1afb0a9e220ce44d2519df45b6d6f010907)
(k 8 12 0x42d292ab42895ade0a0e8356024cc10a12660e92099d80cd3d44b9fb8da5ee120f0e0e34a4a08c558fb8ee94941c62c2976de1c8d7bf0c1504fc050c28205025c30523710094187049a5a72b587ba0a72009a58d12bbb0cd416df8bc30c391d0429499e52f738dbcb424490722f507ca4d2824f4904bcc6192bb846137ee50507670c3350d4e40b4249c1d9c619a83fc6bbb0ce42509ce56f302f5bf254f1670148c1d246180a5e26a0ff1aeec339254892f30ce23054f5073b04afe0326312860292e12049283811839282d0995c37183))
(br 186
(k 7 11 0xc8f84c94154047d5604cfcec04a029eaa0ec0415c4cc07d3c94091553cfc2a0266c7627b88091807d3d4948e9e04b0c1dbf8737e4b1e27809f7c38b427889a792978010909a4a9e46ce00b8d4db94b9321fb95634fd742500487f9798589714253937)
(k 8 11 0x940076c924bca9b861773c4a157b69a08c26570cbc46704ace020976cfc6207f1aba421d86d8480c6bb81dca9a8354d5f92e19c80a08f8c240259e9cbb1a0e413cf3b2523d261fe3524671300b1aba42468dc16c511f7093701310d413b38653d442a78ba324a8ec0414008026ace120042431bf9282313265c6029a2b86160fc4301046898d0474e4afec2035670cb181a05a5eaffd643018d7709f2a3b02a0a162d017885b1bf9280a9acc80b02c95fc0b4d9b009855101412469e2d01c371)))))))
(br 156
(br 147
(br 178
(br 145
(k 7 12 0x9b11d5d543604a2e12b396a588e0d2e48eb24796c16e249cbc1b3689b89274707f43fc487d890f513d5c63178c9caf7fa60fe8d92aa8c80bfd3270da7a83ea88d8fe9283587aa249d1d55044d0583f7389016e61cd45bd8c04b12deaa23074f)
(br 181
(k 6 9 0xfdec2398c0e7e094502bb1ed92809aae8bb6b6da0afc67a6b2687e03fdf4154fde319c242c9c0c258a99ce22d8125beed8c5401c0cbc271b670901fbdb6d0d816c607452d)
(br 91
(k 7 11 0x1b46d9b5b0068aa581a125a4f631886b1b0172ba2b6ad8d65307a13515af95b41c27bf824d600c5e4b2d1506c4ff0b256318da83751c16ce02d8c54b4070e616c64a28914cedb2600aadb185968db630615b630b08ab7327e02dfc0b9fb5b6825abb581c0b9ec17456d5b0615b0b63251fb)
(k 8 15 0x4e1fe13be8620193bf84e2a97b8451b2d08425073085927047a61297838b2451b670252759c2bc69fa2753d442545a78f1007b38493bfdf81b0a7e319552508f47195900ccd92aa80e1da7d862fe8e9f12112b24e2a89e606620240c89591bdb09e27af987e06018da63092d2f0d61272928d805cd8c53c3f03230074525550462786d44035525114f6058a44a13944aade20487c8cb689e8228836120d9141b67250a96c98f98da270b24e369885804b681c620b632d64eb20f862f6191f8095b6d45004ddb181d14b6d401a38b4da2714431450b1fb0d))))
(br 186
(br 181
(k 8 13 0x2e7e02efaaa6d1362e7e09450ce263865c253e9f85b570bb6bdac80f6aabe6fada2503f0d03f1eaa1fe094f49b6a160602f991f2b688e152b9fbe8941424b38554f112bd823df43d45e2508ceca72b54f138ca92a16c9c5b650ff037da0b86be9b8f6027a407ff4b742adaaf88ce09ed573d065857b970bb477b0480c54136d5543f70b6fa73ba2fca0b8340563c3fd1606370090ff8f4d0b2d)
(br 169
(br 145
(k 7 10 0x250aa326b4e86b19c3c0c940f505e917b266b05c9f628f680b93e902e65fc5bc05cbdac2fcbc0c94cc2df482c72297bcde257a59416d29c83eadf487d5b6fe50505cde04f6f8fb5be928817030b7d29eab3a22d6c390f25a1)
(br 118
(k 7 14 0x2f7e1195dd2239fc87a8ae1205e9e3ba2302a8bec213f9af30f550ee84a477e04d3f917dd1f48f941f711cfe4852fb0821ef4209a5671bb7e608359e6238bec473f9dd394376fc945e6e57f9230f5509f8ddbf01b4a278ee8aae503694fe43d41387bd081a410919)
(k 8 12 0x302e7ed64cafc947b02c8a321a08c3d4a20917e12827948d3c0256dec5fecb3968e904ec85c090254c8d144f13c12ce08c251412f29f5eccc2d849ec05a28c86da85165128248e07f84b5e213fa43951bf0e65421104247cc391299b3847b93d88e9e08c1a8e123653d44295e852475b17450b2178184aab7e1cca93a090242aa897e7cb747cc05d1cbcc7216ab68aca1a332601726228c897196b25ce4bc6b0bd3419c5091547b5f91816a7ad28d816a5032500c031908caa51459d8b)))
(br 175
(k 7 11 0x225ec320ab172f37d05ca2672282f56ca5a2fca5996b17e5e602be831bfde580ab7331217e5e0db50be2c03ab17ee28905653f112f62762c6409195ecb423d9c3326119562d3e5ca52aca53b2d4859416d5b5899058927)
(br 187
(k 8 12 0xf60959c573f330a5254504af6c6208468fd3847e4ca4ace11bac992f3f8b1942513b386fb91be1477b0ac8230f511cc211abb8999f82825fa53d9400e66fc942e7a40dbda892a28ca328faa3c37a7a081605c58a599bf2567930672d019325ca883289f4944b53cbd3a03ee9ea1b5508d3c047d213b7a3caeab7e118fc8352064a06ef488efc96e4673095cfc4cd28a1a51f797b42788dee8ae61234105ab)
(k 7 13 0x29024239087d4655b7b136fa2385d9454b52e0c83233064676a18c9a28238a818186e4144c07560ca2889b901464471ce24ca6be94f3f11cf66711cf6675111c665c090155c05998a8b962df9c89b3b6b024f6339453c047156f090d45186ad94b44cd48e20f54cc480611a7437120b09fb26ba58b2563)))))
(br 194
(br 181
(k 6 8 0x2242a260480c319f3f10b445090092f2d1301c78739f1acdca4232586b6d16f4872168570345496316adbc52725)
(k 8 11 0xf69702b6a5a9b968b6118066611d5803d304e7aaa1a023455bb5099f0098b1ec4c08e4ed47336b64ada04c5b56a10679d8b11eaea422c993b162093eae2411a7ba4c4fab006094f708d13162940ead5c1fad8392f1fb0fde4c25a7a8065f162607ee07564e4a1e16bb6b604f7470f3b08a9ee0c93c47451fb5ba9032c2a12293e2427114544f00ccc1181d583209c9fb3d7f6d8186a38230b63cb726133e0b903451cd3c3e7260240e2c04ab984279f8c2f6155b0c22a91a7bb9998672b8188a324fab2563))
(br 202
(k 8 12 0xa5aa15280eee4c69425d7d1e54340cb2a5a8e2968417744f2d80a624108e0a1648e0bba27a64765e7e098325e0644d3e5e240656c16c445be52d6502666ab3b2f0632e450ca125a1a6e09847a505005a10f0231fb63728400eadfd161e0281fd2d7f45b1d28d82889ac8c64700cd2b1b8c5f79603d694614788275fbb78a360bba08a2c6e01ea14cb689df88a2846c26da00c6c1b06cbc69c0fe81b280a03b963db2f25)
(br 210
(k 7 12 0x97026c6761542e898288b637d3f1da5e2497a918a26029cd360fc7c4aa224fc144c3c095386630d5a5813db5f304d1316c64a18c176b6ca3f110095b2d11ced8d5c0ca222a5a626e1a1d914016fd32c6410c613550c78a0893dcfa23cc87829fa5e240117b575b09878304fdc07dc91c3d6949d89056325dd)
(k 7 11 0xdb969f12e3e203cfc2d879382c486333013552787876c7566e0379d09ff16240ce4e0a1eb4a0147ecb7161e096ff1205f3890f505a50141bcb187162d8c944711db4973188edb521389ec611370ec6dbe8e57d3d1100d879edc580313fb40a1e693a506d2294edbeb1928c60ec6c2263250d61ddf84e9ac611372fb5))))))
(br 145
(br 132
(br 109
(k 7 12 0x3a4e9b9279220a43cd0a72ee1227e2c68509e1f585931e89e44c8adb09222983b68053900ad60e12d3e4434da83b8136829192853070defa2d8aafe37bec4806a98c82ff555dbf91270e90bf22be208ab7123393f690a2f11c6243727a7554f1b44e3149e846b6f18a4e3e06187d2aa186f72c0f585ac5fc8939f88d6523a434b92ba589f227caf8c32fbe9246255491235b5d0b)
(k 8 12 0x6d14064f0160f97a78140683e6fcb1bd6c2c0c914701730c7c2c0c7487c2c67e305be36107981e722076f4f55270339384f2233a6c2dc4b783aaa780e03b3857671dcb2a203fa40b7ba1ee207c9b7dc918281f0b39437aa85dc8ab4e07cdf7246064a1c817278642c488c8dada541540d86161fd757f224e19c7d23051bc0c055110ace3a5153c38efce30be90355076d))
(br 137
(k 0 0 0x0)
(br 112
(br 182
(k 8 11 0x73f1380d2d3fb09c5093a7a81c1384e9ea1639a70c76a5c9a4c60f4f51c445b5039fd919283f7b31a49c128d9c83fb30044e160d804e43403fa42c0b3f7234704ad2bf04abe60ed6c35c459972471b250b434e40ff04fb40ff03fdb7db1e17e4f1e1729e7b6b61a008b6e507de4ee41e64617020b566b6252685b631d27e260fdd6a4a8108938581b0f31e9c830473d24b7207f94c2e27f49f87d07a8b95b4de92d072f)
(k 8 14 0x27db458e4bc0456cc627b523250c68e031bff4aa8be1a23479f0d2b63493928021fe585c014fd9c4cc063e91f7e39fb1bda49e042c07ddadb43f1682c441c410ae1f1c7a5fd6c3907eefe17ab83f737f485e1f5cabb187f551fc69554f71fb9385928130ba911e1063e9c46154477ea91fd2502ebf96d02c9412b39685b394164bd3725c86f99298b9f9784a3f15d4e253ea086f2372aa82838780e2e5ac4e7f61541c140b08a16271ca2285b6aa9ca7d3955474926848a167e23f94450b2d072f4d))
(br 107
(k 8 13 0x14c06c5f8daf8c888c6702c0f83baaa8217e74a78aac88417193825550c3d67e479b23124bd3c13c48464a128a9c13a5543797e91a08382806828380d0b06c39ada38364b7f225a228896e83913224b06f581b410b5c41a0aa83ba0e0a122a6aa22b681223faa6aa267e5e9a045540fa8e36b630804261a56c47271b4f1910862488837020047dc3fa27470445347292d0d00405c08025fa199bd1d048c272141f171b289c4c155844c0f274f2f37)
(k 6 10 0x720e40c8968984612b38283e1fd2451c698389a16e048f7f225a03e23fa8123df81d5415dbcce3bf8d441c15042449c229dce4946407cbc4c47012d0390f4f52460491474137)))))
(br 169
(br 137
(k 6 10 0x2f45383f0809070f172267b3b023337b07fa0ccffc8c2c2943e4c1d1cdb04cb4a68e79644138a80f93170b5f01a231fd08d1ca72f0de1a07bc98b823db09b903)
(br 132
(br 186
(k 8 13 0x525500f6b08c23e55be916c84011f74100b32938083a6f45c0b2701230236c9297afa04fd202ab7e30e2cfa09c05542c0c028b9ca1edf92e161e0fb8441871e21fe1647cabf893b3c98d61d342ce1e760aab60211c580083e5e2ea40087f805177de50551f31541421011713dfa980a8fdad8327fe036037a00a98b8472f2aa797e9fb0451cbf2502e3d550b6b03dbf0fb7e0b1f3024364c08ecc7e5b316110f45)
(k 7 10 0x6b01bd7d25b513402ee929c80f03e2c3435869fb83b5bb50552db58092801453d813f480a086345034048c034649c09d6c34040e042772827933fd4584f1745ef4d6082432649ad9380e185817450237f0b9b07dbf4d0de2ed207dc2dac042d93efd8c14c5c04c416c047dc7f1f43fe4c082169b2607dc320b4d01bf2791))
(br 117
(k 8 12 0xa4d25b152044a72ab84b520b6aed2167a1142b809db4806e67202ab72224c152f373298382fe45a55cf4251155ce7842d9cdbdc9f07f6476c739329845730821610794b6228fdc8b494d3402d6c5e0a4cc1236038bc03998db9a29c8b805cb0156c08e0ee6312f394f05bcb529284a72102b60612a28e9234a85b2513931026676164984a04c590a0b7e1785aa40504ae60d84df823e90b54afc95202e588a972fcb56c829e62564c6524c764b7e08e4ce92f24c242d523e6047b28a5508f26de015555c05978360d088151fa4094103070f)
(br 112
(br 187
(k 6 10 0x22c253d2f0b005ef550451c0597968380cc4e1476161be2c2e02a0839f80d3186909570b01edf8351c3e8fa834264c230584613161bcdf48b0b110745)
(k 8 12 0x9c13868134f3230909c270d118a9325e160fda405cfcced210b7613b2ad808482e02c9e4c6d938683117330cfc6930256c2e022a05cc48f0593819afe8abcbb6b623220055f3e57d0008fcaf9f2aa82f47f2a94b46b37b88b2f1f73964c2c1c0fb86f911fb0145803858fb8b7b6220227f3570ca6afc0e1a6040097d902d2df21a43fc9603fda47dc10c0c9f185938348af18429357ec040b017b7c62a7fe38c5417d85be3914b016b61a02d66613ed26db589c2c13c9838625b24c5bdbbff0c4db5b0d24c7e67330540d470191173d))
(k 8 13 0xece405ef26125a2dc825fa330507007334f523820918384a280b02202a08fa4b260ece15c2c01b368e5a06ccd046745844241d1400bb6be02aae18bc0ce0bb7ba9f3901a0bb6a02452315178584600a02460a6f59e4c528fe49e21a2a9780d7d2a91a28026e41f7ea919f9414156fd04b6d6a60e14c1c625f938691514c8a7e2bea114572c01fb2f10bdb5d298465523ed5c23010246d156c1541914d17)))))
(br 151
(br 124
(k 7 10 0x4723c8e0e020db741141d34055947cc3480b78691529370d17017110ff94817293fd1dc0db96f03326d3812038966e8e1ade29010671e18c2e7c19c78380e02c1c345e9a0cade0b9486829332f371503047070d1780ddf8397de5070d21bb2b786605878e42f37517f11f502e27b19fe89e1702f1f3363055179bc282e8aca3e62ec2c176903c8a05c344f2f37656f5b7b)
(br 134
(k 6 9 0x291645c642e888462a14424391548c348a868b9b8390729f0a6e53006e5c98491802f6a6e520b235d9d01)
(br 179
(k 7 11 0x7ea028089ba042c2101a7a216f0cc88220e068e0222e8f4d0231e6e3f555048c9a3809930b6f0c808c7b7864230a2298ca789f88118ac894f2c5d340f5442465891938f6f0c8184721244ff7962e6e0fc41c185f4dc0464715214fb0baa27e37f2232cdf26210b9d01)
(k 8 13 0x6193014d29f65b00c05658721864cdc7d53ec0f75b637b3fd09e126fe29e3ea08c172ded447ea3d8770c27277db0f6c2aa7fa4215dec155fc5ed3c114e5ec1c8facebba881b9cbb94814aac485f23151a45202aded211c34e56cdc297080937b905f0d15064f4348e56c378a8ffca4dc5c0ccb0ca8e205947cc02ed26eca11d864dbd6dec6117a422f595fc72c7e232e4c24552d23917108f9837690555d61210462e08d75864dbd6c5d2f4693ff1702e962361299d0b01))))
(k 7 12 0x59ff9ac04a3ae524940b9287b0251d724a661e5c80bb9bb0cc7b5d80f25b381ef666aa25dc928883dbffb48034f712408ecee4a2fb26018aa47160480bf18bf78576aa1ac38a48e23f77f39e225d9dc88817130725e0191a3823130de4607721185c3713556925595ff)))))
(br 160
(br 137
(k 8 11 0x496eb382998f662378bbc1900abee27e2b2374152e20abe1a8f1a08c11f4d8216661e19c2c5d85a38894e1788d1d7202a16aab902ca9475c99878330b1c417bf85aa8be77222062e5246e028e238cd85e0b918fba380b4914f7ee2099baa8231308c0ee5a4dd0ce4401998148c2ac882e55237f908c065282af87ac9286e06eb205b52300d3fd0339039a9b584852879ac1f76903250b6d)
(br 151
(br 207
(k 8 15 0x83172d02f066a033213fd0cdbc0c34908b8a8656f017223fd02ea145dbc7dc174160f993c63d423855f170db29b8388e23f611daa4986340aaf8242c2a82e471a618242cff40ff229208d7586346108c5c2dbe74842249944c297e877d2046ded27ff722461423c14f06ed2069711747ee16fc8ea98d1702448c5d7635860c049f1d848919084706053656105c23616f0aa239d3fd210b1d8091a27c8d1c03dc60ea4210b35005c2d3a783c19484346a2e5af601e1a8b784ca5fa3fb1701697ef080aca2e2a1a8072e2360cb47c1705e0c0b2780bcb179d01c7)
(br 86
(k 7 14 0x6affac327453912209c7cd5141e11c9c5a6e3602709092ded2733e13f2edfe950769f77e176ee2719033b692bf7d91001213fd013dac9de885bc13908c8598e1e12f229f39831069f31ced1c27a8720ba7270102cb4dc0c06f0b0315979d)
(br 75
(br 251
(k 6 9 0x1384eee1b8f7c23dbb8ed4401701376fbd0477b513b65001cbb882c3c006d6f4766f8e3080d5ecec018d71a983)
(br 262
(k 7 11 0x9d058068db913c068e0e40e5c0930b6f63cb8a90b3503150832720c0ee46a8a04216de42842de1ce388521173708c47548d837691c4ec0e0c08d75539e08f3c9c118ba0e34bd298c317186aa2393210b9d0127c079fe81197da7a89d869830349123210511fd11bb9d81bb087aa628f090858081df085805a8f09dcf41dbbc1816590f357b)
(k 7 11 0x78079fe89ea2f608decd4124dc0c08e0dddec04ec390a88357018d51405edc393d37419233a024e07123909b808f3c8525533a54c18089d0101e3cb8055a67e4cc6c70078e1e016aa4e970178e033a235c41a635c40607c6cec043545833f1)))
(br 64
(k 7 11 0x266e351c82a404ec138ca2c18266e3609e76021074ee21b3508e0b514196bd92e06e44bd0b019d2a472138266e0f1b08c11a7846ee549a84fa9473b0895f12f17296bd855910049c2e8914f8501979d4fb0721d91a348fd9dc4e8a37062783b91076be530b019d3f1)
(k 7 11 0x2196f17063db97e85c543c27e3893077270aa20be380ce8e2190767204c891a3b710104e00c68ba2c1812099c854cb9b82e9c93c18b8e53920e442393a5cdc0c11827a89ea0cec04a9979d0ee13e9d1ca7353b0ed129f2d7b09e1731c3c0c9702f8e033a21c7cbd184065e8bb8808d21a8fd9dc4e2e8349c93de8d27fa1ff1745833f15f5)))))
(br 145
(br 132
(k 7 11 0x3973902c0a068181d9553c06171f8625caa9e0951167cb9c48c13de827a7119285818f83393a7ae448a7838d38e27f2460a02c209c13c8aaa78dd710512e720615635ba25c34a787390eeab22308c24fb5f52f4ef965b23015d)
(k 8 12 0x48895accd0427520f8ee371de4552261e1dc7c27028a55b2d610986ba937171cc1384c5c6d07cfccc44208d8bc0cc6c8dc4630ba90ee72711284a0da90a96f7041ef3b7f130b0f0193886cb844251784ad306b88e25e8f84c2ea4dc0ca90eec34f099c817c048d3c0a1371013d0aff3c7195c335042e7a463c910731f9e27999eff7e1d91e4f2b866a0477386a9131b02611bfb0838afa9f884f96ee04dc6a41c495cc119384e4b9f862e04a0967e5fc12e1e991b8835c3390383))
(br 169
(k 8 12 0x78d22ed2a54dea40992a741dd48bf132137094954c89424261745cdc5b1bce91da803250fa2f1250f35042b629a7ec0c250f04a8d5aad9b86f030db552547cee1986531b835d49e8533f0a87818d60f7b047360108c22004170c9e74242d484dc7b01b7b8d60884e420607782f6128187bf898588a8d03d7f528192817819280ca14bd4e6e42264e86e06ba23c2cf60fc339)
(k 8 13 0xc3094b6953309569c30109571a90ec38cab4e1a780212ad387061866a5a04d9c4a9a9c424143c6c034440a997235d0d01152a69e6e05e260949c1427254a6bea252d0f70a23ff599282a0f71fad9987ea501627860fe5427529e1e2e044112f370cf2f10f3500a950f0266192eb3a9bf169e58013e8484d7cc8c1dd482fcbd4859cb80ae9b86b881ae1879c818971109d4c274f0223e1c99e17ccded4cb71235d019d)))))
(br 166
(br 137
(br 112
(k 7 10 0x264405bf8442a03c07b7156d1cafebf2fe9c8f0b866f6464aaa14aa90121f7f4e429192dc8590ef0f70f17050c6ef315d81f0a6701e46271f30919cae034c417cf049b55ef0f7171535)
(k 8 15 0x3d36bdec1b776a66d0469a0733af0909207b4848510671f991a6b49b21181dfc3c5d9188848230492da42599896ce0591878ad7812531db682fc8c913371184ec05c7c4bcd325fc8a4b484612555ec912446c46120e2d249eb350f2559077af2f300b42998be42ee88d6408d26fd549454953c202567bbdd2548efdc40e31811978a6b385d7833a9dd8d305c6d9c3dc28c290a46b26a1e0c8590baf83785af8919a98807a6a982aa1c36f62a784533ff59333b6d05))
(br 153
(br 132
(k 6 10 0x31b9032b69e2d8ba2e87acd8bb8a0a7d202f6aa63eb69e05c5b4f530ed74c42c0aab616074f41067dddb0175b010769e62160a7bb7e550545d170b076d)
(br 177
(k 8 11 0xc46c19cd8c48f4f13c38ad988b8580f01b892a3617c06078dcab48015b2f4a418828620205d6d3f042cd4188318f6e9ca681e03819a6fc036d3bae2078ce1b01b484dc10d9d9c81e5400534ec04c3cd59c01e7e2e26667170b2d00b5205c3eece1a81df85ba902913b90d2264951bf33007034903f7724ca4b48081d83876261e09b481f24878b826069e019cc6169ab25)
(br 187
(k 7 11 0x279f826a54164c2fc7e41d4db40b1183e09d483533bf710cc514f492512a0a0702697ba5595c426aa8520a17ba129a9683bdd0fc245301db4953517ea95b08c1c9414950b876dd3903892b3df9a86eb3df83968d82a664fc8c124b6541a72368946d12bf85b2a026463f2516df83812b8d48153b953503)
(k 8 14 0x563cb4250a867335ca7ced81dc796896941a096fc4caf8f28383f135a83784ee57ce6424c98133787f6abe7b6172debe7caaa2781c948c31157320d3f0da25dd3909b53002a7baf9547fd2ada25b52314d7e14d57941896b280b742a6abcabf6d12838936517ba6c33852cb530c153893076d3d4005064d7e554d31a72abe0bda04d2c177044c0de3feab015fd30501fe6643002b639a0a1493655d55dd004314f7049b5174311ff5501950c49e18808f9180156cd6a6da14db41f31010d0b17))))
(br 169
(br 132
(k 7 12 0xaa2db9c295f52062aa9b7e03fd19c0775376ce4255789afe03c940f278aa84a0611e6ff55039306c1527880d55142a8b8d64ea77e0e0e7cab62f404ffc6289bb5535b4f17e0e024044d555b07812c58029ab60c9ffeda7c83b4f0327fe1da79788bd4fdb510015d3ff3583c5404d550ffeeae8082456c054cc404d1f9dd5d5507170a642126037a12682020248682a64207bf270b)
(br 187
(k 8 11 0x1c1504411277e120ccd4720705670251404a981365415745404c153414d3dc2cbdc269a87e926079567002d9c7cc264c152564c9ee662d8b72a4ab38fc45145c0706cd438fa49b173509023b900e2333410502999f7a08071f7016b6a70a127e0ce16058160e22128a4a8fdc3b3914abf1febfab945b998939909230b1fc0b9524efc1c540c4a80a0540b525e29a6a1d9c8123b04c0a094d076464a162549557e50095b7f013272a160547ec0a93bf077b)
(br 192
(br 107
(br 175
(k 5 7 0x48d485b2f75485b136b0905baf4f701f9b5a93504c3dad98858b90b0705)
(k 8 14 0xa8fd81bb509a7eb98232f8da86a26d64c9226a05e2b6293503f2aa431038d214b58529603e5ae165402bf880a5e217c142b720aa585cf9ae891038a5e100fd9992846d47e6b6dee094842514f0cf9b98425f102a67a65783f25f1b503f267a6dee01d0c10f5a6c554b330258f9b5099f36b4525433ee9c85b0b7cabe6015548dcc16f94bdc551181de85807ef956cbfe173023e57084b4c8ed8728a4156c0b7296d2ad200b55150456c0ac89f98fd81548ded5c0729e17319422450259c00cc72c822915bd93))
(k 8 12 0xceaeb60255c7306ae7262bc60a72fda7c80828e62a7fe2d87f44a046130b93046130b5b05152b609812b6afc234835a50988c14ffee409b98253c15002b71504c2a7e7c652846270a0853f22918fc839bf731d284626b6d61ab2c520730a9f2b60a5cc540aa4606e64a1281ce91fb93d6a41529006e63157e104aa22d8244b0a9e048153329012332504ba74a8a297a54c55004a6048fb898462947dd8caa5fa0d7aca50684a46121533416b7b))
(k 4 6 0xe61155f8407170ed3c25295bdc333b6b))))
(br 145
(br 132
(k 7 12 0x4fa15b36d7448c4b6d8416d3524036b0aa923e02eaa9e13d7c158426d844deeeda7c8d6a218ca41ff555357ab712ba160b602cb5b8582280c2c345e8581f740716c2c04bd1ac1d22ab7e00a17da50ee81c82d77840bbd010bdbf36d6c2d56249c03a789ec20e2aa9e3b82b386edc89b03c78b6db38b7aaa7a2813b7808192833c381e3c00edf6decebb05af)
(k 7 10 0x58d4943502773de0a01d543606b5507251fd0728ff9ad781a5c9ab486a4bd6082d6de0de163569ef1053c145c4f03b4f22809a84e2e228393b0fe46e38200bacd40b2a40e318feaa2e7a4fec2c8c23139a819286159027e91b671bc5c018085c1767ef0ecb6cb1284e25174f0583))
(br 132
(k 7 12 0x418480caa8a0dd124fc6fdbf41c0a64414bb9cc4aa4029dd897739db3b04396419f889345de9486f0311686ba3757c060a0a40c5b81828219345afd75fcf4c17e9c5fed050510ffd3dea58420a696e44f9610db50e23b1096c21837f0430a450a43fe915d09c0efc05e4cff46f5b006f61264c2dc9ef99fee58a6529aaa160202e0a7b530175525bd8961b0945af)
(br 177
(k 6 10 0x114b4018080139166732a1ab3c02fe8a4e16c162e270180601b49d2762d57bd802c7fc2f8bcac991852270a42d7404ee4cb5e8aab62e270b030c277713b0105)
(k 8 13 0x3510ab65a014998293ffb90b01050a82955196aa2a0a6540c8a4340c14190a82fb88641410e58a4542cd4014a42c1aa2b29681be4c8c1fa24c8e54320a021293545043960082ca48c56bc5c2d00b91d78482e1542c17350cb0a5a19d7dfe84230b1afa82ad855050aa0a1654854d418d6d242a03fe462e319fc52416bf2ded3407fac61380dbe4c24144ec332d16c0e319dd782bd8cb3b0a45c1d9a829332d03150f)))))))
(br 132
(k 6 10 0x1b904023763d3c0a0f5213c1e24e549c2c2683d482790938270b09c8c04143c77a9e0f13839bae802d74040a0fa0ede062e0ba022e043da97af9b80b375d514f31)
(br 112
(k 7 12 0x4a01ee603e9c4c9407888170d31373900b6265ee0bc4c5d4e66a435d49e899bf1f4e59309017130fa9f8948e05e665ea43c24df49c090f07d3f7ed2e409470d2f709f7a0321fefa4e2395c3dbc5d2d831015ce590403dc24351c60f6cb8090f251701f1601fe4e321169aa627a11305e6937d16c33cb0ff31553707)
(k 8 15 0x705a9019130709a26089c8124107870e408326124e0e026e19c264a0260f52a607e0f52ba0ba2bd2c68955246031e55d8d129c8620052c1eba9f07ff8a0292e02b752250b17425d9c24ba2593154ba0905e17ae88e64c503f36ab61752a60e9a287b422548aa260c42c34188480c465529b6a0b132f0c48c2a997da2603df2c4a1213a083c382a83ae82a83865525e2621f2cb6629e062aa5482ce5d2a42b6ba1a162545d54a6da95216ab6bf2ba1646176f4b6188aaba5feab09a394322d544605aa7b65c1753f6f45d279507013717))))))))))
(br 176
(br 159
(br 127
(br 125
(br 179
(k 8 12 0xc507e22f512b7e8781f5cc0b14084bf572b22e5bdbe43e0c19d6c9aca246bc190f52106a9f890df8d5210f03ec249adab5534a4d50161f9eabfaa48a10b6ae2823d5d7832b01e3e12c7e0dd4350d4feace19032ca7a07fa963f0608cd40111b78963e006442fe88ca190a280ccfa97a8313f3b704465914d022324886596b409d286ae7aac91407efb2f501e921e60023e6872200256114319213b)
(br 185
(k 7 11 0x7cc3e0475f62621f795e1448c4c7f440050c26420fc8bcc7e2de16c8c56099b888c5ac310220f95f50f9b1cb219dbd403e5c446e5fc4bf4af0dc1f363addc4c45c3c32ebcb601430044c066bc0286167bc4c846088ebd2a5c8992e4d26c0cd79b88f2c9117796b901246bd7d0dbcd104fbc0bb884a9799b90c88f922b305f142c885c1baf8ca184bd11f711aa560f4d3149)
(k 8 13 0x3521038af988b82e7a1bee42e938e2d837d1d71725fa170f01e2603c4cac17899b80fc5c5ac1e7ade420af652fd0f0bb3815a1e883535b7802862e3222019d9cb31c4da18ce8eb83eb931c244bf6421fd4bcc3ff82c075fa50c672d240b68633a2d603e317119c85946719f3d7a41f08644210f3490f3b06a1348ebc0ba480b782f8b818179b4b1f32c388681e6c0c86b67965faf11e23d70c7d9d711fde93721701430b23e2031ae0fe503c0f7490f3231383)))
(br 113
(br 177
(k 7 12 0x25687d27a13a8603b20f83ba118ec81e64f8f9ee887a1fb17045430fe885c0feb838b48ad0dfc4f423fbd0c622f8bc7f653c349e8d2caee04c14f787e358603fc2c01752b2f303cc07e84de3e7a210d14132750c072f5cd7114fe222eb88ba2176f01cb38f09bbb4a489d011163403ecdfa10ea9a912ea7e25603f656ea07d727)
(br 181
(k 8 13 0xc9063c22e2fdcbcc0ae874784d65202b6b70d08c74418958b8761895e4ec8d50f548805d587aa986aaf2b0c18f0b1aa293804c3d74592a60ad4c33b8b845c0ad4f872594079b58432b170ec312bc9d909afea6aa44ecd522a9922564eb61232e2e027c3a206b852e2eca387442f062861a2e176261f0f9037072764dc30775c4170e3422f308ba3ae0de3c179d992cfeb781586e4cf8563f704c141a13c7e08584543353d)
(br 153
(k 6 8 0xd664318d0025e61e9f8802625630c562613d6c298d1ac6ce5b475cad0cecc903b5b9b2dc6c02860d43e43a4eefc6eca291353)
(k 8 14 0x7c92770f9804da5bc3fa2fea013ef35d0813268f525bf44fc46894524ee14e740be87233a9a4e81c9d53bf27344408f8c49c1ac0bb9e84ed281b776b8f06d020357c373a3e036b66bd12bc911b9d433b45053774914c298fc6dc3f31f22939080e03a9829d0db8e12b038f8868a4eca1ac1bad8f1ba3603d7a181f1dd06cbc4cec03e23648c397898af2447c4ecdd53432ec7ca4c9274841f3aa4422a98ea56424e1383cc89533b0d52f2b294d0d2ca32426caa6408d7b2653b04c3e526e1c54c4314992a61f29f05e170d8981a861fc13dab))))
(br 179
(k 8 12 0x492883640d08ea7fa3e09ede421bd2c6fd352c93e0c650ac1e0d78aef1e47a190a88912306c67a108cbf1f2060d90edffa10915f9d8f920cff52c7d1422b781300e7d43dc456f59278a1c100fa4456f04d36dc132dc0bd0d3c27df421ac26adc519d6e45a16f0ec131152f1506eea204d3ea26f057421ee62826563be854edc222e04a468a228534d9b114363284b365fa3f60be9b36b213624752508b7a58812b2bd121153130564a1d57c05ceeffd082b12cb8eabf1f2ad031fab)
(br 185
(br 101
(k 6 9 0xee0d92c972de242227561282f1704f4784130bc5c37a582fbf13d1490975991c92f906c11d29bc4872e0d8eb6f1971f50665f20921e5fac926f47154425bb7b)
(k 8 12 0x8c260c4be065f25c826536e44e14375bc4edeac230063606abf66b111ba92de462637b8492860d9ba3bcd47fc0dc488c7cf84114da447f92f36b0fc42f906a37de2c889ef2647cc6f75fc40f9eebfaa499bd831053744c374cf8438989ff97c80899e3b393a0c7acbe4131ba118bf1e70a7fe659bade92638e020bc4c6e89db822431982f976e89b7d58b80780f13c5850c4ef03dbc4edcc506f9262038e06fc9854b04dc78500aee1bb7db89d58c7350844c6207e58e67c20fcd7ee66011a2266884c6732956f09a2e62925f20383e22617e847a2de00a363e62f9337b51))
(br 107
(br 197
(k 7 10 0x1f49015d7dbbb84adbbba8826010f9bca24257835212b12b397c80f9045bdffc6f218cc5f51f5f04d0a6720cea496fdd1bd9217985e6de3a87cafa82f0f9531260d46ac0acbcc9fa490f71bd8a0ffdbeacc5b700c2b659885603929987b879c28f30359f8b7b885667357f911c7)
(k 7 11 0x236048420634a189217701ee1f0f90a1892f97703e58a1f5600227d217c9983fd6287b87e38a1112563f560d46d5e2686a561a928997c826778f83f9f20d7bd7c4060c5b96e26a6049310f90f75b87808e496fbbd2430076e07ecbe144c1106c97130f1fab0692f371262405e5686135104b162c8892f37724958fc18c91f0bf718913531569fae1112f965))
(k 7 12 0x270242004a242673b112ca2552c89130072485dcbe4891ec893788987836032591226ef564b8014503fb1336960d8364af60ae242f9250254f32317c089c185ba79bc02c4ca3826f2113d92ce5f21a24f6f2113d9d14490e256ef060f6361789998266f08c073fa24fab3d))))))
(br 157
(br 109
(br 185
(k 8 11 0x104cb085bc413b72cb1c1f088225e604e6f1c113692b223f3c22e0551e6866f0f86a488a988139b07e5410af8f409b7b7ccc83f327fb8934c45c0c777042535031354ff0626a3ff8e42826ffa1c4fc4d22bc16f904b364498ac99a482345d3ac73045435c41f350491f8908ebe22e1252d1e07acd8ac8e482dc8e98dc9113062d33fa09bfe82bd521ed67c25177caddd501b769b71046f60575c161)
(br 197
(k 6 13 0x56e312423388141ab3b112e244ba8226648c1ae2015343e1644bae083f0b9f1aa985e6c91113e4a4e85e60f9e504e1ed4153504a9a129bba815c910225173ff05e68215d70b6d)
(k 8 12 0x1e69f838e05b687513d9216da421580bce764635b477247240f97983f8e9e77b2649060fc7ed9223b22a05e6c98d1d908515f58300f987cc68ec1fee0889085d951dc1ec8423047cc44763887ce0c7e58420592c76fb330638ec91138ec94ff1378e40e5b24847c205121f27e102bf63f30f9205ba87c12161031c70f927f98e15c0908b84ff12ac212a047c91166045c86345090c4bb8950b3a8c7170ab7c8610b054ba56339de366c0d40a2d86b8c6c0c1809c29441f3222740fdc8c090a0c204ccd71c7c83613b49)))
(br 112
(br 125
(k 7 12 0x2b8e2590f98948ae07dc4c5cc41abeb813670c47c6d41ab85d0fad8223f2089f08261a5bc1ab89643e62520c47c31590d2528363abb9a4e88b209806b8e398ab81955c3dc7c3f131c4521c55f1c7e625fa0e38e31e2c7cb263961e05f07bb28beef296f311702eba3102f8bb2b799c446901715e2fbcade569a10ced2753d6d0b2ba3129c9)
(br 107
(k 6 10 0xbe2f673308f6e0f4bcfc63af8f95c0d418bec5f1f05e7e63afaeb7cab24cb198971994db8656f4080feb89ae38f988418ac2cef252f13)
(k 8 14 0x4dec6f09b3827920476fab2325dec19cc7493397099480f6f5b813c70f704c017bdfe4cd9cf55c41cb88a7a03d7d41c56c365d5c07d65c8c6c260ccd4198dcc87a27816919b9795098fdc0819799231b136472a13b36f10ab41ac81f8f2e18eb625094bf46629e8837972e92709240b073b3c77106b324a1e7a1ee344f4238300f49066b62f95b9cb8658cdc65c8c19b9833713d35c708bc7490265fa12fa73a27f8f71ccc3ca4c47c1f1eccc01a1acbafdd98f8cc6d920169d2201ee0b320b0cc4d8725231341)))
(br 115
(br 131
(k 6 9 0xd18731dd44b204c7759b950e614f74145c079b4c7d4c741998533f2882918533f08c911fb518713071233f05b97c391265233f530bcc11b8e39d82b0b01f2c723718331)
(k 8 12 0x11dbccb08ccebc47c3881a71fb44408163cedc8c0f359130569fab703e2461dc381564c455a7c6a07b7c281891cf844d7ba9ae98eb82189d6de236bc263ab7908812304e2e0c3d4d84c3d07b718923afab731f02b75558a63f5e0961c0a2629814c407c9993f40b029d4ffcb53af082fb71c4ffd4c45c48dddc55d784c3cf442862bf63ab28b755c095e0a9e3aa0d5c4ea1b9d7547e2bea1d43f5e31cb15712812b731711c4e82a1956664380543305ba31d9fb61c2d222180b1fa68a798d163d596e2563998758fddb82e98c71f10f3231341))
(br 118
(br 151
(k 7 13 0xb22b57d4522e1cf14611105c1ce674c262a1e3085470b9b14223f23fe2bebab48c1c4a5647e0b8e21e38948a83887982cb7acfa8e21e61e03feb21771731503c0f1f57b230fccd24761254451610536e197547129511753)
(br 116
(k 7 9 0x129185d170494d296709a26e9cc8416f936d791ea81f1291f81f1d30da086f0f4383e2d334eb43cc94079b7c8671b1f1af0a4410f01b4116f562e1f5e609162f71b99dd710df6174d08f4c26a09644117c10b)
(k 8 11 0x1e924ccc26d07e71057bcce861499878751483cd0c10c8dec2b5d4230fd5f176fb046b33a198330d27e7ded97517c1990ccce124cd5c1e9999d04c206ae286104db4ab5104dbaa0e77ee8d817133a10864605cccc234d848f54209789022f890c7c4410b8a25fa375255d7cccd45f60873d3230be7615ea92a25efba0a25ee661cf4c68afee8f8b083b354371991b0ceae32d24543be28ab710587a088205da7bc7303f2f60bb39487817296d33af)))
(br 100
(k 8 12 0x1ee387b99c17ecb84a4894af8f817052c36e05f1f363ba8b9361bcc71f35f310d1fc94b0a408ccc7d40d11afa8233329570c45c57b98675b12a4992523e0cc236f0f98bea7eb60fc7e2bea058476a911f50467eb662c2f603407ec4c88d81dc0869da0f868584d6d752245e20f8fdc8e48ce28ced7a08af096d48c07d7868a08dbb4578d8f8eeb881f18f507c820f30ba78825b52cc1ea3e22085fb4dc1b9fefb47f5785e9a3e3821605839cb87f5fe040b18534447f0fe86c974d899113)
(br 103
(br 125
(k 6 8 0x3ac189fa195e3e46f605ebc08ae8523f922f82494da86844c52c5d48822490b3a71f50f2313)
(br 185
(k 7 11 0x1f2753616b2e3e07d7c5f252c18a8811311f35033cb836461e86119988622524cf4411b790c95331712eaec91f7b08c388f889b3291eb13293a2092691f5199192805c7e2e171919714c3e67351113)
(k 8 12 0x14cfc42337895bda185fc907cd5e29989a8f974ab1306f121cb95e46f60510d9744b291206d790875af83350d31f52320ccd56260fe24409b93754892b0c41ef960aeacabaf52ad3fddc1a9095ea0f710a8866353f0f15e6a12bd84e0c5d240ce5c3301b5fb331f51dd7d48c3e0fc8c5dec2334cfcaf378844487b8623ff063e1f8b862472be243181513508cd21c60ccc11c8d580dc58fa8351f1489992e0d85f76ae04ab111373)))
(k 6 13 0x3c347c541242243dd1a9302660d0cebc6598e05c5e88681c4ed271cccc47cd4199181a33517b08f5e18e46861d82657ec8e478ee61233a42ee4e878c78931c8cc75149331b41)))))))
(br 132
(br 178
(br 145
(k 7 10 0x2e3997880094908431910ca4ee6411d65cc532a0a6421650cec3cc2e4e354bc4291ec7c178ca1d78920d88c230129953704e689f8afa867961b132275f515a583989d7d59732869a1ee1c03e5442ee6274f0f)
(k 8 11 0x1a5645b0104397590de460207111989b8233798ad808a948960466e520217d9425c8d95bc37290300c031f302cd3b8ad94bd8022b07c0c9521ebcdc0b89d64d9015b191107ec1e7b0c4caa203cd0c2180ae8c87b6f0d95bb9138c8882a2700123410045420918815b01276f13c8209cffc054400c283cc4f14c9d6c6485141886cedc20c4eeb464b990807da1d7a5415313706eca0a862af7b734d1355a450349b8b94808531709e87b23203711315904543d901155b6d))
(br 194
(br 82
(k 8 13 0x6d14cdaff60c80e3c63a9802da8231dc45581807defe62ac0c1513af88e627ef3f3014ab03810f00c2d406fcd8e270663c191b4072dfc436daa0842af0440f71b32b3d003b9033d9b34580af86271248328a388328aff79601c7871d103ff0ffc3e7becdfcc27027efb301579f995c18321a27632139bc27192145364be179925a207bf9b65c434a290c18324502882151380e38199e8099232188ba4301156d5b)
(br 58
(k 7 10 0x55a588aaf1b724661cc7478313149e3e1c14ed71c64c28ceac27454b4f01710356de3e4ec9054c40c0b98aac1137abc641407706c212584cf0403ccec64a2861ca3f7146d4dcbec2f88df2c5aaccde9dba869621b4c151063d57d0edd2301)
(br 98
(k 6 9 0x21b5061c060080c31875f905fbf36e8be2de9ae808b636a0c383698d397e40e641983dc5d560c6bdec5f369836cce9ae8bbd3dd0105)
(br 90
(k 6 9 0x10e0315f0e035f900c6d00fa4f45b1700c54bfed40bfa2965fe0acbfd3c0657d6e1c1504ebf56073203dc5d56134c5ec5d1905)
(k 8 13 0xc40c474380e3c6d1fccf46d1b56c36c39ec7c86218a7babd2a08d99b85b7307c6486872ff4bb503ebe430aebec1004018f9002b641ef875d066862daf8862dc388631cdab6bf6b1f221e8a5cc84f0a73fe330e157664e0643ae802054be29b6a0028a6d5b0028707b22f8d2b683d14bc307180ab832b2be067a4af5131d56af0e0c88277af80a182832c050c8703d67dc1ea2aaf452e6405f5b01435d028a78060f65a297860ba1f9558b866038219c382eab174643888f7c13bef1b4b61dc1e99565b81015f05dd)))))
(br 210
(br 82
(k 8 13 0x449a022d82e3d28816f0a445850f900704f43243d6aef40d98310f81ca8a80f0da59862907eeb7e8623b0c4a43d0f4a54c61063927a5ab641edacfdad8880601831155f100fbcfcc3d1c18bd8b63206c65640a054ec31290a424d28571d6c0ac08926118ecc180c683210dec1b1959204b317da72aae1b1bc2b08b980f2901e3f8e2a62072e004a40938a3129011500f412145033570fbd8574305abaf)
(k 8 10 0x7b1682660ab69d94b4f0bd460f7a046c4197c4c30f9d94b010bb61344d1ab43190665c55915a411045ff4c30f9115ce7dc1153dcf452e1c03e584ec40888c90ef6408b71a07602be872046e671c5dab050330846d15042bc7c5641bd7906630ef611cccae1b18e8e0cf1e5cc40c75a1c0ac6c7ada86fb296c83129d340cc932c12d445376f0995f5d15ed0116412c180252f618804018dc704c94c680f57af43ab0523))
(br 218
(k 7 10 0x4b991f50ba0f5191f117c86579b83151139d83e2ba9e254c79fb5f07c51c20eacbe6c75f9903027c755ee807b8b8baa38e2ed5803577b99578280da099964b5376641526577b4040087c671ee0f8a6494558f8a38186d992bd0617ab225c60aca45c9a5b1760c04374066443af7b0523)
(br 226
(k 8 11 0x1483d534d13c019886c7f4014663e46d2487e7452cec14f1cbeb60a652b75a18a540df1f2be9732974d0fb01997eb6854bfc1f3d8da330e0622e196d4f02a0aa7baf8628e066e18e5b454121c57f595f0f1ea5686bd95e0a1146c229e96dca8701250e63b3d04500c6e3802209982a62dab600c8a53c7082662bccc63a2da9b321b61c8f0305f9f131006cc4bf580e540143d7c7a8014101fa79703ed3723)
(k 6 10 0x4387c47b0d3ba1561f25b818d010d03cd0e2b657b4018061e63dc3dfa947c4dc8b00257da2286c4e3e24a2ae1c0269196b7016d004d265b6c7c80601d31ec07a220e341b3b8199))))))
(br 177
(br 112
(br 101
(k 8 11 0x2bde024f13413e28588a2a156473209fb2de2115ccc75f1f0c0b8092e4b91838e98fd806aff2c59ae38abb3007b47123004d494ac3a8384e9ea3a81c4e8e0982da49cc3de5c1aa927e7564f8e6585c7e451d43dc543c1aa7b92e351c48e990704e8a1701cd971310d1fb0ac972307a4a0f5702098c43285b5911b1dcc5c7ec1983dd15fbb3027a27fae016bf605d58b32571730f11)
(br 116
(k 6 10 0x645f33f25134372505415257104e15996fd23001c500a15014bb492e1e00232151f71db6cc8380445cfcbc1908c047e0a150b)
(br 126
(k 7 12 0x1a2fb05f60e005bc66efc49bd302b9e80f5b15994abfd381a8b8010f7a74f326c6735014041380d3bf9081507d9380a150106bb683c5332ae0a8ea0b17013540f2ac142c9cfcc00a6d6c0b809ae0f14abcc856035bc022f2ae2be21c9e64e1d454088c8755915679b09c5f17013f)
(k 7 11 0x8460108e7d8b849011502a1ac0d9835810a908c50b252705415928022a4e00eea81b3778f08a7b0564e02ae1e83d6f01170fc34a381ee119771002b7af868bc27a70b07a1e9bb681b8f25e9da41c64c40044cbdb9918da044d5ec49013d570be7a1eb3aac0da7b0b367e03fef6949011733))))
(br 102
(br 210
(k 7 12 0x68ee864dd7b01f5230463f6923d3306847231ebd8773d21e2465140b8177b33099287b7304c660564558b822c20ee7a40a48f83fa2e6a0ae141fd6e88e1abe1963fbb23d4519010c2f60ee32862186b757c03df744c86ce088fc03cbdf743b357b062c202662ac4405dceac3dc067a7ba76ab7b18461dd012305)
(k 7 11 0x3795ba688982182cc86292ac84a230149043190f88c331f1994504e56c70d32b8163ccb7e9a8579595e5f3b051869b025dd591f17b0ab0f70f03cec3d806bcac148c199647c4c79904d43199d801189395829aea8ce225bcd1444c584567b9ffba4bfc470d17c445cf3204455f923997b0986600918012304399237fd3b0507))
(br 92
(br 118
(k 8 13 0x30b74040f5129a643991300f573f3d9ae02662ad5c810102756012303ccd240045dae6a6a8027f30012ffed17e98abed17e885af8013bb46cc00aac9e640ff4c8616264656007543304f2c9910c057dc40ccd75407ea85a69d80cee89803dc5cb232152f5210ab3f3275f10e262cab9fae84e0593f3275f5d1ec17abdab86d570133065c62700bed17c7f46404ed0f8912275f104e7e6d90b574375)
(br 115
(k 7 9 0x1741c38c398e020383ee627abed04e5d0b1798e25231f1057120be0f5237181046564b32308e3020d4ac970c1f2245dd919174039ff8f802330f9745cf407731aa4d89638c71f252775)
(k 8 13 0x1961a331f3503f5d9b01c4e01d0c54113d0d191ba054bcce34e250c4fc8c3a8363c113deea1f12f0544e1a8604e2a6d7534845746419aac113f72ae643355e19189ac8450d1b4625e066373f1291bd8370b2e83f74c859780587a8e27ee3e2c31b5573246270e1584ee3c30384e0ad0dbec2aea11d0c2fa18a8c24d7b0d04481990970c128b87e25617b0a918337111bde4a17d865fe3886c09021387c664a9ea0492f181095d4bfc25ed204347f4114cc7c7517eb2e47517153501)))
(br 117
(br 129
(k 7 12 0x57437505059d39b003b2134f88263fa4c96c0563e56dbf44ca68ea15b7e816deeb69fa228cc3e74d0cd4448782275417a666563703717da183ba9789e24914cc19ba9248abe2114ce7dc6d10c754a9bec3f49b3657d10984f5b2b8abdd0109ee6613109e98311f13723)
(br 174
(k 6 8 0x1d535a6046b3a63746ba736b61ae926611b08089e61007a4ba91998380fb748d642ff0113)
(br 192
(k 7 12 0x3a9a805732317875050caea9f6018ec87a82b482a1faabea02a0a11352bdd4ac19879485e0f5d44c82b893ec02a18bf557d40d264bcac3a879497a82a61036b9857475cc20f5f500aca112b059570f29a7)
(k 8 14 0x8e0e646df61fa4bdf8dc2551c34bd44707e80a21d2adea1f0f500a461fa3fa370dc0f988c2021a5eb662041feb623cfc823eb4390e5ea0a5642b3f20a84badd997a8687a82f705124050f34a340718b788ea5f69e223b7d86fb4712eebb34a8697a8920a8792ed28d9f9bf7f044010525c117456cbc4344bb7d8011fd4b86df8110d3743045470d204fe0d238998f10bc6bfc2907c7ddfe42f16f143353741ccbc6063d435c320409a188e62e63e24623804193105d3))))
(br 109
(br 82
(k 6 12 0x660fae8291597aa6837b30176618ca8623ee203f5d43d7103e2a050b2b007cfcf4c15372b0b015b32b26ba861310c654311f55b8afa8ab71295f0141f15cb)
(k 8 14 0x1d6be2dd75118dc02918d4ab751fd01403f4acd4bff4c71315d4750fd08c75129788161fba63a9b8e2750d4ea1fa118044cc7fd560a5e20587ee982ff6919bbfdc7a86e1ab4c40e29b57c3f4eb0443e411c79555f184375118ed230be471ea6e558ba0ab891805230710c3bf682ff0fd055f35012a79eb68861fc5751fd0dd5f050eb360cc7fc332ff2047d7cd4712af745f12abfdaba47a61ea0283702f68581c5d75055ba5d236fb))
(k 7 13 0x3707388980d31190fc2a11d421ee1502b5f337fb985fe517e2d9432b7c83cc7ec446564026c50f0887be3831111902f4d13ab0a82819e8b786418e6e2b3abf887e254fd6d0ff14fec0bc643e40ccfd57a2438c9ec28199ee3826321ee0275f3dab1f4f))))))
(br 182
(br 112
(br 154
(k 6 8 0x59aac9107992018f03c22df5a0958e8209b2ade0bedb4045c0f71c3c4d1a47a4a1ee3b6ab9980f17db781c91011f)
(br 194
(k 7 10 0x83cfcf42b026caa632426ca039e87d59560c6b6d41e913b17c8e2502e1a07a89c0835d34372415d7c35740113156d004f60f30945c0be3cc5625176504617310fc4dcc0ac37042686b6835c78acc47c4f41745c04d11303cd66245b647a4723dc28b09ad27abe01c91511)
(br 134
(k 6 10 0x22bf032aae1b08b0f08e39883617e46c7c14c223f8e0a9f989184d5b046543f01e6be2a63220947efdab507)
(k 8 13 0xc8abb71f819d32f6b0463607a7982b239fc70da62b506396119fb4804541500f95c701f8e7a052ae1f0f0a4c455c40892a522b22005cc44456d4bd3dd7c459165feb58f06e440aad63c0df4856469c459882e66045232abe03d69795a4ac883607a8cc45988f81498d3c78e983159d3af83ea2f10a4dfb675ae21b4a43887f98f161a6557e8b8f1d306e7c29ad070d3a4667f712a8b3102e537498c78e99173e5fd691a39da0459f89d0b798de60e0a5a42b11b52f00f8d9a61f513a1d50d3160e022363e204444ed407052d20088daf6887131f12325))))
(br 117
(k 8 13 0x2091896662388e4d57209a2321a031230945dcdb40fd1cbc754b0c48cf53cad0f881c646bc0f4e861492e22578a80fb8d381529ad470d0a60e472f026321f8b8d831112486d7f90d3569f6369ffb987e6d15e170788a7d8a82df083c446d3ff04d4ca48d64095d7ac23a9cbfd223602fb8f5b5e51b6443ac7a8c23594c8f5918520523ee1fd2f3471b604221a02095d43626826d7ad95e522281044b71f98a3813b34f934948c291d4af29114086d0623e18d7b8d3a386804d4d6cfc0892a681f64d4fb2f87)
(br 107
(br 109
(k 7 11 0x3ad2c372231c2c1591ed2acdaea0618f5e5b53a8155f910eabe1b46d8f5b53af28291591eb0614f5f2ec38221b5071c48889b457b48c0e2be9262c7206ac56922be52c70293148af9d4692d8a51c16322205415295f2684315cb0871c08ec8a47cc810a8a121c78f36d0d)
(k 7 11 0x18e3aacab0321f36d0f7a11b403dd7e43c1f307bb6e387c857b24261f5619b69e8178a4915b31190c40f71fc904d9705978988821b48c4542387cd5843156d0fc18af8261f317cc59409f0948c86223e48a88ac81f6563819095ceddb4c70f9012da9798e6607e25b52f066161ceada5783f2f13ab3d4f))
(k 7 10 0x68462102523b548f6823470d4101153c88bc47a88872e1a32b225c64af11f1617cc53464bc25072041904d2ee223230e6387cc217f85ff6a2576a44749451c346414d14da8e36c08230dc74101))))
(br 187
(br 112
(br 125
(k 7 13 0x1a95c1678c849d92138462be387b915bc639c46d810c75f6d3f357042be3f0beae1c57f247315e7d74c2b94f79f9a05649b2cc854e3f675d08aae3f0b8ae0367d502de1ee3e00b6e2c889f8ffe388b27e7de0467faa0281e623bf700b4e7e6e3a6521cdc4717781ba716357bd6e77b782e398800faccb9e598e1e6461ee7e046d23ea2dc4ee364858880e119287e6d0b05bb13)
(br 107
(k 7 10 0x5f2387a5e04d0238888fe91c1305f76e85332f3f03d7525208e21e845d5bc23ca81ccc2f130343a888947f47eac0f71882bb4c71815f0f75d05b117303171112906f71951881cf4cc2f1312e46750ea5f62f8be6213331fd05fa350f75f91fc7)
(k 8 13 0x5b15805333d6d014a5ec8a2f8bc8e05ab03d0f7c90667ab30667a0acf8eae11956132e61323039f827ab2acabb36f107b813732ac9cfd3d4946a8464b57021faacab270fc523a929ea3817e99b9849311f90eb321ab88621adf8ea359fb4920418b89f9b9cb8335c91898ea0e72a13b318b89823f1073d09fa1aa280f0f1f21d41d1c1fc941cbec9f1c7c3ab4eac0d816464b80f90b235fbab8108ade1563f1ba12f13250222bb9e9564e8e0cc23133f0541)))
(br 117
(k 8 14 0x3ab681f6504abea7b562e067151d45d94447539855b413068272e64822269fe0cc226d23023125e47570470d2303589eb224bccc95751704c54a5641189833b89d594441d47d943ea2511d06ac209e9cdb4252fe44af7506c13088fe8af2306f591dc4a61c579486d2305923431de9266521881c49353d570a407ad1886e9c46d5e52662e07e46622a0a224673d0f51d5c474145)
(k 8 13 0x33a895c4c55c0a096418ee624df998a269e3868f81f9e998ee3b86a3a0a28ce0c73def10edd9c0987badcfd5cab41050661bc4cc4cfc0fa09d60a54cbc4eac0f83ecf920581fd71dd1789e380f856522740889fac833b7009844a4473d33b70aeba1e9980597ee8987be381287b820979f79e838d5672089d582fabae87140af988a8283ff99db813b733b6815b2db96f8a0f90ce208f9798208f979b789ed583e271ba6604ccc3dc351f3dc74f17)))
(br 192
(br 117
(br 185
(k 7 10 0x2959c2196cce1992b6d02eea05e62ede17692df2c2021a8ad64db8a55a1c02c50cc758700cc8dd24e88da491700382c20aa6528ac05d4c06d2a84acd6d5aa0acb7c2032d49b2b16a6a87af0ada54d403d47f40205e1af71017999adabf84387040584388036ad14b6b7511)
(k 8 14 0x5625691133faa67e0d67e22b209e865912bc4a56e756016acec054fc8c5e4aba83265350e66a6cba92e1eb399261197f50cf9261650f4d95dabd2e229a8c853229a833d91eba9f8c20d5c461754fd70b2dfead966a10f40f4d4eab605cd4eb427e3656c1764d08cbfa83dafab0c29fa3a867d164ac80f8594ac3656dd494440b862d11f984dacc90b7c2c9150b88b280b829f881652ba83fc2f6798a67f21ad0dd6d4198f302e0abeab61d6ccac4a1ae2f333250aa09e86a411ad14113b06baa06ce523af912b736d))
(br 107
(br 169
(k 7 12 0x599074882611b96cc0fb1cc8c0cd28221f21c742221f66b6a02b5e5e00a82fe26baa0264f1fb65912b16e0202602b72162e38a46b3d530d342730020a02f0ff298181687a416c0c4469056fad04f9b5b13c1c110143011e10b622d65231e8422e66393f495e103fcfe3f16b3d3375)
(br 181
(k 7 13 0xb04d7cc460d45404910470e17c340e5c670c8b27e6a08cc42dc4438b6d50f5189392e3529530038a0642ab207f4118fe8beb5bc3e33030322ac7019b2540cae2beb2a7e208e57546c99464013f5b91752444a19644072e0081fc8fe80964641984f6ab27e6a04e3e615590a405c701752b)
(k 7 12 0x26d20033312a600332a6035010295988a948972b0c4e78a0093c0044c3e4221ed43e49c0f8f98cc1587cb143dc1babe34262029207c7cc661d70404a54f1c0084cc71f2b0ea964cb4a443a9e95889d1638c7852185626278fd08260ac4e15af15cc07dd714af1780aea56520265e1ee890814c397c4815a483e53378e0553ab)))
(br 197
(k 7 10 0x34b68442c00ad904111adb5bd1eea0a829345b4555c9705f1e1632620da46275f302a4607254b8b5128880ff1f729b6858986d670dace015701bab02b6a0998712b298458f92ef84662281675d127111f)
(br 207
(k 6 9 0x1d52e628d119113f04e228a20a5c410bcc644db417cc8e640aed48c0e4a0621ae2079708220cb99bae386d5701fed5758f00175116f03b6d17e3d64c4119282c4c111f15)
(br 87
(k 7 13 0x3a81f9189dfc808eb98e93a209dc81aea9593d0826d6138626b0849edc294fdad05349c718e5682666384e2202ba608e89880b050889b7d8139d8a4546b9388d6849c720998520c8137115116b9fd08ba214928147567d8712b25d4e84756bc73ff054098cf843888b59486390a9842d711279ff)
(k 7 10 0x13a281ee6b2f2acda4a02f3416d13050326200996be60092a5c4c3114e3e47f1c0449c112957114c7014118ee9310a47500b6c7802262a00252ae31c0504fff8c0bf444c0088ec8c713411ac54388894809e3b98c7130c45724410a87e3ae3b9eb82a6294f1d24009992e62157722f0b136b3f312e0e23032d65e00226da4a0f83e46971b5560113c73ff85))))))
(br 112
(br 186
(k 7 12 0x23da9884727ed61d141f04732835607e3e011bc020db545264e75615b8273ab75c507e064fecdcc193b0555631296902be58fd767cc35d69d805d983ec3d43bbf80582bfeb9fb80bed166161a1fe3ee6388c3499a391e4a0bf943323996f30264947fa23f20b9798ae0297d93cecccc31ecf2c7eba05e1fe5e6267bdb267b3ad756d)
(br 194
(k 7 12 0x627e1a56d92316d0a6298a76a0218829f85635a9d5938270bcd4c57561aeb5b4ec18e489c1b5bc41ee31c91384f87f869d40ab5a7ed6fe4277fb8f0c9b39f2b0c98ba1138628fb8356f72bb5b32511)
(k 8 12 0x15a8e1dcc8942b0e639d9a7caed43b04a523b6fd9923166e50223e22c44ced4ac124a477160a6ccae64066da7eebe08f0822a1045148402889bf4053f709b0f522a9da9f87d9a8e60115b19f187ecaba82091d58fea55eb9598e6499533578a0c4fc13ab6900b56098c4578e7631cac0bb78cd5602bd3bfa48a98b48173fb94154ca43322cb62ac67ae6bb3254b881c1031b529150369e20a4c63c45f10de631ff3f68e18cb86864b7896c10acd87a9938aea01f1bd307dde0d5f8b05c29311f903fae6bb3351171)))
(k 8 14 0x6e9788c05db475e3bf0eada1ea3fa3a89e61ea07b8cc8f042f1b0daea3244411a771046dc361a1d4176d07057bbd12af8d0cc2088aeda6605d9fd6dd854c61333f14db4c4142b45c77560230f961533f2dc64e2a082b3ab7d856758f3176d046221feb51c238686a1aee861331fd04a6bca05e6c8dfef04070ac497fb711b0ac77c500efedb7e04449c50eb36bb9fd07cb782bdfc35c46707125d7044cda81c3ba18cdd5b46f1649a87a94808158945db4298a6662e613f4f0636a27b481124a6ccd5c06f4aeda2323450c35334145)))))))))
(br 160
(br 114
(br 157
(br 125
(k 8 13 0x1d5f00b99cd95e9857708cc1ec95f2659f36061b47dc631a4c4af0400484c77a1cc7dc063c2d73d032b9f07e6664e78620a648c40c3f2c008fe805630177a63a6008023fe18dd8023f82a21e48c0a3c805c133188e829d5c8ccc6206f61065e21f62bb89ca008fec69b40f3243301219711cae2483b9217f814010f75b0051a056333324023e249cd3e07eb4d3e22cbc43d0fd5fbd310b0d)
(br 119
(k 6 11 0xd1d5d0c15125d7a1a3a660a2c6d70d0281ee2307e5c0d5c1b4032f137ecf848791d1f11edd5f27983a1e02f325e21fdacf823450fc75eccc6c0347c663b9213)
(br 107
(k 8 11 0x8ad3064687d805afa5dc5bc01a3aa79202c3ecc47c2caf8345906e4ae8b2260c72c5e808bdc7310d0058fdeb880d5a85fbd7197031d30fd0b2b08a42002423e3fbd53513d006663883f3236299644c1f9b28165ea8e383db8b4c198b980b2b0c43f278ea8d505d080fd5f27dcc837665625e843e06ccc02264aa21887e1fa78ea81ba101fabe5ea7dcc8362f81d9959321f0992ac82648506023e31cb49)
(k 8 12 0x4f230e84c3b2783b4f470c1334f1d03564c44bb88e24cc68ee446c2ca887406c8ccdec670ff2c010d03899808243ecdea27aae2889e3d8621a06ca0b77a621610c682600b8b5179313b182030b06203dc84de032e1a2346c624f305d60d015111244b781aa2ca224a20213210060d65243b002de0fa8651d8fae78cc023b9600409229885a3434199881ffa7a988e88d768d83c868598a28de3f701513d1f))))
(br 147
(k 8 13 0xae1f3f03b062a22a6d9e07d14bfc9b0cd3cc1f5f0304e7e6dd30b042cd06210bfc8fe445063a2a0d89c298ce6c1f270153b1d0c82ac662168a1a04e7e188a916da3a04e2c09c18ae685e9e87a766207a76621a07f7a3bb18e676631607c6ccd2721455101101fa22ba224447cfc0421206aebfc8693fd17a8d52b05a7ed3e880d5d18a882206a798fa29384e03e4e8a7613b688f0f8798dd1f106c5c18cac81d0755c541b1f098ee05c0eb788a87d81d153b11317b)
(br 169
(k 7 10 0x2c77805ef068485cf9324c93cc2b6a22dfc3f0fb129788575b318584dec6fd128152b05609cadbc140c0509bdea8618192858780d0184e039f35d09d145987d966304049e64ac1381f63ee3a3d87fc279f30b61f6dee8a0a84ae6765e20bbb232150544f320a89f0dbf4270184e4fb7ba28063ee2cdcc0f150039f01272bd583)
(br 153
(k 7 11 0x4e0d9f009b9a890b0c2656642a2c3bd30d6c3842c3427a8de9ee684a358bf9a1b3b09251991d83635cac249e7c38b981b2f11249e5f16e807fb9e991b89de1c182493e78124a0b825030c734570c0ae545c058b8a8188a9d89c0c066e2bea2e2b8ae683b3d0779e4e3a1a02425388d85c141f0ec9c0c4ac5cf4747311b2a3115cd510f)
(k 7 11 0xcbd1d3b1501983ccec0c54fc3c27c65141fe582f4558c7e173e061c6f47e1e0b8fcee3588bd9e84e1a40dc40f63dbfbd981986beca4c9bf47e61809395835dcdc5ec273f3b1d23d190b99e07a3ee6a95e7cf99e38e54bc42b6fdc3274583)))))
(br 178
(br 157
(k 8 12 0xd090f63e760f48408d8484594977042937a018afc7dea485921530b021591f1fa9d8089531bb90e06d7eaef40184cab23012c61b7a16558230b34eacabbf50f700fda4999cead7f42ac6cccbb1a76822361c23b2803150b8f01321612f024999da08d9f80b8702c0c4906c95716504c2e04c3d0785dc3f1c51a1e03666828d104e3335618b8c209184d450e177a2c8f44f02d9556e66c83e130b1fd9e388fd8782756827609827b987b8879d3fc68f803d95c654bd39cc8b87103152197)
(k 7 12 0x3b5903bbf9d0ec3eac18cf4fc2200588ac9f81807c8477568e229f8c81dc3d5a093bc80587d9e87ea76318028a006510f309e9fde80f3f318793f002062a764e0783f0fd07af8249e8466e0201a3cfc2c13b58f6768e07cb8898811c6df8f41ecede40ec9de6ad1c82098373a0f9777))
(br 186
(br 104
(k 8 14 0x18bd8d80799fb8b3f96d6f701b3f229e7e66c3d91b7d8d8b241bd99e05104343c0c2ff069b817fd64f65e06029440197d9374e2f7b1b7f7b304e6208add69790f2f67a00da40a1edb5a118189be5801b6d6dc85ffcb3cab43cc121a029160da1ff4bbe60dc3fc2c369c20c04fe4059fcdfe80ff4f137be086db30343fc0c2ff1b434dcbec13a2841939f9880f3b03c9f1c8b07fb68dcf81dcec4e8af20fd43d8d9e60cecc40143cec0f27106a26100add99828792e381a01a1fe0634bc83eb4032985fe0d375ff0a25fe00eec5281d3868163f501ea061e8305336dd3)
(br 174
(k 8 12 0xfebd00eccf4d50fab1840987984fc0c2bf25e32a23080b7202a884e035706037166e27156a30621cdc0ad985ee0fd3bf81813330bcfe063b4dc7f034f30174ee4230478217ff3433051b490365ee76769ba887e383b208783f5513d770bfc3701f6837872ac7e065e03c6f32f77f4c8dd6f327880985da6d4de2c6c8b0267fe55882f7d36a2742664ab2aed7b48c1507a294f47dc3d040f2ff857d729451dd2f73301e3603133b056d)
(br 184
(k 8 13 0x6ff7f8701b5e53cce3661063dc411b5e53cc414f138bf8410ba02418f76ebf87ac384120c8317014f3230d0952337ba7980e21eb1ee662f0501a469e6104343ea0fccc820a5eaff8201f2379978ca9bdd3cc06d73094f3234c81ae3664187a0cdb764bf16ff7b20eac0414f12f12f7051e44602dc904343dfc6c0e99806bfa661d743b368ffc1930aae0c4f31c143c0ab6addc8ba313680bb88d95643e58bd851d23830c306c7055b56c0404612160f6d419d)
(br 194
(k 7 12 0x1b83f1c07d9fa8170d37208f27ea61e8d74ca48921f5603e771c1565e067ef24e0a6120ec8eb6740248e74066f704e56a08fc0c7dc767a00d04a6ad00cfc3c064821a0600d048de411da89f090d376d)
(k 8 11 0x2f0de64f15f101a1fe6e3620c4fb9009386d3741231da0d6d0fc132089db43d413b0ad81713d45b47e2844f56821e065e42293dc8fc0de78ba1a0307ba07b41696d09c2eee90421276d0f507ea6271e411cecf9edb56c174dda511d5938f22e80c4f00cfc034179ab1bcdedb4f413bc822b4bc801cffe2d5811c7884acc27796db90cb49ab09245713b368080c775c46c19033f8399)))))
(br 194
(br 98
(br 157
(k 7 12 0x8837a3b0837adfa319280d0ff5a8837a5a92b7b8021d9b8766fd005c43d41cdeccc3b005c44b4e1d8963e3c439988637a0158c95bdf4c0510476048edbdc343100e08021d989baf86101006f4010f8c4ec2f56c040563259d002c56fb018761884dbde3d495098827efda01806ff63e203c9424a09de783b6d4b80436b426c0c6e8e0b7aeae82279c22e61019f)
(k 7 11 0xf3030ec3c0101e222a004dc7b0d6271d013d4531061419d1e8131534c5d3a1e0042482cd0c4bd95174e9be383bad08a0127090ad0d60ad86b0113ce9324fd27ca7ca3fc3819e8760ed6cc31fc158c943c2527c24266eda18c8a20d59395634decad03471103a820480c9fadd276d79))
(br 82
(br 104
(br 84
(k 7 10 0x821fa83d6944e104be7a417ce486f73f905170247f2186b43c87ec7ba7b8064f100f2c191d0ff9b01f035f502f96f368da1ea06b61b40d7fc3c8f8c72f933412ff1c4ab0331cda6e01fd9ab27089b5e422ef41f76a0ff041efbd1db7e8820f307f97a3baf10fd2f995)
(k 7 12 0x790bfd7cc2ff07ed38792ff05be9a70fd6ff1e45f6528bfc2f99ba70ff13ef6a26d7cc3f40773f2073e16cbfdbdce205f26336a70fd6ff001d593bc876796d27c765f21fe08a9e25f203f53c4e2f20761e65f26f2b5a17c80fd6ff31c3d63c40be43fc0eb463de8694f70a66e790ff9f2f1062212aef4317901fb3ee6ff17fc3feb40cbfc792b4f21e617ce4ee8f227dc74026e1b40c5f20ffc0de48f378f10be46679ad95d3))
(k 8 13 0x906e05d4c6ebe12da06f8e132e0fe7f217a8ba993a2f93786e1be48baf827094501013a7984b682f808f824be5044f9bb3b8217c8308097c9788248097cca8411701fe5f203babe0a39407d8b61fa127aae16e3cc29b58fc92a1f62e0b8daab27b91925f203ec25b50435b68c44f30fb13cc5cad0623e5695a3f2495e8be98315b2ff81718e597fcbfd3ce3dc35b68c42b5d34a154f707a87d82a276f5f307ea621b8667ada21c5cbe57c04bd1cc01096d0beae17002bf63787b85c7cbe419319703))
(br 90
(k 7 11 0x1f105f2792ff4f0dabfe310500bafb3cbfd3c1705d3ce1c05ed5da874f356899b98e0ccb9b46d059d19e1ff6a7807c43d53e6a6fe9d871730a17292536114d2a12be0a0247c467ab4cf5f2ff4f43a3e08a6559e8176d2ac9ee42ff17fe7e419b4c7b9bdc2ffe5aad7c27265bfcab37e9bdc3feb51c2cbc86979190be4b2ab173f03)
(br 118
(k 8 14 0x5c9733a0bdccc0c17c82f90fd8ff47baac2f99f030c676649d1b43f6557c04ab8122551274132f9411f8d318ede314aaf87dce080097c8027ea031490fd2f90ecfd51f4c368057e7405f22a67a62397d8829d11c1997f97bcfc383d6d0b2665f20b2668ebfe00859153f315f03a705f21ea1fa8da0c5c4be43d57c3f9fc9c40f71c512f9330be58462bf3a0ccbec33d303320e9b7bcfb87c469a771c0097ab4cbe5c43f50ab0f59d3d0761fe2512b8ee21e1257fc2c945bd45ee0bdd240f53b8ff05cbfccc12a48011ff53612f95fc1dd)
(k 7 12 0x1f5f0300f34f32f81c3804cec382f9cb17a27cf49c7eac0cbec1569e63e1b418ab87cbe5fe6c0f9f859336d0ff2b25f2ab5f0305f2f64f85f2ab5f0347a704c17c9f8132f913d581859132b4cd2997d645eba49eac0c4b898be06ff63e209c6d0f03c30821f107c51c1f107c53cc5ea2783ba1b80fd279d0b9abc11306dcb55a08be65f3f13e2a3f368be0fe597c827c7c9cf4132f9ab9703ed8f)))))
(br 98
(br 234
(br 179
(k 6 10 0xab0da5128ab211dccb34b60779f8e1084209db8423f42529dd58780f15bb43e3aa6393eda2e8022757320772a6a958573e61c70372b579f063345407d6425140eee44c3b41ab79)
(k 8 11 0x17ca892800e0e66ac06e593c2c8798197ccb802250038e0197ccb855a782f9558f819ee5d945c251881f8e03cc940f972f90dcdea06ae83db4540716ce7c197c8098e06e26a2012f9256105fb194cdf1c079755aca03eae8421dede44fb49b82a1fb2da32c8e66610cc2975d8c255c1e474063e1b5148ff1d2491ff426636248922f97e59fde67e61d8761dccad57e422d8ddf3d3d4775e8b8081f5ad185567b4f3132f941))
(br 210
(k 8 12 0x2a410158f12f98ab51cec55a3decc63a095fa0560c34067430809567ee05f2c202be62ad04ab184211f558b8086afc681855e64030604e0de42adce0c01af986c1ce0e64b7a661afde83f1c130c2b61b09a090e234760a125df3f7404be494009446783e1a061f8e13c639e07c0c34c5c0484344f510a79d03590421fd3006b5ecbe41ed5dcc2e037a65f28220ae8031b11b7a77011fab97)
(br 218
(k 7 11 0x1dc052ad0483012acf2be23e4153fd157423fd01839909f038315606f28e4e20c796b07939cc9f410dd2a1b80b3b16be00c255a018df7cd1e28e398e70605d8327639f996d011791e58c056187d283cb1aff4c02b1cec588303f1c412f91f7063770797ca482234c185f283510be505e73c39dabb4131f13725)
(k 7 10 0x25c9ead8e4c89674639b6756c55cba3477cf1577b3202b5b4cbdb6929e81d889893f8e4fb69b83da29d812bda38881da093d5813d1c5cf44e1ac741387416d7912a761da7e94157c32e8d7709282779e0825649ab1569f67636cfcc8763d9856c289e8f60f6f665bd4410f31b0612f30fcb4b950e02309043b5113252f9))))
(br 90
(br 218
(k 7 12 0x7e0c79470abb35c85c9443f1c5f29279cf20c138b3725094b21fa89eac0fd6ac5375ac8b89d7c0fd4dc5c4e8e09de4a64c9588e1a62c94dd45b43cc18f20079097ca7898bb28ab17490252f904cdc4410e5f2264a1e0ac6ed24904eac17c89bc86e6306c203f5706022b2ab0379273f)
(k 8 11 0x17ccb86d0be6f4772e36929b8253706e8e5e2094dc5c2f9970fd45e297044da2e1b5e49c3f46d0662e5f3b2b2034d9929bb684cb69e9f80300ca3be25e20c5e43f5031fd1b51636ec9ba3873371e8be65dec3c9f8875113a397c40657ca604cfde61c79471fd0be413654685f24a6ec225cac2b3b0973b8b13f697478d9592879270f24ed6139d92eef9e2381fd472f147a5c3ec129e444bd0fd4ecbe41ce2cec130fb6d37ab))
(br 82
(k 8 12 0xab195bf4be417c83d56820540c154514a365d0fa0b7e80f0f63c71c3e1ec7c2a620841f8e1f1165eebfe0198af8ab1ec3e7eeb51cec17fe1d7c31d7cdc2420d7e1c640a0d85f20a02e5f3930e820a817caf828b3d9870fb0360de1eccbd42cc39560a1b5f170100b8ee39b82a0f505eccfd4190bf4492f1176c8560d1e34064c47409004834e05cab41338ff1b01f9200ae8240bd40574be5560c98c380fb1f37800b28fc180bb28f908333b054155b0fc70eeb30100fcb15aecad58830fd0153bc70f310397)
(k 7 11 0x2761cba4e99a0f51046f019d5f0c217831faa39561fabb91a0981e7ea4b8e20841ab2358404be7041403c971c19310ed7fc0b803d44bdc942f73b3f505073c70785f3bab2f941330b31676828a1d3c49414bdc2c97b8deec30fad9df8866e18bdc952efee1e73482972f5131b))))))))
(br 166
(br 169
(br 177
(br 154
(k 6 9 0x113d9acd92dabc3c3208cc6af0f15364b6af0062ac6e604855b587e8e80fd0fc8defaa7e6017541fb67820243415868e8abb3c10c56f0a9aecc017f030b27)
(k 8 13 0x4a83d82d795b981e251cebc542b272303ec0fb04e3b3e6ba00a2823c7fc7e582728180814ac13b5c151ff1d04e3b3e605dcc4e8a0e69a26f7c9799aebf6765e213f1e2a5d04ed68a0a9d8276b0d61a1b4b00cb28093c780f15e52b6fd3501f9b4938081387d808682715350548c358c803d50e8a84cce93206024e1384e7e24e84e07aa18dcc5591938ecf9ae8011513a024e0a89e7cc8b09d6dbdd14004d9818bb28fd5a4b31fa834d9b28a8788b5b02e1503b3731327e64e561fa9328b733b0b))
(br 187
(br 154
(k 7 11 0x104087be946cb4dacb30464efe432a3398c635764a68a852b18c66f2508207e25e63eee157a54d297b052b62d98366564a89529095974c0ad7ecb58525d01774e64a83e439ca8afa5293f3ef38c52d78e6de437f314a6a18e3f2df2aaf649f9e98031765594a529674d17)
(k 7 12 0xdee9506e7cbe0a873051b0d6562f5e99041dd43d292ea80aa68572f3a54f70885611b77942f3a5050454d1a4547ea0ec0f78f715ef92f30fd4a5152e817198fd82a228a53e311422999a40a5e60e69ee660563412f102a106953dccc338ab4b7e9a82a3b0b32bc14e82cdbddca7fa6a0a87e50e7323032519414e84cb673f603ee27322dd9b9813151f94d0b))
(br 192
(k 8 14 0x417325076e75e0b69ee2bdcf5d4c5c2080423d60500a5653170040c7ea14cfd41514c051291bd85dccbc41fc88a0297987e48dcc2db986b7353171fada9a83fe841996f30af95a405c04d41715d7b5b297e5f0b6f6298b9a81b0548dec08f94ac5ebc3d848f62a68ceccb9c880be482e132f3530a80a818fbb2832d9a640c530b6d6106d533ae46f635d32a62ee6299fa858e6a5073e33f30e8a8056d463a56b297b037991b2b48b52903f46fd32bf4595ac4cca9c22fe542fcbc6563ccfccbcc08f143f532015bec5b1db51f9731775)
(k 5 8 0x132be961f7220126b1b23242024e1613243237e1384a5618cb61f6a63b3f5))))
(br 153
(br 154
(k 8 14 0x7c190647f6940074c9b4f31f005048c2a35c666b010b695290bfb2ae62217406f4c9531705724d288c7c5715c927333151943f2bad83f7f36c82225cd8656704606022de6bf3f105d36f4d95077245c3c31b582921530c69231b58c77a00a9a68a62282e0252b60422a16eca2ac6dec90e68a00d8c5476ae1f9a0228be68fdb984bcd490d4061e0b83fb17575b0065c806af9a2ac61bc22eb94855ac0adc8cc9e1c66c0cd7cd134cd2b17490183)
(br 194
(k 8 12 0x7ea0ec1ea0d05f043f501cd02ec1019dbd0e27602f821501d71cc44027422e82a69a0476663c115d447e02a679a088fd4493f88fe4af9a1ea0fd45e23b35e6868113f11953dc7ea0542e1a0cc555f3704d43c60b1823d308f06e46caf4ffc156b1b2c627e2a48082bbd1282e0bafa6dc42526dc4bc40f6c8541c7657c5c26dfda63fe0145d7c288782e9212dee125442a13cc24055f172f10d3349ee9f737fb8c1fa88b881e094ef344911124223f87a7b87a87fe1d83f50d1f8b88782f34f7492f1c13583)
(k 8 12 0x5301b8cc918051b0190f321e0369ddd07e3732e220f5407bfb547f6208b54d29579923026323f50ae0315294fd43c679bf4bf63612cd3231bb834e118dbf88b5b0bc54414a891afb8c19a9d82fc183f04961ce0c0509878d803cd9ac6929a419ba8f9124ff424a89987ea8005fd24e7060e7b2b60ff4c4c3dc48c2902f7ab605d7f7a7ea02f17f4911422e6e3060288a2f1045c63e4018a5c19f74938cace32f1092221085e6bf49cd08f3dc4ff403124bc47305496514971330f3525)))
(br 151
(br 114
(k 7 11 0x76520d68a4e138233489ef454a6fc2f40c3181af6fc9c767ea3183f5153b0ed4c22d78d715125c4eca5341d9ac3b0fc8455f338e6b28e8275ff0902ebfe0a0ec0e9daf98cd6571bd134a4543c7b117441d9489c3b2fc9dac8b02ebe25e82ebe60fcb8e98087607cc5d173594743f503fd7f35a293848270b01381d9859585e60b3b08c236908c061605e2bea2233b710583)
(k 7 12 0x8e0d147ea418994d09ddd4cb8c19d8710488b158ed7ccd301b8828032293cec185808051cdec118a818780d9da644d018591c19f80a84864f68a0543cec11a682a1e52000828d95918cd1d4e93a563b0b83af))
(br 145
(k 8 12 0xb5e3f54e80ea58141b5e0fe6413af9104c733b088582944bd936060143e4222eea9a01291dcabc2287c85d7353b7e4e005511cc5c95c4114bed64e990459506cadac086df236560b5e09ced164a00c73508d8b329012571231b2274ada407e405c476d6c204c453a17fc5c144f05e740524028269a033f0ac054ea4d7b98030eb598a35714fccfe0a6292867bfa9fe876c2092de0a2fae80ce9385811170d60202d79481f63016bdcc18aa2170fd18a7f6f0b0518b66bd10b58052b25277583)
(k 6 8 0x27015342c07b14760a015347e40527af00f0501e0a423b51134d23b890437e044670ed7bafd811095f35b2735)))))
(br 169
(br 154
(br 96
(br 182
(k 7 12 0xf659135141907b0687576306bf1ec87f81d193d8e657092f313c5e0b8485e3a09e327b2f1ec75bc4557650826f1d00973e3378be38389a2101c8e097701005d7e52e1c334a08506ca112baf)
(br 192
(k 8 11 0x6b3d01faca6be39ac9c0c7991fb13c3fcf49c742900504be4d107f81d65411acf425b5844a4190656428596dc223a177c6128a4ef225d040ee895c03b5a09e80e1ac1cfc415d8e95321e52f66380b450f4359ebd9aaa50f0f6ca3f9e85cdad8d60214dacc706ba57f30d1ecbeac4c89711cc88a3f6ceca1e25cbcd7f60697a8460d7f0f4bc2c1c279eadc35f180145136df76e13c3fcf52c3f4450f07a3a07fe383a22089a28a016b0b0bc824fab2717)
(br 222
(k 7 11 0x1d773d046b605698355c0217c81ad158c9de4411387d281927bc882f6008b8055f1768e83187bd88227b997ce98199b0658c023c93868277907aae6393c1e08585f235bc82b9fb98c56b27832b)
(br 232
(k 7 12 0x77197b1ac6b419587b0af3f7f6f73d0717003e8904ae7af61497c8273527905e407db8fc4c879ac7b5a1387b6b077917d300e0242e0c5c03878ad5b1fc1cf5ec033674a4e3584e120ef21a157064e1f88be45593bc8175b5789c3e942704eb7aa09dac0f49cbe0ecc2c07fb5835b1e945c3c6387fa660c6b7907c1)
(k 7 11 0x4a2bc823790ff0f647160e0c82e7b4509cde038b8e85f202165688a03bd87832048e8df61f3457916cbe69401fecaf20e09e0c1fc1846f20e012b61d97cec835d9b798296b4f72ccac3e940f55cec276b0caf20e00557e9fb97d98c54f7d51a4e6270ff830b6f7c1)))))
(br 126
(br 112
(k 8 11 0x2a5ca407db852e3a6888d7ab0fce0c049c55b384b1d02809eab80ecb8d208f193a683fd903dc9e0c1d068573f36c84d3fb67ab31c1da54b3d19134090d0be443906bf8e5ee0d0f0023fa1c63fabe3a07f57c14038fe97ac84dc70ea58b82fb5d5c2fad8b81a49cfcd372c2c1ac010b109f98e327674d1ac6917d349e0d64109acf506318635fc9008d7369a9631c6c9f83f18d9590fd9e6c39c785f2469c79960b17ce9434d72dc9a1ea69bb0249a6a2dd7cca5c75f570f15)
(k 8 16 0xb160b0195f0fd2109c247e3981f23283f30ff3d99274d0be1fa09d7c2f84b7b858090ff0704c87ab8a80f90fd1966455e3ea93a6e084e0355c245f3f305de0049f4c6719c3f52c1bed7d2c0296667044385337d93e09f9f785e02e0e990e4b670b4d17c0956b269f9e9b64eebe6a2688abe9626c389a209bc05dd0702a27e3f180f705dd270450d0902abe0878b8014103c0219537245c4b00b2454be4065649e5e0b86a821d92cca323a144965904eb24b45190979))
(br 91
(br 125
(k 8 15 0x12cbe42e0e3d97b2325ac8f602f055c142849a3de1ef012cf7bd23ae6cf0d7e87ee6c0b57041ef2f909a167b92060c94b030c9351d34c3fb0e8ff440decf5ac0bd7b2464f581a05072f51c24205f8c07414ffef324c92b00d8c4218d5e0c178b9a6060fca57916c62bf4cc6d611a6948e57781a6c41c91ac5ea0f6064bca0d4524bdeae7a34cd38fb570f40d57dfd06a05571c3c75e5ea0f58d0602996179cd83f63e30307efd90f014592f912c0a591705c513505d2c745911edc5e01efe0e3f81fa04bf9a6cacd8c70f2cab87a0fc90373)
(br 119
(k 6 8 0x11cab00ade0e011703c011ed58196e399921f966386944be40e878a403bb887b70d50fd601e8b580635253d7b)
(br 185
(k 7 10 0xae03e94be4451f8b23e62e0fd646757002b20057d2c2fbf9b06ac5c0c07a68c63748c6951096d22e3e64d82f3d21c8d5c0c940f269a204607a2ff27fe1a8c6ae22cd74474af18d352dadec01efc9a01ea2deafafb1bc4daf1f37b07f6f6170089a5f570305)
(k 8 11 0x259a83a010835f4b6703063ad770bcc7f950bd794145b1101cc6178d7949403008870307076544569807a2b6d6f60957e2f61ecde63ab804140057d2c0dbec3d8015f510502fe5ab16e015f4b038f32ac257b2acf628cab789a3dad87b2f079b00a78b8068497c9560607f77092f95120c451166d6c1fcbe5dcd617c0c6a1a8255c12f1c25bd365412a9b6f423d2283809451fd064d2f9af1773))))
(br 111
(br 179
(k 7 11 0x2cd1591156e1178c3f4691aebe6b75705ebe7361152f8c2c5c11cafde2a1aae6ef33a68ce6563838b878021143c0d0b1703f41643f78d34bf6383846050469ee3fe2f0bc10161a5903830a22cb2db844b71902c2fdbfc86564234b4579)
(k 8 15 0x9a2107802a2018ef2c81878a8f622ab80457bb807d73bc1803c3bd9368af232038be403ebc19ac0b869642bf781878aec8016c89e646970d10f4a9703957cde475bc1d571ac048dec01510eef610ede22abd2bc8c8b215c0f447b41b58061e2a1143c1a7b00c0f3d83b7825aff184b5f5f3134351d01ca81e6c06a287406a297e83a458f306a96511f35700af6014bd50e1f5e2eca288542b9b8e859078a81801c7ee0c0d4d0b02fcda2a6a582a00f2aad0d450f1705c2c8a83f34d179b05b0f8303d34eeae0b2a21fa07a689e1521af2f973))
(br 156
(br 81
(k 8 15 0xeeff21ecbc05a38693697c601eacbec6b9fc8014b2fb0735fd2ac967e635a7eeb8bcf8cab69bf903a1387a9fc9a25f63bb4cf98182fd58287582d5a59ec03a84ab27359fc802c5c449c736be307a9fa210bc2da40d3416e94a419da55c05410300f90503e6fdf4c0a47cc14fccee3f0a5ec2f2880e5f6ce2e1e1dc3c7a2905c9e07e82b997c852192093c29209189e9605c63a5290aec61ec8c5e0e07b833c77f23441c57639f33d0d67a11270379)
(br 71
(k 7 12 0x52c2d5607c99c8a1e08afe228f45c821ef61043c57732f90823a4f7900aca250174e17a79f7984e50abc7985f98f15cbfbc272dd1cce4d8e91e27649fba7885c80a5972b7ab0bc960d27e84123068d9072f0f53f9027b78f179ec054c6b68f5fb0d0aebe0ad29ad2f8c006ad04bef5c2f26d2c1a0374c5e7f203fabe97c6055a38063ccf7bc07732fb1703)
(k 7 12 0x7b12252d3bd8685900829a769a2bd9187b0102af63a9603f3ab5700a6826abb4bd82643d3459c1570097c8289e20a382a96006afaeea6d1c649ef22949c960a81ee4eb205484270ac7984e15ef3f705403db9381927164162b920c94d3f3159b4f11c6688bd5cf43fa230449c2116e967a2f915d700f7e004940f1603fa4a15efa529038f)))
(k 6 11 0x1900caf8476eca07a7eede2b3104334a4a6e3a09504be41385f2ca3a2540eca039044efe8e0641c95e452c3864190ce8e2fb15cbe7e5fc6b1ae3c42720bfe9819a55f03))))))
(br 156
(br 194
(br 147
(k 6 9 0x72d4030dbf701ad2116f708ad65580300c356e2f64649d01d423a2ac8c0d040cc1a475709063470d190deab470fc5c092ad1d5c82067a04246220f6ac0f9110301f36e111d27)
(k 8 13 0x1d0781d013d002d60f132ce9b3a075042a5f200f0a067b1e841d73997c8821e658014dada39d2062445b0d035d01e0e018f47b4100cbe2a19936bee9175b236f74508c0791a08fd40113c28af88c049c11b741c028a11b744ec9043ed2301419d00407724544e45812027eab6178271572af981a0e2463c150d01034130ff004fdc2791234d1144e411fa878621f104e19470d0362c12c0557da08e32021a7ee06bd76ff0fd1ac6b110ff913d031f735c4597c80887f91a6b99ac0313b16823f50f3b))
(br 178
(k 8 11 0x54858c9d3b00d03bf0fb0ab65bf0701b0e83b4b1180dfce82d949943d47f4d096651d076a24508c0676fd3df740ffcca421fe09d943f412e74ca1ea1b2f20ca1ea5fe0d9d4b4f70fb5f06c87ab4bc83fc0fd03f5bfcfe16ca4ca00d2c2f12ae7ec34f43d43ec0112d3ee0618c04be46318c8421070c4ee7413b4bc82a559ecfd842010ec342979027537314d8c313b9d4f7bf47076071bb3a9a361ec126601b64730278f14dd5216913eacbc055a4ec29988a6e6364c4ec3ec2180b740049c2f3a155f4d4b99)
(br 186
(k 7 12 0x3d729da01868463a2f650348b1b9d01b3bba09a5ede61cb563f2f03990991f5364057e4992ff364ff60ab440f630f233b23f62943d41fed227cbcc469fbb50d1321e0a8e10e7422ed5333a760cb161e0656411c58e88b43019d530322f11da8829e047176a3af32e1563f5b56b0ecf6b613207567b3d0a5039914283161e03da4691ed58466c833b5291b8b7925)
(k 7 12 0xc7da31827ba3e3160121aba0681eaca25dda506c1b7909abf321e84d29014f54c09d651c9d06a5bc87d84d971ac1e476b6638b6f52523b51b2766cbc87b5f8046ac0c9c3d5e43c949cc02a89d97c87d87309ea2765f20d22e516c94bcc58053d8276921196ae65340ec962d7e076622db49482dafc5b997c84e01ad403ed027ba3e252f24d23d5))))
(br 157
(br 178
(br 109
(k 5 7 0x13a760ca1f63b0b1ae173d21531b2823f504263653d77)
(br 100
(k 6 9 0x7b3b3102e4d109e821a09e8fd794240683ec791ddf937ac09b98a54dfc0fdb986e384dcc410e88dd4c3ec02c7edcd34108fd98ddd9431a78a4c9419d)
(k 8 13 0x86f60b86aee963a3852c864d1d9dd64188b87f172688424410c45d5e1745d446c934422e20bb848e82a042bfa57a185f5c25141ecc5455e12c5c9a3dbb8487b4305c9a770945384f24d1d9dd66d4344b26882763f3029ad85a6805b9ebb643ef94114ed6c70b9b643edfc1504573153f3004b9835093d0fb0e67e29a96365be4a614d6d342c104f4242a43ca0354325a2b9b8439a5887aca6fe3f60430a14c8545cc730a6e61205d4c75fc0da0ce8e173154f733)))
(br 194
(k 8 16 0xb6d20f3c804cae0c3c049fec2fd5129b84a56d2234854c188741325371664a560bcc854cf45c2109a261203ef5c132197026420f29a2612fe208ad1d70b9e592d235f1c26c95304ca29ff04c4f76a83e67ed343e8416c7fec99f0d7090f94d6904d0513087254cf418c3ef5c1e0ebceca08084df2432404dc3d2ba2ebb4827fd09923f266132688a2b830f150128b9bb48761e64a99fa8420122a1f605e67e6464131c55375c2b132264529a687853514f0fcc35d4cfcd3437117665706211773)
(br 114
(br 218
(k 8 14 0x3f50043fc2425809581d1b8b03cb1a7b80716662689656027efda0561e11bfdb481fa9df79749f0fd0e666288e84ab2360a87ea3e6061643e618d3cc2667a6033f700cf3cfbc51732ffd302e36feff7163e22583ba507da7b87653010473e19af85f11cf818766fd12831039fd38b04a660a8080c650ec9565a6643d8e8eeb20112c0a99bdc7a8362093e2b1ea3ea1d86c4d4b1367fb431c6ccc9e0a808d3470ec9564bfed40f6662a5d05133570a26636823ee0a41f973512bc7331175307eb4a209186c87d83716e629513b05)
(br 226
(k 7 13 0x1162b0ace50d8bc5a67c3987e82ba19f4d0ec5ea1342ff068bc49adeb3fca31c6cb20541533ed09b421e84868e817be94164a4cc3b0fd58ddc18d7fa6208a4053b1b8b0ac8b3ed24a0f43b6f50fd7bce61fa10c153457852dfed97b0025fe059fc1004a9914f2964fd988a5fedee27e949f3f927d7cbc49a1e8791d22f78e1d9730fd0d0fb)
(br 250
(k 7 13 0x2b1ca071600b3e7a4d09a3a29808534d052f30f23a450250f413645415054353dccc02056318c03254f83d53218ba510d1608ae6c605e7c79298e9147ec5722852731d0a4e7a2d93b82b3c8eb1c58ee021a1dc7dc57e8a98287d811818f987a1e8fc8ced90fb23d47b03137b53dc08e9dda07166605d4c040ae06410f1f719cafd1530599)
(br 234
(k 7 10 0x1dc581d8e8fd8ac18d042a423b4f70ac423b3bc58681967fda43bb74063420b28a53dc0f3caaec63187663b3161a1f61e82a9ee1d94c0408594742a0829e63a362f9150605c461e1207161e41e01cf8485d03156999)
(k 7 12 0x11622c3edfec0c642e605dcc4515d94f71cdb20bbb85d1d638b0c63f617993e12156946851630c63b421d9fa8c607ec8aa7b818e8475047ea4f8ac5d28681737516a2593d87d80af7974144cc6d047dc3f5530fd4ee94149f1cd344fc7a8661f50ccbfc0a3fa004bfc0b82014cc2f7091b5f059691fd22c0a363e24da3d4151fd01705744fe08159f5f04f39f969049787ea73af30399)))))
(br 218
(k 8 11 0x7b0980d84ac86e09a9a7a8826523f50d215878d29aca269484d579580fb0bfd3dd1d5e6e459fc9a0fb15e2642a6e62e0664b372eac8145915d7c8e062a108ac5d0f0635e9a18c1eca266ec078ffd0842b562eca880109b2bda08109b935a409a7e9bd4ba1e2a35c8b336904a66760af33050f4d0152dc7e43cccb7319f290def164aaf8332f8df31f19d8b4713a3f74b136d40b5e10acc02a58e1052105305130f4d997323)
(br 226
(k 8 11 0xa96be2b3b03d1b8b3b8ac29792525c960155c7ea760be2e623f5530a5e43ec7315e1a398f993d2c7359194761a4ac940bfd2c0987310fbd909e8e3b07a0a8e862531a21cb87d87a1ebb8b35969258b370730fd651d8c5734d06915af23cf8095f9758760a4ff283b0518d3ecb0f4a149cc015cc3f5341493f5bd429178937967e6409afcbb40c69614acc584b57e99cfb48c6eedea134769bc5b488b3d77872523)
(k 7 10 0x32b489f025bd4ba1b2a01521e54386df804c5f68638b1f12500cbadd0c643da0977425871f131c1dc0575babf2eb234ee9fe50da50a4216310e7c1d988b2d24e97e453e50107d4d36fb0f887a9fa4eb4ddbca66dea1486683ba07a1e423b5d99))))))
(br 132
(k 8 13 0x38796a827a15054071702d05cc43cc80b82ee8954f709e657c26cc91ea81e07e593411cc8879997210705e230834f0f323252c35c9c8c0434670b82e0b99d4482de1064ebe020a16ba015138091ea8112704cada7b9380858417303d4c374fc8477335c280fbb4b85829b5dfbfedb8821b845bf1cb5bb78454fdd3646e13ad8090855a9eea5c29da85a68850dd6d046c1d0c0580e0b5304397a79e9b8b876031531)
(br 112
(k 7 12 0x372adbd50e0b88e2a2697d2c1713d589a4387873b94b5591ea8270c4f67c1515c0a8f98440a125ee0b8122a1a1e6a02b16238292e02a663f60ac5cc814bdc04a38687802a3a5cf40f45c2a121f3e0afdb2e0f5163f797082273d25c3ead50f991303d977333ab07)
(br 107
(k 8 13 0x4938093983b79a2809e7cd754128ffdcc4e16561ae865d0b01cba2648d15bcc7311b54ac0718b66629798580e0136ab6009175c2c9c0260b8a16e6a69a17c47aa00bbaa20e02dcc0d2e8249c0e03b79a28026421eeca1f22e825154c4c9bf4d413823c602af99aea80509128595878ca110669e7a07ec840387d87fe162291a9e602cad1a3e642caa6097ab073d0f01c3164809c5071d114abbf302af578e140d0f7c522cb622452fd02cb3230c9b30b0d1f3877337)
(k 7 9 0x29f1ac2c6400828a80b0502c04095d004ba02c3425149c0767fe32e60fcc0400848029aba4e00e1e121c27a623232405042b848c93ff1973371d04faa0c9d914073984551270f032872f1185fe64da845470d07371b)))))))
(br 171
(br 157
(br 154
(br 193
(k 7 13 0x52994a52f3472949403f48b2f1095173094015109412c58858a4504bca1f420781e1facb4a9741014090280544438240aa23f2008bfe91fe87c7b04a88123f21fc340bce3cc343f5947457076fc16958420874d2e17f0032087dc743f5942b096df6038b253d)
(br 144
(k 7 10 0x19d0c0285f919084a8b98cf4712c9419aa24212e60d484354b3d1f2ace63d01ba595c689ee62cf2d0c0ea583a1e12ca2e3281e8ea7f8091d650f03a861e869823f9014137e0d512141)
(k 7 11 0x823d094ad9e67d080f3d00e86978925840f73eb425b087a8242fe8e5b83ea15591a1e87b7a382e3aca1869430b79e803d2ecd945c97241c3363f2c273084e603f5cc2f09f65e2bf228a4b0a39798078edf85f6090303cd53545c0db30bec0c1fb9e8efe0e62e46b0b786ab48ec3d5c142b03f44907ed9c680300c740ae21799643f43c0bb7e91a1fa4fb01daf14b2f51667bca91376595)))
(br 114
(br 137
(k 5 8 0x973412e68043f41d004670de6a88028d1da1c584b3e0b814649ff9cc2b171d0f)
(k 8 12 0x12e132358c2399805cd5eac8cd10a984d7802e6a88740958d4415928ec7415b48ec1fbb192b39eab82cd7a18c71a0cfaf5133e5d1c8b67c488da13192a4802512dfa035e108423a891923aca76004fdc31da863b53300d2929e8f88d09e27e239eab48517119e429207b292d0807d8be571aca62045cf34c49e80a084fc6252400b7e8ff47123113aa08685c54d96bc5c4507c465107e347426094ca3b92086091d6519e3a0cc74a20a435e0371266510cfba9e0310c7a3d83694465fb055eabd1ea88e83b51056341))
(br 178
(k 8 13 0x188f90674531b8e73a1c4c4c712ca275bec3f531007d87c8ea75bf7741fac4af863dd410c4319d97041436318a39d92a4312ac33a31bf80dc485d249531b08fd40408e76542301fa3712c68221c877e125fd1c4a959cc2180a1d06765e3405c3e59c32a48e7b2b204809431f013c20ac5109cd651707ec7f29703a664ec38050c870bc5fc1d6508d6fd9525dfe74350484412549ee66196340971871051239bfe7878231945c1b9786e46e69e13abaf)
(br 210
(k 8 12 0xaf00594578d843bf978908204d047c41347fa2c09a08f8b79804cf67ec3cb32f1cf1b250c4823049e031a03cfd482609829e024a2f8336ff144df61fc3cccbdc6ebc1400aca2e0ca1205b3618d0031a8297003c7ccdd9424558f8c483607a377fc1450484cc16bc41092651e80d9882208989e03421645c835e4a46578178d03f1a82af65021f95048443879cc313765af0903317980c687ea1fa80f1703cf6fe5beccf0799e7e26536636841d33af050d)
(br 218
(k 7 9 0x112cf1707963611faa89282619a566e67a48b81fd8b8f80a29a7a8b98050f3f5af01e456fd0cf4f5612250401654631e28e760268342014f245a4b094a134163251044127c249f55afcda827a8b9907b44105af23)
(k 8 11 0x234345e603d5a52a002cd6f5af2b650ca822761ebc89ed2bc18e267d426823e22753ea8207cb89d8d470da522c8bed13f4a8b2fd16ff62febdbcc7c494410c646cfaa09f988b8d890921fa31c592e783d631fa8628d00c3f5bb2792a3802d5e7832a78a213b26f5e04b9a9619d65ec0ca6e963e188ba7cb834a2d2a8e5e60ee5415d7f2a1ce6ca23861010cb3ea831a106765c4f9e906be948d0832e20c68418d1065cfce773c1273c3cc33e1ecc0434d29da575e628ca56014f62c0fdc583f4611f9a5632523b5))))))
(br 154
(br 145
(k 8 13 0x5f5e3e7b0195a2f0e84e4a961382812a8a580c7b29308c9611c2e61f22900507cb090edcf61f65170f12a76210eca56303c4e0cb1bfa384e09f7e0e5e1d81f3607138eb28d234938f6036325790e213bfa380613d9884e2d61380727430583052de1dacca50bca8094a17c90323a5b8bd78c900a4a3c8f030b3bf072f324193087ebc57a58c2469e6030013a6de94663c7594006b45c1da78022ec2d60188de92898a2e5e02f4230d9e4abd2c45838614faf232537)
(k 6 10 0x318c6257b011909a9388d3b0398c0c83807e868cb180d431a93bfa38426309052462714a6fb0fd632545))
(k 5 8 0x18c0646c627625451aa0108e543cb0b1a38489da3b34f24e0dc37d52f33ca2012325ab)))
(br 187
(br 154
(k 8 15 0x67e24c682402e08ca9a0760b821a8bc0c02e082a067e7de02823a50bedf60a594d0c20b820bc97de07b208b422a1a4cca4638fc87c03ad3d6714a2c999ae98ca3d8676920999498e0915024966c82b0adab8031510774248a865870481585bc049192c049192cc1351d3061c30a68269fbd2e0828654d08c230f708c162c04b28ec834a06aec60182e1ba380cbc34b78ceb2154b054758e8f9ae487e05ded825211b05040501d4b17c17bcff411cbdc5e0a1e62315046821509af)
(br 114
(k 8 13 0x17334f22c74458eb883c97b92c446080d5c0ef7e48c101abb1999fbf681fa8821fa0303a1e618e97bc6e2f540302f72b113482ed511c58db880fd0176ecfd8dc5b881987ae985bfd8a204c3f407160fd56444fdc7c4e308c068215f4db21da58aea21f87d647ecbf082be36475c46c0cd07540e2c19cfd5643bd9c24713303699905da62cb381b1faf78487ea32766cc3f5170ce1e664f787b8f8031656d5c0fb78883ba11504fca12c8b8d8411f9f7b6724cc03f43ea36e2279e02e24a8f7b384111636e3de120edefc15710428a0ea8df257711b3305)
(br 194
(k 7 12 0xaf4f232589e0497e9bd824b8182a054cc9b1f970dd3687514b3f7ed05987991b885e0315e1e6461ea0fd40e2c6081d0b879e991bfd882030075609c5d3b7401d3cb803ab009a7fd99b80e2c1300d2432d99b8fd979fb8f88032f13a03572cc4c8f3c67082c63f5579987eac209ad2a23f19d044c1fa998ae261fa8a226c2761444c9daf7105)
(br 98
(k 8 13 0x1160fd8ac054749ec717da13f4a00c4cd9638b0f32fc5631c5bfd80fe2c7ed66265fd7b798f8826695583ea17d87fa6df61ea7c523e24fd00aa8904aefcf94cc3313c3fdea57898798d33309eecc824b656e2c5b0fd0131f93f598269fa098798131bdd99cf0613f991245bd31b87c512089a7e84ec5cc8279f5e200b5e2a410f805512089805630144d843cc13dd8c8b130509a279f0e1074c260ae0ac61e54487411361ddd50ce01e98d3339957105b267015bba6a100addd3991b132921504d78876100b6e7b4103cd0e2b8280ade2b6cca544165bcc7c53205af1371)
(k 7 10 0x1305913c1050c33a9600a82c2185ecd360a08a2d71b3aa760a6625d443fa870fe5ee0a26361b82e17e2d123e2990ef3d1c718a82e0de1c4d84fc4f17cd9c18c1426c2763184de4130135f98b6f337512f)))))
(br 183
(br 194
(k 7 11 0x26f94ac0ace82e07163898cab2b21c25a798c6ab25d981c59fbf68d20e3a6465985fde06560bc0c3f50f58b00f52b7100e2dfec1107ea07167ee3e203f50f545b88e93c141d04179a505e60f5d90aebb186bb1a2b48c99d0ec920618d3fc25a7fd99bc58b64ff2bc4b13d906b4a035a54b3d24a7f8af2789fb83f6f72f70bc5f67bcd97083cd08a8039f3d5be52bb5)
(br 154
(k 6 10 0x33d580052ccc5c01a58fa48c62108266278fd58de1700eb781ab99817438fd82e9fa0043f4d4f23e967a3180bb781c58018b1f01d038b3329)
(br 114
(k 7 10 0x248fdc1b17a933a61a47e57dc40a50abe36388710f53bc3f57f4e2c28821993f33132423e036e316521d80242249c62cfd56405f8f5ebb5768fe84dd997e656a3696028d2f7da9d89b0fd0fd44b8f57281fa8fea3c361fa1c34a7a4103efb52b9f)
(k 8 12 0x248498dbf0158d00c5d2d56564b92c975900513d3124f2360489e266ea316056c716158c716af14385631c5bfd8f883d2b0a49fae56f510427bb320a4c63c9e8ad7e49915f68692927cf425b843f5b5f90b637dbca1495e7a012ed378b63012bf20df695a7eb7a8ab1a67e940109c5c3da918055f20c592652d24cc26165bd6e6e8d87a12276640f8d7b7a95f0e3e0a564054b132371))))
(br 199
(br 185
(k 8 13 0x3e218694bcc5f99a28031327406e52bc261e62080774ce640bc5a6401c59bc51b760bccc6179d98130f399bb22918294cd7c9f2ff81cc8b25ff1175fa52cc99dd81f54f54535b507b5905c0d1c6689a890e0293226a20980d0e8204f7430bb6d5334b7667cd828bd99a2918797b0096410a2e6422d7ec6d14ccbfe6baa002c24c9984c6c9630a643087ae282819c59856c37fa2cccc332462644c37f8071732666ae215e8a608637bd910a2e64cc636175)
(k 7 11 0x1a5964547ea3d96402c2389bcc15759b0ea2e00586ec1fa8b8eac23e25e6308d4161c4fd44da12d8156f0b275f79a8bd9da8c2ea566b831a899a08fd4132c804960a2131b1f10501405b52f325d4630012657d47e4fc63513f30567fae46c27626456264c81626921afca1218ccd8a18cce67644c99a48a98a2b6183))
(br 203
(br 185
(k 7 11 0x751d5ec1c4fc44ff8b4b3096a9a1ec5961c522e7d980824637168a18634bf1a9662cbcd6ca5179b14c57b308b5e10cd162d8c0977e037507c4451f08b7e666a35f44032c8f86f7b25999848c3cc07c0dd48d6a8a34a4b35ef0e2460cc3fbf9acdc5fec6d7e9ddd99)
(k 8 11 0x389e48b158b8162b4686399158a9999a0fda6d4407ee2d3f48b876513c047c0157f54405279f8234f016112c2299821131153266a221c4c66f68212e6428ace29fa862ac8fd863510439e4cc5ac87b9329d0e36b8a2fddf33174a0d4bdc3f58b1929e35590bdc5297b90bd835b53aa5c68f8c61ee1c8b051f11ba02f7accc8638704d671408c3cc5e269ec27602f1cf7146ac8c2058763e2bb1f076b202d666c7ec2f105e23e613b027668b0b712f32d4a10fd0b2231ada9d4b30bd92b11))
(k 7 9 0x184bde64ec2be47b173252074a58c3d0ac37320a5ecc226194a43f15208411d6163d70c68221cae1b208eb0831bd875048eb0b283fd11858cf4444c914f49a03b8b3559cf0418b7b4f8411d6163295b))))))))))
(br 179
(br 163
(br 177
(br 166
(br 200
(k 6 11 0x8c350a8141b1a8481d83d563a7e092301fcb108fc742a05a2b261206fe33c3c594011587e760767c582091f8053b008db387e0703b193fd010339)
(br 212
(k 8 12 0x329194474067e1298433eb84a060e32046074251558643dc0e848250f32818c2097141c097141e3fc0e9f99fea846425ab1f01c561241c163a8fccae3fc231f887e40f12e88f5cae510ea123283a9ce28498a4a9f23e5f601217b633d3dd43ae787c875cf19cea161d49232567e67fa2e9d4751947f054e8ea4a56de200ce45bcf00319212b1f7a1010231ced88f2508c25d73c230239f50fab798212ea5603a06023f91858159fbf86bd0959241f4e8eb820e81e29280375390715)
(k 8 11 0xecd20064aeb9e629a42549070779e10892fe0e0027fbba0ed5c60aec78ccabce67c2a855538185553819fbf8382a02856847f3fd230ec1e6334245410c7f83f3c101674ff405d4ac031d80084b48dfa078cfe9421fb8a0fe78b1e739e07880f1691426a59878e2e7cf801b04ff48c1288f04dfa6a3053a02ea015844ec7e814d9c7e08064dba8347f404e4af6c2f50078a0a6d928a10ff01fe7617da87143ccc207f8b3d53143fc3d462d9ed809c82a124253eedfe1fea84761582dbfd8e9d9f803071a48c557ec0e808bdc01024540f8c0ed3c940f92818b6211dab7f0b)))
(br 151
(br 109
(k 7 12 0x469c82c656291862cfee8399f5f3b155aa0f10ac0f3390e67dc9f2348ec1f9eb95ab86b8798fb8ccf81826b7ce86f51df48e81e20eb7a8b9030e8fb8c89a0611ff01edde935bc44d024093f81e3aedf60693e067fbb61c8f4adffc76aeba6cb5c185bf48c1e2ca6b81e2caff6194e4d21c8caae19d7067153e43950c68d9570395f5d619d01672653d37)
(k 7 13 0xc23a3b07b805d09a81acfaf9d89e46279b8959f0d963df37031fc70a21228ac8075748e84a21ee03e0401c77bc6a0327cf9d823350466e1201ce41602b810f303e28591d31bfdafd80b4081e6733edfe03cce403c7c0a7c818f9f80f303cc1230afc9e287e207577bcf44f9c82c2b0e5423ee0e50c56be6e06e1a720b02c3c4c507031f19))
(br 131
(br 109
(k 7 11 0x205740491816ebd3af8092367c101401d9fbc246c71c79bc028e411ae878c7ab28576710cde748267d766c1ba725eaba963a025741bae8818ff05d50bac54deb9fc1a2357774e45d1752afe0293607c8a475775c3c42886f16f1184b397a095d079d)
(k 7 11 0x35c7e26b8eb3815cf98e8074f67ab036514906c9ece320563a9e00ece1d4fab07464038753c38c239b1d090a23a9e7e01656be5d338ce29fd80387f4147415a69fd80fde0c81cdc01c74140c829fd8190535ccec53fef253b03a0da1cb21b86d363a7e1219cbade578de5e3905f7e16289541eac2eb785d8d9b17447563a9e09b1f1c1590bade9e2e8369b5f1d191f))
(br 126
(br 201
(k 6 8 0x1f87b83a1d58a0e3d0f71643a02320083cc8d04e080e0901e040c350d5367e03ce3c0401191d1f)
(br 211
(k 7 11 0x158bd41f33faa6a83fcdc00c7802ae638cc4846ac87e89915d955800918da6bab3e9a0e854012c83a9614d58fde81d07406b200fb838cace0877bc540e81a6c260e808f9f82a1918b829207c752c150370d57019f09)
(k 8 12 0x7c2315095900a8fd85c6819048fc2e7c140eadf8e3e9e5e93e9a099d1aa0485cf89f39059b818d50584804858681646750fe1675af19f101216810e41e8fd85c68d53505cfcc8ab810e4171a15c6baa1c85cfcd8e83f85ba839430586fd1fabbd03a2a01ee017f490062a193913c01151738233df4227cec33d200902063e7e017b87b9f8f8543c1500899491ccbabfc01a7a8037f2f73f9f0907)))
(br 186
(br 101
(k 8 12 0x9f4e35cac4f0d874e47dc62c498b02390ff10203cc5fa7fb362625c9f726124f23009871680b9b1546437ab4fc10db359c24dbc9e7820b7043a668a848638598e5a860f3334240417e08742f4709554075bd72c128632ea4a8d52dd71aa921e2ce7cac15a54164db7f9f80b0926ba8160dd98165fb0b5bfcfc3c5fc7506fda75973919e0b7f05ee2d75bf250b48e1c8b395b90b43fcdc4711825a755d58103)
(k 7 10 0xe4aa05c7b87f80f700aad3956010046fcd152307267918152d2fc10a21ee36ce07dc651e637c64ac2c8c808de2a060b59c289f864167f60181b51670f70499f00cb41bcfebab808060351cce2324c0e7c33acb345fc98187801c1046df9a0f40f9937f030b1509))
(k 8 11 0x254fafeabafc109f98f58a163a8dc75d509fc1c74485875a15f93e370baf12f501d6583c168ed0e38f8ce5901bc6cb2c8180feb1bc8f34564c6ae08011f1b03f825fb0b0050ee38597b81ee38e89f05e080abf782ac7016495f0160ace7a32005241c86c940103cc2c3c59c009281835cf2fc03930798d4bf390ff823f81859292e0a9688c720e59a8604aaa39a703e382032fb30b372b13))))))
(br 127
(br 125
(br 181
(k 7 10 0x3210c64120eb789b89a1a82c940f9491541207c816de9603c53fcdf6f19370023a193b5f1245713fc94132607c9bd8c8f1d149181f209a1e23fe52190460261ab87c12de0608d0a5fe43d5129a86258f8193737f542d0704d6f94b0bad003766f0967)
(k 8 12 0x11d17c66b433d6800bac5d80c7b382f8f218cd6cfaeb83ad6b2802e6eb52c05a889c98f8020bf59526a2009866a3a6235c9403d3fc94079f9cf8485feb857437a0f9293ebd09c30376a969780167018c525370964a7a160f8964a4d75ad0126e0486f1f4b0f4d57c378f818099715c097f15cfccd48cc58c0025f63e1af7ece01c98ec392bbdc32751f203c4d5bec0d64c8c6f03bd0473e13e7e64d490f15f3129))
(k 7 12 0x5e3e4bb14568602d576c618e9a8df3fb30d3fc250553fd0ff0b2130cec07eef7cdc7c426c68175a1a82c946f03c56421a7fec82c8f18ef9b8b61e8161e24230c94c34690d9a485b09a1e37ea7f661a7f80f1a5137544b0b215307c1f2750cbd59276be1646cc355036b2078a58811f084c43404070ecdc7f224cc61d87be0601e2df6862b7142f2b551a83e07c3d66c0dcbc7d5a5681df67))
(br 132
(br 125
(k 8 11 0x1570c8e0cb5ddd431915ace15b1e568cdcae88d2c1dfc6da7188ae90c05edbde5c97c457411978290f15f314b0321fa930784d0567e73fc62387b684ac87618859235d290aaba090df23ad2e9f9f186dad1b51fa11f1aead8628fd07e853be7a04d295d9f07253863a020e99cde2c874e337d7ef5c49ea88986df5a03febb5727d863ade621c71eb20bf3ea328f1d1d42693f4478c0e8fed7e463aff1d081ed22ae1abae86f0f38d8607cd5c461ec601ffe38f596d0903)
(br 145
(k 8 10 0xb633ae03747393f32f40f260cadb089a6f0675c0cebd6853190280e9ec22b4dc250dd74e45d07ef3d2b42e8c908ad19e9014038cd78529c8ca3b082e8ceb8074f025394719613fb0058960d684f8f03a32ba2781584e433a783a320fde7604fd5b1e82d9bd6ae86ead13f41755848c0e8be4686a182bd7575d0bab6129e8ce21aeee8815d0d61390ae19ad10c27c775d5d743b174a41d17abb8a0ff554ed6c28aa8ba7233e086e5d6f3d610701)
(br 153
(k 7 11 0x85fd903cc8474644f12d9c0ef783a893b0423a223200f35f00f1213f3cb4319023beae02ba04d0f35701310ce9e2882b7d5f7089f7a19dd5347423a780787193387096d3c32ea01d3407bd411def01ea2670473e0dc641f9afaa7ba8e9d80433fb4d03e2beaef5f751d191161)
(br 169
(k 6 9 0x3d08856072b42e8e909e82687e875640f14b10c8d1741fbc8444642b51d4410baab42e78d0c211d5d1901)
(br 109
(k 6 9 0xbf4df5a0757d8413e41403ce969d5a1aea035d41e2be862b874c338d640c0f14b05fe3b5f435d)
(br 61
(k 7 10 0x3958cedfb3d0cf7221baf1830c98ff8ea186ed6c5ce2c9f1c387503bfabffc3a9597e80ee127d4deafea1f31ff1265fa3a80f2653c6b22b88e421d842ffe01ce92cbac99fd87559042ebb79fefea01d3fc42520c2720f15f184dd43751f31d)
(k 7 12 0xb92fa6d9c03564e46181853210e4ec3eed9599fd0f3136bb59061bb4dac87989b67e35b1e861086ea308f883e6b35f61643ce3ed3fcc33b0732e3fb55b263750eac244a1a3908e81e610dd443b9e330c0c61f1c3830bfadd8219597ecd9363fe308eace3fa94d6c4bcdc9f186e6f07c50cb95d0f359012b2d90ad7589c318a49ad927b23775611d3fb)))))))
(br 162
(br 153
(br 181
(k 8 11 0xe8b59c00c3c243a0eb385bdf015700ef7848091d5d0b0741d090befa6296409741e8198ef8020beea5ee3a863203c07849b868261e62063f4811756c3cc04cf092370f0d00f7d37df25819124489616493fd01a010b77ff76128e03cc02a67501d09681e0b22436019d41dbfc2d0021a2d1ff2242d4d634f90dc75135bd67cc04f0a85bc42b8643fc4d1fb933d0ea072e81286162d0423f6971a3a3e1d4640f9b39685d090dd1c5a064bd4be0721eae3448ca68bb5b09751d61)
(br 151
(k 7 11 0x9e2593e3f47c1f0f294f41f0853fe021e607c3cc278fc99187a0f864746f9ea78ca026e009ef351d09e7a1ee1515c1e61d015d0048aa387b7c5a36f7c5a9a0d232021181eae2a24d5eebf607b7f82d3f0faa7c8fcf8639f00747150f3703)
(br 131
(k 6 9 0x6799751d0ce9e03cc0f393672d1040f751def13c147043a9e7a1ee0d8ea9602c35041eba905360ffb7a78ba27ca3449a79eba8230f5ded71b4f508e3fe0975411d1f)
(br 126
(k 7 10 0xfe080c2587a3225ab8f8e9be06858086d4b6f80212e3c742f5c07e260d9bae58d73fa8e8010ff6d0d0b07803cc0684ff7c1c0c8e8321ee0e864040f301843a277f053c05a7984b4f34dc785fa14d8c8e8a10f30971e191d011f21)
(k 7 12 0x1969fe8f8466d01448460148f042c17b5d9c1ee15003050f30102d6705a1fe820f73d16c041c68e1e2d031509007a7bae088221ba8e83907ef81807fdbdd53c1e6025d474bc030920bed13dd72c8707987544864603a120753c405d44611cb4751d4101fa4878b69424d243cdc0c344103a82020a50d5f947030de682032d1b1f07)))))
(br 169
(br 126
(k 7 10 0x3a161a02009030129a631d9f0120635cfcc4b0f91d0b01570220e0104321bff3d0160067e040f8c3f32ec84746400e1612b20b73e2d857d73f30b010370b09590d03fcbe30038584ace0996a127c1e12ae06023aa521f8110b4fde317a3f0b2fb27d7a3fa11d15)
(k 7 11 0x1bc68718cba8dc1b674d0cf4a006fa0ab3c98c51d757f0670f70a75703159327cde040ca68211f70b03c166e221205a9a05fb6164205bda3993076705a0e820459c6c1f8580a021685a222a0626074540e8a8a54d07f23a3d0bdb00fee9f8d643a2b26061344401096b2010d0265e1e84818064b1d153731))
(br 129
(br 181
(br 101
(k 7 11 0x590c26e3a2c9a84c1f4ff3e21601df4dc0c2d01a02b60f186063a0e84c079b0d640ebdd7ec1020e071fa44ad84201c9912b61e6164029209a98dbcf0041e27a8e8581afd8fa6de78350748dfc07cf8be85847133eedfe01ede650ea80187c7e8031f12f10b18a0e9fb8583cddf48f3084c022c8cc48061485aa67fa059ba6a7c85a1686c1ab600879861091d8d)
(k 7 9 0x59164c31684ad803590f30c35f5031d2e40359047092d5b2e403590f0b26200d7ec528f5d1d15062b230c7fcfeac55b30c6087e85f05ae81acf185e6fb0c0c61818080331007c6bab21e6320082e87982982127185e1e632b217414374f9803ebd56e4e8419fbc7a423af565091d61))
(k 7 10 0xe43cc2c4189043a0bf858378f07f7cc50e85eb832010043a3e42ba1241f21447dc93421ee04c3a2d370dc373fdafd9029f2063e07c0c031d153113ea60823a3e0e8ac9e18199b0c3261d6500f347030830fde01ac8ba030366f0f411d1f03cc1d1f308081d1f03cd71d5d00f231d03e07b78e81e182cc99181dd75d0b2460103311529))
(br 125
(k 8 13 0x1e5e858e80617e3cae3bae17e5d01d9e5803099f5ee18cb2e8e8ae498e8183f85a7c0d1c0f81969885a030f43a3e01800cf91216de0bec3e4a1004becfcc7c743a8e838891dd75d00f91d5d01c0c0ff8f801826dfebf6074bed3e47f2f8435e2474508ec9dee187a00e08134d4764c8c0e80ae89f0397ecd7a4d03312900b1d8d2356c0300c7c050e80206bafa07c89fe0ff8078ffaea7fbe82ebea34743e57f842d0b56c37968043405ace0efe0bcb46f0f7d030900a1e14824b45d0b4dc3418f1816120610c3d44ff891d4d11)
(k 8 12 0x6fde1a030dfe62b200c039b0f5112dff8a018894f9469fd66d8a3feb65d804c18701bde0f7026ec077fe0ea1618efc38ff9e8752ea7b875210fd06e00d7fdd802751b87e868bb671b102ba316181f181ee06cff48f76134fe5c6c30309ffc216c2d87a9fecd8c5344721590ea5d892078d86021e63653426c99fd56c3a8ea7ee0b052ffe93d94d0c2fa30a68ff9f98031b0b6cff7f51d47cc241ed29940ddd56cca7ee224d42d5856d4aebb29a9fe00fbddb7d9aae81600f8c048d475310c4377e9fc8340fdb642e34af0486c87f8587fbaa7ee3547f45e21ea9a1f9b14073f78975211d)))))
(br 112
(br 182
(br 125
(k 8 12 0x3f1fc8bec0797d99c1c38d8c635fbd705f63fe168e8df2f2ff18885f63e24c9f17d8e8239fe3630b4e3df116fad154550b0b2552585d388c16b38de2ae5e26154555f91c858dfed071641f87ef9781f01ebeae721f81eaa0e5d822da161aba7183a5f6038b237ab86ae825a7bcf832570f8691e0e574342baf98c7c201134f69c2d7c71ab876e3590fc74bcc401f27ef8e0e119267c5eb19b42c1893d71cda37878c66d0b0d01ebe0057db56417b18eabe23c7c1f327d8c076d57ed2d09)
(br 181
(k 7 11 0x3f56d64df0f737c8e0e85afa9f80f06203bf8eae01d24071d524bdc0f4b06343be01ea1e0e166bdd7ec07a48b31e00e5ef1fa3447dd721e61d0743c2d3e4fc7ce307e8ea07537652c18a68ec96127c2269f9f1ac85816cac3cd3e47a0b62e4ae8425be87a879a7c82687a87f9e9fc8311ff87df19)
(k 8 12 0x1421ee40808310969c2c15cf8e434463e003435a31062164109407814f91f3b00b1c838c43dc750133e721bc1e0405b412ad80ff5e9c9e85983c0898970f40fa203979c84faf65ce40f02ba03dcbc07e3f42160ac2e9c379fd83dcbc62b781ee01e923c7c8c940fe87a40ecb67bae7f601c3fe937d087b81a29e87a4de0202c0e7f203fc2cbec7e06b6ac005bc3e0f89824ac07b784c1207c87f261ed587bbe24d3e43f2fd97e9f21f23d0f1f0703dc6f80ab87a320572e7d0d23c8c3d071f31c7)))
(br 192
(k 7 9 0x7d282c3e0b71cda121688ceaa505e5baa0125e0ff0b07ad035d51c83b71bf8598871d2813aa6a076ac2a80b685ae8368a85d6cf815c44ff4243541f1c071507fa2a5e258fc2b15231325)
(br 197
(k 7 12 0x357ac62a127960086d6b681f4fd83b1fb0843fe84d35b5609383563bcf021c71f1be175a0551fab6f83df407f1c2a1edf4705549d50021f0da52d0ff3670879c22103f57263b0ff0b8107016a64ff2583e058161202d2c258596d6b189fe8f337cdf6f38c4c12fea338f888a94a168380a83968485a1f07b89e38c52fc7ee4c5617f826f071b63e9fb03e3f742690badab25)
(k 8 13 0x2204811d0d6d595c3dc408585c8885afd8813b00d07816188808874ecc57edbfc01e053d4b24780e5ee1ee32c8c753e43b17c45ee3a820120e9f021493a83831499f5fb6ff2fd3e03e7da6a90a481f575bf074f9c72b401c2cbef142b67c0f020392d0d58f807cbecec2c95658ff0c6384876a48fa8e3685c09f8381fe18f8be2c9f98849e3a484cf8160905f84c9e38380b63c300b7d4f90162609e3112515))))
(br 102
(k 8 12 0x883e07cd4ac0f812563a46009ef073d0f824d29288b38054f91e9de38760edc61dac828258407587bd040c229184ec7fcdf2823a3e7e1859c250741d040e587bcec0463ac20a130f700e8207a0e823a102820e5a3f560115f96f315ab41f87cb44c2d07464960985a12de207cad5a0b424459ed4bc870224a87104069c00cf956c761188fa221a7201fa7a8fb0824740246308b4156058f562603f1c2400849181e064478cc73d0c755190b44ead9c40d5b1c0fc75842aa7c735601e3ac27fde7605a9e655a7a83c747cc706a3dcc7a701410737)
(br 186
(k 8 13 0x438f0549e4480865540584864bc2bae8641e858481fe38f98e12821a07c8440ca79b24ec8f13ede64adaaa9560584864bc105856abf2552318e12208c8697888f611191cc70ec7b569e63848094115574643fd3d4105542c5d190170e5502d0e3c192f009195d2086dc84a36a383907c96ac3fc74f07d0f91ee38487801e69fec232226d00f91f03e4242c1e13464254f5bd3c110961c775)
(k 8 12 0x18c38028f11fc8fed0e3c19204220ca7a87f83cadb95508604c7b788c2ad674b05623d6c08fa2195e38ba23d683f010c9d80927a8ba965ea9a220fcec6bae804aea7c98cf8095d52896622595de9c8683e0ecfd84309f8110b00f71889fb0e3848095bc6b6ac3b08e38552c158f897c4d1dae8c9781bcfd84bc4472f4013f61b5030e38f848780f98a78308fe38611871c7c26b0889f84a7a8c2964600f9411f134f476064f4ad855a04bb32b2502cc24b00f95db0e3848094b6c82c0d43806a799fd8052ce35561194d1175))))))))
(br 162
(br 153
(br 151
(br 133
(k 8 12 0x6c14e177227c7c6c0d172d4b00d1f2d13e0a4372c7cfc03e9d5ee40c06e7cf406cf8069f982f2c3c7c06cf836cb0167d3d0d0f570110b1701f1e24d4a1a163e07ce4c0b6cc185c0d17d8fa6e608587abdc89a0d8365fb7e0ff47ccb174902fd97d8867fb961a165a12148cb1f12d824f81ab82772d245e86858f8ffc98520b0255e0c4f81f396ae3a32d0c06148524b0dd08be25f65a0a48416ba2e023483ea922916a52951a6fe349f0a4b73c08804e45e94a3f3cb910c3fd8f1f0d02111d11d03a22cf170b35)
(br 112
(k 7 11 0xfbbe2d00d470f16d28470f0e77e540f08f7dd5002e31fc88edef8d5491496a6802df11a47e431afe8a47d4191a41f1f931afec99240480841a3d38288f7d00a0e8f0faa0473212da6d69c002bf2d36b1fb61a404038087f809010198f930d3fa59f0468f010fa8220ca86e4478fa91e0781e9f61abf27e258d21a02fa075746fdac7af96a068388f0da54737)
(br 126
(k 7 11 0x2f8c82435172dd3c516f8ae7f0e0642ca207b9ec2093f33c07df3cf4bb110b351d04aaf8dac68d289066343f40e8c817edb8798754425a1c14e5a197f90e75a58ff8b909060ae3ff26830d05faa2872189bdb14ab8798cb570969e323a034bfc5c2c83196af3a2b87981ff2117df01)
(br 175
(k 7 13 0x7c3504342088597b83f1e122842eb90d1907c3f50f8483a02cbc0464c2c34fe4431f111e16be330e0222f6e0d73c1711294a51f133d4a08859fc868f96804c2cbd776e02c257fc140283fe12616425f436e07ca9ccf02e4f047d3c1903ee1fb3f5bb6b8963e33e3c213719f1e430b04b1ff4f76b89f23f4abe06e4f7511ff5d849cfa4893490b1f2301)
(k 8 12 0xff0b1ae7247e7ed84b951a3b68600c7bfe912eb09f396780c7b7f84b0084b292d8d4ada82380eb8cf40808fd28170798280427a384f0f33f00c380eca87fc0427dbb08658ff808a89e67808fc9919726788e22321183f3d07e7a3e88ab85c658691c7c240e87c479f8968e7a2388b7897c661c17fe9c341146a581fab4cf8938f0b23c5425aff8b51134b3e3c657c0b234fdc150d6791808df6308d3e602126427d2f00849e0b18fd088d8708e1fad2cf3d4f37)))))
(br 141
(k 6 8 0xbc841376a60514c05b48232153046a60d54c2c3d6ec27c8b55f8d4929cd808611108e226e02d8c02e34d41f0121531d)
(br 131
(br 115
(k 8 12 0x671f509b4237c4ba83e03a5e1fa1b70de3efe0fa541e341eca8826f11e6c7c3a9787c3f1950709b1d08e5f7823f4b9e041db49e78e8cfc110477bc1d45fe1ff3fd930bec127a20896ea05dd4bc0be797fd0db8238faa364c0bc6ba8c141168752f2eb79264716cde78feb8072f5b82f87cba8f847d70fb88f0e84e78ba0a4aba9e8783f0f301e6cfde10833cae09e87b8199350849919c6cf820f33db769)
(k 7 12 0x3a9260bb543e423ea9e828ba0f066ec0fba805750f72d111276e0ea9f23f1091f0ea1fcfd97d944127a0432ddb6711cdcba04b1ff5d85db9c6121fed416219bc684207e6c2624050736e6e97aa5976a10fed761ea890178c64e3094d75111d))
(br 126
(br 201
(br 194
(k 7 12 0xbb6c3821f78a1ef0f30bcc8fe718683fe2e38d04b6171263f3ef1b98c3635b4040755f51f0d4b1d41a120ffb8c14c7fc7c34042e8a23f5c686870d2724e828518724c7dd7043d21c043cc3697ee1c0a2e9e17ec6ea3ac6a640366c014b390d939bb758f176da04a854c8911191d)
(k 8 12 0x5f8d24080eea64ea294825f80868452343ef81e69517d09dbf6fd0236bb61fbbe9b81b8caf823b60150ea226c050e649b26c346d0f0394f9066dc052df4b5096722583a876bb612d1f33fe21ad832234a1821fea2064752c1d43d50c7820d0752efdd534115a419116f321c14a2a0404e40f0138212e3c7515d6240b73a173f14f228b624c8e5427c986e1e14c056c7c3aa78172312c1a3e02be2920e81def016e92c0199114454bb5290860214d6cdb111d198d))
(br 194
(br 181
(k 6 10 0x1b40a05db404148690e2cc34a45d1426af84d754b0394d274c60fc98e5f6cc0d57cdf4321fe5b8351f3f7f0d1d)
(k 8 12 0x3e96318c6fea2df7848683203e7fc45bfcf0648607e6d2dd47407d3d73cbb0f92c1f43754f0c7764c89f23a9d9b007fbfab183fde8a03fe7fdb434045300f9b38d10eda1fe21ccba80f9f878fac903655b64c114343fd32d20e03e475cc0ba2808c053cd2a0a0f880407d2c0434010a82a7b80f3aa1cc81dc111802c10286875bd43cf5f10fe1a2253f049b1fe1c368086a7b81150d0efeea7ee1364c5222ca9c8874f0089e012f6ec9b1f43004373e3c05c35090d452f7d7))
(k 7 11 0x112115d5345a93e5346e032be6da3404450889e06a2d2baa69f88198d0fd4b007cbb315c24a54d2356609350cb1f030ae128a4f3f089111d294063545290f00a56e35fcbec115940f3d21c8b7ea0e00627872c1125634870089e00b051786257cdb03d6cfa00c484fc10b84f237d08a4f235b8d08d6fd4f3235fc1701be80201a2e588a115f4441ede08936024f0f3073fdf)))
(br 116
(k 7 12 0x16f18f403156d10e05e842a3e6da00c3c0f9530f702e3d0f7104a21921cf4230190686dc411f4f10405230b46e06024202d3fd67298f98064302c0a03df1687b805c0ef92c5a02220142c0782e1c05cfc5436e151f36d08c995314c140614d24b43dc1724c03a1b70f80b6923e1c0a7a9e018171e230107)
(br 111
(br 181
(k 7 9 0x248922e3e88afeae03ecdc490aefa6e1e0088b1e378ae7f28f1d0b0d2e40a010aeb606c7a285f191d4300b0d4505717355c8ea582fda101bbffbb00a384923ade883a075cc23ad875f66c491b172d)
(k 8 12 0x718f6dc2ada0068e0b0f0a8f43dc0f38c3f42079e8e8da35c7e4c6d00d3e6016db3e7ae022a0c82117abab78490f05a36a63e150165fa05c781f9341a3809f889e208e83af1818a87c208ff87c2d0302f5c068401a8e061d0f04782034f034f78fba08ce419301fe07fbe91e7c1e0b376d3d03c348bde7c5b421d48642304bc1b2f72dbf093b90f11a373e05c5ee5f11b2d491d53e17065979a43fdd70407ba8d76d07c981f90ff690d0b4507))
(br 101
(br 181
(k 7 13 0x8020351c10a3a98beea3a321d47417b8e87f0b0d45350fa6e67835451b868783e839bef8754d4b03112be219cd42cbb003bb7d379fc86d8da69f5140189290d4522257c416294d4a67fe3e44487d17452908a4f3350743f90d4b0b3fd2251c1fc9d4063a01aeaff20217eae40d074d41d03d11f41fb4fd1745a12d)
(k 7 11 0x238d0471a16e7847751180b8167c7eba7816c9a482c2d23dd4e4958d03606c295fc7f86d296e7a2806c3dd1c0fd6e4d9e750b515240c1793475214905a78783ea470420b4d750210f960a7978021d7053c0646228b4323e85b4a060182e6d9222816374d114fc0b48b96864f8799080868210111c0ca52d1b53))
(k 5 6 0x155c1d029452ff2d17002da2f8beb775042fea2f531d19))))))))
(br 169
(br 194
(br 141
(k 4 9 0xb7068f9aec3a0a1218cde2fe6b0153)
(br 126
(br 125
(k 7 12 0x74235930c4401bfa8f5d42197f91e06021442317c7053f564137047dcc175190508fe3031778201177820d0501bc6c303190063a01c911e060b6be6fea0883e080a016ed3f48d640d1a92b82044033fe068b660e84220c35fc2100cfcd066b884753dc041fae5963ee0a75630d70388c364c6bdc828d71fb16c1d47972afae9ee069349d8d9301bd)
(br 132
(k 7 9 0x17bedd4403438874f514508d4311af8886235fb00cde1ca54fa9f208d7ecbe2be2e10ca7875fb126522f9ea97ea8808b9031cf04111f6cd7c01a07661f2009f9db822af9cd92c0a120e92a4ae08be07660060c06ca87b771a1f20040ca705d52119)
(br 118
(k 6 9 0x1ee164343aae2f45d9c088fb80463fd7cf043e8386dc92a7f7519172756f52e4eb76170689f20eae45c53f794e9f20d570301)
(k 8 13 0xb32909a0679d501f981eaf18c8db036e4ea522e1f404c90ea0e230f9066dc0d3a9e8464dee83ea93c303e5ae35e3f58c07cbf9c987ec34b710ba80bf8873a9e8ce03e63f47dc8f9f3057ef33c7e8ce7b2661ba809c8ea5fb07e4010f957186be2edc61f24f9096e34fd61c79db8c888e85eabd09a5ea61a7b8fc80c8ed9b544411228754508b7b83f269089e80602720c82d86f799d14e68d30c72ef90f8ea88a3d0df61f51d016301db7010c80f57451f97f09))))
(br 151
(k 7 11 0x5979110113504415e55c069e852af9e8fb87a1f9fd83b6f2635484dc016dc3e40e3bc14f5e43d0f5ad4c641b9181f2bd07464131b826379f3298b818082f59a7e8277a098bfc6c30481d3f18e7fc1f63ee71812b2190a6cd7b26060353dcd5113715)
(br 116
(k 6 10 0x59022b3c60050461c790e5ece4382a0273768954f740e18151cf7cee4148f04028c904f2438159c5c11168642a119966587b829f98661c792c4f965b0c234b050103)
(br 111
(k 8 11 0x151194c478e8198f0e8fc8068fdcf63c0c9e804743ec055663c860bdbdc5923008f5ff54441167604452b84593e3114ae088bd9345e36f73fd0933fd450037fe315231fdc6a617b263f3ef059ba9f9df906fec6288bd93156718a3a00ef64cb7020386439d44603f23f6fa1a050579347ca282a0fca2e8b583f1c30d20695b30029fa1e8c8ea3a9780ffd90d450fb1268a008ff8fcbf82f9fb0171407fcede88a1a5155c07b81864796f9a2b78935120808fcc08191d01ec7b3bf87d8198f0e8fc87905d51107)
(k 8 12 0x1f9bfeed83f41f63569c03ef6d9c8a0cbadb9e5fc0759dfc052cf1afe1f20047afe3f2608723f207febeaa682987d9f981154d3deec318aeb908016719e4c8b7a004461f21d5bdc022314c3ecfcc29dd802008aeb90bf800a096eea0a1d6de740fcdd4165401228230f9598230f93f3b703a02420ea9c03053f7f0020511ed83f1f908c3e401bd930b93503f6fe95030d45816f0ea4f7150750d1d47404e4879d027b90d98aca93a0041f20614c3ecfcedc0a9183aa62dc740484350540c532fa99c74fdfc279191e27f3507e357f03818fc3))))))
(br 212
(br 166
(k 7 12 0x8b7a725229b998c22a78932461ac84398f18c25d654055fd45ed09b67e6028204ea7bee8b52c6a028a1a4a407c53dc758c3f36b5300163210d4241d03a030f1eea1f60a82d011adbdd143906d14394c8b50402d791c980a7f1321f64890b288ad6a60e6ccb32108c24048e81d01878f7507)
(br 201
(k 7 12 0x4b03feecec9c88dc7f1bc781eabd9edc3d450dc82020f4a63215730020a0d358f27552879473ac79c96e0106e022a168753f11e6be47b9ee00cfea2b283849227734c549362843151d37122320153087190f7793111ece41005b707bb38d8822e7913)
(k 7 12 0x197703474228f9a7837e17588a0f0e2ff81c14730ea2a1d445393f1628384801c663c190945771e4c4114871a4788f0165377702a6e621fab208aee31911141d150c41d153f33707563771d5cc7f1c88b6b1a4d3f10eac673468e62ff9f9a743abfe95f6aca6e1fa96228afb72445fa8a2b80875157311c0a00a7dc6e361d45e2be202ea8dcbc1c2402838980579312d)))
(br 185
(br 200
(k 7 14 0x3107801349175c0f6d4d29f31a64d741e8cbc9897fe7c06f651c808e8543fea83ec720bb60b60f90313f307ca7abf9ac339decd940474b7008281f8196eba622b260741d5d7700105b36f75c3)
(k 8 13 0x42d0fb15e86c3018a7eb0da46c1eb7987943cf3052d070b75d59188b40efa00cc418969f882a07445171f455741513110f4d10fae03ee2eab8fec04e70c0e404028c8564c0c1ccc9f5740280a0632f2625ff9f053dd4f7039f4189682e8b8236f3026de7c22a221e9a6b815938f378d7010d7ef01155d0020ac9819e40103ee7d01155d312ffcfd2847818bfea67e60f22ffa99f987d8e104d6444032d7d9103ec0fbd90c4b6341e8881a29ea9face2600d3f4c4b53434ebb0c0f41412ed57c43f3ef015d1860a1a7bcfa0206625ff9fdb))
(br 113
(br 166
(k 5 10 0x1adbdc753598c04a61f6077f01e7c0baf986a90b580805750795)
(br 180
(k 7 11 0x3dbb4a91a074063507c8683a034a2c80c2c93cf54141d16a1b2a2dd7cc1d5f0301215d0143d1d0f6ec1eddb580a016ec0f47e77e3272a3aba00baa5ee02cabc8dcb90557cc8f5f01cde0357d69c398f470331)
(br 201
(k 7 12 0x2ed986217a187d835da87c843098fd8261fe1f69a024088e83a9eebb018fd9ad36943c92c0dc7d802a2175642296d67f37d093af320545f41c029a9d40307e76a0a8467febcc3fc3c87a89b597f3018024997f8036a11af36b4dd50142ec6ed80e0387cb54071140423c794f6a1b232601c2404a681d75d6540d1e8ba02009bcc5d0d4f71745d4f79d16b1aca002048690c747ed8a228137)
(k 7 12 0x15faa0e708de344a9b8016cd76563408824fcc7e173c8110b9e5fd4ff4731b88608aec6f086abc988ba121f8245409450742e220fb2b21745ab2ca9b806ae8ec68f208a11e33cbfa9fe81f2088dd1a7e65b17415089b8e9e78764075341a115d0f32a8d313f14b))))
(br 104
(k 7 12 0x10c02ee1e8b2225b82fb70738d6e22ce034750eb1e4786bf9f1ac8a80ff90485dc11e23155924ef484599f070109003bf8440c0af2370155c0de7c8c0f5073f4e17030127c0717b273e061643422013715310133e375ff)
(br 95
(br 221
(k 7 10 0xd98d2689a1e98b0e7c3f0c97f0f07012069a1751400ae8015d810f95ecfd28098187e4654ca7f8221fe9a01dd70102ae8229cb1e1879499e98cc67f5443086125e4b207648d0f0faba319f37)
(k 8 11 0x23410cbbb6958d0fd11409188aec8077f0c73e6174fc122a4595c303484d280a6f0042b3ea2284ebae82a35a2e18370117454c67c0287b80531078b4f40f911014053d1347a22ce10cdfe5a0d79b1d5d03aba633e35a570c0400d7605a20f403ecdfbf183d035767c63c3d710e0e26888784a2895032188f031329cea1d567640280bdfaf3e1c8757395c35d0045eaeb2800e1aec7b8074e6208c340dd0c34b42286808630f0309157f3))
(k 8 11 0x6e790745c0e87ba08118702d87c8b888f983ea02a087b8123ace0034f12fa8bae8071f503e6045353c4118f3d5172084a2809968260a030fb0821d0187dd2805070620b3e089d463054dd5150b2221fe8967ace0f424ee71e1a284f450be12048463ea1a03987023a02a23f50ce0604c7503e35902f84acf18089ea718ea6a4b7f900cea3e63a2a03ec07f87d90a7d3401ba9860e088390ff210e43d340380e3e726871340e033faa0e81e0e0090d032107a681f2bd9fa51f406ae80115319f37a18f)))))))
(br 147
(br 133
(br 181
(k 8 13 0x2d3410f0c4ae81ff0b0210b4d086257c046431e1776120343e06ae8581d0f18c2c2489052461e0e88c1486a985a5dc80b59016b2175d0beb23e7e16744ae5c8deae9617219aa1bc932f75b490580f9ea9887d6519e4c3d5c24b407624df66b21509aa166263d242ec746aa3e4d63a67d107cc5c3e420f292e4232e90c742cc78b2ba43043aa13a21f8423a29170fc3fd4f31f0b35)
(br 151
(k 7 11 0x3a1bd4734060ffd5c2402c349f87e133d4c641d03e73439030160e325227c6c818700d81190161ba2067e2e744ae2b848290d1702ed22be682997e93dc7f2a77f0267c352cb43f01a163202eafdbf858e80ebf858cb184603d7621e087c8e8b58d03f3d94171a7446687c8e9fd4cdeb07cf4e4596b2900f1d10c19e110d4ed47cc0b0764d6a1a69064231dcd2135)
(k 7 13 0x17c3ae4815c8185717b381786f442e5a42121f8077a40b6fb94b01a960b19075a6baa584b181edd290388721e043a06051532ff6902c34d40b3c31e3a0fa58de122c85f17d7cf840e3a32ea42ba12ce444ac912960658c9b8d1224712426a0c63ea17092d77)))
(br 129
(k 8 14 0xc2308780ca7f053fbc56110f8a3eb203ed8432a9d64640280e4c3a0932f05610c87c8b90500f446119c5b70b26a43818f8cf1d01f0d930303a725b87828a98802ae9843c0421a321f0301780e4d8bc67ffb705313d021018eae833c5474d40bedd5c75a38a8281d15030161a0511f3f0e3262c606bc63a02ab83a3e0f86e1e07d1e06161a0bc158405e260381dc98968017a2570fd5d235123e6a0ff43fdaf36102ca757112aeba02f8c3fd89610fd05043c671ae85c471f035911)
(k 8 13 0x3f832b50d0312a960f0500f57cd0284b190843cc66a89199fd63a6a2595ccf172d310df9a15cb442260066f1f75084be307b9825bac78e37519211d5d04357cd028a10847e6a2be602d4634cf02f18e80b11e161a06448bb430b054700586a5db806ae5a62c612c44a38cf72877619cd48e1488418a3858692c0c0987831c7ddb140f294b19cd73402cd434109aa188f5d10ee40b10cbdd1e6a07df4dd89474b1d03a6a0a6e40607d55c2fb36e24a6ec4c2e5bf3433a4892df7612096536e087aa42291718c032957312d1115)))
(br 151
(br 133
(br 113
(br 185
(k 6 11 0x1a7a01390890610c743e41aebdc7fd066187cbfe841e88bce42366361fd8110b0067c3e534431e81c66b589a223d13fe22a66a10c54bb1d01210f40d329783712113f)
(br 97
(k 6 11 0x12c619fe8d8360204d3fdd90587c8a6c68309a1627a8041b3e7a1c612ee1705f8408869e81f311531d33ea170121350361f203e784a6c683b9)
(k 8 12 0x7bbe9a0d6045e7e27f04244385f9a17210130e173d1a2420983002423d0bb342104c1afa9f88091fc81cbcc13500b11c12580882cbff04d4870fc0c09170d734bc2be9cbc1ed78d4246e3cc430092c044390b2ffc13520c3f030245cbd7d7541cef810888e77c6c3f02cd43487004846f81fd6f5911002515921931830e0445088e8ef8d9e8ff81e9a85f935930d678135fd767845c8683fab326109e88f18cf3d2bc1c33f0cb302030629cbf0e2fa18be36011df3fd1b21d78619fe8d9a80ddd95dbe4579f501cd8f)))
(br 114
(br 185
(k 7 10 0x108bc06843d6bf600842ca6b8f1d1d62f651c89a211117000af8e59fc5fb0bb28e81f2223e2e57ec1f5cb34211d6503e7a7266b589a3f0d63a4223a203e47c28908084f83d357a1f22fd2c1f6088fb811eb6f3211d15)
(br 86
(k 6 9 0x2584822b2419fe6e45cc099a3d0033ea423aa2089bf40e88d08938333cf43d6513d6046f9113fd1f0420218cf47c10dd843a2e31d15)
(k 8 12 0x7c7d4219e8e89f1da51ac6303c45375406c9815516a9083e33634fc5ab0609612258ebf8419fe8488d2133f0c75940843e7a23ad65ef7e294359a0f534634f9363cf5408b447c7d465cb1863ea0fc81bf3dcb07a9baabe20a27e26685f5484bf524084173f9063c106afd97fbf81f3f41bf8e58de335acbdc3fb180063425fe0cbf4fc411e686b70804bf6725fe1cae90f5466a18440918d4c1fb19ebf8725d61af8806bf9fc867bfa058f0c07dc72c69eab95d5fb1d0b)))
(br 112
(k 7 12 0x2bb78debe18d06163180f06ae68a9c3e53720ea0c5205d5f11d0b03aba522e074841fdaf948a80eae44fd99357c3e56e520757c0b0983570123c3a07a1796120fa5208858387f1f52302c08ef8f874f744fc3d0a83784ab8b70f94e88d829a51b829a502417d4bf43d49ee5fe052bf63f4efe0a43d41c2c340127faae16a70590bd10a4298f357072f2d)
(br 111
(k 8 14 0x42630d2ef348cc12d08404074fc058b402de23c348f7c13f3d002170796284bdc11b7c7dc81fc7c981a0ffc983c6fcd630011f516df80203e08353a17065fa3e0f59a08f347cc8466b79864b1ff63016cd6302e0ee4608fa84283cb2d0477ee1e82dbf21c2e0f04c31b3fd1001da42e0ee4832d1701e7e1d06f37008e81a3e87996bd047967e73e0d969f9e8658b7043765a3c34e3658e9fb180b0711836658e8be0b0d3f06c0702c6f961a5a60902370d018357)
(k 8 12 0x1d607ca50c148f8d8038fac090c36029eb4785c8fcb5f230a4570cb1d21290d3363d0c5417ece8741d57074a22e07fcca2a378291ff5120d5e741a6beaf3eacb1d3ac1a2e462883a488baf8a3c8357435d01344519d0a21a1db907441ce8755c15e27ac2b8a7ae743a2e02084341868f930b0daf0435f13d164343a2f8b808a84197eaf814def58eb0d230a2c7c3720ff4360ede9482e6fc7caf7a1b830862a17ea89080e680bf6cca57cae0a57ee4758fc452be2e07f224edc5ef4efe169f0d07a29d11b2d4b)))))
(br 126
(br 129
(k 7 11 0x226a2055c1523010261c08e54a45ee0a008295f118595f11b7a8bdc140513f44af0e1e61a2130e08ace081e8481e77208ace88c3b900306b23206023a21a80c557ec01e58018ab2e881e81e8afd9481135018062a1aa8c7811090f4222f82834d4cb01570372301611d)
(k 8 11 0xdfb2a52b203fea2b242090deef00e05ffc30c0b7899e6e5fa264ef40e83e512020351ff1d0121048895f38c49f1ac8be02858187f625db8edc81604ac94207fb1e61a123a6a05843176905c2f51d890111190060a05f21895911029570b8280f0507df3ccb93095cf02c147dce365c9b184d71a7ea844474d41d0c81f201f3be9f3f35f11a169a07fe96de205fade296de6145647dc0233feb21e61749213bc264932d220393bd290115))
(br 175
(k 8 13 0xb09c202e93bf9e13fb07e401e1b7012fa0e9a8053fc2c12df44b7f0b076346a012102c16b6e8eb9033f92e47a148bc3ef8050ce296e3e2694402c0c7c02008283e3afe0747d94a40c232faca2883e48d2942df4b503e6967e040fca885232308061d1bc4072c7dfcf4df0a49fa1265fa9fe0ef085b7c7c1305f65e0ac2227e02d3e121d0281621aec6418c2c243d108d611e3191d350b77fcb2f87a0247ec84226b6f1015ff)
(br 182
(br 141
(k 4 7 0x4b05b6d3e16e4296de22301)
(br 129
(k 7 11 0x13f0207b2adc04c3874063f421261f14031500d47810049e0084bfe81ccf138300d9e01064cf03ad5fccc2ca0386c076ce94344fa7a93e8e0b0034e2967d3d76e3e04f40111c0c1301d3ec7d42d0b20e0623026fa1f51bd500c740fac83d8719098615f010169a488a52f50d7d038f11)
(k 7 11 0x188e1a4b0068e5c91c6c97aa25a940e004850c7407484873fbaf21d1c0ea38f8848bea3818cd8929534037fb0eafc78d5c5194f420435a51a23d7c479e0306004deca0bcde8e01e68e1f3590fa92031e421977daa668063c645ba38047423d0c24261d12a068e2d6315)))
(br 112
(br 129
(k 8 12 0x2c81e83a383a52008442c7c4d0384ff85888799be0b3dd1031844142ca40f311c6c5faa0457ccbe036551e3c642dd3d5431e4fa389a4fd28b22fb61ca9481d5ba7a96e59a71c76e590f0b16459cb5083d50cfa393e03d34bd9fa530e54a41e8091e290d01f36eb9110b1f1bc9e20de0baaa5054b92f02859481e64f0545947e38f19930451fa02a4c5205888798111f0f03c9a0a5bcc733e6f90f3faa0bda71e603fe040ff7fcb01ff031e167a92058618a87982a460a8094816419ca4419693d03d7d0b04cdf8f4d11db)
(k 8 12 0xb391f0255c0b02d5e4c254a41787b608ed61d010d84a80e1af9be47528df7d37d376c1c7276fc211efa03ce9dfd1c84df4d0b111936c2d070644fd124bec4907d9bc24842c2d0642c16eac99be2ddb4d07f0b110096f350321e68e9215dbc3a02dbcb44785a3c9b185f64ae1837828041ccfafd992a420478d347dc026fa16238165f6c395b35e835e34d931227f248f18356fbc3db2915))
(k 8 12 0x43125203cc059b1e164843ea2cc799ac61a9640fa5968140f315c7a0f39f50bec5c04a45453c780a5ea3f47a47a9c3cc04a4fc050160a6a65864cb6f111c0adf202bfe148dea1ff5717a3fe2ccaa885e97de28f8633d13edc09b08083a318484c7cfc3343e413591105e0a07ff4cd3cb010c53f35f16984d6417edee694871b2cd474b7056315059bb07ea4484c60d7343787982893d309b3404a4318447fc050f0019343bf9e80a89088799f8170ff59e91cb015ff4923))))))
(br 159
(br 133
(br 126
(k 7 10 0x64850e9e15c8c17d6257d0c042f8883265ab808de8f2bc3a584ecd8108ffcd888c88f8704272890437f3aea9f8202cde3e25416be288bf18c2d7d47c852c1c6422b1e418fd5c04299e87a0447d72965ce08ff8c706321a27e0c02e7437816302d7ecdc207a3f020f44744fc17c7e741f150162287d12103)
(br 166
(br 86
(k 7 13 0x76e02c0cfdfc1f9a86624410778195930789dbf4a84fe189cd6300fb80c0b183ec3f072742e0c0f29a4c32259d4952fe24d4030b006160979a3f134201efc1ae680625bf63fcdb04ee6a988c2dfc07bf01c05cdc0ca84f0ce6c4b7d89d0553afe810b0018ffb38aca97d8065664c7fc20c9f189e1513d443529d0cd11b19cd6b21)
(k 7 11 0x461a0c80c0c98379a4082a9dcb0dc181bd50656c440718232020822a1646421d42c0580ad8360dc4846179a0f13b9ac60673444d0ad888322740721bf75046be1bcd02c060c7c0cc480bb74f99b7e66c4b1a0c068553a160cc489d01064345bcdbf2143))
(k 7 13 0x1811036ab60f0729e5d8ce687206ed604f400832379a22485d60c3514c7a37b4734645d87f94c0c86829d082f5427a8ffc781e88161e3384d4b19e3e8433818591e339a03fc64195fd0337232e8d0ad8f888412f70c706cd1918c1a97edf8103debe3af06923358c22323e0441c127358c2312081955fc983fd2fcd6306b931ff718232fcd21918f77)))
(br 129
(k 7 11 0xc3184f415c4c830e00616262bae82878ae191685e0a03cc64d11f03110f7015038f06e03111f31402c14541fc5831126a058186445756421c4cbac6029ea7830c6eb82ef78a8923f8a2ea0430c0a99e8c29b07d94ca440ae81981c36303e4df60f81f2c25a0f86c062dd38422cad8fb85d890071e161ff024488937d50b61f60bc4edc88591ff174df21e6179b1101)
(br 125
(k 7 11 0x84c01c3b30954904c1a017aabf60b8ab208eb38a0203f0f34841f1096410e1878910703f6e21c3cd290640ff948648d23576cd7c1ba187529e100d1e148f8063713b3b700f752905a6e860b40c07acaed9c4d3471ac8ce1f473541f2162c87dc2de2ed8060119d65d4a461c086e8991192111)
(k 8 14 0x1aea21dd47f5344ddb30f54c33363c07a3f3b67293290b016060d4041f597500fc3a6d2b5416a60f984611ff0a642384847e29e2365d4a6529fd14d6c3cd9b761ea30f6c16e1d5e9a6e0beba021745c5b0dc843cd64479be6c4c883e8f8d91252afa9f885e448ff85305b71865d5f530c895d8f35fd5042023d172021e6298df363e04cd07a9ec630dd4462070c0c40e18c218e25dc0cca82f0cfcd7c618298702362043e58a6bbf898a1c9851c8d05075cb4307c3febb3a6284f1963813f3210183))))
(k 8 14 0x6301bb13ece07ceec071425a180fbbfc31d09b21cd00fdb18598424745fe2828c6050f421bf0133ec3108c868e6814842c74d40bec2c0fbc5bb0924263184612fbc5090327a0c9098c740427c26ec0a08e6425cfe2808960fb06cf412edc2d8c378a58050b0fb211d477f00fb7f51d31801613256e1847cc752f140666c48bfaa58e9220242d60866a020c29a8d0f59b0320acd35c19bb01c5063090b008c319042d73fd35859a84b1b471d1103a48b35241d375ff77))))))
(br 166
(br 137
(br 175
(k 6 10 0x48942dfc149ac48090840e8d826bdd7ecdfefe0c8d6256c0c7c66a1f60741de3079083521003960342edc1435319b4243edfd1203d247f1f993ff140102816960f2125bf)
(k 8 13 0x3191cafc0fb47c8ff472223a0ac142b17da0da4050566a159ca46fdc0ed2b742f9bf4ac167d4051f5630643a124d4ff467019c888081959c46577e0cace0a2509645273402839010e4a4009c859580b8297a5fb3b809ca4af8837f0020a52149d804df80a491865010463fd351828fbf09f3969223ce42c0424038c9821b2f8520bb70106f1bb011185cd41407c17c202919a8a819882597edfc524610602169f009010bbf01202bf0e4a4035bdcff4048680b4e02230bdb1547f2f7148077f0b2b036d))
(br 177
(br 145
(br 194
(k 7 11 0x610f551c52f4051fe98405013f39d3543f9c997a1fedfa5eb7b8931fb084921fe008c27f78b667215fb662d9a3c351f93250931db3115a2d60fcc04760b2a5e9643e1589e7fa094ac253fd1f3f1042010947c7e4c7420f8ac0fc9d998f1404606de01c79285d019d45bf049379f9818049d45001658ea747c840503e8a07e848a3f23a7e2288b66158428a3f200c56453963257f)
(br 218
(k 7 12 0xaebe06ba4b995780fe3cedfc0da2df928022858d9c015d0beffa27cf9d8968bba109fc2a908fe045f81928399e005b3291a2ded6cf25bf00b5e02d9884add43f0d8360d9f8c27e60a23c8604036c27f9e1d916541b20664ea0146ebcadacbf17275bfcf2523)
(k 8 12 0x560fb046fe0a2533e04d402a748f252b750148e9ac7800c79873e0407cbd572903f2521e60355c04c2960d70436138f2b390ae49812bcb38107184c607ea48451f9248c26318524fcc6c611147e4fc030043e102026b1e615fb3399519e0fb4fd126d63f2630b29d0ea8e280e1a9d5bf46304a392bbd3fd025753fd11e72dfa7e61d4ac8f07c51d41f63173c1f69fa0ada2ce931f90e58e847c030c7421a8186add5d392848f032f5741c464e8844aea02118250703046bf61f9fea78394b04a0e06ae1a8b8350e4048f076fd13c5d278084a81353fd1f45bf)))
(br 169
(br 109
(k 7 10 0x752745c03152840a6587fc073a0240c540ff9467404818a97e858751d08b8265817ae5ac84818ac785d932287fc2f6847fc742284af7040c6fef46535d1445150903570d4161c6dea3a0e908fd745f0439dd721750df2a150d543d79d450be072742e9c5f0393a161a750319)
(k 7 10 0x2c7e461f802ae9d424641c0588f510f9081bd1705efd3a342ce0bb2a204fc0c1c643dc023af909d10305c5d048187b8952b027543aebce85c479f81ac81fae829d474540548c2c0b048aa320e03f2121600c255c2a838c8030b02309035713a0e323ea0665407bf012bd150b0d9302c35ecc26fc05a6cd957091703286559d7545))
(br 151
(br 133
(k 7 12 0x8c0b04902320e254d40e0b04612ae2041c640be3a2e6a0e83aae02cb45c241d1541c647cc759c809bf071ac6309026742c364c0743e148b9fe9a81b19070166a479e02c1735025bdcff435eb013aa0b2317206190483e68569d058079d292741602c0ee581ce9485f9c8487215dfc0c78f80b5f102060e8fde8fc6080f646b810957072be1b0d66a07811901)
(k 7 11 0x18b83661603818090f75d00a760bea0a763a1641ef8a02d3e4ec3240a1c40a7cc98f819f81611fb6720b2b01f3ba0f9583fd165af540e075ac2e4c8c2f5bca44e93a16be20161b3a5fa40c78f80b5f04835c9a84aef55c05d380b050d19032f4d500b55192b828240c0f90ac177a006577a194f93b8e812007262b0bbd9d5d01))
(br 133
(k 7 10 0xca74191648454030686fb378940d5c1bc0c360e33264eba80cc08de2bb788a8186c0c67fa72322b83f632173a0227817eb3908a8024307fa020946c1dbc641902c0b5fd01c1766de20c87b8012fb431fcd)
(k 8 12 0x3b0f30ec1f3407c0c3dcfc03042df29204b7eea087040608704077e01858280190bbc17156401e656bf4aa48780e1bd24ae4c931582c0bd501737cb787b5d249734540ee64212b1912ad52482adf2562d00f1f0326049bf2507012edd08254f94e8aa483ad9eda5475d5192bd70160fb590952447ac8161f212a481f599ff02ab212a4d0c7f83e0587c8c207cac4a3f60aeba497de289e13ce4193f32b002a7fed9592895356a83647819cc082b5f9c8badd0573eaebaa2849fec52b0b9d6301)))))
(br 187
(br 169
(k 7 10 0x18d068403a068201e045e86dc221922f421482402e75443e4750741c0b82877a686dc290160e0fb57116700b41d5c0c32df82c5c241d41efc173a8a6a9c25f82ecc1c00e071faa356543ac7b541efc8408b38840b3f30877f3a5f8758f37b9fe811352fdd7843adf87f4ff0b07030fb15)
(k 8 12 0xd40c23b79f1aa464200e7c249183a0642c600d4219afec617c2213b00a762061c2c88ca45b9196e1a056315033f055bf2103452070951d033b13aa22fc343e62a4326cf0351f59f148e14b1a9d849148b90e6a280a29088111f03006222e075171d40d641fd41f6924209ff7e924a1182eea93b7cd2905d59171420b7f086540c10db8ef34445408818251f084573403016aa1448734cd634b9d45df))
(br 132
(br 145
(br 202
(k 8 11 0x5f613750c6417d7ec7c0c6e801451f19d846417c4047c0c6c15dd6dc2217dd45f5101015eaaf8baa186ee29962f8dbe097dd5841400cfe8ec05d38051ffed8695800f6c88034e00a27759c062b802a5335bc42e3e6ea1a2a58b7e32fb745f1b0740f0e01945e375113da1f1dd01e6ea1f03bba770e9e1d689dd452fa581f5b3316fcbe071e3a8448ce089e0ff4bc4050f74dd44b6d2c21c871f52057e64eb4e2192f775421002437e086fdfccdddb002037500d82288a2570187a71ac01210d7f0b5d)
(br 212
(br 133
(k 6 9 0xb2a257551d486005d40118fae44cd05dfdc1d553c071090c0fa838d8c85503eb1fba5b86858aa21d38346d37eec8a5837aa9721a160d6de2bc791ebe20d550703)
(k 8 13 0x386747fba80e031542f8b782bab7e92af49116c3cc3b8cbfa8060e1559c057561ad03ea32064a35a0bb681928d682edb5f6e6758420ede014531d2905d958414d54030d042ce5ddd0b00cba2aa983817ba7aa81755031829e2a8e82bad080cc98380c072aae8420bb58aa05d9827ee8e85c7e41dd716dc3aa8436af1917437aabaa78075523caaea063e0674f94b14d54555d0c3b6532eee81f030d78aba1a166086f03085746d53a103e062caee2838435d9100c0686b0ba7875d02f8b7db9125f1adc10516e3a6eb040bd34f557501))
(br 207
(k 7 11 0xbaaa13d5439cca5c882202a3cac2ba506dd6a18c832ba27aa8193b0643ac5110c33f62f1528082c4ba84a1b228fe065d08a22aa83080aaaec4c8808ed87db3c00ab80232028b2c955618975d507e4ad19324ce2c99d84d536e2464ec033789b2bbfae87f3f30ad02156b76f1456ed9db0808ba8a00f33f350a7fafd85c01915fca417c51f0b)
(k 8 13 0x42a56a8ca1827c8cb04bfaaa5052b057439557404214397464a514a02560c97ac38a0b12ea166bc16404aa971322085d53202bf80d8c9ba0ace5d01ea83830aa82bd3bf8517f555d011360d590e81f8f871901f1ff869585f68f0a7015fb0d05d55fc0c368dd00de8eed82f405bde641fe2c87a8bddddb8905f2ff0f55795801217f4b002560be2e020081eddbc6b5e8bd1d3b61050b))))
(br 169
(br 212
(k 7 12 0x141c56838c80b53007c6029d4741c02a1a3c0b0741d8a0587cf48259edc075c71e062a156442a838ebaa16e866f41dd5fb10c751716e866f415f10ea3ad08b8aa2a5fa0d8eade43191d46e97cd050c063a94e20afca183a060a33a58415fb1885baf897cd050cdeaa16020320e3f3e3016aa4885507e31f510412086442100f3dc1f8c364c190480677434aa1686027545)
(k 7 12 0x11e56148ace41ac646b752b081dd4cabc64520e15f4229075b1d5421581f608b5b7b8a76eae808c93e5273aa022433fe10808fe114d722855bdcff42b01bd0547fa532cc5995e282aaf9d98aa2aaeb7ed680909027f079300e754508607a9fd557c4c177a045f37aaafd86fcb2f8a193ad170c1ad7f19015b0b))
(br 159
(k 7 10 0xe042c915b03cd4e3adba24e4008339a42032175a219312602126ba026206f550393cd2908475890061726222a06f3401004ffc21c882b430bcd21041638f02e8c80909ff80607cbf51e96036de430119cd390431f005bc29e68c90ad82c8aa580c2b8190c593fd190c6432e8c80857ed55bce3430a3c61ff5d0b019345)
(k 7 10 0x24c2c0c2f52293550101e79a5ec997a2a8ae1b7e069c80819480f303059935d013b001c35540c37aaa5e68172fd074a2170b314038bdb891510b909480806af01d2885c2c843b8e8ba2e17d2210eea5e694809c9d6090a70b01c7d40ff8586aa8197a5714424544bf524335bc54a2164217e0f66374e4bf0bbd29019345))))
(br 145
(br 212
(k 7 11 0x3398c75210a66fb5683251afb7313c2e3aabbb80627bab7926031559c74b58b91d0753006056f00e3dd686dc550ac1639a7068366dc7c8aa8f17e9fe9184f4f309e4b4eea0e69c1a2063e45cafd9fe9184b4f3753f30aa3a81a11f2241a8ffadca43387e73ebaee93997ab74304aceb71f6513c2e1a81c863204ade1b551f2145)
(k 8 13 0x8a52379546f354911029d722684ec2043dd248a22ae0363a1492874908ea1a2806f5421898f2250c741b09856860a0ffaa14f5e263c94ec228380ec7a29a8763fa90d1644446444afabc25550964a52089d52303d0b280d2e40d14034924464447c14807436e45114442f5d4ac8f9065af55b60d63e45f712861316e9eb905f454b7502506a280dd43b355716eea08b7b96e1e607190276e3ad2c0e9febacd5141133ffdf4270b983fb708943cc0e09f5bb9da8c78b90300e3c2fabc640636056bfbe2f5bc438f10d5ee425754b1f39))
(br 151
(k 7 13 0x562116f277a1a81802652596e065216e520672013c21f6bd097aad600edc1d2dc56f4a41a812462a032de091b0acd40f70aebdc1184f1c7db29ba048680b7f350fb02a020c84d381de10351d77010125fa46964200544351d1be45eed8d69217d2dbdc0be13fd03f29635eb6301d011901c51018f210060e258961a15010b99f5351137a214beb293945)
(k 7 11 0x77220ee44e4b74984419016dcec24cc824a7cadc84ac6f93bf15064d11b04a322213e47cd119210861601c6c008d8f90c6406404fcc6706c64442df443421a59fdb1893151fe3fc0b2fb02dac863ce437b5825e88d8967f506c1c0cafd8085fa46de17fba25b8a95a1835b2a9e041aa8f596fa20065faceb7158f21bf45)))))))
(br 169
(br 160
(br 126
(k 7 11 0xf546e0e002073e1b9e53aa20d4e40e2a9bd0c780381d58f20686b361cd381cf86e1b8159bcf8b956f21a03d5507ab037f301ed507007efd95583cdc39012466e790728fb0d355941e2e038d40e7e855c41838dc1fa1c93a0e0681b1ea9d372105b8eae4723d79071bd584ecb9c8aa0e359f19)
(br 116
(k 7 12 0x2d79b30156ac65e70417832be7560195f3b33fd5aa855a12d03d505a7f3570cca80aa5ea9f647d990978210faa79918aa05f67425a0e6e26c08acf180896e3f20f9077f56e0bc8076f70266dc7e5e41c42fe2aebec1e2acfec99b779ad030b)
(br 111
(k 8 12 0x294e4529cab4a508f54ae7c2d4e484220d8429f232b370168d834bc57c4126fa1a8e4616c780f0b4faad790f914e5a11835e431c351c3ece9422c185e4501465e40b60d7f402cf8b6840c8f9dd506401a690ff14ea1b3398f19f4700d2ccbc3fe84b4dc1c2b16b3e0e27c1c1e2e03f30ff9f2b01a1fe9f0701f20e1e028034fc1d147e41f2633d0301eeb70f9a7e964c6304060e1f2028c8238c10d2d1f90745791721a00e321b0e1e45f53b3b78041414ebf60f32050543422decfe856addf3239d0b)
(k 7 13 0x2740d4a01b746baa7241882558cbc83808e061e08c3d436285bc0de6cc0284232f32a0b684199d05a5e5082811dfe68415bd1ef3aa0e0082f1f70353f78c5f6002df23f6d703e78e84509a43fd36de318021f2038029f1038fb8bc69c2abfd83fd263f995cdc783c41118320551f9a1ab06f48ab1e073a156aa820880f9071e9f801ede847e6ac0c1c607260e3d19790bad))))
(br 156
(br 178
(br 212
(k 7 10 0x12119f98d2091d4f40c7ea05a2a3f605a129fe048547ec5c7ea02c69b70f908f15e5fc004fe5c69611c04b404ba8a2090ff2ac423f61a52c0487f8123f65a069a3f56506455bbc74f4e9048063237b16aedc3aac80c54033746c034b082a2aa758960d0323019d)
(br 194
(k 8 12 0x24094f702a46017f0234f1d509ff264fd13fc24744401a0296ba17d56dd5ac150d2fe03fe6c44348a92622fea7fa231ac0487f97a80d097f01024096b1a4694b0aa470fd07f86889e818055a52c1a067ea006224601806227af207a0151210110a8053f42ff08e6c264df41087f80066c0c3400a8aa8ba0066c248df5fcc2db7b82a46358a235b481a132602fe01fafbaa7f4c8498a919323fb564c053fc3d154fa023f67187a3e80a889623090ff4d9d)
(k 7 11 0x2b315e407a90a68f2044ff24ea88246c643cbea3bf9862bc9582119002792d8f4d5fd006176ae75f4a40a5f4290fb2d1fa8562ac3dc0355956336ed6148ac00e3caebfa019487d88bc81a1fd2c3f45a1fc3f4ab7f35701117ab194ddb)))
(br 186
(br 181
(k 6 11 0x599d03c87ca6da826a4c0cf23f21e535261f21fe006fa1fe0af643c0187fabc64ecc2c0121fe558343d675d406c5cb49305799524c9324e759c2d03027e8dda8360a5a059f8052dab79d5)
(k 8 12 0x75190a38b56147a475074846449e29ab43576e0c8335611864552890d042c0401c78028610c042c8363c0c2c541d5326f3b303dfcc9b4a03fd6cab3d0a199ab4dd50f2199fd1e5fcc9a55ceca8024e8682b9d3ca881a750ac3f7034d3c9680ff17ff8d3f45ff510e99d3cdbd0d5810db9fba643f23a87c87dfb28ea0ab0f5bf55931040485ba8bf2d00f92f1fb87f8581a680a0a3267e35602e4d7e2084232fe61bd7216aad901004ac81ec8ace8fd4ab06714019f806c50843e4643dc0f95580aab19b7796b))
(k 6 10 0x5f49da83d4abc8ed0102a6ea9181a41f69ee069a3f5126031fa9e48c5d0a812063f50124cf212cacab03e5a43fc0cf5fc2aae92607cb48930ff3d031fa8ab3d796b0b)))
(br 154
(br 186
(br 111
(k 8 14 0x41883158f08f06ce8aa39061fe435e4642b430a32aa11e51c3cca8c832018a83a7951015030e9b86df9082a0de4e84150de855c8e07459a7eb29b88f0c1972f503ef673dd3ec421d83115e6fcb41f90591503514fe72a8e3fd0807cb3db86c868ba285a279818b3662b7e1e10c340a2cd17444787f9b886ce01f26e3a4b82f4dbfb17c717ef24d6b06f669d04ecac9d99580f91d4d11142f235d9803a71459c3e4791aecc0ba28fc8ff803b3157f0b)
(k 7 12 0x1e59c5a418b71979ab27439373f80dd34345c0a00ff4d0b9d1911432744ed9adc6c8cbcbf8d9790ab03674da51673a0e9670f0aa1fe7a1ee5ce832154640de5fc34c4ea1b0775fce642a9fb80f97f2f10ff07f5530405d32f17b54d0b0ab6a0f015e406775440b02c42338205aace81e0b0b3ab058ca7e8bec07b6633560b6903955d))
(br 182
(k 7 12 0x840b743560b2ad1e4f31fb194d0c5088f9a0c64599ca74046cc7408822bfb221a5950023a0b5e495628f474e4191106674ae3ddc3fe94a9f6420fb01dc7b72749d0ff450b4062a9a0436e456907d800b2d2cabb82387dd28422d63c2d34440055dd68fc101dc70b164655e010c73986a28055d0c7195d142b968b8752c578ba74011d232b09)
(k 7 10 0x1602d140e85888ac2402a7fd50e8885ae80ff5c616221085e2089780200f1bf85aea681838cff514451148574eefe048455b57174122e22f209a16222fc2b0b0d056164612001217f0173f3ef3381fe7f554d0b5d9d)))
(br 182
(br 151
(k 7 9 0x460040e563ea5ec801170e81d2f11a590e1180a88158b8087d2383818323ea58e8690801018680a8064d5c8e460325fd933d079f0044f9d24c08c38972101d504202562e24c034203fe4cf419111d0b)
(br 126
(k 7 10 0x156567d1560e5ef4206b641e004742f9c82687faa8381d5ab85583a7efda01aa85587d88476d4bc3eec9c82a81842112de8476ac1c642b10e2f390a202ab3a4388a2980868b85e17afc8e42f5512b6a0ff07895b509a321fe0f8fb0653d4114b0d1d0b)
(k 7 11 0x207c8e83a06e1c060586a2819216a8427210c742c4407ad4bc00802360781869c8032bd080143bf23074008e91859580fb23a5cfa425f87806004e46c037d01fe7ee399708a07f8186a3cf869ed1c6b50886a1c5c03e4c342fb51d0b070900356004ac2c362a8021643978b80121078aa37e918e415fb65ca15507ab0313)))
(k 8 12 0xfd94c0e8ad9c3c5c0b228950b2b830902c460162e9aa6622542c00ab864741aedb35d4d343ec03f43dc143c2c5c16ecc5102eaa672fd0357c53fc936b1333e620c176d272a173aba0143c326a9340183a10581a5fd1f68421c1a067f3470f06f359e086c1b2b672540c0b4583070170602d069d93230004842c5d354c1e8386419136ae1241d387a00c1c7afe8561ac78d1d5a7a103319f)))))
(br 160
(br 171
(br 145
(k 8 12 0x647c19065941d9a87d3d435a78f08c76a7077221fe1227f6762463edc4b918fb2df94a2cd554a0e0643b2b220c892030c8f8328a0c2ab22249180ea811d6802bb237e01e63fbe03cc7e5c03308a7875d01399d09b910380713304641438b260e07aaaa022ce6f2dd848c3908c940c1f478ca38136709fed22e5a0ec45591909803b268b36331e0eaec8d591f3579027b630ca91e1f723e6cd4031a801218907f3579cfd50790363e9ea3ee9dcf056931a10c49c847d98d98a2d790783)
(k 7 11 0x1f7cf419a3e1e6611e9c80ebca3b7c1c176351272070ba720702b9f032eea9880c180ff9f0b7353a06ab22dbf23c0e8e01d640387f9ab373e33060571e4a0711e071b8303d934f0c8830309b218f4f05f36323f9a6a8038f17464e42edfc8ceef8679ac181983d90128e0468f910ff4d9a9080d0901c667c1747848c7d381a0ff17092d7945))
(br 177
(br 151
(br 186
(k 7 10 0xfd740903010ca563737e55fcd5c03dc3e067e0f40c0401025167f41b9fdecd3efe68e1f85ecaae80b080623bc830e2bc8b28b1213e1547d85e7046f9f88e4207aa06b1427ee58adfaaa27d3d45e0d473719)
(k 8 11 0x13e4505712020091c4e80b0e78764503aba3095809b85622e6856db9f0650fddb01eff7e07eb7e84f864757459ca8c59fdb5fc7978e79a8d36f7032f39e2cf3c1083f55430d9eda5cacdc2c91432f201cf9a8031f048128a4e86a4228848091ea81f4f0d4740607e4cd20ba3a6a4fcf3f184611bf9bde7a37f343dc591a8cd2b0d1f1931c358f00d5c8e6f9be7a328a2e8bbba2f91e36470186835eacf8f4458d350139))
(br 145
(k 8 11 0x6d245c306f5253c2d01fe5a5537025a70b6af7eaabaa060dce44200c0137570d5fc352f52b001e90dc7cfe60dd0ab8361cee837392d1fd5532920e2611e7207031153c1ac79bc79a11e41ce6a2008038199e6b1f421e4ac9d210d63c5ef7e3546e0703491f00c353540cac0381a76f46b9a9f806354acd5e55d740232b5159050cf9e3708e9e7219d545a0e067c71d4f3fb3d003aacd81717f04bdbd3c7c2e84afe2e9589d21d523034e408f053ace5d070161)
(k 8 15 0x7cd20fe2ae98564610c20fae48e0faa83e2acb3464090e8191585a0e121689e68a859191d65a2b01f5499f00d1f59f4706993492d07090333e1a8320e4390acaea2800a4867340dc8457aa27b34c50107130e5ae06a03aa560780e06004de7484013546e27d541c0cfd74038938a118473ac602c3be24d3c02e5b26928a0f3543a33dbfd3e8a1c86baa0a879588a3480faacee45a9247459f07838480e0478203074f00898d5df5d007ef049d7318fd82eeb9788f3c55931f4f61c7)))
(br 175
(br 153
(k 6 11 0xc42c0702c5c017962f71f302c364cd505c38f878070d078006565fb6a01ea9184955049031fb2fd03ff041f7c1247c07f8faa8a51f47079f056b610ea8269f490c6745b1d0b37)
(k 8 11 0x84dc27442167a05842650737df07f130b078ad0302cf41663dc5c44dc4fe58870b1901c3e077230e061e02c05ed90a7cf40e83889b98922c513f6e1f04261190f73d08721190321a0cc38f9d8056111793f0425b1e8893aba03d48432110653eba27d8c1901ea161a06a38b48425e40b03f1085819e805da8680e9f8718a211e8588bc80cef82dad3e00c32ca9d21373145))
(br 153
(k 6 10 0x11a941c08968484c5f8f80897c461ee9203a3f2165f0248cac5c1517e1ee260d6fc7c0c3c0b1267213eed40d9fbd9958393e09e1d933d08878489e011309f56112e4090f1d6137)
(br 145
(br 131
(k 6 9 0x1788c2f08ecc5cdc230024656119bce80ab421eec647411730e2f01c65e3551903d6f1fca9c8c0e05603dbe28fa223f2630b0579)
(k 8 13 0x3f20f5fe9c0fc85918182f3d19016f26a0033fc7ead08550df68bc6427406fa7f1f96a8583879bf1a4566e08f3fafc0de73c6faa1bd5cbf470470333cb96f05791bda82397ede0a2381bc8df548c508fc8a165b35283d031b9f7541cdb2741ea087a32f37f2215c0f47e687a40c7905f63f20614ebf9030f4023f343d21641e63a11f5514218e84ed696f01e5fb2fb1f03230c69e410c86d9fd8c3f72fc8bec7e6844f769038f0bad))
(k 6 10 0x4f4fccd4508e0b122071e2a1b82f373f91901606599b8980ce69e83c2b371f30888630ce920996888a805ad308c2220165a61111d00a1f3088ac9f8016061b112d094579))))))
(br 159
(br 174
(br 131
(k 4 6 0xac442e0ac0674047829d630183)
(br 116
(k 7 10 0x4382348821e3d5110194fd11cd150ae1e170641e1e83d8c71e8864449e01fccd859ed380819f8bf0f0440459c3dc3c5c5adf8224f2f15c024f2303c7002420564c921e00c3dc278582805d9893234915cd03facc0e9c1c6a23012b83)
(br 156
(k 7 11 0x158dc0c019d00700dadbc3d734fe41f7559a15ce84b02c8cadaa6e222a00b2b1107c3c718889b23013d033f1d57e158580f53f918f8f5402df8b7a11e8445c18e842c0c3c1e8785a2203c560e361d4b4bf0f0164605b195819b81f4b0187a04b4f31f75c5bf06e96030b045d2448f8ce6815b782b5400fb4fdc2c539100b4a48df8ac1f0ab7e5b0189759dab)
(k 8 14 0x334ac114eb36ac3ace97e316fd2c62dfa78c62cc98ce6a287a0527215dfe6d5859a7ba8d729a0c046cc5298154bdefc17561e2e079f45aa9a6856161ae0235ccb6756566e02c8cab59853370f707a1ee5809fd38b38f75bf0302b3d830ac7ac5ab09e42164854c0302cbef1517341c11556720b0a6167a060c88a7fa1141e390b2fbcd19a8a05a9e83c2cbefb446065285a0f07377d00cae12c9fb9a45193646e6689d4b3640eccbec2c0c50b3d5307d9d09582e0319a5214f34fe48a7fa11464166e2967416d4ecc22f69f818560f17a14d111f))))
(br 171
(br 133
(k 7 11 0x427289008ea8ac64820e47c17958ca59b8d8239c8063a23fe7a32226e0600e9f1e0de3dac1bc7c48223e12abf22371fd8071b10818958bb6f98f39e12f19cd00c9c8dcf8a57511c8319398d0191b2b08349a4958492bd5230192b21751d6cb0d978bf1b7081fbbf2fd3ec5fb5d990d39c9b80637e423fe7fe0592b4319cd08ea21993919d)
(br 145
(k 7 10 0x44643b044663c3a978f81db2c8877137e4685dc5032cd433b9100cac80c8c9813d2d76340325686be0caec89cce8314e4049d2b9f00e124bc496723f1b0605706a11f039470667484041c95b3a4788f0f319cd913b006018c879832c88ac67342b171137)
(k 7 13 0x27d1a720573faa0a0ba731a0927e6566f3a27ce418c56ffa9ea3f31b10c481120a3aceeb8087b9a5600526ea02ba79f39002234064cc6727e6be4690a78159cafa341e9c9b9882b910571a2243cc2f2227fd2a6b91cd391e8893357d45ba9caf2f1fde6c78cd89d5910072fcd2fa80f3031765f9b1e0862754c40ca5fab9a25caa061eaaf1aa4265892b371119)))
(br 132
(k 6 9 0xae86e0f8042cc71c00c5f1011f09b0ba1448cae80ec66646eea0f80646b6ac156198d5d0b03242319145)
(br 127
(k 7 11 0x16c7e34370dcfe5125600b0c9b888fa280719064dc0c81945169b888f8d6891e819059588a444c089b84487e84765fb7e108f417448fa48488fa582bd1038f03aa6536266c569119adab)
(k 8 12 0x747448158e228264728426d756114565e08a325faa03cc641c44099788c010323e135507c73703f5618adc870f993c7f1c8901f8d113f1135a5688d582607c85b1a638e9a05632220bc4c3ea445acb5a11ab0041d6fc0090858fa7e39b8b8072b5fd1c0ac702cf463ab67d229a55914ad471140aeb6841321ab6b05c471f42c7c355f4c45b017b67f2564519110ac22856be25ea2293cf053e0e03898115a9781d740b87c8c110731c73703)))))
(br 154
(br 145
(br 182
(k 8 13 0x1da50441c0ed28aa0ec2088211d6b2cc1c32de82d11b3a58f0ec49c5021a13901f147c678082d3900ade841c90a2807dc789ca44ec07e4964d4a5bb5e2c7df9967580fb19431d8d11e022f118495f15e3b1e129e408d78eb0a580458434025a27524c5614f00242393283a2232865607c038a10c013f30ff3b0ac94278034f3b700e28914f009db58560c92b6ec904f61db4aa7983a038aca18a3a320311ad)
(br 147
(k 7 11 0xc59d088180455e3cc51f03314fe62afd9443391918b7e0a0e06b7e19c518c768e21f14433b9d0fed50fd11910479cea8c563a57f061bd306ce94ac3b02f6e1f228078f0f9c6c2321f9c5bf2508a860523a9e63e07985e309fd87f1417a950cba8a32086320fadbe280f5a511058d)
(k 7 12 0x4b6e3b0459391329ac00e7f6338a3b0d66a1945258f0072f650ad8a4a3e0f800e3ecedcc5bd07032fe27998b677e2fd2c7c94e4e15e894a58d18b2a252564462b86541c176cd7b9e5988ab32a18a3b7b4b1b2609ffc507117872c278f81f4f0cc8908a13b1a71400aa88e46b407118140f81c792dfce8c5bf0391f218d83)))
(k 6 9 0x1643f8c8248304864148c82765641107e348d08c7c24953f8dd1a324211c218f0b84968025beefdfc21089b81f8e29c8ac29bf254b45))
(k 7 12 0x59d910c89b85e9100123d53142aa19dc899e0048f540c9d83237a78f85616584331208d66fc06464e74cf04a476a089052347d505a96144ec6645e4678112d2b09e8faa5e11c0c474f04b8acf0ca0256dfa33cb203aa460ed3c3e93f4d38a099d8651d1155030e2db87d9432ed9b6d2225a3145ea6f1d2249e6cf9d019137ab))))))))
(br 182
(br 134
(br 169
(br 151
(br 153
(k 6 10 0x2f24c92f901a259ff999bf62062a00e076232056721a6589f3731e83d9f3cb0f701ab6330e42843a15e8a8432304272658586b28082217cb98212f90cc4b0d3ff3d1d17)
(k 8 11 0xede95c04a42f07e8790b834f83d3908838c85e0917a466c83808d9cb0c82fbd4b1d072ba05de8721c95816bb3e0483818a8390e4f42dc5cee0581ec40c44645ff59c74e2bdcc430d088b70d2d171634e0705f57b11961a2eba062bbe14842570420fb177308b4bbd07d949c810f2c845c2797a884f5f3c8169a1745e0c08f921a64c3992022e423aca0539602030293fb5f17192021ccfec5d3412c5e731600e2ccb010bbd0234f71c8b88639023174385bf074061e8b86ce5ae90c042c004ffccd92174721152f9))
(br 126
(k 8 12 0x5c1cb7638265e80b28218b81362022a017c75513aabda0e830a17c80059474be407bad874038e2e04a7400e48010d17c74115425ace48331708426a175ef4be4d3218aa0762022a16046031437a0fe141c74045403df0e435ef40454be4a401ef8aa648ed88c80aac8b834e58a81853834540c2f15981e0e3b621cc022e12c1e7a07824324b731d0567213e7b41c0f1c230bc4f84918e807e38d795cb39038157)
(br 116
(k 7 11 0x6c5f206444290cef95655d08671d2234f044d872582bcaa79b4d665f6550bed032222500623be01e3a446080982b240aa881c1699356606174e0c90210a5e2cb8e2e09e7022e9e1ee4c867314968428d8c807b8cb2844430739f30b4d1ceff1c732f905ee19738117872f)
(k 8 12 0x940d5c2f97300e4a82275ec0204a0ef7be02e0bb7aa7e93a1752f7caba9486ac18bd94a15785e0e7257806742c55dec2a0eb5c2cef8b9dc15ad81ec464450c0bda83c1b730019f0b15c8c391b2b06985010060e2a01622321565057e12d9580b2b833b81e95073db1036e610c1ee2e0e0572ff392b03c1c0c428b9bc191b00f073d03c455c74038e02e2c878aec83df7f8b8b30f150cb282d157300c0182fb0b07170cb2816e283b9b7803e081972e9c1c0c541359654440300e223b42ae1b30aee15017509))))
(br 163
(br 171
(k 7 12 0x3a969b23a85a868d491f27ca40732b0612bbe92ca3e5f20242d1b1ec18264e8085a386fd1a1f424f9c2a50fab4261f2a27443ef2b0ea8776089d4b41ca5ec8925594275ec02ae2551c7ca6ac9d1d41c9e87cd27be03cf83d009880f8bb3062547f43d5a9792aea0d90c008dac9ef643343d4956bbb0360e5617c0ce9cd31df1100e86008f8792f13ab19)
(br 177
(br 186
(k 7 11 0x300858551300826058095f78aa5a00a7872951ec0b012b0e4ea95158f9e80b18f174e22e9fbc9e4fa2c2a978595a48f205e79808859a4c69f64640563e060ac7c043137a7c671c690c4ece4a42e4047c1f80ae83f70b0915)
(k 8 13 0x46023a0f804ebab808130132fda1512855c04a40bd0cf411616cb8a3ee07c734651948e163291b5e6721a3c97804d38bc2c4c0902c0c4585bcaed08c9880202c3f4e2234b416c5a19740b13491f017161d6240586c5bfe83aba05898c812046ffa02860167e71015d15110161fa15e4c0d80f78480b2ff5d08616260030a754904c021604aac097b09409b301573d0453e8b095a1b30b036865d048430b13492cc727506366167a322b90c10cfc057400c2e54ae118efc18500d5c042454154bc4c058c8720b0131292b))
(br 180
(k 8 12 0xae4c54c40a94d68015d18eb41d93cc54c7548cc731c009497f82481e38a4ac148ca1988520c452630315006ad7400454ec328094d69c83a072c62a0058e1195c022ac6125614b1c06d78852ba14958a9880ae1a3bc2230433ff1d01150190863a0231a1153b054db154390db31d29ad0b10e6385405d9949fbf6863d0a0956c7490ec5431ecc9dd52b4594aa809031c22f1b30ec031900d04854e94b7e8d90e1bed3907)
(k 8 13 0x156569be0e0458e0e260149007a1c708956324e25bdf11651be227a322af5c0b2b5680ee3d083a08ad04c112fd31d0685f4adbd0c51303e47f1c8b0ea1eafa1911072903b2d98e2d1b6aa50fa165607a1eafa8b06c5607a82df47d1a6369f631d9c59fb87627d959a7176a117da360c979c8381c82c558c0bc708b156302a1f8e0e00b1c63a48f8874b2c8c82d6300811f6be838a888485645838630385a22639e8f864bc4c0361ef0a2caf8c8827e008c6077b42605809e8f846825f20bd1c960de163a012315ad25))))
(br 171
(br 157
(br 119
(k 4 5 0x9968430e11c48572325)
(br 107
(k 7 12 0x508a2339451c08958948ebfa0571389d512d09e809bd9468409d785f2a311a4759184b552797ea896861423154bc00b34ac4a6492b1e61f37f303d2a31bf09687ad5c37d690d1d9435845f418bea788a2218af4f2f65157669539256272c13188ab0bd45aecc3955872a20ca5f6a27dc8908ea1fb2a560f893caf232549)
(k 7 12 0xb37e2f71304c13cd3d8010ae241f51104c959cf55c57238df1f5128448fa8959d5ca556a39e8117d037e9083f6553c4ac3864d1b2a09e5eca6f9cd98966f28988fa8629513c0c54ecd2a8eca2aecc01953944e5846d0accbc012325491f)))
(k 8 13 0x19a32220434701f29229064857b3a020b4a419431e4797f11c84417dabb28f83d5ba8313d0627b5f21d8f9a4c314482f9598818910acc45c214c45ca5641f2dc2b18ff882b0ff4aafef4922311708531173d0aca73444668d80f99d4c93fac999b343c07532900b95d646594cd3d03ef09583836ad0b5c654a445ec7b0f85e260ac0395eb94c7d2415a18a6071f0bc4c6407d3ebc0f077305e67d530895e130f1ec07112b29abdf))
(br 160
(br 175
(k 7 11 0x263d194182f133f04271058689119830158581a480d03193f3101f0980c02068c98b2822012085e320980c0586808fa49aa08435c4130b73c7016195bd484c459130628e0985826e602c4c0947ec841602923e0ad0da1011745d49c905617bea82cbc4c10a89c2e60071c2151491440b0fb418135106c048594c45c13412f9)
(k 7 10 0x11090221cd4734bc4c5ac58ac11ad03357e446d43e25e27be6483c9202b491f21c5cbc4c0997802475a5f218803ddf030d39312b0640681ca956ae0b2925f2ab0102bb2808b8063262ba0872497aa7d8732f9188e757661693ec2db3392f1383))
(br 159
(br 175
(k 8 14 0x2517cb1c2f90be684ad31e861417c89858312f90be4ad7ba100e3e312ad8f430a2e8b2154bd7ec59851318858628e2e13c7c130f915626f619bc3a2188623f62e2232ca3d81597898c4be47b04cbe5040987c8ab137b190cd138302b850c80f1227560c61c3103c702b17eeaa44250b1331cc4be47d2413026313397c8159789d58fc5c0459cbe5560ae244a4faf8a484a6488858628e3e066ea8f8978982262327a094f404c5d9c6389a897c807cdde331759ad7b00e92558b8074901d5a5e68e18ce80e4a026630e01cc40f1c7cc907c1f37f101f32b07e1171129)
(k 7 12 0xad8d5c2b1b087172fc906f00c562c07c580f6ceac0cacfdfb416a68443f13444aed40afb46c4f16979c8382b116693c3d9796d681fb8ac7c7040e21c2d5f9b50111fcd0111fcd3f705f29e87057b68b3f70b1f12f13))
(k 6 10 0x936aa515e16560af0407c57ed2403d461c5c520b5f407e84b62c44cd16959789825edd382d132f01f17b6323ad))))))
(br 131
(br 171
(br 157
(br 137
(k 0 0 0x0)
(br 200
(k 8 12 0x59047b2ba883652c4f77dbd3c02595924488447d8b28da0812075dd8fec8c2595bd92ea3a25ab45f569c8be093650951b52f04165d304df6442f0752c4bc90bc5f049a52dbdd4b43a968ca0a21bd643222451c48a3c56d648a38ea3b1dbf31f70eadf62a88d3c5a27d83790c7bec88e3b705f243d15446cb623affe08d7dd611122368e10ac417c91d03aa7990979848f8be13c8fac3d047d65d651d2c42f323091be40d1069c6f9df17fd29c3fcad1f547cb01)
(br 123
(k 8 11 0xdf0ac04178db9ec490963c04593d81e16d285b12128b8f9222d011f365091470105c3e872c825eb2451c05bc2cb29ec0b968f885d93289491eb011f3210ea021d4045c411d8821e1761a030a0aa023faea42008ea1788ebc62e84b1e9ea020dacd4a0d878a08fe8154047cecc4701a1f3b3552f117651d085d93a5662c978b2db84c1d0557516a7fb48b80e9c86856252382e3aea2263c892f19101ab)
(k 8 13 0x3ccb623a820823a722f0789680684918eadf607cc8c492f30651f3679195dd8ea2dd4425ab234f083113042449470d2d0b78f502b65417d03e6510bb285e7b31a1a05d2115b2c69185587ce78861ea596e469e61ac1f2b651f3751d06f91f07c8f987b622e91a1e21447d56461f57c07fb7a3824b11d754f0864b751563fa1e8f8696d0808230bd9545be2447cc9e821c88f7d91010369e22f07896815594948c5f666f85e4a2da113))))
(br 163
(k 7 11 0xeb9e4911a751d39003c208c06b6746f9497609ac9923a01bc1bb3d17c06af86eedd23a0232226f9bef60d27a2d2ccaf7c078d98462b958d02d03a1b89d80c180746724ec649d9280e5a21423471b13c0e239d0ca1a231d01ab)
(k 8 15 0xe80800b28b802722f48969924b561fa878802b1fdd92f5445ea8aad78053cf22182f87fa1c78a392196bc025787f76467a54b0ca6f0714a2a8fcf64ec52918465e2078f98960391a79b2d78b78f2de84182df3277bb2029e04286022191a431fdd90028610c043421d7a5d28762f80a88c8e805abf25e21f3b7af05f0757e4bc43e76f921546412d0db99222d2192ab6e156bc5a3ea23173c1585766be92022f56ea0011907a0119694f0914924674054e0c2ec640f9830111df)))
(br 163
(br 177
(br 186
(k 7 11 0x55d9811688155022025a0e4f5a40e5ecfc3d1b6fddf05aab7fd0b5c41683ff9f55893f3b08b2f1000aab7d37643fc442c3d8aa182023645aaf68bcfddbc40ad54f54e2a82b553ded0f4de25f662245e34e364e41c4fff14c5a1c185081a7314c5a185c11f73f25)
(k 8 13 0x647c761fb65ec349f989d65c5016ca760237d3c327b01ed39cef895718d058ec041902c7211c4a1802ba40899fd081697c48017b230641e20942432ffb1e0031a3a1c82aef8a1718d897b3116a1808e74c40723fb431a3a02ba1c954023399e1e25a27ae3d8c423010fc1e20b00b19e34ebfec7846188b6241ec6a26bc50c188892f51d015d1027e608c502020789689888653f0269fa4a274077c04c5f2ca5a16ef88f5404c133f73f6f979c85f9505a5e0488c2d2f7f1130a2de010983fc134bdb012024b0021d1f653d0b2b))
(br 174
(br 157
(k 7 10 0x27e1c1e849ecbc208e9181eaaba84ff65088f684043f22ce45121cfcbcc703fad5521c7c6848c4c17d58ea2f65c912cad27ce69c0f70e4cc391f12f013d3cd3f7b6d4871f100f33f1355230965a14a7fed9571d06f4ffa5294fdc5a07adea2f54ff2b017563)
(k 8 12 0x88c1327fb383d01002ea00918eb18013d098328e804f4261ee8d096eb4a323d84c09a96840e3604dec166848c5087838d8880789c3804079943ac4875895f1a16f046ea023a0e53fcd20af04720e36c67e0388cc903c893b104027a0e3a0830e6280d281900f856f1413d071788c6eac0fc1ed3dd83c1e1c64c781ed9ba88c365618c8e9420b251fe74c7e08413d6f071dc7))
(k 8 13 0x10d2368e1d8be5b218fb2aaa7510b0a407eaade6393b8918e63ec80dc583fcee25569cc7528553b89ed0700b5a6d694a43c417c85f528e93c5f27b3b011ef7c15654c65f203e38bd1d0dd5a08318e849ec6201f14f5411d1b0ca3a3da382404fc8c07046918e80ce826baa7fb7c5def8461497a8df6314e080bd8880e651484fb2808071300bd89f651b633f0c908c0594753b56168a2035f475041f32381f365090f44402c75bee20ebe80b659fa10102c84878be9344c1d404f55629026fa9f65c92f953)))
(br 162
(br 175
(k 8 13 0x310fcbe40444ebd7fc5ff03286b90ca235e5b9f988e81f9897ca7817070f25e2601b4a62088997c96824486060c4097a85ca6948b5038222408a40cb2aec3ec91117459d70647c8d918331081655d84091ae8f81d65036069417984eb852269798265a11c09825d1d11b303bae1f0363b93420842165472348e0853cd1a3ad608cbcd761f09a53922223d1c262381312f91762225c683a810b5ff01)
(k 7 13 0x74642c809f8898b7c07fefb2a4203b2aca37e55aca413cfcc5cc136f9d45a225f20267e2d05d08c6a49a404be408ac85f196baf40427e809688101004b5a4044657a02161237a020ebd81159044748f0119af1ec45bfe81b197103a471906404850c3f5d8d31011910ffc9302020c75b8d8b17c873919313f4330087cc3e75c010032302c7694fdf83))
(br 160
(br 174
(k 7 12 0x2872b44c0031e3b68b1376859da0e0acbfc13a703ea0faf68be74ee20027a175f15995883a774869bfe9e7b45c27160eaa05a7366439476c0e8493cc91bc41d44c91fdd90acae3f518f660e7a00ccbddfdc19d38b07550be3f9b52cc1e1c5c2f90be4b48b27d8f22f9b387132f01c09c381fa97ca980da84f07ed104b209c38f885f22ac053c17cd6bd8bfad135523)
(br 177
(k 7 10 0xba02008997c8f601f04f6322a89988132f92d04c2e7904cbe43d84e1c19013105d1e1300217ab072d690bc71231580d2a89e64602bb1a1544c5a2443d631ec1dbc1917c323e3658d8e5f27b3107e5f2269e1543e0e0f6dec10faa918314a9c9c4b30f838689d219101df)
(k 7 11 0x910be421caac6f60049259212f9313f0267e5ff0fd415b66e21a025f2d2009bd9e9f9884f849184d7fc0fc5edee262107d81f73e5f2161fa8328e97c9883f50ca5f2621a0f67e625e1f60b317c92f91fa871110e3665f262431a0042e7a16c02f62216ea23f4f648b71fc38983dad03f6922fd090891313f012f9df)))
(br 159
(br 175
(k 8 12 0x4cbe4088c8be4649282252f60c8279b28880fea798894bd979dd82f9219104c7e00e36178b888c80707a7e837f11f5176328301e8c97dd8ccfd6decc4038b8c9b73247cbe4b40c5ee0c5b868a8c39799897ca793a1827a4a1b65e652569ea39f9ae07488d7c125246760c2900ddb2f5609086a87c9083fd5476b20e2460ba9297c9b6a10b406ed949ae7a5ea168191f3d2940f92d8c9312e6ecbcd34d52b29c11101)
(k 7 9 0x7b1ec443de4846265f20c622f63d87b632f9064f6225e7762b4460f4441c6c17c94811a6e0889798752f908e0c0fd08b9c1d9112b0102580ba97c96807468be40169830053a11a0dec1180823014ff2f9634f))
(br 98
(k 7 12 0x1e823a2784943da820f5d5aa69eaa13d4dd6cc04b5158750d9581d0127a7e809278f8802ab5e2dea278799164589f1effa27da88d75a58763004fd45d8050e4fb51ab164f438f881f5b70449e870f31ec7baf11ee1c27a6ab43ce9c4f2fb5513)
(k 7 12 0x2e02eca5766aa2aa584d137688b3f71f125887e9005448b13d344d54458992c0127e1c6ce69c4b0f696ae0b58c551ed2dac2d17cab66a6021ec56d5b1c5d5462d282acb5ad34b32b110854ca51c9bcb21e9792ea0a2b287093d81b43bd875145e4b50e124f631fa82ae14b52c2b17c90f627a88a611109fc38b7092d132f)))))))
(br 169
(k 7 12 0x178164a060d22eb203c9039c594ad21eb25a8510f0be1a2f16331d0bdcbd7010916e5c9958c2408b99a4731a7640551c262f8420d7dccf613016be0aa382342b9dc84eb8965ba3e4ac97204b281622021e203423106566983aabd8511b01abe46121189ac82e530102e0fd3d82c11c24be1b3ed205816be1580bd35983aa81107470f0381)
(k 8 13 0x1646c75ac8052c1463d2c1303d2c031341e2b1355a70b01f11589a892c3a1ac2564b507f296aa065e078920f03288511f12aac81db51bd552c8c030921d18a452c05dc046062476c67d204edcbf5ac2f14946a9804d473466e58bdc0c3c49324d6059c5244413018797c81355026aa0e01c26aa09a8978853f36d8f6aa46a64b020e2d66207e5ac1f9495308f6a1ae627712d4c050e3412c75dc490963a22024744b216b53af0f1))))
(br 185
(br 134
(br 163
(br 180
(br 202
(k 7 14 0x1c781f6fd44808a7a8fba77946c2b18ab41b06c47afcd283fca060fda0c8ba963daca1c25bd8765d9d01dd2b42e404bfdfc01e6ab4bb6633544034fd0f2ef664580dc2b073fdfcc316fd0eefe7661d8f603008f2aebea0ec0705fe86943f9dc03312ff0c4ef1ead950066200cc4fe401988067f25615802ee06c0cc63c3ca581163035de50d0561471c2b9a0a8798831835d35)
(k 7 11 0x393201ea80f854c40c2c0746dec0a844ace5551cbda7ee060e277540a9885803154e839ffbc831a500746dbdc067ef4a6a1ee7431030567fb1b01557a10335d50f0565d00cc40198974d7540198858ba7b1e53a3202a9d2b55030783))
(k 7 13 0x64025f81ae80e8a7279d9ab87e037e2187ef61f80c4c18f8322778447713cbdbb838e263039017b770f48bbf032022ea7a390116bdbbe78110eab21d39003161b22ab2f73a2743a32f2da0f5a3684208406660c174041ebc974660cc43c9c94c44bf09d7b75a511c323cd5889088f8c686f6e203cc6475acbd87b711ec319d210430d9d1b0139778d))
(br 169
(br 156
(k 8 12 0xa14d0b03ceab950c2f8e8dee96623ca88f4a1a720b46c768dea9aab5232d402e5e6b6637f7fb04b1788cbe4f36b7e0042333b59d0b020c58e93a0213dd0b4bce49423194aca6179bc86ea199a4114d0174fd2d3992ad272f60f7c6a11ad442c15544cb6aa1c580ced4ffd0c3df69181f341550b01324155a45dec6b19599d07543193d84e8f63eb2617c59d46564410676e2e0bce44a117b2d7907)
(k 7 12 0xc67439188547b0c40c447718cecf93a0077b7f3901efccc458796a9a264a008b54d0ad288217730358b5283eed4d90ee2ce40ba6859884ab98a256ba324f2d65fde83facb5ec843dfde8586bb7df31911297c801caae81ed0e740bcb4e4798f951e47b9d032f31f7eee45855ce81ca96aa50b56b0f50b4d5d0775))
(br 171
(k 7 10 0x573b662747cbb2a4eb1d58334bce422f620c17a19c9583ccec98e6549dbfab0704a2265565eeb4669ea0c0d43c35019ccf81f6325ab0bfa707fe736e0e4e8073d0785672233e0e4a62c8fe661f42070e41ced818391fcd63257bdf)
(k 8 13 0x7abcc600b84bf65ad2835a58d5b0f3265a8d6943517ab81e2e0be1c02066a25fa07a0801711a8bc5e84330fad9089813a101ef6b60aef6415b31b24744108c3d42305cd815231d011666b2f2dad0e275ad00626ac8894ca6e0ba8393a03c4c8833d285f243f8b8e22f3a55b318170319b22e23358d2464aca98385f20be4ce841ec3ccdcc4d02d4d07998018bb3992171f2f9a11f49ab622178b2bf291071302f337b17c814e84b6f61e08e84135b2f959ad25df))))
(br 166
(k 8 13 0x1cbb9882839d71983183b9c701731050a6320b82e3858028b80c0523311a312a60b854a664837738ed26388c26a9c4854ecd4330c999692486a5ca480b9fe9aafdc43f340ce6d2404017700501ed918b20f9a2b2466a089ef0477f763ef4e48a5848c9c4cd80a99286695817cd0f050e34a1ced88815828d74d128148f6d4ebc1b63fa06220d54c5308cd404230d3262e2969cd5231fd0325046553308d9633013640a6470bafa208d54be666c87ac86f9517db6063b8cbae2f81958b8282e1ecac76b95905cf60bdb8c9573503156d)
(br 162
(k 6 10 0x16e02caa44046917f8d65b4ce57b8800bbc6abd2402d79840150c6d809ec68016d888920b5e42258610111d28d70518404f401130b53)
(k 8 12 0x36a623131127626da226a65d919a83b348989a961185cce224ec4645a9ac9ae6819cee67bc3b1f11a43c140f1e82e5e2302e0785e583d6f08f6d2d5402e1efe5ee0be588f235935030ca248360bafb5a5c884711f653eb2199d62e1aec8d73e9736027702e6a910cc2e1ad2c040351f353e3bf5295c629b4afaac928c93b1ac911fd004140b85a381cf8f63d958f6760103f70b1ca38d62b15405ec816fa9f47930702a172205985cfc9b4800f180ed2b2d60f2503ad6d))))
(br 171
(k 7 11 0x4b0081da5ee9ca4442a185f01214752cd6341fb8a39e6a25e684b350103c1494036f67603020c83f45f390560a249d9a8023b0499f52447d64c249fb8925e26ac64b8633849cd124057c12cdfe435f49002e2cf1a10dc419c752cc25e691af0f1)
(k 8 12 0x12c93d5b6d600644992473d53d49948eda48494b18a422491b8824959fb849212f13512c2ef4690b26a4bc919342d6508354b8b0bc42d240503a0aa24880b0a99160acd73c09823132fcacd73cd2b205951492f050f005f08a705713b3043600b4e164602a7020cd19c6a4c187881a47622008be691de6de9a8020d7343c971c01587147608c9a6361245247608d3461046c2319982e0858080ce298c94760957c71af978afc71a180ae35f4d0460a0101f5bf3ff1dc10b3553c3))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (150, true), (135, true), (143, false), (130, false), (138, false), (148, true), (155, false), (167, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x50008100000000000000000000000000000000, 0x800800840400000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1.result

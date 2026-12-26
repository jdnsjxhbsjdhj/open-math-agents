import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 73909 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 124 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3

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
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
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
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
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
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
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
def choices : Nat := 0x8884412237a84c3a087f829f2028b40c2a003fc06040f82c404ee37880e25067dbf4330c0706c0826853b5fc0669be03e2f19bdd1f0442c21d2e76f8a59a18093bc4a140b05dd62c1eb84423779031e61a773c1ec101e3943d00750adc0d77d0706ce21c88840312489076da438d5aa4f733d15cd17e36dac28282f9b2c6608b870a223a35127262afdd845182ed52aa540e85adc74100545566105bab42231c649e3c8fcb03421b0cac48682e5786c4da547ccf5c360a6c85695d96466a2cd8498329757ab76917194a3581a09a7b4ba45625f38964c44a3a1e15e735a984d24c6224d8081372953a843b950b6c95d12cda67289096c7d291acc0924f98ccc7e559d54ea1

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
    trail e [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private theorem k (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState (140 - 5) 279 (0x400000040004100000000400000000000000000000000, 0x10411000410010010000000000000000000000000) :=
  (br 127
(br 132
(br 96
(br 82
(k 6 9 0xa23a9280ead0f70ff4254b2106aee0a2a40a12982ee1fec8e7e1ee5f2026086a00d983e2f351250ea053f0f72f03fe35c10d43e0d250a7ed004716b893f0f76323)
(br 66
(br 117
(k 7 12 0x2a8ce471f406b42908b3f5153ecb190a670791c00c292df41f91c049c18c049e9cac553183180d3c1855332f907d270119a3a18a763210c66e3190e9c43ab34c634322c64d5dc05e702d2aa1a404761a404be401476323)
(br 110
(k 6 8 0x3807191509c0093866fb4e11c1cd50c0f0041e3183d38020f5f05ace478fe8ad639d357710b5a4311d5aa16323)
(k 7 11 0x364358106c940118ccd0c408943c8b066aa4a16210ade70114e7fa03a599a1978ea2f03fec6af152044a4a9a46381af095d4842b43c6b82ee9e0024b5a608958c17db050bce632ac086a398cf423d83998aa40c280978950092803b9c109d335581af000c69ecfcceb9071923)))
(br 74
(br 196
(br 159
(k 6 10 0xa8173e4c81402ccc94af0f70c8fb89d00c4a467cff402894b5038ccc82c0537851222a07d01373b054b)
(br 163
(k 6 10 0x14978f4388f67c4cc0948fa07c4058c0611664472bb617c1c163d832f916c0e3de70e2020146e52c63d47)
(br 167
(k 6 9 0x52909d6c0f9197c847ce38a386e3acc84a4b3191ca80a2974c3e3de03a9437791c4fe5f4cc2d82b1907295f)
(k 7 14 0x13a9e21d787d5de5a9c3d55671ce1c48e0de41ccc3d1f45bad7fb096250d1e8fd8057d1ef781f707ddbf4ce3ea2da7dc18557900a5e6539fe04e861193e0cbcc23950f58c2967af5106fb3e60f47d3b451f414459905805d70580e4a465f211823ad08d9cbc07cb39bf38673b0582b0d7104e9f373d4701))))
(br 70
(k 6 9 0xa2f04fb3c29facc87fa00e1f5e962a08ece3b2f51a402633f51ce751285fee72fb39cea257f1b30d2259b2f5ab23)
(br 210
(br 184
(k 5 7 0x8c9925224ce6e5f217f389daf2f84375673539c2357cd81f5018969)
(k 7 13 0x7d48f3b300fd27c70f90bfc0b07e8ffcb51f5b302c3e67c23ab2ac5ed2265140a23178012743350ffc355791c3e4430be06350f9c90f4875736023253f55582f0bd2d0c63229b87c8080202addae5e20155a1f25e06761d8d47a0a92896860fd9bd42f31ed9801372181effae7ea1e80c473507b669fb0543e4941e8bc8e0235439f67))
(br 28
(br 252
(k 7 13 0xba0f1a82320cbad5470dc3dc41fb01464d48b0478ede20f90b0108c7a0b0bd93ce4f999ce75358f1c47a079d42bb51d72c75a72507e50d9c10dd416062188faa3391e7cd4150c8dc3e6c13b4dd42f129f25c4373d79)
(br 238
(k 7 13 0x76961d80f16ac481e28d677f0644b0f0f4d66f1c7902f9cb2d808b7a6179a823af2189b8d375f57fb1fcd334c1c88191b97c9d58e3c11809126a1acdd58960f9097da2f9b304b2f34af68023512f4ecf1c3fd0024a43b3a705ed2359bc9)
(k 7 12 0x324119a64a43c910eacec233c93a3ee1d8024eff1e013f6bf97f948128865fe52fece004bfcea0bfca4d63c232441a4a0bc050cef1c711d8fece218860a2f8fa731d1eb6046960cebc465e4a0c65fe6b979978c86635439b)))
(k 4 9 0x19d5610c16751a8325fb76234d6d4015b8f)))))
(br 50
(br 70
(k 7 14 0x114853c43002ce460946a469fce264252369094ea06128d21561e664243293ae58eb4e17d847560fe48c429e2ad2f2c1090d2c7923a79f717c9e279090c0734a6c01a7236b6309e9644a19521ae24fc8c3dc0ff928d9af3648a9e5a03f2c3fec61f915)
(br 84
(k 7 11 0xee630d9250f150343fe0a8c61a4a348042d929d84b37560687fc0ff4841afe23a88a179d79feafa87b92a4a7e9e087cf8e56a7ed4e704f3e76b601ec7261fe895835a07e72cb7ce7e17c955a3b0783e43e7a92f1dc6a3baf80fc80bb85b01078343fd431f1ceeebe7ea937)
(br 80
(br 196
(k 7 10 0x323300d3a0216001252f0baf29c149d0193a0681b185c938af27ad1fe8683fda7256b5dc04129780677004358c9d1dc0425afad4b4f0fa07330bd5e0716d7c17c2e0cea7fe0358d1e65f270329c5e0588ede71ad690e3b2251c4e7253fd11f5c710ec943f90bad0123)
(k 6 10 0x4486c3b04f011ffcf85e7fa1f71c6a69270040a76de1f203eb129f1b1b69e2736c23690dbaf0127896fa9))
(br 68
(k 6 11 0x1bc78ce27af8816059f63dac670012f0b0eeadad3fc13ced1e960142f4300a768fbb4ba72dcfb9fa8c9352f8858f4f111e6a5fed05aac6c030082d5602c063c0b676f)
(br 182
(k 7 10 0x22c75d97385e5f60f8ea4bda0d2de6e1b91dce2f901218be2425948010fa72d8abe73ac799c710c7928da77900363af9b9f713603c94ce3eb525394f123480e6f240b0f5e42f818161e0780949f81163ab3ff)
(br 210
(k 7 11 0xbe62d82002ee3e17c5d38023d218025fce179a42f21f39d427d69125e1e4a33866af2f81eaf2fcd99c0cd203ddf120201f4e02030063cce5786a9f373ee0a67402bf8a43fe025a83ff3667032bce68f692763)
(k 7 11 0xf42f98b0f43d8b60ec82f0b3a85e7bce1e90c2f21f385e1e0780dd4940f03cd7c75a89557b483e6ca45f3d14fa62f81ba84b3ae387a75a701475af9b9f7095a72566da423b88f4b529011c41ff75032763)))))))
(k 6 10 0x7ea1c67cfe6b1b03fe0522a790c2a5591c0817a1db86354e49567fe0f7016dc6c1da790c2a1d9d48e05bfc05247120a4bcd369eb71b0aa461581087524f2d5f1)))))
(br 116
(br 196
(br 74
(k 7 12 0x23dc0e5e66149069f3b2380809404a4be48e75990de29f238086863953481f633316c8e1f75cec62a798767c15b1924fe449085d762b1a2c6102b7d97c94809b83e0707414b1eb802ebc287c8c1602002eb8e87ca4e2c69569552646e0581efb60ec14dc7dc95003235e339f014952b2558c068280de81a378506c8ac7ec36bc3b054b0f)
(br 66
(k 7 12 0x2a07d6c2ddec7cbb8de08e520e1e64598e940134e080fa5770500229415732a460b2503e073305e5271690930a1f010cc021601cbcc1017703c55545c818079dd95655a45b21463458282d0f39581254943c529687563bd03e050f339cab5a08c7d0a05a58133210143e2175ca4a93b00f054b1f406b40501e0a1fd701e0a1fc5630cc9d6596c0473952d37)
(br 50
(k 7 12 0xc95690d2070f30e7b6294fd29988e3b0461ee4cc097f9d46906e084cc097f9d6941410aec2d27950a54b95b134c9b95690ec07b9ddc809282d0b47c3485294b65a1683dc2c01c94b4542d12c3dc36bc12b141eec60696ba8c631d2a641a0a3075cc1c526c955b109680d4b0f7770f01f0136466c7ae03ec7af8a07d6fcb2d8094ac1952d37)
(br 42
(br 70
(k 5 8 0x1dde8f84b95251683b128f918540500a5fe527199)
(k 7 12 0xee920fa3e46bb190816f41d48f5c964c7f55284abe0f82c0f7725486b4bd078144a02895fd4be0169d7b4bda2558c3a82894951d40a2563a57f52541612918ea5fa079fed684abf2616c7c1f2301f55010b254950f0287b2f9079286d487b83a9640cd32a1d67ccc293a828053bde8ea0b17ddc3dc3c56ca82c008f9d48c942543c0b332b318250b0155c5))
(k 6 9 0x75c51d43dc12c3ddc01dc90eb95a2ae2a4c2c25378877523a8953e63a9fbe281f1297852275ce2eb80ac0afc761e5abe20ad0f2a8580f2a859d75c3dc85812fd)))))
(br 188
(br 165
(k 5 8 0x9d670f17481051bb98015deed8c2303014b21181e18d8499f0faba4e074b)
(k 7 12 0xbca4160ccbc85832743313b3e5b063fa441bcec2b993a149033a665ece39817722acb4342f0705b3e5d05a1b3ace961e096420d5d12d6c31828661612d742f79512ccc84478a139bc5d4b0dcc95e2725ce81e0299978185b4b254b41ccb65455330b01f2ff1325ff021b96b981e052f2969))
(br 180
(k 7 12 0x754f30e96a167ea07c8ba9f30045eb655448e7279d28064702c06b43e43df0c1f5b8012938ccc099a02f343a668769c810eaab693ea00b881f29fe279c08814f3a72adbe48e27529d6a160e9c4ea598742e7fc0b35ecc53bf8e9660f8ecffa7f87b8d002ab9258932033e3a8ea9fd029283dd3cc2f03cae9400859d4e35a2e8d602bf860e8015510a64a4557181c5)
(br 192
(br 88
(k 6 9 0x3ade0ecfadc01129152c01018d88a0da79b184a1290825cd4f302a0048c2adf25e2db1d812449100516cc25b98b7010dcd2d)
(br 208
(k 7 10 0x2cd0205d0dc3cd40a7c86f92fa8ba06929fad9802488f80f03cd7404340125b9e6874b40d47d8bc2798b40400869642c2a7eb6e00387b60df6c16034970d44db0fa8231fc307d46c7402cbfa021a0e829ba5f70046b92e6ffa004740a88476040060c7c010dc3c7a9)
(br 220
(k 7 11 0xa73f501475ec0873401e21f8ef67eb964ad396802a3dc4bb37f137e580d5d02d380d02e6acd3e6dc028ac04815b8c25f07c0a89831d06aba2f87b798681084ba053fd8ee3e5802aa0174c3701a7a9)
(k 7 12 0x409863ee07c74fc43d87d9bcfd40101e2028a03404bf6c0bc740d07896bd86f37186f6371f50742f1004be0fa8878e18014f30aa1f8603fb2a830101a887d05398eb781d27988414017381dba9c7))))
(br 176
(br 208
(k 7 11 0x2896a7254c8d47325ca92a4a82f15222bf4cbc1482c970602d444f305db8ba952d0d9d12c0a95990f1cd3a09e645e06229061e6e205adc5ab5185079655af0dc2fb9bea405b72fd1c69e3fc2d4343c0d492640b0696021d452210f05732051247183cbbb1c49d0f18ac22ea48e60f83cb2dcbf5bc71a70e61e715533)
(br 232
(k 7 11 0x2d7f0b40510a9cab8a1481a1f52de002dfae2d0741d6f0869cab8a20c9e61d0ff078d49fb9960e6ffadf5e206ad50787fb783c6a4028a396556f078e287c81d1a996527ea13cf144f3083af101d75112c1f011d6f077cb3f50e969b8cd0ff03c70c4b055330ff2f1d03c4d30df25f13f1c50ff2d7b)
(br 64
(k 7 10 0x3b87b78f6b50756edf96038f61f4e02c0466aa059c4032d4a21ede028dcb55d06f6a1f961c5749d0fa70be23a40a8aa96ad50785f1d13fd45bc009bd443c53c5fc14bf82f337b03e51a2eac4950f0dc05bd6d40f1c5fc6187878807337ba711a1e468380f1010ff551f5)
(k 6 8 0x1f0155bd2fc05b54b2fc0d45de97e5fa1fe80a976a02aadb8021b1021e1fe001833ff891443c40f10fb1f5a9))))
(br 161
(br 151
(k 5 6 0x2ede81a991557c5ff44cc181e4763db099d769b180fdd48fa9aa29c79d37)
(k 7 11 0x13e3723e4b66ac1d48aa370f90aac692132de6e551560c359d470dc0b06dea143c370d56f5b148d4be455490b6de354709d1fbbd3be143f0424de8078fab780f1f55b10752c95f17fd2a42709ea71c29c9116af6cbd376a41f1f47eda78e16e49b8920788f8907a63753ab6290fb02c25990f9f0f3))
(k 6 8 0x699a42553a66079fee9958d30f00a0e662c9edf44fb48d49f6980dbd5f1487ce9790a0a67f4c11c3ebc0ad203e75be1b97e9529f61b785e6595b351b)))))))
(br 66
(br 121
(k 7 10 0x3b82b044a07d8259055322c556d91856047900d742383894cd0c014048c5d430a82af22c6d4b6c910c3e4270a90ea6e68428c7ae459179095a2a0d5e72f31808de66876e06ae62d838a8213302b961f5d432d)
(br 101
(br 84
(k 5 8 0x7833af9b808f203ae83f5f608b8425e07804c53537cb2ac760089d5f0f3f5b)
(br 72
(k 7 10 0x373086aea16e941405016745e07e4146e1789c70f396179e69c375c93e49625f0bcc6f491f30c059d1258602cec4b087c8554909c17a76f1002de4fd17e74dc1669d25e4012353fc2fac5a64f87738a2194c0579ab)
(br 88
(k 5 6 0x7943491191e538bdd16a60f87e4d31a9386a1f947ad05)
(br 92
(k 6 9 0xaa860031e2e2c4b235cb63050bec10a47a0e1e8a486bdd33f1622e7900e52179edce28f2029e74c9d4a98c0405358f1f)
(k 7 12 0x3529c055a0072c2fa3cd69d8c0134c6b3e31ef86a1bb04049d242a8098c8c3505c04490f2f1f0198a47a3fa63549750f255490046a31e99ba1853b1bfa8011ab186a273f7ad01e561f2c45e2e03e9d8e94039981737d387c049d358f05)))))
(br 91
(k 7 10 0x22cb26d066b36e096b255330aa8e028600ace07330cc2cbccb2f40cb755490eaba19150060f144520e09e9c195101051650c37a9fe86301271f03e024ada827cf68fe583e0c83d3968be4302867516f3bcb25fb5b737)
(br 151
(k 6 9 0x7c34838cd545512addd4925c81cba2a2142d2c8fae85a326e18d56a17b08b2f5b50dc8dccb2d9b5422e0b6f6661d4cf4c5ce996da41f124256985015523)
(br 146
(k 7 12 0xd3019b4a62cadcda36004528e00ccc02dab7430b2660fadc1f2d211d41b55172338a165e15455d3330970609d7adac6b70118c3f6d0349064542f0d85b293f0292dc689cfc2fb9030539655478038d27e9f99855290170407250aa17293f22cab720205b3f0503116b66dae554c10f8b8083b5b23c842e03aa99b680725036d20155ab23)
(k 7 11 0xbccb630675bc763ea383c9397994ec628aaa4855491579cbd0c1637886148d67c3f33ef802a3d9dbc14828c6867e4f8a2d3705cb936a869c1fc7f852890067e3e2730bce3da4479483ad87333058bd8f290c26929075523))))))
(br 176
(br 101
(br 64
(k 6 9 0x17012cc3c2917c3e6c370fc5c176f0142e6a1085ec402a587e58421a9d414211666a0af607f34dc750580a6f1c3088bd381f0285e5f7861755)
(k 7 11 0xa1e94cdc371706f3a4502f9658aa8fe8171be593aaa3e49a6fb42207c4b639a81e2039607c3c1f01551f50f90dce23500a66010797835609b854052fd9d0156256b0405167c1ba7c2f879fe589f1f8784f99f359b2d))
(br 91
(k 7 11 0x866f52224fc599f54c08057fd34dec2e3084ab2b19f0543e4608157c48615a9a10954bb502d7aaa279bb46fdb2847d6a40ccbc2c0b50d8cf855071f4995f0580c7db82a152425e078ae180f15cd016212f3b5526e2e5a05d6526510bd42e513705e42388b4ddbd42f10c145137a710c4f33755c5)
(br 81
(k 7 12 0xf06e7a0b23dbc0f0df6bd51479be59163727e069c04196553d51608082aa8b050c3503545820de027a355f370f906601430a62e5523a9a10f4162e88c161e9bb782e39cbe4866f9605d8d160b9bd38161e82c3fd540f0bc0c44991548c3509cf4dd7f140790c425e49093825f372d)
(k 7 11 0x2abd918dc85b7022d49b88e14eb420a8dcb4d59909b2a9483816150f018884a178b817cb2acf84a298b84aab5265a181e2a06af45fa2c416976a05aa8de1483c76c0fb0788fad481605b78b205ca2de179605aacf802358fb702a6a00e4a21150f085bd421218350f15cb2daf))))
(br 186
(br 121
(k 7 13 0xb3668861290cbd54400f6cec37b1e247752094a6463644a4612a18aa1602018d5767c59b780d4f353ab02f0b551bc4a0a0f84a1a0ec424a0b2a156e57cfc3dc3539cba860aaa72a738d4e2024615a10065f10aae82a4a212d)
(br 101
(k 6 11 0x14e79125543b05092aa0506f2262814fece0c05015bc3702d3b183f6123d823e1d8288e54068b4dc1e9b8151e74045f4a83b053555a62af8aa80d880212e548f010503e8a9d3735)
(br 91
(k 6 11 0x175240a5f106ba0e0601ee760a3cad4aa5687b9a9318e845a1a920951f7449f94cbd4cdc5169b886530c64a0bcd9901)
(br 81
(k 7 13 0x14c7e46550d4dcba0524605690b6ef832540a7e0622314c52f5510b6cc4c97f82942c55d124ba314f45a6e05b5099ef45a482324dc9283b2f0a525e40f4be5667e21acdbca153169be584ca4ae9e4b3299b8a6251d8d4169c3f3163c454a92ad68f370de3b2563c946a0ab60936328a48bd0c29d09b8d21a5bc9476460b5501)
(k 5 7 0x2c8da44900e4a4602030460200dc974214048d54254c9430a2d375f)))))
(br 196
(br 146
(br 167
(k 5 10 0x17215248431782362a7fda80ab65224814ec7c62f69445a0b2b1440f0b01e17562daf)
(k 7 13 0x56bc0ad170785ce978766d3b828aa25148170294be825b94b2320c516362aad24041f50c25878bcc2cbc1f1282cea46148281e8fa4815b41dc3cb975192523e5e3aa49de7d05c515e17560a47c730fd796e987a248b416e61ff007baa8940ba7eaff5c8c2f21290465e163e1180f2f0b02eac152daf69))
(br 36
(br 121
(k 6 9 0xa25b10594c0f9983c0a0792c2c4be60dce464b6603e46aa0be48e460aa21ec2505a24bfb766014bfc0297f81e4b670251ab)
(k 7 12 0x214aa4510aaa372300bbe129186e81558461ef66266054c6298b6a6e1485f21eec507e5922148dc1f12b62483dc11bfac71555444924c1eec5370b1db004a7727b551b91af8f8250526502c5492980a07c9525370f70966f8aa25614c05b30f70026f05c577))
(br 46
(k 7 13 0x992504aea7fabd02fd32d804948c16914dc6605cbcc64621a6410eec02e185e9c8948ad8fbde8170b4df2c89254a40ab7be1446e175b186b64a6b9d82c8c047c2f47c4ada2d017141ee0dcb45c430a8370f74f3512b0b41ee24817143a82f1402a7987b81e009b96d9823d7068161ee2f896922f2d1777)
(k 7 12 0xdc750f2a58617f8f55207eba884b0208e4c933707af8f88b29c09584ac4c9812c495c080f0a41eb6552f8f82a02a7995a8b68379901e4a2a94855431b9e81bad9548d7c7c4ce1899c3b128959826197d81fa701d545f5d7b177c51dd5e1b83ef29e203f5e1bafe9832833d9641c07cdc3ccbe03120ee1e1749b12d))))
(br 146
(br 121
(k 7 13 0x2e42cab1500d199ceeedc719d02972dd38a184aab23013bc16ccc150f8302a1e360189004bf7205aae3f4c2763f4665271157128f2fd07d5568f5b1c416aa02eac5b36d208ca46e8081fb5790343e5e7602eec155fb903)
(br 81
(k 6 11 0xfcaa51e25005dc423b80cecea1dc87a6168873a03012f0670211eb7064a3b002691dc78eb8bae17859181b40d5b14c5d701ff3fe81a149)
(k 7 12 0x10c1280b0918c5230036e19c182d337b0b2f04ab750a1a485e052f4a624a5878a70050fd14879c4886058f3317216490287e98ef478391e524a9d80f3cc7c9422e05a70156cc54ea555405dc03f4c0b3315404bc81095456ec527c610f962d0a48eaa1052b)))
(br 109
(k 5 10 0xb6021b8d9285e11eb63b251a82e16023e0bc1c795396c05dccd2883dcaba1af)
(k 7 10 0x2dc2f251878a17b0e85dc2faf1d461e2801055b4dbb98a8f4d958b78f4dd7847e78a7f82e15a89fa942c747849770097f170c7dcff41b91e3170c7dc047cd30bc6abe3c8f43503c3f46c0fe2978391e1d942be74e1d80b1eb602ee02c06be0bccc3d19070bc3b0be9f1c374c892877602565094221d59565fb769bafbd)))))))))
(br 108
(br 96
(br 74
(br 152
(k 5 9 0x3a88c6410cbfca47a25c641c07c90a4e207238fa9fa823138c82719078f)
(br 72
(k 3 3 0x1fc7f673f5)
(br 62
(br 184
(k 6 8 0x19e70fec833ab7eb82fd293a8750ea7e5fa32de21b894539fafa8de3f6ffd7c7032076918cd14518c6e258b016b)
(k 7 11 0x21516408947bce07fa324a3d0f01ebe5f90f4dc4e80cbc94bec030e27f2292f900dd4374582763190187eb89f2fd215da2197e948675f117eba8867503c520cba92b788ea370065e4a5f6294e67f22187faea1e18c3c415372180f3fd254094ebe38ea3d0d203a5389fc8bbd1095a49d3317c0f8c09981948961feaf8064e3a8f832258b02f70119850f6b3f))
(k 5 7 0x34c7a711144a019fc6f0fbe88c948031f5fda289190f01e253f9b))))
(br 50
(br 68
(k 5 7 0x8b1da366a1f83203a9025ed3f6b0daf8066b4f)
(br 70
(k 6 11 0x183c0e22a78be1f736225ac31b580f63c7d701f63222cd84a062157c40f179be44f5f125c7a907c0a3fd056df1f31a787cc981aaf8d957470beae8b123608e467ea2147c0723a979)
(br 86
(k 6 11 0x17f8351f74d93f38c8ad21f381d48c76704e331e2a6e44a8cc79fd8430339c0be4049c7c295f19052751904303290bef9c2f81ba92e388617a81e2ec04063ee5f632d67f260943ea7a979)
(k 7 11 0x321a95c2b9bd387519e71f0af4e738cc59161ea283d3f0f1179c17d9f87e4e8e33a3c350ea5f2a9271f08ee23463cd48cb92e47f6f0dc78d12fb0a4036b3f939faf8c82393d3835271f0cc8d0d8c0787cd1230663fb786e3c6897d89cfd7d8c5f7381f3f0f3703e5f6301a2cbc119d40c75454f25))))
(k 4 8 0x31af93cfc2318d121bec7131ebf26a16b)))
(br 91
(br 83
(k 6 11 0x28b40f9751d4f20feb0171402e2ac8ea2e804ce1f7a0ce3e5a19ec4f4eb03860de5469d28285a03ea536fe1785ae87a1ec780807ae93afd9875c553)
(br 69
(br 181
(k 6 10 0x67254715ddf07c5193d8ccf02370550cff400ae8baea2e8b42ea7baa48def4971bd2a05030146e01dce9982370127)
(k 7 13 0x755c9e4421bd2574970582e18be02a59434b5eb380ba63f9ad9eb906c2dc737b3ca849b3b3f1c2d3f82d9edeba0c64ebd0f68b9c06cc4adda5d9e792ec25c767cd03193ae81b44be1b92effe01ae8387d071fc6612816540c0321866a101ceafe0b290f679b))
(k 7 11 0x358755d0290c7525c08cf7b860bdcaeea3a84a0a0fcce012595270140221b3a5851998399ef6cc63b3a5417d74958c1283c0f4a0b9a12a1ece0280a1eaec090c6fbe028759d5716e05634918cdc0ad8a19fe83358cbfc2fb1ba87c9cf663a8050ccd372715c56b347cdc4a95c7c0f754fbd47)))
(br 86
(br 151
(k 7 9 0x1ce3ffc193a5b750fe6b231b4d6337247ae6dc6de38db54c9e485e531acd803358fa8756981e4dc8d642ac465371eba085577f19002d69b1f50fece9bc916e9b7f1d40fd3fd064ffe4e856b3f0f)
(br 116
(k 6 8 0x285fa9f6725c5d350b49212ecc940e6cad03c1387b3d48e707903175336fe5c835c79b0ba6ab9cd0fdb2a2da254843f93a83c4c60a11c043f03b90963312d740c95699b6b)
(br 171
(br 167
(k 6 9 0x52973520fa91a277f04f53363faa59f1c011741380d3a5ee40f14d766ca71771cfecf920840a665c808ea670f3f)
(k 7 13 0x3e86b2e09d9ab70cd740fd1487bf9b4448fab25e412efea9c700725e4291d43cfd4497338fada6b2a4e6f34a14975aa2dd7f4b914c18cd2892f3912388d49c5390976ce4dfc273eb58baa906b1227cd0fb6ea2da00f18333431c452023d798f1901e1abe88641b1bcab97279972958e3ce481e7fb23687af236992f2a2052fa7e79a51947))
(br 181
(k 5 6 0x5b6b0f2859c0f3299b4d7721f4f464a880d190f37179)
(br 167
(k 6 8 0x7ee8103cc6429c10943f5104a5235c14914efe13dc8b553bfb382d949c5fcd67e1e5a86b4e5be7)
(k 7 12 0x14582184e225498f1c47a5b8e2f21a13ae45ce6b6972d6035c5e42db78f4588688dc4be60c04f9a12e3c7c991eb96b0a75d5bc7ae5b43d148cd14c7b8bca499a675cadc2d929087af3ce6aa7c4e3f2c43d1ad384a1fa798af523e1e618c1a6d359fa881f29c10f19))))))
(br 116
(br 188
(br 182
(k 5 6 0xea0d6041416d5ef43c0d4520a66364bf207570fcd)
(br 202
(k 5 7 0x962eaf87e4b950076321028dccc14998e6299569)
(k 7 11 0x5a1759ca467750f18c2b87e969d44a92ac32d3f066c65e520603c0c5d6f8377fb3373259a92a2d2a47bc5350ba4ae69686303290f6e64b35c76d025b304b8b9a5a2b8152c2c07c8667ec60bf26c78a6b80f2517ad4c08ae931f968050948cbc354b03c369ab9816354bd91ce36b4b9a2e692a4f93f02e62e9bc6a0b4b08ba99f2f517f)))
(br 181
(k 7 12 0x4e8052ac6254b5641c47c8e0435ca9b9029725cd60b01051d4da0b1d46c3c598cdc1010b0fcd20596c05aee403d1eb3e1fe4f8de6e7e1173ec1010b08481052ff346d9c01f37a3ea009f8586c010d47333050b4366e1f6f42ddf5dc7cf)
(br 167
(br 180
(k 6 8 0x8c1c5bf50b27d8a0b0b425c9e48173f9afe00634955de480fd3443ee53768d3f0525b019f6b)
(br 176
(k 6 11 0x12c7f3e35d8c5a6e0bc3c8307b375c5fa1fa7d6e568f8ea07b172cb44fb1a054417fb18b7364dfc0553964f69f0b01423cd1b)
(k 7 13 0x1021f73fd25812f3bf93c6a4029741c499987e4936d29c707f503f9d7d5ae1f0dcb4028ae1e0796837078798fc9bf85a124a64dacc10bb305a4ae4c09020a0fc307595250940bd13a8280593370ea3ee6d1c4eafe0b36c2f7f270f513f)))
(k 7 11 0x81331081b570f19d770c07b382d441b998d129010b60372d612e54d202a965c296f96c296b1ac36920583653a2021f87f1b9e2fa940152b7a8165face00a34da25d4a96010b09205e8825495b016bb945))))
(br 81
(br 151
(k 7 13 0x5ad64e45b145acded0fca65080c037f14a4ed61b6f0fcf46706e3cd41a93827938f245662172c4a00dfc276bb3930d9f948277f24d9ad7726e18ca63f1eb0dc6a14c0c03721ac063c9ca9479267f5f11fcdd9d742ba4b64493a94d0a0ffd1fefe1fb5938c82d571d491358c93a1475538b0f)
(br 176
(k 6 11 0x3040f3609289359a2ca6feba051b8058f0dc64e21241442377d45002cfafbd080f3f0667c2c29878da38fa27c938176a388e21e37cb09c0b5d1bf581e1c43c433e37a703)
(br 186
(k 7 10 0x128a21612908192540ca409544fdc86e21e37c0c5eebb7acc00f6ca4294497d80f3ad17dd9b59b98e1adc67c717f7905b032901b7acd22ecc2ee4014fd247917c92405c305ea3f1490979c0d31b6e68ba79511902c1971739626349458f)
(k 7 11 0x5088f1f7bd314055cc791847793151f1bd65e886bdc5408845ed683cc3c15c3e4c1b81916b437c115c8175b18366e1e61b86f271f6607c4a47ff2deda7c5eeda7c848503ef7a85db02e7c3c759497a689be7f20f2fb6b375101efe1b533f))))
(k 6 9 0x7ed509cce004016b270fd9bdb724a2b8354553031a2d69a88a4a4e0c873011aa2c29b9b2139d62cc10a8aed37508e2f769ba9fe84a75270d56e7585190f))))))
(br 84
(br 123
(br 75
(k 5 8 0x1143510c35af5f59b09e8a4325411a122c4b2ff1ad68863f5f2ea7)
(br 82
(k 6 10 0xd50d7e0964455c8355f293643cb2ae578571fdf00fd1b3f3397d8c69b2b55cff4671f833679bd919d3a692bc0fb655fb4fc0cdc0fab8342f8ff4fd36eed919c5f3f34819421f4549)
(k 7 11 0x366a411151dc3dc9b218ee2b0215eb4be9207d7e51626c9cced904f6317bce972d20600644cf17660d8368b0cf699fe383f9f0ff7c6e4d1c1f0bdf65160340d2fbf896367f26063a6e4b8339725dbf6a49708b8a1ee579149b1f810459753c0d69b225ebcce953c0cc363ad9472540cdcd940a5da6331521)))
(br 99
(br 110
(k 6 12 0xfc7e541a86b9f8e338fc6c0f9fbc83f01348d46b4f0847ecc770f8b886072626cee6a0081d2f90fc8fe8f8c817bbb87ecc3c8fb89e1f931d8b)
(br 115
(k 6 10 0x17c354798ab77df10ee5fe2eded68ef822eaf84fc12f81c98021f8ac0f8eaf5de9407bbe08c855808f8cdb717a0295254f45)
(br 116
(br 97
(k 6 9 0x10197a5e81eebd6f73b2f42c35004be4b712a7e1eebd4793b30b67bc701b475d0010b3b06d1e7ee7d579a166cd3b25c3)
(k 7 11 0x9dc1306bc1f953a89dc1319d460879d65403d867e1ef5e0af3fb36187b8be1f96685d1b1dc1254ab5dbd47930061e67ae869639fa8da7f2a5e98e7ea0435e950f3f55c994e9b03f1c014dd58211d3f5f91101dc730c3f33eab5d0ce6a1aaf86a4701af8b))
(k 6 8 0x17cee13044be2b3b858022505ff4e32421a822ba0129c1fa9018443d0c255b96e2e2100c021c46477ab1a87a1827031a817691aaf956096ac6a3233844250b930f15af))))
(br 102
(br 82
(k 6 9 0x32c224a25af45e8397dadf64252b43f660307d7a8a01e3fab7bd0950b72679b7c77bd1f192f17a1ee0d982ff3d98af11bdd90f51409dc885e709e58a7bd1f1957)
(br 42
(k 6 10 0x9e0717a89e5eab8f8ce2f9153c21e58ee575793ee464dc99d5e4f1f5fb5d0ac17bb9d9c1f17b81efb24f5e6c866d9a50aa7908458fb39363f03d96cf5e5785f3b454f25)
(br 58
(k 7 9 0x2fcec018793e76109dd5c2516486bc9c772b96ec713f7f6aeb4dd7b38452507fcb922a589cd94f9c903c760ff9821f721de2c47459fb0034f3d94f99f08a421143fc739f5bb38c16ca38ae0645b9c54f)
(br 116
(k 6 11 0x1cd72254966c7301f3c0f9bc70455bb906a4a0f9b1167ee7c16c941e220f83c0c0f4703ddc0f2f64c07d7ecab8b68a7e1299c259b36447459f5b8ae5d12a7fa4527304255f6bb9c5)
(br 119
(k 7 10 0xa9131d98a4fedb380cf383c7dc2212e33cf9e5687cef24128f8b719148383e56899d85489884679c13ab5cc8517a80c1c2f84d3e4e3e1e7e1f8441f6044679c1dc3f14034f898060103fb4011344857b2c66dce713eb3f6b18b060cf38327ff0f27b9)
(k 7 11 0x2eac80f3f3644a12acd48798014b9f9b37277136083fb71283f1387dc86ab90945f24707cb568a80f910444efe01dce3f513085a9137fcf2bc00b9819e72bf647c0c9483899821f1f402e65eab41c3cfc932180e3210cd764192b764078f90f0b2d20303d5a0e433600c4c2bd6cfc019f89b588657d68ba135fb27b957))))))
(br 135
(k 0 0 0x0)
(br 105
(br 96
(k 6 12 0x1f03fb529b022bc9fec48010180f896b1aedf38f2639cae2f01792704e3fa6cabcff6a47c1bb388a1fc58c0e1f933f24e6eaecc15c9c0c57ab1d)
(br 85
(k 6 8 0x11589b27702202e757960ad5f9a55822bf23b422b88b3e044049b350952e5d0dc8e350f03270446eaf531f)
(k 7 13 0x27031581a9b8cbb806350fc7cd9abaf3247e220d40422519b2108c808ba5904ebf60f108f83b5622ae0e9b92e01c7f4d403b380f3603c1cfeac2e838432e3f5e24c1d372b00733790ac0eba0f07cbc443999866038783321971f00e06044fc3eac9b35af0f3a9056b21e5deac1158dc8321bb3807abaf3b81e239626cd5567715952ab11a115)))
(k 6 9 0x1565ea138f8d922d684e3f820d557661d8106a4e1eeae39d6ed9172bf16ae6ca4ddcad1d37))))))
(br 92
(br 102
(br 116
(k 7 13 0x3dc7f5510ff47414fc4981fd8182a886a339bbf0bf47c71fe787c85e05e3fd1d0511c23538e00d2c5f9211f1f3c334acd801a897e04404ec7414ff6c2a4ed9f86c52fc2f3b67e68032f0bcfc08d48ff3c75ec2f808bcc56692c5f9200452c9b170c3fd1d053fb9)
(br 119
(k 5 8 0x3dcb9c5c31f89c0103c76b95f1d19a1d5f8b027011f01427192b03)
(br 109
(k 5 7 0x4a8c8e822218caa82a6b62ef401c11ffd16305a6b43f3355a8bb9011f05)
(br 117
(br 101
(k 4 6 0x1f907bb1427cd11c747b5c9734a1d11)
(k 7 11 0x1384efea149edfdc2707f93f76dbe4b9176e030fd6e02760077ff6909c0634db08bd10fd0077edefc771e6883c0623e2c8bc101b900cc901c7c5ec5fb33dbc6e41f1378a88df3f4791e3e8a4ff6cd10780ee474112e4744a88ef88fdb0075acd0edc93808f8037f7478061fa6980f7c1f819383fdb076e496020887408e883c194791144191d3f072b))
(k 1 1 0x77)))))
(br 72
(br 123
(k 6 8 0x8a1d182b438f90a82a4a0ef2a224511855540f30d41c4d89bc70f9431109b114f309c273f7ad2e4359ba57705)
(k 7 11 0x2383d1918350704e8a114f301d1fba3d5d689b2733c6a1d5fae51cc511a577056774708ab4472281c0fa87c88a88238251828d18381851a345144a31f44e3e1f2ab114928c8a5e860e84517cbff9daa21da31741e0e83cd4a0a679fb822f78e07f4a24db1c9c1de388a487c8110f9de6c7705ab0d))
(br 66
(br 99
(br 146
(k 7 12 0xbd691740c1441e67e0bc78293c31c7b1d6a7ff53a4808922eae53c31cfd47e1e60fdf63c141fa3c073c4f29d25a224a5878f22ed39478e4f9029adca8fb80a5e27e21d5819d802009f4b20a7a04b013f0ffe031e924f71)
(k 7 12 0x20a009653c5f014b28f1608cfd560fd5746fea11bb54e8f72fca88f2a50a8383e0048c5ddc642f8d45d1a8bebe74e6f13cf2cfc73f517c5c8097c3f40087b79f87b3fab0319e9e13f640c23ae846bf1619ef20e323ee1525101038c8920fa194627cadea3801050057e1e7909f539e2f89ea771b90393))
(br 123
(k 7 12 0x2183d14d682e3e10c782e76663987e544eaab44df2884e810f3010031a25caa037f1e689d828884607a18ff219806342883cc06fc7b0ff01e1fa291b050868bd33b67a382900afe1e7b0bc6801430045263b782df83e0505f25ab7b08c5cec25cf03)
(br 105
(k 7 12 0xa215070d7a35101172b6249581e11d3972b63e2d852795cd18ac1c0c0ad44adc10561e60e770517e451804ee7f26928e2e40799db1cfd4019fced735213b7c9fa139d8f42b1d84fb6dfcb0027a527e1b276a20f29f3060e09c525f3a600e8c7828231e544cfc73f5047da078fea521f7510d763518080a064e7e1e54451a8be8a3012725caa471e1d9da2f53fab4911)
(br 101
(k 5 7 0x3e27a505c1f5b2a8882cec9fd55a1e605f2caa5ba547)
(br 109
(k 7 11 0x1f03f5a02070307dbd60d68c6b900d191abf004f676b94f471ecbfdb0b51f80c680e01bf8f01c064792f82037206efc011a5fd4fef1a0fcad6be093b7a024e9a4677f1e00dc9487eb90b81f79719e882f13f033b11)
(k 6 10 0x32d517e405de60be888511914a3203070320e5631801bf0967ba53b5c8181d80dea051d3c2e605b67f73f18c3ffbfa81e9413e99a63d64166357f1e0fa258f013b511121))))))
(br 105
(k 7 11 0x478320abda3ca8918788c63e27e1785d4516d8206924e0047c4c6289d8c67a47806764607ec6a292221f8761923cb8763f5cad91ea92e51f9a1e4643f47c698e3f47dfa8838bf225d444bc7e6b188d1832478886111ad15a8f05d977)
(k 7 11 0x23c631d9f83e25eb187d01019d8891801111287ff1ffc06f50ad923a317e4289dd4b0454d698ef50a144ef64634288368e199e3b5125214f314fea5ed684fc72f4fcdfc5a501c631d8f4463c0f132d36c7b2ee3b8258290a8c950a01e9e13a4bb8013b0b8630f755231f61)))))
(br 68
(br 204
(br 102
(br 116
(k 5 7 0x9601446f73c0edc8b29f3920e99c773e17c95402978cbad400c596401251d1140125513f)
(br 121
(k 7 9 0x3ac5567957d6ce01acd19eb234b2158cb38b88610a3268a297a9f80d2fa2b3a8876cf37cb90ff1d9f8a22b90f65268e5c82a512aeedde5f3f031d01e03b507e65c690fc059eaa0fca14bd42aa8e97a5683459056f70143242ac8e8b84ff1b776976b3f5111)
(k 7 11 0xba2a99807511fe8c8021283bff94a2f62cab5a5125c9d6913b7a031e0a004d2ffe34b7d0aaa0643c076aae0c8ea8b0180e337a3a8677c52dc972b20f6b40e01dcdeabaf885066d44410c4b0a225fce458012e889296403a524a8507068c9be0199e1f60706652ce7fa4b052b)))
(br 72
(k 6 8 0x375e86af8113b10d9d4446a4d9c21d187ce481f6068ec3baf3519c2b633e51abc05fa1daf43a33bab)
(k 7 12 0x5182c6bc9e0a7606e0a9e367e2c8dc514351c782e238655a0bcbed4419e8866074a08c79d95634ac8d8b22b279b822ad0441526088da191e1251c5919088922f5ca3d7dc5f47bf8b801472bc64079f81832688b84f3f6f71f500c5f65f2c93c44ec008031a8b37e4d1c2187ec7f65e621030013f4f111b0d1d)))
(br 180
(br 102
(br 82
(k 6 8 0x31e3f0ac06801b33f19afeb02f19af0192f0655cfd7c7419065d40fdcfc74560a0045f7d11d5711)
(br 58
(k 3 3 0x2bcaf8d3ac8b2b4f)
(br 66
(br 170
(k 6 10 0x1db3fb03f21f515023160984554147ff37d555c1f88a787f92203c4f2b808880c4bf7b2464fc00c8afb8db17cbb8f5067be3f4730ff3f2f13b)
(k 7 12 0xcac40627c999e75bd8ec4400ed87f60887fbd8fa87ea45f58fee7c068c814ae2b8798018b5b11f7c2bc581802df01ac43d47faf87f883d310c8e428c808be06767e2bd4a190911f71789f9ff4c0539c648e0f2e22d1c32d2094be5ce458c9168e025d8022b5f033f7))
(k 7 13 0xdf17d92caf27cff8014f2bc0a9e62be3f41fe7fe07804065e27e11eef3c3bc440a560640a5701038983f8d08d780f00cac022200a2a78df8304fd3c957c889ef65dac4ffc4f0fb13cec2b8993d7df44af488018f1325c02568567fd3c004444b9fa89c7b153fc4b804bc560292f921f113096855b07e51f2f5e0080fdaf974f3f13dce8beb6bb3))))
(k 7 13 0x3b62a78dc14a34328c2f1268d5e1a4988e03794305d491b86af84b80ebc1127980f4a8f2105006be110d02203a90dfa8f11794359324222946e7e047acdee0080cdef3e002dd96c04bc444fc34ed3c741fd0d3e2257856c4005246e1abf4200c3a7e1f83c061a02283c0783d61b3e689f9acbec9f0fdae4c6906404229e9b8545d578fc6e150d5f13))
(br 196
(br 102
(br 82
(k 6 10 0x1a570b23789fc6f634013b05064aebe2f8bf9c0c829580a5d97c031a03c3459053b01522efcfaf)
(br 74
(k 6 10 0x6cc89ceb41a065cc4cad0682f58d005cd5400b989cf97a12c8811250cb981f1578c83948b6064bd5cc0e064ec343c4f5784c11228fc85e132792e2c4b2b05)
(br 66
(k 7 13 0x334f055338d09486e60d0e65f5e570031acf08473069789da7847b488b7f54780c6822ca4fdeb53f4011789d82888572b4260a3f22f4162d1caf2b82f15d284c140c5f2bf2c17cbc94753f95f9e21634856f1329078384a150d03fd8b130519)
(k 7 10 0x1db3ef4969e03cd3f51acf9315bce050aa1ffc897c943ff0f7af23419c69788ffd3d3cc0cf3abc9e01a4a5603444852f5af0961ee854f210b35e57d2828ae0f32f83f3ae0153cec3c004162c56e8aee7c2287b89e4a015147e4058b3fd1b21ee0300a0316960025e07198513b3))))
(br 96
(br 74
(k 6 11 0xa50643c3408adf7d779e9b806814640419cf850178be828340d2c370dc341bf786efa0a5f67610fbc2f7d79)
(k 7 14 0x15d7c293a80a7b562fb00b564f014190d2fb3b0aebe0fc4d69fa3b0fb1fa4f18dab278d88bed06e2b9fef6af87511cf64c0c80b44456f73b02280829d8028081d0a5fe750960a7b26d622c14aef356228520d6b1bdc1a769f66032860a10d5de4051b03fe96029fe982cfa901e950d3b05e029fea7c96061ba38da780a77d1c06363b5f1d))
(br 66
(br 99
(k 7 11 0xf62143c7f1177f004bb033a8f46c010bc92fa592940f62f31a278dd16558c89e2797cbc44438842054701b101f74f80a2d1c7d578c80fda797888878e25b1f6540c9fe8afb1bd0f2f819d8b24fcf)
(k 6 10 0x9fa16a95517914a9e371a0184458d2a3d6411019285611193b01b8d1da79b828053b10a3b05790a301089d822f2fa1d86c0503bcac80cbbebceeac3b0155e0779b143))
(k 6 9 0x595783649e7842888798af0fa53b4f0371a599d80dc68ed3cb35e6e0a1e5444bac83b79b1af43))))
(br 176
(k 5 9 0x3b3713036420d9b8e8cfa91539f260367f1b97ed4a4c4c3428a2806452508a5e2b590b)
(br 192
(k 7 10 0x27cab17daa6044c23b79fc5563a204443aae0a9ad451309474dc9f288a945b30ba17da14bff044a220019f54978199e1fd07f645468e1825f602c955888e8684b045b37a22802112f7fd0501401450d06a5e0893e6f41129cfd497240469d6a7ea08a02d65ea8875bc36eb9f0b)
(k 6 7 0x7fed80d1d03423520e8578e86d48d9ba0f500c8e7f62580a22fe075bc473fb0ea4a117f0f90b1f5))))))
(br 116
(br 102
(br 64
(k 6 10 0xcbc5606a4b373f1a2b6bcc775f3040c1f60a3838afcb57441f474500a1e01018750f7452f0440083c44e74555256140116d17052c254fe9bfcc16aa3ce4c03d92bb9)
(br 80
(br 196
(k 7 11 0xf0533c5fa601e5e4b11330665e0077e13334b186b3b1010066601808b91fdd6a5b7b8f892e028081ecf25c2893b080a380e970bc4c1e608bc9c96060f972050f97cbac39c84aa5e628bfa8972112d9d688d7a3cc77094012380c3ebc8b08e1fa7d0192eb4275845e4e4b0f050d)
(br 168
(k 5 8 0x3f403b769422962b9eef408d692a3ee2551c237a018452c3e4a52f52e221fe8950f9bd47c7)
(k 7 9 0xbd00c22961ab661fe0bc961fef6096df0501db1661fe0bc3fdec2380edd4e38952527c82f5103efb60f84a1a3eb87522448a023a80222452fb31145e0f1cd5239ed898e61f55eb9f1140f3c307f7762f6b70e4c2da295e6b27b30bf43a81c981f665e4ab0c0f00c1e2326178028a11b34bb9)))
(br 74
(k 6 9 0x8ad76784b67ae957ac550073ecfa92bc115e453f51bc4fc3f1fe88a961f2044040880cf84b030ba057f96a88e7d492822ca808033e014442f915a3e7895db36cfc2f33389511cf0f9d7bd)
(br 66
(k 7 11 0xaecf162255d07f7a675a2f574bcc112859d12f406a430426033f7231c3e4070fe57edad8fd4e781f015640f979964be40ccbcef5835bae60957acfc44c10bccaf7a0bf177a04c3ba99f172cb17c8283cff04041fef9640f884ab523fbdcf4705eb22508b3f27274053f4bc103)
(k 6 10 0x34ae59e261a5b226dfe03e2607ebd68aecc45029721f9b8201f0f9b95d1679e678fa88bc32e6ccff5c0687c1f2111c173ea6f4e703fe7b31325)))))
(br 96
(br 99
(k 7 12 0x2389407bd989467a399e67031d6f03c8e6a0be41e1f21c43cfc129c4a36703df3c0d36079bacecf1da97f07f202252e5c5ac0f70898e7f11c7d4d1239c4fc0323b38e8d9460791ca30307f45e223a1f8033f1d370223a4a2b5d63f6f70fc56b640cd945b3a90f73b)
(k 7 13 0xd58c450c67e0fca4bfc2f93593510c68e031d0d76308c98c6319182a68e2eb4c6ae3b820fea4a949888046b4eea418dd4fe4ecc3f0ea7f26a21ee06e7c03cb9185e63fd2b45fa2fb144ff67c46256b431cd90926efae520527e363a03c8f261b353259e032281fec916cc7d4b80c7463112fb0465531888223b5277021ff))
(br 66
(br 182
(k 6 9 0x1dc03370ea66128090b085287e80601298d03cea2955df80f3a8191abf476701e7e295ed5b56760a2bc84ba2e9d91693ab03c3b5deb0d)
(br 192
(k 7 12 0x4b5a2a9020300444846e3e097a5b914aeedee7e00cdef03560891c0062f042fa5031821fd28183f03119f3d82d81928221e600d2c01ae97d290803ad00ca5d36337a90506fd60781bec80b3d1c0f1799ebf203d3e373fd903174cf1827d0167eca38319f8bc14b237032fda90d)
(k 6 11 0x5f8051f71b866013043f2162677a373fd05bf33eb821610475da90dcf0fd5207c86ecf3f02f90dcfa9037f)))
(br 117
(br 101
(k 6 8 0x172d7866697b87260ff7cea1f40e523bd90f301eed907ce39864b408960f12dac37267ec5a5)
(br 110
(k 5 7 0x229fd9b2601809520a4fca9cd1827f67275a3058b6662e680f019f83fd8d935163)
(br 109
(k 7 11 0x6b360117f3f71bf6e4f3c7610606fe1b21e619d2e682f3300a880211405447d4f6775218327738a2899ebf5f133d7e7f2018a5c328dfed8a208e7bf8527b1d48f7e00e96e4239488e23eddf92f7326d60a4f77e360fa02a2b93b3f)
(k 7 11 0x7b825f0e4cfd537a25b3c6787cbfe87e04a023ee38fa7e7753b612efd3667b145eafa99efe00efdacfe4c7fa93f75131c3494972767e6e9a41f9d80a28d3365e83f51c3cc258067f7e0cca73c12c0393bf25ee4fdac4b6280787e8a6fcfc6c23ed84b17ede381eb93f3ba5))))
(k 5 9 0x761d80b3c0ed8cdf7c0775aee024e0858dd44090c2895370049b95212561)))))
(br 180
(br 52
(br 96
(br 102
(k 7 12 0x3dd2604e0a4f9187b85f79f678e75f93fb932fd00c2b9fe88f44470780c9c1187ec03ad1f72fd027ad051117e415c3fc9c9f63ff3f67c9d981ea155f9ceb127828e19551660a7586927c1578b1d39c60cbc48bec9f26c93e42a8bed07f63f0f76ff0ad019f3052cd912918afce8b3642a8bed0afce75c58e9fb84a45ec8afce1ff88a6cd90aa2fb48b1dd117)
(k 7 12 0x10c11c040686ae019b894631083a6e573d2041ee1ed985c5e1787fa27b34300788939eab8f800802bef822e0086427037f344ffe0100434941710de40100c2302cf7f2900b868c8d10b83ec340c04068080c1c794771004061102203a2764600f117f1d8dcf4370d5f))
(br 72
(k 7 12 0x15ed730c699b0a4160602ebd149c13a182743d7046022bafa2d18184fefb4a715894b261892243087bfa788bee890f4295f7279f4315eb2611517aae4f8a83e0bf50c5f5e1ee0aa3a179feb0b11)
(br 64
(k 7 10 0x1e4223110113d211bbc8222e0a0180619794307c05e148c8747ae05603592a8281f5907b8678cbdf397817e702fbd2c838be7a3eae2a83211171a27f6c98f06456244644e9795e0c4464abaf87f9f82a95829861d57270b)
(k 7 13 0x440892b0822861184a00ced84b28746044df3bd050ec009db091813bce18235e2863e15cbe1197ecc7cad0979cb32b45cad2fdebaf0aed72f8f87e9faf002931f086ad1f7afb3270945e116ad0507c4becc7c00c487e273fb02303d91285b2f3ad07f42f3ad1f52f101fe1f53f1ffb7f93e4b87fd980aad17af110b))))
(br 96
(br 196
(k 7 14 0x15e2c1f70b68d1f7272f81858271f11bcd980ff03fc9c9f63ff08b9701ed92e03449ff802d117d8c3fd250ae03160063f41f1894709cbe063eed63a87ff271f11c8de6ce4c2b2b8ec128c83f2060641400c3f055e2c2c740c918008c91f6832791d4e2d71215f9c578b004af5f030b17)
(k 7 11 0x679fe92c3e03f53fd7c11876be09464578b344f6019387c93e42c745703a220e8c84a1d37b91e2c2c250c93e48c5f246b0448c2fd04411b30f70445c111d0b0230f715c1f22738465fa2e022af820f91d0b0030b2b88cbf40b1d27eb9f01ef2ecf34d8c9f35ce9267707b8282b1eb3f055c73d982f773a7fbac5d263205d7c348280169570b8b8f))
(br 64
(k 7 10 0x2f0bf582c9dc3b80dfa858ca2c743b90d16f23b9af5c7783fc02bb8f88bf92322f81859f802a52f98d821597c0d164e0b83abbb5846f3ae03e0aef423b8ee4607bacc0bbbce80cbc1f2142f7a0187a5f0fc1570b11)
(k 7 13 0x60892be612f59e162206e0507c81f2063b27920180b0101938d61f15e4b5f76115c0ad38780dd616233e27c440450de4760c8f2231fae0663c8f2f80aee3b8355e320f9d75e067e042052bc94fecc9ccf005df9d07d5e5e60bf5cebdaf030143e09c14435a2516b7e27b01f3d99f87eeb0fdd61e2f43f76073e0952a68ce808bfdb978f110b0f7))))
(br 96
(br 82
(k 5 8 0xae3e07ac65f615f9d161ab1d9ec82f9e8d42b4f79c2d5c2f3191e080f8bec2cbc0d2325)
(k 7 13 0x7603fc5701a788dc987a3ba106e57e75386342b64dc1483f042a8b0b22c8607bf84e01d0f1c167f62b90c6e366a458be0fb738861e6e4b261a8143517f8324a46538875aaf462bd0c094ff58c8c2a1a80e7aaf036609c160a4483fccc0b07f8ed2fa212d0c0f9e94216ae050f04e213d14926a10b6911))
(k 7 12 0x2fe29d67651eb8231f10c3391228160d2281d78ac0b0f886274f287ae0c72e87b21e40cd28b5e0a959388609c0faf43d717d168c153443b1480a7a1e8639d5c199798a8aeaf158fed4417eb0b11a1)))))))))
(br 133
(br 180
(br 152
(br 146
(k 6 10 0x7bef3d2bcea4e919be9d910fcffde77a76265c4b1245297885d4af430216f14cc482cb84eacc88c90f55af79ee98850526446b7cfe176e572f08c21050685271994901)
(br 121
(k 6 11 0x1f8e9441ee0790b976e079690c0f04e16d21a1a47d6203c2cb10861e168f6e11c2cb7640acb83ed21665c0f709b48292e16b486c592e0980b9785db80b3f2d6945)
(k 7 12 0xf1f725c27693fb2f42eb1118fa99e0b11e4846cf06e0a07abb49f83f2ba4b642b9243c2d6b8b0e21a324ba28078280d0f38a4b64398b470c958ae5e9a421972ba38b72f4507c51e0f9466411b8868c89808922c8c827162288a34938ae49473f2d11459196d77)))
(br 117
(br 161
(k 6 11 0x1611848a2171313a520585edd89374d6d52748cb90a2f3a82f232905838883b08e0484148ec7d2594d50f9a42144c3f65d149705672751d8d5bd0b0f47)
(k 7 14 0xdd03899e93217d9142d12359bf121242e56668fc8e980b2b0fe78562fb02e8b9e471303dd16408222eca13859111f8b9165634c2d1ea4b1115ba4b114842ccf09f4d66debc6b6c8b2cad11b4ff9e120bc7585df0161e644e9b583cb91607e51c4c872148d13acea80b131392e9d3f6baf00f76b230f56425a4130240e4b899138747d90262c272044c7f09650f))
(br 177
(k 7 12 0x5f03c680e4e0163ea0e27622344e1a07c6bc2c17c187c44c13a2865af0b04532af8982457419949dae1c05ccaaebe0a834453285d78155f09d642675a465098aeee05d5c92120278b770844d5c5e138fdb265af0b0bdb43c2301a1eec1570321a65af22c1d10b5e13b71a44589ead8a7464bcd50ae1fa8f0d0161ad257b540b0d2f4508c452f04e3265496d01)
(br 147
(k 7 11 0x164222983d7c261381ebe6e3544431888241e3e3642422b23481e690ff1a7549c06bbd8a4811ed70e01b0ad608b0a12ff3abe6e86b13870b2d73a4ed203de1c4e3f85c243c04e9413195f017131907b157)
(k 7 15 0x11439cc47d3588164442309d1024b39f2e1c43427396900207210030abe990031a270040e261d4ac01138b002268a11ffa32e0e47c439034644a05dc4bcdfd3a02225e07db5c0f388a42a430024a850a90f6c4c6900c68012d2733c02223465c0206b490d1471078540f5965af0bd5)))))
(br 188
(br 165
(br 92
(k 6 9 0x34867a330344645904bc51cc83a270b195f18a4a5505c8c972e8151f907050f65d132f60f220a8ec7b6a43a5a488865c30a62a8a96d2417564bec1f60af62094c05151709)
(br 84
(br 192
(k 6 9 0x25ec6702a1f6122e034f4861505898374709cfed12088247d6a417d755c920b0271d1315e26091715c902715099f)
(k 7 12 0xae493f74f8dc229f55c9237170583445c54441205416237faa024a404949ff85283275b0261ea66047541e3716e4c688fd864b63327c5f62387d9e8b82e67098f5aa161fe012faba0f0bace6e07e487661d130440e074445417aa098153903e653c41109f68ce1f6662f8262704e0b3ff29115b7f))
(br 76
(br 182
(k 6 8 0x8c13651249933099195f17a28a10d4c966262bda3e8be0ab7eb285e15055942f59bb0bf32050fa3f619158389)
(k 7 12 0x7d8d1d26815330556c153da1064462617d5e068543e43d57cfe18293e8a852b6149f4f40a97b998e8227d0260911149f4541b9282afa7a0bd140a2f844956c5c81044141788ad8ce4f1c148881c0247ec323a0a444095f6f3151344c88cf8fa148387989911693330c9a165944b289645414672f9b924f45f05f324189c052915115b7f))
(br 108
(k 7 12 0x4fb64094507f78a0f90f4470539cbea4440517d6c9f3553e1ea6726338ed65070653abe3d93f4e751105113072f814cfaa81428b48bdc4c44cc134681c122988ea8c509ea4456dfc029fd8ea2c9996cbe3e161b9123f705755028380a5e1f2238f5aa4b9f1127d1212131b)
(br 96
(br 82
(k 6 10 0x1c32b7afc998e03e4839af9de0ede9e25f60381affda06454856501c5e058b0b03d850697d917da6505eb605235f127cfe238de0e9e23387f60fda0bf4448e070b3f7)
(k 7 12 0x15ccabe066afce650706d1c7f11cec03bf86d3c4becd70c8cc03ab9ef680a5b00eae45829e938c1d71e8642c3d06c1c235f00efe07e41cbe9e25f61d87a9351bff68ca8b22e4c2c0d0291637029e8075711c2af880549a8cf40f4ead93d980b0522c5d150d37ac12f5704a1602876148115405851d152311))
(k 6 9 0x28f5c2168c12fe1b0127a1b2f52bc05093b652bc13cf848473389ebc170549c2514af04ec851050b25e160f4150c432e87a0a0a82b8259175711a1))))))
(br 159
(br 76
(k 7 12 0xb99534094915aa7591dc9c23a89747da7210be333204eef42170c9b8723bc8bbc091dcbfc9d24f40a66e4eee069643f5ef20871faf390422b5f17c07d8bb3ac945345f99330390fb8b06e1baf6cc4c6b09270ac33bf8990fde33bea88376b0d87449751246e7212424f47c091a5b697af5905)
(br 92
(k 6 7 0x926643828865b02d18420fc85345ebe07492ca068bc9232ee05c85324916532495b05c651f0509)
(br 84
(k 6 9 0x14e3d058492b8495e6679026ae17b21dd64575f264cc597902559af098bd2f770b190baae54a4cdc66792f4c32f0b8b)
(k 7 12 0x14360b6b80a093586caf0b2bf5c0b39814ed9405d780ace0903e0b570b2175e2c82b2d085e1755c66be22d5c8b2f304142c04834661e8f83a16ae3721c2ec5be83d931f11726160b660f58219570de33575f194058b0b17131d47a0b0f2c62ec282c6433998142b0bd90be9a750283fb3be842be7a0b6599))))
(br 163
(br 108
(k 7 12 0x523d0b20a0470fd595b2d1e8b65381bbe2f1f1645e56160541f2fc1174d52f590df63051ea4948885aaba9437733d06eae2f5b5f052593d0596d5d0544d6c246b0d8326d094557c052309a0a4e216f44a094447c252b0b07)
(br 84
(k 7 11 0xb63e83d155f0f5657ec15ad3681fafd9e8cc594907e2e333701bafd86af85b0d59156b03ec5b1b83d130e65b5fb0d155f3e86e1b89826b64efe04c9c2f0357ec0d492bcdc7c771051620bb8443565e4088b894190b8982607ecc262e03eed1117045e426bf6ae0222f7a592f0b)
(br 92
(k 6 10 0x2c0b2f0106b6357e3a074a683421a9211a142f55950847ae0fb74c61f923d642c149182c1c3d85d6424143d83816be2283a8265774d)
(br 76
(br 48
(k 6 8 0xaf052344c23098be720a8481f60881c8cfa0afe02457ac828a8155b144296300e3fbaa0a461c814266ed6137b44d891b)
(br 63
(k 6 9 0x357e0286cbd41b08efc5ea1203d15591182823250f564368402e184e02e1bf8662e2ca246cf29a0a5033a1e8dd8d2a6513)
(k 7 10 0xf824721296436840db28dd340ad987f27631fc36ca260241f1182d08f2768745d34129485f1507132f71e4268d97a805165bdc4ded1709c0a32848ed0846373d80e173f86d944c7f4595781492508630d1337032262cd08a80902d083237130343d25aca697b859050482a390543d5905a117c8f2faca68373d3747a1915131fd5fb)))
(k 7 12 0x6c75940962eb95e09014270b652bc13b20bc0a1623421824e7a151182c0fdeb040b0503e175e0f43d7f6511d191303660438d838355c0d155f0148c250c858e81acf55c3d1f8aaf839bd064948c12c58be17dbc5ee62fad8dfead07bd0b1713)))))
(br 157
(br 171
(k 7 12 0x2d487d054104c2fdf15c870a5309a166f8f70a534f1c51cdbe28a24170a5326e381fef413bc990a5129abe5ea1477be84d575fed1d4de649891f0671ba0a684d44132bd337a4d135bcc2d4c9fb858fa95821bf05e6e8f94f7852269fc8ca99bf5f0ca028ebfc99c65377d0bc0a436c83f285650b0f30fb426ab68fafe3e8d826670b0f5)
(k 6 10 0xdcf6be1e6448295f0f32f715c20ac8282fa116859dc0fb44d791abe2e02cf439c1abe5c995f2b07d2e02859f40baf02d9c0543cc8d0f55b5f87))
(k 5 8 0x4844ec7d016f7de37db6871f0850a86af0507)))))
(br 108
(br 196
(br 181
(k 6 10 0xf5b015a6cf0083c7b0787fb683e57044aeb24d0c8585e8fc9641402016020a1ed60f416d216415120b0f1b)
(k 7 13 0x3300a1e23345a5ac69618d3123607c24be9f0be0e3e8797b80e19c1f1c3d4076907d13071f424690a43d7cf4236881e123682c056c66b681f2c81eabe66348ac482c6c642fe88b697010b61a16ca57c7d0984b4a282a97678208a8c925a41b2d8f652cf8021ea2b3321029af5710f899c711b0a2c6673d550f43d9712217bfcb18521787c56163dc9690511))
(br 184
(br 97
(k 6 11 0x2519e70f9a9e86d2509b484b94e76a96c0eaf2e2332e022986a3e206cd4646a96cd5742d8093a3a85754b66b6a034045b352306b8704e74f49d5b17f0ed51b695f)
(br 104
(k 6 10 0x93261b24c36a5359e98224a08a82ecc150822a2f9e8beb6ba0bf0a591900525543d27ccc849703593a08dd291f4907c8404170cc554805411b53)
(k 7 11 0xb86038129d4ab4b59860acccd312367910a7a3308c3d51338983e369a82a29b6b48484e779f4cc1fc9c2776885495d1f124da09526148dc5e42f0b011a4161b0a4d5353306cb5350262a59693d5f19)))
(br 176
(br 212
(k 7 10 0x6284d139fbb6d0427530fa334917c547c404d8a41352fc6a2815058d82faa84cd4a74686a735f09879e807879a0a7c5b8dc3cd3f8a1a87a998c80fc8284c9f098146cd42f838529f353311)
(k 7 10 0x5281e8e1384c005bd1cdd278e728ac0f7b4f8593ed31c5ec020f0f60e5f07c482bb74f858d87a0107a1e22844cc07ea8e63e97c3d4ce4f1c03e24de03e271d93520083e7c2f6c07cf82d4fdcf8585f79f05f0e7197a966a1250cc4b357f3411bbf))
(br 168
(br 146
(br 204
(k 5 7 0xb192da37c142cf4c700a0f9c76d05ea81fa50e3b245f1411b)
(br 212
(br 76
(k 6 8 0x2a9f71947c15591e4b23508c230687a6bda7ee5fa0a82a920f4d4157c41ee582a0fc828bef4b24951)
(k 7 12 0xf625def543f72ed1fef66a0e22df3996258c388f564160591ea8522f4b8547a6a0366a288ac2edcc10147b520b7bc50ba5f22b0f8295a97974d43e47d48937dcc3def1badf0fd398523e3aa1bc906d3a4e86ed4d5df334a92d354971d4f4d715ec075a92e072306a192f93efc7))
(k 6 10 0x91148fed1a60acc5ab70b31c17b603eee22ca0871694b83e438b48560597411f51d46929c9798907bc58d0bc0e04e3d40b4f5698904fb1ffc986a5f14189c91b)))
(k 6 12 0x90dbba1b68c260e0e2ef1f10ae246f26d05808c804dc4640f896c35a404128a0a83e3661b2347b598d82c1c2b1088dad5986d2405943ca48f40b22426f237754c93f91b6947))
(br 161
(k 6 12 0x521de894109e7d25c4b6092857f1d7bced2e8f8926d126148c16e217b878c9ce0ea32e32e8a4b89cb6113b6321d49a1b2e11856ea09e7d923e92e209a353e15e276c71c90f47)
(k 7 14 0x821c5a7240a82a88065c459294114d1e20f894ea67c9103e2c68527436248d5b0e3129f291f50460f91f503fca73e1c45f225591181fa1f93893a0bf8470b02e94051e94e4b48a32b8e2c71207ab627eb8b1bf8573d0971f9833dba87a17b78b985e4b18da47a5393a622e5))))))
(br 92
(br 196
(br 117
(k 7 11 0xb01c8c6306b4802e5cd0245c02e0d620ee516c3a448b87dca0741a50051407acb943e87838d2971240db10f0147004cf199e80b165f744059d808c60905e7cb9ae11a141fb1183564741f918d920d590b6911)
(k 7 11 0xa381a4520f68a2038c87a79410f62cac0101c7a00adaf8b809038c9150c7b218be553c858210b948b6f634bca69180f0901e6b098b1640f1f1e40f5b0d1901f45848e4b47916c4d67bca0a4c340783a1a3886005e4340f8a1eb8cf7b148488a488a00e414592908f285234d0f23217d6c842a1a1e47c3c8fa88025f1d0bea51d8b0b2f))
(br 204
(br 184
(k 7 13 0x3ea6bd1865412984844042fa974d00406b48882bfb442304565da36344ff6a13825a43e4359ca0a0d04e881205888d80d0bc14040297c8cba6a0221a095d04415a5fd7d4fdc218d266096d24e7a920642cbc5283869233e8894a165a44474650b2d22216348482ed81a2f01cca2c888285e430b2220bae1096434daaffb94562f0bb7)
(k 7 11 0x3444901394be4b00d18440f0121d1f50502422f601444122e02801a3088fa84edf21f38e00a6a01110441d175b9fa84e110f9c923401dfc14443f8887c8362c83e444cb9230f6c360270dec49024142f8828d97a85e04b28126b8b944ca3e2048c810eb8288bf9ae1db741cf))
(br 212
(br 184
(k 7 12 0x17c2c4e80412d2005941c14690d24eca0441487ae1384a481a80434648a5f1a0bc1105016981204b2864d4ec0900082c6e1b28123218c120b05144696f8043ed24473c00ae9bc2100a474609c759476aead41ee5109f357d41f27ee049940919358074eb480e5f358d7b4d)
(k 6 9 0x11808c80a220f9012ca008c8171ab2e197b3511c90242f8d014490112409418d65034510a83807da48e848c8210b0d43515490d441a10d497c7164421a8aa0eb83e510b0511cf))
(br 184
(k 6 9 0x220749c2216090227a2f0041427090220a2f0b8d01752b7cf0cd5f55487d4fdc090d31a091f57b4d)
(k 7 13 0xa27f105808f34fd41f34603c4050534499168c08d340a8e834224cfd405a9194bec1923858238280b976c0d57c02322f9fac685f6065e70c2e0bec5b9a1789015a6239953ec00b94fd636c68c491781d0105014051db72700a0246994d42425c140404a4814d444ecdb0056f1a008bec8d511e6268c1205a1f60b3b11012654ae183b52b741cf)))))
(br 84
(br 196
(br 146
(k 6 9 0x597c25df15001790d056421dbc800bc8687c2d92f68b859780f85b485b1e8594886423987a3e166b2d2010d7957)
(br 181
(k 7 11 0xf4845b7b07807f69eb8d278e0b0dc07958a524015b71b58021359c161e76578b21e20065c86af03c2c93b49b82b0f570e5247c10a6926b49729d259e07b9642a371263e5949690d79)
(br 195
(k 7 11 0x90f02c1cccb6098dcf40f8d2175ef20ac0f248dfb4ec370781cde6224cda5acaf72bc81f50f5348691315b34bc2e2c151a4bcd1678f2d2ae8a224cc19c4ac67c249e87825fb4f45f1c1ec9b0cd219b1d6289176b01a448acd23f5ee57941)
(br 202
(k 7 9 0x34c645f69804016f3005145c3369804016f306e589e838fa802078160271838fac59580b0f2d80d7b078dcf41dc349de415058f39a02ccc7a1cc9de47ec0a979246faf1604c0971570341709154569)
(br 125
(k 7 12 0xf8dc8603e9c790ad88682baf0b02c86491beb8b6249eb1c092d86e7afe06bca080f7321869792d8683e4304eb8b679411f1069af01705b88680bc805c342c3c138682da56c672f82a132f839e8fb882038480e8601c122e1fec7013c7070b03c2a760dc139366b0dfc0f619d852d1038b82cf4592bc2d6c3bd620b010d791f5)
(k 4 5 0x3490c9721a68d2ae005e4695b2f))))))
(br 204
(k 7 12 0x8c383f6c2b7b2503d741a888b81204b5817351e82c44190f416229f39204887276b9f0129f13b02c329f2110320c87f8b82e7c128a8490d2683d0d0dd343fc5c117f416735c1795c5c4425c7a76598588e486e718b832117f41cf)
(br 220
(k 7 12 0x26112f11645212c40ba9c44d55c19491b9eb8c110274c27b10134a048c8fa8e01aba172f11351501e5e1c41fb176952c0d5f35150523b1f52447dc3b14f224f4a1ba390e0d039234a24a3d881704c7ec038b8881e5f0fd2ab924d4f5c6ce07a87a1f60f4643d117f04c151119c3e9a8f4443ec15893b1a40346487ab5e19c1711d52f0bcf)
(k 7 13 0x8634d78020b85854bc04d9cd42fcf34ab877270a30ecf8af52410d010ae0209c16033e7601a1e5e1504282092199813350ec5f0f10de7d417b8f8fb879eb38ce070ce1f038fad4b143a86a0e78c802e55182e26124ae0220b493b58f23482cbedf150347b53834543b1520fe2d98b859783dcf03d353b3c83dcfc7278d48170bc55711))))
(br 76
(br 204
(br 72
(k 7 14 0x198448e6fb0f86a0f3d44ac4b16f9066d50f8f7b5123ea0b2220ae311c04a5b15f70cc5f00a28be19b28f8845fc4d1250e370d0288e020299889050f1b19d120886607ded8447d71c0f43417d287b5a0bda0a82f248fa8b8de246c0a8f5940f8b89705651f10541505117fcf)
(br 182
(k 7 11 0x1a8669a092125ea21c175c08823ae0a0d4159d7dcbec0bccd22a3d0d11b4a110d47f361e78b384ff470ce94fc14719086a2a1a919d75c4911869051a48e3c7d349273c240434a65c38f0df2d7170d70d9c6903c1e68e07d29fa6f689f6173d86e9e6090429a5291c151105d789)
(br 82
(k 7 10 0x1143e219332131cff9e0f484ce33f69f819908b23f9e12004144d02bf80f589e89a00377b6088929d01ed056b3f003b61ee880882f6bd8e5ad4680f891b7c1445ff3f5c4d27f85f7860f4341af6829343fc1908bf8f6112788664708f6ac407ac4f5c78e7e0cfb47f0fbcf1d)
(k 7 10 0x690cc04cecf19c123e99d3594150280a33651f10cc7a3221427ad06d8b4408536b43e0380423ed05d70146533194043f8093848c3092fb0f4153313a7ee2f100209bbdb3d828c3092fb3f6b))))
(br 196
(br 96
(br 82
(k 6 8 0x5f8912c66339ea88f2332f0043e459177a0f77d05014322515001455b11de417de821970f70523)
(k 7 10 0x55b82b7a17cdcb12f8ab48691a6246c151907d4de61e814dc2ad65600a3e5f1b0dc2a3493bc83d370a83e0ad68e00a02b61b0d28ef2461e8bd0841eeea0a029ec983234d78690d1e88438cb9181969154779510ccf2348d8230d190270d108547d01a6e9b4eb17901423ed1b471d))
(br 120
(br 186
(k 4 6 0x643fcb8a26ed603e32159f51c04776979)
(br 74
(k 5 7 0x53c9b20d1645caf79371ac193317cf42751c05e4840700b8c0d16ce28ee57923)
(k 7 10 0x147c432a930dac0d2fa87fe9f17ad98719bd48e8be20f94fe18d9ca0fa928e02f2034c64617c5f2f24918be20f721d707dd3e193c8c6362cb7c8e8b8591b14abea1b26ed6108dd3cea4529ff94a008febbcd985b6b0da7c11d68021af386004be4629424025f2117cc66722c8b5f12b43dc845f37d71789)))
(br 48
(k 7 11 0x7ad10641c1e34845fc471b046120788dc073483c85a90070d440f89056b0443e8280812050c81705117f03d4f517b8f892e57507a8e118882bce780fa88467356a14af1f79002331e8f8b9c869af0bc92020a0f786d61b0fe1b6917098d)
(k 6 9 0x718146c145e4340080292bd470500a365eb1a092fa234287ce47b1c62aa912545e4373c248d823c36b0921e05c8da63476d488e1d17cf09))))
(br 176
(k 6 11 0xbf862e9a663d02a0e3d004017d0f0517c332f4506a0a999786abe04917334d124dd3e8782b28f882b1f025428387ccca9618dcf534151242a7a1a3201ccc3d3511)
(br 168
(k 7 9 0x3ee508c4202348482a3d17815691728c68490125c2f7150900a09ed04d87131aca03a7e29a046f202070d1122a1232124a10d790340d5906cd4547a164d525cd48c630f5646a2bae2a86a2a1e87a6b7a26092ca153507aca1559a10511)
(br 152
(k 5 9 0x13900416342740a684c6901405140a2234d0980868c869050921a05a108c23811311)
(k 7 12 0x93786a4f8613b28ca212799443613e18c8122c49f97c3276b4d374025101c019f7288c80e516b00e46220042a461d00ed7120664d45bc0f464016b6f02b66124e2609866810d24e3b261fcfb46c2c53401c1562355d0b6024eac4d6d57d4fdc09db1a40e119f5625f7357bc38d))))))
(br 204
(br 184
(k 7 10 0x656f73b402ac889946c398220a2fb3b03bda0fc23dabea2fb1bd70076fb04a3f6211d1100f3fa068ca2cac0cd64690ccbd476bfe22e55712e2cb48eb940bc86590fb112b050420fc8ac8658acb28e86b876ad992e6905f3aa324551af0b)
(br 196
(k 7 10 0x38dd41971869622ca384414044bedfc424190fa8444be7848437311c220bae76044bec3aa145f5dac8b22c223a17eb82fb0177d0bae9e236004d2348d36abfe2245844ac0353a0202b488822192b2f065ca009a43d34aff88ab80e0f7218212f81f2266324b80aeb69450594889c165c056911af0b)
(br 208
(k 6 9 0x4048b83d353456446840576ac4089a823a2b23a044bc1e162299422089623a09022eb04d0afb8b86a360bfacde1b0b67)
(k 7 11 0x586c1fe4b12e0a090243fc0d58822161fa51824d69676508ce0d8f4442c27f85a8c121fe05e22161fa4bcf114ca19684450e8241f50f90ff17284bee365093e42c088688e650882802121ad14cb421959c652705e6a2216760483e40fb3b215be2fb1b1941b8d02f691b110bcfc9))))
(br 96
(k 7 11 0x5e5f1a4ae0512858159a47a5b0b07068c82a052f916192185a38be02d880e052b8585f5880a16d2d600a03da015acbfae769452c46917a8d2cb1483858c83f258b7c2fc587e6f5ac0ade8dc050c8de2c3f24e8f662385643458ae05451920796ebc1c642c03ef44a43af7951)
(br 126
(k 5 7 0xcf211701e1a1662c14150356527b4590b2422217c5464bec3b27)
(br 48
(k 6 9 0x4302c9234d7c6815429c807af8d35e5e1603ebd0dcc0b218384503f5be8f5ea31a2fa4ba18ceaf0ec698d1d0b1105)
(br 102
(k 7 12 0x49a3819af6b0bc6917bd784eaf0e828886911044560a1a444565e00b7a0f712b488e0f5e5787b690d1a41423866323a0efe21795e12a8869111d052f58d01eae0445c065e4041e1a69b99789722d78ac2f4065c4414ec0d23a5b2f2f41444596f8325e56019694bbc86815c6028ec69450c91e4447efafcf)
(k 6 10 0x3b4141a2fc6b3c2cabc921a06e34013b051241571a1c987601eaeb21a758b47005590d21888ae1533de4794319))))))))))))
(br 121
(br 163
(br 132
(br 188
(br 196
(k 7 12 0x26b9883ab9102b06474ec4807a267406c2660e6070fd148353ca5139bc12b09491ca816276949d29398f8e7ba07f8ffdac4a86e94525b8900e44732ac732d21255ac9ce44e93ae61e1193bbe73295f)
(br 157
(k 6 11 0x2cb980539b28b4658d02c0f9096a782787604845e261a82d42233e0b35a4210b98d6076ea58c21153ab0cb1a138f)
(br 209
(k 7 11 0x5a1616ac8e60ab7f891735f3ab32452329656c24b2c386b730122f10f90244ead1f3abe21d8cca1785e2d1311d3e74e4118a85597cb4113fc28ab1846ab650a67411c283565740a4163ab2095848c4b4f95)
(br 66
(br 88
(k 6 11 0x10e43afa54df60ca125e20fb2541497c5405658f54fb811247c1cca4be39150593e1cedb2ee93a4eec844732913a13735f17aa62d390371a839521084b210ec8124a1f19)
(br 184
(k 4 5 0x3f717a82594950175a075f13)
(br 220
(k 7 10 0x2c2fb794c9c1f0901617eb46d021f211819630b3f5130be2a0e772467eb4204c5443c89bc492c93909684a8fa048c21166c6460b130b22f212d03f44e9e05a241f60584236811303ec245f2765a9)
(k 7 11 0x1248b9978819df1ccbc2fda8487d832138a4840fbdd6f0b41f2f1128169097fc924e278e6dfba04812735f30ac5b2625295d0c24630827a959650e629810141b73a9219508c1629dc85365168895f300d84a449471f0c20b65dd399f))))
(k 7 11 0x2ac220129321ab509949c8102c5c0d60455444c0587c2b25932884d21814f06c4713a962f273910e9d2104c072d155d025876fdd809ab034e836cabe2d406c22786896432a16892ba0b45e4e7211926cb2a24c159faa88982609a10954f9212dc911a088b57ec5308d68d8423909e552ccd09abafb1fd)))))
(br 89
(br 196
(k 6 9 0x248cc1c5cc3c1cc042c9d71b903f3a52be1085415630bc42216047fa2b3a720144a6f04ac252712395)
(br 184
(k 6 11 0x1bd7eca05db97e0154c027ef565c8376eab8d0c2050fb283f562200a87394a98726ca00a3aa756058447f6fb7271970a056141c15050be46148e49a423e82205bdd825113)
(k 7 12 0x27f859118ec0872332a415419d01655bc8517c723e5e308a908c09bd941602164c23a0673a31c38f908148d6747c8d4c27d481f5f4aa081f028893c054107fe3e2783815ff43e47103d1c033e131b02ac2d7f41d752a0582b560aa084cc329939cbc8a6130a64e132dc269f39209d420f7c304e04a73e6e804658901ef865330ca63a4e13a9b9)))
(br 177
(br 129
(k 6 10 0x824e93824d893a46831a27c9dfc0a8283e2b14e86c48131f50bc9217092031617e0cfdc80680898371a1241a0287278f06c021785e3601631244906e081883159d3f)
(k 7 13 0x3c489a0dc881f2c8d82b3b127e3645925070f999aadb36c710e898a61f23ea03406ac21c847c1a43a990e131b09e1a0282225523eb7202ae73a01a74a414cedc9f816652490f222750e3ec61261d3a431ebe13841c8a0bf80a82c760c15299f274150558c06cea1c854cb51b8922409278d48533f7237de4150c8d81a069bf4861c3284ac6b2219d8f5d))
(br 199
(br 12
(k 7 12 0xe8710d02c48137201dc42ff8681c7c43f838147423794105a32a9ed9e6ac890ab2115b29ce2a55884ca920ae08e91a7f5c8f887f01718f09d290543c0687bdcaf8634902ac64a4e80f04e46100a4a6123953f)
(br 45
(k 7 14 0x14a290a52a0842a3a724e1c83dd6e08ce506342902c75fc6f1a8e41ca4895a51af38071b0f003620bce8432b7ee3fa5281c7c41c908722a0da44351cea9180e163a0aa441a0771890094f135a26a4dd17472533f7222484160e58d2a9d1fd00a2a950557c632ac54e47446ae42fa50b148f89c63c150a41e01dcaf85e230293ae6722c8e29e23953f)
(br 23
(k 7 11 0x1a1f0b2ca232253c4585704332204b0ec232924463ec6be2681a160789b5f63fa3f8217f4d274a4850b1d0343f6291f106c0d014eb8ae84623d6594129648c44ac809256165632781639b78033f29219513a1fd014749d1a7f1c400d583b3e4f124f84b131f5b900a7ee0ec683a17130049e3c126ef045cd485c8c24b18293ae6953f39)
(k 7 14 0x1d41076340ff1bf6c1307c8fa82b1d1284c8700c883915a11c4611fb1a838391f1065c435040d0d8390d42a9d5c48090fb01204a7887dd4dc8831d2fcfc49113a1b12de8d02c6a952f816721c8f8802e2ff1e0a41eb95f014091124a2e01495fc48e5455c284c9a0281b578225393f))))
(br 210
(br 184
(k 7 12 0xb0117c6b3a558d8410986c4809938086b3a2c846272743ed043187cd582f8700db8fb9562548446820158c4e2405af8de591a2f83ed047e5b938036dc265d374149c04024a6ee75fc9112a4e1a21c9d4a0b12559bf40ba51b6f5)
(br 196
(k 7 10 0x4a8fe4952752a72090433ae652274e57e95052540d00abfa0d211ac897f159d0f0077e39a567c734a8e4a41cdf8292a5880b12558ace87e584e026752a0687c44c0a7f202f3ae6524a962890585f13159d0f2fd)
(k 7 10 0x1224faac87611943c7c4ad282ae20a8989c3413df83c2b9505005662d0bca61721014ba46118547107a56cc6317130591f191164149509a34bc40b11a88e89f2c09a0827220b82a260aaae340a89c8d08150f90544cbf270d2fd)))
(br 34
(br 184
(k 6 8 0x4aac828bc842f2c8b21a920686a0506ae816ab391515a2e130e4278d07425724a308631d590565)
(k 7 11 0x52d65b84c590e49d06340e5cc39c6948721d27417f10e36010178509a0c68724904c540dd4b285923328262b220982a82ab8da109c0b1594c5f4a0db886c4826358d69e3523984e022f04c2c4a8280995611cc852f392900dbae393720a80561331cc159d1fc8a406a153ee57c388353ca53880a52472a5e94cc6059787305017577a2515393f))
(br 184
(k 6 9 0x1645f095645906a481953179648d04158a898420b09ca21d15b71c424b1d9874469fa0544408280a461553ab)
(br 196
(k 5 8 0x2ac9e1e0b0321e9a4a94832398a572bee273846a66097805a39ceac54156339)
(k 7 11 0x45cc1127d9486e9c87d89d397327072e6a502a2f3929c908c4d1487b8536e2f50b6e13c90467229418d0dd3973234a5fc1c8a87131a74e4bc291c827392f055421f069690ea7061c80d1371010e415350e6949125435c46e2409edc9e3193fc2381133912a0a398bce4a44f05d02091371b9)))))))))
(br 180
(br 152
(k 6 9 0x3f130fc2c0bc4e44f5c0f87e1ee16322c44e2c08c4ce6a40bce4fc238264272114e436c40d590393f0301abfe069fe8c84e3f450bb70b20647dd22130b3f2d)
(br 187
(k 7 10 0xca45234126da7d135217cdb91609adc5a8a1fe2e0280c8b3297d2a5213e5e2060187c514e4e2fe20d2f1604b284f3901252ca0a20ce4e206178e202328b42515ac13d484a0b49c3464118a96426478be3fdb78d13b280a00b9b3c392f450b)
(br 177
(k 7 10 0x13a9390a425378adce4119c87f8b82f030e47c40fd09ce44d9c94cf8391f15bc7bf80d2d0fcba524784f9f478fe8048a918f88035f1191666a2a79f9cb586791a144c4e46952263ea2ecf81305edd144b09d65963c0139c8e069d0333a0bc6447459716432c11edb69e28d036b3f0b)
(br 167
(k 7 13 0x64a7c0f92d546dc3293c4f7461313d484fd497c8b8297f90a4717f90a4e2b716978e489b7f913e7365e33efe25495052905e3f29214bd41f8cb52463ea1f87f2e9b2f13925dc5ac04c0209e7a78d48962e8bf7a1f505f4a192c97c8bc6ecd309cbc65c4b17cde485ec12d41ef2a064cb76b55d9f0bd8234eed6abe4e80a7147973f0b)
(k 5 8 0x13a554b90e4ea5d3612011fd00b13279ce893a952a8720b973f)))))
(br 188
(br 84
(br 152
(k 6 7 0x149c87e4e02e3a0a9f86ac897910bf6ae4e335243f41d0fe44cd2739ab19b562ae4512273f0b)
(br 182
(k 6 10 0x1913ce44f088ae5ee1087ab08873fb2d818be2e8df37afdaf868e61aafb0806722a0d435171304e7c09af91e1daa8a0b93c23879f80715054a9ed17130b)
(k 7 13 0x222c97c09bdb55156c3f1c85eec26622864060cb07542c6f038be52178582737868e4609243417091461b2e0953ce5149f0fe81e7e16b61f984688fce4a410856bec7eb6062c93c4f390893f4fafc922961639815812f70868d84cdac290e46a3a0b05f2be0c868e45f1ec527e8a04cfc2d6c290656c293f0304c721484302d561337f)))
(br 116
(k 6 9 0x18672228830a2fb4d081450e64ecc39511311a22a6a089bae54906811fc989bf86102b5c571335268e46cd703fae060885e8aa2098c6421f129ae13c1930b)
(br 76
(br 182
(k 6 9 0x17ecca153128663a03a1a6bb0a7da362401e265421c95157c3f42ceeeac5d894d20d2a0147fe9f6309342757024a8f80d451935)
(br 212
(k 7 10 0x321a8a473aa25d6c1f25f777c140f93bc80add0656c0ff3747dc9c0c0e6441f646089a822c26616c119107d9197c4699b08f891ad70a409912f8987226b092e39912fa891a3ca689fa2f8790f513ff13273f)
(k 7 12 0x390971fdf050be97d908ad839a1098592495a6998423bacaac4a418932a521647434136e82fd71f390b22339912273f2b09d2d35e402aff5d4241994062619a04560907e0a1fa4a4889c6185d7c24198bfe85aec25202f1fd17a10c62f04a7e85f7fae05c019fa8de8944ce43f00fb419cccd3ec4e4489cfcac3f0fc9d2c17094d6b)))
(br 96
(k 7 13 0x4a1b9301f60340c9cbe409abf8150d1b0942c74251c8294883ec108e939182abe357f06a2a0e57c6a8a361c8c7561f790ca56176617ef422cd4b30bbd2f9039232f8d7064c048137f20d152517)
(k 6 10 0x5058e8175604eb8360b0240b0db08bc1a3fa1b8165ea06d3c75c2c87c2c44029386d9474028b21622195868ccc0588836794fb1fdbc0da282c6f0fb04625ff4110ff1f1a1)))))
(br 196
(br 84
(k 7 14 0x1f19c4822030b07cde9725c0b1909c1a0785c2c456c1382f223e090fe4f61a06fe03c7c5f8ffeecde979101ede97890df227b17c39488253c4a40c48cb8167203f47dc0b1ca24099d3ff00d3ec9d03f77d3f57c09c66743c04ef8e4a56dac1fcb883c078f81e1bd601dec1f6a122d6725f4f80b190f5b1b0e424a2938954b86ac81fa488d64e7356304e40d970b79)
(br 116
(k 6 9 0x4d5b16e3402eb888292f90a4e326061c814b78d0070a4b82a682fb39136b11a6649a381cc697e1ea6623ada28264b8e4140c2c050f716469c4b68a722fc26f60f5f1b)
(br 68
(k 6 10 0x16258afc546e0a00dfc589cb3de4361a2c4175cd10e5e43607f766f2055e5449c4b8280611ce5e4d62b620daf89956272f8480697878150d33c270a9658c560b2e0140ce41b5f0b)
(br 182
(k 4 6 0x980909b8936ac27d8e9c4194d89)
(k 7 11 0x2722895899912b61673c0143f1a73ae068a45588c141a0b8f9c898598ac7e2497274d791e45f5b0a4b616273aef31a04834640153f75c441cc897c3ff46a8ac40487e80ba64e06fe0b9125b02855390bc682e3902dfeb8f617ca245c8913bca69560cc0b9602a4dbc0f018056c1382cbd989a4b9c881392fb1c64d444b92c8cbeb117136b)))))
(br 116
(k 6 9 0x12c0e4c01df88e890ff03e06fe1607e8d8b6110521f63dc88180f81bf858f6364486d3c6a4c301444216e818055d1b41)
(br 84
(k 5 8 0x88e86839411f0583082f6c22089646a018458505fc48818ba6f1bc9cf)
(br 76
(br 204
(k 6 11 0x681d612683fc3787584124d7f0249ad66635d7dc8d0a445fcc312c02c3d76b0506aba5f1b12e050333a66488399d0fb037f03524f686f05895d1bcf)
(k 7 12 0x10a0509d15340482a2e320f85f5b039c45dac2b358367e2516f1fdcd64e2613854151f10a4295fd185bf4ce345080cd695290b23a1a09d1427033901d27c308e0535e41c94852c2025c644113501a05a90cd844bc780d4784ea48cc3220a5140a6bda07ce4260504c548a1903e0a8e86984462438a5444054b80b9261010e40395290fbcf))
(k 5 10 0xb0d4179205c360452eb3ae0a3981c03dc35142a03b2ea86c59228cf9711050b8f))))))))
(br 169
(br 180
(br 208
(k 6 9 0x1fb0dd8c36a0737606025d82a03b52d80317a858c8781f9c984b68a165944a0fd64e4173f812d6ea0fe441f6760a138fc5a359788943f3b1597)
(br 190
(k 6 8 0x20c619517606be05afe0b033c97f6653b9720c6113ca8d70b07c522772e0bc40c1788ec0c2c17315f3f)
(k 7 12 0x61035f0a159050065e2b0b04e063cc78ea0b00c4cfdbc49f2e054721e0042e5c71006c32a02c643c1ac14f2ea0b00a12772f9202b765b02a16321e9505e21fa0218fdbb0fd16c065ea160161e3e21fb3b973f470fe6b02c0cf32e30ca84a235f00c13a242c64018581d47dc3f42c72f24887dcee5c03225e6540b11862890ec7f68d0b175f3fb5)))
(br 116
(k 7 16 0xb65161a2846510b70cc40b10ec28a02d84c445188714518cf88e31676797ab982b0a8182b4b12d556ac20ace43c02cac4c0595a682101364260b2b3b01ea9eb9f2e0a309241ea294fc1fd29d83c49bb06e7fd6554b8c20f4ba392e5725c2c3d41d8183d2e57114dc970bb55f911818ddbacaa660982e5cac7ca51891631b506695310f512e7ecf4707)
(br 132
(br 199
(k 6 10 0x2b3184a2a108122a75190f00125c704a2a821ed0e4655b280e09308ac48f68f1054650f9db025db23ab3b02c2a170a4f6467ebe039be036195)
(br 89
(k 6 10 0xb85624ec99a5420bda1c3f0fc3d45c0c67f62520f9439a1a9cc75ed0e30856bd419c186c761ab3875333f0f5235f)
(br 177
(k 4 5 0x15470070f5193302af606e247b3f0f55f)
(k 7 12 0x83018c22b2942b839f2387549190f18461184fc4ac03179848c308181c3d4cc148398654bd00d3401cbcfc48c1f9185c26290527ef6870f55f05487610547b6100f7ad04b0812922e0eec266952b3f107ee6031a8434910eeec2661c586543d40a8643d2a8e078465e03e0cac32818644d094bf21f8b87aafa48719501e0610e461f9c457761cbbb))))
(br 196
(br 84
(k 7 12 0x58161f6e1309cdc153082a61b51e52444bc87ab7d9123af35861630821cd6185c99c6154105b8913a28be2a1e64c2c3d4e325ce35b8938c116b1d9382d1c370a9c6798938c764e0fab44b89c98f3ae1288735860f8885daafc84e0c8336612e183e221656718c3d600d865c091c810cb998f866be618904a2fb9d68972f1f12ecb19070b17)
(br 68
(k 7 14 0x9a4c761b38d62f24b81505030ea25071925c442c13ac41412130942a173e2184c1200f1a0f70fcd9807d7510b0262a4ba182a16df61ea04c1f90b152481302a97078f8b7cec9c43b101c975903f20e2a16bf225c975f904c176a2a0764e8692df68e0b503239d828247912e2b62265682597050a48e0e165604874ea01e3445cf17b5a053b0b17)
(k 7 10 0x610517ac687530c4e781d8d678481e7f08f12361d51dac3abc8f3139e11dac6e1cbc87503092eaa211c3c1b5f89186c45e375c13cb8a2c625c14ac2e3080b6a25c14ac1b3ca38612f876245cdc797718c3ccb828fe65117234d01f2b371184ba88280a4625c14ac4b87cbf1251588b9080a391513)))
(br 212
(br 84
(k 6 10 0x3c71e56c3b979f00692c70ee5cb61ea0dd9c390473cce016f2673ff19c3c4fd71c1cd18eccf3e1c87dc601b8d9c15cf41b5)
(k 7 11 0xa4ea046228dd700207427200ce44c1092e47029a0c832261580a464e1f8c6c784b051c847ae13017ad50a684c61cbbb0fe60604c9bda5084cac7e4291f1b50eb42131841e9aaace088613365044ca1c5552f124b87d9592e03a5cfc48c97b5cf))
(k 6 12 0xd1c49bb1841e0f50241715864fc409c987a81e8f76058557cc07f818ec0987ae39c61481ddb3b3fac07a94209153b97))))))
(br 151
(br 109
(br 76
(br 196
(k 7 12 0x18d2ed1008260b8f818260380713079b586c5c130dc262e061513a060181c4cc4fe40de886206c3d57d5b607f5c5f62e2689a3e6e0a898191a1301cc6c4a41b688bd07970c6c42366c8db5290267fe1b5b037b)
(br 188
(k 5 7 0x16c09689a84a371c8176a839cd34cc268b836150b8e8361504c5f441b13484f60fb3303)
(k 7 13 0x1620d8f61b43978528706c7f097b9d3516238dab241381d500d6b715d16e1c0415634de2eaf503455c600535ae1301d8c198510a6a01af50241a2ae37f02c8e8d8e65a84a3f4673a6a0c8c6d602631e0d93c01eba84178189bf9620c8080c3b8b8c23fa2f12b783e2355fdc6d4711c6d4716f6f502f5a8117e580235553167)))
(br 116
(k 6 9 0x7185419c58445c8261a965c809ae131b038521c6f9fa580e6601c4c1f86a5842811b178180ebdd687ec1d89c09a90a3ac58d5b101ee5f352850d0131)
(br 180
(k 7 10 0x32c7ea9622a17fc0d1702c2e267e060b25f272688fcec3b50c296206818a83f0317806021752648fc1d0131d9bc902eb60841a155b133f030e21f64f104f247e42e583a8f1fad8c285550131)
(br 132
(br 161
(k 5 8 0x1aba1d96c611c434e762428c8097120cec711cc7b5ea8129bd5bcaac20d87)
(k 7 14 0x38aa84a33b7a6cb6024941e1c7307e265e17c38076fe3839e5899fa5d899647ad96a275963ca107984a53178fd95632178fbd8ca2e274bc4c7455929547b6704c4b3a660da75c4d40445c27220745c26099fae3827920347f6acb53d84ca96485b21abbf704c0983eea71c0389e48097b09d58e8ce6c130c85f52ce0e83ddb62dbd85c15034fe41d7b133f03))
(k 5 7 0x2c0d09b441368859a8c21785998025eeacec408e8ce840f9082b0a0d1303)))))
(br 82
(br 76
(k 7 13 0x67760ccb43fc16b08346c1337a8332dcb2a98dfc0d176553321316702f9d709a885bd1038062418a4856c4fc0a9a85f2d9031cc4a399b84a724d339b006ce1359efc3ba49882f94981cdae8225310a9a613700d94031a825092947c8350906888ada88758908061f10ccfe5aa1683403589098b38210301c36673601c029d39908210358948033ff7b3f0f5)
(br 196
(k 7 9 0x3b031300d6a00c03b513b9a904a26ef49a42265681a22210f73100c020a42606010f525da20de7e2661e1b835720312039841a1dc4b66cd2f0440706818a859682e40c34742fb090041ea5a0681c07069780d03150bb7)
(br 184
(k 5 8 0x2d4156f1b901a3a3287d44b6f97c95a0d3b0b02ee6dc3280892653531)
(br 52
(k 7 11 0x1914c025f11124d86034557c40c01da819838c80c2396ce0680f58c380c84113987d9465891bc8b07d65942fd65954859cc40d038ca0c8a8dcd40fb030093502cce84110485f6bf25a1a86b7a19131f514a910340d3b0fd12276f606ba0a8c415970731b150f0272617ca4d3ec093b03b59b0c4030eb456a1fbc101c645b0342606318702ce600c5424155d4f1b9)
(k 7 11 0xbd48834443581849fc064d41e2a0b1ac9a3597d81cd83bd0a48226709b298813150597a0f703dc84179bba48060181c3387b9b195a0253650849221eb4b90129b28fa9880d3b1881a0bb9b70f9)))))
(br 73
(br 199
(k 6 9 0x16b09b9628504ab2ca620dc0f8c2f11e019f97db98e01b1cfd3c2b81f8e7e5a160d4241a84e08870f1a85a160c4b21e130a3982509356116ce6044961c0307e08032f3350d15)
(br 190
(k 7 10 0x6ab810bab18430a66e30360e350b582256105a061a2a0267e065c8339a51b700e325a162d8412f871bd7204f1cfd2c0fb0872f3b1f1053363f2109f8180397858b71f501cfc0701d9d128242026ad94cc24ecca6ca049cc1f91fb153531)
(br 226
(k 7 13 0x19a168f192ab0302c44ec1b05e0e0308859f80f13f0175a0847434ec0a4ff5c453c08e58a63bab1d65f6758d8071901b342cfcb404bf88b40d2f52054c6a9c9aa150f1d142a6024942a611d0268f712842c35a0ad082a120fd885621b765fa0e83fc650916807211cc54fcb71840f151d6f0cbaa6103f0f1aa587f0a2b779605861ad4f0040eca21c3c0935155531)
(br 145
(k 6 8 0x7180d4f16516ca6238c2fd525173aa1a01838584a4e80c6b0a0c76e2d851285877047043d62350d15)
(br 196
(k 5 8 0xa98b9862639d01fba9d2de88b1310709e6202064a407e94899261b3717a1631b903)
(br 76
(k 5 10 0x150730799bf81a361cc336f37a84b9655210a98b3830b18c221853306a120d159b)
(k 7 10 0x113b5cdb93c4381276de07882a7629c4ad8c21a8aaa988421518d26ca0e6399ffebcda78223386f365a17c4b17b2509989fae3972098b455c619c2fb9b7168585a034eedcc44f0193b00ee42edc9b01d8c651f06a2aaa621f21b82d730b4d455c61685b365ddc858de0d4541665cb00e6cc4fd7240c858ec675f9693c3706d3e6c0eb282a763d86466039b31ab)))))))
(br 145
(br 167
(k 7 13 0x2597604b7e49cb565582a5b7f15c24c29082c2a2b82c2bd7925a38c2a1a9e0483e0f86e18125e206c898807650a9524f01b7e2823dbacb70dca1fe168c068597b3875210a63e756507b49212b8dc632b8dc7e40dd185034566c24854c44b0b19432870553c6a4870a4dfbfbb0542f1319bc9b9)
(k 6 11 0x6ace81c3ba7a841a7a8f8928cb3ace00e4a5a39c28345413c6c19d518b39a372160a63f6ee0b2145a0b068a9a817997f868c60d493281a1602105723265b1))
(br 190
(br 55
(k 7 10 0x20b380f3605824ea7e054be5441f8581ee413101f8599838319b0659cd494058386218a09aaabd89e3126c4c2d0e6776e189444f242c454c4dd4f0f901aaa98b38031b9b41872fc8a018067ea01879e48df0300c0216313fb9)
(k 7 12 0x142190c494bc12599441ee2792a596e4f18de9340386419873d96962624d9444c5fcd9420f7310f9c70c4a118d66176e0b454b90b2dd22629f20197b3500968160ed7296dfbb4bdb8312d5b9444cfd7244f13c5b9de6968b1cd0126b12620179a1b2d03e19351998cdd590eb1054d44f0cdaafe09442018d6ef2c15b5316705b266a9edfc331b9b41))
(br 46
(k 7 12 0x2dcbcb7090093b5cdb93ef49a0e41b120266d737a4da902606068a82c1b004ec13674f1be2a0b0744c6e09e6ea4b47b1ec94266526815132731c706dc6151159c13ac6dc2d67bf0cb8207a482a6589311cc121b9bab02d36b918c7836e3188c20d1541)
(k 7 11 0x6ab8c4312d858540d9cace4ecd818fe4dc2d8643bdf0fcdc0c9b0765e2dbfc83cdfc090c8ca3e626af61cc06d48fa9d91e41bf03f21db1018ca0249454d4c40318e8f31359b870a6ca42994851b2d8587803d89896c2d8fa93a5b3f03b9)))))))
(br 157
(br 188
(br 165
(k 7 10 0x2b541e0bf54914bbb356340f8190218455223f696ce064ba1e0151f937d25753ec3206521242a062043f6c207f53ade2a1e9747017a787ce39460f9ab1840fa982a09cc20c3d48f8e398bd3d5ec978f07)
(br 200
(k 7 11 0x2e136fd02c26178346842ee878f8ca1fc18286f0f234a447f8bc3f761c472e85187c85fb6208bb7e922a317c1df82f07ec32ff64badb7e85dd103cd22ff7063e214cc24d4118c783cc180f03cc84c4fc771b2902c2d27e85a7ed61b6f9507)
(br 214
(k 6 10 0x30968b8e6d630a5c2c4b98644b6a5870e421eec88533914c16940c2d20d9c83dd2a4dd0ed9d64676ed5ae8962460c13730a662dece0b7222f6f235230673dd9f2453a73470f)
(br 207
(br 171
(k 6 10 0x23238879708e1ec20647ec172323896ba9f69a2594c3095858c22e8787c4b67d44702c3fb6b3f8f880b1320c7b78263fb80bd7213f02dbc1089a3e0c3fc1ae8ee439dd0cdf596129)
(k 7 12 0x399f1f8570c86f20ca6aa2fdd399f09fade8ece1c84d41168b80ff27e9f84cbf4f6b04cab2d0bb566ecfa79d8171317aa29e07991cb42f442f4b8a607a1867a34b61870920f34194afc1fa4829832b07f3e47610f03))
(k 6 9 0x990e47610f2fc610f0301ea672382c0c418da1008c84411761bf030874ecf91d843c7c23851132b058784929528161e1cdf818bf6a948074a1bc773e470f6105)))))
(br 116
(br 81
(k 6 10 0x2541c31114e2729201c6cafc92a2f78115e590856318af2c03678efacdd8432d8484163092421d9642c2bf28e24ae8593102fac0b552b0f0fc561196c0eddcf97)
(br 171
(k 6 10 0x1787f05c8a941085a3e78614b8621e65606e94050318918267f0d82d4a310f503f91f13d83e252246d8a39f8f648b7816553167)
(br 117
(k 6 10 0x8b52a549d1f8a818158108e3b1fdd82b96552b0f0541e4b214471d05881211583c97977603a828e0f51584b0f707565bd4ab429041e4bcb6f6107f3036e8040fb2b3b016dda5cf97)
(k 7 13 0x30ea83a9084dd78e086141613bb27d561ab3b3c615284cfdbc0c2f04c2a851b214ac3c21084b43090c284c1659642c209cb85c8830808d5563f3b03f1c0f1849622f5cf83b5603d7e8e209880f3103d1dbd59c13079fb78310f550e56c184046a03cc41355679f03cc267ab2f50566115525c41519d852c610fcb73))))
(br 132
(br 89
(k 5 6 0xb3938978654902c23852f07085563281d6403958bc2c67350f)
(br 177
(k 4 6 0x21d620e420384a8b392f004b18749)
(br 210
(k 7 11 0x5014fc050c2ab7749178083ba5b08be1c18484ee0b672acee0b870f0142f13048619167084612305ac5227e061624659059580a1e0ace4bc6721d0c67048124a07b8b9181ee2c52ddc0333ac82b0962a1559625d5baac84558ea1a497e8952b07906d52f0ce0687164141607b918ab0302a1d0d8401a1d8c1681ac8062f4349cb)
(br 221
(k 7 11 0x8749125747b0ba944b1f87b080bb0818ab213287c6855908183c03610f118412b0d58d4242b248b21e0b1834b770d56584148d05e6a30c3c4861650e24a2f2324b3d08952b056ca1e0e754bc59218024b65490bcc03cfc0c0210e461f9c1c45e60f210303e1d8c082ab3f21035961cb)
(k 7 11 0xd55282ad7f60c656211e7f21f1194ac483815c4b2878b243284c31d65490589f923065235070570615ea9c97853006761ef2a29485aa0fe70ea3ac7cb2852819d908964ac60fc0c359d5961)))))
(br 196
(br 84
(k 6 9 0x7207d232ec2418bdf8c3cc89c671b7da38c25ef5608e0e1f01cbc0730abc88592e0f25d9e0f1f0480f5190851c238788f96de0585c267911dee5c195b0789)
(br 68
(k 6 10 0x2c90c572e0a05f1828a183ca8a18eac801c8492df68e2f7ab01c072f0780b2e172202854474303b7943d70de9721023e59fe8e92f662a260aa325e018a80e05970bb1)
(k 7 12 0x11629414540c5e0f8a55109a43560b2e19f2efe0e40c09714f10741f4d51076ad8437118578c098b91e469c84dfcd709bc91e3925c4d3c4612481d8d03ec62b4d099b8fe09935bd4ff29323510132304d1dacf357220f39f2e2393426d10f0420baac24641b03cac4d1e47c41e9517a50fe415292543c137b470789235ae13b1)))
(br 204
(br 84
(k 6 9 0x925024616d8fc64c096b9f076acab10556208a75797761fd05bd9c00fb21030cbf8c2671b41cf)
(br 68
(k 7 11 0x20eb93eab58d080af59be7ccdab0b0132e028243fc915887e92c154bc2cb1db074eb0b3f104cf8051d33855719084d59d80cb6c742c5941cf01c7e225c145c0521ae805651d01c3f1970b8f)
(k 7 10 0x6d860d97a80e48bfba34172346e9487111d005c36b1846c11b083e72008b2a60a2fae5892efe308d80721174d043863b8943ea00dbd86fe0b80b7602aa8deb82a03ec205bb015546c71378e26fcb02a72aaff42ce07e843a03eced7ba1c702138ddf68553ff891b28448b8f0c24972286624006432f5a1f8c7f6806190fb7fcf)))
(br 84
(k 5 8 0x1e1f10923e2090c033959044d72c089341139595b1659e08822569f3b97)
(k 7 12 0x8dd70460b421330c039087c47029a0c80e2600e2712de0d75430b28641e363c351f88133f1170d574074b9760619230b2610648e4437c8e5c5e61bb064d7b4614b91433120a5021f228f882921030c87de782626d084635051446105c5eac34d09b7ab78220dcbe44bae2889832de078bc0f2b135247107a83c586ef2c050227342115241e9a135567)))))))
(br 159
(br 180
(k 7 12 0x623e0884c2c092244562038f8221639816029e3520885485030760202775a2018514a8d03270452eec3b0a80c4b319b34432650a8c557242a859060a3582217a21380a31014b04f75dd808d5bb2d879802531ac2a0b2783039f)
(br 188
(k 7 12 0x48a23b165adbcab1b0096fd098f8d4b22e09801d28ac4d17f83908962b1686a78067706a482b1f09493560e47d6594c43bcbfc841bbd0844f0d950569eee1387f1d511a89229884ace582b20a04d04508c63421a58884c0b46f46245b0b4ec9eac11063422d9687d80f12208b49d64310c483bfd8104c1a3f66a12eb47213304260a0b4572f31fb0d4f15)
(br 192
(k 7 11 0x542c0ac444e1722058693e910fe828591705e1a5b0b0d4046442c6bd60889ce60886df85b037f152d006561f3984248a380c34089bd965651868283985814168fd868882f2703154f0bfc1e207886b869ea06c0c0d012f106c020f12510626993966f5a8d818160d019131)
(br 176
(k 7 10 0x64bd3a052c49e2d0b0d452a746a820a5d8b42c4ea3a78d84e13a08b40b4f0b40b4fc309eff4614a5f26a05816defe65e0605b1d524106a820937636dea0553c6b960b47c4160a9ae1a7a81f1901baa1f602f56ec153502d8ea920a7e8710f31bb76369ea4a569dc423a8681a162c9fc4fd50fb00a2a0d0587c1759899d31)
(k 5 7 0x2789e0b2b2482a6a195baef0100205aa96e445b251b07)))))
(br 167
(br 107
(br 99
(k 6 8 0x11c9d4d3d4d107e51c3b27911045a070b4b95321d0c9c02cb60d9e8ef21a832ce5b8b4824e5e2e54a47279d)
(br 105
(k 6 8 0x4d8281cb104d924f7207dac4dd3fae5364ef201c74871103f40fd114b2ad4c188b4ecab9b5c93c884e2d4d8870bb92f)
(k 7 12 0xb575dc964a1206e44c3511d061d903079ea1daf986a590f1ad02c6b4213a1c8f725a725fb3dae2d26dcf4211dc90e23039026a620d41c2e140748eec118ecd81d05df83a4d8fc87e8408ecd91b7855bc8e81d9b6f5309f725c83e2f29ddd1227607c5e523064e674b122765593e6c6c09dc93c4f41cf05)))
(br 119
(k 6 11 0x608684943630463e3903e921a2e0825ff1ab8a1c34ae231245bc9eaa1c285ff17b6e321a2b0b)
(br 115
(k 7 17 0x10df87cb23513a08b49e0f93c4135cf01a627613dc8ef1b0b94a0a268159402a0a98fe8b9b7037368216883870a19694a20489e6d72625e2208830a17a31648e271693c318434a873f132e04c4358285c2d06994866336cf13792079cfdcc88c9b715686620e44d517f4da087b412c8cd271d827839bab2d79)
(br 99
(br 185
(k 5 7 0x41106fc5487c2d3c01468b6fef24fdc8096fafc09a5279b)
(br 152
(k 6 9 0x6b1f12302cb4230c87c11a985a11a9a2e0c0593a59098813278d48a5bbc9b916c0e03f50c435087983b0fd4b279b)
(k 7 13 0x4f50e483e413e6c85040f92097a0f76f504f4a5f200a95fcc278124f4a775e62786f7f3674d84f7213d9c4f98939dd482d571f91045a208282c16a6d724e625e2279a2179b08ee44f1dae40443c69529e8e21ced724f22e50566767a78833645dcb8c0b43f243279b04f53730a58a6d6e4117a3)))
(br 171
(k 6 10 0x17bb21f908ebfa67ae48502cd8b95b4dbd9377e5fe5e608e6cac7f058a3b56705afe317913d4467b0eabfa57b59bef1fc41168ea3faa3675c89a418561e61fa6f9b27)
(k 7 14 0x2e5ca19e1e35ab908d5612ea1457f45fe28deb8c141789e4e4e210a135fd17f8287e81345e6c6831789e7bc0927052143e10614bc48dcb4b162189e95050477e56a460c3adf88e940ed4904ea430fd0144102d2e5dd8e283014e21fa07ed294a7172a8d9c0b27e7b781f24114a8218e044c140fd439b2b))))))
(k 7 11 0x13d5600a04d402e0c456200b5ee4a2913873250b4dfcf10e6e4444d52c45a946713cd80d11d53501f2dced3c5a6a01baa023216438e60202c539e96f25e02a82fe44dc86b053c86218d593d24040fa090e621961c4198b38631e00d4f27d9cc6e0c31879b153507)))))))
(br 151
(br 115
(br 132
(br 180
(br 196
(k 6 10 0x1048231d28baa140c81a72063354e5b0d016d0aa0209002ee0640c0252539c8f8b1010dc4206ea008861714018c8e21294a9cb60adcec6b1550199)
(br 184
(k 5 8 0x5b1583aaa96c8dbcc38d386fbf9e932e671555d027552d8091a898769)
(br 64
(k 7 12 0x1271d1dc44754284475273f502111ba8e9322c4c6020337c467f200debaa787300bf8d75e2a7132020a4d602e618cca03a6aab527c330c01110550f3231d810065e21557e602fe09d0a06428c9085b31808b675032309)
(k 7 12 0x2207e92c2409426f496002565ddf2597e8991f004ac09e64ca02ba13b4aa807361879a810eb68030c805821281b74f90515d045021d256d0243b6ea1284bf42ea798015d6d50d380f6d9b3f5c9))))
(br 184
(br 163
(k 7 14 0x1f49c3d0056e5ea07ff7d6acfa6c8d4011c77d8c1b8f8cc7a8595fe9babe631a65879246836be64ffb54107eec65909450361146a086f013e93825ac37c98024a7d175d011651f4c8b21a210630127373f910a18c5c17651b8f86e31aecc8086e0ff8b9adbefa520df7ad3364221194ddb183e2307c446f276502955078387)
(br 165
(k 6 9 0x1037be3bc9971196d5fc057447abfaecca37d746ca4118dbd81f02515742e2308c651185d3c76411b396acafee1948c09172987)
(k 7 10 0x1b85e0e02634df0e01d9c89873f1176556f31541cac3ebd8048bc95ec6e0e052aa0e5b87230ac3f72307d0663328b82286b798331718554b6460ff96ed61c0f8c68265231bc6b711ccfe499292b0ce3613ef96ed4dc1dcf47c6585094340df15cebdc1f0e6e30a750e2da1a8a1d5cc2709dadbee23d995d01)))
(br 196
(br 194
(k 6 9 0xaaea1f339f49b2a9f41c4708eee6639009410fbe98c878e67129d2cb507d541ec41c8398d9b5a9483f6235b03)
(br 201
(k 6 10 0x6915446024d872361566415cc84cddd9f39b80b183726554060c6959064d716d049e235c7c5b07510649e2422e4285ea15a45040c8bfc9cb47c0e993703)
(k 7 11 0x788ef6cccdbd300d1c675880c0300f4cfdf142ae9b480e019c839030399807a72ae98b8fa0f49c777120d8c831c9c4e6ce02169bc193d0b42d0d390301c698c8c563034b4e40cd3692d42e33a88064e73013f9370ac15eea3867dd3e9995fa370ac346298c5c674777010ec339b87987547550b57f1b58882cfa60f98cee23cc808c87d1f0fb5a1f37390f)))
(br 188
(br 88
(k 6 8 0x16e6944ad168e81eb506472d2194d4063281206ffaba1f21743c5996825a404ae8fa4207b60e83a7ea198679a1d2d0ba231d097b)
(br 64
(k 7 11 0xa4f637c38368708e4277111753c5d670f2040f3db391a2ca78d87bc919dbe1cd42343cc1f6ba1903fc9fa52ad6353d46d6b06c2d27da78de4e4fd1067ef1b921a96c370bb18371b5932a78b4842258e4466e0dce41b5db509975a50641df42d7b03)
(k 7 11 0x284350904af65d0e6ba7b67024b60be34e609458703ed0e37330571a11838461a2848c240c04a3ad4095d0f3f5036ba47066a29fa8ca1ce1d8c3e5740eb68b46472d20e40494aebe8121796bd8181f13f721c8e5081fb9eeba1f250824092d7b35c9)))
(br 192
(k 7 10 0xf9b417a86db806b68b45c12b6b3406b68b809150696bd8092500c3430e4c3a3eca1f38e3d83e0d17a44b401ae8122a2e86db8256698ea72d7b024ca0c602035d0db73f51278e5503e3aca3a89e61b6e1f3920481204aebfe80907ca799025ea6696ed8b5ed2fc88573568241abb6e5b839ae96e685a091d7bab)
(br 176
(br 76
(br 89
(k 6 11 0x78cc844619878baa141088e14bd423023d71d0bc283a5d4985446eb421750ea22ea4c012fc97456be38732118423f8de662b371d0665d21c330c5c23511f)
(br 67
(k 7 11 0xb2b707dec840f8e944dc750326e0f1d61fb40c9be2da98a1a885ec27038d61c3d4618b4f437010eabb8d1b0dcfd4b71bafc91a0fb0b63c41ff8a8e07c64a107cde386ee2e0d44f54c819e94a065ba9ea1e351b0e2fe7d015d)
(br 34
(k 7 11 0x8907887f9fa81a510ae4f0c204371a9f60fb03b1a6f8bbdefe7ee4c8ba4cadc2e9fe7ea2ec0a888e07a98d7412ae9581a5117c3bb0d40f390ac7f20f438094a398083c733aa64d575bc265758c7b04a9eaba4631855d41e9a90e370145b5)
(br 45
(br 199
(k 5 7 0x3980ae83d0e08c048b31ae86e721c4046a8a9ea004343537ef)
(k 7 14 0x392b119be19c6a387a011a8038bafd43ae8ff624ca387b60cdee34289582139330f103c9a009c8d6247338bf87983305d3fe343d40f11b9ecba1ec3f780f10f408b43ec2e8830f1528fa82b372f90dc9400d9bb9e8932108e5a510e9b9c81ea3d87d803121cd741efe6b8e00c47119a873013f9371228e1e0b91c1eb0e528e6022647c4e66a0f5d6f))
(k 5 7 0xce1c3e2450e67f239c388e1e0237dcce20307ae81f190e2020f5db5)))))
(br 64
(br 89
(k 6 8 0x46850eeea85a1038277f0da04439a83dbc7c75005741f3b8843c337b0ff06c877fd06edccd3799)
(br 67
(k 5 9 0x1688532304b4ea65108e85a85e72f4009b93a147c138f8bd4fd7577)
(k 7 10 0x1e870dfbc1ec681efe9ea03dfcb5418027107a7e8ba0f7faf100c425d1ce1ca50fc76f04f5918d3f80f17f4f114a8d48d081c7d42e8fa15323704f1a07bfa7ada96a8f5198ba0f7f01f623ea8a7e81e5a8fb8029fa9e2de0f61fe7ea03c45cf78609cdc7b0ff2d001271d0569e63f55107ca209c7c743e41d176fc7cb)))
(k 7 10 0x1ed344b05d34bf4390e45f61fa4db503f57aaa3281d1740f137514fd721c397b2e982008bbb82517baa147469bd95d087245115bc07884a1fef6171be583b4e5a03c5d430e4c3a3eca37a4c35150c63e6e139bc012fd0da10f9c7)))
(br 88
(k 5 10 0x5d0d824097fd1665166a05422d0104ed81248823cd351b7b)
(br 76
(k 7 15 0x351b03fe5a9aae85b770f0107fc48c39a90e350e5a438919dc06ce0c2641a38edae81a2e699b84571174833727bfb06e4fce022e8ea350ebf906ffa371b03317ef07a87dc0d9a9860e1d8c1a8dc6d643485cbc779781a021e01eab65f0f62698d4fa1a83ce1c353e8470e7f907c227d1a9a70e1e65e1861c87351220f6306074642fbe18460f53ff351b7b)
(k 7 10 0xe872b502554095b024bec3f46536804dd83fd8e86f4110482d4f139b8112f17f0e12f62a8122e00958223ee0099563be01bde023d84de8bab10ca026e4e1f38e334a72d0246b42f6074b4dc0e8038e2ed396a7c80200ae81e28e0fb86fbf7632a6427a1550f9c9)))))))))
(br 167
(br 180
(br 196
(k 6 11 0x11390463f4012ed1c1fb1be233937d851a1e61e8e51f4c470e65c0d5b7b6b16c0f5390425ac20fb83c45b0db53b)
(k 7 11 0x457a4b1b54ca30e806889cb68f630e9bf81a698ac464a06ae9d83470cb5ac2d699d861d30e5ac76da9f2132c6a1bb4d8541ecca29420d4b87336da1f3920887ad61ebf8214a47b86d64287c32456d046ea5aa9c945c2400b4cf4b529611ac2d450b54e976d37c6fb5a285ebc412b6a7889e1a629c963078b687d91fe6bb539c5))
(br 188
(br 194
(k 7 10 0x1da0fc7a97c54a1f9fc745cbf14dbe42f107d8a6df21fe0bb58ed8d7fa10ed3c0d33439199fd4e845d648bb56761047fda0fb066823f6b0fdfc093b172d09eba0f9c82ec20a88a1742ec6720ba4a3a32a6120b97446450d6d)
(br 179
(k 4 5 0x1b8754752ae85d0c83817093929)
(br 199
(k 5 8 0xd407024757f352659c1fb8ae2e3a2be886ae8d2dd870fc1047ecf48d83a12845a2e1b37)
(k 7 12 0x52a64760758a06b68bae81fb48ef9ac0f93b871acfe074b45341a10b45cdc27a692c170dcb405e8c12da2ea787ce3835f693d740725b26d61bb324cdaa2068210aae87c872c75086cdc7423069fe40696c98122e978ac332d2517410a469211b43604ed8da1f2ba37abbf))))
(br 176
(k 7 11 0x4985c4b34724a3ab2acea5e7421a1d574438faba9a2e1d43a1a36269f82e1c9b9420d2842e9abafe822681c1a9e1086f4229c841d371f1ec2e9a0d88422dfc383e0fe3bad6af6c207e2e3ee43956bb26084e4213aaea0869686a2e85651376f041dbc736cbef0e37a116e6a0707aba42174d45da1377f07f26e871b99)
(br 196
(k 7 10 0x198c2074709a993f7266df14d20fa66011d74c3c4470d171a41ca39a49907cadf172cb60b4e461135045a3e308381b37fa78839bb11ed43b5bed0917290e45a07072572d0d056fe6b0dcc8c20d6bafc0f101d841a5a34dfc3d6b0dcc9fc82d03b08d37f11cd22b6b0dcc949b96a0b4e5d6b51f064660e00f58d0d395b7b)
(k 7 11 0x850a848960ee487b561a2682e0f85d1f50d0f9c7076ac117f034428736cf78e0241abb4e97c96d0348707dc0da75d146422172c2a5e86aea7ce48255d076feacb4090681a4a048ba4f90dc907421090b50a6d0dab4f)))))
(br 177
(br 188
(k 6 12 0x8c340d04efa3cd2ed67f1768f5d15e1c6da43d1c9743c14c392e04e88f62f1f145037322a11b767f3f7034122e04843e6a286bdb69a80ba09790e11a2cbe64733933)
(k 7 11 0x2a455d154455dab4f0361480c68ba174d1340d4532b68aeb5119be875d998f0ae020f05e0f1b037994501291a40db4a28770ff3691e6d6048b46d1decfc2281adb46228484c8e62ccada03e5a2d6369fc1707fa3873016b4f10247d51714238b802764b80d39a280b59f8d64ca287299658fb9))
(br 182
(br 107
(k 5 7 0x1aba82d453d1b4ed33624b4643fe0aece37ca66fb45e0de240799c754541ed1999)
(br 97
(k 6 8 0x2f541368010d10e6b3633db81207ccdb6d096a4712c6e7f20dd1e02479a948bb352263c355fb3c3cc9362eb398a877fd5b812c50133682149f8b86a697b2d)
(br 147
(k 7 10 0x11169da3f24005059c3688995331f7e1766c1b97d97a847bf478fedc7706a3c1737fcdb688e3f05e6cb53c4238681a822096832bfe283283320241ada2d3b0356e19cc802bd0a77d1c991913232168353202827e04834149f968df29990590d5d419bed0fc530c20dbf1d0b33742824d8245f8fdec55b71d6d0ed7e0dd1cfc379b2dab)
(k 6 11 0x435a5bba87d420fd1ca60f909681f8bd6357e8203e2e4ada3fa6cdb421280e1f3f2d6110416a3f145b9b6fc761f968b9094c2407ab8da63190d49b0458dd42b0f2f99))))
(br 157
(br 188
(k 7 11 0xa1368b47f44830794af63d8b5fecd4292b8ac1e60f521c0f9bcb95e3dc6b8ef42823983e57072d756111c6d358ee1c6d07ab14840fc5a422341174d15d1a671b83d534107c8572f930a41e07d0bf8872b08e1eff2118f88ddac1fa3cfdc29db6d99)
(br 196
(k 7 11 0x8d0321e2fe3b0040e8e4c91d6f8a0389a476b1625a762e3f80c8798027d47996b35c5a2e3f85a23ccb59fc9b899b71b8892d03e0919024443cc5ca50aa6d99112b04d3b67470f01f16f5d8990e72dbcaab20a8ac4677a235b2dd65501291cc6d168f8dabf1fcd64f07c5b75ceb0de5cb5846d0b9a2c6ab34d2ed11f1097b)
(k 7 9 0x10664370b506840b41fec2822e4681eb8a170e47f26e0ac2fba1efe024feda0248e1f22d27e384d1b57e4090fd21c3d4477f56761348c14a68531ade6234093b7b6d1cc01293450e56009550e46b729c3e2b11b6df94a23998f)))
(br 147
(br 161
(br 180
(k 6 11 0x5c29478fcec3b065fc0f523cf9d38d65fa0fbc531977c3f8c8768e4c889fa82b110c9953e724bd428cbbe265afac6b6fd3e280d3b265acfeec04b68457f174d247214454f1bb6b9955)
(k 7 11 0x1949963a3d0807f95a08b8e64cb28e25a878cbf821c3f51c346517e48a224287c648eda1acdfbf472d3b0bd3283a562e6b0d6bafe8207c1a8a215cc4d1f650cb6835e9a2996663cef398d7168b85a3f96b370821ad74c932322c7751c3c4c8c8637f45293f))
(br 165
(k 7 10 0x990ba821741d1687fa08bdf81e5d7f1bed10337f0eda0c91cb4ecd12fc3265878f03e4fe0bf43a024945f1c1d49bfa08ba871750e3a1d82744b406bd8aa452917453a20bb22296fd0fd8c7173b876d9b)
(k 7 11 0x137bad3d1264e22a9babae6d326439dd4767065148f82e3f140aa8c89932959722eaf0e6988e6fc782e8e85d45cd6d11c5ddf170ff1beba1ca38553fd36bd10651e4c977722b8c91b83575bf4ab819b6b876937cd10fe830fdb7e3da5744cab9ba912ba2c3876b91ca380fa08b58403f0dfc8f6b9919b1)))
(k 3 4 0x1a2528735)))))))
(br 109
(br 180
(br 167
(br 196
(k 6 10 0xec0e1da641605cc4163b1f02c1731755b0eb290834bbb0fd011ac5218ba82c31059d4da77a6c21af4c2b0b3ad6a523b038c80fd6b1892e69108344c6b114ed3c176d39)
(k 7 12 0xba1344d60fb0d74613a13b012d6025adec1f6ffa1fca472052c2369cdd96c04059281c0b612f4f134d7a5f109fd63aaf8dd8db36251b82f070041a7226136ba1fa0d0021fa51e9b08023291424e6a430584148e7543ec0b03c43cefeec3997174727f04cee6d3e724058164a0702eb6ea5e178246420e6ca45a958580131756116ca630a585ab5c284a6f1170939c5))
(br 177
(k 5 7 0x10a189b4fd3cae724c916162c4c4761892e1ee4592858f8160ec7831013f752f)
(k 7 11 0x1faa978a6c5a84826098f7f9d20c399482dae1c102aa5f0e0cef9fec418cfd542a9c91ce99611851419853f1850b960de748545914945eaa0203ec0689e49067ecb18554041ce1ec454ec1c812e23fb9825611c5150b1e2788fe0fbc92fd13ac2aa0242974545d8940473047f5c2dda5c0464752f0bd5)))
(br 188
(br 167
(br 119
(k 6 10 0x1304f540e8b02ff0aaf674d44d05a656c942545a5d7a0702c6236b443ed6c7c274941fc11710a1d84098451fbd50fe17417b3529410a049a82317b5b0a4ff65b8775)
(k 7 11 0x68553d32468343e1acda210d4b01a9e365322c25590bb86cd0f886141301f6fe6b4117093910a0ba0848b2153507d0e0d97a058ba262afe2e8bbb2850fd2910b32ae0e32024a4ea1502541750a4099d157f21c47392b836ad4c84a12521fa21c9c09296961))
(br 157
(k 7 13 0x164ae2be8853351bc36532b87e1b2907191ec0d94c383215305ec07d50365207871707c99d1439094243988a18f70aa09bb0826059541e6518638f70982d540bbd2903f7ce058b8f7a23d9061d6cbd058265b9935250251710c7b9422ac22b5330e0a4f6e609cc9a85b4107752f)
(br 165
(k 7 11 0xd7b0bc4c9e0685db42f068068ea09b58436844265e17aa098dd020aa2c241f5314ce437409568f531dd2c7b0b84b08137f4198af63db38ce7b8706dc70f31b7543d87d9d4131f3a5e62024e4690fd87c2a54858992502c7c7c44114e883eda5eb606ec2308cb28290a58cb21f12f03b8b30948cbf813c9558aa5d1504c2e0c0a8993c1399571b)
(k 6 11 0x48f65eb7a201573658719507221cbf826b9825746304ac2122f876b13a0ba514ea8baa501965872ac72bae6360132e72304a4164d2f5b69))))
(br 196
(br 194
(br 92
(k 5 7 0x1cc6983e381b2e26ad86116d347c1a2e06307190b55)
(br 116
(k 6 9 0x9a1311a3adfeb803b3132fb0b64a55c304c1fe0988a03c38d7f00e3ae18720714afac68eb0334df84c6c0331)
(k 7 11 0x393081c155a60e562581cd32587bb0807c52fb10a56a17ad8182dc680f7e062fc749a130ff0265fab30e34db3a91344d252ae189a0f88df5c2f13176b0d69fa198b6071a3b40cffdfc29388c2130703f4eb2dafc265206691b0e4c20716c0c0f95984752fb13141)))
(br 201
(br 110
(k 6 7 0xc1b1d61344037f1fc3a2e9a1842b298c818611f013103fe620e8377e31750c5341ff134f)
(br 96
(k 6 10 0x2b0101806095a9541c6441838423e01ba9780498915d4721ff4f1023aa0544c4188380f0a33320061f5b2c41503752f106021b1620e66031941)
(br 82
(k 6 10 0x128ac22309d4243dc1f702dfd638a12afc750f98802039898d340ffba87c00a697c8ea0fd7ebe8093788f88721e20062562624bae094255f58d06efc9a4497c526623a820bcc1611f6d)
(br 89
(k 5 8 0xd999c6bf7326d00407b1311a40398d885e19335f50193371811ccc1c64c6c42f01db)
(k 7 10 0xb1310633218b797e8856d38d3f6b10ac5e66839638e64ff20187887262b67193c41090cc633234c3cc39332c4991373e4198503c7cb0c47d7f1323e362de2653d7a0f726adafa818a084803c727e83c664b1688629907881899b10ec39314c81e3e597e004cc078e381cc80662de03c4eda2015bdb)))))
(br 215
(k 7 11 0x1574ca50399988a503d883139032ecaa361c8ae0e66bea0eba66269818ea00b08da7267b60fe7235a6998c230c68c29a0606b69a61ce58d2de3aaa988b82a450bc72031d46d046f22cc8aa0081cbc3fe159c9889807193081f61330d8729e064319ca75840c39690ea0d3903c4637361013137)
(k 6 9 0xe63241a758404630c875c5610307c033900406c23590618404068e620f9123a2e9a820081a07034f))))
(br 176
(br 116
(k 6 10 0x7b0621fe1b370bc4c209fb842d7372ac4dbc7b034dca95589da86e1c8987f18d982b03548c545bc1741c0ed5bd40bd1462ba0ac8a722f3f90621bc75abde58753155)
(br 108
(k 6 9 0x37812aa98c38250c485bc1955d5126fe1b354cac114c646f1a9d4bcc4fdc309980c0be940d743aa0b7c660381c3821016080161428c8610fd3a97eaed81b108c835312f13)
(br 76
(br 212
(k 7 10 0x18404511063e24e060081f10703b50e69fe810c8bc3309c0c322f6f05e0d5153d575aa37b52fd05e1d42e623a0846ede667f271806322f5d2c439832e262330105e0e07ab9607c5e626155)
(k 7 12 0x5086e9e6c230da94a1c8788022949584752f8d1c43ec4ff0788353a97c683eed401878891354fd003aa5d0ff0645fb6de5fa5a806de1bb081d2b408c8f63a898ea425f960f825752f095855427f977ae0ad76074219867421fe2e2e9ed026a8ffc1fd0ea7fa06d4d52e8e65fa38b7ab783e8155310612fd00cc4742fa10752561d71bbf))
(k 7 11 0x1b94a9107892825752fa132c2e3a978981f1d0758403958bc4c3703c4941ec94d4be8407d9440fbcbbb06b120f127fda8c2aa3ea1b8de2e07dbd9404adf0e006c75584176a97d0a78d48b537e590202c5c647b2a8aa2ec2ca05c64352f138f184511c45dbc03a56322e17bde58331f17984610ff55c5))))
(br 192
(br 116
(k 7 12 0xbcc41ca0fd0a8192d48220c43736ac2404928130a0e868ea250950a1092c36b11a86d4e3851e3e5954556d75e480d19a064a7356f60a80314b5614e408a5e75a6a1882a45c9752f13)
(k 7 11 0x90fa87b825010183e3209404061909ab00f84a3d940249586ac741eef60243a048fad4a3c5c0123ddaae2352042b19390054a12aa51eb61d69433d50a9a97898c155214551f19178a30c8bcb52dc7cae80681e381b2e5b210151d08b0aabd861182c31e3e0d176d))
(br 184
(br 108
(k 7 10 0x7182555451123662718fe930da284eda128ba329d0d9888242b64640091ba6fe31510fe1b31cd5f53f70008c85ea92e873444197210bc87388caa9985eb7b60c6625e0370a663298cc4643305e6632f315113)
(br 92
(k 6 8 0x18a14088d8e656010b0652e1703dd0a1f556101ee165e034be2ba2d90896f65f88dc331174d)
(br 132
(br 165
(k 6 8 0xbd31840aab0b286144b29ee1c731c8e61d55425843f9ef14569284aea82356b4ea265f3a1b84c2f5b104260247c4644161551b)
(k 7 10 0x6cfa149ce741b4e8370e0e6772dbc0cae93a7287b513a5eb613ae6328db089d1f2f5516daa00971cb851911409d505c6f9603c43fe2af88dc955584130b63b3a5e020241c01390250e0dc072d8403ad98414ce8b7a687752f33))
(k 7 11 0x5cde127193a686f1b0245407178e4cc4c0d47d49fe0fa93ffb41fd0d45dda26362d8ab8c00b8c01855d801516fcb02554b6671a184ebae0486c54b1e3075866f4ba1ccb4b9095437a689a3a3f86f611bd71733bf))))
(br 88
(k 4 6 0x660958404438c8c202120489836097b)
(br 76
(k 7 11 0x3ea747d070646f6187033a63a8a50e148521fa0e5f62174ac6d29c18b643b0978e236d20323ff097b0aac2090c3aa4f52f9d0df5504b085b3ff2f8723fc851d4bc7b615513d56c6cd4091a93a352f1924a0b8dc096bcc5c9d376f56f05c6f96408dd55844e9b83e52d53901)
(k 7 11 0x13425d0245c50809b8b3170bd4403978e8981b1c4044c214044c074044f1f2c8136a7ce48c207298830730ac46a5e1385c58ea87f85239db0109c2e06c02ba1a86b3ab1d50ff0de162b626525e3284f6203b69e243809adc3d88268303ab65e3783f46e37898db493a531bc7fe4ff1b352449e14888322f13011f501fe0f10137101cbbb0740129005c47b3555c9a9)))))))))
(br 103
(br 113
(br 84
(br 188
(k 5 7 0x5d3d10a362cad8b6bf6d22046f0e470c8180b0733)
(br 177
(k 5 6 0x2388e5223878459d25bd87e7611cfc39c5b9)
(k 7 14 0xc8190f1c99b8c173b05d26ce2e8674a728093d72b58d34a8a1c9340399c28c872190cd644407983d4cc190e4cc0c17b9985da95581ea3f93f033b0dd9f1c07998e5290303c39033b06443818fbb3b7e5926170e408999e9fc9ec110c849c096432562cae8e55d7fa9032727eab3b30c2e2c804cd0b818fb86f260380c459c11cec2e06bbb9a7)))
(k 7 11 0x2c761761c8e0f9980e321d81f0fb3d811303e120d0585da703a0d039b0c60f7175b1302a76bb18a073602cbc72b6de37206c35c69e0bd42d81804ed72120b6068b5e8e8687a9116c1ee1a064fc19b7a9c3355bf070c6b77216047b38b6ca04b30f7024de327e17a074e5bb913b7))
(br 119
(br 145
(k 6 9 0x1283b4f72060f0b6339f4027a3fae600c26e5a29e81f031a47f56e1c19c3c1b697301f033d00d6e1d8c2d969343d1377)
(br 125
(br 93
(k 5 7 0x870bdd321e34c54ec4e8a80f5b94c85ea82e011b0821216dc97272778573b4a0703)
(br 129
(k 5 9 0x18a0969986a97b818b44d818b8692d45091a5cc6900217aa4d816d20f503b9)
(k 7 11 0xccfc40243d4cc0b97f97b94829330d83d74c62b789b2f7290abce17b95817e72ff0da0e3a161581ef4e1dcb841819b2d02c14998be674c505cfc4290f5d30da9a01938da17412f72561062630597f8316f25018d3e582cbfc6f538312ff69e59285a16988139f968a8e6990b3f12f701c34cc4664a122e0742c3e854b4b90b2ff690f)))
(br 129
(k 7 10 0x621330cb24d2d017414d2f42c2c87896d685e9f8983b0325090b696012f5a40134aff85bd30099b9817413681592ded73626234a2bb9ce22c08822d80cc431208b929265b8596e30d5a1e60f54117bd75)
(k 7 13 0x39a1cc4b603f9d258ac2e621e7e22d8ec3d41326b482e274c50e1ea4083dc16c21053439cd8070f526ad9682e26ee16f7a5e8785aa822a087b9344503d604030f7970ad410f70b3632887c84c2e9b3a69841972f725003b700cc4fc49d18a6c061e60380c3d6f5d4cc7705cb71385817bb2d81ba86d9d4b8752f71d716041f0687b81704ba82f7750dbd4501))))
(br 120
(br 129
(br 188
(k 4 6 0x121e1b5dda49114c5a3e0d03ada170903)
(br 84
(k 6 11 0x62a28b22e3488e7a330762e0605c173b03c70665fe34c7cb0c731d165168a00d645dbf2c0973a2c0959a70069d3f5b)
(k 7 11 0x45e99a417338b24b299f8186abd8e9a203170063a17c7344068f07e3af635cfc5e9c00decfd6db445915fc2e2c988457f164c444be8bb78de215af88595f1c3206cc40d9917868a027641a00dec75b4030fdf45f2c23964962b019332b7f67004ba698f00c331ec0eccb27f4e0b33a033f5b41)))
(k 7 11 0x6617b9497419d2e7e0f533d30fccb0bd5ae26d9731aac616418fd3218c7c424cc3c2b0ba0eb13107d2f70733174fa070a03cc42d4c8ef7d0703750ac698bddcc3f073105ee419934c1cccd969818c618b86ca0058d668e174118c7d140705b2e6601750470fd31e8de3ad391ea759b337761))
(br 110
(k 7 10 0x11f8c3fe01f2c6983928e6b9390b482039980c730a5b8c6624fe96ba841630ce9b412d991905a16b485a2a05773a606320a972013d77274d2009e8239885f9c0ce49905bce720c54e9b1f770c6622d753361)
(br 116
(k 5 9 0x9762896028a77016023a9987b895840f56283b032f7e3)
(br 108
(br 123
(k 6 8 0x198830217f8b4209687a8d5270aa6216f6a0b481251c28d30323f549c6316a097b85c92848c67fa851a6063141c519)
(k 7 11 0xa31744a2e8943c51c98ba4aeac60ab0cb9b32d0022ffa04121fb8a7fa1758c2d250c42e8a928785bca01c0dc66283d48e363198baa09c63a81834c5f366ea5ee019cd758c021d45d07032d2701b0f3f03d04016bfa1e7e026cc09cd8f3f101b8714a087a806ba2a8250f32e43d57fcb741c585))
(k 5 8 0x25d40ec825a1366cb34cd2698b841d32f705a5ee66cb2504b42b68e7972d2f781)))))))
(br 113
(br 180
(k 6 12 0x4eb5a95140087e83c6405e5aa409c534f2596ec478983a16a910a3332aa69b7d3ab1b501ad60f9b3d17fbe06c8a0c3ba50387a0f103d4f1a90db50eac61de485a590d9b03)
(br 188
(k 7 12 0x6a6892c5590e296ff2fd8981a0247413d15fb2d21d267f996900e0e8dc344c06c58590906a296a64d4f40704e643d2c868a85ead22d0a0e039680e4f4d0ecb3346142e26429565a750f4d514242141dfc1b83b5cc83b4c83b1b8986e8b2d1d37f44f4076b0d03)
(br 184
(k 4 7 0x35a94f4321628dac42a05ae4c16e399)
(br 192
(k 7 15 0x34aa068272409ab0343a8b0fe84505d9d68129f2ab01ab1114d6f409c1bb1ad56de4883c4120c8e89b86068886b0f8a284433764981e2c36b6fcb0263a06e1802350221b3e79b4e08a44110d048223dd38129f392abbf04411a7044de2c4de061908d3e4bf9680bad048262c8069f39200daea4b1ab0d4f)
(k 6 10 0x5587a3a1a0b0060e1146f26110d06d577e01b26061118a1f70364c0c234efe5a02c0c0d1b4f064cae30defe1fdbf245abfe28fa93c70399)))))
(br 119
(br 107
(k 6 9 0x688c863198f7413d16cd135136b61e4b3200ee5dc8c9e843b18184407dcc59285839b197b8b15cb1c58c64a0443b3f53b9682d111dc10d)
(br 102
(k 7 11 0x36833524581a8a03516a41bbfc70d48b12c3c6c1a8681e484501a7861c5b34ff52c52d152c5b799671623d0d0d4363d7304e1d8b6d4cc7826772c9be278b09d1468964e4870d0309dbd6908a027a3ba2c27190f1dc3754117151ec6775bb9)
(k 6 10 0x1db44d15b069352f31b022ea5eced7206268ed72b6da1a012419bc719cb90320cc1339a9a46f30f9b7f37c0d3483e6c3ea0c7b59468b2d9b6b9036d99)))
(br 107
(k 6 10 0x730f50a750ce7a260e17217b94c29cc4c078c54c8f4db987d0f15883c3eb5cda3cf50664e34f)
(br 125
(br 110
(k 6 9 0x22a08fa64314ccd83398c05d4993b8ee029b3d0c63e3a87c05162c22dc4677301004994d81bac2842e587cc41f6907d079b032b)
(k 7 12 0x691f3b882018bddb4018e6023e07312b0040729818068a758514cd14d9a2ce820d2827b1622da21c75594042f743b940e1447a6d04589ad2682e30582719d0404c62c344f43c5ca3cf40fc898c6826202358c4016728d8b72070aea19cc45f83c59cf43db100e713113b367ad20947e4fae52e42ff9b07035999))
(k 6 10 0x3e0716770e6670578b72b2158b69602c3fc96df1b7709b730db48d4b9105b4634b0d8186a7916018687aee068ea0d454f3739))))))))
(br 145
(br 188
(br 165
(br 119
(br 186
(k 6 11 0x3bd68ee3fa8f1411dcb45b0a40e4c292edf4eedb8e1f4f4b627d3c2606fe0983e41689e48034f9f3b)
(br 176
(k 6 9 0x41bfbad41e67adf1043ddf1f47d133b9984a3e89818821eef88d130317c70bf7d0fd9983f637948263e06099ebf8266480dc707ef243ecb40ac580da9454f3b)
(k 7 11 0x27c6c83934f10c0fd83f6ff32664c90c14eb5e902c606da4bcc5457218c62f3158f718c452d0d26f3054177077693e828fdd8823ea4c1f0fdbfcc8fa8663806fe208ae8a36b7fa7882f1030f4dafe4f88a5e237da36c48488a22848fe6d9906c7620f54fade6344fdc697b6d054f29)))
(br 115
(br 101
(k 6 11 0xe46870c42a691f108e656d7d04ded01504317680a829f614df53c41c154702a691f10c4836d7d291f90c4313f70629e1e60681adfa039f43cd1f22b23e8fa7ee4a836fb4a150f)
(k 7 12 0x51a17f0b82eda0383d0200382a0a6455fd4c0abe83d0c6d50906632c988d8881e639053ce104f6fab322208fa623db50534a1e20862ffa238a5ec6d208b818486203a6454310901e665a9641e62e6134a44d47012464d071b4f))
(br 113
(k 6 9 0x430713c43134708e8a3f6061986c1e27b040d642d7387f994f06c1b2f301c3f625979a189e2d4cc0898a8a97f39cb529215b2651362c1c4cd101c34c147ac848458b773d)
(br 117
(k 7 10 0xbb024da5205e541c5b6f9389e27288e45d91df7043c031dc41548eede61e1fd8197984e13c0d1c0eda1a01a8b2f513034092644e2df409591146719eac09be93a0bb9e96a4c906da1e165b474730da088e4b11c473fb179b18d1250833e07b992c76053c2f35686e7a41aac2f71f943214ce019490675071325ee754781130830791067815fd1b4343c274b7715)
(k 4 6 0x689b53c0cb21ccb46d0d15)))))
(br 159
(br 116
(br 92
(k 5 8 0x3ade6b9d80317f908a21a9a0a9c8de0ab986d2426a088252272f)
(br 107
(k 7 10 0x66730e52c17dc19cc9662148523a958279f2d8305a560340cbdbc2d149bdcc01c143f4de394b7f20c60829161a5e05f767d674fb98736713a59d810b19641306abde86ebf6b8b504074b1b)
(k 7 13 0xbd3472039dc722942431a8a95cc9f1b493112cea3909ae6092598826056420d5112cc534ea0dd45820273387cc9e48dd1da9136f17f46e72fe379cc274b034bcec3a83a260e026af3e41dd09ea9103471b05)))
(br 95
(k 7 10 0x19b7e8ae051443b31492621f60280c764ece56054b4e61c8ec141c8da49322d5710c39052f1115c3d1795ea41e8be64af822ac5fe23b28280a1736806a69272120c41a922f2b83d273f7096bfa2f17f4dce457c177)
(br 88
(k 6 10 0x245a248ee051d01a920682a9a08262d9300a08ab898ee112d3b2cc570908809490241504088255ea46c0904406bb8e81d5309490f6ee9ada098120a003eda5094931)
(br 81
(k 6 11 0x10a530910a13a2070bca901c37bf9b3e287f8da1985e7bda0ac147aa28200c2417d49059c0f0a08414672f537d34402b783c48431b924f45fd0dcbfc99c10527)
(k 7 10 0x891c830f6957e02834ed9c0a8c81ba50aa48152ff1d434141c030eeb6069d8a84b7f07296d63b0500a2611c84246d0141a82ee7a4e14352410e60a0e5601455320140efe82260ed2401d4e0c141db39788864d184c1c290392c47bc0bc0ab6220ec1483031e958feb9132751)))))
(br 167
(br 116
(br 182
(k 5 8 0x9a0e4f9480e910233927c14a4689183dddf847070429a23297d)
(br 119
(k 6 12 0x1024ff151f72491297bd8c4ff07ebbcfbaa64b577407e948761d87e9f7249c099db3828051531ad81d05792416d270d)
(k 7 12 0x1c86318e952472626d03ff3ec30e806a7ad5938c67541150da31072b87fc0a6b457a509908261a1d9d4541403a487fca9137246209b385fe75152a4821a0ade562b9242103a761a0a139021d23310e43ada1204c560a2ec36940a83a1a0aaffdd84d128287fcac9c0ac840fd1505dd4b)))
(br 126
(br 88
(k 5 7 0x1f78e1887c8577d0c48f6c740bc6a463b79a0389c00e1fe3ada317b53)
(k 7 11 0x238134f1070aea9c70da9209a7c83d57a9c9209381f62987c8432f02d481a4c82e93da821d8a92097d883da52fa3352a0a76df7245341271f0f4b60c98c42432f3242741490a127c957104420c90cbc1489d0524e5641fae494a0701c84d3c484beca1ed2913d483a22f68134f176838d613274123))
(br 96
(k 7 12 0x11a034efbc1ede93406c1fa0a824d297d00a15cfa1a15436f0643fb053d07ca235cf85a823cd5c19380a575a80d05489191bde0573fb8fe4bfb8f061fa10d5ed49c218f4360a0546c29779e8c86f1d1e87b325596abbe8388db507d82b0d108bdde0fb231bc41c69be9483378387f28d649929f66f297d056322adbc1425518bc7431512767)
(k 7 14 0x7bde21be948118f5d41afa02bbc317d51a51bc1a291e8151fb4582ab2528f8a91d219182938466709afa00fdc92971634ce26a0c184d411b23ed1f411a6a08bf3782b3a884f58320c3f4477d06d830bc5bd06fc9c7d2c88c2bbe80ec191958492343510a7424dab2d41e610dadbc2ad5cda1e6a5830142d573d27a307))))
(br 163
(br 186
(k 7 13 0x16c7a0f9bccda01226829ea24827244b27aad8f5fc130eec696098965f201fa823f306045b524ac1497c81fb065e5080697ece70d042404b7987f404b7987f5142a6d5b28cae9d3d6b083052487e8a413070e4521c958925a148ac5b0635afcdd0b4ae7d2d3c3d08e845a126220c0d2b0fd014a44187e8d683730714c6b07e9e94ae74b7779)
(br 171
(k 7 10 0x2d96a4a288131bab6f0127f2b52920c57558d8b5e72bc3a682a06e34c4ae1482849311ba120ade69e208ee9219ab88f4f10454414772b9a20a9e18e1c0d770c46e4d191e55c0f537f97ec16ac3121c941b43a68878f0f8b7879832923910f2824d02379290cc336b6f2b1e54c8d0144c574d1b89)
(k 7 11 0x16cd63148805317d0da1541228820f3048631b82b9b583fe168ae0c029088c24c53c492b9640514be94a06302e62f0c424a415394fdd10aae3b8570d18814df6ad280a0e97addd87e8bb6b3f8b6ed2784f052defb8480a3799ad127d2f1120aa61e6488c6f2310ff8feb7061887fc3ea88099f4f05732911)))
(br 171
(k 7 11 0x990b2fa0a0570afaae299347a298de7d592ff00b062ac146c643d2689a5aae4208c998f0f8c484c89ab95ea57057d150292c93eec079949bc872ba6c4835a7dba932de2ba6be9fc8751f47c84b212b12522207c7bcab7d10e268c314f7f709f71e3787c7bc39a68995326b7be93f74269bcac51cc8220aa60fc954f411439149)
(k 5 8 0x2f390321391339e96d4a04f051f1291e9ba674bd1))))))
(br 180
(br 184
(k 7 12 0x3890621c4838326d374312313849a28714805130b02fbc6b2e8a1e4451a9c48493107ada324e0ed2b10f423139880f69d14bc1e9de1e9398d3a4af980e0760fd045fe41754bc2101f145052f4bbb0791102d14bc1be3fde2303fe63c3049398a486b3d575501)
(br 208
(br 161
(br 89
(k 4 5 0x450a28749310caae493d)
(br 221
(k 7 13 0x860fd1d9784905878180f4931021037528457623480fb5f9483f40c3b4b230a4ea179da784f0d01ec68b2b095162b2f0b0ec02f0426060f0d2481fa25b54ecbf2c4191c759d0f0ed2e9c142b89842ab93a5e26164580c42019acbc19570d65a3149273d)
(k 6 10 0xf4019e87b5fefe1193cec1e9383fe494f3107610cbc930a064bc2c0c191c524c40c97818bf93a49e803cc0c9d243d3b023032f0beb5f3)))
(br 158
(k 5 11 0x16c2b89a3820e4c9c520620c0cec030bd140152c5e2fd46819388a05456960652470b4f)
(br 163
(k 6 9 0x1acb49d106fe06015fc4b68c593a8a4e989482585818564b31dd4f3744e94b590edd3109)
(k 7 11 0x4f5831fd939065f30feed424af9ad6441582b3153831aa160a472170611839eb0b3b2f01431230a49d26ec4408c16ec2709c54b4bb0e40a521c81774292302c028e6ecb6fe4e5e00b05bb159388307e8ec1473ba5d976bfe2b294b4f2743b4f00722897f91aba24181dd8d527859224f03dd00d1c20c447f4f03270f))))
(br 220
(br 89
(k 7 11 0x310027b32271f15c2c27b100472248bf553c4f3c809024bdb42b04cc9e8924f27f84e1c4053f0c11808498e289e0982c1199045b5e46515024ca058c8ae098ccc832da7a0e84e62a7e18230109314f90f44602c44bc3d57a9)
(br 221
(br 56
(k 6 9 0x2f0ec54138f82c57179dec4f43188c4fc101622865e01c8c641701e652d6279da48180d192386b1907026460b1179)
(br 34
(k 7 11 0x2344ede231a1162592b84f3314f0d00e111d04a1db8ae00ce4347a0f4067929058f20b2b2f1303aca3c8c4cf1d062b24f09b70ac390d09e225e0581a4632084140b5701a225e86269f20c49c27b104c62990b2787c83d0580703231928c0b1303c4432ac84828093d570769f601848b20b112fa9)
(br 67
(br 52
(k 5 6 0x1e80e46320442c013d051a4d33d570093b01006760b112f)
(br 16
(k 6 10 0x5a5e1e22310e59401979061e1eee8c8d1051787a1e828225e863443c06b201c030adf0049c66bcc1eab8225e1c8ce98621d07206122d49)
(k 7 10 0x459e85fe0d0f052b87a0781e76392b2f072d21d8e4bc13049ea28723d03c0e770c53c1d4c88c7d89e1ebf83d46d5b88f681881878b743b112ba3a480a049e8723d2f006421c978127a8a00c5b3ea0240ce40910f7a59273d49c5)))
(k 7 12 0x1a7d8a472ef03d072da2d03490027a5e4e3e02606690501cd2ae1063b03112f0b0064e248bc7c178f88761f4613bbd882b14d245e060e4130bf14a40c2424839c50903270348297948093ea084bf490329072301e39311a41e0a117044b1c81e5ff2f05ebfe45c137d247dc23d1034f))))
(br 243
(k 7 12 0x38183da30ea063d0999190060202cf49c00e0e3402dd13bbc44bc27039322210db5dcb70928c220910e7a4f8a2388c31ef5887a0f40e149d3e5242c42f541fd069202620bc9c03809187296069e0161a150062a46320460602091e406225e2c44e0613ac4f4b704665e52415163aa030b4feb)
(k 6 8 0xef1c471910f29f7de51d886d030ecc53c0401ac81e2914f10ef3de0e0ec44120fb0760bdeb12f46ddf4f47))))
(br 64
(br 244
(k 6 9 0x49a72a8082f08c154e55012246d8d07a31220601c2dec00cbc2c0587f781597818aa0322d6354040700bcc4888348998d07d81b580349312309)
(br 268
(br 186
(k 7 9 0xf2d60081e1679110167704b483185fab76d602b1451ac41b79812874e27ad8df41bf8278fb87e9fdae3f410f0c2cd71a061fd241ca4825e9bf8494f52f18fd9ff1d401ba828e6921d414931b8647e806ea3d0931)
(k 7 13 0x4b4f11a49cf096161e1aad61fe5aad71a16a1fa5e497fbb0311007e9793cef497f448314f0fb0df6fd13ebfdfd133e74e062030f4901e1fa5e049e84b052744182f7878127b4e07d81605c6b5f5dd8f23d0714f493155010ae27d68920927879bf823ed15c2c9f1a03f4caa50500a4249798907))
(br 108
(k 6 8 0x349270aa0c4041c9cac2f0bc0c49125cc0b2f0f1107f314903dcc032f4f0ad037f0f5ac7f3109)
(br 252
(k 6 11 0xfb0bb2aa78081c01602aa5b910d69f51ca7f8d50137c0d7deec441c8f5543d5b277f07adfa139c847279300e4e4f1f71fccf6227f613c2c0fdc11e5bf4693989)
(k 7 13 0xa3d006fe7908cc5244f04914321c889781e1ad5cf41e80872225e00dfcf20098a48088590cbc9e3f9e400bf98a4af98225f709e27038180622fe0243c4c67ce9c044bc4f5f30beb01622058bd3c4f1184da89e431a40e46278c5dd6c01c648c018e4843d65da801e990ad8287a09218c40098b7e85b0521a880fb3d8703e12729209d46020282d3c27092f6d)))))
(br 244
(br 52
(k 7 12 0x2d889ea46539547c04890231f76b03c4d74e554f100b12db07a30461a1182c3a5e13a9f6165fa01814ae178847b63b4e552248935a78838008295ef51c4c488183d4f607a97884625a443fc0b2d6b02a0e217443c07dd954062444530fedde0187dac85e20fb3483ba7012309)
(k 6 8 0x15d540449178141300a9223de02a98f96e179dd2c2f0fed9f7a1dd5d2c4408b7889859465504901bd47b1))
(k 7 12 0x5cfed9e0a57014552b0ae1e0797bac0d03e640b4e55a303c6beb04606052bd3823eb17130107f2f99549cac2db4c1ea0a05ab898397602d822a8980c481ea3cbd9fd8060f0050f73d395405fc44391380113ed87d82f6d3fb1a405c4c8c4e060f69c04018467cc035b7fd7f09))))))
(br 132
(br 184
(br 165
(k 5 9 0x1dc541445bf8f4fa3f8f4fa823eb887db51f5c4b21221c1cb2717749)
(br 163
(k 7 12 0x1a158b283399482871730da481fd12b5710d1900d0353e60c9c1438be8e246119576e2aaac3e238301a822b5596a46378fb193a48090e4387e9065215858098c8d80d8caaeea1e448712774bf3680a3f3064e01414dd95c1829050e2c66549010dc48384649164650516524711bc1407d98c04fa9246fe1b09)
(k 7 16 0xe2920281b1ea0a4838921294c3891848592ff051e8bb37554ac3891aac25241ccc3899ddf3229c147fc711c431e2cfadcbd50a1ddc5f41119df41e475450d1c665043c8690cac9d44071ba7a20f0c1c9c2081f67f0df34df8bc50fea7a9e533de214a5f47c630360ccb560a4297db5034412141afec63ca660cca428828a996771234901)))
(br 192
(br 115
(br 88
(k 6 12 0x3d8d90fe683e3a3fa00475e401a782402113f1044048193944dd004f491004124a7903078bf6ec110b4a29e00f3426d4095bed10f760481877752199a1d1f1fd00514017947)
(k 7 14 0x3f49a022da2d1713c2e045b4092d1d7b1be4d1f145b43e71c0e826dc66a7821cd1f0269cb41756a2c17cd28b1cde3b834134e13c5fa6f13e9d3cedc5ba7a9cb4fd41f499441d655b87ce48221a8493c0108b28120043c069e1a8040d03272d9f))
(k 7 12 0x67091ad03e4a1a0607d640f1150f4f065a9c7cdc0413008240c005f4dc3c6417a2f345be8de56260d824bb3795d2809008a2564a1a0dd2f9250da7896258d89836c737958a8183e0067d3c19c842a1f4842a565fe00e98fe84f8da38440d01910f05))
(br 176
(br 115
(br 64
(br 89
(k 5 6 0x38838e26a1440f10785214fea15a8b8808b2350f)
(br 67
(k 6 9 0x1f17f0788389e08e94240c45849dcd43ea64ee121e09c8d07de69f408d3d5c5fed43d3887890a71ef01)
(k 7 13 0x123d07141232787a3e0218d3c3c145c4040dc7c9c394f1c48c0c4f3e87b781083dfd54a41a89484e7a079c9323b879a8752308d3d43724c4ac651990a2070a13c0c847d0fc7039634f0ea8763350643c35668a4fa1c5fd55a517f01b5028be95871634f0300c41a8b88083c1fd8dce0277356fcb)))
(br 76
(k 7 14 0x7d0f1a83e511c48cee021e804158286a01ad0046e56bb82b0515afd0ee3f0e3a0adb20a15c28ee3e5ea1dc742f42004344399805df0d3d4770d46c7a2a958ee021589e420d0ad7b8fa231dcd53f4940f07e047a17c70cacad4390f66214ccfa875101990e26a139f451710145)
(k 7 11 0x2a81f55bd1ec5fab500e6aaa9a1de84508b6f44f862785a0f5173d81a65af72535c122b99002fa8a1387c4a5e96a0327a11be3eca1f38e0781f1ea331ba03024d42713dc4063d4710ac9e9e600d689ea28733990d4009ab8a28b5271a89e5113c3cc6ae2035329e3795819ba6e83ed64b7034423b92a9cb53c15350f4f59f)))
(br 117
(br 159
(k 7 10 0x6a79647f1983ec06cec48421506beb7932318ac1f69e03c71c3fa893d044f2971dbdf43e8a9a97e81a2b07da56ea7aa643a868ae753c6b960ac374a26ee9ba3e8fe83fb52c54fd0046b321582b512c87d8561f2cc48420d7d9da7)
(k 6 11 0x4a0987d1381c4c2327d28a52f3294ac4fc332f1427d292d7b8973206420adbc3a95e181b4f2510c254b13dbe642784e044bd33515))
(k 6 7 0x4590834ee2b01a060f87a784c9e8386e04df664043702c04d3becc8780d236280d234f518a1213990319)))
(br 200
(br 161
(k 7 10 0x288751fd0ed38719906d9d4d3a8280ad21a29c147fc4f035c41e1c47dc20af456e2fec608d3c0d59c191e67fb077259447993bbd8c1aa78ee2f38320c36c75a0681ab3831a40eef63510f301c3ee318d60c1d658749)
(k 7 12 0x6c0a1504415c183a48439288723091345fe0a0498e26d59322a95877872d418349073301307987e8925212294660c065249426854263322360153b0601674247700a822a9d2747c160a926ac6f4c3c0a41493061b0522d12b7626aa95c189a711b072ecaa034e4b438838da7b4801c6c145438c1b7c4329425f40483c38125d954447d472ec8755071b4935))
(br 208
(k 5 8 0x5216aa64e060a10d03061b490061a050e25ae183e5a4e920269863490177)
(br 212
(k 6 8 0xb614b48282b8349111df060269a29830500c773d41a4838270d11814712a8e7234f314e4f5a2084441132c5c73f527514901)
(k 7 12 0xc1c0200c441274c3c4f60e1e81492020a282770983892020a53f41fe225fb760291c09878809b611099ec3eed84c3c41e9c3880822d2aa24c248389c75b481130a12304cbf6ec0f11241e9c53a4c1b1d6d016dd3e724118dc6403908281180e1874118d888020087f82301c32749c50638937657da3b97d838491f05292460220eec2669003c3490127418d)))))))
(br 204
(br 184
(br 108
(k 6 11 0x19409105947c438c7a02823202432bfd81a425889d8c0505ac2f0aa7d6b3d0c78609dad4414191248d3e9e8dea7056b1f2943d328fa0ed656e593065ca2b0b0564e096d)
(br 92
(k 7 11 0x28bc051d024ebe5828178d4d4101005651d14a20f2f5c14328ba6a08387700a287ab7005a4649c248385e228bcd24045a828b292d21224405dab482803c89996a0d691642405d74911)
(k 7 11 0x650b20a220b21d0511d700d01348acbc2d5a4bc3ae529cac142c214421f1010500a0ee5a502f0105c52d20a2227f8667ee0fdc27db36dff0dac029243e4699f1b0d6feed448112fb1d17091d40bc6404348c8d2221bc670dfc1b8c84411ed0449f7123638c040161a8b582eb87ee654687ee326b074bea2299513863617e8cad74528869051ae32a53389174d41)))
(br 192
(br 116
(k 6 11 0x2c85db9ec0225e15eb0b29c29cb1eb0dcd61c984b33008470d036b2d03c0b017220539437640c229f33e1ca063a0041e8e688139a14515bdcda063ea03734051d93ab)
(br 92
(k 6 10 0x7e888222d11c22091f501d0511048b812117b09c0f09d24443e71c494993e403091ac9c0741492a7030788e48093da4c09651dab)
(k 7 12 0x160900fd0b1104de9ca094b09ccee5014030280b94223a728032f110b0e3a50309c909c16e509cb2028e801019785888e301099f0493307e2050fae68184d580bcb044134e049ac227281a2209a7064d63bc9806059788a7ce48010e9f8835870181e68701270fa8013f90047c412d73e6694e3a0ee939a1d93ab2d)))
(br 176
(br 182
(k 7 12 0x2b124552f35718353f9d38229f20d64e7ccd3364eacb44b02aa5050681822dd868bc4fb2fb9060f352e59074e6f05357185e01495ca0e0554a0a1f12820141e82095cb560682a0a820609ff3a1e8e1273e5a268a5210745414719087c35070c4b64a7c93abcd4f)
(br 212
(k 7 13 0x577a4b0efb5034f04e0ce799414214d0548a9e2fb9bc019c8075a02834573dc3e4018ac720186a49325e38f54032705db002a60abb59417879b9456061783e0a234207c422b7331e82a510305464030ac2a321a279c80673778df63327e8fea7400f0d7dc036f2f503d5a1504546641fa105930031fd6ba68420a3b40eb408eba88110ea8414190d151741)
(br 102
(k 5 9 0x598c8b40780c64df7eb6e0882bcf1f533526d74f0f91bdd60c9bca29fb99278b67c2dab)
(k 7 13 0x178e824a10487c811a72d07a1a0503ded37dab120b4212434b407c4048f5aa54494535040480656048467ec4fde1845be67c090562f3498199474a211b718726112d02fbb3d718042fb108a1a29cc934d107cb2c01b505056a65e06822841392758234e5a618236a2d46a0105a10bcb4146ec0dca288cb1a19014d41175f7))))
(br 76
(br 182
(k 7 11 0xe90adc24051100145494f312423030882309042128e0a41444fdc04a280a221e75a0448e97b427f9ca5f14fb0f30d48a33a5394222b12169ae5fa2751c06a68194a035f114ac6030f90a5ef0c04835b5c6151d4f)
(br 212
(k 7 10 0x9906b860a065d8076a12e502356f6944e30285405930541adb3db6a781838321184923ed08d3c0c2111914329e60bf48c9e3685c034f05c9ea1e68b5a124340a1c632c60349cc845034152606b681a7a8808350d77c14ef0d5df4ebb0d53aefb50311)
(k 7 11 0x14462aa487b0076a129084e187b4d38c34753d6e5a9ec01cffcce24edb71700a23ef0b452bba51b47ffaa6f867060140db407a9321cb6a781ddb8c0fa85bda7188a5a990143ada9e06fbb63a808acf6d0824511f53b4b4054175c3a9fa2088e45a728445bda01f0c031d4f7bc7)))
(br 220
(k 5 10 0x4dd822176e53b683e41d0483e40905d7fa15be5395cb41107cb68d8116d0065e572dc7)
(k 7 11 0x960601c985e16318d82117858210b4b0f702c110442c7f0442ebfc090ffbd0252edc0308926110b990440a8bc3e3b260bc2c3dc030746c08978582505a5c9eb80188d080aa070d3cdf11939900645510be3aec3930920fd298188b68112b0481201888038c8e824230388bfb680fd0065e57df112d3f5c7))))))
(br 116
(br 176
(br 181
(k 6 7 0x3883b051348434411501a0622854ec0d1b490563b2746c1473104419d1b15072050ff0b0f)
(br 97
(br 167
(br 67
(k 6 9 0x3e1538c85d41b4a048347d02f1fbb5bb5ff7381a3e7204a643e24908631f2f084411f0d71)
(k 7 11 0x126056a556760b03421a90bc2c3b05dae6812d280afa424ca485a410d0ae183f61f248540b2f510543b51618a5210a924d10dbb156760b0137f9305a887624ca87f0f97dc36f01ab7099d82c130d952ab3b0342c3fc0fd02a3f252ff6adea0982c750902e645290828bb0245ebe2689c4bcc7ec4d210d2fd))
(k 5 8 0x1c8e29204c16726a82c14b10d016fb1a01b5276b1a52f))
(br 195
(k 7 12 0x28d4979d86c03a5e0a0d3b12c4b351b157182fb102fa91b6a87858050a80a1e36820cf2521068299e16a7a85637e4cc8a81a5dad414ab8d2ec37d4e38de72abd587f804dd8562fb46a4dbc140e828345724ec61828148e9181a962a361793ea2178c94fb7ad4149415c10b03)
(br 67
(k 4 7 0x3ee20f1cb8c069c8a81f390b)
(br 34
(k 6 12 0x99264cf375bc999304f3f86fe01d1fb0d10d18132106979d85e360ae30360ac30778213069783ac9bfcc8a860dad4b248b2884c51999f0b)
(br 23
(k 7 11 0xe42f0688415c60bc4dae99150e40d1082b8c1282835322a17fc1e6a9256085dd8365b89f34f5933b18e0e946acec36374842c3fc24a7a9be0ab79885f426a089c3cdf0fd7f6f33c36098275612c54fd4ec4d0b03ee07ecdf538e2bd59d8823662a7c2c3fc09908421ae30bc2c07dd9325207157fb5)
(k 6 10 0x491785e57217193222c8cbc250e84c84098fd8843414153ae0a1ae0a961b4f5250333e8e82834bd322a288279f2ff83cd524ac127cfec96f134268fad4b14279fb50b)))))))
(br 192
(br 88
(k 6 11 0x3506cda330123d8da2855f52425718e209e8a28f6da02514da921340d2d09c27b73d84d29ca7186c384c841b0684a258d8981a5a2a063681a2a0040ca347050f)
(br 208
(br 159
(k 6 8 0x6ab8731101978583985d68ae1a2a0429a26808b50b3793818511315c421d810d888026e86e4401a34705)
(k 7 11 0xcc0080b7b35110cd0e06808f66a8a19b89780152a281a22026226a2a9626873220a82b5a1e206fa50b2f248f826a500200928e84c2fe87e9083613b7859784087e8525f520b03f302262a0a1141f25978891c35134462fc10d16f0d82898081feb120c5d9087ead472808ff2012f1f1db097765b7f270d03))
(br 220
(br 16
(k 5 7 0x3c0524c98be628e3842496f02c0d491bc9818da2df042a262d0da6a030b11)
(k 7 13 0x92005ac0116f96eb35453ac02225e24813051514e3369db5d7b61b475d6f6016de4e4bb70d65f6261a060342c0d15054166d0bd6e5113050f013050ad6f052b9380a8ee53945284dbc1484052448e1a2a061a9ac014501f0b35110141a05ef81d0982c141a960484c8c9a065e0bc2c13068a826018012f1476f050fa9))
(br 232
(br 52
(k 7 13 0x541eea302b02220a8347425034be23ade2260141a14919340c0b0fa6a03292f2443dec010d9b809874147204c14731609ab827a503a0a264209c4c540c0e82dec83043065b031300e828189809784708898787f80a49627a5050a812dbc749c340c0f8181fa73010034bcb5a96c72525e2384496270fdb)
(k 7 10 0x11c3f28a0687896471500c450ccd6235a02c762cbc4c07a38161d0e45e5a22f603c81058a88a0194806225e260888eb617b5c3dc0504c081557981a92da3e80c8fae3af63ea0054a0283514225e0fa0a2a0d0261505049ca1a4608adeec3075b4349c0c052582f05270fdb))
(k 7 12 0x7284d27d83d44c6794b76941426b04260226a386804a060a5202eea58a84d0f88d82130307c1a8a021054b07c169a060fa2ee8351c85621cb0e6d4b6060fa294846108484615130142c44bc27dde92c0d4d0f)))))
(br 76
(k 7 13 0xde2f102561b781ed80f1db2d05e201edb78e8f66f11b86468e9861d890ff6d0bc41f10f1035bc3ff37c480494e1876340747c43c5120ec687f8d815289481e6021a70e347188a9537e8423b5a1c48c3cc71908bc92a20238c8c2a0ac080a2db89082ad90f9443ada527181d0d6d029222a0e06095de210deb8eb324c8b5141b150a3ae1d6d117f)
(br 232
(br 52
(k 6 9 0x228d57f054d4441ff470a21d0f10263ee11edb784c948297b075bc8f6db40d0983fc9a363d9be7b3301fbcb31b474bec397280521294b05105214d7f03)
(br 40
(k 7 13 0x420a5206bd00c1e200b7ef85e16145bdb4634c84c87dc0ca40e114b1f6f407044bc2c363ea001514cb0c151d930f10ff12c6d6f86d01484a52c1d4d0309617cef89a65ae8135c16a21d117f)
(k 7 10 0x2903c48c0c230135c0748c0dec0d6f6d058111d0583c410626471a361fe6b852230081e2fbb6539aede6e0b0c30f7231b1f51b46d14ef81ee499b5446d1d230a52c7d25802369481a280bd702cb4496d117f)))
(k 7 12 0x4c92c0c4b0ea64442900896078600cfec3fb0f508f121fe13496065e88bf858d2331ff9bcfe61abc4fec1fe36008523d8f666ef2325805214d032f4d5450a8889d3fb07a819dec487f80f88534294b0312c45fc2ce3198113fb0ff03426463636c03c487f85811891b4f1a9)))))
(br 108
(br 184
(br 244
(k 6 11 0x1ac7d0788fc51a02e51241e9496ae232028f595ca4683ca7d80a420269892943ca7d8ca883d18753ca88320f4f232a20e26358d66d8909)
(br 220
(k 5 7 0x694691aca6a8f56201cf5a45d80bc8c8096d3942c2092442690779a5)
(br 236
(br 68
(k 5 7 0x39e3e20f405ac66beac4b138e05ae4cda0b)
(br 36
(k 6 9 0xb6e207f9e83d0ff138fb8b529388f887a148f64e34004cd24492901ff627d3d6b1ca4ea304b69ca2b0b)
(k 7 11 0x16d207d9e8023ee028f25271058f88096d05d28012bb48bc7d0058c010f1139480216114040fb4fb0043c4f5ac0080e014171678e24e008024ecf1f71cc695a915c47180e780245271f101c7101002c62f029c71aa5376038609276b126cd6d204a309c9eb8b1291e81e8083d015f5c393418d7f)))
(k 7 13 0x333c8252412404127a698d1bced05c6b28122259c1bb7be9a4f20e16b0a588fc9e8ef3687b6add38c287a711f9490e2663889de4841ea497808c8e23eb7b946f28a7dc7d07131aa4ab341c236a9480c6857108bc3782a4809383f7668084ecd69096b))))
(br 176
(br 212
(br 167
(br 67
(k 6 12 0x38c17b883c9c03c58e7c37c52f5065a9c76496651412a58a41b71b84df40920c3c15490221207887827cd19a90642c941fb469bab51c5f5bdfcc2b068543221404a2154993)
(br 34
(k 6 10 0xc34984a12d1946a293a909c0f893dd8a23f527cb7e48710f104bddbb279f28526c317c5865f606ade61f1bb1f5be836f2702b7a59179253e71d490249935141)
(k 7 11 0x1e214938dc3528898ef29124d64cd5096526f30fc93929ba3ef78831a353bf3c1aefb743d3ef787881e35379926864f8962f411f127bb1de520ff106343577a4c356e92878da98261b7f849936194c9c166298bae930bc9282a2de1eb540fc84286524e6ea359e6e8789be12c7c486524f76719bfc7d71a896e163e81549df36d8f064ede05b8cd57db56f5)))
(k 7 11 0x179bcc0fbdab887e4f4389eb4ec473059f412131f413050a82f543c0f0541c2089b364c20ede1998921c43f20262892e3418d3d45054518f88593d19a90583ea49121e66064f6a42b86078541f6a6ca01417aa1c6242ac4bbc1c1f353311))
(br 102
(k 5 7 0x5ee5158222b7b0ae7c15db8b4028bc7cb7498225e5752028bc22e52dc112f2b9fdb)
(br 232
(k 7 13 0xa31bddb3e03cde32844a4a50789e9fa805c347b91d063c4292c4f6a41116823522c70d04be408d183da38f1168653d1795ea43d164231e216a48225e82fa15a7c8208978220a4a1625f201505f76c15bebd83e23d09c297b1b81a99472401a060fa112c1ede33e018073301b782b3f50ad04a63c425a903f865a03f2432909c261ea52b7dbc0c1bd24b11505d5c993)
(k 6 10 0x2b9f1c73fd6be600e7c13cf94ca23fa09e7ca2534368dd8533d5506575af984f76a9c908e021184a4e073e028a3032f41db))))
(br 168
(br 212
(k 7 12 0x449951b462340f3b3ed44817ea9c46471035141104019e864ae2fb313010715172a0a8c2603cc26027d65104c520c684c0c1c33329145484d044159b37b431c3cc26521f60612148e6778385210ca55d2c3bd24ef2f4171790e25eb602c340a15014029798fd802325e1a854717949d51de42150a4ef83049783f6ae1a8e34eb5490311)
(br 220
(k 7 11 0xe377808a34d0588ee203cf98d226a9c1eec691341f24aa083aac487d031f4268ee509aebbb03f69caa0e1e200ef34a71b880fd47882c64dbaa0f10ff00e0207d80e1fa066d80fbdb830518307dedbe87880e0124cfec412f16fc7)
(k 7 12 0x987dc17b888bc82ce300e517d0f12542fa90bcb625040249442527505b8c088187d88e418080307728266f010f105222f6fb8e02f631f1c4ae2489a3146b389131c712388887c80f30884911691c4025e02b4a0a52a48a5c3288c83c4a083fb05f6a1136f078a882f8d0888243ef1c0c8acb31f7b0b1f5)))
(br 212
(k 7 13 0xf54e55126d475082a2920614c2913a887d2514138185e2497edd82a58cf493461c4521e61c76d45047513b50f44f4e32022597cc13b52a87180a8c0127510a83d5113193bc1e2274fe94e5b750a2822b0fbda2728d1a481838b6349485b69038632db6cbdc416da4bca4be4293880e0181f1c055b1c6d67f40b38a7cc1806ea03976b5293bd5a51714911)
(br 220
(br 89
(k 4 8 0x447b334a64389075888907690e2922f01)
(br 67
(k 6 9 0x58883d07afa1fa021e200cbe60247711f44fd52b571c6ea7ddd8922ef74e3a6698900c359be9878841c77b07)
(k 7 10 0x34ca4442f1e9cc3e818bc3c404228647d0f13980b94219a62881a4854a444132c5040cd18c3a328a0a682c19088e541c300e822088a99497edd8191f07d0f18f14d00e06ea0385892e50641c00dd52444a42143e7a322f00e46b1495f30549a06504f41f05432ea936f90beefa0f503ddb7d0f18f1c7eb)))
(k 7 13 0x1f4a47b460f45386531627a76ac4a63c5042f1aad30083e381247e4e20f899839a60c0a6556214879a1d24042969804bd062423938293880c9c7c38c480317948922f7127417280ba50d24ee20ff2a54c467c009a41c0798080b0f96911103522616c552b0710622d20927fe13710bca40504134985e0f41c2901c329a0c681480d182f29119f1f5))))))
(br 212
(br 92
(br 184
(k 7 11 0x160200ed892123e202924473c4905e0232113b1bc01b51bcb62dafeb4da41ae3b4c1c02c0e0105692307c111d1c8347d1a8486a012758a4835090340b068c81a8a025f1a01a02920a404017d3d86901178d124248081e359472d8812d2d60ca7a2f0101cb50169194d)
(k 7 12 0x2e02071242402a4888021708d0103818e80751a31251a1235d420705052459a81a488e380717d480700d49f887781838068c120283a9223927284439d7073861226821c3050153cc068289adfb520485c051348c0c235bda1a4040ab283c48020d4144545040176d46020901e0a220887c832ed808770fbed9382402c1492060f012934e5511c93b))
(br 76
(br 176
(br 120
(k 7 11 0x6e10d9d4b0c0f172a4015dd270c49174506a1e00414cf478e44266920d7b4f59427f0cffd1a24884c3328463fa038d5c65fa6785e1e34f76569521713b5ed021b350b7b0c9c119782f1590e184210eb8232f13175103)
(k 7 12 0x98344607e843d2b05616d18940c8a1a92054e4ad0f48477150d2f092254ec9827dbc303c726508a7e82a248f47215650bc49774509c073511a108d67beb8fb4039983e242480a285101728199e4fd11d7027205f40c84031a8a8327a0c8453f41387ce9140c97c9521e172f1305))
(br 168
(br 74
(k 5 7 0x2f00c8c3e80c1c4900c8c076c0bc8c75210a8ea35130511)
(k 7 13 0x23c2f118983209c683b9414908bc1080ef7861640c5c8c291ca3d242429127bc2f249a83ac9898535f105cbf75c8c4405124329f8a685e49ef1f124d400c5c14030d23124492301594131907728591247f4ea2285c3dc8c2c81adc099ffd9908590565091247506918236a948d41447b40980b94070142602ca00b94150719092f21a8a85235051189))
(br 184
(k 7 10 0x460208c641c1a56c8c44144d2320e0f414288c9780b782f79005bc124e261cc04010841c64076b00419516f02419c3274d02909691a86a718d4145e108bc8c041b348fa6a38c6a0a2f1148c07b41e914056b01273943d01b18d)
(k 6 9 0xcb4b9469178ea77050345e461f45250938280cdab886a480813052482a1187c4c64831e8272886a48262f105030701f490d0c60e2cd080ff81130511))))
(br 177
(k 4 6 0x2a0e032a4449f3b016c50d5da0bc711cf)
(br 67
(k 7 13 0x146093970ca35300d27078ab92413c99241c0685c0d0b9789b94127604c040b07cf02ebee07887d82c45268565e51a48fb8bd0d24c9b5d9c0c1313b580780b9434491f0ec241507190e41a0b2184e2a04bc9350d0d4872201b3c0b79075711)
(k 7 13 0xb1102d9f8e38cee7c3b8ec125e04ac524009a49d16d62481c57728249324dbf241372cf9d85724808160f9e7182c1ab153f6ac71f703e9326d767030130d0133b8c0d314dc7c00c7d86cd672b858c862cfe8cf1ddaf38581dda80db3170b5711cb)))))
(br 92
(br 89
(k 5 7 0x238450c1223024bc171c6560b8f6782141794d)
(br 67
(k 6 10 0xe1619e3e86044ed9e1a08a1a03422d04103cf4784a481200c421a43012f0123a170822f9e3347d47ba98f00e8d1d1268c1d41794d)
(br 210
(k 5 10 0x1728802be80b94743583b1bb64e0b848060f6f50371aa320e781204e886c1b6f58f)
(br 232
(k 7 13 0x948060e9a0885e17d880f88689fe0a3a09030044e110fdb024091d01e3a22f6014040516888245cec2f0482cdf2024d402760baa5363c111c6120624ca8113b07ab151f1e220846a4112dcf)
(k 7 13 0x442c03a48be8401398320e9a0d4f44e178f443291950efa218f8ca232b017280d85828030d00d0d2444178e40c2f35093b0160a32905345f9e0d9fc404979d80a2fcf234ca194d8f)))))
(br 168
(k 7 9 0x6a8203ef6c3c42399c3ec2fd520b78675701ccf0a33ef80f1ed02b4f128252aecae223638c0425b9b38961781dd85f2602cbc445702cbc0b1500326114f9eb394e3010ae2f01930432f9111a73b)
(br 192
(br 67
(k 6 9 0x45864ac7dc099e8564c1161c05cb8672827344715f64091904c127ea2e0ae4500d3e43403092f11)
(br 56
(k 6 12 0x161f709dac45804d64f862380c059783e92be79a21858b5b783c5e0cb1cf55c6e022ae6a2b522480fa4a3c99c61502c5c0d0fe18c816229f2068dc4549ab)
(k 7 11 0xf45e0bcf404492940b112f3506409c58ee3211150f084094907c165e159b8186b3d124a502c44bcd42487f55c2a27c8fb8c1105476ac0c139e811ab150fc702a3717d982a37178fa88a098a82e4ce3058e3a3b16b6f)))
(k 7 12 0x601e194c2ebee178591237d2c926a0927fe6a0fa50926ae63606d05bce312c922f350783741088af26078e589ec00c2a8386530bafb85f30897859c62085c2286c981e3813249a84449411beb38c7a2088e4f81e194c492b8545d7dc2f0b00292248b84e071f70882286ab925ab278e448113ff351ec891ed2a7fe6a0fa500dc4416f1ba7)))))))))))
(br 115
(br 163
(br 116
(br 132
(k 6 8 0x11e6319cc43d6c283e0038b724a4616f5b0a33cc0383631f07c1f1d2d3700daa1f89401b7b918d729b870d39)
(k 7 12 0x16d1a4a92a42256d4395b2503072850a81829033f0e50a1ca28566e4c2d0f9160887327360477272070a1981b2a12c7f729b1987eb6728a335865a2ad604a004956c3417fc0e145a2a720fc830a2d0e40e55b40ffa091e60562c8a2f393f1143fe399b1b))
(br 101
(br 84
(k 6 9 0x69ea541b0d6c27ede2e5ac3f1b035e7ac0ff89cb23cd59f80d1f2cdcad80dcf848453d115341ab21143f0910434f43fe3e0246cf3562b8323345619b)
(br 92
(k 7 11 0x115362a89461048f83e0d0f1906a3e37a6caa3a2a853374250894271f090b1791d3283e8a9a3781f8f179ac554299b61004410cad869e8d30eac83b564d8aa2aeb929729ba16126c8a120d95)
(k 7 12 0x8c4a82ac9843c8c62e3e468f3ae004f6fc74088557f9e0a61dab0f97f88e13879a3cf7e6e84170011f3326cf5ac4d8f8171f3d11e2e698d828e8fe0f47c8b3742c226d6c0a7903d9b5ba10d0367904b868aa13d4d41)))
(br 171
(k 7 12 0x230103c5aae6c8019904928c25a0d4c66118f39647c275183f4096f0f190d4654d23cc40d48fbeaa2c8d4a415d309c04142881a1f27012d8c8991105a1a2ccc8c9955cf423049841acc89b570d3d0b223a3164465626d5c35e42b17f8112f9df022a28f011645fe079b777ca4a50d9415955d30595)
(br 161
(br 180
(k 7 13 0x21d2b76970c53246509b5320285a1a99b110a3886b6918553d0737606c3460c434790031d368b435337655b125431392307f3101dd862aac2560dc0c271781a99b13d1ac17033cf583979970f43d6d0e4c5541b49cf48f3295b1f)
(br 196
(k 7 11 0x685c996b265fc20b782355a09c988fa37c143d02b5872034e76c033731270310d37713f90b70a08e3ff7108c6e4e723e1349c08d04e56c145a9c96a7acf08e3139711561f2711ad86bc89906b0a247f732d80f81e6821a5a01a3cdfc02da9cc1fb4b31279f09a0a16c7c4610f664447d037f2651a4caa9468d6f2db581f3903eb616c7e0cdc3d993129)
(br 184
(br 132
(k 6 9 0x6d0d119576e0f884fbe06aad331216a7246fe16a460d39bb630dc1f0d0b5633923830bf39aa8f8b62b8d07f552d8e8aa9fc31593805b50950a1f551165)
(k 7 10 0x16a056a8a634050f5153402eda4c30998f45c170460baed61bbf4133c9a0461f67dcf354531a0742eca9afe1ace43607e5caa6609ed40fc691422aa7b7eda2547aca0858d2e95083627a8a289843d0d1b41211a0928e23d1f1999))
(k 7 10 0xb107fe0c1ffc101ff415b07fcc6521e613852830e06e1e64e07d94ac38918d5b5388feb61a82721e8461f0c434e489234c41f0e28246feb60da3123394a9480ac351a1f43624e4c44ccf8950f300a420f8688ce505fc9de46d0521e6394100cea9cbf8feda0fe827312462246c6e8e6252e1150555fd843f9c836de977dcf))))
(br 146
(br 201
(k 6 9 0x879b0c235450b33637c7e554141accab9e887051ff0999b234fdac11e3ada410504803df997f95)
(k 7 13 0x8e0f3052574cae5d87c405d32503418aa83d87980b02e736133ba66d30aa1e6d347915910ee626655544c8640aaa0ca28798aaaec24a8550f8283e321e65737d1fa64e7a062d53d87dfe44387c514178798cc2cccca8194accaaaff88a5703c647eec2b8d906628f363db573cd45707c1d188680d189f9e473dd034791f47991971))
(br 196
(k 7 11 0xf7d34d842e01a5c235b0462f36fe4d9886d390ff8fab205d048ccd0c474418f611320a65565f446075b585bfd3c41ce6d2e0a65565f40e4940b8a0e45d048c05cb482b201b7c316f16300521d322b6b0f683647980cc4029b46c1911988e805078da9d5801a7d04dafe1070dac053127)
(k 7 12 0xb500ca5fc30d28955915d8431ab7309ea820bb68394f503f246c4f8fa822ed62d914c51c12bda822e1c85d3e4af6bf84662520bed66626d279b1338a18e692a688b67d64450287f53fbe2818c5840b8c7148ee417d86d170fb55b58c42c87d86357ba368fec7d7f278f)))))))
(br 149
(br 116
(k 5 9 0xe61d41c85736111424852288a8510ec736d6004acae2301eeac62da2c985fe2d6d99)
(br 188
(k 6 10 0x3e8612d8905321eba861c08ca75c2c82d0a08b26288dd411838470e533222438c27d0eb322d890707f939916b395956611847d30a1b6807612d77)
(br 196
(k 7 11 0x10a31a1d19dc1cc0e8e8600c1c5511051d086c20ed58480a430475c136e308e41c98405571acf07d053087aeb9560d8364a550b9184a09561f405cc56a95841cab092d052229f2c48a1654ac6456b0d81eda8e1d554930d929186ded05ab312b12b99)
(k 7 12 0x2383ec129191c2f912964473e398b5059e848f6d08c5608d0405e489154ac29013bc2a83bc859891bcf047460465fdcfb410104c78fa8284948c24030895872292d81c04cc8230103c6c78dd892642909e7cf0729fa1cd08573232c289eaaccf3839a10f5674118e04a0e780e6b888c2131eda2094e7715b386761092d7f))))
(br 123
(br 188
(k 7 12 0x1eeeff212e3deec0f293508c2b99d112c82990312f363bb03c0f4325bd95e1c0f3b922778768a39421a8fe53323fa08de3f1fd04518e94c2e5aee0f6520615c7ec3e1e56ce14ddc892b03c520f31344def37c46531ee1f91dc772d751f0d4172d5703c42860e03eee1e1dc7c39e283d48e8a4208ec62b1f374f)
(br 155
(k 6 8 0x51849fc5a1ba78731b8140411bf9b42e0f9e015fc056d4c8da2203e2efe9905db41e3c1f123d5767b03ce7c84118028e3a9901c02820a373f)
(br 67
(br 116
(k 4 6 0x3c0058dd4078fbb9098a4737)
(br 132
(k 6 8 0x7b1c391606087ce0792d8e1c6321818880f671e869c88e21ea09fb3c18861e9083c22b3a5c3bb80602e1f696030f103877377101)
(k 7 12 0x361146f3c178f01f2102809dc029185f3c070c807d50280c7bf80e0b8751f1d26bb812060f8dc0a027e1fc032b9f8484a299085cd57f0dcfc04b410c3d48e42004221ea4a008b4771f176d15c078d95ca50343848fe389f8881f87a80a8fb601b54e33e370199)))
(br 56
(k 6 8 0x479ad422e229461e105145cb4a167a3c0fbf990eec60758d0a6e1df5c3b8fab4b45cfc0f0067e85374f)
(br 210
(br 34
(k 5 9 0x6707147a08082408a46022b41673124cd60498cc804baa651c1ea2b4f)
(br 45
(k 6 11 0x43c531664191ca0946410707c0187c7546da0168e6438c78e4ad298ba1c3a8740c960a1cdc4059918c067e6e82024582eda990230b80c78fd04244390e8a42062c78a39374f)
(br 116
(k 4 6 0x16301e3eee288e78a8a4231a140e9937)
(br 126
(k 5 7 0x62264dbae4153002212198904746d37f83ec870fc1c870f8917)
(k 7 11 0x870dc0315cc95a5a3b98a5a3a5084a212da300a0f815455a7e145ff3c388fab438c4ccc7a08084fe2cc8065a16d18215f906e627fc50848a2e2885c8d041f5080f6ba39695a078fc7c8745417711a02191c51c0656ce24c1f2a1a302e7e5a05c741721d1b68030c809161b958460f771f4107)))))
(br 221
(br 34
(k 6 10 0x368f20422cf83e49f07cc4d081204a2896ac235df0c0189024571e82620c96450cf86282ce8f9926437854f)
(k 7 12 0x2431957fc079e8f88807e18ea0400c78e2cf8aa12b22c243881e12013f0063c03cf43c46a079fd4a28f71679901203e40209bfc711eacec2ce881e060184804fc388082e0f1eda00802a10b82ea600a56017fc30db381bb88089a0f1e01864031100c2418b8809fa0842374f))
(k 7 12 0x3fc5508883a1b8231e3ab3e280189a12b2cd16120a12567238486a22258f49a0332067a13ddb01e21fec3026241b9186e571e6267814221a8380727e8880401064f47256cefe67df93207048443d1b809fa09b647188470f3f4787e01a38480af6cec14040eda10eea42374f)))))))
(br 147
(br 158
(k 6 8 0x2347e02a8c318d1b5331e029f8080a0e11e64853888e423e1d85c0f46135045aee0146473472b67)
(br 165
(k 6 9 0x26d9c470b4df2b60cc59ddcbf29caa6262805836fcfcc8da313b01e82431888e5d8a40f479f999b1105529caaeece6203d4319f677f09)
(br 193
(k 7 10 0x3123b39aa2380d1932170ec3d43fddf98e3f3b47110c4a6189b958df6991e0e5623c1c4564009f90e0700a39361eb5605c441b0fdb46f049880e090c57e3f116f13f101c126e95d2e565fe3d8620f93de293257021cd451e5fc39ba1f929011f)
(k 6 9 0x269f886188481131c59f0620e1ea0a744bf01eee2188cdc3a386218e2a6418b3bb841051fe664964ce8b4c443b0624782b3bb8a215c783877410c47c2f199119159))))
(br 125
(br 108
(k 6 10 0xd58c3eaa499e4946d0f507d1c25078e2252308f3125351544fa3878f8483ee288e147d00e715b232508c7c041648e104948c1c1e5206e6cd43536462c2aaac8c6011f7111)
(k 7 11 0x19e00eba08b47c008ac5a0e02ac19483958fa5b03808f9880e478170741231b4635623db48f3b989a831c52294c2ab88558b412308c039083cfc071198d5c287e0f0541c313514eacb4155048c0f771f091567e07a9e40917d735cf26b8123e80c69f85736238ac2b17bf1d2143e002533f470b8b2563ada048563b6e06a1fc555bb806022b3105))
(br 116
(k 5 8 0x1d4746320882b785168488e092ab98a8628bd474b40c71446c62d1f37)
(br 161
(k 6 11 0x372fcdacae211dc6ac710d716148192c0f9b85dc504790bb6918211f259c6c4091f80a093f8fdb45a2347cc400c3d5fc7e0ac3e4647310f106e7f233eab986e0fe066b0f179717d)
(k 7 12 0x15594c4411f8c51c3137d80559dd0fcd83f6d07edb1a01f033f47b6df80f96d208da07d9d05fc0783e556865314d066e8411c78471d0f9f87f6e26c6b3f4fd1cc422305ceaa77e83ae12d944b2321ca728aae84e6866222559576e29d9cd65a4103eda2d00fb03cf417f05c1ea07a387c172325c7d0f06c476d03ab3f09))))))))
(br 123
(br 76
(br 110
(k 6 8 0x34e843e0fa383e0e07c1c2f5007a63ace5634c3e1e20c87dbc718932e3c07c5f5c239886c89171d3f01)
(br 75
(k 7 12 0x871ff3c523b51386458e8cf18e18745cfc871c8710f31fce73c8d37f3c17bf4c8e2631e35c3a2e7e021cc527e1dc3fae999b110ac0514cc410d6dfa64ad328be5ce17b9cad7c4030e73ce397762b5422e1c8acab3f72fd1cfaa2bcb6f0a11732a5b54e22994256be2a91dd169c359b67)
(k 7 10 0x6303a130a1440128afa9fb8033e9a008c73203804130a0c425d41c6543dcea5da58c7e0435d8c7cea1ee459163ab30a46a221d74c3e0e0a4748b750107c03750f7050d35183966cb014d042d7750f717)))
(br 92
(k 6 11 0x8b3da8c1d51a5c044b9ecec1d60c288802110d311ce71d43a307264ee97011460a074c88ed86995a8c1c0f72188bd908c11f17)
(br 108
(k 7 10 0x291ad19460f81f034d95b39420c7054a18c7ea942c552942a56f14c3848a76728ce7c59b1f88928a21c6041288f38ac9700dbd4d238ca8fb1840949c40925a90950a54936d69363d7a321)
(br 132
(br 188
(k 5 7 0xec61f0bf9c21ab19c3705886520e5612e1c370777)
(br 67
(k 6 10 0x40b15ce0380e03011f074053f0ec44779a6961e250b8b386e0b0866ee20e560fa85dc25096041aaedec2e03c59c077b8f1ecff142544d083f250f709)
(k 7 9 0x110e725ab0901c07112855613120099f5492d0b38050f70124205ab3f076121d9583e0f7210442b6724404940187c04dc391d87c710381ee222863dc7195672b0010052c95c426ef2c01714042843f96023a01942ee28a858a56ce4583a4a210ce1f68917096f)))
(k 3 4 0xa17142ce5611)))))
(br 119
(k 7 14 0x16d5344066429350748f0131e87c521c3dc20625375216cff43f62d909c4fc5b49945031e266205c250404aa82c8f1a3268134d444d8e641c08cc84a07b988485f95523c9473c990273c99289813639b0b15b4d898261ee18c2554c4da0e860999c111c5a203322d8130167b884812130b9645509937a2209544113090c45f5417b9285c271fe2b0785)
(br 107
(k 6 12 0x98640d83b1e0d70c030fb4482d8c83c7bf801929cb8c193dbe99e0c83c49f848121100d1c592b0541085d706c741481159560573048990bc69e00c1d4f056d)
(br 103
(br 163
(k 5 7 0x2904c2b0b388b64a3200afe559f8a35b6d0103f037f0939)
(br 155
(k 6 12 0x20c1c10ae2033200904240b128da8613504436d08f5f7630047c4790f1993f93bc0c418081379ef71071901e6a509e5)
(br 171
(br 125
(k 7 11 0x4c4cc887ae98c6538e21eba65fe049327e20480ce232826443d6f4d32f70c60258c56622610438c990251251363990da5617b20982a4944d8e64130ac0f713830c65271093128cf251c79470eda86218bfcae6f35885bd5bf91465568c090ccd155165212fee148634097b82b8f435fd10c41092ff2bc885fe57031322609e59bc09557185)
(k 4 6 0xbd2182cbd21afe4b27fa3a8fb4e5bd3))
(k 7 11 0xda7212f280a02bf80b7e1c9880a9e72cc88b3972e5dd89e051b6821272cc84f471d812e53f3142655a0826d19938d3d9f2c671fe85629191c84bcadeade0480941369c8996fb3af2d38ce4f9b))))
(k 7 13 0x1bd9e521907c032583802ed6827e120488812913889e2265013900f8c208481204afc8134e09824871fe0e2675407368d55b993f9009c7cceab8808c84f049cb941910fcecd7186646149b4b3940c27804e5c4ac15a540e0a0567e37394f5997)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x400000040004100000000010000000000000000000000, 0x10411000410010010400000000000000000000000) :=
  (br 127
(br 116
(br 176
(br 97
(k 5 7 0xa8b7a041aba434b48106898353b749debe0d826373b344033b2906c6f3bd501e1)
(br 83
(k 6 11 0xdc422ea6c214dd7c928130104d369604c06be68c2fc19cc09827438e099d85bd20200821570f1b03da612c3cd6940f12cd46fe99b910b42d708d9c20e9444c51373b3f)
(k 7 16 0x2d03c6b4204c3c06a59a9d85bd24081a1b1d06ec21094434b42d0eba4304b474fdc8151130e9212d06a93c70d83fe0d074140ff908dc0a136f906b1b8a7f2290343e441586d18767fb28e0745a421692cd3214d92b4e06c86be4cd5494e36e9036435f3b24a0692642108352c57460e83a5a5fb846c0f88980a7f20f03ee2637d93b3f03)))
(br 188
(br 84
(k 6 9 0x24c1ff18893210ff813150bec57c52131b3114421ffcd8104b0f1511442c21ff03c035d1a810c9cf87e3eb2a1aa2036ba0604c210f578b0dce921d907f2a5d45e1)
(br 114
(k 6 10 0x408d87cc3f09606ba97450a1815b0a43e666239ac5826ad2544b5d03e66e66561deba334a81ba44b35630d4966b0d83545a181d9)
(k 7 11 0x2515868019586a7982508d0a25a500eb4842542a79c0846a31b8256114aee529182c08031a9381a0e0d5858c0509586052c01868e90da305604ae84b307fc7e08494ac0f98d4dc078d4c4952d4463a301e5fe350761f3330dfeae1e223989608615ccbcecc054d5cc079755c460ea208cbfc6a25d980f911988af26a20a1ff8113)))
(br 196
(br 84
(k 7 12 0x3fe089133181b306f840d2e8842616c1f33578020f87e0bb85d4b03ebc543047c0e1ff830bec7ee275b213107cc1ffd901e1a226f700f77eb0867c1ff13313b042c20847c0e6217402221a363a0680d0101a295a07d65434d7262284b0f15006ba0f0d3151)
(br 96
(k 7 13 0x1d1a268979d98460ffa5812979a5d680a2139caa4615811d1123e642bacbfc078092b4e038352c9544c4b30db6894c0988753f9149464dac0d28b846e3841e0ff8186a587d1d0ff83fe4a599b81fd8f98c405a20687fc0d2eb4512b3ac6e22ace8ca2c607fc012f10570533008ae1fa26225d15bde04ec1df081a00df44b5a018550531811d1b)
(br 66
(k 7 11 0x5d3b155dc03e61e761a96022761a368ec078f814c5dc06afdb6da18444ec840f9b680d1103c7cc0d033b16c2a7721484c52c2dc84fe21fa290145252c580a293881df80610db9d89d00bb82f301ae90988dd68051b00a6f79f3b0543f76d83e050f9213181)
(k 6 10 0x3a8292a5392db5ba1a068aa897e08b53465e806c62a4840545020343e610ec84b031f44a028b536e09606a2819f04b6e51373be1))))
(br 192
(br 86
(k 6 13 0xfe10eabd4e9f098688a4203e6021a214b04c1322d081d056d81384539aa3ea0ff87f8089b180da12b)
(br 70
(br 96
(k 6 10 0x7fcd60186ab34508e4801f0a28443fc25c1515bdc4517aacc732587f88b93423048c0060c148091a00c187abc895a0508facbc48b925b805005cc7cc8a5ea0a8bd43fe1febdb31)
(k 7 12 0x75bb884223e645015b40e6423e6452f5310943fe33517842312d4ac14505a102521610efb20a2d0841b45e10145a0b4841f45e16f70c2057713f3c225a95820a8b42014468a094aa5a2a07ac40642633e07c3fe5a0044f3d10da2f0db81f3731cc031f2d04a2a45a10ff83e64512e946e806374a3a0a2a8540197d9084b0345e17b))
(br 110
(k 5 8 0x1146163168a21ff13002068b12d1476bac4ca9210fed52eb455100c2b8b0d45b0145cde1)
(br 74
(k 7 12 0xd3101a02224184621010852c0c0188c42035f20862c0f11854c4bc40320c961e2a9181e2a16908f984b0305a6210b0983c20501453ac0184b0345a100cc5bc668bd53f28a6f72ccc4b67c16924bc43fa0880c942aca8147cc3a988a83a097a4b4841a80cb40a0155c6a6230404d14be145b714e2283c03c914e024b1f5e901a0200d385b0787887fc030d4b312513)
(br 114
(k 7 11 0x2284c045a04c7cccc9742eb22cdf731b21a0a77d7a8a21010845d45149d7ba976e0352c0cc047cc238bad0423e65a3a2c4845d1fd4880dd90303421bd17d64011fd06cf62cdbc89d24b161a86c96016f5820b6f4df25b70145cd)
(k 7 11 0x1543fa250f99dc1ff130061103c7cc352c014263e6ee0fb83163062cbccda1a089082a2101a225e20044663223b82646551f4347cd2c154183ec59abd80a23031bad0021ff3104202220881573311fd0d4136ca38441a8a98c88011f005ccc21ff002bf28b0d1f32d))))))
(k 7 10 0x5e62308d8c0ab7959d212a5e61a021d52a1b065a2553aee1798d8c11507cd3aee2103e69d77010d968e81f32148433214842a1e4296c1803ee9c76c7146e485505451149d19b044c8c04210167c1d131b81)))))
(br 188
(br 92
(k 6 10 0x19348d5dcbe4f92708c0d21a48882b5b222424601e8c142c33234fc00c4397d908cbf8f198fb056320ba7a3e1)
(br 84
(br 96
(br 114
(k 6 8 0x1ff0661f6e60ff818e66a0cd3efa40850606ba1755f64320e27b81e0ff1700c6a7614a2c8a9fe967)
(k 7 12 0x5102f30665e7664a32160d0b277810930f2711462934b510cc7597b944654d0c498c407190666911039288a32fa4df1f9381b303ec352e84a1f6a29c7f47e07d999e8b3e739c942c5c737496a0e3981c33e93d0cc079374a1a8ab8219799298c07336095f16095ce66bf207c7aae63931743b9ec58179cfc97b866761b19531d2ae1ff01dd20cd5f065b93435137))
(br 110
(k 7 11 0xaf2bc1f1190654c2c2db64335e7743067062a977649702c0c64078cc2c1985a985ddc0195c6616be288175981e93b5eb0b13cc9707a4ecca2875e7e0d71c7622ccc33c21d9b3d2860a64e1e0c8070f30aba4ac8b7703ef3f4cc335781f19530073319175f0b67)
(k 7 12 0x1903c5c4e0840f10e681e2e32ce20c73670f1eda444110bb08a9b62100e2f87ec7c3cfc7704b0faf3b81e5f3bafdb3e68deeed00e5f1967170177b6903f26038156b7bb301c5c3c455c219981e0d3c8ce0d228445c6121044115d03d7fc512143af0660d21bba4a98779f4cc64108183c45e967e1)))
(br 132
(br 98
(k 7 12 0x13399986a5f02c05c1888a2179c089878110f1ab08a806e91a91e018d6bd7c084bfc7cc860b85894156047e65fe43129d6167e1284769128f81c6903d789999195e772549c34a3806523b3bc4e07838f98a223351305)
(br 102
(k 5 8 0x25d68acbf5e2a2590c8c01e3e223d839e807334357)
(br 82
(k 6 10 0x632860419c292fac859318d26eb3f31fc41f3b274a840f285a4448e0783a88b210c082857331cd8c074b23)
(br 70
(k 7 10 0x59954ad12a886686318c67e60d41d0c1407d986a0797aba5441f9f4acc07f4a885fe352f34701ea217981ea36a0a5b6d60797887a0787e8335fb858d2fd0707cc1f60da44399e87db48360f5bfc6ca58fdc889675ef0f115701cae4b11cbf820bfcea8e1283908e6e904ab20f9b1d984aa2348d654735faf23)
(k 6 9 0x158661a838675e86398073e99a192c8c01facf457b9814850701e0e4ac62c80e4a562e8e67d334357)))))
(br 60
(br 98
(k 7 12 0xa31a9741c01ccc6e08ccc144cbe06578e9770682dd64e0289cbeafa303347370cf855e2601e1a1a919268c331f4963d350552a1f5ee1f4d6459e2c0f983e65ee2670d182f72fa898d8198dd9c14a312868b94651d380713159284e0d41f229d6719d5e601cb80e059f91553cc4cbdc2c640d3085595174d21a92198190b692311)
(br 102
(k 7 10 0xd0f01f5422ecc9c133babd9c220bdcaa26111bad04c2aa75dc144ebb9b85f089fc822520897c3c0baf8520f113f53a4520feb573d007b3aa9ba54070cf8464734b83c2b5e57a74670f052b)
(br 114
(k 6 11 0x102408d8ac2a9f9b7cf405533790aa665225aeec81b3319130460dd90662e19a9de4668c1ce901e766cf495810e383fc3ea2ee91367)
(k 7 11 0x2bc9811c982f48443d2585487ab88d181ea907f5a22e83cccbcc0f3481e3fa51b79b47641a0f41cce07c7d88f3a25d19461f911b7c92631d1d4828b83d15bacb31dc6c99958bb3b08ee3bb3828560fce9c667a2346c77a207eb456630d67b1619b31337))))
(br 96
(br 114
(k 6 8 0x568c8b3b22bb669c4251b7e4a3ad1158c1953c10aa665d14c0c2b9b82e4a318ad67640f4dee5ee31ec9223525331907)
(k 7 12 0x10c108cd0e8c2e304bdd4c094642c5306918332383cad0321e4ee92fda3066568797ba9a1d78aa2181a1f9b3a3142068b0ca98b22e0a0441f6c8c82fd59f5929e81e550bde4d0c3d218d20f1159d180f919896d9252c9e8bab83d1f8d8ec23c98fcccfd22b464c601c648a198a92a4c8b07abe8b4224cbcc3246508fcd99163195a3f32f7195337))
(k 7 13 0xbea651f08de0bdd4c0d0f302f7533f7ad22d788aaf1548caebe1617c5f27037d911f584fba35314c561f61b807a9edd185dbd9c1465e23e6660f82a57730f110b709d843af08b5ea6036bc2c21d782fb421d785fa6f0b06f1674a2a9b380fb30b8af2c9190d4c23e1a310c2990ebc0f1fa8a30f43570b11a1))))))
(br 196
(br 92
(k 7 13 0x462288105248f9bb844fcc10d548c43254062f71286a48560f9a752aee0a3a044db3daa9185623eddb602770063aa60a161985d198eec9b2198191abf19a31e41e53319161f3550ed6c07cd4406dea2c0f9a5a2f688619458ee58ed45552b16e8c042e8fb9ad7e0fb856d67600cfcc3d1583db71f99df694e332f58d5fe1)
(br 84
(br 114
(k 7 11 0x2d94c533316f043f103fe063ee2e8aa6607d4cc641c0ba28324585999164202562a80eb6298cc96df203fe4703f78183dc1011f73b4763e60c9be8e116ae66c11080b58988b05c923f76f93300e32c11f73651642898f6df1f1d6334ec16b5f)
(br 110
(k 7 15 0x764aa798be3ea1f30fce2c3b2a53cc642d87d0c20ddc2c7cc1080faf7309437b587f63e666210703e61e03c7d4cd5e3e160547c00a5c2f70f9113bbebc4286320ff8774b03ea3e661716218773d37c7c3fe3051d0fb4af0d81ed6630cd83ce2727662b86445b66bc56c2032d6f2930e607192b1cd969332f66bd0d4410b64af03610ceed0fa8de29f90cecddad632d90b17)
(br 102
(k 7 12 0xcceb095ce06b7d8bdc12f598a4ecc6b1705d26128420792bd8bb2f8c8bd9888279f5a98970323e1e2a77b343af01e3e0044cc12116c3f61e10827eb2d87afe89f333ff0fa660f08b2513017301eaf108c9c41ecc17b9671190709411bd1f1757)
(br 98
(k 6 8 0x5ed49f9861333125c9721078c91400c443c0643c44345d07a181ed322ccd845408a963ee1f37749)
(k 7 11 0xf50e9441a07a24b27706422b5bc8666231c9a8832d91f9834750c451be3f2614ede39632e4dac19dccf4ec0f0835d0783e583d5929c7ea867e662a20788a760c9a2cfcc0cd1c06d90ca18fad30fd96d6a620e3a008fcc251f04207894e5a9cb600da838191f3d1757)))))
(br 68
(br 96
(br 114
(k 6 10 0x8e03c1ea294e095a63210108a1d1f51ba906e253d0553fd1552fb4191dad0b07b82913e81cdf18203de7d4779)
(k 7 10 0x7a3b07b26d68107ff263b2a47e5020bb315c453719c3def3e82843050155c1e808bdd1f66edee1b92c1b80c28229b9e97db584b48a18420af2a208e867e62186cf20e122ef1943af2b4565708fb21911c32dee86158a2420c8aacb14a3a1bc8b2431b086aa1f90b051d))
(br 102
(br 192
(k 6 9 0x1748a571b822af4b28d1e10f0842af370031a111b02291af4bad04a0a19c5cdcac07f84458f015784aaf1143)
(k 7 11 0x1bb84578e9fb8e101578443cc575f1d6114ddbfc370dcff42bbded170560a0ff7ac5f75e3a5184566108553d21ab91e0705578e97a8aee1158b3bd437f18d17ced0028e5eb4675bb41bf5bb5acfe22e2f842020097d5c072b51e020a018d94319af1dbf))
(k 6 10 0x1e4210c95a109fc8a5140d2b4845c191f4344206ac4fa8af23ac348a3ac348af2171f0105545a901f28a2ebe2bcec5fe137)))
(br 98
(k 7 12 0x1dbc871835d01184cc272f81a20c6cf7224eaf8161f06c48789d0f1df4d8454c101c0389a180e3e66085a5a60105c5f25336105d820f700434334327406950065fe0185874cc7ebc8c579f9856006de5fe1f3af0b67e6ee5ea1f54e634a8080c1e008a2063481c510f12903c02765fe28a047cc4c2ca2ebc8603d6ddca25e90d54198389d33af305a61f01231d05)
(br 102
(k 6 10 0x218260201d16773300b09195a01064025d3ba180f818883d8784b0fbb2fd9f582b0f1d15af1841e07838520f1f04a0e962a9dc5ea03c04223e0f839e8011f4357)
(br 117
(k 6 9 0x23b31025fe751d64c5c08d5604771590e4c218fcd98e833cb2c98c5391cec5fe75812048c069f43e60397f874044b334351)
(br 121
(k 7 11 0x29232c855b62c8be2a0a87cc42839297983e75b180eb21523b310c3315a46b434864bdd16e620429192f70fc81e4a0e3a078869d13a83dcc44878384f809284a0781231121e2a0069d273180820c058cb322893343511a41e0383de4851280a2468c0f786325144b263812317)
(k 7 11 0x10b0421d687c7b154b6520e6614e862185c3c421998cb1dc1730a781128b8f8083ea19f9881171f470fabf61fb006ba010f9e583d5d3dd380f68a8825011d55096020fb503c01295b0757))))))))
(br 204
(br 176
(k 7 10 0x8d3a40f466aaf802a7f8e89fe9f11b0664ff1d003c227c055fac5f30ffeec6e345195c764c2c1f0acb20a15a183ff1b0d9ebcd0bc6a4c2cdcb5005543b8335f9a160b9b91645915567c42debc54215a9555c5137932d)
(br 184
(k 6 10 0x10adf519460e3ad468abe10facdc1d758ad461da028b5e0f9838ae518c88deb51a2af8583a1b1a31a270b3100f9a254c9c15895db051f31d51808db2751838a3e15f6d)
(k 7 13 0x4eb6c1f8ce803b6198d5ec740082990d1ebc023e15c3cd4a15071d001afdb270b07cc310423e0f8ac34315b828f98096e004c54ebc5785a023e617cdb01cd15c5c0153310620165406a615f08080600c89cc0098db8028098a9d79c2be3a7e21e8523f10117c3f1010b0293f1012fb6d18cd0b36c6ed6259dcd6da0146a035331273b)))
(br 132
(br 98
(br 117
(k 7 10 0x3043c4a4012741e25211803b63e6289ac48350f99f99463cdd18cee3e91808f603473b076f2890f3121fe2547ee1faf0bf27697b607cc6b5e2b4f90ec1a9ded86a1fe264e04c424abb9d8013b8f2892a43550013b2563ebc9d2c8ec218f13231d)
(br 109
(k 7 10 0x13cf8f610938440e8fa26660b84c04640bce8226602f31343833567406be24078916251f3306aee01af8664b016101a5f031a826666980d79d8c90146855012f8e9063bca9384312808cc442a9ec7c011ec3fc91005a7244c641ace80d691aca832d30110c431333af8f)
(k 6 8 0x27374443b0e87b81f90b130c602035d1a610b0889a64483899981f5f09d1d08c49067b019d878734e878efa6356115)))
(br 102
(k 7 12 0x13b80a4232248b98797ebc546aed92cd502b5e964f9ec6eb45543230b4863076c960f9680286e6ae3b825b30039a4e008335fb3d0788866014314a270996826860eae088ac860b4561e362a0980236369550c8e245d0a8366a808960675407ac86460880401430221763c404f486e644922258d004a4337b07578f)
(br 184
(k 7 12 0xd22e9e43fdcc1280f48564308c3d15f3b44941c25568ac9d0a9650ebc01edd0c141500e01432300e3ee0388ab801af0a8432aa7f9bc128cf59182c894ac869fe6f0e60711eb57c90d55e15045aa19815a6f2460084402a0dce02355d570ff511a55e1e8387a35011d7bf6d901d44940715ac89615cc64a0246004642b590517)
(br 192
(br 244
(k 6 10 0x20ae5a9ecc2ae4ab43fe07cc5507d9bde40414741fae585380ab816cc5c2b808232b808ae1f02d6004975e150cc964607890247055751)
(br 236
(k 6 9 0x25af232b801432b96847050148eae1995ebdbc2dcbc44a796f15c0123eb1d0fcc3e0518c4beb23171cc08afe8fae6ae0f8bee75e6e8068e318faae23010581)
(k 7 10 0x69a195c46ad0547d69ab80246e60ab6e860a1cc3c8fb7fab82a0abacfcd5a051d14e47d3029d6476702419f41e2128f8fcccb5982863eb23170cd4e47006bc03150949614b64675e460883c41ac283c867e6055751)))
(br 200
(br 117
(k 5 7 0x1021b158b255431d03281011714f022316502564351)
(br 113
(k 7 11 0xe90cd1a9137f85ea6ff1f00f3308c867e407a9c3fe4c1c44128094e4283803d25e6007a43e5b660acbcc332a88e44a757954471a1ec3fc3650b2e0413e59683802cfd13f48e8333fd01e141f428b4ac168f8b585073d07c16d9928c6938101170fa02318ac87420b456812180f48af1a90a66ba0f0751)
(k 5 7 0x159661d1b0cc63014301c3601d44c6c10103a362ab64713301af23)))
(k 6 11 0x12d442a0de5e766005bc7439c8bbcf62cbe94e7e665a9f645d5c10619016f1d050df660440e96011701e26f335123))))))
(br 92
(k 6 9 0xa111a191d51848c68ea8d7c5f0c80c4e0681a4603115303a2b29af84622167602c445f1380d1180889d823110443aa6038a34501e18d8f)
(br 176
(k 7 12 0x2bc0ffec8181a3201d5c44072987495859b833c38a0faa4d8a6fa4c0d838fa8c9260634c3fa53af02d5c453f43557857555b8ae2603dbcdc1bbb83e07b0ababe2c7085c2c2670803066fb28e0b8af1cc7c3c6a1605c4c65d985c99a60ed383b0f551f50293b011f7190261e23221d2ae162bc7dc22a61087d45f1f7e145)
(k 7 12 0x15ee11b802031f714c74fc474c28e15f06c044501cf883fea23ea0183501a383225012f1032032218203c28a3ee2f94e020bed8fa014fb6b130dc0f89789140b0d06e03223ee064a26ed64e0095e570311))))))))
(br 121
(br 196
(br 163
(br 116
(k 7 14 0x4c740d2d0108292a798425a00523590a522891c97c54179ae90d9898230a898b611c08b65f2d211d056ae97c544c95254952f31fb0141fba1aa2625b9fc47b288dcb41b8c5276651136b1341ce69684c6e1081a03512915d4d38866722a01c1abe398501eba39051d1b)
(br 102
(br 84
(k 7 13 0xbe1a0c8ba1a5f713099a3c8725f1289d9a4c0e6ba05ef4a61e3e1cd6aba06e7ca61f225feb027072504e5f23e2cc7d4cad358b898c82e9303ce61396ce23e0b84e9fd250db311152a4039287c8593b307c4a2b1737)
(k 7 13 0x940f19032a60c95898ad0f707554470bb5a1ee0601c841a2e808b610c887c02e32ba1ee1a0630aa9181a615707c1f14eb4bcc1a16c7c1f73069a255007d61b224e95acd6389007b683275d03e3a34d23d60f8bdc76f4e41f01c190fd8fb1af8a9883a3709a028e85c0f6402e3e2ac606958c85f25ff0d8560db30ba281b5505feb0d5711b7))
(br 110
(k 6 10 0xd804b88d9f9df80a01c293cc369a0f272268e416cc795113410b32889b5845392f8ddb90a6108352eb1f98d8330ab58c2f2a206e1442bc831c8bcc59cd989309172d)
(br 96
(br 107
(k 7 14 0x5b4484b22ba2bcc3d4e4be0be47c0a1c86cf27e6822c5e6dc4b88e73225f2db3082936b0ae0295ae8e4c4251697a25397951007ae8e4acc40a6453ec0f6f032564ef23887322892f8d8e9be030067259a0a2c489c839890e64506044159791223f6711b530e4b306914d6932d17)
(br 109
(k 7 12 0x29eca4c42912279d5d01c0b2a05ca2321fb0f8e471950d05ff020bde895176300e4ab20e45c951f53210348506acaf988952b2f4bdb30d28954b20f8e58c210683ab20a166cc3a102627959518541)
(k 6 11 0x164d65a2e01a2cb2623b817032e82f2a97bd0a25d4148ac6043120ac829081d311e6dc950ba5931072d85a109e406ba5f0d5fb0b6d60eadc6c07ca922275d317157)))
(br 98
(k 7 11 0x5388d8ea0845035e42e920888407888c2423607cc20d1117152d04e192cce88e060e40c4193ca8288b216c8951fb012db0bb88c8060f700d2a32421a6d8065fe3900b02db04bf88fcc6125484747c8c1f06e441f2746fad20d3a3f71241c89064eba0ac740851c0c279dbd1841b9144c09c83f61cc7c841b0f5f1531)
(k 7 10 0x2c80f72b17e7e65a42158052b150ba962d00cac354408d125f9d26c0c86040640cb40897edc5a1fe1185a4203dc8474c45c0aaa6dcb7176b0c4c22140a568aae856d9399144801484088c47ec5576449f3dc4c080cc842a225ab7171b))))))
(br 169
(br 82
(k 7 11 0x3c84be17c8c1fc81ccc5517d8c3c8534254841413235301e5f213ad842c4f80f7a0c9d858110490854dfe0a8e95a1503cbb77cb9585a6db825f240c0f533211225f11152cca2592541e5f572055a451c8a8989f9a95983911150723ee92a615a322a1630809750300f6405b3875930919372d)
(br 109
(k 7 10 0x11776c2660980ac32a00ca45b0998281559f061ad318594ded7c0cc745f0aa663a3e6206c131a6e0ccc41d1b4d01c2c884165cbe4b8a89a081886e7cf69a10c15b67b1d24c5f31134f)
(br 91
(k 7 12 0x6e0e8da682c829081f31ccb8a898511443a0ed49d8151d1b4d2cc05055e54421828e8980e0c8a83c21c8843d9228f9b20a07970bb7152761b127660164d444d3c610d80c9715718a205544dde41b80e2b66165a0ae5d81b0998028a9c8780e619531)
(k 7 10 0x2d0544c314d043792d054c54c31308589703d2e07a5f3d69c0f4bda8a80f8d4880a0fa70152e0fb56102a190f02a5a4f974aa492e3c81524568e43c4302cb8a92e169b80b390f613f547))))
(br 151
(br 82
(k 7 11 0x190f01c393ff378180e2d88b3e0c8399815058883b0b27ccc643c1fca280807210645406ab8544c0c8a83292a60b01d266e065a00719331ac0c842a064b4dc06ab8dc2a176e26c0cb101a260b01a260c85a9818ba02464931)
(br 109
(k 6 10 0x93031304c17a967349a428544dac53026fc263682003bf1b1d8e84d3c03a51134bb107c321641c2a0d1300e523081ccd3a03a7c06dd87e9ed6c840c5d0131)
(k 7 11 0x229d86c16020300bbf005cc8400da802e6267f201817625205bd87600e3632161dc210fd8aa598ac4022784c75064a472360a9d80eba9081a2a6206854620681cb42c0d747513e6e06cd66e070ae30ec131694c34c22a045620315310326e00cc56e2986211b32d150b2f7)))
(br 157
(br 158
(k 5 8 0xea19085462418dea7070a7b3b7150561d0b1d9065c4c18a8c4c1300c0a76311d4f)
(br 200
(k 7 14 0x610041444dac2d0b1f39701f3150a43e6422606d340f934842a268206c4d3c4711e4c47190543b82d842b0a1ba2c32b21e416ba4d8a2327f302c3d4ac268c8b908fa8618506564be45d1592b3615cb83e61ea0562cbdc7e4b49513421a71e66d8492620e188641651c646c0fd951743202c4d17195b08633bba205ac28e49904659c04226626b951f30f)
(br 207
(br 155
(k 5 7 0x10c1600d0cb25ee248b8e5029b872053ca1807131eedc5a1656098f2824f23)
(br 123
(k 6 10 0xe819083c10c0c854c01d68219b070b310c46e4d411640600cfe40e2e26d64068e1b80e2e07ccdd1e0c219087a8865ee5a00203d92b11c3c0a374f)
(k 7 13 0x430287e95846cb32f1d361ca6e2c10e7ce69e0cbfa502cd10b69cd15393e4cde9b0300837afe899065af207eb64aa0bce144aba3387a91c2da6cc404c2a0918c8380307b49e3818383bd101c1ae97e071720c172b90c64094c60d7564dd15c0746a8cbf8321031c95878028fd51c5317030c80e0489e5a5909e428653035d49)))
(br 221
(br 126
(k 4 7 0x6cad16314b91805c46423fb035361)
(br 117
(k 6 9 0x5294a561501fb41154b1ae5c00caedc2c01fa3a391503026312b0f01f3136b043231d3b974f03e6622082323c1988e8dc9e0b61)
(k 7 12 0xf72e1081d214f2dc2c2606026569e1e0bb4a710ac832124936eb6129030622f72b2e878dd0f9cb83c130c22a21ad124232163184ac4ab7e83d0c0e347114e2a2b0c53cc21ebfa3e038a998819181721023210307a981f2d37610f1)))
(k 4 6 0x8e7900ca4530bcf871259b8849f97cfb)))))
(br 159
(br 132
(k 7 13 0x25964921690815d68a83e0521810354473084342c5a8381f3dd2347e22f1070f31062a20c56d4072124adc482d158ad1b810b90802ee0b86828958a9b20d0fd83c55c4c0302829258d9021337c8f63e6062aa60181fb7b07c1a062a06ab85821ad07cb6832d13e0e8990c081aa29f22429dc162bac834070fe6074a4a8054b26b7ca760c8463069dc7b4f49ef)
(k 7 12 0x778d8262d3b14c9a5b8322f995c7f4b645622e065625b1701e23a1c832258fda6c881907891b08303068642322b1032064e762a0753c0dc2e065bb70ec1d1b4fd90771d3a8da082843598863b2606888220c9672606888d80e0c868182a0d5b2d0b))
(br 167
(br 115
(k 5 10 0x1d81763310686286108541543911380a093706c1710c1af25aa607c816f9314f)
(br 107
(k 7 12 0x6d0415899883a2d07c4252ee9886c0e8281d056f93b4f0b65bc68f8141a160a4160e0641c420f103d4220b2fc5b2d21bfb80a42be68e109be7f710d69ba1e21c98cad17ba1af9a94ec1902881050f918160dc3c4b40f10f8898ede60e445b0383e34a52f38b6014843f407ebc842160e8e058192d0843226f3066f8320c8b6f306a5ad0b486be6764e0ec82264fb1)
(br 103
(br 195
(k 6 12 0x9a36823a834568b312305a1a188b6fc0d1b0b09a0a314fbb394b62d6fdfce440b03d414ea22c14a40158c9eeb3a4e0789d45d988ec4f3fb33df8623b1f3ef)
(k 7 11 0x91388b6710d08ea62d2182749cc44e86b7b892a0a560e93c470493ac62c3f45b388b6710d1c40263a6ca4ac795116c7f3711c4ac5b38868799369516e9c058b02e8c274896de44c4ad3862118b9020b1673060253d45b1909a9ea1fd87ea38f2a202c3fb0916e0c8c3cc2b8ad1c9b0f5388986f0f98982b230f3ef0121f33107f26f17889bc81e6130b2707))
(k 5 9 0x5a4f13cbcc4f1f07141938512b0fcf7989043ad28c9a52704e455c644fb1))))
(k 3 5 0xd9ba4f714901)))))))
(br 188
(br 163
(br 170
(k 6 9 0x4c093500c5c0ba6807136f14b5896078c86a29328836e846425226ba620d45416b0998076f01cd5746f1aaf8d8873582242c201c1a0d908c87836be970b)
(br 66
(br 116
(k 6 9 0x95213105921317486302e64080a2f310c98815900b0642629601a39cd151928d9f7572c992458feefcfdc61062136f9592f11b)
(br 84
(k 6 9 0x62e927049ec06c54445c1882a31ad0c584854c459885c1c958a95c4c0d0d81bd20b33eaa2c8fdc84590912a0e1084ed98807311765)
(br 76
(k 7 12 0x7486c0d1e421e90502a1a45ba4368d5fa8416b42567cf21b0513dc54234bc45f4fb810f893bb42c2a60a6661677432562a748e905810c9183655aa68105791cfa43642260681a84f489f2f51b0565)
(br 52
(k 7 11 0x64ac366f4b242068624208a2c335a0147c312160b0918b20f97c72194593844554c128642c534f706187530bd1f532709d216e92842dfd1f09316505457dd14c5632298b225ad2113)
(br 132
(k 7 12 0x651065642c959082aace056412c4b4fb810cac9182ec0ab9ba191c958a8128a96604844c4b054ac2cdb1bb1a0a408d80d9083c7c0f0b2b2585f0bf02bd291a8f8565902a9c942594590e43207c3c72de7315006951f2108c596501f2883e47221ae4ae8e45426af47c86b40fcaa3e40510842731a026553dc655f6153)
(k 5 8 0x5cac4ca61840e052b0654c2c09f48de259854c2c7d465015e4190b2f5))))))
(br 209
(br 123
(k 6 11 0xa20592882653728c122e155468a0da784da1530b596040887992a364b0a62d26a093d46e609211cc8e6a89f0a0fb95dd19546370d8444d1713a2a1885d02ca37082721f323531f)
(br 243
(k 6 12 0x4a888beb6390380ebb029e95f9d6f03cdd252ad9b63ff07985e23fb2fea956c4aa7d93fa42379bb13eade4fa93c4f6fdc9910e4f6950fb7312e1648eed23d23109)
(br 63
(k 7 11 0x1e322a4a9081a0f884e48c1883574dd394f0629e2943444950e51c223601c4c49a308a9c48363dc39cc535b198ca296e9c81cc18d8cc832c988223709bcaea5e44731cd3473393787d90610ce9944eada28739de90c6a3210b5f)
(k 7 11 0x2797f43e2d868160c8446e2944c5cb43ff26c08d83e5132834721685b9902216e81d2c312ed23d21204dac328102d02366ea59d2310902c5f1f0c8274557d36040a85a046c814b123d23109dff6ff))))
(br 157
(k 7 13 0x1e078e920d1dfa9b7923065fa346ce60f989a1351b7819593502c5729c3c8838079ac0321bb07dd3a5190a9b78b2bb1aa44958102a1e3ebfd2b4860ce6522943c9e149bc5a07a9c488d09e1e60b4a730fb0e41f60f0e41e2d8328c3f95689a99ce4774530b4a21a8b54d8407c18a253310a4e6d61b07d4229a7b8731510968ba69420d8f86b61730b11)
(br 53
(br 274
(k 7 11 0x9e0d9b81a1ac27a4bf418a5826371bb306296a20697c0e4fa81c56de3599a10b7dbaa7d229988480a790842707d9ae54726296be60382605268dc6ca31b85aa14f204a226966684afd85611146961bb30f24f18a5a890216bc813d20443cc9609313ac5a411b53ad)
(k 7 11 0x70d85a0b84869ce560062a0d408ac6c376684421268426e2e12034560927034440e96bf62f85dbf4a81c843917c3413df81c8456de194349d2ff81c84241fd84ed61a4e90a5af980601c3cc12038e52e954b210e4390f301d2e394b00c6c541b0951b3fb2f30e436096b00c4a4205c2436321a4b8340e0f2bad))
(k 7 11 0x6177134542632928c2bf048bf06308d8f80a85e0809e90da686561024344b152506c9706ed79c0ae083609250f22cae155f1f0cac203a5c6118af8ac0a7d8328494fa4a10544ca102e2a26df6328fd4803a139ba4369e7f60e6170da680dd687858a9ce0314c3c34644f70b9e44eb992e13d213dd4c4f0bcdb227026228dbc63530b21))))))
(br 151
(br 190
(k 6 10 0x161bf4f60e660482c9d3113c6c4b04812620a8d8913dad4c6bec7f408c86fccc39245474a778a63e4390838fc81832064f6b55fb988fe9aa29bd998620d9fd812530d8f85331191f935)
(br 109
(br 98
(k 6 9 0x14b083a0b07330174605466633a6a14ab73e4e9489d1fb2748757a41ac88ec52528a5fecb607c7e4131d0e452ff76a518428fb0868c740d1fd0fd03)
(k 7 10 0x7409826ba3f22e0622c0e5266eaa7fa4e900f0266e602c260e35697a4910311983253513c1087e51f7221fd0fd13d0f6a063630a1d4273062164d070165b3d83cb812439becfec8737d8fd84d0999c09a88bad08b8521090b6d6210d034b))
(br 145
(k 6 9 0x4b03b734d068a8ca07c7f441c08349454d40c4bc425061788d8ca329fd8391fd72a7486fc048b81276298644262f60a82a3faa30fd03)
(br 199
(k 7 12 0x1b9942431748e99f098eb98730561c3c13031b00b14818aa131b9461fa6a03c1a9806e318849d23a67c263ae60af0e1e031b2f70dce60447c54c059d84c0f3d836099f06e243e6a401a0c36ae0b06a2a225a3117)
(br 82
(k 7 10 0x1aa59b2a674866e64b1254e9409a5824d953bd0aedb1303f214f4ab8480b6502c73336f670d444b433b08a61609098f6890137a536f0f9122ef7b1cc3e2de044cc06d697527480c92653102a06ab898350ff00f1dd2ce7484812130de8409128cab2374ba90449265319f)
(k 7 11 0x2c655180a92968583ab1d082c7505969bd9831770a8ae266ea053c2d0681262ca25858e896274546ee6a21023e0d1302219910c6743c06aa80b0d0f652491609a09ba989d0d00ab285d980ab2c3812f63a4a0e946814f05892a6aa0061633152b89809e914296328e6325b6616a883e1953370f3))))))
(br 145
(br 159
(br 132
(k 7 11 0xb6832d2581aa20b4ac2d21810563a0852c442d24803ad2128a053d340b835dc01e042542ee958355c37f8963f6ae0147403c0b7544ac54398be46f2db32b42f1071d1dcb20fdab8b908982b6d8e8590a4574a3a12ca102038e8980e0a424eb6dd600cac4c83111514a9d096553)
(k 7 12 0xb641818cc4f70cc41819589829061f16c0a41998fd8225b24c0cfee840509a22055b2750606088144d1df6432665b0ff17244e641818860069b064b0075a834391095cc190f9868a86e4f0860627caec99414ec190640c0a124074d3307c034d218a84fdd051fd0d41cd3c823a1715251b))
(br 167
(br 103
(br 93
(k 4 8 0x9eefa5038a32b8305c24861b)
(br 63
(k 5 8 0x95219593a1a1fa14b94277904e8e0c3119efc314f0dd289a6f1487cc792707)
(k 7 11 0x4909c554c866c959068507e44d1da50920d0a72d28f8cecd11cac120c426a672968fcb44861a03f474472d0f981f3313cf78627927070d905039a21a5606968f29318a183a038b8489e1f34e85c3789bc86c40d989b9a168b829c703626bfa3aff606abd7edfd85a048e891d9170244d0247c7f4a506ce8963e6620b49c6e3260c2703b789bc80d4314a3faa3093b5f3)))
(k 7 9 0x9e43688865e60b8f80e1de0e26ae65191341cb290c7c0d0f8c8431f26ee89e7f6920f3220e218ac03c38798f3063e09c1c1b0d190762613e441c0987ccec9cfec0ec7cc43a9bc93837d0e1fa863f23991dd15))
(k 6 11 0x4d2999c419d939a885215fddba086b2feedd1504c3e6a310c26c1d69d5fddba431204de44d21a4c890e3571c8731102ae12d3c9f673831b153507)))
(br 190
(k 6 10 0x8435972440a960d8434e93486440dc68fedbb420580b21cd0ac362e0d44ccea63e25c7c7f606d225242dd05031342609a9827261b12ca64899cb42c613107)
(br 109
(k 7 10 0x10c1fcc18872b1248a940e061a92c3503151a2d633b45061b2128c6a910de144ad18ef22420e1094a0fb95277440c8b3981c488fd89ee42ce96c22441c1f303f3220f061851c0e8282c260ea6098351307088b2a14f4307b91074b97)
(br 181
(k 7 11 0x359a2e9213a421a0d64d65c9103edbc362914c6e13029a8192a35488a6053da540c5fc480a7b398e69fa72e89aa4564bf0f8a44841c4d27c2f753a9007229d2d0414d4fd1c80b9f065350c0313f5840719536f08dbb1a8fe9e46c95730f)
(br 91
(br 217
(k 6 8 0x43b0a59bb2e14a84d90fc8f83f322061acde0f9a78531b1209f2e611f91bd7e1f3d91949221559107)
(k 7 13 0x5830f278e96fb0fa341fd878e60d85c6375aaa34187c48296ea449dbb0f3765c91034f525cc2e31ba1f123f24a8e69648cbc787341a5b940307ee873c7670fb0bfa3b12c4b7f991111d2910f05fd02b7dda440ca4014721f761074a0a1f601c8ee8913b01f61f06ce0d6920de4c484d03e70a4d5fd14c181ede4b91071f5))
(k 7 11 0x10621cb8dd83259ba06078ca5c540782a065212c7ec3ece07ec3c063a0150ccea22a42c45844303539030386b2e2a01f9b3289b8141c0f9b81b087983aa100fbdd338a89896533107315148989183398321fee9672d07710ec8452c670c8454c970e8a69eea10a64227522491a116131007210a8992e222441c0761672d0f317))))))))
(br 116
(br 176
(k 7 11 0x1989313197265b8f66116453ba108a86379a7496742116cc4e8c1698f43660ba2a5a1242aa7a1431ed37360406cf8dc4087c89800da88d7fa48b0dee3ee5a24cb4dc379bc64c0554e22b7bf8c9e482ea58188abe3ea267617985d331772774450fb837cb932da151)
(br 192
(br 151
(k 7 10 0x31891404310624a26963077c9a498443d4e52f70062aba5a1880d4beb046221081962771098d686e97b97645ca5a3a228263608c84272211874553b854468411043226207aa2b9c09d2a518c020645a3)
(br 169
(k 7 11 0xc76c7721a381539968864b8ad095806460f8fec4302a868e23a13751e688a310c461cb7306e5a13e9043b20a9892e260a5a84711a181e872b3fb086610af682a565b42a20147cd1631004868e0860a1597231d)
(br 145
(k 6 10 0x1982049444d52c04340bfa928a888f6810143e10c082aa23fa28929887805014746c025f8a9492088863a25a88a80a10c742637156f991728024b668ddd951a303)
(k 7 13 0x16e1cc3fb6625ea0ac7cb4dba11110c430f50865ea4d0aa9ea5a2ad09592e479a24c4c10dbec47439a6e09b368c74ec8866201f96e6e92d086df62dd0c2a5623a103c0290cb89a892e30cf8210100c6c10b08051f397434700c4397231d))))
(k 7 12 0x10cd34f310c432f50f903cbd5f1310cd334ed47ea029fe03486022181b3e0797c4e0cb40043d74bede092274bceb5dc04550f81e873d84e4469698382f369bb80826365a308155d07431d174cd550beaa5d07802b303e746907acd6c881e3e085a41e0a0ac8407430f901a43cc86550f0601db004214a8380dae8a8843c015f1381)))
(br 204
(br 176
(k 7 12 0xd82a2e72a74dc17650640d0ab28061bcd1945c2c0ba283781908322a163a8150bb30bb299876408b8726e65032655d194bdd9a469945c2d7c114064215171b8cd19228588b22aacf882e5f02b7ac12185f5ae5d985c980a97f2c2b2f977ac2c3f353166ed1507c25a7084331f5f61068bb29682999f48a14d17cdc2d531b41)
(br 184
(k 7 11 0x3a3709ef26d607c54b13d2194fcc9ab3034b099812815d0ab28e83aa636084827e217c74a6124a8fcc9c32474a6122f80b5fbb8d1b0df29691a42c4b02c9a0e67a262074dfa2176d31a3606cfccdc1b863667e610c54215690c14d1311d6506c3117d0b1bd6a325c32e88fc7ac4f66588ac5f0f8bcd622a311d0bb7)
(br 192
(k 7 10 0x161e074fc465090163e64e0614cca1266049ac160080c3acabe0487d409139b80540c764c2c1702c47151d650bee6f1d02c0aca1092eca12660a8123ea13b580d570a8582e058eb2afdb82e078540347008e803274d054151d138585305398128eb081f61530933003750f8067e2270bb283a270b5f31)
(k 6 11 0x16b0e2a0107004160da6802a61e02492e20271c1c6f194243cccb5041c3a9804fc42d0594f6c740076d4d041ca560c024ed200809810b8023f11ec245e2271d655f))))
(br 132
(br 184
(br 151
(k 7 10 0xaa231cc83df6907dc8353048ca7b351bcb6039199c384a1c4960c9227cd71fa0593dc3eac91f70362594043a4fc624330092c9f0ba98fb83ee83034ca02026de3ee7b4b1f50ea3ee7b00b8fd230aaff87fce808b6477241d0a8981a06a3f1f215329fba98024eb9d0665690b1b)
(br 163
(br 129
(k 5 9 0xd0448ac2886744b8729194a60f8584cbb0fbc69233ee0bb5ee8630e859ba835327)
(br 149
(k 5 8 0xdac8360d2306c840d07cc854c230b0711144c7d8bdc8d1f50371a449121e6df27c965)
(k 7 11 0x2e0bb286a71531bb5a1f27471190f868a61b210b0340dc09082ed90425f2172b1301f32b152749dd91c444854c0c87dba2a0386c842c3fc352fb922356f14a36d18d01a224189c48fa8b70b944ac29164acdd024855c4c0f8eb281159075954c42838e2072101c4e1a17920256607459089d135916464010231fabfe00634fe487076133)))
(k 6 11 0x490430bee9c586546eb89946aba68813122e822ca92109222107f87d48c00d3cf81208c1e78e4f826ec452c017104a95f2c8c792bc7076133)))
(br 192
(br 151
(br 236
(k 6 8 0x1180263006c5140f1258249407c38736501019f882f7533ac8112888b801252308a9653155ff05ca6138b)
(br 220
(k 6 10 0x10fa666f690212a2cb23a530110f871ccd45407c759524bdc6501f1d651fd004957400b98027e2438ab3e0189902136f9910021a3fa2586c13012523)
(k 7 10 0x4928e85d94230ca222ea619404a6178801b51f71113a7b82e0aa982c4fc094c4380dba222eca7ea24854230ab7a83a51cb04c010d034365304a7a8fe82a65059281ea00444922e8a16a3ee00aed6a7e2222594c3a3fa00d650111254f71f5)))
(br 157
(k 7 11 0x8320c977604d3886476f057131cc96ca53590ae7ea44ca95878860b8863aca92046a60a73102ca4380d0d162688621530f13987c4448894749a1080c2e3421c94748fb2283dc8743530961)
(k 7 11 0x153294e3415131ccbfe238d8c8780a7121c2e0b07cd4d8654352052c0b0f882b6a0987c41fb920d92407ea452c5de48d908fe81a1089bc87cc0c21015dc77069cc44008fe896340f888567f5014544f8f81694743f307e92c5d940d8030f83724fc644e6160ae3a17054592b1fd004972435db130f5d)))
(br 152
(br 102
(k 6 8 0xdee7b65b94e7ea21a986c440547c1a0611855a49c06c54151f1744e1ad20a64215131383c48f66f01e3e071cf6c743495e940f34b988807210e6035d1513c9)
(k 7 10 0xa86466199741c028e8cc0a8e8b60c021b69102148cdbc0cd30f0a4292c87d84a007022a2139910043712d3920a83e4f3166848c430ba7e322611d08c5381a1888dd0745a1be0c3fc840c1d1185a3915692709d5e8ab4811613301487d80e3e22ad2bb12658c3763bd75bc7581e24f7110661e226060850421136939003d921218035d151dc953))
(br 151
(k 7 10 0x69210ea46021661d1b18c1a02460d8a898839d43902130843406ce8f9187b41c381f0f079943073a0999a3a2c888d8aa982d5687c011706a3e0d531113f29ee009f98850e4e02227018f109f24740088a4c16cfc82f72d3f3533249d2f11d0965)
(br 163
(k 7 12 0x656f8cb0e508fc6743905d13a19d177448fd1f887f22e9f8c3a9b78260b05e69301d444ccb0204e75bc0b9081d1505c071d211304e9109c1c7594110b2d05d15874e80798ac3a747ed4e0c951c8e2951cb09240432474fc4538d14c1f0e82e5438a993e16ba222ea548e01131b)
(k 7 12 0xe905b0ca8922d85723062751cb52b1b0540175a2a368e17190f00f3870d924020e4e9bc9d830080129b280e3268eeea89d83274256c954e90ba224808798010ff27f240700644bf152a7a8fea7432c083e070b251b0f5d2354a132543cc1232a4812533453a41ca9587801d50241c9d1ac43aa04b886bd5005c72eec07b1c448209474875309a71049d096f6133))))))
(br 176
(br 169
(k 6 9 0x33490be66218191f1c489d83c5f0f502e0607a9daf982a07a38c2491700c1e5777d60981e8e28402a2560781c5e9ce300e1ea2b3355)
(k 7 13 0x842c0f8181c074fd157282a0ca361e164a0b88e2b2885e4ce94104a910f245240eca522064887e38919312505bf2c9103edc60c9a8a924238fd86e531f61eb061911a8912171030249fa2511daadd910f1bc91193283d380e26a4811254887aa9980b298c8f60611032b785d994cfc4058640722e59f0164aba04d44910d5154c030b0f55f))
(br 145
(k 5 8 0x13031542ecd0b084660b06c6a3900d0c547f4112484b171502e22164ae5)
(k 7 12 0xca0196b498b9b99424244840c190f2246a91971302c1a8fe887221e60d43c0f104a440d1c01a5cc22e01a681517530f51108a1203c64fc44b8485e24e0cdca29091552e263ea05d9a067e2560138e060f036090306c3d3d49ee4b82a0b0f19470244e871487ae980b1902ab791111943fa5328cf803531da16227e26694465110f55f))))))))
(br 115
(br 151
(br 188
(br 116
(k 6 9 0x686d03417781a150f082ba2e8681d032e919286d0d1c88177615515c3106da40d035d210e9b32d073259cb58eaa2cda137)
(br 92
(k 7 11 0xa328c21510f90031d3d10e7a2200d74fcfcc1e88a8c109c856ba3af61583e7e118ea8c4399876331ec6872d6222e34801978ae8baf63a748035d25170035d3d8e8ba2e1a12518aa0ad841b391f0f6730a15868eb28552505587610ac098725066158c0368505ec873e87e06a08ba3ff097b0353)
(br 98
(k 7 9 0xf42a3099d091e519087c44d33170376342812a31739e90340d1b072118477a8f5336106d0a0806019c882673319c03091708a03090cc067e36018cc4a3ba29d810a0874e43933e92d)
(br 110
(k 6 9 0x3a436748959a120e7368419c28410f47ce4e935b0d981e848de682567048ba7b8660d867d2721ff284d6e9510cc72018cd9c2109172d)
(k 7 10 0x81167474210f48332b0061b462e2ce8c77598e8a3256b74a081d27049ac093b7480fb3825145cb415088067e164445c2e95a88420d5eddc74c43396a8c3a434b45c3ac369c2a8507bd21b4102a8e17085a4b41b0373e3e438f4570a12e1c192127311d65)))))
(br 196
(br 132
(k 6 11 0x2ebd8067ee3a1706818d744a420dcd1665b02018b5443f70552d770cc867c12918552d7717485ec753c031dc03211d0031506aea883e3f302103008fb80313da1d174d)
(br 92
(k 7 10 0x308354c74251045d8500d4e4a3a07f876a72517006f600dd574343f3052071a3b5309174530127e7da29c65163a2aadcbd6341eddad4aa198954e557b08a021b1d5de06bb7e00d4609452a91eef5d079df0803539c8ef08a2c5ca41c81845819cadbd8ea770f16c1f3188c6375035d4d)
(br 116
(k 5 7 0x19689a4996b5822e68488a15b70745d939f3b3345a1d1b)
(br 84
(k 7 11 0x43ee5b08496149bc190f11f74981833bf0387f8b8451705c7dc171de2e3efc20182e3eaa6761bc45c820ea01b0c98b9b8129f1115054c6c5100933190de2ed09031714401f68ba685be68d8390305464094517e16b)
(k 6 11 0x740975ad43a04afadf81a06b9c3e8a762fc20a51c1e0840d740c606ba42dee07dce4035d114221fe2e0a25f63480c5ce5ad345f8bd5c24d6b037e12fac685d090dc155f5e1bf1b41)))))
(br 176
(br 116
(k 4 5 0x1ff15471849a3a544b5140b4dce4216103)
(k 7 11 0x557088e0337c7a11744a07595c36e14d15ecec1d1b88a3906a98ca22a0f08d85507cf8dfa42689a00f08cc3fc5c6f0347d43d8fc47d784e1653b01f851d068dc019cf08d8068e8dca10cc023a0a91737846c4f8eb843937e9410841bf485d94108cb6e9f1ba38551f5066c2ca2f1f610784068bb2a285674a09d21765252dbf))
(br 184
(k 7 12 0xa6a31908834df981d54090fa88cccb71a46af636e98d29c66e94d0740e82554ac460dae9d9d20741a27f93ef85946c3502eca7a28c5ccc1142fc31a376e02442b5344091b552907a8a328cc3819529e81236badb7e0b8345ac1803760552211b4c1c48020f60cc70e3ee7b4d05c231b427d9bcfdc4f92bf1f0027223851d6531)
(br 192
(br 116
(k 7 11 0x102a1334246e989788fe8ba8a0c5060681a8843024aa303a07c7cae81a152506c6615074c55409144b4736fb062121b005bed1c0d0a8c574867c006a2621a01a8aba420ff8adb84d1684a55a1811742312c7f4bc40312c663eabf91128e80903a37b)
(br 132
(k 6 11 0x5c1a00f9db27b8f8882deb088b8460854e3e0fc28538f8c88e3ee44ad11855211f1fd066211f251d652040fc08889c771d4d)
(k 7 14 0x4a38ca0f5b709e7cdf214c2514299ac2494e1088254d28b340c9ef0d187a129be5ec19b71d08424090240e9e98c127e71e26f9c701b0f3861d1c0f2f706ce10e84aed3a5c110343f108bdadc743d8694c2555b46b1af841d13b282a518fa84ed600e8c120cc07460a8e8fa812d7c20e89d96dc1f8d1825262dc3317096b384e11d656dbf)))
(k 6 9 0xba128345c1384a57063bac40ba29de1cf4771de7c2e029a438043ee1a76c7710cfc19640d82475ed3c13dc7c4411170364242c68445e2271d65))))))
(br 163
(br 196
(br 116
(k 6 9 0x84a40c61332d0729a2d6b17e3a03ce4335d4d6d0dc0d5d074e46c19ae80d0f05b9a2ea8833211d5f53f703a07d8c8466ba2d87ed833219f31)
(br 120
(k 7 11 0x1926b1dd6a03aae98ee11330f631070cc82224f80c48016d271b42d81a5c464dbe8b8310f98282f3e1894809c803c7189c236029dc7302836ef924221462bf03b681131172246ccc013e822b717188b6371eba0b9040303ccdb4013161)
(k 7 12 0x620667a7e71a01efa0a00a837e47c68683eee3a0c494ee1092c345c1703e7e6104652a1ada0688c2ea25622a2a8695a8c1c33006ba05bf469461f5b9045a8a169048441254f247aeb68680f0836358e2360ddbdf8a21dccc12d0b2612422e5a6e0a5951d388d8364b0de1fe1b3300921032dc68330186c040d7712a33018e84dfb6845009dc6c09172d53)))
(br 184
(br 132
(k 6 9 0x5906804f0eae7a15d0656ba220680a685d1d00ff97c9f8881558fb1d01f231d2b01061c91d1165)
(br 204
(k 6 10 0x3a4956d1d2613a5f66c4e123586c170ddb8321747cf7c096b114a3972a99889b51be951f3553d0db6808de6b0128d1b74a08376e07c64135041266ba147c2ca51a444f067a956d07)
(k 7 10 0x886f09025fc4048c99409114f78d06d1604a28072aae8f445341b06e95d246934a4308354c0d99873333d2ea68880798fbc49ac096f1c312ffa0ea8c1a6129b86341dd04f46d5d4d079b)))
(br 152
(k 6 10 0x1054742310615341138214f70cd1650a0a9d18a62701ea0d08611d4f7530507a821aee119b)
(br 188
(br 116
(k 7 11 0x3686382148c5d392668ddac18ae9081a4a8e57ec3710d68396b199586e2109831ba7210b081996c99b4396b5b072aa0b57484c4394a8dfa5cc2d01c5e681a10e5b45b6b084c52c3709a0edd5d0dc37dd391b)
(br 146
(k 6 8 0xae6620ccc07ec38669eeae7a1083682ba106667a0dae862109e84b68c2170cc82361841b2a836d53)
(br 171
(k 7 11 0x10e1f05acaae0d9cc8e5b06ccc643b9495c363d82a8fcc8998572715c1fa7b916b10c39e848a24ae354649833876d09aee091b4110e12a34489c8574291048c19b2c489c74834c2a608557840d02a09b68c05068c2a6ee12d4c4b6d0995)
(br 101
(k 7 10 0x2da986b68e91d268c2a69f6820e87a9a4aa9c684f73d0e80a0d530f5368c35ec86417e90a41410ec8641a8fcf4914b4450cb68484116d08255be7a839227b8b487a4376b1427a5d3e86b05956d27)
(k 7 10 0x39050c4db820e414393703c6f8392034142e376b0640322df4e43957213341087e7a4daa64e14e8417564af227d1b0e6731612d4e577403499b4394af48da9ea4a93d7041c93515ac138af7e77e8b2129)))))
(k 5 7 0x360d55cf4440d0101d1f0101eaa8fc088b28874f9681a021b4f)))))
(br 145
(br 184
(br 132
(k 6 9 0x3f32c86af63a0046a1fadf1705677071a8ae1f47c836a41ee81fc1c482e3eee2029a158d41703e67e23a020e82e81331165)
(k 7 13 0x23a3726958ca038d42522808da09c206c0534268da09f84d278817e1269583853790da082e1b209acd8220a506020cc37766f7d0f46635078d004220e849d80e8b0886a2b20a2a68660cc37c202709d883014d3f11a1de8d341c106441cd66c22c744d41135dc12350723446da8c80e711f301bf6d))
(br 193
(br 196
(br 195
(k 6 10 0x881c3c4f104076d2301ec63e8ea9e11bb01e12520483908120b87ccf2561a00a9ada234242236795303)
(br 129
(k 5 10 0x52c7bb02b691a7653a6d923610d4e9a5311063761b4f03)
(k 7 13 0x3c7a07db40f3b09ada06069e9e417312b01a03f0802034d6d16c7a7679022013ba68029e637a0a4e2060b49a06310f1b052a7235bcbf26e3b689a8d1b3c8790706cf20736005b4763e602d1b090338404643da798a7989a31df41e0fd9bc4dc70333958172d224c426b69e462821b5368c0401a68883f7314f51)))
(br 188
(k 7 13 0xea5942bfb8218fc88d7ec3e2839107c7741c0b8dd0ea533837bf2705cf2509e504875289db68c1c298b8dcf63682e2321a68392f9afc9354c7f40bb6d1848861ee44c47b6d4f030a42923a790e7a00c9ee1a10b80957c81b6885870198839a8621e9fb837442431fd51818486e9e7213c125207a50f)
(k 7 10 0xa63b00f3438080f81a6888223952849db69461b9d9b53c0fe8022047c45940d889dd340310a79d887011a8122887c9ecbc40920a3c53f4f21f3893121c1e3521c04ce04803096d18812050249e0621c05a2629ea0493cbc4ec2791077273b1f3bf)))
(br 103
(br 116
(k 6 9 0xccb43e809a5034513454ec4d0fe854713340d146c28a68069b5f81bb60690dec75b427d8a5a3a6c98e041fbe87dadd101e1ccccd03fc52d218e83656c1f3e411f810331)
(br 161
(k 6 8 0x6c7602409553b6d06c3887987b0e777e209341a385041426b249c26d3bea7981b4127f85a3726d3d687941513f)
(br 101
(k 6 11 0x4899e1c3114c241b4d1340b220e0f9b88e76887cc53d9050f89aeafa6606df4316fd0192d9fbd99c540fd5afa1f3331d8f49b1f99c6e943c4db1)
(k 7 16 0xf2419b368ced1438f61711236070c744fd360db38781b09a360da798191ba506ce69c435b14e5a6d43a94ec0708e72a55fb11ac91b21a057cc071fb9b9107e6601c6227ea346cfd3cc0c9486d0f06a39c83e0da2ca40f4afa04b36a64e060b4ec176db109063030a5033b0ddb836827e9b3294c14a0612760643c862540c9c06a984703097d3f0761b0f9b6d11))))
(br 157
(br 196
(br 179
(br 188
(k 5 7 0x1fb83cc833b8a89a26b6922a3e17fb1bc9bba0e1f3)
(k 7 14 0x784b9c15218f83e6ee01294070536d071f90ea830a7f22bc88ae1e1683e63d60283e2ea1341d225901d4a07061341d5e9f1c052b8070603c4ff716572460f2c48a1f5dd83b09188b2ea086da3b188481e6021ba7bfb95c03b68ec093171215ba0f0ee1eaa37507cd4ae23a90d5e9c18ee9d49107881dfec030a6dab10f507ce8c5319710c46e18a7abe59c231eb6f))
(k 6 11 0x90521b7d4a0243e1e9e1ba1e3689e620fa22194ceb07ee6cde21d183886120f90d3c0e441f33743c017131c31135bf5440f8988799bb4a268a83c48368188a03c24fb1))
(br 188
(k 7 13 0x10e136345326a08837d44823e1269c22699475b4631a2854c6de126a0958a6930b9e4823289a86db460e26829530b46f278e268b4ee76ce21906fa1b454ee43070da9a4353110ac3a1f168e6624f8ee1f29a2b8ab022843cf78a450060fa1a3434f)
(k 7 12 0x1d1c51aa7a3010369a223b849d86525082a68a049d96802368484d50a093f465250ca5a414567bf1cc1222a18a116e3c981dc5228d8da268fe806369420687462194a121f05a724326be94ae28a769e21c5c4188a687b430fe8e28a9e0047422ca7910c4088b2821c088a68067b0fe8517d454f3b31)))
(br 76
(br 220
(k 7 12 0xfd360614c0c4fc707b220f074a60737421a2013d01df80253b1c0d3404944a60736da0e9344a4508e07910554a1e0493c0e6cbf169c29a0fcc53538edf8b49a061c43cc04fc6c77128126a010ee231d13d44fcc45379)
(k 7 14 0x2a6a01045351b06d3d9c4f16c1f70a6beb1a159154f7e01c8d4e454d0314c7082b1d2c7857d40efc288740d371db4591340a92a7818a21dc3cd3c04c416dbcdc4468493d3cc051511afa91a51f408d28569c27835d43cc3c7d14cfdc710f3011b3f1f46d04dbb151b0f0123f627e0e844387ecac9e2984b6875236950e120ea78d81cd89b5379))
(br 196
(k 6 12 0xa8ec7a135dcc43c4fb1036310e27d1b18bfa8a74a39090e4a6138c443b74d110a29a669453cc5a0a8ea7818050d0342d4518a799be6f9fb8321118879d680e790280d4f315101)
(k 7 11 0x24d40227b380e03818ee07359b0c5e41b9d8073613e6ccf8a0edb49e13474c47f44f00db68c117907f41b6709ee2d1b024c66cf29e29f213c3c6a09f42bee1b670442d054753c4f0f044d4450c40d45ad07fe1c04ecf27e21347f4430486204b6803434f1fd024224f45519d8154f670122186d3c0c7d0780cd66c6d7947)))))))
(br 125
(br 114
(k 6 10 0xf968b97e209f8d83e38a143fde167bd540b554ff4c6d3294e8c1c1f8ec416d5302e5a62b6a2848713b08a765a0463f27f27106d9c1f0147e40503389ddf83c8788820a8a533f01)
(k 6 9 0x31401c3f45c950a28c7ddc05017612b670f4360e0b41f3907416fc1722474c40594671de6c10a12420bbb969f9b8772d02b0541024b46c05168b856074ac3f1d84928252b856d53))
(br 149
(br 116
(k 6 11 0x373b1549320ba98a23851d03e62587ca18d9435500f9cd95a195451a1db8126e7610d3d401a1d19159e84c50f98862185042a2c6668214351452d)
(br 196
(k 6 10 0x471d075dc090122e5a6e22c223a0917e3a8205c82125aa604245b72081e8c4b0061e205bb2a99cb1072b0faef1b0b8a6456d09e1)
(k 7 11 0x1464f703aa3010fcc44772991424ec08824ed1b1e1142429018947345672d0ca77518096e45914179335b68482b5b90474a609086ca0f1e1d91c41451d21b415308e708da08b5959efc7d08ace560290c4ff48860e5621bbb28c202a087485d3dd9cac437700ec24311539b)))
(br 123
(br 116
(k 6 10 0x36a84a13ea1c634f81c7c823c3c7cbb862218067e671cc0431c59f12e8a4303f49ba28e2890bb67b06c633e4ba1c3f46d9d8c5fcc3d4842388e9bc5a137)
(br 196
(k 7 10 0xc742c80c3d3401e11f421970434a06123e80c2107a6988d61b036a60df0df86de18d188da0f52fc83d35042b114240700c043b908091b038b851630b9ba3a7a877170267c771dc5c070f98361e26e8e06e0f3657061dd4c17e10f52d)
(br 188
(k 7 10 0x7ce348f5411e44fd47a082e709bc6958521f21873294107cae0f90db4831ea0b8ac656d20c7d1838a68f208ae3294dfcd1e4990fd2820dcec45172d2b03d42e8f085fcc65479fce8c22f4a0876172d776704b872515c861e1b474845927b9b45c0ae85040bc79ce777f34f75311)
(br 132
(k 6 9 0xc42771d00cee2e006342c859890863f2eed4e229a0445c12a34042258f960bd3c08253beb111d65)
(k 7 11 0x3d094651a381f4f707b43ad0f8e889b67b3a4ed6b17093b04f7971104f73b11379582202459118fb17004de56de61e40e26c388879c780b9b84805eb4171f65eb53b396946195b546021ad26da120241f3a300a462b4101065a30f9b683c786517539144a0d84547e94167bf)))))
(br 147
(br 196
(k 6 9 0x3eee04484974303d360eaabb88e188b8633f1207f7a682a01e10093bef208ee890028e2bef2d37)
(br 188
(k 7 13 0x1cf4451878dda39187039209948a43872bc88ae87ef0769a43776703e71210c7e46755910b2aa21caeab226ef7958a66509aaa8207c7e5b68c1c9f1b45c0ad541e3c3b90dba57910f03dcc0d85d54da2461d0a72435311)
(k 7 10 0x1941b4706c1f4321fbc448d044110f317043ef112b8f0240aa5677911ba1ea8a8ece5a008240b8ac040f1e05641658d194df22968e1e90da0a3b3df86e80c693e176385181551563c21c09d888018d088aa0b87ddc25b4110223e2d1708622012045b120b8aa568d8f1d6531)))
(br 116
(k 6 10 0x2b33d0854519465622a388ace3f4321c562899c7e8e2b6e142971f93743c968650943021d1555214ea1d58e84b32d37)
(br 161
(k 7 12 0x2f161232d183ccb82f4efa2276119963c018959cb46d2182e448eb29884a171c6c41714c4203d486f4218b194a7b60a8710456a3178eabe82e214b9c626fc078818310f171086c41b9fc8053b03d43c5e5f405893f)
(k 7 13 0x1f7e3f4712c1961d27220abe87cd8360ba2a3c398bc4738f181107021f78f44988360db181e5628db50e6c434f806520f3f02e0f9a2474c5943b074827e0b82e6d4290e44e736a62205c84a68f00629238fa88ad614c0d9cb42129adc936d478422396b3df897d30422e1090d1c1735969043e87a8438b476d033f09))))))))))
(br 109
(br 151
(br 188
(br 116
(k 6 11 0x21129640c74391a9160d030356fb0623a512f313eb4b010b986a96a2a313106729ac6066a1bd75129346e0ce868cac17684f69a0ff89c080e81ba4e403e309)
(br 92
(k 6 9 0x144f6259f9856e51712c36530370e9d1c908a629a05830eaa408032b0352d345d847301761531f206143981c841f550b19)
(br 76
(k 6 10 0x130938c66719842b04a6979812531fa104b9a66a7ba84ca4d1025fab32889b5829cfb55843730b8c27a4e30c8a137611b)
(br 132
(k 7 9 0x1586c4e3a07ecd40615b48582103304d48f330d23a1113c3a9896530425218da406a70e122743185838e672d24887c4e90b0584108cc1fa520e0606c262984c79a8c8036312c562885d8d8401c0d8c692b194d)
(br 52
(k 6 9 0x9b18265601826039583e07530b1915a96064aa42560593dc2585874ed942b37116166a83affa9ee3b50a9b083a1fd9ac5c6683f66b4b03457186a2538e7c13291ac4261d5e909)
(k 7 14 0x5f64218b38e0c6371b99c69601a06e9210e4cce51cc18263609857420706a5ab9461702e3604266350fac7a58df6212b0b00b7b1d6506656eb06656ce6e109a40b3645e3d4d841b0d60390818c2390d94ccc5c5315d96360e4de665304c6eb41b730b191743acd0840e908d8b61fd0fcb58b83703e308417719482e61d5e909))))))
(br 196
(br 92
(k 7 12 0x3902f343f3065ec747b972d8394ba6802bb004d672a58333972ddf081b8fb501dc2b65200d344d6107465ec5c30864a4f6aa15804170e644a50d005ceecc10063ed4755500d4f035b5d)
(br 116
(k 6 10 0x2c486fc741ff1313403136b00c02498480681a5822214340c84ab3e22899d8cd70809214f9ec76fce13b098d80d34ae81a261ff31)
(br 76
(k 7 10 0x184fcc262fc852f5cd0d129853da689bc2599440cd982bc35293136b16203a8874642ab089d01b084a98c6192e80765958e80189144bc60534c453003cd0905786fc0d0e9880971131b)
(k 7 10 0x2e6850f83329155c41c109c9163e10a2e02e62c406561486c06c60e16086b4296c806160e458d229071f5306f032100dec0b2a806427b536100e1ec0d854c2422d8c0c02009cc0ce1405c40e32018d325854c606427b614d))))
(br 132
(br 184
(k 7 12 0xfa2cce86d6a8b84c0412154048715406ec9105553012583012ea8b9aa22c7daa8089f1f9aa8846c0d8e8ab3e128d4fcc128fba245e1d940b89f1d599f886a6b0031a661f53f91f70fc57f120530ff9f3f127e346e740d9abdb080743c19bc6f419cc04ce5cc0e36d21ce74551b35026099f98263e3ee1ce0f2c17098833fdc2e5dd82e890db781b85b50119)
(br 192
(k 7 9 0x90300554031305c5500c4f2401bddf8258b808258bb081c7dc883a00a68243040614647f4009af348700a58011921d84cd143514c5140a6806814f39002723f1006443e0bd5d61d5309003eb530f16125)
(k 7 11 0x514119a7fc9fe0520e327d4ec082e90b4b78aa4ec183519c3b7835ad01c4c19aa8f8ca982e4f3540f1711a8c8ca1743955840414c7c263213aaa3a1132b08d85558838550fc59a8012503387256321decb507fce86621656109)))
(br 116
(k 7 11 0x15ba83401958078422f088b068951734221238d0e4a1c20d034b5d1d55471c58440d03219f0cc2a1988814c29c81801a59ca2898330b69606728f37b1c6158aa380086e8504a109954cc04dbc13cb2ad2a5a28708dd68ac370987f271aee5dd8813904c6e3e26abe8069c89e486f7ede468577e2949fe37828ffb50367)
(k 7 10 0x7480a8eb08dc22cef08d89f20787a4159b8aa37e11b6710242394865ce1550649abb1348419134865c0642d8458c6f0aac792665006c219438868c4e0e83a52872d575021b8fbf6d)))))
(br 157
(br 107
(br 116
(k 6 10 0x2b0fe045087d8cdc14a581467a10f8984b390a14b9b458e71bce7cb4d8dc08ea56060abae3)
(k 7 12 0x1dca72f59ca3a0aca61f51923898564b0a60e4b8f12f459c259c81b299fc8c84b0b29b08883f02d9cac223380eba0183e67d1a8a6160e322753360566e02a9b853dce1a11cc9f66b749ca4fb088da6821e73388e7206c7c0e32260ef1e0ee50de551b387a59efcbf01da91b4d19c3239133f41006428c9dc1dca0d864790f6fa7e9b61116d))
(br 123
(br 188
(k 7 13 0x1f21029bd210c40a370a5de4339c748634086f4a4bd0ca3fbd040e82cc49a7e05c6f0a4b17a3e42ee299e41f954856da2e0fc903ce0a0eb1e29bd0f90c868c1c4fd05e3c059da84e923f453dc82560322f1e25e8821e941776712c1b6a9286d3f30e944846327b946636d17084439112c31a1908384ae61612883311d8fc80e961060e623b215311)
(br 196
(k 7 11 0x3b9088b113b842e6070b02411094244a908047109cbbb3781df4c3e02077902c5fad4c01838426f134df4628cec9551828080cdd9ec843b7911cb146021088cbb682f58d0da422982df80e828124aa66218cfcd3e374d41)
(br 132
(k 7 10 0x440120844252984c48023294c44253354c24ec89029e4410100b532100494444e8844a3a53091041d208087e6258b8964a4a8648444129d84dde583d8880494298882409bb1701607c041f1104dd8b9d81d88a9bcf581d208089d89096f)
(k 6 9 0x1038d8366f6701d5180821cb113b2348dcb1342137821a3978d07084258b8865c463c12c148728c165c17078fbf6d))))
(br 103
(br 163
(k 5 8 0x4d98807314dc28294f038040195050162b8160498c89c4941c640c958243f0139)
(br 171
(k 7 12 0x24328c267d5310c3e5622f2c00e040353bd1fdc0716218ad64ff403c5f564bfc4f0c47fa265300c240126e54ea57ce02409bb4d988815d98a6e155d7416cfcc4131bc6997644e31e2e80f44ac2c048b85b2bcd8582669958a62b3f32c24c4948106226c60d9bc0218ab958620e8c4fc2614102c626099f824c4a36d4319)
(k 7 15 0x429f848c89e1f84f28126d3953cf24a8640939729f83a9da7b381ac2417fa54ac14fd04093111695054f08e09313953ce500a3602b58c4249571a79f9e44f67cbbb0056b3c9f8c4e5569160a9e024e5ca45812720adea0621271a79f83b4f67cb6f1ca9e79394fe5c14b392a9ee59b03)))
(k 7 12 0x3f290382ae86a07ec6311307190f27e72807911f91c60e0603a5cd8e5550723e2e056d01c96394f01c00e3226d6793f394e510c641e6c056d395363f03a7e950503fe739134f850e437e55997))))
(br 76
(br 152
(k 4 7 0x22030389826d3dd42a66587cc5175130705)
(br 132
(k 6 9 0xc93786c6a0105b13070753c0754c3242120487e613c903a9e094b6900632027e11a299f8898382402358f)
(k 7 14 0x74278edf93dc318ac32090301cd21a81e0413362603a5f7034f1aa5b691ca96075c2560aa9c18240e6e84728151d4f04eafa854a4e37e054a4e226056a534fc4f05413050772cd8180e45254023f05691b0061a008282fa81dfa78fcc37ad6fcd215e10ebda039f99ec7510808f6d29a386fc0460cf6d29b1e16c052dbd8227e6d20eb940e958fcc837b07039b6d)))
(br 92
(k 7 10 0x203804072d407341d13844029600b9406838c8569a10d36658476c077b1d4f21030ac0108a98e25f2278e52c3053c156415868e44f05216913c4f030b39a01d032b0521070459fa04753c01a6c1d3f4f394b15)
(br 116
(br 103
(k 7 12 0xe80e828189815cf88b25c10fe6566345d28498fe9589b8c15828a819d80ee0a941d137181d0515031b166cd812ec4e1f02b020929038e80ecd83ab92604a27364b8109702091d6931)
(k 7 10 0x23cc030d8c734158340dc62ec522b03151a42c8e886a25e62cc09880d030551645670e4073509c0e6dbdc06a2804385143405068a81825030080d6fb229f86a4fb0fda066cc43840c3403828a8de6a580d030341d59690b22cc5b48b20d0305719026315c1))
(br 132
(br 161
(k 3 4 0x304c103182d25e61f)
(k 7 11 0x684276060d9cc0fc7ad8c842b9835a4b5035720ce605ab934ee4e05c1d0ca9817133b0a6298994cd9082f98f10a5382298681b130520aa642d2125a89c14c1c48d40254da46b9a0266c2b3f027346bde26c7ebf69054d52c530644c4b4187fa2870e226f2269c46c048271e32b6d200953292681d05278826d4b67e14cac0bb243d41d2f1139b032107))
(k 7 10 0x14200e965f2c11e4844c72813dec1a10292109729d80d949085217042de76ce074841c4c0c0386854d4013571b070b61b0705021250779690251b21138a6932345c25959db38048b9e436420ee5034f79b)))))))
(br 145
(br 97
(br 116
(k 7 12 0xb10355c391c20a8202e08cd28c58e4e1574b1c2366c94404c5b9c34ec2506abb8c84512081ba10f998296e9d81bce9606ab8a818750840d9aa586ab88b06819caf82106b36961a06c666ea5cd81b5fd049f9c8d13f04a09136b4842b0d9b0569)
(br 188
(k 7 13 0x3d015dcf74532214be89c2406ab8882d06abafb48e302812e5188b55cf4110b6964ed20341b2d575f3507e3602784ec049bd083b3759833034855c5c19a3f08981ff130480d13571c276048d84233174d2d1cbc2933c84d190a8146d0425b97845f4d6d03)
(br 204
(k 7 11 0x29c144d3ac1b3fe11da9a0df08faf89a56e50122042594149a6208165090bd43e67fc2048c43e69a5a768be07ccffb4a109e112601e583ec7b480ed42415b40a9c619368d82a004d232371fc21bb341f98bf1edbc29a254b24a9663da41b031586aee1b4627e6479b4625eaa1010541)
(br 196
(br 117
(k 6 11 0x4303212c704660a20b1581beac59c5aa9c7c4d037868c0586f84a2260234989c20af2c04eeda14c241b37334164f51cfcddc1be141)
(br 113
(k 6 11 0x4c150167a5eae60f44cfcc15818213d010d0662e0210a9e9da880385108cc5c4c0139827840d0b2d0068982c04f4398e21a02096931)
(k 7 12 0x3e7b665119134106dca0c808bfe95059e436260fcd46ed17ac68bea30fcc24edb40c84c6d042f52d866cd6f93043b5f00b947dc013942c7cc53412de101df0b8cf404668cc422e09024e5a405afb0217151168e26108488e630862d7c02d3fd927e20ccecfe43632e3034d)))
(k 7 11 0x5c4c0d0b05d340b8982c0a9545d340fb89f09d85f17e8c5f093b23cee10e58294651e685c53818644417cfcd9b1a0db3504231e9ada34864048262b284560de7304733385013d00d01890343886808263da55c690531)))))
(br 116
(br 192
(k 7 12 0x672b8a8671fd0748e0741dd981313f03b17460a0eefa0a020e13f51a382d886710c3173570f331642a34c753e7e18e94a5074260ed29fc581d81151fd074408ec5d183ee9b3691663c1364d96345d28c62a4a1c25228a7e42f91d3772dbc0fc8e843a93192da9460fd92cd828621aaee303)
(br 132
(k 7 11 0x16ab82d00c955c0b9a014245a03999a40fc86c5901848d3034305304a725168070343573f0333f0986c0309134c10343050030f0921abcd8e812879a41cd9050630f0904c1c3fe04f2c5e87c827b2c51d053f0252f51372c1fb03cd7ec741c3fe12967965e97a1f22f500f6469c51d059b81)
(k 7 12 0xfdcfd360a10c0d6204cddf8e80867e3a0a06331338cb4e3074176063b7e0189949341429406ddbbc0c14759c038ab8ccd0964d0f349648d6393f7e063a0b3636034f601b6cf6e3bf1d364a216c0c753400f6c2f57b1c7b67bbf1d364a21d4d9b6d)))
(br 188
(br 163
(k 7 12 0x5f012627917eccfe52a399f4225f1b04cee05024643d890657c5b270707f33d0906dcc1e8d9e41389988392a1a06d344dd901b074d250069a1a3205c173770849c806dcf744e1216e244e0e0abf606603194d0fc4e09370361207055f3024330180636371917e1b0905ad)
(br 167
(br 113
(br 213
(k 6 9 0xbe41c4c1205f2560a17c8ac344d094f730426838369cb4d90560a26688685f071e42e1a0b8496827130498e584e849b8beca1221e3ae1077225f1713a9)
(k 7 10 0x6209a8ecc039983313a904e145c1304f08861b01cc49ee2d709345f651d13dc0cc1c4c17092d02f9071304826158389a129ee17c1c4d092d1d122260903307130496c284e849b8097d2fb28470517c34150713a95fb))
(br 117
(k 7 13 0x269de8f56ed28fa2a672b20c13d49fd831273f0d83d27bd1afe87a3cc58c6861b2f107a8621fd86f24a90ffcc4fc778f47ef20e9886cbc42451df5de1ea0e1f8fa531f93de8d9c4c0fa2eda361488e293d0960e2c7d0eca41b0ff3bc7ec1883c0856a3128bc4273f8ba514c07d8eea4622e2612e5)
(k 6 12 0x1f41c20c1d4c7601d4c9ee03968b8fa0d1f41c6c4c3a83f4fa0d072b05c1705c6db4241f0699c6d45af82e22cfcc8b3d8e85db424e44285c25c7c200e5632e5394179d0937)))
(br 159
(k 7 13 0x568241b1127d310fcfa0fdc88dc19ec3e61db38c8ee090ff866326ee1036263b0f4b4072764c9a6531086663b8cce67a02594c57ec1998862833d04ce61886c1c547ed5c0d89c13d10909553106fa911371cac8666269d56c098e81331c195d3415beba8d8383e8b9e827a33b6705)
(k 6 13 0x7d1e89aa306cf251a7b8c44c950b2fa950f5338837d2557eddd46a6431cd2a5199cbe6757d2b0a62b0504b06674d1907b224ab741f1910549afabf609af4314d05a3e322ef1fb5707))))
(br 204
(br 176
(k 6 11 0x7f812250947e3ea00c24dc0512b29d86c1d00a3b3fe1b16a073e200c74031b8d1ca1d052bc985db800c645d346e9f1001848b944de4c57652d00f890541)
(br 192
(k 6 11 0xc7096808570172ed80b931c2023e631135c23a2b8dcbd4fc2b9988e021b61470a1d1c525f0fd0ae3719786dc3702cfaa59340c2407cc1404090327)
(br 184
(k 6 9 0x934644874e9e8528289a320e3607ccf42f8c8d8094a1f371d8831691483202e53bc18d3e38fa0f9cadd9bcb718ab84d09190733)
(br 196
(k 7 11 0x2c4243a49968b85d81af89a3e53954ac65b7ad40099aa8e832933947ccb42c691c24dbb026d40caff03e7c9a8e7087437094f882584accde4cb4e303a9a322fa8faa61dcfa3a9a0a82360587d4e80cbd4740b05f2529f98e84e59ca0e40c26d433074be061df2d6a0a068cc1d1b194d6d07e63a13a031d093ba995c2f81806f61b4d31)
(k 4 6 0x4d1b07009570283998365f69)))))
(br 132
(br 113
(k 7 12 0x1d07e8f072b3b84384838226084879a40343c44ec11204fa124299c7b2836e70b2245a87a3c762218d6ed92ccb41c2c1110a0e7db32248e01fac70789110ff811cc470522c4a434087e5aa700f69c1c4a3eec07c4a3c81219fda838e88e4091f7631da8390a0272d4f7a2241c448387fc0c982d23eed4e4481e1ff6a0e47b31713)
(k 7 11 0x36062a1b4751545902760622771163b035f1bc0f01da60c691b007834eb4c785f033b1cc3e6071981bb34eb4817cb197c560e067e32078631de5e2a67e060b7b2a60bc40d347d44a3ca4019f8f982e4a80d4c89bb03a3e61326d395838d9159984d3f09d533f470f7703a1e164fda434c74a74a3a898ca133b030905))
(br 196
(br 92
(k 7 11 0x754c3ee058f98684315804d15b9167e67f1091d1fc45c0f3943f33f88481a9c680686c0c2e12760446c666903414c58497c0c03a4a75288340c1c348880682363213a178818e848041d77054d)
(br 76
(k 5 10 0x1446e0151d4d190bd411c0c740375164ee7a260ea6828d81ef38a2ea3a8f43de7471379)
(br 84
(k 6 9 0x5c17cb0863b4e0885c070b89858018b848163b9c81f51709193701f75f503022661fe00e2c33111160672198b6ef03193b15c7d3301f222a369a719ca3ee16fda163e61e4063ee1f3d9e1)
(br 120
(k 6 10 0x3859a29c13b5031063eebb0bc5f4cc3fc110ccb61fe2e19c3c050107cc0902cf88ae862885e2c2ba18bf161fe218868b25c9033b00c7d77c581639111b)
(br 96
(k 7 12 0x102428d85f2658fca06cc218ae2c1968b38fa3e93a383f2164581c5e978b9d1de4218ae2c6c74459e80c5f617ebca888e790f2321f3cb07679cb6f0145e60d2883b963c97eda8a34eae1e4160a390f98f25bd9e1)
(k 6 11 0x2b872571d70844e117e91c223605ea6e363959a0a577081100c7ed5c13d987415c21fe15b940210c7ed5dc2fe201c431fb57074157d42e34e518d5ce50f98be09d9e10ac0309373b))))))
(k 7 13 0x5c24128da68661b0070317c70363ade068132507a707a3faaaae08817e72b806323fae502c9ae12506d163d0221e6605c4c9a3703c703a3ea9332b783f30443c43fe01872368b091fd728224b4e08833390f55c7f5caaa762363c093b0698d8f02e1277960b87dc019c88839112501469198f4d6d)))))))
(br 116
(k 6 10 0x2d34c2bbd275a6ee3992e1fad134ccb4b87e87a86218bde2a299803753b88e149cc1a7e12b3a280b08c10edd2fee2b41b82df65a7087a88b2dc5e3)
(br 113
(br 188
(k 7 11 0xcce432263586c2be95982b03348e83223f482b4703204cc5d3dc1e898173ff1f048340d8bf4968e5488f8170309068320e728cc8111565828fd201d2d3906b281f2d0b0e4322752198661e6690cc3d42c8b865c68e9eebf6058ec332cb0472038c8981ea06a5845f489a062e121c8723e0d2b4f701a7a0f81ccc9f328178a069580e2e060245c9d2be92d1fb)
(br 196
(k 7 12 0xe501c640f13426d62d84c17e13b00917e1098d87882239728b28e214cc65c411d3e067607806ec3b35b78060b9cad8fd81705dac221bc984866e51f0681c01d2e046e590cb88e393345ac01d9ccc0d038181f7601cce660681b7e580e0f62c0e0601a70340d395b1fb05c6ee10cc33033901f9607190f12d)
(k 7 9 0x48b34e556fb1f400aaf687a83fae52b01c0f5c71641ea72958178b4e0ad8a3ade0c8e5559ca30f4e2d22695804b78b82ea313d390e00b8aa9d8318da045c4d2b67103c2328ca7e23a32939760caaa4c1765672dbf)))
(br 110
(br 188
(k 6 10 0xb1a433614bd4249a82024ce6f30cc03190f32b3a4ea1399c2d1c0b0cb481909338ba7b801c2c649c0b74b39d2c534a98076b74a88038cb38721909172d)
(k 7 11 0xc836e947144ac74bbce9694105a161b0323656168bb3df81206c26fc0c8586cbd41c81c8533194d09ae16b02f5cd2984857c236820e31ca8acdac611b41016731600d939605cb94c01b5a88363f717192d3f))
(br 114
(k 7 10 0x48ca8bed07a872560bedbec1ea2b1142c651b11fa59c0902fb41ea1738c01390e5a63c1c8d85d9c1b0725667e941116d6650e8aa9f1209d21765672dbf0d60b1b27204aa8bc581ba92b42ced518ba282e2a96e7c46085802033b1f702a8a42b8e2dacb41528a8c07ed348ace31b413f)
(br 120
(br 123
(k 7 10 0x698f168b377ce8df0e0940cec749a6763cc43b4799efc34ce8ad038c8193a293d8c60f3ddf981db4188e82a038cd38672e5a01ee3a620fcd2ea2065ec75b504fc91039cce97787eef0add43acebbde87cc50ba2998e93a475dc5303399b)
(br 129
(k 7 11 0x539d91eda05c0c698f11706e934c4988021bcb6639f2164cd6e349897d8d2348069c015b6d0b28e692082df6b6aff87d5da3f7869bd2cb062c0cfc3ea75a406008120605c0f2eec011a42e5f60b81b786d0107a896012b00c031d17005a69efc6719d3bd23da75a45314e7d45b3daffbbc59bf017bd478b039b)
(k 6 8 0x5cc04819c4d573751cdaa1cd0f3a1f9cf4cc4bf5eb4ccc3c6f1f9cc3e8067e2560187a806ebde478fc0f533d307)))
(k 4 6 0x1d533f3038c81ea1def43e451733)))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x400000040004100000000400000000000000000000000, 0x10411000410010010000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, false), (94, false), (88, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x400000040004100000000010000000000000000000000, 0x10411000410010010400000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3.result

import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificate has 63237 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 124 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1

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
def choices : Nat := 0x3d40d14880121a1480a8c120d7fc32150407a26120001c1dd213088291afb13438661b0bc141cfd1187225061787458f87886442f40f84818397bbf84f020c39610161438c201e79bbdf8e87b0b434ed1239c7620148a8923170ba9e0d3793adbcee228f600376bb346a2b2037dac481f0e05c367d1dd0ed257b54444763af9c0db6ea3d70c61a105c4dc2eb98d6681910da2c56d0fc9ea85eb90aed0388f1b2ec1d2909ab7511b9806918119a8b06733cfcad272fcb0c84d9cca6503f93130ca39184aa5b6191182c458a794aae55b31b0b63a1654eb2492a596675517972b33224cb8c94f92cd87928988a8655d17d84b52118cac844a9b542523ea6576815a198de75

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
theorem closed0 : ClosedState (140 - 5) 279 (0x40004100010000000000000000000000000000, 0x12493002410000000000000000000000000000000) :=
  (br 163
(br 184
(br 121
(br 129
(br 119
(k 7 8 0x2e8c63fa7912c348f28a9c0d1f8f306c4e4793d51c1ba716a4b4313a5e365aaa3e88a3242b58a201a68281d03650343242934171ac622488a2a76508d4ed6429cd7e42c89380b1180b4f1a058ffc6f8527636d)
(br 107
(k 7 14 0x91122dd7176ae8e23969176327901c5d7d07e5c5910afda4be24352194a064b4bc3a3b62cd49d0d62fbc3c5523488b8f08c76543dc4887b87e453521dd8a816910598d08eb7a27e4660a6db42f77789a0b8d43631e4a228b3a9d949122d4b1a48a34bdc0f99e63c1ac58f8d19122e35fcd7416dd91e0cddc5e78ed5f8a63451459bd0a97065d8da3a8f4527)
(br 99
(k 7 10 0x5a1faab18bc7907c0ada0b40522320b466b62c913040b4e418198f5547750a48913195131a1b4bcc5d3441c7d524ea20b82e1f16cb806a73a9390240dd8c13eae936813f63102eaa7058d0b0168e679149c1500c385c270061c2e5a4790a8b1122cb55443ba8ca8b178301f8b7d2969)
(br 115
(k 6 11 0x1a8757d1f87f2e2e2345a3f0313aea451fc7c3a442e9688d553fb511eea45650d4458f0b6ee2cbb022bbc060caac70e114f23abd9cbb4ab71912f)
(br 111
(k 7 12 0x22a20b194476306c22a20b5501e23626d5822aa1b5446f51bd45d87790385956594ddd072164d810520c8e02ca30e17a7106a255906c61e6419ac83639d113f36dda2d4634f1012ace88771419020a275558c014193ad22267544014d2f4fd1342ae1d7c42c34b401e344251408b45c3d8b847168ffc887884791ab053aeb69f58c6b655575)
(k 5 10 0x1561a190329fea7069238bba559f828178d54978323aa380f7010a81ee2ed2a98f))))))
(br 153
(br 187
(br 111
(k 6 10 0x75b60ebc81e37ac38a81587044daa70f050fd8c832b7240f5648d29a1d8d2b5a64f3507c2d3f16d9e5ec8d31ac56a13a593ba2da2788f27203d394e9a3c95a72a79d1125)
(k 7 12 0x4413a293c64ce9e51b760636788929a82725bbd39302206a962a8afe77a2489870538a9626e485f0f92698a5fef8d25d124b3bf24690c263c9ef8d3505d9218fbe36ec94040be2836628d5cc13bb7f08d274f11b48d4f1236d4ffcad03e4f2320d9f8f20f3367d3444352feecbf269c84f4a960881f4494142d18d1622306369cd1751d))
(br 97
(k 6 10 0x14ffd277a5d02e06418e84535028ad4d29c8fdf921f99a4054726c694e2d17250101694a71a51c228284505019799a4a7472707)
(br 196
(k 7 11 0x1fde84a1d019b574272e822c14651c5ea2c15e444e44e85d0e2a3f8762c0e84db4145d002ed909681779113f306a037d09db6c4890b92c17c93925011121ff55128ef24483a3921dbe0a96792707)
(k 7 11 0x128731f92dd81c3d92c995a07030354f5386a5e61161c2e59205f40e3e4a022a43f1792c98b72f388389c8892ef61fa138f69f3f16d2e270725052b43f7b112a7792389c1c0c7f0183e13d684b1fd0725014d21cbb250740bce8171fd8d25010f23a0f8b41f169fc8084a0f80475b425094395f921c873c8b31a4a3fa0232ba088250119ad8b))))
(br 155
(br 99
(br 88
(k 5 7 0x5a389447c0897b68169109cf28d01190a23e0f815b446858cb480119ad)
(k 7 10 0x2d0647e21e6790651446b180263a71bcc6a9170328e4898c3c403968ba9f7c2c5d34811053f1a4912707083691383ef82f1f0fb02409b41463179a0c44d63d544a9229531e089286b22b39791a5d23cfd8e14ad01f34f50d73e05b448bc8fa2113d386304fbcbea3e679478f23c056d4575))
(br 117
(br 95
(br 66
(k 6 10 0x328a1710a2e4dc50d2a241a6b78ab452143dc4710b4bf98ef393182e1c8696f00f12722e3fb5ea9e20b88e5e203858c2a23ea6bf8a22753ec83228ab38d1154327fcfe69a6a1a5f4324d8b)
(k 7 12 0x6c6344968fa114f107d2d8f1b51341b2284d34c4ad4b40bbbe7c4e96b088ec79fe9fe2e86939318b8639f454f11145e251022fa9afe5e0324fbff3fc888fcc6706445a44d473511c165106c4e0ead2b4116d6905))
(k 7 12 0xbd8c554a88a2d08ac68b17bae2c68ca1ee218270aa3ee75056f20cea7202a54be6341eee23093c07e960c328a3e861dd550a29f6e60b8856a5a97816698f832d7f1f4361106c7d113f51751c2e8581f075106d557f2eb48289a17674540a016bafac6058b5555d0560c2e9fa288ab4d817f2d15485177503))
(br 102
(k 7 11 0x7dc07878aa8940d497158c17177440bb6aa85d912349a16b6088eaba174788d41444555fc1c75016da0e0542ca27f4e06358eb221fd34ea72088eaa7155fc1c467b6f144323f630ea810fd06a8a4a18c429a8b01d45fd9ca7a92f)
(br 111
(br 81
(k 6 10 0xbaad18d0a4d1910ba218c9fb3a5a0b82ed23ca6a1444e41103933beadb48fc8c53c1975ec67174d63a8bcac883aacce582361f13aaa5a1fcde69a0b93c46b3a851107)
(k 7 9 0x16ba058c85a113f633284d2ab187e0b5558c3f15128f8ca80b2501b8f11a928557432888231e0a9a9fd387e4f8d93b1e06cd27e2213c4848f117250a24b85af8822409c63c3e7fe07c7f3066b671507))
(k 5 6 0x950a4dbb442929caaa442503a4491308d427635567)))))
(br 149
(br 99
(k 7 11 0x1462c4f0bc7c44638f1d4a20a168167ea019872c468585ea23ea90b4853f502f2c0ba90f6a218e349f6163f36fa2884a0228805bf73911cc61250b1913d4e31a3d40298c3cc2d0a227e0581f0532a25441c1f44984088384a0212aa8180e0ba969)
(br 111
(br 62
(k 4 5 0x1e4fc44054f0c67e31ba83f6d0551)
(br 127
(k 5 6 0x2a8aaa23e81cd2512d04411690078f511513f)
(br 231
(k 6 10 0x274bcda5386f7d0a08b88f6157073a85113f0029a513180108a6944bc4d289eed4b4288b58c278ff93c4bdd42a9ce54022a8849e2ea0c8b60e3f5105)
(k 7 11 0x13a1f0e53c1f028d21b4947c45443901c895d2507393074e3dafe89d2ae4d48ea9b1d464a7070b5a43f0fc1decd16d1f4d20646cfb4e274653d5407efa938fa70e273051f0d3b6ed2d4faaa5b3fe5380a8f0f8b5ec39096349e06c947c3eb196808c61f5769c054f554f18f1))))
(br 117
(k 7 12 0xde6108aa220dbec40f9a5451623ba1a4fade4f810daba6545c289e611f982216a1585a43487c832693798c7d0b53c5a2c2aa5e3a81c1451118617d5f50a36a21416517d5d0c8460cc4b487c82339028c69e22793abb1e28bef0c6617d18cc23207cd1f25)
(k 6 10 0x7ec6bb0e44f3e8fb4b5218d3c4bc94154be4a5e1f806e9cb52d3ff5502c639d07e2c4496ec64cd09ea20b0aa195105dfdd81c8c889b58c191f81f68a89d4bc192886d0f175bb2505))))
(k 7 10 0x17e1459c55064a561bbbf09a510705af828288d9547e1396838188a2880c8b612d03083efad44f6d552d5ba4fb730501055be32858caa254c58072345ee7b03afab486a00c1d7d5467e4328964ea2194047907690f71d)))))
(br 126
(br 143
(k 5 7 0x22c52108172214816e61cf442123cd410ea6a68a49a4113b8b09)
(br 149
(br 117
(br 92
(k 6 9 0x18cca0ba073a119e63c31ceaf9d382691964d64a0740d053c2518dbc9e31a7984a00c9505c47c0822fc3032900cc3811d3bcbea032511)
(k 7 11 0x3a6191516458d9164da088928c818cf4075e1193e43e69eaea318a31f20d7076a8bc302251b522d747c1545b48e822510f4fd4af5ee182328da8f80f9288fae89e1100f94f10b0bd447c64118180341119c89a6b3d69257d0d71a3f3025b51179195441f01e0311b52307))
(k 7 11 0x922cb23a85c284290b1e666104858f32f9bc9d81e9c6c81e741dde81de46d818f91bd83219a32e19d8a2593f0330d1673104fc7424136d40706904bc943c5a9f89400ed4a47f1e12dd80f92104c0cfa3b0a223a98c211d5e5044a318c63abb85a5))
(br 147
(br 165
(k 6 10 0xbfc7c46da722290ee663b00e44488bf2c2543245d4d43b110f00ec78af75813533b70655b4d93a7716b02ed11bd3b01)
(br 193
(k 6 8 0x2417ba85e4a9108878ea07c7f91b2206d172292178943a236e3443c0389c180749b70069a072501)
(br 186
(k 7 11 0x3b5e22e9798ec291171e2f0f1171e2f0e8483b6ef6052260e829d111bac88489a064fd48f4791b70165275648177e3a8090f98d910f351165222ca479378844c2191090326a0c97833176e9203c4d89c1895f44f0bc4a9ea76ad18626098271e7b21084c7425e0c03cd130b0701)
(k 7 10 0xad0154842de2ddf88147044693f1510448cad03ccf6f3c0e5d6443b68808ea71128797b8731d698a4099a84a221e0999edc3b56823215f8380c19a6b7042ea1e488ea1eb7042120f5f1cf17b80f218307501210056e9a4a4881ed223c04123a8ea9e110f3b093220f198b95))))
(br 129
(br 99
(k 7 11 0x9cabd322d0a69be9085a888eca4631f865c33bd3244138990b229648878b4eac0c0b339ac4163097a656dba3426de0580ea2175440f7e00492b607677905b80b4d970c698b21830075601d960ca50c6fa27fb063cd74dd41d8fe3c1047ced44131cc73cd410ed8c2c1f8bd1)
(br 107
(br 186
(k 4 7 0x2b4712ea0cfcab3a97e91bb38be83ee7645)
(k 7 12 0x6b760789247cc710d6eed468dd9145b2e8f223071f30b27f6b2a1d50c9a10c2ce45969bd008acc1914fc03dd64f71a48e890ced8c1a4fcd365b2f72ec76ba11a2811d3964bd9a26816722cb48ade83f078c78353b631344219c8da734231d69cb25e3e60169b7d7105506713f0845d97fbf99a2b2833bb5410f71e113649b633b65))
(br 103
(br 88
(k 4 7 0x5f577d7906ee418f8418369021411f3b)
(br 158
(k 5 5 0x388ecad2f900e460d8ee9f6407144774e17b815bb8367cb)
(k 7 11 0x1a48c27ddda887e3e6016a222419c5f40b3fb50fd5a5906c6a1e2b444376e05c8ca859692442c594dbd05d9485ce829034d03c86b5c31f4b25bd397b5847119f9a6c5905ad87e08a0f34752f1f310641ce858363f4d0fa063f2f1a736f441889f405c19f83541a7a89f643110847ceed5041a8bcbe46f9a8293fcd0b34403c2f346d4afa3b27)))
(k 7 12 0x176220e4e8451e7309c6eb46b1dc239a359670ceca41d8099a05be80b5d41839ae886a13d4eca41ac8d5ba80b0c64f50b832bd64d4069bd235908daca50631d5889f9161d9f4bca506a2f365458c65f06820ec3c403ab9122883413f85))))
(k 7 9 0xa50d4c71a38d48330b0d8f631859d9a2e2065397c5480d36ac0457cd62c3329ced8c09dfe4cc2220882f24f0ba0f98da71b2824e6a163189ab503102454f108e53a0a788069ae21484f1ef8dc3350125)))))
(br 146
(br 132
(br 117
(br 95
(k 6 9 0xb8bcb91f2d45e7d2d417511f2d0bc39338ceb2209386739511f4519c82104352d0a06908d867351040c516185e4399c7dfc6191c7c3467350d2f297413911)
(k 7 12 0xd11b1a27d512d1a23e8a044e25a023ba060d9ae6a08389ca728ffd45cc7c38a0d2c4eb50a31227b97d2d1a21fe26dc9c514d11a8fa727285c0c445451228924506aea1f0e0ffe2d3a8180881a1a1d26745a969141149dd172f))
(br 173
(k 6 8 0x7407ca2a248920a178d85f2f9505e92014923f76d76e358b8450b48a4e3ab59781403870f)
(br 187
(k 5 9 0x151705a1284b6a3463ed6b12222a060b9cc17044b4aa2a0fd006355f06878282a171d)
(k 7 11 0x1e3f83c5c3a9445c10c540d340f23dc0762dfc7f45c068282a069a2dc1e7a076245d4556e4051032f7f170bc114544c10c84bc35fc016fedcf4288297e05a07ba9a517f175505c1f1501f61715030ce9f6ab5b8f4b71284a1fa1a24879dd28905fc5cbc5f178be1445cbc790d7f0bcc30d0fd051139))))
(br 100
(k 7 14 0x1294882251706dca351960b4e8f98a22305cd846118f9b48160fd5d13ac332535e4c9ed489ca477a222a0d4b409504a42e72b0ce50a4395f51f3046727f29a72a89ca17ca4bea3e6162a236a06016062a0aa08e922089784e4897c8d8551c5ec343f464b2cbd134a25bc7dec82e26b0c572c44e40745d449a920745c8c0d46c1b69150b7f05)
(br 92
(br 114
(k 7 11 0x161a1e3a89a67e95d83404246f43e2c3d9540c5b45b49742dda9a4755d950fef601826d581bfaa84d4b5a80de8a823235345f9110b9e2dfeb600e083ee1f307a029111d78670119e47b6f445ad8f6214942a037ad23f8f607d7d5de024a348b5af76e19d45575ac5948802f21d4043e44602501871fc0ce764472fd96d1600deb49220e7bc7587015d41)
(br 99
(k 6 8 0x288a8850354a08015142a2cb4144544f5e8b0c381128a8850354a0888f881ec4c9c3f97ca0948040b1fd44dd2f444dd498b151f)
(br 111
(br 60
(k 7 12 0xf60b808fc41c808da7e2160a8029a85af0150556e6c175d015101e1a94976c31064ae60282098c35daac5c04aa2b3a05c17af69a081a57ef880d4d35cd93c4851f1250178fbc33b4393dbc88cc92c9ef64239b4d072fea22e8a22eb58472b36162a220a2058066d34547697ef7c9c41054aa1139488b8515d432d)
(br 48
(k 7 10 0x9a0aca816670bd35ac15119390a045ac942b8203e6235ea08c441f022471ea0a9788f98f223275b690be55639846591f8b4abc7c150e573153341f15254d61a1446f4044aa2a161063d44ea212c292201a237a82276685f50f15c35d)
(k 7 11 0x4a5f2ab05674ed5584b3a0a924152f1116ff0be5560f49444afd0942f85af056745a9fe23cd563612ce87a0abf88b7fad83341e2a35fa7693e43e75e3603c45674ab09445fec12ce82f14e8a89445bfd74119ec02852f0a4275e97404359c4045c9417d441f6924d8161f111b487f68a6a76f469289fd740428ae8dd4d7f016519b3f711151f)))
(k 7 12 0x5230aec0e5449afe1341f30e09a6c36175f53f70e6fec23e2a33aec4d3a89dcaab3510c2e21837bc06c6b9459171342a86bea06842174d21c38611847cc4eb6b5022b6d234936f59c7c94308a2ce104942b0efe438945c27115adde553d2f01))))
(br 196
(br 76
(k 6 10 0xbcab1b2f4ba221440f9af49445747c1f304a221f35d04a237b3e025e9745ee08a20a88ae8f8e81e011781cded888c54498b77)
(br 102
(k 6 9 0x2c404722fedc2e9388a116b013d0e43510afedc4392821251540d7d40b408d5bd464ca9c80bf8031785538b7a9d4061c0b1097e0897b581623273d17d4f60b0d0f)
(k 7 12 0x124ea1d13811013a874bc00bb82591d6c515d011f042d91f2142c0d0785c0c0586bb8d808e857fb5b07cd7b3e068f574047d1403c0282062dc1ab601ae82cad974047cc3380966f47c44940f8e81e5b778b)))
(br 204
(br 76
(k 7 12 0x68956360d4bcc44250946c2f30bc2faf1214bce24b67c1799a8ab62110aa7a729a8a20b1ca6a7eb5e217f97996da9863597c17618a81f282168504b0a221289b0e4fdcbef122ea23e0254944418504b0a3e2005450a5a208547fc34282f851105d447c74011fdac910d4720282092961601a961786751577)
(k 7 11 0x3bba80317030858f8080c340dbb8030a0081e0616d64a02c251f0940c6c8a4e0685c1e179a25e6471c8366a688163611031fc25171f014100464809045c1e85c913f9ba2f8602018044e410f0b2dc43c7a87825013f8ff1ea411751027015b9224528879e8dd012049f6550f177505))
(k 6 10 0x44d6088ae09864d3585a2abd9f0943e02f15f2f98f928885e2f31ca6a7ea4e9447cb6d404c10270a859686aa911b51d))))))
(br 111
(br 186
(br 98
(br 190
(k 6 8 0x7881abfa67a5b447b5f92d44b0a064040e68e1aa47d3b4d019e7090a4f4e5ab1ec5e6a92575)
(br 178
(k 6 12 0x1e1501efe7d27cfc02c3e1ccc6c3392d930e1fe6c3203d52d6c3925b257c4052f90e4120f2f1348d59ca412512212e524491728a80e029fa41d1)
(br 226
(k 7 11 0x66809352a8fe84b0a358331fa048ad413f554af8b4c2c08c87340d25750041e07864140f25690bb3e42da9227f1fdecd30b3307c464491223206998d8be0f748d583480a092bfa887488f8ae586bc009552356250ba337b094047d559fb6f9)
(k 7 11 0x1bcc071f1065c078582a2f931a7cfc0d331041e207a58c8d90a42da8ecc3190641e7f1b1ac133d86826fede7567283442c1a0928195588f74e2204cc7e559da696a258503264a46ac4aba11b5ba8467b699f1))))
(br 66
(br 178
(k 6 9 0x9b94fe0d8da0a016b607832454eba76123392d923382c3b7f131a2024941016bb222a2e8fe4249eed45dd134be8127f3b29)
(br 226
(k 6 11 0x68cd8655a368d4d1011fd18c00bf898346980ada9f0f518c0b1a36a48da34ed77cec242c028543b291302c426b09174020b0d690bc4a17848413b2985)
(k 7 11 0x39b6b4436c087987f01dacef7c2d4da0f021c404923ac469bbd244460ed604eadfced343d048150f11b51c9f0383c77c5b03a7d34ec6d8f1351f639b6c0b48128f0540a250c812da36096d46180b6c08021502b6bbe0ab7da415369242901ed47fe476b3fa683a0914c29d80c8a82a251aef87a09c369094250c9b46c128096a92769a128243b29859f1af)))
(br 102
(br 68
(k 6 10 0x75004f467d3b34e25108e1ad22aaa4a257b4ef8e23886a68787e4f51d40b6f90820e0b48bc9473cab0d9545d0690774753faf09)
(k 7 12 0x3f8fc07a49be0a87d5fcd73cc303c0d678fa998125f33fa71ba252f8858410fa8d7be2a0786813357f3303c6a323f824febc1997cd574e03cccf6c7f0cc7f4ef20787fdbe074cf0b2683da8febe3c61b7c1c093f04aa29ea5a812145cc3e3cc6a0781d410949cf81))
(br 78
(br 202
(k 6 10 0x11fa1a8057c4542c1fed475940ec046b061340416913daf89aff5602474ea4fb7c15330ccc307b535074eadb9e1360cbe3f19992d55d096828907a7)
(br 58
(k 7 12 0x25f01eaad67f03c43f8517c80f10fc6a962a161ecfc013d9db18d8c61d01dac3b7f650755500b58b5011ac19cabe0ed350aff5617c8664888c1e76c61d0fc31aad5402769a0e87e3b5a8bca6141f99f56ba0be55402d6ea118d4232e83b065f012ac3af6d33e20ca4f9a8066c23697d2459e1b0beaccc32b4c2c092305f2d30b0f55644692e8cc0bb5013bdb)
(k 6 9 0x1f80385b687981e235a38f41d1d91d2c2087887e8e9a3191a3d6b75a71d404ba80b756dcf0fe0274c2cd40e9d42db42ebe96a6601e6616da8e5e9b40d33a70f3db)))
(br 50
(k 5 5 0xa4ea3abd98a0a426ed2468869fc19148df2f3d10935)
(br 162
(k 6 8 0x1e9f3d01a638d0beba071987bd8ce3f91a341ee07f4727ea0542cec15c34b870ba058660c248330ceaba1a7f41)
(k 7 11 0x1eae8c517aecf89224bf998ea0c90ed61f4a44a1e0981e9fa3ea7d4635f293d0161da6a480e7b01c4ca5fc7c4179d95630eaf3426d582c541d8ac3bf841b10fe1696210d331d407650fe520f1ec663f630cdbe3fab0c9786a1f8d58cbb1a858a83d0b259faf)))))))
(br 196
(br 158
(k 6 9 0xb8fc019f13409009c9187a0977bd0e409858e4c28e6601351dff27640bbfe59cad8fe079960788858167e28e0e5fc7a3fa19662ea20b811177b10c2e0f3d2307)
(br 102
(k 7 11 0x7cbd88edd0448e4a023d88e79070ee794b088585acf2acab065d03e48e236b870f01c08e7a18f2511b368111b2a8116790c1c54058d9b4061c12dce437907096116f50b1cc2643390d7f03c9a008861f1211b59e8f2ad1541ca7e904446403eb066b1b113f01ef02dd13c411810103dc7e20ee9080bdf0d6af712f10f6d09)
(br 200
(br 95
(k 6 11 0x3b82087c88c447700fb794d42889dcfde95e3505ca2362a84651012d331e4173903c2c646705cf41751011435f274222ef24707)
(k 7 11 0x235483f3230708c03deceddc792bc2205d5622fa473e1682e47391f9817af16919981f27902e2d11391902faa1e82f5e464705c069dbb845e41cbc05c3e467701f223293a81f208aa9dcfde842550e45f72351238554e91944b4cc07c8882c793f319254ce1f9a54ce464701a7f23ba1822fe17790715))
(br 228
(k 7 11 0x412375406c3b0c8f99f67c4e9d87d4fb1e2a02a0e0f705e3ec4b282f22c8722c92b58093b07cac4b2823c873093f9541f307c96444ec2c90c2c72fa2aee0780f1103a685c8505c7ceedb05c440b8d87ceedb05c17293b8892b58f23cd892c2c848222e5e0085c1e4a820bb2c32d342f621e2728eeaa961d82efa3f111523)
(br 46
(br 179
(k 5 8 0x1cad9f88162d9ceda38b60e51d741f8ad86d0567c44ef620ef22fd872b603dde4b6d90723)
(k 7 10 0x117702e1e20785c448c03a68351c5b2e87e19070edb66116cbaf2ee3f80eba3f47304395b1625b793383918178f174b73e7712c0d2547017554b3043f07110fd1c8e545405b9ce405ea8384a3903bb8d51d3aabef820a873aa0ab544433c381e4a154b10ad87a6707236b))
(k 7 11 0x447b95152092a0fb2f241f368155b110b0d53b1f074705c3fe08ce395b19c1c0711d6e54541b089371e0bc171f11b0063c3e2fb8675f7d5115b0113b5b6c83b580e6d97ec6b0ff5b4123))))))
(br 191
(br 206
(br 114
(k 6 9 0x17d6d8232706b40e48217a2359d4fe65902745b448c2886ea319042ced741c615ec0f0b07)
(br 194
(k 6 12 0xb32881172682c6320da8b607658f01c0b02c9f2fb6b3a02c6c0f6d038127e0a0c63d5bd90fc5ac282df66c0e22358c64102bf87a5f0b2d26c41071f)
(k 7 11 0x44c896a4144ce800929ff83c442ea106d4208092c29a24aa3f43fda644832c686162742c0a05814056b05c0a82896fb1fd2212867b6163e202e43b544ce9f987e1920a244144ce8820d93e56a892f12c282e86afa4414cda0858887c85b0c9c93619a979)))
(br 216
(br 158
(k 5 6 0x741e9c03d38b851010362e3bb5c29e8024d2887d29857f)
(br 179
(k 6 10 0x75250100e0b0d0f0f3065d0340dd1472c8a2799b09b06db29efd43ab1dd8b25a46121340426fe488dfa28cd83e625146d6c45161e887db51d496140442dd81e852d4917)
(br 165
(k 7 11 0x729105d59a70124402d380e181eaea394e48a38feba823c105ce43ace8447f4a711dead47517894ffa11de85a23b5db10c28721ca387e593f91a68a70cd6a8e7e2668476a221d4fc322cd3936d55c918f9886218b66c9b23db0b)
(k 6 11 0x789a2e048093f0ca682c0f0fc25c442058163f02465365414489dd4e4391c2846418fc334e9a00e59a71181ee20ced858469a0a0aa29178503c2c174d256b))))
(br 236
(br 66
(k 5 8 0x3540e02a74090b42ae91c17024ec12c283919364da0817078951)
(k 7 12 0x345040a00b79a7016be3c232d3356891090aa0965128125e2e0d076ee03dd75aa2e9f9d387e333f8f48d8c1d58cf4126d9e4342c6c5d0445c772240f75da72382f5ac28fe9a0b236312aa702c343c5d1e66c4ab060db646127f1e4a253918ba085f1e42c1fa1a11d8cf455156143b0117251d4267f0482353cf8236a3317657d))
(br 226
(br 66
(k 6 8 0x32890ba02824884a2fc48ba82033a0245fb3b9b0240232a2052fe2e9e808ba05052e6c6121603a120480506d4078a0c24bc172585)
(br 56
(k 5 8 0x175380a472d40a5a02a8ec8c605828c8cb5a258754282d8c0b6bd5274ea85475d)
(br 86
(k 7 11 0x336524674ea04b654419978961444ae8673a0eea75d7d29cee76ea368ec332f0f496158ca714ec648c48fea146418c26755f10c61e5f218c3cd101433d0260a637f11eba333f8683e605090b)
(k 7 11 0x3f435090d44da1b19949100a083509752e4460b8ccbf2216b9a5a033a3fa16994075063f4652f9b50527a17250127f771b444be14230fcc7fe1123a19362368a0994219e822b50d250b224094132817b50b4cf64251951))))
(k 7 11 0xd9510505c941704b283b892b46a0a0b928f88979538c94e04b0a2244ce87c87e3fcd91b185dd11345c0644535ac11c294e473f12442f0fe93554855391c46033a118bc2fa266c7e9a22c603c853a80802527a0b43e0229171d41f4d0d250a22e09657d)))))
(br 171
(br 109
(k 7 11 0xe512d062192b9404539ba3fa2e10c3fa26ff8601ddc2caff8727e2d58756f621d380eeef22a805ca469a448258fb808bb95442388d6d2e0f3cf5b1fa72af88250d728e5d123ad822d197430b)
(br 165
(k 6 8 0x5591218239102d0c0408d3ce440fe48d3416865207c816b24702d0c34219449a0210dbd4dd83c30fa25558517)
(k 7 12 0xd10681e2e0343d417069c8d9a2078b8013d0685c7c171bb101a170047f70c17510b34b109ec2ed886170fe9350b2e214d10f3d06b58163d2145c4d05f22f0a2185585171b11c110be46c3e2f62004840b0d1450a2fb673816b2059350c2f2f12086020f0b0fd35ac940d808a425148f62ec79443cf40fd1e5343d8785869ba4d22544510f1705)))
(br 181
(br 115
(k 7 10 0xf223003a2175f1005b5821d574aa68866476ac606d6c6614e5f2360e2d9da0e5e600e224677b5650d7a21e44dfc0f2e81b297f04dacf403c65644891303d0682125e05d35aa878a4f4550722252411725)
(br 97
(k 5 9 0x6f51282e39a443c4168b886399dab47e52822a8ff4c2425e5)
(br 169
(k 7 12 0x230322a2579066197901c8c6c11dab04251e63c5a661e69c2308cf27ee2532e241d823601c8c7ec43fb245f13f9ca3886209cb269c7f19c9d76d8998c66d4e8c6aa3318cff640e464f83366209fbcad83f9cadab47f071055a23dfd96e5072b5dde4633292c7a1705a66077f2397)
(k 7 12 0x7648b68e6728a82b226c918172323838885d4888c3d545d07e76a89064443e4649060cb34e03918082348e68cba60f712296538bca84691255243c19118665d7b08d55fc199e83214cffa0c0c8d9952c24040682ddd1514bd81317948885a7314a055439a58aaff220dbf5239a32e984822910332f96531aa8780f4b2181f4e23011fdc3))))
(br 178
(k 7 10 0x3b3e8c9a902c2e0ef6dfce4fdc4d8bafb622eed8f2ef1fce56ed4058e56c16ce41c7c5b2e87f5b9b1b051f43fb2db272b6ca6d85d02e5e0f6207f401195ddb1f0bcfe039d956660012f3b19aeed8dc482d808322e05a02bf55b7f3941)
(br 170
(k 5 9 0x55f3996c4b92e8cafa176247f6c4d03fabe2430b079fc393a8286607655b)
(br 202
(k 7 10 0x3a68369d13d486162da6832038580e9bce2a27cec671902c360f120b8cefe3f17ecb736ca4281aa9035776c02c7cce20f2e338e90b071cada0805a241c140b02c3c4d7f1500b093f838161a1d4177)
(k 7 11 0x3a98216050ea5e056b44821878867216ed2ca085d0da160f2e01c1675971f305d5b593055a4282d7417c9b42c1e5c442f0ace85d97ed182ad02c1c85bf83cb8416d0162a413b5d0ff16c6097982ea0bd90bc416d0162a76baaddb77)))))))))
(br 171
(br 91
(k 7 12 0x647c864a0216627359280855a47b23565341295552ee02c1fb1a0a1e08ec22101005236e1a4642a62daddc2191ad61621846f621c6c5944143cf4250781e09404579c251bd4a00d1f7d1125010143c1d08a664b0b122ee5)
(br 86
(br 149
(k 5 8 0x7e330c8052524878d1c30c22a0782a481a068ecfa1911250118c558923c4d250185)
(k 7 10 0x225e41a8acdb0877150a20e7b2f01c160a1e4282f129984aee14894143c5d938634d2882ff6d56c58294e676e03cbc4a10c85a23e344144a16579bfc07cbbced6c215891efa07cbbd1e76bb164884286c6027a088011143015761a86a2602878a8018d5681500888850c94039ec9c0507c88dbbf80121a58720c80ad24d01110fd0d))
(br 101
(br 102
(k 5 9 0xfe08e5c4e9a5109479138f985838011a956044185b0e3ccc1a43f4340f3dad)
(br 114
(k 4 8 0x4d5d836240d6b253945410d7425333d63)
(br 99
(k 5 9 0xd0c209b46cc43125b84c9c21633d0c21f734943b63010fb16258517)
(br 108
(k 6 11 0xfb07cc1f33f03ec5e7b334046afa4a0fa8fccd39455f6ec0ab3b34ec0f02ad20b471b6fb4e1182c9a1ae193c782f7d06a2a218342ec76a0543d2f7d34c48c20f30d59a2fc3272d)
(k 7 14 0x172f05d8caf1687c4af8f05c3fa3f162179c430b8343e40dcd2507a5e0bb1822138a227b3035ac9a3e4b3605cbc1a88835111f1022b65d1f2523c11ad9747e2da5f4169384d28c083e224a0e30cc3273d008e1c79e867495d8fc588a0690c7c26884c20d1f5f505f23e35672534421430684d2517633b03e0727ad01)))))
(k 7 11 0x3a2d01078d10bba2173f91e50c046880938773449c8e020f6b8b05c1fcd588b0f707a584735437f15035528a8284315392dd8445168143c0e50c541fa07e87868859107816b083da24e027a0f40f5189172f))))
(br 161
(br 186
(br 81
(br 98
(k 6 10 0x3f81e7fe28da8121e20d454521e808c33d0907a59be2f94580200a28c8d819390483eac0fd1)
(k 7 12 0x192344f51403db5020a0e9d41e191541901d145510c2146accc45192a474c345832a20afe2accc3207e9fc143c5e9753f54a04282076903c430a517b00e5eead75acc459b1909004851d11602191b074328a08f6e01350db161e0a7b5e08b6621485ec24610287432fe23efc37df833236e478143a52215744235915bcc3d1013d1f))
(br 101
(br 94
(k 4 5 0x688fc0201eb4143b1d)
(br 55
(k 4 6 0x3ec2d0ff9a3e02185fc123a038017fad05)
(k 7 12 0x5e91c81e5ff1f501fd39a020d01c618281f9a021a8e9e81ee0b125451612648d683528663606c3c16bcd11f0f41e0d2d0ff0139a050d82884e6817441d651945f93aa17b40e87983a4952e7bc8020ebf80e490e84a8af887642c190a0f4b01e16851b075943bd10ff4f500f7f1ed92d75e008d13b1d1f074679e16a02330ed794b9e5a9a2763f1fa0e83b9a654f5eb)))
(br 86
(k 7 12 0x3f40fd0d0453501d2456ec2424d78cd192d0da92409cf34ad374ec547c0409acf16d586a162a55e6bf9981e207a58325a008f807e9ff740419807741e92055fc1e0f1689a8490101e04490f6f35f107f5e07b3de4a203d463ccad1f154653d4079e892121d4f4121e83f49094ff03f57d6fc550d2f90490f03d46bc011f6d05)
(br 76
(k 7 12 0xcdd1328058a8e8248a8e848b52d0552c7696826ac1f16e8808020923a1255b44047c3f808b51d492d06695bcc078a9945d80e8a7aaf89a2bb024740f8b73404be41d7373d4a03d5dd1011f6d)
(k 6 11 0x2b7e0d017a2070694a320fbbb00b492acb424493d011b5160ecb6d4351560f70d09084f63c3d228bfcc207e86b447c74e53303f40d0e88ae6369f8487a1e83892020d0f05)))))
(br 114
(br 81
(k 6 8 0x439d0057b33c3878ba2ed960c43c5aac157b7934564241ab081b1f584d4542d0287839690d7f)
(k 7 12 0x1d1a56a03faa3b6ba19c05045b02db47e62ea5cb67ee476b8b0cd9449078355f11a4fe439437f15124ea2d876bb162046afe2a3ca5c24c08d5b403bcd6828d8ca3ead415331042abfe3ea04aa8ca41672903a76b5344faba0083dac0703cd75a0a20c2c920f1501a3c8384a08970700276333d6571))
(br 178
(k 7 14 0x19c6552008dbf879308e63b765d8041616df59d24240936c5ba0c1efe09691f50647c064e63e0653c516d212e21fda4697b0d43f0903dfe6c6c1408a7a67335b3e80203828cc6c1c9988d010f4e56c0ed2ca0676c65aeb6df4339fc14762a6accc5ddb1b07232330fe07d9b2c6519c57a473aa0ed3123bcef17849c8791da941)
(br 170
(k 7 10 0x3885dd9241e2a5f5fc0f033164d7f1a49a0f7105045335b3e8070513d449cf336900ed279090d20e009caa5fd94325776c61017aadb0502ce5a5ac1c4676c25ae8ba65b17d0ccbf6076989)
(br 202
(k 7 10 0x72248485e190d412021f42476f40700e123d192a4190d25ee0e122a06c662e240bc3676021f6d475940d038069c978c80e5db3849093503f4b5490b9fc1a72022d452ce0701cd5523a821120e5b4d032b71603f5c49a0cc58fa8194d458a407b681eab19716901c038f6dc1fa3222f7502da01c5e9ac33f1b05)
(k 6 9 0x16b5092023f8ec582f1902ccc140e8040b821e8e64464ae8641902b4b0b588a2f1cc4816005670472a941))))))
(br 186
(br 135
(k 4 5 0x2962c8b1d4ce4a0215)
(br 153
(k 5 6 0x2591a3a1020a4a1e5a8d65509a8d01c9470fd)
(k 7 12 0x1f23dbeab45a1b6795d7d007af7f229dc780f93b07276ba071f0843ebfa0e3c5b6a01e160e11c3eb414672b6dc741449abf63b11f066b3fb5096b50f80a9ef41259c3e8211b48d60fa29d8453b1691c49413f5b1a279059b68e05a0842f6fa059cf62bd2391e8255bd9d8827eba058a25a0d8b4af769e67d6b49546b34ce553b20cab2f3f0709)))
(br 196
(k 7 11 0x121f4481404aa924f60ce0cb202ee609aaba0497b800889eb24e43d074708b02ae80a940e0b6131e0511104009981e240aeef21048602009e4bdc2096c040a89390f901f60133ad81ea49ca0272a9330f4f2074247a763f0723)
(br 115
(k 5 8 0x609791489318c676ba073d0ba7aee1781f5d3b07c760ead1d)
(br 169
(k 5 5 0xfe3f829dc41914f4043b95b1fa60f9dc592f4909)
(br 97
(k 7 11 0x7b1dab47e249794e470bd1e76ad0111d4e53c7821bec49699814154033a0f7d094eddc12809dc3dc783e28f01005de3c4c105feeeba76012fb835a179f8775b03edf477328147d4cd7e4ad244021f2394cc670723238aa1f6743b2501771fd)
(k 7 12 0x5fe2f1eccc112abb8043b91e033e21802aa00979e87b1531994245d1987f6a56b28fa87a091b024c1ad1f0cd12052b459244f4b43e42c95bb63ea03b9a02bf255004863d0f97707c3e8e81694aa8e1f952661e83918fee185a1f47922551d01eed8f85a1fb58f13b63dc3fa0203a2398c063dc1d008fead8118f244740fb07d7e43fa02ba76ad8b))))))))))))
(br 196
(br 116
(br 170
(br 147
(br 117
(k 7 10 0xa50870405a7994aea3a85d554321c511a0e01858275b03a6816792fcbfe713a789fa0b034304d432911a86aa1fd0d928d2521b30c329419080a0f8eb094c9f02ba848bf29516e2c3ab9d0c43214fd01fa650ef9d0c2c21885740ec1a56f)
(k 6 9 0x9d55194db70eada1b5d71c6a121d4531d17982cd3214bceb4a03de345cc6afaaa849080300dbc4cb7124aa06054d03b1e1f30734e21bf0e0c2b528a54335750929))
(br 129
(br 187
(k 7 13 0x1fe7354a77f761495875453c829ce3905403e707006aa0af4ce6da422982ba51ae99a6db7f8a148574a1fb4db4ab149a6863a94efcd64c4791407a515294a401e94aa4229dfdfb97e73558d69623951d040d78e63c391f204141f2fd3f24d236ff3341fb3eb61c89daf3b4681fa01f39ac3d7041f33c3f020f9d8798105070871e751901)
(br 182
(k 6 10 0x641faa509ee495358045b293700affa0e229722e9bc787983ab92e40473009a60329370c73f13a55f862b1d0289d013b13e0f30d0415b3f15345071f)
(k 7 9 0x11e3a1b828a505295d455d28ed98029caa8874a1167c0ec393a07261485e2c31d8f1b43ae7c08280bc82da293956730d20845151573a1fbf0bf23fbf233505597a2c288f3f22e98e77304c544691df84e218a9cc8476943aa36fc75028180a1fa6184fd20c1d29cc13351d0153)))
(br 127
(k 7 15 0x528733a14c789e06b140d7337ae8762106b1449730db3f2deb606839163b6123dce2481a4ad99bc961ce47c8b0041a4a324780e0d1f0c10f38f183b61f8983b6bfe3ec23a1ff446004a46d1d0f301a3b9f1e0e806c18ec081a4e809d8f8188a00e054405f668f40e080ef8020dc50842ae6b0c6d2fa83dc728a02296f06f9e0ff8f881c1df01f0113c37305)
(k 6 10 0xde5f7085847202064d45f8c9b91e399c4812505027ef25390111a4310d044e35494254bb31020ade0201496b2c9550fd0d))))
(br 178
(br 66
(br 117
(br 180
(k 5 9 0x12914199517e26231d63ff0343671ce235c81fde7eb19cebe713a78a5a4c092153)
(k 7 14 0x761d8733b0766faa5e2dd230034310c8d9c73092cf8a0f5355d6234f149823732153006bee019f8acbfd83629bfd82e1086f94b32fc253f48c4502b6cfad81727882f8716108e4120729e22127a54505c2109ce514108ffac604b14ec5928c8324ffd3c442e6219b8421098c39666f171d6a659095d))
(k 7 13 0x124217075cd4c0284b380aa984826190242aa614c3c4730a805732045453729629c2b3839a92a028c9ca5ba1b38ba0ec256d64dc0fb03eca405b714c2b298e806322e9214c2407da982e337630484c103a98e817248a6ec11e08ebe81f62905c760417188a67d05f0a32125605a5))
(br 42
(k 7 12 0x372d8185e3205f297f0307d85f517ba8a424ac092ec6a020e8bc64568a04817231b8184a0d494c404092b1b029b78e4045c21ae81c01530059c264c0902443988da125e6420dd9c3a93c43ff02df1fdcb8b660d5b4e5816f04808552b314676f812905)
(br 50
(k 7 10 0x1026a8a0497dc5d609fe83adff260244e0088d744fbc1bb0120fb0de743ff768a126ec18929a8dcf9aa048a60e6a5b85d2418dc9fc01a1b39b8523103a32134a56006cc5f83805cc39db856526e00df4908098c38256f398a43ec3a8dc6c536d0905)
(k 7 12 0x2e6e010653e1b9540fb5f32b9d0d526005537636802ffa6b3e19cba27372b450016d57b8c9b15c8fbbfe86e0dcc4c501810f30507422849a8093700c12022145c1b51516b67d096f1930041b832aaa5092f01c0940695f49345054e5011b359f10a2e0fb08523350a4dc1b55092b06f1b1487d8020855403ba1086f567ea50905af))))
(br 186
(br 66
(br 94
(k 7 12 0x29864190fe6a1a298653c52c190f11b84137368798a6668031e8721c303509530cc280fb730421216034129604c29a80d29037247f5213707dc334a19c350d0253c52c4f069b87f64202b200242ba2bad)
(br 226
(k 6 11 0x490970e2da988c29a1e2c77d6020191ca78a59d64202372487986ff5b0ca7c2d9b82502846dfeb6190104d243cc018943a6e490066ff5b0c80b7cac8490849412248187574af2bad)
(k 7 11 0x120ec094f14b07612420207da480329094dfe0204812c75f917e5fd484dc851e81201276b6b23d03164341500a98641c5d158095d0f30ee7c3203a125ea0e80d254f1034dc04408e894762a06948382b0dad0ff)))
(br 146
(k 4 8 0x15e03fc2c14934faa4398fb97cc1e60a2b4559)
(br 50
(k 7 14 0x42021140a024913114ddfc2d809e85b0c808dc24450f4351b8498aed1f1042f34aba018244f517cafc88a6e490f887909a52bad11f020567c6c092b00105d504d2f77f52fbae40aea8ff421015cdfd56d4c0502a96a66a858683f8ab0cd464210694a0789a848867aea8a0852c4bb110c0489a1efc87e903c4968312f212fad623fded07)
(br 180
(k 7 10 0x8109f2067618824ac009e829d5c28481f8d848011bc50300300702ea13266a1e87b261f9e40e3dff4008d874009e852071e03ff8a368f050f30844301ffd6a7aa009030554cff40aa9eacf8815530ff5b23)
(k 7 11 0x4013d16c32551bb750a24d0d7e4d209a8491e051040154a980a0f31e05b1528490ae9620dc276caeb4370dc3f4150fb174b619066945b29466e4012dc84dc7f50ad721fe1629884036d93e8a055b230959)))))
(br 194
(br 66
(br 180
(k 6 9 0x675843b0ec01af0ff4e8098d450042e5ff7797c89a354fbbcd52db3c1a9829b9848e62e0a82ec29a04c2966d30480114c5f54675b0ffaf02e251b0e62e095b0245317619d03)
(k 7 13 0x2a685d24313502a209aefc246217530126a0750a2e9206004f401018b873012085c2400afc24820043e600be8e8b76482cc17d1d00f3802062fb60b93e021484ceb0862b70878a2dc85cc041080f28ce532a40c0116c43b69d610959))
(k 7 12 0x3d5e8019f02ad8010fb00521ad852212b67095934d0a1700f70900909e804f2bc8860c18842038ad31046a12a60b83fcb6048d417c59f15816d746e7c573a394040e808bc78c5010b6da2b0905030708fe508f0785648b818174105c3c407b8ba586223c745e154f040b958040a24c013b15ce80f674067c568a05c101e60a0fb594f))
(br 146
(br 182
(k 6 10 0x424a050a474dc4e8747c35451024a0a021029602149027101370fd12416108084680d2c42022692c42161a0c4745bb98a41402c0809bbf86701e5)
(k 7 10 0x5ee4986d055539104051cb38724202068c403150f404392fe8428619d7c47296821ea4c424be70fce242c3d1f983b9d0280cb83e2bf2feec372f0da560604a2e323b0101dc90b006341d80cb802811582502d2c42021e67e20065e747c46ea81b2e314f46d7f0799f885681db0561))
(k 0 0 0x0))))))
(br 158
(br 114
(br 129
(k 6 8 0x76b62b10606015b411ad9dec84601acf1f2c1c1fcd06a247931f40a29133d08335752487502d58832135e5818030505f068b491353)
(k 7 11 0x597dc09042f81829922685948a925cd4e60f1545e0226fe1ac3fb26030169e602b146b97555f0cc0b1b148424393010e6a2058e6728e61133d02f2aa480e3a2540e51490eb98186181010ac75379eb24bf37f68be2cd54ea7f03071f5ce0f904c52aa074f59206c30a02abe0af6596064a750f17))
(br 82
(br 170
(k 7 11 0x229fc120ac190913710aca44382464c40e9e8242b710aca4091bfcd5071f9b63c3f024ee7c092b031f3031c50c5cc2f1090c407091d1900a0e9f6d01d3e7e3ea0e84a048ea3c64148256e7c17c0c3ccf092b7d)
(br 178
(k 7 11 0x781e1b0500c09933b3e8be936ff07d43f1dc9809499d8531e81a4df56e7c9f16c0f1f50503e206933b029f6f5cf87526053f0707fc12dd8be7c09027aa0e3702e621b819f8127f74a8626e3a3ea02e5e4a048e9725b1f14fbe8352505e4a1d1703cf64c64108e807afb88c852078242e060643c12bf6078243e5f4170484a290f932b)
(k 7 10 0x4be612c9800f24dc3c12561595262084e417a90303c2b175fed052048195bc85f6d8183e4109485f0fc7d4fec01bd039f0857e5f5b02e7e03e4c010314eacb15ee5cf976186061e3104f4893093b5b0723)))
(br 170
(br 129
(k 7 11 0xea1d8f0dc140501c62d7661b8e42dd780a9f2bd7601f4adb686405e4052288a1ca7406466a08d1d8f028187726095073a8ec0988090649ce815254c712488a3a4082b759d0763e4c1591507961d293d)
(br 147
(k 7 10 0x394694c6f291bc5b038e80e1686026582c02029c55445154520ab701c8a5f71430ea259316616537e1e2f9149d3c9453d40f0cc05c4fa32c166a14aa80a921c7a406cc14aa92402de198297f0760e3c8a05805d2efcf7313)
(k 6 9 0x10672aa4d0e89a020560a060582f87c85a18010f902df8063989ba653926e1e0fc768f028180f271541e00a68181cbc8721686626e0765503185d2036600654013973137f)))
(br 178
(br 50
(br 126
(k 5 7 0xb93a03d787824ac1f736c7e35f0219692a6c91b)
(k 7 11 0x75311f4ea3e928181f53e9980656520126a9fe5dcf856e20e94a2807310cdc445878c431df0fe873114d980107818a5bc29062dbba129fe0d43137814580f7118b68fa829b203e2b606fa0bee069a03898fe491be596e5f2148921e17ab330140f030142411a48066e07d905cb30f18a5e6125f202e06de09ab2b1b))
(br 42
(br 94
(k 5 6 0x3c011b1fd660e848980f92b2927c9d05c2537811931)
(k 7 12 0x760641c1ee38fbc08cb030264c19198661903019031e80c9c08521872c0cac19024ac37337d9d03c2b0dccdfc2b090179307052fe171fdfe4173d330df120b83c0c1257b203cad263245c490f330ac24be45b166020907311b37c4a62863be9fe155fc1e311f50638a090d4310f1961f063eada039be094ff2b06efe090cc5629d906ed90f0497c87f6d311b05))
(k 7 11 0x2b05009060302914640098c386f01046132b0ae2c372a8c879e86d1dad8640db74141b1b414c5265ee0a4ac2b1b1b46d1b1c43ea1b1b40f74146d5fc9c18dd050e80a9f3114a28482909008322b031540497cf8e2292b4503b1f8818067ab600276b73e07824ac6c5fb2d83a32598380781019317)))
(br 186
(br 50
(br 129
(k 6 10 0x1ec7bdb1798071d810be426298be40719032ec56ea291b056f60e8027bb63dbcc7852078892433690ee8dbb6248dde4493df68283a1b09fe9f6d13c46a0e622945)
(k 7 10 0x750c254d010054d358180514e4863b61b415e43145370f014490316e312106cb105790a4628a6e029e473450053424818740d8180a089bf81a80e3a8602046866b5f06429457683878015f0968a0e249ccdf7eef133d))
(br 129
(k 7 11 0x426202898012f71cbbc01411269f3fb23cda3b5b0c908721198a4eff6c14cf8525607d4775631084763c45898820f306c0f741474a992c8223d06fe4e0c1915a3cdb9300c521e2988c921d856b0746d10aa60e622945)
(k 7 12 0x1d1ac0c228c8435fdc55e8086b0302ff79a8ac94520106c5220c6c940c49188a437af81829b87829855b926bd2d8231d059b4760e020529614dc44a420a1281bef9082818cd2510ca4ef75930f3d)))
(k 6 10 0x9830b80abe025f4c41dc781f9bfe3c5ef469affacc825dc6ad81e560615a7c5fbd0be42b7da3b51e060f0ed17418140c24a6085c41d2903a020f033d07))))))
(br 102
(br 121
(br 129
(k 7 13 0x468a47e065ce1dc46b0e61e200d0f3111500d582a0110eea981632f74ba73ac838e602266ea05540c0d1d6040f3dd01dba5223844113f1c774116e94df87e829009b44fb36aaee832292ab988e1b4076f3cf270447d46d1f811d)
(br 155
(k 7 11 0x10e4826a2c442308ec555fc11129ab38aa4d042dab6084e42abf9ac8cbc1504554e72188574af36845ac1c0c13a589a4204e9647ab10b688e6a0e38a00dadcd3516221a205445ee40a281a83e5fc062aef13d69de1344464a6a3ca82125276d010250d47088df8115154554708b981e20084514cf2d1149423891540200ef8ba457302dbc9c076b211d)
(br 153
(br 85
(k 5 7 0xac021384e9e4735095960943c529612ade34dc3f1c82b254d11)
(br 52
(k 5 7 0x2703c2c271e51c0943d2c2cd415a4735250f37035812501)
(k 7 12 0x355ddb83f40adb8a47406e6a1e23df804bc48166a688eea4a15af2222d056b29f2e33b0436a7f93c9c073aa2d1c8b22c8b45079938b6bc751a8dcad01790132992c9c5947450074b01d1cd4ad017976b7a5dbc436844fc11dd1c43c2b291ec020588a9853270270f009b8028e5e219adf9e13ded1a3f5909d7c558bcbc4810f3454d0d4476d7525c5)))
(br 127
(k 7 12 0x1b5103e2c1aa685a4f8b378cb89e155be76c55156cd1444912c2cbb351df05f5bbbf02c516f838e85f9841f7c05cc5d44a54c207883f4b7cb0a42b0387a59ac9a215901fa1387dfa397e211396ed75a0780f334a5e5bc17878077c270083f4520ff884510f50849c07892fca43f144489d441b0bc3d6fbe224b247198b734337)
(k 6 8 0x5e2cafc9a67c55504e5d11286b20e37af81835bf2bcffa0d624ffbbebe19cbc422b3ef9788626bd81ea4d17c85640cca81c275f67c525)))))
(br 101
(br 84
(k 7 12 0x2789e22018349a019088eea26bfb78129e878aaa547294aa9652908422ca7cb84271135fdbdbc467c58fe9a1b83c37140dc3c8e77088f980f3167c371f707ce7af98f617886e9f247de799e3fe6a551345e2229ee62388e67a8846471f31446c5167abc9f5403dff83f67c0352836aa117909)
(br 108
(k 7 12 0x7e280f31f57319a2d3ab784ade2c52ec1e21bf3d1cd4aa26986de268bd8ae66f020dde45a0df3d1c07d83f14cf03f141f56f4701f8a4f5f1e0a2de226e287a6a554b1344f62e187aaa42137141f573371b)
(k 7 12 0x1dc45471da12c5273fb07dc0243fc054a3e1ebd8120fbbdc081222ba8f2450f31f5354c25791de62d74228dd4a0e63e21119f3fb022f2259381e5e20887a08848fe18af83079bfe2d744d047111fc3c18fbad)))
(br 146
(br 85
(k 7 11 0x3c2c7207b080fb068596e6eb203ed34aa371fce5442d03c02551b83c45f0203ccf5821ea88d99802efc4dca2a1546e4e1a0697e08979edb9f81a02692cdc9c3c4cc5e019c4343c0ddfc113d2fb72b)
(br 52
(br 168
(k 6 7 0x797afc17ee8450bc90102c0bdb228682f03c46c0b0d0f021dd011144f31b0f3d3303c9217c81a1651552b)
(k 7 12 0x37258370f2303c4972e5ca6d122fee4079987f8799f89920685884078f4cc3373b603cac5fb17edbe76c0d4e22f1f767998ad142b01e01375fb794701e17adcdcb7551902f24b7a83c4dc01079e9980fb10bf39eb7232b511fcb72103ec6a55150c92f198272f2b370f59))
(br 30
(k 6 11 0xf25f0407a58dd6419b8a6f0102c3db40f2b470022f3303cac0587b68dab2f203cbc401078ff8ac752f4506e1e009961e1fe07d9961e2db046603660cb2c392a8a87233016f51)
(br 63
(k 7 14 0x17d5aa87e81a2a1ea544e1544ade69a2ab34e25e203582354d154870c2f589068e03ed758242ea021c123859e998089213524dc3260c7cc9f10d0eb664aea88751f328e086e8e0eb923e63ae091cdd64a8ca91675410eb06513c93b68923a9e8926e660df3c09c6cdc1a1bb79a69d4cf8b2b0f)
(k 6 9 0x21b70dc476d1583733cd2487872022a81651111863661c09983624c08a2227e2a078ffc4900a581ebaa2c7cc1e7b607aea3e61108c2256004f4cf046d2f987c1e6790fc0f2b115997)))))
(br 111
(br 129
(br 182
(k 7 13 0x111681e40844b42d1e47e67b08c0a588f3c3ab0cac113f0434b1b8971fef6010fc473410d76b47e2b8105aaa335608c075b811021f53f1100a98dd37734758109cd6cd1d604bd6ac08c08081181216d)
(br 193
(k 6 9 0x2f10f6d124110eb02da02a62b404e5070fcc4620838eb390e3352a1eae6088a8860fb398085e22ed68560f966868560fd11f341c3c2c47011ab470441679430719)
(br 83
(k 6 10 0x1cc0f4f50ce1e7f2079b856460c94417f9f8798e63fc30bc0237df1b0474908ee8df1b01a22be214444fe5cc7307d8bc8408d680a98223f91b82237c3ab09e6026787d3ec1df2041f27c36d)
(k 7 12 0x10842da1e58247288a279238f2460fce144e5822389a460e82058a2723551cf22307951ec710f1cc1ea23df680ef24e04411431b9584eab1768e27816ddbcf004790041e6a6a20bd59f2a2593e18c707105ec475309de403bd82c03d41c6e7b27bf71efb73d0c790c8fcda0783f1b5f136a98f6791d54ebfc07d958b4c381cf215d))))
(br 153
(k 7 11 0x47751bec54fd0e811d92500f8bba024b8fc54731c52e36e2866e65e24b8563f936e2856e69a0d602058a60f629e21643e3ce5b641c2d3bc9c2d2c2cacd3cc277337df0f2cc4f8080e1e3b8b2237ab3c5022da0f3120e372e1fb7c1bc3737f)
(br 125
(k 7 11 0x2992e768eec251df1b06401df0042dcc5112f7c510aafe36c1ef90882088a8daaa398e64211836700e6d5512b93069a11c2c462a98e23810443f41dae1cd90e6161e62a8aa7343045acbc421a58842538b68bead55df3d01c477f085742d12ac84ead2088659bd104550384a5eb367be469340ad277d0dbc0077c560e09a4f9e662f7337)
(k 7 13 0x35085279402c1d9c771557f41b9707286e626558e623ca2a1446c511ca42372d0eb9e8f022c8b457ac938812bc7d5e51e3c28894ea0ea3eaf31e769446f3c628dd793e06fb47d4b48976836a272a3ebc225446c7c1087d9bafe5bbe0e0858e7e20ff89fb4f22adbc2f17311ad0516fcf146bccf00e3eb5e1fdf022ce0fb0cea424dc56d01))))
(br 171
(k 6 9 0xf0080fdf7f1fc1fa1a3945441894f404469477c43c500bdf62928687b88fe0f01c0f3d72cb87976bb8b4a2de25683d07bc80f4b1389037077c2689c5608cf20e27430fc51b)
(br 86
(br 82
(k 4 5 0x3c9baa212225e464070830673513f)
(k 7 10 0xed01f1db65a03ce7ce8977012c21e87a881fae5005be03edbd472e6fe4e025247f551fc1539c1864490f3ff0f11b607d7867da5a01de5da1b4047f592ee0483f09065cf0c03c4ef81f6d8b2701f66198fdcc07e684a8a5807c736ddc2483b25e4397343212db1120ef26df693972c7005bf66225fc663f7307e2bcd095121))
(k 7 11 0x1e1a8080d0f6f4b82a010a6833d0687ef883010343dcc7f3064aa9b59419079e01fa161eda22f3433561203f43c2ff3983f4710f1874a027a458b7c31b62cde32e2dcd4b7490b55403be0053ec1d248054cdf08dbb9bf94a088c8dac225466fd9652865341d24849215500ef8012f917f8aa338607e0452938443f9a198b092f)))))))
(br 88
(br 84
(br 114
(k 4 6 0x10a2e9201a1f2607a79280f1375)
(br 82
(k 6 9 0x62128782e3a2bc0f7068f9c9848291d0641d1f71f1664c0fb09e9f23f1203d3c099341511e6b4128c80d291d47)
(br 66
(k 6 11 0x522f7512de3fc740903b6e498781f6531fe0c4940901f6fa049799f86bea4e8c2a2ce523e26e0274c239464c1f64ada24c121e278243a048f64edc090277d095f50517d09672949)
(k 7 15 0x1f10da3ee8a07dce851090351d04988a5151e0dc3c79062098fb73bbc0907e6ed887311243d3c124dc3c6d09592702087928a4dc0f49471644e02484274d2f7024e45913904dd464ebc094dcc40d53cc45214c78e83ec084fa6229270753114bc8299d7d5109cf))))
(br 132
(br 170
(k 6 9 0x1660047d24d324d24e4430b06b5e24d26751e1f0d51e1a804923eff61fe1247dcbb07c8f46b3a3a813351d8f12401251fb10af7251f11)
(br 178
(k 7 9 0xb85e9e26c98172f0e8b3260b6743e2048447556e402446ec173385a1f15502e0949112f3901e0e8b9c4219682f761d318901f26826e0ea1d7d38898558990ca61207e245cc4179301)
(k 7 11 0x491247c0dc5d2424cedd8753c6a938627fa0d61f1d50623e3d75fb6025242e4c7ac7fa0f9010c6ee7412d4d924e89ed2d00bdd874dc498783efe6a9e07d26a90d049383f824755492278c21d0c26b17bb313701d0902fb6c26213012d59)))
(br 204
(br 92
(k 7 12 0x110f8859111f1d0231e1fd047c04164dcf61220424043e22d00f06e280892123e4e0c23d08c792e0bb78f808366b775f0b4220491c231e0a82abea8f0a2fbb20b02e417f0a4e241011d0fa1cb093802a2123e11e54d61ac2a0fb886c04f7ce02e5483de009ac2aaaee2613a450f470240087a0a888eee1e40941591193)
(br 76
(br 12
(k 7 12 0x23c0483ccd48e0ea881d516f103cc1e809187593511f103cc52eda38521d0491c7d78b4049648cc504938028e12443290108c230907a4602c2188632607a1e702028fb602474491e83c05447c492c91cbe2887e6b2471377)
(br 0
(k 7 11 0x4dd87544a56f1002461e97d50ea23e20f4121d238f162a20d8f8859238f14b1e8e1e60e94a5923c7e78092c91840e280a38096118a028f3a0082408d8404493684939261058b66298f472de028fb60252449418624a37824a405447c49154d6be2a8aa0b1d3bc0955491377)
(br 114
(k 5 6 0x248476b5f2c4b15f507c52449ef08ed6155513)
(k 7 11 0x6c4380918613780875459e2cc1220ac5aa590f32e4351e879a39b65f51bc0953ef0261d46be4c1ede40147cf0f79e27cb3d1c1e8083753dcc584248ebe3c590051c091191c091191d3e42c8096d7801b9004124600d680d3108631c50103af60f70b4c4cf2909270dd26599bc051f6c18c981ec5378082d5309511f))))
(k 7 12 0x1d0483abe589ed4a523894a539e0a4051c0f3678db012d1f1036d511c1f15cedb08087b1021b610ff27091f1ac0797f87c092f1246c4ddc2918826ef1f60db3c037a41f22f310079393dfbd24621209e273ef43a497c62023e248550da49d44ddc3d5983a12118a609273242984bca0a883348524831d0959003f1494311d4ff0f33b8490f1f47936d)))
(br 216
(br 76
(k 7 13 0x52121b510de09510dd784e02e6221cc53dc041b8d4c4248c2316875641a8e8de028e0b2420f07c5bc041887a82e31c5378e8ce18a984a88f88e07d8a0209230f8c782ca487c47e626ee08136a887c64c470f8812471f5e2d0124611ac8310104b546680a4d64311644f721891a3ed893bb0dc740ea985cbe5901511f7fb)
(br 68
(k 6 9 0x9188e892068a2de4f75f094c4047c2486c4c0f03f14855923a7bb811cd6623a18808f81cd1401411f4716409bb07cd5240900482a2471d937fb)
(k 7 11 0x23b08ce425f01479dc08c047cb27e607c5a020903efe0b4a425640547dfcee0be4ea520209511f123c0f248d45f24c7cc934f9011f164fcc13e4047cee02526af71f510a41e3524c256444118b404172fa883530bf86e12b23e2dfe0242888948e8e20bfc44a404044741f01291446c7c40900584231f08c78220256423471f937fb)))
(br 228
(k 7 11 0xaf0f80ed7c980218848fb680b8dcc48c05cc476471e4f0c405938481fedb17c623723011f03c01137761004013bbf8ee1be4c0424278f926ee2e05c7c8f093b625918f8080f4f0fc98fe0f777d23c0a424017d271f24d3c07a78027513773b59023011f3b81f7f0483e0277596ff)
(br 68
(k 6 8 0x674188e8822718848388e898c4047c751545e923f91c829eee229bc40fc514cf21203dbc40fc5470ce27095993)
(k 7 12 0xab5e8f0f91e1f17898c20c2031f5e005847ca52602a3e3a4e87e4c37774f031db1f0234bed8f808238f168ce18a98f84846ee0c47d2607bb8ef8a33895d54981d0131531dde424015c8023e21e5045cbf66a20d6bcaf295e63c063b6024a3e770dd4a01c50047fb90bf5f4b66d347005260b8f8fe07dfc2e02776105c0f77a9597d)))))))
(br 109
(br 186
(br 129
(br 126
(k 6 8 0x229aaf30202d246c6dc786eb44701b0f30b52926bcfc0da7a83e6ed2c5473c3abd94abd4ff06c2fb11ec75a54f740ae87e759faf7d)
(br 121
(k 5 7 0xaf1b1ba3f7b2d030a52f7d11c797d8fd300edf813d91e4fb351d)
(br 101
(k 5 6 0x493f2943ace0191cbb0ed2847bb490b20c8a558788161d217b)
(k 7 10 0x6b02e7c070a63ea7d19394167b1f4d67cb46e9bafaba085e5ec05875f47e6b1e2eabca2289680e3a0789443a6a20c1dc0a7b86ebc10a9a8a48f87b8f20c7645bb1bb1e6e8f9ec7e01ee966a6e80968194a7d0f88797d0fc767d5d02dbfe3c0b038f8e8162c8f88861f319c161dacd783a67511f4913))))
(br 143
(k 4 5 0x1c80c03471d606424d)
(br 153
(k 6 11 0x14c314b2381e074c41e9607c9858e625de87d0f930ebd8be0fd0168387d582c0c32aa218d440989284125106c4df1a86120ef9bcc952d277a128626ade0e442263e94c6113317301)
(k 7 10 0x3a6a03d722f52117d52c3b2fb8abd21e2061c9b6eddfbd0e49e1ca285a1d8f82d191f8cc3cd441247c0c3b248b40403308eef81f00ca8027386e6144fa3e1a9844c6607f52c81210fef44a89816cee626b78186a930ec5a19cd43e92061e0b4179fcba6a7e06568de5a1455a071f25010fc0e03a880307df1d3187))))
(br 200
(br 180
(br 108
(k 5 7 0x18a770741aafb88a57cc2888d9cf23382ef3560b1b)
(k 7 11 0x3a16bbb88511f05a921216bb8744c2d0b63c251f0491e168f8e9884ebcbb93e511e5560b770947c6c238f01641c70fecea25a0605a4bc0afb88511f478a25a0fa7c440c07d45145a02ea28a2196cf99e2d0fc0988c8120e83ee21b5f1dc1204b74744c23c3c8c0f5107c4478f1127446512d1fc0b0f2a845dc11639768e511f033b))
(br 108
(k 6 10 0xb4460b030343f4611440c391440c4c3381946c4c11c984511c9853c52c9f289089e5fd37a3809025da1c51179d04fab610defed91fead446d24870872d0308ee697137f35)
(br 132
(k 6 10 0x5ffdb279e46f02612a937dc8de5ee699bc4109395104151090a21f81478bb0801a4a3f62a5812de3c05b78251e1f40d81251f1147)
(br 92
(br 161
(k 5 7 0x1ec1fa4bbf83db9bfbb92edd1d0229707dcdfc2e02075449f1120cb239ddb0c04434909)
(k 7 11 0xb2231e0bbb8745111d031e239447c230467b5b5123a7f8117907c395b519f0057a97378aa0101f067f1cc5decbc4711924027b3f90230b6b035fd0f040c515e88e0e8b228afe8a2de06ff6b60faa41f3b8183e3daf4de06b63d9447df043b8d8112508cf2b251039f5f))
(k 7 11 0x1e4248e51023673ca5de809231bd448e088235923c788e511f7fb5b01daf5102e369e152a23a010488852846eca23a08c1622063e03c40b4b232389a231e11846ce1ce48359f72ac377616ef821ec46110313c9d7696846220213dcb446126489f61b0b770052a6734f24673fb024f2675b5104a62a53b825840097b88c6f0fe7a4c2b6018220277bd599f)))))
(br 228
(br 180
(k 7 11 0x26122c87dc5b1b16441b11f5030034f91f38f0264c031ba9d032f9c79dbc8060f0480631278d880f04818093f314b09236452bc099d2f9d8f88f3967c0c04819d889186b25394fe6b0ba49ca1d1edbcc1d0f18103e296639e4ffcaa0f9889d8e21d04b0481a48d87f1b330fee676269377)
(br 182
(k 6 12 0x1d82ea181806019d9f63d2616f22087e6ce6f1244b01614f07c8f0fa5a4c1d8b92686ba23c729cbbe67e3b11258180609939f1991926045fec93337d154167b0053c11133b77)
(k 7 11 0x1885c121f07c351b4f0a400a0aa41762124248c490168362231b7708c0491a68891e1f15f1fe55771869d0f905c8c4431e04e6ee2611af8021112c2286075fd9d3cec4113412172313cb9773ff0318700c5c03009f47c8c33a4867310e80a780613774b61)))
(br 46
(br 193
(k 7 13 0x380982070303ea41d01c04676081d9188822059d8fd1cee0e0611c0c23898685ce4070745c1ac2e601d64239642c790ec7e8e0e0602d1ce477a930b798260d48ee490962e02c32e729d403c5f4764c14c463f020f9d86cab011023e0fc8c3f0f34d0fc773a20cfc4f73b2f1110309)
(br 179
(k 7 13 0x1d03a16121647c00a39c81701614f0969e258848c0ee75751c0fc08590848c8e3e761b490774b2051c24d41ccedddec5d0380edea0f11c83b9f0b212f62c8b63ff073f4d0278fa3d74ec0762906127f3a2206164c29e2c819077911044363b77130070301ea43c11038eacf0ce3b06fa01cb68e113f0993)
(br 207
(br 170
(k 6 10 0x2684d8a09b98f81d00bfb081f672072421289a773b1f838be216e612c85bc0c08574b6124fc1e4c830583f0759068840c1d81807df058e85e77491309)
(k 7 11 0x1dada4c04ae816b73eb23940d1e2cc984e81c79d92e5b19071d2b20183afe1080b0a78c27299c2e3381ec43ee089f479f8388809612c8ab0fa699c1d2c0c975f03f07099323184177b40e0b4b0bfcab2f211b08cc20982f7b7911839d8e67d09afb5a071177))
(br 126
(k 5 7 0xb20704a0611d487822045648e7e10c8d5a05a3be8113f0709)
(br 161
(k 6 8 0x440440dbc5c770f676061e00fd21e41c8e72e62587c3b838183577a9977f0b207790763f0302d251c3b7709)
(k 7 11 0x152394445e1d02cf6ee121647c00a39c81e008bb0a7802d85629e22ca5a7896049ca60cb8b2131f5e2c80276071f2308f13b1e7619077919c093ee088f3f0723111f42208954c21fc5ef60e76ee1bf3cfe218344329886b212ba072358f093f4703))))))
(br 32
(br 256
(br 193
(k 6 10 0x4707c859af3c81aa40fa791c0f9034e5148f6793de403e705f40f9d97888b9822ad2c9865c08c8f5e790085e2220611df64c873109)
(br 179
(k 6 11 0x763a0e8046a0f930a78596393ebc7b5107d1c250e524f64227c0e7e1da8b0c440c2cb1c9e3da9544ffc092100c039714424444c2519efa122280c4a490f93)
(br 207
(k 7 11 0x2c9fe9e40b91ef2065f231853c790b2fa3b51278927b0f13ff13eb20730417b83ce7d45f44f0389eb2018270c09513b1103cad2c868b22e11944264c7b2c8a67b2c98622f20f91853c84c50763e130747d1f0c98a4dcda6044760622988fa45930947)
(k 7 12 0x240b918b2f206131649ac717612a2639e40e805f544c42cb1ebcf201d7f4e60951030c29e29e7fe6080e7e0267c03819da881447c0c9e765e22210f764909045d3093115422044ec7c0c5f85a7a38c2088185f10354afe89e0f9768446179976981d291640c2484a9078d335044941e1a1caa4060f094045c0397b914ba54b3c795d7d0993))))
(br 179
(k 7 11 0xe8b2475d8746a199c89701614f004614f70c20d010eb998e0ea884898036ec8ba63e8e84c988e06d276c3b05eb25a0b824424604a3d786103968c20f83a4c42473a0f88761da48d48cf6a224cfc23a6812a2fa2c91c39513b1103)
(br 193
(k 6 9 0x3eacb6c3da58b60759c72d0254b10b0a78cea90b82467071cc0709591cc12c2461842ad78440dbc8f22845cc310947)
(br 207
(k 7 12 0x25b086217a3c66fab234c139b4bb0ed862324c61c7f0bdc244c8708a1227367b0bb727b5951072a20f6cfd2b2614f0879d338b22e0630a787d032c975820707e0e0f27bfb888093119d3c4b9645c12069601c5c590993231263e6103ece40ec7dcc4d6f030425eecf16d14160ed6d648f190947)
(br 170
(k 5 8 0x24c2b90c43b0c81838091fd3902422849f8811cf22bfb8586f0d23c7612b2c9)
(br 194
(k 6 9 0x1c8b99c0c2cb040e2c81dfdc0c440f0ce729e0b82e0f87fb98cf2e09034b19c0e59025848403078060f008b8f6590993)
(k 7 11 0x3e8c230988f661033ff01cc2594b02f1761db0073e3b006a60483a264e81a5812032107007d2a904ace396893390f65d02dbfa5640b80b0a79d2019c86fe917585530e0e493a92fee29cc392cb78b936229265dc74da99ec3b590951)))))))
(br 129
(k 7 11 0xfa28794ffad0460e473f16439a99640c24e38ba0779133b0c459031908e239dad8f23f1dae85a11a280f2c8184cec473f0701103530220f11d1319950fc11e0cfe4c070e6a7060ff41c46b206769dd8e792889a083b470fc3222065651456ae9260e19796b)
(br 85
(br 239
(k 5 8 0x323521c089de0846ed0192f1117919c7f955107030628e01f11033bc10f9)
(k 7 12 0xf91dfb40f9111840ef20cc770e17510b6f21da88a2be209f62601c3bf8f22e5e288e41f28b2a07c9e400cec325e222d61e41c45330b4227e0047ced0445115441e42c3cc0fb4d19114073397888e9a7e19c172f126819d85a513c9268bbe22876226087c8461dd7ea8819c08ed451cc324e1c2ef32a0d4cc47089f811030047ced041f005e41900c76192f1116b9fd))
(k 6 10 0x288f8b216f6876a21dc1de40c031883e2f188bd487647117043e46708c6a05c1d8207d26087caa4599519c4333f48ce1f2a941c5))))))))
(br 95
(br 186
(br 153
(br 125
(k 6 10 0xaa14998238fb886f1f0daf8a40457a78a044d2b12caf3371b2c40e5a0630ccd619b871619a9b42cacc3188df350b810cd375e9583e4189ad4a28be0b1b93)
(k 7 10 0xe6bf2ec6a16370c99237084e69a062593ec6f8f838dc499a87d34048106e36d7997880273df4500fbe5a3a1b896370a475010ffc501c032588a8e0200934decc1f14afc02de1fa12c0408a8e722101084753c01317f))
(br 125
(k 7 10 0x17fe786c66bfcd7867a92f03e4862c845590b4d352a46ad919c2ccc0597c4d291f010acaf28a042f2b1f1ec82431b0022f9cd27996818073519c6a160586bd9058f808219bb64163e06193d)
(k 7 13 0x6a084723e9e290840f942047c3619c8a511f3b3ea78a5fc0e51f24a61748b4a11986423a8600e4ccd01c0c7d34f4040759c6ca940534f6dc4985a16e49cc16aa9081845670a9d337a7885a8322e3908e88a433a4451d21114a2934d018731)))
(br 200
(br 121
(br 132
(k 6 8 0xb40f8ce87c011b96b08b2c7035e41c430ac3e2aa28fe222ea20dc0e2b1f0e437018e47c0d2b1147)
(k 7 10 0xb4351343444111f11ec6a11e7c0dc1111f02ea281168386a0ba7fb3c374f05c175102ea39e0ba78d84f05c3e2a2f63e0ba746a3c91d3a1a22561453fd820881117bb05cbc6b3e2684f59239453fc5123cf8f8c7289685a06a28f8380830a7d93fc0bbde081c7c288dc7c85112b1d))
(br 111
(k 7 11 0x47940e918dc9a2fa19e80803a1afa0cd610c8ebe1cd9c474d8300e32039cc9e686199fe416d94d1048564dc3c6c8082208d9a5ca4072e40f961ed676454ac98e79070b0f0d0ec191b032360fb89b819cd111b2f60101c4455144190711711540711730f03e563b89a3e76066a3b2cb1b0838207118517)
(br 171
(k 7 10 0xee2e0cdb8350b0c87807c8f811238f87868c207c8f8b8f40430bb80695bbcf83e9e809fc034eddc661f9a1bc44c21bc5d446f470f910c06f4acb3948070f008010665f21e0e860aa117719878aa338507c161901171b)
(k 7 12 0x1eee3943e4ce33c5f3e4b92f3e396cc476f5b1f7d038082ff069d830adb047df40d2b1d0044080bb816366607c11c10b2bd1f05823cb3e020b9823e3a0597b0d7705c74ac010f88c230965feebc0d2b2a46a2b450617d012d07aa2184f72c1636663396e010f5523917510041e275da362ec24e80d391147194f))))
(br 179
(br 111
(k 7 11 0x110d0741121887940400e72e61c94ec8741ae159a8fb01c7f6451669d4643a022e07c0225a4cd42216259969a258442c1c6c808320e2e5980e862cb3a142cb3835cc192f4c207af4f3370f)
(br 126
(k 5 8 0x1d1b807cd07c80e72020fb004d93042c3423af43e473045755a07ca3e68a95967370f)
(k 7 13 0x9841f200e68667e0083c1680ef8c20096514f36607c985cc1719c321e19d648e350643ac205b94e4041706a16190f03e8e2387c836c2025f69f27480695bb8043b8e9701e01e9004e51c5d174cfd20ed4ac807434045c1ec23e603c2eee1d0740400435740f00b381f52b20b8ce3acb61bd4f)))
(br 193
(br 228
(k 7 11 0x8eaaeb2c033b8029f2e018dfa9218b81d3187231340040cf60c5ec021a1eede064ac62118dc0d9c2694c5c1ba781eee110da959062a5170f8aaee0080d770de372c9d194f61093597900c0f4f70ce06451f03c448c0f0341e17037707)
(br 46
(k 7 13 0x5dc333b8ce033a850043300cb87fab203ecac193b804e51c771987a06bbe586e0d808cb0a78020795aa4012a47a1e00e463e1ca39df7c0f4f7b31dc0f03efa4ac723d731e4a95902c0f2b1ca3b7c981e18461df0106d98c32e078e4c2debe00eb21be48b80b0ac1c44230441c070685aa8784f1b01c9e39a399a73811f1bc0d73110103)
(br 32
(br 256
(k 7 14 0x1988e8f109e069e2c7af24cc14f4513de41b294761b9f01c7c039193c0c3b0ff0c526007053d144f7905a1fe07d1d14f2de203a03310d0227a1e9ef661681e2d24d1c5923a7a29e41d4280fb290697888b989e3f13c95ac11197)
(k 6 10 0x610118474be2cb6c07c7032d24c2ad78440c08b9838629300fb731103590730317612311e24f7b303ddcc1e80f365c3f319c6f035b5903d031886405853c190e64c1f368453c110347))
(k 6 9 0x11f3b18f520f945115e41b1648e760e97cc1230021f2594f4506c3b0dbbbc87623663683e5a009653c01c6ddde4931f8641d8f88073e5e200cda191ff851173))))
(br 228
(br 180
(k 6 8 0x1e5f32c0c01d7844c4148180631d524c2903dd4d01e064398b3919d2dd003c529089dc5c036779)
(k 7 12 0x8c5c3dc4da91dc0fb2367052a51700c7c17772a4188f9de341a4d33a7b081e0101ee6e2e01f2633009baa534008661e6ece1889a6735135ec010181b26068740b032b117901e9e031881f69a01bb4cb0f7172301e660f9d81a172b01ea94d930221a17037759))
(br 46
(br 146
(k 7 9 0x7e287f67b3084cf2e20c3c0f0163fb0a2e0748dfd840056c561605df81d112a8c22293fb679b3154c2de02428e184dc3767184841980d34e24f33f868160ba1ff8ab3b90029d61371759)
(k 7 10 0x298575a00e7c032b5903c6a01c3c7c2ca680129170312e2ebe464f8f72e3383dc8c06ed9b7da368ac5fb2e88bcd681f107b9183817030062ebec2ee11ae5b31c996550f5b90840e780f059aa29664c14c19640d347f0d47))
(br 32
(br 256
(k 7 13 0x30a1c49919e45c473d06e1f231692e2ce5859453cd98594f3ca689ece2790cffc78862088626ece13c6991965464c0f3707c3145474d3516e339349721014f0223a62fe46964de227862590b8b29ee232e1e8594f17c507d511f00c45cca40307c837610040101d98f72eb29e08bc88a11470d)
(k 7 11 0x321d1ecb2be2c818974394d876c01bd86e019087f601ada6aca88670f2f8594d1645c0c008744ff0317312303439311341a068e0b83dcce10aa65c10bd94c189fd9cd54d235112e02532146e46c22ccdcbe2a90c21601f8bd261378f90cf666f5b0061af6b2335b4008f97e6a0d11474f))
(k 7 11 0x4f40f9065847a1e30b2479591703b1f066064c2399865829e1083c791703064c77c330238f8c9b4043a620887c0c408673e520d0f5de4dcc2ca38b246031bb67039648d14019181a8e226587f07d50c22f7604564345fad79b3))))))))
(br 81
(br 186
(br 98
(k 7 11 0x3a2980c0439898c23781845b3398994a6e02018066e62fe075cc1fa310d0dc321b90e3761010966a06aa859af19d44dc0c3c27d6d445b4127c1c4112d669b13192fc078e6fee26960e63a26078190a98018ca049f3baf0321fa1d455909)
(br 66
(br 94
(k 4 6 0x120044c640de14ec12525281231351d)
(br 178
(k 5 7 0x495812760082524373e8260f2b0ec0e0209292dc03c3988a5a9091d)
(k 7 10 0x92490a092921475028f09a27980824a43a7636a3c760360612921e8042f10af0c24a4310855629091d0ec2146c04129201e5606178857861252024a4743febc7b528ec06c0c25245580c2437311d0032bc32900d4f90494809851b5cc7429810740276df2148741d4781e092b004ee141ddf1f3db)))
(br 146
(k 6 9 0x567a078015d419ea88ea1d0dc3c7af21d43c126dcacf6bc19064635e0c407b4317b2ac17c9e83f6462a2360f4040799aa83a3337031af1d01e312b937b45)
(br 58
(br 147
(k 6 9 0x45a500845a5190845fe3a00af845a50be3e202418e9483217c8763c0c10c845212114bfc536e6ca9404a51498641f7ba81975450f93)
(k 7 12 0x69e48186f1d21008eadd00c0e37310d2a40603868d30322986526e1e368149a9b76ca25614876042b6c8eb5610ef6ea62248c8d8525500882f71e0fe3c19810294ff052eb3fb604dfcc9f83517da5074a5294744c07ea1802a662294509))
(k 6 9 0x11e0ea948c3d14c240494812621f28a1e8011e8ea1e1b97cec81275311b03a197f0dc3c190e9e8191ff094551)))))
(br 200
(br 121
(k 6 10 0x78379fab039682e357505a2b510ac1cb21211e9f872d003872d070109e5110c1c6104ac968170175191ba12339a61ea1b908877e9f6b707dba73171d)
(br 146
(k 7 13 0x16b042d9f02e922d02f6223c17702f823a05c179506949d43a879fddc07cbc586fe3a560ce0d550088a6e1e204045c293d3305a169f997203e0cd6173f33f1af03e57e1f19d7682e379e85eeb96105ce5441719ef47f0bb0ac962114719)
(br 111
(br 149
(k 6 7 0x563abe8092f91b01e475e048b2521d02473290e918f856812c9767d0ebf83ddcbb06774e61bf74e6521d11)
(k 7 11 0x2358485a4fd045ac3c07839ac5103c1c0f5f5004e5fc7f0dc3412b203e409231103cd616bf8382b1d8fa88fe0d04aca7ca181a0f4fe521e026566fabccd47647f3581687af81aff96d92f900f512d01ff517f3b124ac7c0fce75da0f92d1e41c646c75214264e868552d017f01f4f10df7c1bbfce9687816a6c19ac158f9871471f5909ab))
(k 7 10 0x866e1e665ba14746f10d067a0201decb22ce9874039f445067a1205df4173b05c740d0bbb8b7470b9980f3d14a020f17710041e83a185c6d7c0f16424218122eb2ee1dd676c090241c15bd81ddf1c1d1d864095903a06aa99c1ddde43905cf46a9e5fc723097cf6cc4a9094a1d3d1760ef259074642544092e409ab4b0e5be73378591f09b74713))))
(br 179
(br 228
(k 7 12 0x102e1f2224e80d2e3f85d022b05d24038eee0087405d4c264c0ba7e8740c8c0b85b4e818f91801dd835e4441731c1779bb01e061aee0e36cdc799705c4fd0e8191b081e03e4c7c0b83c0c1f4ac0c0d9379110241e078b84c6487c9bb81e1b804370f174f59)
(br 46
(k 7 12 0x374a40e89adc61324e405fc388a40c070ecdd843752d48781d036e91eefa0740f2401e4808061e2e1fb4c3a1187e3ae99243aa603bc95a0d59930a68f11d78a60ef74f6532fd918f8a6ee1fa149a22060bb5a22771309)
(br 32
(br 270
(k 7 12 0x7e01376a23983a49092d1301711e3c0fcd5304564264c074dc02c20ed4802729e14d5fe6b14d6424af698a46b2c96878293776432021486e5a1efe039ba04776bc50fb2190e98e089185aa212148b5ba020f1703)
(k 7 13 0x21d074242c85a1e170041e370ff232395ef206e763e2d5105c090b80f857fd5fd11030428a228785c0fe9083c2e04bfeafe822a8d780f511f7f99311c1b8786e2ebfa0b26e1e177f902e5137614f0249ea0646d3c398047317079ff806425a214a206215e45fb51091113))
(k 6 10 0x5c750f006fe1687ef85280bf8b2450dc32f2110fb306619b080c3c2e145847200ab417bb037f7301f1368fd6c499f3cc98a62f90447c3a05eec5a3206089dd8e429dde473511309))))
(br 228
(k 7 9 0x3d4f196221f20f40d26466a84f1197127be298491d499c1f0dc26ee0c4043d374f07c1b81a78923777a90469ecec22e41b5208ea54c23124019d4f00faf4ea7bbb099d64078248a18ea8c20f2283e645d51f2302faa0f04c1e15b5435e4444305c1f26137707)
(br 46
(k 7 11 0x970598f03090120760c981729024740c7c5b034ac5dad027aa0e0486703c10ff3aa0e46222d8e619c0e5f042497c8aa069b818643a8c80b0a7833949d4ac67970ff4665d7908f0404949d50a09e6e01d57307b099a1f15c867c70d077707e3b9c81a06fe018785993064b959030947)
(br 32
(br 256
(k 6 13 0x3c4f1703ecc18918768e1205c1ea612f8c48c592d304c29e1fe0ff4b49e7e2078135e2c968b29e2784d1d14d52c984af4727bc84281b998201838480f0301d830a1ea1e8e606011311)
(k 7 10 0x1e7422b2db03ed79feace3968069303ea4311eb38ea05c440c3fd0f070b62233cdac93a0bd7b0919526727403119706e06a959274dd4e80b0a7806134381fa1a3a8781fa2cc987e11030947))
(k 6 10 0x2e0681fa590f27881f8766189dc3b47090243e6f81f23e5a199653d14c92bc09026be3d1c9e0135f02568dbbbc81a018780e0c87aa94073f17895aa92c8bd4ef0a121d8643b857311)))))))
(br 186
(br 126
(br 58
(k 6 10 0x24331f89a67879ef87f06bb8f2ecbb009ec4d35758101eb73d09feda128a198a626b1d041c6d7b024675a362acdd21090da4262699a6e27506d0e37490f2b)
(k 7 10 0x838110682360047fd14835286a8a0024f936edc78334f81ab6da8a1e68e408750f2b004425d41a88025903dede42176802212ea0d446c0dcac6a1e01454f029370a4063c364083a758f1f3294293ac086636a21489a93da079ec3d010668f94d3503509d36d45cf))
(br 111
(br 98
(k 6 9 0x9f27c3c0f6286e7bb36981e21fe03ccc77b75e728a43fd99bc04621b87a881e07fe2b4c136fed)
(k 7 12 0x158cc0f10027a0d4b0ccdd3c491d46407a481a52679e1fcc295f1f107e6e07909581e2933af1b4751b76c3cc19a7df41d3a8f986e1a8386e4483b7b80f98e83ef8f6fa13c5d41e838eb6bce786e3a8f4a60ff225e41c5f7b004e50e9788f983b7b0cc05bcebe3c811585e207ef9d8fa0ef7c1d2f11f3db06c322b0921e775e1d829ec87a48563a29511f))
(br 121
(k 5 9 0xeb1e730f5108f27d5d9484976308a5fc0403bc8575e146047c072d1d)
(br 101
(k 6 9 0x786efe03e49370f0fa3e617f0bb5a4787df4f40409bf81fa0980adcf47406eb4fa3e06c767d1fbb1f4741fded8ec473f06e16797d8f09)
(k 7 12 0x5b83c0f1e808560ec782b491f092ecdf04b7a97d456078788563305b1e0c97f87c0484010042c01194b1b03a120f07a09cf2383a3e2d017d096020f0041ee25b83c30968960cd98c2de920236be2dc249b879996e3a1f4b41aa486466360d8a25a7d1f014f)))))
(br 200
(k 7 10 0x584371dc3a76120b8ee184dccc3c33f483e40b8cb080a7812043ba0203d9cd69ee46609ac077f430070f0d1440783b5a0c246c2900383b206c04ea32048a286dd398e8b818330ebf807030f045d21cd2d84040ac1c4401510913)
(br 228
(k 7 13 0xa41e92499f4040687c8880600cb80b030788022685c9e3bb83a01074024b03053096b0072aa94d9323012c053c00cad2622f200bb86ae89223768a6230309b382f729a9590ee0481d094b230300296008333b0f374f6103af21b43b9f15bc81e12c3fc7c2900b0c9a22461485c1eee0604accdd74a6846796b9307)
(br 46
(k 7 10 0x1304240e80b08198783e4701e9548330f06c05853c0e8053c00ab45b0779111303dd216d640d5d3385323c111c5b2301de95bc73741eef20e12a9933041ac27a40b0d07004527106cdea0f10b0f30041b29044527e14817291f1cc5222773a078041d918f876efbe24d3c1a9d82e56ee01c241a01477503)
(br 32
(br 270
(k 7 11 0x1d090cfd20783602c2a94f1843080cb802617304898084448ca20856d1c255326119b40e6105eec23a48dcec2780e46361e6304c2072d0dc0e05b0b048e745915206aeaca78ce1364f040083d6c1c8c3b4711254c2a9024dca97b5103)
(k 7 11 0x107424549680222260c8523a0c26e1e6607c836c2029e1680e0bdd846473baf06c4247791ec09375100386220600c10a283a2e01afebff83a1f7f905c11290b090dc15848dd24089d8a40c3c210fb93))
(k 7 10 0x6a03c0808ce370b40c3c3393404370187e289e470c29e032303e514032780f9934715a363b777900c01c511b304fc10f93b4a2c20edddda1ba88440dcc490e93e089b47eb62887e60ef3260848c8e23876eef2ed0e676a2288881801511309)))))))))))))
(br 190
(br 168
(br 82
(k 7 12 0x3b0ec073ed113e06d12300c125d1341c26a14eddd6c630cb892b0a62e009e8245e2baa211857b2589deb534d10f412d605ca49421c2eba06c70afa4f8140ad6be8772531415b4214bc15250302f5f011f105462af92bb9d8d82e6b1f454c66c8157d5d510d6123eae8066b0a6121715072393)
(br 98
(k 7 14 0x7a595d5682a0e2243f311ad8962d76def64230f6951531da8425f09c4d89987a00e7dec0958c2c0a898c53e45f18824019a9274d2f1217881aa788060115830255674311558e16d53fc05a16d4438909f7bdb07c8b540ed83e40c840eaa96a754282c04c41fe913b62a271e2ba2c496b5f4770242a2502c4b1e31207016b40d03ec17f809540c8405131f4975b5f331b)
(br 114
(br 126
(k 4 6 0xd492010044ad612424022a11817b23363)
(br 86
(k 6 8 0x6894c616218ec674905d54750141c0755055240c8431c1c142481eac090b151302c0544d880b8a05a55b664adb785f2e5029b39267975f)
(k 7 11 0xc03056d199926b17c942a76148319480912575e9d32463028ab9209b3948028d1eb88569d0ff56636d2488c6707031f39719c6749013b2ab011184604a481202d601621550363006355f0a95d1f11240901b113157d)))
(br 178
(br 50
(k 6 7 0x42ba0c57463932246c9403958a93d330504312059d274f3a9ad853e7118391223013ce23535d57)
(k 7 11 0x31da8131219ad80f33062da0a02ef81731866b60ade448535d0397d848d90e19c160e951531c9818caed4d389d92257431848d9df05dbc2b09050ce246c03a5454c72604ccec902f93cf8e69c484609859d2748579d4d6c00b9d4c0ff594488d740043efcea614f9d6c29ad918955bc70757af))
(k 6 9 0x17ac637763187b8056f1ca3606be0133afa0d8398817750175bb518c2e567282e56360b82818128d5357)))))
(br 180
(br 186
(br 98
(k 7 13 0x9a2112ca405310623f218976063febe614cd11ff031f50969701b6336036c574558c4bc4bd73e27c0c03335b17c75311900c323fd11b07505178981a52429885e2918cfd8661917cc051b9f01745bdc68828a43f8298979cfe82a8280ae22f13014859b0173e96520c85f3e06998140507c47d6043d1ff03c315e5eb5015b5035f33b)
(br 50
(br 79
(k 6 9 0x24a7c0c9333744d40d12da3237615c0cac6c290a43f91b7f543bbc12c04f44b093f818284fab8a4355ffcd15d27de0789335098745)
(br 235
(k 7 11 0x1ec02ea0a9480a97a82f7ccd754901f625011264ad1350152f505ef976ea925e637d24eadee36019be162e8ff544731a8fe4316d750db369a1fb826b168cd80629410ba7ef1a5e610853065c9e41f66f9a8d9be589fee043f2e6dee0a09856120244c290d0b062da33b9cd41280b79a68049fbc9ef807ec0809b429189a81f65ff26dd6ce02c3b7b8026d2f37545)
(k 6 7 0x3624cd43f2020ce2a72660eaf246ecd8828ce3f70241f7ce04c2c9a82025d4320b8d0128aeb0520a49a2a080d758d9f32f3)))
(br 58
(br 258
(k 7 11 0x4185b0c1d75091df7a7a04af43540c195cac2b0f5fcae6cb7b98e5b31f64adbd0c4092f9024bec4fd4c74daf5b20f63f45e9a01a0bbf0c010cc56927b3b1b1ce10424bdc95d902612b7622c42d0a0e5d50aa64d2f47f75a14c5ea4b0941c707a9a3b9b45)
(br 178
(k 7 11 0xf604c72b15c0f02c240c7f330760626c3fe4c66b60ba1336096133614dbef1ec415d0a1356e518f5cf8d8b65d14fac5b2443d6f533f589b361fe0620fb19cff58a736fea259fd4258e5beec4210243cfef1d145b6c89b365cb6425dfd8845093fbc705)
(k 7 13 0x14cf2121fd9e802606c5e4ac0fef1c7dc2be29bc7e4141fd864f3020bd76123d1a82f19cfb7b8de018a44a9a0f412049799f8553d04a4c283d2f5d80dd4fd410b56073e2140cccec3d01e060987a9b7e2de06e28a67991102ea01a48a4270c6c915e891194f8669335392ec027a214bc93bb09457fd)))
(k 6 10 0x1262b03ece4013d03ea1f7097d69b9f832e848d8121fd81d1f7eb4d96dec095505652311c452314ff0246c810547fe4cd51410948d9b1162df8e149fab7b922311497982629c305))))
(br 114
(br 126
(k 6 9 0x1e078045c0da0424110f15001ad91b1cf2b216c8d9dac536c8a67f62d424ce07b8122a26394bd4fe5e45304c2cce2c9fde885dba4ec240f04ba57615035b41)
(br 206
(k 6 10 0x5d64160599c95032100d2a00eede4ce00c5c0b2d85f46d46896d041fd95051745de72585c5465aed9cbb00dfc2d944c5d3288517955f)
(k 7 10 0x3640b33e89e432b3f5867184eb51119e40c84797382bd633b65944cbec2d022aa0605d545a52026040d1c88b883a8281b68522d333ac0ec544c5f31c4dbe57fc0d07f8ff5d6235d468f98490289816c3248957c3383e665032102b8e33b289922be761944c615f331b5b)))
(br 98
(br 86
(k 6 9 0x4b84a198a826825f60c8d6410cc8cbedff419198331520cb851131897da7c9621767cc33ea37de38625f07d71c6423289980b0f1084cb15fdf05)
(k 7 10 0x2085ca2018cc8c088629551044bc40198ce8a8428bd4258e26836a11846aa354a8429a2f9789d4140b17c29810a47fc145a8156c472a0b9a26705b1c4d04058b817a211ca862c73391fad30b08e5454d10b80bd113411f597))
(br 82
(br 194
(k 7 11 0x32c3e20ed7c553410f4c28620a463061e9bd472076a00a1262188422a067e3ea1882ee50acc40c032f50f63b16a067e2a9a0040bcf82f6a06ca418507e52316880a6d084ba1eaf83d7917b5031f597053d105412179f030e50485e7c0c1405188b607cf81b68152ac5f23e206763603d34268194976256b0ce4d0307a089201b88750e1704153093f1593)
(br 178
(k 6 8 0x25d76a179b2c14ef65bad944fb289b5b0500c4a489373e0ada0542db28f8819d8d8298485c29849f86413951593)
(br 126
(k 6 9 0x2e53401ac9484ad60a76a12174f981267268fe7a409c287ba082927ca04242e103060304216a6127e1915)
(k 7 11 0x833a8504cbcc0a8185e2ca6c0ed4ec2f7015040530d7d647d4196067e9a2b4a44d059500cbe3d80a7e9a01ce8a80b819fa083f4aa68326c82e1905c0e540b81deda8a80a6885c0d047d65c0fa9795a4105e3f9030bcec542f8090a4d03259f064da3f20fc9b5b4d07e265fc3051b))))
(br 178
(br 50
(k 7 12 0x4cff72c1440809014515930cc2fd885f67ee2d9f88284a0595009cb18826061e26c909d69fb132d6d946c130243ef9619064fc47ee1154c3ee195d004b9a98fb867641246cbb45004123eea61246c8a1f767eb03f2193f74dbaee424cd514499a8153a8967c0c6c197cf627fa3f1055b57)
(br 58
(k 7 11 0x1943523412912f304f2c140853e4546598e7fe215b16ec45b085367e32a0a0bec0c0a75a6c17a90a6cbee7c0490a2502bba259f033b5b651b09f240da8451343b1e54564c07b857ac460bd7ac5b23671738e1604d1a133634dfc04cd54c04c0d559c2594010390153058b8defe0594c1d81808ceaa13ce04d6db2013099b5b3f19557)
(k 6 10 0x626d22979827960a0485c8fc484bec0b179b2d6c143f16c80ab72a6587c42a5f1893e5f60285f266b6ca36438299fbad53e12951593)))
(k 7 13 0x10a109341418a28424d051f50841e9d8187d42917cc0f6d031882cb86765095cb1707cc26c7887f5620a6b03e30aca4206195d72e42adaf87503158424d05311b2f4531d914fec1b028092b029fdbc8e5b15ea34e71f9908028a025d49a0a1d5148d1348414fec0194f97ae7c01cf8ea0a1f1042ea85e90069a75155b57))))))
(br 164
(br 114
(br 126
(k 5 6 0x335040046e3c408878067c940d46d02160f15)
(br 206
(k 6 8 0xfbc9073921f205ae80d4b0fecba42061042c6482953761ea7d779c8b174fd448b78e70d2c4c2b758020f0687c81a7f602c540b9f5d5f)
(k 7 10 0x1309626822f884965315084beca328ba2590cca5242218912f56b12c8236b5c58021118412965483c12862a263586b4b218a9957c6b3281d388a80901489789821858a994a42e858155d91031f5db02a2ec58989f5f9187aceb5d2131415915f0345d02d925242489341abf6217402de574a484610f416ba0c3237610a02f23d5de7132fb1b)))
(br 98
(br 186
(k 7 10 0x14f65363f2330bcc85246c47455026fef666fa0023f2df627d43a3f20d894cc488e92202ba3e2c20bc241ff00bb10bdedf5740c9f50ff87e414152aa44f6673e00802360047d421048d8ab12d8be81810c39cc4a439cc4b3fa02553119)
(k 7 10 0x627ee0cc58259b13e1f99bdb1bc42e8082501b11f98b7d06466099feb1c5d63862042ea1f2c79fb10527d41f20517c642f8c2ba8d01588fcc58d8fa08ae4034ff252e43ea17d720cae9fe8ea6fb0f91b051f4325d8b97))
(br 82
(k 7 12 0x9f122ca04894cbb6fa0637b3e1f90329d2f5042cb0a8bb11b1220519001c34294cf8bd9f0c4646c657d9700d9fc30a482258500d9fc342dec98075747ccca3f23281212cf87e6145f0becb0a0be569fbd4db17d162ba0544a060497d9860a06892257dbd9f04a053130d7c648b00abf623f236208be3275ae4132f3658251f35cbe958915f1c8725e6c3bd9779)
(br 50
(br 94
(k 6 9 0x51e81b196fb0f4338f90348219a680802d9910be0ae6d342c0f966c8b7d9a9264398b68669b082e6915d7b)
(k 7 11 0xf4ae56810058f8949d6441f913d4a44d619284a0ca44192175eb04a3e286024f8acdee24c93eb2fcbe426c40957c9362f91fcb788409531f14900c9225158cdec6c0cef8ac011f90122f3490c52217982179c30115c10979aa4be5257c6c40101ef22612226ea010321cc5b40d87dd74419b7b05))
(br 258
(k 7 11 0x124912534ac49092125636124be41b13d8289215c24acb1331bec4b27ea5425e197bd882bc8fa1b09225325f46c7c41c92c2c13c9b103fc1ea0263e6c5e406b24f2df72f7a12e3f36e24cac6c1f96f7014534895409492b0e52ae75b8cd887e024ac4abbd24646c7c764025044c04858053449869347b1fd7344987185544f0c0d04d54927ba99b)
(k 7 12 0x12c2c1b64cb896f362048123d4bc8804f63d8664fac0123ee5619b1d912649ae9764919058bce799fd5bd22663647cac4b10f6f67c41ede833d69b7f5002338e8affa12d36eb3eaea7c5f9892464248495922661e892362b021490c4946e7c2fc97d8f67f69b01a825f48d88431f2fb261ec0200deef8350dc50310d0b3de98d93d9145db))))))
(br 152
(br 186
(br 204
(k 7 11 0xccda2a4340d0ff00c2a25908fea9b41090668ba60ac243b3d91db01e562083fce6911b1b46624ce38649ba95a2a78094d8d8cc1d0781e0fd0d0061eb73d006c68b36d3e0a125603a6249869267a8a056dcf05aada7d3fcec5ac2802058a70a3a334ff34c41099b7d2d)
(k 7 10 0x19c1a1e149140d0996bf84f52b198090293d4ac677e1e88a05af27812332d5b3f0090f14983ddd41587a88850907b812a2c300c954984d4f484f8d8065a0156d6a7e1522f38322d780503cf2b09419b))
(k 7 13 0x16bb2026342736220b65a1a012134de5a076a050011f34f0449f6a933b5b05a1a67b208d2e20c9888fa232d0062580904353d75641c904110c46c820ab60375312328b62f71caa624f4fe66278410e872076a01862360a37fad4ed6c0506dfc04d6c6c137d279e99ec9125fad8371a4487abf5b4f9b51))
(k 7 11 0x10aef7592c063d00209311240a079e19d52620baf8881601004922e3197a63012aa281f9af863b6fa0a83caa3180c04929e5ab2028021ea481f9a59a22e020ba48da7839808f53c4e5ac20927a0904b625a04b2d5222060b42212620b49662096fa5a064e156e416df05c113d1840b9e85afeb9b4d3c26d3f41c85a5d88614bb95751)))))
(br 202
(br 164
(br 186
(br 50
(br 79
(k 7 12 0x1082adc10828a805157107405248d80905711304a7a091ff80a963941412423a9fc120a8029e29685352483d010a843958e9d426955c1ec88245d7d1583a1347e4574bd61e8d41257074adbec244f4043d1d01b9a0abfe0043a008d83f20abe60571e121b82d883d1f917d4ae957e415a29bdc0d04d88051f9024ae943e4a415b280b290ec784084a48d4096d0503)
(br 53
(k 7 14 0x14a28520733dfba442c670027b23160480901671041c0f0a43f41322ea0f40449094d00ae2049884375d2ab87b75033ff11e0e244740b0701d237ea5f23df583a8a00dfc913d1d49a1362189b4037b3ff0f10243a0ebd806da0ea060a92420020d05014a4621612874028ae94a62cdc8b2ec6c314fa2916578f85)
(br 40
(k 6 9 0x1ce3c8a8b2b80480e4302ea060531e12030a50a66360a86c048aa2ca4af3fa0cd14331b8f9)
(br 235
(br 14
(k 6 12 0x14a3a00b022504a9e2853524d881c22c049409aba55702b190ea28ea048ffc422fca581e6e160a623aa14eb1b83a8a1b82d881c0fc8ae2cea0ec2d294906159b42cea148747b758f03)
(k 7 13 0x2a13491b00ee601c15243a06106e602189a8091b490be4cd5d80ae66e521480a628a1ccc412014c51483558e85f94b292f12ec03730c51404828ad24311ddf0b00a020c474d4927b368ae04814a6962c0701a1fa0341338067fe09a446d249774ace0a425043c47b0320a09a501f652032f51642c85d42b0ea3645b136806317f303a62298b2c492a55785))
(k 7 10 0x2b0ad24ea2493d4495f11165245a49bd888b493abd8371f907e4912f1085d43510522be2079bc5d88750303cc5b4140121c7400d89481e9ad8aba2843753885dbf829880a0fce6948864b57a5)))))
(br 79
(k 7 12 0x922508414056e028a96e0d711d42b49043ba350502516048ab89f47b0120215550f636a55f9778130e5e260a80a3ff0152c728290808a55f94380aaa12ae0683c4428501a4d6fb3db781e9ee0dc0a1d3d07dc88215d15849223302825540f101484051e9b81f9010ec2aff84d3d04266360f47e48357198ae3c5f3026c41bbff9c4a5217f1055f929)
(br 53
(k 7 11 0xa164d4580a7d1d4da3fd597d88b12fc828921242124043a0923c3f3170a04874a50798287881f9010e88b7f228bf23f203879829882b0499c0e07dc8d889204c8878856122bf2fe20a092111e3b0aae0854ff37010e81d04a0884099fd5d0390a0fb0e8fc8ac3adb86c4a2c5741f5070f30529)
(br 40
(k 6 8 0x5d0a47e42f191987f611e8e91e121d6948a1997c6c1f9048746652024bc3aae7ea15c720e9ea2861331b8f9)
(br 235
(k 7 13 0x311d0bf296522f89145404a499a5202c180529bb0a40531450f303c490e808314515df0b00a024904c6731350c5b4f60fcd2c58260983a44396703f4ae7fe0a8c4095701f62a45290f103ec85d42903a620e94c580fd248990e62292f1563a09578504a871f9408520fb8b0f41a8c874c42b57074a5149f0a432563603ec75092908535571d8f9fb)
(k 6 10 0x92056ee7c124bc24ace53317cc0cc5d89b20fc84b5f96cbfd87f8218bb17f10500a1d009480fb9100aba28192ec3a051f97f127c1d1f9dba5))))))
(br 170
(k 7 10 0xc8ba0592e5454488aa2dac2181a08d62b6cae41050cbec2521afcae916250fe8422fbd92fcafb815ab0633a0f98892d8be8028085ea4d04aea1cb5aa87e8688f610871e0626b0c15fc014c246bac8db80a03290eae74310d7c5d2941ce4958d013d2fc1607e80dce8607bb3c0f7b700d0c840c80486ba2edcc6869c7816dcb943390957)
(br 82
(k 7 10 0x13f7a42be93602434067d75a6cac6730c0bcb5fbd9705e618e58589a0484a9ea16bd15214f72a5fa081f9dca6819ab5b8a9047d4055e904f6209720abd970420a85e6cb618289858d625852fb1b07)
(k 7 10 0x22c09975b5720aafbbe8bf2bd17e2c6d5caf517b61086be7132fb1b1160209a48024a5f97c43ce75a5cb97a8b2f402a58facb9f5645f0166b132fb00b2fb05157021b15014bf05ca9080a955f9707))))
(br 180
(br 186
(br 50
(br 79
(k 7 10 0x5870557c050a8130e2ffbbd7dc48f4381fd3fb026c4879b5311464eaae2ed3fd3e3d0341e6a57074ac396441a3fe6828420d1d5ff291766f3811586f3811f727c56360b5dd013d0a5fc290f8f03)
(br 235
(k 7 10 0x637e3ff03ec12310f10c744e504d7c5d087a55ce90993686521b85f2e51b0351093ce5f17fc43e73a9484519085d55c4301283be21ba482ea065ea07e924be448b50104bff91242ae012da37051a21d010a882eb1e062e81a0f33aa0964a42984cffcba87310b)
(k 7 10 0x1980abe0a8ea07e85aac14055f711fc1a521d46a73055716eae1a8dca4219b988d11b828d44315e24f4040f6255c6232248c408514eb12ae058b2d3e729090060a2128b236206806121343ff3f75b1bcf679d6438a7f8644ff129596e4357899f32f3)))
(br 58
(br 92
(k 6 12 0xea1ef35bccae3a9350ca6060483a092b4504fd582dca0de7c673ea07621fd12206be03c1356056061e090b3ff08f0f032f91b)
(br 79
(k 7 12 0x16a7050ebf873ca1fc92c0107cd83b127a015fc370901b01893d553941e3d5ff08602048a8b26b0543d0f43932ff781d0742a122607c9c386d3d8483c09810533e331b1bea71b368563ee350503afe0f8f03)
(br 235
(br 115
(k 6 9 0x15827b89bf819bf2e9e841249d46c874db551424bc0f6dc22a980c25ffcb72118ab8622f325)
(k 7 12 0x6cb1931040c5fa5963aa09852013d0395d13032ba86133604fa625440104892260ae8a020bd4d6039a69896e5048f98a90e625e204509b15ebf8896130365c412cde8263112c26c43fc2e898125f98a9ea87982984c9882064398ef858434b848134887f82c096f71ff936972cc9887a4430266cb2ba019bcc032f30243c4e5934175))
(k 7 12 0x1a809c8520d42c6c15fc0105864f4114a675933510b56192f12414240941434190b26e5612828780642c3cca20afe0065c19893d1ac8a430337e2179d06c4b206e0e5c2402adc861210abee268ff4beedf7b25be700c1217e128b2362158b6bd8103cdb424d7f61c054125042ea8606a14eb6f2e588277a1590fce4a20db86e2143899f32f3))))
(br 162
(br 102
(k 7 9 0x310fed2c29911867f686268170e410629a872e0de450e1a31e12c0818165283621fca46212d0c92af120fd4c461c7f922deb9a0587e8826f701fe1620ba9fa883876221b44362b816753f561958ae311f9895f3)
(br 110
(k 6 9 0x104cba2442de883b2b144cf982918b7c2c2b85105aab1448123d2f3753f510d2eb10fca70c14874149fa8f9958621ee687ea2992f0ec43d898f5f3)
(br 78
(k 7 10 0x2b8296fb17bc889a861fda587a0312c5443570f30ae1e97bc881d2b394e41fa83cf9c0d040340d057e976219e0c21bf948c4ae3d802820fe9b9b9e6218fe06313fd5f30f4873daf884dbd3f90af7a1ed8cf989a218a95f543ce5c57158ae2be915cf4570389)
(k 7 11 0x9a52df62f7912192c26a19869621ae923b21e615c291795cbde44961b424ae0fc948ce0317b87e40900d6db57cc030327ea121e683624183f2523f8fd4c4489798ecb6ae1feecdee6cba4827ea2ee7c67861e60ae7d45fc38026d41830fc8031ff7f5f3970bcfe049fca4059fa9883fe1f95789))))
(k 7 10 0x1d87762008cc3f72447363261582a2f0be0f7c316d091b00229b9e44109e8252ec44b1cf23b23fbd510c14a1e181277360e8ac2b0989451224bb12040b1b890b12b8910c57899fd2f304c212eafd5c10c890ca4fd43f43922be29c305))))
(br 116
(br 162
(br 181
(k 6 10 0xf4120f7024541a26a141642ae90a4d05ec8090524486aa058097d80555144e975015be70f42f2a6b)
(br 201
(br 216
(k 4 6 0x54432c4148105e3e4cfc405f49e8460f5b3)
(k 7 12 0x8c9126a14de3a9182f9c729182d044d42806466f11ca616119fa9ce9100c8dac0b02dc442919fe8e5230ff41d900f75f110d3f71c05a090bcf6202e838e7e20aa143fa0bd55d054152a819d41533c19220191b590c0040e3cb10514c8726177a20c7646973544d03f212ea032303cc3fa1997d907fa46ba14bce820554d229721506fc153a8010aa6c1956e50323b12fb))
(k 6 7 0x23a8575e3a8d8483600e3c6d1b0f310c150b4182eeb5e2163c011b06c0a1e6094011b75af3197)))
(br 170
(k 7 12 0x2987216020398f0300f3dcc1aa7216030efe004bd40300837bfc490a68723bd7e0a1d0098ba8690a0fd0873a050302e551217b90aa60281f387e955481615532740a06421597629158ec7f3a0d60c0ffddcf8ad142987aafcc3130508b0ad3a5390904c09210936e3a9ac88125bc180ca447d2b540bb904a430bdd013d)
(br 178
(br 50
(k 6 9 0x8a05a99d444a1818a94504c2e06be10c0c018b8065b09e74a9c82b65a545482407ab13ba018a91d0080f56e4031521)
(k 7 12 0xfe1d891bfb9170ed0a229a8d5cbb909012912457dffc91394e4be5f607425ca7f2012022a427ea6a88e54170161291130240954e3813aa04aa47ee54eadc8122a431226c4611978f48725f97d87b80480ec4843f90136242b64d842465f62a04f1c399bb9001877f0046f03171aaa60996d720613ce04a1cb9d511ca82e0190f52421389af))
(k 6 8 0x7b808542e06be078a144284ba9cb061562eaa067200c2a018579d34048a80a81826c79c15892f521))))
(br 126
(br 179
(k 7 9 0x16121266c73170cdbb0fc542c2444430a575091fd07e67bf1150cbd4e94d3f9002a51705d075e026f45641ce97a36ee0b81d388b81864090987f203678311973950a00858bc0497a8943dc0cb5afc170b05c97a458b2d4a0b091539)
(k 7 11 0x12f10a77416534fe45318a0ce6fc3948ce59c6ea394c8429472474e110e41e0177172144d396eaec1e866149b721ca8e7226af92b585105816ba6b03086a4030f0e4269441e220880818b86b1b11d5e8a2bc76042eca4e228b0c74440442c7606d42880b951ca39074e6a0da481343c186a1f753186b26b03113f0915))
(br 206
(br 114
(k 7 10 0x5faa4408ddd83421dda080d07beaacc7503f42eec147f007569a00dc42c4b0bd887f4547b2cc14058aca87f0d037023ddf8ac49087f035d814428bca87f2a818ad3a158281354f482e430d1f30861a171b895f)
(br 82
(br 86
(k 6 8 0xb818ec542f808435f0b8192cf84a6d1f910c895f224bd43102e062fc19fa688218aec739f190c407e97d44e0c15033f0b05)
(br 56
(k 6 9 0xb76a3f4a8bb0c8627e1e600cfd345b950b0741e0ec18e5290e8180b02c1405d5da819f93a9519150fce2688190b7e4341)
(k 7 11 0x448182a2606454c42d40c54825ea009120602b96ab7281af80627c87fba0a4132c093f004ec544c1f886130304d484a4f8fc172cc534050157c1510c560a421ec4cbee2218cb0f305208fe42028557c0c5483a7e191513e191f8798298859aad1128062f4185)))
(k 6 9 0x5c4d0512c54152109a0a00c9625ca807ce9a2a6201816034082a540b134430b1508523171d50a0b87950142182abcac7102fbe0a0c87980a2baf1b8931a7)))
(br 86
(br 171
(k 6 9 0x910bc4912a2166d7367b07e47712220aa44f60685e59dd8342a2e9189b10163f151de7ec0cc49f98890d077336f488ae180bf48349410c0dbce591153b5b)
(br 181
(k 7 11 0x1a118bd4167e60c8166c9197d80b5fb07bd8e58032321846049fb8154409019625b6f2197a8125f12290c2c54c74894c4a299bc162b2a6b2bc7e62fb05e2f622c4cb2c6bcbc4aa211d500beee68284451144144a5f772008443404a89dc773b0ff560b331589)
(k 7 11 0x4a928114d2882c140504813be2a058860f12fb1365f65b218b6162582e5414175482e241503fa066d1d87e43f192f0bed362681291c319033722fb09a3e7367e0a22057543f90b8d60be78931c33895b7713)))
(br 56
(k 7 13 0x9c2ae42f50d0fd48e3a8a2e6431d28ede0b1302c8e3f35f01e7f1fd7dd1cc7b906908231789fa8268e02c4c4372031477513bb9513416d60a5d81a22820869fa592467ec233f3238357101e1af817987988804c22192c0cbf95359084aa383a4711734890e176f1315)
(k 7 13 0x4708eea85b310c8f7e2e46f55c835d4143aae855314a9f8a87e0197a87f048a85a14051c46405148bcfcbcc05062953f154703426818a9d888050d044762aee262682c0311f74944aa3dc8d605c48684700c8c87ce3dc48865ea006227e7b0f6972a04c4858a9081a058a8150b42a397ab30774d250d00c1bc0c44ee9a9d153b5f)))))))
(br 152
(br 186
(br 204
(br 162
(k 6 9 0xeb6c592261d8bac3a87882131f256588ec494fb68067f3315eea10aeb5e5e252b1b01ec5a187b809bf1ec881dc30123d4ff15bad8916056441eeebd71e016851d2ba5)
(br 50
(k 5 7 0x121d0eb1f3601d0bcd8f6d06316128184a3a5633)
(k 7 11 0x1204a7f81e6622d0a3fb0091fdc3009878f9859f12458664c2eac9b69660fef5b543fb9b6443f93fb24415c98985eb67620fe8091fd75026166e7c421696d53e0491427d70c0c6fd61e6c995b7ded806c26c40fec7d81237ab3e224c6e3e442cf8cd88a05879985d894091d8b4ff094831db519b68798312b0567a3ee18804619d4ac0c66361d8620bdd474ac0f33454f)))
(k 7 10 0x489235e8f2d89317c0c3cfe106bc2401d7c49d8489b87837af42841130b7f3310404a0ad82e4ad526e1e0684dfcccbd23c514f50bc061daf2b1988a01824ea025069e3d6cfec40f07b94403f42546fc0668a26bf5107b8971e89aff480e89bf94a03a7eb5eb64f9fd96a7e4983445bf2b09419b))
(br 182
(k 7 12 0x31fb953722d9dc0d4f8913ca913d2656ee17c9e04a3c456cfc034449e1f26f134034440c557c17c0c445f97893bbd16c0440c12b76a23d267fb5b13c112787c807824464c7f4fbd0379d78188823260943d3d6ed4ecaf279dccf6419a5622779305c1ee4a2789e767d150851108ddc247f4f00c3b095b415d)
(br 178
(k 7 12 0xbf025056c208fa15655b084155f04a2e3d04e75f43d4f89330111dadda83d4f006019b8781c819097c26fe04ce2b7653d1b03c03ca57c273afa67b20ac448d2f87c809d4c49fd866115b0cc0930ccd6c6c894f9b)
(k 7 10 0x152d627c488da94488616d7e24ec5b3fbd082215b01f264f0856ed410ad8136a7e0789a213d0058d8557e5c2a482ca54906f46e4c5ccf643d2f9040aaf83dc8507f57eb30941930d6be0164212b3415b5d))))
(br 186
(k 7 13 0x23fd5e1bc53e6a2b12df4415fb6cd389a2781206820253596c49106212ca61b913c5b8c73c1baf9107f308dd7aa89e0495a2c36920a06824e6048a9b2b19101b5eaa2781f242f49a82405144313d4106edf4698495e78a902acd7ab99e10ceafa5b96eeb0245af13a5)
(br 178
(k 7 11 0x5b025178d02e4abe3a9884ec54a1782e5b6504d715f4917c94445c92916257f0256f03548b8018b928920b9b979e837a7ab3cacb9188167e3020a1bfa40baad4a28ce00a2ebf6de67ba5528a229e0945f54a48b824095c8174f5079b3e041421c88040955450a97d228108eb4c24af3ca9afa557)
(k 7 13 0x4784a8b47816c400ade9a424105889a26f7096c4cf03c824903c2cac25810500682a90b67e208494fcc2c453c05925944a0940c267e61a8e203cdfc6bdd563c0d09d284d491288be892069283b1e2ae444f5814782809d320aac4b4aae1248a054d00a7fa0f90b2a53a056f72a6e46f715e951d64294bf65ee3f35761))))))
(br 178
(br 180
(br 186
(br 92
(k 7 10 0x183a0fd290418f81954bc2181928084d030265d26818a83d212982f0a8f8180bf8128d958044f59302ad905d78865f04e0c26e6855fc7c21a0c435b2ae7c7cb40c3c638592253058e2451d4f501f19f6cd58561645af0745f3152d0bc5dcd23496130e6491566ae818ba452909e6730119a1ff0335571f09)
(br 66
(br 111
(br 84
(k 4 6 0x129884a1e291241e291f70245f0fd1)
(br 80
(k 6 10 0x1280b5e3d2ef0943c42d38894840e908dcaf0ffaec3a2515394a55c1ff07fd3dc75a18a69ade25a24bb22094044f709ee2aaf36f11373d25ced40f36184a1e316d)
(k 7 12 0xc307eb645db10266c0f2f9771c07b88fb9b21ccd8a69f4fa84a3fa04c24620f5f183003d21345525fc0fe89a457c03ec3fe2a920a92ab84f95b4f8710f1f703d240f256d1b01eb060dc3dfc48afe89d62f9fe241507cdcf8499f10cbc491c305409c3e920d3443ef192ec7f2f21ce26f9787a82a0fb2faaec492f9fb52d)))
(br 116
(k 6 9 0x1d28943b382c4b09c19080a0a804430945191745d77ad8ef5bd51766c11404b718914563bd218a6a2b1d09eb53)
(k 7 11 0x1585489125b414e7438544d0257735c40f4881ee62284839094d10d7e0feacdbccb321004bfe096fd6cae978fe0f1d26d012240f6d051b2449113715f02fc15cc4dfc0860da24a051d306d11d8702baf54f114c19450799a30e6766e381917a29a84988430f03e041d2b29)))
(br 79
(br 169
(k 5 8 0xf7ae445cd2a183fe38184d22723ad0fbc09d2803131989)
(k 7 13 0x1216598121ee9607f42ca6720321ee13f2b61fd9b2582aa61612058b5cd7404e385ee723aee463dcb7e80604871096fd1343aea58875d892112a727596d2c16c247b2ab38912bd63fcc692c5501c49b81e8feacd2c095bf592a1ed9c4aec88b34d936dfa9639057034b68c481e3f819b9a203084f437e9ee381f363944ae80543ffae4c0f03ef43))
(br 235
(br 40
(k 6 9 0x1f6019ca424d2914c2d0d819d21f606d54b5033d010145a1279a57350ea2dab2f0a51236ae83d4146c0eab813192f0e6ae29054509)
(br 53
(k 6 10 0x217485a20a1087a09af169780a0fb0ac1ae780f70f5af45014ea3612ae004f43a8927e36679598e354509930af12371122604a1ae8185bd11125d132181922436f11322432129)
(br 14
(k 7 11 0x10a689aa285345af168964292485a268af8d81b425140a322ea9812d94490ab8ba6f6887f78f26394128f53961485a2520a60409bab022bcf050da02150db3e1214af982a2905496bc6c8309415331b2d03)
(k 7 13 0xbf268bd424688d9268a020fc6c93451514c224243d4432f50302f51b036020a06de65f60b423425140aae1ec98c8962f3a40105570028b26a60045e262dc02151b22c985653a212c5d39e73a4ba26bf87a8865ea06ffe0041f60154c3212ae4d8dfd6c79324da24890dbca42ea19340cfe420f1404372982b9314a48864b030920c4b1be521))))
(br 53
(k 7 9 0x45749c9741eb78013d04f3c881e8980a1e5286426fe34eb3bd6c3394f1cefebb92ea185671064ba5e0085612626887a092b29012421957891d7222e5bcebef433448603cbd404e3cadf8bf5bef8d0cf5715cac3f20a21c142b0945899f3)
(k 7 12 0xfe24c04f4139a0eb266aae1e831558d8b41945092f2cc722f53d831bf0fa9fd837cf1bc290f301f64237af062af8a68affe3dc9228dd92440104a988653c75d114be2f204c4526f30c40587998d8d521578905))))))
(br 116
(br 200
(k 7 10 0x4382e69a18188d2195086061d40b8f81ddc6d38754312272216f6701201dd0a80ebf824860c1084ba9a602634260275e7fb8e0497610bbc556cfc41310eaa181858128bce8430b928f86217052ec051f73742f155d8f859a44d4e55205814519)
(br 194
(k 5 7 0x128d0062a42006726aca06ae55b9195531ca0614e6c72c7b8c56ce4eb2167)
(br 208
(k 7 11 0x5f898034d94c1612008649b2fb0263dc5e340599f548d3550e6ce4116cc210088a6aa61c884bf37d7b384803b30042c5c0599c72de00f2e35fd947480821a2d991aa6670728dc723473aa16124691b663adab1aa66a8968dc70b17062721cc5e35ff9c258ba1626245bc8448df809130b3900a7fbf8d95)
(k 7 11 0x21a9ca60213f1154b02a278e163763dc43a71bd4f9c0b032277f2a0017f0b9cc4b0bece27212261600a327313bf00309390e79d0c171fc3f80602c5b3398b806530c84dd8bf7f0f78d9b))))
(br 126
(k 7 11 0xdd299eb950e20c245b63843b21d3d03677c702f709395b671fd41fcb7f59960599f148d2f705ff8da70e42c5f1c3f408318d00c2c6c19113f7b90d304c1df81e40844640f0b179b6502383255740c030f02c088183c3901e7170492f706acb0636450539b11936239511b511408d6c46d44d859fb88a41846236a11a9c130b3f7953f0915)
(br 86
(br 200
(br 216
(k 6 10 0x7fab00c2c10c542c1297c81e1703860197c279612aec0902734ce1944a0b897577467058a81908013d02c5d7c15133b)
(br 256
(k 6 10 0xb91f170dc7a91048121705417c5014663b737f2e8190922049c8020504908af050495988ee1fe828cc7625484059feb54ac76129113)
(k 7 11 0xc42f0bcc4247f17c7c0c658997c1546a1efe620a1d6bc149d6bd940b9892813cb053ba5e121ef2c9ea1fc7debc14ac2b0f8151f0105424ec5f0fe3d212f914f5f56660b9220ac24e4c4911221e17cb1342edebe5999c4fd3d02d741687f22afe0b9480a2b31d521b1)))
(br 158
(k 7 12 0x16c7a32f1d9c32d7dc7eec77585b7fd9210307267b130c17cb05ced6d7c2d81804d905310621c8997d97eb73615e75e7819598e06f03c7210fdc4c7dda20a0122646818fb984bec8d0be44ccb315bb9)
(k 7 11 0x176fc1626119082e11bf80b7f330162e0210849fb9b203c5f034b10ad984135398ea6ba235ec310997d966730fc256e6c05c69367ee0488d0ff1fbe3ad8ef532371d7dee41410dc89f031fc02093b19ad80b131097d85346dc842b64697d928134691b8f72236e48d9b1197d82391088be314b186c7b92100b132fa598e3f7213f07a9621335b0595)))
(br 216
(br 66
(br 200
(k 7 12 0xbb81074be61f71120c437f0126a012f103c622f1af00409c184ce968bb8109f281031103c625a4a04c0b031a806041783d404b41281806be601c08163ee222a1fdcc138317cbc467018c6040340888282e1687fdd16949082ebe21898520794e2e064a02c0cbe13153b05c2197898598497814c43f701ea5a11b50540a25810319)
(k 7 10 0x304d3e422a7c8c85f89cdda9ba18c7a817711897cbc45f9fb94f8e048067a18b3918e7376a06a061a98c7a8221e6320a19c4252134041e06311143f77fd026fe093b0a642134d88ed454118fe82631cd17cbc401002e606318107f4be018c6043ea2204c7f431812fb682646e39748d9b190595))
(k 7 10 0x63a1afc189ca348e13d5b71ee40900cf43167232fc09dfe391a3f52371c469fb9d24dc747b917c8e54533382cbf058130519dc88e54541094906150b8180a21c16d4c42fc14c40503b965))
(k 7 11 0x4d8465f604e6ed4188bc453538beed432ba3bc7bbf01c697cbf139b0500c3a3b0471efba0ec0c13d10cdd87a098480c325999d0e13d12d2ccce05e340c439685b5fa6213d506f175f354290a40f74312d212502d4e9b05c09e5bfea86209cdef85d3f12fb8cb13d5190519c130c4268ad30b1589))))))
(br 168
(br 116
(br 212
(k 7 11 0xa728d2fd1aea049882a310067214c684801c684919a82a1d0283ec0ebf8ba48037f00d922e1c84aa80a6300ce445029279ee60e423672c819843946a9848c63682812ea02eda0a618da0b6a1d86c0f7054b49818164b61b30105c1204a04720bc6a98098d61a5)
(br 204
(k 7 12 0x3d4ea310c41204919a8293989846a7174921c2f8e7245c108584aa8319847e6740062e09b59d3b0124edd8963fa39acfa2825172f8ffc09a48952c42930947e46c0b0425f1ee0f702e1ea0b97e482808023f8280a90848a62e9f605c53091f07dc097daf2f1fc531702c75029154c243d41749a5)
(k 6 10 0x936d8a6318599d6c0b025173f5325071c3185add8918038d00501176f0843b630b0942623671554a03d53404013fdc91bec77b7d88dfb4a6a9bec631fb8ff5ab62a50b19c090b235fb89)))
(br 204
(br 200
(br 76
(k 7 12 0x4f0b1ca18924288a945c2d5282e224a37a9c3780e48260997c801b34f0b074aa09a485e2513c638a2f93c62dea7011f10013d4f230fe4092fa54ff03c1209e687a05cf63dd925e0745c944f632b04cbe002c766d34f9b)
(k 7 10 0x1a481201afcd809a52487dc1087dd276cac631185f71f88286206221185e221d0441554bb493242e15802812d3d334f05c0b13a1f72f18e070d527a0488c1f12c4473a05c946605af552ed24ac170057c09133b1b))
(br 165
(k 6 10 0x3d2cc59202a064600c040339c91703ff39c90eab33780fd1f71ab980a180fde70560aaa2186776c903233d4f096433d21)
(k 7 11 0x46860f0741e0e5bc045c120488caa0ea486f1704809d80117331c4622f106f3db111817c523dc388b978b7b6817232b4f1920b97c625e2756d08cac6c14233bc0617392cce60f124b301174f0090bcd0b1089d2da1221808581908092f71fce403fbc01031a25f6018fe8a814211f51ee153ff077a734242c4d040583d0b73133254a2f70ea82130b2195)))
(br 212
(br 92
(k 6 10 0x31505c233d634f13d42326004541708cf58c09024747c170cd491f14c44c613276a3252a2a27b182e1fc2c4c1c84b264d04fdcdb05d6c0a8bc244c175f89)
(br 108
(k 6 9 0x23086c786a93d124022e10d8c2e098012f8185a276b3afa0153c05130c38931d98c6130c69f86e67a3693)
(br 84
(k 7 10 0x31805e5e891bab12318132f8fe8bf9712fa048be0a36578170939712b503110c63a2483c4903891f0146f6c26da80fb0305c74436ab24731d2f8907a3ac6088620f6fafe8be5ff398eccbf73054f)
(br 200
(k 6 9 0x9468b81ea05acc4c035f1fd0162605d66d3035fcb017393102c2fb31302e0617d9b4d7d6c312f81617d48e56627b60e4041705dcc3d1781eac766d31d4f)
(k 7 11 0x229ea025ec46a524c634f0165b49e5aa40c467c0188cb42208ed93c1d0263bb60bdcbe22b63e03a22a511e48632f70b930390900da72a2a01d111684898d3751293d40902e9ea062326820e64c00e4a7b1efa9fb9a61183c2e087de262194ce42493629cda72a2a0480b02ec45305ad848982e0e8e616120f93410e4428e87273014f63b5)))))
(br 220
(k 7 12 0xb824661e914ab1e8019d177d234265386f4280e48b810928bdbf410b1a6ba4f46c0bc4c7c468898f6063e0b8872f132f9d217c18022e0045d7c0c6cec212788209f485996248177d27888182e1b1fd3d54e4178483ec3f4a571202f1f70336da81f7b52b23452024aed5f48d0840b2b051b0f9)
(k 6 10 0x319e82db5015b56c451de232b169e85c130bc2d253d0033a2efa419151a53803922e0582ec67a37121487dc172d0ee2f120862421051b0f9)))))
(br 152
(br 212
(br 108
(k 6 10 0x4cbe135fca62f878d8861b879381608eac11b38587a7817699c8fe1727af8860f27c313c1246c3c5587e2afe8651387d981fa7520140c5f370b626fe17cb)
(br 84
(k 6 10 0xc47f0260c2202e4a3e0960c6cffc33878c483099504c62698785d7c0c27a9d43c33cea1f8a734f0750fc501383af67848d8281309daa063e05c090b8f8182ea6fa1fc4c87314f1d)
(k 7 10 0x12369fe0ab60740a9f6a01236b600ecc1200ecc12b63e1789e3a59808170bc24b43fd17d7ec5f1fe8bebf7621067212b622076a0c4bc5f09cfec0907212222f8dad8182a0b97c5e41b3019f7d)))
(br 220
(k 7 10 0x2fb93c4f3b0067ee012462a00cfa12836a0456a3ea0ffabc1ff6ff1b050ca361f195bfc11a7da9dad88a22a756c954487a050f4f1be3f7150285b652300f1702af87c837adcf4130fbbf89e1fbf12360084a61808b8251b0f7d33)
(k 7 12 0xfe1961ebe3789d1a0632c57aa5f713908d8020a46c3c1512852139d177d2ac6737acc6c05b39b87337829ea781733b78176f00a1ece390b13fcfe4e0de058ed97ce05c48baf87cad8a93f7003228fa9e8362e0a17dc84137d0de1e9f1205826fe4f7217c820a2dc12314b08a126fd2f5027bc9c3305c364f053287a1584842137f27b93f)))
(br 116
(br 110
(k 5 7 0x450107d846e79591a0a1587d14242f2a4742540914048d0917)
(k 7 11 0x248bce86e7f526d9caa8a015340bd50135210a1ee89c0b83cd9e1f050bcce8adf6dee05e2c22c06cc964a1245c133a02d226a1c82e12020b82555140fba7a8df39e07dd7862155fc5e04554505b1086170105eec05cbd2445d9809281284b16022e099d03ed220b9b863cf57835af6f10c7029ea258844a3e0213d4bd55141f701f75e07de79582e0fb8105b9))
(br 146
(br 195
(k 6 11 0x255bac93442116cc3fd594316686fee50ba8603c45ec60fb73d1fc0b2c988b3efb707f5f32b40b441f715a04147f455503a5fb36482c4422844ef018f92b2416590117)
(br 107
(k 4 6 0x3e4a01969143c0f3d)
(br 217
(k 7 11 0x748b48db902f0f0bb8e3e4a018c4b47c468ce84a184bc6efe1faf2968726345013956e00d643c8b1281e0a2e920b40ab217a288a051bbf81eb73d1864a40828e28a2eaa17e4b6db18f550c0b9cc680f630c6b7b6d50b1aab94346862178a3385e72637311)
(k 7 11 0x67209c7286bf25907a73921b8e59c8319d3ec0f4303ef4439170b010c3cf556e421879b82e1604f3250f094c467b73702187adee4f40f2a45cdd54b70ba4ef84e611bd4b267469b8c6670b735fd))))
(br 186
(k 7 10 0x4a196a008f8b7a500d980212e23985bd2d98b75d913d1662b451699a3e125e262584b62b903fd99bc05bce04490505b2210c25243f9078a0f52d09604047c0c01154e901b310c950592a7205910931)
(br 66
(k 7 10 0x37808b825010a85c2196815d10bb884111104de024a422184a02688144a2e05cbc0a131a064890c74acaf8871a21bf802d750ce4438d0901401d9a3fcb31111b66024a2e62548fc5aa00afb95265afb952bbb60736673010242c0b915b13)
(k 7 10 0x32a685c0bba87a1725168095d0b8883d0b929225a329572217115f03c12128445e340c2d0b9432d088484a1117310122f90b0e63552049527f60b62c5ebbb612c3943589681ea1d115b13))))))))
(br 180
(br 186
(br 94
(br 66
(k 6 10 0x24014ddf004142a008546c0c97614094d2f2dc196f858322585311486e0f314c53005ffc7dc3236879858438fb909a6b700a98670c0563ee12a6198557)
(br 98
(k 3 5 0x94d2f15e126229)
(br 50
(k 7 11 0xda4c931e8ae0a2b00436029881e9af58fde4f7c0564cd457050f34d0c4592f326c1968c48d131df3fd00ada330dc6607b68798137464cd40bbe7ee16148c407d9a81f60a3d0f4da499a9fab7b80531439267a5e615c147a6d15c626a8eea00a8f015bab8a415928133d3f793c3)
(k 7 11 0x4d0b050fcf56da2498933539048522b8763c2df363e4cf43cc699fe9fd4bb091e83f2331f70123fbc75b14c33bd04926573d03c1b03c94d4ac0126a3a56331f70f56c530d9bc457391e8cbf882a618286c055714835eb04a1e190ff930f3af))))
(br 250
(br 46
(k 6 10 0x3f56b03cd641beb25cb20c87f11f70cf5a5e7f4a73f89fad782b1f700c1e018680f3d13d8f29c5d3f70547068acf78185215affacd345d234ba0602b0d25d131148585625851f)
(br 216
(k 4 5 0x30c6f50da3efea8e7486567ef97)
(k 7 13 0xa64ba6dbc47489b81b570a8b21fde0e89a1b8ccda368fe879bc2e8984d4f15753d90f4198190aaea6244f47f468cfde0605794e47f7ac06f59d6de759b9262999c1aafdefe21e62c8afd603c573d8f26dd6360de6cb20a1e62c89b36558a7b21deb7f11f71deb737a9dfceb20983c50a3647fa66c4d4292649ba8370a5e60065a1e2851f06c5a1f9c3eb19)))
(k 7 13 0x24442394481c868871d7491449bbbc09087a4c7930640c2192c844303154063221ae81a4d819bbbf0cbd4930a78e5908624bf7787ae97797acf9979926299657493efc323ba83627b8fb96c3f1923c09618d8ad942917de4442ae2d92c28bd2fbac8095fd4ce4436bc70336e43892ac321f9b4d)))
(br 114
(k 6 9 0x5c4cb80b1f31fcad86b1d59466b61942cce02c22ca8903972103c2e439642e38878020f256b10ad6671ac756705878ea15858bb2812171593)
(br 170
(br 216
(k 6 10 0x2c75536f32c6f1a0e5de9a22ba9de048cc2c54012ea03390b0125ea65ba83fb0a0b8d57e70091339c96721626b1c132f76f2140987f97a8de3654188faa4c229e83f143535765)
(br 116
(k 7 10 0x1ca34219ca987a427e23a91e078e0687b6e00a985345cf0fdc06c68a6de7e237a371c3cdfc43902c560743ce3cfc40947c0c033ac2268de26808de427a1bd3415a2ba8430aa6056263e0f63c12818fd78149e824092b1f15efe3d8f3f11964204a98213d75450bd5)
(k 6 8 0x42120fa71bc72135d216420796416d64a10801a5859c8210b871503c9d090561e1615a0c012f73d65)))
(br 162
(br 126
(k 7 13 0x257f6450ec72c8047558e2f1a5915e1143b1e344687f84565ac941707991e0d53eaea0b810241e575e46a148d65858899604a5822eb3f90564288eac69f987f23916e6e0fc45efe34754e8d61ff978e0ad3a7e20f60c1917119765244b205c386f9709a0601391715)
(k 7 12 0x122198b87c321946405ea87f832225f60445c428bb2cb90a02dac94751f829956c3f30891a112fb0163fd50fc71d6c2145d1a0b6597254d635c88363f6529210892b0c8fcc8d0ffaf02f1a531f9ce90a221128dd507fd7844bec059967205a1637544fdc7014d6b2b60f80b1501594fc489196746585119731))
(k 6 10 0xb619c6e5c0523c3209abc1419893f10327ee0cc4a287e10abc15132e1acfdc0a04c6c0a9153a361f53f73f5bc72d)))))
(br 164
(k 7 10 0x468867a1e83e4358576d263ee15e74259084287b6117dc924c094fdd17b6049ae5cb4048fe4049483e36a51c0d4a8d62e81908151193775902c1783c16432a0999242d654816720923fb69d21571b6ba0583ca5dc050c4db138b2d61)
(br 152
(br 186
(br 204
(k 7 12 0x5e8b61f76d1581fd3fb5888c53c71fe81f48c5b6885533195be81e8f1fc9f7a2446c0ada2b07eeb602a78cc563e61fe07a049304b683acf00aa691af2459e66218752b45f581d02a9e3b68fb80548b6ad84b0ffc86a642019fc7a07e83d51a1a1ee738976239cda3e7ef22fbb624c0ab602a7802278ea4d1f7f21229e1e7f33215decd16e3a3ecf2b45)
(k 7 11 0x2145b158ce2f71f30ff2280a4f0b25e63394ea45954cf8d790a2927a2de82785f75e1fedb24c9e8a1e07bbf8913398c370b618a7521e10a1ee36457fbd330937d07faf4cf0c41a3ee06847b6fa563f9987b8a9754283e11bf887f8665345679b))
(k 7 12 0x2203de349f7a7e4993c9727d79273a6604485740f9811848f9c7821a727828036309a5c4d4fbd3f24c454f1f48da73b8454f0fd0d25d262e7f0054d4f11a934d08ac605370f24c2d7d173fec8260ef5e450f9308a9a2287a7de9984f9502f261ee23446b6044667d0d4f635d59))
(k 7 13 0xf9214887e25f9fe8987a0082e00955350acf13f16f0022a95c0a6e7e392a90360dd79f887abb9d05a751d58c2b5e0b9a275879d01bf4f244ca439227ac22fe476c2109a2938dba700537955f80b522745d84255e84ba62a868aa01018bb1a797a5bafce963db095a226cd84d8fb578c4554fbd452759)))))))))
(br 127
(br 178
(br 161
(br 184
(br 132
(br 187
(k 6 8 0x450184f35f051c4620793ed322a6a08b762a0ff9b5320a1fa2299831b5888d40b7853c70afc8c63370eaad8e13ddb4f343)
(br 180
(k 5 10 0xb40a72e2d71baa0a8be0a3e02a25a455968711ff1363fe96ab4527)
(k 7 12 0x15db07f87c5165a51a286a1f18e64d222015a4c220a182293e6815c45f4a19c1fe1f1459681fe6d4517eda2d1b5155419cbcb40f97a28715f07cbc1694450280a27daac556e054b40b3e26a2dcbc0a1fa47c91c3e860a85b162fa2c15a444e4054c80a3e0a98c15110d473df08968431f8b0105e3f4a44912a9991144f8b2755b9)))
(br 174
(k 7 13 0x9c179c45a4e43cfd590ec63600c0a1ec9c5a66367e0a8ca92139b4e4ec458f88ccda6581ee3a92a515596a5396907336895d0965b97c4994a332ad82582ea8eeca0f4662dd5896907)
(br 111
(br 196
(k 7 10 0x112653b03ec3056d0a4050f51e547520a80ada028b4cc04bdcf628c664e89132770897b280170a097c5f3f198a93219904bf960a7207439158905b3b1f03dc5b4b2d27044eeca368f2468cf0fab9606f547e35b69882dbadadbd4eb0f71d0507)
(br 108
(k 6 10 0xda1c4d4005bcc9e04765a1ba399bdb38839e1c798154900cc8153539a788ab8139b79a58023517c29365d1fb8f2ca0722a4ecf1685a3b36ec86d0b5ddb0f11b)
(br 92
(k 6 10 0x431510d0410ed45443412d2ac9c49284d4f60e56c05adae81d0c7ca3015395b02a2f701a39b0db1f19b02c39af902f1248f888cd9fba2574054ca72ffe71071b)
(k 7 12 0x7ee040a860bc020a360b422f6df0a81430c44da358fa1ad8297b0286abdda96938395c82f9b07f6275405eb4b0f40a310f101fd151f3ad720abee3acc35b056d1b07146d52dbff8c45d0c41e7c1b06c7c443b5082524385f2f58f5157ff23d4c444110f67ff089789c7c42087c446d4b40c4d4870217d7411071b053f))))
(br 125
(k 7 11 0x3742548370e5d83717de0a0025ee28fbcce720ad20af9f179b46e84ee00a8469a906d7c25b489c26dadb46e1c27016656d1b67050705e5a16bb8578c61e30e03b38dd09d8850b1fcca9496506a1e21a8cf52962a31e680b4b18c870b0f10500527b15c8d243aac6c4e0e09ebc76f65e06d7e449672933)
(k 7 11 0x19882ba070453305270da0a770cd7cc071f56905f20b005b4140b55998d8bb0ea85046b17d43ce0be4823673a197e82e01c30514316411ba020ad20e8ba1d176e4cb3917c3a160a7e19c525e0d90c19d6c7ce4398dd18a8338f88d8431500524f63f4226c7bab270f79a3f411d3b4f)))))
(br 85
(br 180
(br 116
(k 7 10 0x2ff14ed43fe418fc81ff051ba70ce0ef48bfc14338280a3aa62288a0a32248ad3a1b03cf28c1d077a45fe5bc1828490119d463a07ed9ce707506cfd60aa60bd140a32007350ec22483a0210702922760c92762a29031f)
(br 86
(k 7 13 0x33031dc61a10bfc0c770199e77a12f30cf35941d9be3f3517f81892330926fc18f9d808030b00e1e84543d1dc0c0317f94ced87cb0f784a12f92dcda17f9d8f9786a0fb0fc83e5e27c8d39e20f259ade23483f2de2358877dc3ccc230c9e23e3ef1e6438c3271f1887a9122d0f4c38730e0c7e7c371fc8063566a5a1c61c79859997e5b13972272dea8fdcca113f05)
(br 186
(k 6 10 0x14c08280ea48c41f91f50500ae22945cf005810ff8fa96819a10b404b7074a4f43b0317e324683ca6721d819785befa28b45224802760639150a69f2d0bf4642fd0ffb7c4981b5051f)
(br 196
(k 6 10 0x27c82f12308a87e2b0ac4594074069f22a07c445940bf6073cdf0bf4cc3fe5a1ff45fbaab102affa7e220a3ea324f50e151842b1235865a98df1dabce89086532ddf051f)
(k 7 12 0x64b419a28061d116528c7250c3806162a1be4ffa2210c44bf40450cbcd42cb0f3052dc4917a8e57e24b042c5bef85fa33ce2eb9c7f65e60c9a8283f62f301632b53507e8a85a191d8b50cea8325ad60921e7ba27c8886a0ff97e968220ff9a8c828051480c2c6710c0c2d8729da90e9d3b155b1f)))))
(br 152
(k 7 9 0x82275b3f13c7e3303e763f0300c7e0065e366673b20e4060a8580756365a8ccfc0773461588064e5e3e074bd3cae6cc11c29e770e958139d8fd6c1f2b608185e15608032f2b3969)
(br 201
(br 196
(k 7 12 0x198b0aafc28504544f3b8662c7c40034f700f74ec7c540a459b4208faba483e05b70103649cf3b81b4915037961feac66414cc710664f34fb850063f925b884f0aa629464062253e4f3190ddde06221ad2dde9e7a1989e7e0b8bd42a2703412f)
(br 168
(k 5 7 0x2f033b1582b03990a1153b014ad3c4518414050357)
(br 176
(k 7 11 0xcc714b0444307b9667b1e66db705ae2015747d4aa9e602c180aa500b6e6e1992419c1832ff7de5f50106e854cef02d2f1900a6e663ea1e0a53cc0b20a481ff08a8160c089485692124f5060a5f615844331b7103)
(br 192
(k 7 14 0x1f11917d4063e271746c0ae03d2bf3514c3f418fde03015330ae84f0513c542480ab87e1e8197cd819bf327a7676c570281fb2f57797b896e3507e93cae3857e6a0fdb1184e22f00a9f7eba07b89e0fd6b13dde670a40c1901aaa7980b6e0a871032f499b5fd00a9e008782f4b0a40b6e17a798c85e6b279841014903b300cae0785607b21240aa6795da7)
(k 5 7 0x1ac6b3d2de34008ce0c334f30b0330b4f3236decc10c7cae168da7)))))
(br 187
(br 168
(k 5 6 0x563b0540a9e198540b324681429d181404010357)
(br 192
(k 7 12 0x653d0923ace13d05024d8cdf81d6700a3e13ec7d5d4e2ba48084f412bdfbff83a0f13ada06358c8022bbc8021e18caedae1030cbffca8ef1db398c32d7ff9ce72700464cb8e3840c4b199535003508f89d8fc03571b04eca07c9202ae0ecd64901150fd)
(k 6 9 0x159c1518c047c670fc8055c4b2707a960dcffc576731a799c2d7660f8220663a701f7e5080a6b01064330087dff4833830cc3c5f828c9e80537066364e3fca840ff27950399)))
(br 208
(br 192
(br 162
(k 2 2 0x1b3f)
(br 217
(k 5 7 0x165920fe66d9c4db08aea5008c93a49030f73a49b1fb8d)
(k 7 12 0x74a546507ef56349b1947f68e1c5d24b8f307ab84ffc1931d6c010fd0d936c21944f9b5ffbfb055e4fd7bc259b803551b93657497f715c749a89f9ea329b2edfd84fa109c6455c30aec97a81ea791e655c23cd2805570111a4d9fa8e8c296921ee15d2a4bbf07b87a1853cc96bfe27980b6e6b4a0f41ea4b1d5080d542047406ae1f8f88141f2b495fd)))
(br 196
(k 7 11 0xdcfe42db3a580f8eb382b1f270307c466028ad54675fd28ba055163e323301e9002a490b54ac5520cdc646604464112b014ccbec330c93cfe4f4050da198b03b4a0ea4958f84e892d61)
(k 7 12 0x384c230d9a780a1be7ab83096808dc7c0649d2c851083a9d07aa9b1807a92cdd0d7e0f2986e43d20bd0c2fbf0660a0c8cd0c3c0cca90c8333213d0443f5b0fd741b3309ce143075aa92552b0399)))
(br 159
(br 176
(k 7 10 0x28c29518331fd05bf0150c5b9247c419c196908d20758c7c4692d197de4ea61b47eba333f886615f844e564dd1ea8115d124491d2b1f70cc223f5b03146ca22ab883451f82f8ff2d630445e330519)
(br 192
(br 162
(k 4 4 0x5d09c367e0054c1b0357)
(br 217
(k 6 8 0xcca807c227b1cd2359c584279a7d988e81ee07b8d9560788d83f40516cffb5adc0286d5cfee674901)
(k 7 12 0x1bdf00c5836ca32ea81b6520f49d20fd0c6320f12c0fbc358c80cbd6ec0526dbe71738e807ed8a955c76024e1f86b259781464b41067e7843512f5441791044fc97a83d66d84740dbc936c2021ee15f846318c1b41e11de547c40f959dc0a3f219cd63597add89c388c969785ea018c43d4714b0641fa616b0bcc2fa1491d5fd)))
(k 7 12 0x1f43045aeec2f0f968b716df859bb16ae85a1d199380c968531d7fb0ff0a64f621588afb8e10f700abb76074141d1f272ec4ebee060662c65d51423e3f0061d1f2b270741e358c8492f307cec5207767a0ad17427709c3d3b8662d2a3e216a840a020d89c168fa86f3414e58299f480a2ecbca102809162b1d1f2eddc064bd163e2a52d6169)))
(k 6 11 0xc8f8829e5281eb66a757006af82028535d1f1463e4132b68018a8f924ec271dfd2b3a3018cb48050327853d180547691f5772adc57194ed24d4155b8763d490fd09c2d9933)))))))
(br 162
(br 132
(k 7 10 0x1541f17694ace1175572a430bcca3a0fd994fc447119a1f761c83d4bc0f5154c65e3f2110150305ea725eba0bc56e674b41f10202a6a063e5a4e570704ff0bcde7028b2d2705e17ce96886328bc74b52d11991c401dd8886e030459cad1615a2e8401d49ac71e725415354b22c5ea0f513a18e207dd8060f52f992d1f89)
(br 180
(br 116
(k 5 8 0x3a2bc14360e90c18418d9c414831d530a42b028d80ac08d8143a291f03)
(br 186
(k 7 11 0x9a0de5c483d0360b970642028e302167129f0502ccc6c3cd095e0a561e0043bd20554201179c52c15d8bc8282a2f389ca981f509129f051b07c44eecf96843e589229ab058d998109d2962a10948d9f8290525e17bfa996bd9e361f2b03)
(k 7 13 0xba182720f34fe38fda2414b515354ca419779e110225271b52bc227e0a0a8e20a2ec15b47d6c04be7bfb90f2b92fd9bc71dd7460a5cb28b3358d79679031529f05014ac16d59987c4843792e8051980a561e4f879ab33194ac0e24bec6513ea3e6f1328280d47d43feafc7053f5b1b)))
(br 204
(k 7 10 0x5eee7212fc865fdc99617b636ae4160fec7c8fdc7ec33b122c6b03c06160a06c140d82908362702819f80a029080d5d6c02c0f2c1b21015033f16a98a55779a300aae9f0715d8f828bb05575bc1)
(k 7 13 0x11252d181d0a4160c148f9462905030b0c35d8f8ac0fd00cd4168c5b0220a02ed80581272bd181fb327e00712e19933b10522712455991b2b2b8662b3f00c1fa270bfd2a1d0bc0c7c50978d85ccc8d99850a980e8cfc4586d4b46afaa5a94a0dd1abad8138d8567e57a379d9))))
(br 217
(br 52
(br 125
(k 7 10 0x389680a196922cec043b2ac13ea84f37326687332d236660145a06b70d606670725a5e2b701115ecbca30fd85f12124020519c48d84d65f39d6d63657dd8e65f380d94c707c37ab12d21b8d44681b888a151c4142c053d2707)
(br 113
(k 5 7 0x2ff5f350bc5fe66a6198048403d2f559d3f01c352f0519)
(br 121
(k 7 9 0x17e74fc632d1580b5f0e25fe355d838286a4f108d22130828bb388c96808071b0170d4041c6c07550515401691f81f27072d0306400b58c26922f585fe2f33487aa7d8021a53ec5aab1a04ac08fa87c15a45527071d)
(br 109
(k 7 14 0x1763510984043b1d00a1d071241da92104e579b0389e64935b4b086a1a9789ac9e6325e1789d17c97aeca3356112aa92f211b0d630887a31f9d4080a7807374067401810ab1a53dc5e930376264d266a328cd206bd2964e0e3630cab8f34b0d20ed601b27328e417463e25dd883e0e92349dc36f6762d6040cc0828b59d2d13d765aaf95643873b5503)
(k 7 13 0x18ae3a0e3460a3b00b46d22ed242f8f528ca36ced9a5ac3b03c449a31b353749f61ff13c66763493cb674051a5acb549810306e4101e7fdadca06f350e0d80f020aa306c1bdd083bb0206924228ca3350b6766c65cea94493f935b486506c15a41d840d5c514451d102067133502dd2f2d1901)))))
(br 41
(br 113
(k 5 8 0x220072f53d8f315c0f820a22c369215d54352f0501132367133)
(br 121
(k 6 10 0x11c40c1c4d4142d0318c075ff1d4f3017fc0a7d954742d011550e352e4e201cd086545f158f300c3a9e6961b8bb370518c746483c1d630b036b)
(br 109
(k 7 11 0x4390e5e29618524e94b0866b87208d62fa8ffc03b60ec7b8581ca9b601033490341390bc0617f80c7f476c383dc738397aa581ee05308070581984725ea17f99a06178bfc7f77524dd6b5f072a56b63)
(k 7 16 0xae1030060a571d05a0616b081ad18e4642d22c75842d0303b9a2f0b6741788416963cd2c03ddbcd344fb8f50831b3a350058fea0c7aee841871ba831ebce208860f7816e8b90202b68ed3c41377348b5d883ba2ec213ee1c61432149728081867a1ba097968185fa22c5e5a00a2a5816d60146e1fa034f3bb01406039e49602e20184101516d2da071d808991b33490f))))
(br 132
(br 180
(k 6 8 0x1481d57ab07405310155c2d035508a2a051547e52168140c0522abdd806651155c350571)
(br 196
(k 6 8 0x3a2d1c6acc4210b81d7f7b905a5d8aaf9caa82b05015c440948555e940546a3e9d450825e702274b4291f8b01)
(k 7 10 0x401189ab880a18a281e9d2dbb384290b529582daf876bc0522a7a93a5aaa388e2dee2ae2c13dc867630202229c4312dd64dc4b0b3502c3539264814f0b57cdbec2b9a96e1fb6215cd5029db95516e432735487321583e8aae206bc3ee34b1207c457c20fb0aeb9a50f2626e0566c2c74558d514358b0ae6a1f8101a3)))
(br 111
(br 176
(k 4 6 0x310626a6d0b06c046d0141dd52b55)
(br 196
(k 6 9 0x2d3b199780e331502a3e2b0b4fc9ccb17c8c59e9d3bb28561b002921d17c02523eae1bd457963105)
(k 7 12 0xfc2709c5e31ee57360b666360d9dec832dc974c7891b09e66b811699e771b06b3b151f5b02f2bd6c7cb47e124523e56124155b1f01fe3f71f2d3b2705605af6780beb676021d8aa48563a291f57070540e16852153b5b0712f3b014ad3c29049292b01cee74810557c1)))
(br 125
(k 6 7 0x5f4636b48ca33978385db6978d2159386c1c14150145a5e01cb5c5dc01666ec451d8b4bc4edd87b3dcd2933)
(br 174
(k 5 9 0xc7609dcd81f659db48765507055dc0b68e6c152b8386b0aea755360fc4b48e8b66933)
(br 181
(k 6 10 0xff20fb154e202092366640abc14ee5e0acbf42b851ba2f1f8b1d0621797c8ea9857348096217ae85ed20a559ec2f15b48ea78a51b9787a0e011c5dc1fd58dda9149786d8b811d2ff)
(k 7 12 0x20457691a4571c4be8cec042b0038e1f1369d8b401450adec1d8f88a56d23a0bd5d022e8daaf462a8dc17b680b48282f00e5e0a0d4bddc03ab82ffa931978e8a82f978366a0b6e0f607811d3153))))))))
(br 180
(br 86
(k 6 10 0xfdc0300cfdc54a34d83d5b908422a0587ca85f21fe70500c5fcb2e42c32c3c14cf032f96501e24b150554c6382adc031521016668f8a4972d912cbf560b331241ba297d080b49050f27)
(k 7 10 0xe4163f60a64854eb28dd6c76b04394cbc7f1f9c140ea28551f505075dc1d711dc0d95a4054ec7c5a17f8156e057421681e68143dc40c9e832725b82832054f500b6e509d8f8a60f2d2f27))
(br 196
(k 7 11 0xd7e084645610bfb9e8173d0557ce410ca83ec61bf05cf46a984ac27330cbaa0eb0d1dc80307b88f482729231c9c625701f64e8b028c4ae5ee0295ce694054584e8bab5f85593a49ac841d3841eb5621016fcc421b70061d570cc3aca2e0c8143b2655636665daf8169fca7984ba10197a96e425e1e6e0061d07c061d2f273283e4f8b2b7b)
(br 176
(k 6 9 0x50874a124a94bfc1b06ccc7dc17dc7df6484509b839dd0aa85241ab375e56aa060186e499b04fb20dc37491b16cd998794ab10fd94bc27082d4f32585a94bf07a85a9e64b55b919)
(k 7 12 0x661aa3667b2195b60062a24878d93998ab0bc3c6c50938f85e9e573615a6c3840c3ee76124ee6c7cb1014720b9b57c103a0d53c1406184374f0501afdab82f3705e6e760fb3845e060184e4f0d958067fabb21b83a926581f1f9395f540c270f12a1d272bb08052b1242a0ad09da7cd8963d1c84e57a50e37ee115c74dc0743f52ad64b0b19a3))))))))
(br 155
(br 121
(br 105
(k 7 10 0x245042bea36503c1ea07b3ca86ed602dacc6ba09c6c05fa9f60a361e1866a36710300a1e0281b68382f4aa794a7b00c1c9c18e240705b300a074e361091689b30424fa603b9b49584f810aeac359798c5793c079f2f273282f3351cc429f62b051b3f)
(br 111
(k 7 11 0x1b9d9f2f2d09f61ae1835af551b0502a051102a5a051f0bc398fc093da83818f0c6c6b038a308b29ada55415b427a041ab3c1c6c14ac432d45432acc6d1a318dc9e8c06c148f8c0517c05cb1b0351bcb270701b8d9793822ca038dc2b8105693f)
(br 102
(k 7 11 0x6e0d2e6020a978363f12eb80739854bc231b81f5cbe400b48fba98d20708c0e5f2528fbb0823154dda41bb4958367309d5423aa978e32f5f0896912c9d54ddae0e1e0fc88c17b493616ce04e5ed26e60946ae15604956d69014f)
(k 6 11 0x9e4a03f021b06f5c4f14c9e3e8b46ae0fb86c27d18dfae51947724a3e19495b5a4255182bae6104211408f869a3309696bae3394e422d4fb2a9ae3391c274d1f458307))))
(br 116
(br 117
(br 196
(k 7 11 0x1ae4ed18ece51b08633e0436cee64089a06610bfbac921b314a9a134bc7a443dd01d464ede0a01d9c86298039fa80e4ea616e040a8ece437304d0a9d8140c051fcb0d98951068d348603a54053f9676f1f)
(k 7 12 0x6701ebd68626c1881134ec7c5521934140c37b3af8de32c5505036714d0e34430868d1f23883c9cf7050e63ee29f1c3707d20280a860147c6c0cc24202c14be529141ee4de4c6e0861599bd9ca727989ece27ea693966598aadece09d72de9b1a14f060147c0c6c1f6121a3))
(k 6 11 0xddd71f7212781a4dcbd24aa03ee60a0fc68731f6907030676f5c82c578be416551a8dad411fe1f72f811b03fe2fd81d7134862fd3b1f070315))
(br 111
(br 109
(br 196
(k 6 10 0x71a697c7c141f1029823e5a0884e651f10042f8bed3e46189230de21f781227041c7cec0be58be4044bd36acfc274b53fc20b667556364e853cf1b4903605cf04de34b2d3533)
(k 7 11 0x4326808c1233d979d9c60cf8c8cf60763e178da680d9dad83f907bacc6f2d9c1d7c5f06c7f46045ccc71cc218fe9dad8f94e53f3a24658cfce2fc4a49aecc226c41f05ad8febb41f054b1b072100a2d010ce4d1b493d82f705f19ecec33f182cf67e14c3ea5a6b8e3b52d10cbe533b1f112ce43298de9a9fa0fd02056719d4c0fe78d9d7d2c20f2caa964d0f70727))
(br 149
(k 6 10 0x41411e09781bd92e8611b112365e658e22f398f82839081546d94112360f4ec12f2f90bc7f917828fc6837a6bf9837a68bed3e4d9410459433892f69)
(br 117
(k 6 9 0x5ab28138f9b46c225e19cfe6632ac76d727d978d998c607d6a0e1378c1f71089d9564fb332f2d07ce2058d8138e63e0e363fe0dad44f6d5505)
(k 7 11 0x19a6c06e3667ae084d2109798da4b285ac61d8227114cef4c37118ce65b583969786613b04ac199b8e30cc7fc4d2bcb23690731fd59e582c7306f965e32cbd5484cb0bf96aad6658e23e9a0e0a1a4ac2b082426b3b2f06e551b05e2362bd1e7960b556d02cac1401f6913838780e420a0f83ed32fa9081b3f1dd597a684e5f63a1))))
(br 171
(k 7 13 0x4d83dee8419f8cec048b2cc842545b8d3cc6185ec9b22484599bd4d9c1c5407318c94b12cd7cd19d25bc846f531c6769e021b9420ff0aa0aa107f91e284e6f5134ddbc05368ec3b114cc8f8c358d7425e0d524762a8b7b00b42339341ff8a00a3e9602b4b78ce02b5f183878d8648fb909364f108083597a2dec2e828ec02eeaecac8c02a681f896b070f71)
(k 7 11 0x1822b1f9820bcdda405e095878e33f1505182e3050945f50953e464a6ca992820ad2269b2a641135c60fb08dec123d18d221b989bc7ae2a3050cce37b8d3494ec040fc5846370ab6626f1808286e210143d7417aac6c55a2c6c7c40de6c371f74d1ec41370f09a4e518a9c64a023e76046e3054d3f2ac6905ef6de3661b9ef4c2f0f2ba1)))))
(br 159
(br 176
(br 181
(br 98
(k 5 7 0x178780282209aec605431040fa8882b4817a0819f89a4eb54035b2f33)
(k 7 11 0x47b21985ef2a1f8b6d0d740c808cda48b0282e45dbb886615b298c8305030fcb32ea18862f79534989a601016dcb3175703f74f54505e8a0510c0a2b575fb12a5633d9032d52b19b483f621b18862f7955d4f9b9174b769074d30301e436f39b4ca58c0f906437464a83e4d5a369650a15fcf396ede5214adc01a1e9411f1))
(br 185
(br 111
(k 7 12 0xe12d82bdfdadb86e470dcc48b62bdce7a9de5b0c7660bb9708731588c4afd8c86544bfb8527a2bacb48570283dc3e22a9ed9882d70fd8ae321f8add3912635915c2d74199fdc3c571715d542ab7a92c2941730446317df98c75657d39b)
(k 7 10 0xe8b8148a05e7e32a25cc5c6bb980b881e61581534ab134bcfc2b8bd24c6e6522751422ebb285616eb979a6c601ea3a2f73053101995668ba732554f9ade0b050ae842294e22322fa954ac02ee42b1f1e733290f2e4bf6410284e2fd9cc166c66a0912272f0adbf2e70e633de1785cfc157415afd9748289694f))
(br 169
(k 7 10 0x630e49c53146961e146961fbebfa014571929db83ecc636b8aa3f16979dc07ca8caa369a105ed2061499e9889b707827b7259e8d90f2dc1ebe214b18f654d912ad202168fcaeb746536f)
(br 165
(k 6 9 0x39db86fcb1bce4bc644f31ca843c73002a61157d464bd5c1787e8d5a62ccbdc196f698783a1b533101e6a0bbc25b2f008d8b2028a4e4b32cd5e2d392f3303)
(k 7 11 0x2f3281455570ac7e571b0328c95dbc04cb1d03eafc2d25b841392f332dc0a274ad5c8b03d45e0a193100c8ccb47d44e5e0ef2a56698b02d36508d20f3e704e1e22f9bcbd5469ef4f0be9e62ac18e672a12901fa165f08b552b3531050fbf)))))
(br 196
(br 116
(k 7 12 0xde0be6a5629035675f87e81fa2943298285fc095407bc094828da811a8f8e988296b8bb29810e692563e19c42bfc51bc7e35278e6351f2f0d57c16dc495281f2f030ac3b2e54c1ee3e3a2e3390cbb082933a20d2d9807ba694652218e8f81ee0a14c4243491463e533a0173c1fd20a040a3f4ade2288b3e0b767834920c5381458e8f8a643057301)
(br 102
(br 195
(k 5 7 0xbf0c43598a9a1884290c54c31168524e1e94fa50c449881e2903474d)
(k 7 12 0x4b23862b32a2703dd0c03e553c0a52dc4c4be9a1344d6d158789a715f0415f0f0ca430f50a6948be17c83de046a0e8432a10b2b697e21909f80eb3e7844acc414cc4bfc2090c0c4b112322b5f310857e2f4f0fdf5fd16f42268f4821e089071965b643c0cb75f01f7e4303ccac20ea98a6be63660bc3c0207948df15978cc3301031c43a11ca6ce434b3173))
(br 88
(k 7 11 0x3a9e177421ed3285ac5f411f3b89e17c0429a11f3b9d93a148f89ae2f1f0b5ae1d0bcc252421641f2325ca82f008fc4843b33783ae69d6b310d4c217aec7d7c6402ec23e520647cc4730b83c0f7d314829698fd08aa171d4f2b)
(br 158
(k 6 8 0xf4d002a127211b10c9a32d357c13af9a66f4d212909c8606d0c04771ccaa1ee2e698039a3b844bd340c27a8db3e8a1b01b3f1f11131)
(k 7 13 0x3580103434f903c2f120a117b909882581b38843d4c820783dc291980414b7b4c0d350c9c8100661bb730b2de730763e1113cbc75461bb0bf3a5a0f5ccbed3e439dd85fbb05c5f018796a7ca080343308730d8b8629a47b909ece05c6d84bf7616482be1bca534b624b72589e3781a18be822acc41e17d7f5064500db6831f0753c0f2d2153272f)))))
(br 192
(br 186
(k 5 9 0x7804062b8fc148a285d6420f03b2f035b0e8de3b01532dc3f0740206576341)
(br 146
(k 6 10 0x1145ad627981e5e8229ac45307becc5830b98ba5407dd83defc14449792abf0501e822fee5760adaba02e59052087b9582980b5904ecbf0b8bc4053380a6761bb17e62170f757)
(k 7 10 0xae17230ae360f95315d64104a654c2044fc33b60ed6ce914c58f8828b16d946c7c42c904a6320718ea63ea1b2d0b43297ad4e12d03254168cad85669a557e323e3280671531b312ecb9957081fb7e298432abf0514ee117035739)))
(br 180
(k 7 10 0x10d125cb2ad91217dee5944f914cb4146cd308ecc0da98e1d575a1dcab8655b0e921651b11ca6aebe448523100a96066b32c85942fea0d9c2df2de5c2eb386cc854c3c9482597a934a43c07f624662b0f166ded34d031bc035fd534327)
(br 152
(k 6 9 0x17c5b909381395b296cfc2f5a82103dd2bb5f5b3b04d668bd7c6ccf6417e5e36be35a78311f802293343279b)
(k 7 10 0x218879a5c8b417bb8b08a61b9116ecab08472188a5350cb4bc210e83ee812f03d6ebe0a05c8642219c82e14e862e725f2f118eed5c950b56cbb4719c9fac22b85a218185ab6952f15e9ce42497a54024f908c31aea196908d6bb01fab2412d5f1f))))))
(br 143
(k 0 0 0x0)
(br 149
(br 165
(k 6 10 0x15c6c195ca180a65968a4cc041483d0e94218c333010320cc41ae1e60301528325e282855739)
(br 162
(br 176
(k 6 8 0x12888cb880ae1571aa5d2b014fc03571b05e71208093a2798bc6d24cc6d839035b5d1c20fdae97b8825d391943)
(k 7 9 0x1124f53d90c7c38818d8011b07c64218f90ab325883463606ae0ca05075b00e3a0c9483207031f364029f9768c21b59941c6c1586c1c4100d0f741d1557210641d0043a0e2247c64c40283b6c051125e323e1f80a44ae462ca0e3606124aa060aa065e3d21023e1b03bb578d))
(br 167
(br 195
(k 7 10 0x3a221743346690103a22010013941294191683dc05adc664348891a19c079c1434a685ea34a68bce5043485ed50a9c80b58180200802360a009ec7ec1d1a405acc4611c9a4161287fcc20eb4808c269a557)
(k 7 10 0x749e41818143387bab834d4a68691ff8183ce504695c81cf6c50bd4497105e92823881e838a7201c759d7f435d348503c6682720642803d71d67b30cc2a0ce0c14622f00a1d570d2222179c571fb07036773))
(k 7 11 0xd2620a8348df085e3e82061885615a08180fc481b4e080d21e068272675480deba64a40157066428d06767323c80346d206de15cec570501c1581b48d8211baf036d2eec203107031b1ccdeae189520c7241c796f0369069016f990f765))))
(br 165
(k 6 11 0x2399039ca88c64195f0728243211117c4e02f72f4d109cc645b83d4650e6694a40e504862f85a23990f110cc273b0103)
(k 7 12 0x6fe9250f2102b25224bdbee3a11c74264b0af812d9d08362521811ec9a6ccde8252422181b0ac7ca5040d342a818e21a504a403e4a3556cc6930b7806074319edc99014e208883ba524200e0a2921613157c3d94104d6be1e03dc48301c99330f2921104862e904864c974993310c1c843c03e365282434d03a7)))))))
(br 175
(br 196
(br 114
(br 161
(k 7 12 0x76491f4746d00cec5742248067d1d0ec3b7137419f183cf6c73ed1ba17f30723ef799c046ea0df41f41b98faaa3a03fc04b4155edc40857401a36d1d8dd0c58ad085b473769e5025507a1106556d3880829daad0c296211699807673b1ec768d89d768da053cc5a0e269d8193c1d07e043080955cc49350ca1fb355f338d320f1108f885fa9f117d15)
(k 7 10 0x1bdacca02150a155084de4aca1a1345ca10ba982e42154acfa1a0dc040b4a8f66f6b0d5f712ac60928dc12b5b984a0165fada0aaa1a1b9545c2a9e1a621730286840bf99ccdd1ba3e6e692ca2e01c3b11530b432a4be85fa4d3b171503))
(br 98
(br 102
(k 6 11 0x69be401034dcdf2660667ccf1765fa62b98fac095b160a4cc7fc0e8f97619a798ff82fd52988045302df23f60c48d32e301bc6ad8fb110133fc8a9577d1608d32322281ed)
(br 88
(k 5 7 0x1f6745419451f03ec4e984dc8d1319bb0d4de22b4a44f3311f10627fb7d38d5a3f6451f1d)
(br 95
(k 5 8 0xbe9662025d8a63a2e0bebb3109a3ee2023303ea64f1d0d)
(k 7 13 0x45e3132904c4d1fb0cc1319451f7b4041b948523089814a59ac4c0c05047d21c070ba1c7cc4610c37a1fb2b71c4e3e275f4d44cc10cf8a03b7a984b4d21883c5530d274039ca7b8232ee32747ce335132749d1f1831e0fd8fcbb8e1c0c01ac5830309808260f1353304c40818f663be47bb476112fd1d15))))
(br 82
(br 102
(br 88
(k 5 7 0xf20089e2ff31a36d0ed1f5650dfe6bc6320f9852dec52b)
(k 7 14 0xe8c4c988ca2a32315ba098788a9f81b92de4131d182da0225e3dc379c131cc3cb9c7b86b282682002e6c5371e88e1b7240a7c098378db4569e65fa00d1f60238add7e010d2f138d2e15ac83251f1946de8e1b89f2e0a8071400a58f78c8c1fac9460728c0e9ef2e06b78b25f0040c0d31c50029600898f4070de3794d))
(br 111
(k 7 10 0x1483a0202ff9fbde312a071702e3a0246064041a8e0052425a3555563a01ead62e13297f309a13290740735940bf43e4f2ca0ce0e763f0ea984f734b8799711f8d34970edce744c419f81f9d359d86873479d80de33f8715)
(k 7 11 0xdcc42f928682a451cdc6522612852ca5632085240d2502386928f81f255f7102a497913134ca0344b871f0fa1a6a4a6207a432e0c8ca43c6033166e656f29010322b79154a30f8aa78655504c0415b286b883702b552165170f40415b9953c62652204544a0946a2a034d594bf407c349413358b311d)))
(br 170
(br 66
(br 94
(k 6 8 0x10823528dc743d4e93a3fb9f21c1a2e435be8c055c0e9b839d5034833e7114809d8a3310e21a4a5b82846988e86fa301576d)
(br 214
(k 6 12 0x25b843ff15a62552c0147f0cf9fd824baceb5f71fdbfd81f6952352a586f01002e646a56b190260d9508b733786a983da51be4ae8620dc1)
(br 70
(k 5 7 0x1489604b10048cec378762a02a10c87f6190ff8b)
(br 226
(k 7 13 0x12c35809087612a39016b0543a0fb4b73718993e3b1cce227dc59b868358f995c042b8c16f9b55e0c0dbb1d38c784a0c9384a1d57811242a0983449570c5b4754200802fa09b693fcfec00a98368c11a5892d633161e62b90e0e8055e045701a5feda0a5081429026bfe0de70343e4bfc09835740da31d8b6f9)
(k 5 7 0x29819010ab38329a1db8c14c057432e6261bc57594aae86419370d)))))
(br 146
(k 5 8 0x1253e450963f06e620d57811ae2c3fb2fe8c0dc16d05)
(br 50
(k 7 14 0x47886e32df219b047ec7191bc8316f0c78db4191e68e2c194cd42e22906e06098c4d47a3a0260d03028a5cc578b01b4636e0b88f983371148621b818f4740a5cc0d71c11f31fb0cc5fb0680d01104df86c43fb0ce96bf6460cdc42bd18eb6bcc786624dda2c0d259d1c4535713eaee65cb780a029893eae18862a616da3882368dbc355cd40024da3570d3745)
(br 34
(k 7 11 0x2b9f53e459773e026ca52673a06994ae328a42ff579d0d46fdb2b699a28062700401030dc377f3310669a3d2900403005841939730cf8c4d9443988aa0629150640eae865f62c290c80129030c10d611f4da063d1d578f)
(k 7 10 0x304331e00d345775b39026d05529182fd151b446699bc3e594d30f5bd5c0ff04697c66f050af1e178c0d2bc94633146de0a0054c010d0c40523f053eafbe850f906aa6468a03202ae09404c457194ae465fdc50aa07a60199419576f9d)))))
(br 146
(br 102
(k 6 8 0x7ec161a02a161b8224a98aa0b130340ddb0a4210d03421311d590c41a591348c07a988376c731fb9937)
(k 7 13 0x1a6a13b16b2993707d845593084c1f7760687ec0f86a29043b68db53a190dc594ff518b2a36d0c8f88a14b4c7cae2c5fc38217b0d2521cf6551a8ad080acb898561be115c3b150d0301626284ec7f62b3704c6e059ef047ec2b02cd42b7b014c595a8d52b29937451d))
(br 66
(br 186
(br 94
(k 6 9 0x1a2dc842bac869b81a9a0ac5ff9a1928c0a0853dd9a1a0081c65cc528cf18982101054023db989807013153)
(br 214
(k 6 9 0x209b8020e87980c62a614ef4536aae49503d472a7d6e626005071c82d2d3627c64588b0186a981d8b137b)
(k 7 11 0x14321b80584157d130040a1d83c4540c1d9cd0a261d8141361379b948a60a4044c085244c1322d65026eae09826de614c0484350c604ddf429adc840281868592feef93e2fd5b86ec27b730f69b559d9f78c4c7cc0100492570289876493da98fa050811d5957376f9db)))
(k 6 11 0x300f046b5f870040a008c88411596b241570283843320bb6c413144143a480a867584dc010540c0740d9d7e2e0fb53))
(br 94
(k 5 8 0x147a590841c165cc34792c81c84dc130040eae12e1c1e22c9b989a8574a0361a1d2b7b)
(br 190
(k 5 7 0x94190107a42922f6c40852d4fac1cf610ae4339022b53eb0705)
(br 214
(k 5 8 0xd4c2b131d070263af615d28f20bf577960b04c760413e305)
(k 7 11 0x92e327f8c8037d2bcf81a2102cddc66602ccc13e32dc6239b8c4e05160a01b360b372b8331d7d8f00c1919adc842512dc405030d05642195e8ca7b732978c4c7cc2b205c60adf206e4d0943596c41312d4c53b1073d86699a85c40cec40e6e520566f6229839ec763c06ee626e3b112c4bb12c83828870995856197da579))))))))))
(br 214
(br 146
(br 176
(k 6 10 0x1b8e9dc0187fc1fa069aa980d11a701ae641371911662384dd34032a916053704ae6550b0d2b114de205014aa37d8580a6f6a0680a6e06a98110d4d2b3f)
(k 7 11 0xe89cd93882230463a0316eda230557a30b40d1103ec060eda8b40586829f8b55097a0a7e3b014653425ec81139058ca380503479468e858c80e9a80c54820687414fc058e9d89f183d0d454741d02882e1d92b01d17268a9d8c99b0e416da01621b149e101417532357c1))
(br 111
(br 153
(br 70
(k 3 5 0x13247089f80e632d)
(br 169
(k 4 6 0x4c8a8ac0171013c3c18a969328d55)
(br 187
(k 6 9 0x1bc1954ae2a95cca2bd587a8aa14ccb8e431d0107f0e2d09c22088e8b6ac2d7087f30e1f85a3f3f90ff854e0c2d5515032cdc1a98338d1d63)
(k 7 11 0x8315a04078f15c7c1ef3c7b03d7c78563e4e00954b40777057c13298c5c0460cfcab0f64e39c6c18e84e00abb88c61384454b54c0ae0cae0a03815a72aebe3c227e04f062a5b0e0be5422d87057439971005b9731d552fd))))
(br 149
(k 6 12 0x7b21c108c23570eeca3bbb4a9a31397071951ab10270bb60c63e8d109180f55488bccbf1886033bed6492a8dc10ed466fa9d3fd155da1f25a2541ddc35c1844a6372399)
(br 161
(br 117
(k 6 10 0x7cec3b2918cb40b5ec2d1ff830bfd242d8505b0649354d234cae12e4053294d7fd24431ca54ce964a80e3fe436b0b0cb2e57518192d999d)
(k 7 13 0x526e5509c2c355595405310729255155353a01f81bb4900b762d350867e2d1115d542c542667524651050c43991121554a69c1dd965d32154149c7310994c408afa8574b32a669ca44b01f1f3490b596aa350445a379af88aa1f32f970879859322f51ac9672a94d0aa352f975ce8a838aa630a80f57b8518c33a48d470c1956221e62a10c446555290b1d))
(k 6 8 0x212683283d50c05544314282c64ca69482734e65354210c9c4399011320ad33137071050216d055501065cb89d5414c407538a3532180ee34d2700e1ea01cbec0aed67211587))))
(br 116
(br 66
(k 7 12 0xc10311d0943a02db4601b161fe01405b664bb3985fa73036ee3c0844c0b128754f54251981074ac1c216083bc200d0aaec5914040d1d1cc16651c08421050cc39043982c14051912d0a422621c7645010942fd730503f4754c1c22898228089a983a009cc1436649c3d264dc0fb5323)
(br 162
(k 7 10 0x3ec0201ea47a6081f3ca917893cc130b42af994620cbcc83352542d0a0f5e3a0983fe5fa2dc162628db534de00e262f32fd21830e71e0969ee1e702315ba98261fab2d4c9a0b14f0420cab5eda4681eaa60f4602fd55af6d990d05)
(k 6 11 0x5b884de64311c9bf040843366260047fc0135530375f8694c16641cc141626210710139828b9052f30b73982b7ae5a9805010cd73050d99cf27084f2e1014438211474af059947)))
(br 121
(br 99
(k 7 13 0x633504ec6f611af617a60c62b277b53013c6b197e0e5fa1fa035830105a325304594044d60c541c29b1bd97e843328084ef7161381a8a8bd4032a32204cb8e1a31a985898c18f264432fd45888637d2641cb4636081c7c5c7d05a0a0d991bc9cd32195a998b2137)
(br 105
(k 6 7 0x388e290b324030e1c801e72709a98a58b1b88b12cec3908029284a8bd3a72651c3d9586e7b3f00b250507270d)
(k 7 13 0x2d8c990382c34a92a41c4c63459b95a08cc9584cc18131907568a821c260ead1f830ad451f8b01b06c65a09994c6523583f0606b061ea1352a3e354b8721c6a2646427074538c321a838ff86928086ebf0dc1c7106ee316423898d4c250024b0e2ddcc0392c1627764c91c94d409c1e9426839682e4d25710d05)))
(br 101
(br 181
(k 7 11 0x106e50e273b7370dc5c010e9942a509cc0282266b4320ff83828989913630ca3289826c63a0ecfb8e5680e3e3b1ff1adec04130dd8e86142b1ec1f0111cec992b5d0c7c6320e89202e51bd6c58491b998a713a10ec6607019d)
(k 7 11 0xb98c051191d340701c7ce325c1c6599112641d00f1932073fd10c3197eccd39688d5d71a3898c6028dfa9521d2867071ca8cc602264e01c44118338df42dc0b4e03e789852d7898c93bc8374d6f))
(br 161
(br 76
(k 6 8 0xc604ef6c61a22c3445ccbbaa806f1bb883339a9060d630dd350ba91d151c6992d034744cba49c0d0343bd22a6a133063b248a9c81a1de0c761d6b6301)
(k 7 11 0x2968422938e427a322cca6a02323983ec051a81635391321ea4be901531326e555b94e8b0bfcdc47f1d4d080a02425183a0e8f8025a5fa5083a03ccaa9c61fcc81d5506a3e02a1072fd0042c140441d432e3bccb2856198b0d))
(k 7 11 0xb85b808ba98aa1b8088b37b7210dc5fa4d007ef3838080fd2b14e1fa0eaa0a0aa56ee6988b288de70d43d423b691bc21ca1f492ca115405340105c3e47e3b80542aa164a2a83e0d405f4372b5d8b0d)))))))
(br 190
(br 187
(br 146
(k 3 3 0xe81b4699)
(br 114
(k 5 8 0x6806be0142b36ad6d8037906cb8982606b88260d0399)
(br 98
(k 6 9 0x54c75a01b1d8204eb41531e0edbe85f09d68152fb071b01c6fad97082a60d4062a417d990a60300e7c53190704c13318182666f614c03137d9927)
(k 7 11 0x2be097f32268f699150541a8a89a58a12900c29334631c296fb074c9ed1425cca8c14068182a4b0701ded46039463899809ed144b518960e0b9e4e0340cb2c10cb650d992b409d6be85f09d682a05071b28c01a697c018a8144c1e5de4992311))))
(br 115
(k 7 11 0x18ee2d0700dec098e80d54318fa263a2349e04594c7962e0e95403a08889819497633b70c636679393c5577a104a222d0c603212f8c6211dc4cbec6c508de379157e5ac844106c4430f1a8ddc4f6c632f84c04c74445a072e6588c717732cb6647d14cbfcaa1f4bff3c7114a281d7d2d2701)
(br 88
(k 7 12 0x130845eeb12d0323622020744c1e44eb4c21693808e68c23146035a579901d2d08aebd82b5d03457533189ec3463b80d89d19dd6a7619e30c695391195e64990ade431099682f71377ad5f90ef2aa3077bde3519d95c32014b41377ad4d)
(br 82
(k 6 9 0x5f2340c055e446062f5e4bde36080be80e188f5bc1a17c3401ed45409d480f960a06f32e3e8dee01e5bb80353239909915034f)
(k 7 12 0x2c40d8140e5cae2fd4e643c4874b013490640a029904ca60e1e200d182b0738c018983878a8f3c9c0ec33c699a102a36069e1fb89c7db504cd41304c045266668974c8371427d58927b831f556d41335150303c43f281052d00d46818037913970de00a9878806134b51cc97a994f77)))))
(br 202
(br 187
(br 192
(k 7 12 0x4346805a71078c4c56b8c4c6c0185c1a62256b44a828541c010680e9c008d80ddc4e5c0044c0eaac0a02a60e97e0a1a068023f1486c0a26074e00b06030d7d2e6268eae034bf315717e628ee34f02a7e54ab8348d4d01fa27c66127)
(br 180
(k 7 10 0x4454888289ac40440c54b12552c1403444557c0c80c540306829cf4e632e12c4c533912c14972fb57001cbc3a68dc7b4b897c6262580702e95304ce1b10d62609a987886b5c829b80a5317ae6e3134bcf003528144c030d4b013e34bd50070a4b97a727)
(br 184
(k 7 12 0x68c6340d5f063524d9c814a91c952320d868193502c58a8e139411300c1a2a402331303d452410a81be8be376200c0d01cd826322201bb9865c018157ed360565482329e14f0ece4692c34331ff90e1e200c2a68650f12092c85259486625af8809c24b2f510b724be71327)
(k 6 8 0x62189dd8425ef467b25d590ba07aafc2b361a1982aba19867cf36264e0c47ae55f0e567018d17ecb200c540357e113ad))))
(br 169
(br 192
(k 6 10 0x418d0074b050a8994e0069c762080d8f03034151ce44753c6ab83109c18342bd58c40e5c0063483c600cfc3957a727)
(br 184
(k 7 10 0x1c80e3312c179c232fc8e6541ccabe97a5a82b1e0633234be37625081139118282081846ef7a763e8eca1018179e6c24828ca785fb9b254820e339700c02055290e104bf420fb076aa0607a808987894a018527)
(k 6 12 0x9b3bb08a9d959234b215c4c588d95e3786b45f05f74e2600ccb39a757063060d15c8220b6b4c0e5c4b91fa1fe5f1699bec3d4d608a718569aca5ee469a98e2cbb51be78a641a72707)))
(br 115
(k 6 10 0x1b948aa0619db86e018a4059c0646e2ce3650e2660d93e86dc611143b8b2703d4d64b413280828d7e62dac71c58ab1d01e693801e3650744b034129131951a20994ee264f17)
(br 88
(br 205
(k 6 9 0x53a84eeba708327d2ba3d685657026320dc653c478caba383d2f71bd68138cd79dd868c4bd6962275d0046d04c2a22722319e3)
(k 7 12 0x158571f90c964c35a15f1e771dae89604d9622722319e32b44e0e43eb2e0c93811970649ca4191d8d8988e2b06eb4c43b4f0463a0e8fc8ad5e8c3095e4eba184856e31384776113ad174ae0c93c1957470cd5d09c66bceec20a197132f71dc421b37ada38f7))
(k 7 13 0x28dc6038360fda34b01abe1472e0e3913073c69e10d461a0388c13a34be7152b4a70708f465383f3ab8f63d887cb46d89472f4e02b42f67089bcb4b071300e1b0f301c14dc9c5b84e86021709c72268209e6d5a0264f7a0999f1b2877612c8f637ad17c2604ef65c8257072b4131b2b4391397278014757a39d)))))
(br 184
(br 94
(k 7 10 0x132310261607c88c6c139918c072154602a51327190b48e0393805329384e164d711160b51938d8684e4c8ca4ee2004cd42362e8645d0c97ac588f508323a52098bfc660988e846e148409b3f42058e9d89a13194f)
(br 82
(br 115
(k 5 7 0xb82f165b85c5bd39dc4d8c09808421d04c0ca56e82013291d0090813290365)
(br 88
(k 5 7 0x1321b2f5043475a0d89e3a773b08c290b052163e11cb80a85dd81a0a9a82a782ff051b19)
(br 169
(k 6 11 0x8cc604e9d040c8c5525a13f74ec8701c7702de617e1cbf4540c919328e020467e9e11cca5c1487378e2030d77)
(k 7 12 0x1747eeb01a06760700c3aee1dc4c4fe11183e6f40f921c070de70505c0fd539dc358c130c89e6064f4101c770d6501315208269763191c259130ee268d63132eeca1a01814829e0b8ee1a09a082e0d05f9c13410500713031dc359403d65c648d0d630f3003632918c65131040a6599012f10b))))
(br 226
(br 187
(br 58
(k 7 10 0x4c0d55036841305c34041706826036300405a1df4f30a40da104c06020b834c618e8403be31c2a79b7e81940c4ca40186d080d5f0344c06cc1b2784b10e8c4c0c199c86451868d8a4064f2fd032524f8b15)
(br 46
(k 6 10 0x18c098c826660760619131f270320de111a1a6a9ff8260186a5ae81a5681d1d38268e4f11a01a58681d8a819c24b0d1377)
(k 7 12 0x265206d08260b868080314956d41713c349419056fd04c6332809548e069383a0980c0401899481b439f22a91c4e03404170697eb8806ad23c647fc130ba4801198b8f5b305c31818680140d2506726318c344dcc128167c476503634198b312347a0f40e04130540cec0cd381d7dcfa50ecaa01770c401de8264e4097e8a8c64a3b8662cb48b4099e1f6d056f9)))
(k 7 10 0x28d5a3d81ea0fb3b9c8ed7400a583e27223190e56e284a56ec65b8b8724db2800f5cd9380682263298c2e3285cc7665684633163285cc63185d3cc6513c5c0f563b3305460e52d7446435ebf25b88265006529e65b9949b2720b7e8ca0cc594a30c5b7cb98985a4f170ff85))
(br 250
(br 46
(br 88
(k 5 7 0x27af55a0691d4e2f84ddd740a8f46323353ac04174919)
(br 187
(k 6 10 0x55713780c9c9e0651327b53ff2641f27278230327d881327279ff8789c277118650d0ba9b030c89939369e9647)
(k 7 10 0x318764e18c8c8f0df0d38032307b0d1318c0e5ddc191da791c4b89e3c171c4349f0200c9c1520a79d8070d13c3c46cbf48f0291e47a09940ae23e9422782c09294e27c0894a7285dc9f5e213c26174b0264e970f5708788d80f91c0c9c0a86e8415774f3b4d)))
(br 186
(k 7 12 0x4d872b93da6f7c7b8b004017b03a52019b850042a25aa754324f0b04b15870f5940cdc90a00cbd52e6c4d9c32cd81c89cdda91c650cb3696472fd0662c150262a014b0b0d01606058f43c4610c96e7b0ac60640f721983633b20044d0e0d9b13c06466f16a064d9d803b9338d4d)
(k 6 10 0x278264f0788c70a5da7192ba8e4c9369eb20021ae20ee840f15a8a818769f2e0c8bd199919415870b8197a8b4f23)))
(k 7 12 0x1a6300d324727ea81fd8a6ee40e098134900d89ef542587f63720992401879b7f52718c96c1329184fd50c6feab109f62098493351d8eaec90ed327cd93982952098c673193843a5b040c14ca47be2789faa5881c0c81ce7553632ce51aa33fadc938e209e1cb93d032791a686332918631d156856e19765722312d7c4673f9012785)))))
(br 187
(br 94
(k 6 8 0x5c4c9688c1552946024e321322e621c98c4c009391d5d4c9900ebf009ba8c9c3406e0a3332a34f)
(br 82
(k 6 10 0xf60536d621474e1b1a00e1c870d973101cb202b2e0e25c34a7474e47130f41a4ac58315308c641906ca80d23ea865ac140301a7f243131529ca7971bf6c0d1bfa43e59664a34f)
(br 226
(k 7 11 0x8d0e1152b818999613e5402862fcc8632e59b8b84e056a4ba06531317446aa72c155d4b0d9908c06deac83a2b2e826664ef633c14ee31ce9ce271858c052b89f162bceb995a430648f1a622b8272b97e89f3ae65681eb1a633e77e20280d5500ab80a09b188eaee6318320a23ab97a8264f6b0f30193f2eab44c1327ce94e270f505c26927715a3)
(k 7 12 0x1316433277b03592099486e2e508260d4b238acc8052d3b89b190fe23ee19d915f2331f7bd2707184337b06403ecb52ef40d252b45716652bcc8ee0e169462628d8caf1a118ff41f7324f9f39d))))
(br 169
(br 94
(k 6 10 0x13827192906e0ea31186fa302a3ab93c009381bcc8080232de04c0542a64c8693dc40686427bd09f148d13b78089e09435c4371ab7828278713ef487c50324e4fd3a131)
(k 7 11 0x9ef600a8eae308649e8c6b02a2677391a6b24e0e07a6e2ac29391c955f91cc8597b0b2726f0ac37169993cc8052d3b84aef378267fe379ba149c1c3fc8d11c473216894032794bff97e01c694e264f2fd04a020df4c4f87a105a551503310ae2651c693c4711cccf88b246d68593937cc84a57070ff9d0050397014020281c68a797132781f405c5dc46479911))
(br 115
(k 7 13 0xdca406148cb4233b70dc02ce3e80229af0a49e8a0e832af22d0a34019d0649e2c114740601b994ab93201a9c220eca264a8949903ab93207651709cc9469e85cae0a53cc29a10303f43a2340403292d2dc294ca8ebc1945271363)
(br 205
(br 70
(k 7 12 0x9a1c8721d3e4870b8341c81a844cfdf9c130fdd2c27e6b78070ed629c346113bd064ad0cf395a19950322614be94262d7160dc8c5180a3ab8b2ad2dc7332d30346ede2b9eb1829011334e47a165)
(br 88
(k 7 15 0x267b01b42779915a965b8a45727d7bd18278113e84dc56d181aba8e186b411f54c306138c93e8cb750ccf781d570c93213ad15000ee8d53fe64da0047c1d11c068d5c3d04d6464149dd424213ad0f30ac3223a955c37174af2a43993d832a5238a6218c969deb5be76c6329801571ea39ec2b99043b69923d6a29322b0560dd19094eb4a31911)
(br 61
(br 82
(k 5 8 0x4b80e963d2ddcc0d09d38ee072b4ee07bd1501aa7748eb4c7ac60388d0d9965)
(br 226
(k 7 13 0xc64231898474b8674e06b8b4dbd4bf2c892a7d213a5cc97a13ae82d27337b18c8e1855c324f460cc9d5a995187a13809461a9ee0f58cca0fc95b469ef2e0286e4e6531d38c7a75e408b41ecd9762ac611e955cca17e1a13712f48ea7a3056f9)
(k 7 13 0xa3028264e08c1594c61e81437270f594c69ee04c6e14dd9549dbc44711c14c6658f1035654b438a8370a9323fd00e26877f5df0340e9ee4f7a1b93c4393c9d7a2a053184e2365a70623a712ae991a31994069993bd836bd2b98cca318349e64575e9940d27070ff)))
(br 94
(k 5 9 0x688d1f0d88f324393988d90380e42528c938993223d1ab932a14f)
(br 226
(k 7 12 0x3f2028b40f1bb12496351b07dc4641b8d99819210b44eb4026364e66f609c6c27032783e4757a30033bde8ac15337b04ca13705d24bf588846e1ea11d5cc71a09c159664312b4542b0c938362b0c8280102a3abd1d7857597082d03eae4f058304c370f54695ccae216e9cc833157b0ee2a02692776123828470557a36f9)
(k 6 8 0x511d5c570c93d18b21993bd81b89862ca4e0e08dbd4bd4b99056337b15c9231c699664974c81e23727070ff))))))
(k 6 8 0x1467d074228ea389d010e8ae655c0f86f6c643eb943e9b9895c8429e0e8c32611303e4772b99ad))))))))))
(br 184
(br 146
(br 92
(br 168
(k 6 9 0x35c544a2480504c212bb2ab011ccb8720acd83e45bd230179681a085f0300684544c0a9c8b2250b0d)
(br 228
(k 6 9 0x11af9ae922a9624b582f0a9dd427221cbc25d08a808983baa804e43415358be413b85f54f0d082a02260e47ecc9230442d1fbe13d04a15790d7b)
(k 7 10 0x8227030343d7b13eca6c0a8184a9b772ac06cb83f7c2709040f65ec1512c940d9b015fb02f81984552cbf3880b118f99c66ca1696b041153900c2c4397861a11501130876fd251dc6bd701858019526c59696b390d5b)))
(br 100
(k 7 10 0x8a1b1a9247d5a81b3e351e888b50a904448a0fbd70151f5110479a0d46c134383444567c01a162a4111b50302a37425083111047645c05e48462a1c97d7ed70e1e8b711392482a16263783621cbf2a22726b85471550b0d05)
(br 196
(br 68
(k 7 11 0x7e2c8b490023e06bb92914013584c1a0a1e4221651a1aa1452504c1a0b3f7a01f89ce482a5846d645904bf0513087253901fb013b9283f60a161ab61c48a8222834940f17afc08e48081626017923f6970d05c1)
(k 6 10 0x4b5b70889c8021622c35054b16c49276b87023adb8444e4d70bf67911050b0d023ba350d60d19d702d1f0d4468692cfde82f0a9a8c8259f16e0808010d777d))
(k 7 13 0x943ec10390d250946a2dc19f02fd350d3d81f0729f30e4a236a027706f2f02f5f75ca114bc2f053857e8d016a42f46aa4050aaf9caa8153910b725097c6942820202858986bc688a1106f7cfa286349cbc24d0b5e2ee40b405ae6aa10d52b161a82a58d702a8554a1496b870dd2a684d73555b90bc473c86aaa0a721afba35050b0d19))))
(br 111
(br 153
(k 7 11 0xc908417814e5a51c01d2c843902839951169790029fa00ca9380e039c80e7b0ff139a6029dc4f0ef2be11d2c791717f4ea409d7f40583c91a53296055e4c93493c383fab6b98f4c2c35cfcaa725098c77657b0144199da85505810aa0a6a026b8045ac1b4d8c0d879926955050b8d)
(br 149
(k 7 12 0xfc113f30841fb44c6be8360a838367f621041d6c088d8225a168157d41a4bdd2b0e2a5a5041975d5242996fdd08907210ec671a10e3e3f61169810762dcd850551e050851b4e10e5e925a1bf350e51866554e3483889f918ca8d032bee5a97ddf49b2d41e5c01cfe7c3e9fc7b48882a054fec4a921be80a3f35ba779)
(br 147
(k 6 11 0x12c261e227dc19560404218431f810a7e1d7dd5aa08d724b0774e109a9e24995c9397819c091b24234363086aa2a86e0414a4109783b2ff13148210555a1)
(br 155
(br 186
(k 5 10 0x3baf758f2d202d35015083e2deb09978332f09867d62b72257acd20cfac1fb69496b)
(br 202
(k 6 8 0x44bc28c45a40408b2801e9568cf920a4a82235011565e43071ce22775f154b07e0cc49783f8f15b9)
(k 7 10 0x15a0fda5cb6760be2b561b070154b5f0ff2c432dc92a96b60fd814a311022ca150de3f60a963541dada51c349f469c907f2a337f3650b42d810d6812d044fcc45c90b2684bc4b0665ac95b0c94b079700222358fdb48280e35f04954b5f0677237a59083e19d6c0ec1110966b671fb691523)))
(br 183
(k 6 10 0x138c425d09082db50b45f1b050f011799b1052c24d584fc27085b2948f65f0ccbea5f00e338317b87f92fc2163294636821d88fce214b15)
(k 7 12 0x3297fc02eab583cf094804258d9a41b4f506c765ff41af892e4493eebe40f8325f08a8078fd20c1e015f136829c8276509dac4b26c960a14b29cc690a148043d4cb06d6c15771249c70a4bc9ca080fea596f84358977b4b15771041ea1250470bd8767707154b790921ea6b275f))))))
(br 121
(br 105
(k 6 10 0x11a16475388e2711da44707250da8b8f09d174c1b0c95c83a7e8d6d20387f419b9358f9383f5b07f2a0fea7e938954b35881010d6947870d6a9270a9791ba713)
(k 7 12 0x1c168717c550de2e87113f21cd4bc8d0f2a76f058b86a2620e04a5453b56a23115d6695c88c7c0221f4b69394725064255c9396c38083646b886bae3884e47070fd294272383db835a5058476d690164e47070d24753889f9289779538b8072d80f2e0fc94391b690d1ae1e460640e9601c35a51c27e9a494ca6b278700e5fe011305))
(br 101
(k 7 11 0x2588fe1234129d0c8423990056f01c66b49c552957c2f1e9984e2f02ff55dd3d0505fa54302cbecd0ff3d235afc787836650d66110938f8c2214197c2808a906c641f4e0d8aa8a8b28c3c5f2aa943ec25490938558d05aa51e844c028823e8fdeb908336f0140fdd39975c848ca900e0a032367da7d7217917)
(br 161
(br 76
(k 5 7 0x1533055dc351d81fea71323f6ed272d0d435cd4901)
(br 86
(k 7 13 0x331d8ca150143c3fca10083c426f32e53d4b92a484bc1e87882d01850f987f97216cd83c335681c87b4550d41e210145270b67e6109bcc194f5179380e07ccbc643fc191f9832b6234e0c8be0e1988ba119b92873c1f85e320a22508661e02d160b06508cd38820517dc2a9157779)
(k 7 11 0x4a93c9dcb72707a030623d87425fe4200f428e772849d0614a4f425fec20285aa15b938c81249cd41ad682808053515a3b278fa10f0967a13d484ba9284f4bfc8f4584e7607c9c3d473b97fb085a1a829dc053d03d168faa1cd4060c1ea5a9c150fa84b1169790b51600aac41994527192f)))
(k 7 10 0x1994a6f0793994331f43fc0cdb2726fc90327e607f1a723f72a8e005a71a12a8a11d16cc05bc598fd8593868b743728fa08df62582a11ac3e1c5b3847cdda128880a1fe00f2e690500b2a0beae25dde4e7468d79b874c9386942b73b4c20c8140777790548c09e843dae1c0710e721fe2bec487072342c9c07e8169f2afad00a223b9ed3e55e3987790d1b5f))))))
(br 202
(br 192
(br 186
(k 7 9 0x23c0c8083f8f037fd0047e588c879984068265986d880826175a018263269172b33780ab88fb11bc2c29a5adcf04ca64117ec010046ec401a5570b18f0134c7fe6f0bad04c41298368437033fa7)
(br 116
(k 6 9 0x40d948721ce4260680f4c1c808f48d0d6f470298f010a4353f124153f1b0300fbad830184b07058680b11c1c35bd40d5305a7)
(br 196
(k 7 10 0x26820c54c1513bd062134b3742a87aa1d80c560fa82cb826310c51e02034c4260a6e8722a0d00a7e3ea0367c0a3606ca02c02620342c02075a21ca1d3255bcc40e63c548227c44398f651ac825305034725c9759f382a050377)
(br 206
(k 6 9 0x4cc2088178188ca90ec204c7a074e7e01a2e07e0a230e6201605d4ee829d28200d2c03a9151307104420044c0f06804c435236543606220d9561b0377ad)
(k 7 10 0xaa240101a3222caad1043f65a71040a8340d94a7313921c1a379deb4019fd3c68615329d2a89212b634b30fc150171d120e03d6d389afb8e747118363f0540d111910c0d89072107f7214e0a7e030d8d1120e770fc3fab00cec193bb78d98056d02a05033fa7135b)))))
(br 196
(br 114
(k 6 9 0xd5b04a5637118830586b6ac882675698472e69ac8230afcb8af92e0f6cd2fce2605c0da12f1f453099421a762a47d9925f0b0503)
(br 170
(k 7 13 0x6e96e10ca0782a58f40c7d0c2970e620885b41651e83402c39885b054f0ff194bf2fb81f1c03f486703c49ff84643838de552c0197fc8de9852592a7bc202a71cf0fbae1e619bae1e73a05030153dbc416c153c870681e2d983b47d08870e4363c0c01c787e8b9d1900ccf4c0301d2cd618805430337006b714a59e80a3915c62ce070d6f)
(br 82
(k 7 11 0x41a9d82a413f030046d054ec3ea071e035565e5600d9fb107cf547ecb62ccdf3f12320fc7d4c52312c1b2e25acc3f535b27c57120a00e5e1bfcecfa2a0604b7ac5010867e35039f01306c4979580e038680d6d034fd3dc25434fc078695e282ac8c5384657d032bad)
(k 7 10 0x6f0f57090e490acdc01005175596c40a6cda6b34a708fec0f510786c447914cc56b21d26f3fd0f589070561918ad3a11580b92c3fc346e328a1181ada0ddc483661fdaf65c058692a3fd138c94bbd37c505594f))))
(br 164
(br 186
(br 162
(k 6 10 0x290cc0404cbdc3fc3ffbd0aa3f3b2165e82f7b12fb0734d42699a8d617aad6e432fb070f4063ceb0d98fd0b0ff1bec6b17dec838287a21af981f90503432a12bcfa5)
(k 7 10 0x50bac260d0ca1e285e90cd42560131fb0788587f83f34a7580b9b75af981c3cc141fb72802d67a3e87ec1e97ae587a161981e2df60e0f56e02490c6941e9bec1ef7141ed892406d7c341c430a4bedd74b6600afdd61ae07bd0152868e1293d6fcf))
(k 7 12 0x1f9afde86f41770bd1f9b2c44eebfc2472fb805afde9dcbd3b820d397d8980a72ca9083875d3c68067702e9c20d3c6d8f08d8bf83018840b33c6d4bc21bc351a0169c4d1d5c0d95c4bd26f5f806209cf720a2206c06be0289bb8415eae41c1b4141c7e45600a0e260381bbf680507034ac03775997))
(br 180
(br 186
(br 162
(k 4 7 0x7ab2d4c8620d88164121cb8824389)
(br 50
(k 6 9 0x30c3035702796662185645591ee2de8b93706d9886438c4875ff4f997987b86de6b8ac3545d3)
(k 7 11 0x7e3b0f69435e49fdc6490c0ef46b3fb0cc711d818130f100c33cd371b0f5166c034ec0c8ab2198f40d2cc6c0e25ff4390196659bd728662b164132fb3921c13ab2982636061ea0567f6b28907abf8702c4e6ee5fc42bb883201998d8668a2a84f98f4515c7e4d54490e0d971b050f3)))
(br 206
(k 7 14 0x310e2af60340407a0c4c1a0a1af023b152083f1d8ac78825654828187e4100c831306828fa8263f0fc8d8890e0d21c1abe20f9c15028189bb8118b90c841c685ce1e056fe0c0b03130062e1331a7)
(br 116
(k 7 13 0x3944234cde1a438de1a420089a380102c180a2582b8e891b030354a208d8a62302b9c8223b5ec8410b2a48ef40bdf540323d908d4a208dd897d846475b3906d1ff21818040d0500e540de721a7)
(br 86
(k 7 10 0x1bc5d0e2cd4e0a21ca803b3062fee676f89210f4c9c50ddbc050ddc20db301714151b835bc44208f9967123795766b6eebe0fc1472cd9cab6ee0c956ef663945f60a15062e5050a816b78e0180bce558c432bee5b89a713)
(k 7 10 0x3b8068188855d981bb9daf803e76381a2990c543d40de430315dfd284152c84009dcec64a5d986be90ad38980a0de5e430308cb353f3a54148402e4854151f9889dd7cb30b9c705a7131f5)))))
(k 7 11 0x11049171b3957c7d07a941f71b4e611ae1ba281bd9c082a7ac92a06c684c650c634295989be826ae0de524fa48880688a582a7a38a7d9588a113b9093720b05154028a0ae9e949c8d5c87f7a25ccf644b96c47b447818d6894daf4cc09de8891b9b77611dc006867e0352a224f3b5b2240b430b8365ef408ad9dc110069e776a33d9597b)))))
(br 190
(br 114
(br 146
(k 4 6 0xbda9224e4be644b082b550082b695399)
(br 111
(k 7 10 0x28ca905a8c2f83664af64092561ff33364687a13491320a2f87885d681c82c4c5405868281a329c815131945d240d0a8142c3fc655c80d050a858261749c711b48be35d25043b4c9a45f170932833eebfe1246c2db50d21b113b0261609cc828151341b300a1a872fd07)
(k 7 10 0x7994598ba9802eb888de1f5668081fed3378df1aaa1a034435a308561b32438341ca101c3c0382d540511132be2e1010d715f01e61084a78e3fd690a9695330861014f7bd15362991a71c0117c5584a60fb300542478952fa03a3c4fa5bc7219713)))
(br 186
(br 98
(k 7 10 0x180aaa4900d0a252981a320680f16fb1f919be80813696103c2a12acc7a01f96fa260211a16bf0d09aa9167d49990041b3306c0c148c47e4530fac0806d7034bc0a36325facc01f3c380faad4bc0c4cd70c41406a6b60a47e4d7128bc49051b9f07)
(br 102
(k 6 8 0x28ef6e42b070020bad37b83fc5e83c666e5fc419004935a6f7033d799b900d991bce6d7c43545136c9ad2e54cb313eb07cf)
(br 94
(k 6 9 0x1a7fda119867a119e793c330cc13a17f10c49e259878b5f3c1c0342d724384c1c0681eb5fc49f42aa4395a5b8393c7e4af3301)
(k 7 12 0x14693320c8320215a342eb407008ff2099593dc0f12e6143fe3f403e2ae57e37d7266263d0697bf88012ff034bc010180e677a0fc0cad03d0e2806336f7fd0944f78fd708d20a44a3e270d8d6829139901017eab8aeb8a459f096d3e4a0e3fc8ad8a35cbccd215efb16f4e506a0627666f49cf1720ff69072d70d994f))))
(br 194
(br 98
(k 6 10 0x18d7c071aa040700828c234839825ea03b38a84169171e818d2c1038021bcbc0a062e62008f4e55399)
(k 7 13 0x2b80e871e818f62095c189295f74412be48be4b108a839ca63991b0640e2f8c56c01574ca28ae0856d2e530715f0472a9cc828876903f387691b2c9cb329e4c81c1f63180f0e3d0101c079717c62d231cc82807410040f6607a14694ca0e28832e03b05bc69608c9050a83c3852053d0311))
(br 98
(br 146
(k 5 8 0x1872037a1cadb49ec0cc4832d2c26b80c161280806015399)
(br 218
(k 7 11 0xc809842a60eb60cc7e33e190bd045b8145b48fa8191fb87e0999de8bd2fd598283813830c8268b02d78060140e7c321e35a360fda2cb109a5ef420b4ac8f6c25590c34ad40c130b842860204d2c86662a25c17d)
(br 111
(k 7 10 0x99336a3d912c14cdab193229b480b530d00ebe0396cc2d30e4ca5c6a262a3480e362640e721a2a504075f1052e52218d4044c6ecc9e83b03ad80f3e348c80e99b5172f033320cb480f1dd07d4d46c5b8105)
(k 6 14 0xa986f1fab0d7e61fc6ad984d730c1802fa1a3185ca40d6b87a38868081b19055f0541e308081e0a260380717e86eb8fa0c9f674318c9f60404695689ee9f070531))))
(k 6 11 0x2aa28bd1f9d482ae70024a4f86454342672d27b002bd26e5512d206624950fce25a46d84031bd54030b094040300c2c920153994f)))))
(br 196
(br 82
(br 170
(k 7 12 0x65052438ec0c1c3d394b0cb0a3de103452034140d014f00a4901136fd02110464e546208060a0e9622e540b65e1d91f40519004da9f0f4643f0c82a790e25a1c340c33c380d050ff31c500200e02966b3102a966b105940e1c4f018ca6be9146da3fb91325efa6e0320a9e008671fb05310d6f00d6503d3)
(br 194
(k 6 10 0x10e0a1503070873b3681e087f7370e46f320794c1d8265bd01d8213f044b074f79707a870310e0a622982b05375910e07820a90442bfb9bcce280677d3)
(br 146
(k 7 12 0x6afa3b010187c0d4bc0cac0d037744a0d714ac147b0f4bd7d0280cb8560340441031f300c3e2b1fbe130419bd0fcc1962deb04140d00f4cac1043e69ea321b95f0cc802a590715a601a060a80825011f13b12c822590715a73f7a0340c0a19c041503054bd62808f881a818f982501bd9f3b062bfd9c82b6ad82097818c9c5052b59)
(k 7 12 0x1d9f4046293204ef4760e3e28f1501d1e03a746b3e5e0619064147d0250d0143dc57c1d834540ac3c34140c1d8a9aa4f705130340dad00a1a0e0380fc2053055237655f00e9ee2606857c2094aef409834ad9406e081c0f2b1fb990ff77))))
(br 214
(br 114
(k 7 10 0x1e2a869581e0786be81b8253b9f3fb01adab68e0142d60bede81e2a8695cca784149083ba762d3241e6e3d0ac5a2a82868180f20801c721c12380a150701f8202b02060e21a640a8183a7bde80a15b30820f6a87bc721c14c8b103079713)
(br 98
(k 7 13 0x26314e8663fe018ec01ef9133e323e026722a410352fd0ff879828fa82602a3ea073a7fa014c469b385e2e370323006eb8d5f409bec78087d10e745408df674bc0c0a0340ccf040f802fb82a300602663fdad06e2906a0dc0cbd3fc66741f99f4bd9d194f0960e3723990cc1880c7c13450323ea8f00c7e331ff0f30727)
(br 170
(br 66
(k 7 12 0x633e7f61d99ae20e1902d82b6a786e620303401f0e6803cd4103454710d514143ff14c70ae0f72006163d0ff42f0874838e52c03c38687aa101f0bfb8290109425df628281bae2547296e10ff02602a18507203dc8340429d79d6fdb30520c9cd082ff458ceb87607a60c41c370f6e5c20e494356c5b0b6ae0e0a1ac074b87014b66e06439ac050d196f)
(k 7 12 0x2c4459f1b42e56db57cc142beb88a66285c4074eeb8150706672b62bcfa2c780e01f0e374bc507b7245a588b4b02703b8dc92dbf4fd6cc4b3586e4b3f56f05cf274075293a8b3e02bae064533142333922cae7a189ba0157d70546550aa81bae0f99a79a5771038f0f3))
(br 186
(k 6 11 0xcc048a086ccdf4a2480401b1021a128c0516947c0cc054a8a2b8cc0b0581159c207a835bf4fd46fc78af6470ae45cf5e5b1d4cb31c20f51df5b1d4d0cc741052ce3ff231f07)
(k 6 10 0x6ad750a280fb67ce95843208153b15a4d080c7c2b1f98160102c4c1ada0a1b4158206abe60dc7ef47e68a051911605372b990568a058ac1532188a7ba15014f60f01e080e37991f23)))))
(br 94
(br 170
(br 108
(k 3 4 0xe11f79971)
(k 7 13 0x3518b6a74109fd81d4601a4e1ff8a2e53c872106d98211c8dc7ab60e4350e0e01b8eae27a36f1f0f4721884c563c04291c4624f13ecf7c4f13ce5478a188a49fa74201c3ef9e03a8c3ee9f1f2783ee2b918da351c482720f1cf01aae291f0395b6d4f04cae4fdf0e229cf27b78d9862290b6da9f8a2d81f5cea83f8f460d7aa0355cff73c35ea80d57c71f076f05))
(br 98
(k 6 9 0x13f9a0346eb20684edec56f83978c8179c8473e3ead0bcec2313a64371c40d4f7b3037156464042f6b8dc133533)
(br 146
(k 6 10 0xa80a843e2b0040d0b051a61590f561c8f042e414de646707f60a0641ff724e67e90b62bc5082856fdb303ef4ce40535f4ca752299ec2f0be841aa5829ae050137bd59)
(k 7 12 0xaeb9370c54c4f7062338a0ce983b05320284c2557148c46f4f903426721c4ccb250839b81f61317dc45180ab80e9f74f989a8574a0296ec507a144a020055c9f219884cd40fab7c04574a16e021a458b7e95187dc040a6eb20434201a5ad1f27))))
(br 70
(br 170
(k 7 11 0x28554812513cec4b16f1c17c3818c4068f990401879b287fe28462540e96b93fd1120ea3c72e41fe9ce38395181f1dfdc4f0ceccf897212e54823e601a0e02195706e46ca1ff66458ae9619b2833b987729165751afc570700d54374c41359133e6036241fe7fa065033b104624fd75ff00634b7371e862570d3f16f)
(br 114
(k 6 9 0x37b59040d894583650c593ec17d1425e2674e2c0d252b4f0b420cbc6a5a1aaa8aa2c4c1a61b125e06aaa260d1503)
(br 98
(k 7 11 0x1f640f397a976b04d055a2081f601b5806837a1c906241cbd00d041389c101b89071f70433970673e04c041501cbc0d6c1b818cac80e07892c4a8b950070e13891bcbd9f16b613fd002fa974c8720186e037a1feadac8321f1614f052660b8dc04304c25f0e370323)
(k 7 12 0xc4bfe84872ca64570a83808184ec561c573703284a1018f9ae35d247e04412b1ae810105742f72e094ac761ebd91a64395c825c7ccaa267cceb2f987f8153b0540c891e8de848c890471b7a608ac3fe5c6d3f1611420111ad8032f99da7f8009d806016ffbd2d8fa7c8b1906e0da10bcae060fb2b594f))))
(br 238
(br 34
(k 7 10 0x28ca3591041b0bf53e3ea0a1986637120e0a80d0797308c2be309972e266081c3601d4c1e5187a432e263057c1a029b41c0f1ddc029fd96c7d3d9b4051687fde916570d5f4dac202e081a5970cca79028b0060375d5d12de2b8658a50e98570115cdab6196f8b1f528d71535d5ca18b8f47)
(br 114
(k 6 10 0x3e9840d039846c1a9786dc765195a6107741a2a76039847fa03e38d807c7050311c9f3ee39aa61bd016070f10cb898de37e382b7b9716d168e2f5ac6b6d614f)
(k 7 12 0x12a43108e4e10b0723715de9bdc376d5901ac901508acdee50b6b08da15c5cc82b0ff25d3212e54376b6104c6eb2da0a0acdee2f5adb5846c0ae2807a60a86e06de0ae19a3b136c581b02a50ae0e5086e523e2b9bce28bcf8f47)))
(br 114
(k 6 10 0x710fa663e8cd855a1244c256d04ccc1c6c12d6d1c234bdad846508220ebee834540c418a899d8a107b0d4f256b285043704a1abe068194226ca5617c0d0309b68370f2b05)
(br 146
(k 7 11 0x5fba35030d40d7799c6123c3928084a15094d46d0fb99b3e5f42034292fa112958fee232865c3893def5644e6393dcde8f0204a3f022d9960b612c8021306e0b68da078a57ccac140281656178c956190f3610d77a23991b)
(k 7 11 0x30b89be9721d9a82061073b8715028180e005640e6eae008ae64078788a102ef94276262acad0240b89422875c0d0fcd21c1e22a7606378866e13292701ab115c1e3c5712cd6060552918552845e26b7100cdd57d78f0f3015023e9b502061f4dca44a478df02057106a81572cd42260820fb209f082a1a6b033b1f47))))))))
(br 214
(br 176
(br 107
(k 6 10 0x168cc085c4074207adbd98c618c64fd416e107adf85a8b3295d2c519424f664b286fca3284677ea62fd54a1a58d0066a509de5466161a0fb)
(br 206
(k 5 8 0x58bc860617c42c34098842f0d7101b360703770f48c0d528063e05e26060d2d27)
(br 217
(br 238
(k 6 8 0x1991a32e1086e75b0c838896fd0343f40586cda782d8fcc15e11119114cc068080c33450747)
(br 247
(k 5 7 0x266504c3d4de141312ca49e10c4c0cf41341)
(k 7 12 0x2606c6827c9219b91adea4684cbf1382613d7cba784ca2788c3d4de142b83d4ca6e008984e3519a54342c6504e062682384b4132701eb6e9e0990813a189819e831ce818a39b00c1ddc035141d1c02cda79c200c4c3d41a4e18c5c13858686b8187adcdc428084e06269ee0980c2e41dc4ae8e7083d41a4e230e21a069f806059b4fdf16e1a118b8a40d03c56fd)))
(br 228
(k 7 12 0x37337099605198380e1981c3fddc21f0a781f60b2598c0ccbd52cdc8c26dc43785014f4169fa0b47c21dc828993866053853c0341e2181838661fa8bd66ee433b14fd0865a264e00614164b0020f4fd01c1fe966e6323df00a028385806864f01c070ff03fdc49eee01e0a6e1eb1919c23bdc50a0b4fd27c5)
(k 7 11 0xcf846a9aa8a3f7107005391902c6f12e14f0cdaa22843039d191c2329e5a16222cfbaff8a56b01c3d7542d3f130641fe6c8391a070bd66ee4191983d4468085786c53f49c03d3f4966e46104e47a32916659d28c4fb2328cb3a5189f667dd7fc196153f5823dd500ca509cdca58c293bc17857481a169fa06a59f8150b12a2d3bf0a1841632312a0b4fd270ffc5)))))
(br 186
(br 192
(k 5 10 0x2a47a0d01adfa4dca858ebd902f50f50e49fa03bd397655c7e46b9a7)
(br 180
(br 111
(k 6 10 0x1c73c29c18261ea00b58a61b5e0a942aa50b883d43d70f31c4438ff9c60456099ac09a19ff9d8f881553899e560a4f82acd1ff1d88647e18fa8d6219ffae44a90c5481056f91f2d)
(k 7 12 0x209af3407a1802a60a7092ee12100566a7192f0d745191ae1a1b836dc14b307dbc07982887d71f8147853108f9d9665981a9eede8a02ae02c4c13219b948320cdc816a50dea6021a059b8d70159b0d050e54a079ad09aa030e6b814ff26fd60dea61b7e1ae846b011331))
(k 7 10 0x11f2d93bfac535f30de1a3241ea6beb10ad6be6dfa020b384039504d166a0fd00cb477de91aeb870c5bccb2087ade1eb5f243d413e101136531297d8c90f55f90bb11d23d01002de520fec346f0061facc450806dcb34313a5)))
(br 192
(k 7 10 0x27c3f21f3741b1e6b81a0a079c7b6841299c886420e0f42b4e01cd41fa7253c691807d63c223b2b91b28136d23486233f23c060682ab80e034140d8f575f3a75b2540fb00c180e03ab868165710c1c0c0b12a6221075f300ddc172f98b4ee15e3c5a770f3c701d06188780e2080f2a2e3d032397)
(br 180
(br 206
(k 6 11 0x10446023172184681870518e2387150308d5c846f059ec01018b85a12c1506032387312fc0adf82e0c4150878150b0313)
(br 116
(k 7 10 0x18065306b4c0d6f392547a54b84dfade2d3035bc8402d540c7e1f016060a6b806523f07fc1ff12c08ac7c0b8194c37a386829c9ae3790c0c022075c4a3e059bc860a434e7288e8f7dd0a82aa62123)
(k 6 10 0x21c2a06a8494149298e9515210010b410065a599d8a898a637a394e231711cd323870f46e1186f871501a8e230fe9c140c2308c8f4e62423b817660c896160788689036ba7135b)))
(br 200
(k 7 12 0x88bfa92cd04e419c083ee34642b9c8cb1a24b1c66420088c494fb0170c01119fdb1c2b85827526b161bcbcc66328590408d3d4b8811b72dc46ae08e3d4a07e88beaaa38a797278ec004b40b1caa486569f36331bc0085d985645b10e4bf60063ec69c392357c1)
(k 6 8 0xae538b403538f83eaf1b5a086062607caf8e420ad053601aba7e0866d921c573908227ea1c3876433dcd81705574fc123))))))
(br 82
(k 7 12 0x14e051b88e7a0380705a70648c8e29e8d0e56a8c36340c073e84647b1033461c83ad800e8eb40e038bd3946472e620391c5906d0597158fe8c44cb86b1f82ad83d38987e3ed681519e11240a23eeb4fa0b83cadc5dc2ccde0a019f83a397e1ba94642b3f23990fc1bd1215e199194f)
(br 94
(br 146
(k 4 6 0x374fb8ab667b11a1575c9c34053f99)
(br 186
(k 6 11 0x2cc2609ac816310cd1c55d702d66263d03666158cc7dc335b37990e753370041a14dbc6cc052dc05bda6ae07948a63743988d6050d8325e1ed9898387e5907f51e051fad8265919a3)
(k 7 11 0x3332112421fbad839671ca301d6c17fb78722a5181b66468e5bc7c28cbfecc068841dbc155c0ae3e0238b143d2182ecc0d354ddbc141c67328e1648e423798c293d08433830783f2907e0a2d3119379923)))
(br 70
(br 250
(k 5 7 0x16457ad1dc8e07ac77a01ab91cc9321306c4b2a4cb58ef7a5707)
(br 238
(k 6 13 0x6536c244838017377a665f9ac652f3244839fe819becb8faf6a303d380e8d771ec1b909ed841906566653c6bc784a035681e04ad8b47)
(k 7 13 0x5181c3eb607e74e0e231b2348eae1997e6b193b87e8e0f6cc1995cdf4c8e64308fe653cd70b88c012d29c0223d080d01e1c5447650318cca1718cf4a447572118c89374b9dc2ba98662bb38af2ff0fe97a9b9183f3fd11a3cc85a01508a46311d940c9923abc6815592240310c0454b45545a38983f7593d8b23f994f9f3)))
(br 238
(k 7 11 0x660701c7b4489835190dcce6584332cab42da5c14134bc483e3821973d815970712f5a0283d1d380e8d7717e3222c7cf6b2994f15cad50c5a9401abc7a386e030071bb301e5c4c0746bb946071940a2ca8e340c590389d39324ca051ea500f1e06ae8e2fcb299194f0f3)
(br 250
(k 7 15 0x1b89d4a1bc1e362851b85e370be144d664f03ecc6508ccdc8c6c0789383f0d5f4bc0c37332d055032b7715d335a11965ec0d8a89409d39def4970351b2d238982806055721c9b5321cffc1f74715c4b0a4c8061f76caf5647a14c860631ebef08e1a871eb784713035646feb6b2707)
(br 107
(k 5 8 0x284ef1613246a7138f958018393c78331f92d)
(br 162
(k 5 8 0x16c18ed68913071b3a50a1fd18c777a9839384e3f4f)
(br 228
(k 5 7 0x2648b1f932b29e0f43c50a428f664593fad19365932c3d7f1890727)
(br 217
(k 7 13 0x13c2e0d4b01e1c99039ea8c8150a2c362d370ae0a8e0f4a44f251685903c4994a91e8dc9dc42ad087a5200928b486146508f32072718c3d272fd3f2355213f48c20787007c9471180e4e7a2653c8e0ce648c58cc8a60e4f0a5f62787e8b4716532462fb89edea1793c6e0044c53377101c8614993d27d9)
(k 6 13 0x8935b882838ce6405574715d1a5fcc918329e2c90a3d99184d9588cd181e1e9ac7226054fc0c1c9c0dc8e47321e90e3d2f01cdc074327185323f4fc5)))))))))))))))))
(br 119
(br 129
(br 159
(k 6 9 0x7d291686502b4802a3b49fa88946070b6647d7935ce6d2069aed27ea1a85f0216b9dcb88e6578d8d2d757132e6c62adc4a7d7053f)
(k 7 11 0x64afd22de197746f910f2ae2ccb9a41ea40e26aae3882c881c3dce300e231208b283f5b0506a8eae1f5e401c140cc1752316cb822978113f05ab05a5ee604406889f828225faed2059c6034fe8e4402a28b4910f7324350680c3d5a41c9e1c059491e05948539a4e650a453d70513))
(br 155
(br 102
(k 7 12 0xf2e0590c0692a065da406b7ff181e4bb8c0f696f938dec5f1ec94fd5c4695189c7b48f18752a8d20dd72f702d171413a38060d11071440f7115f3f0235f3f14c91155ac0cab0446c112d0d07150a25e2881ea7fa610709c270de8e276909de41c342728b1823c95fef25cd23f886b97e83e79392234b7a880e0f0347ef21f819352328ad92e5169112b411192ded)
(k 7 12 0xeac63283f20d63d712255389c6225a752f1da270d35cd713928380f5250fd8c16f6b8c4e1a0a8751fd7ff6197839e31384e150717af897e891950167ec6157d619d3ecfe41c543a97e9797b81a3489c0547da44e4a0e0885475c305a6eaffb7c85b3ee51712f6b0c925319f8719f9184b6be481eece0e2a38c1969230d64b2d07ed5f03))
(br 153
(br 111
(k 6 10 0x3fab31952bfe1adc45ea77ee891efa91b92271ad45a35388a87b9fc86b0f1060e4a03d48e33184b56f6074887b92267699ba583e8880fda1bbb71cb44e1942bad05712955911795f)
(k 7 12 0x4880e91531c4ae6e35d02dedd2f8dcbc371da4f22566b844ab3f1842a56b4afea4292ac362a1ee3384433eb9f8bfab4a99ea4038ac3652319287b95207f8a4a6f9a964881f8a889ed4c3f3704a6f9a3b42a2545548223f37356f1bc5e348a66f91f8387f2352254d6de039232a3dd59a87b956d71282995353771022ed38969da37270695911795f05))
(k 5 7 0x7250317ed217e8382801c940c2505b340b2fd05b911))))
(br 107
(br 111
(k 7 10 0x8805b8b69381164d59cc941c52ce64a0d6358c3dc319684af2275f0d2743f38c78b571111d6752a8f987f6ac63a8b442169225e27e16888e6e25e2ac112fdc506aa12fd59cc34961c17969c47788aa45a1e1425f230e0e6e24e06a1eb5673250d37)
(br 105
(k 7 13 0x549095a2c2ff7101c6903908799a1f502ff8d5722cae3c0715cd31a5f2108a4fda3688f7315830c79149dfccdc06f471e4e63c53f0d0b9470649e8c0f50722c7b03a28039393d147cfb406f46aead8b03494072fa2a4c3969210dc8b0f0ac1f22244ddcdc47309c8e4f0a722375681ebfac5708b5ecad20f73f87)
(br 129
(k 7 10 0x54151fc7a87fba18c8a3f3887e69118f0f71068d0b43c471c320c2a91532f15c5307b9f80d15698f0e21e21f97981e2c6178231756570e0d2632ba2842118b0bfc7ee31e3889c1138c583f2ff632b0fc5a712f37)
(br 132
(k 6 8 0x56421ba446a1c5b522372b07e6e5e1a318aa6a1a8d28ead2b13d1e1f0dcb45538c987e71692f87)
(k 7 11 0x2ab44ad03a28ef0f81d5a4a4511022730d01a8b0e7e0954c6e0c64a5fa1f9872f07ec452cd181bc65fe85f0e0e0ca7d36bc91c4e1a114361da63c7792869389b86e5f1a59c08d586ee67e4a1f94cbc5f630d02711eac47046bcdcc34945e56b1c3871c5bfd2b)))))
(br 111
(br 159
(br 153
(k 6 10 0x6a0a2f0ef73050f015c7b9828bc1cc14bd54c39828780dd19f84e0f23562adae560e21eb56388081e38d5afeef8070ba71ac46e6859c46b877325)
(k 7 11 0x328141e2548053f38c8d5835da5840f716839ae7eae21cdaed235d1827051cc941cfc650d6a639b397807d71ae0ed64b72129cc0517b80f4322430e1a41cc601f5d524a5480a1675d524b7222398bfae37d4a47bc539ca0522a9210f))
(br 171
(br 153
(k 6 11 0x440a81565c37a03cb8c5c905804673583f68d600f6e3968d20d3920e0785f69381e0103869250ad03c7e92afc65c225a5655a07c52540789e31179)
(br 155
(k 7 11 0x17c66c3fbc4bd8517b023120872c21692779010072313b48d7c638c4469017901dc601c45e43f517b951c4273f504e0fda6393a460a9382af2138071691e2f6de81f83e38424608885e4039180e791101cb7b65c38b0fb5bf24230510f51445a1183ab1975cfc25cde0ef208d7f52e6f6903df8c5428c48d24e4271846516926c6b2307ed67)
(k 7 10 0x1c03b8b3e465832241fbdb2bfbd58ed3885b1e69618cb4318fad4960c04319283ee32e387a9a211022a72589044c13491b298e0c34b298d2f24089948c2f553f184b0fd948fb47b04af622a77995)))
(br 175
(br 153
(k 7 11 0x1c4519f81e442e0813f09fb4161f74110d8b4e22bc227eca768238608a7d87ee202e845ee1b5b27e07913505ab13c8e27da985c9f5ab298ce23d89ee5ab16054c7197ec398cb60c4c80932595181d4c018d059395300635c41c6fad20246bd8721ccb83c395603d60c0434a66acc51573a98c71a96008962780edb2e1ea3489f62aa68d0b25)
(br 155
(k 7 10 0xea499f8733f0e67f260120cbe208e5c3f6913f582587ac1a44fe41c5473489225ee17008722705ee6b6913f581baf07dc47e3488b681ea3f50a9fc838281ea730b9c60b9ada47c4391ac542e62946d6e72671b0483ad03d41f836901023933903d5420fc1cb80f5a102a3f066b6912f8e35270725)
(k 7 9 0x719132812c1e45c4143593ec2c2512d5a0ee1350946b0762b8d7d80a3d9287e3a9558c7b0043d42303b592c28ca48f086f7b0718a4a02e207f2a5523154d2f618cb469250103ed28fd14f841f03f6f6d29925078317)))
(br 167
(br 152
(k 6 10 0x20c1a6541c0bcb52daece0c3812f7146852c1437a88038fd9932b06a14b25871065a710960e258d82837cfcc1928b861ed07ec7969070d)
(br 180
(k 7 12 0x335bce20b14e5e7310f3a5fa418898666a1cbc378b8350f065a2d434b587d700fdea944b60416da88b88a8de749be0d520bddbebec159460dae34a852e1c1b4c8f2d208f39323f61a4a2a4964cb78b82a9907ec2cc91fb88682f4de960d2f76987051a49fa5904a1686d461e0c1528abef5d22648e4348a9fc9725907ec15d7690b0d27)
(br 173
(k 6 9 0x2c9386428a9d96b63c9464c6b12b5e0da12c939f81a1917fa9606ac9fcc8168fd9384e4b79ad)
(k 7 12 0x138680d27990847946a4dc4931387edda7f460289413a343526e2519fb48272d06664274bcb402a647fc05716d1ae2a0f80fdee29bd3fd3e4afad207c791b02938ed2507ec27ed812dad012a43f1599401055100b391adbe1c1a8e1f8ac36816564a02c34fef42b055901b34a89645c4728c38d21b461a5e6b457d918128ab8a0c178a35abedbc0d739911))))
(br 155
(br 109
(br 180
(k 7 12 0x11e06c94288d82d78511b388947c9d204149d8f083250117e8f96828f590c110443f63ea1f215b498437935d5e1f230863ea5b2e0f814798f07cb49ed41f08896432dad01baf2542fd672d2f1192ce1ae8d2a107575f9206ebc6b1167bf13f904421888fd81b1285fa227f243af0b3f)
(k 6 8 0x8c26271025e106163e4a38bb53e28e0ebb48e324e8cd522289c628cdb0bd84734c9946718fd86859f84e07f23f6161a2f11c5a2701ad))
(br 95
(br 181
(k 5 6 0x1c40bd70345c05b6d083f66301db40d07d120e222244e0e690183)
(br 190
(k 6 9 0x1c6fb3605b8cf67e1689eb4118da4c2d9709fb96a127070274fd0b04e4f18527d8ae0c8d518b8e297a169)
(k 7 10 0x2744ff5681c7c17e8f958864b83873672181da4305a40e464aa3f18ada30380bd702e0f5e5772223490bc6718374624cbf4d48c0bca9aece13896d7920e41bd8690d2f8873950e61ea4fb0d09c96690783056d20681ada6483a5b5859f906518391fd14637245c1591c441115ae47dcc05868d11f83ab71)))
(br 81
(k 7 15 0x3c556ea0959d2d4b5089e15674b4837ff3f505acf7aff048aa837ff1fd3461475278f989e3ffda07f5ffc758507c7cc3ad787c7fc8404651df1baf1ecb4730382d07324fef47220b58decbc47b853f0d4f655ba9067348ca8511f489ec6a55aae490602e21f87139828fc5a2e5585affec32fd00e38d1ca91ff92676b11)
(br 102
(k 7 10 0x1da02eacfc2acff8c0f692f70b810a5f182fd6d690274fb1b409fad835ad010b4791b13842ed2b0e27192c2eacfc010227eaed1085b4868aa730b4df208bd8ab733f5710375e113f0fd411bf98fd624c706938a23a9c5b40d11e7211a409cd9383555154ac28b68dd7846973488881eb2ded07)
(k 6 10 0xfe3c1227f475e4e47093a33f1123c113f7f301ae33fb50ed50eb9da217528c23353d8e32323889f8f984f6bf68b40b035d7c67b3fb563)))))
(k 0 0 0x0))))))
(br 115
(br 149
(k 5 9 0x7ec60ed231ff08b184a388441f8b7d6914c68f78f838082b8b2455c3f63a1)
(br 155
(br 105
(k 7 10 0x2709ce43f95107161a5844be31b0bc1d5a023183d46338a2e0c39ab838e320ebc3e4e578ae722bb8a385836c503dfa4c10ff8fce32b22da0f85716637b007911b688d75303f511f7278d97987e0fe45ac4fd7ab37)
(k 7 12 0x35c5f2e4dc349b9c6227e752f20c3f206d5c1c28ca81cac18e0f143f31e6b9c4715101e2c575314febc711f34444bc245335c078b5979f9ae4f2992c9853453b54607bf1a6c0fa22443c431a2c7e409c7fced10a2c68c6c128f783de0f15d4ed4598cb40f9dabfc607e0c09c7fc7c2f5f7d691d41085a3fed11f07ec4eda68dac183853d7ad2501))
(k 6 10 0x18c08dc87243ae488d352450b72108e292c982ff072dfb1ffae0bce4d1719101b389db17421aea71fe7eae0cb4594d735cdc38c887b922d7a9271309)))
(br 95
(br 159
(br 155
(k 6 10 0xbdcc2f21693441c5704e1ad10700d61388447c038ff8475da40406d180d270700fae008bd3c0f51cdae7e0388956e2469086b48281ac5a1)
(k 7 12 0x19a159f87938664441f94afcd4712f69044e23bc2c348fbbdc54c10e68d3df1a021f8cd2b09c1d3dc9903e884e6bb36647ecf2158223f235c6f40fd2f348d71733bc27239fb7b48284214b8d084202cc539c4a64a2d2071107d6903889a822ef01b33b2138221a37b6b4816cd35c0b6c9af784e420e0a02d9d9a0387fd8bde21a10f))
(br 105
(k 7 12 0xf8391827e85d68c9ef0d455720e4e10982a509c2d5c34d29ecac51a3879831e4349eb57f441b887fc04e3e3ffde4185dc45c93de88e388f8711fbd6d0701a06e0c3d49eb714b14d9075a0ac0a1a0e2300d1fb271f1ed3e5c259086b2723d69726b2891c1446e0c6dd11f07e3)
(br 102
(k 7 10 0xb4b011a46f0b0fd875c0bcfc42ce6300a79020ff9c4bcad0ac8ac6671b6fcf14d6ea0edc71a93f41ee4e0fa211c1c05a7ea8c0b0727073462383f1b11077909c71108384e05a79ff18be4509eda4236a34f6e23d9f83f10bc89f3903a388b480e5b1a4b40727ed0d)
(br 126
(k 6 10 0xf2470161a86b9e3f75a692706c5e37eb88e519a49c354c007a44739694f08e7e35d86a21ca386b6f119447c1f440bcac06af9a8d62889d7f5da414b9e3f66927ad7d)
(br 196
(k 6 10 0x3fe15089a87d5f2beb827be9b46c2208a7d851ed13c54226a0ff8fa225f3e3e89f3e7197e83ec0b7b8d444f01c8c4e3fe1848d28d1c1828b0a7fbeb88278fdb68a25b7d111f)
(k 7 13 0x288d70fc91947040da78c69f206d444155c8ff18471447e8d5c08a55b445570a2361c938d7276d2b8fc8cf27b938a33e0e484c228cf969c6511b084b92893e886f515703e6420f628d1a2c1b88431fb116d1f05a110d38ca21447cb4288f88c184fa36a0e01f1fbc72d06c7d1fb790de8d108fa39060fd87e465b1c7e75c340fc8fd9e4454f71c63f0675eb27ad))))))
(br 159
(br 155
(k 6 9 0x136a2f616c2c6ba98b6ca4e29a881650a9b0b4821069384479610af720054c325586b4a38a19500802a62168a8d185a570365e6ab0514a1b5582a7b83f051904e0a2fd107)
(k 7 11 0x2587f3ee01d325eabf6f015cc038fc1527222c8de0201542e1730b284a30380c88739a8286b26538ac7f420105c6948a634c9db8fa1fd5801911a217ae24654021e20ff5eac4c688649125c7f8d71437c68b2961a2b9a4691f52d4af1e62e6808a11f50f5c8bc50b2909))
(br 167
(k 7 11 0x309920e03986bcc61329220128e949f140d04e1ae6910040173af32b4488097802ca52804450d05c539147260f9234a02b9808e63980f22fe60c296d207c5a19504f260389c912f05007691454a3f6d144d622039adec14a5358564f5c610291605c502bae050f1016f)
(br 175
(k 7 12 0xb0fe5401dda162f8a0db7445ab35051472a6085c986abe3a9cd56375561a22689d5baab35091fe40d353d85c0cb45072a0d7300fa2751d436468411e8cf2179a0c47ab7f320f1434451902a0e576101)
(br 79
(k 7 10 0x15619498e348e4d0875d720c5556121bf257c194997c750a81b561201c54750fa195034be0483d232a024d409aff0b0d2cfb3d812a20a1a97ba85fd7abef012951a97c177f9c93152a091aea18b05c14342c1a8295ca52f758d)
(br 71
(k 7 11 0x28ca2109c8082401c51442707a8480ba1009c9a834a88285ea1ad1eac47d109cf647234deb8d7ab3a9360212de09ceb420905e67205cae5e6de031a0acda3a9ad18c2f6064b435750137497719cc2bd1c8922308ff80939a25715a195)
(k 7 12 0x1a20bb477cea569a4a5cfb17dec473f09edd9b255a54414692392aa2ad8b02d4a1fd8d83f5ca391823c905b7c8a21f901514ad23d0d1938d1352a84594010b8aba23d847e34fd348390b03e552c11b4e08c96951050e439e70c23237b4c494201958b00075ee46546ad4fd32403d64e1a81a288da0c042255658d)))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, false), (157, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x40004100010000000000000000000000000000, 0x12493002410000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1.result

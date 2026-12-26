import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificate has 80006 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 124 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3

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
def choices : Nat := 0x20a1d078197d110700c320200084030d084243c130a3ee2611808544a1f023cc470e89020661b0538df30315a3c4eff823c5fd0c74832209d778dc5afd17c2a103976c0830f513071ee2c149a1d6e77936492311da1de8401a859f9061413dc3006f905ec47120d9caf07d0d14aee5131ca01a22b4c7a20150b9d4e80910df03c46b68aede1fb7146cd73130b2d718381b65b1f2fd2eb052311ba8511111785c31339a4e26a955a85d372b8a64b233b1129b4f2a874ad66345865f2c35870b767b19a06548a549c6c34a60ac4a3c1458ac02f2a4c2d826a49c8ca3f30962b931ad8a8c95eae96a816099d5e7f4fad0f6933a1cd96ab2921142b32d1aceebb38981326d539e4cc6f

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
theorem closed0 : ClosedState (140 - 5) 279 (0x40004100000010000000000000000000000000, 0x10400010411000410010000000000000000000000000000) :=
  (br 190
(br 157
(br 176
(br 194
(br 82
(br 132
(k 7 12 0x4686a68318aa1cb1880f1b7147ae0f14f2b0903238512463f210a642ae333105d05432b0f01585adb6f2c088860c10e58788284210b142f350aa574c43c212d8442871486bc0788368552035d091962e92c634242a9159a898661f8235321430855209706a60f11713142cb3ca18d69e562187e795f712c3321533125)
(br 102
(k 7 10 0xe30565761632d0c5c5615848560698a743360dd92c074eb14fc1ae08662e0d55c860e228cc2c843c432f45dc1a182e659839a5d0b0f105059bb0f16b12c7e32c1c8422b14845901342e72f5078ae81e283cd0b0d13)
(k 7 11 0x3c26c245433152ba122610b04953c044150c439d025354105f533410b530a6299224a9fae2980e6b3fa7853cb130f100a111ba441cc53b18a437687d2078842862095e1609aca981641c5452b)))
(br 102
(br 90
(k 6 9 0x350f00b5ddb50839d1359a8982abd0862bb632c4c0ce0cbfc862b4210d42d60993e41e25fe6a0a35a84cbdb03c1082edc19ae71bd31)
(k 7 12 0x15b05964380a66016478226054bcc42e10bccba0f0b43e583f12131db3059617f83c61c388748d3603abe20f1130787f8cb1d38e2b58cd0532c1d052303ae73342c143c50e846b084a68a0f10c5c6f4bd03a0f1136b35c3a71c5084768a52bac21334335))
(br 132
(k 7 12 0x98fcee93e45987fb580a07f92831658afb12c92d084acb350fd04aa527d81e27d83e497a50c3c4314257b0fb2c87e82543535f93012564482143cb374244c1095b6c65bf88ca7215b2d0cd416dc2d958c4392509427da7c87bafb9b6658ac626a057918292e5d0825cb2faa58352b4102646188a313cb6f90ccfd409e5ed831830d2f35332c12e5ed865cb350f117)
(k 7 13 0x128431f95f071db13cd49438dd89db80f1650950cd721b7862e32606813cb3f6282320859954c0d07fb781284c2a3f2a6be179b144b20a99aede710e2a6bf2602f939233d838845907d8af05189fa97984205e6f6b24e9f6c50ac0395a0996960df39af64111979a98b832c0e7e0ac2c850c1771e50870f8a6585742db09123212843735410753b745))))
(br 146
(br 82
(k 7 11 0x1ca8a6987ef61fb1f48786a0a8d42108a1a1612260b7d6a132949281fec87cf2c159c048d4142fb8682e6d82484d44c1084878423f188315d108fd12489b8bcca494740d41c0d13090bccea104bcc873729254f)
(br 182
(k 5 9 0x3fae24b0347bab3f0350753258fc1318908487e04d4d04dccd1982e1a3341ad353412f3)
(br 212
(k 7 11 0xbadca47e1a6a6660dc94a4bcd4a1b8218bd74c211fd0fcb04c2452cf93dec342bd4652ba14a58d3cb049086209a506c9b94ae852960382694370490f481b94ae80f4af66a02895962a44ca10532c6a0d390911)
(br 132
(k 7 11 0xcb02125cb094130911a10cd1799525f35c4949280941310219125cbdb05c0f7973e26120f73e120f310d0942519025659f5b81c43121283251ae9c92c236d894872c3e9c82296210935)
(k 7 12 0x3d9b98814025bf5ce24a3885dcb049961799487f66f61a0a72e44069fa824d40a0fc5c2ff6bb79b63706705c4942505452d2ce1c41fe32e446ad2219c41abe1e0fc9ac20878852213f1db32c12221f44246528e2427e24f351313c4f530338236f2cbb3729710e2656967252f5e9)))))
(br 98
(br 226
(k 7 13 0x847f108fc1c76308123b4a468ec1da5af294dc610a442314141c75f41c82652cd1d0cb1d3f1b88d014dfa656391fbe8383b4a37a941594396263a43d20386f7fa50ac1d6583e321da8dfc3c4a55f73f2946ff5290d78091747cac2c44108984225710844a6e09484721201396051d10c1e23ea5294840dcba1fd0f17d046baa50b612b91)
(br 210
(k 7 12 0x17991a564a1587424871124a5e602c8424a57bdb094c205a28740965ed857959284fa9091f110140eb88991a4a07f4542953fc5414615091a3e4a560e4942fd08b421fd732d940ea1c7ebcac2644091ba7e1f63644ec0c90dd84202bc287245841432d084958621d5db783fcb2efac2a720e158bd411025947b3f1da535)
(k 7 11 0xb63719f2c33e597e871d165ed821bb529a82b0901463b604f2c1309910fa3ec888462260bfcf3960a197753e126a3a72822910b4505621ee856121220a56bfa1607899eec5089815a982afe807895d08560f1a9091d1f)))
(br 210
(br 82
(br 115
(k 5 8 0x12c7e21194bbe716ca4e7065950cac659f8244ccac179c290c8fd94743b038d6291d4f)
(br 109
(k 7 10 0x8d229d698567e2101a4f9963f41d6c229f884210fc262b35d90747ef604616261d0ae34211fd91cb04b9f884d764077b08507141080e2a05a343fa02cccff2c14a91313c0ea79aabc0b972b11)
(k 7 10 0x468ff2c56c101c7e12e4564050b2ec8432ea41cd44c0391a3f0b0300b05031312201623564396ce044cc5b4f022af5b4307e0b109950f2c62562a2580e4214ba4d43943a5e7a6039fbd856c1052b6148ad771a1fdcb910f)))
(br 192
(k 6 9 0xa434913b1f5220e0b244af3ea44ec0d344fe6a912446afa0e396442f3c2370cc3e59159)
(br 102
(k 7 12 0x48b346a0e50b6c2c034fcec0f1e615922db0b053b6189967e1a389a85e7cac53b0359a08cfc426a0f9e1798ec3f070583fae507cc8ac80d028887b3514e08117b0a40565630142c1109530a55e0bc5a50847fe3abd85e65294846fe52b28c1a5210d084f60a5fc076530482421a3298a4121358f3044eac5728521a889222f38d0d466743182694351953e9bb)
(br 212
(k 6 9 0x5281c12d28659fbe88c1c709185ead107086efa4d4c113821258a828a567389282a352b08c21bb0142c3fc05b39bc6715a18bb6b712f511)
(k 7 10 0x379a853a90f101c056f0d4ad0c73884dfe4b150c4727b488780e4e1a054621ae210843b60ac8644338bf6943d839f9c41583856d304d2909a852188a4bf43d839f946e20126a31a5064469107210d1c58a33e889c6713887a39e0e4568671bb2f5e9)))))
(br 173
(k 7 11 0xa83c5b0a89d743fa210522a07d0c3df4ac31b842c1185ae87f40f959a68d297d07c3a058187f4844c2eabc1fd592b0ac658ac8d742c174ccadf54a0fe8ac8414234772c148cc743e562e8b62b1f4ecb3a6c20ad86942b2125)
(k 7 13 0x3227028393f038872ce12494aa6108f894bba0941c25a5eb0db328e908334b5e0fd5a61e2e88d3f569e5899baeb253719646cd2c8266594c68231d2134d3a536283be82b2100f39054ad841c7601d2865994748403a5af294dc628387c6283b0859cb1d7dd93502b1d2109c0b4a066722b17475841582d2918cb1e45d152b050b11))))))
(br 174
(br 196
(k 7 11 0x43844c7d203836327b0f92e4028381dd80a749a867069381446ac2ad8d76fe410250976eedfc255e8c888396708c32de590bd43fbd9ac7594c1713555064270440c27abb11709442096246f09db0d356bb065aa0a6ea43761f6b10320eddaadfd54d6dc71095fc25194f81d0fd04a3b0e5ccf86b038281c9827b909c350382818b80ea9908351d05b74d)
(br 192
(k 7 11 0x1646c0d14d6414916abb4fe3f04a96e1652709903b5922a2264ea6b03b19d12362ed2704e0c49c367427ed0db5602c189ec46c0642e7562ed3b17264760f884a48829d815abdb6ac6c0583b1b7)
(br 188
(br 171
(k 7 13 0x947407e081b7401eaac81f2188e9341a045822643b043c6736d82e2075561fa876f256b55002868881818f040dba0186ceb57a43a88d58ea1d5bc5ebd21a846ac31b9556936c6a182596b1381a684a095bc3e556b9551703ad60444cb92555b7)
(k 7 14 0x16c0cb201db4c12d81b486d6bb70d6062e166e4061727072ce0d75ccede369ac2936b48686d4cb781a6f6b0241a67695903e635250da2de1c74d41abf218a0814b59a494748fe4d4f64cb6afc93282fe04aded65cb4acb2826390c5bc2c0d4dca43519ed64a0fc17104bae0957d4475e12949d66a129c4196f0f909eac0f1c495b45b829c36f25b91755))
(k 7 9 0x3f39188eaa80fbb71d8670ea5636d3ba02dbc0fc1dbcbcc6321c8ce2677f559d0ec0dc7b87f070dd985c3197980efe488caaceac8621c928261bc54141fc8ce4330cae247824a5e61bd3272310908c258d08d02120e36e17dd046ffa056b2b1bab))))
(br 182
(br 192
(k 7 13 0x2ac34d91229f70e9e179b1405aebd98ada0bff149e6a00a0e0141f64d40142d74050717985e69f62e81f1504da01f64cb572fc80fee5859641402c59644e9f6128141a6593f2c8d88b81041d4cd56659da84f3695864178729e28104d5229e1fd81c839aa453e2c16a60f1b1b7)
(br 188
(br 98
(k 5 7 0x252f3085bcce04e25c4910fec1f62e06412de2b21b53a41f60ad0ccf0e0add41f60753c5)
(k 7 10 0x781fd21130940ace058bcc42de21821298789c5313df8686d0f29b8af996dd03c3fa4e0289c272fd17c832b37e138425306821db0693dfa8813230bcc911fd2463d5cea2449c6e2f30f551702f38d0fe878261645c942591390143a908ca1e24ace10853675512c421aa203c32dd5900aca210db31f))
(br 196
(br 98
(k 7 10 0x8f3881f6560abca8d35368446403a0a0412408c8812f9cb3f909465928ad0c278c8421f71e67870d4824b12c234108c09848ad34842c119d4862c25588822510b2d344f046836210812254f4d1f0568b40a786f13c2504412321350753)
(br 90
(k 7 11 0x175361c0be6c4469657534140c2ca3f6c310d270410b4581c1435014073501c5e8a8288d8807828589e1a8283a69580a12d5517b60d27532040f8746b044591b8c8b8125190130711096f6b201323415d0f60b414583aa8118b013030b0a64697cae91a0823036208d050202d041c2b0983c0e3b214dcb)
(br 82
(k 6 10 0xa430261605a984a32ce1282335190ba828b2584a7809078322616658644a9615847968215817020ca5f189e27c088702c154d041c0932c0c0f2080cac2b08f2dc20e3b214d)
(k 7 11 0x9c410766a42566bb79c42b219c57c026439627d964142c0e029d81832bd32f6c41718720e6a08225a9aeb8cda596519c2e7c65a7871411c91e3211a072c3f44e09ee3db13cd64c20b8cd57e44f05535f55))))
(k 5 7 0x608031759154ba0bc082a92816462c09e08ec032dd9cb30d052f3e5))))
(br 196
(br 194
(k 7 10 0x393edae0600f2c109a9590201e5828e84307e80c754c108051290af8e83a1f885620e071e196865617a93ec0fd7030148102882a6ba0142f92b3f00d050907859985ee8f1d626d7142261a12a197c908e8f83fb3303a820ec0f280b81ab2acbdc3337f86ff1d2107606d40f90380eb52085ee0f9211d5301666059088d0799bff944087573a73a0f90711a211db58f17)
(k 7 13 0x40a2c1d0760516224e80a3a4e87ba08108981444da0f77d1250265815b7df87681350507615888b1d82ccc0d01a2c1642128077a1bc0601a1afd3ec1bd84bff3dba6a6d33c2636b743f1083cd579e0a1a0e06c1f8d8d93f058101dd93f3b070cb3ca195834029f88d050b03330860dab211fb3))
(br 192
(k 7 12 0xcb01cec6f298bccbb6a1d85e65ddb273bc13e1ee0e099d0d2447f53b51223b0506c5d4882da81d050d01c4a1fdc88bbb60d2717013158dda899050d1f513bc3b48e585b018784c125100f979e03d58697f6a0560391cb0741d83b5014cb130d1fb3)
(k 6 12 0x19ce200bbace1ac6dc6cda40b3e833051d1f094d6b5170742f95981fb3dd9d05c3a1045cbe6d5ec01c1a0ac94120d9d5ad980db31f2045c6c4b05ab))))))
(br 151
(br 180
(br 186
(br 132
(k 7 11 0x9c8141dac04c241fb0507123aababe00e020ab900e727101405ac278484f1fb0a8280a0901ce4957e4c00e8226160ae0e4a723180edf2990ae1fe2fea79ff891334f70c60e23c50517122194cae83919e30353f4882806b42712f7d50ff4e2ab155ed7dc7ec01b90907b7)
(br 212
(k 7 11 0x1481a3f048385625878580e318a4634bd503cc9ee86039e1c405bf0ff15c03c7d829cf0197bdfeaac8a11ff87fae4b2cf00727ba1e7ae5bf40f0a4940118c1497b8798ffc0f544f74fbf9302f89814fc1c390e52c52188a5acbebaaa058ba3f5096846a0e0581d641f83aa81e24da7cafe85d6d8d4aa1c8057f57ec07a9366a027fa5ea1546c008dab802129f835010907b9b7)
(br 102
(k 7 11 0x321e7da9d5900373262c94c1e6318056f39f39d1717c04838a4cc5f0f300a0ea11a80aa11a87987f8ff40f305f508d464ba1e7da1fc91e1e73b8b7e0be0f30d0701da25601c8c0406838ff43c0c6bee2c761c8141c63c598e761c8141c3cc07358acbd0a8281d99c18c7aa0f3013ff00e260f38d42350103cdead56901d3e4ff401b9175f7)
(k 6 9 0x3306ce4044a134b05f1b2506e351b012905cc401d1c262b0ff001170f705d170155c51ac07174f4f1))))
(br 194
(br 167
(br 98
(k 7 10 0x8a0241474024e57c1d331143a57350011fb1d245145df08f82a785315c0bd23eab0e80b5dd580157028f9fcb59ca050e4010b3f927d9c28a02e147714228090bd32b03a048f8287d448828a808bb1d39c9)
(br 90
(k 7 12 0x488d4130790a2f91fc82e980b47029c802d5f149e0fd58c4c154c19a980ae30fd6453c07804fd40f8b0d5f7004570ed1ce6e40b04a27393f0a60b228a2a41425391d03cad2bc47fb9202e29faa640fc3cc140e55c04c51987e48724ede20cc4c130f1cbff82eb18ec3c3b39a303)
(br 82
(br 175
(k 5 8 0xfa8fe58a5f705606afbd0ea9226493d7dd4c1fbbc2eac3f1d876efd90a792935f85)
(k 7 12 0x4f2b0161a26122784c4a7212c4c72048914547649fc9a83f09156de6c6098d34f3584e4453699182777c2245c28a749f9c22c879810c181807a44c22a08fce9633a787142c09b14134b04616bbc20fdc4d8c233f310502c1d2be2617a600a16064502c750405816bed963391f5))
(k 6 9 0x24472b90cc0b562e4e40f0b48af956b902672051d6b1222297aae4044515ee4e4219583f230fc947672be3bcc63fab0e6e43ad61c83abb050878a450eccc3c57090393))))
(br 158
(k 6 9 0x1eb8744b5c809c898a0d33051d171ac0cc045c35361d80503559098891130261203ea5f30613eed41baac505331d1f)
(br 163
(k 6 8 0x1d9fc9a8129105016263f370dc054fabf8059f8fadeacc4052fe8051f3848c118b8685a2c5330d22020b87c0c0b80a3eb603395945)
(k 7 12 0x9e13189562080474336281a582a6c5900b8a131f0b9562b5b08266108c5532305150720cd15044c155582ac60a3a0984611b7981e0120f0a28460a805bcc0082f0b180b5662325720ce2819c55303014320296008941201828319b808945bd7a443f980942724163051d02f9230531995d))))
(br 146
(br 167
(br 121
(k 7 10 0x1c8124111cbfa25a92dd3e020d6022b87eea574d47416e3dc443f5b85dec012316e440b80de9225485784d5149108b015d1fafc88e048743f47a90e97d1303c5ac25a9e280f080dbe88c04c43150d1ca32388ebfa7227d854c5d304e3cc51fd010b1f)
(br 129
(k 7 12 0x331f09318083c0bdc9fcc31808e8508fd874240b068095f13d0b181225569fab87e09bf9889ca04f4c7fd204c1ac63fabc92303f6b2518c041d076846a008f8b8661de98fc35eca12393d4c63b03ec63b0f50632330cc63e020f13d689e13c270c0f3b357d)
(k 6 9 0xf601b56335d630473ff4511d1e5de9910f1055a1ad486a96005743c22ad88f55be8f8d800849981fa95f0b13024094701e1ea02fc2631fd01686961bad0131)))
(k 7 13 0xc60558c140902832b617c4c0105154506e26054b00b560780514016331156b6b915a0219928370135aacbfa9106e02460a3a31995d04a0f29174c42705f5d25291884a314f1b900a96364fa37633d8036e0680a0262bb56206d51e3f16c0aba548bb4604f5202a7a7f8fdab815edca576acbfa0dcc6528f0f451b))
(br 218
(br 98
(br 86
(k 5 9 0x1d6722841cbfabb17f674012ec7cd3a5eb564c812010be3852362feb141d8400f181c075d1d)
(k 7 11 0x73c61b3506ccc1d2fe8ba0ea841d660c632283a0eab91845e3890562a252140a330117c172299d082f16122805851d3507074e38907402a84ac543925071f907445214741da10783c504a0160dc8450ff002ae0083c983a072fec18b82fe8bd41eac009496d140d92806e53e41d17ea4ce201c74248507a97c0133a11fb4f))
(br 242
(k 7 12 0xc8fce56ff07fa6605d9014c41c0131c3c07b0e780a3a1a07ee363c5a285fb016062c76061d06c029f8678c995d6b38cba0046d2e665ff6a60985720f70ec05228387f8038a84c03914e40705250ff830b6b94f500e4a1fe9f26380a0e2e81c74258ddccfa783619ab5741b1ef8cba07e3c58331f9746c03c73b27)
(br 34
(k 7 12 0x94020141fac1b0c813e18da5d2c0eb60080aba0731164bb6d93801508380ef602c643cc0759c506c622a7152c54e283c79876db01d060f11301c60c1d08d405840c2500e260a3a00c3c020d0061e0106cbfed4010a1018303c52f412f18078e1e232745)
(br 258
(k 6 10 0x1c74c20e8c2361643b0d615c8741c3302a2ae867c1b09171c00e7296c2b906b278d41a0a0e3a453f)
(br 18
(k 7 13 0x7980e6a63b8c2cce83cc1c7d45d3712e2e83a78dc87e05919641308c04077b016321e659c52ec9cc518a0a7e202a0c4b27a98f301cc15f900e3ea220382f481836318c41dad70c4732078cae82645948760b15c70ba0a3920c9f5204abb8a4f0e684192e8f980b4f50a8721e1ac601a2a0a7e079d83b08ae970850d4fe743f2f905071d)
(k 6 11 0x20c62c76c21d264361f86d420eb230802050041bdbcf70f881807051dc501c30cb8021f33bd7e43a1a55c6a0a0f8a30876d4bfc03a983603cfdc8753c9703e606610f27))))))
(k 6 10 0x17f41585203aed6b9314c7c905f701d70f2021e2d602c3e2d664e297aae7a42ff2c8230da9e298f928a1ac39c94cae8230fce2a0c056be31d)))))
(br 176
(br 194
(br 165
(br 95
(k 5 7 0x6b0757c01228860600d176e4ca1b71ec4611fa47faa600c975f76042275ecd1d1f)
(br 245
(k 7 10 0xe311d287098ac1c2b30404c47c0287c373100bbab6a6508c40d5be54508ab25092c7b319d08743760292c620382663763e04d641343170309412cfe8ca19aed18a12b174148c1992e6bc85b8cc26841ca13355e57220e4941217fa4550c742bebf60a669995ecd37131d)
(k 6 10 0x1987fa19afd8993ec04c1c623e51862268a1b8bf6663aa60384eec028f914c13048b45050540fa4d14041f1f2ca17d51eec68d0cdec2b375d02614d0c7cc4108145f537131daf3f5)))
(br 167
(br 189
(k 6 11 0x2c80602d986a725f21222612392141fb333021b2d990ece3e1ec7cca060a469ec69abed0e0a466b3a16ce42d9ca288d5910c5c0f9402966131ee7bc5)
(k 7 12 0xbb488452c81366f662dd82a170d1164414e1385bcc7f2911feecd4450944cdc01245143bf448ce1c5245144500ece3e5940500b6722bf604c1e099135212345085aebbc09858460d089766a0a1f5e1072bf611b28130b5d638b))
(k 6 10 0x18dc2064211803198dc4c230558c148413198162c748b006c609c5a9804c4311b8428b054b)))
(br 187
(br 167
(k 7 12 0x722e552decc5502a56de6be0fc1a720a95998120d5e82b223bcfc8d760a0e1d30b22423eb08c2cfc143f1542e1a729fe07216230508d236e2f815560042d841f95c147c390ae3e0b6f661096554014755429a29163b661c83f6e08c2ecd86fde7cefcd16e15ec9f86cd19f9e8211f82a6e445b8be1d236ac44f2aada439b7b32c47f67a7e46bb35)
(br 161
(k 7 12 0x10b1185201404c400bf96c260645a98f6338042f148d0642c0b23ab004050b00b9f2e0e68c026a0152d6c11b79b155652118021662d366228c40129b70a301290040a621a8ffcab8d2355683234f6856385f8dabcf01556b2d217033d)
(k 6 9 0x2c098e9f816028ea2ccc4207c80b0572b081756d21700306430c3ca3050eada411a06030643173d0167e6102c2e21054153b6102a162102e2c3eedc8b0c22a030b3dc7)))
(br 173
(br 186
(k 7 12 0x1ff95839a336037946383fc2e0e7fa4eb96340c234a4be05171fd80a1669a34e101635642370d8ce9a609adcff54c42b185f31bcac2038134f71fe97980219958a5749d27b9f8262907dac40d0b2b305d958805075f9d8d1d)
(br 146
(k 6 9 0xb87f47e3a45117040ac68375b2503e8e11fa74c2ff4916343ca4bcc8d0b647d32e89607cbec6878b75902a470b7d2582a473f0507)
(br 98
(br 226
(k 7 10 0x5b0083835328840410a7b8041c7c2c8082b0095f1c5e62a046a6e5e90240a020ec205e7a61fd530541fd3fd468ffc07179f4f2a28260a82801af30b82e26054fc3fa0a5e60423fa8d35828a90513071d)
(k 6 9 0x12c00948f8fa6683fb5e57985c4c171f87f414bcc74119ca7e72c6979a29ae29184051d00a3abe210fd1a8a5e6004a46c098586a1a8984976e1439aee561228d6131d0507b3))
(br 210
(br 74
(k 7 11 0x309c6a27e998160ac200e0b0561cf03e400868fee85f07218be3b0d0ff40c3b034b21c4d73c1c3e42d828b6618fd47f77a4119fa345f56ff0d42fde999ec8b2bec33a0353f108183807272fb0f282f3e9bb)
(k 7 13 0x2580b5f02b085b291b2c4425e607d4a411be9983e605af8844c04c3e5f6143fa1491fe271a0a4cc04cffd1abf60a08d7cd4fc1c7d3a4bcc071fe8fea98130b12e343fa02c4c8d053f0260a098483826198140912cf9d884a0589af9798e80a210757ce94283dd8023b0142d3616e34a414808940112b58544687d4a4661e0431e77edd1307c7))
(br 165
(k 6 9 0x23423c2b4c7d8d0f0743f4500e1d2f111a528bce0380fae038fb1a520ed7b350cac1f8387e3a4505074bf6cd148590183805d3058e91a8b1fe08c1c3adf24682c61c74913)
(k 7 11 0x566b0544c8c04c3cac1774c8c2c1c3608c0f3302c14571c14c1ca41f215a6c21e3948f8c715014230b076100b05071d7d1f4152304a139d0e9d33091a37941c291b015ca0f90947c0503b0e39f86c80ac602f0e9805233f013055fb1fd0721))))))
(br 208
(br 96
(k 7 12 0x3e84b17982c280179d2c1c052f3d305e60a239988fa63ee38267e3f222c6c3ec7297990a3f0707c8070519802a5838bcf4c0707cb14fc29c71f0bccb265005073501cccfc0da40718aac050a4cd561667e0fca06173d13e260718d370f2907f389484f4c7e8a0a4166e1499ae838c6979802723105cd622cf8330b1f130755)
(k 7 12 0x51d00a334310ce2d21143a5e6c7b7b30457106e8b9c44cdc451f828e979aa8066062616ba5192c28c4c86b7371d2f300f372900cc46cf4146453f0718a7e36c703f1b290e2d34b09c392307207b27e0ed234d0a074e4fc1edecc14ae8ec5d8b5510c01948d8123940ccf1d13dc9d8dab3f073d35))
(br 215
(br 96
(k 7 12 0x148c46c0feac8c1dceaaeec1c258d84bbb070315e231b0e43f23074bb08bf6004ffc3e407419ca4301f3569db3cf2c81805cf2cb09e8023b12414c10783a0b2e06b233f050700c3f1183802624592ca46c7c010a71c0082872e11d878380be1e3e2c21d833d1705472310c45b390755)
(k 6 9 0x2a1cb04a4450f439a31145e2c79010023e171e818d815148521d1fb300134e0a182901b33d970241e1749612e11ac3d370610ed9e2be9f8281dade24743d033907))
(k 7 11 0x3b0993a7e70baf1410f0a2c3feb231b861339f8021207ec2a10fdac74e6dc3b0421d55829f812e5558e53fafb0fc42e5116d13fabdd69074723bb71fc3eb71dddd99468d0c9c2a35d1d87646028e4dd5414a6c8c9baf0492923dd002838ecfc424614d78f8250094849108fca47c3f4501d845c60948727d07b7c7))))))
(br 182
(br 192
(br 98
(k 5 8 0x4a7b3149e6a5ad9807d901e23f20bcc976cc531d3cd5048727d80b80c193d4c23e591b1)
(k 7 12 0x58f2450e9e6c9ec11ecd58685e6078e3833c70cdcabaf6013574f50109dedb231c9d7dc6ca9b1dbf434490780f0d0702a1b8e6a34c8c23c700a0f1a83805a7d86e3ec85308f1436ba54b141c11a997985e60b1d84f1a8261a6e03ccfc8c1f1d041196a235d0c80e3faa60280a0e2f31d00e1323e591b117))
(br 188
(br 98
(k 6 11 0x1aa443c425244161c448894f0fb16413ed2aeda08896684d644459afec8882918d2f321f1ce11798726a0a63e3f259b307)
(br 146
(k 6 9 0x1903c17e343c89079aeca5807cb7a6961f2211846ae03ef79a23891ec3e2396c2a1a1e0dd64128527e2150f9120c68915f08e2a5b058f2f3)
(k 7 10 0x13290d37c84e3505e67e22f9d868785e6bfa0bcc76c70fe868382f3150986a0f88821e23b0d0f2fe86a078683df8065fd0780a8d2f303922e363da80f159dd02abf57082112f371c48872f92247e41d3c7f5468268907922892443e3433c63fa872320ec70d1f)))
(br 196
(br 194
(k 6 10 0x318983c81e530ccc06f353d91fe3dd8c8431a0918285d811ca050b00da676424691a46b799a801b1b3e47c9e25054be328442015420d0b4103c727634c820a25907a40b8fe107)
(k 7 12 0x22c8b1106c635d4112c079a9d896361d83ac9b2408898e05ae8d4072f10632307ae81c1401c8cbe4c10fb3341b117096361a88907b6c54461b415d22cf601402859c93c24764602b6401e7276824638bd9a81fa8b02d04441d542cf68821f608c7cad13c0511d88446a120e0f6120e36a60ca9e1227b6c39352587b7))
(k 6 9 0x17cb7506d4431043c53c0f103c53cd9ab3d868d541375c4d5076bee0f889cbe5ec3438816d9d57287d8276aa097cd88b88271374e21e287b7))))
(br 158
(br 192
(br 186
(k 7 12 0x7b5a8911d075aebe1ee044138fb0b01d228f7e48a0c5d0c53b07014344b7b01c443fb91471aa1e6728260b3a179ed20671c0e0986ef6ba0782eafbea8296a6e01b6f38d5f7e51ca26050b30437133fb9117)
(k 7 11 0xc83696259a8530e93afa96820ba6a76176752dec2729b1c0e226280a7d3f8681fc8819236ac5bf06a0e274323b0773af6110727644373cab0ef1c1104714050d0717c35050146e3fb17f43a7f6a03a5b059d0d911fb3))
(br 196
(br 82
(k 7 11 0x9b0fc0f941070cc130b0218333051d2c4d30cd043e45790842ba0cc242c754c08908e10b1fa8641c058881cce3d341f8381982eba09ec3dee8cf3f57f5018062915c528ff9f317aeb8023b0d466198084c3305070d0f9016dd4302107110dab013330b1db3)
(k 7 11 0x3a7b10dba3c8923f051d35024020eaf91e1d5881888058981f9a998d6420a3a02616214cc14754c058ec7a684d9ab8835ba47b3cf6375c49b26c1c348f068187c8cf0690c46aecda41057474459a83a0e83e43dc445d4e874035c8743dd054c0d0e23ded89f26b7e0607bdc8130b0ba260a3a7a0381607532343f078f003130b0c6660a3a00e2616c1b94d17))
(k 6 11 0x23561ad077e060043c4e268b04f4b3ab1accf0d0218fcbf986a059d06e79e81b482f90d4af91089e818b829078ad400878aac9135e740dac5587890d6bba122feabeeab0db31f)))
(br 186
(k 7 11 0xe6a3442609a7b8267fa0f22038889b8b33c1c0283868072111ab2450619c863f201c7e5fcc570d41e742b8286e7835479c41ab5ebdf85597ba750dbf64c01d04d4079106a0e222e061b86e6a1a8c815051b8ed04159d88813171a8071700e2e9e03c54068aab858285b8d4d88d0f07379161)
(br 98
(br 82
(k 7 12 0x420252338420121e23f3b29e0e6a0661f2bb6283a08d6354c20e18524295700ac20f0a10c3e43c53d6b2255984674fb061830f1bf0be42904522aff0741afb84949844520244a7215e44ba0a0e9e0ce2a03d53fc052439014041e0e145583801491841e0c0483b5878ebd8800948c50c294db38110f1084012918a19829b08b387c8dd895f70fb)
(k 6 8 0x17d3cd6db0a40e6a0d60e6b565ea19813b63593cd4359a89f23661a8022fd6d86b07352f5b161))
(br 90
(br 226
(br 192
(k 6 11 0x12201e0b22244143ea163b1500789980c18769e0141e39331db6434050ec3cd402afd8d44409c282c85158d6261e08d747e470ae5bc313059107)
(k 7 10 0x68a48c430153e1a0e4d81e3d8a4189c051991a6c09e446b1e0e1f20380e3f54f6281a0689e6186a097c8131fa838910d4fd41d3e3d7dc06613010cc22720e0050c1e253060fd41c262502bae5186eae1e2de205d051507834f0f91f))
(k 6 10 0xd40e0d5adc45685d2935010ba52071301c1434710f904d86675d2d6e22f90312466198a845998080a0f0706626050cc0a3e22a1a46a2c130283c1c4f01e521a2a6a0c82f307331161))
(br 82
(br 173
(k 7 10 0xb13d241e27cd81e37185d23e81e66079bc68084f1f50340eeca46700ac21e2871fc412062380774218261e20218405aec4029fa9ec30af8847e461b130d1fe4fb5d80ac2fea1a1a95c8f0510c3e4c235414359fa87c87881f51bab8543f52f75f74f07)
(k 7 10 0x5227cd876210717c5f02908ec039f884008fcb0998c1294d810e1a48667e4d9d839aec8039a8dcec0a40f149e10f149e6a00b3ad20141c9ebee030d337b0d46e459988d0145884a40280eec0d2787e4f0f90199887353b0741))
(k 7 11 0x18429330665282344673626c04421929344863890c7121e2ee82162a8c0dac6719cbd43f108193839a8c54917642190700fb3561884ff73e79f976ca0176482420609c02314064e1b8fdc04ccd33bd9052663b7b610d09c0701c343d8fda20e0fc355c9c5ebd2148068393e785376065a80f117e938353ec0507e7d0707e0e3b5727cf6191)))))))))
(br 163
(br 127
(br 180
(br 98
(k 6 9 0x1348500534051f9c50078ba8084807395d404660c008bd7a4011d00a1b2b00465b4ab0ea023bda0f87c40102afba6b58056d388eb051d0741d07418751d08cffe8b6d6b013d)
(br 90
(br 186
(k 7 13 0xd5219160043d45656818dda83f20fdce06f697369180145bae684580ba838e501190144b0763619c301dec055de71e62c2a5081e521bb23a8ad3fd5c8013fd5cda8d8ea0e2140464fd4270ac140dd695cc5750199)
(br 194
(k 5 10 0xf04676a6b06820b05b65cc103c50125cc5359596a6b62818283f3327)
(k 7 13 0x3204c14020601e761b010e864758280fbf1758081da81b2b0c94c06001835f7030edab583203064560060c0c3dc0081dfe2801190d00daccfd5825b6d42375a0460dd40c1b2b466eb722346d149c1900cd58d8ef9c1bad06565ac079d404079d4d71a0a03cea02079ac15fc3aa643aaff8db595866336a0c8681f91aac8a3c8475bd6331b037d633752751)))
(br 82
(br 194
(k 5 7 0x6816420590b5d2d81828030d10f14c5452144ac53301a120a80d330f03c101)
(k 7 10 0xc8428a00c16375600c428b062f4c30dba8081b3f700212220040d74140783f67f75010021e2005d40c240190c04660ed406c525612a3809b5198a4043c41486cac1b01d701442568135b1bd506036a3606d600dac0e049080b5f91483a4205994ec3c06cec3c12190116c09111fc59375d050d))
(k 6 13 0x8a3f051a18081da806b5094cc7ed60cc0c9c238d401a1510e93ad56d08ea1036ba6aa214805b43cc00a89ff886368cc053dc6a80dc886473880a3abe142836bbf033d))))
(br 164
(br 98
(k 5 6 0x79152b03d1b6d7131516029e8ba7f109a80a351101)
(k 7 12 0xe25f6d036e238af87e2062206c0ada029a8061a085ac7f2b50046a1381c78c1cd108116b5a8db88211bf4fe5ad6a861da2c0a583d2224204e36f74a1aa209c3406aae6ab5809d8011b196d0025b1b0070408d44042c4305113d69002da6e9a821c10ec6c34bb007747f200da80204404073b1e006d50c3b0ee2c11210d511f))
(br 188
(k 7 11 0x73b01a1f1a02ba8210f3c8144f7e10832b513dfa8822596e876210d0be4a61086a88f842078d52c32aa3880200aa878a1edc13d68140302c0175b94d02e4b2700b6325a6a98213302bf8aa6fb6015561b83e556aa1081b486e0f9558b86812011c57f8d1b8237f417535a5)
(br 196
(br 174
(k 6 10 0xd40c0718c5f3d20358c321f3663a50c194f8eaa81d87074f6dc551eea801445a6cc230ba6a0fa86ec845667b5605627b92f40c5cb9b74d)
(k 7 11 0x8103c0a0111c1b2b00a18020a675dab3dd0045c34cc23c080f3501190820205108da350288671dd3d1168e46865fc4210a68f82210a683bdb384ea3b35369e8bcb8f21580c142b0c8590fb5301809165300cea0140c2d345c008029a963f94e2c12a380605542b508e30287b745))
(k 7 11 0x1bb303c4863e2683a69b36b0d21f0b998e2bb6a03f5642aac8e91606ecc3c400878c183f56a009345926837663e1a55e54506602354cd544293dc14031fe5903f073b00a129588e02862fadc7479713305e632b33a05c252fb304fc14d78c29a669e0816058bcebc6157ed026619893827904451471b19ab3d)))))
(br 133
(br 152
(br 186
(br 94
(k 5 8 0xf0cc0b9283d446c55b8aa81af20a85a3b0305)
(br 121
(k 6 8 0x6380c01b731caa03006dd7ec0082dbfc0196ba83180ab8568d3dc2d3ff154ce0d1d892962dc5)
(k 7 11 0x1542180888168880c2e02dfe2ac640b8096d182f52d07ba8677931466d1968080096d19d6b47d455004ce009da2e1b8a3c82b9fc96d39e5ab545c04b43343554c50a84c2c1b1e5d62eaccc2502c0a95f1c3cc19abd185aea020656419ab0ef1dac51809b23bd5066ac2d4be60c2f9432d1751)))
(k 7 13 0x771200848fc5f8100f1e55db8851e55d8363b172cc3f87ddaa86800aff763e170d38da8060aa5e67f25687887607ca0285e6890bcc3f979c687aaddac88b59c54511628dac19c5010041aa2d219ac50db31f0bcb84a3b0642d847165c042141f68301c5b716ac507eb4175a82f8a66022bc0d6e0185f1d81ac8098681dd8f82a681f3b034013f81a3e361219512d))
(br 180
(k 7 12 0xcdb801ab3d07b32004f4654425d127a1277a36a2022f4b6260105032240fa78480580c480a63eaa23e9e00adc6c256c5ab14462e009420a5906c01079086801c50040a1a9a3e068a044f43d0f2e406b707606a200ca2827a02524b805978d0070a36036a21297144f6445c973465cbc9e851011b02a5b014f194b)
(k 7 15 0x518a40182888010300442532e1544425ad9020cd4c250e2a118ec0d35140501b4696179948056b069342e0603b0fe42a2550f016247c2e1447c2f3177b0d00c08d563cbcc2f31911025aaa98486407aa979c8a2dd819110a5ab3d02e1f0d2ac7fe7aa244822328a2a448032e0941701513d29c7)))
(br 115
(br 164
(k 7 11 0x390169e9f8513d913903d512d48ad80ca79c802a23e0e1041451b58d45715d0f743d1d828d65701396d07e1e84419454f1a416a89145c9ce4543d0be8d0f545e5744886eaeb615cf5e46c0a25a2e4e0a22f22571b3929)
(br 180
(br 186
(k 7 11 0x1590c020a2dae42d8d6b705016d7507e0ffb557722e64c27bae4fead441c064fc36a2c50bfa363597cd428e2884d5ee52c03a845cc5011d314020091c22cadd7acae36da726682395c9ce4915d7ff2ac45d59b4d415ce41e0e175f05cd95fb1fea88d9262306c39233519a72795f1129)
(br 194
(k 6 10 0x511ad720227013999cdc8b9736e0e44133090283b3362808f89fa06602120b939ca5875cd072963a8be2a2816c431f0bda80ba8c501396d)
(br 202
(k 7 11 0xa40133054242d8db882b0cdaa18199dcfd84e261d09e560f993948525b09ccc2b13f5ba8321f70e84e260424f2215bc948662175d9036720a87414eb322e0243c404ce9160c0243c43343010ade40e9582a0ed419837d7ae0cc6c33050f16b224390d8c8ea560762a7275094f1f)
(k 6 10 0x4b1f0646a052cb15140db5b15b40f384190d9f8da1d3b390dc0eab22802daea03a76720cc0f726d75d9014eb3201b3341a2da88b8a55b58590b8bd6ac2bb9072090f1454fb7ed))))
(br 188
(k 7 11 0xeb0e0ca1e75679f1c57c051d4bcc5cba9589c02ac89efc109589c8fbf5103ceaaa2e1543c217506a9e27a89c8f8f206f226d8b16cbcdd4050ea1f60d43c50f669e736e198140e9b8cc1d05db007aa949b8164414c8821297535a5)
(k 7 12 0x3b12c6c00e6a2dd459a2f94e5b51e4ea3925872758b5945214295908c14afc288eea04c571b3906dd4258ff4beca252b33a08b4f71feba999029616dd47233567a258751912dbccd423ba998960a028a4eb2e3a81d6ada6cc75552f102b561d3f90551e87c87baaab350e4969a6601c2b561d05a50b20fb0e61edcaa04e09394b4d45c5))))
(br 155
(br 152
(k 6 9 0x9ee5ac698a9a01226b2bb0241b4f701a131aa23e00db9685180a185701b7438011b0b48c44010aad81680d1877b20e67dc0b1f35fc53d)
(k 7 12 0x75541d01847567a01a6902473fcb82a1d01dd8a2315347a1aa945c0c9118a566284af882c5d511f0a21f150bee7a062217544b60bac5152256d3437511f0245e2330d84d5f13e281a58662fe84c035117003122b07ddb89ee13c0b1317006dd7eced11e29e8e968031718a067a174b5442787b8a2a16836a20ec6c46c53d0311c7))
(br 129
(br 180
(br 186
(k 6 10 0x301cfc46222e8225dafb0747ec5d04c4403aeb7c8b83a2db6dbafd8b71d019b4ffc03a88dbaa1740c6c03ad99a7b8856d274851d819b7b46d23c5)
(k 7 11 0x1ac123704e8a1d0546b351d76c0cc5358dc0d5bcc1c02136fda0347c025a9589c4f2284e7eeb600f2601c548b3e4e00c6c46d201c5f1b090076b1b2b1f1108ce906e045c11c5ba4098da7b837023ebaa205d44350b818122b10ac5090b1f3140a84cfc01ace28f98b6eda4889c2b41f140d2c0dd6f34273f8591f53c5454d))
(br 164
(k 7 13 0x471f9743d3b01f8690b8ad2628351de28480b09851b8fd98376b0681a4ea210c2e1a35369e838035bf682e2b05c273fc351244b60feac5421b14edb4558d88c7e05e2819e888018badf0cb33745)
(k 7 10 0x2dc0e9f8b6764b04d6eaf1599d558651af385f494bc508d0de50457e513359e0453c1aa23e13e1edeec1b5fe1c1d826dfb427c0892533fa5a6e2a28262dc47343d07adbb71d08c4b1b03c5a5)))
(br 153
(br 180
(k 7 10 0x101a2a68f801090451f4d03830da1583ae87e1b17f4dc072b5b0365622d60440c3727c131140574b69a3e170d08a5606c8a0f303004576fda0488a562bc128a069b8a00ae283b3475045b629ad6e020443fc861fb641fd23c5033d)
(k 7 11 0xd0aa220a80d4b0311e5603ec7c254c00ad80d09438a8462c8f81bfa6a281d53ecd2f31f0442e1a8b765b8babb1f06844979aed9c0bcc8c541e3aaa00cfe978a2199a3a2dd58154306abf14315941c65634b314c6767ada0f48a1a0f4edb4b72fba14ab3ff83407093147e23153d11c7))
(br 152
(k 6 8 0x24444fc16958bcc245b314f4169590e1b21a38f8785b968412d1f3c50d21f1178b6e5aba4b81fd2d3d00c169ffb14f62c452f35b01)
(k 7 9 0x10767a08a28b763a51d0f4463f758348a0e0440c1abfa7c35b71d0b506979bd821872dc88030907d7f44516ec1b2d801891420d1f07f6b22e068a14403bf72ff0ac031447c057c4092d89a171bd4867a07da0e0042fda0fa896e2dd7ecffc9eec53d1d2d))))))))
(br 133
(br 181
(br 164
(k 6 11 0x8b9322d510f45e633016655d361b8cd32b608f12491988a420a05c34421e0446f052f32503d110b1081441330115036e20da38de1e01636a21a8370b511f0ca2d35b70131)
(br 158
(k 7 11 0x1cac26be28b4f40b58adb9e3940c46a083e716cc4372a8b48320687c9ae06e5015cac2108cf142e85322e5615100890d9e2866c50696a68f801333e852009997cb940caea4400815745e7da2e814f4179a44f79584211a602b90199934009998400b6a686802b9043b56a99b69e9685a610c2ba035b4ccf42d4dc517)
(br 161
(k 7 11 0xf4e5516d18a2d4b0a20b5d5467a8e315fcb632da661bd4c60252c08092d1f0f4332d25dc928529c6049407320968e4a5294ac22d0b4dcb5168d9190d33205a240918a56d578c9024b11350131)
(k 7 9 0x26fa405512d06a5129528625a008c42c1125abe1e9a9282f8a8182ccae88a014f6740d037a44d59e50220d24d28328f45612dd660e24b120f55bb0cd4a3f0a554332aa080d314dc92f3))))
(br 169
(br 164
(br 202
(k 7 12 0x338428322868f8296703c35a4209849b676b26c3116b9c421e2970d0865f72db50364110b58317d05432292d1086816d59481a11313d69010c40d1e8a8580119e027a529b064970846434496a90d060d3d1517)
(k 7 10 0x574f2529014544d96a2a32a6ec45c0aeb85c6bed02a660a82d8db80a88d582ec27a052ae1519537622e188546e051926b1f2b9adb8224885d84f634040f42de5ad0bcd2e3d05150b))
(br 180
(br 161
(k 6 10 0x5b96f7201aae6612022dce20cb28b9b73147c2404c5360080b6ac50154617b062e1f0107d64558f86a8802313d03)
(k 7 12 0x2dfb49a16f1232375518a020aef00c4208c03448a998f215211658a0dd2ee4326858b461ec4818423d0fdeb4c91c4f4110188b138a662a3202006e4620cc64122a0847da208a2a4b330104217450503130b0bfa20dca462ca130625fd1099082e154f07c1cc48a8c211030599))
(br 176
(k 7 12 0x2008fb6c330d151ec19aa68a822a5e64d8e21a80988930d5a45215430162a1ff5602c4522c25e952bd2a57a0d01a03cb06428350da40cf40446910994d404c4022023e162b6e1092ca10447c0401258668a2a009883301a2a6c01312f34d)
(br 196
(k 6 12 0x1703012a8d80f824cee40606606020515188028f80a2e0626168a1f4113d01030818a82861ed26815113d010b0c3da3d8b9700b321ba5)
(k 7 12 0xf8332f91703c401078b5f28b5330c9f6ac1baa86ecd0dac8aa3f8bcd667471068d40a19814bcc06998485e603cd0246eae9407e80d64cd0d82e1a17c81e2b23f55e545031011b25d6a5a8193c01529da8a362e2789e1bb106e96dc7f0582a0262202062e48922a6aba53d61)))))
(br 164
(br 90
(k 6 10 0xdca45b2f34d829ab0bcd14db1a22dda97b42f34d85e6878d01a5e687a5b10527116986d40ca6d2e021326c3c349b6b51)
(br 98
(k 5 11 0x1414e493d62ed5ff93615d70621244948da5e71a0222dd86d6ba5)
(k 7 10 0x9e1b1480787898b12529b0da5e61043c512531a02bb0044d96802866719c970183b509b0f10103602c24d9363f210e1b3b58423bc521e15a33bd6c0c425363621010d5101a18b9e02a50f95580505e68e71016b02f3470c5c40435b6cc1b779df3a1486d3677862373a00882a5005065b86084da027eafea1a1c504420211f010d2db55169)))
(br 158
(br 90
(k 7 11 0x12c118140fb46a80ae4112583c41aa5844fec463552c140cf41f0d04a36168bf3a3558694416c19ac45b67b5561b9a2fbb4c43ab08d162f922c5f36a1bec5f36a1f94308d564bd52d3d016d14c06e2c0406c05b42302818898cb40081956622910c010d6d3d02275014dc5)
(k 7 13 0x2d3386d0180a1807ae510b58a9a368165b006160a55972ab2d0868b6a96aadb40dc501cf3940d0287a45a382c06ac0f908dcf11abc90019b4050c1a9f61b50c290dcfc5b3004cee5002168b1fd5a8b481a0040c2ae3404c4068094e48050322c3406e78290d7f501c50bfa03050178a029a511f))
(br 165
(k 7 13 0xe2aa4608f545244e69ece8224fe3f661bca2c41a36068461fd8f9d88434706d19bd541c41647aa11d793e427f91ab8128050c1abfe06898b9ed580b8cd5914559e813173d88c6c089e8cd2b0808d5832129bf0c44d9e6b6aa80a0b869229e1ecbe4a6aa8b7607c9848a334a41e94916347ef646862297f3091504310b3cd53454dc9)
(br 161
(br 176
(k 5 9 0x3102c078df817ae02069b016629b69004629b005362ae34c5a4f431b7)
(br 180
(k 7 10 0x861cebf988254716c57518ae5b753d012e4b696d20096ca52380d75016d16e035540d511f0131094d8468fd30f148d184654408945a43aa59b45cf48b46b14a200444967a0a03ca27a1f0d03)
(k 7 11 0x8c1e75033160ba8b08470042e140d458c80aad00200e1b485c342d89c5c6d58170050ccf161a8022e1b8a21c0d81e5094b70901e28418b614503dab20989841e8c60691b0ce802252d8c432358342445946d27a1703ab6da5)))
(k 2 2 0x9b2d)))))))
(br 127
(br 169
(br 180
(br 98
(br 186
(k 4 6 0x32208580a7505838e801006e46c010bab)
(k 7 12 0x42800ba81cbe014b20e3f6120d884660cab012360500b08072b0c8eb596a5a86c42d65a86405618647c4a636c2e2837450ea56008485b1f243ec010380b8a028752b02d323b09012ff0023202c1f99010983192159dafb842051f12ac3ea6d69a0b63e02891bc35a875c1b06c1405c9998dc3c404240d81266371941f0935011955))
(br 90
(br 153
(k 5 7 0x20087a9e84dc50cc428bc901cd9c93d031ac8b14c1f24c93d2b)
(k 7 11 0xc8563174e04daea00594062b11a112704b1a5701751b752752b8c52b3140d7c166415856df21e0563e61f7630826e810187a56eaa61588c3aa886407036a5c8021ea328caf2320cc0a3a9ff40aa25c9eb59598a6b1d4b26b510427ea993d9e81f381e0c87a87aca17c9eac22aa28b6a215cb679cf01270d1b))
(br 82
(br 194
(k 6 9 0x4140a7d46280b68330104c4637050042664a90ac541088b0585031587809b9c0c1439c4c0c3424159b4b68a14c17140933010b)
(k 7 10 0x5b01449b81aa900a33a106e336b0f1068084837218245a8499808c8212b0083a0c8a1368788480aa93a06e7eac010054c010f1014831b0345590ac20c6c52d6024301400d780247320256c41b5902b60236076a1b8241fd40f0c09009b8581e521487d09011b0d51))
(k 7 12 0x841234fa8384a0902476020a36a460b3222cec4210b588a2181e48580f543194bd572219bc020082dc544071d0a48637ed83b42be07e23b6bbf033d01e5e92a24dc0552aa41a06b78165ccc81a360212114349ca91289c19ad808c8860781412de0ca6a7a3c8c9420f10901036f2bf0d6b19409e70aaa402b28e89fa86194121e270d5f55))))
(br 164
(k 7 11 0x1b0a40db7eb58436a863543dc3b10f49f4343b2744fd3ebd8446d840306c03b561015b15a80a18108d82c04521a3ea23886f0138b480221b55446adf818680500a866b9e0365f743abdd0a5440302cc2de288d5c64c44f407cd4da020bf41e362059eb087a028026bae27e80f16d1a80eea181b6d71b7)
(br 176
(br 194
(k 7 13 0x1649fa1fcccbcc3731410b798122dc245f2cd4123086a54d1405c14ac120d0df6c74428051f70491d0b6c0160d7b42db170315242028ac540304c342419a82462bd0c1b1608c146642062b0f03fd5345118078a33011f0b)
(k 7 11 0xc81cd41b066561622005b60088858213e97dc04315bcd05146c008580211039ad8db89fa27e81202db01f3784a244c021a110b5503f7b1b012663f0b0226f018d803379985ed811690443a2e01984aa308745e0c3080aa5032ab4a1868ab30956610194ad217431843fc61b71b353d))
(br 192
(k 7 11 0xb517c6a0882e280302889398a2709c0d93b7e86a28761384e1a374a6283b0db5d2db80db681b53016678a822e315b4c541b70238a3148d041b2760d8b6f4b62036224e06da6ff6a39c1a360473a36d34aa20145c8b3d8de0b06c5c476c7f0022b1b173501dda1fcd6ac0586e34c68211a53d)
(br 196
(k 7 13 0xfe82590161fea60e90d7c430060108c578639466021582a985a68f8811b0027f031b64256162e0e82c4159074b30e00a12824b0588236a76e8a10ce26add0446a7d02c03084754d3406def6c993a9a9e8b875058051085a9a68fcb83dac4f6ac2b13a681f2ab007321bdb06803175ba69984d0ac07b60d0aad2b74ff990d8289a3d1d41cab1b35a5)
(k 6 8 0xb8be4048c3b0b0e2ab810e3ca823606caa879d06cb701dee7564029fc5e79a05d6e5637574a03f5640b0a56474cd1da041b3fe545))))))
(br 165
(k 7 13 0x3d0f61c34d98f6140510ce20d5a8d80bcd184860d1b1f0ec37c928d8b8b1dd0364ad76e334c33a4b85c170f915e145ff8d92d59eb683a02e36cc691e868171e86b099a66958345b01004a438928db6a080e55b27346b06c3a14cd0df2bf6cdc9754d032f21e9846c51a38944eea06c3d668a99a1b6f050f436cd010b11)
(br 161
(br 187
(k 7 15 0x412590a05c681c1680aa8bea0d0c97116c6954bd403154bd4552040406d27ea1e984fa4b7b6ff1850a3f8c8816f2092e370c0fa0216818fa887d01b72ab7c8484920808013f51181b02552fb0017b0d6ff7911a56c613894270375)
(br 115
(k 7 10 0x14a16c40b4eea393f50c30b48b9921f410c2996f1583b04c0a38821d82605c5b43d2a80941e70f4015503e12755ff0c34a048331faa3cea6008f25600801214f740c7c8013d855f50031a0f85d441955b52d)
(br 196
(k 7 12 0x2bcfe812bd021a1599206617b2e4c9034136956db0021ada36ee88fbab0d41f7ab4a7a218f641c9638f853450ac4e46819694a4136d88066155802da7a2e04c2d3682b79c4191b43ec350fa985a8db501b714c272d0b75c01348640f874355)
(k 7 11 0xb9158e05e484080b48adb403c5c7a063c87ab53b2b02b3b172a939686132435ecc9411c5b43e42722b1c2bc9324340f6d034da0680c032b090843e885a5bc1f2b0f1387cc380b03e0db32acf5ec0700e3507243bc70f5b42706adc508b82eb75b3d2d85))))
(br 164
(k 2 2 0x2105)
(br 167
(k 7 13 0xfa020f0354b2d1bc564b7d050aa1fedec0306b7c8870f9c285a0dc5c30532406bd96c1f9f8512c924b9b45a5e20fbde282ff95d3fd049217a892f6dfe2297d88808498a0f0de57431858b4a08803edc52d05022bf63d96e49f858164fd00a5b2712a388e079685a963243d2d85234963dc50b0175)
(k 7 11 0x5c50178a5a0af8d1db1416641345fa3e0203004214ec053462808f968022197c941296a68431a80b4816ada8cae023e8e1e4f4960449c0c007165a4e8e07c5bb901968b6da022eea0442400da42f93a26a9346d69011032d1702a9f2b2399226e2818f82822088f4b411c90f46d1e8da9a2e10cfeb664d1fc5010b97))))))
(br 155
(br 180
(br 102
(k 6 8 0x5a8a61dd783a2f923c54d0a9abbf0cc362351690b2b5131981623c50cc421b0c3867fb506d65447c11da89c75039e826b562a682a1f3909b8a275f17)
(br 132
(k 6 9 0x46118083580a783907c507a9e8d6156ded67a50872de50998b89e3e2687e47a3f889b5e9e06afe2bf32db783e5b016bb72b)
(k 7 11 0x9fe13010918a9a563780312008342434addbc3d428c24ac06848ac047db40f4cd4451610ac7c37958ddb4270dc27136f0dc052d6c3d049bdc2b5f1bcc26d0fea84e09e4427ad2b0d217513087ce46f2505682211eaf9989a26b6889b761c515)))
(k 7 11 0xf45b3ea08d53d13118066903a7b6e2092c27378cc54062f4a1844bda20a68352f8e97a0601b482a3797ebe251d018b9e81a119a81d7b11ce80613aa95e7b3dab06f5b958e84617034da5c50c2fe0f78623b79d01d21bfaad5b68974116e76496d1f49213d04ec628c55b170d3d0707a2a1e8183ecb71e96e5fa0a8bbe815019e88c2c0245e63d61154f11c7))
(br 137
(k 5 10 0x4f5b8da22cd0033f629a96e02f623d7d16e2808382d2f8a9086a3e85c6d2d0133)
(br 149
(br 115
(k 4 5 0xb42d012d81f0cf9dfc2b2d6d)
(br 103
(k 6 8 0x6107a438a030adb40f8fd42d34f0a24acd1158fe45384665a46023fa041a91368d217036f07)
(br 111
(k 7 11 0x19e48331f9703e2b8b81a28fe146468b7f03f6ac52d336d116529187a8dba203d4ac6dd18fd0dc4632ab5125636e88fe85a1e8dcbf61fd8b08b655687a85a911fd2b03745fec612ddb41187ab4411a2c3d5a2ff600c8c030f95c7e922231fd2d1fb28c168dd223fa5616edb4a0de1ea12032d23047d213f24411e969ff85623c58b4ff07)
(k 6 11 0x168798a121224d175ba283e8108b086f0f987c1cb40b87c3f1474092d56ededa0b48c0b888d83e174503))))
(br 153
(br 119
(k 7 11 0x576f0b47ec5810aede81045d957518c26d25e7e84cd7ece102e1eaa36f00e2420b6a8c6d7f038a32f32842454cc07ab441c3925de456048c54848d15f0f4dc0c2441cc3920dc0cb4cc6296c0c581fc916831abe480d1f453145a96060251413517245a66d11521)
(br 107
(br 171
(k 5 9 0x1e73466037a9d0a2a691b1c4483e063c8254c0fbfe4a5d34238a2d)
(br 175
(k 7 12 0xae0fd73c5bc179c7e82d412c716bd146282f304a1e86fe514e462ab8aa168fe169184534a23e43dba287ea4890fb23f5cf16f4ff03417a136445917fd1bcfc5e406bf89f1122d0841456103e7fd0d268f39f78a1bc1a03456d18a062b00ca27a892d5f)
(k 7 12 0x22a7bc887a3f89bf8408ec914de7eae09224de0deae7e09bf98fd224de45b9cde45a24df1fb7f2be07e7cc094501f573f19426fe43feaba257ce43f6296e1ec897e87a1a018067a69bd18bb25f01eafe8a3e9fe229b434a7fde98a3e03ebe0e2fc4862b795a8adee0222089142d88e39b411c5cd2b)))
(k 7 12 0x1bc5a19866c22d1f32449a078bd09b4970c59f21878241c03b1425b47c73a45460e0fafe817070f5b07e20e2d914072da187807438903114661224f6b137143d48cc5648b4ac1be424c78a15b588820918852dc507244450acb47ccdb46686f07c89135a0e5631a440fd5138ac60e22b61d842c61980d45210f02267221371592379587a093158c4457d1070301)))
(k 4 6 0x3145a07cadb408945a400968f8130f51703))))))))))
(br 196
(br 157
(br 174
(br 202
(br 90
(br 121
(k 7 12 0x68886a5601ce5b62640f3a05f062a0bd262a13454ca681811a11acd4af0c408381b2ab504e3e207a640e069afe0340f7cf6f0476a2d45f2d6239d0778317ccedf85fe8f05fe5f3264f94d0397)
(k 6 10 0x15793503497570361c778d0f00c03c113374696b250950e1dc4c77258d1b05e35064340325d5d1aee1e1e58c4d19811b5636b6e929d8370c86856309d6b2721a5d46139db2527))
(br 74
(br 210
(k 6 10 0xf90d01f31a2ce1c7fca8bea09c670c0ec14d7c60ca5c68712f101453c638875d58cd90cabc0cec814869fac6cb87cce80f99714e422719ab)
(k 7 12 0xf03c653219f04538e988320c65556b21a0333a7e25a9db54b2d6421c4dd06849a904ee3741a4271a71b0074ead40cc49cd500e06679d046076f0d12a1ab201d2e223b211f93a1a29d7f61838685828ce07c18e39d6a965ac329addc6cb50562ff358e82b833581ce829b635270f7))
(br 170
(k 7 11 0x1780aee3ff04e5ea1d4d09ef4054382615189380b1304c62dd0fd0c73c24347101474d74d09ef430c15ba3e21d0d9f09c5fe0e909c471cfa71dc19c10ffc9a9f538ee76f21a84aee43a0dbb4e364e803594d21e9c01a6a9e0dba0b2614e626e2b0540fd0f118ede40f1969c6c0488a112b5305b0fdaca683f706060a29a3cce0ae7c310308e9d64a761270ff)
(k 6 11 0x1281da13b8bfdba38cfa9de43b8325efce218ac076ad6128ac379286656f27614e5fe5647b78454395a1897731d011b7beac3932b20e80e87060987732076b0305))))
(br 226
(br 98
(k 6 9 0x1d5c8c37e6483af64d9f02489131c4946e9283aa7178295879090e21289250111d0905014ae7c891c44264b08a721452bbf53)
(br 90
(k 7 14 0x408c44a6519005ab30979584a648c4374d554f24a185724aca320883667e4814d4ad4c45114c2560722b1159072b23fb964bc309ceda7a928991cb6c03bf97b082bc345052707e20f551381e054f901e1bc100ad087cd5c7fe57942db5d832f9882656bc304cb6c17f05930142eb0c15ac0147cefcc9fe0176c265341685742729830350f054f9bf03)
(br 146
(k 7 12 0x4f7a8ade1d2185c8c8467b090fd1721ee4ece07412fe0eae4dcb9190ca5e38995dd4c559793b997a0ea68771d2e586120e9b867b9190fd6b1ed86533048c4f3039134d06675fd5ac951b86413115904659bd08cb2028fdb7ba7a8620ffc9f22f56b304637a1fb3fe18a7417964e20c85d09dc0444c1e677f0a5c416d60289cb2711fb2f7bf03)
(br 170
(k 7 11 0xeea702774a712e4a01e0908c26081e4e88371d5c88a0f90d83b92a6977901d090422253a0d14ad4c1d971640ac1a1818282115e42a60593a28fe0fd0349d843b1f9c40d091d01587c4bf54c1a8a0ac140d27a93b0808cbce826890d1d9f034210480a56a627a7bf)
(k 6 8 0x3bbff864898ac0ed4c11ac940fd0ee260793a20f88564690a9ae415e48ebc80582a42332b450ffe1fafacb9cc741f102a4503c1a182f03a65fc8f976b0305)))))
(br 70
(br 194
(k 6 13 0x505cac7356032270485832cade0dd2b050ac84e21c9fda9a1e4c2507c61cd70693827014ac193fb532f7175ba284e2a84dbec27390d476272bb9)
(br 170
(k 7 12 0x14554bb26741dc842605bf0d0211f9ce80a1b7faa2c846c325bd9920493839596aa741a0b7ec22adc9261bedbc2c92deaa84e0585ded7a14868a6cf3f30096f0d4ad4c8f298721a165ef7e8a3d972390eaa83a1ee1f60141fe1552e7f2c92f121c771884c18848280a9e2d21a3ab9b3)
(br 210
(k 7 14 0x2f46507452b9328fcbc67433e49760699ce3939e649939e1f21480a15b782ff6b259286212ca04c35c475725d8e267c90ace26719c861ff565d8bb05e90ee0c8bcfed947e719d03c126484cc418b282868e8b3725e203ec0a3ab91c49602af983e412848ee49d23fb2ecbcbd25324b3861dc6c4e33569e2d202aac3f8287f0564bd83253438d25e33a3ab9b7)
(k 7 13 0x15d21ec648297e97897a9921b06a120a3a4edc8670494c6737450138bd4bc5fd9eacbb07d9b60fb1b9f81f6188497605e1f761f6b537651d112757f5c811846ca3afe5ee0c8771bcd4ca7f68b7f356e5561f60c812890bfe1c4b1d86595fc770c9faac3f0bdc978ce82cb7d9284ede12b38ff56b9bd55))))
(br 238
(br 210
(k 6 10 0xfdb246a0fcc4a461e483238886ec19c93506c32bb649480b2ed206576d6b714a5cbb1a434b725da674fc29098adc474b707e711d69ab)
(br 146
(br 34
(k 6 10 0xaf730b19dd61ab79c47e3a08c230913bfd583f9dea8713b35416712f73ff0a616c90bc9ffaa18948bb7f389abd86a93cd1efe1929b483f051fb9d03)
(br 58
(k 7 11 0x95dc6fdb21cd4a66c833b497ad5ae41336c6a5ea045ddb64a1206a0a0f1466f6b0a5cc947425b9877f03a6a1dee4329c9bcd494640f0e28a1d130656971065399cac852e28a5edc8656b1d2537)
(k 6 8 0xe35e65bd09c3fc3bbd827e732deb9814996f40c771d0e586373383965250ff6b09432929787e12df9825bf3af32bb8e26f27475875605eca3a270355ff3967b969)))
(k 7 11 0x995d9143597e88a69e9210d83392139dd2641ae45c27f8a4349d2bc521a4e8121baa3a27f856192109cee61868580c42434140ad78a49d8438868090dd51d7301456029382b4b8292e31276117bf95)))
(br 250
(br 46
(k 7 10 0x273987f81a012de2b5305a2df81d0ff0180300dac842b1dc75723bae5ade64d343b8770fb71328e82ff9cb3dc9aa38c985e773284ae23a179dc2593b97306f250ddc40c92b28e86525b96b1ac6b22e78ef7a439cc39a6ac83f64d7103f69a45116bc2fd50bbf0355)
(k 7 13 0xb2435ca0d7e1dc2ea61b83cce2e43aeee617870dd7233832929b825c40976c12e39e0484aca12b88ef4867b9b569550570e0945d4e399c405393fb530945e7753805970961dac74328a62eab72182262b6b07c4de20a874b70e05f2a6592847e2de2608f88a8b90c285752e2e3fa1c180e976b05034d))
(k 7 11 0x3d8d83b928303aa7ba20c054e81811230152c3dd7fbe3d80a01877243dc3ee54770a811af44c0c0fd22bce48390e60c0c1d0761c2f9967651e10e553306078620c0e5c15341282212371d17a4b720437110d9da73c02c381225691de921c378ca724a37ae4251d87734d55))))))
(br 176
(br 194
(br 102
(br 82
(k 7 12 0x872fbc6b7736450b9c34cc65016cb966b86a1988b655c10f02f531a10d4854e0ccc4242f4d89317cb154871e41868a829ce02a460a0a83f2d0cac8f23dac599099a7381f425ea15f2c4233d70b0d01a3e23fe9540b02e2434d7ae35c98d6108d63ef43cc050210b042167f6085fc784fd4ee0b816430ba7fd0d783f3284342c2e0290e6843e55d8313)
(br 94
(k 6 9 0x5eafcbd3050c7e4a30a8782f5430503e65407e080705878db0b1f88989f2c8f21874164c2b90c3c832f553a227132f4c427419b69f2bd0517)
(k 7 13 0xcb4fe8a86a56178fa87e71e51967f60f93f335ce2396ed0c3a1f632e1dae71218863bd20d687bf6b86fbe0e21996d63b1e03291de86523431f91fd4af31f91327a91f7eaa04d3e4d10572c8f0505e269f37e2e1c39b961fc1596659ffc783291858fe0f021b9cc37df3a45dae65b5d0ce2024cb83078f0146ecb1d3f2d4173881f286166b90c1f365c7838a6cb1d2193b1)))
(br 182
(k 6 10 0x2d044f810709fb20c6dc3e16423780d07172703e9e212bc208b91c684217c091f23410b2b11e0d170ecac415dc30bd024b07610c7d946b1e812bcb0e9410737)
(br 132
(br 46
(k 7 10 0x2e86525b103ec5eed60d45e261cce4957c58b9ca81232812ee072fee3550b595928409194e0e562189e5c9865310ac2421988ac3ccb7385483fd955c866204bb92810d086aa4562842552433110686a9cb131f)
(br 228
(br 82
(k 7 11 0x2f51949e15b9834246535c343c2b27d382e550a121cb15828dbcb2bb293c9415842121948494be41f93f30632550b28bed4cb0ad96cb4f06538260957fc13cb06955bdc084244c1e27928fceb89e0f17fc9ff44e595c9e4ade20c64aa165094bc65a7830f3)
(k 7 11 0x2b715382686418b8213d8bd74cae61bc774e604cde3ba73b71b69f22e0ac160a12b29564cdd4985c129784a42ca24cbc935b909a882067852d743e432e59541fe6f102ede2d7734982e9f21e6be0727f622038b7112f8f1bc4be09db99726a1210245604edc5e7f63381b1))
(k 5 7 0xb709014ac175ba7a87215c0c985ea172a80b2624cacffcdf0f35f)))
(k 6 10 0x7c4bb535f00fcaf43dcfe486535f5500e874335c87436f0aaa6e326024ac1ee8f02baf0743196131fd768656054171332c21bb432b0253e2f54faf5530bb432b871f))))
(br 146
(br 170
(k 6 9 0x864f83f2691f0946425104c4dc770dc53334108848e91e4f5087660fe0a5e415337d671ebe25ac4b18f07ece4304c13311d0fb1f03)
(br 198
(k 6 11 0xe204dccd61fa1906939350bc37ab399ac3f41c33d7a2ebf530742297b987ed881972cbc524a3984843311484c4a1fa1949486d221c94129e3b80a295d671f)
(k 7 11 0x786365099887f62bc8c2c140fa0ae816710706ca083a984825019c4bc9616206710f12c0e58dc151f9940e89894640ebd9560eafddbf87e328d77f6202f2c32e587815cb3f82af8183faf05807620cbbf70b4e8fef63a65d5cf806658881981355f07b3)))
(br 170
(br 192
(br 153
(k 7 13 0x6f831d30cd88570f0e41f07c5dbeb30313023b15d24958cbcd3447d42bd76c48c331f9582b042b0acfcc7f34df446ba625e1384601828e45427310dc1f07e7d9a3226ee15b4c6f8fbe85e1f2f141)
(br 132
(k 6 10 0x11b65bc43cc4b9d0c63ec158a42915be8dc7f7c3ea5e753f660637e3e8fa991a1b857c23fbe4bd9978829014adfc6cbf9183f1137b1)
(k 7 11 0x26259f852fa5e23ba7ecc7f0adf47c158f8dc1f7d00d439384e188f88adf80a88958f9788b9861dc231aa61f84aff62b313c32c1e606722b1a7b2ff62461f8fe1c9fd8823be6e02e6b7e0577c47d8c6754d66be32c53052b1f7d07)))
(br 102
(br 226
(k 6 10 0x2bc770b0e8fcc1f6420e8fccfc2dbb8be3c976b81e68607985e1a7e61ae165ea68f07e0e23e4bc2c8fdf4f101e130d08c14747c0454c847e20c1c2f1d8f17)
(k 7 10 0x4b468bd1e1c47143dd8743dc3ec0d07d82f0b0ec179e32c36ec25bd83e43fecd7c02a08ff964681a051d4b07e1a2f986e963a7e60157cd971e2580ddf6b858cb6720d0c836b85b136b87e86dd80798868be6230adcc14743ecd7104d72f1fdd976036ec0582ebaf98bb2117e5c798310d0bc5611051db31f))
(br 132
(br 226
(k 5 8 0xeee63f8f8fcd1e1fa6c9241590888426ea697)
(br 82
(k 7 11 0x2f57813a6421b952129602c6e5ee014acfed0467178090dd302e22374103212965e2012ee17d6bc82e89988699a0afa0a5dc5e9d0524a029787e37410fb8f1dccf351e45f64b2519d421f838cc2213be3c832065f79c18beabd9416a60ac120a0d69012821197b3)
(k 6 12 0x2983eda47724aec6e350c46abb47ce8ee1f37e096a6d2025ccd201418c19bc435a40504b9a980d690243e6e7677e5e23451e1ee0252c09bf2f16fc997e23c3dc3ec20cb897690db39f)))
(k 4 5 0x538eeb159a182105015bc9f4f0d))))
(br 210
(br 98
(k 7 11 0x43075f07fd582f55f4f8e8866713ccfd23e27c8190d72c767c8f2799ca7048e8f87b8560747d05b0828cfa2fe6e83ba2323099a3a3094e3abe0ecf8861d0d59c7f2da40c86583b38ff482f543338634e08b2c7fd107d3c1c65578d8ea98671f87)
(br 82
(br 167
(k 7 14 0xce7793cce860245e28113d9f5ece65a1f489e204fa6ace0c8feffead02f2c743dc17cc1fdcb2b4302f3f33f71789966a2a414c3df611967e1abff4b3996ef0d015b29287f996860d1d690bc657f2781146864242c66c78163519e95304219064fc34cb0feed0c772788656c30e32856af668d41ae5f3994fc6b00953d7af066ec8435d78279a650b03)
(br 161
(k 6 9 0x94fd5e0a585f4af0965c2b5784a52fa094a47b08cb8fe7ee12c6f380f290cb28e82567044ac2b1964a7e12f384a2b651d0567e65033b)
(br 171
(k 5 7 0x650cac1a2183b8cb3b4d580da30301e86025a59c0ac9ede71fd20659cbb43030b)
(k 7 13 0x3b3f0585607be857ce12a7826110b1d0741d0bab064e732e580500a4bcefa0cb293d4c7b03df5ce12b2b480c869f8290f65030f686670327f67ab03fdbe6587d80de718d954c0d3e84325e709595a4740c44f2c07e5815fcca077632d0cce4f056fac232aa5d212b48e8fe65033b15396278cb050300b5e652b150acf228c0c332bcb0f0b2f))))
(br 70
(k 7 10 0x3880b67034164232d9c0c9093a7e1a0f9e034e39e1f21769d2507cb89760952edf9e8667976658a83865978a85b3d586705fe76070d035fc179ec21dc65db0c483130d1b0193f0d0706465252f1d)
(br 94
(br 132
(k 6 8 0x4c341c0a47fe261a0965d97b612abc6586495969c6c3f0142d4e32ea4a93f0179cd165252f)
(k 7 12 0xfa35c087d61035027b03bf19f740ac312fb3fbc0867ab30be9a8fb9a109f4cb06b8d7e78a3548681bdc73c1fa401dfe052e06df87d9d07cd961b9ec2184623ee04d181a069f9c6fc0d0d4ce65c79961a7e71cf033b1c47133f4856051881222c2160640e1a2f503414e7b3d583f81c42e99d01397061a0af0b2fe96703bb))
(k 5 10 0x1b76064421a718f35583b03be92e16c20f98c412a70ca5c097d03c1216711d)))))
(br 226
(br 98
(k 6 11 0x1d8563a06a563a47ab0be8045fcbc37211d07cc20483553e590212461bb34840fc43e5fa2f5352b1d7d0840af648427d8ce5efb2fa0e015cb2b2f0b4553)
(k 7 11 0xbc22109b9ec0c13b08770f2bcf65e06760223721530bdb6bf41818e881cb0af21112b0340d070165ec24e1fd80985fe65c3232f0b01e0438e59081a283a6101c1ce58d7640a634161b0397bbd8329b77537d))
(k 6 9 0x2ac19cd4123b3e19ca76914e5e6f90a98e8f9563983dc07fee9cd4c32cae9c712f691d19d76ab19c0932cce6aa6691d1f7d06e9f1705e8f50bd3e5fa04c56123ea6870b45))))))
(br 182
(br 151
(br 194
(k 7 10 0x1f209581189a0818351f4f07672032584682811703206390721fd829190e0fa82aac0803234ac5402c8c141591c689a0ae942158e47c6c9181507c1a131a15c382a0d050b41070a6be026255313af8b8070501216263e5490502563075c017b23fb23b15900980bb2b2ba650b1f11e3f92caf97a831f170321)
(br 98
(k 7 14 0x2f92184a248cc0fa083a79c4410880f4e22c429e716a80e1e65ee088d67c279a86a21110393507e901e9d7fb4414082c2b20c680b5d22c165e662ba2c2e892105d057d1950611084d54e5635c3cc09104e4d4220af5e9d3c1ec433084459094e661e646174e6245d490fb5304a1f4f184490fb2b87)
(br 146
(br 108
(k 5 7 0xc63fd99978783307eed92815d74bc52820663ea8d2f02a57dd414b13)
(k 7 11 0x17d3e27c9fac0f6503d0c32928652521cca19ab8797845cc2c8bdb64e2e88c0e4a0959413a1cbd5c3c5cbd2481315c548c15cd44d2654284555c04cd47d020947c2a8246495d11622098251f2e4d4e5041d3c5d4592c25978443303ae413518262aba82160d43c3f11300f83096260fbd1f9096260d6842a0b9ebe2e15c543d9a9165d2f0f6503))
(br 90
(br 226
(k 7 11 0x8d02316419503d8a9183c2c14bd906357409a083c84054189422029a82090c14544a9e0d4941e720e08c07d1130ae5e2bb28781089de8879e334560c570844c350f2ff05030b941104368d33105776c66a2d848d5d2041185b0999784f5391ecba33290d27)
(k 6 13 0x4f91ee4c0f6c033507e7260098f8c6bd885161e1651617b0939c8152f1a9597880f13de82f1530d5f950720d0f1281e1281a1e7205504221245e2faf6832b530361c0fb031f))
(br 82
(k 7 10 0x212d87812c1a98120f1461e161a16c941eca7210c84430b16dae0383d0d94219f881eca3e20554e0ebd0f88870f06078162187bc8154929c1c1eca1fa56098141a015044b04d0574131ec5e0b9a163af5c45a0ac82c03ea966ec840a828570b0f6503)
(br 34
(k 7 9 0x1e211cc4f86812b64f827ac2ca73ad7df4e42ff4f93fae5d8454ee6560340930455cc0386e78278f0bfdaea7265ee2988b0d5d61507532f75f164c22f5849c7b1080283c7aa0857238b53b14f)
(k 6 11 0x5d97e978c2f62cd38d9a702c59bb2f05e2c2f61fe218828b533082f8fcc0f3238b20a99875c5b0585e388bfc4f3e4f02a6fb4f38822077a1d8820f4e461781e68ff417b59b1)))))))
(br 193
(br 170
(k 6 10 0x2e8fec1e64603cc8e2c2f13a5846d51785e9629c1d04fcc4b0aa46821f62887c0d33df8261584af983296fa07b45d88fec5c09188593877074f61)
(k 7 12 0xf189fdcd32fc813d326918aae1194b0ca208ba882692ad88d1056a395125174f07206988b9383170a581111899d5c2d94101e6a61b5cd44671f7d555d0360ac2445a188c39592504a829a9e3e09a4e260ac6c4e62458439cf5a78b24d2725172c417b97c09b126a9a1d3edc4108e2c8be9077251884f25398b59116b20f02c4c1903f651672317d5507))
(br 179
(br 146
(k 6 9 0x1c12ce12d162a0918938fa31609c65d23268097d40838e20fbec489803ac87753439180e5efa01ea423398b0da07238125)
(br 98
(k 6 12 0x14e42ea038d93c1b2787d9348f3e9e49e0fb269fc8564d3a84d7133e888d5d134845f0ee22c95d48d1b624d074f01c6d4c339093c670b93c3ec4f4d87)
(br 82
(k 7 12 0x521e608244c18879d8434082a7656f201efa56031ca218111656397d511b08b408f8928b21467203b28b6564a1caac45ac839d4243f41091902ea3b84281250719a2d4c1181cea4a1584c3a888f8103cd1e0590a984459a71c68125874d4f)
(k 7 11 0x29d4dc4061dbc83992d64ca722c819385fa2cd38611a8bcbf43bacd3c98a78b0debd53918a7234f61b1035c60b0ee870c435f4ec3bb799c310d2102abd2307e25b0e454241d3efe54131380d0f09815098c5dc9d441c96c624f2a07a8ac65044ac6c3b844953c1b030ef168127b102c0693c080c58d454c4e03210880690878424f2502aee3127874d17))))
(br 221
(br 116
(br 90
(k 7 9 0x61030689a06838aed12f0aeba0713391645d3280cbcac4d588055eed818a219d886988b20e49ab24b2f0e76c94148fe8fc462184bc5625e308136f0314998063d82c58bd9284ce41c4d4b77)
(k 7 12 0x19816ba0bc1c3983868bbb9b3902de12ddc0c2c810bc2f590700cce96ca04ddc330392a7aa80317ec98734fdeaa82b0bdbc1b3e06afdf962148e40667556517ae637abbac06316d87597828c4340682ae6721781bb85856588777355254f95))
(br 102
(br 161
(k 5 5 0x1447c2918b28aae221c3c260ac3c4b130517)
(k 7 13 0x1885878f80e2582f952eb28780ed113551352a5d03e5541458385e4589a97c6076502a9603ac46d2fc3e60aae97af845a993ccbd45540bd554405d150791d897c9ca844994c4561e0392c07e712c7f681330a37f0ec10ccc60f55d1503d45d1571898f8582eb8c4b33571644d4bbd02208f5ac838a80e3648cb24b5d1302742258675e2a2b0f1705))
(br 109
(br 88
(k 5 6 0x286f557301f7355670723e1a1dcea4a758a24d1f2b4f)
(k 7 12 0xb923ce21f60950472aa128ae549b265b8ceab3e0e55440aea682b59951f12c073925466252dd2a2282813f901c415d2680f6e1160e722b4780ebb2a097c60583b38251ab29caa8510ac7df40725b296ee23608266815d1165ee45d88be2e8becc3636e1aaa83832839c962572a9ea601a9c83a789e9a3e096ca3615a7ca80389b39c4674b378354f39550fd))
(k 7 13 0x30a540f1b10216ca23eb2363a8b60e9e4a0476fda2ea683f2a0badc41953f902ebe603c2c8c4d17d91a51232cae96e3640b2fb13cfa476e1f4d45ec4112085d441c35538448d5942e860e45e7cbd12a9e0c7c2348d0517632aa60e4c22e07ca2465f34329d265fdb86a2e5fe28807251f4f8705))))
(br 116
(br 146
(k 6 9 0x77a1601b2828ca4f250032f0f0b2629219a6ed8ca4f350ce030b081230b1705d3c03a0ca89e41459981fd234b77)
(br 90
(k 6 9 0xe5dc6206e9978824f18888218c7bba881fd77ed0446208a2e341b3302d02415d0948b46bb8ee13188683d884a18ed83440838155121774d)
(k 7 12 0x158ca720580e21770302f07af3af34a217e97bae0d9f2f41abe1591a46dd0d35923a31bd526707211bc1a5499c1abe1604cb6ee9e6b8340745b980d8f55f1dd3c37eb834db06af8584f070bc2c03b280e9e0b4113c56038b93b195)))
(br 109
(br 146
(k 6 11 0x26ba461639411c52d1666194e2674be3072fa01a8c253910e9b420a9b24aee13ce4d5040b095dc39358b07)
(br 98
(k 6 9 0x710ea465d0e7624d071c9bc1476838d809918581523459081fb4397b97c10eb83ebe9a0548c4161b1074f)
(br 170
(k 7 10 0x1aa77d14e73afbe82c140d1599c84131582a09ab918165395a4a78394f00a82ba01c077b4100eb3171a0ad3c420460a82ba2be2e36fec418868a31942cbd4838700e733e8f01d74147b0ba5f3077d1b1f)
(k 6 12 0x621a1dda646750478c0b5d022fa0885838287212d9604397d1b17445a08442577074f0078f084161a0a205740ac2d0449810701c130b214f4d1f))))
(br 121
(k 7 13 0xb1022a032103c4675227951605ae80f5f30fa22466622d040b1fc964441c41b750c7210e0f9d347c01f883aede8a888391f8de9e4d4410062a429a2e22dd4dd89269742ec924d79449199823213ea9c7f71ecbec45c691d88498105885341edc111a84f8da700eff27b2f988c171b016860a8bcf81553838171549831f0d908ded040f98b8d00f230b2fb195)
(k 5 8 0x3c078bbc80f071b02e9ab705c3eb726bc81e0d45d6e1f071b1d445d496ede5b074f25))))))))
(br 170
(br 192
(br 177
(k 7 13 0x7b232663414089182c088b9ec17be1dc5c17da4e19433170542c14310911b3a1488c16fea288188b9182eff7c29188727718e982e5b05aef682f0bb327c304f8d7b094a36084b86ae1ec4d240fbd878df7b8b1730c1e4928f6c1f4115f1a22b600c548b09c55ec2f2c119253c232719026bd4f045160b2737)
(br 187
(br 90
(k 7 11 0x2d80a8e63f5365ef7ddb1b962627ccbe0615ac5bc231251a11e1958572e17e58a8286ddea8ac43615a5c1494390b77a56054e5dc2f3b9be3fa0a096f40e1c8733fda0e6f40a0e4a5dd443dc2b0e5dc3d83832464a1582f9f3ac396f15dea7a85f3bd0305b127)
(br 132
(k 5 6 0x1f9e49477098a7092b4f0244f3ee185e6ca8e25fc2b9705)
(br 97
(k 7 11 0x178b7c2b5987f0c618fea372dec2ee1d7912971755e37cbf3bf80ce181efc2b038f80a158179d45f4370c9120283ec83b93af996634fc0728a1c1f101ec4a2e605fa9e63e33e1cdbe51bf01c2b49b1931449fbf0ff4f)
(k 7 10 0x270af2ccb118281782a880a02f38d366be028fbe81215ea75c0577d4437b1cf1d63e2d7012566fcf9337ca20ac540957bf0ff4f3bcefcf12814fc469f82606938128d1f82f3832b13b8cc575384a78262b02996057d014fc733ad3d4b1cf142121ff5c981f20487e97adf289383dc3fd3c1c2b3f805038fe8ae074bacc075f8d4f8ba3))))
(br 185
(br 90
(k 6 7 0x6e593c4c0d0ac8d0dcb0f0572e05e2a57860a234a43102a085f902d897862050d13c8d297727)
(k 7 13 0x2f16fb2d86458bc35158fbb28127e3b8dd3c178c8de2a02b2cadf4cb0faa2c2893a4c18848624e068adf8563e5facca37f70e0bc09ef86e58262b0aa78ee0d278d0462bcb17d3df42c0ff64826209a792e0a3a098154e158a5ecc10291b968200f0d2913775b))
(br 179
(k 7 10 0x1c8464f9465c0a9c83a780e4e599f489145a43e12310d0469e1197dd383e8720e261f846724a9e1491a7e1482aa32345ce48c17039b88d438a8593bb83e878b81e160385d621f9b90ecb0b272f)
(br 151
(k 6 9 0x39068052b1f4e4d42334db21a6c80a06abb6c8d043e9ec57eaeaff4018a82d8919785805cd0148cc311a08a30f2f8b)
(br 221
(k 6 9 0xa56028c49c3d9583812275704e165f60aebc9e178ac5c150b5f302f5d0517e80a0305e0a5615938b8415d0fe82ff0687854bce505db16f9782938584e0284805a72b4f23)
(k 7 10 0x4c8485d051dcf63fb2705e47848282fbd96680de523c148c9c2c029584612fa0274d1e1583a31838491a7a98f605a241e4c83af980e5f657b18560ba82129e1c9ca1617dc59449c8f05237f)))))))
(br 202
(br 216
(br 179
(k 7 11 0x884d090e6d11301ecfd13e50ebb8581c889f8ce24a797f185382e224e2fcaf47e2a74f4b29c5f160773f15386b443c3b7097d5e4c642462e97a1f111789f4e3b3645e620f81a1ee5387c3f41f553777d)
(k 7 9 0xbd3638d04ba4d17e18073a7b317865788dfcec4d0485226cc8bf0ccd578031c872c36f94d237f4b34c9a119345d17829588b0769934241160e6a13362093ec15bee98bc9b862689bc6237f11))
(br 224
(br 204
(k 5 8 0xaef66882ef0253c01e5cfc974f07df415241ba681637773b)
(br 198
(k 7 13 0x6919c339aaf8cf7a14dc43b4e33932d90ee121e6249dc5f1fe1de3fcbd4377c7f17b640d8f31fc5f1fe3b1c53ec530ff0d2a70f31d2f1bf2a83287e9cc74eb0da1810a084b386c97aa0c2f55f5051884621770d0964fb20c3cc74ce12c853208dfe5321e64c9dc5f1fe1bbe32812ce430b6121a3390c5b0d6919c861886c389266896fed37f9532f11f)
(k 6 9 0x119fd9786e9a424680a0e2fb41bb0129e1797da2d240b062160c49e20a0cee60a4376fe248429a120f8267921374b)))
(br 256
(br 177
(k 7 12 0x11249125045e132fe0a214dbb031172713532192137014d37709c0a9a1607f7862693272ff763b8bc2d3cc3fc683269865dc2cc337b30247ff2682dfc321089a3299373f31fcc3371241ec3197d)
(br 73
(br 133
(k 4 6 0x160a820454c4d8f974d84d2119)
(k 7 14 0x1f8a9c9385e1781a841384ed3661f290f0177300c2edf6a60d954df71e00d55c44c3b845fcfa03a5d76491f9892fa2489e2366822f8abf4823e889f83308bf8221f70d24acbc07c9f982241534d18dda0e537347671a4c7828479d86484197d0c607e5d3ccfc0380fb2c3d33bc647efa22299fc6f9f99fa3d341f0ce3e038682897791240e0a5383fd3cac33394109))
(br 47
(k 7 10 0x443b8f0c9529a03269cba79888d34f347a69f9761d9b8c649b30de3d0419034aa1ca79b9788f7f0e4ee3b249b8cdd3478cd773f970ef2e3b91e5dd9073652465f4394e5342bb8a3c3aee0c934778f21032febb3655239372f8f9)
(k 7 10 0x41c3044765608bf89a419706e192f07f529a1b8422f1fd980d1d25dc5f4378f413113437599f5040a1c5347138c7504c415044140a9aa9d3cac01c45f47d269f866827212044dc2f19c1))))
(br 232
(br 177
(k 6 9 0x338ce4e058bf272677f03a0d21138c8551930cddf44d0729a46138c82326e9abcdcfcc19b31540a1106423d3770c46993815dc354e068720d270fdc0bc3054d53)
(br 203
(k 6 10 0x3213476fe268347746bf8c908a7198b01406979340d07534fe32428b5302a2349afe3b1fc64bdc84198b3f30e63a67024324b87b8680a4fa77d)
(br 73
(k 7 11 0xe63c1c9f86a9c06b480c06be83a0d3f7fb11267b486f38522e1e47806862609e56391d0459c390e5a43424113e9351e01c443ec68fb86925e0349b2e046349afe7e0a3391e1feda68325ea7c1)
(br 229
(k 6 11 0x12e60826ee162abe8c85202979820598c5a487e4b90cce4ac109a42a657d992e2199f047f097d2cc2f7d4fb110ce0dd3134fd162edfcfcc0bb32be3c976191ac38923432fe317d3b)
(k 7 13 0xc884d30c9667e220c8847eee124dc325e3f8fc394b8de3d344d19c8f4f2b0ec36720bd24761354c44140c8acbc1fd4a69889a11252224a5bdc89397361889732f56786812154210d0f02b48e8321ca68424f2f78f77bf)))))
(br 177
(k 6 10 0x17d475348c99370c813e9e18653ccc34e833dafa05e1119c3b334c492f1dc4208938c8310d0e49caf054d53)
(br 203
(k 6 12 0x4580d17c58c9fc1d0797706b9807a3ca0d57e62d860bf94773b08bfa798311783aee189df44fe428b531fc17e5fe79477ed197d)
(br 73
(k 7 10 0x54e4039c81938198cbe83249319f8783213d7e4fa92019fece227994dffc444c631344d873b09e823f3ea48ed599f4fc44141ca688fd9269d85600a825666058ff8d24394e67e214d191a72e4d9087f6610a99de13159b23bf674c329f63b7d110913622718a5241319c1)
(br 229
(k 6 9 0x5f93b47405bfa2d4c3b859f98ee891defdf44d478167e60cbe9d8ed1f994e2c824bbb4618be2d4e3c2f0cbea480974cfcd38b973b6bc45cbabd4cd90fabb4763c83dcaabf7f97d11)
(k 7 12 0x63190c70e5e1789c0bc347c2f1d873f31dad2269663f2e9e612e93164d13442ee2f8f134ee7f0427f4f33e8c64d53110fcd1e631627e6974d3b0ba4d1dcfe5c6e920727e224d18c72492f04e7e210ddf5dc6426cb8413bc78829a1597a485e24be8fe9e6698bc9aa622599fd2e63618fc410a5de3c8f4ba69d89a2b1c89a2f316087d1334476270f7719bf9f1)))))))))
(br 132
(br 121
(k 7 15 0x1aa49126f1a8881f2303c772307d36ec4b45a486aaf2e93444241aa485d59119bc6a2203e4c1792c3c7c0c3509282620f8d4ac270c3fb04d040f0b282471a2642cab83a08fe83e9a578049a4063e874faf984dd523bb331040184aa318b98fa6a58b335095dc158d41d04ec578069fe9a1ab362445fc416689a159bd04ec41491667d2b1197)
(br 127
(k 7 13 0x26dd8db538061f7626b4c82034b7f12c066e1909f7f1bdd867441198d05e42901952a70d0e6172f158812b2ab8fbc9d8374107eee3f8ca4b372f0f0325e4125550fd4e1bbb82b49411b)
(k 7 12 0x430e68948320ce89e4765589344f20c8ec34d43c390429a24a089822c6493429e11666826750bc958481e07de624468fc465c4b6180f9f08822123cc4bf85ea68b4842464b370fc9608e848465dc0bcde43a205f9c0450c82423b8b7902f19a339d16f29e5604424233708c64091b3925)))
(br 102
(br 82
(br 272
(k 7 11 0x2ceec0d4d9beb37f3b00b2e920349e68f3b1ec828f4900b41034131692079def84f32990904490c8ee3d3421dd83b0f3d7176421a6b8429dbb83b3cb0865ea5380bb305d723c43bb014bbaf06479afbeaa6b8160a1abe602796d704c35341896d0efe07e59d853c5e5a6d24e31959)
(br 252
(k 7 12 0x461a7601427062e0fc3f467830ee92110fb12423beaa1fc2e0628d49cb1187dace2c1702c2e0a3f89211b1552f7b0cb59dd90a3cdf670421600fcbdf59908feec34fe41d8199fd490887611df20ece2c9b0c9f97606d1815068ec329a770b2159)
(k 7 10 0x17ae05e08280b06550680ac2d2422823285c190b2f01c3203ef56ec872c4900fb21bbd50495d87da08931ef6465d996f61ec2c2135cbe0b761a5d9f99767b2ecfe409c180fd70d03441555f00b0d133387eefa99760bb34b)))
(br 94
(br 187
(k 6 8 0x1fc7f2531960e55b301a1209d18058b268b9163f554f32cc04ebc4842b09f3d18b2aa26b5c1343170f9)
(br 121
(k 6 9 0x491d8cb66598d23ee4e25aa8427b0ed5e0941db2cc3432eceec0fb336cd2ccb492f0ec0e508580e0b9309eb7a4f905715a16d9b7062793174d)
(k 7 13 0x1c99cb31a8169a2f0f0169226dd89824bbc112c65a4a3cd041ce5924423f3d855495d8761759c79a09a82ec872c83661a1192d8202f62b3448caec0d49124fe72cbc270a68f09216a159cb930bd0f09c4f2c5d3634598680d492ce3cd044904d54b1175d978d113c11fc420aa9a8b37f1126c4bcb30d315f9)))
(br 58
(br 226
(k 7 12 0x11e5327989e61dc781f622c3cc1f2a617c7e78e643d7014db1300fdb124bdecbfc8f2717cb33c05d723c4f31d879882f65fe5ec191e4ebe64588bdf0f30220e0b4f102c8f3b29c5e7b8b0f9230a692190ec65d18fc0724c588853c5e589c653cc1fa687e21110f959)
(k 7 11 0x592584e6a25bb832490fb12477be1960672ef48564053893cc3b8f0960a3061d7396b31e609c0a960ec7fbb43214787ca69964b53896f61088f49410f6824f347ef8114491e92f61f60bb0fb417b230f61700a5e770b5da9a587b8016ef54f61f6712798cb078f4d4f1))
(k 6 10 0x3cd1e03d548f274f30bfd3e45c435e8ee2487d81eca3f227982497859972c111dc2c0f6523104a6190fc4566c4272798430f68bbc1fb274d0ff0fd))))
(br 92
(br 262
(k 6 9 0x588b8c816931e17cbc211f88b38878f33aecaa07f5c1f675f31342208bf8ce82125363f2cfe467334a60beed9ccc531f8090b8f49d5)
(br 252
(k 7 11 0x135cd26b10492f735f1573fc10b49266eaf888be5ece28caae6171a42e5fe03f5545ff1e1a57c0b2a8fb39fc93e1f2784a13171ff43eece7182f622a97b82b25bd0f256284cb73dd2ab38f888252f719c563e17e862bd550acce3e5e215be83f665e2a4498bf49ce5cc27170953ddc0ac96849f0b87ea4730f89e2717394d59)
(k 6 10 0x4987e45fa49ac4b349afa68274997e926b104f26be9a49acd623c89c27b9aaac4bdc935897d363d5644907d8729f49a6ac4599780ff8d4d5f8f17cb113b66be22178a4cb35f2f67)))
(br 82
(br 256
(k 6 8 0x5181fa19554e5cc2929894291c8fc9545c090d4722604bcb172d94878687dc32f41feaa07d9f5fd42f1b2ff2fa0bdf67)
(br 216
(br 74
(k 5 8 0xdda915506bd0df1f70ffdd6719c05150c46f1027965fb465b0f0ae3ee098596cf611090d)
(k 7 12 0x2b7d1125e1813390459c52fe2a8c8652b02f7d08e5d48dd04b9665550d9cb99961c977465b0f0d0aefe3e8ae121a1789f5ec552f196fa057ce3f3bdf7643e6b65511670fd0ac5fa08832fa0ca58b9462a94656e60892c08aebe8bb7d81914898920fd16cbf45b1fb05c16de21e1a0c9ec44a5924325e0862c1f35b116753))
(k 7 11 0x110696f7c0150ce41a589a4835367dd14c5c2b1c99c124377c2e1e2481a9a77090b1cc2e1285d0c1a053be22ce760663c1307a18fa0c9796222ceaa044fa4b170e4b13b02e56931e01e3e796ef1062e45dd95a182602eec97170f0d0aafe3f8feab623f87d9962f107dbe81623d25f42abee185e20fb7f690447d8fb53677b)))
(br 120
(k 5 7 0x5f8faff6e72780fb7b0d4bde4c248b2221fa5314dcec40d64cd2aeeb5f)
(k 7 12 0x23c0933e5f3557df8689e0fd01153730bd897c4b82e6a92378cc781fab34785e27888bf54ea7ae6f819b13f317df42e690befa084443217b1531a6cc3684a70e617b12f85faa7d7590bc2f04cd5242b9a9dc789b6f0dd3658e5a780aef690da90ee1f65500444c4a9f261fa0ae2c321153b117c699fb343))))))))
(br 169
(k 6 8 0x3da480b3fb0ad243695876fc6daf79f204458aded257c15904c5de08812920a1886d2b190ac6dbf3f5058b8328495809490501222414f1f51)
(k 7 10 0x313b83f3b409a825190941f3e658157c3dc65898760b7e32c76060373c6d068ecf86a0d5f04c2b1b0ad3c2b1dc142b3ba7c0856763f660fc6c3b8d40c1a0a094fd41232054141e1bc144a7ea06849d83f1d828ac25124242b190aced3c7c350beddc118d5dc2731d31f8059393ddc6232028c4563f53b1751))))))
(br 151
(br 170
(br 192
(br 82
(br 96
(br 111
(k 7 11 0x2bc360cec48aba5681107019b80483be85c8e0274c3216662601e360b0fad6807aae82d5cdcc424ad8af319995e6337073902a0fb86341bf04c69165b18855754c0f9a8c541fd118dd6610785f41ce70586cc5a4490acb831ebf3846150b0305)
(k 7 12 0xc152eb3c470a8584805ab8a8e59c1df841c7907dc2c540b0905e4be700feabebd88330f70ffda77c2c0c4c738b4a46217ca435326b463162e05a59ad295b1628a51ad82f573b8a81ea51f3988583d9dca4723ba380a11f4c3266176204846296308e17c3be3f966cc11ce6bc47e17d070f))
(br 176
(k 7 10 0xc110cfcc4a608985b256502a073f72345e3ee0b41c3c14059783222ce0662d0b3f702c5a1e56012de2160fc44d1e6e0145e176202f5ecc0c070368e2b454621607abd82518a80a62fa5e69864837d0baffbe5a0c98209031101)
(br 26
(k 7 11 0x8edb0accf5a33e082083cbc40f7d170b40f178b11c25a1b86b42d33d498c1c8905a7e6168cd043c2c423af43ad608a858281143ee860a2a0baa43ee4a31815eba1a7c2c1a894e42d2b170f651241fa970fa5a1e3979)
(br 56
(br 111
(k 7 13 0x92014564c3f60c704723223892b30cf7c2c0c02ccd5c00bc35d073324828962b8d55d0533df12cbf20482e0b0647f4135b1a248bc3fa0a5e212c8a258fa8deb44905064cdf50402ac90c5f902eb8930ca98b86098bff87b5d0fe828573137df01405d703fb5a0541124fdc32fa5a198dc14998dec406e5c0ecc076b80e82197d0143faa90483ea051be0bff95e296711)
(k 6 9 0xb7820382ea411b102ecc7e202c0c1902c0c4c199e42cac02d5c159c540b41d1c05598b7be06028459c240e45d149603897267ee0b96c67194e41d04391925))
(br 111
(br 198
(k 6 11 0xf51fe90c0e670dc1fa9fb99ea82205b04c1533043cc7d56425d1886c137053c26ce099ef80f8f38de2bd0c47c5cc1fb0fbeb90eb425f0b04c16bd19a819a33301cc131372f1)
(k 7 10 0x6e47897460bd1c166601c9631572189611c137df18222088520dd7a382ccc5f9238c1471137b10a4ad05819c107a3978965f90b27f05d68d635040b3990c2f5f93041f1e7065cc868e5a01ce40ca383fa192dc1112f1))
(k 6 10 0x2fd21894471881836568245a165606c3c56c16703923ab8547dce131eb85631048542c3756adb280b2b79))))))
(br 226
(br 90
(br 167
(k 6 9 0x264f503148260f14a38191e928924e725e80a150083c7c4052fe78681e07d6aa4d43d8045f752af11)
(k 7 12 0x1f5a0882817a483fa22463701fd1b1124bd85e7ee08b944908828d56404c12e982621cb040c030d4a46d331613924770f05d8fb7b0bd7c0c2317c3c0f3d0bf245697a498809cbec27d333325776c050acbec099580574bc5eab9820bccc14c12b93eb47c6fc2b998167c192080a57a38aead032f5f150b))
(br 34
(k 7 9 0xc4b716578d42b0904d3e1af3bf877734707266111dc8c27374f07023ce14a3831e79f092229e02026050d005156d36006b42f1e82a7cbe6202af4775685e0ae633c167c0c8bc05410d5f150b)
(k 7 11 0x5e8e4f8b0ee5788a3822bd4f070f21333414540781ed80503770b11c9e2393cd4221496c2393cd41e2c2f07f4440408c54cc927b13c0f048189203157704ee62eaf9785ef89e27d782c012797e807af003c9150b9dd70b70e1822a5b1f15cb985fe270093e7c6727cbf457ab81782077a3980e3d0bd24bec4f93c54060a1741c5d01357b59)))
(br 94
(k 7 11 0x685ac9d6758382c5c172f02e1a2c9d6188380a162e5bda4e8661a125162e0c43c2b068a85978160d89e2ba0e7f02c7f4b77c310c41fb90415822a2e11c12620c8921992435049f23978a859be1c863be1f32d0637a0297a868eb2d3ac342405088a827eb0a9a83df85e0173c09bf13ec49093515e3747278883803310aead03150bb3)
(br 70
(br 210
(k 5 8 0x281ba79fc1c026a0ad643fc05e78020d5969)
(br 238
(k 7 10 0x16a746b8025fa4eb202c932fd3dac87f8020d6909c27188f88272918a7aae45c5b0a83202049d603262d8542f1f70bcfdc63058bc3fa820a009a8279309c57013509c143fc6b8f22e4e088bc5735014f5bf)
(k 7 12 0x9c1a72816d572a78df81fe058685a0ff43cc3ff5c0d4a4971a0b2a407869ca052d63071715f5fa0d41cb4168285df81fe0d00e6a055903ff5c06b1aa413adae52c3519948c45c7b16a0c4e6907b594f34e80b2d0f30ff003cea58cdec039cbb8e5192d17df10337b3b8b8ee16138ae6a052dbfaf7ed)))
(br 238
(br 34
(k 7 12 0x15070084f0e0587fa0202c559da429014c4029885e1fe1821fd0c96ad8c47c40477014b4b6014b4c42402a5b04ee15cbc1a162ae60a4455b0175a05310101402969dc491dc1d156c33290d2160531270164e02af40527015a43fc2b8598205311f11517)
(k 6 9 0x1dc3d425038330f0b0b4042d4fb0bdcaad1aacb482f0121964168fda780227bb80b2b07f404b5cc5cd18dc292709c9e0a43d5fe4297b2fb0324e3fa2f26b3))
(br 34
(k 6 8 0xce0a82c151480ef85b0937c9e1c9b0ab48012904b63df2285a02b6057063d1387f906271f11517)
(k 7 12 0x16f62d6b825cebb8c6f62e968b8fcc27bb8bc4b9d03fa9646a4bd80a1b8082cb77c095e8bfc35670af1112ebf41c162d036b8520701e7e43b9465a0eba258447f45c5e80f1f69ed720d3a7b173d1dc22258b8820cd75ec1fd1107f4b42901978082c2384993ca4687f4146e1ed747b093507f4441fd02bbc4f092d07df0f7)))))))
(br 182
(br 82
(br 102
(br 226
(k 6 10 0x50b6a8340d3f301c6e0b3da980141cbedec08d74142d65040694cdc2f005595fb410b8b0055fb1120f05650b21)
(br 246
(k 6 8 0x7cb54e10faac807058786e02ca3b82c6a879d8235d8fa8cc24fc414b043cad1d824fc402d8d82a6d5051f918daa34c2dab7607e8ae05d7590d)
(k 7 11 0x119c68e3b88c863c2dd503e21fb006f409bdb7880306aa2a583a6631fc7f20f90bd7016632fbb5303ea9617d87d4471622da6462aa2c7d405b1bf8798fe1043c9e71a7f23b8b4550bcee1f2471e02aec0496f185f6208285ac86996aa9062ebbd50fb)))
(br 88
(k 5 9 0xb07a18870607e81e7307e81fadf6b28f0cf550f4347035290f0d)
(br 228
(br 96
(k 6 10 0x15048988b039481656ada799a60bec6525f761e2b805096ff02c1ba92241e05bc80b537e029e405a95d014573109c30627f711c7dd5d1256814055d0f6301)
(br 123
(k 6 11 0x63430555e73e3f101ec6096516c462d87bc80883924e61207b18fc402c3d8c12ca02d24a70f790fd2f4db24de4095e8aa483f6a903f60aad090783)
(br 99
(k 7 11 0x23c1f107d9697edf660b28fc46f1116920703f7120483acc7aee8010c83c1839cd5c8ee3b8178cf6cff8f2ec010fd072eeaadf60383f4053daa96b984a0a8084aae492a41c2ade878b80f0f60e0b2fba9224550f6343)
(br 111
(br 76
(k 6 11 0xdb985c60f38c14ff4497e8ba2e306fc131f1ea02c0b86058a4bac60982c360d44117864fe4bc43f92f71f9dfe0eb81b5d43)
(k 7 11 0xc616652f304c6823e968c131a08fa5a2e00aca820296b98331c8170cc6865687c5860b01782660fb8667fac60475cafb739826a608faac8ad412c57e422df65fa6083d49337084cc32b788e7571f15ed6b99862eb1a187e8431b0aaf4608a9185d6aab862f22e8aa48a3090783))
(k 4 6 0x4a10c2e1ef218c124aca02ea4125b05)))))
(br 46
(br 96
(k 6 8 0x70a8247d1e4ffa109955ca43914a38788e02de41683f08b6c6260787d4d537310ecad5b3901)
(br 84
(k 5 8 0x3c5b2503b3f10f470366fb0f05741e116d8c4c19ad9c8085b0aa48ad152d8782a3f1072b)
(br 78
(k 6 10 0xa4c3c9caf97b5a00ee8608fa80eb80200c98412b1caf82e8fa80d6b7dac87e60fa9f4608e48cfcc39770f90e4027702d043ee3c25082b2563064c793d9823eb5a37012d)
(k 7 13 0xca560fb98e6a608fa87d338f0e4361f13182cb404058e4039a97e40da0888083f11f16e8020f556b7da38c10fa8082b1bc63d41780ebd69ba5c808c101d7352f17d1045f60448cd6c43915872775f90360222470fb590ac8ed506a5eefa009dc8d410fb8f07d07d5032025f90d51c230fb592d2fd))))
(k 7 9 0x1e02cbcac2f4181b4ff15c4f74041f46c3e4718da7c3ee3c2ac781797883ed543f1048947e565bec1482cbc0b0fb0a57219025c61f63f3592d02202390241f74480831011c8c631f19487ac88903559290f2f17b0d)))))
(br 34
(br 107
(k 6 9 0x14c1582fe247bac0bd72b02c05a982b0424a7fb35a68e1042cae8423bbb0417a38343ca405319e4c102d3844050d01)
(br 97
(k 7 11 0xa72fd398a72fd0ba788023983f50f4e5fe304449ebb2f54eb2538169e31fae1580400c99b801004bc5cc0ee1bbd272f117ad07207f47c4064c019f052d15b7add17e97a490083cbdb11717aaee602cf81edd58805019fcf01f5a2fd03dcc0bb12f50d)
(br 127
(k 6 10 0x29cbb5687879539521e095f568090267d0414ac05968a4120eca69d1c53834dc6083cbf403f4571f12f12d0ae3e2078fa94b98195313ac45eb439aba7c570ba0684cfe18bac6a63d0501)
(k 6 10 0xac0c8bec3e352721c93839ad708085fa1a872ef1e015ccb4390d091820215a02bb0d0f0664e24808ee26549a22e2b5cc2e022f85d1cbb39cbd17ad1a976661a1eae13889c101eb29))))
(br 226
(br 90
(k 7 13 0x17e8b260b8de84697d8d40a534106a867170829cf41bc9ebd81f20d5cec1235904f1534100f0f8edc993e4078f25601430d5c73c9e7af600e46208f5ed640f33da9dea7a81e67b4389e7c29b541791acde8530fcb9a7c05cf0d5f)
(k 7 11 0xa73d86e0b1042507817c2793d7b4302cb6079a986e3ff0fca0c0dc40385fa0338de858eb072e4542f006762ff07a70bf4e203bd230698d4ecbec0a7a01c3cc5e23516c060a82f6b2018bf4e202c428b2303716070f35300e460142c05232fd59d715c1e793546a89b8871bd1c5ed4c231c46a2780c15ed6504059c49e607ca997b8a659bd8b55))
(br 146
(br 70
(k 6 8 0x235e85b2d39bd8a629eb90cbdc2d9687d9c2a10280b2f10799186a6e07c4b416978b9bd8c6a9bd01)
(br 94
(k 7 11 0x86058868e6ab8e78d58f1ab1e11c1e65ea71eb26007d58b209a8440150c7f208e8c3cd4c238f2f1f92f714c0e48cbc566f41c207aa532f70b292458c42a1e1f6709789ca012ba5ee0fb5303ec5e2b2460282dcad5372d)
(k 7 10 0x3d0d7a1ea21d680f435e8fc81807c7978a61e611c6ea6f6e6078ee4a07a9c97a022b4b4862d9c8fc978816b184e5314c5a8e1ed4dc4bec271fd0522ca0bd88e0fe8096b997882d0f310c3e48f16ea8c6c104a981f21ea3c5bca03d8c71791ecb4397753732f793)))
(k 6 9 0x7b00dc40fd0196aec039685babae1380e0fb5f1cc711cce4becbe5e2b27689c5e21fb00d0c16b980103430fd16405ac96af85a279f0ff)))))
(br 92
(br 232
(br 120
(k 6 8 0x39070d42107e52c7d34552f8721b3524caa191f111e5821c8881f72a87f4bc405c49277c5f4d4b2f)
(br 204
(k 5 8 0x2c43eee17d242a805240119292f07cbe7f13c0647c042c192fc81216720e9b4d)
(k 7 11 0xbceee6089dc0c6903de4d625fa04c64064440774a94980239dd2fb981153171f24c731f719ca1f5234d0060b930fc8bf42a87e47c42b03ea220fa978087e8f926b10ae1fa3e1cafa68b19324d543f22fd04c259c9284b2f065ba22023e1f98279b97bac5ff405a580b4b7f12c467f5f9571829905a5c68ef7f114d53d7)))
(br 262
(k 7 10 0x24c696f527c8b84d9f2797f8be07e5047c1f07d5c55112d1ff45f578fd705fa1f5300e0b172a9685fd78f6fb4389a038c84d8f01d05241cf187a6e22ce0f936ce33b34cc5314d04209341e3d2427ab91c03afc84a05808255c55476fb2dd5)
(br 252
(br 256
(k 6 9 0x178c98b82e3f24f1542e0fd68d6bd447998934d5f2ff09a555f09f761a8b9567c00aa8fb7d80f85a68c14b2f03e557d1167)
(k 7 13 0x1f5e83e221d81c4b0b4d0ba8d5d864760e2252cbc9a0c80c550b8aa02df62585e36ce226a3381f0b4d03e5e07c2d357c170182edf617b3d68088380e4b08a480e9b5e258bc0e25b3dd9361ca58aa22fa6a5f60641c258cac44b55113b81caa888aa965e5e2269dcbd18e2409bb838af634d3d042ee2f01d34641081806556fb11e5))
(k 5 8 0x10a1d927563c1bc2803aa5a1a9dc2fc8d7b4be57c296802134d59))))
(br 102
(br 232
(br 94
(k 6 10 0x6d360a62c21690d176ca470b8498f06988028f813bb0d0fb1e8af0bb34b2f04cfe05cd814c2e0b33766a9742d2d3426c846747a31648eaa0d45613431711)
(br 82
(k 7 11 0x2ec2fb3f9942f1621012262b4bc42c6293100f4324c0b7f5714c5cd81b06ea3af28cd51c13178b04c591580a262e01211139cca1b04cee1608a3d5640b2c80997d97dd868022102cdd0c373b8f6b3be69a34bb05bf869dd8687d9765d85a996534005d71f90b73b34b)
(k 7 9 0x4b0f51a8869a2183281e7a5ee63f2aa22ccc6e4f50bd883e221cd85e968335c9c17a1c0139a1a5843470048445349d5391e1ee001374b08a1a6a78886304bc6652108242f0523516663711b193)))
(br 272
(br 177
(k 7 11 0x2a86e16a788f63d9687b8a66997e40a5a1a7be172d0f7ed05a43ac97ba6c981a07b9682705591464fb2d0d5653d4aa170f6a7531685a51bdac80a0f30b68c2d370f70e746169ba6c9c280557f68b202c99162f0a42978d3015055ed5ed057879f696a9882b2aa02eec131712617be2bc2cb40b594d1340b2fb35f)
(br 167
(br 180
(k 7 9 0x9e20f7930b23fa555f0bec6a02c241fd3fb1828f80f7930155e57aaaff682f7930ba6a1642c147c20859be6fb943cd3c41df1abcbdd7d340bbd82676ab926028fc193ec1b59091d86a09c5cbec17e5af85)
(k 7 11 0x1486bce2cbf85985713b02b1e53388565f1985814cfe97daca49ca8702d6465041b8c809af1b9d81a051a8054d03ddcdd2401426431f0157d36ec8402a4aec590921621410920bb259a140920afb486992bb09d24778252433b25d86504d4191652485bba78b))
(k 7 11 0x6f255a091d8ee1310ba260f2d683e03c7dd521ea00b042dd1ad37084360a16884c12f0bc492ca0dff8c91b7f5f630ec92210353b24c5abb440d43c0157689d9924d337f0be19808150da2c7361c8560064f96b424aecbc3b5da09da852d5f00f5500a4aec76448332e1de48020047cfe4552fb499fd03676fe6a1c936027f104bb2f633329)))
(br 252
(br 256
(k 7 12 0x5aa76913e45c1685aec69559ff0853a5d9be0e168880b8396c287b8e6174d9301daec84342bf4865d76222f1773a1ff660928f72ca7c85aec0b2c85ff772609f25fe7a8f01cb45d3411022df65e2d555f0225e14802678302cb2419665eb761a420687fdf832d1f)
(br 216
(k 7 12 0x1a814f60c8ecbecdf03849af2fb2bc0d3505118b0d402af4229b260a43c562688d26d787af28194fcd1a3cd463045bfd1e3105850ee11730bd88fe028bdc1c1a154bdc1a22158232609b8c5d357cf47707c071101667af32a6af8ee6a03e9b76110521)
(br 208
(k 7 11 0x1833fa923b4d8761c8dbac440ed168e7a2d071540baedfe147f1f0923b2922c5ab107352fb26c16c282d175dc983892070da349a2f110523c4d3d1cc0102a18078b551b71f62ba3cffc3b83c189cbd27ca7a8bd8834aecaa1d892bbaf17073d15e0f16248c6225f0a044bc118b1f33)
(k 7 10 0x44089243de149d0ec039685a687f8920496a15620882107234d93044292485a353b28445bcc11248ec165f63e0685a088141b66be5987f85a16b7c02c5c287b81dd7a5e757b63279e27cac4168288b112ff0b49e4c2d0768b1117d882d0b05a4e769abe0220b063e2e1d8ee00a1639ed2d070925e3948c3e5a520f48c49af1155))))
(br 248
(br 146
(k 6 9 0x3712615da9633e14be7bb305c0f502e789d433387e82617a98111f94ea1af9e83f21a65eee56f9e8961102464cf0fcaef6af883091f2d)
(br 153
(k 6 9 0xd3d17c3e5ac60c85f4149034f4768bd174d5f002aeb1ef8f9683a6c0b60c009b87e8f83e42accbcb34d5f4b)
(br 167
(k 7 11 0x2cd0a0d542be1fe08a3c21a69e807b91ae934690d8496c983f521104626ff0158cb47c4b37cb4420d43ebe1fe0845a3e07e0c3f28727ae1fcb35f690845a23c840f2d23f7d0a1ee23886c64f3c4d388fcc0cd88333a4287e47d4c5f248639f9198f00ac64f90729abe1f2d17)
(k 6 8 0x71d985d620fd02f11534786e2e8281fb8207e84968f89225b4c444d3d4789f25d60896125b263058d360c9495a051cb05321b4b3f7))))
(br 176
(k 6 10 0x1741f608c2a98bf661faac4320fb599080f1e02c3ec85cf12c7b07142bd930247c077caa5a1352c051a43eaa2147e667d9a5dd97b380841ee5ea6a3e25a3c0705e788667bb9387)
(br 256
(k 7 13 0x23cce16a3cce9ead2478b8072d036cc074780b2d0fd93e43fd34711246e5aaabe1ea9d3a039691e028250a5a5d8b4a47b04283da518de14710fb1f9849012d4b10a09530120e5a221ee01cb51e9b2624813bb530bd5aece0885d76d71ae931e6700a1ee01425bd48507d87e75c13008b96c184b5316aa81f9bb0020b095dc181f71f9d70d1f)
(br 224
(k 7 11 0xa4a6498671f91f3f321bb01c820241e3d24290be011f52bcee5de50aa120a0e5a208371f57b2ec930a20f683e5dc99a41f1fb12457dd82c1a9b0649c387d81617214824dbb24e1c0fa6b39f98491f51b84d6f5052d4b)
(br 58
(k 7 11 0x2582249411041bc189c27044dc3f52d4d1e0157405092d12c17fce9e8b48f33af50e1ee2482205839ed8e783e60047cd5c3e28711e2d052b4ada310c9fe4757010966357ab89c180feef83ec3dc9c5c69a599ce23dbb)
(k 7 11 0x534793e44783576553391eb35d9553d5a43fede93e45e148f14c5aaa1fa588dc963f9040bbb0d10682ce05c1f318a4a0846c195aa302cdc3f77d2d4c4fb036eecc0ba4c7837175820905df2d1f)))))))))
(br 82
(br 252
(br 127
(k 6 9 0xaaa91485a05010a41fa5605eb22fb0045b075a148051fba5fa06c94292b014045c5dab4a41682d7f5705010d)
(br 137
(k 5 7 0x4f80f97290144d4ba2404970f4300b331a80a9c496382c0b0fd0f57)
(br 147
(k 7 12 0x250925e3e8b5621f6143cc7cc6fb002e6172d338ae010da301e2fd1f30654e158ad197dd681d929cb041e52c325e2d0f0e42ed2cbc3dbcc7d258bb16551d97daf8aa0f701e02a322774bf4211d8040f00aa91257dd077ba07c73d543cc60cf9bda18ca0b43d55ba2e2ec4c0233d1af2ad12d5c3c34d424d791e005250df4491247f630fbb2ef1c23c860382779733)
(k 6 9 0x116c98038277011050f30b4720d1359e8c2b8995e0b42c3cc0b21431348605ab84d9c01ae642a30501154b))))
(br 96
(br 113
(k 6 9 0xd98892771669a1306f6686420c524490d819b343d98b0711afab328c2c36166ec6e2e85a68bd2c2105e2c320595f4b2fbb29)
(k 7 11 0x36570a86a028ab39761df841c08838482bc2c12963ee048c8a8982e7fd09aa792050bdf449258525e0fe889343ec292584418ab8a77f44d862761888abbfd82b9b9d8fa222695d2d6c3e83a6c52663f62381be9a3a5892fa238876423a5978474b10a68fb916e70220e2601ce53686291901))
(br 120
(k 5 9 0x59493ebd83b7b29258af051828e525e08307535f4d2ed16269161f7262c9f5547d1911)
(br 84
(k 7 12 0x46ed50462c421089a0e9b1dc77b1269d852331e1dc848b1094a6cbb1b8362399eaa59f982f8d948223b97883be87e810822022a963fac45f7d7186ca536779fc160886eb30ee1fa7e69a423db0df41d4c33c3f10fd2a87a380f2903c1cae1c10a487717ef9f9916210fb055363f86e420f6606ca40f03272ee11077d69)
(br 204
(k 6 10 0x4a91580785a680816720e9b116ca210bdd6fa0786a025fa53b9948376a98a6c1cdecee7ee527603a6c332919)
(br 216
(k 7 11 0x3f12b46a023e223803820889b7884a390224d4ff0523f712020fd02672290d40489a969dd0144b1f5002967e615444011ca5d7896bae60afbae353438b83f22a9cc263e87e4a41ee2ab8cfa221b1f11d60b1763cc9a92148fa01131903ec01098c88811d31162f87d9f4a4bc2fb4dbb530519789a89a4d888fa8085387f68c6a32af9788290f1297d9c892112b0fdd7)
(k 6 10 0xc17fb32949780fbd30c888421a8feb3374b4d010ca074d8462ca30d81d36117d06efe7d4b39084118b2b)))))))
(k 7 13 0x1bbfdb9c863387f850be93c010fd867746a1b7e0ab5d54057428f7333df8071576aa88fd71550c3517b3a78c98550505e6c45cd80d0353ca79324c5cf5166631924220a1dfacdc1c0d034dcc6c4470a75721cd8c764312f002d08690d1c5667115f))))))
(br 182
(br 98
(br 88
(k 5 7 0x65218247417e80eca120863e0e4a9e1299e62fd13e84249f02f26415d0a14ff930b152b)
(br 186
(br 94
(k 6 8 0xba27fae4442501454bcc1158e4071d350bdc6074246a0e9a054b2160daa81f31a84838091fb1d2d087ba710a8092b1c83836311da7)
(br 226
(k 6 11 0x5e2a9207418b92ff3dac80e3a05c543a074f00e831fba731c0e0bf4077b9327c807373dac86a3b1f627c80e3f601d063f7274e9ea1822a9e8327c87ec0502f33028aa7f805155d73bf)
(k 7 10 0x49e30fc492363a0640949e30d8e38eb60140b5d2f03b5d0fea1f185671c71513cb64f90463bbab90e4ec1c0701dca03a987980e1f272807530f30b6e21f23f20247ec9f227cae47e41701d724f9592ff2fd0bc3883849c7c2f615906021d0fc44a2faf94d4f1)))
(br 228
(br 167
(k 7 12 0x720089453aff694f62124370b1f388ee4a104e42577a72fba900a024f03eeb8fa7bb823549cc04e24f2d004d427894465ee3746a5ef3e1aa9d7fb42b9160a112a5dc8b17b80386fa1f9844a9772e91eb8ca1f004cc65ad004ca6a5fa1ddbfc02bb919edcec4330742c492116820d493c0fbc6b251ea2d1f0b2fb4d09)
(br 161
(k 5 7 0x6c8cc962587f42b5d4903b3e0075c0121ee8c47c7b53822a75b0fdcca0b31b1c9)
(k 7 12 0x8ac48f9dc2f71040f8a9187d847da5a3c83ec62a4f23e02064055246b7c84a682357449242b925e4c666008022a31c9016921dc54cc08c555d120ea4ae856710045453afa7c77243ec3ca498c632106e130d525e4c6663244d7424ae982ad02e49883500b2361ae9253fc02ebabbc8ad8863608084f5f0cec433631d4d2f)))
(k 7 10 0x129c8ba2f012d039064041c7df42ef48960414e0ee94117502737d1d174fa2090acf6840e48d81f2de304241496485f3e2a4254ebe3a0f2025e12a9d7ce31f310fb0adc602cac0262168a73741074d))))
(br 82
(br 194
(br 167
(k 7 10 0xf611c3c0f0284c042c1680456014e5dd042b1045a0a478b4cc2c8d6c88f3f33307f4b48d0e5dc8c4b7b2fb0900be9030160247816023e22b842748589819f98034fae45a17a627f63dc0b3741e116482213b)
(br 163
(k 7 12 0xb1e4fcc02cb56ce44480c082a350592d5b1f501e0b310b56cdc3f44b0862a16350aa0ba140982021758cc42d5b0512cc66ea6094dc16d252c395d051ac382125c6896235904c13370c6422d050b00a1aa4b852d54373b03)
(k 7 10 0x4804c40f15ad856a30c434050903c56210c80805a9014244c0c032995ac94397d80204a9a1c0903330050e364826357568240c14541b8083b0f2380a0262005e43b99b18f6762a2a88e0205d480f554682d8c238784d1a0344c2f04373b032f)))
(br 146
(br 167
(br 102
(k 6 9 0x1fee32395c2b858a85728c8f061223aa4749685f08ec3ca957982c85969047cc4c08e0a3f613090b4e60be101)
(k 7 11 0x4f0b4fe4b011485a43026e40485c79c816ab85afa058880816650b51cad23c447b2d017311e2d2f7012b3629e1f466568580a187e87b0ba0a023d928460b105ecbeea473ab68c62168980a28c148c5182be9c8052d194e48ee67485ae600a821611a2ec5d274beeba784a984f732a4e624c253ca6df64387))
(br 163
(k 5 7 0x408640787a84c3c828c6318191c3cbc13774b)
(br 161
(k 6 9 0x94e42b83c92a605ae643370fd0106e824fa96a040c0085cb4014300f0fb431241ea60083cb40ccc4709956813e808920f2d04c7d01414b)
(k 7 10 0x3ca407a380454168298c76063980b1307a1840a582d4c040037a83a30f2a4140f24255c84a154f10cff64f32865794f8f8865790fd011ae2e652a4c65a060a30f1044c0c8c1190404640254d3cad07e8086609feaede2090503150b5d))))
(k 7 9 0x1e4547b00401a9c30700e1e078664b060891c0392361580e2ba188f924f251840521c18239985fa6a52390d0f8715a7e20855e63f113bd00b2fbd04d7e098fcebe48070536cae3f5328773b3f10f1745d10cce340a1108ec20216fb9357432f018303)))
(br 90
(br 226
(br 167
(k 6 9 0x5d2309c6a1b924f5ec0b24a080512bb8d41ab0aa48b6f924d6e1805150343c771dc291187814349c351dc8d5207c203d291092bb84e720e43403350f3b)
(br 164
(k 6 9 0x7a2081f0e079ec68418d00a1a02b0858ec2b0353d61c3b02dbcc8d2e8ec056f34913d43cf4546101e9e61a03c361c0f3d5b)
(br 161
(k 7 9 0x6571ec2f34df4611bbdac8ec3c409bcc2f372916a5e569212a1c3b2700abe06107655c04e00dfbd8197a48615e856f6061e660881fd817b0c4433092c38c24e02ce20d5857ef4817b03c9)
(br 159
(k 7 11 0x562a278046168804c440af8c66e524e078c6622052454f4124dd8c7631849633740af837ad03d7c0a1dc993e6fc0c250ac54810a4340b07cb0938760ec2e2c3191b085f638103c917c0a118a8051587182460642002f2923c98d820faf71a8b570f0e91f28f50ec34059db080a3c95c38ae079d9e8a81e24828723b879d8010f004e58c05c10333)
(k 6 8 0x16a44c1e5bdc8c9e2a568cddc0829a2a5601866561e38765522abc89ed8131e414543b310d)))))
(br 194
(k 7 10 0x7e23b054423c86ec63b5d2f0971a09405548f3be308c4a3b9d83841409f885d630392879438ba0099b18a874bd3c4796e8b6b91307c4142105a410b5d0ec1cac71ad81ce417808947181f843d872b25ec64e15c3a78cf813030fc49e3b150f4811748e624e5681ec63b60819781e473043543408a8c12f02c8c10879d81f180f0b0824e02ea40f84393b075f)
(br 34
(br 186
(k 6 9 0x9e0a6e8f65fe266097fdba830111e2d57cc187805958a815bd01cbdc2fdd418083d3c42baf4140aeea4d7a260625a0d8302b4f515bd0f5f)
(k 7 10 0x22d8e0720c03273f106b1e7603874bd4389c27733f121d0627614f105a630a5e48cc731de584dd1ad491e0d6a54d0e1d9397bcf8c20041f060621c061e9609ca406089d8392705a4e16c18191f1816c181a1c1cbc40f01f123e303a98db830306c612086836222d275f))
(br 94
(k 6 10 0xcf030eccc17a5f180557248625e8b39e061e361e8165a16a982d0fd5016536a96836493d8fb0f4b241046165a1f605a16a60280b7a02e781f4ae826051c81f350d488cb4a93507)
(k 7 11 0x814386c07979dc33c60017f13f91f1046c62048c4af2a66b85b392d275d0efc203ce4ec1ce30e592e3630ec3b1b07b2f9169990f925e5f612f8c3b071fd2f10bab21754cb42ef0bd9c60b7841c1f11aa5a4e3c846c6a6ba5ee0b47f4bc53c40380e5d050d92827330d8462f75d03c760e725486c0e352846a2e81ca90dc297b792f3f91f105d792d27019f)))))
(br 146
(br 167
(br 181
(k 3 4 0x72ee5483c0f3935)
(k 7 12 0x2095a052f8f98bf42110e4412577026069f2f9a8778b36525563b89fea3bd50a08826e3b84e010983c2c8c20978ac5ecbeea4398473e0a930890b235f13c12b99c93f5203770ad0fd7301813251dd3e4c1c91895bb3e4fb3d7e7fd5fa12a4466a120581e4125847a90048c2ca917c62134204c2c270187816f4b401898241e54829a845d4b7f88ba94177e1))
(br 163
(k 6 11 0xecf20535ae60bc161e0103002e72618cbd7cf5020042c4d2f8bcf4c18119026028264d7c248284724b1879e4bc20407127f64f7723492e14d4b)
(br 161
(k 7 11 0x15c92095cd6c8b0bd045a0b5cc3f77e5e81e3f2bfb10ed7c0c2483d7e0a4bec43f4811c4a4ee0796c995a352a4dc1ba0a06c40c3d968f637411e6067c410c4b502beba17b96b027d2a5047d2d4b)
(br 169
(br 153
(k 7 9 0xdc0ed6dfb982304cdc3d40fad03054460bc7e29a0b794bddce4c0a88e4c8110c7e57e060980aadbf2064dcec4392e57aa1054bc067c152048c04c0c62460168454bc2f5487238a9ba4e959232d0dd4f15db5f)
(k 7 12 0x4ce41e063c8f2de238d1afdcc150811501401797f10768cbddce4c148564c71016fc38bc9050240a799664dcc813f81d895279588c4a90141edd19e181ec6463cc0af8132b87572720d5e46365019f))
(k 7 11 0x168283c0fe4b42d7b2f1588033e5f790061e760184a133905214a3818543d8c218164353010e805010ec942587948771283c3f50e2ae60a81639230621e05815f09746130b50f7e4084d7f6208d021e055f03c9)))))
(br 194
(k 7 13 0x36cdb6f309033f10022a09b5c0931ac81919b676028042b04c4a1294d7d4e3a01791ae0601808261987d7240589ab8eb180b03c12c46e01bd9d9782a09627ae11af8182a03118940403164956c5b01e2c93af819df185d1dd045f6462508c4125e1004416512d1c0f213b07)
(br 226
(k 6 9 0x3dae5c94faeb61d01e521d8a83b15d72f08c2303210ec1dab078153b2f1dcb6ab0b5d0be10cacec54a75bc701da7390781eee3b865771d91806737b0907)
(k 7 13 0x1d3db545fe830b25a178b4bfc2d07da7a788608adea1c770a63ece17b004b5cc4794c1f31ea7b0042b7a87015bc83c0a2a5e0a51ddc0f0096b987e2d1014bfd0e065ee104d453148d444152f13c1e5abd5fbf)))))))
(br 176
(br 194
(br 167
(br 102
(br 90
(k 6 8 0x5b0a1f87f0b5f223c5a1e135f01405131d15c05c9e89625d8f83e49c297e745f0fd47cfe60c0f87e9)
(k 7 12 0x10a152263f2be1f80bd743a18896f73bb5d5c5715c7c44c0587e81fa5ea169fa8a6bb060785421014ee8e068143e6198480b52162603f5c1583431f91df060560d0c0a82ab87f8f89f11c9f8fcc5a58b7e3c215ae7e5f22f8fc9b214300a9f11c9fc78df0b2d8f303e860f8766fbe19cfeefa4771ace40f858571fe1051d93))
(k 7 12 0x3705f0a9acc0d74d4d664202b0fd43549f9accfc47008393f16ad873d65501465759c99edc1f828021f834cf7602c043f67373bcce15404cedee2baf3f503c3f0507e0a2b07eaf8901ea7c22616de6058af532d1fae8ff480f8057f1c21216be963b83ee3f70521530ee4307e4a7326095dc0b12f4d52123e1fa015fc160e6bcb40502c0b6609594aa19393f851d))
(br 159
(k 7 12 0xa00888c4017a4441f834143ea08c14851f5e9311f0fcad03d7d8c448784c009463f82391479a7f26a03f57ab84c56340b13e682a580b58b380b1fb3478a6609a87c8461d9a8c75ecde9110318c130b0275e810275e6a7204c2cee319c9985a5d0584aee3ea708fc57af0548c2bc6386960d407667e262a80c15b714ca90313cd051d)
(k 5 7 0x1523e15d8e3e41224c2e0667150af21633f9899a5780b1a42194b)))
(br 146
(br 167
(k 6 9 0x7c3a4b1f8cd0b07ef61fd7888d6cc1d04a3b62015b3d261d5c280a8592d9c8e3e2b45d052381fa3a3e5a02e3b6274aae1400879164b051f357d)
(br 169
(k 5 9 0x19ae903eac75e7e5e02854854b004c407e8e8f63647463d2ab850622d011f2f7d)
(br 198
(k 5 8 0x58988f8523c7c491f9fec4141d9c9480f89d1a580fad2048e010531)
(br 210
(k 7 11 0x3180594e4491f87e22334552c3f7f05031430e449051d1a4432f5b78507286028eaff49625f0f917c1ee0e8d902e8d9e7c1d5f69ab1dc7b3fb0cc0a16029f84f9438263f37f6200a26011d014ca3f8f00556cfff4b38d233946af3ff7a4385152058a8283b311945fe434b0f5f03)
(br 102
(k 5 7 0x26ee12c04e4310935e352bd475a961e1252c4bad5486ff470891acd153f05)
(k 7 12 0x15215133b8260658c9402720570c3f5f53f8fea6579fc7e1f61f8923f113fc78283192804e440859247e0a1242a310f0963f4305cf0025714b899c65431c49f202a1db872be5ea12816ce010745c12c5414470f431fe9124fe3899d2c053f1fc7e11eb81ee20167f46ce1f60ef47021f2f9ab))))))
(br 210
(br 98
(k 7 10 0x1ba6253804028098827d9474020a03ee0ace010c23ee56162a5e0468c00a183e38b4d5984c43bb8805afd889dc2468d78becb4e3a360d8147200a3a0fd5be885dc3f0012f117fb480232d10b1101f7670e9f802127727c3feb393507)
(br 82
(br 167
(k 7 12 0x1dc6c038b09b5f6c9a843ab01d3936227e1a8ee031121063d321042d93515e861da73fbb0cd03238788e03132bc011901888580d3b064740f2598652c230c1466669fcd5986af02c559a829fecbe8353f0fdc28cfc14d47dc4302fa43c25bf82c068fcccacd0526c1666353f037b)
(br 161
(k 7 12 0xb0065c6a1f82f5c0d68c115f034b3755a56806be76078242cab01611973281a0897e978d6902018882809880f0d0ec020661291b63eea9067b2558a55e4732978440418b6dec7f1d889dc240c979dc94af1fb8620619a71d)
(br 159
(k 7 11 0x470d494a35d898313b0fb5a354b0f0743103ee26653e8ea48131d3f19dba098e8ae13014b0501e7d32808026201e134bbb06ad746218c61965108081e0849ad03c042b9ac21051314cc25da180818308fb865610f432395a56878640402b0b3818a1d6865835703150b)
(k 6 8 0xc0f92900c920b1d0020d004160622421a8050b770ec4322c061af73602606ee15e02874e6c81eee1a620fa8d490107e7d778b29c7))))
(br 70
(k 6 11 0x1c41ab8883c703d5ee53d838687f0586a7e0ecf9e0d5c4050d15c0b6381c559eac0ce7f3a014fc373d840b02e0c0682cb8719d0680d09671b0053f0d071d)
(br 94
(k 7 11 0xec3c0b2e024746c7d57838521d8381ddd83f49a89b00aafe90d0e4741c578e8dd38420eabf41602c0c9d1d811b2bc1c445dab80f0dcf188c22b068a807a077cc1cf3b009ceefb3d844b670b08317ff4b381d878e68c189ffa0c7dc36ec0c250542c335f4ca4a722b8364a15051d2f)
(br 214
(br 192
(k 6 10 0x33ef8cf1f837027d331023f71d12e1e6dfcf0500418c0ef9be00d1e7a7a8073f06e040f37dbf0d0072f91de9)
(k 7 12 0x3f330d478167f3110d2c81c72b4960351f7f06362ec1a353f0702cce05e3816bf338d8051a9ec227e0e9e20fc860319cbeec0fd0c1a0e00286672f0341e7ff3fa404c542c0587d77465ad04ccce41302b5e65496682826059701a023b849b64a548044a32d3a7a80a029bd7643f05c795a637e360e69c3902868057d77071d))
(k 6 11 0xd5ec0d0f907b53998026ae21086c7981a6703dd8210d00d9eac1d81cfd2e7d01c5e9715ce63300c142f7d842b4542ccd0500aee3bd383856036bd3fcad291b1c41605971d))))))
(br 226
(br 98
(k 7 12 0xc23098877530370132a98d8e8e90705e20f457d40ea63a073b20e01454bd85f40700fae3e0c40e7e18c0d580b1c8ee009c97d8130b3b88379393300479204fc5414bc08848ca3fa71b05f27e0e3a0162a5e0593f4440700a2a312fe96185)
(br 214
(br 192
(k 7 11 0x8d785e2488c7c82fb74c799f983f21875fd3263bb980f7a5f203b2f2e8ade8290e97b98af336386f3d3ec08d785e118f92980a4cc6e1e2501c15dc050083e16af902d5f31e05ad63e4bcbe60c310447c18c2c762b8e0c63a3baf3e8135697d8af153330db20a165e0283c7d351f5dcc311070f3)
(k 6 10 0xa4bc0e058523e05ae80298858ecbc7d1f80a829fec83f4819898584a7210c543f1313e2a1f898f88feae0a054fc579f81f6fa5eba07ec64a361a8940515071d))
(k 7 10 0x3be9290881815333188c3b1fc0b08758e148373b45b084a3a3614821c39a83852075f01a0e1f20690c384641d4c1481d0c07530f91f00ea63a0e41c0fc1f64d41b0e41ddc8733c314f5272f617d)))
(k 7 12 0x25802620a802620ffab002111514c5a06c050cc47c2482cbea0e44c0a014b1f8ce397f0143e02cfda946310e57c011f7d2f00457a5a982d016915202099f2a42d010b47f4f0a12e9c1684a9c7c2d5f7d1b1d)))))
(br 180
(br 194
(br 132
(k 7 11 0x3f98c32970920a7f2652c844fb15a0225af15ede6463188c04c0cde6c64baf050042a08ce44c925e118644b0905c7e641408a85ae815a09f82b4110414097711eec6d3026576f341392312cee128036e07e8d1e5f1339af1523e028a81f572a6dc0fdb958051f13090b07)
(br 102
(br 167
(br 82
(k 7 10 0x2a160a15f0b06861a8160d048289816662be15be6c87d50a1fac797c80523d51dc05b18167fbe578055d23d50f302cee0517c6a0513594f10e4059fa8165f5d0503c0a8602d1c3f5068257a2f50513e9)
(k 6 10 0x7e40987e43e6a1a95780a39235f2a405573447e403cac3f5051f38327c813a92b84e1f95f27c8051f32b40a5fbf83851711c0f2b0fcdee1bdd5c8c7672384dee463f10593))
(k 6 8 0x182212e80b1f05e028baf87d758c5783216ba0c978163b37c3704dbcd6459e91f015321917e34b))
(br 92
(k 7 13 0x4bd34080e9e20b817014f10f32c9021bd489602ffa4d8aa24e14359f172a5ff41f945d4d8aa4c957a52cef094e42aab4390faf64c7d46a3301666bf224c5f94041d5c1786bc6962a83e93170747)
(k 7 12 0x960083db954a10aa0a33012d85d630152cc40b9b1743b059758d360170a535d02c7fdf2645cb3c69600abe721880849578fa83eabf2a702c14fd405c280087954154d744b0042c05a3a9ce42187ddbe4708be45cb27ee55056f307e91f))))
(br 186
(br 132
(br 94
(br 216
(k 6 11 0xe308c25eaa48d8238fb19e04a5fede72608d553e63ec3799197bea872a106b8c47be6781297fb79c993e406cadbcc391f5034143cc1f5dfed07)
(k 7 12 0x931a59e7fe7d056823b3e82e14188e41c979fd1931ce8123f0dd8c93be014fd4251b04109094e63ec7e7da2bc1d2ec61c84a36460482609c7d87b9536e93aa09296360d92433c61287ea8b258485616069c89f227ccf98727ea3506828380598f7c0531ea82fc8c656de68231d789e251f5ed072a41f5d5495d0f3))
(k 7 13 0x3fed06c8c324a278d404128d8120eaa13c06fcad026e37e0dc6c548faab46a0eaa0bea01d53b37c09d54f0054f12d78ba6ec60d402eadfa8c1c02eaadc848c2519932f71be0c52c055f5d5490c97419918bea4b491b2749ded29c1a388bfc050d9ff0f72b4a905bf1b3aaed09402713b93d4e1eebf93274711dc943dd7e2e1242359df20c0193d5b70785))
(k 7 13 0x6f811ef97cc289ebe02eae05d2602221ee01c9417c980aaa7882983cfb53b265686e235903411ef879823ed59015420d0152c2216be0035b0600a1e6de2835f1700e4615e0e1e7e22f93bf18c1fb35008360708e36070f01c070f3055f5500e85170a41197c8385247ba746f30f3075f00e1e0104485214be45f0f307df930042f98500e13835f17bf0070f35f554f303))
(br 146
(br 206
(k 5 7 0x6301f031101f46005241e6296363947f2e90197b8c61b2586303311f5d)
(k 7 11 0xbc4d55fa91d81a58390334cf65f5292583a0500efec037b03a47aac6ba023390133409334e48c96e4028bdcbea7d20ee0c05730460a3f6048e5521c8087e8726ab46a414b948e3e61e0e48c157c0c1c12c746c1dc3d55a3bb98eed63a015a6fc1c0652c6c990c85292ba0cc9456849cc044701495a4014050c3e20120a3556e181f59de153e9071f7d))
(br 218
(br 98
(br 192
(k 7 10 0x1d5f062930b3202a0c0242988c600a49ad2c6cbf0f880a0ccbfee465298f8cf82a255f0ac05010ac4a3f24f0760e141983d67c1c92af85f2ff094bf67b3ff0760e1684074233e3e642d197c9e6b3507)
(k 7 12 0xec053f102e8bec1cac0abe3f22483b930167c1e0da4028dd244b1b2e8ee050fc838924b2e92600b7d8411f301eb5f422480b3e178fb0c4bde0c1f561474215278c1f91b0940767c1d9335198084a3f24f07b9))
(br 34
(k 7 12 0x1cb2de25480e9e67fe4f91c62111258011f31ffab40a0e0975a331b0380fab0a078ae051f8edafc180e03c280e0f33b01f3070f3f1931e41b0580583508193e6a263a0144ff3ff17e0c0c1b00a624b5d270314b1b0c432548ee141c034f89207855d0161)
(br 18
(k 7 12 0x1c60fc7dc1c25f180f1f707af701c3a0281e06271f71276d741f881a7c82293174dc6a1fe80ebac213926af720165c7457062ba0941eae0507615c817f82cb8ed7bcf89703928011b0381806128eea818a58d832495d0fc7607826053799f68dbfc3bd900b06620ec30a03862014941e0ec20143c6f11ffb3c0f02de8fc893bd0581e764e0606a0e97251d5f)
(k 7 11 0x74a5822eab83a30a99be6cf1004bfc3e207060e94d3c2fb2e939265f909ee4258d80a3f0c839758402cb8ecf80e5f9014056dc189c0c05ae81e3b1883b082506b4a5c757c0706c0e0601c0f541b23e41c534f1092ba578dfed97b074f36185))))
(k 6 8 0x117ea49af7c176f87e6e431ae88bb521e9106d20725fed2be10873c66900ad21f19fb512449833345f33a0e78c311bb5851d)))))
(br 158
(br 186
(br 90
(k 7 10 0x4337ca65fe9e606b9014db1a8989a4a3a0c3db3a30ae43a1ee20e74292ebd984350a8edf89b070271f72098144a3a9a9e20ffd2617c1829a7997fafc3f29a0604efd841b1b62616108cc4d5d051d5f)
(br 58
(k 7 13 0x35cd70e87b8e6ab02d361a83818bac21a8edf8c203bd06a3a039b63abaf600e07ae028053f1031d4d06a3a05f3ae066d8d476fc038180a02818ea697b93ad7014975ec070f3cf43ab5c86a83c789d0f3175ed0c3ff4e91e4383df01c23ae060184410c4c03055ddb04f5d05351db10862a21a3843cf6b9ae03826233b7e4d0307e2254d0254d5ddb0ba0305351d5f)
(k 6 11 0x1d076fc7106b3c0d1d0d476ab3987780e165fe0cf6e0c61cf9d030135ddb1dbf0343f9cf07caac0883b08220d1db35f)))
(k 7 11 0x22810c80e0a354983e40881e3c4f347af81f680f9cf01abe061780a9b004a50441408523b838c80e671e004ec1086404a43bebba5560e1a004c4ab07431fb300c153b2a4022518c3c770ac3cec1c770630a0ecf97c3dc77bf5d01b0a5f1dc649f4297c110a5dc641c3500435153b1162977094ee0f3b071fb361))
(br 186
(br 192
(k 6 8 0xd431370de143102cbec25bd06af9d852409a90a206c4d417c68457cbec60de9da81850d41abe3ea320a85f171ad78dcaf775d)
(k 7 13 0x715f82a3133af8073500e863f203af8b846058141d3726183ba1a0ff0e7058099ce20687be7c285229c85a2069483af93645948223529d7d0a08df83bb390f3ec41e4c9b3741c074f12f9265f338be4bd6deac2c85e14a7930de2be0fd358136bb59a483171f91c4675f06a232620d7c5e7402af86df8321a8bc050d5fb303))
(br 98
(k 6 11 0xd7b30708603a7c2d597a8422bcd885013126c6210fa4fa0e87b10860e03507015da18354183b3b4a1ecc7c1a8bd4f602d24620086a27889c838fc285e21c1cd6cc35ed61)
(br 90
(br 226
(k 7 11 0xc83be876f601d643e403e382660208d5c773ea4a1c02974c1191da4c28015d02c6415879d8f88a80d870393f7099865f40e4af5e633318c64370a9dc283b080f06c38329b0cca40c822765f605e900501490043c0fdc6404a431998ec7d190761851f)
(k 7 11 0x10e4389c11498149b359f0e20d1394af87b8825f0f91065f7101cbeb201cfc40881cfc60c8f2720e141313af87b88317ba799261f93dac86b9341c7df81819948167b150d064766a2f93e07c2bac13030701e6601f26e260119290f70cc27930a405035f15c0f0a04c1c13009498208858ab7980d857dbf61))
(br 82
(br 102
(k 6 11 0x3ea40f5d86c239b94d6882af35f01cd464051a816490f908376b2424d85b83084354e014301f5a5f1b3b26c2d87804a445a3847053f0733)
(br 88
(k 5 8 0x3c2d87a1833128666307c9041d9dac3501c3ee0a2da8c5ee90ec3307610f0d)
(k 7 10 0x4a0f54804b2238040f1c82a0306c2117460c80948ae331a9d2820ece0384f107983e78620700bd27bbb67c18a70d4041f750c0700e0a2a01c1424198ee8c1499ad946415f37c213dddf4878322f55832c227f81f3c813f887a404342fa94902c62045f252663b0ecf7d2008c40b150044f2f8d40f2fb153b00f473b14998771b9c82c3901e8eee663b076185)))
(k 7 12 0xd435211dc5e351901ccc351b81a321799d586e3539ccc32c229c290f51a8c84e0f51a95a354f33b1fc077b330be7a40c4bc5f6371948e6a76068d4640ef7d1ccd86140ce34621983d580dcf619f00ee2e926c3307ab0a40735178de20f8e787607830d030ec071dba4d43b2f615f))))))))))
(br 163
(br 115
(br 82
(br 170
(k 6 10 0xe3b22c983a0fd0f07213ba07e720e1d95d42993b8e829e425c15fdc2903c9982321e41236c10320e721fa01582d260c58e774042f1499c050db04040bcefce7e8b4755)
(br 182
(br 194
(k 6 10 0x1122f51579c7210caa5ea064fccce81e713ce4fe43920402398f1a6094f00564b44f0e40477dd430fd18c633700233120ebbace25803262aaf82bbae62fd0915a980a03a78ce815587)
(k 7 12 0x67bb4391a1c93f436321d58cac198913cce12219e411169128667011e4bd038c8751989158ea1c83854253c3f46098c6400bc866243ab195802671d4391101ddd3c254c7902886351792619114f875119d1e03c58c1198155))
(br 180
(k 7 12 0x6d05c860244700f2612371a13233011c84918759f915812791b0ebd61c99808cce866359fb86b2b4127e856d90704fd011c8491ef80f048d863322583a360e808cdaa88020096400a8a185db400c489e4c8084a5872350ac12a23a832720205074d)
(k 6 11 0x8713e14430040ace258767be903286db0a00aced70e278065ecc0e5123cb7db988901d75907619018f014724ba24050c0fcdc14c1016751c7))))
(br 98
(k 7 11 0x8533b5c554fd29da5a17cf401cf75cbd40e4f454552f11a67e96ac4d0f64c4d1e96dc86721f6acc211d5bcc0a3705d3c443852f9e844c28082e565ada05d6dd6b9039ed26ac825133e75ae4595f3f92ec21c48253c4750e42456be7a0bb449e2b0ac55679f8745)
(br 146
(br 182
(k 6 10 0xbd43c9877bd0fc877bd269023bc58fca88c64d03cea5e40bbc9b98a6029345ee7a0e88e9e30e271705cca4fd05ef63aa6808cacf3e18d94752ec481342815f)
(br 170
(k 6 10 0x624986a5ee008bc520bcfe3e40c8fddd7cc053ba3ce8e8be1b18b042f23bbdc8b2770b223160a57ccbd0caca0811772f51)
(k 7 12 0x193b8ec771ddad9c5f170691d371561d4ffb59721d692f103a7f20f47414e9149760caeec7be3a6e198dc2e0dc7475b905356b91dc74f4389bf4b4a7883a1bb983bc59b8f883aa61cee4771d692f19304f5633dc81243824b5377b1d9fa5)))
(br 90
(br 194
(k 7 11 0x390c8ac310c86256a61ce62ea3ac1cb47795270ba5ebace41c3cba80382620ae4e724ba78a8f8a887239dd4c40772ae62bae9c8392ee4270ad06274f107256534385a4f3e0e4a656870ecee4ea20a8c57d14210cc9751016d)
(br 18
(br 202
(k 7 12 0x1c43a1d638b1da827eb11d8f56943b8384b0088564e2538fd20476b13eaad6940083802538e078ee0e6098cade839349589c960e49d32460fc9c560e13a640e15bac66320cbad67b49907466d42308f4c3f60f5ca9682f9eac87419198f43d651d63d752b2d6d)
(k 7 13 0xd736e38e7971383f293a83a721d4e764759906e5207464e46d0641f646d99af79f0723abe6aae614b41d3683a1ab6a983a6de71b4e40e41c323b0a194f2dabe7a24d3f72073269f2d1d95))
(k 7 10 0xe27fe09d2fa4db8e5ad2819b50831b2bdf2d0e936a19aeb38e1b8644f6ac283a6d970a2524b272ded0d37596a885b7213cb476546d0741c9bb697b83a0c9783aee0e8e25e773ff169b5441d853d)))
(br 74
(br 210
(k 7 12 0x368cdc1315c81e6d1599f440c83e444ee0eaf865856d0d4ab3447103e50f76754694310ae86db8e27c740e9f83e4b2a32a3612ce42a0670a7ada4a84795771d050a4120506232368de084307390319d55d2ba82f9519ce243dd0da36758385072222f9f01)
(br 18
(k 7 11 0x368671380dc80233028e8051d0cc0a676d850471c828eaf91e59166f4312f16c72ee038a4565a670b602e2077210cb69e8d5e91de749d6ba50ee36028e664325a3aa25c802330286605850167c743bdc8d1cf2d948c4032ef1f3a2d1d5195)
(k 7 10 0x3a404ce00b88012f36ace38c10674c39609983a120269856660a272d0ce712c8b5442db90841f62d00a5a004b60d7cc2f591d950747fe3507400dca78c98da028ec28712f3b87f10da19c71c0c8e84286da01901239d2d513d)))
(br 170
(br 58
(k 7 11 0x539d65aa2b90eb2d511dee41c0e59efe3d2904e7271151dd6d143ba78774f5f30565ab23a0465aa21dc2d291dc73d6a2b90700a179dd45cc4f0125ab21691cf8e87b8e2b904e72b9074d)
(k 7 14 0x6a0e83933732f109a1fa038c5677a268721ee1883b84af88143dc0288d9a985a2b87e459bd0f70c5343f42d0b43dc774d277303cdd09cf510525a18a6acc591687c44e8a11cb36603a6dcaf801015de2439090122219b30720e310e6e5340b4dd7c40f00464d42f5457c41d350f70c5729a1fa0294f512d05a1ee4dd7279f))
(br 194
(k 6 9 0x52805510aae42656d45725a960e4a25a2385aa2ab05072a21397a8ea39eb0e6e4041cb910ce2a71e5721f96eb9ad855142b338cebe172ce2b96d0cf4432d6b6d)
(k 7 10 0x19e87538070ffca545721d021052f70323aa2dad62745ea716a88678a978b2cf2d450b6e5ccb916433676d0ae3f6b1d1b61432b680db29c8eaf8e614aee0e1d9d13ef4236f968655f064395f1d6d510f7))))))))
(br 133
(br 182
(br 186
(k 7 12 0x1765500400df91e2c5338dd8daaa3ea2389f0e2db291eab0fc8182805010783f1178082d014f5bc48390f8705a00b68fa84f4733094f19313d0e0151c0204a780c0f018bdf88e03368e219115551054050b818241705ced344d01753476d02445544099e243909b75f)
(br 179
(k 7 12 0x29c05944f895cc9833012aa547c53ae417510f808263103d1c2427ad8c624fe40a8454e0216afe5436844055433a38ce168b6ff6088592c0624168081e8ea7651f0fd02e6857ec047c0548c1991a6a547c154f00556245525694254c0f07d9e1c2e5444d174a912331440f8393568f808334ac484b89135503)
(br 207
(k 7 13 0xda1e0303c010fd13c02a611c3cea44802677511c3c3f4012797dbaa6120693d5260a82c3810878682a0a0d9122202063ea211e240218cb2da770f00425540f808b72788c3e023e2008012327aa8ce011f5317d26278047c751f108d07d8f9989e4991a8a98484f5c9982a0b0e00d150518c047c33017bd150ccba630f0523034d)
(k 7 13 0x762f572a2020081400c1a882620d4405345d2a52867162fc0aa82ccac5a0402b422e0b0511a8f512687ec02a68980968f82a14466025a2554694952a8a2b21891c596f0208c0424cb44944888082a9e04c6c11010553efd5b61442d729128e66029a3e008c42a0b4047e54a50be0619a69dd2c4f8b555309))))
(br 177
(br 180
(k 6 10 0x240f454ad0251267460201873593d052303110a897c245f02944f5240b23ea30a00426468fa88485109004630a42a49e8d84293fb47d40a82a1e602a30042e62a25f19)
(br 174
(k 5 8 0x1b3d0c82f708c36a27a0a8c819178d580ebe68c2f106436175131)
(k 7 11 0x3fb198ca0a18e4c65052f70c60b0a17b866110ca02de70a1e60fa8ca0a1e64c65052f708c3ea3282c2d18151551c3cb9130ce034ff3282af801515b851079a8c0400a89d8f801510048d24d98fadc2432d983623517f03f0aed03f5a5fb306202a232032c2d18281abeda11c2c1517624ca0b560a801152d8c5a41517513dc7)))
(br 147
(k 7 10 0x1ea789552aa8c7514b823513d210f3382d3ca89541e47d732a2e4a32a5b0a1d631dfda88cc24a38a2ad23c39503126bf2d07ecc08d2a885e1254c86222d959715457a947d416a3b94669e3260b47d4670a0ba5e44eab188c2d49513d01)
(br 187
(br 102
(k 7 11 0x261f0d05a1e6312945b461e90826478855f7d40413358b21687981e74626a5c7a4206e3c1b21df50852efe03260b42d4a91233ca528b431955101ad0aba20d33af800909e8424bc7d28021fb7f8478bd903feb07c4c5d7c52a98f486540d925447a1654451950f70262e011241e659511f2d05)
(k 7 11 0x33a9c19144b428968798320f414a25b46020369c05c4d45c405a3f2b2e5b8323eade503e179706c794901a3fba12a202620f71c1f5cca8032e2244aa0cb88295169779406b41f5387226be12a129e108997a3d0badfe0cc7c4821490fe3282278fe42bb2e02a2254058047cb4ff12558a246870a28f127a28d1e7f17504492101970515))
(br 127
(k 7 12 0x15617a9465174aa880bcbc42151a56b07c340c1b2a8211ba74712a3e3685d6e0c8ff283d9507cb47f0cb4e82234bcd331a9d04bc446bf904411fe519ad0077e31aac696d8504d2d090189b2e3e664b83d63409fa90231b0c81735fba1134954116a492a97048f62ca516836afd234bc82335a0b40c4126cb81f4d1684998ca349e83e120f82f191797dd5101)
(br 180
(k 7 10 0xa2173c9d81f471b0f01e8e0163e9a3d030515ccd46f5974760c815332341046de61f2b40abea0f90c2ea21e6268bc4891e8288e233f9981fb690f83e8617517525c3d3fb25c542b999120bd60660d0bd20cc0a3e3d7f3ac233fb51a301)
(k 6 11 0x1fe2440808a276121d82aa30119c70be0a31a88020d944512ff471b25f0502a0a8e014325c5f170d0066947673300400c997b9730a23a14ccbe29d6ca31500147596f751193d)))))))
(br 121
(br 127
(br 99
(k 6 10 0x9fe0703ee2a03f39981fad00a187e26154244e2ac9c8bce43751d413fe0ccc862a248067e265e0fc0ca50183dc1155270a34a3581817aa1c7ecd69fe4b87e9ff4742121fa81169a3011b)
(br 102
(k 7 12 0x2a0aabd246ca1854ad493b0541f7131d626ad493f087568a95a0ee733056a8d0834c71f0f15b422b4968ac71f15431d68b449f89858c6059d82d4b0242e0c0fa1c3e696c32958c2d3b4309cc83f2eaf92a3e0ba04eb0bd900d591e8163f8e108fe54631da28886dd68b801091d8fc450f995ab6092126be70680f3fc1d68798094559511f2d1b)
(br 111
(k 7 11 0xbe94850b87cb475ad07c5d956301e3e24ab48eafe07cb52b0a760fbab40767cb551a518e55a42a87d0c0fc48dd6dc17a87aa8d5d94dc16b682331d2842da550bc1a2d17513d02eea254e63e39b48bd6787d7c45d5c1107cb46e5c17ad680da514c7a8a4f89a511f2d750b44e87ec2ccaaeb79907cda1142c42225b92a511f2d1b09)
(br 123
(k 7 12 0x2da255a1682fac20f384d288f9695a150485d081f7152843c5c0bc085bb287545179f0662ea34a1687abb529fd08ca12b3e1da8d2a845e7c5fdc0f51eebb7d701f66b743c71042d1d53ed3450dd084aa2cf8e66906c5d469564ad3c8432f690f89c1f096b)
(k 6 9 0x1123d0b1a42e1ea18fb83d17ba83d0b63a114a7e52a1816aeca1e0ba3f3d0b08d2e5e2a2842c4a85821a54ad0b48a11b4a8f811a0a842d9495092952d1feb09)))))
(br 155
(br 152
(k 7 12 0x6721f6db81f41510563710e17b43b04876009cc247d443b0082401b70035e3b0041303091f4d2d0161224d788e31d18472f73710c430353adc63a311cde140b0d51c03655f4b0dc51136b6bcb72dd0ab251092d214be0b0be068e013b3d)
(br 177
(k 6 9 0x35bf6882088b8a32fc28dc7d444f18756227a0e83a5104cfc89e940307407da00d0837010a86e061e8020600d3456b6bc150fc40b02d347c0c241b8090427033b2d)
(br 187
(k 6 12 0x122b5e7507650848a859463725c0b47cce42d02cdd740c24818265d15adaf15e415d6328cec16818480916810ec6a3a25c056c204364e76ad04818c63b1547)
(k 7 13 0x2dc37950f5fc951d475a106b4942331f512d012fc409ded85f3b5b968a8650115dd49501f5701513b350395d2d12504288f8032d5d1b872922481ab292a5aae130305d24a8968fe184853a887404a88f96ba8494103d014112604354ec61e84f1ee7a82b3e2c93c512d01410512d9fd813b07))))
(br 129
(br 170
(br 182
(k 6 8 0x9c06018f43fc1d8a8491116ad879492b28c3a1509bf16c3c958a30b0a84a982be1af88092d0b031f)
(k 7 11 0x1ff391c9a2b28c25442bc7eae2e09ad8185715f0c2409082bf24e7e1dad820939f9ba27cafd63e25197a848a87e1581612a23e0ae3ee120cc54ec132b57cc2d4717cc8e1e6099348211593f03070263e04466123b2b4ad11209f8380e1307e6bb61f82455243f05b5e020fcf45407c1cb4eb1509571d))
(br 186
(br 94
(k 6 9 0x3507096b2d5491d013690fd839249a06168e6bd1703b158a876bd03174d056dd1415258d2b72d6d)
(br 202
(k 6 8 0x1b5cd4e4f10e0636b982a874fbf13ce61ee2581c07a5274b403ec8d3a5adad2168157308a1b4b7e07fd60e1d0f717)
(k 7 12 0xb44496061d368923aa29fd8da0e8b8cb6e04818020d46c6915093c9d57c48c2d85a2a8a9e114daf2752f1142d6d1b5ac4e09ea62aab0ae123b031ac743516b6df83297f8863f28a258d6432d6db70d5a54505a4607c9db6a697b8121d84496248b20e5a06355b26af6839aa923a00e6a7e34a3811af8965a56e5a53946d121b483a37b73b6d85)))
(br 174
(k 6 9 0x10e3a229a4bc40d8ecf956af077346a01c767c0ecfdbd98032320c07032f7027152da2cfa680e03b380c0e8d87e23076905745038a8d607031751)
(br 180
(k 7 11 0x8a229b8021210a7e039d8181d3b4284283b2848491d229b4dedfb40d0740703bf07407030f703a36768384e8a2e057d60949024090b07007095301a28f8031b04eec9d88d3ec1c45170fbfa880604816063e04db82b04a98792d8b938adaf0481a28134509d252c00c4f0a76214fe06273f0560b1f09074d)
(k 7 10 0x960770a0636dbf68428eda41a8fe0423c39d8f8381f01c28dd2ecc164ec44054fcec1c474b12d0a258af0a120388e966e3e1d8760e0349c07374b175102425a7887d3f0e459ddb2024dc3787b7ed09c038f50684e87bd0242b044254d0e098570b0d031f510cd1e3a9fdc8f021d809c3494b4d45)))))
(br 149
(br 167
(k 6 9 0x6e8e1a9f80276088027a08c586e9f123c0a28159f86a7e33a0d7ac8e94759a4ac0136c285c450056eda1582be9df0b8fa6886690b8010907ee1fb5f90042cac7d441d2182351013d2d)
(br 152
(k 7 11 0x1430428b53670a6429a3e00a1edd146716ece3f2338869f7016b06a460097a78801735394e07db4c05a54475b3af86b01338ae5b69006dcccf4075da7a691447e848615c5fa432eb58463fb3d1ac232ff08dda6b732183a493d690bc47385b71be9a511f012d)
(k 7 12 0x4fdb843cfdba2815c18695995cf85668a3b1bfb889450699f895f50cd12c6fe22a87c3d43c285fcfc502eb02dd7122dc85026a07e0c2d03fd6633322f39029e8e120bd142aadcd4b72897d286e4576804ad5247d446b34adcf4b4040f4b51c125447a5a020b43707d4e24513d01455b)))
(br 153
(br 107
(br 186
(k 7 11 0x22b644c3f0714a41618494b5e46089dd8c3688b86262389e0309230241c77632f70224e47a8c1a2d1d558075b9ce8db614171b5a42f45d140dc701ae6db7e36d985e7736aaa880e116f4036d204064d0d9f70bc1a6d2f52f41aa15d5f)
(br 180
(k 6 8 0x4a8b342b01adc850fa806ba3e9a1446ff4d0903ea24d3f0704609c3138065f0b8814d1f53450123f0705d031f4595)
(br 174
(k 5 9 0x9a8a01bb8f277063032319a684696268ae7b2311a112ad2170d)
(k 7 12 0x18c228102e1f51599dc299a10dd8ec3f0795255021d8ac4d2ea2d0386364231a03d4c63e95045457463048cd35fc0c11a3457569e574674084bf89f10307d9c6ca6c0e1c383c979de54ad3c89fa16d0cf421701bbaa8122b4f25f2a0f3865e1740c45447c08ebcc642049982e0ac5d7c7919d1e81091fd94d5345))))
(br 102
(k 7 11 0x3e6868e09a5763450102409472b4041c3b1995ba22558d5c3b07c0f8f9a1b445d57630115ac616c7ccfc761f123ac241e80e8a221e87cb51c2d0f407451688808d9121f3115b2b605ea6e4577631dc777383517d61203a24ee0b54a57893bafa92a4a8f86809378b3f13)
(br 152
(k 6 7 0x2d3fc483e5621904aa7a0f6cc47a100f448fa2b38496e1f1fc0953450ac695b89a3e125a068074365046d2b72d3d01)
(k 7 10 0x11c1a318092a20a048eee0d090acc63180851005029a8a22ca8068fd90404b4247c0f83fd64a86c482d33470d85a40868987a10e25dc5e1e9643b234103d0741409697e550b8f5143c740b51cf4452b01a7e6305a8e960ba29388956b192c3703cac26b1a985a513d45015b))))
(br 99
(k 7 12 0x14a06072588909819ce52898a9f85a1d2581ec63ee01c9c030990e43a2a18ad69020300d023e4490e018f8a81c6b30ca14080d147c51b49463e5ea8783331240fc083a794a52a88b4da07e041c071fa8113f3f1031b09)
(k 7 10 0x4084f581fb69a82704a2a9493195a56e7a2ace1543fd644878a124a04961266924fcd41fca95a1f8b61624210b48a21650432bd612508a242eb3d151d05a2232a292c8919454975e0d8430e1955c8a2115098481711512ca96c65282a1305426962e528c67a0555c1e89951d3f03)))))))
(br 127
(br 113
(br 146
(k 6 8 0x4b0581e9f8c38b82f950e6528aa56517e5e2174a45f2a1d87ccbe0ecbccd28a685906708ecc686ca8a06174f403348b817a9e9a8ea1f179b8a543ad6501)
(br 90
(br 194
(k 5 6 0x1a43a585721d69d84e069997c57ad0b01b3e4375)
(br 82
(k 4 5 0x197a281b2b01968650d95)
(br 18
(k 6 11 0x3525c325f4a165045f2a2f59e3fd0115d941486eb40c1b2b2d035bda516813918ecb7b40d43546567c0763e21d0d9519e56032d850060afb544b46d3d5f)
(k 7 11 0xe9b4b52b3e00cb52abe254bcda1e8b2565a9396a8843b6879870197a281a55a08424b9d97d296a534280cbd5a9149cb413a051e45ec90eda8a214ac59229389f2065bda6a8352e1a55d0ee60ec28d2575f3d10e1a0ff05e2d014385a568a052822f691d95bf))))
(br 82
(k 7 10 0x3ee1601b2868036b1340b7f0a4dc34844500c024076a3a1a5ab303aca2080c42290d951b12e21b282f1c0b329b5146503676065a0865e6bb58371ecc0cac8bc030c86ca92e56b28765a10cb5d42b0b4d01)
(k 7 11 0x793882253e82162f1d14868292bb99473e0217a8064e7913e1545d18087f8086020d3b2fc73555605ec842069d978012f0f7a50164bdac041b8e0e99e0dc34767c1b0c65e0204aad8e1aa34b66076021d86a88360bd44065c31832634109f654694f45f4f95c35178089c149045e208bf3d44065646e3341178e85213030d9569))))
(br 149
(br 116
(k 5 8 0x516901151a513f72089e40f51fb8ff4041947512d17)
(br 110
(k 5 7 0x49ab75280215e86029ab72d076a50d166a202b73d)
(br 111
(k 7 12 0xe60d5bc28b21d218862ea2288da2f2e7a0ca5eaa2aeccbc417adeccaa5ca6cf85e104d4652f1751a500d4d9f11e814d1f02ea21f3f91343fa68f87e8511705ea240a68fa98f514569583d49f032415f107a8fdd4594090248c8e0248c8e1fa04a75ac23a88bf423d7218add70645c870635c24344beb81666d69a3e0647c436a6867070a3db72d)
(k 4 7 0x1d92e853d5bbc850ac9aedc3e7909))))
(br 153
(br 111
(k 7 10 0x13de642a76328ba4eae04684113f11240f869981fb0f5034ce8419d087c690f868d83f732ae0da018fa9998331f15e846d33461215c86d21ad0435d0818b91e045175c86aa1580e6b030b42d2f5091fad)
(k 6 9 0x6d2249ad4c246c030c63f03db154e20f9ac0c4a9b5a43e0f8d8684898ad4107ec50b9aaa385d06ced3dc331f3076375f111c473b335b1240e0bf3876471bad0327))
(br 109
(br 177
(k 4 6 0x16e022dcb49fe168388e2888a94b72d6b1b)
(br 169
(k 7 10 0xaa035a52aa20182d1b011f03401850047c4d2de141d068ff2802952a83a0d1f51dd1540185204033e008f8aa5bc29033e408014d4a968ff28d2552040d81892025a3ea21ea0cb16b7010823b529588210c6883ca2088808d93f4d44fd0a1691b2b5f)
(k 7 10 0xb4ff4a295a42d35a9a0958d67ff296d49552f582da152a39f857a10b6948428d2833470340d427a00e5aa23e195425671b78104b8ea89e902f6568dff9fa2046ebe2dd56bfd888ad0686b6506525447c1bb2db9695a08a490a513d528ad19492a23eb72d4101)))
(br 161
(k 7 11 0x6e333892a630b4e523bfb844ec0b47cfd44175abcfc6b4110821a6d3d3288f2eae0215a5b0a0b20d5111169d81a691048ab91706e22072a4e0b47c2d1e8651c47df1c8f86ae27e8033e20fa385a960e5b8ec411fca857651f49a70560d275384ba8cab88650ff49d5c3b0fb582e1f970179)
(k 6 9 0x49255c42331832bfb88cdc97055954524042aa4895230f524bede60e20d5744ca9579427388923d012ac89632b5129))))))
(br 113
(br 99
(k 7 11 0x10e2e2b9c2fe149b8f8576d14b587e75d100e1d690b80496915443f951f2047e00e52d2ae0bbae88293f10f48c01968fb58d92a630f4179512aa21eeae1ea549a0e254c6ae0926a29386322f7fc2307450fe54a53691615454ff1d41b3fd3555)
(k 7 9 0x12066d06a7a7507c24742282e3a1a891f707ea52288474bc1908a063d1307e211d890121a270275704a88cdfc4542c2b9a8461f6b02eae07ad6e88351f71f9088d439f8331728c2e06ae4e0b87ce2677929))
(br 119
(br 116
(k 7 12 0xce0a51572e615c5773bf0308e03454d172720d238e6072a0591c574a81aa87301a8857039569026e89c81c1f51ba58473f129318119304775a214af99fabab413e9a8a722355e63ea15d3c573951297917)
(k 6 9 0x1757728710ba88880712b2e0fc4949a88a089261f07eb094f06a8e0540f9e1b86a5e2074a23806470795224120ae16471f318cafa2068aaa02207d601948331176c7dc35ad471b))
(k 7 11 0x9fa2dd64ca07ab628cad385aeb12a1f0747094f0e62a01df83dc01c8d15348f168f5a4571fd879152303303abc98189a0c81c0c0701dfd44b40a8bdcf43fb0548d440a918bd35145cd11b692074700e453307f7e4d5115952739)))))))
(br 145
(br 158
(br 82
(k 7 12 0x6660a006f082c081e760e5d61510060d51c261a36408293c0f03e2c150b007163b1b0521a0881aaccf243b099e5de11ccc171ecc2783a6807cc17a35f30994868caef0a43b0706c4c3403898cc151c39d7cc34260382a1617050395)
(br 90
(br 194
(k 5 8 0xa6a50624f7205a1697b838286613014260e4e27c84f2aa2066d)
(br 34
(k 7 9 0x5238ad189382a0b2a3d1c4c20be75c07bcb897b80a0a8c49c270297cdea88072d0b64c358280705099380a169397b9e84e00a9f2938f52f7033270234a0b06027060a11c1c9e4e75440c136d)
(br 18
(k 7 12 0x4ac2038c38e0941cb423b0c28c213dc9b4f42ff1388ec2b942cac98b9071758414e7e3829615ca16567c13758c271294d88b070671d4bd2bd26c472544c4e521a3089f2e26b9c4075297c84e4f61bd01c3bc752f489515c3c4e521a3e21289ee4185ac4c1f898c2624e07e4df60e23c1e743e60a0601c261a616d51)
(k 7 11 0x1880a02bca7649cd0701a4f00d5c0a0e5ac70a427035c81487c7b585733f2a1482c4f77838619d3f31b4bdcf47113d84318d3bc9e188a49c4fe50fdc320f035cc315d8d6f101c310bfcfe47dc27d12b55ea14b5833295f30f01c31094fe47dc2706bbc3c7c572ae054340d1f10551))))
(br 74
(br 210
(k 7 10 0xc236261842c14e267ae4da028c9056f3bd0c2de483547099020a0e1ac30a1bce252a551c471883547290f0de8614b8928dbbc6101c7dc52a992ac2160a8dade5281c0dcc470fbb746ea301c7cc3415440544a136f4307f9e05098681a2f5719f)
(k 7 11 0x1572432940a43470a505bf030352609bbc0b41c0c16fcbdc311c41c02cea7880ec2778171c1300e9da5051bc3352a380ea50573388522d9844c0183828687b87113778a5038a5610b9d08e610752b982dfa8972611853ec0527c373c149f94cc2a202ade0a71bf0150a9f022bd05015cce20a51c26050d510f795))
(br 58
(br 194
(k 5 6 0xe639dc8b936b9a38238385a160a6b8b413112703)
(k 7 11 0xb6b92b45a525f94403928f22772e60bd4da861b43c4a144a49c308a9b415cd1c20674dee21d59841d3c2d6b8fcc5ee01d1c471307e264e03828262701605a38382b9a1efc1b51dde1e02a1647070523c2f9d727b10301ce6015bf6fed9f1cc9d4713cd1e614f515c8be62317b88f0523c9ec409d733abd510f70395))
(k 5 8 0x1cc3888fd71f19f13c058f09a6f70f31f117ab9a882702b99ce159f61)))))
(br 164
(br 98
(k 6 10 0x2199c05e910cce6487dacc7c32a0d0db61441a199e1c02a7f83f9238ee8676d17af68676d19c7ecda46d072674519db53d433965b6143597a80a82b7a28bb676d933d)
(br 82
(br 210
(k 7 10 0xac20651c728600e6e0a038a5ad9c15048625b0ae8337a30f0d19c860281e87061851c29676b0540a0a51cb6184de8c3c361c0983c0e8673036df6d70644a0587a1c18f26bf4e48191501c24e706e3ee17a8663b83a3470f0d8500a9b01c1b77d1e1d7862014841c0521a1e0921a3370963b050b03)
(k 7 12 0x3df4654dc281486878961c059128e1e7905c1607e68ce02c346206fe0959cf21643c34dc840904c0c6dde01c241ee04a356718434dda40b4d8131f317a9b818612c838c4a31160e6e314b0a31f3470b99c282a88067900c15de00c362602c21059fca799f4109480c29510a4068ab2610f0d95))
(br 90
(br 226
(k 7 10 0x3702b2a6c0159586141bab9f407052b41b88bc83679250420715050f54d9e88a01c21331a86b69360a0de0c961c1df480f3290d0517f10cca28e2a1b9d2a25214a7ab083ee251c81987c681d5c3d148b20d411ba5f63f99c7a8a86113128524f9ca7aada293606628bf883bbd041181c4c208382893054761150dc6630819130d5129cf27)
(br 34
(k 7 10 0x4c0583438c24e0340b0e0a5849e7c8f0924ec30a1ac3c0a01938b24501537566d5297b80a4e81c29e8271da4f3ec32a4d80c2608f839d030502339330ae720e11434b20cc3584a4110ae7327a9c8a8ae5203132751)
(br 18
(k 7 10 0xa06028e21ea7a00cdc32951ec18950a7b5849c149ba6c612704ec35ee30cacf805ab0640d3d6101c29360326d1c6a1a828110d814f406261c5ac3230815a4290141cdaca4a128ae0701dd2062601c42191164726b210433d2c201e3e2aecf0d292751)
(k 6 9 0x13f48f43d0dd2a3d8300ced61274f11b42761186567c04e0c5927030347ac30a1e4e24a130281969052ae053d6b1360a1a0cd1252c8fa56441b3ca4340701ce48d29612751))))
(br 74
(br 210
(br 70
(k 6 9 0xda3885e0fb99b3ab8369b9081a4ebf21386b67138c83127128fb8a55102d843e34853d82f2403a1454629b05)
(br 214
(k 7 10 0x19c0b02d877d760385e07af0c415490141f342729cf06e0b0ca6e0b61df5d81a05034ceda12b0e7a7a8163e82d84676dbf0ddde1d8dc160609c0a8fd490943ea18281adee0f9e6d062cf03a8cca6e27d9de1e6fa0b6151)
(k 7 12 0x188f98de283a32b56c16063e80bce0285b08ceda10bbc5b28cdc430b0315cdb47ea480a2510c1adee0f9e4d85253839e8ce0c50c9b1481d9ce25ee479c69cdc3e412a1803d182c859db41e80f4fb04e1a38667e28d1ca3653712c0f331de66b62583be807050b6151)))
(br 34
(k 7 12 0x4e188154e061387e2114e426e071e00a7e028587987e0b0840bb69e633c15f405938070b05610d03e988a5adde1ee200f21a32936c56e88581ebda3156700acf0d07c8cf0d619501b68c859ce23897bc9833b6be803050b38c281a069380a9781c421a0a00f462a2967513d)
(k 7 11 0x3090abb3d0e2629b15261314d9d936cd0715c68ab9d8e20f9e1885886b6a219d84da01435bebb851850a9f9501b0f138181ebd1b9ce3c1489436d6ef710db9e1a857418ffc9ca68d9c01988830287a8fb81ea4181d1862b61bc49c3105cf0d510f7)))
(br 170
(k 7 10 0x1ee0a36128e9c9dcc578decc0d441c87e8c239279f10cde3896544c243818d739ac90ca213a9c277361b1072c209dcd0e061ef2604e521a7100283cc7c435448f6b827296786a28272fd06b0cf837a28784c311ba726f152773bf)
(k 7 13 0x526100aceda369aea59d0300ea2339adb5cc0338d38521083872c26d39a1408f9e0e5b1fda959ce236b9a887b829673880b2f0fc8273a6d438186ee504d443f2dd0bf49dcefc309488603b3b68eb2fd239c69c291b9ca374504c138bd4567471a75173b1))))))
(br 161
(br 170
(br 203
(k 7 11 0xa0f57d494740bc42066a0f4bc3d21470068ed13f806420a1e842824a0e29c4e0f6100f631f734c0f63ad60818c6018060adefe2b4f3a612b7a08820321310f41da3938063d3c85d24a8938782e3d2529)
(br 193
(k 7 11 0x1fc0eb488a3ea3188978a52f5210ca710840c01c9b797a817928de623a518dfa206d218807c3988edfcf88260381d2fd3d103a0eb497928251d15c120e425f6084d4194bd40897b48e9283f03135f303aa51f503a5e660bcae4951110c4031d21044fe70aa40309210747)
(br 198
(k 6 8 0x1d01e9b2a426fcbc402894f4130a1cc2e4e0e80ee611c1ea425442387a6c26c851c21a9091f)
(br 208
(k 7 10 0x7f238050bd5423b489f22e9eb0a07f87e8132f04ca44f10f72b4113302d8c9818034700c1788fa845fc1f51280e2282de03c2d8fa93df824a997dd894a2813ad30e3433a505e28e6f80b93df97886f0179c5ec54cdf013472fb02d88477308e4e2e5e35a0d0761)
(k 6 10 0x8429042061d114e53d290f26f241781874350994a4868948066a0b614fe318d4667a8e1e0ec5f67a4a11cc9238fbb188e27ad1307af)))))
(br 174
(br 98
(k 5 8 0x74bc45c809b1015627a4a0e1d93012025bd4d0e8a1d9f)
(br 90
(k 6 9 0x1a94a3a88476b031543d6101c386a23a88a947190de6543aff8b551693725052d203648516901a3898620305)
(br 146
(k 6 9 0x78ae2049fa6ec6ab25012f607b981212b9ad8ae0f034505a47050785a1918e06740f02d48933d0c8e26e4a0e2380347130786f372531)
(k 7 12 0xa200f624a3baa3d946ac388ca5b5ca38382507a394b986547a70470f0980e6b05b10147b6bbf031be0e833740b7e0e97b8ab3d01e32b55581e028393c75604c311c1c310e8bded4dc052acf4070ead5565aaacfe5ab025ead4dc3dd440714aacab1d2043d03a330356a20fc6412379fb369))))
(br 176
(k 7 11 0x24740cb087413032ac3a2ffabc6ec30a15a0e1d617d0c24e8a07426dec461018123a1d81c075785f2fac20286632091d851843b3e04ca41d814d83a1abe848661499443ae1d4fa835071d80a3b02063eb7b3)
(br 180
(br 186
(k 7 12 0x6aaa130bc07896bcf60e1a806554700c9c01838280507254f19305c18b780e4354a39ac06aa3191afa0fdcbea5f21a4060a3f6473a01cbf2114925f4d31d6748d04e03172ae98799363119818e9b98397c91ef9261b8185d154409efc0c12ceb5451068743dc0141c0c3b7ed22e43a1ee0140efc5c1db785)
(br 202
(br 82
(k 5 7 0xc88e1237c31b5d3030f064120381898470925)
(br 146
(k 5 7 0x120981806090064f8611bf8eb22a740dbdc1c114325f206238482f9032733)
(k 7 12 0x1362901dbe4a06898c63197d84a148fd9182619b0f681d6b1acc64926c3a465f20184a3ac3be518cc436a1ee0e8a43184ca77d6a00c4d84db7e02917060d1382609cc4261384cfd4139884db693da37cce80609894233fb2700c02afc40c9f7dc1493b9ef8269b0cda87b847030286b03130a42600ca473473127bf17)))
(k 7 11 0x1242db7874bfcd642862136f90152425139362701419691849ebde7c61850f726c47098140c4527bf0122605b7ed3b443930f84e2fbad1b56a7d03d147d401a29a8323d81203530a6f65e28a368123efa0e1b5a6411156a0fd032f12d67c091f3355)))
(br 182
(br 171
(k 5 9 0xbc4a1ce8b3d2500c3c3d018144f7e2e01206a23e094647a09b7)
(br 167
(k 7 12 0x5e65037f01e52435380a06048528703bf471949fa1bf9cca4fd03c4a4317b175254c0a3b9835470cc471f9b122cbc42397bdf876a206aa2051d3e014030f09f3805478b04c030fadb107a1e030528e032c4f4a24f7e2e027ce6527e8128e27ea3c8b590355194122c81a88f81204a98ce12b7c382553a7a8256f933db7)
(k 7 10 0xb81978aab73e876d9176f27e8264096251035500c2881938b8032199d54204140d447d1c0320418b793f5cc2fb5880f81510355102062040d447c670c8f4136e1480c6f01898940d27175d)))
(k 6 10 0xa4ec371a8fea30217e85c0d40827168e665f8af051b81e253503c37254f19308e1d255386a0612db81e2f620951c188283a4ad2175121))))))
(br 167
(br 170
(br 121
(br 82
(k 6 10 0x212a4872ff8cad2864a0977804bf8b0aa4152a99e691f887a1a387628d46143192a9cdc02dcc548e12720a85a8e04d1cdc5eb9b0c2385584bd415872303)
(br 202
(k 7 12 0x630540612208065f604f08edfcd11045f61211cccec4b638518d1210848c43091844422f50268e3e6066e9b02c01d6e182d2481f085a309b8be61a4346109477d1848e3417019661073df4346f431683b6f59850fea65916a6b7b801af9c78347d00e3f549b598e406b205b0e68690d0c68904a98c4110337a5)
(br 70
(k 6 9 0x6d981644bf8724797e834dca31081a3315091d024371381a13096f14c4e728a0a80b93e1817b153055fdec3f84918120d0250fd6313761)
(br 214
(k 6 10 0x720d1bc43f20d43041c33d1b8b88e1512825cccf0b4bfecf6905a1683debe54e0b57fc3ee5ead29ea11c173e605938166e1042c1d21bf8b4bd415238f98ca35879303)
(br 58
(br 102
(k 6 9 0x2b45c151f3438471ff97f8222d05ebe49c16c787f7b43dc7b7382d341f34384e1f95e9070e9a5ee6a8ad15cd0090b10c12462a476510c5ea8735b1)
(k 7 10 0x2ececc67a0ffc9aae2bb788e1e6e1ca94246510d4b0e0910fc21c84f5847ad0e4ec1cb9848aa287f151284a9ea0ab441e1ea2389b470adf9846fc4f11c2f7e17ed4c7e60bef846332488f1a1fded0f74f117a4973c7a947223d68a50feb1839730915b161))
(k 6 9 0x87238e54e170242e04b48e9522982415378c389dcc271705c091d6961006270c37a2fd870dc945c4389c212fd9eb990e2e02462c2048e9b820b08a873091d23bfb1))))))
(br 116
(br 102
(k 7 13 0x455523c9ea1b8bd883f26f702c9f655692f45e142cc282d7b3848c6e1ee2c85b0a16a78a68c259224470f15c4dcd72728cc133757c8bd8c9986611985a08acb184d18cfec3d32d01e5d3b31ac9848c131998cdc570b51c2c1d918cc2d6315a8e16dee084dc8d0bcd51)
(br 192
(br 202
(k 6 11 0x350fd9070c05e1a7d8bec0a87eda23ea0e1e985f923a9d263c291cd865a779044634169f4463e261bbccc16096f70ccfa0bcd)
(k 7 11 0x9d1f989e1b8b82f7fbe10ee6392784a4f1c8bc9acc23d39a41518b982a2b898c45efcbc4278e45c8fb8f6ae2e16c2ade1c8bdf9788720db39f10e0d51c7ecbf4311bab5cc0d27acf8376f53b5cad2b454b9392e51dcc9b1ca7c986627a88f275a3717b1))
(k 7 14 0xda74f80d568ab9812a0e187d570a93d74498ab980d3f101547731663fef5bdd9a2e2f89745397cf0f5cd78f1687247ac787c8ef20a69bdc08cbdc7e65a4926dbdd7d5ce15590ff01f3ae0d2f52a456a08333b39152a4824f8ae2e72b613d641fe2a43c277e164f43daca0d894a28472d05c28b9b5e3c3e42a851399373134b12fd07d4a246bb1759b9)))
(br 126
(k 7 11 0x5b93650ed52578939052e15715d7d41bcf8416f55089631f71d86eaf265ea49876323368c3757650a2e61bcf9545793893925061633d4489936194e51c1bbf8a8410bf8aff9ba27d5d47d6724a05145eb411309)
(br 119
(k 5 9 0xfa1f4dd840b03688a20f9440c21a38c6065ecd1bc8a1b81a08e247dd00c0347d155)
(br 115
(k 6 9 0x1ba511f4dce55c0f50134a04a09f88a2a550b2b780de4e9542a92f649c2511a77410e4cbd41d693721d1)
(br 113
(br 91
(k 6 11 0x930c8dc175a4f4321ea10c395b12398bc437b10de7c058dec4191bcfe787c83b1944a6d4418c646f92c20f484475545)
(k 7 10 0x7a890a85e3b470bc15c548c5e060820631230f455bc3b473f1550663a452888929a719ebe2359f06e3b0b40e141d30cf8091fa909525490c7c40676a2d21de6b3e4da88b847058b4430dd5df7247619e8a1f52887a8124527cbe67ea6a37211f0d))
(k 2 3 0x57690d)))))))
(br 174
(br 121
(k 7 11 0x2c44d25512cfc4c2a92ec589442c0f0c23849d4752ec07c25e115762398e061c940b28b0bf8c6056ac3aaa0eee84a23894746b032f71041501858c702549ae650b18e045d6f6218e0544f41659f2471f510a2f842ab3fa43abfa282ea2318e928164702c8e9e20190d486265018d5359aa2f627a516137)
(k 7 13 0x137443855c37ad130d47a370f0060273c35035f11305ee7a1f3a0dc3ea481227456e27ecf8d2359788692f1dd05dbb3e05a123d7b4084709af931f52bca981350577f2cb2857b9378b83ae26e4aaa2a43c1eee902a235785526e4a024093f117878191a4ae6fc2751bdd6124ad62ac62a2170d21))
(br 180
(br 202
(br 38
(k 7 12 0x8daf00dc54c110588f9446d79ffc03711a646b20235f1a699fe48f95fd423479788171f9964f5b4e10164f860295a4e014db0a6617d8fccf48c0f4ec3c25094af2f71f355278311f99e80c142ec7b9f45f2618ecea66548593c6832118fccf401d687cc09b4806aa3f68927639d0067372846e51cd4dfd47323c0cbc554031704aaa051f4513c930fc480a069b4d)
(br 82
(k 5 9 0x58504c0a0601884453a9fd0a0a046ae1fa3a9121fb45531d614393aa3c8b869e129b)
(br 90
(k 6 12 0x9ced04e26099face8652301a6c31098949f7c3dc0501a6c03098c4634088f7c594527bf10a0a278ca150799648c233aef924fe12b44e70a4e9b4d)
(br 74
(k 7 14 0x9c0a04e4fb428bec7dc27428bf3c2909c684ec73a3e80d006e61e613b08fb84e0dcf23df01537da1ee06f0b03052f41fe01ef93df88f6314c237f0e4fe4db1a1cc24233d0ea81237f1d4fe77c0327d8becdf2ea074c2f49047860f1381573058d0f355)
(k 7 11 0x182c146539863233fa140c9c31ce9141c87b9a37e4623859e8e61748c478d6f174238d453a82307f8463f6062388cfa81732709e250908e59730ec5d2c918193e183b03077a633270944612fe1a6538d0f34e82fb39d48587f57335be863d3233d55)))))
(br 186
(k 7 12 0xda26255501e25351bed58f70952c7d41d2fdce4d12fc818281e15284d43957d928d10f0e495bdebc018788203050b02505d50944e0182a2bd81e9b2789425054cc1cb680c148c048a80a8e161b40637d8c03091f50821266473f211c2e8a12f6bda78c98172f92bd3c4356fc9a4e4985cb20a0605c3f928f55a41474095a41db7056d85)
(br 194
(k 7 12 0x299a6151f556b99ac04928060a025149c00c9c641a92884332700d020afe9b4f1930121c93a282727ac682eaf72048e5b67cb909dcc270303a9e0e82db827b91a24e0503178508a6a3f9adde1e064391f50f51a928d604a789886031fd1403730130a1601a6c470981051f)
(br 218
(k 6 10 0xe9b67c1fa0300cb9934fa98480240c8c9e262047d46a4a3224c143b850849e329b171360a27842324a3497880a194dcf81a8482ae4096d85b7)
(k 7 10 0x51123e6ff0fe46af39e5072120313ea95a13d49d4032793ea239f93d84a98321c8483f40287eefc0f1f031bce6171c246a95f819380ce1b55fe44b1f50135e3abdbffa9978809531381204a980a063fd207f874136d01fa691d36df83207f81fa08d154f5c5373091f7d)))))
(br 176
(br 194
(k 7 12 0x42a7edc128c8dd0a4f8a83eab726589263203592c987e97b82321b137009050b00a43b70ba7c28e926b105c9c4f25904dd143fa93f61485170dd3640837053ff85486c41385c2c9818018983c0490e14142c398284333829deffe5eae70a9081233094141d33912866a4d87e6e9372041320496fd425cd5308e0a229aafaaff81309e74f1f)
(br 210
(k 7 11 0x67308740b0320461bf3884e0e80c142cd102801434743cd85f6140cf4409050b09bcfe95590cf826b10481aa74767c6409624133e0962412d2026e2afd69e90ca25e68593f40e1554218e376d7855580a19048edb84a078283407868c8056142c140c0784c340985986857d0503ee8e2503216269e129b1f)
(br 226
(k 7 10 0x4c68593f54d0201606141d08ca6ce1ba185f3377310dadf48d018c230859383761072630537cde04370156163050b8509c6a4d82845273309d1e138c8670a6efa2e0641d08634326efa016041d7d85b7)
(k 7 11 0x1f23dd2af23c2c8f27e93d4c246e1d92c058112c89810c70206a638b645789fa62752fb0d766042782a5f48120f9a62435d919a6fbe34b6409cf13c7fa440f493f40e3e14ab0d23ae66b1143b7e1284fd259cd4c321202464e98f371f112096906ed2f62243c123e3347d40a04ecf486e09ab857d))))
(br 182
(br 146
(br 109
(k 7 10 0x8b0a83e7f47078949f12c7c07d962ea458918968f1f036ff026259f08e164b1f196844b2ddd21f8ba912c0fdf3d491e4606a60dc4b1f51f30a28e350507f4920964ca27a054ae3efa47c5b29c8724fd0d6a40f9aa788b372513c165f654819354f4b15e5d5307c670f930d74be4156183f642796634ff28f8b2341)
(br 116
(k 6 10 0x6a63700f0c1640d4c7a01e191d68815f500e2c812048c9eafc22e5ccdd170163d97895a7b33d887e88b40858f5440ea47d118722a3dc789e47673b)
(k 7 11 0x81205521fa532504a8109e4a7203dd53c64c254982a1ff929bddcd44f4150a27a0a1f4eca3a915cdc933d256515254b291c94470f890d42a3787a2a0a2383e9e74add3e5fe238ce3ee60e5be41e9cd18736e1517251bc35471b847933d0f8703b150502c3b1ea387823e11303)))
(br 98
(k 7 10 0x4a0490e04a997b8120997b9e825096a46412099e8932587b10941347a84a1c59064127f2128254d0e9a3e9e04a6f12090d43a9bc48ca130a84a988b3ea043a8fb82a9eefe09b11026e70825fd361c0b994e50204a788122187edba9ea095d42a1d93b13d05)
(br 82
(k 7 12 0x1940f02c380c04878470f3b04212a091f8637186ae891fc8f8826a61244e6a79120902317dc69d4dee12a61da351e060aa2066734e1308767372509426120891e4633c08574b14c17026e0b24612e17f054d)
(br 90
(br 194
(k 5 7 0x250a6a2134f00f87372c4f4510305204a2394935b5ee100c82393b27)
(k 7 11 0x9c1d9397b80503ed026b61d8a8c40503511840d129090e5e9e84d3c3fc384a128546b0e0ab29e87628c687f40c1411adf246019787211cbd270eb47b144f4d72f57ec386129045e9ece55c1e5f75218455161888e7b570de1039231518847ad00c540c8a9cac8721a0c8661f25d613b27b1))
(k 7 10 0x13c7e6510be4bdc0a8281d9c8a9381f90513a1c0c130265ee129f7e0b23db791dcc3b032711c04a3f5a9c23884ec0c1412ba872762d874253ec4239283b0747e41ddd730ec0c14a7076721cdcb98593b03274d)))))
(k 7 11 0x2e0583a23b380f2312a78c988603851ccdeea2aa1441f51ab464c3c17ab65169f993288513bd125210cabf2fd0deb3248163aa3998de653e8968e76d23990ede143910c268e1c84709d54ff084094735006435ba58dd670190b2c9952330e4427610c1f30d696f75105))))))
(br 159
(br 170
(br 102
(k 7 11 0x4718a882a47450fcfc402f247c343cd115da208d8c8a1f888f9aa898a903c6e7f0a044dcc37091a882e0555f847f2606e7e3ee3245422b4456241f5a5ea11c3caf118a87e263e62b47091ab8a83e1c149321408e2f62c3261623ec48f855527)
(br 132
(k 6 10 0x9408c34cc22a1aa8843c1e6bc941e1f9e4140f35ac7922527c2bcf9a67cc0acf8f982c2c48548d6249464869e43c6418e24946318e1c68aa9a23305690f37)
(k 7 11 0x1389889bb2503c19c92ed3cb901f7eb9bb272909c050aa8a61144c2d21e015a44dbc325a4172713473898833270c2516f0a2fa14dd8f99f87a05938396e8466661276309c51bb09df4fd5c398c22e4e118fc14e205c860a8f5a1bc320148c927a05ce492615c93a7f832a2984f405ce48c926127577915)))
(br 174
(br 186
(k 6 10 0xabc8143d8aaa82ab903c0cd21ec5413b901c997b81501852031284c1501828b82b6e8b6229c06174551)
(k 7 11 0x11172685117450501104734c645bf2f11143311b155074d201476dc0a49a1e8a2e0ae3a4a0e87aa805b701e3a334ec5556240145d14cd19a5e21fa18ccc0b62aa06fe2685c0ee8db87ee7618908160d6ed024a0189aa8c8620d108175ba282822744ae4a0f1d063250cb79880f4503c3f40f03cc48a11b1035537))
(br 176
(br 116
(k 5 8 0xc0385052ce0d9f0470b61184c461291851e062e2281606045bf19303174d)
(br 179
(k 6 11 0xc43a1480c26255bd88621d019f5540e8784c0b5d8741d0d85075020b9f006260e92aa8621db703b5d8743cdd5d89868529e56855e47ecc2a818c6331d4d)
(k 7 11 0x2a8a96e0940b6612aab48290f1e4947cb704a4f9b32ab486f10f128f8798e809d791414135fac4238784c0a828581f30f09918faa8e627ad88f64705b48163f660c6113fb103c263382c1d0591828fa680fc54740b61088280f05005cd3f3b19a0a1604c2a1603cec347ecc0e83a3e258445c15340d55c861e055461e13310de0a96334143f1311558503)))
(br 180
(k 7 10 0x2883c4e3d07423e125a7d534319e80349a7d542e4e8a09cd43d514912c078189d8c2731ba80a8743e2430c7cc3caf05030065e23d2693a28064f35a241e5a9f47a4d271933079128ca88320305c9d3401858bdc45513d21)
(br 171
(k 5 9 0x11a0adc0b4d2de24170305c9c230079a4d1f00c4a2717094cf6e32018062eb73d)
(br 169
(k 6 10 0x551341a9283d561c07aa81bf862398a87327e996c40c0ab9962060a80e4d344d034c26e88d237f08cfb865f64699d88b9380f031ec154f1932dc81055f45ec40bbe81e4981513d)
(k 7 11 0x1f5384c133d1a36e1f6083c918f454144fa706e0a4d0522e7a1bcc42aaa1f0e07a2a0a130aa8e1f120c62611c7cc3d54078b81f5e249d828183c97d88e34293b08e521a124ed16c20e62a036755023b98a80c14bc8294f33b17b13d0177931a788637f208c41703b14d27)))))))
(br 169
(br 152
(k 6 9 0x1f4641a2245be89282e1e320782ed1257f210c4890483e062604633024aaa0b8ecaa0642eaa4a3846a1f03132d)
(k 7 12 0x9d3f44515c032aa7e938090344f421fb799878a81a2a92ad3a21e855031e87aa88cc2c9bd49f527d43d54466064e620472a4e066572427024643f1138663f10689c8c3308d47440c3cb77941911a885093bc824cc5514511f4cc7d257247d52c333780792273113))
(br 127
(k 6 8 0x23d1046761a1e04cfc14184fe841fa8819381a5280c54274907d409818aa5827a93054c27d309d848f341e87892032721)
(k 7 9 0x48ec3445d100c47610f6460488e7e2bc4b09c938458d0c24f9a3c9461200c24fc44f84c49182851688662768a2878229984812fe119e82908239fcfc9c493d04606154504727490122a46961a27933c92286107d40f2479894b1913))))))))
(br 133
(br 181
(br 158
(br 113
(k 5 9 0x19b6a6c2105a10af88f9b82e6a28b1c216b3306c0c696f31)
(k 7 15 0x184541686a35824babea30886a316288a9e843419ac0d364cbf4aacc17acd0c149ea943545a4268bc64c61850be486368526a156102a32410d51170330d21b1c3561b30b43501a1ca8211996a687d431d220d9a1e382a2f18b1d85447c04018cc42020443d6199108a8282d6e8cc7cde0bc6d1c336d0a8334f008f20fa78657944809fb82137d12925))
(br 161
(br 102
(k 6 9 0xd6d119c258782a3a6422a88a2373d1143707d151c07b25142d17a5d19980f45088c808c9650227ea0c946221fa9aa88dc35b268ccc04190f31)
(k 7 10 0x1bb0a88128745012a25a194f425b28251c0901570ce01330952ee404a386532b61b86e852ccbea0d513d0944619650511fb110c84895045a545c43707dcf41ab48811f70c8f848d2ca07cda4aa9545a69c691a4f4aa19254731))
(br 159
(k 7 12 0x2d3301a6e03ebc6ec38ea216a681be3a886e9a3183c667aae0b992d214566d2ae0c7125d16a88fe19b31f29294d64b006dc648c8f81f0e07c646d3d0084dc043f1c750643e9545a4c426a299c26a28ea193d01b9019a50020843c347d15440cc0b0a02af80a2382c047f26cc0588e3ee0a0dd8c1e088c808322d067247c2e9a0780b32193d03)
(k 7 13 0x26d4a084142d01188ce33dc8ce050309ac60156405432259c443e419d1d521fb6688f1222315199950517f0c9484da8949680a88a95511901188590a0553c0b2aa50542544825351fd29189eccae817456240a888da2d8544775446e044548462164d8478907a0a922a3199c7))))
(br 169
(br 146
(br 161
(k 5 7 0x40cc2404b435255a435653102672102222752063431a1e8235115c23a31f2d110103)
(k 7 11 0x89018061e250061e4483e06028a11246018f9b414623680c0311624546212a2d4bb939422c944819926915a23122a3202188122a192bfa216a5819010280ba28a118329a6881515b40c4c2c112521ad483e6d392500d52019c8981f0881829687a310a4033911950c4b103a599))
(br 174
(k 7 11 0x37438b88b6f620081e4580b2a1c4b80ca846a9c6c04710365e11010f769512559299290b4c3044dc3ec7a01402229a0bc7395099051122a6c997b8bd1157aa73d014130100a5e8a9b2606c042309844145ec4990bc2e234dc890b950465c040ba282c0585ec66414b12354e6236a2060de0b326480d256840d1208c465c042692a17b105a661151a1050b15)
(br 153
(br 107
(k 7 12 0x204840d0212991a2d099992d13c8986f970ce240883ee4622a59981a2325c3eea11f2103052f5920ca54f4930447c2b4647e7cc116997134da0d043234d34827fa2a5e4c4583174ad0866034cd7cc49a881419333f5066b47c0c17ea29a23303e8abe6ad198901)
(k 7 12 0x94b81297115623f98cc7229125a22a2394b534647c0407c3f5142883f464b428c2d19930d2172d510331a26968332a3e0297720288a0fa57248b4c8a14ba90175745d1051314612ccd03424607d1484d11850a25ca8979b46326688c19e6888234cd7cd5a224b1989010300c03c928c97230131))
(br 195
(k 7 15 0x2ea2749b40106199851941b0300c657c5fb4894d8bc9b1b1a6756d6900c990da7d87fb3c87e41a1480dfe462463f4606c0cb200a6c01696d17512d6486aa880103931445e5cf40dcf202624d8d84f11184f51223990444f30454d444f619795)
(br 111
(br 202
(br 170
(k 4 6 0x14e44889052e104446c311c4372d032f)
(k 7 13 0x644d86b48322922536834326c347c9b171785936a6da4654d8b511031706a65314d96a063e365a448240f8f6242fa9e87c2e065e0623e120b81137408f818da28920a81ad20a8dd3517988b9ecb85247b9e92c18853ce14908699c9b0a8c5c6fc07b3ca53638842108d869887b869291888904bea5f9c292103252ca3e13ecca529b17c7))
(br 216
(k 6 10 0xc8a44d24fb4b40f8c824062296fda5a00cb4f52a360c4f4bc952dec4618513619951fc7)
(br 209
(k 7 12 0x2e4bf9503d1b191485216dc87a08a68197806018d9b49b36cba78c985ac706c2494824c38e7a09ab43625dcca9726d4d2e6de14012a60b81a2a088a177d0c42a14856ad7225e4c2e067b620572465451af065a065b745411142efb6201896ca14b64822f7d006d21b2d950032d2f4d1f)
(k 6 10 0x1ca8954d8d9b4951ecb84f9508d921b369697bc987f408bd929a12c0cca27986ec2fa1796ca8f8c75bf68dac94d02e9600cbcb654c73d8531d9213d8654973db1))))
(k 7 13 0x290aa783c150500c962600cb41b05415b1c72c4dc03973d00f0d33e38032145034065a3e03c34216705214d7bfc8c431973d136037f9264031b4fb2d69072372a0bc84311b0db315c854e2421b25d3c941866454140fca0c2107a2237a26b03131751))))))
(br 158
(br 152
(k 6 8 0x2ff471e426a380a1800a18021aa2d23c80401432f81901218021aa22e05fb83930102a468544404175f3d01f01174d2d)
(br 147
(k 6 9 0xd2210d3c8f236d0e2e9e4a0d435169ec990a124866a11c843545a40308e1a690347c406a22e0321a07c81b1ecc31af981149479503421125f50c430ac78414995511f01)
(k 7 10 0x41528470c8087e0a1607c34178b83f150b05064493fb1a42e461f046411311d92325e2c4f423c6b4e546c040c05c3e0f0300c3e00d445c85acf200197ceaf545a41797ad20d81e5e06a22e10d8f660bd4cc72a4d0462083f5bed4d1ec7511f0131)))
(br 164
(br 202
(k 7 12 0x1cc01239c69c990328e2f0102388404346c2536068418786d19deb70e3e108040139c42be21f405660098c2a180ca388421350126c141f47d043c342243202529b67082322f1086ddee2d2149b4069486c65360bc3c4a02a822f0f0d8717)
(k 7 11 0xa536090123f2a170290d21a547da429c3e531206c7c24b336a14034a6cd2a3ed27ee0246c214371fb34ab49484a80b480236995b0bc688667369142798f916546d22f685e42adc673bc347db6ceec34ca869955997881787b1a5))
(br 161
(br 137
(k 0 0 0x0)
(br 102
(br 111
(k 7 11 0x475383e5a9525724470b48407c82472a3191a7f049183cb68d2c3dd18be651abe1946612311d8642a4946472a0fa5724444282f63460aa3d2307d196b68aa4a954bf17b105c5e955103c2b83c92a62d5530e542f47b54470f9511f45)
(k 6 12 0x2bce04728e2603c974a0fe4b588e0453fcc92d12c22be6258fb96c0b889b7ac210b51cda5088ed898454716a946b078b9a828a5510446a313d01e2d511f0d))
(k 7 12 0x4b60b68cce24c04552519ee4b68eda1b4a20212a9cd6368daa2a68e368698838a880b254a29c4a8e2d6d3716c3a809694a623205a8e3e1314216168d26a22b24512d1f068081ab49922d1f0147310237d08809468e11c2202b616dca580247055475314434f41e8464691dd5cc1a025ada120aa4a8e6787)))
(br 159
(br 102
(k 7 12 0x1e4207e21bbc9690d142468914a8d4b4708ba110a248b470b0472b4a228b8980b11990508ae2210468a6e2548d2c2d23a1445376312c2f9a38b58e2411888839205cf5b426c985c0b1b8fa289851635d8a317238b4dc110b1901)
(k 6 11 0xada3691a5405370a42fd9487d0f31011908a1198e54044a9463e9e3481e370dc82323e02520288e1e9680b6c481a5b85186948945d92217914e529e0587))
(k 6 10 0x1362ea2a51e4794502600a3cce3e8a0a803011f6141005d5137a6a2b900301530a8fa5a687109aa9129b0c3122a9e08e06229b059995)))))))
(br 169
(br 121
(br 82
(br 170
(br 153
(k 7 9 0x1fc494352188a103130d33ec92b0f04d3227cac260e1062ca12b04c0cc42415942994b0318842a5cc8ac412a70c2d1785bb3c216b19183808030728c0197a287a80e3ea0080cc44d0f64145105848c0300cbc034d4b3315)
(k 7 11 0x198fec7e560c20e12098ac0ce45704ea4f2159f4fc15c0fdc4e1d4838562a16994151703392f1ce1040c5d847d2b5fc0247edf4bf4309640c5c44af048ca178528dfc1706aaeca6e960fcc5c4159105f4ec6fb0843651121a5fad20487e6141304c240bafb66bc63049b8196cc80307ef))
(br 194
(br 176
(k 6 9 0x778267b1c25603232f19c6e0a95808f497e83ee1a1204c240de9850561c2b0ac1d121321d7e2f5ccbd40d5f15030b)
(br 180
(k 7 10 0x159c805266f965044cac87d86e095509b011b999366cc0838565e03424e92185cac2d4c012187e42f2185672011f70fd81583859d43c993aa0c283304c2418b1826bc6f32229b4b205424072b53164af99364155f6d851320f513370b03)
(k 6 10 0x40e03a980f0e0b8180662579040eea158075909044ad15078dc41104541e560545face258684a9809158ac391213224274221088ac0918d1218e0c631f704ecbf90233c315030b)))
(br 146
(k 7 11 0x751d4de2411090163abfc48961d5041c254c37d90ce4128385704858ab3c38ca310d889a10884b20e19ae2f515e0dfc542c0c0108cfa12370166537016731c93c1c254c1ba1b4818c181602c4ef5cc3cc1b30cd9224c4fe47336a04d124484c3d422048a85a28196811c2819d40943816b788c7062a060dc1c152f055d2230a1181c5e2d7d0bc9)
(br 202
(br 180
(k 7 12 0x1607a04160e1b51a49df0a3236d0dda8ea0b454fb05eda9b08afa81077f9036120d82f0587bfc8dcd656620563ee5b01e023b834309bb56f100213061ad22340bd90705f71a0591b691a044126e9206831074c97c91ef81b313aa0406b691dac28267307ef5cd60d82c3fa148c31379983011879988d80f3c30311de187991ccda806854c437730b4503)
(k 7 11 0x1d4045e17da89e0bcd0165f024c8bc9909490330c434249b87264220b12c8c0f0c2cc582f5e3653ec62fa0b8504482002429201d5c2696b2004be1a4310d9df40bcc82d84dc3bdf434c32f8e0d882ea03c63152b044242c0b11875074f02a161b0e0625e410882610a1d86370d730b0345))
(k 7 11 0xdad74333966146d0052401750747e4d65a3a82a0fbbe85e48163a836b21b8546d25964242d4d0e8a0080b614f3387ddd434382f591d41c6d37c84332c9a087dc2d0e8a3a893110bc900b2b13c6e0541e864f2b872f42fc462a1706068a044ac1195c2a1c133fd906455f03c917b1)))))
(br 98
(br 214
(k 6 11 0x33ba4a7768f5840b33b6e385ed7558232f1d29d87241c9042495824961f600896829a0fd9b6d27a3a2481c07830fcd0584070e486461588d04398748c921f613e43f2e6434d6d2d)
(br 70
(k 6 14 0x16a6b8bf4e600256372ff17e85da40adcdb54d6a4d2d648356d97a81b0fb02ff9d87b11da50122be75a8ae72048208ef68621f6567f20d82fd6d0b5305fede1d3381d2f178745)
(br 94
(k 6 11 0x2f1d0fb02f531d4dc90541d2b074dc204ac6e3ad218a980e1d0586c0dda4743edf46d0ea69680bc3ecac7462074625e0487cc2d4d141c9a9955230e386a39cacde6215453d)
(br 226
(k 7 10 0x1d3083a0edfd280f8b085ebf1da5187244083856311c8d8ae312f05a2c38216d0da56091b058651d0542c625e0452b2f1513a5fa21328e93b7f4a062565f92a601c54db1d638b6154503b4a456d83ea051454befc1b6d8166e9897861d72cd388a61c74f53d)
(k 7 10 0x3ac90011d36b585cb4004758fdad2155b5923286c6d751b42d154c008e8ea0b453d03b921b409550445e6d0fb5303a5e36ba82e1d1417a64542f1d0744c97f8f8a68371d077a55694154d937b62f3d4f1)))))
(br 146
(br 149
(k 4 5 0x81350b46a0200ad84c9a873512d0131)
(br 155
(br 174
(k 4 8 0x740f67b562a1d4f1062463b1fc46c41d9f)
(br 180
(k 7 13 0x135ca59af3d93c401371d005b41d9f1b4a9328e89a0897d92c4912d36bc08a25a2bf625bfc8c4dc4b04c6e096d0df54096aca8261c84a69181af831054da00cfc552635e63090160aedfa6461e611ac82a5495342350309076064f8631abc497d3d0f426d784bf81a8496c351d0e5b5fe4005a474b6089da4d59034fb004098b313751)
(k 5 9 0x3387a371d12c76115100b0ec8da79c21b28fc8ffc05896ca1e659bd0395)))
(br 153
(k 7 14 0x2d1030debe6201a542745168f45489188441318803460088968f9843a687f16a28448c2d4b15046224bf6469608d5c3d44d3d87f573c91b344454bc1e824542292cbc0c4c0910d1617fd1752d113448122a060102457156f31a1022b6688041e68c4822e88468b512d1303bd27c220497d4c738702abe066885407298488b13372d6d)
(k 7 9 0x5a04cf26e3a0b624d170aa44c0c50a048dc2669d9e45452878dc52b44dc7ade328a27a022bd02760b8b6a4c93f03310125a2f368ad012a4d42b9784f440c688185a16e98032d5291b78ae0901311b))))
(br 90
(br 194
(br 102
(k 7 15 0xa11f10ffa8725aba65de1f36f7151c8b22d27358159904a8a8582732def422a42b33b62b48c994b1ac7f75707cc3ef7e72046fe21fad796af97c181656afa7c88a77a6564258a81c039c978725f992dbd)
(k 7 12 0x991be4820e12f322a25c04de634a0b425858dc7dcfe4832a132a656271363e201662569b5303e60e4e5a02d36a627950ff512bcdb370dcbc531e87a1f2160175e05d1958f4b42842c11c29795e4805d089f2be7b2e3a4083c95ad82b2857fd4c1391af5461a6217e5f3d0d10e464fa1150b04e3d0f42c543d0ec543b0d312f45))
(br 226
(br 159
(k 7 9 0x6799e0e3248d3213a673d84390fe730e059ea280709f252b9e5a8472a15e481a9eac2034f415192f2df0e8a62047930a1b81e07bf8dd161c740235e16ad54918ad450568a9185e4af97a0f99bdc7f783192477aae6b3903)
(k 7 12 0x2949bcf0e81e8a03907198a80e13919acc42c95528f665ec273a84e3b0c43a7b328204a412b10cced8750721c063603b41079552cc9a875450e8542f4542cac571280ec94c8ac388a1506cc49d361acfc5b612592bf422b91461c9bd0311))
(br 34
(br 170
(k 6 9 0x9d0e9b0d26cb4bd0c4b43fc990441639504270ff2f1504e5ea7ae88469905a098b0821cbc2c540a95a1cc51442979520c55c2b42162a7448332391d)
(br 186
(k 7 11 0x88beb45b0542de40ade8d45a2f391144ccf9942563a358197b8ef1526434822f1688a40ea8fcc97df3b274349e53e53b2e0347c41fee662a201807032d8500cdd498e8c20b4d80f1c178a89c068a00e7fe93032d5f)
(k 7 10 0x105849b0dc72d5aa02a561ff3a2ac7c43694531380c2743de80b870d4518cb6310c49d3609cc5366d81ef8991398a6c076a2d89c068a5a0190408ac936590d006164161c70312b7505a280616cac4e058733206c218a640307592ded)))
(br 18
(br 202
(k 7 12 0x1321a4b06b320e4bc1c0d364a8c22f94ebb52a5a3a01f3af05b7b8bd57392652c0d3616a54753ec0e4441a0e9b3b52e951d3442f011acd40cec03748f54a02dfec010d952bd4070d9e45359ed035172a0d8ea2399b52d31)
(k 7 9 0x18880b2fb359d8ea9203a6c5917d840f1c4297c0c1d188ac4e4297c0d84b4568d15739032745a3a01c263927a81c2831613b439851d9f9526c391d0932d1d850a99917d825692d1d5f3d))
(k 7 10 0x13e24bd81b8e0ea1ec217e64071b032d05e03610741d0fb9f062c2168182d030e662c3be05ef62d030fb5f0bc05839680385968ec2ca8066100c3a5ee30c29e8629b03c7c43a638621dd93525c3a03654c4bc3701d2c271b83a1ec2592d51)))))
(br 170
(br 34
(br 132
(k 6 8 0x3405fc7e159c90e4bcf87ed2392f0a99f19f307ecac168540d6fe7690561e6410e2ae6a92f134092da10545498855a2d200f69a131870d0b)
(br 182
(k 4 4 0x3f988bc0d2d8792f150b)
(k 7 12 0x13c08854250e9b0d03d9c0b258631d92e9f3225858a8666f901f466c02e840b270f885ff9ee610487264273c35bc3995a5c0d090131510440b42dbc026200cd82215a165e2a9b0c4971f4b28d312f26c27312d1f72641600cd8a16f00988fdb7c8019b07a5e938bd5ccc4738880d0b2f15d10973225cfb321397c5f0d0b1507dc0231cc89f010b314161)))
(br 74
(br 18
(k 7 10 0xbd0e4b59e1683ee940c2f1d14c9e608932965a16a7d81a67cf15e7b8f3591b66c8dcbcb409858e4347614610990ded072010d851d9f07428665ccb41889dcef468838ec3a0bc17ce0f531016dee1f1bd0ee5c130bcc49b1d80b3f3316f70c4316f71fbcf0d51)
(k 6 13 0xce2fd7380e4f105ab30a12d16a60469e20e5a0341d647b01cbf3d7c0cdf01f8fbb3cbc5a0e198bc152d0b02c5bdabe9f6127c5a4f86e1fd18c2978e9b21f8743f312f03b322f2d51))
(br 42
(k 7 11 0x1fb3993c417b9a88031fb398a79ebe05e2d4f53184de39279f0757a018598b1cb3c9f7a0c5165a0fc96c637ae6a2077b427a2c725a27dea8cf87b8d113af4864f10460e50859657c0c390bebc14cb25a060b40cbc8c030c4b42dbd02a624c81503234ba10b514d)
(br 194
(k 6 9 0x726702cb6671f1033a10b3766474329785fe1d8beaf1ba5b2809231b96cc81321c5684bd0711332154b0b03)
(k 7 11 0x1de4da643f4583806f66aa700c4607f4ac2c1d01cc9685161046168a32a5d0e4fb0fe8e8161c8150b1f7e10f7075a3f032f045af0e80cbc1655ec22a328183b65044026104476829e3b3204e46c20de4e87234508a46060468a2a3a1663cdd894e0b4dc169600cd80fdcb85aaf320b1d089a73920e1c3454cbd51639bd030f7)))))
(br 74
(br 186
(k 7 10 0x741d8501b2e2d510742a4b4757c610021a3b0a274b41a9b0347462a21ee0bfc613ff032641654ed8e89b6707de7990060e4100ec203110b0dc703a5ee0bf54ab0d0160e1b9d51a5009844563e6688683818135f2c80f3a01ade0199d51d2dbf)
(br 174
(k 6 9 0x845a0b9d01b312100e1a17aa16da8539d559f9802e354d873a01bc25faaab4f12d45a9d0f7)
(br 180
(br 34
(k 6 11 0x126f0ad6c049ca6c995b0d08dca15f6831ba95ce8e80d0b0fcc9e604c240b258dfa7866c9b879986249baccc89202d7c05919ccc8763701c2e0f7c99b503)
(k 7 12 0xd0246e0b12d6d36248ebfc8166f90747ec1e762486c0e06c0ede21a9f606816060d8ea6c0087a932b6344e5361ca6c3d4995b0d2d4230d10d0bed07030243e6db001373fcc868ebfc8b60580e03acf6818993a9192474491b4060fd203825ed99075d5cc6db54fb1d42f0b61b338606874070a9b3b0f7))
(k 7 9 0x26434253340db57f7004120b6b0f72f43a03bf046222f810113f504be8fd243b35821058ddb59c0fb8f89b5066799bc73c347388b619d85868150b4db3df84db6b38213502c42020442c211b310d0f7c7))))
(br 194
(br 180
(k 6 10 0x1c074d93ed0a735116d1435a190472025ac05b4370ace65f0fb03f2e70a3d1d01c18cac45010f0232f19b68a835958f9af41c2c6b0de460e37886da076f31fc55e094b9903)
(br 176
(k 5 8 0xca528dcef231f8381d0757a09a247cc0cbc5b04c09e7568864ff2f8a81815031da10b)
(k 7 13 0x43b03992742c7403858af5102d6c2fd1086a4337a3e594e63a02f64420e84baf11a1c1825d780759234ff02d5e232f56b0399001996d8075335398ebad287a08de55efe1db288207750547943a18466d0543a5ee60f4557c0982604b0c17cecbf85fe9f619bd8a91d0842da08d5b5e3b2f030b45)))
(k 7 11 0x991ac0622bd9aa9ca51140cbc00a790c03732d1365f2019454c0b0ab6c10cc9a8e8118d0458c3500dbb4e0f4a3a8591517ab222168a02c55378f6253839994b0066c01c93326adb1d0f7265360a9d5b682018450b074be1597a113c07b605686f4448114216059ff819788a005ac123a4c88a070b032dbf))))))))
(br 82
(br 170
(k 6 10 0x29650f0a4260602c198197878ec340cd8cbc1207b74a2370dd5c06a6424cc2c040a834bde401948290f3c959c2571d81da7f8fbad83b2bb25fc0887f4d5ba821279011b)
(br 176
(k 6 10 0x160097fc6c5317e801194300b014300243851d0fbb713f4198184c04998dc042c0670a1e065eaa27e815af82f818699878a90a9526b2103130dc042c3c958330f032f4d)
(br 164
(k 5 8 0x40446c0c650dcf2521b9840f3c81a21097d1b03f603110b0151)
(br 182
(k 7 14 0x8650480aa806ba80a681ced72d0f5090102b0cf385404178b53ee37017306ee70a80a1809010d5105a071786e16029a1fa0e7511b2b06c35016bfe2f5376539c2a4d0cc169343c3d60c15dd2b01c3e8dd646c161202a615c380d2f1ff50e13068042c035461cb6091b03)
(br 180
(br 194
(k 5 7 0xc312cbc3c0c81429d80b6b3c90902158641c09578de6403259e4bc00f943d466370b01)
(br 202
(br 206
(k 5 7 0x127d46cac1b03af073090108602088d958360646178120243d74c2b751b81)
(k 7 11 0xc682008c8017306ac881190fb0090d2180a982e5cc2404398493f54c0d878361206aa1548c27e84602122bc3036462a447cac37d1913205838084605beb6c28ea0b0ae0b010700f501091b539d04c362b004564606c0155237f0021a6e00a240581a30c8c3d46c04243192404091b2b5309211b680846370a0d809012f901c120084c2c1184823096f31b0f303df))
(k 5 6 0x1009033301e090335004048087e8124fd537d55)))
(k 5 7 0x24ac6c0b39c6c110deb8168602d7c41eb066b01))))))
(br 98
(br 94
(k 6 10 0x1e4851070bda3d1b2a96836b11ee38792aafa94c3c978ca408de2b7ffe70123b0395afa8d9ea2830c2869412187d8d8122b0bc9)
(br 70
(k 7 11 0x692f0ac00bb5845a9ea66155149a0742e3e22a8aaff2a605e0e14b46f1c494792b0bc04cc6f1e4bc2ab7ed9b87a83a04b6c3c9597a9b1c548047724b90ed2ee81b0a958ae1925fa36121979c5ef21840e9965750135)
(k 7 11 0x534536a246f05c2b6f6f3350ac61c90792b4564a9a1cab00514f4cc6d1c4a65ea30da993166e1b8cc5edb1e42b32ba9a8792b87638355343e48332f004d479a72acc38e7a9ea1b71c0cd3437024ce0c04330ce0c6d0fb1e8d969d2218365f8798cf30f36f1012663783dd05e1f6d23a61c985)))
(br 90
(br 94
(k 7 10 0x6f346a41487abc82f7938865e707aaad2de4a3441ad21093e14b4b9dbce2ca5485e1b65030f0650f1b051eb90c54bde4ac17878924097bc82abd0449ffb654d0958648fb878690ba90327)
(br 202
(br 161
(k 7 9 0xda02350444fb6008ac271d8fe056c351943a7d2d0b48ada1e1fa8bf9d3d0d4810797d28c29d1640fbfbd956901eca011e40215dbcdb790f58300c6a0025a6d790f56b0dab679dde7254272d06f4a14c381f75f11e4049efc3289cb437950f70d)
(br 153
(k 6 9 0x54898d6330f2103c0f3fd9d80f69119ad5c2d36ba80f56ecb8f6a4040d3fd9a40f4ff13422689695826d10327)
(k 7 10 0xf00b28ac5303e1d14129086a635495c0664099085769068ae0d0715c5404228d72e424b897576317c6a4c3158d4ec043c08f9c49152b01a6e851eb280d4587c383de733c55172ef25e08a195bc65cd432839683220a04328a976d0100e5a2b2775)))
(br 214
(k 7 11 0x3d46a5f86baa0d2697a2ccfdc8db26a7caf40e54db0680d4101984cc610f509774034cc6a3b5ea0acd4061ab0c3e486f5cf07a02250f71d5343ced802278b069160e984343d4dc195c80c0183864f413dc80d34cc3c97a64031b352d)
(br 70
(br 103
(k 5 6 0xcf790a9520da5de404260c9a42aa54761c4d970f)
(k 7 13 0x8d5281716548b4da15edaff85714938680d07dcab48970cb48572d9e4049c234bc36f256159da158741b630e9ea6640802f20c9234097bc94857d30ad8c6b25435e46c1680ba84e098ac4f5ea439185800b7ab8016905d484aea0d81a5ef26e25d5c2bdb05743d2a2cbc01068dbc9987a813ba84e16069b993ca9a55256bdc0368a56a627b1dd))
(br 34
(k 6 9 0x45138060aa1c06de66a3447dc2f7901a6d0e87c38564f518c020d452707dc9f206663c83cb6b51b62c0d368761c06068be2c2032737)
(br 216
(k 5 8 0x1054a3d458340d15495cf17ef287a807a7caf595466a2541b455308a567a27dd)
(br 203
(k 6 9 0x65158149a8cc3e1c3c9782c9c185fcccb5458c21a6f4a0c3ca30999789add1981a6e163080cbfe379229857bd6195)
(k 7 11 0xc91e88b023c89c3cbd81b5e7a66369a63fb7b296d4758b295921a6e104f4756e8d7940dbc9d4ae660a784a5b51d62c790d379f1374dd53374a64e5292b1604cd4dabfe13869b80ec94a8c9320d9a834813e80d457b2f3d00c4e138346a7a09c8a95bd6fb0d61c15c3b6dfa80f2bc38ae430f506aca9f217894191e87a87a5627ddaf52fb))))))))
(br 170
(br 74
(k 7 11 0xb8b1fec84b14c4b59850330bd8c905805bc33004dc7e1e1384b3701a92f03a6e008343d4d129c053d40041a6ebe20687a81a6b3e09ef4e75e83d4013ff052362a57c41ea039e1aa21ee003ce1a2c8e705808a9011f10d06c092daa405c544270097c190d61004011ff9b81a0fc3cdfa26600ee8edf8a2011bec08919ed640c0dd076c372f1d55)
(br 146
(k 6 9 0x6e5fe2a404dfae5f0bd521957c41ea02438510f52f96b7b982d53458ca0257ca904836b2a25a4617bd8820792c465e344bd9ff5f012a637512d0b03)
(br 34
(k 7 11 0xa434e23c89c040e8081a6e158046ea21fa141fd8a14dc54a5c04361f82c9d457c417bc816123cd4eeb99b61f84e1391a5c1385a5e7dd446ebe2009bc52005e4bc0d1b3500b0901dd9f079732b1e5bc1b715f)
(k 6 10 0xe66e09d4e2f0bc3d5cd44735f06a1fa1e42a5a01279f03d41d3507e44fda0fd9cc00cfbce36272d02283011cd164f7aa21ee013b18782af2465e138a29f010b4d))))
(br 146
(br 176
(k 5 7 0x9fa2f885033308bdb03130dc042c548045f0f032f)
(br 174
(k 6 8 0x6693500cbd1ab76fcd26e14cd45307e06fe664ffafc8b6b399bd88271bdfccc6a5a83e5721d379f)
(br 180
(br 94
(k 5 8 0x2a46504813ce156f0099917a6b4415549385e0be4bf942f8d0f03)
(br 70
(k 5 8 0x1166ebe2025bc431443dc041b87d87c5da07d9141ee2a4243f544743d46f228123a4335)
(k 7 12 0x240c1d018fc80935819a8023529a2cdc0f4059454afc049c5f80802009bb29ff8de378fc8de06c641b0922dbe7a021ee1ea118647a27a832be207edfe5be607bcfb87ac184faa98ddfdc22ad6bc6e967f20fc0fa95f12a41f3090f52a4126a1e622c46161b01246a90f5025526ab20607ab5c061e412020d4057fd7d43500c3d79c0f5941202038b6b51)))
(k 7 11 0x195b4f6008037bae00a182f0f56e85e3ff03d4df7a6d5116a1e8ab78fc8be2ddbf7313f46514c8212debe1a882549782f92ca08fc86b7f621046c156d8442c148549fe1e5ea22a49c7fd0f5f0345))))
(br 186
(k 7 12 0x1e5ea211b5ea20a416a3b38e0697c07c404221aa21ee3581e6f019bae2361a8712f1aa880885018e2373e82d444e1a388372ad3a4f142b7d440434471c0d0e88d31ce91a63d52741d3f3ab51a5bf)
(k 7 11 0x7d02594351d5fc7321be823810b011845b291846c1629c0ca701b0801024846c5206e0222161a148fa36e37e388025f46c0f2b85808687be396a3f94e740b18d7c40935d53645e0d94e75567e60bdb3aa2987501979d55a78818c6baab501e9184117fb398026b71bd0f7a5))))))))
(br 161
(br 96
(br 82
(k 6 9 0x5785e1f60251c9fac200be80f0311c25140f983eab6062047d4be1156df424b43b1a4060213f442060ee042726cc0fb80a1c248591c1f7010908c4b03c8c2c09210395)
(br 90
(k 5 8 0xee544aab808645f3d0043d4228f445952b4f2a2024e0d10edfbf892a3da10f87)
(k 7 12 0x15c9fe3f64107d083f60fdcf808024e03d4efe239a7e861c611840480bedf810b98087b8fe0b014bc8215d560f2f20e8d291a5100cec7d1f614be10cfe48069f2ad4696cc008589fe354701257230381356008ef5544be1d85f56d5a53d03e40161001090d3d1013751cf08709a113ee5b4f9b808e8a25b039569)))
(br 206
(br 146
(k 5 6 0x17d00d2d023d8f7634a0040523078186f23001d3234b092d)
(br 98
(k 5 8 0x3b1a850331a3e019431fc952d988a229df68610ee491a0ec3a28872fa5b1)
(k 7 10 0x71c764876a59f0d307d85e7e6e223b0e38e2158defc07ba39c4febb34aa2234470640cef1c4b80a343ebf9de48030ae8e868a2798014727eb0e38432b0495e8116d840cb5447c019d8352b4397a07921790e6b4a00cb42d8ded10e0345030d7ce97d28079aebcbfe5601e3e65b83032d5117)))
(br 85
(br 88
(k 5 8 0x2e0307e8477300c86aab709c5ec40bd094e862a81c28aa23b481e271751)
(br 97
(k 5 6 0x1fa3794e8e5080b4850808b9382ea10964fb6a707e20f011f03)
(k 7 12 0x6f3f885509a118c0c8f85aaa12020163e556f90960a6fc3318184e399c4c78531d7c5f3d1c4fe20395690da3a431da0fd0300d7cb55409b7016a581e16060a6b0079216aa808f97a8a507c2c114197154c6c30b4170a0fcb818823208edaa20787a841131bc3e5c3229c140c4702daf0b0327531f3)))
(br 228
(br 74
(k 7 10 0x708448211c471ad56d0ea8f0a7a5987b555997888d7531b5546943d1447d07118021ec211c4701615708e0a2707c041f030925c612311c2f1f7048083e06c72a3e8356100406124bb1ca81f07c8194e0c80c47431f1db3c9)
(br 41
(k 7 12 0x7cda01968280b1081946021e00d5403176f07ddb616a3ab93e00df9b616bf80282aa00802e76e39c2d55104642d17a8fb808114ff1aa5c6bd9e49145a063e121bc1703db1bd1c12cb89d5c368b41415d18abb61e3ee006dc108187391ab8ff46023e12c602c288f9680806424047d1c088951c27011775)
(br 52
(k 6 8 0x279f11ce213b9df81216b58b1bf0267dcc630b4240d54573a93e00f38daa77309b703ec030ed99072a0080c5a95551f)
(k 7 10 0x950e9713897b1256ff4d912ac2474a4bb24c9b707dc7f19178d294159ab6c5c2755af7909432974382e4eea36cf20b8023e3ee560472d73550045c9c139bc270f05bb60a3e6060daa22e0b43c7e5d8c9f0829f53d0df8a1730b40d541ad8a141683925933f6e15457421f4642d550101f30583031f09))))
(br 239
(k 7 12 0x2411b18eefc4702403272d5500c032718443792b1721ca746a94ac136e028564a158794203091f03ba2239c4616889dcc711dafdf81db3075ac7ca5438f42b1082b46dc08212de032d27eaa97a86dd31fd98c1211c140b8295c6b631db78ea34544ec3cbc0f048bc7d3195c12de820f48c3d7d4b0f4c6092169)
(br 109
(k 6 10 0x1b5451e043512a5fa3e0263b241d074bd44a0ec2846a27a296cc7a51810b72a5102dbc354761a1144aa3d17c52e2aa8cbe6aa70f97a80b1f5b03)
(k 7 12 0x27c04a7004d43c3fb0cc35159b084697aaf9e828daa75b0146d5b6314fa23509d1cb62380200bd8fb9b44ba8954bdbc2f07a5e3ee1e760bc9597012841a9b8083d6d284bc220ade29cdc6b0b3794e8eb65380bcf809787ab87a53d280bb3c975)))))))
(br 153
(br 170
(br 96
(k 7 13 0x44a1c4e1d21c02276114a414510586c50a1394b0ea25089d7c20a1f3c18405a109411d9f047452703e1c5c2f2085e411f11443d04d08e87f11d6112c0da40e74ffa11fb0918428a7c26843c022b4510923144513f92b41e5e7b4b031f)
(k 7 10 0x9da200c8caa00e12460230b446103db410d1150576cde1848c8eae0048c230460b0e2a49ade103da22b84c1e0a11d849cfcbc050f805138deae5f87cbd468b6c5c3f5bc227c3fdb61f09530aeade11f80614d4414034201b476c011f154d))
(br 158
(k 6 10 0xab05edb9d5ea8806abc911adb17ce8a6d56d0da0abe7a368059f73d17f3a6d27695443441e07affbaab54c00c9c0305e11d8aa68b8a607043abb3c91f)
(br 167
(br 82
(k 6 9 0x49191c0903050220d2695424060229804049580c090180a88b62984aa9685a853e830c288d8acc078699a2d5f4dc9)
(k 7 12 0xa29f1440c1ea8d682a52a9844512f87a7e21e89c4100849196d085b7a17d0c5ada17ca20a0691a7551011457a345443694428077b6792d209c6eae1447cc5187ad325da1383ead96ad2a882fd34869eb08138f98dea2fd5bad0ac050303e6064e7e755f1096a22281b4a3d0b545841d41eaa35a460689a5b0adee43942062840c9cfc45c02406845f0de0a012d6db7))
(k 7 11 0xd130ae0a2a15878861d8a84ff690d01051afad368034b26456a29a5a0035b5ee10ec27754d1c2759fbba50551548c3c0113a495ebcea0bec8e92768a0788a2cc3c3f137f1840f87850308c922388c022a560c28a4d1727c90dc49e11d826a8d2896512d9921))))
(br 149
(k 7 9 0x538940f144dc01529eb48ad1705d4e1a478707a2e010c20a0ed422fb68e4e1a4138aa12965a024fd04e094b0dd0e258486e4eb6088fc151c1c3fa94a23d01004012d1f0028097845440e83ac600b696a68016d04f3ee255f3d1797)
(br 121
(br 155
(k 6 10 0x22f002ae7f67d25c512f2d09a411056a16869b8f544411bb1908c77d07ada4d2090a4830b78120217c3e42118b81ca80717a509c092106a126f072d4b)
(k 7 12 0x2280a8ab5e1f5a79230150fad3cc685dcfb87cc0cbbd90066a019b85616607935e2a15842350a9763e60ad68187c69f8d611c5634ec1b9089701af12c8e0adf784009443e554721ca2c94b8bd7d681d211842bd7218bbc8289e9091cec0555a06bf62b3f49))
(k 7 13 0x63529a20d0189d14ad294342498cdd2efee4bb5a893a214b9e81a0dd8c92fee00d45ad3439c0c34512b4ac1703011f01a061d0858cc2066941b8680421d3c7511eb48154581aa8556f018fa4d0887d072d011ec0058cdc3b568773ee0b5547685234f47cc0c3b3583d17790fc1d1755872540601272f0f4b)))))))))))
(br 192
(br 157
(br 174
(br 181
(k 6 10 0x198fc4bb7bc81e2c92835e72d844b525dac94140b258313f1d0d1a64b250893b48310f02894050664ad71e36cf633252717)
(br 161
(k 6 10 0x9c0d49125645949b293a7e1dd6c188a4343e402b792574129fa825643a92c259404ce83dc7cdaa7474fda419878330f056f60b066b014330f0d04bb60d2717)
(k 7 12 0x336b00d7e01e0d641b2a12e1a7512e7f6d98f70748b48039d6c40c1995922088981b58345e74158b816d71e328b26503418d64303f4d6073a009235314d3a265a6de1afe089ff385ecad21997ec230ce6522fe971bc560d5317b509291e7328330cce76c1a2e0de9eb3e4f8e69f68f0ff0fec307022267f32892130b4fb47b481a19ed8c407488666fdb25174127)))
(br 162
(br 175
(br 116
(k 5 12 0x4981044131c8aa645722035c8c78ff6c6b3a36ce5354e4a01ffd74e0a9a434240331)
(br 204
(k 6 9 0x1dee10173415829259a3df680a1966ce8563047635ad8281c1d88922fe9465fd7f7022562484af9a981f4c8484d6b25874f)
(k 7 12 0xb81b1220b6a570615815ded64d864121a13c36560d8fc4f4d091bc1a0ac8d3c0f1b190fd3bcd60486435a4ef061c88ff32de314d05030aced15828627905fd5197ccae0c15df6a2fe8252b0c8f982a5b05612bfade2fe88c3fa19334829b469ea6488ec36488edde6f8db59224d7789a76065bc6c34193588c3b4d4fe5)))
(br 179
(k 6 11 0xd836392785b378e46ca70ed353cfd44f6707237122feeb69e2a4ac5fd391beb250362e3f575988358e64439111b0398d53c88a33ad3a687f2509966492b114f09)
(br 173
(k 7 10 0x59902151acc86c88a046cac08818164e260196c824f0de088f698d829cd5b05636bfa17d41413e98db36041d7349eec392789e2c93c7c5ec35a193c7f393f50bd9cec940fea784c0fe9dcc8761b8109)
(k 6 11 0x1fd590685600c5706b20d050e7d60900d6c2517270a50e2b04d0e2715f5856121595c9ab65fd4f0bd8227848271731490352b098db34cd0443fbd8248d9a3702148bc9a27495d))))
(br 158
(br 116
(k 7 10 0x1aedf3e0ac774f2f5730566705706061ee0e63e2df7e1ace6de2f4ee1632c1b540d364c1301adf32489595215bdbac54852f60db3faef6447b17a6f91ebdb25188110c8ae1129951ec163d92813d329911ec4f0b077717)
(br 206
(k 7 11 0x3f0953c7c60898317b251712502379fe405317f0f62e9e278366713c2604333aba194026756c4687cc6e4a091d4f1f014cad27583d82278cd4f7b06502a11486fac943fcc9a65d81051791)
(br 126
(br 82
(k 6 9 0x1f31d73477225d0261948f583928058f208ecba2047675dfb5c141c541dc897451828823b2b0709)
(k 7 11 0x1517f808d084aee0a896f57dc509ddec1512deefb98a39d04a6f5717fb5d3d4531f10133a3b3e0c9ec11b5e84e61fb5e87b80950bae740ece9789cc35875edfc989f31a898912ec0891812b2444b5d9906c82488563c5fd0ae7838289f666a563c19530cd91cf19b224b1d8f8bd80e1f51edce911beb2517))
(k 6 8 0xa4812e84a1302ede764191057783648b7e87c05170e80a1514836260a44c074c828f81d05179d0d))))
(br 126
(br 90
(k 6 9 0x25191ca2205574921153244070c8f266a64a5628c961c15e7c7fa2ba0c49935b1315c5e93cc963e2f60e6f7acdb332527)
(br 58
(k 6 8 0x3ae8c3a04e13df87fd1de8960496c455c048982b09a98ef1eb6098ea48d9a73b864771ba48ee398487246371107)
(br 42
(k 7 12 0x9b15de84d03ce8bfaf60ac0e4b7b3e23e84ee0adeb98e602534f73e12ded7f8198f1f126c2519015a1331423f33112f5ce910333b164a5607c67c3f6121fa134ac5f08d4fa68f05f91414d09079252b17c0729fb74c5f1bc693424442b29c4d331344425243b8fa8ca985728dcc4c75d18ee3b83b98669cd181e7c9453b99b6359f0927)
(k 7 14 0x4e06d3de8162b855ae0aafe9aeb6a63b9d6de2bd8f1dc774f329c2a0a9fb84cee2bada8d4c284268c048395d6ca302b460e518553fc2bbd330cf297a8123ae617f80948af419588fce9d4dcc04c2a0e121b9e02b06121593a125fe21d5c5fe4eeba7a86f153055227737dc78f881a9d1d9f))))
(br 116
(k 7 13 0x2a35093f0038b88924248bafc97d44c1344c923fb07f42692c8bf8b82b1304c12771518859985b7f12594912b9245ca403924cc6ebb3f410eede1984ce4bd07924a425b78a41112f381488853860e44c523e2f62f49463d62eb20b6de4a095bc52ca04dbc522efe3f0ccee131885e68221fd072490f908bf99411889f8912b18811d31f928112977171b)
(k 7 11 0x5922fe00e165e83abfa2e663f2b174221205822ff9a328de0895bf8927e36608fc0b016036f7fcd0620607e0a2256738fcf265091b778923f1bc314c932137f03cd026065480c2449025a63f112b1b77c1ac8664c82622fe01c551611091bc332d85813117fcd0660bde00c6e62018282631091b0d))))))
(br 145
(br 170
(br 126
(k 6 12 0x2088ae45b2503ea25272997052df214a08d808a5c4a82aeef1fc4241babbbc73092f504f9c09669c8b62d97a80aa7bd4f8139e170d07)
(br 116
(k 7 11 0x52323704c5214cb8096f071116c0fdd24545c17070ba2a0c96c0c2ccd046f1f86f1c8b87e16261fa440a45f1c167ee038ad3ea9c546216ba660385224e381c5c473433062ba3ee1f47eba01b02ba5a3301a032d00f9c1fb01a388d1813035b0c431031a2411129171b)
(k 6 7 0x182406c0e22060a02436ef0360a1fa22b219b8413038889711cd7781888828095d0f0dc1203131b0d)))
(br 82
(k 7 10 0x1c343c0a0753989250faba2f8fa84a78758fd494b511ccc3c643300e1a6b13031020e123600e8e1e790670a0ced4dc1419048b60988818de3803b509d3b0f02868290387dc073f70c9284107094f97)
(br 74
(br 116
(k 7 13 0x1223103864291f87acd0dc880ed9248c8889fa31038470948f22370b68f660ede16dbed60f3f0d9d818a7b9f862364682e7fa522d8a446071ecbefbe1486a1bc2deba4282eb6048882a2385d3d43cc3927ea7b8071105d74155b6f08e7677d196c3b173fd330060cd5c1e2a7794e3866ef215a67b214ccec1c475ca6c110303c9113291b2d)
(br 141
(k 0 0 0x0)
(br 161
(k 7 11 0x94095ded6f85deda506e4b8e078125a07c97694139700b8e2d0315d6fda57f501226075745d8f7708780f852ee386f4a7e61a0522e09adc892e198dd4c03d6c3e5c2251da5024b40505c941f9887e3da83125198445b0a4e1471bc521fea387c87814015bc5c8e26fe08826251754994311984a1311473fb3d)
(k 6 9 0x199127f8e1781d9c150178e6219838794a0985e3798d2cb8cf0b8a8cca331c700c033f30773e4b824fea221a12818b7a051c1317113d0705))))
(br 90
(br 116
(br 164
(k 7 12 0x3c8f59a334464c66721f89e494250f500e33391e86d5c2b878a4cdea1bd746f239fec181fab9e504331f892f39a3b9f00eba24998910724e68ba7a214ccef3c2b918fc2b97c41eadeba0fd059a66199d87f8a83209d6826089c91e4c20d1c3c9f39335b07c4378abdf8ba5b0547cdbd5aa37e89e63e2088b41fede39e168badfa088b57dc3c427d5ed744fd2445f5713118303)
(k 7 11 0x531bbe1119a0885333b070c4660c4ea7eb3a188ccd3248117b8d07df1b0b61502d9ea383d1501b7888987a370ec81931fb9283c3d128dc6f93bcf29912442906c9e294f305794ec912463cdc1c04157030b15b1fade26055bc941b315d97))
(k 7 11 0x2eb78245bc1e5d3c0f503ccb81c643d5bc4bc8922d606364bb1c650448157970e9e80227b228b07974f294299100e9ed197244f28168904f4811779d2232364a4b81a760e89ef2e23818d8780e329e98e3d1b80ea512215e0efc4f1c440c251887a2a33644111e8ae782444ed4133d11039705))
(k 7 10 0x9c0ec9ccc1c5e01c1694057781fdf4ceda80337ae83b6f07279708e362746ed41bd511a8e019119d094751c6db40cce93b6a3281e273470a44ec8a2c1d3c3dc1aa8e773a19d1c1e603a3fc1e69e9e22e82c0883a451c4d80e537a9fbf7f2e0e4def2272bc115788dbd641b053626e2ba9d75941308c0c0882b78583603cc3dc0f3b1370360a271147c73d)))))
(br 169
(br 127
(br 186
(k 7 10 0x9d97639647b5386f9d2c97b298260c68580dcecbb1cb231c7b3fb2c8d8a5945f51d7342da40d90f34c10d9a83fb1b11178b501c1bd96a2d5ed4c3acc88236cd46ced28b8b5110676aa6e519a3fb4588e3857a08d87b1bcd0a466a0bcc681aa7199d1ff)
(br 161
(br 170
(k 6 11 0x2fa8c37f1ff38792b018ff807ec0e065a11233e8f6012222fb968191c1ac87e0bbc81e79048087e064e708de813f004244084a987e0084e19322705c011f7f5370d)
(br 162
(br 111
(k 7 15 0x13b06b20f93e2bc18b8a32b94e5fe1ea9743b500c121a05cb49c01b5b944e127b5be1f71ac258204cfdaff83204a9832d23993ce8494eda89e5c079d8496d1aba8243d53fc378127fe66078d2de090f503ee3e6907f8090d9f219a827731a5066b43931fb12fa2411046494330c84edea27cd5263f624c7c6b2e064b41aa73fb9026a2f0f579)
(k 7 12 0x2d9e41fad194fae5188119d196f5e84270ff45bb5165ac11270ff0156b3ee6198ff44a2377c224e2e56024b4d10b5bd41107a9e0cac5e064fd0341312b5812079d8fb8d60283d60c791d8b5ec7ea3c998b826055b6f))
(br 90
(k 6 10 0x60efb8df6b0ed3adf275f50ea56158040ed407a81ea320981da96a1901b5f384e1a1247f76a279738582005073a2db501e277f4bafa80603d5bcad2e16b5f38839d13b4833370da5)
(k 7 11 0x9d7fb51244959025949fa049fd28f60ccac9fb46044ac116f27ead809e70ed94071c8300cdfe76b0190f53990c04010060c130fdb581da807da818640c833024101090d004832ff61a5a08c279c0cdab280e3865b5971f))))
(k 7 12 0x2948d942308c7cb42d3455c5c8119ba8691f70b84633012f04c074c9980317839f81752dc8090b95098a4b901c5299953f274114a33e10541a1ff52b1cfd327503fe0ffe88cdd433548581782020ffa64110b02d8e27ecf9f9720ac7e172a66134fc4c9f34a5032022f05afa8191a93a1fb4bc980e08097683a943fe0f79b867fc73f04e9219293b)))
(br 133
(br 90
(k 6 9 0xd0a43d15010043fe0356a02da1be64565c2907fc52ae0bc4b1901b9650521e1e93c961c130545f1a2ae6e260a0f42c1928c446c6b0332e7bca2d0103)
(br 82
(k 7 11 0x14675976386e03624b52e0cd047fc011512acd0b030500cf20a5b49202124b56425db4920306006752ec76b0bd32290d3b0b44b8268c041ac1a1265011ff0831ff0114611012d031b04d1924832ca0c8cc24041b1d968924b12c942a99974f)
(br 162
(br 83
(k 5 10 0x5b7c94f1613129ff4646f15d129b06c0c04cc5c80c6cbc12aaf12650129)
(k 7 13 0xc948bc0d978fb80167e2412ae154d817cf95ac3f706065ca6c5a9350cbd832549bca0996818fc81229cdf1c4d9360ae627cf819751377a6ed6a6489256a1ae44333ac73d0ff0b2e62780ef49a0c9360c844254c11970651a7b3a0a4036f1bb593f94433980cb24f2d93010ea0880c640426150b))
(k 6 7 0x24540602b3b6b2e004076a5a13c15e509e2b3b2e05e39e8064d8649b04c0e0d6429008a1150b4f95))))
(br 162
(k 7 9 0x2c0b1126ca708858383f72b4dafca784a0f8492d032b06e0e810101da2138aedea4303391b0b492111785e119519a16de3342e04fc0084c0c91249792a7fbef0023d071bf34131e92b9a1e2488036fcd6b0b33)
(br 170
(k 7 12 0x57a44ca0750e0333088b82987dc7ee2a560fd222a0603b7e0e87899a085817a442c03236f02c9b07179f8060ecc8d8360acff9a169b83590cc1b83c4cc2c130dcce640a8133f7f4b85833ad70cce6867de0e8e46c341862a6624479246c4fc299138742662b9a1666836b60d81cc87f364e0cc04b7c95a8904998acc86f24512095f152841a3a169b4f)
(br 90
(k 7 13 0x331682b84c3d40c6c2d0df2e2487cfa1e87d4b23aa1595e916f331504c6f332442637998386e254b5b0576f12a79aa7a378dcb4745aac60c7a5e96a5a4e169c82d271eaf81cc84f0f44f5437e6b84fc0a80f348c3b2d00c138a88d2703a104ccf150da50fc478e160f45a991d03606a50775)
(br 82
(k 6 14 0x264c86ad43705802ea9e0ac076f9018d833018bfa126ffc313e140ea7af96a048dd18df1b379906b4d1fa08582d5ac046c0083a7ba968851b8be854bf399664130bc7)
(br 74
(k 7 12 0x741d026161b3a3f8fed405ea9ecb89b7d00d24b79f6679c99650fc2f1c0b04c7fd23282e34038bc7f9906d331fdbfbaf39943b284031f30077e1b9a16df4a2640a8241c5ee6de37c188d411d83a031b03a036f59244473ad648a35323b77806019c8d8681e24f5234761b032726c5e006df3275e7204de3f65b52d)
(k 6 10 0xa875fc993286b0185e6a98831d0fed4098593cb96a0cc136a460ec1c5e7e5a6a8812643ccea370f70d6879d5edfa7865469be76941bc73d))))))))
(br 133
(br 181
(br 162
(br 175
(k 7 11 0x2a27ed9220da276c7dc82030c8126192405bd44c86c240c825ac091de1e321a1e248abd1e7a1871f221bc35de769bd404640e740693e9c0697878ae850642c2942c48491b1247c0c047ec478778780c3466741243c91190dc7b3)
(br 164
(k 5 9 0x2a47a8f75f10b012023632015bddf3207a249d0fd8ae31df96b04b260de1e1a1b357f2f)
(br 173
(k 6 11 0x16a25c3f7b20feb962e4c6a008ff721b251907f41fd6f21606645717d423afaabb6893028ce0c80bf8afa86ccecb80206aed619f440533a3895fcbc0f39e6ace2539536215fd1619650129)
(br 259
(k 6 10 0x59a3c6c916124b9e8083c1480b382fcecce94e01a9036ceec27848f63d7c4338f51a119d93)
(k 7 13 0x1b28f13eec0f3387a090442cfa2765c9bca8f0d67ea0a63dcfb877602be2008019d6d0978320dac042508a78f84a2edb404be4c6d2d4bca90445e9e60f5381fd25c36b3d9010b01f2e53dd9e94e12008a59d7c405808024d1f06222dd40675b425176da025f260349fda4d1fc096b19c7509ed3ece89e378f1a65e29bb357fd)))))
(k 7 12 0x3119a505e0040dad233b2e638da10c72016d1b0bc638f3a05e8f221cdbe8fca23e3cb9e806034df20f09062b649031b052e5919701901059521fb2f01acf32da03404c400858ae38f9762d0523101ceaa694019686203a51b1322b8e0543ac583c4ada008140e9400b685453220a4f79415c79717))
(br 162
(br 186
(k 6 10 0x2bc23d307ee131943027a61fbc78279a9ec63f0c4fd84e3d2447be0c74c32699fb8da313d89da962e502f0cc330c8ebfcc37f3022bd0588f0e7e40f3870cc3198f9d)
(k 7 12 0x3f74483589cc8182e448de170399b5072d60d0e61c07edcc732ff010e602d60086848491316ed49d30c931e4294631d3124112319b5011463117866d44976c7b58a3b54e86818dbbc29c4b46950031e92058cc482a0d8f93f60cce8150b3f72647ed4c08a493614243787ee8c5225874f))
(k 6 9 0x5281816368b9e8262385e74068480f0d0300c5cb457ce8010317a51b02dccc48286287023b55880848d85f1c05818339a0040c6c1505537321b4f95)))
(br 186
(k 7 11 0xf12ddbf8e1532490a0fbb0b01faa6f9a63fc0ca38ae00bab483fa410c8561e2f3a6885ce10890a923ae685a98d90a3a82d1c2e0e058da8e059aa6d3da3b484a2e478473a5e004d5477507a50ec112bd0caf14c8f7cd334e9cf76a0cce8d90a3347f51fbe9d0b1ff)
(br 116
(k 7 10 0x8c8b917071c2d208b542e0f4a0d81b114f7c706181aad534de10b17e872fcc34f878f085a0802473c80d010903422187a6167d41e11b950920097ed2a821049b0a27bf0847342c81008d43b2b9e69c0cad8a16b03dcc94b40141384f209111b1ff)
(br 206
(k 7 11 0x11c2e0440cb4143fe0371f7009782e385b12a393f49d1700f56b11a393f400a393f47f1c112d9a65612da63ea121915e321d444b6062e5a1fd8575e1d824af4fb7f00f2b21c0d3ecffe5e16cfe063c958274c4115c1f8e0796c28a7af191ff1b)
(br 96
(k 7 11 0x30f8654af06f2bc3321c2072a5e26417340bd281c17c2a743f8e33492163fe7604864199f2154bc24c864c716818d21f095b02e1ea78718e1bc5baf375716ce612d2438645c01864048715dcc247dfd4118785a954fe81c237f03022d21f0915eb611199d1b)
(k 7 11 0x1d09f0ca8583fe0ffa64ac1901cd00a3fec73b1abc200e3812044279c09ad9508efe004ec1787bc9583b011bde46466a55db1e0463c333a063fe362481c2b064073427b9be1cc3e131c3fef20031ff638f9b56c4a02760c9be5e76f29db4a0c9682f25095a71c25638e5df11e23da2190e1173c71ffb11b6b)))))))))
(br 180
(br 145
(br 116
(br 161
(br 90
(k 6 8 0x1e16c3c0a0e01c3ca41fe948765b1a6541c9423ad8116f031e4a44c2dab8439e4f50840c2914c110d814731)
(k 7 12 0xd41894a3852de23814733103094625b0424686ae8b63b20516ba0e54a28262206aa2a557729b1bc548788373ca407831d1bf9b7a9fe96c135d174b62d89948440da411cc55418dc822061bd8f5c310c4ec7dc1c23c6b9cd24501ee41303a327cd2035b95))
(br 163
(k 7 11 0x5d2d8185b4f03cc7feb9470140cf4278445b294110ca8290521fee68e0ae53061a1c80f83412fc2c3f1a303c26b606d20fa894ad25898d1391280fab44e4f51d6c1980e046df2bee8a7a1fa09c8a9a20f0283d26a28cc5417ccfd5d22260601c438e03e98267a09924491f33f07fa7a21910939e11034333957792917)
(br 164
(k 7 11 0x22b9b7829310301ede0d2f83b058f888e1fee6146e6930f703950a9148389faaf062a4a43c4e623aa4293f900e52e61fe078760e27c81f37f30fdb7a89fa15830f70d4537e06d2198450700e72662a2d9289f37a096c0f101e0c0c4c593d87fa778384d5c7b48bbd3d43c898881fd3fd099b87d0f03cfd4efdf332917)
(br 167
(br 187
(k 7 11 0x8147310cd6c09b48621317030bf29e778643fa09c69187ae55d8af419d34c1f58d72aec41018e675fd401b48722fbe661ee1c863410309876467796e5409a0bbc47b4c1e67a27a08ef7c09a0bbe545d7dc1c96d3c5930ded14411caff4b6661355)
(br 181
(k 6 11 0xa9c80681d10c70211d6ce53cbb10b7649094811198d7df7c5c3912b482abf2e1293458600d3403692ecbbdf178533)
(br 175
(k 7 10 0x26d5c177d13d1c6f1be847d18d04e41c9fd88c0c1e87edbc0726068e411efaac0da4133bc729ea0e4f5deae7787ade277a7aef8bae986318b69e3ea1cb0c29054e64439093d09ac363413f7134415c80da4bb268eaefdf1785)
(k 7 11 0x1c80d14391330cfa04a6872c6de498c7720ae1eab6b91f54f09ebf23793c315f92055c637d5f5186253eb1948327b054251505de13d8c8a0a44c62bf2378a437c7e952291f54f58d08b2203feac39457b571ccd20faa3522ef27445afbefbf981fe457b177d3d))))
(k 5 9 0x6e0d11e905144c0c2555c0c1910a288a222a13eba21303315d)))))
(br 121
(br 187
(k 7 9 0x1d0a9c6075fd8908eda1d18e078d15054210387ab79ea6c071575c075a8f45c2a9060f7346fc5d5c4c170959f7175f70c4277ede06278921b00c81e51c83a384201838fc1c83998a9d66f1309)
(k 7 13 0x54eb0e854cc24313713c1b0304c360fa7848f45d9788188b81c18811f0b869369e3d330bc266e0693c4f0fce40a8f86f0d6933094d80eb49c63e098b8693cde7e1421074bc1797a9df088e01e14ec1ca7b80e767a0d81b216d3725))
(br 113
(br 146
(k 6 8 0xbc198d88a2f989788e198d83f5d2f7f0302a421091ccc2400dbc1c1f8c616065e1081cec3f760974ccf401b7aa4252f37)
(br 186
(k 6 9 0x399e5de09406ae1d0a4f2ef8d37b58f2494d883bf10818b86f290e8291d210de8e1d1485242d62e96c6090949063a1aef69)
(k 7 11 0x5a9e4031985d031700c7c33038a5a5ac0df8c0e2e8eb48322e0eb84e3c11fc2e01b7bae8f86879b505c2e87a8241d031f0131f3370fc4372f1d0241da43423818372904a6e3ad201902331ba38fb58d8471082a9514662151f0d030d219975823e1b1276ef)))
(br 119
(br 161
(k 6 10 0x1486f4307dca437a1aa86f6d14b49e807248b807351f204071fa9245c3e1ea038a5a4642041dbc2455066aa0dab0221a92048388e116b03)
(k 7 13 0x63570300c34441f5118240322514646887e31088f99fc0cbc6f6d5d064111b97ca857032b4641f30918c63416180cb7b19fb99832220e16c7c2e2f18d120225f19f5a08483a780fab441c3d40a472ae1eaf2124fa0c85ae837b182574391107553d))
(br 115
(br 186
(br 95
(k 3 4 0x1a20e2380e9f2669)
(br 230
(k 6 12 0x2bafc1af4e64f52f4074f4187b86f1c8df061481d3d5c1b1d930bc5d075510c4fab05ef23ee06c3ee4c1b01d3d543d4eb108eb4f0d8381107550906f290e8d80eaa0d9c43b064369)
(k 6 11 0x6c5e548d6720e3c87212759bc7201d5e29e861eb2605236ca14b5b4468d4c1837838da1b48311b1789e0e0741d0f301c070f3af127bae594238d80e9e1ea0384c980e650a5ada243693f5)))
(k 7 12 0x74f01d550a6998c0e31a798e421fa80f16360e90437c6038e3eb4f3ac3f3f51b111908a0e12c7c821564c11504aa23d60e57ea39abfd7d047c1d3c5d13f8c8437c7d2b02108d70254883bf160e36121086c0e8291d693ac8e3e36d606443c61b4f0fe21e486046da91b5537))
(k 5 7 0xe512b7c601f53911470d63e07ee665d1f5f73507))))))
(br 133
(br 181
(br 186
(br 93
(k 3 5 0x6c14a4ae8638e21)
(k 7 15 0x113c6719c64a520a494c4056f50ca722903c0a0600828e4ef42e0207060140d9e07a25cc730ff00c5c0fc82891478471a3fe0326554300c52188a4070638c141525435ff0bf0306d22a7932458648a343fa46718a5d512d25e9d45c049b38c0c141b188bc690ff8fd1fc61edeb3a448a4c73101e066d0c406e25ec62a86202719489124808220a550321))
(br 193
(k 6 9 0x52e24a44932124b14a6d3c2f03fce2d2004738e3e638ff81ff4d07ffb499c78327ac93218804a58e31a6499311b00c69bd4483e630f2f0158e2f210d)
(br 137
(k 0 0 0x0)
(br 109
(k 7 12 0x687ec05320099866da0088820e4c7c6a0fda83404c408c9a418fdf180871ba86c1b1d48393e31fb54808e2f36a0d8311ff11c023fc61a0d854e3548991f1fb1ff4f8508c008fe3a44128046a3feea07ec0401311b7f)
(k 7 13 0xe34ca680292639180a3aaa4331fb01004bfed4718f8923fe9e399a40f1f0d38cdea01bc776c79d1247edfc0d194719886878420db181fd07c3f4bc40ff87cc5c3e02d8e4e0d641ff1247c3404894c8bc6f330bc44140fd507be45999bd44886ccc7ec041ff1be0c1434ed4bc401835906c2dc880a923fe38d247c361407ec04a491e317801111b7f03)))))
(br 175
(br 186
(br 171
(k 4 6 0xe31d40d149b034d355155fcc0c6c3199)
(br 119
(k 6 10 0x331286488147f239daafc0c018071a0a0647fcda01a79803a356c18191ff36a180b482d82805a4a102818b91a1900e64ba2874d7a0f1b55)
(br 223
(k 6 11 0x25143720236174046400848367102819182a691c67b11c19140a077a5fd1a400f18a836b617b8c2296c960236061e0c89f324cae93219e389)
(br 236
(br 28
(k 7 11 0x1c671048d8e36ff5797e464911c8a5d48d0a60c3c7d5d85323be0a4644dc8abf7c2343e4444809c61e33ca06522020ca450407c894e187997603f8f64232441ee488ffecabf7c188089e9e2ef06236b60fff1f2891188a78f0dfcc892270c8d0fe9fd81443005a69c435f6d)
(k 6 10 0xb90a8e6629b1cc240d03f27f20ffb8dfcc172447fe0c04718be41ff71bf9a182818992330e44915d08cb92840cda9b7f90ea8f015fb188d8e61c91203260b686020d69e35ff))
(k 6 9 0x992648f7cab4891574e52474c75bb2477c19ab00a01af0970a1fddf12f4c8f8c2d9b405361183c0c06808e406123648974b9188d80a04a7f184718955de1e056f59fb)))))
(br 126
(k 6 8 0x149c62a9b09fe751f0b73e730821fa1f31f0a3eb994ff1ff090a45e12c7f8c0244b473200855725b191ff89)
(br 146
(k 7 12 0x26448726f9904503c3062266e04c54642d7400f0c4cc32309a3e23098c87201a388e4a06e3e060b3201a241b8198c3c4a523fe00862691904a47a10daae5b5c89f731b43c47c51ab9d4fe57e20239092ac1e03c4c14370dc9f6ba1fd8263e23d311e34231901031b)
(br 96
(k 7 12 0x7849460f037793603053bc03078d8fc80601a0bbc0306e2f9d180ab8318de8c7fc3c6c9b2640c85a42116c65362e0282854651bd8d8080b4110898181fa21095701682ef893bc348c8242bd1818d8069b210f1f)
(k 7 12 0x2bad9cc7c2431d18c4752298c13111f0301b1f032107ce63938a25e4753f8e48e004b63e1ff0305778010f9c424258bc268e1538c752f108c311888d8081c18189b5cc2411b18440cf20365e0642ef2ff)))))
(br 163
(br 186
(br 90
(k 6 10 0x1004c424808a8420786886830da07e7c190d7c4040ad20781effa050c41e015ff0a4859411c3c265f7043076a020503)
(br 74
(k 7 11 0x2580a3fe7100cb63fd02869a2018287f8031b01e6060680c1e6655f10340f1068799ff82a0d12c22069ee3fd01830df2491d6b4193aaf88081f33a89326118657c4043cc568983ab6b7e892751ff014f743)
(k 7 11 0x9025cc2d8fcd38e6399f881973bf01002e6f200f3c4f7300ce77f5a10c0c24a7bb982800b997d94012f848020600d0cbe1e60a303bd013ff00c2f57d83f404152da78064fbd13c06be05e0624c480a1a7b84501b993)))
(br 126
(k 7 11 0x750668dcc0102cf9d6759fb87ee4c0f9808f83fe993f8647d414e983ef6249ffad06249300459298fa8a173950591f51f9345021119516d463e2a003ae9f399fb87ec8f1f51d62a891cc191f014107eee62d8fd800e19cc3f7d63e64087dc4ba328ca31f341049018f1f51f931ff09)
(br 171
(k 6 10 0x151187eaeb5f10108f44125a61fa5e87e0ceb5f101590020f1f0d00fd1f01023170f30507c342375acbf81f07cc831f9301004d20a3031f0193b50025f1f0d09)
(k 7 11 0x248ea3abfda82a8e3487c340b02c224b8307fc911f0d14eea3fb7aa7461ec8992c491103f7421745b5030010303e02129201f93010907c0c4424c042422a48bd01110383001398f848d10c405240f808881da809888185c04a4809490f1f0d1b))))
(br 186
(k 7 13 0xd72025f1a8c81642991b32200dca6c108bc040c00b7a942c60ba645efa52ff255ad4965584c0c2a37b1cfa52059080314c897afa88dc7026aac60f0ddd44922ad54c0a6371cc60f3ace892453e82cbe44eb1b1c6e0b591fd2ac52244111b032f4cbd88603d420786af8b9886be03fc06354303f20ff5f1731ff1bc01a1ae4064c07b28a101031731)
(br 126
(k 4 8 0x129486c5e148630aa84931209011ff)
(br 96
(k 7 11 0x1403c0d4636051f9051808440c6c9b05f83bf0321055360ff8182b48314586257110c8d8362f210ae42160c914260500d5d120d87d18f801573282918908ca6c5c44a49b40555b1232160480c6c0300d242fd48e664224657c4116f4ae06be16260dc7fc211b0f55)
(br 146
(k 7 12 0x3884a6f009c4b903ca5a44300852e3126e448496d0c46cfd4c6224897321b6ae489150b0e442a9279953a6632518c1626320c4920cb6c98d49939379c424088c6921187948bd0c611568cd080837211a37a8919130b0161fd05990263210a28ab24899461b90864044401311b03)
(k 7 15 0x6232027108a02063600802990302401031f3490bbc188626e090648a9903210c4e200818dbbe0c01d18860237a8e631c9a180b3e02d18ff9360891a4409452267c9b028128ae622818068943024efa93980e8cbfa3e0653686a51368746d20da6c12146518f831a151c7eb44046c993d822a51fd05038302f01030020642ef2ffb5))))))))
(br 127
(br 175
(br 146
(br 187
(k 6 9 0x757916c260aa0c757b08c7a377f3050309624408a51c0201c375a75032709fa0d410167f311c6b3d1f305030dc4625cc836070b0109)
(br 115
(k 5 6 0x79015d06401270de8212360d9e41b3ceb8aee64775)
(br 205
(k 7 11 0x2ec4d1370c24070d93804c0eecbc11c6847a6367a19006c8e85bc1f0f980848024e118fcc63d0fec052f3f9035d1bc0dc6c370b0109036024f3e0dc6c3fe071fc325f20aa84011f1d8483b03275b)
(k 7 11 0x190041e271b01e060193838270d2841e0bc3c0ac60bc3cfc0507a163e65b09030993f030140323096f0640f07ed6c6f2db1818f25b2716b462d8e71f3b927e8cd67e21b68cd61e22d8145b1f31f09015d))))
(br 82
(k 7 11 0x8e0d958b6067906c1219024b60602078245d06dc2111d0eb7ab6060d95a16ef5d40c32090102432f30604a8e12f581219010f106c1beb09f1f72b07d4fa1203ae01436b62046c55ad46dec44b55d036b0d61505214b65d0f03c640f8906c008fa8541b5f88147cc3e8dadf08031f4046c44454c816421b5d090d)
(br 90
(k 7 11 0x3c6c3c9283c808d8c87a8ba3843c22360d97f899211d850dab18e23ee2e9f4221ff791b6b042291f70a429457301684f4ac0d9d4143b3a80875012ff0767501029e8b60d9ec44bad6060ae642ea287e11a56c39d09a0838580f9f181cf476ea52a840f996c4b428e07ab47915d6c34ada10101f4607fc7ce841f3ad031b27)
(br 162
(k 7 10 0x4c9320c8020e4e821bfc243584a585323e11744ae105d2fab3f9024008480efc34032f4049cdc6c0d09dcc1b44836120d9f27f841b70836048683f64f0ab60d929d81d8281647321f80b320e1902211f08ecbc232b843ab6b6ff1b3d)
(k 7 12 0xe1e31b9d812cca9a2c84158098501e30bdc60a2e90da801c2f18534107270520be40475294521b996a06dbe846f290df42292db7a94201830f71acb62d97c00b8b5dae0c5b0545ee60a4957d142d8fda2403c7e4d6021ea86dfa1bc44e178be4a68ae627406272ffa2ca32d8b7bf6a1fe2840c5081dac1b5807378289ca12506453455d5fbf3d)))))
(br 169
(br 186
(br 90
(br 182
(k 6 13 0x38c16a612d4dec128149eab91fc9c630f51597d863d91d43d44e965f2149c6a6b21381cea7180e7f603b79fa8150f03ecafb8560360d7ce3b5bf)
(k 7 11 0x1c4f23ca7997c35958d6bee1ff1e6bd4be86005061ff068d83f070b0633f9f38346df6741337a8128dc6ae6bd4253c97e0c990d82c248ff9b8dea5f77d3997ebefe64685f57d1bb18fa92430dc06dfafc197cef8468140335a0dfcc0300ac8dd783f2f71844ab9936556e3497bb5))
(br 162
(k 5 7 0xbc6f5f501c927e004a937490c94832046d43fab7b0ebb21a687565e11371b)
(br 58
(k 7 12 0xd31fc5428218f7d6a0637ea18845e2854f063ff29d6a373dc6ae404d32085f6fd430e8f2e20bdcc4928e854f1ab90105ee6068a20874e20d819f81e5b3c81e1dad892f2f637004ffc3c8edee34a401955ecd334c7f320446d32f60085f38450b156f)
(k 7 13 0x28c6783fd3fee4028d8130f502859166e86139160a024de6a5f122c16fc7ec1b3d82c29a1178f6346879c2ade1bc7cc0f009be84678fc868ffc0a9785e1a0ff0f505e0111054506f707f8787a8de1f3054373004cf9ff00cde1fe679e41fe860957c4250f5836b03c434f902f1545558fc8028fda2a0efc4f91d132f60b02c55bc8367bb444e125be45830f0d5f))))
(br 146
(br 179
(k 5 7 0x236f2148f2369e6548fd45b271bc974c12b7b182083a2837011b09)
(br 193
(k 7 10 0x1946a1f1b010123606148fc0480812de1f8240c6ca30780c22549bca48c7fc0f4489c0f4493e4e048924e14878574901cfb3f90f2921e524042f1487c7e8548593804290fd10d0fc3a94a48060102d7e40921238b)
(br 207
(k 6 8 0x1d81b0f1f703602ea4c83fe361e74c234cbd868753c8d809389fb124fa9b46f990447d211b09)
(br 221
(k 7 10 0x12b781a6f411bea408c846c0437d48361206c844ff124cabe5e1e18c921ea049a8085e154c85e7b1104c17a698d4c2fb50a918281803dcca43449228922dafaad42a0d9f0100ba204352162618d4c3fe0d1b0327)
(k 6 9 0xe6023997c5fcf0d06ca9d10997a055fc195205098a4361fe05abcc68a064580b5f910cc86c5092442020fe8920e1b0345046e611f387fc0f50d6f09)))))
(br 171
(k 7 12 0x5a864053782664b94194cbd5ca0c540b274506c1b4f71e4ff401b9003520081c181246c25523ca181b018650e0c06d4024f21e229010241b148fd81b581605874140b0e878f2a90481206021a3e458340db184ca9abd8ed4230a6c636d65607a64363206c0a2ffb5358181654cc8630d1b2717)
(br 161
(br 82
(k 7 10 0x56032e4040491404ca9ea0080965024079c371ff83012b6a327e80c091e4122257b18082e4fd10c0465024040e0ed409075944fd596432affb9c3c40404c1883b51fb036b0f2320ec0a1d0f0303fb4901090d)
(br 90
(k 7 11 0x14b180232b6cadd49c094ac596fc1bab5814b1938c6d6bea1f98c321ecc6468103b50ff40619014320281da9723507a81406196be7254088f886406088643f50383b515608a98521e256191c40dac24c080450958074c7ea4e3fe15cb67901eaf2024e190d)
(k 7 14 0xac13bc8335e7eac7085191ac8e0424097b425df750bde41217a0cfe40cad93d4016b047db06b23c8257e1a0196c024e6e36d3f6561656a2793284174c4440958115b030052b0140e0dac13fe0c3f206090d00c9cfc2981802031ff046c600afa80903fc0c8c0300d7e0f9c111ff5933ce69f1420109bf0d95)))
(k 7 12 0x5c6f0f85c8c1940da20234c5d15d4228b88a065e1f9321f85ca9321f8a68108a2858b832148980e7e3fe226a416045641f0d2d5d514633f054126405dacac32ba814d60f868185645cc86d850070c2f4406ccb7918c6a9124c65b0338c3fe4e6f0c69289023491ff27792905499170f84084bb41c294c91c29fc3797fc3f61d030344f5229c33f3b)))))
(br 161
(br 82
(k 7 11 0x3ce00d6824b7a8ae0f145014f5002044ca060109e700d2b5b0604b844a0088832df0320212921643ed8632f0894030c8021204b7ea4812249580c460ed40c8fc091f8df840480889264a1e20240457ae02445ce08d681b5801078c81e0600e0f1fb35819ce7901090d)
(br 90
(k 7 12 0x75491d4767a0492b0cb581f349089388a733d75530041ea008c8223f1d95da8f616c0ed43c8882206196b1d60b6fc28fc571cdd4f2224e1e4be2232ad8f24a7bce0181e19b50e206196b00a060f5329e87fa07a8187fa1104d6d1c9eb40f532801ad03d55c9f7915c8a9ea005e45f15bcf270d)
(k 7 10 0x5a874e21ee5adf89ee045ad723e600dad6dbd42d9480d14034f516c862d5421e6d6019ff8869ef060fdd0a04888b67fce2380eb45b16f0c56e18adc35b8f23ce143c80213cead1116ccaad3f591041e03a934201090d95)))
(k 7 10 0xea7e05dd4a401f0d13a284859084f70f0824e2280858520b692522d8942e8a023881fea49491405e5d4f42b4042c0b0f00f2b9f0241e1a0add5e4fc04ad63d0113dd83d0110a7a4e9252762d5147e204867e1252ae61f1308220959fcfc28073a9f9156c038bcea7e0fe04423d451105))))
(br 121
(br 169
(br 137
(k 3 4 0x3918fc8133)
(br 149
(k 7 11 0xac7c40958091f011d07c1c1ff17a0291076f903a1f881c083e0e25022210302206de6a108248f8ec09160e02361acacd1204ec3605cac440c40958557f0f809226a3a234116f690fb6918011f1bdb46f088182a818f4046a3a6600c8400ad9e84a0183aa902352d87a062e048ac41f181954074f1f45)
(br 153
(k 7 12 0x1bcd10300ea6f4371f02406018ea08840498c1cf4276185e133703a09b69b9081d71e18dae3853b231b41b80604b7e1aaa686c8fa0b0dc20e23502820ac2b1a7b226600c1c3fa3701c6183caa05047618d22076f3d3f00323532c809919989fd132d83e180ed308803272b410b23e172102a221787b158d37c991a6f173d45)
(br 155
(br 175
(k 7 10 0x4aa95a13eeb4aca1091f0c3633ea468425e181c9b5ee18caca1390f34f7224097f054031d36d78a3af00c3181d7d0a58c609210dc37af48978093d3682a3a571a3db9403054075b5e05cac6ec60f4a12b018e9b64403096f)
(k 7 11 0x378c63a0042e0085c44631daf031da4b1bc44543d004ac74318f4757e53c0c63e560035e23e12da1e8a9012b0c6261260c040c746c0915818e8dbda46f550ded237aaab86e2b468fb68f66313ec63ed371d026c6048ec1c0680863a9048986e636f4b0554fb39155fcc1ce1802126359110323))
(k 7 12 0x1228c035f1d839254224bc9f8810bda89ee7a8a3a6d4033b2300cb21f509f6076a1e454f4c32d74c1bc886f86f6460ac0722665e094026d570c60f159358562280848f8a30cdbdac0f808482255999e8e8379c68aae0235002afa213031b)))))
(br 187
(k 7 13 0x1e49d049e4501cfc3b1fd918091d05717bf031b0f236248fc8a348fed0236120ff9eb7e82fe8e8460636fe17f413763f0ac7e038431a469f88da4253ac9c5fb4071f8721d05cb606361ea2c787e0e765163645817516a3dad0487a01c7c3915094f0e496461c8ec0101848dcc82fb3aaf6ad1a469f801591087f67a8a23804763d230b)
(br 115
(k 6 9 0x3627da843fe1986c7b1f222084eae1fbd09f8152ffce8363a7607c3d436d0fc7fceb1d6827ee1eaff83ba87a03a1b374fb913a856471026e3d1d3b99)
(br 97
(k 7 10 0x12c6caf3c86e5e24f0f514e4450f41f0f99b8d8587a1e97f53c810dc7a0236ea0da440f525e4a1569e4fc4f7509e644e40d9f9e42c7f1386dd4fdc06a186e279f1953c258d837225189636773201ccc7e5581c6c2c006253c3d00cda07471b7585)
(br 214
(br 70
(k 6 10 0xe40fd20c7c2e2647d3c7483122099917f48109754f1ff012921b09c1c0129f6a3fe1383ba82cbe41c92bd6518f8383e9d1d6d439131ff004a4afdda84649951d590ea592b00d3f09396d)
(k 7 10 0x6603a180f8483a787e2fea38da6a360b83fe3d4f02e4f73d436fd026923307fc5cbfa079107a96a30d801490cd2c390cd2d5ebc4b0d8488e1511d7c4154fb05e8646643307cbfa0f848eb730f8ff8123d074f01c6dd410d346e26039f86c4f73d0b))
(k 6 9 0x175002ea01c33410ced4541d0139090fc1d1b4e8eb12504fd64490dda80f8ebaa7958099500741391527))))))
(br 171
(k 5 6 0x3d0fe6e3d910ca02f2048027a5da240f3d2975)
(br 161
(br 186
(k 6 9 0xe9d6b90e9c9726d002da008e41d7fdd43c8083a7fe521c81d3ff1fe948530643690570f99ffad9e49fb0987423508665f91df08a3a13d93905b14d588d3f75f6ea9917)
(k 7 12 0xf2390da7eeea14826df170ae532a4e209144b039c849d6091483e961d6720e1ca58b6eb159487214b7f839075fdf13f73acf219048d44c091d3f0e46b6d9e5d45b3c8c82eeb5c857293aa4d6c75bfb270d2007bc64cbe7275091113f4756d1d4a43a94cfd8522600564650cad2be20f6b1d37))
(br 186
(k 7 11 0xf0a402b613ca4116bd6c49adce80affba866384cd7fc03c89fb847911305d14450111c86a70ca2f50af88cc6ad6038643f72ffafd8be0033aae5b6b3ff07fcbfe3f74f7930ae3f7508af7a4e65174f39)
(k 7 12 0x7e1349ee7ef2209344913f7098c9c8392d9fbba8ea34c6665193909722191173ee33194653f73f073a848ea2f11d60e1ff3f31dd652004e4cc751d4bc4bea259980f9101dd4a57fc508392c1f8483e4400baca5d4fdc48b442bc8f59c8993a0847082522e4e11cca72094f0242b790a447332711cf2bff3a1d3b))))))))
(br 188
(br 157
(br 182
(br 146
(k 7 11 0x38c2c11211ff809858fd9dec310d0841a062189fb9fea1c71252109531c61637834840b38825216f1c8489620859c4c12103c3147861283e5e438f184a43120fc95d4644b05896e23f37)
(k 7 11 0x56159dbc812f385cac1420958840a00cce120bec75128454c84ac0890bc8fda80b048c1192116c22763e0c8b8680687c908823fa3b885671e3f08f7bdb0440e5737bb862078a7a8687bdb3b9023f0d6fd1727))
(br 170
(br 116
(k 7 14 0x44961fd269c27e078922941259354c2917a80c411fd2687e62481ecce54d3b9f868353b8eea65ee4d01e3a22f983c70e763c2111924411dc460f21082e6bf618baccf8652259989f0d19f44279d3b9a6c3f9373f0370d3f4d224924d053b722348df3e6a37814149cc6bbc7bf98052b61a673f0ee7e298f3b01a961fd47aa81a29019860d488459c843e4670a42e0b8f7b)
(br 96
(k 6 10 0x6e1e1042c08a1cb60628c4625fc3f9b0521c211fe87b0a43fa661ea7877f0ff54e18e7c3cdcc42107ee11213304c1089a6b78824d9de6f0e5b3f09)
(k 7 12 0x304c1650f0623fe01f0e5e160a378423347a984850b899c721e4903cce18b7c3813490c47e2050f0305e19c84bdc9411bb9fb87249148997ff07ce872031f3f900c696704e74672f80fa43e48f7b897f0bf221232499c3fbc488c94129785ec13b90879b842ef3be7467550ce1fa38aabd80977954e425713f9dd)))
(br 173
(k 7 12 0x56ea70978562f6fb316c1f8ad93898270cba8ac0cb58ac27388add47521cea2b6b13b7d981390b5837552f15473278f2909a4e264a09457660289848712519c6719026966e03f8c134b0321094098f8bc2fc30305c1)
(br 177
(k 6 9 0x3d878f24a139c47212a7cc40a7e049e44e139c9320a3c819870f1298b780a1104e0ab613928986e0f02825751b9ba671921c1)
(br 179
(k 6 9 0x4d126a44d0b7781edd339084213884771fa388af74271bc87acc431158ce790df7407979d66ad6420e6842204ce475b5b79786b6f355513928a94d099de110ecd4130d6f09)
(k 7 13 0xfc3347494c5820d5ac4e479354c60a0b34de65361bdac4e15424251a93a998386ea068cd9f149fb8442b250822f2683c37044d0893209dd5fd36fef1f226a6cc1559f11bc121126f057ccfe4069ac1426cc8a60ce6a2f6f7f752526c31290296b35178121ade7ee338dd37825f2234370bcfec8cc403c101a2e3943a4d37ab3ecca6c7f09cfc1a929186703c1750f9))))))
(br 145
(br 164
(br 82
(k 6 9 0x4d88903878c78329b4303c48e064859dac090fb86426f04859a10b8c193b9d0767e2133482210fb3e9fc87869de0d0859c0d078f487e211ac7dc2e08a7e210f0d26c210f9674f3b5)
(br 90
(k 7 10 0x6d6b0647af24a085a5361e1ea6c140443e237e80efef9e521eaa40fcba47c4cdcf294f30f10450f1104112983041570894cf8f880e41b5ca4290a60c3dc19adb7ee7868330cd6c1d36114e4b69bbf8f27)
(k 7 13 0x289c38bc89c7913f799ff91e4333a7b9aa3687b9ab7e6e279914193f0c44618e0bf983f9d6d304625bd53b03c07a3a3c86670a425316b1821e1a42ef26c9ee244767e1899c682ade0a0a51c6711c29a90f1344b62dd983c414e897fc4fd68abc186e78a90f10459c3fc9da40e40a5cce48efe61e227c3c4e71e4e224bd47e60bd5cd3e4e26c140f1f1690d95)))
(br 170
(br 163
(k 6 8 0x1f84554229fbf87e1fa047d40ea7a088113e847484244109470878693c74dc810a84f410707f9a2100d575f3412927)
(k 7 12 0x489ccc4b130847f3b1384ea9209b9882faa855797f1101e0d278e84207a0989b9782505085de1f204ce936104442404a0ae4dd3c0f887e2412208ec426e1a0cce911d326821111c3a6853b4f30239a08e98829aa60162ae603dcd3e01e2734fabe98823fa2e3e21a149c3664519847b9378f2707))
(br 182
(br 167
(k 6 11 0x5472796c1885407c8bdc811cbdc782a32df2208640f917b9ee3f649c250840a67be93b7e8b825448648110904253c190d1f)
(k 7 14 0x10c27e0b85bf40eb028e3a9cb9df8960b2791c250943c40951dcc255f3d0741a10b6a9d08260f43096219f054f27507b9b384a0f8155010ab949380a0f5029cf5cab88e1e4edfa2e088811f5470281d4263ea12895b14a78f220415a14703d9c24847c3d0546405494640a9d9e9080f07c83d4641189332f))
(k 5 8 0x570fd1cf2050fe4412a39e464231fb9664a4209484250507))))
(br 163
(br 133
(br 186
(br 162
(k 7 10 0x28dff50e00a38fe312f016ddd9002136b44cfc8680f9d1fbd381e03c65a7b200d4e7fa24dcc78091fd7fe7ec7f6ccebac8832a301544a7972f23209e9ec8d90c924354e6296014bc04c0f3d41d81a79802a16d848921b22a721)
(k 7 12 0x860517cf2e26734d460901052d2078b868eacf5068023f099102a7fd43a9de47f1d4628ea70119076daa70e2f27fe33a7b81507ab5ba02069ff8068098a7b81901109feb48b600949b45f1c21c340c0d0481bbabe489b44097c03876fda79301405030361c03bf1745))
(br 179
(k 7 12 0x471287ea3a8fc4c34e8f8ea4616208e3261202448245a907749409206240407e2406e40129e256c05c4824553c10c1a03016f50c46cbf9ba504e16c867d9e917cbf87201013873e31f3a05e02d600a253c1a3a8fccaa0d034be41e200a24ea20a49fceed99d8620a8c4ef1c069d8ea890ecbe53c00a78b811895545)
(br 109
(k 7 14 0x8f0103e9a913fa58968a00506540023ea418f910820033f42a7c31ff952d4911f51023ea2a8a9e1f8aac78500274868f87fc7548cfd88a1ffb37f3b01e0b450713392a08133f0063d247fc010476b43a4d08670ff278fb6c005247c48a08029342db5f10ea3ad0a092c0553d35277424a7b746211950972211455312c911f6d8824bdd638960f01f221155457f21)
(k 7 11 0x507967b28f03d2296338257505210871c0840a1e1a08e1e1a4f1701a1eaa8a23cec0f9da58ab2a0047c058ed14cc451143c4107ec82286a9cec8d2dfe2400925ac41026d60d00a4af896a00aa8d609af8908ee444683c45e0a3b2580f6b002ea0a42fe0229101105221f872a1fad41f8f86842078681f05557f4503))))
(br 127
(k 7 13 0x8a22884873d2f0e38e09464fc6312a29d878964f8796c8787e46214fd261c791d88978284201a014f7850770a2af0ca998c60833a630513c385595851544e0fbe13f12a091047a1f2b61ec284fc2260f71c3b1087e06cf8804a67a1f21023d0dd936f08892111450b005f096c4a66020fc647fcb50042e7a554575)
(br 115
(br 149
(k 7 14 0xa21b321a4c431709e3e13c9a3f67e509c412fd8fe1fdc79feaff8fdc7f20841a10526e091f5ff09cfdd3c271fb9f8015515826ce4435ae43e725b1187ee7e2a8725b4fb319086ce0fd9d7d40fa78fc14148f8784e0941211ff18caa368b8c6b318cfc29211f45)
(k 7 12 0x13f4960f48422b391c6e3d5516c565f8a39384e961e13cec652092e44140264e4f1ff9100f91273f0453f0507e3226c88268a9f6a0264404a7a5804b35fcd3c642593e380384a78114f2795410029625b34fe1155c0e2913c3ddffe444f0323f709a7afd923727e008911ff4f093d0524e0c8832a9e1481fa2432ffce8743d0081523032451f074fb33b39))
(br 187
(k 6 13 0x2052a4ca2435449b8a1212382c59a49c96a3b990915a553c208084e722625918a6b32fd8e4210b45)
(br 97
(k 6 10 0x1b457911ae1f2dea27066a1917f133c3e63b48832a1a099e4a1569f8ee8c4a92cf22636a2866130392a1ea2b187c98f0a160ea44c61ea444e641c8fe44da4575)
(k 7 12 0x85220fa28a67f990425fd09d1a7e3fe07cfd1e674501d4e4a91896953f254cc3d4783e1a0fb3a2858960ea553c473203e0f54f1ff0fc678e1e83e1ea8a720252d22048427e2247d15d4278ff8434bc701a4f1f45393f7871236603ca8394bc785))))))
(br 133
(br 181
(br 164
(k 6 8 0x6d2d9122a06404840131778e27f01afe3e18d5db419032021e625e12b4d52411b4b69b6799)
(br 170
(k 4 6 0x520fb905b64d8fcc9f4e1607fcaa4f3799)
(br 162
(br 177
(k 4 6 0x1b23d35752134c6e0953c0f797f2f)
(br 173
(br 210
(k 5 9 0x79d45f2428d0c89bd31d46765021b26e196b13c0f0d7f2f)
(br 197
(k 4 6 0x6c9b2ae8f0785e6e9b)
(br 171
(k 7 11 0x490a5ac3d750bdf42fa8a57fbbe0480dc5dfa63bf4c09069e9a69e603f4df4d330df4bc47d9d02537b8b7c81e195f5e53f90293f57f07f6ff1f23fa7c4019a81e2a1e200f4402155f300c52d6de66187d5f40126d3ccd977978e987c8069fa9a3bace1e832d209012f9)
(k 6 9 0xdefe1bd4e257f409481ea6c0602522f6f501e651926425361fcbc0f1903052fe815ff1e40a0f075e119016f59d))))
(br 171
(k 7 13 0x311a934353f0c4031e3897801030c8f5d40f049bfbf21bf6812037177e98329b1ebe8e226a485e1e37d344dec8943f4c0f24be803712483e1ab8a3dfdd4fe40063c9a926b26c3c0482f37eb3a3dfc7cae0287a0206ea106641192f2832995fb30d327f60c80d37b3a6088bdf43e41943a9c9f4ca6f64374da680f192f2f9)
(br 259
(k 6 9 0x489188123d0107a03261c846ca338788a7c33ddd02cea2f0045fc23a83f65bd674010a53e6518631386be207e2776a4011786b010bd9c12be21873e29fd17cb482fc33f9ddb3)
(k 7 10 0x5e02dea4c8029fe75078fe310a4d57fc025d4041edeb3a2785e7a07e25f42f3fa90d5b2148880100c621ed65f66002e207a1ce803520443100a6c793e2507a199c7c4494a669c07ceaa5660f5b43d54b8966d6024f2faff)))))
(k 5 7 0x5a8367414ce98e44211b4b300c85fc7c0183484639117452f))))
(k 6 10 0x1c42e2b82816020170305b501a0642538dfa2e7a8a5e1369e55991343ee0547dd3caa172a1fb35de1b937b21121c7))
(k 7 12 0x13a815a4013a817840850d660a4985c3e1c4a5e10c145b1280838c602c2e7fb3c87c7e9664b3a928443d074504200d2c166407e06aa0a5e0349a76408bc9b3e66954a647e19022f26cff0800c3c35540f61a1eaa930e1383ead323869ec9ab6172a0010f9d978781da54ac21372f05c7)))))
(br 164
(br 145
(br 170
(br 116
(k 7 12 0x2e0f30db3fa30585c3e47308c1e2e01f46d2170f97f30f10450f1418b9a44b3ebd8681fe95e7c34e616d1ea1a8a239bc730393055360415749e315c44a4293da281e224c1818b831448aa443780c479c3fd64730b9361fe1fe83f6b60616ccc7b3b458f)
(k 7 10 0x3900a3e77b9a39a205014055f70ff0147c0c190480440c1524028191acc1802878a380a7207fa1e28e398f0950c2571dd224d21309205d2cb33f0a0875477c21880c44140f9883f96a8bab23e17450f0d))
(br 186
(br 90
(k 7 13 0x1114cb8196f2e96c3d42d87a8116b031b3bcf2779e47e4074d9b5ac450d0f194296b0438b473796c691a51ca46c157925029d504c521c8a4bdc3e48307f80e03fca764ffc1480c4c3e45d4d8521307d57f30f101fe878e7825818981f167ab844a63d4bdc044a4739e0e4440e75649b094bea0c89839163c0c87dca41e0ff407d545390d2709401e37e26061190cbd45151105)
(br 74
(br 204
(k 5 7 0x36272904a0e91042520d814c694dc05138880e0b04ab3079126c2531373b)
(br 232
(k 6 10 0x1c83fd2103024d10944fbaa33fd4709c252e8fb8316dd7a5e8d3cc051380e3ee01d948e71829077f91acfc4868d9c0d5b46b311b77b88251b0426a1518a7b8a30f1294607056f43)
(k 7 11 0x1c8070ff6703c343fab7e8193103afba18c601cbe286109bb7819313f0c7043cc4d8c485c63ff888b61fe9863c276fe60a4841f8fec3ea42220da0f3b3213710c1e6bb56094253ff1fe94807cf0868c54b6052970a148e2624a10e09b8094dcc4bc421b825911bb788c1cec07244677d290341fe03315dd5)))
(br 105
(k 6 10 0x2886070fb9d82d7ce6059de0706275cc9c1fc87f88e654303fc8756148c5822d9d97754290487c4bd0ff274116fd03596b)
(br 209
(k 6 9 0x6b07983f0ff7f303c4a8610b043b3f67114f21b108e2ba37ab0146fdf879982fe608a44ec1492863826f1e04e0e4ac1084ec0b5dd5)
(k 7 11 0x8e711aae2188a44e8ee6065a36d6738af8b23b0144408afdf8197a13e73c03bdd523d150617445110701c25374b862d5233b0a422e35bbf50ecb6a76f70f302616d31fec6b0b0f10150c04485fec177e04c9ce421305959c1bab8374e0d88b8a7b84e730a33f9b5878a38426523810b587fb98aebece07f81fe0f38f0368ea7d5713ff)))))
(br 182
(k 6 9 0x865b25653c80b0300601a7bac9b828190d88e761e044dc14340507983250521a1e320333dba00ebef9e061f4bdcb29e61ec1c5b01dfc78725b07dc33209c85d570f290d2717)
(br 198
(br 90
(k 7 10 0x22c64424a06d83410d26c9b0ff36b5879360a0539ade23ff37a8cd4b248dc391499ea936075489b2d86892b28204a8e1e253066783c4dea4daa41faca081f95929831f10babe220d64338f0788f9896335f70ff27)
(k 7 12 0x36051b5de051fcb580a08b68ef3f9d5862dafea3da0c0c47cc173c316d3f90d0332fb9ff87ff66054b60e2eabc186829076715c92148387882483ea829d52387897a8290c453521e21fe4e0cd04148c80d35a380ece6e42ef06603d1c668c335b1b1f))
(k 6 10 0xf0c75412ee8573111c94ced660aac348403cdcc46c0182a1b2e1280c626e0a06c0c90b592801abb5842073686878de151b8226b030517)))))
(br 133
(br 181
(br 186
(br 90
(k 5 6 0x2f0f1b42a4a02bc7a210878b63683449dd151901)
(k 7 14 0x208cfa271a656c2122411bf97e4078d322a9b06c0d808c84a1b42a4306ee8d407446f0f3111d361bc1454b62491cde3783d0cc64c1b2e1199d1090552e2670bc912648e74991fe9bea42f72be74850c0065c2d8fc97b801975785f233aa7431acb6ce1ae0c37946719cd70629f5c5ba93387fac84cd3d78dc2f918f1ff))
(k 7 11 0x16184802329b03e313701f0280a4acc19124dd88a70f93f32c5c4249fca753654804c63c3880131c3090c46536b3ba1886e5b097011100d19010b4c8a82f238d82f1901e5e6e020796632179b8698b48b6034652e2a2f4a36d6c2a00a721c85404012db3ac8b6d55989210afd8ce9ee3fd590d1f0dc0f191745))
(br 175
(br 182
(k 5 7 0x167b539c0503c6d1c421a3e07b0f0d8717)
(k 7 13 0x32090fcce2336247b1f9a4c7ee809dd01bb886e8e62360505485a40f4381acf970c8bd29660c8221e7ca1047f5418854418ffd18311b5b6910c0098ea8f80f3dc1b545c031190657e404826e360a47c2f9ad67f23186c42109f8339b3a398f6d6035cc8f3db58fc8050f1069dece0a5367fa24c680836ef5b1f01b0e9b17b17d))
(br 169
(br 186
(k 6 10 0x1bc1518b484a08ef8fec15188a7647fc44948c4e644d38491273ca53671822422a07f692d9a71bc44c5a404032e369011518858678094a6c4b888012908c89aa450d1517)
(k 7 13 0xa3022820220892b3061c896021f9a183f5971dd0526e13631e537190da311b11084cd108296b0ff9fcd59eccd10aca484214a58891beaf640d9bb3794668c151881431210b064249b89224d88cac84bbc8084297152bee8261cb0632021a13692aed62efa6e81c6332a1a9feac8099c65448421b0f101f470e1a3e034ca32871745))
(k 7 12 0x5484444b808a41131cd19f2e1917044121941892090ceeca8420bbf8890b0d8ca28b632b88e4471c8d8144237e96c3cc238b6e236339c5e4ffca5218f272674f70623218a5831190c52c8f91ad12e2a148c694151ff93dd2c8f91dd16c08a5988d8960a00892ae17844c46786822022a42d21ff9aa1a45004974f7111156c178ffc7fa02520047ccbe196d173d))))
(br 127
(br 169
(br 186
(k 6 9 0x1b148020b1487f80f1b14b488d03930a4e2010375e26ac6802de6a378a437d59a4e5831ff0dd910c592bc16dfa0671055bc0b2d6fa361f5e4a47fc99002ae084bdc1ad636296911)
(k 7 12 0x5a96a1a046d41a9e60d8224201a7b85f65f1b464ff5643c8087f9a0a486b60dc224970bc824046c0b0cc16290107fa79a0a56c0884808db481490806bc8c8246c047df48b1f801a71fc342c6f0451fcec35ec2f343f3045642901af63c8880be803113f1b95))
(br 175
(k 7 11 0x5e1e3e884529bad4765e0a0040143b50443403e6bcf69216dc4426f4a08886b60c82212e101284860dcf6a75b024de2202d20245b19011f7d1c48f271a20271dd06e5e3441e03ca7b0d951b)
(br 170
(k 5 7 0xa7008761a16035147e0a4188e0103c0c9c71dd03ccd6904484113f0d1b)
(k 7 10 0x1484e21029f837d90bf67e377b1b00c2dd68547fa0200806015911c02876a064fddc2028886a285253d28111b71014a71b470143617df818862905e0a1b030f310c434710d7e069ee2394ae27fe13dd0c520d613b22b5ac440f1069ff81e0cb68036b2b88a7b8421b6cc1fee62c83c4a7713f53fd1b693d))))
(br 163
(br 115
(k 7 13 0x912c9c486b61c8a8075b084a41597abee1ffba0a95d9e2ca3c0511a10540f29db27171c429014056405dd36c9c430a4210f30e53dc7fab23e8a04e722a0e4170f2729950361e0045de41d82cc8360f35386b273ff06d3dc670a63c01e3dc465ff9d1cf223f3f7d506ecc86d206d4b3f606e447e7ee1317393d)
(k 7 12 0x8d281a0049ee6e1740c6e1a3e068ba28110314ebf030da36d2178ba7b9e916099f8463f150fc2e1227ef9a0e01cfc0b818988d280440c7d6a15c7c2b8f848692a4f86236d4dd144b1b406089f80eca470f30235fb1117001110305d142d8b89a7b9e9c8cd08d28261707600ad889b417134f73d99))
(k 6 12 0x23993bc4b171f99817991100ab78b66e960deb21f6d4925c1517119912c2216004ce6df40d8893dd1a02e23320880f2216de7a044054345c3e0e210b45)))))
(br 182
(br 220
(br 90
(k 6 9 0x366e3c964640c9081e2650c8d87862212b0ba33310bae35919010ca2b5f7062561e3ba0d842620ec3cdc010cc76210f190d)
(br 82
(k 7 11 0x210ba02aa1c804010fd5901e18ae8080cc6c7f5d3101b507fe3015506c5d23aa85c98ae87fa2adcf180ac8788398f10846e098cbb8191de08091e2550bc436a2e8dc125a9587f8024af123e215a26f43f5bae60ace0cc62050f0130f5d890ca1e6e7187e815d1988f13f828c40f772109182314d006245d719027718a3c46c77210f190d)
(br 58
(k 6 9 0xfc3f2338bf8e6005cc3f400575cc3c564311dc520166812c6421b91e23316a60ef5e0145a9ac40e2a6120121594d)
(br 94
(k 5 7 0xdbf1123a0d3f91f11a6ba391cc74e21fa2ea2c772153)
(k 7 11 0x1489310ba0a329887f8ca098e4259c549883f5d3933878982608c47e4340915fac332e8ce7f31233814ae315c812088667fa339c576247c43f4211dcff47dc1001313b9081184bfabeaea9802872f6247591f8cfa2109bf0621e09802463380534641dc8534189087848663b908ce71034ce0099ce21fa3e23ea98ee310f15d891f973)))))
(br 216
(k 7 11 0xcaa84a2fc62f85d740643c4be730bf18aa155cc2e1e2bb1f2189c604812e6baaa38cbabee2e1d884be5506456555f7714fb01955528a7250faaa1f0903e17b13e9590c788249184812049fe9fb87a2b0488836752505c212fda2f4c3d2f910cf180a2e47cace30448424188280a2abfc480a5607cea772109495d53)
(k 6 8 0xb9c65d5507e6aa3bb8cf63e4b50be566aa714fb0863e0ac6c5c0ac7f6362f6a1dcc11733178716fd0ba478cf444c081236189791e2e3911c4827d04986231c4cc23497f5d5553)))
(br 186
(br 212
(br 163
(k 7 14 0x1fd8c74c430ff843f1f8a156cc300427041b251aa0da1c293a21a9e156c17338928f820ff92a7b8b6251c4cf827fe00217aa4302eea1c48faa43855b34c0042f541ff4385c15fb1d4304fec6f4e04d307fcd30a2382ddc75253fd330ee04d7ec144404989dc2f85fac015775252102a5990cc704590594218809fea04bf93094862e360881fe93a77919)
(br 175
(br 133
(br 162
(k 7 11 0x3404643f7d311abfe14e7e6323f02aeb3f38d3f70131a468e6261f6f60c815693ac26357ec3fc1b2348c46918c89f9191fa348d7b06da68d42afd8cfa746d89fb88d42b4898138d0be65e0c858081e0c857a38d011b9743)
(k 7 10 0x358d2860d0113a13058fec045c45808941912c68310111710572ccc40431256904a3873013380147430360b01690410f010050c5e5c0046d5c71009887971238464715c2c064c0365f540143172f))
(k 7 15 0x6155e069c48c119f71ac1baf1bad8f23f3a816750e2361bc8c1e2160bd7f82e9f3c229c021e25302c8e147cc971d4363a9fdaf887e37855b05e5f790031aea4a863a82f110b002eae10424adfe491b0fc5e0874ce18d1b55b314c461c43e47f6855b002d279619d497540508e263614abcea090777))
(k 5 8 0x15409c08d8383642012313c9871a4a024624a11072137)))
(br 216
(br 163
(br 236
(k 6 9 0x72be750ea4a3380706e45f178f2ea7fa008e425290e4520e760363f5982888ff4239c572ea14b5906be4a420099c023c382021fe338d6030618f047ff1b1ac317355b319)
(k 7 11 0x3a82e420640a250ff0f3247547717c53422103fd6606c957dc663fc038986c75c10f20b9a97c945fc13fd0bc0d9285f47c1d559dc8c61291acc1b075251ba10ff4a414afd82e0f53fd83b50ee0bba92ea908361782f040e705a6cc2f4182f73b35f71953))
(k 6 10 0x3380267004cfba3527e4bdc3fc6705c0467dd49c1a94190da64190797c884209484171088a98293b9d094220dacc173b9d0777))
(br 228
(k 7 11 0x24f238ba9284bd78588e7175112345e051c46c71550e68325c025b43b5012978d9d1ff07f53a078d8372e2f82198de8d1ba942389998d8fa088282537550777124609fe918623710d2603f602d2e2eb6a3aa041c619b83fe01751785e3a87d8eac11ff3fd91e3)
(br 236
(k 7 13 0x458d80f8d06c8c5c619fda7ec67d50fee3644388376ab606f691d1e50c09711b1c5d4941b3a8ea1b1d0ea36e22259877c1878b8b53f1cc9e31a0ff03fe02d210f061e2e8608cea2f84a6c6c014497b8899348ffb3e099829a504ccc9110cce672e07c87f1fd929d847b9fdc68883bb80da3a194e6b1d3884b9a0fe8bc8c3f4087e760e2f9825e0487fa02797591e3)
(k 6 11 0x16c461f21106c6fd1187ca478ca503ca44a48f1bb87505cb86927cb7481436a928446c4343824a7bb5828fdc4a12c8f184ae3778f9)))))
(br 174
(br 90
(k 6 10 0xee5d05d3b97f9bea83b9b8d81977215323c41f8463c4667402bb50f00a4a98fe3b9fce8edec3cb597dc248d9982212a346e3c42ff741b3a2197ded65c22c6ccc25469168d218f119ab)
(br 74
(br 216
(k 6 8 0x4e83615853497f0a6426e6224ba4731243f11091bb782ae8560b2ad247e1f8d813111f9088f79d3b8f1)
(br 212
(k 7 10 0x59749702d2eba620af349206302138277092120af3492e23f5d0324a24b88567f1e23604897e10b09211092d65d74250fcc63c4ee42088fc49036d71a1247ed6deba2d4fe3c45d1f842478da888481a215a89d8d035bf3415468b30d6f3f9705)
(k 6 9 0x979dc11fc76189f824a984a3baad6248fec60999dd1c24c08ac6ee23fb51b0ce2f90fece740eea8c63f30c1ee773ad61f8ce120f7b505)))
(k 5 8 0x1d8bf66a87e8132166a9ac8b20cc7ed125c17767cc102d823f052052e3f216bab)))
(k 7 12 0x1c80ef943f7ab0b331ca37d59f8379ff28410fe87887ed75666ba0a042e210d59f84c5f51eca60840503ca4672aacfd7440a7d902a62e81a0a20cc82f942a85d5999882f25f8f9492813bc010078dde2c8fc005afa4250098c17a959aff3be5558c8a6338ce318b4081a0c92e6fd3b5f325c1f6536b41e50240aefab33c1))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, false), (100, true), (184, false)]
  have hbits : (mask true fixed, mask false fixed) = (0x40004100000010000000000000000000000000, 0x10400010411000410010000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3.result

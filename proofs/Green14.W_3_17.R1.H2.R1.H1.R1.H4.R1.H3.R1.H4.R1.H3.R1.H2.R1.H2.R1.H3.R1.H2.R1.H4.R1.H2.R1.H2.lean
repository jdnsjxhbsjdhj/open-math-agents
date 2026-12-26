import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificate has 64284 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 124 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2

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
def choices : Nat := 0x3edff0b0445a2a7f09c0c1a0f0a80202067cc10330e1183a201d0bbd6050c083f408148289624e379c19fcf1748cc181b850a414ef17884921213a3c4ce10fb7dce2c16be9ee390c3b456cd84079ca1c743d17c40110dde0d9750c5dc3d7e0ec50477c3ada6411a8811af643b6d8ee20d3c922da1a0909edd7010daad7340b8a0ae18161b8456b2f10ad2222a87e59760e936b873130e838153308c892fafcaa363c2a546b71e171626567b09963e3112d8ad165318bc572da7968b06830d2495569b988c05b350f6bb4c1b0ba815c9ad6aba34b05447357929b0c92b1352e7e5999cc0532a2f4c29f4229526ab4e948ee6d38944cc63539e4dea1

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
theorem closed0 : ClosedState (140 - 5) 279 (0x400000040004100000010000000000000000000000000, 0x10411000410010000000000000000000000000000) :=
  (br 127
(br 176
(br 159
(br 111
(br 121
(k 7 10 0x4b48092751808a3064d4040969850193f3b83abfe1e147d2b6490e838b261164c25ea791874ca30eae809b816333ab18be2f9d824cf0e5759a0356ca75a860778c0ef18781de34d7d4f)
(br 175
(k 6 11 0x1642c51aa85e5f7d0f4168702039613e456a3012781d2f8959b67644a328e2c6e17ca744e06cf68c6f1fe06d3d0dc2ce72d0c368ebe93acb190f1460265875f4cb1947)
(br 103
(k 7 11 0x27a19f40f17e581e51932394f90d1dc120bcecaa3a8ba5e3f20d2fb4f693a43d77508cf4f92399e9e3f22785e9f2f2488634f92791cbe1c25a7c8129ebe60b6deb2630e4594f949d30113c6dd39d)
(k 7 10 0xa618c04559d91004c68e05f39690d238493b1dd54321ee51fb036d2cb32c0469199d68416d3caad21169e861dcbcad7555010fd055e42aa580e2f1d03c659c86b48fd8ea0903a4b0f00aa802359e4bc1d6d18c556f4b0dd3a3))))
(br 146
(k 7 12 0x4e1a16258485d4905a3892238244766a746417298199d4738d3a0a4a1626132ba474902e364713c1a4b8f1242e4280bde7b9d0fc925ea05ca7b40fb79243494468b8c858782f1f41)
(br 167
(k 7 11 0x329040eb79243c23a084c4705946aa1e02c5c64dc3e8e88e1687e979240687b28da5188e1fa5e0b2489958098470f0fd1f9439781a53239461eb649771dc2b090340f4314c642ecc033929a9f2076249a470fb1243a26458258c3e80a2c1f9026cc430be91a524091d3705)
(br 83
(br 188
(k 6 12 0x659a43417349c80d208f8331359848baaa1e60fcf486218a81a1d1f07fc6128e46c1ab61f8bd4171b05dd23917a8b5664a0ba187a1a1602c1f2b3d07c175e43550f)
(k 7 12 0x5ccc34079e80b0f152b03cc3d0f07e1ed2ee438822b2234cb33f632a9c64f902c944c134882a85bd9227e40d1878e8c6650481e159dc4c2f2c4118ca3550f6903c260f996171e619d6d0a332936844d875b09436b2463750f8f0b2cc246303cded3006b50c0f0b1235e875f554b))
(br 132
(br 121
(k 7 12 0x6425093d0b00da3270618fe33d034a6ea0696c0d6d1d05eb46138689432161e0bd43786d78730e4e0250e1ade93bd84e0e87e41d6f4386d594677009ef19f1aad3a4e058acfdc1d3a9833a09d74ee048642f8c2537a1c36fec3184c94961dd13d4d)
(k 6 9 0x182530f61fb010d0821e61701a0b21cbd95a4168beac0baac7e47e7a1eee182a6261e9463a168fcbc3cac25d94270e44813af3f97b01f70353e5d946d21a082d29b681b462b0f1591))
(br 181
(br 69
(k 7 12 0x48aa09650782b65a100a20c087809056908eb61b01154cd03e3c12550b1f902ab7436e0166e8616c1647d35686ec607e6c78275b0f51df4630097abeaa1fa015021e31955a4552ccaafa63016f)
(k 7 10 0x122a878136603e8c0f2d16c5e842983cb4cdd309cb23aa184e160a09c24aa31858fc82e750f42ab7436e00fbc90b45eb5a168617e84560e43c0f430b23c783ffa113d4c56477d104ca0b87aa87e8472fc609ef685d684d0505d042510d1c430b0f2703d66563b904915b556f))
(br 102
(k 6 10 0x102cf130343c01a192b250f09e58239fa688e390bd8a4f98113170250d2a878aa09131d0861e5569)
(k 7 12 0x22c7232ce43b1e04caccb8f150d25e27c93f43615954e42fbad0cd6e79c909c56556f254305e6c50f03c7e1f92ad8130f31341424430dc923daf47610242b04a1d2b075343195495a4772f8909c8e092af79e8d211c5c64050ba04494725430320d27135422b09155d))))))))
(br 194
(br 165
(br 82
(k 6 11 0xcd2f5197a21a1e128644c3f0cc9d6c2f8fc23112f5068482091a3c943b094cc4c7c128fb4d9e3349c6f1f2ff04d9604c2c5cecfec05d684e6109c2f34131f7b16c062f8581fdd2765)
(k 7 10 0x2ac5089d843e1b866615f0dd9e12b0938583e02966be0293858798cbb12b57d96f40fbd8dc06e389c6e1601966f62d80cdc0f2c2778e309383b61370b85af03d59e018470f30f56aaf806656187))
(k 7 9 0x8e11e3c722d928f8960a8fe284d2e44c2c34ced5a1dab43c2dac09dec079583f0f92715dd0262a270b1f1905f0369048693903ccd2da760ff0330bad1162cbe4387e6ad632f8798c81315598158b05cfefc5fad7d07))
(br 187
(br 167
(k 6 9 0x14c47298fe899090cf1a943cc2d80a860ff1540b0f923f16d7da403032228e0c946be20ca651c7f419006220c26ead1147392d01)
(br 161
(br 111
(k 7 13 0x5e1fd00bc70adb92dd44b11a447517e58975febe20ad8127c92cb4440a0fcc8815478248d225c97e8352348846f40abee0753509cb48af8a7e88a3aa8c352348aff9dce4258227225cca19d216a7c92e3c111947)
(k 7 9 0x2208a38b6090825ea8e3fa23a8c5b911b0a4911501705d41cba81b2f88364a660d848f8472d8fe825b92286529a31b3b23154a32b059042d139556c64cc8823628c9425292d09264362d474b))
(k 6 8 0x3fae3023652f278d8e34f0504a460150246648fcc946050bcb52da448904228199e580a1b658aa7ed20f375)))
(br 208
(br 96
(br 162
(k 7 11 0x5f8534ab6d1554c8e075b41dcd1b00fe11d07446d202ddc040c299e866199eb54541407c948b1f505cfdeac1d028fc6d1fa481992dbe980a175b8bff34cd0157e48f11814ed0389270d34a07ea05b4470f92d59ed7c817889d2624d53f734c5287fc3f44b7e0e9240dd30742f9b62336c48b8f273d65)
(br 82
(k 6 10 0xffcf1983826030071609110114f324d0449aa104899a60d9b41a3e20d87c4941b3b3e8784f00a863c5d7d0025ea1b09031d)
(k 7 13 0x6d66a3c742e3e9c612298a5541c0cc1df5560740dda4eba05c0a4c889240411199241c2f306d3bedab138e8f80ec783fc09df80494bcd8e05cfdc1a0d804941fe17f8251d0f5d304a0d868e81f36c40d096024ac6075da4a006529eb6205c5f24a0fd4341426bf24e167a00c0913076b)))
(br 108
(k 6 9 0xee910ee3e82130790b2fde8433f98707c148788c2905d0c3e1a660c61e521f9381b1d06c068c0cf594c505cd286348630d03070e5324b044915b0bc4998b4903012d)
(br 84
(k 7 11 0x824d910294600c591e7d3fb0302e82048980e1f78c74143cc0501f77470f0a40907131a4ea071d53e211692860989266dc040cb475066051f1052c041706c3e53238782e260482a1e0847d0a48ef1f1240e1c02c0fbc03b11510c077701c860f80c580169d18060a1482c3e2e66038747701093d65)
(br 132
(k 7 11 0x5af2bcfe45c85d041d0504a2e2645d0c5c85ddc0d8b868140704090fe40cef0b001773f0bf680cc5fb4361c253e81c0482ddc060b8680b1b29e81d050ee07868b8a60b820ba854e752dab2fc4ab77806c13d9ed78014fb85fec6afef0b15)
(br 204
(k 7 11 0xa6031d4bcd8e5a1eb28872d12f05fec471d40c47c100d97b50c08d2c0e1ead55f02f1231497c6f7a1483cc01c112c2f12d378918b1e0ba58261e66501d2ffcd0948713920343cc072daf0bfd8cf40efda1f53d890740e1dc7ab241d2ffaf225920f917fb18bd1f15f7fb0b)
(k 6 9 0x2bf241f15f03b8ec9bf17c8902f827a10e27241312f04119eb2d8df80e01fa7b92879bda12db4bebf0062f53d248079a5feda1))))))
(br 201
(br 167
(br 103
(k 6 8 0x268e530bf022fa650c6355691a42a9f56c0fd19e901911ad45170641f9243c2f0c8881837115b04c1e518ad3711034701)
(br 96
(k 7 12 0x38d4a02d5805ab00a4eab370f74307b8511817295515455a54eaec487e0cb184c17551f047013f02a199e0987e47a607fb8c770d05e97244ca7d9398c2cf40642c3c0c8589802062a0c9a406136b)
(k 7 12 0xc94c3da0868ee9d5283476194701fa32160ff07c410c9b832eeaa298c61a0ff00780869bad8190f0748629804644c2c1326e1d91aff84e19630103150ee1e4b8be76d21708d660cbb946233481f18765501ce83b69a565)))
(br 158
(k 6 11 0x10d2c18e040665cf6dc04cb3492c6c0c218b8f9685b2325802009ea3c1700a18015d568c8fe08011f13d16370307c07d7fc61630104fa600b18d81c795a18c041d1b031915)
(br 165
(br 96
(k 7 10 0x1d6e936d586e05d76ad7d4921489c1702d582997558064e6e1ee862588c1b030ec7c4b1187e061f0f7334cd832481955c09ff488f2ec482c3f3a06ceda6da7a08614e185898461b0f99a1f1fd0343f0220c6f143ceb408369ec50315)
(k 7 10 0xf489742f2588d1c23258580a3e0a6822987c88144d3eb0c32b6064dc17050b03c3f2f2781e1f979729e360d90da40feb14c53b1c67f02bfe02062a2a93c65819fb8aa2aa58aa526789e0ae48ab9f223e0344f27e323c6955290081cb88721c0434b602acc2caa08b7a0587033b65))
(br 161
(br 111
(k 7 13 0xfc373446a4e0cbc96946228d852a3e316e3b45518682211dc91546479fe946044bd4fc8f45b728d8a767183ee04541b0c8322f3b4096aff9723f0fc3fec5a307e1197e9e959463b274d36e5aee459063e96e4e2a1965f02ba61146118b1f3d13e596110368c2c2bb363)
(k 7 10 0x781eca1ed6c17823c815b95b08c890a550f4319ee085504518a8781710514f5460d90d725e17cec3dad19650d10c06878a845064bf43c47133d2b054159e856e42b3f518b63fb8109e2f1506c1f62397dc88e23de85607f8fe81ffd65fa8a03d14472fa33b23))
(br 162
(k 7 10 0x13c0fcadb40d05818923f652fcb37a85514e69a6324df344f3b030947c649782d2f5309e0636960558f9d3c907ec06bb32d222d02320361af34a292652c99265d222459042b13451f17)
(k 7 10 0x553def0aae8134714e9c2c19a76ad0b136b00a83a70ad2f220569c453d02a5a16263e0d61b52e692c2ca56116c83098c8b67e22d28fe28114705813528267fefa0980b1319529d8a5455d1f9d))))))
(br 145
(br 167
(k 7 11 0x143ec870d03483228ef8c243715aa807e84f1be8165508777555302f770d0ee53e30d53e4b425b417868b40d158571eeaa0699f4a0153e4965afb320ff0a6928738d0f5a5290ec6558121c6a05a254c3ec4955a945a6502ecc1d050fd19)
(br 158
(k 3 4 0xc2961255)
(br 165
(k 7 10 0x20c178bae813096117c095083f7452c555083f50e0481609132ab685d55166c25d09cd2901e41251745e3203504fe41906c29222b551f00f2b253e837159e8078d87e81b062abfe1ba46f40f51f4dcb3093f24456058bee47e0d8781226b3a323)
(k 7 11 0x124164c89232228adc61286434259405dc91456d785efa321ea38781a15245ec9145410ffc820f82cfb065f03fc6ff1145e125999b196659e89bb0a5806a09e8822a129da047e0bc942f098a4250f1ba32301a994501a4a5e4ca585e1ac965e4525c50bcd6244914107a28820f2f1f1917))))
(br 110
(br 165
(k 7 13 0x488080b1514918cb279148c03198797a8c934b68f6172f32c174c8f6660f87b97f83e32cbceccb09e920d32075f1fd01707b8bccf61c160265c010b159f90d0ba665f1f813c8ad9725e0348c24041b4f4ac3f03cbe3094becf3e8171f01aece86141c8922da18a561e27c8e687e174bcd140c45231b)
(br 167
(k 5 7 0x1a443088861e10c3c3f56c31b4b68112d044346156b24c6d21799)
(br 162
(k 6 8 0xb9cb0285d50a28d830cca581a3e488345a1b030100294bc9292c254c8f8b8123b92c2a3e13cec0a8684818b9092369)
(k 7 12 0x3fe309e2fb910fd8d28a36185140d8fdde822f64a0db8e640901a1332228d9184a06cca586a1a8782b225f02c451f4905a0d0b2fcc8367f104b8f3f1c31583b0f06c8cf5840c271141fa2f1b16d8415e0a44870d0356cf24a71cc8c925cd0c2c55b4b17))))
(br 96
(br 82
(k 7 11 0x1b4124d14cc34e83417808f8e8231d3463c0102e238f1dc32dc0945c7e0c34232dc1fb9a86361e07e84078f80852078d82547878fa84123a0dadc2286c7402170fd1f80207c3ec74cd1b075b4bed0c4c31f185f32005f41c0be863cfa0d848e80fd1f9ea185e4310c767d1d2fb0ecfa073fb03)
(br 146
(k 3 5 0x958a06d8a4a2607)
(br 74
(br 162
(k 7 13 0x361e05015960e87ea7d8060980d14258f1325fe0df4814271e20182e261fb4205fa8a2d0980c0a4e69d8a48367e00a4eb1491f849470f71a42f4a00a061fa3fab05c773682acc357dc0f0061be937ad08362581942b92305c143f4772648e4eb14901cfcbd40fd248fc291303f4923f0355)
(k 7 12 0x13d10748c010300e926d124ab3b23f3d923a0faee069d0c9e9cd1d1f43a99075d890fab91f8181e0797a95794f60353f8f034c8283617f9dc1b9d251de645c01aa8393a4eae86d33c9093d29d06db4ec747c1d3685a470d85c6d1d8f036024e8e928252f90bcc7bb13f505c15661a0ff0b))
(k 5 8 0x29c7cc27b215aa336c4dc07eae99afe756099e42d0b8143f47e5981327dd370f743))))
(k 7 11 0x2ff3b9288e259d14a291dc7c21d6cbd32962e2652c1b326640da50c4c932ee4b1700c6dd423cc25fc6488d97208afe8612f81990478f07fb08167f121928c621b0cca58081e07e2fa233200407c656b24c732d201fa2f7d991707)))))))))
(br 196
(br 98
(br 186
(br 132
(k 6 11 0xa01954e6d20651cca1e60e0280b516de23b0d2a9cc0da66c2da8cfc379f2a2b5403245949c02a397206c10798039d2844eed0d653d01)
(k 7 13 0x4a80a735714d9ad9002ae41269488c9c5d0ca1ac3ae174040993b58730123082022855c141d1c6103b0d6db0cfb80710b0825828edcd5cdc4f51fc821371dae8213761d70d202650d21a420355ecd3587ecb4af50b34016b051fab82b80c7b093818032155))
(br 88
(k 5 8 0x341fe470abed0d2686cd08681e68e0a3e014a4820ff238460ff2389a3f626b27)
(br 74
(k 7 11 0xed0d2392a1f41cd2c25715cd901cd276c362060cc0a52231ad1c66ab857cd6cd881f404e4422a576b032708e0a77033054d0884eca1a29b0c53138684c1089c340dac11098bc2b88808028681b480a016843447088c8380a09d943400bfe92a7d8819b28680534ab8840c0d6085c1e68fda3e0181a031f55)
(k 6 8 0x162230fc884eab01b563e0a1fc80f9686a0a1b560057f401114342272008ca8a3f2fb1032ac1fe0e62a2277abc2aab0d036b))))
(br 82
(br 102
(br 146
(k 7 11 0x809270863c669a0081c4210b4c2f93f50f80173128a666089e4431e0b8607986391e8b2c04244c530d8b1212fbb9862b9908040105c863c0533c303b3939c98ad392109c0b32108046c343c116582200e59d8026584f461e02a686802120068d9637ae42f114eb8ff627ee0120222cbdd7303)
(br 86
(k 6 10 0x6c32306c41bc76d853df8668868050480b2c44051a20b861900ba200e584898618280a09110268c0401cb03)
(br 96
(k 7 10 0xd398cb0d4b043860d6a809aa2294e5e3e3207f0c11408111fc30107c110719133454e1a226e6228c8024b038971e33c3db023b1c30cc8a320d3d0500408d89d89a2902202079fa8176dcc0f1903)
(k 7 10 0xf03d3ecc31f935c02131131c1e6383c0434068643c22148840fcb280e58182661878520fdc9ed46220383c0707808687560808a3010f14c3210e18a6122629834120e09aec32b98091828965d8421e30c3c068c39808a4440fc8f4bf417ecd8841f901a3cb03b1))))
(br 96
(br 111
(k 7 10 0x1e04b0c1a80c8888d21f8082f80c880109619a88883d1004bff7207f28021b1de02e74667ba012025ea3507e5eabb8f1064f20c9c020ab93301200be996defd265b687ee51687e7203e3c1165bef0ce978cb2fbbe82401391969f66594e84093f21453d)
(k 7 10 0x220214c44cf74088c9e89101b0a533d110022219a6848290aa703514212f03e46a1793a581a02034d419ab02719d129c4832178b9436c754450340417a86a5842327a228bc06a9c8a06978f8c8a323331b0f))
(br 84
(br 46
(k 6 10 0x3c04b283e0c0f72a8c0ba09941f0607f83f6e5e2660fc1a450f6b0663e0cf456e444d884664b498785fe091d5cda40fd46ebc79628f4c4fb41bf942834508c75a33f0103)
(k 7 11 0x4b8907fc881a090507c0d331263e09053d01f0d3307e45d40081800f28197807274020716095b02e669108c3e0baa0f8cc09115263e0a01ea7c61993ed8602067a4883e1e1c947221c6de6893fb198781bad885ea70243322819e80d0fd56b))
(br 48
(br 158
(k 6 10 0x824d1cc0b80435047c0fb697dc01a34688401658151b1e0f8151a00b2c84641f0fef9c0f9cb6cdbb1b77303)
(k 7 11 0x3d8ad8dfe2f0e622005145e1ad60612306110459441846ac3619444056c3402e676e05cce0d0422a600802b62440596666580268d0db86b061a00861834d66c1ac09f419689461a3e0272034326b1a03aec0d1bf604e930be8dbb71f01731103dd))
(br 54
(br 86
(k 6 10 0x46140425a08dad80798c80504241788d2cbc368b7e8691b658c35710986e6027ea0bda424072036ec212d46588880b2cecf402825fcc00b09ccff473897503)
(br 56
(k 7 12 0x28d06361e230d0078d8f8694e445327f9cc01089e41a3e1493424143fb13cbc3f0f01087a34ecbc8a5bbae980d0f1e803eddcc05d4140780a8c5228cfc0fcd18cc05d40d2b884f47cc317a9343d290903)
(k 7 12 0x5d041e07808682094a9c8822089f822750068cba009bf43e735f6024e6df2048023e9e20480fc88a8c047d3fdbfc0253fcec011f2f07cae2132d9a1f4ff0376e518ff78016103c7cbccf448a98a603c7e70cfd44ff01f6e3b6109a9139736fd134247d429168120bcc5ba35e363e8272c2dabdb03)))
(k 6 8 0xd0f123628205ea3f217aaff843cb6200864e509db030a60a028343c0d41034695703c845714c120d216b022ae21b1033d))))))
(br 74
(br 152
(br 84
(k 7 12 0xc85b650135800a49d4b40086d1818ca259f90fe0205e07364c8e404bfc9b0081781809fe9ce3697f9fe763c4b0381e647028f80a063205a5e1fa05fafe018280a4bec5805472d80a658163c0735be819fd9422d208d216e58ef50a482819b81d6060c4a02042fe03961460a023a879dfe80e11f945a3fb080864ff40700e7e05010fb09)
(br 96
(k 7 9 0x8b1c09072740701190117b0903cc64124d412be23d8da5b2807c86144b14af8c78475f10854d14308484b21214051d24143eed86dcef2aee3c192ff88fca088fcb4bc109a4e9015dc04bd4011b00269db2d4903)
(br 132
(k 7 11 0x8205d04cb0a0b82fda1655f10128205c6a826557c28410f3238cbb8c35305c1b8b0d13202120ba745e2ed136b0330a531d41e69a14a1985010040e1e68e0a274750533607b1090a53a771a86b481a7d2e80aa30263cc3b84dfd8811bf092bea8f34f56b0ff4de0bc7de93abfdf835771722205295ded0103)
(k 5 7 0x63c0c11c3404298a6962347050116980d18490105033b))))
(br 145
(br 132
(k 7 10 0x8a3f0645cacd600915bfc3e92c492688464ac19778b05c0701ddc640862cac4630ddc1a12021099b280e13972121162c3404455c998925306825ad041937f849198b0cc49074d00445074705)
(br 102
(k 6 10 0x22c66561ac944c0d065024ffad30d98526b15604c5d36fd0026e68bb89e070de0ec36612278322e0a71c9e020c83b28fea0093cea168641e2475024320207d105)
(k 7 11 0x1120a015dfa223104136b02c4938820d36cba61050137709a0e0b1223014a49c24178640c8152e2d2639dc61a968384826228286c070640ed921095d01d0604e2cbc0c83a48ca3632acc3f7210d5b20e12ff125614d6252db034210fab6e2574098a4326e034ffc46124a449db892b7f55)))
(br 159
(br 132
(k 7 10 0xaaa629a4c171923c8ad613c06a2f4d19464a021785e2e452868d2c3c6b2a97e4b6507e52531d68c5309114a1a30d03691dc125322c1602f140b018f3a8533b498327ee12cea28780d0b04b8b1e333aa6804d8ba8cc3f508fdc539d450305)
(br 102
(k 7 11 0x11c2f1704f2c3713802966b148c16b0ca1e53da4a6583f50280c7d5bc658184e7ea1be88fc9467b59996066517607d10182a4868cb4fb19b1e453f32ccbc329a48378145d681e1781c7fcd100cfd4cbce4e325183412ec68c0c3f5370dc0103cb29aa80089efe2483d6807d101b089c1413cb09)
(br 108
(k 7 10 0x14c6594e4c0c29948a7b6560a43eadb2b029692fd6594c0c01198a3696581f7ae84e17e594c079f8bccb29a495802112a61e560a65fa63d1878a66563b48014517e5818fa86e229ce920a402937ec703af7f)
(br 96
(k 7 11 0x688120041e32094532cbc0c178240d840645e969213096920a01c640cc1238d20a12048a40907015662fd938d9614d3e5963209035d03c01e7eb6e9f60d414cb12879fa28bc47658024f072960e0a0bc3296250f497f89)
(br 84
(k 7 13 0x116330d71693470640ccb13c0e1f6121980a8e0143ec240072c64120601735b264996fa27c80396320617fda0f73f31b292de4ff32d16933ff4700a1f613deba17dc5fa8e24c640c050900c1ee1baba06ca3ea024ffdcecd334690703f2190483ad81bbe97e97dfd7bf85e65344092900412076ed961)
(k 6 8 0x3140481f68e0a03ad34512769dae84101198094ff568cb3b3732fb40e54208340a7ea0284802d9115f44712cd2a3013b0361))))))
(br 201
(br 110
(k 7 14 0x116161f32cbc254f1743e8b6902c2205348383e4d348275b0c8393c5c2a96882458fe80f4101a520f8b9d0d316363e23c5e31616278fdd26fe1d8fc831b61092aa6f1d8362d3fafe8411f119287880649bf98408b4da43f37e9ff5a61e248ccd47c0397885df8c23056c8a3e1d8bfc7fabf0bc501)
(br 96
(k 7 12 0x36314040c1f4040d84530051c6936e6c2fd1683c47dbf010313c03d302e0efa17e94c0bf40c04332283c59a8157405fafa06021700e7d010bb7f89e079301d8a078b1444edfe2401b481c0f1f40c4f044fcbf4f602198a64705171f04a9ec529c9e2e0c8382fd0f065660381010b)
(k 7 12 0x5d0049c01470941a0be98d117050b0643482cd8822e17880f197703c821a023e2b45d3b0a37d01610302e639bc04070bd6802c302d3184142c0109814050b2d8699b0396e350d60417e5be80819381fc074cfa0025fa535d0fe57ec77f3503552d)))
(br 208
(br 110
(k 7 12 0x3f2740cac029980c124e07e9256aa06605270363f63f2b9b0b8177d071540707b93f7ae856030064fdec207e469e17117b21f8192c29c700a06234f0101a025504838581aadc0d15878808fd8027e0351e0233171f)
(br 103
(k 7 13 0x3002920bcf6c0d4203849580304a481eeb64e55166364040e92560096f39f70fa819d4035b2700d541966e06aa6c8120a335b237490327ef5d0d62e0932625010bc084a01f4434afb24c0e762501050226292c1404242c5b3e8248f32cedf647d0487d0483a583e259dbece881634849487dbb0ec49c08a1a30fb5f31f4d9093f010361)
(br 96
(k 7 14 0x1df49d8f093768e03848074919af98282ab48380b36011fb2cc66c9a48031e7e238b803013d87d930166cd9011fb0025fe0d878803db1136eccfc7d175d049051f81b081b490fd3c2aa48cc1c0cc3c56e248cd7cc1426614447ec4ca4d2400d24bfd756e7e024ca3c662e3e0285c5d097ce0a02e2c78b317028680501250b)
(k 6 9 0x87c610966b010b26c0b35808f81f05cd8057cc140cc34068087b866d63e06e3c1f59814344a162e13801090b3f))))
(br 110
(k 7 11 0x18b0b0ee2d068f62d25010902e6613828050704e0a7706879660d1843c57ed202b60611722878f81fb2105148c010b998d8359d348068ef8b270fd100d15955243cd407e665ff2c24afc1e2de23b6901076330f0286d3b690703)
(br 96
(br 102
(k 5 7 0x1c06da1b00a02204051c371e0da64344e8b80f1f0125)
(k 7 12 0x1b0ba2f74808180700f17a4c56d611b31e01c0c12da05e8e2e4a078061b8b09e92761960be2d7dc040df4035507de90bd46aee0212fe1282f1034d81fa4027641ac58bf40c040eee00e0a8e1b00abb8f36d54e365be81ceaec480a4c855e51b0f06db29938df44ca79f5dc1f62c761e29e9032666c6d4c83932228d8a6960d8cc4c3305171f))
(k 7 12 0x2d86db20b81db58e008fcd5a2f363c78016106eb4c78f1d868940fddc5f2cb04b7e2202124e93ec92009363e89405242501424fefc9c6594c01bf32f1c0d5409038a41a11d8409449320eba0a00e772a4e8991101265a5743485e9911016103a1))))))))
(br 146
(br 102
(br 34
(k 7 11 0xa40fc10248407a740e1e20040e1e2fee665808ddb9c096212408785dc0b996212060422f53cb9a2744ed08f7321b177c2829b8178c49db620baa618bc4bf239c084a2f11f04817ab9dd8122501c090173130e51a09405cc44140425ea035a1f82f5090173b30b4024b4040ee62103db)
(br 18
(br 180
(k 6 10 0xc376d8294f8a7381bdb0171c0337a8f2db0537b71cf0619c987891e0d9f89d245a35cbf8096e008051ff0f107fdffa403330739c372992c4f25b7146333f373c69d27497f81fa63f37f21)
(k 7 11 0xad0dc37c1392b43cc6d0a63f27927f8798b3791283fc9fe72015827202879833053f3d70f25fe01e76ff8a07fce43c6b71c4c9321a250bf645c16c592e6c93068241fe0e0781e770d0fc940f309218d03f6128b998123b08497a4295167e2333697f8421b8b87c88b3bb78f6f))
(br 42
(k 7 9 0x176086ecdc012ed0a00e0ed888b18d39a68bb8b00222cb2d1081839869fc8078b7b9805010bfdbeb40bbb825c5013bc705c2308c14047fb7666198762ef0cd7e2507fdcc9c14e193fc14e1836b40573c70f)
(k 7 11 0x7fe399b81e03f0c5c090703c2e028941fe726fc101e2e429280a124203acc13079b80f010393b9c490a4f507f8bccde138bb8137a9bb99fc80a029136602acf04ec9b3781e0522c5c09070f303412435a408240700d980c1e002b97f6f30573c7))))
(k 7 11 0x7948815b63c9da827f23c94c8fae078120fdd0241e05492702239835251c730217faf0d0fee692060181215e14014355ebc0d249cdc110194e1aaf01a820314e0f0186f68031100d7d53d7743f98691f540311c470fa082d0d07dcc0f741cde40ecf5c0303fc063ead527ab))
(br 42
(br 102
(br 116
(k 7 10 0x3cc498bc345c05f1ca5b6014946117c33f043760a46e0e1e6068bbb82d37b1d840f31286e0d4b0b8e603ccec49734b0bafae1849052040a0297cc185c09027044602744dc230d4b3f101382053301)
(k 7 11 0x12dcdbf41202226e183b67ea30f044e02042667ea6e1e1372c0de1202220f659688e00e5908180f42e395a608fbbc175c8213070cfd5cb13da03e1430c043f06c76cd1768854d10bdee517c87d89384201e6c24b108fca9c1c08b9886ecc70244ade08c3cd1117330c1e625908c36cd6b780e4b73e703cc4b730f1013705))
(br 70
(k 7 12 0x2441f0501ff220f8299a8d03ed01a3e034fe47e2fd0661a91e54108416ce83e1f9081bc0c8968b8c86e068dc6cf28b57d70c6f503ddd220d3f10103fca66b67288101004e51a5a1356c664894d54450fc869081ee810b0869851d802071db0b9ad8610d03b3)
(br 86
(br 116
(k 3 4 0x3980ad8213503)
(br 186
(k 7 12 0x20467ea02694107b6fd3bc149c3c0ce24071985e03428212078142e405760ab62e404451c05fcac342bb1f41cde069c8da9500a12c24200bca779f887f0d6d27570316c1e61683cc6d217f55)
(k 6 12 0x1042feaa066dfa4e06a38feaa1e2381186bfa85f86026c93d5860441db4649502584cd04950c77f02342c761011a41d1a1a9c9692a778cd848417b08fa2f275703)))
(k 6 11 0x13c88140ccfe504290f01f3f9138090a21330d052b61fcb6c7c572791dd0333f9410a43c21444039fca083c04c11099868215b9103fa25f907dafb636d0ab6338905490e6615bb3))))
(k 6 10 0x1af8e060903fb628cecc207afe395ee85628d06112bdd0af5624b36b855073097f1c55897b1aa5650806563ea14c22060b40c4d05750452b05d51fab))))))
(br 188
(br 186
(br 165
(k 7 12 0x488ba61d31f8120a5757d42e92824092aafa979830ec80d69079481a468514130241a3ee12824bb0d470501905471f966d20fe45665e1e601827470a44ebb1206cecaa255388a9e3e108e4396d095bc2c779b5144705015bc4511c14e50cac890f89e25658910387450281e073f65)
(br 167
(k 7 11 0x10bb8fe6105857928e328cc1f26258423ee2580b02cdc9e27e4a590a3828239ea1d4c11cee0b46598154fa40f0640c8781fa0a8e87c90fe32950141e8f16961b4260c3cc026cc0903028aa028842cf6028ec0f3119d60641093dc97700c59c7fa5424fc0d174726a058769)
(br 162
(k 7 14 0x10887bb07c98ae0989e06d3a3003bf09864dc1909e36067a15cdc7b7a13c0e8dfc20996ed142f14c26079790833765b9605d81d1199282807c09dc0d16e586c0d66050ad6239d7816e586c0e8416e98270300d3d5fc0b7e03c0cee018df29b85ee01d88063d270b0141f114d5d6499748b3981038769)
(br 163
(k 7 11 0x29c09c263ef261e032ca06979bad54d313cd42f650303c01bf9fa8420307e982b3d650b3043723498069e139602c3c1f72b16e456613d5c42390766f570e67ea1c9a825fcdc398f842121608c7c0d1c9ac381b483e098589e870989e138fb1f705)
(k 7 11 0x182b2cae07a4469050ab22520480a128785b592615857960f55014240c0683cd3e422acc1e1a308c27e758188a821248aab486145078bd2397b265a443592ae9966e659a8965712cd1252f0f1921)))))
(br 116
(br 102
(k 6 11 0x70ac3c7b033827a39536d21703c670cfc075d80501a9f642836bf247e0e1ea2c3f27943690370f4fde3c145ddc689b86e4f129e874791e7043d531713)
(k 7 12 0x186bcbe529fad8a50c9f818348b60a34db80f3078314c063f2ee0430a1d0903c0cfcf434848fc7903cc2406ee6e05ac103e1460bc86d78f56cbf3981d5cb8d601a5cabb10ee12ba0641c039b7f3d0266e3d432b))
(br 146
(br 159
(k 7 11 0x3d470648e530b07982f0f334a081a06134251304a264f1a2266f1e1293cd39e1612b14cc5da3a28283f2b23856030641faa68a331cc3239864190fd13cbdc7e47312b789347915cc17193f0b0f)
(k 7 11 0xcb00b178a0361e160d1bc8e0b1161e564a451789e1cc78721a0798e48a4b8a41982f20475d1cd90454e0b390a6d33047c2e344c4707980a8f88faa171a1e322e0582412822321605814244c791a42504478681907ade1a36560d839378d8691a32161e0681a720bce5a40d049160d394f2044f59173963f8d93039b))
(br 96
(br 82
(br 111
(k 6 13 0x498759666058be94658464c3a3212c741771702eb4b03cbe1ba51bccd0c1b1fb2c226599b98112f091f10145c8e8d8fc17a18772efc07bac742dcb0910f817580f1dc55f3b)
(k 7 9 0x1a21f848be225280a0e88822298297205230b3302c0b3b07414090f81e4c644c119c81a733332d2c21193154a12a58858d079884647c029c3c51d8f05c0dc53507f58a0e9fc4fb3b1f191b0f))
(br 74
(br 216
(k 7 11 0x74963d8b4e4421e03094143943ccc17128280dbc12874961e5c8b4197bcb04b02109bf14153ece503c5cc13285fa2d10878c85511c3ec3d2c0f10caf964703a111e2e65814077b0945ccc0bf49b4dea0bab996b23212997d26f54b11)
(br 246
(k 7 9 0xcb23c0f34513ec2210c78428a238e9c828cb128781dcb030941290878bb450e81a7d8171d05fa4dea2296172861e0244c4a0a05c2caa051540fd37a187996063ea0b825176f24d9625391133)
(k 7 13 0x44e59e1d0505c9303858225e324e47464658881e20fd094dea225e087273c051d4b38c5ea03cc0a0e3e0380a9f6110b01417a1014450ccccb0127e27d86d1711390506ae94760b2c591d4980f879838782e5da2874141d031903cc060f0281e05095976e9f632c0e84071ec2e725911337f7)))
(br 162
(k 7 12 0xbc4c9370b46f17ab0450f10f3308e6e6491eac149725d42ca17d65c1bd525ca60b92c325e20bf24810f1d10b890d10fb135405b1893704466168788e0b56762c4dc0f13fd58790bc40f93121655cbdf80a00d2c7c4e53944e1301d584e01fca4e6e03f940b561fa0a632333ad2eac477406cdc3c3c84624293b65970f7)
(k 5 8 0x446673648be77121dbd85f8902d3b1903b7e3b051fab))))
(br 86
(br 216
(k 7 13 0xaeaa2287a0b430b51e2f9b114423a025a4cb9b03d2818060191f5c470b05074160482d7d42baa824167e204a181605de857170e9faec81539886ec3903c840f0f32f02eaaafa24381609131ae574a92b7a7e2436a8f4168e0e0bd76969300ebb151d0319)
(br 236
(k 7 11 0x8e05ea8c8034b01c641c8286400efcd0c47074b5b0320b828385f48aa2d91d0c0441f9089e82a110b434b031022382f545c09cb0241e1e6325e08d179102a580b0ac69641e6323a24c8b430c9963fa1dbb05d92096060b0f210799781e677017150b130733)
(br 151
(k 6 7 0x1e438883fc11090bccb851cccbd7150310d546100ef4e6138644b9bc100fd0f2f210732fb13150b)
(k 7 10 0x204220b8580c074711417b2e6c0e074a2184e090585b025141c3a8e0a72b2421748bc1c2d479965f36049962a3a06960a82aef7f10e4ae864a95f64054b90b8dbb02e079f99083ccbc2705c1e6aaafa20742c239095f248308ba40f2f8b0162e1d130724d961d0319))))
(br 46
(br 121
(k 5 9 0x11c0b7b1e8058997e048e094bf023ea1fa0a824155f1edaa8e3f205fe6d1725194aebe4711)
(k 7 12 0x32c1e6114532f17079b2c7e45f0d836b62183d4c8e550363e5323954664407a983601e3a1715130b2a81e0d81f976e0781ebecb1f9065395f65888681b5b05c1ea655911ec0b1f977330b42dbd0a43e7290a351496d7d58578fc8d81e0ea389feed4a95f2e842be5aa9e80ee287926478844757c21518b41d45cb1503))
(br 121
(k 6 11 0x4f5214da43199aa9eb561516487210a822ae7a0182a61cfd70f479044eeb6092500c698187970ee47bd3d982653d0530713150b)
(k 7 11 0x26c5323a182f8d08e5e1e23a78e82a2d908740f8acb92e1fd532c1e60586af22eee3211b0429c3838aa6a17c2caa1e02a1e6608ba082e2303b280bd102ca43c3406c5d6cf2532ac88048387983c0b3c8bbb9981d033cfbd1fb10d16accb2b9460a5caa3a1452103d94f40f03c27a2c38210f5f1d02c8aa3cb1503))))))))
(br 184
(br 146
(br 163
(k 7 14 0xba082a1e7205444820ff7901193590bce51a48a4d971e066761dc386c1f2d391251e1f5746868921240444640c3501844d20a829960510405035997090fc024d06c3900af2b24a088c99612261c8643946983961a1e06c5a7232cee340165ac818581b251246412132de361ca346469d889e6a1a1e4e8920a889d89e1202f2d221119032b)
(br 157
(k 7 9 0x3c1120bc85ec56ca98533d0d86f1b0f2b0de0787989e1ac5ab9e88d11d707a450f0895a387262c781f8d190e4d356c7914942d0943f190f30478f0d12b781f198d0f04a66369dda6ad8f050b)
(br 155
(k 6 11 0x73110f4ad1c2e9649423ce84a02e6468c859049327400b9c9a3829064b8692e3311d0e224185b983a5167d110460dce4c058a10e5a115cc048d93111903)
(br 161
(br 111
(k 7 12 0x227a1a844b21ec3c293e22a088cd0e1986e22b2c701aba871e8b219110377dd32f57033732c9b8e69e5715970670a04466e66e0d444ad0cdccdc3b3e85911734f15d7122e53468c54b14495ddcac93266b4566f1c996498482232b24998affa3f932c7f38e3fe95845e72d0cc2ddd15730b)
(k 7 12 0x1e9582a3d0b0cb3322809cf17e857a42f1c0885825088597881208858a9b81285bc85e8e0584a7819353c837d74700f33d088ccd42bca8d233c10a80fca48ce14366f2e12820e726160942c294988849328e0a0342a39914923656114ad1c0d11c45248db986f229246c94d5190b0f))
(k 4 5 0xbc039711426032b1b)))))
(br 186
(br 98
(k 7 9 0x154d70dc0a8e5b995548c2eeb86e8e55d925c532a88fda7a284e634d880db82ab48d4055c7c0110ce61fcabb48763f9086ae3b4a8fe5a43dc730e6026115bae865a1547d730112e5501d9573703)
(br 42
(k 7 12 0x1681b64773d9a81b5fd3b81d3753859eeec030799780a26cf49b370369006839b006d2073a6d2019dcd4f42fa9cc7dec208bdc46e66e023d8dda605807a6b211b9dddb8018d4d26f012d0798aa079dbe99cf9c3f9f4ffcf609b3d039700206ab7e7357)
(br 74
(br 224
(k 7 11 0x1add8cb031dc1e1799a8bea1656020af64552308dd43cc0105e60b012b6f26c0355457b22a91861972a8ee560602ae088065a0f31a87095955fdde3662d06161e4dab8aa2ac0badf8aa2b0acc20f3b7d3)
(br 210
(k 5 11 0x69a517cd83f8ac92e550072e1f2a87b897772b3ff07f4d740d06cb25ee50912972b5db701)
(br 56
(k 7 9 0x19e035fcb232d7e806b28bdc05a6dd5a0867275186945512c1dbe982b7f0340b770cec8aa3bbffb4c2b35003a635332306a0217816d2ca0782fd433502da47f059c3125e561a87f6780e58fe35695703bf)
(br 266
(k 7 10 0x11c5d0df4d760601cb87c04d09542adf87bb2877328491caa1e6001032adfbfb3c9b197b23f97d5960602baae0ab163fd28fa00c05fcbefc0324dfc00bf9cae80081ae8fa804dec04293b97ae8f8016cdf8dfea10052efed95d572b)
(k 6 11 0xb2e80959261d34807760f80a462a83dc1daeadcdc0c042e87bb283a1ffa42301bb8095ac81f1544acb3e91b64040284955d43cc6f0073c6cdf81b010f55d57)))))
(br 58
(k 7 11 0x2380bba447dec11c0c040580b9823010f30036e6f57370095d8187f85731543cc3640602baae6e2447dedfdc0067f7337d702b819bdf82b819b9eedd5407ea9766e1cc0473bbb71cc6603750bb11fc509d43ccde1a2aa02ae079ca92b7fb223b5cca0085918699bce602752d1a4044265c419a82554e602ae3792ae6166503e7)
(k 6 9 0x2b9ccaa77958db730b07642bf88c5715f2cee06029dc56731755cbdcdc3dc1581876e6018d37f5a03c0f33231b62f973224e65606160f7b1)))))
(br 96
(br 82
(k 7 11 0x281e057f0d405efa32298bccc0222261cc937f7314ec041b07ca4cc53b190f1f02c220d87804a3f63e3a219cc6c3c043d136161e4d0523066be07a94323603c2ca31f978742d0d5f45d39a78886de785914991d052447ff0f086735d1c89e3b0f35330103)
(br 74
(br 111
(k 7 11 0x736ee73fd0bcde5b9ce98ae08a3317b80db8f81c80dbe999627516dc1d3f1c2399d115d7f707c0e406df4c1132d6e11391dd6574ece7022021f844bd0c00a18642c6d808d2012f57bf)
(k 7 13 0x3642224cbf48c2a81e6391daeb147c46d90f0770f278f84a0917e91b644c0f18abfe4613d6e263e6615c5bbe9c86e2c62db964ecbbd91903f0b239197fb200b14475729404495840408a9a7bfb8171c8eeb2bac53b1f05))
(k 6 10 0x226fce67b31c054fb1f9967f3a11745f3b5fc48078cf6c2f13fc4918a32f1196ffb6061611816065fa3c5efe6e0bf7752e02fbfdd4f1370f743)))
(br 86
(br 111
(br 216
(k 6 11 0xcb9b32e7694321656c5945073d240a2b990e1a874e422a7c815951d03f40920aff817a4cb775903d40f5044befa407e97da2b9ae816a281b451573e701)
(br 226
(k 7 10 0xaa0230802b30a1844baed7a8c26fe7012d1b2aa007646c82405865d5c6395ec59286508308096822d9579787003ba005641939ad0055a1610efc430c966b75c010ba02ae13d123a3e86404e40e832229101599715)
(k 6 10 0x3fab93a198d0c2722ab7e9ab469b09fcad3f8aa1c5b56b9f5c43551bc009fa8b70109bd39c01349f86c542dcc8b0bccc46dd87d9d0e978c8879b21b2c059da5bf)))
(k 7 11 0x4da75762f028e65701622e73b02415fc410688212098bc4820082a383a110782a054ed5a1db98981d3b39878083980e887400ad878028e0a16461bdcd5a2e8e61ea73a2874ec0eaeab42badc387c8bf2fcf42c010902db9b08bc4051c140eaea2c45a519d9))
(br 216
(br 56
(br 111
(k 6 9 0xc74384f3d0225eb0e2182f1d6414e3a1dcc1a61c75760790bbdc722417b60df434677439e80b282f27aee1c91078d86a0f03c8c1a9ccd92239f583573c54f0115)
(k 7 12 0x583627e297c7c0bd90d23507cbb0bbd1a68d948c0a8f8650d2a91b6644438f87a550591b65dc13638d41e0450208e2858beaa059568c078595522bfe461a8e69e5f468f9983bf4c582e0e9ae297d1a52ec8c823d081d010780181628991c2c8db203c174f4680111c5151f05))
(br 109
(k 7 10 0x348caaf00c5403129a8a6260f409bd2301e59998a46afb64bb031900c230fb281f95785e195f0d156443d13c540ce42ebf8278a81f4827818aafac8455d0e53c1b3164f5baf73ce83e230354f1503e97301)
(br 230
(k 7 10 0x3d2216dd2020a054040c07ccd3c19bb164da8d2440605399b0ba0a8fa2827a7cc883e4a408651f39695b014fb0cbbb07d3ccc320e41f7d203ec72066627ad8e64f0557514047e42bce40532cb64503593d091030115a1)
(k 6 9 0x32023285f4f030c81d031a93c2da7c815951d5d015926d961319606331a14caa4623c887b010ca023f2ee054dbaf0b1dd6c00c08487a8e0a2ec03d21145e029f20042ca13dcb030fd))))
(k 7 11 0x17a00c079b6a9554bdf3d1a02c8c0591828ae05a196e1206d96110e0511b68b7150542caa9703d31d40a3a8143a99c0918278a9c8eab20643ecd6850c3ea86a693253c098b8029e35c500d0f010ba855c2f78d151f))))))
(br 180
(br 186
(br 98
(br 132
(k 5 8 0x1ac0c0887bcbca80d3c91ce43600c0477b5c0c1dac3fb1db)
(k 7 11 0xfe44f370311c473901806edb70702703968840dac531485b01230d27e02974dc0c3f91391dac1b2983f605033b570aa52239548c349a7623953d6f49cdb1a50a6e5d01f4e840c29ad8d2cf2eab47e613cdc0d6d89e6f5a1bae8ff81eb8db6b819da180735a3857970345797bd03f93ba101ad63b970f70395))
(br 42
(br 94
(k 6 8 0x9b00b81017f15d3683013369e014050f0b014b08e9106814047c449fc9c5b239c8d200a58d223a587996608c5c28842c0f31380a26475307)
(k 7 11 0x420793802721b25c822704602131b091a21e3443d3f4573955043d14b088721b0d4703421044a40062c441e1404f2f580181044027ea09844243b8bd4f32e0ba21964226005bf43c11c2b9437d1052701b672a0983c1a1fd98012d60b45ca3fb77982199a2da2647dd05db0b))
(br 146
(br 102
(k 7 11 0x6e17ba5624017bcdc0125426279c04c493a0104f39960f084b209030a4c1268299627ba04c1f020092c4f211f74f54f703c6fd3f901e0207891ff2707b894b8ff837011ec7e0e3da740e761147e020fd8fc1c3c43bb7007bf914062c9d42a79467b071ffb108a0789f9fa82422809a426050176f74079fa82405db7be73f7)
(k 6 12 0x1621a420660a023f8500881405779d63ae44a14ae7795ef49c11014d2061a40c9c242747023120f1fcae06565887c00e3ff1257b12b00d470f7277b))
(br 58
(br 84
(k 6 9 0xe046620c1c07de1a604da07f2bf8022070d740ffafe04dafeae0fb9160680c080a125523a1848adbf812aef608c14079bcec44f137030b)
(br 224
(k 6 8 0xdc0c03550a300444dc0fbc085740e5406c009dcb954dc0d5c08808432a231dc8e3489ef076ecf072ccb39501c026e1a41fb83071d40fa6cfb72f70b)
(k 7 10 0x1660f300d663fedb11c2b83c28857f0ed5c0c13f57d56e024f70fe023fe166e0048e97370caf6371b2ccb39508e9ee278fe023fe6e165ee3c83f70a0feb83e575500d039fc85bd8570317e221f521eb84711e140c3f50f0b37b1)))
(k 6 9 0x215462c6fca1d70030fe58927126393b91c0c1b2f701e5fae51a4babf7f6b939b81b15946dd77859b80480d99460600c3f0f892b2fc8a24404fc0fd5684c2281b488a3f0fa337b13f7)))))
(br 116
(br 102
(br 119
(k 4 6 0x24095af6c146d84918bbdb53)
(br 175
(k 6 10 0x907018fdc4663d8808c1e8c079ef4076080e1e3091d780210c69748a448fe51bce1471602216f6b)
(k 7 11 0x1c073910d2c9d6b2ec10e3b5828370706e0e9f60dc1e0c3cc792507723790fc8561fca25dc19e393c4dbe71ba897fb16f93ac6f01e2b7b17fdb3f76b0fede28dfcc2378a31fd37bf97bc180d14e3d885182914fe7062642406231f9e7bd0241f93ced8470a0d046c20fdb7a7a8958506846f208d2cd23f38612861454b33af01)))
(k 7 11 0x1e42320c3423790104301793f5b02dbd370fe3eb5604546430125546a535b49f8180a4249503bd01980a77456c773645fa110109af3717a005e50a0283c1a7961af5b0e56b5e8092abd3f03ab97184d60ee6a26405e6ac0ee020756ff126da240f737432b))
(br 96
(br 82
(k 7 11 0x11114ea60080e32221614c071be885885488d4040125e8802cf1983888660b4d051144b00e78359a998d8d1e70528530cbc4fdc51978b79d8a5c2c3c692ecfc3465dba5ea05a5eb9fb6024b4d11ce19a89f64e96c8808618086cdccbdb00501044fc4f0ae508c225e3621632c21010fdd181141808299628cdccf4f01453303)
(br 146
(k 7 11 0x8887a8008897aa9c68d8bbcdc03b0dfdcf1244b1dfcc1d86e0479625fc3f6fb173b7c8580d038843d52e1be43d5ec21038672e6e3790a6f93f50f81c51bf8a69f63f39c6ec76f210b0f079356d8888f101199b9126f02214b7b9e2417ed882fdb189376f9077809fa964dc59db3f70b03)
(k 6 12 0x27b2243f5622a700a666d858bf50b2fb04b0f0027ea060507e6fe6fb71021e27601dfd9f7e17621b8045fa051980b4f56448112fd03e1e488440f94033747c16ac198ba4f111dd370f743)))
(br 86
(br 216
(br 102
(k 6 9 0x12c329b08e13e9070150c2ca5896697f11d22ca2b492c5b164649ea227e22c9157a6d83c222b462157ab7b14301)
(k 7 12 0xa328e3e1404440c02a0a060257a3ad82ce18448a1b03043110109086b60088a3d08fe00ab8ff5eaa0080111470592280888184381a581401969b20a02b6238228088818020080c8e0ab7ae550f515401031569c871154601a8d5485115460612022210e06961900cee250503c03112580391078170c0743015b97))
(br 146
(k 7 10 0x254010387a88a38dd0101eb760a808880a66060269c664e02a02009092266038fc19c28dfa0d15011103044265c28c048fbb47015462382a022201cfc02008480a8ad206238fc466186020705d1064660111133a4960503986a319908331fac493dc218d00a02216fef0f0b)
(br 236
(k 7 10 0x3203a948d37a81b150310ed2bb054b0f50034b6903c4e8182cb94a21aec0e961ea018063225b488843690552c435d81e6390228e960e0a190be92941902c983cc890579c430f14b7500b7625ba809130733)
(br 102
(k 7 11 0xbdc007a4bdc2f70f17f0a301b16f01f860388cfc4327299802748cc1c5f1009182d78011105eae907088287ea1182bbcaa1e0ccaa2f5d11a5bfc004379c4e5a0cf44d38e3be8c0111005a6140ef4030c80a0f0a31ffb13a8092293e5879c0c04360090102e380bafa2111315)
(br 60
(k 7 10 0x2280145b70441214ad8062a012975e1ea0041e28a9efa606c6d5e93ad82401290056e00ca8b1b715031ff002e889f2eb3f50f2740e01115b00222125b93a1e2950041e11ef16fa62a2fec381b080e01578232a17d80f89e715ad)
(k 7 12 0x200bc8009482c286f5429e405056c61d7a54c21f8a1c3d4ea8e5e83f3b1b756872c20041985113f2382a870f52b5d40c1b4863341af184a73094e1e2877a02a9c2b9f880edab63313d61c3d41bd0ef5d49c69a1809014681900af74c22849f9db83f1010f57f55))))))
(br 146
(br 102
(k 7 12 0x728b41d9fb89c2a7e2079a68cc0897a8038e5e265bb8da6918b27760944c841f8a8f6c59c1010b23f101344863c09908051462ed98a2a270099828178834fd43e050105413c2828023f327869466601ba24b1e0283514843c6f300e3ff12ad6387f2ad738ff132a01cff124a8a71c691bcbdc9e2e7db6f9053162f111c84fdc1fb2c296d80c281e464f1503)
(k 7 11 0x6d033f6909e194e83f879703bb0e42d13dae2a060202a077600d64037f104f6b8a819f880c7888820372e2a470f043de1f438014f1503539760540c04451431c43de8725e54852787d2ed753c0585972743fa9975938a81805138a8489e1e4d42209e7d9715030100c1353071f33))
(br 56
(br 102
(k 6 8 0x117c81842ed82d7811869e4538f7a6287907808680e04c1e3e1291808281109eff8a81010315)
(br 151
(k 6 9 0x383fc0503016843ac6b1602009141f7054f0034605071f04f450f13792e870734b7f9e865e803c501e023f645314145403468060f0e7b61)
(k 7 10 0x964f5013688701a329404b283c06028606e6c8710ed29606190690304303170e25238280a06a582515185ef0c118d9aec25080bae068602b60540c23dd829760719214061fd806b2bea42b642280b862a067e2438810315a30111)))
(br 109
(k 7 10 0x60532c642781ded462989414cc4f22abc45278a81486b5ce4061ee2c91422ae9a9a4391fd8b6c20e1c8739e45679a78fc812c2984161a42807150b0502f595148d4540fa4d904a0b0a0b0c91c4a8fec9e4515039d01)
(br 230
(k 6 10 0x27d87e5ecbec0047e42f9c0b3db9cfdc050fe5b6617baf02048d14040c22c09841448808146509f960103bf52fb08b2e0b02c7e44f16dd0f386389828820561af15)
(k 7 10 0x4ade9962a0600455b60a024169c0311c142c93c4b8602a180ad996025945d5518465aea281808021f7053301900f3b285a23f28188e0a0282a0fd5818fa8e7558022a0613c0401e76502a066da3828fc80a651b61f50315a18f1)))))))))
(br 192
(br 186
(br 162
(br 98
(k 5 7 0x468e1a5745d2736cec3b0d25a1fdfd6821375dd703)
(br 110
(k 5 7 0xc15818783f2b05919e9ae0182774692eb4c1a55efc8fb77f3d27)
(br 102
(k 6 9 0x216da5c6d8fefd5b621097f6207ea87f0853c5da5f900ec6fc9ef43487f291180df80a5e60037f6e003b1bf017f753d)
(br 74
(k 7 9 0x222380c0190dbd087e7f2df4c4edbae805592b89669212f72b00d2e0021e00874fefc00bf83f07b7d32bb134c0096b4edc0597af10202692074cba698369d11606d2048128b0301bf7f27)
(k 7 11 0x479a5dde108421210a3a5cdd01fba1ee565ee158fd5a01ded880fcbbc0f5c03dd3e21a421977ed74ff2d2dd5cbf5b848fe8f7a4e1d84efe3fd6b4c0b6feb63ccb61d9a76e1234edcb72747af)))))
(br 99
(br 42
(k 7 12 0x1688c5882d2598ae0617f49a22c86aae061a8fc583e7705969bf0bb73f100652b796806b2019ec3f029ec7d5dfc4660fe202ae3f88937f1012d04c339302766da1e60e05e761e63a00caf160157f403773441a530b0736476572f21)
(br 58
(k 7 13 0x1ca53f80882b30f31423ea04efc2c841b81ab8ae7795cdc3663cc21b737a106e020dc1484119becc3cc2cbdc01328073f009bbbfdf8077f3a83c5bcca02d50420613370bb1006b7ef006baae079a5404574055cf4ca108011081997bc022026ebaaf4203807130f301c8403909799942f9c1319802268b41c140534821b10b0d25d57370327)
(k 7 12 0x5459267e3304c8e098ee573204ecdb43cc1c038287ed24200ae75dd908abad33b034b3a30799de223b82cb8e900ddcbaae56197bcfe2e83ef649c08f288e0a179fa80515bbf25ec03519ec347c110f67e0559079826422f3163661308b781a07650b011ceba00a26165ee016b43fb3015776416574047b2f3b1d)))
(br 207
(k 7 11 0x1b5d86597ec90996bb17ce8de57328031101e5e9615c160cf457af0d46f0e00aadd911a38e73d13f61d5a0e6dc77a6060ac0d0e651fa102c032382f9c1f0193813e46c7d145b8fbf806178fe99e82d03599a61f0faf03f12d03870d01)
(br 216
(k 7 11 0x3e0ad32ea2c1c77efe02698ea74bc16c2c06021642c4c2d1ecad76214700c0501a3de8db11cdc1423828b206fe074b603bfb30147c40e4adf4ebc0fdaeb4e1c1c0b15c17ce008010b6f10802ae0e9467b00e5c47a101c90044257e73d07a067b0027ea357f1768e0a02c06cc235be980e3d808fd78010302895212bae96fa60382f65011f870d)
(k 6 11 0x2c032b8aef6079802de164e328ca470f316d5f9c0798382bb483cf253aee24eed1c7b698393700f645b0fabbf809e81f880969661e60f8055ebc07e206025a0047d94015787)))))
(br 116
(br 102
(br 74
(k 6 10 0x799a4698b0744c00207b76cbb84dfce0c348dc3f5d901886c3230102fc723131f908c230308c860ff070241ffb20ba5425c53903fc6909a53f)
(k 7 10 0x2170037effb630443027044652118bf48520c8ddc371c0e8798858e8d012de8311a9fe7e9e26e3063656f45eca80777099b8f21f90fc4da7e1289ed86cc2f78c13f5307941f806dc0d3fdefdb6f003c2f79b87e1189edc681d291a4421d0b4233f119808485ea8500f6c791f94e183fc0b82e7203a5bb80907f7806233f1010dc7af))
(k 7 13 0x7fb6f63701b5e57c6d5ad98e638fcdc0dab03003fc1b0b5f7eb60300799484822077a0b2021e23056c1d038480efc03c7af370010fc8fd6c071083cc6c809fa8d9011f948480343c5b2025a1f9081df834909642417c8481e075f8e7a5e81201f79eb2cb87b5597b80f7b13241ee6e86008021fa1102411033f3d2b))
(br 96
(br 74
(br 236
(k 6 11 0x8ce41c064b0082647c470a2c858e5db030111314960ffa405364fdbc047403e84178308a58261ff49dc1b01ce809781f058983c20c04140c4e8085c9d7b1133)
(br 212
(k 6 9 0xcf9d0700e94023263fd20183cc033910ce84a238d2067eee0200c0f6e0040c223e66007a40f55ce825b74fb0cc030f708a028f1e90e676849d113b)
(br 132
(k 6 9 0x3b1160e41844043c41d80e280f53b01c3da7887c406dcff43b80a3cc9d00342221e200c03dd509424e036e0683fc0304c1c42123e2008038a2744447a101c2c8285c392f501b1b73bd3)
(k 7 9 0x315f9c13e42e7e4e8880bf86603fc1c392757dc0c0407a5b7001019f8960880878b15fc21a383c4f513002860903b71f101c02094021eb8a00c043e200f18733a2384e94470e52f50103b1b73b))))
(br 82
(br 111
(k 7 11 0x4b19996020bd763a2b8fd5960207c2f3b01002fee629d8ed0c78d1cb1381dcb0230a232b80afb8078dd765e0227414cf0df4b72f83a00998223f2f2c46e177e2af740fe756eabdd3714a022bce8fa83a330f75d4306a2f501004bc3b258e8012f53309)
(k 6 9 0x7dcbd52235011f1a2129a05a94218241d7e1f330dc1107011310da2619be4a4432308c6c855282f0ee190a1a024b1f0f))
(k 6 9 0x1ecab1f03bba00763ba6e02811dd03ab03f070101c5efe370b005393b0141c3755819fcd7400f95a3ba1ca060f00c9f74dc238388c70aec74053303ab0f743)))
(br 86
(br 111
(br 236
(k 6 12 0x382c075b0e80e0921ba82110cfe2dcb439f8843920eb4c9d7f1b2f4b086b62f014f206da50c12eb4a72997460533)
(k 7 13 0x51a10a3424392b819ce9c9bc434120b5bc9c39024842f4c01d643c4378a3c740f1a15e1c01153653a00764763c6c85404242707a82d0d740580f5a1bf13fd30d3a008484e860891f2e0b1543dbe987c83bac8e42f044115ff13e63c7a4ee5f32d084b20a01fb463d21025651404014ed2801074e8e52fa111481038733b2e0bb713a1d0b8dd33b))
(br 151
(k 5 9 0xe8173a0285b04e083cc7c41d4eb6918275b048441e9610c2c110907)
(br 121
(k 6 9 0x1ee888c9c0d0575c440088848232716c04011108c0907130b2ec0152976bfe91004fd764211fa8121fa9e8ea1dc37f102e8c10e8a183802572347)
(k 7 12 0x6c4eb610f441e8e148862155c24441e10c120e0476e8e77423a8b73d3ab783e49c0ff61a8c0f0e4450c1d04a1f64a3438125b059e81d3f56b824b6044542c1c590b27e28aa3233b5d0a4de3679c84722192c6fd90f9ad01))))
(br 216
(br 56
(br 220
(k 7 11 0x20280ada1ea21c2a008110f50757053d00a7a9ea039dc010521ccc1ce183a12061e4075b1942404004a40eb60a146029d15022027a06ae024a401194d41e3e16472029d0e81c7cb8871d03c6cf21ea38110a828480ec68020e0e878a8d247394a506d1809e81d080e230278e04f1ebc7a6647abc7a15030b)
(br 132
(k 7 12 0x161eac650043e2ae7a07c4051e57db94a0728c056eae2a0f6841e80b281e3503b14557e400cf684c513a0221b7154f10c105af32a1ca1ab0970580e284b1a2a15c228141d643c58a7b3f201d4a060221b86e51f88117f10bcfc5fc3f117518080f3070047ec1317330040101c2c4b5be9198878d1d05bf)
(k 7 10 0x544310a222bba01e52d903ad8ca120455c3905e02ae2a072e0281d0a8284866004867a15a3004011d198281d080983f487403f487a0f0d3b8081e1181c4ccc3d09e37a3dc70fe230115030b)))
(br 132
(k 6 9 0x11ea503116252ad7ce54a0a039985703328052281d083d470588a8f04b0c0c3f4509e8f62788a8f4bec2c9ed7db90a6507a06ae591101)
(br 220
(k 6 9 0xa81861809940d5c090022a65038f014029ea3821ab2743a36470475615ca43fb953d01c1e2a02074207e5dcc7470b)
(k 7 12 0xcc1405bd8070b1982db82a55eb88e1640cca02163f21980197b483a5b0735c230b0ae2a07d29d0111014050907202004147401328545a1fb2f014cc0e8404a08161e02c8aa3233308ebfe5711dae0a8591b641419af86c0fc8b4290508514f495150100200c2859018f15d7039014295c565c63de85901150b035d))))
(br 132
(k 6 10 0x2ac8d23467a603fb47ef7e0ff9ca1f9bf0ce7c49cca0677fdb577a4e857110135634036903fc1e1c0be181e7e207d181a51a5c88010901e031e0614a021203c063c13250506a02073315)
(k 7 12 0x18a80e863481e5c03a34bd42c234cdb421808cc1c03878a352f5c3481d1b0e2586f010f17385ec82a6ea18872e0b03fc1504dda15bd0b02ab600a1fa3fdd032f42d0f5c0565c048ab5c1597111db7a3f70be904ed54b8a97a3f70b33b7003276385a1f66fc00f7a17cec50cc07c7138914b11e16062a87b7d3)))))))
(br 212
(br 146
(k 7 11 0x558222f1019e86186d58060d3ded186a60a823561a00a1a6e659e83f28ce4320222060183f014101e6826ea7006d9011109971960f3004809ea38283c8708cf403f4fc4053c3d4de581a483d4711df5149c44889574e7688a1189639e94e448dd243c3d0198f10111032b)
(br 186
(br 98
(k 6 8 0x7e026e0638c041e669070a60e0fd92e0a0676018aa7e238285a1fb034e48441808aad20fb20148b4303b483cc71a94fccf45011f)
(br 74
(k 7 11 0x1143422039dc4c4708e4eee09dfc551d87d1435045184e8e73b2445fc27c919ce227e09eff36212647e2a8ac99277f01cb01f7f17bbff85ea2f73503b9722555fc7f920686a5fa4ed206478914034f93650a3a4ac7e06220f319002b60de29e7e3fe0f97987180818420ac0c07242be72ec020040cbf43503e793c08355090bdadb2b047760f302435cf01274705)
(k 6 11 0xcd2052705503014bdc3dc05015fc9cdc0f955ec1965ee072e00803b23fb2c0d5420c069f8a781cb8127f1688840e40b2c0d579c5532c0c6581f78cb03432737bd)))
(br 96
(k 7 9 0x19115380cee9380d0102d5805dd370f707f3a11ce41408cfc0c3f1d815141bb6c0c4404174788e53089788b1d8fa28c9e8010046444114dfe4e321e0911e990132ceb1e47f7e3b012f0315)
(br 86
(k 7 11 0xd90485bb2f24550e4cb0d4652e5946a54f2f70310e3208644354388b2d3a06aa4b801f6ba80103ddc330e1c0307ba19394a048b6fe28705da27a5283cc1c06337e03946871eec8249109e02223f87f01cb4e978180f010487a8e0440a0208ce81d080468c0c0387022067a0201b0d0e3d19553b)
(k 6 8 0x47a14b88e348bc0e94284f51c50954f42ab617d9554215030110a721b10a7253070aa7bb20319)))))
(br 220
(br 96
(k 7 10 0x147ca11016acdd370cf118929cc30687d583617819bb5811538990a0ccc94c194c8d878990070cd400a65d72e1f40794bc0c54390220e0203a742283aed4e2e3211e947208c294c140ce48330a1a4325f32ca4cbace93708fca2d27429cb3f2f033d)
(br 86
(k 7 12 0x3606471e81211a389d5b234bc0d3fc050050a0e3590a9911092747f75001c9153583fe65dfbf9794a008a9f4bdc3fb294a569296756ccb0fecfb3a072b23fb011f47f73a3fe3687a979d81cb96e3b114123b0707a8e010798c821af6643d2c093e8fecb2236746406b493b974a3a8020079547d6812f4b0355)
(br 146
(k 6 9 0xf1b0ddd1503ea1b56021075301be86aa77f3d006171153804df41d4c067a9ea0d9e4a609019014e9a8020e65916079d2f0397)
(k 7 12 0x4880c563487550221eeab05180818ac490e7f72e0490a5305054a33d032ac4f5045fcf47ccf03fb0107a819eaa829394286c8517c65dd22294feb6090503fb81003cbd62a519e81cb82901239dc5b0ab0d19550f51c2d8088e0b0a720340432362187a044e41c860a03cee5e071953061a8e5c17d1d0808a80f5013d03dd3b))))
(br 216
(br 236
(br 179
(k 7 10 0xf25010c800bed1822fe722381e191f675ec0f21864bec00bc8013d0983d25fc6c0ac327a49c9002125515bfec9220781c640b89a9dad4c25c05f4113c9dc3fb1f9a31b407a583e3736d95a524492c889e5fc691fb03)
(k 7 11 0x6900cbb252cc583239070b20092c593a052580b4b4f9e0c8b2024e8690701a55b26cd901808024b070052a00a3d28020083c08a6f60034a3ee01c1a9e80c59774a8e07db8c012d068d34b020a12c0432809923fe3d9a41e607a5f5806324047e5415404f51e2c34808690125a57f49))
(br 132
(br 244
(k 6 11 0x390c817ce4a75e1ef682f431e2004e444192c9b5161eb0c3d42982994557b5f0fddd01ea2a05c7d422c93d2b)
(br 252
(k 6 7 0xca9cb62482e2482c2e485e24bd9365f6008fd8d85a2949b49691fb0027a008a828187d2f1b4920e4353)
(k 7 12 0xf401b24f53c43d2dc565c01002fa1ea1a4bd7c05a107f0103115bee8061701e9c0d0d94d14033c844bdac079838061b9b1fc1286a28ca05030f7240524190a505014908203ec3514fe9207cd8d64b9d07f0149191b12c5b250390d4c3680e92d212414157f01039f9)))
(k 5 8 0xa4ee0d3daf432c02fe067a0faa8419112b204598d294da193d0b26f0107f2f034b0f537)))
(br 236
(k 7 12 0x3a9395401a596c22d4a064eea6e6b1b20a768dcf60040cfc2583813da3705006253f0246e0bb21eebc5b2383400a3828691bd780d69b1033d0d2015b1a4090103bd7f2713645a181da4050f30345b128291652849f81bc44b175e12e49ebf808f8027b081044fc404d206913f0cad29102351d89465f95e917b21a7a7b017f5549)
(k 7 11 0x9ba7cf03c3f8185c449ba78f0430f72041522d20f31ac7b0fe8fc3d40f1cc580843690f404013b8253f6b005eebc070145b3f01879f92440a03a6c9900d920a459f8087b83f016b2f7491f)))))))))))
(br 133
(br 188
(br 162
(br 186
(br 98
(k 7 13 0x2d028836a099188eb55f900c651fb02f2d034f30280aa60f8aa803b51688e0abe202ad57e4bdc19478cd2a028cd344d029d69541b506c8f8c131988c950300c651fb69da9140c8196888660d1941a20c298a7ceb16a38692ff084ca5e08a5fe075a329fd506178fea6d775c3d084bf403b5518473d055329)
(br 74
(br 84
(k 7 11 0x1a71f65aa3bff0e3e10f1569bc3ec348bc56065fa04ca40b2fc97c44b2fb95b7e826aa01a84aa16e18fe80fd3ff1a5bc7134e9c7d8fb82782dd8d3352103e3a66f338103ec4f9046cb4420c8a44f12b0347)
(k 7 12 0x554f807949980c031fb0e653a746018073f6a0cdccae3281b2fd2b3ff09e67fe07f43f42b0fbb714c109587d8ce7e25fe7603c94018588c7f47e3a60788ffc35118ca165ff5a8a02c6e2b190f997e2f71481b2fd2b037f2a46a5307ccad0d20fa37303a104629ed00ec42c17981a3f43647e866e61b230595a788032fd0445503b511c263bcf93e1aaa819682d9f05af))
(br 110
(k 3 5 0x1e2f325fad5223)
(br 102
(k 5 9 0x2b8852a718a6c4278bf97e56276c48065d5713ddcc9c0bcc4c132bb13f7)
(br 86
(k 7 13 0x7787fe8a0516bc97e61953048c1996a22f22bca82f1509595c8d3c40305a66a77911c8c9c1fb4b86a391095c6fd2a8fb82d2971c091c9ce314d8801a7f85bda10744065e66a042fe2dbf00e85e446637a0cec45f88a3ccc4fdc1314ed219238182d0f11c14261bc3ee6607cb869178186e7a80d7f00cb447052f75f10b4afc600d5c1304f5cb4a409b395c332d11af)
(k 5 7 0x184972ada8eb4115a543dc7ee108aa3ee0425207020067702a1b5bd))))))
(br 102
(br 176
(k 7 11 0x159746c769d969e8562a5e93e4f9d85f75a12ccc332ff0f8b79e8330f09826460fea040c56c42d02802f6803ed2fbbf0aa9eade0320bdaca0d85e5a06afb836df6567a0acf4ca2b927689ea05b12563ea2b4bb0612c7c5bfb4f4dd1527)
(br 96
(k 7 11 0x5a661a86a322616829620644c13b189372c4bfaf90df62df22c4cc179d8c8326f0dd77bf74542100c2d810b8427ea01f59989e229a7bafc018d8b4ec6401a28a65a4d8285a05bf01f60a2d3b4b0cc337306afb819b90b9a203056fb3d)
(k 6 9 0x300d3c40507d40d7c540187d43f4336f4f8661f314873810315b100d3616854bb054b0b4c9210a9bccc699087fe2a320c9d8421d2f45a054b00c03670e8225e3201e3f2112f33bf37)))
(br 74
(br 176
(br 210
(k 6 9 0x14845525c8031f8d69c372323a2c8a4b9e10c9c2818315232da018a2290280e16b4cc2b0e70caa410aa070e0b4e4b2229f2f)
(br 230
(k 5 10 0x724a3221024a60acf85a00fb1b5ff45b1278959d8421120ccdbc279987232215d)
(br 246
(k 5 8 0xc8b4099795f084f978a908a6090aa7c099786c72212b3b06c139484a7ffe1336f)
(br 238
(k 7 8 0x333388410878bfdb4210843fa179697f9c84227c542f2b0767ece574044265c06c3ec422b3e0d934462696a3fa0d5f708dbecacec1681a5c030d90e5a4e01874510199e182a234b8039f700c7d5624ea600efc596555ad)
(k 7 11 0x43b2aa85e0ce057ccd24e084567c9f084e4ac34906364f8ac64e4418d8648f1c97f083fa0fb215d08a06044265d3e13c4ed89ab58959d8110909e77e41e7b9389e60068b62caaa05a534503a1ad026f088494cc1b1d6f)))))
(br 216
(k 7 14 0xcc3e627996258a9a2962588fa97d83c4391782697dc0a547d46eb14ff2c5cc06b7e853acca88f0fb40c530146eb50997053f68195e54af00ec49f7162bef5fba2b3e0a6bb33007d6321dc7ddd6966a14836069a0152c8c450a6454f330152c4d195f709a322fd0bad433056fb2b)
(br 96
(k 7 11 0x4225cbec4e27badd3c42fd306aa61e21f9914450fd8e5125f92662e45a1e0527ca426d58b4671b03190744d03d2cbc1c8799df81143c1e2d32f14ce1c94f3305a1e0d3576a17a28b40cbb054b1f1)
(k 7 10 0x15c0cce45f022b8fb9381833a729e544f06467766b3e02414697685e1f71a6049c0d67debca7ed5503bf0439283042960a0a9bccc0867c5464ad13954119383a33c90bcc7e62ffad8f3bf37))))
(br 60
(br 83
(k 7 12 0x6a0b6145405e6676720cd4416de8bc24f2b273112ec714d050bc1ad58dc330ccdc54467c084dc053b38cf976269c6bd4210b47f47ddd65cca98a081b8acf86e120b8d46e198673f6c3152b0f)
(br 76
(k 7 11 0x21c3b1519cb25695b36348c9c95a36dd8d3599b3b13643999c966e444371a83337168acf80a988ad94a9064742b0499a68281a4d3c8349c87ec690847dcecc443854d476320bddd22e23fa0434e1d17b88b8620f7eb41)
(k 7 10 0x1045fa8a0ac3cb40a1c4bc0c89a625e07814778429cc66c70b888265311b5d9c23885a1ece13554e4663c18e48644107978653b259c69c842d05f25b3e0e534142b024e23bcb4ac5415370f33d1)))
(br 46
(br 82
(br 216
(k 7 12 0xc2063faa7f81a20a98820f091563ea2c4bee05d61643a7216984be540e8408dfa84510d04d526f10657414866230229d7c1b2b7a10945d7a20a6d459112f03254115d688b50fd0b444bc2ea7ae0280ce18196a5a8b40e840be55d607ae5ea0065f4e0f5f70bc19a1689d62f03419f04416848788a2585a6702eb030a33303912b)
(br 212
(k 6 9 0x4ca6660740c641ffbfb819a9a0ce4bb254d4d2325fe0fa80c81a7fca98427f5dde1ee1f53ff2fb3101fd091d0e4392fb2f09f330ef08e4642f2171)
(k 7 10 0x667c14c327fe4f6a1776e967f72b06940cfe8a619393ff310a7b50ac44befc0752c665619df834afc7c4e4349c97f9883607784d24e70cfb8b78548cf440fd709788b19af987feda725f600d3fc4e5fe35c0c17a844e076a29cbc66637e0484e6209cc427092fb71ad)))
(br 86
(k 6 10 0x18063a02b710f019985622608ac74d4c100696ae0cd84054b0ccfdcac8c2fcbc0c6605fe075e2c8741247bf1995)
(k 7 13 0x5f9bf08c39d8a68bf26a4e00c744f1340ccc15da88c48627100ed401a9ad4e229b04c47d40a4b40d3e4fda83a0788bfe853e632a0521e3aa903bd604ec47f25fa0cc3c262e0766d76330500ed48c1681a7d6a3ac0c82632a1ee0288cee15882a66a1dc57a20e8562e0997e91f580a5323948fe0520a7ed4fdeac06cccd4090c554052bb50ecbea0f10eaa4b5230f765)))
(k 6 11 0x549f4cde0ba3203cde963e22a563a4e4691b62c4d864e4422b39ae97d803ab046243c4c4158566f1f1ab00c5e66f8771))))))
(br 165
(br 182
(k 7 12 0x391781da84b0f2b01b0f5595b58c4150789bc0f2d4ca228a8189f15053b0465e5e94219154d311344da71bc197f705cec3cac1d8075bae556bdd29c416fb38d62b0ac5c3c0543e21f9b5358182a620a95a6cb8688288a0601d88a8098640c01866c43c55ac03d4f860d152b0b)
(br 192
(k 7 12 0x1561249c068284d052343f9703710fc4d0531ab0065e6199f8160a17370164d0518bdd7809c688f03ab3db887b09490440d84878130b050841b67033708d522849d34c6f406c9a1e2c85b38314dbb0142f31390bd2ceb1799e33e7c7f58a1e058b836790884a17a86c24627e9ae22a0f987e03313886e26b8cb85e0a988314d71cf06e95314987)
(br 102
(k 7 13 0xfe91c290d07e2fc30cc7f49a472b0f05fa607d8425e673f19d1572066081e1a052661e0a8ccc11c8c899b80d3d0340f153301a1ed60e44c1e325626dce4a1e744641a0a2ea9013379ccd8527b6d1ae3c453daa87967548689b0270a6732999d92c45490993064018a807620c9b9d832560fd8a378bf18290c9f9140c17056b59)
(br 92
(k 7 11 0x1ac338da4cc5042617b8422b47ff565917bb38d82a0a9888b2e5d084fcc292397bc9aa40ca90b83c59e3d0542e933702a062bc559e3db5003150b8c9b9d84f17a90455520ac99895293499f)
(br 212
(k 7 11 0x314982171358b846df2380c030f1b5481fd239889e35925364c178187a1e9fe47f48e1e3603dac0d2395456e22ea9ef0d63fa278334f4d931866b2b0ac0c3f25f4c0f451fd00fac2b2080c139580cf51c6c0df82d6aa2b178907dc079029ad726035ac0c9d882e33e2ea915)
(k 7 13 0x72698fc7f43daf98bcc8bc50f51f8c5c9ca2c158793c8e4c250721c8c8cc4c82aa47175483be30fc7f447e79bc9f698068a179f93e079fb4cad452f31fd1eda78a2fd8bf42f3f105efac6c0f0fcdee45149187e198147f1204c2a6c9aa400f178d5693082358784e2b2fb7b1f8daa407999ac5919172f715))))))
(br 159
(br 102
(k 7 12 0xee0905126928916467640c8dc561e388ad710ca4cdc0c9e95899760c83793090f1cc5f190dc244c17441ba387a24c24326e498330c9f8b8322a561e1c6c4713d0191771370b232ee26526485eaef12654492c8bddc64e121b84d545f2c8c852d915d8ce203526540d0353f4f10984864def43515a09c91b0921255124664c71593d0c67109398be59191503)
(br 157
(k 5 8 0x15710f514192f0a58f5114e35150974495344f22bbf3e5533)
(br 152
(k 6 8 0xb2632f11414a14a97ea1a711e5ece9613e6a0a0a69e440d2a80d37bd364a6732ac385f19514cce13353d0349)
(k 7 11 0x122670cc925d06292720633a08a7031300c01f58a8072a2242a5603c24674517819e8032f3319e403950ac2bc96ca292a5e1a00da5766298de43105ec6062a2081ad1c981cad3812550bcb4538ab28396717818095f24c8a8b1859cd4710e4712f31fd6281a0963150f331b))))
(br 157
(br 102
(k 7 10 0xb447d1118338da6dac3e61f9346b2d190521a670a464cc3c19c985e33389288d712c982ee609825fa688a9b87f8903cce5914cb4f43c94b4454ac644c06f49266719c344a098c9981ad94d813d1198f05)
(k 7 12 0x104412f03ce205a7548a5168c92a208a978e34e068178ab7e7caa320d12d153b159559ccd53ba0e28a2f089376b55411b2aa2b0f12ab538d78ae53d79ba1c16da8acfcb9520f981e079599cca325e0987cce21fd9c13591945034aa15456ba4f8aa54649567333d))
(br 163
(br 177
(k 7 13 0xbb0602f8604c9204e51ace5c9bef69e41af80f5f4a8069a1c8a4ca8b1ac4139670a262df4d1343c44e11adec9f0ae069fdd12e5d7e9c4d034e61e35d385c7803254571fba704c2b1f10fd8f67616d607ecf6148bde3fc4d811507f5021639815813b95330574e6b4bcf106ae135ed3c910a44a9a26816271fe5e629d3d063ee4193d8c4109eae675fb09ebe6df099549)
(br 182
(k 6 8 0xf974d088b215b38589a3385818918880f670b8f20ccdb437d38098f110122233dd15e5c6f15cded62b0b25)
(br 187
(k 6 8 0xce4df3280c39628072b4e360c84f0339538a209110e4bd34190540501d880a6e760186c0184dcc322a5602b5a19036b0b)
(br 147
(k 7 11 0xad149ec5f9158670f2f71fb150ce072a0caf69eba4a82b6320a7c279f8520c95bf819e8ae0183c7ec5dd300cf23291bf86a4866cf00eac5607afc8152497e84a1e27ea34872826a00d5c2aca2792c33256c82b5761bac0f3954909a729c3213c245266024321f3e3f8b640a994e4a4192b030b)
(k 6 9 0x2c1431834130b055114e1302db5ac5294ada730b07dc7f06b1a482848113905ee2b490165f115a4b685ea515844e5a4324e63c4b4912c0539c32903)))))
(k 4 6 0x37d9c33a2a0995521b56436a9c5))))))
(br 180
(br 126
(br 162
(k 7 11 0x1fe87fa2a0f55681eade4189b3981d319e8a5d93cb4110440e046f0069e3feda3fd097765d80803a70addb9b114f7f0047f2c892462481a79d8788110122d06da008ceee205d4116739030363f6723bf08a83bb008017f0669e7646085d414844fe7e990104449334f035d)
(k 7 10 0x5394e754b0154fa719c84150552dd40cbd4394e2aca278ba4220ba8060a4cc0453a788a66c8c278361c0099a9cea2a2ea0cac9aa419e28644b538494f930229eb3362e8724b15754d))
(br 96
(br 82
(br 111
(k 7 13 0x10c1b148023200936017f90c8290125a1f48961480e78012ea1a2859362d110848634cdd389e671145202664bb7542378c631b7c8782ec43fbee8c743b63798cba7a0fec6f30be70fef3cbbae7398c8a499a5a241878c68a5fa1a453ba97a31ce63572d8975)
(k 6 9 0x118353a8660145149193a016b130861204e8802d62884219043626ac30b0cd86365226c66121b230f))
(br 162
(k 7 14 0x26688525fa060189e664bdb0b09e67560965fa05ab0f70b40a0084c0a520d84c5305230215ff17988c160d97b869279799d65fb623f81f55ff89274908a2d1b06ace4296173c21273d153ccc59348aa8a291dcb2460a62c29590b01033d)
(k 7 11 0x4d119362eceab29a1d4fe0637120ea460a088b969148293f11808050994cd485243187887f9e5c8bf43b97fcd4b625b2ea06ae1344768ec88c14009f8d2299b0fc4840c0787539689a9940c6ca7269861329118df6c30c8ed379e1939866529039300129118986cae9bdd419148081ac85804c2c09bdc79155e7403c199313d644c0cc98667759030b016b)))
(br 186
(br 102
(br 111
(br 146
(k 3 5 0x199331c6a8b5901)
(k 7 12 0x9709a33b8afce2bb1801597789ee0ffcbbf8025989270a477b92e41a3493eca4bcc4493d49c525fa3a80427cd97e8754f971d4868ec4f409026141a10c0401e32918610f3802c66a0d9509e26a06abafede64e004434625885dc1084964a41353d49e2ee7901202e3291729ea760fcc04672fc406fdff1c19cfcbe4218503d0619e12787f856f327b1bd))
(k 5 7 0x3327c802526b0d002b20048cd6ee260c884016b2f4fe6b1af1c85272305))
(br 98
(k 6 8 0x35807de00cfc039b10ab84f0313d73da62e93dc7f3ae11a7f52e019fc9da183b05797016b0395)
(br 94
(k 4 5 0x134054712c4bbd1357ad64e55)
(br 110
(k 6 12 0x5dd744805d11488c4f02326d1d8962aa0ba9ee6f892743136da4b1dab97e51ac55c4f318daa49a20c0f01bf5b84ebaaa03feae4e2b8bf6c65dfc0cf401a06aafec7bd)
(br 108
(k 5 7 0x23134a926bf8eb9b004855c1368ca762274303)
(br 84
(k 7 12 0x2580110ab82181430fc8029e062053cc01cf10763a6028d24f0306703b1d31ff04d89738ef4f7dd035db7358231de243c821341544a6472c4b1431755c10caeff21750c25466a2315d3774672a446024f89037f)
(k 7 9 0x359a84d5103c6c241a825054c1b54836891ae54210878435f794abf381093cd49aaf6206548069a58b4c038913cec8c030460a3187ec0a3fb033b570c66ff1c84f16ff1fd9d9ce890f70395a1)))))))
(br 196
(br 102
(k 6 9 0x120543ec5d40c6c2104c6b0501ce8a53aa7e8a40193f5d51e0b360684c0a1f91e520602ae1ec520203d16031e4593)
(k 7 15 0xae2b8ae8b4e2b88aa4110997aca098a97f308572f137f8e47f61f50feec43353edd08ae548093818aee8012301a24b7dd2a49c7681ca952549f9836a9557f005ce89004eca92293ab9e801c48060fc0e2401c4f393ab896f60496e0608c245bab81d886103d70240103271575))
(br 146
(k 6 9 0x23c2aa0a28d91e03432368a05964144185906a65913bb1d38e4f065dc8f4c82877450fca4e9190303947ae858168aae1f6e4818f9301)
(br 56
(k 6 10 0xab802862b80a03433d54849e2d0943467b005844f4333152fe6100736ae223b809cd8277662999182946149e6f4a30d336434fb0fa85929113d004028fee6e0401c515030b)
(k 7 11 0x208c3e6a61b66121d08a8491cd91185828120b6c83787e454ee16462626e9c166299ccc3d28c0145028adb8152fd15ef44401a177adb134ae7a2789e2fdeb25f1456fd4bec05de8ae553d06746112f546518147e45711971be7f630edd082c579c08c485fa2d2a9e854984145b4208cb8a85dd743ab03)))))))
(br 196
(br 158
(br 82
(k 6 9 0x1e0149431058260670c3caca5fc13024388338656521e416d0120a158c2161e18a0a586f1148413ab4d40c85b89c8d8da091b4649cc78249d5c4d6103)
(br 74
(k 7 10 0x1081aa400db47fa018078e01dfbfb642eb47f024196c812ff120b0302617e87858b82625a8477109b4240d5cac54819b2178901a96809892b031b54bf9b2a90b809210d4525aa90309858012046b1e1fcfcda2109035727)
(k 6 10 0x12a420531e4eae0ba38241491c9decd91b868938681b19370f0c296d90500c9c8d968846d2dd24c2ae06160bdcc73f356bf85e9d6131bd)))
(br 186
(k 7 12 0x1946e7407809bd654f498050b0350d030342c4193c14290309271060b3e26809031b0695abcd81f81ab89b572f21007862d67c9f2f50927e5434819191e4cbe91e3fcc848893e0bca40c344b3580676258520601968072a120186858208496844210d3c85a1740c865419424a48c108487fc2107e21094fd291adec321726a901)
(br 102
(br 111
(k 7 14 0x83398f0680c8a8320a6f461156515f09bc0ab29c4e57c19930127e0fd32125eae0217c0a3f6509e36720cc648b19c9c68be29579b16fae2fd681e016f1001336f115267e121797d26aa1921)
(br 121
(k 6 8 0xbe3347cd81a2524ccc3f326c540d8b8f22b589b10f48a79b29402431e10a2a582e05eec031e45d9)
(k 7 14 0x2c3066420c8068b9099e1b680115cd9182b3fcd852370523d2d539590a5b640b8d8cc4c8cc1b370901306b90d9b6b29c712d08a02120066c8c0b465fc576d0b52c9b0b4674c1e86c08bb0d0b464d437093894b667c7700866da388120246024076499114ae4a115e44593371545f09776b13)))
(br 74
(k 7 12 0x359c46b054acca212f1b4cc514c9b40c899c8d6d93f1451c49f09e7fe5d9b109989f12c7206425e0bc85146c20c3c9e008027fe2a00ae8039f953322c9aa4178182f039b08bce021b4a49b132220296548853638574040e7c050152c4e8884db50d8b4bc0cac9d4d8a44d8840cd63488c04bd5209905927d452757)
(br 46
(br 82
(k 7 13 0x116831b0baec04949080601c8cd86b5301b140321451f576c500636429b0b978830b8daec420180723363283c6b410040d140040d5c211b08c5cbc349b499369a1360656006fa033eae220041081cac98939b4d00c0240cca3f736360561eda2e66a9)
(k 7 11 0xed2b75d94f62b4f7ae9f7f0078edb610012d134e235c12bbd9ae0b95c9cddac11042414fca93e2e00e54030d084cc6c4fca8d55cdc4acf822822094836012a70442574b7baf0aad60134e0d414fa5821952545c2117a9c21331b04e061acfab9b82e3908c3cc426231c7d43f3ed184af42069b607ae01ac77f1f516adb33895565bd))
(k 7 13 0x10c8ae422095eec215d8d8d6030b81e369500c8cbc418d8f77635b645cd9212ecae32a1c91155f9b1ad7617c6cae4217451ac01aee758a361726c8c03950ac069a5f4e4d935260193e5d958087736ae22a9))))))
(br 176
(br 212
(br 146
(k 5 8 0x450b28a32378e413118aa1c83ce5d34250b5f0de1e03ec726f0f2b1b1d)
(br 209
(k 7 13 0x662117e2c00443167e52108482fc58a47509350be0c541d0454f161094bcaa41c87221c91127a152743084218b0fc4252095f0292d0a5d40442b21638d3a6f21c7e723a9a209377c59004bc00cfc75340f313e525f6f2c998be179c83cc01591323)
(br 216
(k 7 11 0x3fab2a91524902a9b0eca3a0c8925e06cbc3265115d6472be10549a0b13e5e3622845110b19394303f6af50bfac8e36420850e3a1a9e42a2e4ddf13c03ece53c6c2b1940c265e0e53c4f3308a0bf0b2836725e862c8b226330123)
(k 6 10 0xca362de14c84f2d107720587d8d9f90669190ac3f0c96aa4064b42d6404138ac19593d0c23faeb15751843399264c200ac858d2a51b21))))
(br 204
(br 102
(k 7 12 0x787cc13373b862de80a2a3d3308601591303c0a0289c08ea219d44c36da461e815431089a10ac8fc97f5c10ac90c098aaf9fe82a649e84e0ccbb1c7a7fa0871cc3068aebb68651b2f962862f8192d59013b030cc360b4cc36860127c852c014557c1937a0c0a0bc74831913176b)
(br 182
(k 7 10 0x2104c1934a188843032a98eca7b25c014b818a99801bc83647561344643ab14212031501bb57b006f20d91d5803a1151f50f51ec0986c8eac0f2fba7c577465006f201a6d593e01f0a4f4d0315971d)
(br 192
(k 6 8 0xf2a9268436299918824ddf036ce1d1081204919560f935d92ea0fdead0e1ea0686da015355201108225301822873fd05a3903d7434b)
(br 162
(br 181
(k 5 7 0xca591683a4d4110427a0ce40c6c228de5a066621)
(br 195
(k 7 12 0xee094104e0de194cc4c90e84948261b2321d562a57c43ea0d8b4fdc0fa8227efd756168861c3d42d51eec76b87b9ae043024e1f37a6e768f2eda116b7a4e118bd7baf563fd89c3ff97d8bf5c55d4eb0225f6762682abee0a97ada8211f72703d41f7b5553d03)
(k 7 10 0x1bc38594d3d21cca92179886e870573c6549d70bc1b19ba53c4f198bc2f538cd67848cbd558597926834bd34472f25a920a934f43d0b21dbd164e5e42f3fd89dae2aea00159132f1d42e01809f82f159332381)))
(k 4 8 0xda4b018063a18ba8daa4452c862466b17)))))
(br 236
(br 162
(br 181
(k 5 8 0xcfc9208aabd33cee2f5e818fd8421b87cc7d55030bd04b42105)
(br 195
(k 7 14 0xbc558106cdefc201672423206c5f4605690aa1a1ca0892268487cc16d4593385e1b0bccf84078db49183101e131d18b787ee079b81d811b80a3ee9e6199184f241d7d2b2d41f21fd02c1f20ccb47f7240990b782d0f0186df49c210ff4bc810fee48a92f0f96109e64f90fe979022f1d3b29)
(k 7 12 0x1f43ea49a46f06caee4e1cf390379f061bc41e0b0b73d2413f73d24015939039cfab06c182f2d7d07ee16c93eb0c0822193e91692124bd848b06ce564eccf3482397818b229709c2fa2cb09980926f08565227020e4bc39593b23)))
(k 7 10 0x1520cc8c1d6b170dab503e8cea360fec1e413a8d88d3b170f51506d0f0ea5a0e88e8c0c6c3f26414bd438622b4605e2b92ea9a1b86237810bcf2dd40918bb080d1b06c8c962345dac0bb592c141bd1a2ed62313075520645436d1ae47455211b184322104212190159030b))
(br 220
(br 162
(br 181
(k 6 9 0x19c728a108285e27f1c3715752996b08258f933c4b1619c08420a20c4aee2c978556939b5c92042d256f)
(br 195
(k 7 11 0x16aaa7c561246532d21fc082485b38927242228a95ff3b9c88449e12f2a4e164929a402dbc95027e09c56de391d03c721991784bc07928923fd379c90948d20ff4bf4a985d10a1b749bd055353cb48b2e14c8873e5dc19265a502213913439c92a524bed434cc85625409f8721986c72e1652f23)
(k 7 11 0x2e4e5bc678caaa9f159c99f069211e1315cf61004190443621593902cc73c8567c1b2b450840f92f613b056c216724f455158573c22998727e2f2d0845e1a106454927016b22f6175810737215e7802009781d3f4d074022654914c2670219461392f38c36204bc16c239593b23)))
(br 182
(k 6 12 0x2d556acf75e8700631611b67c2108474ac54170121b1d231f5054660183c746b1700fe1338ea6cb84a2300c054b954fe6d6bd3d8ac158991a062a3a1580c9f4b210b)
(k 7 10 0x1587527158f884276036727e67f60bc68c9104fec5c158fec6c54ffc0683a466b046da64a5cf867158e8840c6c0190ac82b2ab78271a1286c26462e16578dc0a8bc78824d8119c2f1d008090f02fc24513812305e3a2113604055d63edc0c9d01206315486c740a63c6c85b419aa4363a0123c8f0b214b61)))
(k 0 0 0x0)))))
(br 192
(br 204
(br 186
(k 6 9 0x7f42f8f3bf43036f80ae76fa585d8580847aa1df978098048c2103bd08ce907b82c130dc16071eb7e86cefe268124d0bd9)
(k 7 11 0xbccc01d902c869608666061d4e403336d2589a10ccc0c396d259fe800d5d7a1f7c750392dc5338b8092f4300c05fcc41f3007648d4b0ce3a0e848964a164cc6717818bb330f9b683e6fe0887ec032d0159d0696877e6c8058609128f885f9fea18fe1780806df67753137))
(br 212
(br 174
(k 6 9 0x30074a31c3e404dc0532e120855f9cdc4e9200103ab004dcec108189c02544a4bb473749af0421b4987)
(br 216
(k 6 9 0xf0daf8bc0cce59224f097a181e0489aec0422b25c25e164cc43069087f6228fe88bc25e022e5644210af849a303d593725e3a228fec3622adc86740cbb1794a499d176461701df)
(k 7 14 0xe41f8cd525202ef42a8a0206810af4dc04248307e992d02c84050d243ac0454ac990ccbc331d0dc1311010742147042fee199fdd0cac1c964042f1d3102c570b42c637a873491475178ea7433114f2420b5ae3fa5e86920601ea66870e988024d49df81)))
(br 220
(br 186
(k 7 13 0xc560b0ac4105e694e858210b7503b10761ea626e0392f6d01e5ef021e23284e3137bf0f7194029090681e3858058490efc9ec46384aa40f0840c6c0f15886707bdf9381e2ea866e739a4273fba98de9020f6f90252a7c9d8860f6f8f88421dc902cf60098bf85e17a58d302df0f10449ea0b2fdeedebcdf1066743b787)
(br 96
(k 6 9 0xc62401a5efeac81368060bc0cb40a961e2059636e0f17f25cabcf0f7002fe188048c4d088121e9600b57214b0869411010315)
(br 126
(k 7 11 0x2f3216c58e6e018cc2312469428d5f937c2f03c7abaf046178189c230bc0ebc745405f36201e39b8df1fe17bc26efe3d58063308c4d782f1d156f90ef02f0f17fab00c276f7890f74318e861183cc4e1f13fd09c3e312134bc01affbdfddfef43691a0fd0fca0c0c225e2aea31c4f121d53454044bd6433044bce434c09fc89c70f143cf)
(br 86
(k 7 13 0x1d93d4156f903eb5f560a8775f8e0cdb4054b00197a199886096d25df8a503074142b86809dd080921dfa1c9c64a191c25a18491221de938bd271f1751760a00bf81043c3311d19f1041d19d0c44252c87df05e210842f9d290765ed2ae19c853a178e8d81cb817a19988133230d121054b2740bc2564742f3217bd625889ceb7a1543030b)
(k 6 9 0x330ce661605e8666da06c873e1387a80b2e026ec66418185a581a090443a065581a09018a87a8a1ab014062b3e10c0587ab0ae062b2e08ccc330303a661e4740ebcf6150b3b)))))
(br 186
(br 162
(k 7 12 0x8b4187607b5c3e4bc3f279821598107f4bdfc7f084152c3859c811f18905eda2f9c091681b70f119c9f2749a5720fd8b12ace4597b692c3e402b38bcec4f3132d200dcc5827cac90c087e223d465bff7ff194fcf84bdfc0c5cc19761499c08390f91d8690784ccbc21babc2b1f19f37f2f23)
(k 7 12 0x300c3a165d80a108182cf6761a03d638e0a40c264e7b19c050b1d15c367b324b28f70b210902f371d312ec0b3d8072a0d3b03d8e95329ecd92ef9c2f5da5c03277f750522f90b328e8035da655c8100e3dc2c84244d1198de9720537cda3b3187))
(br 126
(k 7 12 0x991fa1839431043411a1889780fd87e4225e0617aee04046525e67396d1d01bbe218888601033303f85c0a9e3560fc6611e90fc0081998462e26bc0307402462a37c3d999bf7622410bc021d03af0ce010307402462adf204d1d6d6f88c1d1fd8bc0ebc0303b2f1d00918acf987a8826fdd8bc0880ccc232f8101e272331785e22416d75)
(br 96
(k 6 8 0x4b0e8cc14ab0dc01134beaf74890b0306611a59b84608cbcea07561ee198048a48ccc3c37bf08660780948980213475f40106c7424330ecfe5e17ba9b6b10b430315)
(br 86
(br 102
(k 6 9 0x866614852da260544ca5d9258282f338e8de3f210d2ce0f1033dd3ad88854f127f93de86669154303)
(k 7 14 0x17986866210cc96861204210f590c2a5e526903014979a50c0f5c2587fa08aee25bcd90f1014120e83c5e06761deb9523327af007422b3e6042065e1d00a1202a5286670333dd1928621a383abd2184864a181eb82d030247f03bd27750140f2a414241b1d4a475690397))
(br 216
(k 7 9 0x875615c0c540345c544683c567cc018a805018ab7ceb81d1fb054a40197877865c3d40100211032f5d81d0090c3c4303330b0023a02aa70fd0865a011f91be690111032f02c36c8c24160a19e146700f080aa1859850b01290333dd)
(k 6 12 0x2ad0c09018a81781a1eb83a019993843336c92c3d4430482a072e010ec92c3a330516e1243032700c068199b671ef4098292c4303150b)))))))))
(br 184
(br 204
(br 182
(k 7 15 0xc82f0ca063a1940c2c641916474230597808aa7b05826c032ab22d03a13285a5a954f622d638e175e1ea7d0e4de3e2667604daf07c6f6d5b7ba19942f221a6a565cc405998bc0901801bf9e385cd8190b016b)
(br 102
(k 7 12 0x2f401ca807b654806b2002b2077e01e2e3d781e9180d9c032f00e2c03c52f43e6c42ede80395004010f5116061bbfc7af367b4bd3d8037f6c9e806eb6292168016f154854bf80bbac962ea04c2f0359168a90311b3df9b8060ce4f039b00c121901591322c8c8944c670f176b)
(br 92
(k 6 10 0x5c0123409fc6d1eba96a31c59f06ebd369486fbe0d8592f176b4109827cd87535522852f7a6b2f4d756004ecd67b8e0ee2fbf0f5d50cb41d092d636a96703)
(k 7 10 0x1361d0746d52278725a0081ebbe816c9ad645c01b5aecea24aec49751b54841534f882622e0be6cbb1b549522f5efe0c402460d5c2065a1c8ec3d7f6507f83bb2a40c968187e5923010069a6381eeb65232fbf04d9cacbc806c12305a62fe304372d316d7543))))
(br 236
(br 96
(br 74
(k 7 13 0x1b004173fb39a812ea0280200849f40d5c1b3687693aba4ebb83e2c750097e94cd43b97a68180633418ea1b0a4ccbc75348a4048d0c3d8986c7f750ccd92d26a9c230507f19ed1798197d89a298981b430c81d881a0e928ce0119e70b)
(k 6 8 0xbb831b616020581eda0581837079981e16465e194377f2909b56061a6ac2fd558c4dc8c3dc4bd5956ae03ccc932b88c485f604c5cdb01e70b6b))
(br 108
(k 7 14 0x10c431941098164ece493364323474435b886dee1f20666a02338ef08434910de449218920216d24986c8b17a18c818b56514e009a9bdf844305eca02d2061a4ecc7490f23032161d027fd8e3858690315c04f4578749d9)
(br 216
(br 102
(k 6 11 0x77641f30dc3e6da00ec866460bb5878723c8c89439368746d0e8498a4a35b646564019321898290cac8b22c9791ace3a0caa49530ca432b2022c892112f4303)
(k 7 10 0x4601a6979769230c1a060485a072e24c92021d315d0b526a902f8b53238b81b2f24c4552fe008b265bb05c365ebb1211c1d1b1b43a2e00c9a092649ac8e1930105eb20d83672ce3a06139505903118087d3911606b200d34d723652f43))
(br 252
(k 7 11 0x251352436530587f0173d242891a161e41371fcc42be7841af21bfdab68120b088093f0be65042b8486e161ed60e94c1a0d934241605bfec84d84ab86f10f91886564004a401311d20232b2fe2b9949b0e858c73c37176bc6b950642e341d7d03)
(k 6 9 0x57cf039312f06d6b2518e7bf812ab82f3c0c60dad744d92802bb1918bfa4803570066b371ebfbe819af438fcea1d29402497fd9)))))
(br 220
(br 216
(k 7 12 0x18a5b8b9361b8bb141d5485e343d00e5d3e1eb2a00c6c1480a46039b0eac83151a326292898321ed633b148c5c2c861587c4ca158aa2b43cf987a89b310cc336a43ef81ed6075340e5c09e398e8d9b2f4f7622b0b5f)
(br 96
(k 6 9 0x5585a1242e7401b703032beda16934cf2312ebeda1ee14c14432bb685bce8b50c0157033d0190b13037360123c4a193e8b878199b036b)
(k 7 10 0x209b8b2922ca34ca6203abe636a248b2576d03e36a37136b2936e060161e03c700b0f253eab8129d3e816331ad62b83e205a4db8ae032066e16da17914495d0321e030b6b4f72a46e10c3e45f07cda8be01a19880343498110c3e22f83e6d4754917cc5b67c31043370f9188652caea483e221a4db8183a2187c4dc62491248c570af31975fb56d55)))
(br 212
(br 216
(br 194
(k 5 8 0x13602e5576173788c83e62c93c0b5f3305f334da79525e06189ec6e87df1d)
(br 110
(k 4 6 0x9e0183ecbd76188f45c134bc0cbb2343)
(br 96
(k 6 7 0xb02e662c97c46240d81e2f122048eb2167a07fa8a0fb230648e0603dc013d030369e2f233943)
(k 7 11 0x932186a05033350e808661d4fc1390e52624b066c32428eac8939b1be5e3a1e6074e4178e8799264295526499b2547432b21c90217594f70f71773a49808229fe83ec0d0c27f74d66a008e8320a0067c33b535814b4e46b008023a1e60c8929302603951901295c6171bf3e0c81cacd805230db8cdf03d57a3d03951d59c7))))
(br 146
(k 6 11 0x836e8718a4860cdafab1c0b00879805c197c8178f2957016331a5ee01a3f9b0980e644f0fda740326198c8460b1333601098893d03e718a482e0c8980c53e90573de749d92b)
(br 174
(k 6 10 0x3a0b95c2aabdaa1c3e40d8cb6e5ee1baa85737e702caab708dfdd920d802afce7a0071cae1045ef2e9fb71ffd78ae018749)
(br 202
(k 6 11 0x192f3d132548bc64bdc37968acca866226c9432310029b592f71cf773e064f4ac17a182f319b04c048c1fba8b2579b056de2310c808afb71173ea7fe8606df49)
(k 7 11 0x4316b7a870f915cea2b8d21922cc80a48433d074024c8df761c97a187c8be652a85655025966c2b4d311762f430e9761301490867a2642b39430f90b44365311d49f1587ed245010fe743a9206df81)))))
(k 6 11 0x62be0c57abf12432b9527f3142f13a723a9abe2fa181f2ae0af6e8d07c8ecdc2c0c5f3747a9fb5053033d2b234c48c4519c640ba5d9)))))
(br 212
(br 146
(k 7 10 0x8223229761a00cfc440aa7a5ea2ae389858084f35155344593cd49b1e112941b394c87ea052507ea0525cf14a5a7b02c7858bb0dbea2ce9268f0821214818034fa706a480622148520fa303dec81050b9b)
(br 174
(k 6 9 0x1eba8693d03493092964485247523ceb4a22c47a52149050d41a4ca94a22b09016a2870f914a3f17818f282d20863c211a868fe8352bbc496f092901)
(br 111
(br 216
(k 5 7 0x13e4bc9e108d22c824a4bc04135f4be74490bca549690920de32945e49c3299b)
(k 7 12 0x520299278371a666f400884debc3f10a6c0d01874900532529090c01528a57534da93a52949bdf88b4c8bc8b3f210147e1fb480a4c083ed2978fa990328ac6fa6aa72993ed2df84f069566c35155a42b29012bc0d4fca4dd2b2743084138ac05360fc9d0ca410a1a39b84f069557b36083293d274365497f))
(k 6 9 0x40f9938dc577e0445602762bc3f3787f49d0c28c8cd851271580a48bb4304efc01490aa2bbf0042743497f10c13013b23))))
(br 220
(br 96
(k 7 9 0x29c16960dd2c3dc0b14e074a0686903110129ca72d0294e210f1f4224cd382c0d2c54555a884a705ce88a22d2828061a40c8c041f111c142f034b3d26ca7004fd361e052733601036b)
(br 146
(k 6 10 0x33c72099284a9ff361c8967401ce8030b9b0067afa00c0b1b9d009c805cd8792aa800f848aab3a05cd805a6c6c3c940bc0c34008340cec0081aa9c8039d7d97)
(br 86
(k 6 9 0x3e73e08a520ada2ec299b9f232449948a08429b0f01e479f26c2c152c3e9087d110113b4a113a8aa0e694ecbda44d8582faff2a4f4eb3e4e9860d391082f9d7d97290ea3d9f4703)
(k 7 11 0xa8907cc0a012929426461e8140bbd00417460613a75a507d971501030177a7b02c152c3e4019e8a7508ab3c050f9801d7bf87a9e87a14a067b5e3e20f99f0775e1bd1b0e1ea00d2c3e79e04c9791b4819eaa80a2a48a0ada07a6a159f024a60a960eb4b3629e974499bd0ea9a152f0999d4dc380d35269ebb8fa34aa9927d0f902afe3e216404a79b3b390397b5))))
(br 236
(br 216
(k 7 11 0x49749a4bb2c8722cb7b246907e785aa4211c2fa9f2349edb410f4b85fd259c59095921600d646b26d2e9cc90bcf548f64091c14018ff89b03eb4a81e1ff7591cac9b10aabfa4c593600c039da7cf54802028d20736934a0089d47164598b293702c6d4d8048da4210e66c4d9da717a4e968196a17a10072e2a4d4113ad603130fa7f4b1366e7b490f2f)
(k 7 13 0x4a492c1eec95ed61612d520134a150375b513606a93a9b8032a59d166e1036a77968867e00803a226bb90272fe06016430247053d00c1682a588b052586a219b81da8893d035edfc01d9af0075ed987492712c5acc8086e19e247ad616a90976a1ca75af3c690723707f480590a6c0da59d4a0940736034d41e9f859080d35016d2060f018b4955))
(k 6 10 0x4b0183e76a0f88f65ee25a74171ed911d0e5f396b0456b25896392f5dce81fc0ce4bd7602018becf9336cd86a0d213b))))))))))
(br 145
(br 98
(br 119
(k 7 10 0xd61153ae4359fc95c2715730767f2b509d5abe2849c55c4710bee23a110f20a21454c69c33428624d791acae73272a87a8fa81b3101dc44fc29e4313980ee24e2a0aca81153b5abe780ab5cf96a35f780aae35a7c1fe2a4e5aaa9e8473c8d972110c51c8cb54d08e021cd640a0eae2781d31079549)
(br 121
(br 105
(k 5 9 0x6a83ab82f18f4c8840fd2915d0400ea9141f0f55d2464b45c9c474068527ad507494d)
(br 93
(k 5 9 0x64157be3e1507293c998398fb98c542e5741)
(br 87
(k 6 8 0xb81c8a2ba480e661489b2951650e60e0641e7c0cc541cc50406b58a40d03b860d6b14a889f28326c429e0cc860449631f4d)
(k 7 14 0x1c55040a909682d1f07c3b8607c325a41d10f9829539a94e53a08a94e4da487535449ca90840710b682bb6839493e320a95c0efed50ea8d292c6223f365a05f7e9c039254f3621770e5b2248c81f619071b31e332101f63ee3a09edf9b2518c321d0741c3ee7c2d0be25f20e9497c1c5f21514d0d))))
(br 115
(br 92
(k 6 10 0x7a0f72482b9a8cb58766b1aa0ec60d41f346903cf8866d51f9310d66a399dd443365c7f25262f20fe4c5221275ed54cd70f5ae5e22e4e67f2629147)
(br 82
(k 6 9 0x7b168383a3608a85ae38cb8b8071198938661cc1d8223317933c33f5d42625f29101ea3d274bdaa99a2330e8665e21185ee2355d60f9a633112fa279379f)
(k 7 12 0x1b236115ac5c1b0666e77077309b6a05e66f3507490ee6a7ac61023a2e5a92e6e1ead43dc532f33783b880d4f41d3ac39f117321ea3aaa44179481ac5da86a49373baa83d6b471907a6349178e5124d4643ca292665545c9488d1c055c275684ead27d56b519a62a727af91f50230a0fadc95c57cd970470a791e562a248cf87f213deab4c6ff657d55f)))
(k 6 10 0xa46a235f14ed563053a707cd15512a40fcf79a73074dd3837070681a1754c2968888e07e41cc11486852ee1e48537225a0e834ee10a6c3b229aa99f))))
(br 82
(br 119
(br 102
(k 7 11 0x1b9c4c631c78023c82b986e02c79cc13a207f804129cc12da665205c0497c8ffa526e021d9cc3709024fccc8c791085f1d08505638f00bae6ba767fc113d978229d85250220e0110b9e18e21fe0be58d1fa2d05f20e0173096b)
(br 99
(k 7 12 0x304463a074a20e0f6d572465f2358b5bd35999a8368399e88022f136362d46e3451453c7466707331b4a307752d04608a3a679a3600ab883398dcda308dc74cc1d01344751d05070f0751795b882f5388eb5842dade8bc1d6b334d)
(br 96
(k 7 11 0x5d0a4fb19a0e388be18e8079917c64de47902e07c31d9f07f8420c6cda13983a8868b6cccd4cd711b2d007c31d0761d0083eab108c95c70c33731b0f03a0eb886f0c230b8e25f420ff4d)
(k 7 11 0x3e8d4cc2f4101c2e22184cc8101c02fa712f16a0e41078ee19ba0e88c04038f584ce84cd0ddd76b170b4cd0be584441c358c4bc4d008711a8da4c1cce7e1402e1a841fe03d444737387d4ea0fa9d50684c41d07444022bc44c67de4028cf0c5a8158e840119a867cb505c8c0e1126a0e5a620ff27))))
(br 113
(br 99
(br 96
(k 7 10 0x108d55390832019b1f0198104adfac60ccccdab805011f8751693e1ee023f5f3066053f6d0703ad60e948cd31a666d5c0bc67bad56318f341c0e9f91af873070c7a211dfbe681f61115cc230f928082f538f83b9ae2074d47bd1191b)
(k 7 11 0x761c4fc8d361f914bfac6109339e3300e22330e8c3c758858330e9f93978b587cc1d0b41c0eb589a077119a736b388ea0763b13f136211f2b8c3d13f9d4e60e021cdac10f180e5ae20cdfd4451f1527a178eac4b193828199b038e69f1524b2e6a4d86439f7b7c1c040712f1fe33cd0ce6433631b37))
(br 96
(k 7 11 0x4faa27db942c03a746b998f17c287301f442c30b37547c8419cd9463985e33a20e0c8f8d81935016e60e8f60e8b68495c41fbd86b3e32360641c731b33290460b1d1ac3a478bc5f478745216330a01c641d06a464a148ce18da698601c21cd1b292840a4327e421bc31fa7)
(k 7 12 0xce1d382942338cc88199789686c1dc30f98822d03e636fa06c7d4c671052366f420dc770f441b0f98358de3c45522f19859f06c85198140d9986e5a14a6afb90a0de8b7c8c90a358dc84371b7305fa852103a9a1499978819a707534142d00e17eafbbbca46cdf0c2c4fa08cc3e60660fb8ecfa084f4e0a9153)))
(br 120
(br 115
(br 161
(k 7 10 0x3d450ba32992f02e1a049e6bc67efc281983ae9b819d6b4f742e46e205fbe233f10bd9c0705ee23e66c217b7c17af919be4c9aad417c288dc47ee4014d43607331aa6606824f5728a0682e6e292f63)
(k 7 12 0xf572214503a0e82e4b56356b19a680c8b86e0ac618e686a02edbd262221ac52a21885c0d18b5b680d1f9065b44e1b3d4506d31cd0f49ae23a15a3637574c5841abd8b40498cae687a0a53ccb483052041f94f345633307014b5129999a6692b58748e81f34c436a285c11d7e80ed59fd1d7167029c35f139aa95254bc414d16da330729312f))
(k 7 12 0xa00b7c0c20a620d5f4fc1c02520660e5217883d17a9fc1ca4142444c10620e5210a6c9b4f33896172b80802273942f519350091145024cca41c14b4632782f82d1e02ebe1a5ec60e669fb585f1fcd8be7d0483936048385820495ae6f3c5ab7e6c3f02d8c1e3c359284f3604839984daf8fb9362e3a0a1f34d))
(br 115
(br 99
(k 7 13 0x7c3ea538bf661350d6c58f067283f7a2231a34075d1c43d4d111ad774c15a819d89aa9f742d4d57dc467a3f5e0d8d63ea25807453307c04b96b02c1801e507da37a22007054ef206c6e857166802af6b2e1a266360bc41d2a0ee085fb17dad39882f534da8466e0fe0b7c06844d8f87563b50d48c20d6a6aa7bd01cbccc11988bd830d132d3233195ed404bd0527)
(br 126
(br 87
(k 6 9 0xc6a20e0104e5f01c120cea9ba715e3ad094936044cc1e9c1988c07057c4509485aa88cc1e9c01c14fb03ea1a272f1)
(br 84
(k 6 9 0x3e231d4dd3a97b85ef9b6a68ad42e60a44c17f5002661d35538f82e461fa07d57a0b919a89f64db699e4433c109f60e9ba783)
(br 75
(k 7 10 0x25ceacd1d58c3a9497b8912f51a8715f3087a45c3f41a8f8ce0e4c8b8880d876e644372901cdea6b0602e52223080f9a6383029b1610452a0894eed789514d78b59500e6653ba01d85d6867c40386cdc17293ae5403c783e072545cbc073699d78461d45ca4071fa11f9)
(k 7 11 0x3a05e9e62e3ee631723a4605cc63f20ed7823af105ebe84bdc0093ed5e252c153888d10fb38047507d8c97cd17bda817d15382fd61bb04759100f7a2fa76f70cc4a60bac3eca72f2f90035abe07d5f7a1aa9c4d8fe7ad43ebaef7064d899bd5a919322e1788d72f137394d72f13507110d))))
(br 129
(k 5 7 0x252f80745632ac18c1c34d5aca5179421384f4e35b44d43463730733)
(k 7 12 0x331086c0f6bc5ee666a17a8d4941f908b983553dae18af070a783ab2520c1a83deb44b541c88d8ae3ac6c42c62bd5ee5ea109a97c99238ad6bdec2f0d87464043435d386c076f80bc80e828cd856a419061a0d464830d8505c8dc40336a9e600a299835b1d511429da88a1a0253829eb193801270ff))))
(br 121
(br 107
(k 7 11 0x6be5074dc79379e1d14e1d2717c1d212d66c36bc5440d399c473478cceac64d9cc350d1cc9b93108435e212e7811078f0ee1b5858118f0e8d60b016c66bc33f137021cdaf149b632709)
(k 7 13 0xa636f28a43218605326a9d58c632785386be3881605b69458cfc1d0109070a4c607215323e2458d440735858f22ba7314322882d1e756302c04266c670e8e602a9004016b0b0f229d397a830978ed85fc3a7091441d178bc802a6520e66148a20b0a61a8bc49c1cc4b4713181a62b514d3b284e29c347c010046b270709df))
(k 6 9 0x28a6c240a41aa20e5a029617b0a4f6b54f30134e7e0ea93300e0bdc85aee93b18eb3183e6a88660d0be25a3301c241b2e26d9a61094ff1165))))))
(br 74
(br 116
(br 102
(br 176
(k 5 10 0xaf318327ee0c6333e2bb70674437d798e241c6998d843fd0b626b52c1323)
(br 196
(k 6 12 0x9b9301e09c7e1834322e1dcb52a26868eee70fdfec148ff9be7c513685b7fa36c7b85a7fc7329bd84249f190a44d350483f8fe0cd44c04c9a09b73fb0a8877d1057307)
(k 7 12 0xca0ff004137587fcb52a12024044a963b83409a48267704dbc042477004252f440b404244a5219809c7132324c294d81b928980ac80a1360c0f494703c0a021259c091c8c247062608f1ef162bc3d57428826c6dc679135a40bfdf8a56941db877af5d4f703f59e11edec58404c1804edade0f0c51e3e73f0773)))
(k 7 12 0x4125d154807772147f09294d1520e7f345c40241a9a52c3de01f4409d79ff8c357da80fa2c6007097fb635f59527ca6a91de1a5a873293f094d15a129f05ba27fe0770789096111212e72b2e2c4b13898cc3aa28bb80985b9a7331839c4d442a38794a680eb126dfc6db798bc4fc2517232b))
(br 119
(br 176
(k 6 10 0x3609ca5344655914360243a0483da83ad69a1049c8ebc13a689b5ed109c0bf09591b08b20701761c727918b2176b0b)
(br 146
(k 7 11 0xfe739a155158c00e8f12564602fd2a55d05c550762cfe4d8742ebb9ac5350448308bf8295513b183a682393e744ad4798a8e3163d3e4d447110711c13720844d47732a85f2122a8945c4593630b005b98385f3aa20086b3a09df469afc8e98b352b0283a3816a7178471782e0c1c07010957)
(br 121
(k 5 8 0x31824138a41d1c47350ac0907024a43184daa695a273b8acc6070240907d10b)
(k 7 12 0x3d8f61656114dc228223e824d5ee24ad84353ea4c7d510826183096307011290b1793c088598c77114ad841db44d09a421d03a09493183ae8230747b07892b6106d31d084cae6815f28d821370b055b91d2d424811705612afb203a472b07547ca3695059732b1b85838561fc3c24630b02c125205d680ec7024822f137472301))))
(br 121
(br 107
(br 76
(k 5 8 0xee181dc32b2bc070cab84a0320e921099b18f8686bb10c6d6bd2709)
(br 83
(k 5 7 0x1866a170fc3f0f638e8a5d9750328e18c1d470fb088688e270907)
(k 7 12 0x470ee250bc30488e7d11c6435eab04ef8623848e227e781ae2b1c7813f1d1894cc25294ac1f74913d4e3b9b5bf4350886b1e49c3639b11c2711c34ef8611e95f41ce311c3476fec7c1985842564709c8efa09dbdc0bad0421d2b7b1dd1f0c569384ea347a107438f1a94ac03b19c42c1d471901f62470c6e33f878c6472f5270989)))
(br 102
(k 6 11 0x9cf62b11d8c4a14c1c64e51b5cc1ad63970c1ba21b81f6214637731106e0e5a020f938488e3888595dc1fa7)
(br 137
(k 0 0 0x0)
(br 132
(k 7 10 0x1c4c94c52e602120acfc6b4e1fce60703f63452109013361f8137f6434e1e398351c0701d1c450e8080d9b002df72732501a1f1b9b50943a3b86a8e0e0ca640524a73b8040bf1a94948e008fb83b0ae203a9c0704a6ff53013320d02d901a0ea52111c09530145132020d434537307496341)
(k 6 7 0x4709cee47090266c9f2380ea78f08e9f07451914f1e7513e47075387e19027ef19472d5735)))))
(br 120
(br 76
(k 7 12 0x2206c0507942d092630141350565f2039d4a4a9194d071354d02f137b1b881b478399c0daffb0c719fb33809aa08f8e506c0cb1a3c1c0bb5892ae37b8b39aa086735289695227504d4441a948244e9b5e18cae07339a86a1a1a9721ab180a98618084889860d4654ca25a4d95)
(br 83
(k 7 11 0x1446b28a6aa43b878ee9aa9af0c6d601c990c809aa0aa55c4d004073301a02c60385d418081cd5ac770343b724571410949a09074fe072f114ddc17e83a075ff357295878f8076b007631b3706c7101d8c64ad5206c349b25510b)
(br 69
(k 4 6 0x36513b837668d87c241980e1a773541)
(br 146
(k 7 9 0xe122d0fc773f701a0eff29a075340242d8c1c01c43865c8ca68212f51dc42fe123e1e3f934038453b83bfa9aab80e0681ccd31abbfaca86ac10954c472f13049a95024d5dc31ca80e33350d1f41)
(k 6 10 0x6a6338a0833350d58c3571010d0013506a8a0e820f014d1404d50445116dc1e22585ebea321ec60d5041f808bc07450f71771343962c216fb1912c213572bb807e5090f2b)))))
(br 113
(br 132
(k 7 9 0x7530848e9a13d384200e780e921230c9c1d472084f4e139fd726a89cfc24bc4389088a10aff8d507e50905e4209c1f95720c833aa0e949fa689b2fd26c5c0c97e859341923cfc37cb4e561723256a70644b0c95825049fb89788e39a983f01084ac0d83b884a28539906b3282518fc1b45070dfa99099b4977)
(br 102
(k 7 10 0x48cce204b185c3e6012c20db984db16308c32e2663189a1384b98c62ed65e239812fea170be5ca0dd3e881b09230096338812e60e0ca9c5c73388d949b8c61853463388d9281b1b41d8c34f241dc4640b49c14d25fc33e52908914e1a68325a6a0e002c529351b732b)
(br 192
(k 6 11 0x9a230f98a6976caa43ea658abd0723772a41b0fc9c8cdc241c624074d770f9a38fa1707e4b1984a687b070b443b211999c46c17c9ec3f234d1edb23de88e14d231b1f52b)
(br 202
(k 6 8 0x5c3e60d55e366e3586a6e548494e5c1f32a4dcd60d4dcd79a2682423373587cd8c9c6684919634d0b82d09398922fb900e9232362685c6316835d1191b1f52b)
(k 7 12 0x5508e579a238258c1f84918074ad351c5d520ee8e3d84a68114d58c19716c821630c83ae39a5636071cd1b2b1701b29370eea9cd06e4e77070901f3276309a4ee20f9e6817893a6b5a3f781bf40771472a4249ddc1b052231b548482ea94737af5d)))))
(br 146
(br 60
(k 5 7 0xa63b8ce6a149553455172504c9aae85ee4552654c298a6222f19095701)
(k 7 10 0x1297c9a8021298cd43495608b9492f106a389517c9a885249abb80212adfe6b6a77530525e203bba3a7a84a6729c025f2770be4b5012e5dc243500e92ee8e03203721718c4b1e074d44ace30e151c36bc4c8b8a622cc838671f0345c94429a834460a40d8fd1f630fa22ae8c8535d17916655c044c9a8438257932ae1a374755))
(br 151
(k 7 12 0x27b549934024a76a770701d47eb881b5514c9d8c1ebd74892e48c9ac200e03b18da5c2654008028a7b0d16e0214c05157a14c1c53017b7708b1dc1aba037214c1a028ac63b8521a1d0a6ee1a86bd915c435178036e1f10520d8c8a67e229f28ee27d3205141c1394cd4058c034bccc6361ec24a732419bcd1c91357474295767ecf6420c8aaf6450771b51f)
(br 161
(br 76
(k 7 9 0xeaf8e08d8e2570bc442c31f07f93824ab88d5403a498c2303fc46cee23e1a1c45c3524ab8e20e9a8f83fd4c9901f5d3ba48d80e30554463ee21085f321de641c5c9729f2922ea28db185d176252401d7524c632178de20cd575242763995709)
(k 6 10 0xd42f51ab185e2c1042f64535710840898c923e24ab9a9482204a48e263b91c45c8c29a28464e0fb8896071191c1acc81a5322838fa4bb823ab9a817272337))
(k 5 7 0x3bf88eae6a9506a95090920e3e05c8d2e05c9ebc45108832f171f7177)))))))))
(br 42
(br 102
(br 116
(br 176
(k 6 11 0x344e9a8352c132305f7ae56a7ba7c09a683a19333b118ad0f52b4233b2fb4b3441f3bff0fc843ada521be25ec2358476962318447099bcd38d3b0737)
(br 180
(k 7 13 0x498db37b58a5360980ac87b3504cdc74dfb9dc269f6068265d371dc1a02ed9a2e937bf7014ee134fb6f0a46e009bdd2fe7b0ddb60b061681409948dc4d3944dfc5b120084ded2452ba4094969031f3c4a162cc21447f51f3faa711c13b70603febdc0ffdb673f07)
(br 196
(k 7 11 0x24812de95024de7c370925fbb603f4099f0976e920e268be389b1703f4092ffcf83c6807050bb79d82e4f9241c148bf3e5a0d6f04602024a41a0fce44ca8210385f94379fd41cd7c30fdb4bf76eb44b1181a0ff09a1a2d0907314025b9fd628f707f83df80a3f0345c073700a666ddb6f61)
(k 7 11 0x8e268f07f8992d4a848269ae189a1bae0985a778f069b6950684e889a00f7e37639a813b7123b80e13a29611cbee96039c92a04c1f1d3401039983a07f87cc260eda520687e66148126edb1323))))
(br 121
(br 80
(k 6 10 0x3fd17309204b086ec7123752744b54e225ca35e1832025a01c1f973010911238ae24e88ae73070a7adb90b35a45736b13)
(k 7 11 0x35d62064b5241971350d6140cb5ce66a0d0d41a96306141dc1c42e66a0d6bc71bedde19bfab5c3c8cb0d0a09b7dc48123989e89b85aed05f009ff95d8c0746b88c91fa449682d6b8537d848330101dfe5ae04d7df45ccb135b5c4d470d27))
(k 7 11 0xf98e2a977044dc9b199becf23cf5842522b821e573270025fa1a908037203805840bbbc025fa6108e5242e26e039b21bb148c0410ab48ae6d601cb4079d717713067d60c97ca409338cc9c3e6064366a00848c30d8ccd412cb41c211b09630cd840460236688c6923307091241933029192d570cc6cd5cc194e827192d548d1008a41c46361771370f)))
(br 86
(br 116
(k 7 11 0xe82208a51c03a086aa4308983a82067611713471cc267941d84d163ad43083c9cf84812410d23024099f03924aacffe7c313b1307ff3e04a34ed8c47048ab7783988331d108ef3106866120f1ac20684207470d10797097395)
(br 60
(k 7 13 0x1cd9a265e419bca895299096f828a255144fe0130802e200574e261177917262099501c45af753812c2b9035075d711b154771ae6c08c48115db50109574137c0a584afa61782e1b7137c52c2575d41184613301c015709119f2a450948d8148df28198d949acf85f7896880111350a41841c61cd332f3004673236a9090f)
(br 186
(br 152
(k 6 9 0x1ad6a124c88835042c81aa7091ac220d35410d1e5091a87813f28491d3e0a0e4f872848797e8350d419b)
(br 137
(k 0 0 0x0)
(br 147
(k 5 8 0x923898e123918c2736706612048d58c3500b98385d0711b8a08c6198c33212470f)
(k 7 12 0x10439d8ce682668e8cd31114e68222ba0841404eca080b9a28b9bf806b68cc3169b3a08ce049988b08c20f0fe01e53887f09634101282d21fa39180698812660d38ebd1684b18a2e68208b34477313950147f410173402905fdcc0cc3f425844d984442603a0918670d41d0433139593))))
(br 242
(br 180
(k 5 8 0x14e014e96b0701c04443d8383da88241d852a66a9)
(br 176
(k 6 8 0xb86d3b08d520e944e43336b7e2ca94f9d36108c1168332211d6b08b321149caafa4f814758499b08453f13b075d)
(k 7 12 0x334105362220e028e8df1d08e260510b62220f3e607f833dfb10262405dd27014fe8901774330cdbc03e3cf8f88ce76046720e044050d070eb682f0733082110710474044e54a0ea2104220e66df263a6034c54a1be620e66ba06c3c0a358220282ae028daaa06c5e6b5d1ad6aa1d39fb9)))
(k 7 11 0x1aa540088a384763a10a257e50ccd43305dc48c9caa1a8248e0a01247711b4a899523481dcd0083ae233574c26636a90923878c209dc9ac08ccdff430999ab88c3048ed845db904a1f15bb0b8e98190f0e2264a848e844614a99e688204888c29533639f)))))
(br 94
(br 186
(br 132
(k 6 10 0x24429c13b6224711d361d4d0501b2a002dee200ab81d00b887ba56d4a71380d1ccccd54e3ea076ae1b2a7f20d40430cbd43335010ec88021d0506a0207778941)
(k 7 12 0x4b909f5d3997e8a28336ae2686cae2bdab6836930ba95930155e6c1b1dcd002c220aba580f07cdfd12121ff6cc431179a7b802c48349dbc4d03ea539343ded40293956257427617103c0289bc88e092aa6a57344d01ea9ee3b7f4ab981a14e1e32ee055707))
(br 116
(k 4 6 0x2a4739512a510d29eb841d1548b5cd959f)
(br 46
(k 7 11 0xf84ccc221522253727f207c476c0d01453d72ac48ee0f9a3882a6290e6829f8512a00aba0869fc8038cc623e23b676154076fd3154359f3b0265f7e09812afb19829bf3f7204a7c0a31cdb51dc1e428280fccfc8f83c267f20f80f8eb78fa80e290990a35053f4f938094fae97c538d41d8929c3dd04004cc3a824d051fb571)
(k 7 13 0xab1203eae0a09814eed410423a24aef882111fab1ccfe45d66da988171449a0eba44b08488ea9c1a8229c9a3a0a3ee2255be0b9be0f1a07c7d5bdb62fc806a08447c7d4139512a1333089fcb6dccc4695380a1f11f5016e6d41f1fcad4b5df17ec4910781624769be240347e47cfe5be426a583f9355aa241c0241aba8d37a084db5051f1f5710f5))))
(br 70
(br 116
(k 6 9 0x357708704135494846a9134a92a6bdca4ee18636567e141fcaaa46d89919820cb440ea6e194cf84d6883f923c329137075d1c610d48d521184611d74729cb50a75d347123510d)
(br 60
(br 126
(k 5 8 0x3a0d1fdf050f34e0745c361fb903abae2825487ca90fb98a707cd11)
(k 7 10 0x5512b0a639acf81d4d1347c1101a22a679410789acd1355e7dac48952ee9a05ddd2256974f21a8214c1f5577156443c128ed84515d074c23b648f82b882aa68fb81d51290d5bcc2fddc026b5d05eee5f8083ee5330332f75d56b5dc879890ed921ee8d03e670a07baab8a0801ccc3abae2135447f9f0fdc95254c087e011f75705b5))
(br 46
(br 121
(k 6 9 0x228d4450523a8277042a6273bc821b4e10a6aa64084f334e069029f6ed29331f0511d270741bfc763b8a3e1a01c7e528e9aa9)
(br 120
(k 5 7 0x95254c4ee68866a66a0892a66a9852458238ef87d49c20a990b2a18f42554f10f7b5)
(k 7 13 0xd4b4071228506889781a00c1a2818a458491572f06cae8bca074c111310230a47913b8291f29cd41f0bd74076f710d1706a66a70c64403ebe666de1a5a032231e035fd4da514503f165e3147cec5503dc7dc4068f9555ed50405cd4a44a98a451c295503fd6a71271303aa947334c648bac892771550f)))
(br 242
(br 32
(k 6 9 0x7304e5f20d570df0d071bc7c0341ccd74450980d1f05034f222e6620283eaf6a0cdbc0681a0533136847eb46b508629e2b55d71)
(br 18
(k 6 8 0x50154c76b6c14353e0cc8a826fb6c44298f8293e00e0a662202e538e82c2623087cdead1bc6bc75d71)
(k 7 10 0x19b781a3e269fc2fc814347dcc11538355c07c4552fe008220eba1e41c3a1683e0a660f88d9cdf0412907170eb6b098819d68f893e028f954ec0f8b7974550f9dabda8368cc7cbfc1e586fc19b7afc7cec9f1998405016e53e3f5a0c43bca48814634e07f9984d050d5d71)))
(k 7 11 0x2981a88cfbc89c3e64f912230f71441fed607fb8c884e09c7c2680ea2f222a96309a3aa9710506aa604704139585007a74100eba03b088bc9883e9535de45c8e84441055304c9ed43103e63421c6b59c6b18888a7df3046a824d050d)))))
(br 58
(k 7 11 0x429a826f24b10a553506882a709bc8a705a2eee6a97a203426a70bbcb5807512f93ec61041cb37f730746659875b584a43fb14b30daf8330702ae9d803a7b9c836210eb7a87342917c208087574496f2a4bb7e6a0ed3dcda8a708c24440e60e12309984c45243b398132361b3db)
(k 7 11 0x131b548520509bc8d208948974108954d5be1243533410d4445356d9b18f208f68232e09aae6da9722d774cd2e5ad9885b3139500748f951c4c734d80a663c898882285dfecec11ad08d2ae6038bf5ca1761b3db))))))
(br 58
(br 102
(br 116
(br 180
(k 6 8 0x2d1164a4462381e05011ec9a7e1f83f29c7b100a0202a38dea05049ff38512911a766e956307)
(br 196
(k 7 11 0x29c51774bd10348c7f05cec3a849441fec22ddc4133e30a7c513be31fc0ff1993aa2c204cfcc9480917dcf819170246f2fd0645eee746a5839d8090701efc0103b7b09b94e35048eada068326a688483807514b95)
(k 6 11 0xdf0c374a8486fae0681e1309d10dc37891dc5f09d14b024096f05a750907f83e61b8e0fdce5f8d950260ec74681fe1f804253c4dca409848660279c4cdc8c0c9bcec617b71)))
(br 121
(k 7 12 0xe64e371246e570858c373b03761750dcb42431969bec4e32085840c85a120ec7b209c9a123189a4a092109ac632971209cee0909ee81213b104c79093709c3c849bec8712d4bd117c490661a57b10d40d1db798350db163d50d4355f8b8803a3c66c6714db1271f)
(k 7 12 0x2a41b398f658ea84b0c3e60641c194b0c6020bc7bc1c354b0bee0fa20bc4960246120d88e9c2d1997fc7327c4232008c63613c619bbc368d8b466bef32008cf0ca4dc3c070e2615d18442c60248ddc043b928240e1f86137b9233313)))
(br 110
(k 7 13 0x26c941f410024f334857ccd4b886d46150ed95a711420ec38e6206c59b1a5cd5446a8388c08c7e6ffaeb9b5310155c0526bba03a4a840d4a77493ae5c9c65ed40e75d736a623e1a1980db5ed1fec3e1253d36210fcf37b47fb01d849ff8e30ed98849b56dd083ea2e47caf6b2e120073300133c13b892ed4b868f81afe57b5410d409db0f55)
(br 86
(br 92
(k 7 9 0xccd434179874340e864bc6851c970925ecc61a3813422612612265a85f24625cd5e4070db0c074692eed57350d411e4199a8688d2b9a848881a883aa2e1dc241d8cd506c74423b8641f349db9479f)
(br 152
(k 7 12 0x410011b29d5275273465c3c010026b2e13c44602a7069d52e4e82120486a1b0359949014155132021a81a92c6119643aa08c3290f351b34418c1c02821a00889329b146ba032e75099f)
(br 192
(k 7 11 0x901c365fa4acf9c08882af1230daa51c61babceb83a33028a9090f082621bfb40e8853dd3c4252447047ca122a4243c3306613ca26ea4e08acc3ceb8ea4f120c45d521b2903c73bb4241ad7b323ef034f2890c42627c13ca35078daa41883831074b88bce88a10906ca1413c8020783e5660e133e0d4be41882506cc17110d231f5)
(br 202
(k 7 11 0xb3732a43b66ae4b373472a4eaf3ae2a52554230daa42f54ee812ea4e0241c0a0f599d41b03dcd732fde0247579070ea8d1799a8b82f3350c4246c59b5c8d520383c6dcc0d838aa2f9a01b352ca098811ac8d5067c0109b91f5)
(k 6 9 0x752cc82e63c873750e60e22b347d707dc03a0f2813ba0484c1eea4e2092554072a414a90f0442709751ae0baa4a4441f2eb3ef)))))
(br 94
(br 132
(k 7 13 0x3a6a0206b8871259fc9899a00dc8010ef283ea6a3987d4520e620666a4d070091a3ae39e024d4521aa54344fba14a44093cca8e21c4d47d4c4244bd43dc9d250406c884f1353884e92833e1824dab11068238ee6807330e8029b03889884e010380d851d71cf074269399ee84126874350d274905)
(br 83
(k 5 8 0x2a49222b3ef0340507fbceb84d1307cc3c57412703f93b35255c090260f9a49959f)
(k 7 13 0x1e05272a8ae02a49c404d25dd5424a7b876ba5f3896602aeb98b30d09a0a8e3bc3ea6a62c3ae0e3c84d4aa38267f2f83fc494779d70ef127f2baa8e60669b12ba5f0255c9dac388b84eae1046a050d049661a8fa9884153bca55cc13c490a1f3612fb88aaae0e3880ce6b1e8236a94ab084155574b2cc17790311f541078d93eae95cdd1)))
(br 70
(br 116
(k 6 9 0x12ca952184efdf3f0a08d846ba688d453e1854430a6cff78698eed7786180fc31b2b3e1844d73290d20fea9a52238d61efd747)
(br 88
(k 6 10 0x2fa54ae3b80d41331e4de60a3e7106a1a0507841799713a7dac0d0355c9eb6231d1c4e08d047d41bcd504039686a0741111f31)
(br 60
(k 7 10 0x7ccc9a089e5041e2e89b721dc3f367c08b45e4112ef788214888f988ef612f90acf037f87bc29481185c13b1bcc29217043dd747dc41d9bcd740f7b90d6ba00504ec5fae98276de6ae083821a15c143141791f5b5)
(br 158
(k 5 8 0xa44e60b95e430bc8faa08ef27bc8344471256b67c0704d841483f6b5c4e9547)
(k 7 11 0x42857110c4420c4822d119fed184e7ae02bb4e231a179060808f85397cb098a084dc153829224d11cf8683e27e4c93034846f1d1fcd1273e5157011799f04f1179ed3980735c147ccd9f0d2ad897200afd9ae61cc1c4101e646d7408b1c1d843c8745f90d3501c8e0a033350103a0888f9881282844051d6f00d8505bf31d841f06c7402075d71cf)))))
(br 132
(k 7 10 0xd10ace06c59a83cccb1984520e03bca1a068490d2f5c101a5eb22199bcbea379085f21993fdaade1a6a4e1a98ed4072440d35275a86adb470501af22176c2407126d4b4069a81c63b54111)
(br 182
(k 6 10 0x88228a098e8266a84d14971103fd94a9d07552e0ef2012139a99a9f741d6ab4466eea5ed5046c1bc9c27d53547d50427fa8754446fb323)
(br 192
(k 6 10 0x4813b6270350389ed80b86a0f7e038cdcd049f9c4b2141204d05e41f1cd527c265a5488ecc06a841c738341f6c47bc9f334b3230d1e420ea9e4414bd1c71f5)
(k 7 15 0x3308822b26df280e2e01d046c01d8d9a260b8d76a82460d4b47335e3808b983edf79660880d5e452db5f507491045ee47ad68fcdd566c6038bd5237dae683b107b4ab6b72398292d271cf6fbc599d81711b9378822a68d827963c71f57f)))))))))
(br 146
(br 86
(br 18
(k 7 12 0x2498c1de4462395456082fe221cc458c5d710bbc8e6079591c482f1b900a0ee60bdc47738b28c849603c8425131704233239144c074d82c9b1858ab63cf83b2f6998c47cd024477307419503f8c6920e9b090f12e124fcd8282ee518c352e4c9e49735554157)
(br 34
(k 7 11 0x1aa3985c39aa8fa87f730458d25e47681e571203cafbc8c1aa08ad3eae0244722c982d351701dcc1705cbc6e4e226049c4191fcac412e616936b109570325a2e1e4d8ef46b195e3c10c29dc94777322473b109050b)
(k 7 12 0x1cc4c2f89e574161382f589790c7419f9504c10898153d455890b6311c4488851117f794a82fbc48484c47050b73070213ef7ae82c1347914f21dca82ee4272ab54130b633bc2b2ac4a57345c2ac4a54239144c0a1604c5ee4098141dcc95cd9309711e0e9b89090f027890905289099b0501222970f20247554157)))
(br 70
(br 18
(br 152
(k 5 8 0x3c86aa38a21a83da299465c5633504099286444632f9f)
(br 132
(k 7 11 0x5cff9a3fb558efc29de43ea9ea128c41d47075b21bdade6f94e4207734101ade2b01a83dfb435bd067c0fede60f7cd31df83a23c788e5331066a647250753e23f686b781a1045b1e478cc3c41c02e60a2382d352b0f)
(k 7 11 0x59b1f5d1c132b104266aa5c5de40d4a7b4cd5c959183ab3399e52e0d44c1e569a159d609935e574cd0348ceb1440a1a9a0b822630714e4a9af2fe3ea02f9a564f8ac73026222ef20b9182bcd389cd35742f70e734c626b9bff78b99f0f259732e45d2e9f4195)))
(br 26
(k 7 14 0x684d0d9f008c2bf8fa7a80fef0e7de9a0781f7e3e06ab93826cf86853a09bec5af20ded03413a72719a7607ae9580d4f503c4f14d27dd1f507917e82620ff4f511c0520bc88e050d5f95fb47c1f46b34ae4e15d9a260f2bcf0e7da2bb30ba0bdc9cd341cde4a6832a0ed74009ddcb34cdbf172ba1e54e820f3b731f01f0d4117dc050d4d5797)
(br 34
(k 7 13 0x2247233cf68260f59958f24d970569a3acac8c136b8254d97791f50bf2dbcf6e81e9fed27c629fe0c61453988f64a8b03a62250507e698efc61879580f03d387e050088b98f8f297067f6a5de4467c132b57)
(br 152
(k 5 8 0x75100e22d54712622a73b134264a14c454e334233e6aa3a08c92e2b73)
(br 92
(k 5 8 0x13e1cc7d3d41f39f68317929cb805d04c53fc41ed5c8b3077351)
(br 132
(k 7 13 0x164232509c2fcb3e2e14475a2093411350787f410232e7f6782b7980a0f89cd0fe820f6ab189a608b49a660fad381a82e07a7790d54e1a820ea383fb4298343abf2014347d53fdbc9f0df63253e1879583c8fc85307053307905071173)
(k 7 12 0x1446301aa22ef22314c0779334e6462cd44b931cfa6bf88e0995882130446ba09484c1de49703fce64e23acc1e569a05ce21fb99591c488e6695834730bbc83a2b01d8509aeb898cb93197b81d5dd939a6831132699a73e523ef)))))))
(br 94
(br 18
(k 7 12 0x7acdcdda5535caa57013cd44dcc2caa5ee9e2073132b2af78e7da334e66bafce3bcac00e6a26e615c3c57132b2e41307b9956bd4bdc7131c72e413730f9540f8832a0e2084ee41d8fb89886f5075cb34afce7f2028165713db)
(br 26
(k 6 12 0x714929313ba256a820f8189fc89c7f3c1f49791c447d72a8aab9b50142673274d006a256a3f721e41d12c773419516aaa2b14e1e132757)
(k 7 14 0x3c084d4a44dcc3b03ee4b3278b9dcdfec0f1de77737fb55009978dc8130727b98580a3fda26816b12f9a90a4181c0cc1dcd9b62669cf149e6a260a2af7354d39d9958aa790ad343e15abda8ae35e9de71c0242c140426aa7730b13db)))
(br 102
(br 34
(k 6 11 0x5a4d0a5cf6601d5ee4f73b98985c8c86a5e21e18f9c2170d3694352d05d5011731e50a092b93b7211c1c42e66a074be69c4c9b1e54f1e53929cc34c4a3f4b1730905db)
(br 18
(br 38
(k 6 9 0x6ad51fcb6c1cc147313c50469da4c7c4598387ab9bfd8823abe38afb62b87c873131cc158e1d82726db2ff7f63)
(k 7 11 0xb1d52e41489b98e69e25680a1489b9d88148383fecc109dcd417eb0127e024847e4a44c550b45cae1ec78e02363c7314466a2e614134e27b67785f38e77ac4ac291ccbe49e20b8125f220c9e6aeec60ccd76c0edfcde1af3b9958981f113c562fe0e07b1d982d631d95ad7c704c4a09db0589))
(br 62
(k 7 11 0x733f27090be12d518ce657272f11cc713993958c31702439849494a73792f90d50a025ccaabe2ee0be5cc2f157270179b5cd5cf9cac4c7f27885fa0949f381e9563b304c7904f04c1d513e18272d0905)
(br 38
(k 6 10 0x92630929eee63b8398577f52f1090f279710a13273f9027ae599d61f7ea5c95d3c40744cec3f31dae82d1307d681307d6dc95d7c1bd51ecc4d8ef3a6a0bf0c5c4c730f63c7)
(k 7 10 0x97d501f2e09bbc7d49c02b981f7214853860d03c532e09eb8297303c532e5ef5ea0273e761d85fe7e6ba04c665f60ccb43d6b4130265f6ba2e97b8330f09d6dc832aebe146cc428b9ae6baff97dcd44c550f63c7)))))
(k 6 12 0x208b5722280f1ec60b412470506a63b5411f104111a809f29b62292d563045cc1c1688883aa2ef22d4b91705ae60e832a035296da389844ed2d41cb9174123)))))
(br 94
(k 5 7 0xef3459e69cdfc59b6c31558faeb86ec49123ea0e56c22e59a56d75f)
(br 70
(k 7 9 0x104221cf9d8408d8823daaa1e4b4530507cb87926828d54d0f0022233132b05daa2841462f20c5041ea60c44d4b03c8d8c237305f0f1bcd2b1f5010d3989dd0471134d52d2b0f04da185228f215e79169c2d1e534447917c4f34e4d1d051f)
(k 7 11 0x1aa8e1d4e6f21596824440ba442329a176a08364f2143335070565563057bb9b6a26119343e31c7d43ea60f8578edb09334d56314c561e4463eaefc76db09b63f42036c3aaed0445105972b41b614ba99da9763b6c24aa0cde43329028363546ddc1b090f2b8965)))))))))
(br 151
(br 180
(br 162
(br 116
(br 192
(k 7 10 0x25e3f284bc72d1fb80e14f1c57ca35f1c57461ee01c24060ec276ef4008486aa60280b62567a0092c4a9d2dc0fb03ec3d41d9aba374ac9efa66e6d8464184a7e9e24cd89e877831f83bc7b1bd0b)
(k 7 11 0x9d229060e02c3c46d13d2c0f12058df5eb44199e0e67a5abe2411cd2f4db44b28795d569beb9b62dcbccbf2cd2259ecd4f13343f7f9b13d1dc3f63d8de85a7b8a279098232b328b11f93c85808f2af31c7ef460acfdcb4cabd313b))
(br 96
(k 7 9 0x19462d48829a2819189808132d1120c454f13ca3230380827f489f063fe4e80e024f2f31147dc4c3c375583dc5d1500c135300cdc4500ca454251b8547fcbcc1be0c723fe11906068a1fa7402523ee0191401299905)
(br 216
(br 126
(k 7 9 0xa6a502203160388a021841c9f3a008b205071153eb43c408c488a2287e87888a0fd3a444110f81e5cbec0fb005143d574559f982203f47ddd62a0aca822154acb97d80a950721f60fd150221fa0fb971f1cd)
(br 186
(k 6 8 0x45010b02201a1dd1dc3dc05de87fc52808fb81e07b2f5d88360da9d7806018fbb6c0303bb6540f11dec5da2854c067f2db6587)
(k 7 10 0x27d8669742fbb7034f1b01c0508a7898118b284455c8a84f392149f165f604456bedc6122a745922d68788822447e28a06115d0100a0e4f1c36e2e646f40ba31fd13c8a2788b4a02003460e263ee27afc030983f9403c052e7a87a3ebb1)))
(br 186
(br 204
(k 7 12 0x45010ca03be07cce49e8313d069ee078b79060f71947e75c0fccdc040f14fdf070bdc0387a8bdd3dc168393c7fc5f3d703f7c831ddbf162dbf4b36c1313d44af0fb829e8f8029ba3cefcde22abc22825440a6e953f3cd)
(br 193
(k 6 8 0x8f9b40087ea599a4b12a74fcc4b5be790e950047c129f9e680210f5806833f33f15d09706cdd3)
(br 83
(k 7 13 0x721ff4f307fc7e63f613cc7fcda8300ce8758306ce45ddc814258f45afe8cd251fb0e66c0f809073a3faba0033a25831755fe1fa7b8044ab939d302d3903ecfcc1c5c8fce2c5d0453dce4073c310587fc008962d4a1e2072023e6783ae81f621cd6f)
(k 7 12 0xae93a27e79c8ba0fde9c18061f67b4ee4250789be5fbcf34cbb060fb3f30036fc587881fa55d03ec4b9ade2db4c070feae8222587e9745d83279c800afe87e974076f8b1ff0723fe008e40047f6e40b06ba008e48b5d1f9e7802078160f4c258083ecda507db783f1a84b764f510fcd31ff7587815bdc5b29803019100e82652440d44b907fcbd61e054f1e1))))
(br 86
(k 7 13 0x9425cd16e01c581d8425cdd30143fe288040b01614078b529d59a4e0083c59aaa5207e2d1fd03fac9cabc2de1be4a07fe25bf5a08b5ef4df970f137d0ed301c7ef5a1feb7d0e756f00bbe7583ae87a9893a07ec973403f60c7087e83b084b9ba601fb768b5fd051144d40b073a0eba12916961ff04a9e65a3f0943fe0a2ff12c83070f5adbf)
(br 204
(k 7 11 0x1387d41b3f3cd04189e3ee0b57be1dc3f7ba1d64fba9ef9b0a3fd2f41282203177e5f8fcd773c056380e03aed787a814c7dc16ac514ab6c1f37d440b575e259bcbf1fd10406111ff015b63ecdbd0f1)
(k 7 13 0x4ae3458e5841f9c5e78e383d3334718061cdf113903f67e61f60287f4e907a87dc1ae8830f12e83e39ade00287e839c80fd078b0f104b06395d17675836f1ff0725f2169729e2a61060e8203d5741e2ca035102f08cdd30043e072023ecd4d92884050fb5d2241e207fc3c5d416816bc1f6210f56f041018b016940e43c4bac20f9e5201f8b0f11fee7810d3e6e98bfacd5d45)))))))
(br 192
(br 167
(br 116
(k 7 10 0x3d801024067f2a2b09f63f1ec7e561fe3a8804c1b182859e92a1640f5c1f5310143563a885de8374b848375b0d5442c0fb379dde43c8279431b45ae160b8e0171a048fdde829e9ce9bc1f7ca28bdc280a1bd4e744b8d2daf)
(br 94
(k 7 10 0x2c4c17c81a069a94e749682a20a862824e90a1501299356c5b0554c4c44df24d3a0aa753cd4c298a8042b168266315931124d8e2b0c7ce2a318541fa7f62d9ce2a1f7060fbb3828c6055dac6160cf12362c4fd407bd8948275189152b0f)
(br 215
(k 6 8 0x8906158259c339fad878634b1262241f28fd9062086f7a227e12a223f20f1496a88318306256ce1880714016305)
(br 83
(k 7 13 0x209ca2c04028788be717620280c0507ba996e0f11f2256e4e07c0f74350787eb6130b63014b62712e2d35028182c054d40a060b4fd370d42614c4d123e8a8785315052b07f4276dc389fe2a12e94ec3f03dd62a579e24c4c1fb0983e716274961e23e26e04c54ac1fb2a4fc4b2d0227228c18298c6837512798e90c53f5447ec93106e9639d050fb)
(k 7 12 0xdcb41f303208a3630f06e6218a3fc7dd8a269058c142f981e054f30f12e8393f18c146f4f38b01e7e058339c0f8fe8789f47ec009ca2c07c0a1e27283014a2018b6300a518b014e4111fb3100f5109c14f4e503e8c1f705152b0fd22c1f9ca2d3cc831fb8d1ff)))))
(br 159
(k 5 7 0x22c8a09c9e289a05a7414032682c3d9c1140c6c030b0ea2618d145206411f01)
(br 161
(k 7 12 0x54ad661c9642c51948c68a360c60f45148d82c078def8265b039e122a080c1e3662946726393233b082362c85a58228f044c40308958524516ea6914116425293d88c585612c3c4089e856dd8c2588904942bcf750530a9591417455f41a52062eac4e307f8e40ff8b6302aba62826a056c4ab31df1f)
(k 6 11 0x3181858ba1fb238337c148182a6822acc4c8d526693a6704c457f4ee9a3180623130bc50031318c99a662811e12287c4c0a5612f9d9e62b36775))))
(br 102
(br 121
(br 187
(k 6 8 0x418024a3588c06de1180ee429a0c044a045060208c0495fe47fc08a0c4c01e780e286b0199)
(br 167
(k 6 9 0x418985b830102aa6339f9060214f6c2a0260c047fcbcc378a622831300e293a5fb0788f24e89827d2a606a8ca6004fc4c5efdb1b84f5fb15110449d5fb03f58a57b1c1f3d530f18363)
(k 7 9 0x9e251f8a620f058c3190ed8d61d5fe47fc8363151336c04c1b1a644d9a8185ddb07fcc62a26021bd9c4d2520cfc02418264a011ff20c2201c531442011184fe34181802629180ebcc011f6393)))
(br 113
(k 7 12 0x9d1bc04015305209115460603061acbcc418099a832bc5670046f670060c6b53801b129530124b0a40c0544109a8da6b1ff13d8c1a95e289c98299d004149ee2c2a539d830565e6ce1a9464b08e18012918c278c4ea0c6c02a6a20fcfd4121532ad8ce14cadec672d0526a093f1307)
(br 109
(k 5 8 0xe370124c292d8080202a6a0e01513f030fc5900e3229932d002932c978815532b7b13)
(k 7 11 0x59ad84a0fb38980732ad8eb164bd574594f119723a93dec7c83168389a9800c99642b5becfc1c4f00e520231807a68c7728c052c138fc1cad2e4a4060c0c10b164cc5591ec1c07317460c012500ef60397dcaceea6262558a1e20026a092f34ac48259b108064b01590f61fb09835833f8907b351))))
(br 92
(br 132
(k 6 12 0x4f14d22338038fcf29bfd4c358ac88ce9129ada08a613e1c2a0626020058c07bc3a48a6262201c071ec04341ecd405dd04264d82a559f82a26168fe1c1c10856b4a329010351)
(br 54
(k 7 11 0x3718c5ea1c0d24a3313f519aed491888213370265fb57a48af49cd4ff6f84808a1ea067ea7d144264c53698fd4b77d0279adf09073f305d3f506c6212077237c6c073f501c24008192462b207cf9431a35c826038040d6413008546212ba002067a0d80454e516f682a87310f53b)
(br 60
(k 7 12 0x358d63f60040cfc0040c6f4c412a45fe6b033500c3f3f55b9adf40c64c365a3f091240701c7a1e22ff249f6242341d45ac7fc6b06cee6b03b90096b2a404c2a883d98125b1105f202df498a611074116c51c2906b2418487e00ac8021326a221c1c1494cd676a40d74a9007527ea1441c0f9818d9a803a90900703a9598f5)
(br 48
(k 7 14 0x14c062a19e622abf2006360183f035fb07153501e23fe04c0611153b5914c154381807410694c4131054498703026622a4544987035fb35036d60f994c59a88a351e90f99bccd47ea21c0d7ed120efa3c82a87532f435a788c45403a4c381acae8517b1e4dc00e4d45acdb0361f1033703606d61760c7e622a054c4416b870f5)
(k 6 11 0x5126898f654e687e2996c4d9803a8c4a09ca891248c048d40444be8246a0e44d98ab44c981a8b5800a0d78a8af3f987)))))
(br 82
(br 132
(br 101
(k 5 9 0x5d4f0ad9c288888a0615ae845034f1046f50a4ad2e066a58ef808016375)
(br 62
(k 5 8 0x9e09a2818036b15a880255ae8ba62006dceac618d080731970a303351ec9d19132b11)
(br 75
(k 6 10 0xce822e5054c41098c6a328ca30183035113cce9b19dd4291a835ad1481b7c0414319f904b60aded46262799e6c67750fc3ab1de862f60fd46060d15a884c418fba647563050111)
(k 7 11 0x6705015d4358ad44532799c141c2df758c0d0ee5dac753111452048895808ce208a3ad28d140c031128c114f0f6ffa26a60204e8c06d19fe47fcc60acff263033900cde8718c454c458093e64144128c0c13530027ea31681ff4c98c0ef4444c98932566319e6263bd0f403976b057f35fb))))
(br 212
(k 7 13 0x41ce83ff361acbcc488ff87dcbe452020314fd271c81e9103934d54802818a6b6022dce8b618a7e8196b530c5d672fe60a33503005047b13044833104cac7fd4421c8213516b2f31ec3f208ad8a226411f71941f3031444fae14090227e0618a756c2709c0c6e1384e1e3d899587e2d31518907)
(br 252
(k 6 9 0xc631828630307d183f63fe0054ca403dec9c0a614141e061ac1565342b0d68203010a4014132a886e278fa6f2e0195a016b27004da36e78b91f94b795878d80f75a9)
(br 96
(k 5 8 0x4220f04e03934d049b6e79bc761e3619c7b01130443f030fc3d445fb0507)
(br 126
(k 6 8 0x1f8e71ff050703f5102838a2367fa1ac6cad1681dd788bd83c297ee7139cefa01c9eb4455f589)
(k 7 11 0x3fc01a78801030fd4fb004441b0054f11f52fcb6e141b00c8d08058500b0a03afe8b21b2ff6ff18aeb03db07f936017298b4601c038a0b4362036fbc22c4261b07ad0058b469f41c0183d680e03d68f8eb9b81303a88050fcc3f107df3be8035a0e060081c1ff1f98011b03f3be801808d81e0507ad276b))))))
(br 212
(br 132
(br 161
(k 7 12 0x880c1a8fb87f532827a0881a820a6140eac20c7f5ca10b04fc5040af60e47dc4993cb272a51fd758221f77590a6d97dbd80b57ba763940a0a63ee99056b0a5837b560990511bd43ed83ea089fcb6decc4bd3ac29045fde141107f506bcf40fc5041ab9505be3eeebaf18bd8033d6dc3a49560a65245033d2b)
(k 6 9 0x380fd071ff087032bcf6874900756560ea224c9e0e0e53cea4693c9327878838ff8d64f99050559590a78a30300d24560acfc445fb05079d))
(br 62
(k 7 11 0x52029d4d803372f326c6b2f328807b5a7ce8aa049bec3c9129a08823b236f9062311506a614af6440c046c0f4ea6906a304cb6a609888b64d03d8fd8fe743fe2f3831b0f0570615a98169b88acc0320b58237af272a8c833f235107)
(br 52
(k 7 12 0x360c5be461b5fd234035fb145530a248acbcc4694864831b146527b512a4922b1ed7a630a0237aa30316c1e131b274021fabf63fa10e0692310acbcdbfd60e01c03a88febacc449b3c1c42939a38452024d01e02362880503289798260184c8d37878a88fe81e11eb076b)
(k 7 11 0x3ad260218934360046cef7c534e9341a94d2213244df61e0236d64d8873459d584e1b3709fb43929e3802288a27e7bad154a73a28c68592f8944443cbda99680d04a8805ab53c70f107cc7b531ec445b0f222a2b207ea222533f506e1359a881f33f1088f63fa288fb989a8f6eb098507))))
(br 161
(br 94
(k 6 9 0xc643a4b28071f884f1f74cacad8889e29888984553488750d21485c189034d4f27e21ad4c0d91e54120cc69914d5682df05)
(br 83
(k 6 10 0x416f82541107a418d6ba957bf0614403058f1320ab2029d5bf07160724f3718a3bb16c6319f4be706459654b9e078ba4ee02ed8b283abad07)
(k 7 12 0xb9028a7d631ae4913f7700dbd72aad0441051d46f830ed9e721d60c0ec604f97af8400a4a2b18b7c18265ea09c90efa3fe5f24581c831dcbec92ea7490b160397cdf946298287887e1302805113297ced80fc9ec602c19ac2829c29aa78811bd7284179052f9abad104ea459d43d41314c0c8341328530333f6e1edc751062c034f0f145)))
(br 121
(k 7 11 0x701c44214e4a699117b0060e03e780788183a4c3ed8a64d1ac0c6b0a6260615a15347fc0381853073a8982b073a9f8fb82690a79d4531583b189f327a1d60c754f00ea620d9ca74f854394e29839d44c853f1f713e6414c560e7a7563ab)
(k 6 10 0x672787b070129ccd826ea3ee14c4fad9c1ec4c1e74444f04e6c1470a0fe8ce4f431949e6ac0c7b106823601c3869563d2b0751)))))))))
(br 188
(br 159
(br 121
(br 157
(k 6 10 0x10c0f268a8ce53ef8f944269f89af21605813ad150175e04d3ccbfa63151904c2b5f430d44e870d3fd0ac0d1bb7baccbe56834867fa598be762687494255697c345f434f36f)
(br 102
(k 6 10 0x9ac33441a2d019a8a6c13443e26b185c454d1371313d462fb38e24997dac131c46a9ba24b020fe4cb204acc56bf8a1c69eba1c6129f265f63)
(k 7 12 0xc5a0fd9c9e2281f6ce22d293e3ec7dc099284a914f035c62d67810f5aac638cba9e278fb84a228c4e31312a7c0a18c506c581a17f5ffc723ee46c0984bece528e502630122a61c52457c390e54b3eacf2604812ba188e4c726518256491434f05a72610567cdf3db4d9e2fb249f361873dbe049363254d)))
(br 129
(k 7 10 0x5e2e05d6e141714a2f8aa61690566f2196440b9381b370b0f244e22c8e89813b505a26561947c3723431e05d741d5f0ca0f173b104170587c7868f2258d98864b7d292c00c577462b35f0260f8b1e6b4394b03d3fa40d3887174103ca132d39074c370986f8514bc0359ab45a7091766ad4f31929fa71c7922ffe5d454f43)
(br 113
(k 7 12 0xe5164f6fb5187ea31fd628458f1c80b154bcce47f4ad28c5f6b3b0e4af159c0d114246355930a6aa0d23c433728554154fddbc2ca5be2e3385c138b8a8be2a90c6c2c3f0a45d356c2a8e83a1217d544509154552917219a81695a3f0c2d22848322e431509edf653114746101b38ad190323f23f29170b13)
(k 7 11 0x93a3228988ab660845c1a5126272cf467cb30fc9595435538868a0efa2869e154f46f0b6fb016866f1f9530178c2a24f5541b0f83221b78fc832553f0bc1131341a2cc7e53c1525a28724f535b17))))
(br 162
(br 187
(k 7 12 0x1469109e5fe279c89e164609e4616b63a06614a629948a64613ee56c5c0b62c0c0b1300ed4030caa67704cbe07ba43da9d82221cb67c2596818c25313710b4262d69c5a13ee85faaca257740c4f13ce45e226234cdc7a3269704cb66a20489e07dde97f89e72278b4bcc9338d3e042894c4cdf5f1705)
(br 201
(br 96
(k 5 7 0xa324c441514d669e2e5c89e261e1885a26278fb8078ac98629f021705)
(br 82
(k 7 13 0x3799201d6df8dc07278bfc278ffeb4c22780fea79917753dcbfd74de1fe8de4f9feeae498806052f84c038902d942f02e160e818d80a510440b1f1074bfc0d7f7427c6f749f97b50da22f486a1d8b0157f5c61ca9863ea0faafb8bd6bc9fe27984652f2fb04f34f85144bcbfc4f194bc328f9876165cbd0292e4ff2dd5313b)
(br 110
(k 6 11 0x2982c62761423b97792ada8ee13c5f7babf0529e6759ff80f029ffd685e5f5d337a49387b81f3272a8364093a4992018d9daccf4d55f8033d3b05eba17b4c3e9ee6f4987)
(k 7 11 0x1a7720fa1cec75d4966f2189247d3dcad0c6e431612b572bea21c6ebe221d24a41fe9ee5e62a6ac119715223aa3cb4c3e044c754ecad07cffcc2934207805ad07179bd6fc2511702252901eb4bede1440a62289bced66a937a81dafe83ec0f2f9e10ec635ab34fc1))))
(br 208
(br 96
(k 5 8 0x3fc0a04c3c0a094145f84098784a0a520983c5383c7631dd0f701fba5f5155f)
(br 103
(k 5 6 0x36c981e8103c471c9ad4b0e35a5697c8ad25b894811315f25)
(k 7 12 0x1c27dd02915784940293a1c74bfc05c96dc5fed50bfc2f25c41b4387c1b2f859d82a0f10bff54c45ab4c0a72a8434bea4e3d34c0a0387897d61d2407f97c8e2525f0755a2914a623b5f0c44a290c476bf1f63ee0280f271f10140f094147c4340f36d2c085d0583c7497d62d6fca540ab4ec81157c20587caa524aad7117c1)))
(br 215
(br 96
(k 6 8 0x8175a299372462787e4150fcc894b8229918b97227cbc5c81498462e1da2cb90ba9a78987815130b4c44f13c9604b9324ba3f1251705)
(k 7 13 0x3f221a89ee21f53130154f55c8ad83da7489225207ce3a2291305c3f2c1410529606a21284f9113c96045f1846d25569f88b8292601c885c961e1f986abad356846151a90e31b9244b47f4118577d4e3581035314f25f580d228ba0bb9511d06c2d3b248795a07c08282509f4c40c1e4b88ee76b31765))
(k 7 13 0x2b8977014e4c4b8840a7bd08ffc2ffad69a48511fdd2705aa55f599c46242a24ac54bb877c9850e9454203af32f6628eeda9fb81e172a42e07bac2f16ee02c5c4e0fb9662e6a4a7a09dc4353b0bfc17fc4cb9d6dfe2f31151c4151447f44f17c09d8e27a06a9ea6271d507f42f810a56e3ff69b547f3422a4648a204bfd6f16253d4987)))))
(br 165
(br 121
(br 157
(k 6 11 0x2b48cf22915608ac07e4542cbe7671b04b2b9017163f8d19051838d2fa1c3409c593d5627869164fe725)
(k 7 11 0xc20a5bd9e618c4e455821880f15c32b0c4560fc2431070ad7c8cc30562a26160c826120a98a6f384d3101f254d870d00d031f056be01c78066217887e1f12f509024348c09f0af65ea17a8c82a2f50917c3534612f8de0724d846f5f230345607db38f71a3f1f63ee05934611848cc44681c8c4f03854c29a064120493f180fce16260689ce70b0ac9a0bb95fc5))
(br 129
(br 187
(k 6 9 0x4c096f704d165202e36cc13adc304c8b09a863c2331d721c1350c7846620584f18be0aa863c3b1f876be120453b15033195)
(k 7 11 0xf2f50680b6b0344a7a0880c091d878a9161884a316fd2f502463c60d6f2b1ce7e2fdc8ad4f1ec074fd705f9c0918f18188a8386a7987b292b4bd40b0bf381231e30620e170f82c378594228a984130b08a06094280b13c195062e50544deda6450c4127e0e057431e1ffe2c340d251f08bc38f0680b1325178d))
(br 119
(br 89
(k 7 11 0x2e45f0b269724d9102c5c0b23029090b7d2be464d11a6f0b170170b8d33ebf389a26ad82e158f88fd58b94d1142c15979b143c3da78de4437aa8de162d556e48313dbc2b059c928b8d80b18e296b76598c44559bfaa78120b3595)
(br 96
(k 7 11 0x5529c7b51e285c1759816da9e2209f12d6159109a05d3cbd41727f38b21929f188837890ac88fc85f0d49f120b1bb586159f58a414e1c782453253d0a44a5a8a4075fc3134c44d09152300baec497c190b6b04e6294c48523dc78642cf41b1ec1b17a9481f5893bc30c8238908c8a7b6109150f)
(k 7 11 0x44550887e53c119303f1e31116c7b1f94894d3c0b478264e34594983e4549c896a3f28c7f5a2c90514be518a6273109ea60b2509f12409158424be48c02584be461ece05831075582fc6188623f29e18c98883322138a64a019851228c0c171e0882c970c2284e7fa89dd04f53d713e79896a1ac9e240a4dce27ec2124600c5c819de184567190376167090f15)))
(br 123
(k 7 11 0x62be09c31372316b5637a10c45a9182f1a4b0a2696b662ac880fc6bdad4441f835e03cc125aa8d8ce3f90c80e127e03646ce65253d1229e488fc862290c56430f0914bece460223f222791e0c381e8703d7cb503c7dd36371904429eec881717a86e45c44a8b852376a372509c240700c074d233115)
(k 6 11 0x7245316459c308483ec5cb7d88c7f407dbdae7142e0b88d940fb2a8242fdce285cca04a2c1a2f82e525782de115a68f09013063fa41e2b385d0fb057720fd2e7041f63fa019acb92bc5390f)))))
(br 167
(br 82
(br 171
(k 6 10 0x709c83ec050fd17f9c0fd70a3472ba1387c8de71f110a3f2872144c0f0287e85d89017543ec1f32f3b014392fc902ee207f43c6c3933898170f89daf80aa931ad)
(br 126
(k 6 11 0x194655d5ea248dd51048d8508aa3c23da784f0528806a9950be5a7bebad13d1aba17e49c8be2cb447f6468a21f3ad393ff6d01ccaa086a061ec5a3eeeb11511b4c92f30561)
(k 7 11 0x33b08a2596a81eca0b829c8be0d4444c0d9a9943c46b182c981f31b0e405e12280af70e5f0d0571a18634fd42bd5056223e71093131118d6a37510521b353887103650f04f395b19c0c896ac982e195a1380b0e1b4500b0e1b7b2f86c78963ac3d9c3db863d9e09c6c980289a7a4c1fb78271b1e00a9e93133b6d09)))
(br 98
(k 7 10 0xc6540fa554784f6548c81f331590e45fed0475446868c5849504483aa114ec62c3423d8f75e1f2f8932b0ace0283ecf178683dc686c783e2f3509aa1f11873e34c405192d1c42f492f822511f65)
(br 42
(br 103
(k 7 13 0x51103d2c3914c3ee0a0f670a2054f01407f5a550a9222b0b38c25497987c3105390143e61b4c545647ff0370b494f0141a5483554e5beb4015743159b0d592a288147d405b37b0a32a6e6eacd2e4a9fc89c4b4b9b85c6809512f)
(k 7 10 0x315100ea40c898b8a9310486564390dc175a04e563409ca81ebe5492b7e617da3260c722a8bf1e60ce4d68721f7125d8349309234c5847114c4e2b6d654f40f370dd2a63420f6b622a98567))
(br 74
(br 110
(k 6 9 0x2ac598f8c0493968a2930bae8275525caa3193aef78173193952ee07cd54127e3142f630f1b0b02f50302e03350d511f)
(k 7 10 0x24320d834110902d541b098c9530a1f8a62742ce1349c4d25c19272a557bd7450c78258451036132e0cd0ca9da0d1b55467090261e05190b212028c97989309599679e2ab9c4f5ade165a00e3c1b0901927051345323131442eba06e3c130d84b0c48a2035bcca60a3e49814360b40c371e078143405190b2b))
(k 7 16 0x512b02b0f9307d82f5abe0768931ab3db0803ef0f8030d0b062a204d4ac86e1fd1e4120d1f70b8131904ca86237a11523ee17856703c0a03d2d44311e57c1bc923e24e54aac48a23e014126e02ea97c4e160c8a2132b5a1798db7e156adbf3c1896472a25e098630d1ef0e3c051911ec3718658c2634b405ea855897b65bd)))))
(br 163
(br 113
(k 5 7 0x18a16ce33c831fd318d8460b139305b1f920b3815dca05bf41355935f)
(k 7 13 0x63be832c97c2b0581915039307c0f9ca583e325bd7c9423496ec32845ed669f26a2018252f30b604d56318cbdc54c931ae8e1148a9748c810419a868b4558c2c0b64d3416b24989433c98948c338cfae6a12d385af826a78684f672d13c4f671b4314f8ff1f724c39253381a4999c2b252d4f811061492b78254f39631f05))
(br 157
(br 173
(k 6 8 0x395a94c29b7d81783a226244bf234ee148d53139300d5cd5e087238d68bc4c2f0f1b04cbe05e48760d6102676b3395b)
(br 170
(k 7 12 0x72a25b144b61c9145be1a18f24c2dc5938b6be1a24c2d540b193066de10ec71c95904ce4648b22832878143fa762f85617926f6d02c2947c4ed7ce6e40fc62cc26d37968054d0992c1d85a79cd6851953081a190c38209c2d78138f04da2320d150b8d)
(k 7 10 0x126265b017760a06c2c3c14f041e260f9929f15052b0ba4e0ae48b6160781437c2ca0a8b6050a6270a028a627820785e262a2d80f152989e7d85c6849c8b041b152989aa564159170a1582f040fe85a9898058acd40ba7135f39)))
(k 6 11 0x1529858df15235748131858289f8da90331a5903f54edf056c61f11d809d12f70bde541587c476c6171b260ce2676549be8d4d3161c5)))))))
(br 196
(br 159
(br 121
(k 7 10 0x27c2446c0a95364c354567c2506858b89f1ff97c0d0b17ed45db449b8d340c19049220e22a1606a4a2aea265a094f4ea4885d25350104b82a748d2a084993c03c746004241aa6063aa4c9e0c6744fe3a3488478b5c60448b8d2893e94f254d1f)
(br 129
(k 7 12 0xd07d15058989102f8f0c1a1e410619138c582632daa7915b471209952c6c1f44c6c2080a580e4c41598355f0a82c4c05e18343c295294e0f1f97b692c5c1aa0994911c6863c48b282ad50bc53713d410f4bee06fa2789653d28bd044b030d1f)
(br 113
(k 6 12 0x4b4d052e22e14c2e16261f830a79c59c6742686f1faec4aa817c8ba8c148be194d54120d0b6b05d27d1a285304f462de90b78df41b3a28c045f4f93031b)
(k 7 11 0x30f5dc2e9ab5827d08340c4f128ca1a091f5b02c060489e36931d4e24fe3185264a3e2607aaa1f8580b711f1308913c2d544f13dc47c4cb6a62e04ae24cae8f80c01a506c6ad2815dd7104e2aea0da78f89e278180aeeb89d47c042ab553c962eb66e9ac6e9d47c018e24f6ddd248d98674018d9ba751f011391))))
(br 194
(br 167
(br 177
(k 6 12 0x463c24330a0f8788de18904189053cc443e71ee33f302d4f3078951684a89060a1fae32f720428dd94813dd168c9ec419d2cdbcbe00bb76f4f30512dc6be6453b)
(k 7 11 0x1e055480cde8f83c56e708c43206616dcffc0f883e4ffc170be3ff2d0519ad03fa61f103f4be1f07d7d43e4e12e8770fd94b848b6f1e0445c0fea828c9f98d30ac1531350be2aca0a6b62e511fdd03e188aad8059d4a87c1588a1d7d47545d14456315fb3096278bad82f1551068e117190b3b39))
(k 7 12 0x645d26a54510b00c64d54a8133b0bc5931440b27928e50209499050b0167627516b09f32391f04c5e058bc0f5f4b1900b3b932542d8c85a5e28b9320c40617f556646354542c14018f88b7e9719ddcc9cd89600d2ea4ed015ec0645c4c2502e263227a3d4831f13f05151f75))
(br 201
(br 158
(br 82
(k 6 8 0x16e3ff13831130c4260a3e0289c13094147f246b85831073ff04a0ffa7828fd683501c175c09814aedc1313c0613051f3f3062264087d6c070561)
(k 7 10 0x162242eb4128591262c216f12c21b85938260393c131712828f80785a58274c53414008d8644c7f06f46101989ad095842c4485939525d1520616aa3681713064147f040642c35890c22e3e2608c07890b006de6531f052b3d))
(br 163
(k 7 10 0xf2228b0f6826a02095754e5e094145109415753ca320c3c4f511b28c22479543c51ad93c14028a82ae325868971e2e98a8838b73687c405c98104404028b35d11314f00a1fab98393)
(br 161
(br 132
(k 6 11 0x60894c0e4f1302606ad8888a07f9481151d0834f4160614a2c0e07f834d40d3d6aa08a8298681a52a20270d415135144b69eca209aa6a4fc1)
(k 7 11 0x17d26078d841878d907042724c373e07858a8aa13ab454551bd42cd537a8a81e5607b29d81fe5b812307d37a8a997756608859461a8fa4eb2d1878d85326061ab545b65104b630e9816ca1a2d9422b07ee98155b8117d963c2db2aa83f6811796c2d088a347d207e92a5b83e45416cac083f5445c6987f7ec2158b62a355de37d07))
(br 167
(br 96
(k 6 9 0xec0182945844d1340c02f09148c050dc48031aa88a60a3e028371e47868053b190b3d019930653a1e171300f16afbbe8341a8898a88060d188a49a190515)
(br 110
(k 7 10 0x1aaa80f9a4aade876bf0fb7e4e2a0f5545b9e9384e0c4aa777b1207e7ba4e2aba0220f5b022271551dd15a624393ea95b66be28814050d07ec1b1e014ec64589eaf5542c0c6744401be8161ebe8ba5f8f0d511f)
(br 82
(br 102
(k 5 7 0xa2d5028a21b6a8163c1b47868110b82e05b13b19)
(br 88
(k 5 8 0x41061b74ff9f06f0e0f98db1416904c6fc3b2d8c57e84050643c9a5b862be192d27)
(k 7 12 0x641a0d80a014a63cfb860d05c0a333e0060d0ddbb087c298983e376a4f814de8405f848afa028c939e85e0185e09c2d08ba627630c36063161184315d9f14ea24e034a7421897ec0f7d275f92a4c306a8882a62997ec3ff2ec29867c28e1841517d0c938115f022a37e5d313504c190fcb44a60687f3ab62209c0c13dfd0803350d511fdd)))
(br 179
(k 3 4 0x189d24b7d51)
(br 169
(k 5 8 0x3f7b2fad888061e07bd2fa18ea82c0d1f5102ca20682c44355305)
(k 7 13 0x1740b829447c5d27154bea5f12efc5d1b6bff2425a08fc9efa7fe2491ee1fb7d6f0963f22f987fe1f2da0f87b8290cca87cba21f557e845d2fe38130b16ca2bede761ab0d1e1fd92cc46f628836ee17d6102c078a3d42cd502afe197e95011c589610f8a2be620faa85f1117892c66b429ad8da0a5103cd55114c164c514b0fd))))))
(k 5 10 0x7e604e53059544dac32be4f0549d8774e4faf30b0274e2da7af83e915d26aa72361c5)))))
(br 208
(br 110
(k 7 13 0x5615af8292fad7b45f05aa82ff1dc355093d4a6df74074913d493b63f7a0284ea4bbc1d740180829019300a462d948b851029d85f53b568bddb43b49070b005c9d441c711a83f6171b01410531fb1f8080e2eb63e7a04faabe03f0101c5d6cf403a8a48fc38711f0be9601e3f6059b00818023e1741e177d072715)
(br 96
(br 82
(k 7 12 0x7d073f0140f8d898b825052744a3f6129f8a2078d8b8050b8f8764a00e020a0d8b8fd8403b0802031f7d4f1e109b013260e0a03da88826054d12c0e1e4e9f5324d81e4c0cbe4058989d3a829440c05c6c1f609bed0837862584879480f04f30793130fb8a07ba06c3c0baa0b5f)
(k 7 11 0x61ab12c2e0ec3c4b034f101e4604a840cbe404b082e0dae87e17611309a060b1207ec7e060b8011fb1f85f8417291309a5f28b0220ec253051f00c360b86c03053b1440a1a0b82ea205250b3d))
(br 89
(k 7 13 0x128080fceba85f02a5f41098d87f1411fb507d661ac6c3e8c053cc5dce846095047c0436c98831ff2f8bc4820a4957cc7e6c146d359f8da0344a1609aa89929a0882523e02036167612a65ac6113c2db401a52820a49898fce8517d0a3024b930544094b080ab30b6dc517)
(br 189
(k 5 6 0x2a388580085d2816e2961440aa59b0142915751f)
(br 204
(k 6 10 0x369fa645c9b14ce32fa83e5f41f1542d66da0e9e17df5760f99447fa2887cfac28be8b816614f30703e060f9b4b1322e1049e696360fd244b990b01)
(br 209
(k 7 12 0x112c51e30f9838058f9acc1c29598bb687d070083b3e83a7e89f150f8020097f8267616520042d3f660f88a218954ffc0b1ff17883fa2f11f13b3eafc9855148383b0eca41c2c293a8fa48ea01e286a2facf0c17c3c56f264b092ddf41c08c980c0b4b0161)
(k 7 13 0xda0e01d452c0281e055f5983c982e1b02a0b0f8b87c89355112fa0335ae80e03611260a5500c342c289f5329e49a66947cbe40f818c21f2707e5f70305cbee4efa0ff04ec235987bc17438f93e1a8fd85c2c341f1c42d54a418b0d983e4b00a0f269904e2a877d5f9d)))))))
(br 215
(br 110
(k 7 10 0x5c1b138a84b118b8116d47a8385827be8519d49075d0769617d864170713eb5b401c9c550efabe479b4fa9b092083c6bafaa29b9d054111a9e88753278d5244f1a9280814cf4354424494049e075b171f)
(br 96
(br 82
(k 7 11 0x38129607b14362e028070f1b0340f095107f808188141d3c960d80e718d9dce88f0f176d02f9d8284c5c96320091f11268284eba8047cda264a0e3031f0101ea22e0186a270f044511705077d)
(k 6 9 0x3e2193b3eaf8a2c206c1c0f23134360602817611b89019070505c4aa21b4321e1308c0c6c2c09e4aa6020c8b8220081a88030103809112680dbcc0353051f3d))
(k 7 11 0x1282897363e258057c2982f912981808d85101f7d36a8ce8028ab6a78881102a7804e338d24056d9d530121f01207c087eb0a8a5838038f8280391607af96d055313a3e2287cda820f1b0025313e452c279b744a60049f5a0fc93604441d6c0a4c41f98f070153a1883b68539504ebe6d2b41e9d071510e0e3efa255117)))
(br 167
(k 7 13 0x1447cbe07e047fc2a8a48ab33ffc90229f5a0588a62aa42c20a88f8788161f43aa48215b705d7ceca9028c96e0fadcffc07f4ba1fa07d46046d0fb0f10a6161f0adb81f5107d86d050fd2fb3b11e0fdb73f31b46d0fd0092d3b81c993024a955058a23e549049d535d07955030583b511f1055207e98aede8511f8749)
(k 7 11 0x2740bc5930950205b68a23e0f8c8be1457abe1516c2ca4532f82d2c0b5997c5f7d17c9726478a2e09c54030b96629930b027150306d2696be2f92206029513d417107a1541351f01)))))))
(br 192
(br 132
(br 82
(br 126
(k 7 9 0x1725402c11d43a4686f6775172306a025391b060e339bc5d8375054107501231020e0104dc233e4ba82818ea0fca1c520e07dc0ec6c7838b2020247dd9c14008fd94e03af1b4b1af9f36793a01751311)
(br 96
(k 6 8 0xe7e01051114c4602969261d11046841226039233e200a52030a00918521ebe80214c79f70c51091303)
(br 176
(k 7 12 0xb6131104611410d01fe09f6cf06110d4109c893a068e826a322808182e096940942a3d3fa0b012841226422082409858ff87dc0b810270a410356c5d9c018211733e1c78166709026ea099692ac8109a92816093f04e0bef7b8d05)
(k 6 9 0x6b71b1b75e2befedc089c885740403ab6341f45d9c1c9a80813090070a0289be83df8df104266ace0b964720e22c7fe34098b9be8d04c1cbe407014e4078d29bf3bb1))))
(br 74
(br 96
(k 6 9 0xf63a8f0a73e7b768423f53de1928991d5bcc12b8816ce420a9a09899052f903a53137b1104c3ea28748c2212f94093f5108bb63e8249c53290503)
(k 7 11 0x21a80c5e42014d41db5f7e6b6ece108ce6a07b10043a0453aeb8201edc8f7567490943f41002fa061287e1fd7d1312e0f73b014953dc1d01d0822176080642b227e817c93e9bdf84057b1bc44a0ffad017e103ddef24111a92eb53dcada16771))
(br 98
(k 6 11 0x1742edee7823aa3574c12d5b56fcd53128411d56d9dd8807c976840685da18f051f41fe8f146140e5c8dcf272fc07ccbd0d5b885a0500cde220885b11c101b6e7167010e382671d49)
(br 58
(k 7 10 0x5f588e20944c09a7c43e636c49c499523d0a025048d1343dc9dc40281a0227bf497b0eb7e07f83475bf0970f90f7a171ab06f11010e822071a81f2be756701c753541c44b4112e86f08809a93a6775c131)
(k 7 11 0x182304476c491265c030be4151a492717f6202a4ed8580a14cee82148d415c4094901412ef249384918a34476dec06ad80237af828175083b041d9ab38cea137cf987d41695acf7fba620680d0501df8060d05f60b5a3ba171ab)))))
(br 204
(br 104
(br 82
(k 6 9 0x1e4050d5b01a840085f167c0bb7b80e5f24e029e41a3ca888606a10075ddd9f3705c0901878250d0053e19c3c9c24060a05c6c62e885f0d3e028941a09275b71)
(k 7 11 0x893100631ab0053149370140298806e3560283cdc3dd0c9531cc7dd11a6a02868fa8054d0341fe9fdd71ab3d8710b49602a21887d52e0b40c220f02a4a18228d168141c0382ece8219e3c21430f1b37af))
(br 48
(k 7 10 0x260ff0113ab88aad98e111648625130b19c1d46c783fc214303a018f07f8425943810303a218f07f81f28604e348c0ff2a50c0db403419240143f46f10f9671b4bf1b1e1b81f317c14e4b40fca8aca18380238a68b6289394d040129d982c80a798428a3a4713f3012d034b)
(br 244
(br 176
(k 6 9 0xa00a890200d797c00ac81f2cf120555ece1ade2176842107a976bc559aa4e1f247cb873c563c1fe25b3c408b71e2964225b3d1f2815943)
(k 7 11 0x4481eeab430064b5c8355119c14fdeac0b6fc1cba17fba5a3e3135e02e262040cda0a3abf9d085f9a10fd49b124e07c7742e838ba021eb5e2a004543e20720e1ea012b20e1f2ba0387c42bd42620e2b1a12d9c6712cce0d6f105c08f1d7988381725978960e877e6e06e1ee864698e1083e32f12126d81f189c7311926e875e2183fc161d25a0ebac53db3))
(br 62
(br 181
(k 6 9 0xbe860b8085a0e02c04be0b41cc56c024050406361fa7484e1ee39c4a165fb9c9ef483738a87c851b300ea2060f5f3)
(k 7 11 0x391c402b202d6d9c5d91e3ace2103fcc94312a2d430112a86265f02d43013398c081872219696451211648c21969644206da09a4e6203c4740104e5413e3090042e01e3854c5646f06f0f9010f9a185901228483f25f06dbf591fd17a15390f9312d00c1f22043c0a0a87c84839052f982ae70f9316707))
(k 7 10 0xb012f8751505c8756622a4fcbe1b0ea866203a7e2246a091b69524d0d54c159f0033e129becc2c0893424a61685948ce5305a8c8a46960b6cc0b3719c031ee03e59d1b1e2c8525a8606b5628b8ca4b45fd7ac95ece1b4144108a88a98839660086cdc518f712e2a16858360bc31c6863c1fe07c9c42d0b431441f521d58866e2882fb17f35081f501af153103)))))
(br 212
(br 104
(k 7 14 0x4a8b69f16c0296c5c76021690ab20e620054d970f771ab2343ea7144bd836388c4bb38afe8b8112d073704e5a1082e51028238263561c82e2501ce4de5a05c4ae22f21374307900e8524039a85ac1799737304490151a0f737970c4051bcb80a93424e25cdeae1c47818134231c067c16e3c120e03df80912dfee9b82e5905b4ddd217115)
(br 167
(br 187
(k 7 12 0x2df485c3a17b8bed0e0e8a80fb391bc605bdc5b0286aa2be6298a62715eb80f9c097d83e4870a9fecf8bb8107d9df483e6ee623840c761c63a2609a895acc890446f73502e1ebd22a35f3e1cc5f42d809c68a1d09)
(br 194
(k 6 7 0x599662b5fb0ad6659be83a127e05c1ee565ed9af8ab6dbd8370f50fe96a1c3f705cec0fd045d7cc0f95f1531)
(k 7 10 0x2f1722a4c1799e86a17053a41b1f9012061a8883c5544ac9d4583e413c4a482f8485d987d059249c1b00826051d430a95b79663122b3cde0f99a8811122d3a0fd170516c021ec4c350e87c9b808e7a882e0a350e988a8188aa881713289a874312fa2c1d4d052b39)))
(br 111
(k 7 13 0x74275d41d5f2b6f02bbb9d8d1f4124249916012f95952378a2cbf3a378b4c043a72590315f1d8d024914321812749dbb07f5d615854f20885837a31b292445620d0d25140bb301164e34e90b8db81f3391d21fd5f46ce806ca56645e9592f4e145044b46f1a33901056013905245b95daca34744887dc045e28816140e84845e94313213b)
(k 6 10 0x3a9894a92b30023fe1894accbe562f8b602074c45407949345e56722cd7c5f9d8d16d64050a9d63a0ea181d5f1785b1d6383c0f350139014b61d590bd761fd38425bb1d8d3b))))
(br 116
(br 236
(br 111
(k 6 9 0x3125c449e9587ef940919d1a6210a186710d78567bca18de9f83705a18620bbd02cf68c05808867e312d)
(k 7 12 0xb07f824fc431308d17c50e8a981433117a6252801e3738fc9e42c3385812562c874ce4a1a9d404158ba8c33a9ceb0b7a63020742459430acc5b48c7713ec22261ebe85a3704ce333e3a141300968587a5612168161d594310c2a75dec1dbdb1d643d9db38a6024dc44b6bc08c3e75c761684de98838861581e163045a16d78587888c04288fc8a62b11254b))
(br 244
(k 7 11 0x7b31c1ee862ac59338c99fb719f9cdc170ff8ec16ac884242f1c0b4c6ac6e07f4a2d1b87fb61216de0271c0e84ed80ef6118d30731ab02e42049a6620e6f1b5e10d2e012b2521dcd65ebc031c98a0040f9200e7dbac85e380b4241c09c50b6f08c0ff0b00a529f84edca5c9432b3d)
(br 220
(br 96
(k 5 7 0x2c0f7374301e9a0791817131283fc2c2f54e80713b1046be61e22fc8dd2f54f171433d)
(br 194
(k 6 9 0x121bcb92acf1ff8072f7b70956207ff3cfd85de807faf89431ab0f503fc4a03a753dc072f74a9ec0737b7af)
(k 7 11 0x18f46e1d564c479134a696164241c4d0310c29af30eac233c81359b7379f112c13922564c46089837517703fc4a17c4cec7789350e442098947e24b5916e26767a0b92c120ff1281ea1f15b97d8a76015e40f100f4b6e9ef135e178e06f6f5e1138f5e625897c4eb143d51262dbd78dcc53d0b6f)))
(br 194
(k 6 8 0xdb05f1c2c0e80e2e63575e3d80ffc74a85de8090de5c03ff1d2a76177b3f602f1447b3cfc0b1307b7)
(k 7 13 0x9a3755956673100c17a5c3c401024638a76009d6240b94a6f3e27983ec2d08e94f41a87cc241ff7a176eb21e8063d5e8581201989fb80b4279ebe259f1c075580b1baca185e05edcc50045117b70b0d6256402c4b39e958227b4234f5310be76370bbd0076042ebec500ff5f00ee9cb8fb616ab3b016ed85afc4d780b0100f10b3bc53d6f)))))
(br 220
(br 104
(k 7 15 0x527f9880a9527c0d07fa7c01a683e3ba1eee200b8e04437bcb5820b82e520d80a2e5a0a20500f080a530ab2c10f531ab0c512f6008152a0f2da7c05310ce820302171a1378878d822014259c790d96839bd783a0eac83117008a20e5a1045f04035095e0188c2e0a1a0ff6787)
(br 111
(br 182
(k 5 11 0x2244d1187d52a9705897abb13b00e9d40b38860b2146b88c4c50ebdd430f72b)
(br 193
(k 6 10 0x36512580e2f629c8c571189027e27187c8c5710bc3e42f3f12d5902c43db9b81247dba481f702fae3d1681710178e713b6708616420dd563887ba18092ad3a86460b3d2b)
(br 83
(k 6 10 0x1d4d1527ea30712c3a0bd0c36020090251979cc2ac81f8f99c83617a1a58f225a186c040b2481a839bf2836728d9d2d02c9d2682cf4ac0911681014321)
(k 7 11 0x20c83049f4fc7187188078d583dd0c06a544e1631bd2544f0e042a29d0bc17d6c53f70840bc50ce893795bd43b7b87c81dc709a55a182cf4ac25a19080a07a681cc50de546d9c01c3c22ce18a7a212059c3c67391d6f701a1107b392c10c4c2c67391d2f9e1))))
(br 167
(br 96
(k 5 7 0x1301d2303c3dc4c1d275021ee0a860127e010502c8905d7c9ec0945133d)
(k 7 11 0xc431371105c3a2bd0e62a2820e80a9a1881231bd06e53467b11590bf1e1c914011cbda490a8f02635c4352acff4953b3112a0b0dc3e611795127c6c314f84c37b70c4ec24a4110580a922863cb2e210d6c07a5849b8149c84d440a1131892d0f5420d8220f5bc30440dcf96f445f230d254f6409b92a81bd0b67e133d0967))
(br 181
(k 6 9 0x24401004a4715b16d367c0b4f9a289608acc4446705cd4314d134a41ad783c4121be3c6e4f122d82405c9d6d9c8d0417a18045b5f0f)
(k 7 13 0x16d521b0d9d17c741780f99698ba97ee49d5f3084212f0f9431640e85d040b110243f04079e9584a31158e4b2670042b004e42888aca7e9483ae7074fc40200874978467451c40f72b5f813143a188458eb2234c4130bc110f3e0985b387107ba1829b88a48a260f3d2b3b23)))))
(br 94
(k 7 12 0x24622d83c261582786fa1d84413a8a08687e1305440b3c493867132b090f2376dd781137023aee71dd78a819f5e0c7e8213cc544774078d78ed24c41c0b268021e02aa21a27414b0340a06c34010d934956c0531df)
(br 83
(br 159
(k 5 7 0x218368d9b8790426ef88606b602c3ca66d13)
(br 194
(k 6 8 0xbc9326dd81fb8b98e29d4032d81413c50ec3b4d711d1dc1fb07424fc150583f158abe83a122600a1e20f51bd780f9e340811173b153107)
(br 187
(k 6 10 0xe3e6578557aa31e4b54401039356c38a040e9a16c9ca609df05003161885a916380c08a2050fb244961f32f032541d0fd85c2c40e29c4d46d2d13)
(br 201
(k 7 14 0xd8062507f83585dd00e852e0b14606053bb131c3f66f00cf2fa6e07a802de05c1c02a2039a9881b03058ea06c06fa0e6e0150d24a50047d0781128bcc4b44080b1418b7bae081447ec2c9a262188628d88a87916011f8ea012fb03ca2268fc16c43d27032b)
(k 7 11 0x1b370f03ada2607403723f10c140c0bc044b167d0350f100a119385011284e04b4151382c096e80216764382d24df310254eba81cdc9d01603029200894a500b1604c4b4118dc3c02c06143ee3703036896ddd401cd5f49b120b90c4a167a1a9459204e281e020063f64d897515132b6f)))))
(br 215
(br 28
(k 7 11 0x7818efc281e6e3391ad8fa390ae044c038081e3a2c81e560841f2b7be0717006b221bd1fb16c4987e8a22f5fd031c6060f0e56c5e0e7e339044305878738589906eca21456c1253df1261d05646026a29846ec9321a881dc88618a68010490c2c338989d340c409b838ea5914c3b0f2b0fa75bb672305)
(br 39
(k 7 12 0x3fc621a0150c277c0b878440a0e0e8076fb354884b433e8780e22408281851410622e0a2d8a2820f0a0945b188dc5d0c3a4b01405590706e56061e219c0f1db91276e7e05934144c0e95af4078d58a3b72039f8ea03c0875311fe28280ec1026b6b22db381e19cd41e81132b1723)
(k 7 14 0x113729f41e62806dc0f1fb1bc1412b78b81d28898e2755b07c081e205d041505850142e460750c38ad8bafe86220a88314d5b81df15e6f9b96a58150b4242d510f040ca96a8a085ab6062b62e0fb20c222d80c082838130880e0ace4b0840507932e4c5051d03)))
(br 226
(br 39
(k 7 14 0x176211ca18860d8e88445dd886dc0c179c9651a0e8840dbeda0c4867ee06a1a83c8c0c9d4319c24fc51078d83fa0be18241626648088bac8e47ecc4545919c2516130e4c6f41cc91683625174b)
(k 7 13 0x171567ee1543074421ca1843bd0aa1edc0c07312624ea19fb8020bf8d44860fc988670fe504c7d0fa301e5b7d104c45c3787fc7dc311762828a851169650c83098042407ec9e25ae637a0e079560f75ea1cb407e434b6820f174b))
(br 237
(k 7 13 0x104078b8b611002726741079d8ce5b0882e3933a083e048c0fb9885a2c82888021e188b4816741070dc373f702143189641fe113704ff0ddd0de5eaebc20a889ab70e0e56c5104d089c577c02c287ccb964bb99241848465138be9f8870e1d45a72590394d05673103)
(br 104
(k 4 6 0xc6ac249d50cdd0e15)
(br 111
(k 7 13 0x31815b8053a82c0741d0c13127a1f88c09131522d243ac098b790e04ac8c45b83fb1893d2b0f10de756717884108283e65b039201c757a408e43f618a79d183687189693a19ce4926287053b)
(k 6 9 0x5903b1a3f633a34a32f39044314d0b6ce820f8110e9a224b5041e961041e020565c176240a348b64acb8807e8285a48230a8787d049e8122a2656326040b445aa76728d3107)))))))))))))
(br 184
(br 132
(br 157
(br 121
(k 5 9 0x2982cf71a14e750612d28150b0754c4dc415b79640416b687b915b4f24c131967)
(k 7 11 0x4537e0809be0ecd5bf6e1ecc13d7d716729c0a47382650117a0a893a8305d2f56f8a8e2ca023282a0eb2c8a7842c394cbc43b055c43322ceb60a8821889e0ab8ad88c287b0a87a982673d0f5125a8a88229c1112ac2a188559c15432d532ac2a07784537b09d151ec28c889589e27ae856871beb5c5541914ddc8d389788178e194cf419152b0b13))
(br 165
(k 7 13 0x4a4507dac8622d9d9c9bc6a18ef82bc90545b02988ac3e53c75ae841803c6b7c2ca324ac09afe82cba6d41826c955d6e0b78ad8f41b3b88ca608aeac6530457561ee0ed9c0f54b82f06bc56b382641c132de8762e9465dab0ebe00b174c53d7ec4c7e174c4870f90f880587c87c6f4d5873b5f8d)
(br 161
(br 176
(k 6 10 0x1d63fd0ba1f68303ec4a832902d7c5d2b6f10641b7adb291f25f38e0d9c5105206132d8fe826031b59)
(br 104
(k 5 7 0x1756c0a2b57d9c41024a60b822b55ed62a65)
(k 7 10 0x3a40314444510944d64545508e08044f44ce48a0fb2b056208d966dc089bf04552b2caec5822568187d59122b2c1afd324e16f3fdb7087c93787c8ca1fd4a9daf804c4406722a16c4704c14895aea78a6112dc0ff18ae8185314cbcc2a82106ba5f416fc10e18b2ad4c29228a81958104be4f7261074e0edd9c0b6535)))
(k 7 11 0x5d5f0066adf6f13c27233a248765d4f2f90e60813252dab71511224a6a853af07bd5a1d7c5d2c83b5f1c61ff4d5d394f050bdc227b7a4c56b257d9c1066b6ece0258117b9ddb872c92dd9f02ba9e64867ab0305af828562f0be762b4f519b))))
(br 204
(br 146
(k 6 12 0x2f82cd84a168ba6f13107be8b2ea08161e362083c46098340a899285af808134b8080c94c4c0d05dd0165cc40fa25068099c3d4390cae8a8c551959f00225050725919130b17)
(br 195
(k 7 12 0x188ea863a81d71290b07cc17c510c62ea02fb4f1d0b9d8c57c4f02686ea02fb4f3b1d5fc13900f998baa197c4f4df082e0b8584a07aa05d4e286de5a2fce28617c7771432d6501d2fb18a7952ea7159)
(br 104
(k 7 10 0xce2a5d1745c315f0be722280501252d055950c18af80775d3e2ab6062f20daf27c55445c688483c1555ad80224eb81801278280c2f19574bea26287020bf2f98c483511a980f970f7ab4303105ab05d7ef75e1e56c1b03004be078d836126e81d082e1b9f153b)
(br 111
(k 7 10 0x2f8be3a0eaa4bee3650be72452d016c5076546cbece0027539155480a510a22a263100ac8013101697d87c4542dc57e0400b28025aa9003160e80574e2b22a42ab22d0020096aeca80b710745abbd6c51b03fa3a0f50220f50f8808088fe97d8323e23a7213cde021d7d5f3b)
(k 7 11 0x5f1fd4a9d45497c94862197c9a4131153935c38a1f1b28bece008a3561c50d37c695155d564338bc3dd210c531897da7805741d05cb20209a1b881739c5005af2513c5d1d002b267250043a725f609e021d391f1142d7157d5f3b)))))
(br 212
(br 146
(k 6 10 0x22d0626e0c2b256f02e331a468134dac9280a1a9bd40307f49e26b2021bd404b21b9b3905c64ec418e41e95b78080991602a9adebc2c0564839349)
(br 104
(k 6 10 0x649240c4e6ac18c4b28018c414311353f6ab75605d657e8d7baf0069fdd1510c1ea49873b)
(br 111
(br 216
(k 6 10 0x164817083ab28a75994008eac87d81f3654d9160f970837360d837c23a9e01ee1f22fb1d5f24c2cc986ca41d0d965147097daf809c81d3101e254543ea0b131d5f8d)
(k 7 11 0x491172423d3287062187db79583183229921f6ca8d02787454ace42a95656729ee194b3062787d80cc99f97e34bdc1d229640e804ac6273924191475009ca4c0843015d80cac97bdf9c40091400bbaa86564ca9229853130d9e82280872831343152bb7))
(k 7 12 0x4688ab33e528753139328b6b2aa248621ee24d7d45f8d0bf360159135364f717c1eede86c91504cf4ac172283ec0c50c3a8a07df0b2801228eac8596383c0f350126c0da1822020b0f90a6862d8bf0a7807baf4445b0090cbef7416be32a6c025e720bf27361d2629e02ab7ba0b5f1d8d3b))))
(br 236
(br 216
(br 162
(k 6 9 0x2f1ca2c7117b68728bdf02f230dbe823013937e2d3f42f458c8144ff48cbc2f6d1c839368bd2813178be1)
(br 102
(k 6 9 0x7d8e5160ec7c81c8944dac6d094e48c5c00815ac008744c9fa0943ecdbc2460744c36148081ac8260fb04c1f6ce8d93)
(k 7 10 0x1d5483967930e46b8b1703aa90dac8138d930c47d27e918f6196d170943aa900f816746c98e22f03ef144581f58d9ff88d93007d6360bd5beb62e0780dbe0080636524d8e247c3420064c0f1702e1e36561ea2a70a2c1d8f92a41d4d59039e96fb3a364c2098815df5b1795)))
(br 96
(k 7 12 0x359373e4c2e05c0f019acbe40f0194b7926018de788d0de785f54fd05ca4290f56f1f100123930bbe8a836190016b13250b01e311c80f1518d2b7875079ce7826fa6980a0d87f0ad4378781d0f130294b68012745a7a1236f62ab6f074039e2a0746c2901530343)
(k 7 9 0x17d1169b126d058b73587c91a46aded40d8a96f2a060ba55adf44300581ac94c28d62c94cde797b8119ebe8238136e78b6408b2fa169673c19475c5bdb437a75941f32d0343006728101f30eb8b698a06de368134903cf0b55)))
(br 220
(br 182
(k 6 13 0x17315a862066b28413079dc0663b5858034397d964036703f1c036546cb8ca059bd1ad61882c8c8b17b8bec6d2f236140d3fcec230fa021f4ed9c0d546d35b140c50f7403970f72b)
(br 102
(k 6 9 0xa25b2a42b5e8d8783a51130567e144ac4c2b6d01e360f71c3d2b131c494ec8c1b16e9232b8aa8438b3146c2cd78f6c4ec56060659c9b592340e51a3226253b176b)
(k 7 10 0x3a0ad441acad447f45c54b893eea2a5c41120bada8654f83a56e216d5457020ca8ae276461689f713b03e65a655522d3a1143ae2a65606860d6b2060b90c17390d76eb20d61ea92ce8d9f0738a1e84125099ef1d436e8d3b95)))
(k 5 7 0x562fbe9bc5f3b16e861dafda827dba190ebe1bcdc2c0cc90c5f40b3b23))))))
(br 212
(br 187
(k 7 12 0x2281b131f16f7c0b8f83302ea1351702013c7029e38e3d440287d02c913cee2c279d871cf8296ca3035a2e4204a8f722898140d9283ec8b6e3fd1f00c25130220b119e8556c3fa2d811246f8ba0494ec045283e7c6120f9aa80aa91907)
(br 208
(br 198
(k 6 10 0x13c0a53144a441c12d45416884f554299e8062a0fdd60607e13746eaf05a0e1f3d2927022015b0282a00cbccf407272aa7f8400cbccf403039423e4e05d6c26aa50cf94c38553ff5f)
(k 7 12 0x7d9c74a1220a131f6f929020fb52896ac0fb12af8296dc2fd9485fb17e10f52ac3e47c953dc0fb2790213e2e3d334a27d3f50e1f70a2892fdf0adc2dc5a7e8b83a608ac5dac169d62c1f67d2c09297f84a03f084a3707cf407bd3842529af03a86008d81e1e2c255e84a7a10d780a9d87a549))
(br 159
(k 7 11 0x1444f4c8783d26814824a04e3cfb4a2e03c6c974d0142d7c48a791648a78d83a0fb5f03043048289ab64a2d9441b0bc7d282507aa18514f30fd8d87def8131713d220a0870f9911705c4c26c882c5817991d20213414ac5102f1a78260bad8147e24afa2649a4f050fb13ca23e8967428b044c410517a51f)
(br 215
(br 110
(k 6 8 0x1440e0790e1a3a0a69e869d1444f5b1d1fd01d27a19065f2283a8f58517d1143f45e144b63edf2517)
(k 7 11 0xa20380892298053c7f40380f588a190550e0794432d607e8bcbe45077d1920f72f6fc055f827435613c3413278716c547c945c0704d0d4a006021d1f03e482abe3d94449010547d2fb07724135f2f31fd0d6229d8e80ea3d6019151e8f88f256b13019111f0507c256b51172b))
(k 6 8 0xf990240cc94a8b4f5104b320a3ea041b1f1477c5c408788b5102a78e81d06d3b069224d28ad3543bac51814507)))))
(br 204
(br 182
(br 82
(k 7 12 0x3742d03c6dfec2329834170f5d71067d07e97d8fcc070f50471203e847e7bfaa4e006149f2e0b44c1b168343c8544b54d60f274b848991d04e1e020dcb8182616c265f60b83f47e73fe7fa02c28b605d50b)
(br 94
(k 5 7 0x27ae270f704c0ab302d6a5e601a0b6aab8daf024aac713accc70bbd)
(k 7 14 0xd8065a157752e1ee07f83c0fa080c1e3ea07c06a8ef938820f5304d5774288183e5d675e09f742707a8fa81eb50bcbb58516383c072eb36ade8363b96805270f7022b6051571dab7aca015628daf5e81e0e8981e2883c0bba5f635c765f61d87a8073fe4ff9fe8129d87ac480b0b5e0f8dee3805bdd50b)))
(br 102
(br 84
(k 7 11 0x78142a85a060505a06056f89af27dc055f9084492d89164ff40f3685a0e369feb79e8056b094dbae2a2c9522cc08182d890575c1e3d405015bcc9650bfc7687cb3efc0290ebde8550c2319544718345b0a89051f)
(br 42
(k 7 14 0x84369097f8966dc95491ac90700b7e0b5bc2107816fc851642e43626e085ac42b580b1202afc82e5f95519c0a1f818d62c9d89f6df8593b1fe90a9ea02c4b79e80207802b242339648936968380f09b581c962f8e3f98059ff3fd03c265e58c28a87a902108182d49628fcc1e3d41b4859201816fc119f85c0ade7a018b18505151f)
(br 210
(k 6 10 0x84ca06f3c0db69bcbfc6f1f109416bfbb681b6daf3bf8900bda096ce21bf32d88f9e92e04cda5fae0bf5c2fb11f15)
(k 7 14 0xb8261ea3731c65d50421f246eb9bde808cbc43e45f7aa17d9b8f6927ee01b8c6d1b1d821ed1f00cc13b35b78461f65084b210cb37e0fefc5f1fbc61f983e7f9bf01c8622bfc8ffb1532360f86e783e591651fbc61b4ce59bf0ef1c8942b78d8421a1ea1b4ca7ee1f54b8423b32f697d9e8031307cc265e358bec1b068f87ef2f0ad515b1))))
(br 132
(br 82
(k 7 10 0x445418b8a1916186c74b7c1fbae0880e84042280820c3645045c9d6c07214c1169394c5c0300d7ed0a50c88e853111140c044c4f00c3a260105a4e0ce89f8a10b49e3cc14f890ce7e2c80812530189c28a67182e432d279105)
(br 74
(k 6 9 0x42e1b4430681a880326c28290802131d41412a08b822b20da1fa824382088a60305006bf627c28980fbc28281a229a2d9041a2d814834175c16716c034044e5fe2f5165)
(k 7 12 0x2884608ad81aed0245e9eaa37a2711a490120d41098271a3ea14c4c0a1ef5e144139682d7c4805af19d1a4d06a1703829693debd82a8981a0bba1ba75270f96489ea018860a4f9e9ee1280525369099c2889801deba82acdf82202eb22d8505a117cc0ded026ce289682e13c15fb1824309c9416240440c2605d0c15641d6d856fab)))
(br 162
(k 7 12 0x139547d368964a3684b8b4092b79685b25092814f0313db412ad9452c842ff3b803299189966132ac4e2d03510233b25ad8b801de97f8762e0ab20d9baee0bc0d2e1d61f20e1f54bc4b749c0d9781f39777036beb8e50ea9fb802179bac6c3b8483429539705f6a326fc5ff12aa3eb245fe0fbda939e807ad8265c03271565)
(k 7 9 0x2ac52036c77c05164ec0bc28bc94071144636135e17dac435cf82e1b5b250141b0305d6f0c108d804375c1b0740246032a5b45b01a591a46be83ada0f4254805176b023175b01a588d7d0727)))))
(br 220
(br 182
(k 7 12 0x6185bd5871947f23bde97a02d7e3858da02c0cfe4c94f300c1ea117a1f22ff658f97132368138502f0604743592a64fce346f92b795e87c9270053752f56861ee56298ca4610a743c3b578afb5875b0d49a0b1355)
(br 102
(k 7 11 0x9f2ff0bccfdc9f05cacf45f60ac1701cbe452de7a4e04a2f8e428dc14c28765f8f3e2d8bd540b9125f2608944252de8d27af1b483492244e3b159fd819128bc69ff87f62a8da253b6f17d8775e00ede7a19c1c435f935e62a80d3d2b0be41301948f49c2528cfdd7a448df7a4e923b95405271d85159418b33d6d3f7c943)
(k 6 9 0x76c91712436ace48384b06c18a91959b68844b01c97066d5920412c0b6812f0b28a2b3069203e04608ef083a812c8569f2a5b4962c81836f43)))
(br 236
(br 102
(br 210
(br 42
(k 5 7 0x260310a5f27b0503ec4a1d00ab24212e0c5cffc0eb38251b21af3)
(br 82
(k 5 8 0x7ee371b44c6d0784dfcc0f97983fde0189c3f71fb100a7f33f797850ac233ffd50041e132f)
(k 7 11 0x6d086bcc6d5fb01c83038500f58bb48cac1707cc46864e27abb556246d02f625f93ff294816d433b0142e10299050fb01a0b065f20e85ca433885de2f3137b1f019590311836ffe41af982e0387d81d1b03b68cb075e607d80adee19c422f37789bd8f812dbe95060ab4654969484a7ff196d3d433f7)))
(br 208
(k 7 10 0x2f40d0fd9e8050b826032f902e2603293d0bfc762a561b8b6133d5500a06130a80ab10941729ed0a80329c73b16dc2084fc2e2d2955af03e4581cc83e4a1541c3e9203e6492250947fc17e103e5fe490a87cb7b80f8902f629ea5f907e010f05bda060087c4ef41d0847c41f49af2927)
(k 6 9 0x5f61f63d8f75e920867e0fa0c1f603adc1d1f3d00a291d6b2749cf0777a0744c54098a81713c7af0fcc25cf278d)))
(br 162
(br 198
(k 7 10 0x7c9c2a3b8ff87e0183abe7de774fd014a40519004052503e440db8a30e52964203fc9c2d2b29502cf12a7e84e370afdcf27150f90040fa045c27ecfd83d57f494010b908010aa1cff3ca5bc2f0ea0c026a23e2f4a6d0b6010285ea23e6d25e1)
(br 208
(k 7 10 0x1027e0bac8131f2504b6e3ae4815276481f2525b7b87c8512041494a43f6488105289292f86942509604028ef08a925296d0a92901475b45597f8a52ff649e83d47c272584e4b3d8103e4fd257180e4f309c560b928f1cf83)
(k 6 10 0x8b0fcb50f938021d871660f3c098f92d4a60826a2015910e150d0d8960c869e896214f597842892cf405cf598316405e1084a91907784f41f3756dc9)))
(br 132
(br 94
(k 6 10 0x7d10a02a60693b0b220347dc0d0487afb0aa215ec31f9be82e65088fcc3614aab620e4404809935e9e61f4fc7d0185052f42a1449d561ee2d5f401cf24c3817144bf24677d3d13)
(br 171
(k 5 7 0x1d151f98920ac69d82d84c5e7409c3f5322e07057d)
(br 83
(k 6 10 0x1689a3e42ab68a2fa011b51a3a0e1541f602b206c91c94c9244cb7be808258d1d8301d4483b223b256f02a4b1a08413258b04a7b0792438365b152245e042a2834a993d7d17)
(k 7 10 0x9925321045c944f3095323f61081c2559050fb0fec250385ce11dc90131d0742f924a0eccb7c18650a92825870a87cc68a251809c26583060808a8f5042a9e898b8673d04c541df4172887f021f8184a0a128131703be809928ec18ff8830ba08fa0a550daea418e9187d17095d40b9e854d44f84439389d02c283a75231f44c54c9ab0f96f7))))
(k 7 11 0x5af23683f677d2307095060ac3d275108d6df45c2abb8c93d27a90b28336e491afa0320f923380433a344c0287c9183be9380b4244c1c365628c7d011b5487b0eb68041d3d8644c1cec0327e8177de10037d3bd7006de3ac1c2e469f987c8de0b81df7847d7b2701d09130da7d07032b0f515))))
(br 244
(br 116
(k 4 7 0x1b4edbebc2c3d01de13d2fb57a180baf5f)
(br 198
(br 60
(k 6 9 0x32c88081b139329e4293d4d941e7046d045c5f1a8174793d6e1c442709e246b0b9e8426722d3cc674f8705)
(k 7 11 0x57a24af8709b5e7b1f50f504d8907bbd95e2bba1ba022a2fb2361f3c4102ecbc23b61c0126d7b780209d045d9cf4438544c9a0a8f40209c5644a28202ab70e22bf203fe1c50c3938217b89142266f901ee89272275c8d17d888b6cbba384073c5403089bc17a8b284117673d4f1))
(k 7 10 0x5121a5145b4218b03a8a6b05c08ce593fb6780b0a8981d1fcbdaf96a0283a1a15978700e8fce849e1c07b9392f0e2a1f24c91e0d1dcf8d075322950c8d1d015b78452b68046d1d23499a5172908d1d3b5f6f)))
(br 260
(br 208
(br 182
(k 4 4 0x5587c4250f501ea4a7d1ff)
(k 7 10 0x17244a6ce29a1c01a894cf48402a449c9108d08a83f63b9f85d94050b916be60285c170f505c7c694430385df40e8160a5e8b9383f510b84a0b561f2dee0a21f3461fb0299264a7e817e30153f43d4e30153f47c42505f243e6942185cf407f85cf49cef50c3be97c8089941e74029283f61f612be80887271b5ffc7421e44947f61290a261282d28a5257d1729))
(br 216
(k 6 11 0x42da05f262c10be87d1bc90f61c3b4feeacf6249027f6be605c85f43dd7d4028feeac7b42074fec0bb3885f4541725cb101a7b936a1781a88011fb228257d175b65)
(k 7 10 0x1640762d95242d054f6821353c1fd8ac2a4414368da7e758fd8a87c8e10a28625598b075b57cf248b0085cc905284caa205c6c3dc9677d03d1ec0a2a658b02f51650fbc902e2a0b87fd940bad85ea20bd46840515211941715677d3f3)))
(br 208
(br 182
(k 3 4 0x3e6ac1ea0b)
(br 83
(k 6 10 0x5250949fa021d304422e7a058a80b9fd704f402c2a4456bc07dc9eb7b9e52a48545fb28c7e17853d870043a0fb02e05c116928175121ab)
(k 7 12 0x2a871440a19c8c0a7e17ab01fe7a014f42b9203fcf61c0e8fd8fdfe4248947ec7e3fa0fd8ffac55923924a2e144fc2e05cf4871edaa9821ab14a7e173deb0da251fb1d43fe0a14c945c553c7841320a0fb105124b065bd29e8560b151829d0143ed4a7a01615222b5e01b7b9e491ffd06a53d0ac380a03e73f49fa4a2641694050fbab2f9)))
(br 216
(k 7 11 0x14beda4225ac81f8c28ec682447545ec8b07d97d8420ec68fd9422d56d9467996d4f71b5ea3fa468be01051651a8a00a42db9247c9251a2fb2351413008287d8fb89d510158d131d03ec07ac5904b4a164424b17928d17)
(k 7 11 0xca059133d2b08a7acb6232c3a488307645b40f91f18d0497baf00acf24dac38da0bcdec231ee7d57cc44da8183ee0fb85e1414ac411dc2e41af9adb29e80fb218824a02098e825590959c3ee6882c7fc1457240c8950e2a054478ec3c6e78158e8a805150b055d40109474ca0143ec8425673dc93f3))))))))))))))
(br 121
(br 163
(br 155
(br 152
(k 6 11 0x1db18c622cf931066f1cf22d061fa923991683179926011f7494fd13e09930c6461167a3c92a2038226eb7c201a7d4e05e9c008d40c463c014192d24a406a889a0b097b)
(br 196
(k 6 9 0xb73030491e18816e6b62784e8869990d13cd2a24f82c9947a88993af09940b0c666356c5c290f5ec7b0b5980ac5637544d05bdace3c5d13ab90b734993)
(k 7 10 0x4b11bf8be201868a2992fd1500cee131f85803288a934030b59096497f096fe4617ea14544b0b9309a131fa492c4f25d2a18130085892049065f22923083e9010b930751e0d1707f4a877236876188fd8060b4b9324c1ec564dad4b1e1882e764b1d0499f91bf90c430588324dfd9c0b731f78ff49cd)))
(br 129
(br 196
(br 186
(k 6 10 0x445b35c2733f12ea78ba0462c429f261a7346d25c58656917f5ec27e9d9cee7c29eae22c622207c6272d20f82d270b4b07)
(br 207
(k 6 9 0x2341125c591722128ae1712e0a4694170f95c577315c3fc2021892c3d0582e310b6b3e14b9ff3fd05c96bf622c622207d045ce14bd507)
(k 7 12 0x306ac049389a6fb1fbd587b8ae07b513469570b87f73073d02a1a230fea8020547e4daa30721c4896e880e53aa4993c9a1fdcc1cf44427026467a0441a5fa13434c10915d264abf6306f465609e87b8e1e20346a9a15d5b10136b9a8a822250b434f4ac932b41cdc2c1cc1dfc095f01c13230bb3)))
(br 184
(k 7 11 0x33d1e268e80601858030bcf094375abfad808279889e4a9a09858ce3b897a56c33818df1543a696c2b0bcf2440fbdb3c79c8be17b8f63e23710e3981629dad8b1151591e6e174a05e6af1634a669457058bfa3fe09b9d4a3ee876749)
(br 180
(br 186
(k 6 11 0x36abc58c70f10707cfe1fb0e5667b5fd4f2143e5704c2c0b0568fc59e89a06b3806d37e65fa2b87e15223fe5e61c9cece1a4ff340fb4f0ae0bc71fc7e133d8fb03936878839cece4f1ff1f7)
(k 7 12 0xa525006c4abb301c961f895334a2941c04dc250084a03809b8130f58e1e36203f43f27a152b15a266e16264944313c1cc4ad13dfc04440724c0efe1fa88c2c8767d21280e02006036207e37878d889cf4352f88a9585843ab01c5401189d84d1526784588a8f5ecac440f48c2c87679e038f6760952c8b07dec3fe1390fec04442b004ec2c4981dfc1643b38f))
(br 188
(k 7 11 0x7da6b3e044405ddc06efa69081d0d3f8184a12e780e21c7eb27c2418f2d4b1e4250b9ffa4c790184a7fe45df98684a0380cc5fc1296c22de25a45a4431073859e3ce43721cec13158dc2c1589d982e05c3eda41258f0973e94575684a72e701c3412a195c3e1bb242cb40d00e9a6218824fc262183e7e138fb1f749)
(br 186
(k 6 10 0x1ab165a0d0db163da7bfc8ff81e2a5278fb90e438fb9d806c58f806c58f87f06c5bfc8ff94a3ee0034a3ee777e13c5e716391169e1f77f5d)
(k 7 10 0x31c2a0e74ca5bfb1158dc12a58e44452b481c3e21387c4dc09606943be4894e4ec250f88dc393b0f55b01c976904ba63e2094bb2e1f1111024a5d2b16c4f1121c023ee0984a015b13c4604ef3c558d4ba2a2974c7c4071a85f0b094474ce15d3b8f))))))
(br 149
(br 196
(k 7 11 0xc7c03a0bc80e2a02e4e2a6990696031f3d054a113c487f5401a647c3179264062a2b873030fc247cf4428f8241f99d51101ecc1cc2a065617264b60901a09024acf44c958a87873ab04232733d0e7aeb5024ac622a063eea1d8069b99ab50fb03271583cbdbf872995d0e60c2b398780d398e6567a13cb61c0c7c3100dcc99090749)
(br 188
(k 7 13 0x160543416b6598342421c282cb41d030e421cf00706b6848271f05ada480b11818e85f1b41f636af89f88da0e831f03f0349350748e3ec7dc2e258f34e0fd287222b309ca53f0b0aeda2595f243f0bcf81)
(br 180
(k 7 12 0x29118873b054ac3f8ffa4818db1d4540c5cae888528fb87e303d240e79d8775d0baea06110fc439007a4eaba2a5607e3ee7a179862871f7db491f002df1f08c2d64248182ea4a7a94c44f047034a4a8622d240e6073c6f0fba4825b44900832c0bc8035fb15315b06d11319907)
(br 184
(k 7 11 0x3d42ab62d858b99e2b5706f2516d299e7f834302f6a03358035705a7b886173b0860657a600c92313582e9ef2e10c0db25616c5ced74048ca279681a18b62e5f88b5f3b248bed6175a264b42fbcd3932a70902ab616868277c013b857561e248ac495721c4cae989c8921d67031f)
(k 7 10 0x76a0b03ee924e2d8446d1c8447c44f0e4bcc36848fba48f8721910b561e05b0e3ee67c08182d0882fa4528fb8db039e2947dd26fcec4387c40c64818a5c91f1971b86e1c8da076a0e40c223b85f488501cb82f3cec3b8583f1f740e795e981203073d27605806eacf2b01cfe1c8fb872072f3495d)))))
(k 7 10 0xc80e25419bc7c48312afcdc013b0c921ad034e44f1d2d476b38fcd1324a190624f9109e4a3b1d4c5340f98b39cdc8da390dc0f6f11d8680e05a720faa6204f8a1e2b8087bd11b55a7b11078f15cad0f9681621684163ed7157563))))
(br 169
(br 180
(br 155
(br 177
(k 6 9 0x31b3d8444018071ecf111ad155c18e163d9e494d08a2b832988345032cc8345472309a22924b44d1693b181b8896a39c61fdc1806227e45807c61270d4c0311130b)
(k 7 12 0x19e314b3a58c036780a63c540c4411a3a2819370f58d6c2b08a027620cb78f0311b182ec698c840fb511ec3bcfaa3c7972ed1b43c515ac2d5c0b18a2c22c0fd69bfb185829c2d661fac6a24581fd939eacc6d8dd1c2d8d6fa408b591670888b76183638f031214bcf0035fb230fc9aba2d82629b1afd8da630f10b4907))
(k 7 11 0x930168e0fce3f08bd21fb8b1d31a07f14af164f1669fd134b65f501fb6efe17d20ec61a8475b07dde3d320826a3e7e2d904418f854a41c0419219322729852060e3e613d0c458c6ae067e248c8ee54c588131a4b68a907e94932ee5a4103deda38c61a3e01d48a7310273de9631503777010b5b0769))
(br 196
(br 186
(k 6 12 0x127977060da0f82c343c4ec1f7d1a784721beecd25612c2c840b0ac4e0fb2e9f40b3b3d03c4ef5d876507)
(br 158
(k 6 11 0x6101610eb9f98169fc465a47c02d6c94625de184346068c53586f423b08472ec342125610b006d23e0863c3215c65a4acf461832d23e108ac0cb48f9f9932691597b8d2bb6115)
(br 193
(k 7 12 0xe0642caf763481c0202e3414f54c41c2ebe864a70d57bb00d53570589f206a9a4544867d42707cc5fe7a17fea842108e56b42fa23d26308233d059dabdd8065b690d2343483ea988aea9193fd00630909b6ed521f1842b3b3eab8288a8388b2715ab87f55661deec4a190b0f9)
(br 207
(k 7 11 0x2043d062b80847c30345d9915cfecf4da0e22d32260a4b4b65985baa820e16c1c07e456e94a31a9aa1f918b210263f602c0e2c6502c8407575b01510de8d070655c7cc170883f63dd3f18f6b67185d46068644706b7b8444211063fe1923abad9e8e1468b82915071ac569a15852512393abeaacc46f1b84f62b8851c08a4c0c6401f1883778b0d0bbb)
(br 221
(br 102
(k 5 7 0x1c8b839277624c7316213647b1391e4eec342125)
(k 7 13 0x2681c0201cfa4e1949a0e1a2e109f47d0f93ddd807156905c5b01b48930d3edd8880f521c9324cb788ae9f0f9d8680203f4420f7603a64996f05a0e7f62efa250fa0e2656c5cd2384549a2686dd88aa4f4038080a868c48b7d0701e645c316c82e1083bedd80d1f695480fc556c9a0e08e5b277623aa13fdeaf0db3))
(k 3 4 0x74aae07))))))
(br 184
(br 212
(k 6 8 0x11a51c0f9d083e64a0f9a19f88d7514ade25019924ca550c786b45a386dd88f3b248720187c550e1f22363c3a453fd19)
(br 236
(k 6 10 0xa89aa97f33cfaae46826daad8ae073ea15df51a1f25ee0980c156bad8741f30b6874a6e0df4a86925491adf01cc9be033f31611260e96c5eec1d193b1a415bb2b)
(br 220
(br 244
(k 5 9 0x10be61312183afa7e184dc561f114a2e771c98cc8fa2f9d8c8560f50594ac257bb)
(k 7 12 0x2ec2c018c82777ca2b8dbca4684e648f106fa8fc306dd94e03195fd26413018c91e0d0cddbb8062b188678f49092cefa3ec69f8022487c039f1583e77fa348069f159ba2e7d4fc0162cc856612bddb782a8707cc8d075f45c3682e3eb6130c486073ea07cca2064082e3eb71e27e2358487322fa3c8687191b41ea0b308c22b57bb0f9))
(k 5 10 0x17f43d5c5bc488a8a43e4fd32b62e092320623e5074a995b69))))
(br 176
(br 167
(k 7 11 0x2f82ed30e4025f042c316ba29e2c7e4585c2d0151c38f1529f43b09b476058db3fed501f3a610aeb0c78393b34e3d7c341ec3d3fd511f2a4020f9c5df87a4d08445c78ba887cd75f40fd8e911249d82b9f7e0a91ac25fd331)
(k 7 11 0x4a549d4021874c618f1ac3e4a41aa43a409ad74054fcc67230a63d6c7df45cfc0f02ace1ee149e9bbe14ba65d5f0342c0eaf9165b0d41a171e3e52b7c3e2ea2420baa411b0a062d691f19))
(br 192
(br 212
(k 7 16 0x1165f008388401bb0e4a9a52a4c321e8c07438008a8395e5c16a31e2507e2d8083a187c8012105c8e0e08406ececdca5008027a01b488fa5bb2b1770217c3421430703766cc5d976a9a18f0686f014349)
(br 116
(k 5 8 0x19d6c8c0b04c8ca9bfed2507aaf45a38424a5f0d05f0767096a2420b603625f6543)
(br 236
(k 7 14 0x4d2134c6ec6ac590e159722c4a038084a0380d89d83f6b8a88cdc22cfc5c17d531094fa43094073390c04010baeec4ec0b8a88cdc6700a64269c83aec038ab49887aad8b603a911c5603aecbb1ff2ed1cbb6931750d31a830e7147400834ec0f908dfc5491c487c1fc1d9ebc0187310720e5fb00847a53f4349)
(br 220
(br 126
(k 6 9 0x2a460e0d2bec599314fc1fa6ddb787e071d43add81f457f467839d5dc07c8fda945e346939)
(br 186
(k 4 7 0x41fa6dd84dbba18f084343f43)
(br 96
(k 5 10 0xa63c8a1d15084767b420d00da41d4783b860dbb)
(br 86
(k 6 12 0x5db8c2d1c52872de3161a41a18943f23a6472aecbbc306c793e877d20c1e2860e21b684a961f22d8470701c589425408274a01d9c722111c3e40b6f8bb708f16258d3b)
(k 7 11 0x390418f0752813a53e90c8403ad8440544d2285f41b760420bd2c7a383d0aad8214f116ebedc8fc501128234783837c56853ea242be348040111f8647b783e62c8f5f07006ec0084d444dbb21b13b)))))
(k 6 9 0x7673121c25150be42038be9f921b13b00f13db1139163d3fd2b24a885f0d19d1a622d0ec67310369)))))
(br 212
(k 7 13 0x2622c591e4501084944f802a2289945187d98f07cc33c6459c8a93ac08017d3fb0ea2e4b7e13c2245011162c4a776a0518f55a1f667c432725ca927bf0a55b228091e4f22c58424a766e03484528563c08d1cec2a8b760cb49580d210458b0dbb6b)
(br 220
(br 96
(k 4 5 0x69083fb8f06516ec0369)
(k 7 13 0x23414c294ed4008391607114d485441fd8181903b5690f4b13daac1ea3d10c5b256faf0641ff1fe9f8946d12b79b80dbb6b1b45a8cc68fec2d97cf623a2cdf75f43e67c00cfc4a3e20967d1a7d370342546a8b586e6b4b17efa7f60bfe3443c7805f43e65c51114048f06426177f02e7274b3efe948a05ce4331a74b3df62c19250b642195f3b))
(k 6 9 0x691a43e40110b5803b51b834adda8f812adda80f55b3727bf0255b170da0e1969050a3d288e6d05c943d56d522d8d32e2bcfbf3b))))))))
(br 165
(k 7 11 0x26c69823e62ec0f1a5f4b007c318ad9c87e410ac4cb61fb06b4992d928322087c6ac410d0b61fb20ccf1c688b8d3e84ae35b217104c0e2345442b6bb11a324313f8221158f8d582609aee3c862cb651a33c65d92c4a02e34679c2111eec373466a65c43a9f9c88dbb19b9)
(br 158
(br 82
(k 6 11 0x64792980897252180e1f6ba5de4fd6c0af1295b1f176192d4b0b6726107112ec295b4107e2f1850fc8c0e4b4d310b63e15ac6320e230b)
(br 74
(k 6 8 0xf94c4fab8f8803b085830e9ab8f89b976562d8b63e4b7101a2556858195b608f819bb2b63)
(k 7 11 0x18e16d8430cbc487eac30ebbd83e05d6974bb0ff45b4b596101cd2dfbfdc84109896df3897656c211b7ee6ac4b26576c22fdfee4dc3dd0c391746412ad82efc3fa18038596b047c405a3d9932bb0b4ce0e62c20c4342d0b0620b2d608d73f30fafae18058ca59320b2b8388e0bd93f102cc1314d6316c3e4b71bd)))
(br 207
(br 155
(k 7 10 0x4080cf18346bb2ba11c235b012347cc8da5611327e771b382de529bc5be16508e0e20c0ab8ba570822baa364641a171ac62891c93635291a672979463830d2191a9f0fd1a9fa1a8be617b2339a46816238687ccc61d9b25633ce1c257468cb1bf90e47a5b9)
(br 123
(br 159
(k 6 9 0x410344fbe06aac3c238bc41d23ca1ee141c6e38638d0d3938271903dec34540323f28e77070784e77a70b)
(br 187
(k 4 6 0x24a488ceb93157276fee311)
(k 7 13 0x13c0213b2802188c64ecbc21a7738a722e4a38b1a571447b3c88b38ce1ceca340fe726357472cde43f411cb70d421958c65870d510bc42358d1d5c14a0853be2a05435974416d68f20d7b0fc1a520bc42d615747110701c9167008f23c8a847073cab9225a15f67b744470682c36c88a5e44464044a20e238076338f08093cb413b1ae407616599)))
(k 7 11 0x38acd9d3272847d529e2c8b6d29029270d59814b1d08c662529ac2a1baa820e208777f12cc3f536bb9ab38168d755041c873b88213f283d39083de18a43d429270f62a2b2d043c77915d98a76b31c8c59e531486ee16261f3)))
(br 221
(br 198
(k 7 11 0x126475384d33761b54416a887e8cf5a0e2227b14cea7001112d5909c637f19cae1a2899eb42b84e3d6ab1968c6fe1fa0e03f4025b3209ee3be388be20f96307132be25129c9e4e474b215b)
(br 162
(k 6 11 0x2cc1876c92ed285b6d16cfe2dc08bb6d04e04dc593b230cab6238bfa242960a87e23bec20994b763f9656ee404d44d10b10e965f5b21cd)
(br 81
(k 6 10 0x264930232649d38b90b99d933dd82896d6b645f810da578556d7cee473b0ca675b0e53222620e37887751b308296ef728672f12089f4e0f1516b922797fd7f44be54d5b21)
(k 7 14 0x846c858f24223872290fd05a8ea78b1b216e159075105952a885dd82f9570372f9dc2cf2726d2d00fca9cb4e57c5576168d316472f82d7b015911c856c132f2520c6da0e9a214472d61bb09888152704e0ec5d501383969c85b32e22c9b533722c826938a9941c653544e5b8a03e113f8538c724e7967615b31))))
(br 137
(k 5 6 0xd10fd324a2d0fa0e468c90eec5b1f94a8605a62da71070f5)
(k 7 13 0x194864c9bc7f121b28762d0ec317f17f590fd9c04629f4252f9de18765f09484344d30c656d1022a5fd41a68382d076731390430b2cc629a5a650c40218b38aa584a2f9f44a0d39570fe2d59046fa7e0b494fb32339cdc84e00f5abe1c884c483339f8a82d3f4c82bbf0a0fa312d054341c966e03933c60d2371))))))))
(br 157
(br 109
(br 123
(br 126
(br 192
(k 6 10 0x1ff5766f10eafd308dff48f6f5936d571a355563e6f92dbd1a5a6db283e3feb7d87b1f010052275bfe9194c231341c3426eb826a69fe1187d417aedee9e40feb868678d0341efe4dd5f1af15)
(br 196
(k 6 10 0x1ab0eaf1ab22791d534b4992983ede34d1e45dd6a8a31f75390ec851f5783faf1a2a3b6d42a0fcc762bbad565)
(k 7 10 0x251beb2a61945aff321187c1dc283e5b5e07f561c290b27646468f8a9c8df2d328a62a3221ce4a60e6040e8d175bae33aacc280dd0f7c0ef25a6ab280d07258077fb3b1ba75851f03fb07a9d47d745d3bd7052698505a6fb00c290a1a0e4b971571)))
(br 101
(k 7 11 0x366d50f866cb3962219bb08158508579b13b07db2bf26ceed4d915c7c4593b37b930c99229d6e58c10e3f25a1945bb3321a0fc043f50d79190540d2d002c7329608c977a264342385872059a85068ec374eb630a3e08c94867906eb81a79971571)
(br 161
(br 76
(k 7 11 0x3ecb838aade0570ca2ba649f407972a83e556f094aa14cb8795521e5cbc43d43f6aedf92e148debc0feeabd2e2a4f81907533d3b0477a8708c54236f8cbb37e3282aebe10544c156c969ddc83d1f0f67c578f67c9f0f4ea3e722a366043d25be969ba3d656301aca791181bee8f67c14dfc8bc75cbf9971571)
(k 7 12 0x37c166707fd6f0b2ade4b467143be07851bf4e2f20b150bbb2095a17d11c5a327ead5070948d5c119e8462a16dc82d2f03b08ca7288e1c1f118a8f201c55843083e41d5ceec42d308349e52a7ea0e3c9488d5cdc438f88c7d11a7c07c78320e3eae0a9683d0f6847daecac633811cf87e852e19cbd4852f1d715710d))
(k 5 7 0x871e5bf55c7905c9789faa385968791fd58f2268715))))
(br 129
(br 115
(k 6 10 0x25b500e2a1ab30f20d651ff4578386c281a039c80e961cdc85e17cd91a0ec62a6203285664350a0e194d4152979e90cafa0c2622a7e32cc86529792f01)
(k 7 11 0xf99be02b30ca52055958cc54e1582917808790a14bc8522a1325ff2979710790aea94b1988625c98c066cb40d0f98e24b2b096561eb32ac071a8a83c9681b0a2bab2e6d40752c1d720386507dd17b18adfc85208d7263152b061ab0a8385abb4dcc86807e954829ab2f79af1314d))
(k 6 9 0x17c46a17c473829379032f2a6064019379550a7821bc287f2639470753f52ba34caf20f252c2b308529b6988396899194da9)))
(br 149
(br 108
(k 5 8 0xf5d42f3a91d82f21e862771b3c2bb10e0a29a83d7523)
(br 105
(k 6 8 0xcd09b8c654633086faf6630b5c4e951e89686ea00f0a166175c35614de86544312919aab3792f)
(k 7 12 0x37af25e1b8e2457759a18f2169651a5e139e51494378bc8f23f2094be2f36a38bbacc0c938782a38c2c88020093a5e75193340790a5a1a9ad80e34d5aa696232cc14af242a23691978428a75630fcda2d84f4a961fcbc12944be947e4610baa5eb32cca6da5b07611d4c1354ea46f21d5e475a553b931)))
(br 123
(br 176
(k 7 11 0x48a59239a16a44914b66f28de6514e293f900d1f591b501b222894debd84e83868ca42b7fbb9e8f83e0714a9c2953a9bc8813f038d5871ec2918010d03462a6138dc1a1498918af0d08c321086b38af0d439115)
(br 116
(k 4 6 0x2d11823011cbc842656306e863dcd)
(br 126
(k 6 11 0x1f9751a751492c911497c442d58872f51595531572a8e368076d152459c8c9105b238603b6b191a29238eaa6468022a6723b9)
(br 171
(k 6 9 0x7ac3631b93842e50a8683d4abb85e9d109ba3852b53ba997a870c6f63e0426e1b2a0783467271591)
(k 7 11 0x6727cec6737084a6c502a1b379a168fc42f8bd95b58c0f55664038680e76721bc3e4591027a51073b7d054960701a0e03d89d8524312ab4039fa9643e4b716574ecdd840a8f8f2766f82aea6fdf879df3bb515c816c87c8f22d3b37b90344645072990d0ff320bcf41df55c4b0a2fa0e5a1f83d0d07656301)))))
(br 147
(br 193
(k 7 10 0x670781eaa1c59cb28e338ca591d71ea5677177294ce2514a8e5914c1fd5671915a5687cb659c421a164f4cecd0f58d55acd93295a2b464fb7207f85859c35a388faa4c8d57ee1a72569844702646a772b20219cd627d5164ad677508410d6b386982338d4354438ac95acea62e4054a1c47c13ad672331)
(k 7 13 0x4889171270544a855ad4405645c4488ab58f868d60f11aa82a07c28318acf868c66208e7dc415428e24e9e21192c3171ad063c11f190ce717707dac4ce087167219147d50c4021884a0210c04e22998e0b7862b907c96e2ce18ae412ab47c96e2b2ea0640f1c846b2216bcd0c13911f22cb1683711d))
(br 116
(k 7 12 0x57b1c2110f4414d78afc76710e1a38f63d530c12500f8e635e437906acec70f2538208ef47aca1a295e4af0d10c5e070609bd7bc94c1b0246069324696e2178f31e0d16a6b952f9881b4d75c343f29484c704cac63d92a89034866e65d70a67a6597cd)
(br 161
(k 7 11 0xb55f14ec294c53068a92e370681a2f929790a479b506b28c21e4edb23f9bc664340ab76d46e3286e4e7ad52d53e790d7d5704b3b7d5c8df853c9be1fac2ce388867718b08b91537c8c3ba3289cc27a1beabe85a712559)
(br 126
(k 7 10 0x3883f6b938d6895234541d8c075c9c471ad039351e4a41d8c418657fd791483aec35148d5280e9632834214691a1bba0aaec150394eab186e4bc6dc80e6546964860341d75c4bc468392c61218428dd300ecabae2b91d)
(k 7 11 0x638c143d5265140f47c84bc3d4288a1e97a387a3b97a98773cd386e3cbb89f770be4efb27653855ae3bcfbe9799a3b860e9145e4a1f51a3910a2982151a9282fab0aef22b8acbaf82bcc88514570f8ce7a7b2f770d6b))))))))
(br 184
(br 196
(k 5 8 0x17c11ba90691491b03fc912d9246e748f24c984980888954401db97cd51cdd483491b69)
(br 91
(k 6 8 0x7809c107b4831d50d202b6a2008034303c6da418b489544fc429cc5a4254f954048c144c614510d1a40c69559d)
(br 76
(k 6 8 0x2f3a96c046f511034b64e8183fe44c100c0355570021201c88d8ad1d818761200aa91b485ea505efe5d4904a095b01326220d868084397a4a9469010351)
(br 31
(k 7 10 0x6a291244d61e14834d2068c41d03511ac3cbf4018d8d61e074c544032b81e36d35f69e60d207221a40d44370f0072201a88358a8d61a361e5f2079443f52b81e36d35f67e21e86e019acf4bf4219b8d6013deb0a292311a5acffc371a4a292311a5adfc009b8c4696b1511)
(k 6 9 0x3da44060d8ec326e2b86c118d868644ac381807229212544d101c88d222468ce8dcf0bc69cf3a808d29246620bc041b696b)))))
(br 196
(br 175
(k 5 9 0x447a02118022701954f439812ae46dad201ccd1e80f5efe03ca87d24252f51)
(br 202
(k 7 12 0x9207fa4c444949878e60f0ea5f25f09e453d41f701fe4b3f12f91d4d4279108e18350be48c6cf40401849aabe0e439bf64b6839aa6a9e4ecd51fd0f42aea3980c12d718a48db489201c5492220fa811bd15d501cb51fd088f25e1ec7d240435d6a2a223d06265bd1ea48188573062e7265fb351)
(br 103
(k 6 9 0x644128d81da48b075c31b01078493ab0c6da4d52d496023481a8e980203b48a21456cea2a9f203cbc950f9fc8515b0244e5e7516c5e75eb154b2fb)
(k 7 12 0x1fe2dc8892244fc4e4ae020bf435a03938beaad20bc543657072023ea23483c2bda87d44310067c89122b7ba75270518f111456c512f1447d47a13ba97d8a8a216c6ca2d22897c8a22bb4807692897c9f88d2919d5f37b))))
(br 180
(br 94
(k 5 9 0x32bf03e11013b0f29501eb6ee07d443405229216de6cc0383545223f87c51151131)
(br 103
(k 5 7 0x159850809b81a310a4d20692a20b6360206c0da644510f)
(k 7 11 0xd222289bc221312d99261f0a222b20219224cd138fdcdc166cea26f5e2a80c55af0049cf52400846c401372454e174bfaa269113106931234a936cc01857037f50cb488b2e86f9a62a208cdccd7f91b49bd064021a48cb6a714444c4011344626bfa564c876600c0e078db480e77188f223b3095071f924c861f350351493f)))
(br 188
(k 7 13 0xfc5b7b118dea22358d78a1e00e222f392545213835352c1f74481ad3195fc4d2d434aa485f4b5d8ad493512ca40cbd4487b2a129dc97d30c4d74f77f43b3510ff12152241d15eb013832a2893f44227e8553921d30f25907b04fd449217f0f25e0d61d24b50c0186b66a20f0716cee91092a206ae036922959d1a4afe3392a926b3f2369)
(k 7 11 0x83b2fbf81a2dcec88d6490f1b096370f7322585d7f2f93da4da84811b51ec52721fc7c3cbf8b4a41f7b490d0fe6a5f0965e008b40d25bfa49481a880ce4848720ce4aa875272ab7872195d0da4b246965cde3e20f886aaa6f3702419048183ccbe9d080601f5a0554ec7593954eb4a8b4377f3d9d84677488a223035d4969)))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, false), (178, true), (100, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x400000040004100000010000000000000000000000000, 0x10411000410010000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2.result

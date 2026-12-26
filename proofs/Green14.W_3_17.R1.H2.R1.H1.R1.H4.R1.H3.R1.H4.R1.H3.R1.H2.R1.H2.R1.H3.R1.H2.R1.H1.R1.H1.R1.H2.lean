import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 5 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 48453 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 100 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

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
def choices : Nat := 0x21cff7cc52120973c49e3047f0540cf70986c42ed080103aef7a865c70c70bcc66d30f44014e9118002e1f043ac5e270709615066fb5cacea1cb642452800b4561447b55ba62688d5ca5c14bd9b41666bb204db731a08e260c3d210f87733862c66e0dc34321ea09f48725105acf2062f93c9a1432d8a49700b89077163c16e1c7110c40b460bf1bcbd63ac86cc3228f97ed2500fc549b2d17948ba5c138aa3b740d0f85d2332844b11230954cf210e8ae53381f9a8593a10070a54fb24fabb27944c8736819966af5199c96505aaaca8ae32aa4e25f34a1502e4642e4d6d842300dabc56b30b6442c0f138b05b274c079181309a633da654291621bcc2973aa9cfe93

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
theorem closed0 : ClosedState (140 - 5) 279 (0x50004100004000000000000000000000000000, 0x400000401000000040000000000000000000000000000) :=
  (br 202
(br 74
(br 174
(br 116
(k 7 12 0xa22b2c6d5f2f909b41458282aa287ba7d8dee178e097cec83c108be2f8183e085e791500c0b644145c9724171128a228142c1c0403d520a2e1b8be479c905f64543703808d80b24b680b6d1f178ba5a9e8ca0b1fad4f)
(br 121
(k 6 12 0x19c2878339f134665a4603cde67609536a260a29b20f059900f05110aef8ee0bc8f25b20144499c10f1b37d341c3f50cc25d91d0944d92e4878b8c102f03c10fd2281e0b06234f)
(k 7 10 0x535d84a7f451377cd6061177cd6071d00c02018073401e32f1b55ae92d93ecb727d8c9cd418306d9f2de4878825b5685b1f93f1d1345e178383f97e9bf534f22d8224d0f1d01d07cd2f03235d)))
(br 180
(br 96
(k 4 6 0x1080e3ad9cfcec0a81546312173)
(br 126
(br 82
(k 7 12 0x750581084829821fdb10de6a10b6fda9066a6016a400afba849a17d2c20d7529a1ee4c4da91aebf4059f765310ca1b33fc16a41d8c876335889fa0b52c23d8840393dd1534c4ffc1dd4802f4d4b08c47c04d34644d510043f91dce41594b463815ec04829087f014d5b)
(k 6 10 0x4d1378ce30113f86011fb08318ffc3e163f619528c1da88ccb421024337b26a18ca26a7d80ad8010be69f68a048285b0d680981c020082b88eea453650022622b38c24f7050b85))
(br 196
(k 6 9 0x5b134be40b8f89ab6fe23689ab62697c89a0040e9a5f2ba660fe26753012685f23d935fc5d46d1356c5f266122193c0e02eb6fe25f601c856da3014da072f99f21)
(k 6 11 0x7c5f335bc3f731fc4e69fa028ea2621014021337060cf0c3e1e8056c3727d8731f92d801748d8025b5327d9989866199e4710580e196c267c3f0080200ba898846c84cfc0b0109833f5))))
(br 184
(br 126
(k 7 11 0xa20244c090ffa124a04e39b86b255d04fd233f10a3d7ba1fa93f5047aaa08c5d491ab18a3d6cf4622ea40d859f98432986a4a21ea458e163e06ea412bbea4bcc27fe288842464c9594b5fc4048121ee471307d3f93fe8484cce6e11c4c86047911b13255dc9)
(br 96
(k 6 11 0x3f7f71758c42ee668fccc0f009833f01377049ff48fc8773f2f93b1344d5d1acc2261740d4ccd2173174120fc7df4133db8d921f87f58e8be1366804c2b363ee062f1e32f)
(br 76
(k 5 6 0x139301626fee75df8260fcccdd3f5eb2d1340b131f)
(k 7 11 0xd6549f44c0489812aa0fc24dc0258c3f4030cc5409beb24ed15743dc04d48097d548d85d098bb32c61fa1fc5f43f71f4bcc3dd166c1ea1047a3e0982eec84cb77437084a6452abe84f7d056a5750427aa84cf60cfd4212987e663acec6b0fd74cc5f8b9087e13060f50f))))
(br 170
(br 116
(k 7 12 0x2783d44f8516a06177300317e999683fc054cc140b031e45dcc0b8500bd90ce15046c80504d9758fceef483c0540218898180213177301606170160617cf385c96d24410e4b68c9ed9f00392470dadfa070f00e1e923e0c99e1719eda3b07332dad)
(br 196
(br 210
(k 6 10 0x36805115b00abe4517ed9602af915d43f0c8e898511f20c5c4fd6a780a3042e7db48421ad875a9830833eda2d8c8480081f18039a00c0401cd2f23)
(k 6 10 0x66b63a926495f8fcccb73e38cbc8c3c8054f7d54908360063a16020e9f89e0640c078c8e8c6d03a9375049521736908f89a3d934240bb29344c17215b7f1))
(br 216
(k 7 12 0x398e6661f0ec00de4be2e3b1ac0216d4ae998765482fd8292bc9145c8419d48bc43213060260c1f5f83ebf837d0ff2474cd3b8841fd488ad9633b00d920083d60c1f7334090b1de4f19781f0120603923a004015d1b44c0cc1217323)
(k 6 8 0xfc04b621048071f19d6c353f4fd1da6cd78841272049b26f0517c0139531f93e0ff6d4fd23))))
(br 160
(k 6 10 0x8aa1870da215b67c4d1f410fa8f36b351fe45eb61e468058d7d03fac876d05c9e8d1f0da12210426e5d3f50a14fbad3f88f611668f68608bf882c6ad808b0c117f1058d3539)
(br 196
(br 181
(k 7 11 0x36d19183a0e9fc88f240de75ee9fa5e65f51ae3cc05b680a035b3f91f4061ee6a3fea7e4231347df4438f88ea46f89e27ef9ac0c2f82096d411e41199e7b6f5037f0a91fabc9ff5bccdea0841407bf820fdd5e0a17ec87afdf03113d)
(k 7 12 0x2e01038fc5b2089e8231be0921410503dc837e6e8224d3500d05e472ba134ec01e08ec0188d3c762d905b47ec01a7ef908061fb00cec07e81cc898014111822033d87a110e17cc799a823531343f4019fbabcfe31e62689abb168208cfdd5e873d6b))
(br 192
(k 6 8 0x29a7dcf8beea213f50040613e846e422081ee7eabe4607e8cb552fa28051b17dd62018046e8c5f38602e03455fc987)
(k 7 9 0x648ea08d64171918a1c91541ba10f707c5087b96d68008dd09acc917ca2e1c38210cad8b6ad5f50be6f5b3f50246333008a9369980774456184f5fc935870249fa873796c0127e87b83fb2d6d2339))))))))
(br 82
(br 76
(br 60
(br 164
(k 5 8 0x26b5876ad0beeac00a2a68c87d3b070261a214363cc4d8c83725045b3f5)
(br 170
(k 6 9 0x128499812338681cd47227f9544a8e5581a2289adcd43f0d61b28ae84d251f9c02406648a4981c990de915c1a0658cec0d0c84c187609c941)
(br 184
(k 6 8 0x241b0cf05740d6d8d71a19821438d0eb3b3f3f5096706ceb01f644e66288ebdd6702eca4b1aaa0f2c963006baa17d452ac76065e45c19091b13)
(k 7 10 0x17446ae954246707b09050f2bfe4f95d3f94919c5526ae8ce35ae80a67095f51943b0926c69fd80905338f20926c69a8050919e341fa9431acf5e7203592ba2a8aa1218dfccebabea1fe55634171ed942faae81ad81201c94ab26bfae92245134947))))
(br 84
(br 164
(k 5 6 0xea0928a4857092887a801849989a2281809afd76b19)
(k 7 12 0xa20deca4a1202595ec3abd82f775048186804dbedd4a209031900c0999c25450f50784a8eaa09847154303c95740485f56f450790812f60a2e00d09657b2840a145ac640c0511fa5ca2e3bc0c2e0186a3412a682e0a868187a9c847eb0780a133b8e049ec9a04865097b05008f6323f9b))
(br 48
(br 46
(k 6 7 0x51679625706dcab1891348deb1625fd4d0151752c52259ab821469f989a8d17dd3cc8dbf3b15163)
(br 200
(k 7 14 0x1fe3554035d002aa4d2f84d5d04afa8a31a1fd540d670f0fd11a028a1344d1363c43d1abb160240b8d370130d0387d081b5711af2a2ba924e2e86c1b1302c515d8d01a360fec1f2171a7f6e15dd4126cce86c1b008540725519b)
(k 7 13 0x176b71acc699178cdbb421024c69a138b9a804aff8125ff671751a7f63519c0a01a5f5a1671bd40e3b05af0f003a19b81634072689bd6099343c371c9c06b384e371b02709759b8e6515d8d02e364513b701c28aff8bc40e3f527bb1d40786836baa2108169a2f1099b49)))
(k 7 14 0xbb26c34bb4da48139b47016264d26c0426808fb8134078c51ef1743c113f99d7d49d6e024a21b362680b09c50b833134a82f06321d85c1c13f1c68fba49a81303d1a5f564a3db82628a3cd9f813b75d8a3360b9fdc831d4a3de1a0bee0c072f91f73511a13b74d9f9363aedc0f9b3f47bf))))
(br 56
(br 160
(br 88
(k 4 6 0x34e8018b8fb9a8018fb9adf8e68d5b)
(br 46
(k 6 9 0x1a2185ea40258c6470b5886174531d48760db981a09a93fc304a2e4d064d60a8b81ad8178d0684d01adab81a17a91f)
(k 7 11 0x98253a709fa84157135d61a3e024434de18d134450f11ad69fa2ff80bb196d9d14676b1b9fa817345ac4c0945c1424090343e5b673f505c1201934343c358ec126e059521f3b058d271ac4e1740fd4fd13410376abf3087817738db749)))
(br 180
(br 60
(k 7 12 0x49aa7b86b432ff027456fb3a482184a69cc633b3f95b812068ecfe155517c2109050ae3e014bdcbb52048093abfa014249d5fb630137d3f72faa28760482866273336820253226098340ba28aae8860d0aaa8e60907ec6761fbac030d012c60d3f9b7673f5)
(br 228
(k 6 10 0x5d3dc0c4c7a1dbbc0b826760b560fe1a123d8bad82e0289f2ce137e7f201e060a3b8796b134fd09f2273682105742604c5c22dab7b39fa8ba7f1ed7e1d8fe44edf0b6707f24e5d058d)
(br 46
(k 6 9 0x18a0bd49d454bd8ae1504cec633301362731dd49fe181a57448d61506e2415b10268a21829dd48f84e010189a1e05c12fa6b8d5b)
(k 7 11 0x47c863864f1b513c432b67f213c434b6de120c69eb6a1f3b0ec091db7c691f62f1358096b0b8bc70c6b4f109a02035b0f8bfa02c366c131a81662358bc47ded5043e94c053f73f90a6263982d9dbc5fd418de3))))
(br 184
(br 126
(k 4 7 0x10c431144e5d172505c4c3b0767ee60b67)
(br 161
(k 6 10 0x1c0c3200c3432120c83f417b87e8d95255be87e1e414507c25414f5152eb255517e4a39bac2abf0681ae8b8920f0a6069fa1e8415d3f3f56b)
(k 7 11 0x169547ea1cc161ace054ae0d055745c1740cb47ea0cec83e3f0f091b12417494ce921a8f4befc3f0d47a5e1749526d46301c068a21aa80e03c102494ce2e954030ef0463259b4104aaa673f52d33)))
(br 170
(br 216
(k 7 11 0x685ca93b04d24268681385490ae3ee5f6a3583ee5f7e3581373171f274090c81236054bde74211acfee013305c301a33052fdb18ae73108014cea5bcc92766b0cc5e20a8c84a283b86999cc0a8dab8f20919992d)
(k 7 10 0x176f8159d0919c16be6c805ac5f56ea282685d1424671928a2a1decafd788a498ef041d93f412fa7ff670f707fe921ada8eb0c8484a73558badb79521f2d97e2fc856cbc108280527130153a00a0287daea29a9fc83b450f7490f))
(k 7 13 0x2e1f8848280b7e1545c02d580c256c04bf8437f5d14c05849b9ad9c3b076ff20ed15a2921207692127f602c24093baf05017735b6f0dc6b0d816a6ce0b6bc14e6340485f517555b1c9fa81dd482c141ee14d741d8bed44f907ceebc14d409848ae1ea154935d57086a45c93195b0f)))))
(br 126
(br 184
(k 6 10 0xd601d25d607a8ca5a1a02a5a860707b6539969fb1b38059bbd82e2a11c70130a471784e47308f8b40945012a604be8d89810cdcba42120d762535514c266b5d1725)
(br 180
(br 200
(k 5 7 0x2286509370424d6306ae83fa6804015084a99b26b4513)
(br 228
(k 6 8 0x9809c7371147bc72fcb6de17fc9ee3ecea29fd8163d8081cfe59c27c848766ba7b809279d4513adb093705)
(br 60
(k 6 11 0xee0a005094f93fd00131b3849aa7b8aa4d136b44d7f51ad0cbfc4d0caaa2e3b04fa237df0640298d15945fa109343f3b8fd0028a0fb1fa9fb8050070e776c24fe4551b612770503b7fd553f541)
(br 46
(k 7 11 0x1c046426b58e3afd1347f426a4c55a025fdd9e024658c0420bd21352c233dc6e633d5276c27fe1ff8133fd3fb04c4d3b04c1082f6b1c3ed3f402cea08f8210509a128f6f1bc10829fcf18434d6fb5b)
(k 6 10 0xec93134ee3fc310c50400989ff85fd411f024170f80b050156cfe4cf1789ffa7be690a18a14ffc411f5f118e7b3100b520b85c3e3)))))
(br 160
(k 5 9 0x3534226e044ec15247c6680a6f00905cd93657b08ad8055b2380a5b2f39)
(br 204
(k 6 9 0x109340e43086126e0d94cba260248486070085309370167f6d6ce084777b091ec04091b80b09134f905c289082c24540a85c2d7f705ea4247f7113b05)
(br 84
(k 6 9 0x259f30b8f612a3f19d223f19debe32605c95bc3f89365097b8f0722ee63f8240b8a8250c1bef6921e0a2841e120ca126e0baa809535d472521)
(k 7 14 0x7b09012c7e83dc7fa7e212ba0ec259c22ae9b26ca7c8865fe0bbd686ff2aa8e18c143d845959ce4319281ace1b80e016739dd17479048282626bf8c60d09895751d24b465156241d84935441d8e43d44528a3f685ff1fd82974133f81228bcaea383b0951d743b050f491f))))))
(br 46
(br 196
(br 84
(k 6 9 0xc9b4d06413e15705c03269987eae268684de14f76fb00d5d0371dc20638435343ec088199a3db34fe464a13d8f60489818ea3f94d0dbb)
(k 7 10 0x2698f097675069e936bb134b7412f09a662686988fb83f750c4cc1ea689ac21b3ea15ae1639fb084d0d5481a26d8ab4ccc70c17881c5d2fb90c2f109a9570767eea2a4341b5761144002d6cf4d0da9311f))
(br 216
(br 48
(k 6 10 0xc70aaec213a836640d630da0713304157f13d44f8413c75dafe81713639280d9931b8c8f0422e0d3f70fb00374b6835344d04898036d8f151b4454c96932c331bb9b)
(br 60
(br 170
(br 207
(k 5 10 0x2e5e791b5cac137e898321231864a16d5703fa1dc7e455b4846300ba82a1570c0479130d)
(k 7 9 0xd6098f268ba0905df5fdc048d94c6bb04cc14304cc157d5b4312b83ed76020357407ca98144c511ec142402898159d028482e42bf6c60fa2e091319adfa05466c4268a815740d87f5bf44ccca9678fcf61b424555c6d2145))
(k 6 9 0x990fe70c5f2c4132fb034c70ddca122806afdb5915dcfc40913376ee2e9284bb214d8c174ff47ee1ee3f54513b70c64d3b0a863e9619fc8f6474c801239fbf49622fb02a8a9d31c377e1))
(k 7 10 0x6a3c5ba7a86e3184c7f78229be4ffc571f707bcdadcbc708980404cdc78cf3acdb7c833130549ea42bfa00c4c03269999e4db853d48514c40347dc198fbdb81221e12dd767a048061aa907f4afd9f1333f31c3)))
(br 164
(k 6 9 0x5bb683402ce00802667506cc8fa0f71b35fba2eb74e56c29be89a0d5d490df372f81ad6bf63696c2f8c81c4c5f0d993d)
(br 160
(k 5 7 0x4d00c4c3f900ddc278415213c3867e4784c120d1f1345d035b)
(br 184
(k 6 10 0x95d1f4ba260982519c9ccc26ba1bec8135d3fdd0eece04957640380f0c6d07e8f2364f56700c6d3ea7ba289f08aa133d)
(br 180
(br 163
(k 6 10 0x30664d6085fd55fa770563f4241fd4ae8a129fe0c4c2da364cc19988c236260a84c0a8184939684f90a81ad9fc89ee35a886d3b00c55143b0ec7d3d51c11d5413793ac25b4e55b6f)
(k 6 9 0x2f8427fd090984ce09091e010902eda070ed3f24f99901d144d54071144f522bbbf8269fe0982dafeafd87da7c84f99902a9fe8a8e0124dc13f8f803155bed5d))
(k 6 9 0x11d7404aa88a0f75d1c815049e5741fcaec5a49683ee0ac58e44f5358f2ba8b491f03ec069080c542e80c54e40901a8f15556f5b)))))))
(br 84
(k 6 8 0x7e09b1cbf3bf3c9c5f90dd97c83e2708421bfbbaf084274dee8172702f564d9b4f903f95d9b05f843ed241fb1c1fa9f2638fce1450fb47)
(k 6 10 0x2aec3f956184d13cc4dd45d848fd8eae2138407274900e1fac731fbc8f13f471f0ba0e9b2084117b8380ea91f5ff0807006ff849b3f026ae0991eae210fb23c17133b1f4985))))))
(br 90
(br 76
(br 132
(k 7 10 0xebace22898ba5a1c5740b8d0aa120aaeafa8498f12557d43d1c9c4f74e826d60a2171a132748b6b7f7eb06b8d370cd74451304c7ec51236545f28ec76e2e877329c57426ea00206715d519b)
(br 12
(br 87
(k 6 10 0xf836018477c446c481dbe43e31a33a462558058a3ebe20dac42d193a4211f37c8c5465428f38a2470f2f9)
(br 117
(k 5 9 0x28c0e1d245917db8dc2d0b8c88c0308d9ea664d134344d63175a2230151)
(k 7 11 0x38c49ec5f4d075acab8b808b89357c43e8d011b08c5704f284d0937c8be5441755c942a2e09a7f709a123746bea05edf9cb404d5c5cbc5d0b6fea1f0b43e5f6bea0be5242f9ed0f470441b510bc4c547ff68265a35578703)))
(br 116
(k 5 8 0x10e240c422b857171b1ad58f8ae06c3f26a3923818011118b621b57712d)
(br 196
(k 6 10 0x11a6abfb46a0989428b58880afa4f91bde850fdd5f208813b7032f31fa319c0b3a134342f08f7c1cbe52401bac7c4cbaf9d6c8f14947)
(k 6 10 0x920be526ed6e1762d6e2f0b6ba134705d960845effe12b88d69aba1f4de0a2693ce4584d43039a86a5e7387c1f5b4707db107c6cdc0709895742888a2c073505498d)))))
(br 64
(br 126
(k 6 9 0xb12987f52e21c7947eca024d6924fa393e5e164e14ea4e565152e20e329f84507d8423fa1217c20b867168358fed18fdb29f8ce04a281362530bb7)
(br 56
(k 7 10 0x482f36c75be68fd242aa8c259a2f01c17c3668127e03b356e9ee04812018be1b34093f0fb02442336cc660b0156e9e063fa921e26d242c9add43589884062e0587e660109c3136022dc7e44c3f62fcd41)
(br 26
(k 5 9 0x7e0b8240901f941eea30243f9b2f9f38fe817071f87da4962510a29f23fa01cbe407510fb47)
(k 7 11 0x13207eb798c74613e8c7ec51b6978274f90043ec13bf8047f51c890176138908f61b9ea3688a17cd6fb26cb210ce836826c2069f463fa92034424f71ec016fd588fef3a8c108fea8efff44e5018be1638536062e2f9ac496ea549c5302dd20346da3f09))))
(br 88
(br 102
(k 5 9 0x4d84d9b5f113460a09644ebe6751ca8ce024fccc410812063fabb5b2f9)
(br 62
(k 7 11 0xd43fc3280f7b1d6e1386087baca0952272c9a8b27b0e00f9c01f3968f41edb8208fb83ac8b69fa0d8166c208d4c10f7590bc6dd363f29e20294c9ebdf0614c04424d00d81c9862018299a7889a06dbec5915030ffcf003010bb123)
(br 22
(k 7 10 0x19cef333b4c4009267c6a13544ca5a3743c6a631a0089e66f93bfb67ceb350d71535318706602678189a0f903c03a3cf312301e2d23006630e2f80099cac384200b3cc48eec0380c033123b73d)
(k 6 8 0xe1d1a6a0bf56206b72319403232d21d1a00d2443819ad1846029a8b19f9fb8316da802008fcc1c018d00f0e00c6a8800a48de7c03354f95))))
(br 58
(br 56
(k 6 9 0x2d84fc33468efdecd012167e920829f33002bf6550b51cd89d02a0a4fbcd0149f60f1f74903ee0aa3352787)
(br 116
(br 182
(k 6 9 0x19812161981a166a459bc05026150da3353100c6a1b45c0651210841b03b3011a18900eac029cf680e0d02a0b3a6a163e035b4ee19822ee0607d85701bb712d)
(k 6 9 0x6e1f412349e72168388897c71351f0f2840b5f06c0b5f5c30443c3687bb0cb40b613dbb0772ddd0781f1b03631308581f20b5f3a303e4278f858622d339dc39b))
(k 5 8 0x1629a2c4242c331fb004423a80fda7df084858c45503ec51937100d6771b70439371e12d8d)))
(k 7 12 0x618018dab82f34e5519d27e20171b1300ccf0e6c5700667b2015908a05131293968060b00c665a0080cee0680c7d7c40dab82f3584370940601591866b36146266a4e6236807c83edb7a4be42c91f9c5f227881fe5f21fb319f0135705e68030f92f8b35849b31870f)))))
(br 170
(br 58
(br 76
(k 7 12 0x353417828322886f181e00ebea924e0078f9d3a3ee6a5d8128e11d279c0ef355a0e1758c0232718687cf813004d4655ae92bc0d490760f0e1344c4d070681bbbce4e5a02ca2ad073b449a88fb889439d42c4d51e30d1f026767187c23f39383e9d0f753f)
(br 116
(k 7 11 0x2d03c038f3eb650407079a80b27c3ef1e829f6731788f5d91c64730342c7d8403b180e0207db68a23e10c0efaeb23dceda2a3690603979a86d4137cd4ffc23fb404c73e38acca23f9e3986786ad15ca20e1dcd53c63008c851036d91054e6710db5)
(br 196
(br 80
(k 3 4 0xb502c3f63e0f5)
(k 7 13 0x48121ffda358be12833e126da2fb1f4189e0343ecb750136238ba8841b120378cdaa20481a9d0848e49e77f503ed7796673e2789e0b498385b50d419828ad628d63c82090b00bda04f78c6467c27ea74d45d2781cda36a085e617987b8059d3f93506d2109e4f3056f91b7bf9cefa3ed9fb52f))
(k 7 11 0x1247c9f3bf345f5e307ce3309a9bd26d415664d60913404934b43e5629f66609a6fd913a96b982a22a7d88a11574910fb5f14ccb4c812c60a9f71e0a88a9f618c0299a479db63cb4bc278098f1fb00a8f9e709f3ee3632fb58341))))
(br 42
(br 116
(br 78
(k 6 9 0x17e8d4a331394930f91f082f25502a661f71a9886a09a08fb980681833090247e5b504279b4cc4f36c4cf82138d48a944a08a80da944ba8fc28470368fdb3e1fad)
(k 7 10 0x4f907e86ee90cc3d43354c2a08ab04829a81e089a92254c2a0e480baa9223ee02322f206aa968060d0b8fa084271006216d0b35730240b239267c6a558255e3506d3a5886cfed1cb405a48abed0f03d4e66a471f61))
(br 196
(k 7 12 0x121ffda4108f1e768e19d17d81a018041a9e6d9f4913b3e8f0b6a11c3ed760b93e7cab42abcad49012a68f9242ab48e0483ec3d6756c5187f0a19886b4007ba7f30b3e9213a675a058ee151cbb478a8c0d9d0f561)
(k 6 10 0xb9681213424435204b941a4d1e49b3e20fed8998435f34c84d0d6b0cc5dcc3d4448ea09a92a41d9f9980b034f4985b5)))
(br 78
(br 116
(k 6 10 0x35398623a0c41e3c1701a3610a789edfaba06e280898e78c806398bc5c578c05d829e4271ad)
(k 7 10 0x12628861404c7ab4924781b0a8e5697cf87610d6842018bc40d8180e6979184211d44341949831230b091bc8fce0899c5e470f08aeb3b01afb8a2607eae0d5101c465e0187105e2868642404098c812510d4d1d))
(br 62
(k 7 11 0x1c055bb084980b53065e82024640c8d814340de703432823a358bc0b090bc1cb840c2f0b095f50a93b0f5178785e3b1300c3094c64ec0e8182c3212360bc191d0642c2445298be16736b0123)
(k 6 10 0x172240244f18fc0e3a611f184412f0041a1a83ab47e3a5a15f5e2e70fa8a3b0f1d0ddb7033109e867598ceeb4513983a767e3140d1b11206023a108b7270323601d10331e323)))))
(br 76
(k 6 9 0x38c0d0493cf803afaa4a1c00829658fc66a5b812028681bce1fd8ce6a4787272d21c1ce1c124e2e5b8054919cd49c347c7f30434c7093f)
(k 7 13 0x350e048121f125de2882f8e143ce10684fde10905c128b9080de15b84a4c180386b38920a9a8049d854d4fecde0a0126e838f0f6a10402a785c84121e06a3d13b1d3c2fbf18b908260c05414d58f0e2d2f07c1f0f01f848ce050d49b507e0b092dc3f60f50d1f8300a02c14d47c5ac78761))))))
(br 194
(br 82
(br 156
(br 97
(k 7 13 0x2491d1b8630d460ce4e1f61fd0a24f7ea3f2623a462832563e4258417f68e0c0097ca38e81fe832fbf13d406e1ab46f0feafd47e401e3310190900b7c91c8de31d0bc4bed42f10d83a838e8eb26028d1f)
(br 121
(k 7 11 0x47d8498203ea472e109050f605091492867ad952120a030531a4d8a909057525170373fea46844e12079e47b8203ce199c109c6513fdbc664ce13fe843c2414333281868179c9320fe1c107)
(br 109
(k 6 13 0xdee094e10f170c81c6c6105517608bc4144a07970740b84e48672ffd92d04a2f6a6603b7882e0280a2f823aa4c550be4ee10517098d)
(br 103
(k 6 8 0x517942d6285af04291382e0ba29541425ecbf0126b278d1d40c5509e34e554ba8b928d615434247f06818bf0353e47f40be843e4c096f0153)
(k 7 10 0x17fbe0ac119c0401197b06e0cb38aa0c8bfd9f84054c4dba928079d55c9b1725284660e96c612d86ab8937f197b17c5f1f8c20251d6c355c01402b67ea2a60bf3667010cebe811b1833605330703)))))
(br 176
(br 126
(k 7 11 0xd1bf322e02c046bb183d322e1be2f32f013725034731cc945c0357ed329a178580c0881430b8df2650c841cd56645c540782c64442aa99be0e1ad4d9416020a358d6de20bfd1c4d6905f5cf2c60fc6bcf17f93fe853d79136c9c5b35e44ffb5e13a44bce6417a385c7fd6b0f7f)
(br 111
(br 200
(k 6 8 0x4f0a1098e81035b2650a631096840ad81cb8fe01902014f15b1925a204029e2b7b627102060b3f1d)
(br 60
(k 6 8 0xa1090501937880a6c087503a680aca0284302bf70a14c421232419e54d811fd49a7315990422a1084902074d63)
(k 7 10 0x1420a637213d8482e792a77c54144d6b9e450849a4f2c614c0c81b5d087bf8127310801b7dd4a2bf664b966534df3485c084e5f93d60d5a2689a26e483c743c808fe9bb60a9fc9c7cb55f80ae318cbf08f20f0842a0a049cc4200a6c08c60f02a078e0d7ba0601811942a2105e35b6ff)))
(br 121
(k 5 8 0x307b32817f03f5b23f8a64a0f22ab71e2c6086fec6028956e6400509bf255b0f17)
(br 91
(k 7 11 0xf52a82a0a12010aa0b01531fc3fad87a87f5b055367f1d470302a25028186e996f82ddf050102a80baccbf83803298ec056c462f600a9b5824145314c24536b7f190c699151286baa92b2855051540e31828a8533f1ead4092d253b17)
(br 101
(k 7 12 0xea0eb7896c24755e82c040580a98fe005d43d43aafc743584ada38183b1531caaea10c54197646c6c84ad804945b00aacc8650fcb6ea4a2a8533a9281bf878b850cc8535b0f7f05b03998119081018f2042c972057dc25b70307)
(k 6 9 0x751d82c35cb875941d829fc1ea2fc74b68e060160a6b030fe810153191940d9d8772a0a80aea4a365542b1e2c63d8d2128d9d8b60153991b2e13b0f17))))))
(br 126
(br 180
(k 6 10 0x2647e22ff07834808aa4f0a34956645fe1fc89a3f9690f7f09f941552f8555fb0597f91e23d057d4a110adfe83b61e0a0082e6b050c216d3de7ed7edfe3f90f0090ddbb767)
(br 184
(k 6 8 0x20908487a3710c16d60487a6b228b92aa83d849b825176b810f6108a8f24a07094fecb412e59f4653984a270b1f4967)
(br 167
(k 6 10 0x3b32a7f86f17b091f5969202ebc7b108ca3ebf5b0f17d43e848bfd165e605424116505df8f21ec26bc110f1d0dcf25f3fd3517e7f22ff5781735be855db05f0d7ec16993fd3d)
(k 6 9 0x6b9f4215b0916dbc7a4c89a248f82ecb162f878125f0849a2f47377f0126322968de23d928547b0ab791e250f5b04317153d5501204ee9262c2fe856c3c0902efc0f1d3567))))
(br 76
(br 111
(k 7 11 0x81031ecfc0a269b86e1f80e5b836e02ace0b5f002a23db5899338a8be5819014bcf8ce3950b4b61ea248b449bfa30917c2dcbe701467029a80fb72bd8856c3c9c3ada89a3e1099cc65a0049a3e7189b46412dc913442b60f9b)
(k 7 11 0x9b030fef620514ce06323c89425b71a4aa4e2e17dd6e060b071ec40bddb85a0113627491366a3fb526c9b2dd36823ef2e2071d6c0c64691ec1469b70ec3332bd84ad22daa85b550f27170904e6a3066cb403d6c0f55271721))
(br 66
(br 121
(k 6 10 0x3dc204938286619812b60a6892adc1e83c149c5c128d47dc05d54f2827fe30504b42a99db8053d079380f015ffc153351e107)
(br 111
(k 6 9 0x53195482809150508793bfa055c0c811acae0626d45020e9a0c5262d24f95ac2e19c0453050965)
(k 7 11 0x54155119f7c7601c0832e13f55f71362717102670319b309c820cef85e2d63b370063603894cedc37028011fa9fe83f84b770818bc4509369eac78f17880513b84054c4d1d8a244e5814540c641d9a41469b71a4020972402820f9b1a46f458286a5b0f271709)))
(br 46
(br 121
(k 4 8 0x26704d905410fd784c1b7070fd43f50d5b)
(br 111
(k 6 9 0x1ab9be5960080d9c0f8fd5c03cb630ce01b4db87e018fdaf1cfd40f867860f98f87973263410a961188f8a153007c6f64d5b0f)
(k 7 11 0xfd522d31d36b62d8d36ee13f50028a822a47cc726cd5c2b61e152c21e07db8f78e06d5c7b1d8022eea708bc42a0bbad48f81e774ff40a8cd7b856e823f52d00517c707b3fc73f50fc17c70f5b09)))
(br 111
(br 60
(k 4 6 0xd189c07b70cf6e7ea26e644d6341)
(k 7 10 0x35ba8cfca6a1e93adce13f507c7e1fb1dc27ea2dd8eea63b196ec799410620c4242f6bc200f424d0f1369a823edfefe60143c410d6ce050fe107c1e81b72dcfa4c8172c820f9b49214775489a326207dd040fe11a8485c0f27a89b8eb617c4d6ff639a98e7ea26d35044d0f1fe3))
(k 7 10 0x1788063b19df18ed259cd9545c549f71c1727acd87b6ed60b9156e009066e042dc92067e17891e9a408cc00da96dd40c0153190a60a3a92853054081813b1f9d6dcc0953d6d45a0146cd23e762e126f8ed026fa06fc6f999685b013520a5fa2da7a84e4116caea90fbf1721))))))))
(br 58
(br 94
(br 132
(k 7 12 0x3a98f0b2e18e830a1ea3a8c40087dd4750cb0875859f0f03eea0f6e249bf15c3e810a90276eb0a385ecc65c24310ee5c23e04030aea00175712040c00aaa641e2f0aae03d1e3a87a8fe930a3133290dd8e312b)
(br 48
(k 6 10 0x138b807a9243ecef3b458f584ac2b0ad160a45cf70dc61b93e3d5c63a6c0503d24c72b0c6018dcb8fb837c6346450b1e4e0e00e4a15271787)
(k 7 11 0x17958560ae580e6b0e1e8563d750928b1e958563d876142e18030d8560e8521c87e3312717e4e71989e80931004c70787ad091010cc3825c214cc49e52048760c6441ac8cd83c3d180e4fc78f97)))
(br 250
(br 112
(k 6 9 0x20c6f1970c51ffc1936279fb54f00f273f081b5411371c0f271909196024f20464633e9386b41c7870e63ddaba8794143800cfba906d53c05aea224db51929)
(br 212
(k 6 10 0x2d0e82e6903cd20a159bfc3f6876bc703a136e02409dd2d0120a92108b7e3091d0786f895be76a0d050ec1e1ec640ecf425601c13ba0015ff05cb1a5f524a12b19c1105358727)
(br 132
(br 60
(k 4 7 0x1d3337883329158576a1256e4e3ae273)
(br 228
(k 6 11 0x7b052709012163b00336271d2b10605bf0272fe833c606121ec64ec0a9d8b8160faf88069769a7892e1384e163fc6ea3a37887905277329)
(k 6 10 0xe62c89cd63a0ff79c0141290de23a0e859cc0b029fca40b0f0d04e6f1016ea023a56075c40d4080b8e121321fe93f5ec75bc41e03f401a7fc74060c4092ebf7b1d6f141290740f612b1fb)))
(br 228
(k 6 12 0xdc265e4a40111997838d485643dfc2ff9643d9c659e61ccb6f0fad2068769e75a64677cd17929012ab01c867c06858f87828ce75aff9f4010dc3de640089564a1184fe4143c25792b)
(k 7 10 0x1ba1d00d68d7ac96fba2ff292d37d32738786f1711d81f605ad407bf37870f70946ed12ff2b00e5e0ac386e6900e5e1e17cde1dfce3074092f0f02a1a2ff0251fb5f0e0a1ad9ce5068bfc143fc82a282f1feafcbfc870f7372b35)))))
(br 214
(br 112
(k 6 9 0x4107040daa08c8480ca082c380519014b54f21e12d50e1bb840387072d4647f8e1eed4b57504d4300daa784db51929)
(br 192
(k 5 7 0x5a8bc0fd55484552be15b8662f3992e2f6f129)
(br 132
(br 156
(k 5 7 0x1ca750b16ad4079d86f74f0b63b094200306529b57013b2010b1d)
(k 7 13 0x692ddbc41e01ebea417d06a0405c703b054102c761fc21242874e60bea31a7e8fe4cc1d512e2530b85bf5a8d22ab64156655da45c01ab82c04760c751d82c0485df87f7b128f6163b1d0f0760c7c72e366067dd4632fe8ea760b7b1d6f129))
(k 5 6 0x64ac74179c8296f11d2d0f81ee1d0d6578eb78b))))
(br 226
(br 132
(br 151
(k 5 9 0x6e054141bc65decdceb11df5549c15dc4177e1d4760b851ee3ed4e65241ad4e66f1b7)
(k 7 10 0x471cc5c0b8a9d801bfba8020eafc0e0438da82571018e82ab5731702dbe171d8019b00516057d5ccb1cdf5827f238aa2e0521603021a2058440ab8e8008eabb88921b8751d02161bdd84d91d3b2b))
(br 192
(br 176
(k 6 8 0x439bc56a0065e315f1bf102b25f8584c8299b4857ae321fd029a010d16a5f1830544a0ab8d8c55992717)
(k 6 10 0x20d2e4197c3447cb8033053c2e49b5832135caa2a83fd99058705c550d02aaa01d0c161f2c474180b1f0163e7f602c7e3c423a282cff61d7c05af825d7052b27204264169a5f810db7))
(br 112
(k 6 12 0x18e14cf98f0e611040ef14eb0613983373e421fd04a40563c3daa78ae093985ac22458f0e02d3426d464810dc9f1865d6460dacd80a4e4200b6b36278707)
(br 182
(br 228
(k 6 10 0x2c8194c94b7cd201c7c3dfc34e5b3996090ea4cf5ef95eed14ceb949bc068580e421f0f0517e19eb3e853322646e2529d708a593f90f2b)
(k 7 9 0x39981208c38b252e2039d84304adf2c028c834a774b4068584516c583dd64b506b5c2f0f364bfc14d91af440f501cb4bf870f73acd79902f44008eed833bf00475fe51cdcd76d9fe4009b932fe8e37cbe02253fd292b))
(k 5 7 0x26f107524158ecb803b788e9681a611f0d656114d6578eb78b)))))
(br 132
(k 7 11 0x106d4591d2d47f1d291cc0f3f8e868058d9bc474ac078ad84750133fe911916612e604a5c099f331d0f51041c6bc7401068866618c756aa1af5ba0948ae17f9d95968760a6d63c4d8783fccd8795b08319c5fd02529b1d47)
(br 112
(k 6 9 0x61384e1214384d430080342536a9e1b830565fd43c841f4dc3838b27321d840900a224d29b519)
(br 192
(k 7 10 0x5b86e588106dbaf8052ab5ebc19aa8172c178fe05bf02c7ebc0f70157ec050b3fd5f8705a2f308c386e33fd2d5bcac1cf0cde282db2d4172f10eb52f0686686bc2a8143400b591d8cb50b2ff29)
(br 212
(k 5 7 0x4b8622d2b595b8575a43b74873516447e9fc84a7fa2ff052b27)
(k 7 11 0x5e43b085bee968ac748714b743085fe47bf0fe117c121f717c3d0e042be4f9af01c861e01da45f37877f013c62f878bf2ff0029f35f0e0a6a6e9c2090e9fc88eff25f9643dc5f316499370f73fd0f6e135c2f7b2f9b87f26ff05bf2ff2b27)))))))))
(br 94
(br 98
(k 6 10 0xead8671d96ed681e309dc2b7479707eb61f806ea3b00203998197064ad0c83a7f2e665231c031d2d8c85b9715a103c6eb2e5225dd5ec74fc24712b)
(br 170
(k 6 11 0xc8248194918e1198ec8c011909003320093d8cad0e15a1f0c2de184a2058ab31b91d7d5c00b4281911909001050787978f)
(br 66
(br 176
(br 112
(k 5 8 0x31c01806660435a043ec81697f0a2023a928a2fe6600c020f0e10aeaf63a81853911909)
(br 132
(br 196
(k 5 8 0x14aa0136c6c9988d5e0a00b64faaa4a00c943aad95c46f6077f)
(br 207
(k 5 7 0x55025ec093b02e4a16c9466123a80b88a1573587b253e89e016b8103)
(k 7 11 0x1256c3fd01251edacc91c3ca1ea49330091d40475c46b031543aa44caf6030906caa670a16c24388f8930a3d8056dd70d7ec01118021203854895533012017b0240181035fb01c018ae48d6272863cd861ea08c1237c6478f163)))
(k 6 11 0x18d8e322040c8101070128e0041e1f0c05d0b3e5b4916d1c0185c7e1c4f0758e335a0c85b1d57438050323e3270032361ab58cc3993d)))
(br 156
(k 5 7 0x18e3e3d00f868b1ed6809171c9f8228380717250500a1f4201dc46f73b3727)
(br 116
(k 6 9 0x5c0e389bbf82a5f6717c2aaa0a8442f13b0c4a2450d57c2ac58d5f4231a87838288f41c7)
(k 7 12 0x1df080f7193d43a7f6e1fcfc3de70d43c9c1340e04e119c192f3273b23014ce1545c33164707e6e550d29317ce01918a16702878205d63d041e191260a35c14fc5f1c1d6170cc70ec320b1e014642ab763cfc3c271f91f08274081836333fb709))))
(br 42
(k 6 9 0x7e8e5603dc923d23ba82ec7876100502604fc8e530a0a4569201cc537d81b08beeea0385c6e1c873d83)
(br 132
(k 5 8 0x1427b0915a8c297785623a33116e3a2924c282fdca47524030241e5b1d472f9)
(k 7 12 0x1cf0e5b29310472b00e060d8bc3b08561711857de0041c02a48b8f8e856230251bf2a84ac7e40047f7a34f81919780e0b81c6d8a548220fae01c7d3fcaa1873100e530a1180f0e05c7c750a00f7032f2322c8be707c390e05c6e3fc623b4608c24512b2f91f727))))))
(br 214
(br 112
(k 6 9 0x16c35a08fcc34601ea4111903d6ca4c70258ec25f3e103f2f897994b788c215c4252104161ed4598af2643826a43f61a3979b)
(br 192
(k 6 8 0x14adb8d560c50f3f614852763f909189fb395bad0035b2955df81d82c6906e6085546090c0db85f183168175a73296f1)
(br 132
(br 98
(k 6 9 0x1540dc70ed2e2d035878432ad9485a09ff295b0383730fa6b81054321d8fecb2e2d7b0fe060e1481c297bc70810960bd8698103b71d)
(br 90
(k 6 9 0x811fc0bc21be345f1334080bc2c7091956a07fa7d7c483007061205996368ca41bc06136e00cf6033603f92481c1a78816032482bf281c1d181e5b5f1291d)
(br 66
(br 46
(k 6 9 0x123306c62333f318cec19e3a34dd0f1d31c7f495b07461e1638c60eabf942d87d094c798d2077043c078181e3a5b290f207bcc83ac60fdd2b9b)
(k 7 11 0x46a6c8d3b01984048810177024ec8eb400ab8aee214a6cec49e2a35947428acd1214824ec8c04915956c19ab81b0946d4812a20306c528d3b01b8e2494adc28072b0480a94a881529092300ee3290966d5c0716d1ee19b5a6d5dc48d0a85212762b8ec8d7b651d9fb))
(k 4 5 0x11834232b0060203ca43b2b1bb5))))
(k 7 10 0x329449ea128d62903c7224423d87c9ea76460e4ac0cb3ad80107118643d1a3b2e0dc5783c8ca474119495e33db89fbc2733f6de2005ac6d8ed08578e13d243a1091db881358e48c5ac76f18b))))
(br 226
(br 22
(br 98
(k 7 12 0xfc07ad8477e7181e5fba046fe0066414bcf40f07bae0763b17be6f0943c142b3749270db1d3449c8c7e204bcf6dc1e81cad23419795a5687ad846119385b5fa497e8e7e3a2fcb64e8f8529)
(br 90
(br 192
(k 5 8 0x37987bc3869c3bf8af18c3828ac9c8db7004d200eb80180e9822624e5b29)
(k 7 10 0x11ab60291ed8564f91856621597c8b77401f4c2b2d67053ae0a9201524dd19c0a931a00e5a7f6dd01a0a92530a21e2cdedf51640d0780225475b0025e47b6118a56e1496a1f7401f2d9c56128dc0d0705491d02e52710a5240cca5c417c94a482e030ae332901471d3f))
(k 2 2 0x1d0d)))
(br 46
(br 170
(k 5 8 0x5a1fe80cb3a7aadcb8c21d1cc76462b8ac1a1995d8406a881aae3a13fe046f73b23973f)
(br 218
(k 6 8 0x7afed207bca020ec8c0091f183aa8be091544a1ed7f295e6f1eeb815030d050561ac0d6c9c5b8fc7)
(br 266
(k 6 8 0x3ac243eb4a49ba1e08d14f43f1ba7ec20140d1e1a9fade395a408182371938f41c018e9fdb9ba0b81d247e138fc3f8507ad8024fe4e06c60f2329)
(k 6 10 0x9a3e920c81cac9c63a88e20895f1caa667e06c929ea3880351ad1d03dd71ec3414aa7e3740d1e15c0933dd3fc70044d29cc83c4f54f0f45c57199f94ad87e03c0c5b3d2923))))
(br 170
(k 6 8 0x6c8550234804a40977401492923074ac51408680e0391cb47e2ce5c5220464244201f35010787b58f)
(br 98
(br 112
(k 3 4 0xa4830b4a55c2921)
(k 7 11 0x234072d2f052930a124be41dc591cb4740a4b77407852d2fe08cbc2d1d05491ef186f0a67f46bdd2f99180fdd2b052fe03403231d054900d1d2d0211d275b918c21d2b8b2cc762f0c2272315af99ed68062d08c5e6c25ba7c526173034e611b940c0508c0cec0d511d3f))
(br 66
(br 112
(k 6 9 0xb0ee31fa94290e210649c53660889e19b30b2c71927ac980f056396453525e643849094387e5e64ec761)
(br 132
(k 6 10 0x24ee17898cec8c27148ca5a15e241ba9288128d3b0a2895703b530c28128bab944577108cec14bd944113b651d)
(br 52
(k 6 10 0x23d402310b42d63c59798c8713d07ebcc2d1262cbcd4451144342b1937427490023257163a00edc21144149d945242187030996cb380f4905035f327134423b00a55275f33d23)
(k 6 11 0xb42d01c06936a032bf37cb89685be28182547f8d8ec421e15b89352474179934b713524b40115ecd1256019ac76463a3de3))))
(k 6 12 0x439e8ac9f43e985f56ec3a34562680c8cc48d11969791b0a0cee214ee968109483c14ce922b0a22f03231d09c2b004be50652138ad1a8e3296852148f67f7652d853f))))))
(k 0 0 0x0))))))
(br 170
(br 82
(br 76
(br 132
(k 6 12 0x6419ad15c570284c4419ad0a28e5ee1e2055de41303626ea3adfad42c00858bf0b1302ccc01577b144760c44c66160e1ed94510b0d)
(br 117
(k 7 11 0xfa25288ec0f1458a370fba69a8a221154ecac5120e0477a55451efc23a68510b33d34cf09df4673ea6b6a05813bd06d5c010ff85c08ae1291dbe16ea078bc44aa23e0cd4451210ed3fcaa1451451634d2d)
(br 111
(br 60
(k 6 9 0xc050640ccaf60486686010284252df2024ccae5115e6614570189a0329288320ac63d8e44740802bea365167)
(br 84
(k 5 8 0x1358c4d5d09ac60f2ebc87b090d9449c42a6808657b012ce852105)
(br 48
(k 6 11 0x3149b621b09b62308da3889316c42f8c890f50908f7e00c9f284d1341603622c42c1ea6217c48f95ff2a858dba8d21b008358aa042c0b014d51)
(k 6 10 0x1241ea1eea0626808e5030420a26809a8fb81e1ec14d43ac18a3de5619cd4568f7e2687b272083c4f502ba944b1238892707f1b94a23ee6a0cc84510b2bb5))))
(k 7 12 0x15c4d04c0f0901e121ac25047dc0d9d9588e15f2946fc04b2ceb2e0111c823ee0995da8093b0255cdf241853921e607744e8a2bb38653b632d031026714ab800b94776abf351323629008820a5a5b1302dabdf72d725ca058080fa1c12b7b19))))
(br 176
(br 111
(k 6 11 0x790f24f96be2adddc313a858c6653d8a113210f675708982666061203c4d022bb986bb7a4c4d948518858081fd48b695407b6eba05345b8ef3206348286b4da115)
(br 99
(k 7 12 0xd66d3c805342e0b462da6b0305d3cc240b0a82e0a7096c05150c65a76024b64c4c498095ba90604d266903024ec9a5a26adab8be0907b0399006caf21ee4c044c2a04813320244c2ac6708f6b61e0b0533)
(br 117
(k 6 12 0x245c2b1331d44d33510f36eae5a02dd46609946643f1df02e04c436e585aea5e069b71d47fc4c2a9699928b84c82999a49a86058030fb15ba886ae3685cde098143ec2d693301)
(br 132
(k 6 9 0x1e0b013d8339903c942e92b2800d9abb98b80589ba9022fceabfe9209db8932f705d9ab86d8504de41285544aeee0b3303)
(br 102
(br 210
(k 6 9 0x1d8b83e060180626ea029ff4172f723c0c1527aae908b62d8f82a5aae16eb40285472665a0a9d4756c96e2a423e5f61680919988055d015962a5a821121257031f97)
(k 6 10 0x2a4d5b2bcf2822d89eb1e8e098ffc568f012424d0842e5eedf5b6f0e43e1e0be026f5b0b63e1fce00c4c0127cb656e720ccb51c1304d3e4aa3ff15b78df1e5f95a9ea56b78024d395bdb))
(k 7 10 0x56640f05008bf0a8056dbcd9790040cdbd4ecbf650bd3f1451cb79b2f24a1e4b40fc47dd24391f896df81ee85d0e4249404af95414b32ddd40c2d8c9099785ed2dc015538479d98f176b182e9285525330fd16e4bb2048760a2ff81898f2550199db))))))
(br 156
(br 97
(k 6 11 0x34ea0fc579f486b868262ad6d0132a2f0be0c752890275288fc80f1a86a4f86304d43fdb40ff519798df80709c261a1f61d44c790193145a47c28835e73795adfefe6145261bc66d31b5)
(br 109
(k 7 13 0x9fe7ecf012a60247e66b3305c30240a0cc254ca33206ccca6516304b9e3f452d2443341968a9cfb52f0ff52223833c31147ee32e4cb879fb0804998c5451987f8251fba81c35cc98dc727072e00a251783b54f5)
(br 121
(k 6 11 0x482e07250241c8b81c9774795089582330140b82e08956c03136f1b3c235c28868c2da1e3603db56c243313d44c791cb9d921f8208a277517250fb036ebad84866d92593)
(k 7 12 0x6a9b042daa4aeba7525178832f60621fa0bc3c157a190bd441c1bd262632f60bc941287e8d85ea2ae012c22f5705ea1015104e3905e270fa1011dc5e26daa6061d4064a1545c1aae08a122f690d27f537d087e4a1e245b41aaa0c43c5e06a61284e0d097b65))))
(br 196
(br 56
(br 167
(k 6 10 0x1ac82085146b229f8b64d41110ad81fbb7f082f32fa9fe44c226a036ac37d490ad938e35af087e3c0ec4ccc1aa93f)
(k 7 10 0x1107d866f615c5c94170c8321a1087e660185c35ff43b4f31300c66210482e1b824784e3e17df9881203ab884212537c1207effa1fc7d8d8c45c4d143dafef41f99ec4bf04c347e36ae06b041713190fd))
(br 46
(br 84
(k 6 12 0x50681bc61788141ad204ad2bea353d826090500465050de71f885e2750995c0532934348e3e10d5c053d8489a1a72068aed28f3f)
(k 6 9 0x5706b0807351f99ae12cdce7ec20fc5ce6a0fb819098f4131970052f188e4613f7f90bc068fb988ff9db459ab8056d0900b52368fd5c0086e25521ac22eea4ea0d311f))
(br 66
(br 200
(k 6 10 0x7087e3e96c7fda49e707c7e7ee1fe4812650da3c924117457613f0fd6c94c907e761fa68883ce1f904fdc3fc95313)
(br 228
(k 6 8 0x253686d05e100a1a6d1f034267e028066702f0805af368f8267ec20847b09886bc157e3f5b)
(k 7 12 0x7e20131e3f920d57d409e2ef1f73142a09b20040ac2313524c1f6823e0ba07de019be614c27fce0c50a825780a6a024fff1e823e099fe4b68321736817053d8480e02b69081f7410f9c30a5b0de3)))
(k 6 8 0x152fe64715c0a3f6d1f1c22e249fc283ae78437e3e1ec7c1fbf1fa499a1f1f8ff89f251475b))))
(br 66
(br 216
(br 64
(k 6 10 0x6ddb0328b9283f4503130f27e0240c4a5a1080db4cedc7487dc092d171026b7976869f88020d1f80237a68bb92da72098061f6129d82a0d0fea372ffc307bed8156d8f47)
(br 68
(k 7 9 0x2e6b3300d92810b9087b6505ccc7b29816a453190905c133305c84008c848e109ed5fd0aa09330511f96db7f0821db04d3fc37807cebeb70935990cc263508401093f101f604eb9a8127e31e3f45)
(br 60
(br 185
(k 6 8 0x84b74e483368331ed7012660489dbf387913024cc73923c97dcd73fe9e42410e881519098f0067909af3f1)
(k 7 10 0x909a4223c6425440304a98120083212a61c82e18191b1a3ae555ba981a3d848280dc7e84a88123f92981709055fb6317c6eb706c570688545e4e70cedd5447c9857b1014eccc53190999))
(k 7 12 0x8e5ed787e44703b17fa3898cf6c7e3862dc7e47f9224d940987d908bfa454d1f07edfe0cedd2410aeaf40126b7cf1c1809450266499db04c42488642409dbd70133f73f1662102a32127ee3ee8e22accd15d098489ff8c849f883537598841ab684804ebb68fc4e71fba3f780ad8b6f48f8dfee3838f))))
(br 236
(k 7 12 0xb908c386bf6608aaab13990aebe5d05c7e368f89b3835171326a3f10f509a6ada621a28e7e36804ca3e0f8011f1b787a4e11347fbc04d551dc27ec20b8991f89a87a89ada62154040d6b066042eb6a6708085fff142157e8bb81a21ab351c8287e598847c210857f4ceb617ebfa67213151)
(br 200
(k 7 12 0x540557d5c420967009158f6302b7e1f8500ceb4ff2a8020d0c848f62e9f9bc274284ec65ecc8a87e8d82715088b64a09d781a1acdddd5a9fe12d582e01550b64e0d0c84a98217ff00596aa0684a882fb28081a7e1f8a87e32808987e5b254f5)
(br 204
(k 7 9 0x5d0991e13770be451347848c14f505c1a0627f9be9a0e1f60686601b18be1399773f04366042fff8aee05ccc1b5635810c7b25b514241422ab8342f31acdc9903e8bb9029a2286d759914c1aba190901)
(k 6 10 0x49be07491d6121272c121945df56dbc02a06122501c093fddd2d00a8184938331525491f806ab6fb7)))))
(br 56
(br 216
(br 185
(k 5 7 0x181c5b818b8995e0cc7974090b89998065d0980200d78063212ae0277eaf1721)
(br 167
(k 5 9 0x682e1205ee5da9b55fc286a395fb0091bf6d7cd417999ccc86aaf0befc131f0b)
(k 7 12 0xfea40c8fd7ea93fb99afd86b3203604b5090b0340d2fdf4ff32a2505c2d09331b102ba5f84902091b06d7b0a034ccb71a9885f0684954f237321fa18ccc1a0d5c2311f97b83b10b1843320b8f9076c631afda6576d44d10df81a171f4f5)))
(k 7 11 0xd1b2d0094545e20d0927491f02cfcb71d64f6a10c24ab7d5b6f0d37e68b646c558687e9141b06c3d8d87e8684d7d3097e660e1f62282e992643f5dc3b0b3f017eb6c8de1fa360259c5f134505cd69ea0205e3ec1905ca82401ef8ec2e5d08a2e1266228164507212acab991ad8c750b0d0535))
(br 48
(k 5 6 0x2d6339c7ef323f20e47e386034e47e27ef5e1d41c476d8f)
(br 60
(br 207
(k 5 8 0x90f73323c1ee6a47a380d07bb64cc069982e1914c3404e43f065de3f28e7ee3c8e40d357f9)
(k 7 11 0x72470e5fe407b9fb812311b024d604af9431e6a67e22e809158f0087604abb346cb7004dcb77d532dc15e13ca88660a0a8fca6055fb632bc048c9c81f623c14d79cff20f2331e3f02a32dd0247903af3f73f145))
(k 5 9 0x3311ee373179ae471ac8a5f5bb981ee5fce034be3f0131fd0f7b7e7316d)))))))))
(br 94
(br 112
(br 66
(br 99
(k 6 10 0x2694c24410313570d186283220eccc5b570d48212299525309e30ed1f357ce12089c5404b868c1d99827344517cd4910f04c87c321d160c870258c8745314105)
(k 6 11 0x18238c0804305f4a66a01a0f799a1da0998eac5204dd5c3cac4ea3be58181ae8c880c3838293d854beae0625facf410ba82294f5334f))
(k 3 3 0x750d61c295b))
(br 182
(br 96
(k 7 12 0xc50f81802a6c21bc3e0617a9988027b1d05e3b0f0ecf75a048f85e87311f7002ad0f8e80d8593c0c0e5331e314c025490f010309152dfe54879d829838097e6805064241f870307b37d878240c028bdc3caa0e772e4396e5e438886b13e0612922fcdbf)
(br 156
(k 6 8 0x33d5a00a7a81f935439881f7071d00313170c2ea9e3c90e160e3e1291c2787a8868f86b604c32062f10015f0b10efeab30307bf)
(br 116
(k 6 8 0x571f71d350332c0271bf04c3edfaa4941f0be24e62a2e1a800879acb8010b078250f4903c0999c0c37010b351f07)
(k 7 11 0x5b4711c7defc74b70175b136f05c0c8e818491d0747970fbda350e4095fd487da355f05b2547335d0aa689745b3f12517134642406474010ead875171f0f50d4b65e345f47f95347130f))))
(br 62
(br 232
(k 7 10 0xa32071d0120a6a27a80e3a561a85e577e0031713750062e349841d5c7c35dd70d7e1941587260ac52ae33192522bc3435b1ec0909818bc4c954a042f83c7206561d40ca403c14f206c1130723)
(k 7 11 0x2f89829a8e71317a083f61f1d45e5f727a86e0c8c6f23948521f953270cb708e04050141cec791700199411c20646120029eabfa014cd8cac008c81dda1196cb73ce4cc823c963290a4071284ab61fa4d490ec32208a5d401090ec8f8c5b0373e060981b031d074797))
(k 7 11 0x1587b792908f8d0e0558c9e0c85c23e343808d8151718cce3df1a1c0413dbe6640b998ed8cce0b2608c7c488ac64b7231d030553b2302b511d3303e261c80c38390e4f504ff3083c38fe18871f95))))
(br 58
(br 214
(br 112
(k 7 12 0x12212488fba08785208412832fc2011cf7056ba08fcd4e61a83c5214969783e0f9041f1f71fc184505871261f9993f65f84438da387e025f46c093d8fd14013a8841287050f0fc6f410242a1082f094da85a3f61)
(br 132
(k 7 11 0x5f8626a5f8d48e4fd970632e40b846b06826e9041df3bd80b811d9a91c740bdaafcc2008e878e6e10e2b5398755c971cb84ce0c02efdc43a1e520e1b35bbb899c4610e858750b60805cc341a60cd4721d8dee0b610f2b)
(br 102
(k 7 12 0x851dc66632e8715ee82531006b5411061420db98cb88e39189587b90a311437e1f24b857fc0ac6a7f262159787c27e87d9bc2b1aa14fe42b2fbf051c8411f0137e1f248d925e853d0e824bf0c293e02908a4be7f4158661585df86f50b10a09881dc7ccf93fb2e185dd0f)
(k 5 7 0x126a2b07bafc1c80a6b063e1483515b08f83a61addb))))
(br 226
(br 182
(br 208
(k 5 8 0x5fc1885bf5a8a23a659a42f3df0557639aac3a9f2fa59499f)
(br 200
(k 7 11 0x2ac397e0c8bc741d1fed1841e035d474fc5d17476155ff4909412560a82b3e0aa48fc4f92b0ea431d0964c7643827fbaae8e8a8d87e92e5f80687e86574742e8e8ff68155d49094ad4485002565e01612012b6153)
(k 7 11 0x178216d590244f1307a91e04f7b6be8050de60afa592f34412afd84564fe5245f83fdf40ed58847d0b491f0229247b69f8da1845c024c84afd86f5d116533da0f77fd1641ee0cc2c1d3bed7d2b0f)))
(br 112
(br 200
(k 5 8 0xa504072d3ac3f0a87e4a4cb65d6361fa208fca6d43f61)
(k 7 12 0x244f907dafb68052443ed7c6d2d2f1ae823f003828c96da9223f619718407d8fd1409e3164599f2fb58316a0e4f11402da81f6dabe825a8fc3818b6ad50418b6822813c7073e87b5356f1a22f84a081ac133e0a825e0178884ce7e14931f6d00eb23511436cf82a09783f0f6a610f))
(br 132
(k 6 11 0x1f62f06926c93e041c43f4cc9f32075cc133b0beaf0fd1dbb83b1d710746d312983a81804491d131bdcad142cd42fbad2ec28e1d81a16bf02c6c888660e7b3b1d08a5f3b610f)
(k 7 12 0xde358320c7c0f01f605833501e3a560be0efc00a6b06c23f5f9a12e6bba25c56664ba782f35238084ba0db91c943dc5a8f93e058f8cb9fdd0d113425de7efe14c10086a15ac8095f3fa82c42821a99a2c9fc95c788297886091a812561ca0d0b050ac4d4125dd310f6d))))
(br 250
(br 66
(k 6 12 0x23c775119e1f208435de4c5be081e9a66369251e2b015af3537c3da807498490af8c1c1aa26280547d9beebfc6c0324cec7dc01ad19271f8e9de2d43a3c0f3f61)
(k 7 12 0xfc78b585309f8790e2b2703a390763a1e7e0a23e3f02aecd41d00b1f61064a23b1d4927cbc3c4f01c9e38a8464040c40a26058a9a86c380483c5a8735610120c9d9a8e80e4f2f2b27a304e296f0ac52368fc2b404776c2b0ad44a64ebfebb394fb))
(br 218
(k 7 11 0x7e6a0fcb404b798df84e5e35c9cdec204212620ac096d31bf0bf1cb6958560ac9efcd4bc13df8163e068acfd843c351847c054d49efc1a83eca2de645398706f0bf5cac6d13c39c91d3ec5986a0f7214621eda3fbf07d1e23837b9d87ab9fb080e0d0d4643ee09c66b40f3f1d97)
(br 222
(k 5 11 0x63330dd641eede2f3091e471cc38e62f290748e15b7a7d83f350fefcc21d97)
(k 7 12 0x2bd0e2bc765c2f4395e3a8e38456624725c8ac22f57870b383e237e0fd840882894765d243c0546c170e970b4bce65fe04c6b8a87e9445629473791e17b68788e1a979841a98b688e7e02baedf350c24e8f47871bca418df82b1cb680915b6df978b21f56a3c2b3f610f7f310e29474fb7f9))))))
(br 214
(br 34
(br 112
(k 6 9 0x1785a00a12320d5c20a3fa997610840191c6b3ca08c848028c848780e7121884125203e1e10d14d414071587b5)
(br 132
(k 7 11 0x5f8023a4a15015036900c048c5fc29cc5bc08f675f0864ec8c7b01ff0b2b819c604759f5ecec744c0def2e76460260fb77184ec8c3d40b35a0489389975c813587c8521b3b1d2b0060b30c2902511d06ae101730d)
(k 5 7 0x4603dd0672561184a15c929691840f7b503ac203a9894b409018a403b72313)))
(br 74
(br 132
(k 7 11 0x8225e143c4b879cdd44620a5c740f0c4757c403c0c8c3b918fc8078191cb87a806010e80225c3d40c8c0f2d81d03971cdfcc1b20226250177d6915c95f108cb60796e5c3d4cca404a66c21ea078e80f3087a81e5fd1d3b09fc91d0b2b)
(k 6 8 0x2088c0ba096e46260941fa363c8d45b39050254cac02adb24a439006462b0f72d81fead006824b82c28781e851c81f985415f16d))
(br 90
(k 5 7 0xac3a87988158798978ddd114c28b6afcd03fa69148780f291d3f)
(br 46
(br 112
(k 5 8 0xa20f9754880e2108704cc11414640957f51c19294f504cfd6c530a8120a3f61)
(br 132
(k 6 9 0x6903a71550060b421e074cc771e6048c287848c2e7671130e5708261e064674806010f1d2d94801ed318e46a1bdcec3309594a13b610a27f23a5b0f2b)
(k 6 10 0x9b0803230f72d80f72104a1ee0af0841050f030460607b9089a05ea6ac421f2134a322ca056a405055049eb820aa69d20fb1e6dc34ccc403d3415028de68e9b31f616d)))
(br 132
(k 6 10 0x5a96c5159a2433f08ac5276461995206dc406ae0d99898f6030d0ae1eb70a20b7409a0b77a4517496d1c13194bdcd4515681b7528b886b2b3b0f1d)
(k 6 9 0x650bfa02b3ad803abf4d78e8231316ca40e8c88cac3b38472ce1db189ea149cad8720c806462fecfa9fb96c776eb422433210e49ea76461998d69c20f707c210d0f856d))))))
(br 46
(br 226
(br 66
(br 84
(k 6 9 0x37279b232a6078a68ee24e020530519cd11c05279aa7ac78bfa28b39c6df045442e1e1b2e20211353f)
(br 76
(k 6 9 0xbc41a061a83ba41ad75a211be87846de056fea01191543e0e8e4e3b8a28e749a846750024a11510f3f)
(br 96
(k 6 8 0x52de006da1d9fa0db9b2d118adafa208fddc3d84831076d208fccc7b208aa58829ef346f73f3b0f)
(br 80
(k 6 10 0x239fe9663e23876b3e90ed661e0d48e5a1faf03e14d94ac3c00a98760d1b473793e685a0083ec07dc8e887fa54812339a0a6b1e00eccee548cd1c0ef46a401df43f4c15fbb30f3f)
(k 6 9 0x1043c142b2701f2ea26bba883f0ab049aee2e9d40b8d8433e7aec12687cd482a0b80c147e00edf04371081c34254d33)))))
(k 6 11 0x7352396e1d87918470785fdb3e2b0a2e31441c747c0ca3968de004ffba2017b5f42ee6874ec3c8c9c0c96c78a9611447406f72b613b0f233f))
(br 132
(k 7 10 0xf174081ec2208fc80a646761e47610eca21d946cc768c4c803b73b0ee663a823b9ac5306cbdcecc2358eccb411d1ac2e3f95b0f05401a980636c20ac2aa23a8f2e0e8820f11c4c5b29330cc252f802d681773983f23918cfc4030f3b231ff)
(br 112
(k 4 5 0xfc82f2da31346f22a7a8a9a36197)
(br 66
(k 6 9 0xa65629b08749a15875c417389344f11928d8a90c9d8cc0a93d4ec8c1b3e81e471f71d070ef123300d490f0365149471d05fe2b709f895a1d2b4511d1f0f2303)
(k 7 12 0x1f05d52332b01e471f6103ec22b1f90651f11e1ca92b56b082b87169781451c1e923e4496b8c2b11c47ad2d1903dc60e3a17cc74084243dc5fe62218842f248927e204c3d7cc0eb4310760e011de323a3)))))
(br 226
(br 34
(br 132
(k 6 9 0x7abc29ccd713c4f41b708ae51d350163a8f0205a7342daab83657032f6263a03a921e46761c50b7e12da81e460d51)
(br 112
(k 6 10 0x12610e0a326a394648e5b2e04d35238c848854701909939f012325aae238425e1e2932c027127841114d53fc1f0f0787b5)
(br 182
(br 200
(k 6 8 0x10e12f7f0a14434745fc28bc06a88ecff68066fc38df0d0c8e825d117d47c3d240935c044a0fd0bd4c014f52b)
(br 196
(k 6 9 0x8a0602460080e21826fc4f0ee9cf8cd0123ed1f4470e5a984511d01c85bf698b27f25e5a984511d1f0442e9f4447d27ca2828948c1797e90c091787c83a9704c3645b53b2b49)
(k 6 9 0x4957c38742f17f9be924608eb423559696a2f2ff2b10604ee9682f830ea48bb128491dbe492e439be5921df5267c2f9d874cd73236f)))
(k 6 9 0x191d01cc32e1a8ad8b6a0640c2f072d0a629e48a61e0fb1b3920bc8c3c17141a968aa4706d2308e623530b6ac1f617db26a1520e5e1e0a251b))))
(k 7 12 0x56024060ff10c133e1e1496b68561581221824c67c4fe9a4879387e1f53c0bb74037d37afb8ba12da3f9f0b63767c3db47e530a21c0f8389aef19490f378ba0af6924362d8ad451c0b1580fde2d0a4ef51473f1d))
(br 112
(k 5 9 0x1f83d1d0f2e0325a7e20483f42104a7aa393f4471787881cb108d61252062822d1987b5)
(br 132
(k 6 10 0xb610810aa8bb82c28e286cc271cb9d918166103c0f5a948b55e142902907f818ff91b986b00dae3bc92904c018994726dc3db58921ff3b0f04c02e04a4a202008c27d031b471d)
(br 196
(k 6 9 0xc21ed250e460ac08c38fb0d58874f069857f0a3583e2b6ff1bed50e47344262b01c763d8ed3e4d60a923a2fc260508a496a560d3490301232f)
(k 6 10 0x5ba4a38be61f89f40203a0651024edbf8dbfc8c7d07d802a22ff3785135a4a3c380597eb43dc2f2ff05ebe6720182f3b0eaf89eaf2128c61fa4f5d7472b))))))))))
(br 210
(br 82
(br 184
(br 126
(k 6 8 0x4886508fc24230202c244c0b508350b1ec2a86f222da440a284e840b373f670f6862e8430b373d84869451e5025d291725)
(br 76
(br 60
(k 6 10 0xdafd91406b78d68d2036044517054d5745205c4c13814179052a1751d5ec323d8843433204fc8619928b848a2288682fbbb0980d694319ab)
(k 6 9 0x66923c8264e6a025165f61993f2268e7e05d242ea043ee066a04ca413473f97102130304c824a2b816260e048039293cc0c7317133f06c0769194e60b130d1f))
(br 66
(br 161
(k 6 10 0x4f50f9d556651704e2a60838948422126911f279b68ea32039663fd0c505b43fd208caf8ca0fd0d8caa6208ae3e521a428c57a1e5147585573f03)
(k 6 10 0x3f5670061a2055c1b06d204812ce25054120186b483f60b3aec3c1915c340d036c4ea0e3f12c79803aa403195745084dc21c1c31b092411b9284a3f670092d668092d4103bb33))
(br 56
(br 48
(k 5 7 0x4e2a1745c0e763601d5c170486b4814ba8160e0601c2aae751705c0b090d13)
(br 78
(k 6 8 0xb84a265047e7057401864030d0913d40d5d148b8982e0485d8c0f03c242e1ace04ebc2b819f8061fbec7d8de24aab81)
(k 7 13 0x343b37035a4129ba083c1d40c2e2601c09480e0d099093f0f706e4a9ee036dd0d791a40d813d0531293ddb62a4086ee9c81a37012ae0d693f3f503f2ba06c3dc2e9faafd9428a26825087d0307e12bf6025d4097b451301c7b1725292d)))
(br 176
(k 7 10 0x6aec0c848751745012eb8a048f22e0485cfcc7c213a8ff8411f15c572139812ca5a1d40c75afb1ee3ecff0c4c409e45e2b9d40d7b0348424b5bc4064da06120368184968fdbc60433250923e1d47fcfce6509e53d43f1dc25091d43e55ac61d40c790d1b43212bf6025d40933452d132fb)
(k 3 3 0x9ad4131f))))))
(br 176
(br 199
(br 151
(k 7 11 0x331dbd8a61f98b22060f93d485b4d90cc33d914f142517d4dd5fc29e29d414815d1717c7909ac60981cc853733f1c50e66d0302607d60980fb8531bf8dcde4eea205b4a629a6ae868069fc269ada0999845015319)
(br 200
(k 7 12 0x17ff004bc3d808843d7586a6c087a2f0444a7b3ff8f6430fd79007168f0b467865fd11af6c69a1153e43f7f9178416f107d83a0fb7f94de70bf6995f042f68a089ede419e181ac69a2faf03ab62d874fc3dfc7b26974020c8fd4f61d56c3a7e135b477750d0313)
(br 207
(k 6 8 0x1a3329922da2454c2f7b7f03cbe0bc145c030bbd9286d0307b0d03811286d650329eaea7b7f4d04d7b751ec4c2f5301)
(k 6 10 0x32f006269a4504c4bd614cf60513fcf31fa4a2e008f401453aceb1eafd91a01ed22bff8ff2e707fdceffe0f6fe427546d79784209818035fb114ff1ec26210f4018508f12d3d630d4d81))))
(br 164
(k 6 11 0x1a22ff37a7f81b68453d0320d3d0302c083304db41319204340e641907d5f26f565b68484d0cc0c6408e583d99010706f14d2d289b4121ad23682f993d0064d991b41f605095b0f)
(br 189
(br 196
(k 6 10 0xe83a7b5b1e82e0394eb4ae8d049fbf8021ecfc215b090500a1936ad8f46d0f675035b05c0601bfc8165b1ff1d3f13)
(br 187
(k 6 10 0x985c27ea2f0c030c85d8c01b68642c01cb97f46d630142ebc6303ec2dbc240fb3d9746e01b3c45626006ca2603f58dfebc1589b7a387b17f87e8dc008b8178fd01d785b176f1399)
(k 7 10 0x1d32018fc248fd06c27ce2ff1701cdd45c24fc010b6da17098102e9fe1085b991709056f0f62b2b818da250921532530747d6f17b7f006164ff0ea0619bd84898011ff005fd419bd8482af82f26b79851004642f1a57810070c80858bc9b3200a2a25170969)))
(br 219
(br 196
(k 6 9 0x7469f8f63f103574178d5b264f5fc369f8a1092349422b64c9e828070e9f82e1f065ed6c0667e5bcc01993d13)
(br 187
(k 5 8 0xf61f6d109238150c8491c2c1723a28fe13026cb6f2599)
(br 175
(k 5 7 0xed3fc01056160702058bc2f1e80cc9324ca7f8ca57194ccbc5c1902a39991709)
(k 7 11 0x1f60ba64f40a8ffac1ff59f881509cb6f05304db53fdbcc3d07e2fe01af1fd3fc00b68591a070ff97cc9b699005a35e1b4042c00b46bcbc02b7aa7fc080d3687b0fb65cc8261ec4ccca67e38a36834991715344665319095f))))
(br 209
(br 196
(k 6 11 0x1f61d2484a0640ebd1e6d5b2457a068240c098f3f264f5fc0900684092508828369ffe85e46d3d13)
(br 187
(k 6 9 0x1339e20ae58b83da19380c115d02c589a10c5484630d0048a9900e5d5c1557804192eb2898bf60b056d0be0e3d9740701471b4242e01e6447ecc8b979932172ff25)
(br 175
(k 6 10 0x5f9d1605d797c8b3904d8104afd886190b22b7a8221312811d105650bc128101f71a4a13828ac044598c190b81cb)
(k 7 11 0x7f2ea042eb68488a2e07e85c1705c070202408140d2185dfdf4053fa98430100434cb090f43207dd7b84209997f024140fb136d0ec3d8090c2eea21c68ea0bc68560bba82f1affe5e0b0da177509255f))))
(br 234
(k 6 10 0x541f604e674415055165e62ffeb00e9ea8a3907d138fd088411fabd1e844f713dc3fc05179abd24033f01f6ee05cfdc95062c210195bc95e07d8c43bda0ff9b404a2ad474838f3f0f)
(br 229
(k 7 13 0x132811b424150065aea5140a64152f5d532035bc605ffc6d2f08657298181af612be27f8bc4697cc81a48c6c081906a684b480e5d03f66401368bc4d04c04f75e8e0682a5d6d0c84bc8af288be640cad8fc241d006328d5b00e1ff1d3f470f)
(k 7 11 0x2185d0a0250c2e8a99015cb3da38240fb03ed1c7d1ec3ee3c58c0bde8f64ff031798f63db2d7a287222ebc5fe1fb32f20989ac601c6f5151745690740fb1881a3bda1c82ef604c5c144d0d5b00c22a3b7d8db5a099ec24fc993d0f))))))))
(br 182
(br 156
(br 167
(k 6 10 0x1605a88bf7c32d6842f232978b821365ee2c7b1b3264f92135090064265e2c923a4f502517092d0725ab52f3b)
(k 7 12 0x4c4a0ea3b17251bdc860ebe0175ebed70f65312d582f7c43128f616121941fa457b039785e2766e35dbe020654c6e12248be931d8f9bf16179c979d08a20980e4a2e03202a6120945c5e2058c86f76f5073b69))
(br 76
(br 60
(k 7 9 0x5b0fd42410d347ea12923caacab269d81a170157d47b26c6849a805469fe87fadfe72269961a01cec25175d06a7f26f9fd8255d1ec14ff405af098b0dc0d26851d73fd5d1746bae86ee38d2f97f947)
(k 7 9 0x1faa48373fd4711c492f31f7009051faa491c19848925e63ef2e4580257d45dbfcd405b386e6a8e2881c2e2885c5105839fa8058b14417771a923e09424f6199ec647b00a12061a0982a8625348de4905175b))
(br 126
(br 234
(k 6 10 0xfee2c8e6f91d175e1be4b4b60166e8e3e7fa0ff4b4e434b7d24498b025be8b23d78e42981b0a990240dc26c5358cb4395b0b492471f3fd2fb)
(br 250
(k 6 10 0x6e9be02b49fd813765a5dad879051d81d828b845371e415ec02bc90849a95e493784d0493fcf25b169f60f2c62e8162c5f6fdd9696cff4df0b65a1ee6fa49da012af5fb69498b1f)
(br 266
(k 7 11 0x13fcf23b12453109a465109520b7b0509af014267a174af0258c14b62c35cd204d796c5a7d8df3fb0df2d3fb8b1e8d11a5f42451df1e8df7d124262ebc7c63098120b05024255d07f65a0b163d1be923d0923fb5fb2dbb3fd)
(k 7 12 0x17611d6c029d85c22cecf60a26a18496e682d090377c7a508fd4057d8b238f826969d8e4bfc5f05c541fa5327d8e5bc779cd0a3e11d0c090b94c940ab62ed4c8b0288ebf70a01fa514d3d8491d8c47992d3fd))))
(br 56
(k 5 7 0xa92b63b80a5e7a0485c33b7fabc7c7a036122fb37c69172ff6ff393f5)
(br 206
(k 6 11 0x24096f307e88a238d57c47d70a7ae0e56c6abe120275d349fe024d417459fc89f28ef2ba108ce1a37ddc9aea339d8130359cd44f5299c849b8150989abeae268681a0089594768f0969)
(k 7 10 0xda3fde850dd5e2eaed3457134353fc34c58ca014cca63376125a27f88e12012ba8e7fab60ba2e9fc25ba5a02509695ff498b37c0187e226ef8c8496dd9798dfaf0ff43e9217406535a425ba5a048125fb696ba4c5826ef8998c056d3d8f3))))))
(br 164
(k 7 11 0x102826fa10ff49a8d47bac45a09be877c0516c343a11414df1ad217dfd4268ec1cdc1fe80e1f535f3f50dc03a280b32be2657cc5042d8ffc69e8412d0e9ba1ff8d3905f1f0be62832e2d8748b37cbe823d0420ab71a3fe2f0f)
(k 6 10 0x3f48b67a134842075d07b5e812ffacf423ca2d741769450b63fe3c8ff413fe2cfddbfc4ff3c8bcd04b45e0a02f65530106402ef8586acaf6218140e0d2137)))))
(br 74
(br 94
(br 176
(br 132
(k 6 7 0x9050acd92381004dea3b82dd44c7f098263b99888385b8eba84a13330d975130ea4a0212e2128ac150f22a0a6622436dea628083a73751317)
(k 6 9 0x1de32304c2217118f8310393e7c1d2b0ac1102c042f0e3e089349f070091c580107188016685e1c7c02838a60202ce706409880a2ffe303233d))
(k 7 9 0x5f21a40c7c170160a067a8b0743e118245d0f8b00e17c5c7e1c184a6162638c0d7c8cf6ec1b9f8409f848310e9f89a08ba0f8f47e261e03dc4c0741d762c33a057c01d08069ee267e026bb035f3d23b7))
(br 214
(br 22
(k 7 13 0x267a007a1213d0fbb0241d131b83c1f874240900c6c4c8edc038285b331e67c540b1e4140527e45cd0420cf8bfce55e2282d8a9988a0b73017b2753885c0e3b3f2075d403cb13c066404a02ea126c8ea2636bf99c29f806012d815210da0e1533ad0540191046d27903733d29)
(k 7 10 0x3702d68fc07b69961319f35a1e7b765d86dbb210068a1fb38480381368da3f091307b1a096908cf66d1e9bdb8823c828e60251fa7673e902f7f2b1658e2025ee498854bb6848ac448e91819f86f12118a1c48c6806465e1a5ffc696d733d29))
(br 176
(k 7 11 0x13e06594765a2cc54169f02e1e142d0b5cebc10ac58c8a1187f8650d82a1e1463055148d4380519095fb27dafda46807018749ad0240787c38b0051a0764ce2128b848810339919f8133788c4846d87002465e0d217020b9089fc387733d)
(k 6 10 0x460f1421f16468dc609d878058746b491a05c38bce6be7a085411504cb81fe46049a4468aaec583709012620fd2991c4cfc730986e428d3db7))))
(br 94
(k 6 11 0x752f90128e4e0a41e7fc742927d524f850575a15835e32719006522840c09270037ee0240e3f73e04f194ba9f8ecb804812f67e52048f6522b1c87b191d275b)
(br 34
(br 214
(k 5 7 0x11e1e3d07a5f76e23cb50a1fe25663a1cd5a0c81c3b7b1d3f2f329)
(br 226
(k 6 11 0x84a4297304e479f23ed4292d85102890d0a56e4611846a24e289f8e81f4457f698b378df4916dd9385d12c589c7f6e658763a0b72308ad2b72d1dad8b4783a2d3f292f3)
(k 6 8 0x1787a0fbb11f0a118e9028f0c65a1d3f2f3024e60841aa96d85c3291b408c5b023a7e08c74da3d2fb0db0a83c3b7)))
(k 6 9 0x3d2f294f72dc42b7c939fe8df3d42a082dc08b612520edb876e34283ab65f65f20a56e8b1d4f111e1e3d1850a0fc8c76dc07e1e10a2d6ad8416d8500e012316cad9ff3f1d291fb)))))
(br 218
(br 98
(br 180
(k 7 12 0x83042da23969588d84838f3989f3f500b0d10b687c280d6120c285f4ee5c5b2a7312e23ad42b68455503c141d828f2df19555144c0d8158654e67a2a93e850f076121fe3cbc78fd89741092c75680f0b2e5b0fbd)
(br 174
(k 7 11 0x1f87eba8a0d17e7a43061f8e84215401bfaf9e9780337d68e91842169ac745e560d87f011fd02068a1243a4e1f9b4d413fc9a8a6a628749d5d742704e3613a8af8da8b04e9aa23d82e5868451e89c93075478e5c270d2780296cbb690916272b95)
(br 182
(br 94
(k 4 5 0x25cb62d9163d97e70fc135b0f)
(br 58
(br 226
(k 6 10 0x369f85e56154090e8057d8d3fb1586b5d1fc27762cb43fef95fae0884fbdc681df43c00b2e2c1e9931c7f8b07e8b48d78b07aea481a13184da2d178285a2f553d)
(br 262
(k 6 9 0x1ea497e3f1a8364b829c9680981404f4bc2d248e4de19cecd66a1c8d4debea3a0e8bc7f098a17b05490f12edfe0760af6920ec1584006844ae25a10942078e415ec0e4f2f2b)
(k 7 11 0x1d9fdafc7e5b16145acd41ec14b4de3c816d26a04b7c726f1a4d57d4743c99c4d27c82ace1369353f50143f91d0ec4930c79f8de66b350f1c63a2f0a25a2f710ce12420e4249701cb474c22f3b2b)))
(br 226
(k 6 11 0x5b071e01a133e2b08476475ac2004ac029e919780f9f8501a46068acb47456916c7731cd6c0f85490578e5e178fc3b03d05832f0ac748e8c2b118744985bf5f1)
(k 6 8 0x1596a141d19c8c56760b47409979185e573208cb41c968e83a2fdd077b4240f0f4850f57155ec0f15c583d8e9581a1e0a0e83a1a23516b))))
(k 5 8 0x53d2f0e805710e8013d369786d2f002e25a5e72ac739))))
(br 180
(k 7 11 0x1e85ada560f03ecde3f00a413591d3eda1f0a078a30f36c28fd8049598892c21f8acb413c68ad3ec19968fc09bde1f0a1998b6cb81e1be020b8d079f8260507806567a3f72a20d04315180903e68fe5c3c0fba87e270913475036b23bd)
(br 174
(k 7 12 0x5f350bcacda24862db2e01ee5b0302b6815a2b6b784d5799692d687215b42d0c5b42d1d1acda572a08c565a490ccfb0ebe208d7dbc9c4505e4e0a872541f2113fa90ed21b20a4287d7cb05f17f40978da83955f3de7)
(br 182
(br 94
(br 116
(br 12
(k 5 8 0x45aab1c1b48944bc3577071103cba00b3836451303)
(k 7 11 0x9546b9550c3ec170393ee9911305c0e2ac89ac171a41d0cc49f0d8d6631639542ae3100c0e08a18d87e8011b0f79407d701c2eaa5d01c2303a1451dd6205c7c6c0d8fb083e3a548bad700795420e62be2518076131d464583b105c171f1f41f61317c3d430fd05c0307a3831bc3))
(k 6 9 0x12624904cdf06178e83d1a9741713049787b0501575243c20dd5ac7d248e424008f68d06cd2f23))
(br 58
(br 226
(k 7 11 0x6e9bad727c9acd204411af5094231a0afa27caea48d26d1f867d9a5fd7d4acd91b4d26bd1dd0877d696b8fa5d6b498b3b43fd96f17c9a7107153d113087992cc4d7c2d15551b4330191a225e2d053d)
(br 262
(br 66
(k 4 5 0xa23a2d1dc4f218703ae24f3f)
(k 7 12 0x6a49188b4029e9787e025852435014f4bc3c14c26d78a00dde5f660d4fa1e125618832090350c6c1310cc51601a285877431bc2b622e954551787d0c26362198e68c2025842cee1c97af887d154f6bc7de1c6bc59bc6f2fa8e8498b2bcf61c6f53e80a3fdd72b4fb))
(br 66
(k 4 6 0x511d168773513c861c7e2690a31216d)
(k 7 11 0x2f248fc369a90a108890a8367490f03e41f0b11feb11f026060b0d124057c40261a6a063ee778b5b61c0b37dc40995dc4423685b38050b10af80a0daa6055f350962c0cac178247d6b2b0cebfe0ada5461c1adc4931a115f431cb8721cd657166f4fb))))
(br 34
(br 226
(k 6 12 0xaa2b1780a868862c1f0a27d0e0ac850e233108cb4bc24c583e141ad5e3f9490f1ac6b4943c58e8fb8075f0995400918283f96e9887a1405868ac01868d934757c41d3f)
(k 6 10 0x1f25ad66d0780b59b487aab0e8522c268127f22b1f7350550d1b0fa0986818fbc38e83d0f0f42a8dc7f8743d318703e4310393c0cac1d08c3c0198c384f032b1f700e572b6d2f))
(k 6 9 0x1f4fe43c6b01cd6691ae0afa5d4901da268898beaa629afa20091829e9785d02e0afa9200afa93166f1d))))
(k 6 13 0x6919ad27a28cb5b43a3f61c4b46d2f0772108efa16be69378ff53ed2e1f9798338d94436b380c16845302c15ac7ee540fd807bd97cdc7)))))
(br 98
(br 226
(br 182
(br 94
(k 5 7 0x17cba8e81e0784ab50a005ec2a9f83856323b2e148132e7b07547191d5b)
(br 22
(br 200
(k 6 12 0x8503b2a0e9fcf82b6142e987a2b02bef004923d15cfca80fa65e008139f49853ac671b809243d80944fc6f36b833858097cbbcac76fc04bd84f43210f602e205e23aba29035b)
(br 88
(k 5 8 0x8dd62b2d8054900a9fd6231596c3c00636541588447a60040e660395bf3d)
(k 7 12 0x4cad9485104809f5bc11edb762f8c6e847dade3d1f917407452dc5406b4a683d078280f05134166eebbe3090a7f15b08a26bb196438e7d6f2162c252680a261e126988cec0f03cbf8bb10947a0f050544a11516b49)))
(br 82
(k 7 11 0x612b6d20c7a1ec1a16212bb507f63d95c58f4399069a1a0fb1a2b8b2f300641a68682b8b2f39fda309bd60395c630dcf33ac24beb457ec45eeccc68acff435ab4aa03835362c5501aaa2eb7d25351c74b47197c8f604c2a1a078e034be40697def84aa200ca28e04c5e20d030f6b1d5b)
(br 58
(br 60
(k 7 14 0xb20487e822a22ca2db81a5206aed2400b8958710d0481a521adc4771a1d9ac0dad1d07f4d1d9b6640ac6b5861a309dd0044a6fbf84a4cefb8861a309490f63b30849f825712b8b1240a456e23ef7e06954e910e8e3419ad718e801824ed3fcaa7e8e4b85e5203808260cc54320d294d3d)
(br 192
(k 5 7 0x39b4133f5f9de6b1d87e55476106d7f4d0130294b6818078d012f)
(br 156
(k 4 6 0x2480e28cfafd1c38809783bad61)
(br 132
(k 5 7 0xf23f7a0e5c05a3831f1c49d8e8121ffc58121e4761)
(k 7 13 0xbf418477f501cda6147e5cb86d2913d1a4289a5eda1e0e90adade46a1485bf25d1a3a8e134f61312ebb7c46eb91bbf76148fe62c1ff44dcbf1d475743f9f4df7d1c2ff89aec0a04875f4b2de045643a2c928bf2922898076f36b824097b050f499f)))))
(br 250
(k 7 11 0x7d5f0a77fb4eb65b477430b68fc1d1f634553f11968dfad2b0b7992d2dc856dd1dd3441f5af446bcb691f6dc3582aef7d262c36e585ff49df046766d7d6f02b61ad428be290999ceb050dbba462b2f04db113595fc2f02426454f932d7fc4cbdb5828a4851ac74133f5d490f)
(k 7 11 0x8ed31f70262504a48063b80ec73e5222ca412825243c7de1400dacb42f0f09a032d471f8e85f8fba0c0f178ca2f746a385e0bdb58c6d28da8da8d1b499f850ad7e174928e2f9f1d9fb00694b9da808545267c5b0a1fd48c230342d0fdb103c15ac168695a2d23511d2fb))))))
(br 174
(br 58
(k 6 9 0x12e1e87a325b5a117962887ea8aba3af1cb81b96ab984663c1d1023b9749169f842ad084aa06ccd357e5a1e80a1e0cc0c7f079094842565e0ffc5b2e00c1a5214b7821050f9f856d)
(k 6 11 0x14486cc3f078f4ec8eb45e1248c1d91846927e3a0218917cfb6c284f94c2df856918e83b1f8e91f0a926d2143f1d2d2fb))
(br 206
(br 176
(br 192
(k 5 7 0x17dbf882d7f117d18156927c802aa3f8bfa7b8f63f8a04777f033f)
(br 132
(k 6 9 0x232d86cf68ecb8a317d88a9fe5afe2062b524be20ed18b60b1032fb753653fcb5fc5ec0340dbd47f7b07)
(k 7 9 0x1230041b2a0368c639ffa48ac1290206011d238b0ac6e8043499248ac1cb44cb580401195b7f1174fe2e84d7f07252549f851196c6f532968181605838be05ef8680b680b55c4346c7498f)))
(k 6 10 0x16cbc4fb1a416a8af9fe9e83a3f103164f73691601895fc4da5a2281eba7fba3480cda3bd2e3a7e6a288162fdb7e5a45f3dbfe914ff437c94dc95095bcdbeaa34b06053dc813f3db7))
(br 176
(br 192
(k 5 10 0x2f16c5fc1978185e767300540db4be552e1fd687ebf83af92fc0d1fafc032f952d)
(k 7 10 0x3d9344d6b0fc3a2081fb339600a2806c280a3c97114b4fd1c349fdbc080f190b4018e91c5a3c5b0143c232da7e8b5b40022732150302abf09064edecffac2345801070b61e2da7e96e5a06da20c7802cb0044c28a047514164ba0c3c0304864eb3300bd88103073fd9))
(k 6 8 0x4791e08e8eb4f6ec0e968064f72325c46da468db7e4111451cb04da46e9ee7a0bc426094504c0f745693fb7)))))
(br 94
(k 5 7 0xa4b617883c11dd4be4743515806520ea26097b0f5b27)
(br 82
(br 182
(br 76
(k 6 10 0x367d40506a3fdeb0300c0a1a26838030ac1c1a5f62143433d2039cc0d03e3950766f9719fe8560e018697c96906ad03406219441a425f2108bc465192fb5b)
(k 6 12 0x450652d2b8b08d5b8509a1a22c529a2f9086d101c3534bee34565a15b7c9fe87f55694841da87f083ff7b2b05719054340d6f1c1340e1d8296c684a110f00d5b2104ff652d7b2b39))
(br 176
(k 7 11 0xe41f0aad6d20c83569ff907c36a6f8bc068187f55070fb01c9423f4fea2a421115c0e0add84c0c06b5825ede4b4152690c4336928f6020a809b58e8c89f30d898dfed810d035b02bc1e18572504c556c792d03093062d8e932e13ab7c32bfbc96bd82d03073f)
(k 5 9 0x2b9a5e4021fa2bd6f1c004866ef6212b3907e3b358728f1fa2c1821792be1)))
(br 58
(br 214
(k 7 12 0x419f1c91e0bd040e40533031fc06425e2ffb402b5c0cbfdf41859f0becaa5ada6f8ea5abf1d40a810819f75bf1beea2d2045a75bf4701216e916bd8e9f948015d21cbff91e167db4293fe1)
(br 250
(k 7 13 0xad27c2f2b6d39075168f290ac00e5fbe3f52b391c4290b636142d077be2d2b6117e3f490057f57b2aab5c63f2d1d8b00a5e1d0da5e724283f98d1d491845fbd9795811610e9f8789fe0be342f2b0bdc63f1d690a2dfe6b7909f112f1f9c63f1d0f3527)
(k 7 11 0xeebc5948f6560b456da7fa0fca456de3691e30535b67c6d2b184fc3c7f0e4ac290bf5f71d2b8b11ae31d0bcacd41590cb407e956341d29470bc3f1d0bcacd4ff4714286a5e290bcacbfc2c87b8728e0eafd241d350f692474fafcc21fdecbcac613f0f27)))
(k 6 11 0x392310948b61543c0fe10e4511d85ee676a0cc2d7e3fe533f0a14b840b6061f063a7e0b61f760856c5b119bf3fa9ee119c8815b0eed892228e43a471616c3feb51d3f291b6b623e1ad)))))
(br 174
(br 22
(k 7 12 0x290a40b5e1e5e850521b95858b4028c456290f2f014bee0043ca615b427ad8025619cfe0135f691827b58211d17251be6b1d00e0a5e22928702b6b055571d172d2146b0945c75243896c3c58003be171d294943b7938523448401018848c1699837053f95efdc46520581bd303872f3d)
(br 34
(k 6 10 0x5c9a08544447451850ac4d232f124470e16aac34e1c46fe1082979e83a069682b11834b5ac168ec3c58c25596842169481e565e07d821278b3783e182bee9b3e1e29856d)
(k 7 10 0x428221705e2c740e8b8527a5a038ac02909e979060a43cc242c1a483515cc10b909ec18acbf3433124bef0a30484bc078821ee1bc862e1406782061ee272d970b4053f8c45a7a6f0843ca41f98dc2c5e2d2b6d)))
(br 182
(br 22
(br 192
(br 88
(k 7 11 0x160f9085fc401388882a2909846cb05031557f2018ab441b8080d7cdf13fd7c2a4cc046b110f051fc078287fdfd12f80d7b7e80261f5ea06fe35888f6074980b964ac686e053dd7a8663588d780f28070191a11a980cc8130317c13d1010fd72347f234d)
(k 6 8 0x8c0f5b21c56158fb081787310215b18c681701969488e2d2b7f13bc8e31016059ff8030b2b610dcc61c2b2d95))
(br 200
(br 228
(k 6 10 0x1be5ff5b9adf432ebf5838a3f53e77c2bd7d1370bfe1bebf59496e4289a5b008e8ceffa269beb87d5ff0f5d)
(br 240
(k 7 11 0x3ac2680813b22693d4871f70fe1fa3afa2190f5ebd6aa0ac0c7e27cb6c0fd7d0ac7f8afea1f8bec212b1141fb1a12108557a2f0aa3f9379a883f47d451d435d0247fd03f6d7400d7ab6c1fb326fb5faca4085846142c68a42429184ac03f5f6342b0702cfc75d417c06342b072f0e236298737)
(k 6 8 0x3710809370b35c217fd359a26ece1bcc9abf62ea1dd6ce6ba1410ae84d9c1ed3e4df9f21eb64a8522d82602ea511d3fdb)))
(br 208
(k 5 9 0x23010fca1c0745d250efa0a49ea029d4698e91ef829854a848422e9287eb)
(br 212
(k 6 11 0x6e829468fadf37e148d673fb00c8f6c3af2e341729dd2d0ce23db0aa25711588f761c6bf589b32174942a0575cd6ffa2a5af0e6b11d109ad6094745c05877d49)
(br 228
(k 6 12 0x22fd83411af6b84a9f20244ca4d209b5e882612935a40a14eb80ad7d61bd4ca2602ed26b0953e5bcc1a57eb82be8224d1342413128b8bfeb76b5d)
(k 7 11 0x12eb01e641409ebae846ebf7ad85ff1353e6647d0153cd6174310a02008b84cf80aeb334045d00414ac8c4d05fac43010f73ee527a356ceb335a60247b60448c095b1588d090148fac4509e8ee8018eaf5f41d5ef58d32f2387))))))
(br 82
(br 192
(br 176
(k 4 5 0xffc55059884caab2968130300c1c7f172f)
(k 7 11 0x13514b4b605d94064d130140631a68680bb69896c865c087bd6c1513664c4328297c687f02c14aa2fdf0845c0d00c4c1fa3444c0b37005554c0b056b8301f6bed7094420bdf1ac6b7b01c046b01ed63fa9f205ef7de17d1c9828a6078bc0c2f0b692b))
(br 156
(k 7 13 0x37c0b1edbfdacbfc04b487b9beaf264095fb49293aceb35f446b1d0bffa2eb6ce7d82117a2842074f505e0209534f90d6a61f66e3ff93fc21d714c3a1f887dafae8023182c0ca51c14474071847f526da1ec040103a7c807a3932f05004531284c0d741781b4878f6258b)
(br 84
(k 7 11 0x6949042937674abc211ffa48bca4531281704929080101f7cb83d81884bedd25205ca21a1eeacb410aab1c7c21e9114a3de3a8e0ea0c8d1260cffc108522e8e06e8f1a1d2f9e904a03490ea0fbdbc128f86407d8fa39b4054180647971ec2521418a2085451e5c7dc6d2fbef094026de90f)
(br 60
(k 7 12 0x7403a02bfe9ad2df490132e1ee05c955603b702e8a9905d94a406c2574556510cba2287b4f955658d09aba10d347b65551d09fe3daab294845114ca52260eb3a4a384d5d0e8a434a6c680329dd195564d498b)
(k 7 11 0x13426f7b084da3850243ee2f29024091705cfc60c27a80930c6f782e235749431595549afe06d759c751c05638a3be25cef8d85308492e1d04eddacc73bcba618d148ce4d0a71c751c8d1d6a22fb1d8b1de9746b091a2e87d9a61426a8826f7a882125098bd18a2172fb1d0f491f)))))
(br 58
(br 132
(k 5 9 0x85290293fc18b691f1c47090315c1555f7c8eea097103a8e2491c24316d0b)
(br 102
(k 7 11 0x162fb8261410d18421fa7589a92125e3b87c099740c07ae90a48665a07a9a66632e1de14622f00c2c2f0ce1484a46281851210f900c2cb10167fe7a621deacb61c330342c098267a065e2d2b)
(br 12
(br 200
(k 6 9 0x5e814a8a4c291fe2c51ff3e920044cf4072b2f0051fe109347c268ff68a2563a0181c00ae80eaaa224c046471432d)
(br 212
(k 6 8 0xa5446b3477c2e3a148ac7101936641759dc45c1d468adacb419969d21f1d2f7343ff3187)
(k 7 10 0x1993cd617430480e568702e3a0382208b384c04bc2f0e9590e288eaf47d2401af42aa28aa361c5a42a0b063898c38377f09856be018a810e1c1f2c21534682978661790eee0ac1cee268c99cc84d33452d3d)))
(k 6 11 0xfb0645c38378506c0a7d02615267c02e1d1c43a390a1e923e234bc038081668eeb0a0c05869881a32c160e7c0b1f022862b80f7c39e84923b08c4058f80e0b3d45c3801072f2b))))
(br 94
(br 132
(k 6 8 0x461598984311588d7ea3f2024145692024d7ef97045efcd17cad9841328826d11bcf817132f915546d7ef1d47)
(br 12
(k 6 9 0x5b8f4054cc5c565d80a1e12924b803975b01e1401d754413171d4703a62cd2f01f4607c188a8b0798807111a40705039705f0a8dac55d520ee7a8b1107cd87)
(k 7 11 0xbd4c099f438bc4158fc924ef473bcbc1b0140c0db5c05bf41eafb4794050dc1c3838620a81cdfae50df65f7050dc1c382a4d0791c24645d854250e1ff829b7d8d86fb1bd79f00d563edfa01e7c0374aac7f9512338490f038317)))
(br 132
(k 5 7 0xf6921b4a51ade0f0915ce2651be0111511d)
(br 102
(k 5 8 0x17018ac0a55cb4bc04acc0cca2102ea7a4cf87806c52985)
(br 64
(k 5 8 0x923e2ba34b40797838a22f3945e652893d240d2d03)
(br 76
(k 6 10 0x5b97813990a45db745177be6b11490210308a888ff031709a625e870f1ac3ad277c9933b5968ce01ee9261e2c26a1893010850d9c0982efe52035fc177d5d0347)
(k 6 11 0x72968af7f0989e60a8d3b49347234f4c73e019588ff9f17de1f4c2313c9e626918ac3c1c41c44871484c0a067a6211e344d232d2f)))))))))
(br 198
(br 132
(k 6 11 0x1061304b356b0a00d5ca200ca2ae0985a316c2f90f05c7b096505bf8801238e96c5bcd1463f6626692616f4a4170493dc8e04c3dda4eb11d8d7409a4aa47beb29b7)
(br 82
(br 176
(k 7 12 0x7493c45d6c014029f26b498301e0b010160225af5890018307a485a07a78ba40f195b6f30015b47002b692002b7325a1a03ef0a1d194060780ada482b072f094551ec959417dad8196ee80f0302cb60f050160a05c08536501bf80d788e0b97843451547fe83992d3d)
(k 6 11 0x7bac6b1efad2e288e8fc82d9705ad71bba02087ac1a42e347e4145b078d6498d3dbb1a407ae9a41f6060993dd767a2285a3d1304c1c478d25b7))
(k 6 9 0x46d89deb65e0d71b760185c07e9298501405eb1e84aaf1edb85be90be0c2df289306de6893a4e90cadd7883dd3d29bd)))
(br 176
(k 7 12 0xd937c18deb62d892ed04c4b32af7eb08f643c69006b7b35e8b2142f02614851f2485eb61eda1a5b207d97d40fb49eb833948eb609e99031c4dea26110cc7f097beb22c1d41a7e91e6419fcbfc90a0b8ef6ec879f97a10dd4fc02854bd6c3b47f20a5e0157a6204d3207052faf90f3d)
(k 6 10 0x2f48d01e0b0f2a0781e1601611872f4a808c102aa9a41d7c4f469018858d250d25e40a1894235f13d00618aacf43dc1eaa9a43db42284809711312a8d0e8fea3d0f713693fb7)))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x50004100100000040000000000000000000000, 0x1000000044000000000000000000000000000) :=
  (br 102
(br 100
(br 68
(br 226
(k 6 9 0x13c4d66c103169e2b20bc47d4a4fdc12968f7a402ac87b8aaed013371f52788115509f61ee27df6813ba6f2a7a0ff27)
(k 7 10 0x7ef43ea2788aafa5ca6c4e2212c4c5909efc43fe0a13a1bc8226710404de945ccabbcb93ff1042711172826e5a5291629ed208f94ab93d4fb0e9950fa9e9653600f1c0582f7938f7411acd80677a58ffc3e355900626593da57f3))
(br 60
(k 7 12 0x172ce320023fea67fb026025f7728da5884591386a2fb0843fee5fc0314db60ff2702442360a43fc0f75c879170193979898790a43212774b072125553018918631d25460fa2ab96ec59466a3ee4e5e62e4d4b93fb0ff04f2aa5db11)
(br 58
(k 7 10 0x5c93606e6e95fccb952d1863d29c98e6f02d46e7371f50f7096632e445041f32ef6cf7a4459621fe179972a56f9fed27c7fe923d06a360fe111bef6f03e4361ff461b66687fb787fb444b7a480a6f3de727)
(k 7 11 0x7fe03c9547e5be6ef418ccc6f0159a59f05c8d66ef40840137592f7a5c3ef0a4a54d9a87f97208853ce13dcde813a588427635c9b8fa821c313826fe60d8841b10c1aa6022998242c66e1e9da352711a5cd))))
(br 94
(br 80
(k 6 10 0x891f98b8374b1b0624e2f8c4df7202189a41f0fa8624e0adbee4041f985b143fe26cc4244c0c1a94cdee70f9ce624e00cd66c17cb79d22731b911)
(br 68
(br 170
(k 5 8 0xdf7212ccc366b3e0e5010b41e92ac6ff1fc9a86a95dd0f0d4353fb27)
(k 7 11 0x78fa9480fed064c691086aa3625794ccf46292b122a87d2bca7a7f64e00c9f6822a9e869350121502745422610c123633553d162265d2a80d8fe69d32bca0fc49fd93af98860a794436307c97c8410b15f483c33858a47f3d04474ca87f941f893fb27b9))
(k 7 12 0xb91e8df483c038072193b0c446fbc62bb82200d587cb7c8223d07b860fbb017ab1b1bdcab1b4fb2ac7e49c2ac6dbf4558df28a79c27e88dce68c75c81f362e07b1d360e19ecc020795f3271484f7213cdc4e28187ee0d2b98b144d4bcc03db2711971a4023d0fa8821e0bcf0c1e29b90ff4ab0f9b1ff)))
(br 58
(br 97
(k 7 10 0xc4f07b11d4367e60d8a30f28f0c3e400b143e5be6241f56382376e90021f2ab038443c111b8224a07037349ddc163ca893ffe713cc1f9b151625be404804e40f908d0e68798ea1126f04750798087e6b1d1002a2c144a58c31b06df413d2a6c5f2f21206c34cb0f984e7f301193731)
(br 121
(k 6 10 0x449443cc1740e24cb0f98c8993c511b0644e4f10c6ecc0f9088c10f71fd821e0f34f07d43ee903e43c4c0f97798adf20243e47f110f327770efb60d87f8ee1e633cdf6aac73133)
(k 7 10 0x1c4a0047d2409c5e236ae120c8021b27869b8e54493c5f140be286f7071bdc340f90942abe2e3617f45f45174fb31660046cdc1c2f83cc5c229eee2fb80489c5123d231938d229936d3d22993e2d99d2012cc53c5044049ddc639dc1c1e6313303)))
(br 34
(k 7 11 0x27acc7d71cb906c3e65c0385d1ea551f42e4e3606f720e1101034fa2a49c5c4c0324419e901c27170fb72832223608423320446d7f47f59c5b32d042035903d17bb2cd28d201806160e4043e41502a9fb4b1eeb27ee029140c838840500b8ace06c25668a2e1f20081b25170b270f3)
(br 22
(k 7 10 0x1624f3911620e211ff0421f61104644b92ca6ea46c17697a57205695640f0fc86a6f07d2cd98827dd2c7b87989b26c0359a50574ab91f5310fdc3cc2cbb2edac114deeee42d7483e6c2d5c8fa82c9fb87982208809621b8fc9520d2f9132da577)
(br 28
(br 190
(k 5 8 0x1327b9c45b146e622d591048e3782f93f741312b2ec27e75c80f7bba53d)
(k 7 13 0x7b8f9e8e42ce5eeee40be36b217c2236593d1f00b8d9e8f8ff9820592ae4b9138840b032b1e989221264e59cd33cbe46c3fe114a11bd909ae5365cb74072b27085643e40bf4148a663fde2859509f987fc5f2376608972260d9380e1101772da5))
(k 6 14 0x8998b20218a793dc19e183c7207ac81bdc1c2f9a360b989393607ac81731276fb09c12988b5667ec3ec07cd964542a95966e694116285602304c53c365421ee07acf68ac3ecd2b91f5)))))))
(br 92
(br 100
(br 192
(k 5 7 0x14a811bb4c032e406233a66a9ce7d339d4b3ab23f8179d550233a0a088bd43eab53ff27)
(br 216
(k 6 8 0x453c81ee6e0457c0501ecce94ed33fa24b90112d3a890bc4966fb2b273837e9950229e27e89d28729da79b)
(br 60
(k 6 9 0x2a93964272cbca74b9164fedfc0a83dc9daf32c2609b7fee93888e24b05c014b1b8466cb205e749d7f1c47fb0da59b8b9710145ea4e2180e6c4774e4529a4e49d04e2c5f39ddc7)
(k 6 9 0x3f29503f772fe0074a7f3b9118b03e2fe5289c3e22201695b66e722c87d4fe61385674098b92c0b93cac48952711491f))))
(br 97
(br 58
(br 156
(k 5 7 0x698d2d34b00c010d01b0ff1906a5c4834bfa92c19370107)
(br 72
(k 5 9 0x10406770ee47a04e9403a3d3cd80e9d2387d072e674e47c4088c83701072245c3d4b27)
(br 192
(k 5 8 0x2945ead30040fbd99d154738d89819066bdca0186f385faf9d0527)
(k 7 11 0x4f10f0045eb8606c7d41f5276e47cc00ce823cea59be913c075109c157f6314375ffeb2fd017d34f0dc346c045c53c3703868f8835abc7c6e4cb1f596aa05099381776938a12707c87c6bc3c0f8cd8010727474900a9e27ce80fb9d037019db91f304c1ec39b411f))))
(br 70
(k 6 8 0x5ea0a1f30358ba60680c3fc2580f141f2564e9dc3fad334c9cc3278b4d64f48f50888a43c500c9e1f2388064f0f905c4b4327e2e188a1f32c5440f8a585d0cb14f4f10f3)
(br 76
(k 7 10 0xd601ac8086c4eac9d236131f5044116ca3674072f5c30264e57878031f14700cbfe1b8d8963e3da00936268240896f20f8c48dc01114300d126297c6c40049d3c5867e6ae3e17d89d00e4e8e13c5af887f83e21b8450c0f89f98ca789164689e743e22f5c30f3)
(k 6 10 0x81190300519010700f9a2c8fff4877010680c0d01437da3e0e56417270f334c1b0b8ff80a7fbcde90021ad30fdc17270f8b11927a788e21701e18798c5b11dc1734171ff5f1ab))))
(br 115
(br 105
(k 6 10 0x7481b8f886e1f20269ba41fe0f911ab01b00a6e023e204f38fb1fd32e6c447940f99a4655607d8887cca807ac80a0f0993f78fe0ff2b06c0a488d20a7fb3f34480f969b10f3a7)
(k 7 13 0x2844e9ca84dc07c8798ea580f3b91a61bdc8dca813c74d8a91c938798e888c80798f8b9435ac43e65ef4e2047cc223a96863a59a0f3ab0508c88e28dc1f6690642517e505ece5489046c43f326c3e7121f62257fc722aacb4d380cf4ca8378607cc4c02128b8bc47c28a941b19e962c724e590f31d57))
(br 127
(k 7 11 0x7c4e43cc3fc3d950260e2046c45dc26c6c449b130b27ee1ce188e391f10f31d02653d99186822088e8220ab487c6cd0c6b22944a7b1255ca3604cbdca517ae18220d89822d90bdc1202134109c8247094261e923e06f14228385e38a432f7314874e090f31d0348117b357)
(k 6 9 0x13c4f538388a2e8883e22a97e8721f31747c427a711437703e4d31bbb81e67707c8885c53b945c3706c3e41d5c01598951f4b87fcc104e595f25b3174f0539183bb84f05b30dab)))))
(br 72
(br 105
(br 70
(k 7 13 0x5894a183777010693d43530fa0a5e20ee46370106602a62cc944d92cb8045eac0cd642e37d889291244a59cacf05ee96cf3b8d8bfa3f37fb449b8086e4b198bf42eafe8ee5d99114371051c1070a26671314962e2ce09284667998bf42ea65dc450c8405c7f41c71110b)
(br 58
(br 97
(k 5 8 0x965fa510025fa6e6204e3e0117ab0014f337070be1b80a59d6057111)
(k 7 10 0x170c2fd0ef3222860aefe3fcf8cc831cf0df941f2bfa07ce1809663730c8a1fdbeddc3fe292f3c94618f98811f15507c47e63e86421b84e4a388279ccb89b80d5802b88086786155fdc3e3787d4be34828690543012705511b30de4e21aff8bf5dc0133832f5))
(br 88
(br 154
(k 6 10 0x515fd0a28e1ba94e5141ba389e2525ea28858083914bf8526200a02bfa0b1171031010b1717f4310b4b)
(br 182
(k 5 6 0x3fa970aa422a5284cfe9602ec42f555110dc430c4ddc449a788585ee712f501)
(k 7 11 0x5c8aa01e700057d64f79e8c0086e592b003ae261f200554592b2ec4ccc0c70484510b5fa51b635cf47d4a4149eac9b73607cc6ab24d936b32615a50e426e94e56a5f2588a31ea1126cb33e6b51ca7883ea3d03fc01ab11d2d1cfa9fb8170b8d)))
(br 40
(k 7 11 0x812c84417c13042c2a49c5c9409e2c2739299181b771991207c8db894cdc388f88ff8081ddbf5d12b22908622149c4047c46f705fb3ee1f01b44b7b888c33432f701270cc1f314912de6e05e2912df24497d833591ffc32f5)
(br 34
(k 7 12 0x11250dc04128bd981725498a237010f90842798089e622e206cbf58a51170b03703808442c1dfae4e08a023ea03ebc197e821ddc18ba21be9388886212e4e2023e2ee37bd98075ab5d64011f11bdc0d9b809383137c30f92f5)
(k 5 9 0x37010370dc7d5c40417e8ff8b81ff71110b0fee0e119763fe299b809980b110dce2170177))))))
(br 101
(br 124
(k 5 7 0x226c9a6040d8c8982ce51524e724a1140cdee1461f23658b969c8c2f13707)
(br 97
(k 7 11 0x6460dc041c62a59440671110722e2847cd2cf23886bc507cd760209f2c66ce962219e9c3497a4d2c06461183d88674b0d20203070248603233f310c01a1a289621afb94803cb1a50c7cc4b09811c54305c068b621a52ce201f2d38a091701ca80312af213ce848b83e221b485fd93014b1d89)
(br 115
(k 6 13 0x881d6308813630fe2fb9142292e87e84c6447147f0a62424270ce333a29a76954e0a436323a0d32a0d8e8cd78867197f370129c5e28609da4221725)
(k 7 13 0x14e662308a666efe258661fe9c093f3678d938aa3f8eb911ba71f1430277f172508b6659966d25ee090651200514440e1140512116290c2c8cd997b912123a07cee4525926c9b452c96b3ea7ee295147c4bc03e4047e68958838cf0fb0027259930b39eb36923a703))))
(br 107
(br 127
(k 5 7 0xff02206c4647c4448f902c62f10cbb3058a80b81111969)
(br 97
(br 145
(k 6 9 0xb10c8ce3b94417b7daec771dcb010f47e20a8e543967d01f3bfd5fd0bdc13dfeafeb7a8543d375f694b)
(k 7 12 0x12c4b272748a12bff8963e6020456734af8310fbcb4b0ce96424e84af22e1e45c318e811afbbd3a5dff8f889609d2a9607c52a966e620730202090845465a5bc80fab4a59bb184f8f8a9d2c8cbf434a58c47593ccd2a74b2333))
(br 115
(k 6 10 0xa75306cbc4330f88ce221492669273106d8c0dccc2a9388be8bb1119e661f7960cc3edca318894ca87d5f70bdcc665dff8f88bf46606df452234e288510134822fb36590bf4d233291d4b)
(k 7 11 0xb3112448f88bf5dc661527e6dfa1f9ac4cc273384e0b66008295d1f10373e26fd690cbd72932cf402b7ebe93bb8883858938eed21911530f2154fcc3fece9607caac512e9cbf43d19d2c441113b4e674b3327025a7f8e8f982cb12c2e3eee0745c13bb8752d548109ccec14b224c62fd17a71f121))))
(br 99
(br 147
(br 76
(k 5 8 0xb1309e640b0c6cdc440378a090b130304c4f30d9b839521b13cd121b0b4b)
(br 58
(k 7 11 0x18a1026e36e204c6c0157dc23020d89b8858263b8ef56014c31f34f344859b838bb0f90349b938bef861f21b99b880530c6307cc7c8bf5a4dc205a4dc240449c7d4679ba0436d38a16a60537669373040960b2c6f121b0b4b)
(br 88
(k 6 9 0x39ce7a314c5393336ee94710592cd207f43dd71cad53c67d4fdc030144f3370718216963e20d20a131b8392c4f93c6944f11f50bf40b3f3a35327)
(k 7 10 0x17faeb33007373100ca69e2098a78a0d94c0e6f86165482c4f11b83bb8223040abee2287fc6eee0e12e721f21f980737310532fd3704c0653c5c30baba304c371104c0c164fdc3e21cabc9c8c890d9b839963309c392c87d6ec3e54c111644e13c591c0b29072f50ff))))
(br 97
(br 182
(k 5 7 0x50b867098cf96421218b121b674b19c057111)
(br 154
(k 5 7 0xc3318ac25af8ac6b02b7ac7a8f289279e582e60a580a0e1d622611303b1)
(k 7 11 0x2a0d82028d8791fb2e654bb00cf20aca8766e94028db95127ee1d7361da526c60b1d2cae18b91f302237624486c760c4ce7518a68926c11b10f98dca8891ca788a39b8f73f71725ca763c654032f5c30b91f318ec42f9dd9eca90261805b14f11f91d8369)))
(k 7 11 0x13205d697528a90902c107b4a68d88888a1e974520a5ea1dc14a56587cc4c3e2420e0446c08a3d411b11bd919766070f22f1f3116907ec04d8b2f9c15cdd29364d8a67d4fdc31d2ae43ea2e47ccf452cd8ec192b8626028568f5a5224330e83d891213cb1f103)))
(br 96
(k 7 10 0x28c3f2021bc4a034ab29b0660607c8cc063dc1980938913f351801dc8e40694031274a021675ca5399f53f703d4f11472616024e8d2f04a160942c42120021762660bfb965d0110a88690a405642c8da241b019b03a7)
(k 7 10 0x6603ea721ff37630d2950f9890a20222066d2338981881d120c726629f4544041c3f30a81f9b79b7e81ff01392ce54b3a70726c628093802c34d84a4edfa1a66c4e7356008120487c852072a136d20493e18278345a78917))))))
(br 62
(br 202
(br 100
(br 145
(k 6 11 0x8e200dd9e84b0105fd9fd96bf9e39760c88c147c4e45d8771b0995dc4a602096ee028603b90041919d2c3fda1d60a3f26a00c3dc036f002df06af2327)
(br 96
(k 6 11 0x1266e962167029c8253d108f981f14301b67509acaa96037625897b21754c0b4b015922c5d1caedf46e0142c01556f0026e008280b763f22a8aadebbe727)
(br 173
(k 6 8 0x9616259285e20ffecea696860e4b9419f0ee823e1deecbbdb2edbcf4040b12c4b8d07c9d0c155152c1953016305c8ca9808010043dd6435274b31)
(k 6 10 0x5bdb6028d402ed9ef78bfa258d95e7c3e03f4540f986d0c4b01551f5963789d08147e4131097a83da1218060a0d9155910ee4fcc2ca587a2a32fe62f531))))
(br 101
(br 124
(k 5 6 0x37b85e2461789b82c132c822135d030b2391725)
(k 7 12 0x37379807ca169c99acc59889f9817bc19982f3c00c1ccc161fe004cd660081c227e607cccc1b0bcf0227e63cd88f81619619508403218166e4b0710c092119c455d095640c8cbc00406530d8389301108ba59032312c44fcc049082321178f98122c81a980663118dee22379e27c930323b1a7))
(br 107
(br 88
(k 5 8 0x9d2c452a8c13321071dc421097b827108fcd2c32626e5798c14f34b03c4e420323)
(br 58
(k 6 9 0x9f30d99e14f9d3e271779f06c016f3d1763e20f9b1c01bbdb2c43fc7c2e83e6837213817733e3d31)
(k 7 10 0xcf33c039f98652636158f8d98111927885807089982c27c562020eee1fe258424b3114c3f31f0ce258f88fb184e211f9989b89f158bb9821641454841c3e938ba422f10f45dbe93a58881101862961606c15264b2123a7)))
(br 99
(br 88
(k 6 7 0x4201af80613cdfccc5e4030a8846c80a9d58a613982961602d2c0ff3887356a6026e14c59051507cc0b820148a5ea0dd3cc0a16030107)
(br 58
(k 6 9 0x42cdc0085836060e0063e6c65c8f4044412dfcc2c13d5a481bb7858420986c2eecf43709eacb90fe8395b084e3709c0dd16564e9f6df60d49c541ad9c27370bb931)
(k 7 10 0x10b37801072b0446fb071820e3708858223d15d9c18b41131c010b045dc1c3fc03b09de360df283603b0bb8bb610c67c2c0b8586e0e5907ec010b2b0f409009598811071640c53012de90390f953058020e4f700cd74041c8eec59150ffab)))
(k 7 9 0xe4118d014ce164541c82928b83fe6f31c8083826688092c130298c1b0140713b13179004c66e60854530d8c4376101ab0d16542390e46797c98585624c660b01270909c56591642e939669c5d28564bc040c53058162982e3e42c81816027e61fe0d812a62caac0325859f980ff0bb1a70d23)))))
(br 154
(br 182
(br 111
(k 5 8 0x5caa9c5472d994e46260619cb941bf82dcd2c08d540b375310c235500a530b370701)
(br 99
(k 6 9 0x2a6ea617455141243c5414eb25b7a8758a81844134bb100f2c2e8dc7105d0a9845d70705fe462b39016464b5f01)
(br 96
(k 6 9 0x2975f4392b17472ae06430726f0c6e60b691bdfd0d2c01ab8aa1cb988a1607430bb0631d08168639c88a10f285bc142ff395301)
(k 6 9 0x4375707c222143053017302d730580ab8159b808cb55690a66e0fcbcb38d1291cc55210fd0ae85fd0d2cb3558075f0b7940a97c6e0cbb3957042fe7943035437f7317))))
(br 212
(k 7 10 0x6ac69029141c0d035740e0640e0742218434b790c41f0403284440e8a00806f20046445aee4a70c8e70fa80e568615af464c46d87fdb9536ef50c7c045e50c76905fc043eae6521da1ff3e55881ab0d09f61fed34334dcc7c5703f10111732d39)
(br 232
(k 7 9 0x3e00cac6b50c080f3e8a843071105096563f672248225d233785a8e1c8fd948fe05686eeaa0b8446f52a83bc8e22108896110b0841e845d305e4570681e843e35822ba676f50bb32a17503b9)
(k 7 10 0x3cd8801a11b0846bd73c8283c838ba021fa00ebe420106444147d421038341501c450c0101abea1070fd0046c3c0d258964a12c8c3e859b81c04e5016844405808163ee4f81ff4e46de13fdfc0e0f8b7941a8e10c923e01c1f7032f230f29))))
(br 186
(br 182
(br 94
(k 7 12 0x131b8aaff0602c863e0447c018f8bd5ce63ee5e610c27d2c2e5ee21838d82abf84cf43735538307fe906c8f3eae02c4cce32c2de398079ee88aabe2b338e62a866282643e55085988ea3ff14c018da182c7c5522cbcc2aee855536f839f23)
(k 7 9 0xde9806460ad780191a1eb831190cd0f94bb098e22f1c48b16aaa180dfdcc0459c017f19037192187f81b35004f4bc1cbd4350d55ce62bcbd43b8f8af9c3fc01c83437f055e70b133d2c46a10f75ce02c55260e7dbc7303de77f33a1886008344cce2b0b3195))
(br 232
(k 6 10 0x258448d11a52d21ce34d342358a46e0f0172b1a68b4bca18161fb086366085ca8666905de843112f5071743f903b2523635902521f36903)
(br 212
(k 7 10 0x3102d840985833a20082f146196a187f8067387cf751ac3731bc3ea01c3cbe40c82cc346a1989480e5701dd203804c464ae5427e87c63d2c328403dadbcd8273d102cf25507f0c1ebfe3e61e4866202cc43fd2c329bd)
(k 7 12 0x1103f61f50b14c625704b19069885ca8ae5ea0c5c471570440b2353bd036ae0d3041b131bd5dc4573c8b80fa8f9affa9b9809a68305c3c1f5730c37f4087ccc6540bb480f3120c8307a99180dea18c10fd87d42c07cd84010f99885ca8450d8a404bd41dc042c0a40426fe6911bd07))))
(br 226
(br 182
(br 58
(br 156
(k 4 6 0x14cdc7f41f63480e16348c87f80d0b31)
(br 192
(k 7 12 0x1efe038befe05899b8bf76038226b838a80f760a0aa5f1b01b150257d54048a97cdd4c7f02c197ff070882c18df20aaa6be0246417a585bc192b85f010885d580e3941a2a8dbf89406aa81a668d054301a661b0b31)
(k 6 8 0xd11b63ea6e07f576c3561fc19376f188c701fa077d6f83499f0e6770ff0421e1ba3ed86eab491f)))
(br 94
(br 100
(k 4 7 0x4b7f08b6cf40910d548c08c19b63e23af)
(br 56
(k 6 9 0x8605cbe152f70548619070ffd3e4636088261b0707a22045dc1d0c140c8bddfc3b858384304c64f444030aa053d112353)
(k 7 10 0x4f83714c16bec9e6038b85e3ee320086f8a1be88aabb5f03ea6110519c11a98441414c6c7d7e7cd0cab1e8ac621a41f2360c90f5c8f3e00d5c00d52df636863edfa06e7c0b80c7d5ccb1581eaa988ce7c250a856be25afea7c77c51f43e5)))
(br 190
(k 5 10 0x141feab01cbb05301190450c14f4014041cac2fdd8530105232f0420a1089426c73773)
(br 22
(k 7 11 0x15c167a2387c5a1fe01c562300c4f3011f71908da608e28473e68600c05ae3734cf40ce99587e60ff6991b7e80c878ac3fc3d15a78f29780ddbe7fb40082c3236460f4440daa91d78013d2f73)
(k 6 11 0xa60cd980e16088160ede60041c0083b79f2801052cd0f5c05aa85434f4dd08f3fda1fe0041c2982843050a8041cf4bc0d458a6210bc4dc2f1113d73)))))
(br 174
(k 6 9 0x1066a6f0360e0105fda9fa290f019e9ab1bc1f523738b01ee14f4dfc46020581c39e988c04bc0397aac7d42f13041c2f11b348ae02fa4432f07012f53d)
(k 7 11 0x4180f4923a2f1c6b17cd900828fa8d65f0f578110b1ac0a0ddcc340465b48051f55f17d5c1a0e1cc2a1fa07854690faafa280f6f0845ebd2300f7a7e2004fe41ee038443c7d4150cf6ecaf022239fbd0045a50c0edea02cc47e2aa7adde915e491f07ec0097888d32f073d00403bd230f29)))
(br 218
(br 182
(br 190
(k 6 8 0x378de8b135d8ac01e871d242187f8bc03fd5c863e220459c6caf97fc4c8fb401049a445bb3d)
(br 94
(br 113
(k 6 8 0x320cd5802224b92c0221abdaeaa21aea841c97599d40b3ff097019119e4c1b431f0aade3ff9f23)
(br 185
(k 6 10 0x58899cc7300c03bf105f1c735f9f701c061fa2580c030fd5f700ec55c11d787d11d704a2203a10ced18b1e8553d6f4fb07a01072f543)
(k 6 10 0xaa2a6901c7f4070fb430981534a19acc262119bdc349ff89ac457fa18fecc62c25b4b1cbe1537b8012f502343b66f11a181f4446d0c00af8555ec4038551f94b43310fd)))
(br 130
(k 5 8 0x5715c349e8b17701430704c620555427162b87e94c340101ec4115301ff62011b19)
(k 7 11 0x394ff69242f0bc64b362858551b308d5bc010342c86622ad24560595ede7a9f71e23785f9eb11bcb131430c42c084fcc7d3e46016aa7a2ff974d423f554f6fc4110af75ff531fd0f6bfdbcc3d0fd1f90fa72458f6bc2a9eb7a7d8436f307e8a796791424620da4d5bc3eb3d7fc7f5337996d18b4fb2f3a7))))
(br 192
(br 174
(k 3 3 0x4501094257d1f5)
(k 7 12 0x6908dbe040d3480f023ea0fa9a6218047f41702c05bd7c7d1c5bca78d2f4091f500d2337affb447ec4e840b8341c0269e350d547cc0d0e20d0aefa131fb07d083ea0f6b02caed2021157c691bdc96235f5706838a103dac7ccb1509a43f407154d21a67e5423608b9b7b4c4fb234543bb))
(k 7 11 0x3591a738e008220f98390de40f1bd43e60f987d83af81f50780b58008d9c8114129c8c3e86ec39378965581dbcca63787e977b23eab22acac41638a134838af56574e20878538387c4656722ac3f34eb31600e3e8211aed1f16dd858abd385dd906da41ca7232b39af)))
(br 111
(k 7 9 0x7013d0e42bd383ca47ec3d05407010043f6c3f2b20087e57605202271601702149b839e8fa817f9881756bea0a83fb0b13db375da1862c1e920a806266a5e600817567f04c551b8083a7d8162c55c310ba70f7a4af731f927)
(br 99
(br 182
(k 6 9 0x5315db04407155f500fdb7f33b7a843339fc1c0424cf83f94c5968a62999859b11b352f3124073f83ea0a7a1e83dd165a9f60554c3d05055bd5960282566c527c1fe37621fc6f0507011f9)
(k 6 9 0x8bebb0f002375d9e8372b39148fd9b641a7d81ee0011f36f3d831f91f51023ea3d02a010fdb00c39010797981f53d1f959))
(k 6 11 0xa9272b83fe33688690fd088046eae0051b0f07d5a405548be0ee3f2de0a693d27110291fba707827a704e22452f72ade82cf7b4cf4bc3907cd3c433a2852233e2b177014307))))))))
(br 42
(br 192
(br 202
(br 174
(k 6 9 0x7b80b3a1b98802c6095760312e66597c2b804b4254e8fc49de1f6300f4f71095cc00bc82a3616634e1297cc01bbab)
(br 164
(k 6 9 0x3db203f49e6f260a378cdcaa71bd4e160358408968c86e19b0a7d581b41b7997b6e602036226b2f8020fd37db00222005cc0195836f43)
(k 6 11 0x59b839372adc86e1101706de16f48064e83e5c457218ab3a660dc7f4372a83763616f28572068fe9885f383022aa5f331a3002551fd9d0b95274572d066050ccdd0c0b4f31a71f3)))
(br 130
(br 186
(k 4 6 0xfe415af004d22ff2ec3d3dcab17f83c836f5f5)
(br 194
(k 6 11 0x11c5fc3e60a8ae021a0fa7893218e2025a0049e3e617c148f10fcaa93c197f8508026e3e600ba35e8fc82939660c02414b2008f98c8161ac2de029545513c15f43e613dcb4bd1f29af)
(k 7 10 0xab0780082c017973d3559fb80fab1d3a630d59fb939ae5f20c3c2f828bfc6b8280a135e5d82a0a1e4e17f811050f5389fd23e7b62c8c22d2700b048e20ba35ec193b781f30149c01139fe8bfcb43fd0fb084e6f0120a5febd83db1f9)))
(br 194
(br 94
(k 7 11 0x10c5527034f7a1a589e9c2180c0327ef95006ae00a18016f904a36014b95008a1a589c3e7df4e00d5c8d00a1869298581f343efa71c402348bca9fe8f80dc04647cc49264163f24e258171555029fc17c04647cebc01c4844550f9af99123a888597fc181701ab8011f31961)
(k 7 12 0x7338bf8020092ff157338a1817150b550125fe02d7ebc144f13c2cac062de16020442d3c7cc1a5fcaa0507ed49c02cc53c7cc15009bd646d8311f92ff3bc015ffd7cf3b75e5209feffb66f59cfda7))
(br 218
(k 7 12 0x2c818895e565ccbb003116d9563e55b08aa621637b9bf9ca87317f96976ab1f188aabb0c47cc7e4ab0aa3e61cd2c9e095e42d64c418862d24e3f996f23155ac8fc9fb86fbb1e4fe5f0c5bd673f69c1292d5c3203c2c4a37d08981637a1aa822710be164317bb0a12a84b1f983616f1f3bd)
(k 5 9 0x2c861cc0f9c198556310b7f35f500361013270f9c1d180b1fc9e0c1385b08fcb78ae19abbd)))))
(br 182
(br 156
(k 6 11 0xf930833374f1a602310b1569d0f9274cc0db8a783663418c61b31037012582435851a172a1c50c0b1f096e22105819ac87fa798d38ab4ea9d6a612760d5c03dc372ff9d8343bd)
(br 60
(br 100
(k 6 11 0xa605188740d25ba81217ac18c46d0c5c8724a97261c8184b25172962752c22dfe258443dd0c548c8340cd41b1a432860312c9e22fb04b3b1fe01b1e0e24022368696013749)
(br 99
(k 6 12 0x12c5a30314c6e09248080e0881c02834b34a30a0e3d40346148fc818e853010387c4072f51a20e0088819984aafb97669330ea4dca13cf94a3015df2a1d1b49010361d110371)
(k 6 9 0x75f702e0bc7b8d8a52c94a8e061f3563141206660bddca02128267f08e28240dc41101c066635dca089639629a74b7143)))
(br 204
(br 48
(k 7 11 0x96572784a2554f56064f0f90e53f31b218e82208b3a9c671153adfef20906d62930514e094b250340dcc01ab95229c441c0d928452d0ef43ac2519d8da52d0c0600a2a298144c0c674b0d0b)
(br 24
(br 68
(k 6 8 0x5d19bfc10d3c3fc0ba32f513c4b034cd0c10d9d2c51b3814342e540597a85e63f700a2237a5a304212048184b67044142c3dc00b3a5e72a258f8863432f56ff73)
(k 7 10 0x298c7624f10ce1f117abb63dc3fdde77da8ab070340c4b19c0a1a16064090d0bd3610963e2022163e20dd187b8191bcc2f6c069a4a6b16718c1a0b3b2a17880f74305a593602d7cfec050f7a9bd83))
(br 12
(k 6 9 0x1b189618e3d563de3628ec54b6a19c0d053f9998ce3701c320a088fcdec182199ca9ccc40317d81fd1651ea36060375e06e60dabd2886042113fb4331cb1d)
(br 0
(k 7 12 0x6710c9416960d6f10c1bdeb502f5a30b6100f8c897be780683dcbde946c3aa5aa4076fb06c1b06fae3e44f30dbfb817525ef7b060683fc051f6743e22f57309f120850c167f74e620431ea3205465648d0bc7ac19597f7036e257054210b00c1c64bd38a1d4906099880b07050d1d)
(k 7 11 0x5f34d8056ffdb26d4a7f706d180a2f825be748917ab6c24b7ceca9621fe0342d844a8c93c53a5816c68662014635f707e4dc05b38c60a1ef4a25896dfe3e217980f888858fe059d6302c058dd186ca8a36f01ee6f3a037226fb2f705e2de4be57f7bd83)))))
(br 48
(br 228
(k 7 10 0x2941b17aca96b7a20ef4741d2fb29c030f8de87e4588078f3d70f2397aed8ae03d9c07050555ef407c5542905952269c33c48067e63a1605814090b80c9516e73a05c179500f95010d0b024bd0ea9c0d5c174fab)
(k 6 8 0xbee44a18961d05c96ae1fcfcd3c84a503fc8b31a32c4bd5cc25a4cdc0188d8847a74a8e43103e2523f23b12160e8bec610f887e4432f5dbbd))
(br 228
(br 24
(k 6 10 0x670280bb72a0141ef40167405db9500a0f7a1eebb36f1e0c07efa6ab0ba35e9b61281674bd0dc9617ba00464031b8580119bdab9561)
(k 7 11 0xdb766dbcef0466e8c6f3bca67444b79b65ea0144a520177edbe7654c202c0497a8c61b17ef7b98890d2745eac609f9e19331f70bcce7df2a1b8fafee5c93cc67154bbd6f0fc4be60c62f36f95a5c783))
(k 5 11 0x7c86c5eab5022a5a3a71172a10cc7d659258a44b8b57c87f98946bd61))))))
(br 212
(br 174
(k 7 10 0x1cda4726f1e407691c9bccb1f907438a78674b00858d2cb73319da7304dee1689eaa2502c07c85b08741c04bd421bc8860e20878259312c2c37b92d5c320fb21561f23e6112d12e69e1584a22858aac73a12c2de40285838aa25ab01a5)
(br 176
(k 6 9 0x566203968550737b81e225e60ff98e0b311f90e6fe602c74be76c058080b02c763dc7c403e2aaf2860700713791cd5404bd46fbdb9)
(br 188
(k 5 7 0x17cc3fda2099c219082996b9692ac22058bb58f88422d2b)
(k 7 11 0x7b5a086b4f2b0d63a102bfe02e62580bc1358080f92d03632571d070c4350f8ea1c7b8218ff8f81b8f717c8e986f44302c0415e8f9486210c47fe00312ce21888f85ca8338b8f8d1431dbd1f30d206aa808bd01016bfed20e2f52c0d01a12bb9))))
(br 100
(br 89
(k 6 8 0x4b7963a18530110c298580e2e58154312807ac1512e844b05826e2020fb36594b259304c131903)
(br 145
(k 5 8 0xa720ff8ffc03588f80dbf99fd96a771c4b058820376007140a82c153c05af80a0313199b)
(k 7 10 0x12c6f729a184306e4d2c94085bcce44ff6cb2d6414bb2fae4539b3b4e4040b80c42823506aa126c952c594d809b989525704c35991652572365c81fab220cd8fc80a5ea2350c0a26d0404dc4db1f2c037d9d63)))
(br 97
(br 76
(k 7 11 0x5907c406114a9ffcd7361645d5c00e6c4c34210141c9b2c8195c0981868260702896860981c961b3ea6a06c3e71209896be0db38ff63e27e607c58c3fe25a34251f100c4a18098f9c481b673f3571f)
(br 68
(k 7 12 0x1b9b2d62b1466a019580d034d46c3520cf825a78f995ca83522400c4ce80da33f7419f07f66a03625047cdd768fdcae9e6c250189f293079bc04379e436025ea44afec01790067e6891ba7590dcaa4f72c8554f30689fa4f7a31f3b9)
(br 56
(k 6 9 0xc0ff838440c8d97b823cb46227949e658ba80111006020985436246c2987cee41b06414412fd9547ce6c5367844e4088f882b6f019d6395)
(k 7 11 0x17a83e62ca99be40d86bfd8c603a24c69e27fb3f301407531c58a1fe3ff4e173625f7893181304ee42a1a024bdc11af3b118cfcc6c29c489d1f1b16f901b8d86c4bfdca86a2e40406561ff05c010d1f007b10d0ff97a972350ae0611c07359b07cee4347c319bec00b78f9cd80203b92b9561))))
(br 107
(k 7 11 0x3fe310f885ee314f0972a75a64114f13cc57619696024f59a77119f2a17a81c225a0b23fe03d8d382d63ceca989980e19cb22f589518da34031f10542e4b12c7c46708b883e2063e1121171012d1d)
(br 105
(k 6 8 0x1ff010880e30808bd4cc156364a2e29c17048412a79a54b9314183fe5c9884b95e52ec634e75a9c946c5183e231a7019371)
(br 99
(br 76
(k 6 9 0x176008856403844119d039b0229d9b2c8733ea0446c14bb4d9642cafb8dc973ea0e6a04c0509d58440c0e40c440425956023605072d)
(k 7 11 0x16544404b9098184f311d7663f4b080a5d808d968365c87f8b3d2620d85d8d9687f8030096f497a839028ae048dcd81ca99803952243fa1b0b859014f307c4025ea0183fabb0280ca96812009b8011b95310f9))
(k 5 8 0x2102208f2b88082e4a16494220041b3653a2556b2fea09a24238a0903)))))))))
(br 182
(br 12
(br 127
(br 111
(k 6 9 0x1cc6c66599ddbd5fd4c07a10332a4a998a9431d06c19b354b98a872d9838a6e659aace6462cce61d295713)
(br 99
(k 7 12 0x2291889457f174d12f97437ab44be8a52fe0debce9d3d75aa41429c7111bd54a1f1199081fa0bdc2f7b339ca94435434506cdeaa501367620a449523e233cb1518e0e598fe80e47dd9c88b315095676f331075668a0087c4a6244517ca55c69a55de0ae560ec45f011b13)
(k 7 13 0x12f7a4b978972f0c4279e8cbde8082f9083ba9885bd4940dde80a7a5906d8c545d0c9703e5f9725e0ef41307d008fe9288426fe09c48b8bc4b10ba222c4756a8aa14920c97bd23075701b2d5718c0bcc4f40ad8dc87a1663ecce75fc04cb4638b122e2f173)))
(br 87
(k 7 11 0x258d343298629ebd0e808620c69596ce418c4ccd30631eb461f1d21064122f10097a8571d03a324fd3094b6ac3fb4d3a3e1d04501096952cb444d193c4892253c4b63fc0f53c4259ad1988014fd32f73)
(br 117
(br 121
(k 5 7 0x171662e9e0e8ce05a51fc0b1eacb190bc2f6705c941997874547707b8cedeacb1143)
(br 124
(k 5 7 0x5e8025f2a08c22320cc0401114fb503246b30a21a1915c44ccb4008c86637571d)
(br 130
(k 7 10 0xa2348ee0a0aafe367a19866bb522e80a1fd830db1a180a2c414f55232178ccbd19c892e2196bb97a06bbcfb85d04d3c1aee3e028cc3d0c6f466045bd4059133bba186607ef467220365ddc8cbdc2f3bb446343cb01)
(k 7 10 0x3bc1b1d18c3331be9bf4c40d978553d31950c43d9fb07ad25f606d2c024f88aa77453d95834305399014028abe08ddd7479131903e00c8ca874b50ecc99c95155a4a2b50ea28361d6357))))
(br 107
(br 121
(k 6 9 0x63950887c43b8f80a7a75964553c1e83d950f88fbf81f11563171461f13101e6218d187d4bc2fb39fc3e0f71cc5eeaacb954b)
(br 115
(k 7 11 0x18d4c4b1a0aafe2798de626e02014c4bf61ecc85e1e229e03de7a30fa969461f1310c66768b1cc6f465e9836a1519897808a7983d495c97b8084b963994c25b165e885e2d390fa9d55c7954b)
(br 100
(k 7 11 0x1f98d8f4c6225e20f512314f06389e52f49e1f107c796cc547293c59b37f251718afe0c888220d848c6aa1e9780a987a18e5eec60c622fa29047bc6e545187d5dc3b8bddf43d4e94823de365a639547d5c8d98c352f3105ee22771fb9de0dbbc35a331bd0363e19f786fb16f995b54b)
(k 5 7 0x647d116a4bc41f06c1b2f9506e0c6712a6cc52c0fef255112f10c47719532f5))))
(br 77
(k 7 13 0xbb192b8bc571d7112a9e16a554eac2b93dc4130d2f52d4114488c0ffa35a969166f1ecab985700f11192b93cbdcbd17a9b88bd60c258c8712f022e25f2c99ab82f72f4f12bb65ab7b9f785e874649ee22f528c7a2f73310cc19808846946b8b98ab17570042f52cb88e2ab174f25)
(k 5 8 0x36a4244a491b118b9a58e60d03b122e0e445c55c3ba58894b558b84f337714f))))))
(br 107
(br 76
(k 7 12 0x1d1afafeea90ff0be6bfa9f76298a5f63791e774c5f30c53ec471f90110fdb34fbc62361be2a340a8dc0e11db06c05e8a7da8f4c0b0440e752401d4a1f13fb31112623f2128340f3a17883714096241fe62188fc80f3a366a3e0882206712d)
(br 68
(br 88
(k 6 9 0x4b6d9489e208ae4b9739bff768c4b6d8bfca48c12f94bfcac110457cc9f0f712c2212e3d40611a3d7147523159d2c33ae52e7c33a595f28b27f713a4a7f4b7335)
(br 40
(k 5 8 0xb02ce2ef44d384a5fd7300b734b12dde16c4b88d84b7191)
(k 7 11 0x3545909c41a1c471d37548f284b2138c4d3a54129ab95de158114f89a8fd1de8960117f406c5a377803ed1f03f1647a816091f35730e60b0d00ca88b1a8198b294d46dcc9f3b41b351fbd910958e3522c38ee9680b0d3595753ff)))
(br 60
(k 6 9 0x802220881811770340ccc394ef1b4b9503619d7fcb33a08d2a5d3b898e230287589b11dd4c114487e617adf987e6bfa46ef1b73)
(br 58
(k 6 9 0x4684e6399af78014e9da35d32f9f3bc4bd312479049ab985f7893a8587f08afb83fadf201f785eaef9f101c1603b1771f)
(br 70
(br 96
(k 6 11 0xbd44980b9d17a8de9f4825de9bf42f55f702c5ead300dfdefcc6c770bd64dbe42b294bd53c47c2f99ccf877890ee9e29e612dbf46fb571b0ff)
(k 7 10 0x2587f82f5db04447074923e4fee4b359f12c0e565e11c7e423f797a847370841c07ef490225e83a8814d4ef07d5365f3ed5186fd49bb82cbd74c0f1fc0a059fd8057daf351580883de9cfbe741a8ac84890b0ff1f))
(k 4 5 0x770ac7fe72cf8d8a11bef))))))
(br 97
(br 68
(br 40
(k 4 6 0x12d5f21f3944f30db9833126a0cb948ba12b)
(k 7 10 0xba787cd30f85633ca118662403278826053d0972a5634e9c8c19cd69d5604cd4747c3407c81f3a6c5bf50d41ef3e258447e6b113cc4f39f19e507bb61187bd080c9b9e9462923732f07a1f11f981a9e278fb08234f01a475e61f0f90038a0681aaa4e94c4603a6558f8d81a0dd561ba6b1753ff))
(br 58
(k 7 13 0x6992c6cab9f04b9f4f36f92f0515f78901ec4ee259131f608d882605045457dc6c5f981ccee54f35882ec5890a29e6ea37ebbb7c8f80db11d0dc1b8da589602869a91ea0f90187403ab7684b0d1f993cd47c19068be602cec7887d49d699a67fe0041c23d3ce7a01c0dd3371a23701ab2b61)
(br 70
(k 6 11 0x1440bc7d93a515f7890010d89088d8891a8f89121fe9e20b93c4b07f41d121adf208a253ee60223603b7c93c67cbc0680d894f11f1d224360711326a6258480c05159a7d29f0d23)
(k 6 10 0xfcc030889e63b826361a1ba780d58e55107f54ef403868e8010d13cc64190ff034030dc353cc1b01b95d180a98fed580ba78d8191fd612f3143606e36c50d1f1dd3))))
(br 87
(k 7 10 0x2bb9a5823a568898674b55831191654c9ee26e1842353108d82313570308c048c94c9fb2042369e00a99b8285e215582e1885c85cc528e5ca2eae0974a029e4a37b8bd47f278648489229bdc320d04aae19496883379558c21b8ff0c45eed32f230307)
(br 127
(br 96
(k 6 11 0x2f0b4cc7534dfdc5cec85f1f65ee13cce5120e1a33e7ae39448d8097a5ecb8b489a75703657017305f2e0d202611b2d06cc464a101cae26150d)
(k 7 12 0x34ae8445e2128b8b137e83b954289490b21c843cafe8917c50fe8917090a6890489868fe09c485704bff28bc41ae60cec4255843a0e92016a4b1570260531d14446f141510848070546c5f74acbd119))
(br 117
(k 7 12 0x53a588d5c31778c805548c8192f1dc660d2b85a32460f26613c6ddebd4dda2025ea095641a2b0ccf4089787525a21dc66531937b9b82fd30340d72844ccb4198d9de9c8eac7f0b82e9e0283a28c7ab7a8634acb1921)
(br 77
(br 157
(k 5 7 0x66072e5ab175723438898120498a9a5b9802115fcc5ab170b21f669714f)
(k 7 13 0x4464aea734cbc571d71044235308d3eac16b88261a5ea2585ea226f0443a1fe38c4803297ced25a46e613c3353ab17ab080cb9a58bd1901fe3f211d1b9a985e7307a6ee29e626985c221cc652c1157031734b1c43173374fef))
(k 5 8 0x910c95dcd2c1a0ae96fe22aa625562e0c912e61ba785a1d5771))))))))
(br 174
(br 70
(k 6 9 0x8c7e4229284f4ba2af807013f9572cbb095f47d57cc478809540313cbd5fcdf3a0fa8a6b004fb3a4a05e326150f7050dc1601bba5)
(k 7 11 0xde0f4f708c7e4333882fa40fe42d18eed2f48fdca50fab00f901e980663cea51f4d318949a6be6a53f713d960080d7c3dcef6dae401455820e01bff3a943cbcef0469e222794891548c6e3dcb411f48ff83885c9407ce408947d425a53173))
(br 164
(br 117
(k 6 11 0x335f5c8fa837330dcee009dc7c772f9610ffd286e2119982028082e3e172a73a9405e9a941ff1ff9be57cc3dcd3296acdf269f7879783fe0a6be63ec37a6084f7f112f5)
(k 7 11 0x7d43087d4df9c279bd282e388889611a10b13c398da9834950b14cd1690afca0b6b04411ab86dce857cc1fb738e661e94680348d546cae1f722b8230476e846c2985836d854c2d321ee7503293534537a501))
(br 176
(br 194
(k 6 9 0x1260713d2a2d0e7a695e90447f63fd1fc87e69cbd40629e578f7e715e230fe4c4691080c1c7ee9d1b32037cee93136c5feaf0116905024d215551fba70b)
(k 7 11 0xff8aa4f06d383c8c7e2078fa8d318978556f36baf4053fb99222d1bd53ea623ea7ee37a87ec65c982c140207e90bc3fca8fe5fb64b9185e621fce155afce17a261608c0fcfbbd207ed0207318db9))
(k 7 10 0x24c1a035f3348019181d7ce040a1554a0e09818bd278cbb4c52af4be4012acab092abd31055e7d301cc473a7d8463161ce6e033b1efbb7205a74d313dc7fb3a5a2f00b0710f4af45e1f9833070da72339))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x50004500100000000000000000000000000000, 0x1000000044000040000000000000000000000) :=
  (br 96
(br 72
(br 105
(br 153
(k 3 4 0x217f14eb2270f1)
(k 7 12 0xee193fba5c432109c81290f10aa69771983c404dee1dcdc1ffbfb22c7b6a1e75caa1e2b2149fec1987c4bc7fc209485f92f7276ad385399808857c07c8ced41e2b39e04aee005dc3ec274fba074c12b5502eed20a7fb1061ea2cd1da8d2d30f88d51482965dc663ff2207fd4e1e21647fd4e07010b))
(br 99
(k 7 11 0x408948f8861071d84e423b80c76215900e4e13ac8a80e1087c9dd67232e32cdeb200564a403808ccbc164520e0217e87886e8c3d6a8de3d5906cd21eb06044a47c47fc002b2308bf74e8c290a4152259adc9052a0806213d590f583b5)
(k 7 11 0x629e88866020e0770f9628083ac8330710e782c4f107f8058097ed19aa59830f88ff800839483d5554885640cc041f3d236a6089e3aa29325642709e8c0320f04bf65c0f5660d5a2cd1da827052f13b)))
(br 92
(br 70
(k 6 10 0xc7e64307072d29e1501e7a0f101ac97e98209819aa2217d94812cbbab85f0f883a18020f1178a7e782a0302bd20042b62c1e3182cb5a60a0439790ff070b)
(br 78
(k 4 6 0xe2c9d8323b770e40304a15030f590f5)
(br 74
(k 6 10 0x580854678543fc1c05030160e028183d4c91f52b00a0b0c805c0a5c651f05071103d4ca0d2220a05c08c81ea83b97e87a8050b1f993fc3fc0b0330ff0b150f122405a2d8814051b0359)
(k 7 11 0x54063e272d502a031f13fb01672078fcff856d52fb0ecb400838060382809c7c8085e29e6aac4464449a7885e2139641c7c04c0c1c1c8d88d6e7b282c83d4bdd5a11072b81e22f14fb304f3b33946cb372c7a9fec7fb27981ea8f5612fd050590f0315354593f90bc4c1071f00f16fbb34f107f5261badcf3b97))))
(br 182
(br 66
(br 12
(br 77
(k 7 10 0x8baf7487ee45d7968030d0f4578c00beb44c418c89c6313486cfe83f1050bf93da02a480d7f011e77d05129e826051281afe5e8656fd8f707fa0f3c3c7c0053c941f10539004151284a1e790359)
(k 7 11 0x35dd223281aee02a3234cfec881aef46036447c25122322ab20602b44620659e020c89f460f5b3066f4310143fd065f2204a5fbae028f8916ce244a20a220ec14b206ee0e04c4aee00c558c659193))
(br 52
(k 5 10 0xbc5dd3c211d928d8ca00a22210ad1964641a061083e653b93)
(br 22
(k 7 11 0x910f106819210053d613e888ca04c15dc4a01645f40503d9584041c590ec0382b2b08bc0d770342109b2c88183d3b13c322a0aa13770104c0c341f1543e08ae594b4623bc1c88d8b2108ec14191500e26150d93)
(k 7 11 0x6828bb8bc142f0b239cf19f4e0f50d77012cc541c593182a2ff2f064ce0368cb2fee089ff96cc0d770301e203590668c6702806b204ebf4017d178d1869caa71bec720ff9f722cbe639d5cf1475e28cb4f41e3247ddb05129c8f8d8651d82802afab2c645429c0c0226150d93))))
(br 94
(k 6 8 0x28c1c078f83bada36102f89bf41d0c0717b2d19882207f4440fef1808380e8605854155f157a7)
(br 22
(k 6 9 0x72020e0041d0c9e0090c774f0ca0e03592fd0a8221f10184494808050165070053c2c3f9553c261507d1f55426ee098261e3d6101014291303070d)
(k 7 11 0x3872888041f3c00838585dcf02c3c4591dc0fbb8580838bc55c09f11b1f04e0ddc3bacc4c0c1c1f9d98a8681601eccbdc06c14e5663e9e0bc59411366062a1a0dbaf053902dfd40bd54fad))))
(br 52
(br 192
(br 70
(k 6 11 0x11e79252028ac3e6d52f98f8060938f3051fb023027ea523eea9c8234a3243f6520583754db6a8bf4ab27f62c80bd52ca780e150d83)
(br 78
(k 6 10 0x310ae409e1e219072450c4467af44888bb83809480e1b0be0e023e61080f9070103dc4f7459fb80a1e390359)
(br 66
(k 7 10 0x7418910717d87893c06838529e0214b540bec3dd07ab3fb461220260ea838ec0083868d5074f1f002608041e041d8a47ec0f764ea829c8c1211165f1565fa128fe87c838087f6500a0e150d014897f190359)
(k 6 10 0x81028947ee520f984baa1ee09ee0baa1f30f000aff38fdca44f0143df54fec0c8197806dca6319037fb194a31961bd))))
(br 202
(k 6 8 0x2108a842c4a0e43c41a02084e40380acda87707108860d10c430f505338f88054f01c37540159a7)
(br 222
(k 6 8 0xdc274dc1c04374f391be0f735cfdce4250a8061ee07b87f878011799c84a0ffa2f30f705150f9759)
(br 174
(k 5 8 0x1acc0f0063dc3e43eecb2c8ac93fb036060892fb1fdbb8380cb8063fba7)
(k 7 11 0x1fa94ae43fb5cea83ea028133b0d07d5fed6a520ff616bfe05d54fb00a3f57fb0761b6a1a40c5574b24a6e40ec158407a828061aff7aa9ee1089424e9dfe4179879f887d59252649f75409004124ba9c44a47fb4b80dc9a7d581043220d6739)))))
(br 192
(br 22
(br 70
(k 6 10 0x2108822212fd0050103e6fa6c8be587041c2c0522247f47cc1c042c2aae0020e1b050a80f1010b4f13c2a3040c7717e837777f01070d)
(br 74
(k 6 10 0xdca5050fa80783a4c4f9113c5f2160a13c4f2fd05828dea81e0021fd078f4a2afb89e030450be90f12f901e1e203008dac84fd502c0bc46d56463cce90f29)
(k 7 10 0x1aa060f9b55720ec20682782865910f1111dc0a03e5dc341f303ca644041c614885f063b8643c412ac808184507014ec050ec7c57cb8303e6761e20193002ca4f0641f22a0180377010d09e3e2d00a1f37783911b97)))
(br 70
(k 7 12 0xbe7820e068a203b4a4c140b069fa8810302c27cd788288e48251a6040e747f527d8a21fd5981b13921c82503419d2fb2902216210685f01014441c7cc10c45820e0386ea8772fb07888403a055c150d0359)
(br 78
(k 6 9 0xe41cc901c7cc05159c82f8307ac80607b90420a1f300d66973c0f10640c54730387f59030d)
(k 7 10 0x158160f95c8ac6786c3c47cfa41e1ca061b0ee4fa4b5fec030380f8a038ee19030f10142a9e3b877074f13c14030ae2b8f8bdddc1f3c770d010bc57a0f51967ec03c3d5dc03bdcf0abca2f70043e405a307cc3d43403151b97))))
(k 6 11 0x36f2066fd0be64cb96a988216c85421f687a8299c10bb574ac0986ea82a2101acd38212e8df3c1ab9116062b59b5))))))
(br 105
(br 86
(k 7 11 0x4dd26b502cbc0ac98020088858f93a00a4cc493b5a501a32c88082a252052205019300400b7e8e44408b6e7c7ba6175a0a8ea021d415c45e22cce24a6a8285e3432e4edaafc86abf8666e6ad1b5d6a0a0101e2222e68c0571011f106ba8414173a520f4d29305d5a70f3)
(br 92
(br 78
(k 6 10 0x779cd2a0330143e41c1b97eb8ac80846ac37b8720f01594fd007c8372fd17b99ac8380ae202119d)
(br 66
(k 6 10 0xa0e5741c05373b02f0f901422ebac86e17da414e5941c1c8bf415c40409c72fa208e43c1409af8e459ea83bc5599381fbd5139c828388811056f7)
(k 6 12 0x1102c04dee0543c48abee2e84cd617456de608afe97dce4004157dc261fa55a2d882b01d6404dee36017543d64ac87982f9ea949daa0fd405163d59a7)))
(br 100
(k 5 7 0x292c8be27a00831c9a50013d52bc8439155c3b5)
(br 78
(k 6 8 0x56742bad0042a0ae98cf0708854cf0ae9d69e97634f24a43d389bdd64148083d015906c173c21150f3)
(br 66
(k 6 9 0x27c560442888828adcf488083a4cf43f8a20a220d41c049c511bdd6419150042203ed8021fe13988021f11ff910f3)
(k 7 12 0x1637bd2802bf8468c153f8453c6c42906e52b202388f880142ac46ca20ddc4deeb203337015907c4a20b9e01cbe34a00ac8079ff00b7cc882c2b4e71a7c3e885ae1f207c8897c9d00216be6be27a009c4114309e8c1fb9eac8798c92902d921f507200a793ff4f70f3c9290fa9ee4fb593d1ffd3))))))
(br 111
(k 7 11 0x152fe5a04e173e009e804c6c0c026a3d1f610d4532d104523e62008f237a5154522aaee9401019ee18fe37cdb5004a731802623e00da801d3004b403008f9e8260ba063676510c862328025600ed8027ba6175a064f22ccd53b136503008650306f020201ef262651f0bcd7fb)
(br 99
(br 78
(k 7 10 0x2208bc8b2060a84414018e8537a0e07ccbf20e0a8440c070f10f57b06d222454220a884220a54822c60e6604522153d02206ff60481503797300359150572aadcf0760b22bf236448440798c90f30bfa607cd7d9f3a7a5eb21e83ff9ee98050f39d2f290701)
(br 66
(br 92
(k 6 8 0x1b9d8062a078805276a8188845114cb2856414540c229640cca0173d561f202175141e9c9743d0f051107)
(k 7 12 0x544888818049f158be00d5b6cf41c1cb573400e688b6783939a8e8011136c4e299e83c1802888540c65070650507224ae0601cf60da46504e2a063e209c3767948527219d0237896f915646287fc45be450507012f08403fd845f9a07afe2a6688d683e21e606017fb))
(br 72
(br 86
(k 5 9 0x434828075c018900588b58048ba1b95d8eb11291f1)
(k 7 13 0x3c4a101f0432e2c7ab2088cf544a9e93cf98280a996c3810b1d91c3fc03a849e5409e7fe2c8e3b620f70c7cc07037149167c43fa0e0201e7cc07c1330446603809380248819c47c4bc00fa65203ac8082957a943fccc291f101fec3d532c5ec3595f91ff))
(br 54
(br 86
(k 6 11 0x3c40b010039e152d17805ed03b63046040c025a2b0563601db03c49101e302090a858d80f111013dad02a1107d64c147f03652220b446bc390ded8180f11101cd)
(k 7 9 0x44526a90050b9f004f58400948b20025b2252afcd0165983078804f47fc218ef3ee0e08891039f71f115e560141c028394da4f60c1fd0d6ab0f943002290f983c8e2992588b2cd830295f707013d1ff2f))
(k 7 11 0x6e7f166df6d53b8880a0eeb76c3b5697980a83f58ec43b838ec143fd7e4028f436298d5119143c31fc8601004771f72f300322a90ffcd254038bcc0abee5f61662c1d8286c5e62c9fd81fd011d959c87fafc8ff83f9085448eaac4c2207343b5a22063f82f73aacc3d1bad11084fe659302276bf20a017fb)))))
(br 117
(br 92
(br 103
(k 7 11 0x50fab183901cf1839ec2088c2b14518c24df456723e27905cd114fe130143602111ff0722fbad1dc02c58e58c3fc0bdf8f3c010e58da5274e01401cf391ff2d14e1f1a1229fcc1016844c2c8fe8aa07ca2b488a7f508ab25ef7202099aa1e9a49c14d55caf8d505391197)
(br 101
(k 6 8 0xb2ce5d2d467c5130cc336909d9c54790c61e243692e99c4406cdce4c5218ccb5515f25c3db55901)
(br 107
(k 6 10 0xaac77a0ffbb99e050f983b620be7ab34e1ff0f3022b495415dcb45c8e41e3d59b50fe8a348f980f3271d0d25f1f39105f9d0fa8f986916b18776fd658cc3d690f3d518c3d0f3270511)
(k 7 11 0x8a0f31ff1023b6a1ecbac80f3055e922670a3225f62eedcb938d227174ea0a451743e97564972705175145407acb5440dc8f8e08696ac88acd58101e4e0be1f41079a7eeacb898181983f47544b8cdf49c25c7ba322d26711))))
(br 94
(br 78
(k 4 6 0x43ad1764ec8888ec67876cf299de33d)
(br 66
(k 7 10 0x9828530993af869271e8e4912eaf81793dd87ad20a22148e4750d8ea1b8de7a457c37b7d8273d6905010947a3e93972150f41ec187a68938fb7d8784fd05d50304ece0d8557d91052887209c7aaa0aca22766297c19c6c3c45433e281827c51b84537390157)
(br 192
(k 6 10 0xd265027050172d8c3c4440de78aac6570a594045f1003579a2f8827abcd8f36100f0527558011f58d27c73a2ab543e6be74e10c65adab1ff)
(k 7 10 0x6a8e427c8d754d51c97d979809a0eaa7e81826351483f672220e6ec9229ce4ac2f8188ebb1f531c1b80959ce6ed8637d2b82a060fa91ca70e948881d9d015a21e022e95c21af8ba72223b82c0c339c80f68fe3e8ba6763176a44457150165f37013527))))
(k 7 11 0x48813a70f302f8dfa0a661e619da889520a44a7754e687983acdb5014302c9a938f40c351e8ef9a02008544fdcdb5570131b030f444591c88a4e07f4fee2f9753d01324088d85259013d1ff1c67b4e314352c8e76f34a70dd5fe48beb6d56027a028cf9f1317d3e3d1106e6a3d01279765)))
(k 3 6 0x66272f6ec440293))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState (140 - 5) 279 (0x450004100100000000000000000000000000000, 0x1000400044000040000000000000000000000) :=
  (br 86
(br 112
(k 7 11 0xa0b5302635ba8ead12e84e45c400a5fa7528879b8948892638ba8ec078984dc304364f37137750c230d1c49729d149ccc26f2616961d61605710dc0a0a4154c040086f821600afa5982429e22489bb1721f5374f011a6c644b4d82374f06d12164e9fc5f96344d0a585f93b030d)
(br 92
(br 178
(k 4 6 0x2744b8b3743cc3e8292c063741496030f23)
(br 186
(k 6 8 0xe21543c4441b859c41a9e11cdd2c1c88867a51fc8a138b3b4461e974201cc088b584c640fa552e47130d03)
(br 188
(br 66
(k 4 6 0x2a782a1e2066747ea7111037a13b4b)
(br 194
(k 5 11 0x57d687891be83c7e22f83f744f0192cac1ba587c0d0c96ca84b2b1f88030f3ddc3)
(k 7 11 0x60e2de66e969e61b0fd42b991f88788e62b0798e65b860347c088c96ca8068099dad422f82a0a7e22051d163ea00d9c7d018237d1105a500fa878b5c08dc030fa8fa1101d2828ff8015c4be2b4f068f832112d954fb)))
(k 0 0 0x0))))
(br 202
(br 188
(br 173
(k 6 10 0x441508828e20a86c159302a1e2461ac3c475710f34f250945c9f42d3c0fa0a9d0f34f7106824c3cd3c2ccd229bcdcd2c11859560bc30ca0b2376f1825097b48ca101f69f6fa1ee2ffcd5301)
(k 7 12 0xfa7f602d60464382068184f0f332c1ee4603420320d89005946683cc0c4222a591d0b38119f1264f253189e223e1fd9273a5a18c22320d6fa5f114f0f31f45fe3582101e7d0d79bca717c9682221ad02d562f91d69f7479a08464214f0f32305))
(k 7 11 0x340e844c03008289611054a9b589653455503ec3411a80f3413f50340f30b473701046190359e840c8a835740ee44b01e2a110fa0f1593050829fa6699a7e27f606e1aa64b2d0169e1e60641e2530b0687d4668587918082a0c88822f211845ac190ec9e60b0da103bb))
(br 212
(br 72
(k 6 10 0x10a8e20100211718528842930099829463c80ae202808390f18503c69c442d3cd10a86b8139102725fe8659cc0d695a1fd1d0ba1354ad5fd02d3cad970510272050119)
(br 42
(k 6 9 0x12c220867452c13542c1402f8a351f0b1949e0b1fa94873171cc171b05a79c928810b22820c0859021ad61e42c0a3282c1a4ba10ada4e406aa81a0b3f52901)
(br 62
(k 7 10 0x1087d3b50aa43430d181fd131675b225a27c8340ad6dc80ad6dc94cb8c8183212dccca4a0b82c98ca39836e4520c81911a905e78a7f55318c3296720232a7ca3046e41fd399c83fa53a632885a9111f0b)
(k 6 10 0x1725ca7b89ee02f4c190ff39ed004160587d45f605e994816002169e227fed1f0296a87fc3a39030e40464b44f13c011991004342364c329dd30b2b))))
(br 72
(k 7 12 0x1822882e852c2fa75aa6087d0f137392504410444e754119d050145ce98054ff358888c512f2769c2c053c059bd5e4150bd5a174237a9d4140192cbc6613c0a5fad0b011903ea930507d4290b010220a033b00c1f5050140401028ff80202ea8011d29c3191f9)
(k 6 8 0x8b541f7052e842c1aea9285d40846b93c8983923150d01437abc8a81cc091952812d111903))))))
(br 94
(br 96
(br 182
(k 7 10 0x20054c7f4ea01d9896c6033679a62668e69c1ccf91ee5f11978c7cc2310acb30719d2c1b0c92ebc010a97f5c318c844024ba101e23fa0fd0dccea61f8829ce6bf98328917d0f111070c6322443c43953650105419050397)
(k 7 10 0x2741497ca7b85f61dcb8f8060701c3c0fd00e220a2b1f500208a7f97f802e4858024b2b1f50020ade00879480fd198ec39207569c0cb91480a72222b419d6b1972c206321e54372408dce47f294bafcd))
(br 48
(br 123
(k 5 8 0xe7b6d50810b01b91cce443ad10ce61aa39a70765cd2cd124324dcc288ea16a9256527)
(br 129
(k 6 10 0xfebea39e17e51ef205808760ec62a89b003366a631e02a366e0094e680b0127a90892571288517301750609d8391203cebae8897c527ea74e429c95cca2431593)
(br 117
(br 147
(k 5 8 0x26e3c0dca4398bcd0e4be728e4dc2f9ae89380f1cb1afcb2866d3e78aac61143)
(k 7 10 0x1c8aa4ec6761f49e3c8f0cd635687826027660a6baa0ce26c616760fe98c137911668939aea8261638d864e1a253b631cda7650306ab19a4ec3c43b5100baa3b8fb4e508158f342ea9cd102b1beaa49c635f965045d1254157405a94311))
(k 4 6 0xe25301036e28f00405716307205717511))))
(br 66
(br 156
(k 5 8 0x298083206032060a0bf2ca024b39cf00e392709632bf3222b8061765cd)
(br 36
(k 5 9 0x192739076320a20862adcd09ce4138ba1319071d828195c832520ce6c78ab182765a7)
(br 204
(k 7 12 0xa86283cf8f0330672017541788837e3570bcec2e0e73c138b19271d01c763185d9409cc73ca6339a1d45ee05eed7419166f78419b318f4582f6ba0f3412b3c1c2f838675d123a4f3ea344d56f36bbbcd5838f22c8fd520c9f3483393ff)
(k 6 9 0x6da2f340297e906d55ce7c78318b0f20e2fce82f9d2912f549d0a97ee63c2713a0adcc7a08db290c62a0527cd493ff))))
(k 6 10 0x27ca45c9aa2b4185308d5023aa823ee3a1c924392bad8b04f785491769ee6a3547dc38c29ffa0c78392b5f9))))
(br 74
(br 92
(br 77
(k 7 10 0xf21e128742a1fa0640c010e89b010b26c543c514031309607074051c00a58025789f47d0f79f30f11c44bafb03a021e2de6726e07a6c01e29e199b0f1f42f9f5941c1903ee35c4e444371f5c43183e5941c0701c3e6c8b1f5010ec63190305)
(br 59
(br 167
(k 6 11 0xab3488d0ed3ee94eb3881f244407010640c044649e2f839c80789c422839c5253c7ca707a9187cd84603cc462fecfb91447b4563ea1183b1903d5)
(k 6 9 0xe89426b15b96a996676a9a4d6720540c03c1004791d9cd2c06864d8749b52b442c9b150f145022019b408763a25af8138b07864a2a19c843079b150fd))
(br 167
(k 7 11 0x10c43013883ea2e48eba502f245432c7ecdc043c406022324f1f41ce41f03d48c3e6c230044511ed158fa84603d500c318c813d7d94e43ea0234d3c3201710fa223b034f31da3f164be8eb230f158539187cd8fa00958fa81e623d50f15f7)
(k 5 7 0xc6b00f047f42a41fa320712194043a128a98a07988c7d41f2190b0f1))))
(br 100
(k 6 10 0x1c93e520c968334a001199154c5829a4464319485dae4fec3fe96a404b412a5833a584b190139a523cd)
(br 96
(br 72
(k 6 8 0x218771b4f0054f13e94e43fd460ce7696032f354523935414f68fa8fc83ea0280e6c0339a50f5)
(k 7 10 0x1fd0c8784b116044b675f30fd896050be04fc4e5723192c0624e9c7c5a520dcbe4912cfc4070fbb5c8eb24d940153a729d8cc118c14be6bbb14fdace0943c407890e9cc60a1e43c4ce32808d80b01533739a5))
(br 72
(k 7 11 0x5218013948802318b82a780208d88c8cda3005629e20285f74f66d191fe5f24f1ab03ef3fe4f14f880a032f7d30b10c760640c546597987d408cd9a828012906a0b560faf23f56aae50400cd9360a6a62163f2018ec0c819fd8070145d3eac0580e6c9b3531a5)
(k 4 7 0x567200e5d62410ca7269dc9580739a5cd)))))
(br 70
(br 92
(k 7 11 0x739d30e307389ccb8588cedfaa10b0ce4e808585606720e02e34649c9741d0c26c16974a0042c3e858789c4e53c3cc25c98a51a5279a008d22272ca0e0e2ae020faa84ae061a5a01c0c2b4018687abf993b343c0581f23bb282c1c04650cb2e0e22054340d2fb033923)
(br 100
(br 62
(k 6 10 0x3305867abcc5ef863e2d004cd8c14cf8625a0a52c4bc31f930e4258864cfcc0fa9484982d29ce788f912c9e4cc3462fb23)
(br 42
(k 6 11 0x29a86b3a3e06b3a3f5e518d13f503724a4058f80b1baa44b4c5f673160d93fb351269d7d0b835040692e4cb66c4e39a5)
(k 7 10 0x18c9926311f0545e7712d1f3264644865937f306c4b932d034963a97d91ed95e2d3524c2fa8ff5047c00a091dd83e3e8ce05ed233903e360f859260d463263e07e4f4c068589726474611875230b2fb06b3e0966aed9313aea44a7ca8f81a25c99682ff291c8ee752fb235f127)))
(br 88
(br 72
(k 6 10 0x12c3acfa724a0b17388262311216529c8381891010940231828b85101258a20db18b858149b80a44d30b055011b05714f08923938e404514c99cc62e289a489170b12dc4150343)
(k 6 9 0x3fb9e0eca3293c2ba3d300c2b819ca5c156e85d03ed039010b5f3055268c8c0580c96474a072020fcd9e020e004fe79e064b23cd))
(br 72
(k 7 11 0x3c42c0085818160042c1c420581e280b030f90158104e2a964267a2447c97d84a69d79ba85803cf004258faf584b0216eebfa02e252605bbe2821050a82c0b02ddd27461f28607883621e78862a4218486bfac50b4f)
(br 62
(br 182
(k 6 9 0x498ac2e8985434960686fa10543694727f6069667e629e7c182194f3c05a19f9ba80d07b32fb1940b0d002ca2105496010b9312c7f0db3a3)
(k 7 11 0x1b21f2f983c6c8fd81a1125e494801c0a28252b1fb3900a9fa07e816ec0687e8420a1e1d55c0abaa4d0c6549accfcc9359d88421f9ac4be0d657f30014302cfcdd40db32fb29db034034fe45f22fe4926ec7d42b3b5bacebb0110f7c901b5fba5987d4fbafed0539a5))
(br 182
(br 22
(k 6 9 0x4f01d94040380e22ca21018f83f321150375d03b281a46c1c4c2a061a24bb43ea158f8e40087c9846883bb8962980c9d18020c41ddc57752fb0b)
(br 52
(k 5 8 0x44432102a1a06034a74a1f0860a53390b01a0b6f10c890fa85d2816725f697)
(k 7 10 0x10444206b2838cb260a82a1a0631acc45930a6721d6874ebc0d830b00c16028eaa66ca89c97d926038880e932101cb8510687c8031501bca29b383d9800c1602fad10708406baee0082aae00b28ba150d93a3)))
(br 202
(br 52
(k 5 8 0x29c808050aa1aec72420a71ef36218340153395d8bb4306966a65f6298e5761f52f90b)
(br 188
(k 6 9 0x9f6508ffeab375f5006f3ba00c4215afa856ff3421080f6427dbfc8253702afabed7800a29b899019b0446f1505ed)
(k 7 12 0x27dae8317759a4f1406d98a8018587c9dd665f602ac6162ebb807662183d1f26f937f3096258345f621834a65f21649b2a0815eb3cb7ed8061eb362e8bfc298580d04de2fa8020f5dd03d4fe43c6f1f5bb)))
(k 4 6 0x594821290fa83c29971f))))))))
(br 66
(br 92
(br 188
(k 6 9 0x11190054f0f95987883433b052c358140e1e222760c70a1d38cbc1cd51788b280230684232201e69e19110571)
(br 178
(k 4 7 0x7161e6005af3bad07a81eaadcd23)
(br 186
(k 6 11 0x189c9daf47096030062a7f60092ca25ffed0d2b4924589cbfda1e004061a8e3e07897d639a04bed8b23868198b0f31d)
(br 182
(k 7 11 0x259d9c4150f2ba5f5107665451943a360897c56a3a60e8115d51174be1fbb60ac366e2faacea380a1dd6827b35263ccaf20681e225869d995540d66b8c58070309d0f50ea242276014136fb070df60e22ca1bec3a0f565044efb47c27cb29da1b07c9d8779a07f566358fc4bb5ecd3bad230f)
(k 6 9 0x1ac565f01e63a0a97e76c43623cca3e1d51470d65d03c4e2286cc34245628f94f90f565af1f0f)))))
(br 96
(br 182
(k 6 11 0x3c41107122a90719ac2698659b2203835dc0594328390817b9decc9d19050f2322a00a26150f0d0301e24a210cf151907d15b30d03ad01ca980b281915194511905032f)
(k 7 12 0x9e03c4ec42031503c4062191002838880a061e0340ee41947f40220a7e21fbabb307129c80684c0f05b3318194e685e01c145f0f72f88bc3c0f29029032f0f306582e681ee3e1d8be2f87b8f87dd8dea2cf340d1f0329addb))
(br 88
(br 182
(k 6 9 0xdd269113c147602a4c124147dd3e220e4ac050be0e6e1f41f44d40594328382a714b8f033220266a322a0cf3565070c72251190503)
(br 112
(k 6 9 0xc0765288cf116e452020a55c3296be00e833601d0441c92907963415d8c6522233d9413190305144149e42905190315)
(k 6 9 0xe5a66f965072ca6a2580cac17388e202818c82aae2c40cec3cc0300e74034700cd41dad19a018d43ccfc4014d7343eec014658a060ed68688c9957f465064cabfa8e0fcd29db)))
(k 6 10 0x146440a154f2c4ca23af89d3b9a89daa0a3c8a8c8d522c8f729d2d0d03b93b5432bc9becef736632354272f73ff0ee321e62da9cd))))
(br 58
(k 6 9 0x5a9772d522d4a0158cd53ff354d41b12e3cb4c41f61731a61e63340b0f329db01401b91cd286e1fa93f50401471075431b88047f4b298f2f)
(br 188
(k 5 8 0x2202e84f296008c60ab982d2919720294c7ec077f30026e05a52f0021e2b10547111055f9)
(br 176
(k 5 9 0x968212ebc73db230467d5492c0f058bd7a3c234788e0fdb7f32f)
(k 7 13 0x208350787ee08a10f4505d91a506611b78026a6e363086b0067c68c6a0f2f531748f1517e4343f53f4298088f455f917a382200574016b04685cc058383ed361d8afcc58af611184b23479f883eec234583cc6517838461638afc826239b8168a9617d5)))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState (140 - 5) 279 (0x4000050004100100000000000000000000000000000, 0x401000400044000040000000000000000000000) :=
  (br 74
(br 92
(br 77
(br 167
(k 6 8 0xa50247ec1fb07988cbfc07d3f5a6ca1d854020e5391a092ed3104ffc08acc1cda00871ed114f1f03d44fa7230f)
(br 173
(k 5 9 0x4b01dff41fb04a03cf9878d2800abfd3f2128035f3e6721e2828a03f772a508c7e50415470fd)
(br 119
(k 7 15 0xb22b2e40b79410543c59159aa2abca084a1f1f62cf78b22ff016f2822c99c2a1e1f62e504150f5ff15e24a1d00452a092ac8062cb6494543f41f53fdabb2590fd811d96b964008fc592a5d92c87eefc41d0642ebec594f79f3022f233808fa4abee6194fa65391a0825150f45)
(k 6 13 0x1aa27f965ae6bcfbd7d9aa357667ccd59f77fd1f8a94d552e48474e11a081100f64259f735c3f4257fd150f074170b0a84634d044f1f02c8c3d14030e81903150fd13))))
(br 167
(br 59
(k 6 11 0x882abee450f10553db34a2d6943f1478b7fbb72407ecfeda65a232ff006ca4bb0c0ec4c0c2a014fd6983801838b69c8d0452904ffc4b8fc7b4d3411f03d44fa7230f)
(br 41
(k 7 11 0x53878385f13ce45df4f20545609295f464ae8aca57d9f907ec7dc907ed933f21f7253dd14e41cafd9f40979410ffc6d0453c7ca7230f0f11c4ab170028200a84324108c32a120b798f24f70fd0f29c4f17008fa1fb1139074f3)
(br 185
(k 6 9 0xa514e461e08eac0107089c8208f94e461e558020e1139afb0fb9211a0882230f4f707ec112c87ef2401ce47d4f70f127805043902247aac90f43)
(br 197
(k 6 9 0xab03a7b864c080e2a11390760e821f4229e1e1e214b8611d38f2590fde49c80e820aa85aa1797c1179c90f43)
(k 7 10 0x2a2e070880e332782202038cc9e0880a7b8076927822037e28604a154fd27b83e5040a8475c11c90f05c08998041d3cf2c170182201070d203809c8028208f55921e8609e9ee1e558024f0708a7987941192d208809c8112f9e72423d50f435fd6f3)))))
(br 185
(br 59
(k 6 8 0x186d3118d34113c7c0b230f022f233808fa4a6194fa6234133c230b0a87878823a7054b21fbc914fa6234105e15c90f43)
(k 7 11 0x231e40e82278047e2a500c0392a700c0300e4a9d0411858794e17f74a5edc91f504150f0fd89355d211d387ec7e26f8bbbb920a89694795294e5e8ca07e91f72f329f4c46820e84616150f0f1))
(k 6 9 0x1560a9641c1d1f73d0c0313eacf20a8be1d0ac78be8021d094540112874b236494567e43c57dc111070c20a7c87874071513))))
(br 102
(br 196
(k 7 14 0x31a5504c4591a8922f4c50774850196694ffc55d99660a0b022172a002be060b0aaccc37a325669401d575f7a08aae54d4046553f556922cef45f631411f18c52b187f80f1633a47fec20a81e2160bf4f3d23ff611fbd23)
(br 210
(br 202
(k 5 8 0x6f1be1408a7f922f277730826f250a81e4947e504df0aad59)
(k 7 11 0x50895bd4ea1297e87c471c8721fead39c8882351c8283acfc286a1a8f8e4411f90e7773dc2c08ca402f7984ef4f989aa7b80b130a93e5247410d447028563c43fb239fe804e7af8b92fa986a8a290baf1f07c1f3507c8cad11ee9cde962e9041dd0b8508c350130b7941ddbdd5))
(k 7 10 0x154f23f600c4c037a83726a97ad55f31737ade65a5daa3f67218815315f3f9803638537d29723942803cf058f9723942b18049a8fcb986a4707e49eedec22091c3650472e60fde9aea80095b78034127dbe140072db20cbca083ccf887e505fcdcc33428aa7973b5a5c3)))
(k 7 11 0xa5be3ebc858130b239fb8473f72c756bc6f07ab241c87ab26bc8c0484a154702402ed3906ea613c41c140b0198a0ad441590f306f33fb390f243174110564414f99f5208c8dab98019d87a8032fc923a5)))
(br 66
(br 92
(br 188
(k 7 11 0xc82e1b5a2064441c3c405170f30441f2475624411054f01e63a322586b882f99e8a020e13c3c4450733c5c9419065c47d3388abd25071165024710c891671f4ba0a0e2230684c1254b3b)
(br 196
(br 96
(k 6 11 0x3b2ead680db301d62d3162af11f883c8835941507e322ca069da08bf9e720ac87a82fe7835d2ca59a7)
(br 48
(k 7 11 0x2ec7884f1fe4701165115a28f3ab7387a81f2719502857fead3a0e077b5e2ac0ebfe13d94285c53cba225691e0fcc3d5971403b3070505e91c1df401d5ecf3b257c070072fde70f559ed0cb7a38b552a3680ecb7a32e98ca32deced78bd0701d9c2201e2d159828397d8285660e0a5e65f59d8f41)
(br 216
(br 12
(k 7 11 0x94d612c798bdc4892ee8070897e8ca8bce5e83f608ea80f1073cb0ef47195dd023aa2f4a805073cded7812966fa063c964aace0e0a88c79798957100e6b0f501e54ec19bd023c6023420a5e6038457d63c02b9e3ccbea001bd0fda12f3af9d)
(k 5 7 0x6980d1fb6ace82fd22f38ca0fdb5ce87a8f23286676f45e8280d6701c070fb059d8f))
(k 0 0 0x0))))
(br 200
(br 95
(k 5 8 0x53ce8bda7db07ec1fbe901c1a5b1e82015258f07089947c069947c3b0f31d)
(k 7 9 0xd0062400868010d0fd5709f4e035063dac010e8541a1e2498543b4101a3e1d8798eaac03b281e277a623c150fd57004418f0355dac0d0f19db100ccedb07e81a3c8788010d379d19522328131e1a5e8a8f865194347c190f31d1b))
(br 216
(br 186
(k 6 7 0x3b3887671e900eaa798f13a4eb5c789d8f95e704c3a6099c347ec33a580633a8acd7c5515bd)
(k 7 11 0x4aa265b441446015e45f0bf7bb60041ccb1e17c3f40b1f6fa01d7c0301c17573c236b3f10021227af89f1e6388ca790b8153ff19bd13f570c25002bf7b920340ce20380e560191b2d389612a7c84f0506be81f6032585e45115f12c6319098f9d))
(k 0 0 0x0)))))
(br 102
(br 94
(br 167
(k 5 7 0x44078fa487507881e88380f1110c55a0ec61571ec50307c15c507d8aa21b07b3)
(k 7 12 0x549820e4b02542a62080e11328fa895a06c1c1705f2c0f1f3c51fb30ea0081839941941c04963041ca6063fa6308d5a00f147ecf4403b29c8070101c960ee0e47ba8f818894786d0a82038fa8acd7c488386ce73c0880d04850ea3fa07e2822363e9203f8a63032315))
(br 178
(k 6 12 0x1080d947f41f63916659a4cfecd4b349a086081bbaccd20d472a21f6932fd24cc2648060e479e0a12cf31e04c0c235604c0cad11659108c962240f0465090d)
(br 214
(k 7 12 0x52688df0fb34a4d920a6a0030f3158f470462a8f00bda1fe470f035bac8b1ec90535055928e7fa114f21203c3d50aee5c814840f03cc50aca00f155151bc6a0a1e6114d40db907dc08a88f879221ea28ca98c7a080a2301247566539)
(br 58
(k 5 6 0x771de24211dc9e2318f5100bce06c7c9c060f3b3)
(k 7 14 0x32c286b879b786e77350781203bb91c1e3e1dc0c1200ddc7dc055c83f04030d145221e6831e478ca8f590c4054888b660955c79a91c65194fab24727065232fd1895603f4bfe296883854abbf92fd0142a8a311f08a03230592502b282f7918f31410f0f5)))))
(br 112
(br 78
(k 6 10 0x6824b0418b494c20e7752318065903e4ce2a0e0398c355c389782b529e01c0761189a86b2f71896822114441400cc6f4111ffcd7ae3f74265996d6f2821b81e6f3f72746f3f70f55919)
(br 88
(k 7 11 0x114539113cd1070503fc110053c2f8083cf9fe9a86233c880e2a1e60ca4fa70062a1b922cf0701e7355914cb21d9de442aa88a80aae80b66d10305f1fd250280e780153498ecb224c173c3ff0a69f2b93127e0e4407028a8c81e58c144437014f41)
(br 80
(k 7 11 0x48c82a1a0a6a3f61933a76cfb79da8e044023222838d602a289cbcc051fb3501e68e157225c8fdc543cdbd3ec5cb783c04546441a0a206010706444ca0a6b3fb46144bcc4b1dc079c9f172021e6de0f59)
(k 6 10 0x2a0c00c88c4ff68cd45106e8cd1096ce450632c0cc53b8098a08010054c690a86b020125511f00f115574b09118822839fd35a3008d09ffcd6c7228319ebe0053e5260a15314119))))
(br 182
(br 96
(k 7 12 0x4200b2802061bc0cfdc578782ff393f72f01a29f28082204574ce76210705f3248f9643c0ca3758027d593446501ac87f387a83f137f8f8e7545695c1a060220f9e0d0040a8a2fd24c8a2fdad65a700ade0167f465a7a3007650f1f01e21fa07f4054c070539bd)
(k 7 12 0x32e2818e253011e4ca2e0dc053c19018067604baa3ee05c940256ca0e096020a87894e7f503070060e76344941f11014393715e6ba2020a20e0a2eca4f875328186b1d17cbcc96651b808010feaccdff9e53073504c39012b19bd))
(k 7 10 0x248f8be392b0bb28392b19274724f0bf5941f00a1e214d9404e6f48c230e839230127978ab2288a3f75e27eea817570075e13008c8029e7ee0382517245c53e9c0708a3f74187e68c252fd3b0322a2b99601199103230f3)))))
(br 78
(br 58
(br 117
(k 7 10 0xee4e599660acf21063d3272f29c4e25b0c1e62d3b5f903ebf203ee6a5e66f27bd0329d0100c58979912de1fa018bec0f101b7a28a81532cbcf143b0ce88293a2043cdbc79539dca152854bcf141dc659c4eaf80b052c3b8ce8c88c22c55c3312309985a1f5f90d8f)
(br 89
(k 7 12 0xbf2326d0195fb031b4857c0cc78ce2789e1fa1e2bf237a741e0b864dba20c9b4bf34a3e63fe94b9600b454a0663e8c3f53b62479b4a6443a06c320d8121f6254b8f1d86d06db2c632062a032e23b5f901236608543cce010183e6274b4a4151b0f18f0d)
(br 75
(k 6 9 0x185e862cf8c33c300c9e172fa50cc0db9c8805cf03cf22584676446462866453c0d9986c7891116d)
(k 7 11 0x114be1d04a1e22a338323b478788683b5f9d310ce621d280da18a8cc078b981ba533918f03b0f2463d057e421d2801338f12c710f31c47d7e53c06b020b1e02bac154b2706f7301a51909fe078aa83c54198a41e36598180a87a890828ce478bdc3c4b303916d11))))
(br 42
(br 94
(k 6 10 0x122be0f894543c9c444c63220ab4c21f07007af2bc7e4d41f2fb3243f29f6f2702f30458c642e318c60e173ff410c643071f15afc80fe48bccbec2f8f98220a9fa1a8152fd3bd5b233e2b6f6d)
(br 202
(br 100
(k 6 9 0xa8d86090a0806a75c4d4826e622088a6e1f456758c13e9c25c8b89a81e2078b68e279194111)
(br 92
(k 5 9 0x297d8538183879411101eaa70ea083c7cc3356a9c6d3f40ad251c3347a9c191d419d)
(br 102
(k 5 10 0x2b41882ac75a31c2998471f01907acff28bdc3e85411145ee09358f)
(k 7 10 0x3ac443ed884b91068f98f200826442b26ae2b882389a8134b0f34f3313a1ea850fb89d0fb87a812c231350440e4713d0467f283e4d47c3b038134b4f0f3a91148e13b524e868d63ee1ea0feb946662820241f24eafdcbde0ce51c43fa5ee626a388112fd4f30f319))))
(k 6 11 0x9fabf2007894a0c7b78fc84117c314283cca5bc1e478fa33f70446112c3cc3e068564d5c6307c6b22277304f710f35f9a7)))
(br 34
(br 112
(br 117
(k 6 10 0x5b524f2b8babd07c5a1fd5727be80c95d524ea7e879b783cbd2f69c5e6ac20065eaebd026050119cf)
(k 7 12 0x548659eb20c8a8321a096321e61ac3f662bec88340cc89080d045e84acf0ad4a5884dcc419e442aae2eaa434c1174053cc10a8bcad8fb0b45ec201e78cc4854a18a9b215911c53c13cdaca9611141f9e0a3383e446147e9bd40fa5151911))
(br 182
(k 7 10 0x6a278014f004642bc661d30443eee60af352f31f03cde621d8678c27c4466b6f45095e3b202e49c8088540b9e25392ff0423bad5e842032f37f83e0673c2a0de356d78780f35eab4ece6036f23)
(k 7 11 0x3659aa4442cd52373f93500c27bcc98037d128da09893a5e0e61e206808d8963b054850c188c82a1a06462181e2a12c1c867603842465f5a1fb8074e0020e45c953d78060640c1e941fb85f920e294fdd92a703230f3)))
(br 112
(k 6 8 0x307084214f037661f002679e0e0a278966e2c476060bdea4cf570f1071515c03abc98611887a8c22198d29980f507a90d)
(k 6 10 0x462180e0d4e3fa80c0306f181e74e0ee5fa054cf3d0c055fdc960e775a00646ad2fd0e97d2862054723f61f9823c908c3cbf4b3cfa501d6839c905997e918a8780a1506a0a15c911bd6d)))))
(br 94
(br 96
(k 6 9 0x189853dc10c1e9ce4153b98c17c12ca030f00af4d7878fb0b687331005190ab783d8465a7a3)
(br 102
(k 7 11 0x7fb9203c46cc62b6f03c6a429fe85fa058d81435db1f6107c17b8fa38ca7231b781507259dd260546cee3fa0d41c070a9421682c6620780a0b3503c03858220a6a005866bb6311f612f93a43909d1c1e3e2b11c6315b7c286a3fd18c6f517cb55723ee0160217b9e906c4b8f0f413195)
(br 129
(k 6 11 0x4706216026a4159302b274f463acaa08c10b1820492806a41593a301615933ad39ac78c20e33ac307bacaafc875950073531a327)
(br 117
(k 7 11 0xc60e53abef4e614a86a97ca8801410f0be4d45f17c3c4095c0c9d014100cb31117c6e17d474404d69e3c0f062188fc97e8223630d482b266a21914c60881c9fee4edd384a110166a4702cbb3fdc9db61c34a93803cf0158c65610571bcf955f9)
(k 5 7 0x61c94a8573ab188ec2955f90c552559870c639527)))))
(br 70
(br 96
(br 34
(k 7 10 0x532783714530053c1aba06836962a02abe62ff39006921e078022fd39ed00186ae87807298a6de602735e1e54201ac838ce2ade4e164ae010303c4c519c1c0c4b4310d3c2258a06226bdc67d99301530b0f3)
(k 7 9 0x18a16a64b06c0f90a1822169e598693a37ac8590fd6c80b5301084a69e721dd56652fd03343210a602cb9e0020eca530ba5ad19e432b818e56287885fd62808181e29e25a18a572a84a53901530b0f3))
(br 92
(k 7 13 0x60eca318582bb18b91e126820d9ce7b2838e603b28696839088385c0b0022f32287cd638a064b0721fd0b0a8bab87204645c45f0e4442d3c3cc0b006730d2d002160e5a43a0ee28190c28a395c5c17c1c39110b0232205714f0f395)
(br 100
(br 42
(k 6 10 0x6597cb2ea0bfb75e009b25da53fb4f1941ea1a6a316442193245122e0c6443449909221b1e823e167643e928a83501750d903632746326271712c312bc98c665910d2d)
(k 6 11 0x12e4c49a0ce8068968263265a1a857e99a8f8b49c01425c998d2a753c2598b553a1a054dc910864d3c1a6a2d8f0a227c489c06ce800c4a7834d63c7c270b922330d2d95))
(k 7 13 0x498913b808580281004b2be0068cd48ea24992616960a20e029e24c1ce34fa7a5444b886343015c4448f91f9817a610c444993c4d45248859ca67e2ab81d189147808ae072a0e0555c9e2b80c160e058530b4502a16871218c540db18597c8334f0555c070860633890b95170f32f))))
(br 58
(br 68
(br 216
(k 7 12 0x6887ec2284b0b04aff3b54d41e4362522038d989199b8fe6f3b66c9b3ba6f3653e41f63e74a19f9ee40ba1f61533056469468c8dcf480b0dc4816ea024914f9a5d5c300725c4884910b1f70f)
(k 6 9 0x6a8fd8c36f02c12114dfcfa2c33507dc3d3dcd902c4fda1fcc7f7b6198fec3a85bf9e189cd41e009630ff0647dcd4c32b12c06270f36fa5))
(k 7 11 0x1537ce7c494a23b7cc883312e44053c22404a6169163012ee08a2489032986885dc9a26a0aa38397d8238aa082b4a9e2a205c2428acc1c44028a22a1e24b8f2443629b183217b30225fa791e53c40744a878d442c9c284b30ffed0f079859a0f481dd441ce40aa8a3938185eec35c88a8939735f9))
(br 42
(br 178
(k 6 12 0x5a00e669f13f45fe196443d40297f93f43e60287a9fdd2802a7e89e735f33fb1f351263cb9922331e44c7f40c6fb0fe88a098804b12ca1ea1880aaf1f733561)
(br 202
(br 80
(k 6 10 0x5a358f091ad244247f40797e552ba196fb21421ad936539823d688f0a1653f48fda044645f26b3e3b6b47cad2b0b)
(br 68
(k 7 11 0x1f5b23658c3fbda0f1221b02c12c61fe0690c6e365cc2c120443fcbe3567f607f8075605b983f21ea7f26a228c61fe07a83fc091f7351d401072b6f3440d3704923d20471421370853e1e42cad8c109b8247f6140c61f31291364120fe835e4cc7e43d4431b9e41085c7e554d100c220b98c36f38a370b7341)
(k 4 5 0x8e41194e63e2b07379c92d)))
(k 0 0 0x0)))
(br 80
(k 7 11 0xb07352383c32a3cd48e0f0f501e9ee1f01a0a87a7b87a8fd8dee9124464707818df617eddb28570a24f3c07897e8b594c903cc4776472bc3c2eb46d801e8eeb782a8e1e62d0c40bdb1bcdf61fe04aa40db30f5358fa50a507a91878ca8f35d5)
(br 68
(br 178
(k 5 7 0xf9a7ec650fc28661fd49d2a0800ddc3d48c0f501e3d043c1983c3d44b8f35)
(br 202
(k 7 11 0x365da005dc77e90dc7fe1fff49de199ffe4c2836770426e79938f41002be2acbf41bae3addd3e46f36b877991dc1c2bd26b9672774934f8061e71ede01c239206ccd271e6a1a8ab3511f68199ffc2803770f5410f)
(k 6 7 0xde069a806c7a087865590cd1e6a119043c3d441648793063d06e40f56481a0f58f350d43e07a8ee0f58f410f1fb)))
(k 6 11 0xee0cc0bd2d997ed5885510e46c2c05b1966331fd03303ab851679e3c97c121fd27985d68cf1443fa175a0e6ae17572417e8a82c331b00ea26377045a503b38f0f3))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100004000000000000000000000000000, 0x400000401000000040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100100000040000000000000000000000, 0x1000000044000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004500100000000000000000000000000000, 0x1000000044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x450004100100000000000000000000000000000, 0x1000400044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed3)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x4000050004100100000000000000000000000000000, 0x401000400044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed4)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2.result

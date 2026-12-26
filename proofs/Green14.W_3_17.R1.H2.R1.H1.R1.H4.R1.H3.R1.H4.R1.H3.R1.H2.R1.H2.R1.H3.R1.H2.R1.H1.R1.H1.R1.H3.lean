import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 2 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 66096 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 176 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3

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
def choices : Nat := 0x38603070118894237ac52240e02021f6f709866081d8b001cf0e7ec31d221198940cf176bcdd6fe7790a141b0505c3ed588419be39138c5ae16718403cd317bd1ca1480131bd0215849ec9c66899d4dd790a4f6bc2911ddcfc840718cf84786018b7550b5b4d178365b8376da68c0e065b386abe0d2f48cc17d399d049228ec5c3f190a86ce45f8885038520b08670270f4e65627b898e6b618d1a4d6678e9647e2f32440243221d3a7c2e9550aaf651007cba5b1c58a412e2c5a87776279a04d62330a0b92c95d603c5719d46ab2428184a934151909b1814d769159b00cc44349e4faa52da64c2845a960fe6528a7d68ad50b612681259d4da5f31a9d2e6f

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
theorem closed0 : ClosedState (140 - 5) 279 (0x50004100100000000000000000000000000000, 0x4000401000400044000040000000000000000000000) :=
  (br 74
(br 178
(br 96
(br 92
(k 5 7 0xba0f08c17828ade5040697c7e4089781adf17c62e4ac0d5d0f3)
(br 72
(k 6 8 0xc51e158fc5edaa158141702f2b5c0572f580aed278c7929aa4da441ba2df805179c782e2f33d00f058f4f10be3d1)
(br 62
(br 70
(k 5 8 0x15888be32828ff2c632f28be1702b8882328e8c5cb720bd043123850d)
(k 8 14 0xca2f3348ac8108a460e15868460d91e10347a9f0793d43287817ceb8fcc14be3d6be57902e4db4f282b17850d46511838d61a0a5e2080c050e89da4031913e0f05138ac5dc46b23c2b278bde983d35d082b71079ad1e9c4885d1408a7e978ba3ca282b054d97d08f20b93c4910bb1a282e4bbb50691054d97e9827c8bc148c7ad73e408ba08c7e992d993e0f03e33fa470fa7893a4f18f1e53a08c28229d713dd1017938ea086891c8e9c1788c378dace30f6f))
(k 7 13 0x9137987d8490d6f0dde42308f8d7c42b589971869ba28d6370926e1e65615892be0f96414228e8c4592f8281f9593943d48f03b23cbd67ea188b20a2282223e71d244fa48828c8f8a788f63df681d7b4f16302fe10f959c822050bd5c3ce044bc2e42c8a2b097e1043e41bdf8bcfd4de3f20bd3c48223e70dc1e06b0a285e40a0817d3232b9910a35f38d657be38405796b47a73b))))
(br 72
(k 7 13 0xbc3fd3c420f69bedec7e237d9b52c6908caf549501ea46791b9585faa16f8172b4fd07c8f6be5f6a25cbc3e80cfdcac12c237b172b998d11403f68280ae505f5cac2b05f95af32014ac76c789a717cbd602dca17f97cdc14159b5dc4501b1656962f1e4a0dc054c85871029b95c69ca05b88157705257f05fc35acd81cb5718596a5609e656fe222cbf8c2095932171affbad1)
(br 60
(k 8 14 0x7c972f8727a4617dc84aa0ae41c07a91cbc580701cf48c5fd650460f6b8219e7c20b3ae8ba1167ce5321c97420d2ccc8b889f4cc595a4f3458468345272cc2ecd98d1e2650decfe427988e04555406c8994145c891ec9e21f1ad2cc1a9fca78882029fbbdda8194f1105ec59a7883af7de0b93617ef56b68238f01a466b9acfe886054da343513d436d574088e83794fdf4c9d0457dce7070d41f21a9fad69c8b928a08821b325e760f89229e20880a1a2a81505ec208455405b3226441f9aa8b811a355aaa051715ef7f)
(br 48
(br 204
(k 7 11 0xabab9088f405ff1ea0a0280a2fca02b8868691ac143583cc15ec7a1aba03645ca01a7b05774cb8dcc586f8207f9ec67dd20cce2b05e547c4956f92bca4eb8ea856051024e0517015e415c081b2ae34e0c4ac40bc8dc7dc4fb05fbe0c5991083de99264bcc05776fad3b)
(k 8 13 0x280a2b2fb0142e1ee1a1603dc357420416461a117b8b09b4f31bc7e08ce08e069c3c85e9ddc9d118ac234ed39c84eb8ca8dc08c5da42ff7181993b03408f082b170da706e1b5a6080ac1791b87b83f00c15e40f8d69b80d2b07f8462715b8806230517770dc05e913936054901a06f28b9c48e65fc5d6083fb0537a87102a798a82eb900a2e9b5ca79d384f107ff293a0a20a75c4ee642e86b04a73b393d))
(br 66
(k 6 11 0x342da2258b334ec0b71a9ce3cd1860ebfafe0941ee02bbbf97e8774200d5d5fd12c58d676da2d438f3938d6b52d5ecb54f1050776a6b459906f6aa76096aa73b393d)
(br 192
(k 7 11 0x738028786c580d05cd3958203c7c53a0b6a03dc25ec10d5943711a7d7c2f05e7c6e068dc919f052ff385e0305d04910345c8c410ba8517230f05e1149370220e03bc8fea461fad683e9fb3e5603adf603b9cfd4045e6cf340e904fd42fbcffa5c9d4797c97eeecf96a993710441a703574232b0f4539)
(br 204
(k 8 15 0x1cadd458ba3dd9819591f15f05c5941cd8163c0500aee5f3164ffa7f602c7805595f3945f30153ea7f68f2757dbcc72a2eaee9fb83a191663c0cacaf8f897e80a2f30e20577ddcd0463e24480a7e220c16cc0ccd9060a3e2ee02eee46159f880b6640833063e3df421143c8dcc432918b958145420c5c0b3f1e15b349fa275bcc9d150f897eaf9c82f97eee8dea8ba71e41041514563e20293a795f2fdd36b)
(k 7 10 0x994495a126267f3408caf749fa89226b4738af7e9ce40294efeee5387e5ce1195845092b2cef206a6cbd7dc0ba1c49c97e8232b0ad168902f0289779f29cbee56c091aad08c3c6e564539a1))))))))
(br 202
(br 174
(br 96
(k 7 12 0x2db90dc5eb366a22c4d74461588c710ff514562634d3dc16bc84da7aa028d37f15f92ff54fd49bb33b079d32b0f3a6a20ae6ecc26e144f462e7c2483f66c0a5734471818b25014c216614235c826ba1a4f88c5822237f0f3)
(br 102
(k 8 11 0x932a6e24a541e672f05e1a249a8920689a74dd7469124142da4c08059b09d24dc0d66e041e5e088670390da40a1a265611869811182656be27b37833a1a7982b8526d3cd74467217985e7ba0bfc640a6a97d74c7c42b05a1e5e03cac4e84aee71a5f936aa01694e6a204e6c13cf295259ccf029161f904cad7d4229b8136967d506a0297d43c722a3d3f5016cd0c0ffb981139014bf4029784e8454da3b9cf3c3b8e454e63d0262a3d3f50fd049352f054da3d370b336057903c854ff131f1199f)
(k 8 13 0x37158261266d3cd3aba06ecaba3287caed4e5059740685b880b4147fddc273f7014058f8af8e980f8af8e9c68bac3e3377f0260e1ec511f17145e9811dd3925c0e1ecdba6e2655ae080b17980e5f6a0f3054791f1ef0b422070647c74dfd8403da807034be26e8b772511cee01a5fa176a0bf4be2ee4afe014e6beab30266e11391fca1dd01572130f044e4667f1c071b8372bb538dfc26c659e6b834860aee1fb8fec05005af33f14f9776d2557)))
(br 160
(k 7 11 0x1b251690ddf4de0ac0bfc54ddfd1c9f055fd84017994f94f9fd8a8322f93e8a51905df47fc03d41464171bbe8a8f8899bb14a320bbe8ff8177d2ec051f11915b33b0f90ecb32ce2d823bd3022077f1665e761ee045fc59ac9d916c11de98f3de7f2548fa2f1b9d8e23e9b85d0511e08fa193b471ff1f4371d84a62bf858ac9d5d195f14f1)
(br 164
(br 102
(k 7 13 0x3bb567d321c4990fd153f509213f2b49c43ae649f1ecc2fc978dc0bacd847cc05fea39a15daee82f1bdad9b981a4f30419f31a43ec3d5665e27988c5c029253ccde64f42f1044b30fb00d270cd9df9782285130431fa493b1c1fa6e9e20144e0c89cfc43f10c9ed99b24fb67bc3e60f986e9fe018ac640f99e9b49cfc47c43e48d0231547996f)
(k 8 11 0x1f44e1a07c8c8270d0265633a6158266f320362c3757ab8b91babcce38235c83f7745f8380f13978b06430a0d981e6d03cd67bbb8f3e158c2260ad1cc3ba1b8ad5f040324f7138504dc4ac3eb8a28260f887c829aa03c2f8c06e57be0dcad3f496cd5c131180d498101e5e1304c5fe25cbc267fa9ea0a01c4c27da43ec13d3b3378221e7ca08c5c110f50444c0f04e7f443ee9894628af4e7ecc09dc9743cc0d6f718b1f3))
(k 8 11 0x2f17b42a28862f12b230e6bb17881ea928a10c5e22e692b5b07d4945591062720c1eafa2a0fcc1ea3e62f90bc5f5cc17348be45d068d446faf60a1828a2b230dd17450462e56b61a44c60a28730fd2b49510428987e958cc4805bf856760798f9816ba2f90d4355d06be828070d086760798f99a85492868597e0987cc9401939f5fcc033043e625d559d280a86bab207cc3707cf1d523f207cc0cb35492f3858e28510a260a02936e285e75d0d43ca7ab4822e20941e270a1e5c40f5694287e82513a92b194f1))))
(br 186
(br 190
(k 7 10 0x4cb317063b3688baf88b3379d8a91ff3dcf1cc59a1966262e2a01317637b063d91704cc4679f8b64acf6dc1ee8863661bcec216cc7fcf73c9ccf18d3dc497b0547bb33f500ff49679ee8892cf6f5f)
(br 94
(k 7 10 0xa27e05b144a0f112a628a9e2374ec0d6e8ecb37fe707cc409ac350abb164e03b27172308819850683b736b0b6d21e265604e1a16ef85609a7983e61ad20ac8c2b138513a8e1f3713b10c232707cb30d2cec41703fe9e65a136f9908cde3e67b9e0f9843b30aea40f982e876716778be2e7baf605ec4133f88f98e4f427e85cc1688c272200f53f92b1743b33b63)
(k 7 10 0x7f1da78876e61d8fd9fa89febd10edbc6f0be276a968afc877abde3e8289fc8a9fa87e24c8ab7857b74cf58564f10fe3a33e37cc9e8a20ecfd419b31242e5e2562d81385194f15f10432d158179f1c93e3e67aebb363b1)))
(br 190
(br 192
(k 6 9 0xfa13988fe6158dd0cfa0a17c80c8515866dc6f05092d210644070a0f98293e784107f6262aae0654e2a760fec462600eba2b818b4fed813151d80a088185615816140f30d138b1f363)
(br 212
(k 7 11 0x1f4342c87fd1ed46913c4035743cc162c7cc2b1f43e9184dbccfe643057f046fa3e86e2f9430edb2820aaa27984c434db48de0f9bf981f31543495f03ee39471b636c550e7c4dbf989bd94317e80a430d30ab90f879e98f9c595c13f51aa73fb1510c05a71f33b63)
(k 8 13 0xa7301a15988ffda936319f0620a4d958f885e0653c42b37af898528ffa7897e0c8fb01cb23e23f13987cc173c7d0553a598302f831914a321ff39398287305cf01437474f1550aa3fe15a9d3e2a1428d5f152bb99160f28459d39f1f3630321f3050b2d230827b61f305150c43e60634a0a2a3e20f8819051555054690c415620aafa78af8bf84e3b87cc1f373053640567b6af8274be41ea320a7d0374fbb82b985f24cdd97f65542b539a68ed903d51607aa2c9cbea71f363014be630f999e2fb6841158985c3f6c64aae7f4f7)))
(br 70
(k 7 12 0x4705d2708caf4c65471f363037632fcf81f35f1de0f9951d4217dde5fa63e6c716b57b07cc9f01f32b5d09d1f37107cf96e62d6b9e06f3fba1940f72f1723e6547508f9c5b19e81f32707ce6d72159b954b9308ba231f35f7f)
(br 94
(k 8 13 0x122028fe7bdfc07fe47bdec7b5511c0bc57ed72c868270b224881f30d273f9085eb470f9b79d80d02a149c0d0349cfec13a3b7a8d19f22dac27993877163e8b40a2093f6847e8ffa049d3c6d5cc09ed434815a9dcc82f2320a2c7ccf73c471fb8f407d08130d279a38fdc7209d1cc7239c9eda8e63afbc0f4f3472848e3e7162184f13db508d2a8e2e99c2dd907b983fb0b48b9a7a550bb9a0ac3cbf42ba1153351ce4471f33b63)
(br 214
(k 7 14 0x2c64fa0afe1daa807cdf5bcec63cf84a3e63887cc4b327b9e0f981f39f3d2541e84dfd4f246278954bda6731c8e623854e6340bc9ea865a0b644060b4150d1405c3e44ac61559f3b63019554f107fce6041455fe9984147cc128284a5aae1d8ae0a2b3483b1788b8ae0a87d6c627c3e79e118b5392519a1f33b9f633dd5)
(k 7 12 0x3489c168ffa341fbc8cf84daeb0aaa78813d7284c28d1a43227cdb565af3e7f2be75a7c5d2548c9629427b7edeb3ad1f4c0ae04d99fa17303d4b2188be9efa63e6c63ac721f31025676c6118ac09929aeda9eebeae1bd7c038ee7c0f52c886912ce98f9b1bd80ff1a4e24515a788e60b224f9cc3e64e159e421bcb367c8fd2ba7ce49f1f3633d))))))))
(br 178
(br 66
(br 96
(k 8 13 0x3cc083868f2761d21a5fe0d2050d0706e070579419901a5fe4e9393bd20f4340d9b1c405e05121bce4e3c82e873ea6dc51416ef20b8386c882a0ae882592485d279b09cbe76068ec371dc181e6e96505351049d3f8280acb0383882a0ac86e921a10434233616318c43103f0795225140722d7b8b9381e0f30b873ca83bc81e0f30b81af2bee830ba71072545bbcae86917070d42c885924868e2037945c1c2c14694d86944ae8f27692be1250efa3101d821fc4f5c6d642a1c3ce103ec496f0d0f3170123)
(br 204
(br 102
(k 7 12 0xbe0501a0b7a1a86a220d4e40eec090b8dc3741802ca9ba4a7980c01e488938059b062271d03a4ea59b950d41d1f21536bb6e030d4313f17da40a0166e440587e103a310d3c2099b5f0d415e435f0a5491418286960c095b2a4e2e46489bcb205c8c175d270df22830541)
(k 8 13 0x3350120a02838048c0d423d3950700c3102c148e5e2cbe00b2a750d06e0b0d02e6c0f32301a0a9eeae0dc9e6659b1745f07232140a119c882a61a7a1180723171744601b52bb6e4f19b00b410d02c8c161c4908c09452708c142485d142305151741fe839749c5d08cd20e0b161240e462488afe4928b2649890ebfa11c24bda1d7f4353c40761c340b9e80717872302e0b8391847249c41279820c38836e195d04b2a410b0d0164625435041c169c064862392177a4110b9b004170723c1))
(br 192
(br 194
(k 7 12 0x17993c400b790db74113cc0d14038181a1383a0828059fe878070d649935b5e3249d7c0799196aa90798682a5fc9e70c5364eda81a11c7fca8ba189041edc4f3014ea0e068a4a0bfc2c2799bcd8f203806448c3700e4e085db701a64232be08025fc96b08c210042c0c452dc15ae27417f)
(br 68
(k 7 11 0x38249c460c423270297c1c0fc93a4e5ba0868bee1235d1240a5f3725194370dc9c5de9c9035170723c10016dc8d74341023a1a460284e46820f4e17c06460c81719ed47f433320389cd7a4e90bfc9c41991a85fc90b8bef2477e1188a012397c5b8647e63df24124dc2f020499e478c32afa9fc4672fdb55d0f2823c88a4e0523a73b)
(k 7 13 0xba4f922d5740e4609c910523a71adc25f1fd3c43f0fdece1010c53c44920db94e25df0ff04601170cb889b7964807278b01f9c1da885d14118580e084611a0c2823ca87f76ede11eb80c83858924f383270dc2305f0883231fc2e6f35285876074103e2a78329cfed62ffe118de6a50b8ff957b07f627374f10599)))
(br 216
(br 102
(k 7 13 0x7181106551c417fa7304f2209b83fa7ab4846ea2be084611ba8329569327047dc7f2b9fcc086a11cdb282f1332028172f3015e4adc1472544671ae88117a77f3249564c099312aeee29de40960e488ac15f710c2ad3d982e7d17c8b36df02067a423990169d94c92ea9c31438939)
(br 92
(k 8 12 0x2e279cdb49bc2305d54232fe882160af62082c0b374f11ec5fa11c0832163e202c9c5d619e403ab407a77b05411bc1fad6bd87f51d1f1232fb12a207a44eba409bcd8693c82d240280a795d95279cd81a06b7d81e00c0f080b0195172302c05015e4dc5b919f41ba788283a0cc8279b1f40b9b11037c33ccd9f403afe82c15040517c7f417e91d74172a02db8429e60143fa2e0e03c5c048ddc069181609d753cc4f3239b0024200858fa22063c8fa3a2317f46f0b054153)
(br 86
(k 6 8 0xdc17365384bd716548243dcd9b84a0eae1f46419a709d468580ae80212088fa052ff37c9)
(k 8 14 0x9e207f815dc35a211802bc868580f1a4c7021aba8e2087f40b278cd806410381a160a0357402868589e29b02afe83c82839cc5bd9365d82d5403c08871226c342c9c07519940ba74342c1724a9014028bcc050f00a2f30fb13f43cbeddc05d4a9f5ab8490b1ddd2013ce1a2990cfa0e464d9f42d54070494c691f99bc31530490d05c1c8e7e45d1f78126cfa1621c4938462488af80d237483553a302ffa1e965264ee078240345530b05c925))))
(br 72
(k 7 14 0x1ae21904df2d75ac7fa54060ee0ca67e20863fab2029657fd7c5e8fcd664e1f9acc53c11d82b18fe608ecd420bf85a788be22a5992b701405874f125094a98d0488a0599414dc0f821ed7c0a0b80d5bdfbc9187f6458f68b673259823495f31889274bc93b3f70ec3b27304760a18944bfa1193dd92449d9fc9d2c0142c96fe3b4f1cf5)
(k 7 11 0x5306f3959900a55234329bd8018297cc6727626c5f4591bd899713bc107c4f64f117d882a6fe0fce64a60b814bef645954a69618c230297dece4eca90380b9b00717b5237b17407173bc13f761))))))
(br 58
(br 102
(br 68
(br 72
(k 5 6 0x925e0a3c81f3ea0897ca28192f0880cac2f4881f168f87)
(br 60
(k 5 7 0x2ce450228a00c8c22cf920459299450059dc41c41c44e7350441e410d2f)
(br 192
(k 8 14 0x15a9c2b2f0f05e821105c0ad05e5142b711783a74248bc4ac2b074bf7415a08f88ff68564f886192b3f945c78318c42f1213b9eea21f838b0490d5101794630b9720a3fda3b78e3cfc40025e1e3341c1eb3f164e813809fc84e1109edf2448eb8f886827488297e2f13107ed1241f11902c79fb81a249885e0680f24f20a1e4141f119518fb8821f988ea0f50f88c8060195914110117810c449178915)
(k 8 12 0x2f2280505e0b5e2dfdabee0b82e1a196e8459b3eb7c08177d05dba871201a1e79178dc03ed5f708a1e008f8f63e2019ef76044faa2c4d08ed5f71162415b3862ed5f70bc0311958319f545810ae243c03a082232248dc49810de72fb075e79f0560248a0c143cdea3d87c49b1f08dd44311457367f20b81405751f7448a82e054f8459f103ce0f2f50f186e3f7378018b866044fb831f1758f6d))))
(br 236
(k 6 9 0x327340172735b43ac0a7d2a05ceb022a8e0643c4967011198f0321e67a16d005351d0659c225e50411cd9259c551f0420b34410f894fba8e2afe0181e5e0ac3e2c2b4fd57)
(k 8 12 0x1049547150e195476d28ca36d5a8ce1659db51c0a9b45c3f56e97b0e084103cf9ba1f1231049fa32fc079f613f97f20c8936e4ab8351793fa1a83d5d4fe5840c8779c1ea10741f674705fbac2da02e3a41237f20c0da7ef220a560ce5e6e2287e4abe987a07c8a106e5c604e113cdc6551c3db507cce4528c2f39141c3ab89505dba6f814497e70ca97d8a95c13cd812462541504f5fc813f9b47f3d2442f59561c199)))
(br 72
(k 6 11 0x9d02c0510827244127980cac942b03ec370f244ad7fea1172088c48434b94f30cf0631c89ba994620856cf0627886e179044656db23a64a13cc46b90d0ce8a2b377f0f3)
(br 60
(k 6 10 0x21c46e42a99c1f4511c9393589e62798aa225fd1f0080d017f0f300220a3cc411eee805a2804fe47b6a0e460081141077fc1)
(br 48
(k 8 12 0x8f324c9530f301ea6f0d102b905868410ddd7b02ff0f0d0fe4d3800cf8ac4f3384af75ec23004ae3c3707f1401670012f19f048226e1f93820c49e60e888f80230d04df05fc0d0370fc9c10749e613cc7cd61a3387c6486d39ac3cc4f30ac042b3fb24c6279939be0a997223279cc9e8451ec0bba0fe48c9453380c0527539f1c402a9879856124ac48dc82c14343c4f30b2c983022ee6b0b0d1fa70ac0e82c122b010741e6737c9c16d)
(k 7 11 0x2f37b1280f25c919c15bdafea9c5fd1ce0ee94e1b912ee0e41a231e4a5fa0bdec72252e61c128ae488a5fd5399383ba47a9c4f10363c02c787f24942b0be4031ed65fa648c98f1de391f187253250f4e09d1e1c8083f270685b406e86a7b90693e2f9b7454118fc9393d)))))
(br 42
(br 102
(br 68
(br 192
(br 46
(k 5 7 0xce0471514374b99c71455d24467991af480fe12441c059d2f)
(k 8 14 0xc1e90821e372f0adfc407c649d41a05fd4bee5e4e8442fb838cf48e90f50461e0e9d3f5021c0a29784727b8cf4bf8e4882728631f2409788321d0fb0706ebef3a288be18b7984ea3d248bfa87a81733d2805b90bedd04352088c47b5cac0a4f99883a750c171ba6c6b8fb9fd90201b28f88c8a81fc503e2325ea4289c0221a2b7f8452fbbfa93bd207ae2d288f4304464acfc4451022e0b8820bda8f074e9ce106e43211c50bd7dc563e5fb3e08e0411af87a882119043c1187dc08386f3a00e568a0f83c6ece26c7d1e5f2f2fdb5))
(br 204
(k 8 13 0x8256729780a4e90467a42b7f101d0691e58813dbfa936bee5e40a7f456bf505c44138f88cf48be8b17d163e223d15840144e1f119e947d306e8a5f0cfd28efe3920cfc25f7911825ea01c8b09228f09d7cbf425d7442ae97dc5936498f3f1045cb74dfa85ebeec500abee1580abefd205c9ff038ade60160c2ff4ff02e86057b7f505c173dac8b759476f53f7062860bd7dc1965050570211b2cd8acf8d62297ab144897df2c104bd517167c8119e44c1991af493626e96049fd8300b165f912fe3)
(k 8 13 0x104bd4059110c5e9f3f11ed66c6017253e2c80e3cb31fb318ce4117c025e0a222be4e82cfbd9fbb09d20f2238d7187b391a9f26c639207893fc41317b03c6ede0061ece12479418f37e093eb7451f75f71365ee902e46039f0bcce4d8fc68061180c0193fcacfe5a4433f8f003697d0fc921718a1bd874a388afe3920bdc467478d71b7c08192f067a43f53f8cc80a310ba6d1e0c50dee7c9b1b86f431aca275f431438915)))
(br 80
(k 7 11 0xee50acbf48fdf0560ee507c491136ba412f300c0af67ee8f3e27cba07c6da07e202e4838b79fe50144f74ba71756e3c87c40f8dbe0d57dbe15b8c38938169e2cbf44e93bd62316e1ff364e82cf8e205a7476d77)
(k 7 12 0x36a28e221695cada00ae2e56d50bbcf8105ddc67c26c2ae2ee105c666051d1a0bf42371c082f3e2a3d081e9047025fa2b1a0385d4ff7e9b0bf80fa103d46da10420b883b9455dc07d0e99fc107a410455dda6e33e8e004e92b3db526c02bd9b45d6a228970f5d0040e72aeb881e1920bbc9b26c2fdeda4e85c230f53f72fd31c4412f9961c1)))
(br 86
(br 72
(k 6 10 0x10a106a40f20888582b1ce5e0be3082576b36104acb50b05092229dc93717f4412b0172bd50bf8c209d42e576a466980b3fe1f18411e8dcaed4655fd0507)
(k 8 15 0x9b71a30560b054dafe8e40ba18c9190b8284bafe88cdb689b50882fe47b580a288160b1f6aa60291e15c9393d02c564fa9fbc0138aa5c6a72a40392ee209024db2bb87993615f0820f095c79fd7f49b158ca238f0049d37037e1c5d5079e49c80fb50566e1b936569e23d82ef09b93aca1f8f80b050febb503dad4c370df1456727a1b81dc9075363e2202ceb6a380b0fb17c92e0ce3911279cfb2cd897219cb4aba410040e2798820e2e0387ac780717002bb322441ce4f48c110460e820b7f61))
(br 94
(k 8 14 0xaba6feb80f417f07c4ee4cb97e942cd0ba5f601e3f75d2fb875fd35b680553359e8650fba7986f0f07b8170ff3a8fcc9e2ee1a05c3d5226c7dd3cd165493cd3ddfc4da7981e71207845cc083c7f4348167883c057701a0aa75201bdf52015c49b27c15e54e344da798b90f1e5c2b9810d8b0349e61e6f60461e1a13a1a1e1f13a1aa71a0f3c90999b1f088d7527a1363e221c6042b083720a1e0143c4dc083e1d7f4652fab24f63789d4c3cc7b0840553876b0d6d47)
(br 70
(k 8 13 0x571e3d0ad5c104149b004163c0ab28728b9226c2b053f1a16d03595988820aa60c465bf12fba29c9e86b27515b436c780af6e23d8312f347f58111f4e80c418f93b68279b3f08823e2aa63387d1e02f07929b7b2759a7a008a9ca381187bbd141f670021fb9117241108794018893cd9c71228d4439acaa60f8041133b29cb0cf8110303d04068781e2480e980083d4f4441aa6c20414537c301e9e6279dc82241372b577f)
(k 6 10 0x16baf61580ae2ee22995849b02a7f49b5d6d08a651120d926597390bfc72b6cfb5812e0d20afe97d8af787180d1582afea798bfa822a57777f)))))
(br 102
(br 68
(br 87
(k 5 9 0xac23594edf8b23f5e70172f119eda8aa2ba70114fb1fd98ce1ed430dcc632cd8d)
(k 8 15 0x39c35192ed960315cb8821a158555d15c0857124885702156ed0615c0a7da269ca70221b96068097b8809791b976012f136ba5124886d231862f60a9363e6de9f607cd663fb46f2f83e68e8f83062498f12ea6c9d2b9ec891e224cd8ba8605c34f417aa8042324834ad3ec1f306eb25f1f0213a1b065aa9d724ee49e8492b00a1c4df94a6d11dbc0695c783f095381ea5722174010953aca757dc209fb9bc13d3b6992a73d896b0ac15c79bf881b84404bc892b049b32b5705fce3c958f9da902890ba122b478d1f))
(br 96
(k 7 10 0x6ad9ab85e0b9f88629e211acc9e23e205ecc23029fcb792bab162b85e70b4e54956f8b0b2915d6be305f2a178f8561ed7c95e707d025766ae0f86f2a00df80ff08b9c302249b95e085f5d104ac59ae8acf40b9583f9ebd36f6bb508c42ca8284656124ac17ca9384e2b6f8908c0a449e84e2b6f6ba7)
(br 236
(k 6 9 0x1028ec106a01e493603174f2834edad613c63d225ac4815afd02f020285e0e3cfec7b1ecfc4960ae57542f07e43e4f12595dad9811afba4414032bc957)
(k 8 13 0x86e30213cdc6551c7b488571238a44236a81505bb0bcb2d74f1afd3fb13c42f8b06247ce27982e46563b47f20bc7caea8313f72788379517f3831092bb5b312ebee91254692f270bcaf255c3843e576a1aa5d84d508c6b92af82017ec580a178fc96d6b2ccb3014b27f2f64b12c4b278d98c98f44b681187a8b28620c4bd8f62788ac1e41b36313c7acfe6bfc738af2c714f1091054f13fb05c93cc88e54075ed7c0a5e07a92406412bb3294274472ac117bd9b414032bc93f757d3))))
(br 86
(k 6 11 0x2d4ae7713aa70b1f325c6e0f98189e69220be9583e609e63e1f38b07ced5c4770f9b28c30d4743e66eaf362798058bae91c1705f847cc048c0dc1456ae4b8dc62848e8121e3b8f49d6d5d47c9)
(br 94
(k 7 12 0xf17e9b724393d2643f02bb8161ee890349e2056d1e4037a53cc223c83cd662aefd65f87240a25c57f2e0581e6aa2b0f05672ca4b9161adb92047a5323c80a561e64ca2dac1103dc34e4f51c2b10bce2b4f10f26925dbc1ee1a08c74621c434153c4491e444ac35966829d050921a562747c3dd13d7161e504b902c56f205daa7f16b230d09cb92b113d1f3)
(k 7 13 0x2b03c051385806564a86b050be31f302b0d57084565fd17f4567ee2f856fea0dc3f95dc372f80d215fd104ad4c94028fc85cc7da8ca17dcabf3973162fcbfa30043f241810bf16209ec88685f8117e46e40d62dce5ecaba1e83abe73c28be429d0b30a11e249eb78b86809184d8fc89c5e22124022e465c9061ec8a05e43123412b1f30f3)))))))
(br 186
(br 66
(br 94
(br 153
(k 6 9 0x1e434f48b03e490a4f33c8deaf21885177d13919d87a07ccf48c7610c57258c04ab61a0e28bc82c0d038095179c907cc29878ce1f3b56f0ed0c1f3252387)
(br 181
(k 7 14 0xd30e3f201f044ea141d83d201cbb6a64977147c1dae90a0ee2214ec85071750a68ba86df81f905839ca0b839186913428190d4283df80d13046b213715de70761a12434220e05c35741611c2a28fe035b61d7f604231c4ec51c93f80e0b2759f9217c4343e647160b83acfc9e79505b9d8688422261db899f921d81aba28b8b279c875fd09)
(k 7 12 0x4cec51489e9d70e034f476c916e1c730ed7c4413d2547cdfff543103e840a2f21a827a2eaf8817a82f6a1a134106282463e71633cfcb210d041d2310ca226c62a64822230470ab6214bb0295413b4711d7f431a442da0c3868311cd6c85cf411330c0b7137806a08e8c6479c475fd4f1)))
(br 214
(k 6 10 0x1443ead8653c4b304cd204c9451118ba276a3e67a10df41b833d25a6a5d10c4f17d0b432eb0ff34cc9d8d52d00e4e78129e84677660168dd5c70e646391e71c23252dc963)
(br 58
(k 8 16 0xbca8a81dca847ad1c08dfc233b151fc766f47e721cfebfa0230b7f30476c62a0588c13318a89cde8e23afe80808fadfd1cbfa11b19681a7f1da788120c48c1cc93b01d7f45109826ffe1d812855f96f104d9e2a0ddfc768e0470ec92532704761d825875f96f133c5464bf8ed1f9c873fafe9380923e4992c625446c93b16ca2fe6a97f4961cb4233258c61bf88f930e037a04c130bfa0e470e4a35c2a0e1b82a0e5a01c900b477b27897c5fc4aafc8c952579cd4cfc93bef)
(br 22
(k 7 12 0x344cf6f3d0dc165d8705fd875d1300e53169e833bfd87ab76b61f0b461c8c2e9e8410fca28981368a7f9bc8c871188a264a3e60c904155d069867092918fd45d068be46de0082eba128bfaba1a04f222e470efe1186a5d6f3b1ecbf632dc028b00d13bf37afb590e175ad86be5b826115f450dc125a4a2d81a315f7fc9)
(br 112
(k 7 12 0x9c08939f87609b58464ad25b30cb6069870a11118ea98626f2dbd8e61eb782113f297644320c20f8e214237ed6255b06b074d2772a16b289644322f0e00823761ea3c40687889988260ec06ec5d911763002ba105bc24110f404264f5749dac169b8871c16c4c3422049683d5d2725cf)
(k 7 12 0x6e21d7d83860f5bc32a161c944121e147cd745f9666f3d5d15c13e797cf6645706f320b2e9e84289aec3928696a06db8910ea1a4e420b4f43f870717f57784210f41f44070f5bf042fab843caf083109132509195e103abae2214244ed47cc8c3af09c218c344efce11b9a806df8f9ae802952e823352ee9c68f6771fa8bf666f993b))))))
(br 50
(br 94
(br 153
(k 5 8 0x118f99e81b921c66435d0843b137a3bb87ccec0c79151b93d648e61f308766c9393b63)
(k 8 12 0x104133103e7d60f9835cd7c40b1d8789bcbfa9e23b8e43e11c479535bb81f1709905cc2eb59c9d8736b4a84a43b30779ede3e66485f8244c54ec098f8321a7a1daf887f91d8683b770ee643e6479fce5fd27007cf44c929e60f9ac82298799272228e358e46b01eb23666f047ae2c11a081a0f2a48b0d6b1303524f47cc40da81324d99bc7cd1a3290a0d20c083ce40c89846796aa49236e0993827493e8bab71397aa841f3d52387a846791f6b3b2b))
(br 86
(k 8 14 0x448236e798c0f15d84927cf3d07cc5b0dc044f9215cac1ea058a5d0f995e7d4922cf0457dbc4c168081e808027f9e16afb791825c932424472b11c1fb3a9fa9bcec1bcecac46638ec2b67a3e4ded687a15d48cf3d1657acf33d7cedbc3ea09326b7392f96178be899243b8a84611971b8da1fbcf2701e5d4701c90f9042ae89b08218c83d4b2ea5aa657cec990b67dcdf22e82e56fa1dd7c8e3ec309fa8ba00898ae576a2eafeee93204ed47cdbc2309845ce2b9588e0207ba64472b86fba3695e7dc413f377cfc98f)
(br 102
(br 190
(k 6 12 0xa82b951ef4c75390bce703e26492b57174492b3902656d76a026ea2a04dd5ccd63d8752fd15398db3004b2cf37e26492b3580a8689904c67392082ea72489659e5f6b6f)
(br 214
(k 6 9 0x17a55ce2b12a5b8e5a8432d15ab9d6b56b770af6a3e60ba3421b98ad8e0e85ce7258c0644c19492b026492b3f55f1)
(br 226
(k 7 12 0x289ce3cbf230e574390f626d656048e5a62571f566439a655e34388037e723d8f5ac6b133f52545d11df8d65639c692a04a571e64732481375198fb305402239ac3589ab95856c792125440d11c881113235242d3f5f6f)
(k 8 15 0xb5440d1c95978fd4159cb78468d0f98bc5d11ca8261aa48462fce0d6ba26230110cfa0543935b68984e923203ef2821789d2544acc907b1c1c4af3c4971c654138f320839299475a82395047921359809279f71f90fab8daeb5ab5bb84f1599b27b6a3e79e046562e138d406a144cac64258644b692b24a8af882d9507fc0915a55a766ae2f88b4e41390c22561a8e4e96b2b9b82d1ae389e611390ad66ae5f6a1a5cc12435ec73b3570445f17b398d5f8f))))
(k 7 12 0x56c585615d88f98462d0b65405a6f9f1e16806b4bc191699e4eb10b2023ba673e3e5c2f8465a7a16e485a16ded68c94c98cb6c40f024ea5a95d7c340b5086f66c9998f2517e46990b494b51721625d5b10e27f92f8dc174c80802260b46a5e1785dcda81197c2e2c232d258f1f3c7))))
(br 94
(br 102
(k 7 10 0x5608c549c396317c4fd4136f0fdc722fb0e49742074fdd328f0e238f401a09133f95f13f50fdc2b7b2652c4f1ef1edde99eb0a296d905cf5ce1d7e43cb24de8e6f10342d84b74de4f9a23f396a64b35468e5a256d4959f8bd5)
(k 7 12 0xf42d0af558c03ea93c61c43968ef52648c65f9074fdc2b53130ad3cd523e8e06924625f108c1a1e26f08c1a022eb029fc911cbe2fe2641f611db7bca7d61fb2e4cf090071d3d2f8ea8228f7b0e4e2e4b90f33888b9110f27a0e82244f434dd04441070342ed4fe9e20682d72dd0820d712d4261c71045d724472f8bf93a281e83e48733d0e67baa39a788224f3478714d0ec9632dc7))
(br 102
(br 226
(k 7 11 0x4c5b48822c4e4432aee6608fcc10060c2b3f1191500208d9ed53fc1180df857132b63c905faa2916f03d2a0ac3d3e727f04e3a09c5ae62e2dbf8e67c4510a2f66fef0512d3d2bb98a21999c787)
(k 8 13 0x6f954f8de77938acc62a0a9bc6fd319f926f7715cff328e228dce209638eb471ee083f6735da4473074151739b10e43e58c0322a7f3de77186640f504ce57c4fd42db9815a55cc7fdd67f1cc58a20d21ee6f1eb990b6aee78e00e2f1910412d8f517b0eb1d5773ef875f9037419f2fc2d11d1b0237c9671cd322fd6c3bde6f091c4169a9fb82d0fb34f5823eb1fb9cd331e4cb7ca92a3522c1b968b683de561bc46ece33afc2b0ad9c67bf6f109c9570f40c84682ee99cf2f89420de822a8e324156f4750e797c7bc350f9c1d5))
(br 86
(k 8 13 0x8837c341015476e8897c5fc5fd00a648b1fa88fcfdd9f01ca67fd5a8be2fe0bd19af370335e023faf41f20e7a0b5070fed9e8834352338dc411f472b130b53d0700b1c1eda9fc02c216a7a5ab08387a6123809fa82b011841f748c2b0aea40749d1441065241f132b370bd3f5db1c85613119e856064dc4c468e021878f3e07c245752104ac49270d4b4df3c0880894016e9c86e1b8ad082b1fb0058f7a0f93d63c9)
(br 78
(br 92
(k 6 11 0xa8f4471843747151ee491e0a82affaa7ba1e82a8ede1e42d9227882ff0b2798451caeb60b5ecde2788fdbbc74db4c88ee213b48bc38460b5f1)
(k 8 12 0x1a4105e643a8590475813947571b51d5871475bf04635751adce4e2d0311375318081c70c440407da96800d1b4607141c4137671d56e3586a4537270a2e6cf03c6ec65a07b44d6339c5857237012f0843a9082f8c0ba83bb8389be1834460884c21039180983c08df249f9c439090eaebfa024170e18c1f24c93258cdb29c3dc80943839196928958b6e83e5b012250f2d20c3814c3c1c030e4608a42418b0e642411bc385fba2608b14c32194c3c31889866e074100486c30b4c26bc52fc99f))
(k 7 11 0xae2c30ad85e3c13f6a2f3c30c784289ab986f5d416dc8ac61801611ea1c47240f58c865b72723144c3d2b6b9f187920fab6562261a7cdb2b131860388e48115b2b07b3e0b9589c382dc904f3db132b6325)))))))
(br 194
(br 66
(br 94
(br 182
(k 8 13 0x324e0b405828b6942f31440ad24e7bd603e60bae27730ca0b050511f3057b03e62dd713b9802d2868699509c3cc7cfaf541b56c01e44779c9c5b2d0121a02435741f385094fe160a16dce4e0e96cb43c9c992a325017463e60baadea2d80d91288dab60de1b220357464a3ce4e16cf24203d6c2cb4194372417e821b22279b2ae8410d4e8582a38b60de461a0a2105842108341c320666c7eb60341c1041c1a12160adabfa05b0b0d5f155)
(k 8 12 0x16c7f20c8f888e0157eed5ec3f9375bd4f40b7f00b79098281a069cc3d49dd40340d7909cde1fbc97dbf8a56b8c83f888141cfc11205061a014342c9f24540d035ba328343d5ec4dbcbfaf8aa8410d00a1aa90b03818f5a38f984e024340e3c85828713c85968a9eb1364289837ad3c6d44884c355207ce14160f7af014420b797f108407b5dd3d04e053d07e62511bcc9c0982c340f128e41c14541103445cd2fd55c963))
(br 214
(k 7 10 0x2315af216fe2084c9414191747171858940b7f054f1091034666c030dd0415fc05105ad8e5db5cfe405145a40701dfc05253f15c955039154b828071c8aaa80582ab80a03cc143c05828b6bcf4af03c2623012af078a97d82e4928599e95c140503ccf574244f27a5705231f363)
(br 226
(br 58
(k 6 11 0x56645f10f891bf806bf9fc8211b9f81f70541938ae4aa8096b03a048dc14f4be2552fe9284a00e181a011183705c947186c25f15515d7f5fe1c64e0821c1f848c028a837bb55c92563)
(br 22
(k 8 14 0x6fc6f135f1ec4b3f75501b0e0ff6ef24232d007e1230c67a5b845c30e1a0f5744c0feed545d89afe4a28099fabafe92808c7c57cf43517c4c2fad9186f5f08d1e3ee1c28859740d3288c06a2995751ed42e88d14947cc00c030b61f189403006d51a01eae2455aa3415741e82e4a38aebfb0e30cba114027f392c207a8dc3f0046724545d5f155186c9035744c0d1772cc92edd846cf362d5f7f)
(br 34
(k 7 11 0x34464a118be24a06ebe1b968bcc94f68c04cfe4c67a0fe4f49402cbe2470e3284c09230be6d26f43bd8230f727b9eaf8f9da8c6a901b0e4a0d61c7cd5c03b0c7485139bc4c6926c64446b01cd67f21c8852e04f5ea8f8220e7d483bb25155517dde2f8be070e60b2fb201c740a7b8e1e92c3857970820e21c710a0e110e43415ef2563c9)
(k 8 13 0x219517e5c09af8371c9b209d2d186c381122af883bb55c9250f47cc04cf4be21bf64513d472fec386e51e48326f64a381a7961b2584375f1557f0432a11e8e5c556b03e26e230998ce10f4361c75042bfa26ae045bb135f2ae49281fb95dec7abe2bb18c637af8b65d11a3c38f9837805825a414f51c6f5fd870ff699131e82b4a0f8b7af936138291c053cb0c0dc961557f8fb02896c7cd1c6f12afec38138fc54c364b097c5fd5409c381311c38f98512abd8f411099fa9ae26d9da47c5fc4dbf81dbb25c95f2f3))))
(br 250
(k 8 15 0xf981ac37f00a2a027135d0048c54231f104642372e89b153f70f89fc93ddfc3789847257c5f0bedad62f8bf8089c2190e8beb61a4228435746eda3657fc3f6be24a428a29d014135f0d5d0340d1f90dcb4d47ce1c109184e0b4748c0f991974961cc702b424b92c60247597c5bd41081db57f494297651c2d81a0a16de5f17f871322f891bf801c65a421104dcfc54b73f9c95510e4a638551525c963ad)
(br 70
(br 262
(k 7 12 0x6807242f846aaca6b0bfaae1199c221186c38be55c92508c22010be22f8fe91b2435fc84250ca4a2bbfe1832c395c94d413802fac61bc4d7cab926e1957c0113cc7d3b8213cc1939e8c361c2a9b9461b924a708ea0f49c41a5610bd57c435fd742144d7c9b16c34d443c28de6343809180688d7c7e43f89f390a17f84e51130d015d1f3)
(k 7 12 0x9467f17dac37242b928be2fe99094d45f17caad62a929ff24dc55155945f6b324188bcd7c5aae4a0070c552fe485f0d0091bf90808dc5940135846eb47518be1fb75da9e8bf93820068fdaaaf8c3b2494757587ec1566c358423035bd57c5fd7410a3f226be21e1487012321d0a3735046b52d61cfe3a32a1d6a7f1f95d1f3))
(k 6 9 0x186fe251fc4a05b78b7a9860b08216dea8e1e42ce69e20df20a7a04c1c6edea30cf41f10f7ad7e5fc0f42d92fe8e1d6da4abfb0e32704370990e46c92563))))))
(br 78
(br 176
(k 7 11 0xf30264a12de96b4e1225b7237008798b99f01e9f74f46cb36e416dc93cc0f4e1bae67e1c150c41d274504230cf8aaa807a35140f8fc9281e5e0a03e840bfe0c0bce188fc92aa9b807a8cff4e204d0514141555070160ad08f7040c9b82cbc136701c9)
(br 182
(k 7 14 0x104b927a88837a7f89d6e0d27c1d14bfa399bc4e5f1017d0b4de004b69436b49bc9cd713ad87f2ab2200724ae309fc81a0680ec825f584ea56f50bc51cb4f5440717f9e41544402fe2a807243d5286a7a81a2f8aa80da5019681301bf80b88c9722081e5f10b17c4d41c0b5fc2c041383da7a50b079471b28fbb4e04bfdc80213070d04ada09938fe0d76c7dc7f12c885fe174a5f13705)
(k 7 11 0x4c0fd07c426ffade601dff704350593cc270d294dc14c95c93cc6e0d09cc420838826e0d054500e061b8344c040c89831072301602377f4f109e6b911d18528acfee96a0a97c775ec61888decd7110c7e05371866e8e0883e386c211af8bf8d2032f980e7b0075cbd273f906218804149c4e9b862227e26c7f3024d81ea863ee0bc3d48627831915c955)))
(br 94
(k 6 9 0x5f97e3f22ff07e446410be212fe2ac6b883ddd1446b2d87154550b75cdf0e5f10d0f04c5543e4902374fe422a83b0f930616c7d05870b0d04c8731c187f872d4f31f)
(br 86
(k 7 11 0x3922a00b1815808008ab1954df26843f97689f435fb00fda0ad0cfe47ec038b6d413af3eb2d42b3f500a6e1880e4de9d4f404c1dec073d00208838cbfaf8818f0c1dc49f05bfb08c92798f8c99f0ab92672b0127c130142631e1a09598605374deea5f17f0262a3d0fcde2755c93747)
(k 7 11 0x570eae034ac55438637fd3d3708447ba842b9870d1721468c861d3cc02a3dd43d01694be30e16abc1e6195b19bab928088fe4875b182b3eb1bfe9b88a027a0c90f450101e8a16b39b992279ba98c0518f647b0e3e8e21d36c92798f88a2f6480b0cf86e06ba856be2035869f016121c87b920cea875c8690e5f137577f)))))
(k 0 0 0x0)))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x50004100010000000000000000000000000000, 0x1000000144000000000000000000000000000) :=
  (br 98
(br 86
(br 102
(br 178
(k 7 12 0x5d8d6f05c3e21f22a5695db4197784f8fd23f685b407aaf9e83a670cef2210f57d313ca11509f42da49892ce078c8f627b68eabbb84b8d04b6f1df57011df8d368f4ae1f27fe12c7a7d08808026a419f46ab213c3227b49a8e95403124066a0a1e86ade369bc6f0bc4de7bda08e54ae2a5e608c9c1101254ae2a4f4b171b)
(k 8 14 0x2307edf021a8487ea25acd081667628252a08b15aed47703e7cd5c6d9e057b5468263dc789630f46dd32856a57735fbd06cc68d3ff08407d9e86041e1fd40db287f14a13fc831bf0c7a7843ecf021e86c26d43a4133fcc0b3d0859204125e607ec4f78dc6d68be1a80ab2278b8d99e2b84cc43f62b8369e2b8c418b7c828a81104a56d4a4bed8c0bee34ae2a2fe78d75b234de0a171b2f315a7ee2d5beaeaa5695c29b52d51aba0a87ecee32c77a39813190a5042ec613d6c2e36cf890f9))
(br 111
(br 78
(k 5 10 0x2997c131ec480bbf6594dbe1e46b3876f41e83ea6c64682ada3d891f5)
(br 66
(k 7 11 0x6351af81b0f12aa98bf1203e3f29891f5224152aa5d58120246e34d6448fa84f2aa582b13562c96a126b17c211b558d15a8fa9879b7b8558de596a3fa63a1263e7e0329829891f50334f4b0671a5f60aa16376b56ba036334bab6981f610e5926231f80c08d1948f9423d0463ea651aac6c2f44ad6b0f)
(br 54
(br 186
(k 7 11 0xcb39c192ec0b0c131a03f2f4404d1833a63f50ada605b7e1d07e5e897db686bad0c43e4cb049463e3ea52058b411a48f8dfa29378b58cb2d08f840eb7883c41d231fb50177e0ee58315fab0fa8ce678c87ce89e82a53319b45b0e91804b19a8c616b20585a9788fc82c3e2e0fd8bcc15775b0f90d48351064746f0a81ffed0a9798bfe9f14b17ab1b)
(k 8 14 0x197a21f205ca61f2361bc4ffcbe1f814625f6781f1051b0f9142c62ab3c3e40e81fe6319ad07cafde8be0dd68ba1f8d87c97980f1d7378de1f21e80c191ff8983e0a1d630ffc1f236a60f4688fd0b18faec85e87d43f429536311ab5ad5f2b4533ff1b03fad5f00fdbd0a54eb43eac60165e61558d4eb4289554cffc6ebe46d31aac521ff87fea6ab1b5ffa301207c9483ea7b6a0b5fdcb2166041d09026845634295500b026863454067a684d6da3dab1642e2c83fcfc59299ff838a8965241f17ab1b4b))
(k 6 10 0xa6892fd681f0f0f9154fff456a0112f30f3568f8240798f8257c0f92b6f4ad5363a106c1f21f56fb))))
(br 129
(k 8 13 0x842d8b82f565d83657168e83a62c6cf0c43acf15eac538ffc3ff734f8b856215b1b0fb2ac148b5bea7170521e2b63746060db1b2bd58b855c19f41f61ffd18da8b3c2ff06c0c2e5c0eb3c0eb3c0c3ec0f0bbd041890b1f5c7092036522b493d0569306f2149acc65d12c7e67b18298fd891321095211316ca2f25d1703a5d0c4ad1167c754d8c3d2bd582e22aec929f5103c55e135b1b031f)
(k 8 13 0x1902ac85cb8331e484085e46a331789026892245de414d8c8cd4c72c330ffcd425a9aa89f60accc31355317666350cc6a6312c606014ccb20757c1b2f8283157633509089a714cffc1f61a88f2f741a87ca277c0d81825ac2313b47960798ffc0f465c2705663131715ac61b2d9a27fe060d9649b5d375a32e29547a26ea86b4848c97229ae6918c0d94a15a849a80f3a1040df87cee81e65f544d08ad0f079d1e8853316277429ee9ff83cd5c5194e9c1f255074b2be07c81f37a5363b5791f29))))
(br 66
(br 111
(br 75
(br 70
(k 6 9 0x3365658b60fb3359616b0b28115308eacaafe0655b2cc20358514232a97dfcc406e89474238b094a3f10e22b624d4c8f347c930cb27d25b09)
(br 58
(k 7 11 0xed945e498f83602d842907de68fd181600d946f707da3d47ccc14046ad8a162340d945fe8946bfa118c052a9198a3eb9a3fca058419646c2d840b8d0771aca0182dc50b2f093120197e97e2071bedfd5840a95462069303eb478b9a3ee21782c1d0b40ccc5507cfc8d639309)
(k 8 15 0x5f8524f0fd6781a59024544927e9829b08245636241f07d849e0bd458622824fd4098d15631f50225e228cfa5a2049afde14a7f69603028d94c097794ef40f8165e1ee08b9e22aa6c6c21782f61557f06c63d105e1ee178240a36328165fa265bf8a9d206c0c5cfaaa44af9fa823018334fa1395847c1f08834bf4c02d442e0a0885d0c01bfbe88a448d82a2c8dd0a7811495f8dab)))
(br 103
(k 7 11 0x15465ca0502ec2814487d5503710a33a0d1983300a1702a21708b5978594e81d967e157262e490b18c6bb11276e11ab3b09c760b06c0f9f20383cf140d8594a4f56068a0fc7603170fc760896c0df594230880c113f064497102b581a0bc987e1711811f)
(br 159
(br 70
(k 7 11 0x7e365f3b8b208ec496363f8a83f1b556f19ede07c0c118a834c58ecc630c71a5b091b4630d0de7e632a8a8f8036f500dbc379196c9fde37956c46d4c288f830b28ac680bbd8fafcd60f8454bd20245636ec7fb1f9ad7e09a947fd21157e2b1a4e379541f8187f6e2a5f23ab)
(br 95
(k 7 10 0x1b185c4611f0bdac56f482d4535c687d416b287c8d6b1fd4f50ab1b6505a661bdfa64d141aa4dbdc355d87d43f38a2f1fb505e93114cd441ae376cd6dc591c4b43e1ae376c0f8fc8bcab8dc503)
(k 7 13 0x194710c71a8a621f95a065a14eb55630ac5564f89115627e362d9566227c48b67e02e7b6f77392e7f5627ab945b71adcb0c20622f484f72d58fc87d71409b1815b608f4f96fc7c591c4e90ba28318ac6b081cc431864195eaad7c9f121164c667f96165c4594503c30378fd69b60d2cd5837a9d88df56365214e2461bd0ed1356be5eafc58a985f1fbdad0c21fbdab556b)))
(br 61
(k 8 13 0x668a1f507a621e607b22a25587678beb53bf8414b40f98b3c0a262c9441127d5831bd558a60fd0f35f67a48fe01f6066611498fe0e35b0274879e6984547c7103ecbf020e2484c31935900a1f60ac697c630f50e0af25a3209c3cc0bab2241387f4fae241a34be9e2783d15ab0ff09c0b7d53495102f0907f9f80cc1a1d4c0d545f81822a7a81b782a855bcbcc2881a9b7c8036f00d4c03ab1f051b)
(br 117
(k 8 14 0xed14ca1f1782b1a204620b453287c028d98cbc24ca22ac6048dc6d880ff0481562365f438090c8157c052ac3de9468716c0b051b0c5554c513b94d6214d623652438937abf135a11a2db093e270c650ff12622284a181f09511f505e18e5849518db70c44431146dd5e246f099606586365c8d7f0a25f492f710c5940645cbc4981048f80be58bd55aeac4906d6c172d8788bb1e89d8c0539954c6a61851a2a499fecf6c75662359271a014a636875b090f3)
(k 6 8 0x305bf2341f6e202d96e2fe0cc5bd21c6340cc3079e5b28fe32f974c5ea015cb7f0214b59421eb345fa153176274bab0f31f))))))
(br 121
(br 117
(k 8 12 0x1b1bcb4051aeb43ea156b4cb0f3144bbd7678de0a5a12b60d9ad2a0d9ac3fd952f2ac2912b7a259e35c1b6f2d050a43eaa8fc93da4247400f35f41d70913c5c3212ad56e0b86015ac1fe8bca805bb0909509050d2ca1feca8bc7c809050b87117162de0a5a348e22e4a8280a6909554f533c2aaca6da442171ace51f4a828fc8b6cf394abd7138540dd8b78281fe05254f4622e8a460a6360a1aeac1e6be00aa6891b00aff60b97d5829c4de83cc28c4d5afa28125f22412365207c769b094f49)
(k 8 14 0x32888d60e1da54492ccb99603656183f240a7838a2154a6de0a1182c5102d8d681f2308879892bb00e92162485c8eac6f1431048d3e54b8e2952f0fade0534924247c0d9680c01e89cf97b6c56531c25650bc7c4411d5a542ad88b51bab5683f38a127601f4bd5af957943e8ef14240aa486f092d05046aa18b5acf03d41424b53d465c385c0a6f762f385fbd84a7838e85918a5c051f2332d2e16df47c2479110e28104d69d90e0146ec4048ff494d60f8fcb9c1706c1516b4891f50741))
(br 101
(br 174
(k 7 11 0xf1696d10ee2bf60344107532703bca2de98326973044190641c223a3153891949b0c8799609a7ca4d040701f84c319088eb18da6f1386f1d6317a7bd321cc6e712074ca348681f8407068c87d8907c746222a6ffa0788a662062a6c6221e603aa67e03b7aa68969ab)
(br 160
(k 7 9 0x1b2de0fd634380a63dddc6bd8a9fbd8ecc3ea961c0fe5d4ad2365e60540d576302bbcbbb187d8c62f01c2c3c1180cc7a61b69ab03e469d0c434430708d3a18838189d9703c4621a072753)
(br 132
(k 8 11 0x65e4130f0964a09a8b4922003bd6f1d5914e3a5300e254406944b27d69178707919770352a0f01ed3617be505e1ee20f90e7bef032967b12e24dfa6d21885d1f0c4349d4eac0194e53c482a3ea5d5b48b87d17389a469ab298e8d83e3101e765f8f97a8ca1f07c1f330687a572c11d3ab5f40fd68af3497a81f9756c25f81a81b103c0f65ad05e0b0fabd10d3b153ab4cc1f810bc2f05d58791fad0f5763)
(k 7 11 0x318132f53ef38c65a1f41fe320fd59a27d1b07943171883ea3ac61a6ac0ff1fec1d531929c1dab698905c6210d62ff67b1d630d07c5e5d1ca3ea52e8bc34ab0762e36156963a558b83b5ec68a0fa362212cef3938f23c80743138eb187d17388b6d23eac411a7891b2d15))))
(br 151
(br 103
(k 5 7 0x19e332483e3b03c986b1f178df35b2c6d883cc1993d943b46938bc550d8223e070bab)
(br 75
(k 7 12 0x228145351066a71702a1866050798057da7144c6b10ce9e242d888cc0aa636248160a0b90cceac5415a472611858381bab3b550234e0ccbc175602eac115383cd5c539797ee680dd381607ab11a14f0052d970361796cbbc82d2f14a5a558dcb81f8fccb824168d978f9985b2f0bde444d163862550fa3f5ea63095697d10ec22fac71b0b29)
(k 7 11 0xad02eac1c3b1e41c11858348b9787ccc55919e4ec7d1f54444278b8090b0502d26aa0e378a0fa5c1fcb918b62d0c6462f97791948a0bc7c2f97791147163a7e1888f27609cc51f993071d)))
(br 91
(br 171
(k 6 11 0x11b0dc456aacec0e16025042620c2417daf6e0a82134500a8213e7016b7d848131f2460b825b70504a0948680dab1041a16cb0f8e7ab6197)
(k 8 13 0x1eca7449a46c33ab0a269871a46c0e86d59481b2f355aa8ab152aef858a9e246c33ab08d541d297102a0ae58d8118ec54157b95ab0a4d91dbd9cc790348caadf0e0a0e3561e17444cd869e035145a1f866260ed148c5c0d07e4b43fd1384a5a9707c45147406aed4cef2ed4eac4313aaecc14a7569663d94cfe4ae0e85c56ad5402c1c61cd87446f57c0b80aa6b301f76a0fb45bd7f7afe26e8120747cbd4c5cbcd1040e8486dad38098747d4c079045e26b40882e2a9d0f0457417acd87436aca40b1982e1d114f63))
(k 7 12 0x1858d0e1f51ece206aec23038447d42d19c4b187f603e885fafe6118437d6d8a9e246c330672a0b562a16c8ca55d1d8054392e5e6820eaa01c0d08aec085d11092ba1a1e448ba198c8ba23579a2e81ed53c16c5b4f51c6d5945b9523164b6659f512ab1b0b4b83a0348c16c64a874ab1b0516cb153a2556361d697929))))))
(br 56
(br 60
(br 176
(br 88
(k 6 9 0x2d07b6c170e80c7c4434908b16fb27e978651787d9ced20f8f56f8689fa27eb56c52213f4bd56207b4c9fa7fb1ea6d93f43fdd5e507)
(br 70
(k 7 10 0x294de45f010138e85c44840f10c3f4052187caac9308a9809f8b9088d21a6a09daa553568c3484236183f42f89a9823b324d4cbb119987fe23cf94f547a8098808ddd88b72a8a82a361faab07c4f8e888b16f77380d980f808a83501555303)
(br 78
(k 6 11 0xbc3ec28a9c7b8fa80161e034615404bf45eaa91eba600d1c7b8030fa8a80200766f5543dc3f40d06a060fbaf015da314061ee52f202c3193010f5302c9103b33ff)
(k 8 13 0x1963517a286aab0fa88f5c54fd6db28cec5d50a55e831a50fab3d136ab3101d986253026035359f68a20e8c54c557ec07b745e1f1e5d20f01a503451dd1787e03221087eca0063cccb7ee0c5a4bd401918f501f69a6d542c4daa9f8019103e50b5ba6904c156bf7407a4199080619858087d187e817828fc8628a529275e0f24c0a558fc5cbc4045f726f14a41781e3f101150043ee3fd9550f93ff))))
(br 186
(k 6 11 0xc5f018047407008b9b67e2d317c90fbe0b6beb1210086b011f55302a2e0db1dba17cf2b7cbc5f18fa60faa99e854ab1b2169)
(br 206
(k 7 10 0x6c817209f93ec6c00aac397c01018bfc03023ae027e2f85fe3f15790d36abcaa66c81c590d2997c558707f74ab11b294a65f00da62f91b0070b2101c3f28360d8180d5500c6c841b35a369)
(br 226
(k 7 10 0x3b61f560c8fd7cd91ec380087d5a1f7c1f106a331d07c466ac015f02d01019ec3828311f103e21f2be0bcdb6ac019ec3b48078f2af80a0f118818c99f80eb81e20c6e426420627ad6024e0fe4f50e0143f67f215550353)
(k 7 11 0x580c3eacab5f8f92af7c0d07c5fc71ff8082f307d597cfc46bd597c3600f5c034f51f10061e6252f30fb17c3ff0101942e7ed1de1b0f31297997882803ab2afb4d536c945f046ac361e65e6d2248145f0145f250f1188624983ecfc075c3100a0e1e216c3c462529f9098e0f301271440a0283ffc70fb2fd8d9ca051267fe0f3c7550353)))))
(br 78
(br 81
(k 7 12 0x2c4073f900e4e408084380879a040d4d3d42f9e8365f1505e2519a8081dbc1443aa8548744ab81fa891b4f0d74e31834870298c043ce842fd03cc6ce701b55010f34f501b2bcb6a0c6870d21c7405c3f40c6c3183c404318c8c63a07661e6299541327bb641fa07fb302a6c67fe1f529)
(k 8 14 0x7fec62242744a7ab483ff8f500e3a1489a7ab190827c48fa85f31868b43cc0401aa2c52a97d3807630008daf76566ab0e1a81b6cc083c054c01e02a63606c7a030ede205f54f76cb7c9a58ca4ffc1e83f61c628ab182a4f891f50b0771b18c634e86a52361fa1483f61c39a344ec687b30508a808d802aaa61e60b50e1783e28079d0b1b3d381fe8a84fd532963438a63629a1c4a94affafa8111fc083d3a21ecc1b530b07d802a98d8de0fd876f1074190fd01c6a9d532a94ec80ab180155872fd05f61fa531ba33ff03))
(br 72
(br 186
(k 7 12 0x2765c4f070664b97ce581a5f83859780d455f9942301c061f617c1c1b960b0b636d20d66205dfea83107ad534f502f981cb05f292e0ddf2103c2381027b63187e4d62ff943eb4a42f10d1f)
(br 214
(k 7 13 0x1e8a65338cb1ea1949ea539662668a47c164b85a0e4081e7e3e01c142cbc6f9882c118380e165e5581fa36148bd4ab0f317a4ff79812ad5a1ec63e2e0e97ed7e4f25c9e03ec372c3e62034140fd490b350741b5d8781e9718c7cbc160bcb34ba181ea6c63190229878a8d949026735405ad0f0703)
(k 7 12 0xe01d3c3ec3f883cd1eac66fe59098806ef9780e6a1606d562a6a94b2c1f6046cd561b2acaa0ac546d4e5c3186f540ffecd8f741c0c13cbf44f06bf887985c80d8c2f5e527ac08c61fba3e03e5542f3d51ad3f5be0520ffe3d43ec84c43ff0300e1e16078fb185eafda9accaa1b2f8a8be0067eee70e14c6c0f35f1517c0f3b307f29e079d7c97d4c290f9635ff5f5)))
(br 54
(br 81
(k 7 13 0x6c52528bd59e8701d540a8fa9e80fd6f1298d8035303e554a7646f11bc46e8c07cec80f9d96f2053d407c8520189e91971795ac1b18c5e652298a629051e45e603c8c045303004bd4170195a7a88717a87fa0fbe9014fd903f4de2319bc463111b18c63e906846846f03f4c69f631d594d18799ce5c8340f4200adf0e551723b56074a756061b61c1dab172925)
(k 8 12 0x449d970380d9739c5194818e9b9068449594739cf86812501b72ec859ca4ad60e6a0bd466c31b00c0f0b6703f19cb01a845583e72c6d94378deebea06cfe68c199fe5b28a303670f30a405298d84bd2c08ff23fd48e583fbf0f33e0dc0cb81c02f283e4050bd4be5bdc8f37486611e53f0f0bd907e1e6d016038718caf9ab153697e8530306387bf15581ea61637467fe0d85317a0a1f606157943ff5e82836a617b2896b01))
(k 8 13 0xc9a5ca058100a2e1ea1c0c3ce739c7e406b28ce2fa08347e053f4409fe83f541ab2ef89ea19465691a8053d425e5d507f53fd3fbb2efb5811b1a8d94352521c364f5054145f500ec4588e9063d4b3a3631f0f315e27531562a3659831bf0540c3f58c18d3ec9ee1f2bea00c1f9b1887e87e5f9887c886b307caaec9b22f87e81f2ab896bdd0040632e5913be01faabb1448db4801d88d8285e0f39c9eca7383c210c9067f4260e4a0b60de281b280f03010f36fb)))))
(br 176
(br 6
(br 72
(br 81
(k 7 13 0x263324e043ff0fa927561e01eb413333743c4991c09083ff0f33846fa061944c0e0f01e1a076fb0be42f9230ffc4c3f45f8ade6dc0d89874443ff04ccc14846b43c5981210a429858ffc3c1181c22a61ff8dc081c7a83ff8107a781db75c83cc9838613ff290309)
(k 8 12 0x5844118d02ebc112a8a5bef233a5cca560484a22970b245230244b861a05a12b27611ba47febf0ffe7f4231680787ae0135b623ff1b07351947fe61a2922ab6ed98ca05a283b2505f59221ddff8866613b3c3a27665ea07a5c0f079307eb9250ca660f0fb35cbe9d6191a1e8afa3281c6603e19ba1ece1ff81e8a1ff8943403d84ffd7f2e3081a4acbbe078443ff0707ff667d30d9cc43ff156a6069ff98b082c4e827361a2f839287fe9d0ffe0455eaab42d3ff0f3b8f521))
(br 64
(k 7 12 0xca3500965a10058b87e94cffc6c043ff274bd5fba113a05cac5a42352fb2fc1e5eafdd08a87fe56d082fb170ec48d9d88a4b85a7603c5a45310d211861a3b350be3a1640c3c1888864049bdd03b6588d878367faca328069339c75fe40dc7a926121d33d68409fd49ea1f1f20d9bd5bdf7dba8a09ea8a1082dbdc3c145be63cc422f50180f4f519813ff0161)
(br 88
(k 6 10 0x1f41338ffe041f5a39dae0e204547a01e06847f6c05579d21fff38e90d39cffebc3ff692f9081a3b1cfae0e6a4081f2601888fa210d01f26352b40327ea9b6c44130d8f51f61)
(k 8 14 0xad6de9801aebd95e6274b0069601bd87d83d010f348020d97a7a7b6f5870c41f6691be0346017b4520b4043dbfc18874840f3c80d2d9835e907f9dba0cae52600a1853015105a421f0c4a203020047d4194980c3c79de400a883e01930a202006f202160a37e203b70201802a3cf5e0354429288f8198e85d0c37aa9a88087afd81e1f50c77407ad123aa03c0f763d40cf779c1f4600f9cd481739ce1579f76bc168840dd2e7791ce0b8f50482e06a8a2816dee1e020812320acaa8dfead031f0fd613ff))))
(br 36
(br 78
(br 154
(k 4 8 0x9082d20e299c9f1527858c24f1f)
(k 8 13 0x84276105602353b19c2c671bcff4192b0304217168e90446b08ec161a23474321091a061f601b6d8476ca5a96a1fe93d4e2c38a5adf876069083a870980c6b3de88d0314436160361602c20886f78d01104d43dc468065a42069ac48620311a352d896505a350168a031a34a35859ec7545d89c04034054d9400a9a2865213f062cf80b091a01ec23f202ce3085f808ac68bf159f65030f4020d0e63fb015f02e1fa5f0027eb909d881903b3291f0f30cc1605eee4303d4aea62207032d53e0f31fa7))
(br 72
(br 81
(k 7 13 0x741d05906ec2f84d04e5c5014ab1db30626b765ea01d41b9049a8b9c50791be8063503a5e0b7905c03c4c0c748d9c27c9a9c19ab09edf64fdb113f4ff45f24c3c135a0e0e836410edd81717c8985e3a5ea0184c3b260e81d2f0367110cf5a0565f93ad0f2ac9fb02761656e461fe8e92617892617b3cdcfa8ce93af1130d)
(k 8 12 0x2c2b339d9943541f71a8a6701f92b2fe18228a4a0b4ad5f2503d142b57c959c1c2b00e5ace2fa7449d687a29d83308d84c48d118180d2d1981d535f25652100c670900c44590244125c3194ce5ba2918683109005256fb1e4d3ab625f9fe86709ad072040edf849d9a89b0903abf69b25328d21f93b04b36651563f276034820b1eb660e8161e0250c36ec1d01e5645ad03abf627eb766c340307672f))
(br 70
(br 132
(k 7 12 0x671a67c0c02876cd5612ca6a075147e2c914ce060e83a6212020981ec208c3c41f20205ec6ec0f1581e27e33e05c3a0234b381f23f19faf31453ef62f86a1180d8be83a450463a0226c64454f866463a0766096bf15db08f1bf959b352c1db177ab1f)
(k 7 13 0x69a8564b5199c49af83b6618a9a8c9667090107f29f1cd5b9ab329853cd0dd180829ace8c0f4bcd06844547c169a884178a297c7d3a7388424d562e5e23ed50d1141d006535fb08c035957c7cb286218b7c85e23a8b1a4999c591f22bc81a6288c7cce74831110a2e26f7939f0c48d143cc5235c48f917cb283a01879e59f540909c0a7e03e6cc9353315f0161))
(k 8 14 0xaa09cacf0217879560ff756f56607eaccfe413038ec07c86d78ce1eed15a0ebebf600c3a4fd1f4e8be2f9886a0a0e27eb54354d840700c0983c5c3473d6838fed9281e0197d5a1c6b43c73da812e77f913aa61b7107d093fc81b7f5710fad1743a0e81f21a6203dd4501faa0c6b471d5ef05c310f1f904c07ba078c4123ace0206a74ad055641abf60b8149636ca0b2118780b3808d84c407b8818560ec980c24046acbb6274328985c1ab2828ab982a0c457740799c5415bdad5fb03e4150143e6b40f9891b3b8d))))
(br 26
(br 91
(br 78
(k 4 6 0x295707d4c50181eaa7fec227cc1f6c25f8d)
(k 8 14 0x2aad3bcd01d8f94f98be5a49556a45e4c504c7c17a94cb8c579018123cc3d84ffc034cfd24f981d4328afd87808015fb07dcb97e34332792f7e06a28661e25cffc33058443c5f0d02233298780b0887e4d2762a8ac7d042fcd86d9c7a80f9b0b41e0d0b00a821d1e43c05d2c4c3a223e2a8564f693156a3e308fc9d97a80b3b03a5c5597f4cc58f93f100c1d5ff0510f1f75e8fe83a51d70663e0fc55fb01c3e014a4bf2e5f3962f8661e018895a08cf2136a2a98a3ac2760757ec3b0781e525f9b0d1878a0d076757))
(br 111
(br 78
(k 7 13 0x6980f859ff98a1f3151417675787d81e62454cffc3ff059060ffc750e4c6b978a88a80b0e8161a05b231e78a8a1fcb99f55e40be7942c1f50ffc2d14ce1e0cf8b7a0ffa44e1e6bec217c67528ac2757a5345d5b1150a7623ff1b2fb01f72e2cb38fee05d2ac514075fe514db4ecb99f540f35f618d)
(k 8 13 0xd8f4523f6a2cca62fba58fe6ed92ee9118ff42f907d81e1311844ff4479bfcbfa8479a3e3fc9d2f25f0c4061ecec2102068781f5b9a76198340e018a2df2018f859a633b96055fba2441e681e505b8a7f90f83cc51818f324c52d3e9792b41f03b1f255e9930dfea54b1886926479818587b09ff82fb0746d9c62c7c9bdc37b9fe43eb427ae2834dee1e6499c357ba62ad40d49bfc8bb97aa0db857c0e97fa46a8187b3801c7cf281a9705c7987b6ff2ad674a0fdd53ff618d))
(br 121
(k 7 12 0x5094327fdca8a66aac9759aad84729e412c27fe338bfca4ff03b66314b96ab97279c71f03a6703074163381e38b91d1140c7c445737ba6c5763e1822b0c687c670142e8aae461a07c1fbf57b07c86f7b52fcf7ab6207c8f4ff4670fb0c0f9684d680ea5ab95ad5613ff07fec20ffd85bdf1c1c090247c1dbf095d5613ce38094f0b4cd290253ef400d84a4094fb33ff3b)
(k 7 13 0x6719c5779052f2229d9704e2207858387902c3c56ae7601a0757cd026222283b0859231d8460eaa03a780e05bc96a9503cc3f48ca433848168a14c9fe3f2638ffd7f29f615d9eb4bb3f790ffcb3570ffc3f40eabd391830c99f9275a0e2b9d8bb33abb1c6706c5c5d5127c7454574f11031f))))
(br 78
(k 7 9 0xb30f31ee98b3776d94fda5f018bbd987982f77a72903cdda5f3db5053bd0057b1225474670b14c6a83dfaa07e937660a401bf5b3d30664203026623f4e80a98799961fb299c07cbc5e43f0fb151f561)
(br 70
(k 7 12 0x20447c5994c7f345994c9ff0fb1f128a84a29d69e8ca3359404d33b8a557987ea8c414bcd1f12eaca76c08a5c1a6a068f8be2f9fe808020d4032e3d801c503e4c52c7ca74c00948535e00afafd81a0317c2f989fe8083e32c7fa3e03a618abc315f5fbb307faca010a47c5c8f8045c8fd787d811654b813151f690291faf07da74eac4eb2a5c2a90868be07d7c1f793fd015361)
(k 6 11 0x1943d0701c07151740e0d3d1fdb1b67a1feea85fb2f07fa1f5d8f901d210d2f11503f233e938b9c0703e661b5e1f607cb4098699b481d651d83a05075f6125))))))
(br 186
(br 16
(k 8 11 0xdf601aa31f6917dc6b5fc06b281c18b88e3023e32b7d93a766a9bec1f7281137d8fb8e994d8408b29ca74eb83902ef07caac0ed58185d328689e0e20834a45c7f6c9432ef8de00efab4add36fb6e8ab69ef9d8314057eb4c5174047d58404ca7941194b8956159fe81822048685fe5073503ea662ff6f81a308e81d1f0ff03e3aa7ca032bec212574249e8c94b8856748e8480edb586b6f8ce4b99e1d840562a70f416dc4ffec21ed84ffe6baa4f05e3319c532f10161151f5c7)
(br 36
(br 121
(k 7 9 0x6d843e0fa2a3eb8e0255c4a0cb74ae20883b64a3e520be925e358361f812309e4b863487c2f97896adf03fcadf61f6ae121a17f940fc0a79aa21cb6b42404ab9841fdb25019112ff283fddb096b09e3eb8e0e0652b693893e0420948adac06d253c0d8fafcb4672b0adaa03e46f7dac124ad9c1bd58d093b)
(br 101
(k 7 14 0x5892c6c1b1505ca459806fa0b41c760dbf50ec9eae15ccffab83eb8e16c68271705a2e16afc6454be15c5ca43ff941301cad0fab083eb8eb61fb9cc7069995abe3a2f8fcc41301d6c0d1de5052ca0ddf5307c0e25b0aac071b0bc40e0dd58a825568c54c31735f18432efb58a20bf2b7d5ca5a40a9d80e3b2708dc711069681f20cb9862ad535f2b4c218acc0d7d572971)
(k 8 11 0x223ea2a2b9486f0d1bd7e2a069487f82555ed86c19846ac541041c8cca2bbc94b48662315d8e616d8a846db2971067565763a78612906c3d15034a41d8aef87f9de1b0a97611b38d609abf294b483b1b044762a11846df652e24f03e14b8a0882830b3bcab1b1a47e31f214e98bede1ab25e06622ca022cf5a05d59d80a43d5c444160e2740e169313c2b651aced8e227fa0ceae24b5bc862662af6cd661638881b0b0b413260d8883857ad3b1f03)))
(br 78
(k 6 10 0xc28d1cb1a020c54cd57c06aba373c513b8011d5367d89a6308d461010f6c3ca1846a1b584054dfff5400b08c33e27404cbe58d152353c7d48da7)
(k 8 13 0x27a8f88a1f0fa85a01c857da5842783f54f2e05c121a1d849091186812452783b383a07bf350820d7080f94330780ea63080653cace03df908172904edf8a86abf5a76124a4693db3ca6be07f9a74c34292f94dca4f072f0f207819497cbf01a98075f05f0fad05e3e40f0fb29e503456c380dad5f149a852061201a691f84daa78fab84221c24e1213946ace2fb4cbd5c4f1a85e9d570be5304a2b0cb97e17e812361e0481dad0fab7c06e5f281a128a6b85cce7287f81fa5f5324c5e67090f61018d))))
(br 196
(br 36
(br 78
(k 5 7 0x1625367a1cbe0054d9e8703cd7dac5f0059e870305fbdd53b8d)
(br 54
(k 7 11 0x5f2ad2c1a81a5a023382aca060e2b329853cda3015f0bf9a088fc4362f355a5948f8798563502ae20b05ace16b28480c683543cdae1aca5fba481e707205ce2b04411ab6781811ab171f25)
(k 8 11 0x1021a6705e061e7381b020187c38a6be259ba9f6534397c0ba5d590e3752eaf7dac050d4660225156020651894014fb01a0211045ac02d892c4b6b2f31b2f8230316a4600818445eac7c3cc0f99c1b02018781f28718a3b561cadf757da5f27fc049af08ff75405ddc3757bed60540fc8dd5ee80f101564bcc1bab76956bf5a17dccabef0243f164fa834b3fb58838a485c0a0221ab1bd58d3b)))
(k 5 11 0x7fe0112905f4fb2594e68f87992f1bb63b05f2fb8dc7))
(k 8 13 0x1cc39a4808ae3d39804b35a3987982d0f32880f94934ac8611d8876257ad03fc9e1f20a40c3cc5c2707c85901a4a88df20f90fe8034fab4898421f808422d1981a1ad83b01164545214852e21fe00d9c5e0a43cc7da45cbcc5b531b0123895a01095f93d2fe78092d00f30d2796ad9440256ca2024e2f8a44f5e80d2def0b46cbc930323e092d015907652094a4f6e2148945e1f6918e3e9e2e0976c2d8d87a1b6b128e62d8951aba03d5cc66f7540daf756b4010047fa17290f30387)))))))
(br 82
(br 86
(br 178
(br 102
(br 190
(k 6 10 0x6f95a7a17d894ae3f50168c008023ee22926030273ba2a0546caeaa429b4ae1b6ea780bc9892220211804d53a1fa86a4880817014fb5f5950b235430947)
(k 8 13 0xbd5b40127d18013f50fd4251c9d23d5c4f23a668c3d34c6c9b570034527ab8788e129d6f102b1aafd08c3509473f5df11c0dc691dbc5ba3b6836e98fd63f40047c44f4b1b8d8f7054ae12c6caf1a4ba0c233f50482e3daccfa3c7ea86b8fd0bc9f050f404850234a4297ac0a29c8111af08023e8fba37f9d3fe4983d4bd5c20f08fd3d50577d5c054fd6544309470170515258d8126de3ba722a2f9a38926f8f3d75))
(br 111
(br 48
(k 7 12 0x651f0be4241f03e59510f0b0920ce0d7dcca3e4a89e1e1647eb852a03095f51b4218abdd18093f5092f603c2c122a0580a1236bea092f63daa45436fe708e4a6db46bfe06cdb46194fc0dc1bf8f84995006420b9bc5743c2c0e9a8a27e12963d8647b1d012ca24858a81fa85d481d231f3d03e46502f10f9490b151b75)
(k 7 12 0x58064b12cbedb43ae889605bac79e812a302cda1fa9acf4016e235512ca48492c858b8da581ed10fecf40f9047dea625f44d63e2151b75db00b048d9fa80a028fd8557fc6d0dd187d0b368f44909e3e215171b4b8fd))
(k 7 12 0x2dd141d098288fb9b612072e048f8d604ed8122fb1cc7eb29980b10b28571d090f455024172e1f475d930661204a484b8284819a8173a2e90231450ba06aa05c03558323f604db00ccc7d555d0bc1f85c0d1403550b9703a32550ae1f918ba82c5c6a0c53cdb189980f108d91c21575503651e44f11e7d94555d1f11)))
(br 154
(k 6 10 0x3157e8e5710c21b68006a4fdcbef651cae7e604347016c8943f4f4098510901db004250fd8fd07c25db0be752a61c80217150fd3d0d40b9d5763)
(br 194
(br 176
(k 6 11 0x96428030620612aedfea59738c1ee08cf3a239dd1f290426214857096515c7c741a84866ba0b05a907252024091a9486e3449cfe893ebfe46a5ed9a20e902625f6398fd01)
(br 180
(k 7 11 0x2e888a32e041aac896c4594044fa92a20597030060a5116c44d451228ea5219a14160a288160b2e2d866350bc2c15943329c336d051fa90e7518189e3e0184998913f2489eea1f110ea0505f61ee2064917f8585fe2880a5103c7bcaa066627c3c44fc1aa8887f3078a4afc0956a5c0cd76c23b7a87ec3e8451d32395ff07e3a05d92589608c0ade511505ff060555a38fd01)
(k 7 9 0x44d437a38085224cde8e03b23287c35111c205bfa388e0fddb0115c920115c64133109ee23af9f58470b6f509eefe71e0b527a11c91574e94a045d496ca1f8f9481839290860fede0c9c912fdabd4a41f5b80632056d470155)))
(br 164
(k 6 10 0x379c8d63907e9e81f9fb97d8044fcfdddcfcc0487c9bdb20c89c446f3b6d0092fb013a8ec1f864043fd9bd05a4e809f802751d9387e9ea380307c25a52111026da1ce7ebc6d53d3b57)
(br 180
(br 200
(k 7 11 0x13c3c2494802fe3e0892e6a7106aa32a16009a4354909471247ea278b6172111570fc490c9a8b6144d52413192703ad21901f70ff349aa4ac97e14a8a642fd9a52b1a11ab8a91ad92f985a8d4cdf988e6f1af56f0bed320fb97eb77e627c8ed62afc7e4df25f699af50fd173b)
(br 206
(k 7 13 0x16c662ad19a3b2290060bdd02417aa0867e2a2c9547fe8c0a2425d0f03048e70305cb27f2e2a8ff188a012022ab2378aaeca3897d502e424fdd02c07b948ff1ab80657055fccaa00c2605a4a288a01248925b3ee7f32aa8849bf13e53e515d8d92f14ff05c7dd5564690b85a552ed5e3f5fb05d11118b8d43ec27bf150d21903735b3b)
(k 8 12 0x775e992702c3d2a87abf6762e07a321c74f8cec0483d16d20147fc3fd1c0c00b444e8187c048280f1a389201b48060a76de00f45b20fddbd43fe078914abb28f5202ea45957024954185816029562c0d1c548287e2b7fe0182d03049ce0c818fe5c0b1a87e5a16948aa223e8e0640a06048447d5f8c178806322c8fe06a93f47d90fab21f45a06b600cfcb2922a8c82d2dc329fe37beac85a85033157e0335053b77)))
(k 7 10 0x500f086507826fd64df16f74a42c87fd2c011547054520b88ab8ae01d4866010ec7957810541fae63983f03a52085a887600a395c47148ec022a2e91c2157a91902c41379d80b472bd4829e81cac85d59dd290829d59022022e04d4a38761dd78222ea95755))))))
(br 66
(br 178
(br 126
(br 88
(k 5 6 0xfa23fab4bf40710e98214d2a8337f154bec568c03b0b4421a31140e0939d5)
(br 32
(k 7 11 0x337b0d80329af4bd1cbdb6bff8091f707e126601c9c0b05e700f612103c7212408053f1f77f011507e120357b05091f70242c4b02408bd8229602fe3fe0b80aa6368e01c6601218b01c3d9f83a6611210cc3f930955)
(br 200
(k 7 11 0x1ac1c7f15734241f9099a216958574292a84c0811cb1890a06068cc243f85255cd09db0c4061895426047dc05c54cc09290cc22aa2ab5b281f21062861b098300245088cd240925c0e6a5299b160f711030b)
(k 8 14 0x1a2cd2387fc00437167ea1ee681204c8812168e1e33456341b238e41507e128efe31af49ee52bfe19405f4a2aa609d9802da32154fc6222135ca853f18ca9090a3dbf994150cb4a917b11642da7e00ccb9a0f70b5d0c4850301401abd17541155911559435be8142c1c0b02edd2a429f9060b21f34fe56bfa855952103f267e1f8868f51fdb9232b5e1f604cc47f51f828a618bd94926aad204c623f27adb8f691030f0961))))
(br 176
(k 8 15 0x15c3f92b8f57e42100843013b02c430ec7dc16de66947d97a80135dff43c01793fd0765e19908761f70f42c069454528030f452fb12d5c9a9e03ef41fb33d9363113b9a393d37872f67637c87c0fd98563ddba4fd03d3d2ca43087b87b617ff03e0d59872f6c227e81d090f74b2907fa96259484ee6a5a6a7cf88420a9541c4f1c9d8233b01d07de40c2caf9817bb3547f69f22a479a96534e06816020700e060390807d12f05e1a086541ebc3ec2907535bc0381803b0b883a0706c29780e42d2334f4cd290062f4a908859107610f8b)
(br 196
(k 8 12 0x280ca86d97e8a80b00df404228efe239c9a2132901c4201c2c126a3f884109f8f8429903f49157f0b0fc53490e8480835331643a023e80f133951a86635038182affd180a5f33b86c0127e81227ea8e04e445cd1514622e6ca845cd094711d9a1fdb5949d8392fb10e7a4d8b3447f2fd00c1a17dd297b80aa62a2de94ee5329252cd9a1b0164e1a998017f1b470fec3fb8d066389fc068c8106b6e8a33cd2fb0023ee0b8597a0fba9d7cc01079fd97d88a33cd4715167361fd86c01858230a695f317294b)
(br 236
(k 7 12 0x7904f96d255ec5c1f609e0e2e010f3f05c350fb09e2e009a879887b369f824b69a98aff86dd10d53f4189aea86a1e4a1e454053106a35eeb79819590bbc801132dca5831f01481173fb3116e428bbc9fb682e0445cfc07a8f98bd9d8d60b0f9060b0b8126a418d47fc3ec10c645e17f80ac8b76ba49a865d7418263242ca826222e1e1a83fa218c8936eb217794b)
(br 216
(br 109
(k 7 14 0x1a5242ff210151a18816bc049c2f70287ea08a5eac3a2578fa9602b0e687d017f0fa9603d1d3a987e2f70a6020b4a2a8a60a361f52c053e93a07a75307a80a02a147dcfa7a3206014230f892c1e35e42815e6041b0905e20693014323e22bc0d2c9b0f50f590a507a82f713d030f0044b9d8040c321f924460403918234b3f1a5240fda6943d1b039517)
(br 87
(k 7 13 0x2bcbfe04b4405cd6101e7a2124e75410e8a7e9280a4fd27bd849cd4b005696d09e2202838054cbdc0c0f508c067e63493d2cf62e24c06bdb72dcfcc4317cedd2ce110c0ded644d9a52c170041f55dcfca580166a58ffd183e20128e39a37b23409cd0068c034f03206179f94b3fd0067e63e8041f59f94b0c3463927bdd29fd82e20614330903a7)
(k 8 12 0x1461fc0c3e24a05c0449352f43fe01f34fed5a06960995e02351f449110a231299701ec221a2e8c04695987c4057b3b0313c1feed781f108d2edc35430f19a76f2b24b804011652e5ea573b170127200bf8532181806ba14804258401a99289faa33b3f9810bc27908b8392153cec04aa8141c0c4f108ec5109010ec2788a141c190b80c66272100a337b259a859cb1d8240b87faef67f60840e2c068c139082e350d04e42175ec0c51353b0ec790901810110f071ae1b073513c330393c0c3f0901db1f7)))
(br 200
(k 8 13 0x6018fb829af06cd8daaa02c9ca52480e32066206a940d1904812f28d0da321eb203dc50a69214a569cd204950da3034698107a788527149e84d0699954027e62e0484f0304813020b825661ff005b68c7dc1885c8c13d24366c4d8c859e5278b9485807ac85d3e0c3dc0ba6d7cc090ce9d1c0ce9f34d6535a106e28510a1e7eec242a680fd326f340751a6822d5574f05c1adbb28334f04c1a39360347dc2f96d17292f7)
(k 8 12 0x223f31f10d24e1705c496f39909f06138ff936bfe321a47fc9b5ff0063fe0f3ca7b85e2697ffa52dc02ca8b80a02b49380a099392a2e0bcfacc80a0145da47413878adc1adbcd96e0a5b85c4e0383191f109c2504584693f957a8c2253f700ec2bfe0628c0e9d4db44281f60f6112c582545c3584768e0cc0b05035844b1600984768f0e0047c52a67a00a06c2290521ea2bcc94cfe4028c43aa503014933f5903c53214a44740f3c822d206c8a0e945db43302f2a5281828030501ff2a0317293d7b)))))))
(br 170
(br 176
(k 8 12 0x38deb228898511d9221b361444cc4292d210465a18c98080b9706c524d1c84833d7328519b024b47f5de5fc21744c0724c24511885d2c933b010f212919681a0bc28997db826790e20e389d81b3f09011341d81c022a3487ca734008a8a4bfe0045452c3a20081e2c8407894876860d9bf141da2b9c02259481f4b004fce2d44be54012140a0e0ba1807452c902a31fea344a5fa3fb80e8a596116535745d809760e279fd84b1f716afd8bf653151b03)
(br 196
(br 132
(k 6 11 0x1ac1fcd1288e6b17cc25c2c125f68f715cd4b0a54bc510a09b725096442dc343c5a6f42dc8c127d3480f509433501406cc02414044b3553)
(br 48
(k 7 12 0x157404009fc14dfc052fc60fec6d2c849732ae818e3041298ae6a5909747c1a86853ad4e8151b3f010905bb8434837a00b856e01d3d98485ae5738e346539fd43dd320ff81a2a8708602a7b3cd953b)
(br 216
(k 8 14 0x38197651024fc040fa46be602a60120346538d0fcc14cfc049f7218225d21cf885a7e65303a3128053e90c0c81058f894c031fd9f9853295a40c7f7bc65fa00c016ac083cf8c3f0218084d7842013f10c7e252de8433fb3f32981f18a53f01ea9f2a7b33b2fdcd0a66903004fc8fb7194c6ce41165cba2205d0a0a2d070d23fa510eccec336079c660196908121112c1c27599d9a94a3f14637ce68e78c094b3fb0fc10cffe7f79a39e33f30fe16090fabe7c64b53012fb)
(k 6 8 0x2c81af9f1e6802e31297d86c07008079a38e04735fa38c7c4720e78d467e6360432a0e05fb2bc64b014d8b))))
(br 216
(br 198
(k 6 10 0x1382e596909c9508908348290c1cd47d2180988516f30353fb517d14a9b3112a1a58b2049643fe0f3c809f800ddbe89c13cdae8692e88806940707ea579014303)
(br 194
(k 6 9 0x22b618b48a2431cc4365d7010624610c0422b66910c7198b9eb8434a6a0848a2e9980f2f6381eca9e2203d3c35050710c21d687886f221d78276d0fc868a235b0103)
(br 200
(k 7 12 0xff627ca1852c19389e8ff07fa18fd80fba1b7ad980f52d05802038306c86b620c0c114da1b798037100e15374607f3401094284f43018133f2ca144076e167fa6b806851f89769f3063fe058434f97113e4fb0a03cbec477f03d46207b8f802079a9f4a7f6003af2d00c1ea160344c660914a460385832713fca5033fbd)
(k 7 11 0x1873c65b89f23b092069ef066b97881d9fa81ddafd97610606b60c813192501d79384a930648308d28184a03af6909e01c28c89303088b6034a7e5d82552989060620c0dbcc090798264a03af2701e75e17fc9eeef83031b09c42bfd83feec035b3f5fb6d))))
(br 236
(k 7 13 0x2e04a2d35ccfcc13b7996c4706b5b25293b0039a8843ec215b2702409830297c988410c85cbe5ae1284bd6129f987617412524a0b40666f49ebc42dd808ad93909323f32981276027eda0d54c07f1f63f7c67e6360c8865e2b708c6a1f6268a48eb635c046aa609c27190a4bd647d1386c5c3348e4676073585021919a87d96c2d086526a2880eb88621f084a43b759094b)
(br 200
(k 7 11 0x4d1482f9295fb1e5b40982229dbad9386a29db8a68511084a62dc29025d87a78cbfd81347fa14a6da17c88a7fdf84f5b0648449350270a4f0fe8276e2e4a41cc86d6101d5c099fb2147142b684241b8a15362c0081f34094093b469a03ca62207574f05a1ff0fdb4045d114703)
(k 8 13 0x34f1c69e9ae61065f29ea60349423991a429168c84611b48329508ad939089e07ac28444cb4ca9767fb4c899af27044be408a7f84732d23e1842c761dcc96e4a5e2e08d5e29876ff6995b270955e128ec2306052f9052f21291b49a87e1087e0b320294c278f308e66bc0297c8fde43f0f010128e1aa784fa51a47c5a27976bc440cd3c475e1685f5e4e2940a5a7e0214c4c47889c7f32530507036d))))))
(br 194
(br 176
(br 111
(k 6 8 0x1304e190cc3c40d540185817520a01291933f0defa51031d15f260704c0e424b81c6126afff38434a0a27d09933f31)
(k 8 13 0x23024ba6603c7c2ca4551882c05850704341550c420c390d541c516684a4b01ff228504e94c53d425188c8681a2ab7993a6508c263e10d3d4321b5e12d540307e5475bc1d67fa7902651bdde129fa4a83fb23ca54a56561d12921085b718a28ccb3012c3b20a0c4151a1881e20b056f30cc5105af1503ad1212e86f051bc7424a6a473a8874cd6888a33bb00ecc1403e5eacb090510a123a52074a40e9e0580f27eb44841f0b290380f1410d552f))
(br 180
(k 7 11 0x5b69090581f1bca2123a228a2bf335b0667e1bd042c16a4d701dca056f04352c232aa42d90b792c492d8788f8923ead85fe4f7050b03c45b7d0a3551fc722ade2751090109727a4858515b02849a8b6288280547d9015bd437a87c5543f4215af7627050df2a21f56c3c7bc1902aa8a87d40a4417c64b0350528d947f0b5f3778a8651f4047da325ad9457ec3e80115ef05d96f03)
(k 8 12 0x62709e45366cad86a27f866350301050b6c2d916d5f602eb9234a0e8de6af056f56d06f56da304db0f7b68f7363dc015b461d9ef00309055f300e09610127b615f37ff097b2bf21ee00c1400e45ff6496016deaeb053d47a9014be6016a40bc5f56c33050100a02da8ede4e81c835b14411916f0441d0d03b481087884679690fc46791f29126d2058f8383787aa18c47b3683f3690fd2f5be44440c331887e3e1f8883c4070220e368680983028aad938a21fd72443305016058897c8150ba5516f0155)))
(br 154
(br 176
(k 7 11 0x38c9a7b09f9a4d22dec6f526a5ec9aa6c9aa967f67a19a4dd9730a20228db80f1519501f17b2253d0549eaf1849fd60fec544d4fcb13c5127f89fe433fb15014b5fb2fc09214bc943353d0c4d8b50d649b1f0c23a06aed64952c079a6fc05309285d9861010040f70268f64ae336a404ec98404f401094fe4aefffaa08c5c332765c1a0f80a884301591501c4b014f0fd)
(k 6 10 0xd4439508f18941121ec809470fd06da34303e2a215c72f687c626ecd48138735f3aa04ec89433427651c3f4f41652fac510109c6a02734c20200bffea838ae824051c014f87))
(br 176
(br 151
(k 7 13 0x7c849b0907c8c2d07c25e44f1183e489a43e12f2853b05af222c28384d87244f47939ccc7cfa0207a80e1f6dd0bc4916f30f1f6bcd24982c669e49b88d705c887cd2f285190325e27926da49b7d01e15740760b2a084764c01332d43)
(k 8 17 0x12885310700aba1637b82d91138541d29854e84862135573c430b564311324486690df29b37eb8b2d2048ed0e3fc6baae7811ac8d21ff22432f1d902d0f55504cc426aae787ea7a80e69185024d84fbb5e762a826799b4b07b9e9b0b02722623204ea1d7848ec759e55154c65484118e896124987a3915584b4ec1682858a54d09cbc4308f4ec277608c7c74c4049b378949137aa84a37aa89bbbd90b00e8482cb55409bf05a428ef792d782d43378794337cd85a1690c4d6f0f509a5a3eebb554b2f))
(br 164
(k 7 12 0x25412022940cbf4472fb00caa9a250db4604809472fb1553766a45b1b4ec4a2085b765793ac94a41910fd027eb09dbd4ec4a7a0a3a92fb0ba090103c078a44fdc26a7342a8397e8bf3549de2d37644d1643f4ee4a7e619a124e9b41fde69eca827950039a13d68e256f)
(br 182
(br 206
(k 6 8 0x138b5644f07f88601dba9645547b12c3b00425b51c414f2a41ea2a93c1ee9600d3db4646d915b)
(k 8 11 0x742ff05a0e12978e906b75b2704e0e9b004e61987aad85aaa060eefc4a2a8081ea2d03866351680818287a1fd088b6d70103fd6e1f13d832731f701c1683bc8ba223a07222744a0240c3dc9c0f7bb0069fe006c377b2f6b2174940511433855d03001b6b0ad8c20a162141c03b0858724a36584e612d843dd7e404b095c01aecd8036d1e82b7aea80361012c3b23d0129b594b47244410502409030287d92219904143c11016ba09335b55a9))
(k 0 0 0x0))))))))
(br 56
(br 126
(br 99
(br 75
(k 7 11 0x1d202551ace25200956aa3683a87aa9aac6c312add4f5140b0181aea53ba05c0420c78ea1eedd450a6360fd14f5bc47129c71d4bee0b0230b3f6429bfc710102d182085d1485b9004858cab2ab683f6ab1b9161)
(k 8 14 0x2a88806ff2068981f50dad60a558b14ed87e9dc700be91ccf86537fa447e724ef4b08ea3f1d7a5af747100dad2a2a80e7fc20aabfc80395c707fad7b61a8aa6ffa30448322c23081b1ebfcb5b788296b1232b8e2a8716b384733f6a36ff0442722c21f61548b3e1080fb396ff48b08553ac787d475ab6bddaf0f43ea0fb82ead1e5c8e24bb5c5828978f5501aff252d2368db1e2a87c80a2f9098d90e00a3c27bf1b535b))
(br 94
(k 6 9 0x160a32ae4cc5a0154c1f4700616014ab02336f1c7d908e7e60078e8aa7c6081036914f1ee4dd65a3)
(br 100
(k 7 11 0x2a98cab2194ebf747121c3ea98da2ad80baf2da5784751c4ea1605816bee00c05fe584e5dd002163fa972010b476dca87972671f021bf2fc03811ca2ee875210f2fda65c0b005d4ceb90b40a02afab64452a8dee81b728599c2a9f9d48a0fb21156063fb96165)
(k 7 13 0x81dd29634a50f45030d71a022ac0c16294816517a8182c3ec4998849b894e940c3c33c53af7a326c9b156ef94ce0b2f5154cf0ceef94ce0ba5030a6dfe49d29f86662d372089564d9f8a5940d498452a8a3192a3a2bcb6ea3f132564c670fca62dbab2888084a5fe2d82262195a526113fb921))))
(br 111
(br 60
(br 176
(k 7 13 0x73381f2031fdc8ea2fbc09093a05c5b3e070860621bfda747f4608604733f6dfe0fee493189d4173e49ae40b194a90d280722f2058d5ba32bc8bc0b488394ae901ccb8e2e63cdba8a435e006e19305a28e21fc8838bc10f1d5ef464ad28069391210f)
(br 206
(k 6 8 0xa9b4fc188c8fc3e43929406e22896d4c6c031b522395b154550f2456c3fe1c0c9e803289ec78030ce323ee91070911103215375)
(k 8 11 0xfc25514f272719f0ea2238c79838338869f65ee9d2e455ba909fb7fd18ea2f10160e1d514845e1085b1e610eeb7fd78531b1d43e407ccf8ea42dfeb65ea17b8b42d97b9f81f97b82de65c1fa56e40b2992e3f05c2f943f394515637b97b818c416e33e03f942f77116daea624c6422957521a505f2029fb69d4aa245b4ea550840ede202253459f04471488b83875170b40c863cebc48838750f900d4c856c4983a5ae1451d53f6a31d2bf6b910717803e500dc4a675210fbd)))
(br 78
(k 8 14 0x4526a63f3152f7008b8878380e078a63c114a97b90828ce58a0f2a817f775043224a83cd7d4872b63cad1be1cbf24dbc6d4f6421752754a108a6b40fc455408b7c3a980f1cb68071cb6b781e60e21e0e03b78d689f4a2a5efc613c3f4de31a9821630710f072f71509e1fa01c54bdc1a8aa98d83f2f700783a5cbdc5433a9b7897e8a66307e8d9fc8213f0e20f5a396da3031949717e98228d4b8c631210f32e4432a4c9952e5687e5243023e08d333f652041698b5a1eca1fca90875728e351d6bfab4dc49910916541c45970b)
(br 48
(k 8 12 0x1f5b0075e950066617b8887b298a710b45ea160c4eae23f88ff42f840dbc87c1514cea1fa1e07db4388182f55181b7b9062d3f152f7950f51e616bc84f0b658783f0b2fdafc031f97b8a80b17a87cbe40898a4e3e43f5967c02cbd44f2d950ea1e60593c9975951f02c0fe507e5bcb00c3d3c188f83ade03cc7c0d4c0fe583cc957f703c369e0d756521014cfdb40e4fdbfc568c10cbc57f564794c6c033a97b82f73f0f6aef41b0fda57900a5a0294cfc5300666ea420b6f97)
(k 8 12 0x11e0f917e1f2aa204bea9ee14d7e2f18175ab17d4478fcd4487c6086041eea5ee006327a0c54d543f427695ac05b58381301ba90b78ea48e586610c1a047d8c40f09d2ca1e7840dbae986bd93aba5967c0b27437462a87d78c3f4a83cd6ea03cbd433bac8afb80b3fd2e4e21e38ca8117505b5f083801c0dc80db1d185f22fb0d95706431d4f695e40b1e94675ab1025f6339025f636a6de8d97db))))
(br 91
(br 78
(k 6 11 0x452e0fea1961128680f4f52283a9e998aa1ede21ea1c5eec2220987fba60880d8409ba8c659030f00e54a4841f8d446e41c48b91416107e4138b950ea0b6453d48475710f07)
(br 60
(k 7 11 0x1483f5ac8a0782fdd407e8881b497a8230eba8fe965c01bf88065a6faa806cd7299b290ae46703e3e48500cb4bef161c8b25502c2cfd8160fd5f9c4bd4ab1e80353551543f41c4a516ff2138144c0b8b4aa42710f639107)
(k 8 12 0x8c08c52f50f1f00c13b4a060fd6b0b9700b751fe81796245d43f5ac910590401858b8065a1e0e5f96cff2970f81e1f03c2c14b181ee80d0bdf2449103dfdc0c0f528f86625cbde541e162541d2e2e4fc7c2f721dcc4a97b8a81ec60625e541e16bfebea4aa5c0708b2ea203d8d1eaa1613d44aa3e278a479115734a02da41e5eb2e078be44f2f70703e30263e9708a0606c0c06c0d7dc723e9e156b52e422203f4660f210d03f42445ca49e1e95077557)))
(br 101
(br 78
(k 8 13 0xf03c3ec0f03c3ecc44a1281f5a1895cfc4413cfc3c1c259d04c1e66dd465314f5025bf131914c10c0c54bdc7a22154f2113f074eb788362f509d190d0bdc4694295b4bdd0e55bd02d1ec78d8031b274110353550fd02d794e9369d190d08a4ec5c883b1b080640c541fb1e5f894070793a53368c8444395151d42204dd655bcbdc070c40d541d655bc4a8f81fa064f730c785503531b0f219cd8e9541609988336f704e6dd409bc8beb2a5ee01874d30378d547931536329)
(br 72
(br 176
(k 6 10 0x160067f7311a44cd50f65003132f5066965ca4131e4c41318afdc3f431190d013189d49f232a0599e0b3fd00c4f3f18826eb220a50bc675ad0f07)
(br 206
(k 6 9 0x17298d90a4f871543ea01c06aaa621e3e14074fe3294a6748068bca0071e3687856109123271549107148184e164543e59e3db30b21f23d8f75)
(k 8 13 0x3206a60aa06a636768522a82d7d53dc5507cbb586ac118b8d2b201d642c9703832b27e25c61651113c1c0cbdc9715594110c868460b164064b91c08461301f5606ca5207a541dd49121523960b13c16408fbf892fbe20c524fab066296d0030fb6d4f2997ba1ce507b1f0a16e54030f4f4f75f500d0e07ca1d5405822150355530071e530d32fbe03a797bf18a6ab14c035a4b48ada5ee876133c03858521faa80e9e0d651543f0980d9447022a7375bd)))
(br 60
(k 8 12 0xd311f878110f19606140380d075519ba80701d5466eb5ef46079803658101dc4bd43f1d5e41fbcae5a47506878f20d088f87e750343cc178165a505981650b34a3e1694a3e223a844321a10eab462f510eaa3d9107bd01c310316415270f902cd98271e2a1f200cbd4f5d43d87154071f83d6ff038f1b0fd046791f11f21e4b83ee05953a122f2620e84c917917bba8cb65078c86807aa8b68c5ea74862e217f83401ac9688687550f910763)
(k 7 12 0x3ad28bd65c3ab58160302dd43c1c40898272e071f0a303cc690f2f503034c40d528465eaeb2e0bd4a41a9d1d41109f8a1f67f703058783cc2d1645a520dcb6509c530303cc1e1a255e4952300cadcb65291f47))))
(br 81
(k 6 8 0x328467d2e3387e442b0c58abdb4a8621e9e0e5393c42918467c30b6e7c712787a541c5c204169eca1ca46719f279483fddb3095a1e2784fa33f950703)
(k 8 13 0x2e9c2550a9e22296508b859f114088594b580bddf45436221e0e061231140ca67c4900a9b2303c8a0652110032da517a84503119f970d61642a8dd21489eff27fa13e8dd32a00c31be90dd53c3c14f0a2c5ea3fd6bdb0ea8a29052ea1fa09e1f662754fdca8d73101956069493dd43d5c01f68b5a0dcc87e38858b2142c456518cb40db5836cb3f60290a5b461aca46b8b2f5610735))))))
(br 176
(br 26
(br 178
(k 8 12 0x3a34150261a81d994ee81697548130927868160eae0f47ec9b0040ecd34006aa20faca6cc297b13c7b295f5571671620ecdd5357fc290340fca43ee13025c93e0c039893c07452b49fa0be4ff54b9a5216ae15266351f72e4124ea7c1a6a580e350a21267010bca90094c28b852adfe1a120f812033f0615e025e07d9c97528bd4bd74019f0340d450343e9fb17a934a40213021547ec4e83bd8078506978e9090680c88ce25cbc023386bf9893455c846cf4a01ae403671902ff150f9530b61)
(br 194
(k 7 11 0x214160e10612663c8581c7c0fcf80fcd818483401b982c1cd40d424741d1f4ba744898424161a208ff50a67278397862910c49b098283f091d330fc1603c24742444c3b26628a0390ca2028123ade5352669bac78d0a4cd4f4d1357fc03e4c4031a8fba6a58ce0d1a86200c14aa3ef021e4e90f094fc1809939112612670b6101)
(br 170
(k 8 12 0x6c0787c2d2f075724d169d3aa68451680454030fb92603e7fd5e07769e0ade8ae0f25e8a1c808025e22a4eb7404a8d786a570f4f5fb3b06c1f294bc52b0808a82906bf9926823f990456f41b004ce9a1786c834d4f0bc21b08080e0069584fec4ffbd150863f2288faf4a57ec1357dc7d45a278a57fc01d3c0d738a03d6eca20187898a7da589a00f55797afbde94b7876428387c10c8cf2526a086218fee945584521685a1e07c58a534042084882ea6f2e714b75cdf85abb032fb3)
(br 154
(k 7 10 0x5c83c40fd3f01e4b57308581fa0051584b32c8140d2f0cc04250c1652c3404a685e2c20201e27ac24e8795730868c24d014b5fb0261a4689a9604b08087ea88dea4f268094dd901603544b91d095707c129a963383e1204c798bd401025bc401d5002b22a1fa19c2f840b1961bf)
(br 91
(k 7 11 0xd1d4d867068e8493641750eb1a8b6f1364b3b26c82ea6fc50767a26c7dd8475016ec751d151862c19a6a7df90a2fd539ff416b387c16175352ceaf212d35bc1996d7aa8d2009983e3b9b1aece48bc802665a8503)
(k 8 12 0x10a764283857550fc93c4d8e88c2d1dbc948793b42838f8268b4930f1d274aa96122143a1204e4cbf33b904c820e622dd6441024cc740d198df0a26ea0285d480e3b1fcb643b00a779a7a52b083ba52fdc071d9fe8774b1e61e83c07af2f5d501f3e186141e2c01e9a5a0e9e0480e6f1d51a878a03a9a121e602cde433b1145ea3fd6f71166c0ca4d40cd85141996b380b01b382634185167c30dc89161450705a86498e848784f185167cb90710c26bc0f80e7fa1d9c806ce320481c138f33107b22552d7901))))))
(br 46
(br 154
(k 6 9 0x15219859723e02c4e33a907cdb02736ae0b66d84243544a90794f5216101cc24d034bc02a9d484a1817dabb1cd2420ce2f761638681e0e5e2bc540528c3c33af53a925)
(br 170
(k 8 13 0x5838f26f3b0910d1303f3910d9b1e4c45a06cde76168381ae49d1145a07a5852de760b8c45a0f2a420b564591300e272ab901cb228898276e3c88c5113951703602a983818f82d79068234b3b006162d07351344d5f703609d2caae43097a8738e06b3afba183fa4f91bc71cce098615f50fecaae7140d4b8c25ea0bf584738e675f7510c25331c0e7e62a0fccbf534941e5ccec2d07032f)
(k 8 14 0xaa85058381604998aa851c42c1c7c2bb340793c9fa5ea079f55d340753d4067e28898f9485f21050b223a3c988386226ebcaf3c98a7a86434841d25c0c2313ce63a1e504314383d40c141c0e91869a8066a2069a17dc747ca44109fd6bb05244741c0fb3780b5f731c966c34bc0f104e6c24c244cc40398a8f74049889a9f63656e7e53988498edbae53ef34090989a0b4614e7e0a0998b798784989988a533148e8a23e928280ea3ddaf0cd294fb6fa9)))
(br 6
(br 170
(br 60
(k 7 12 0x4b80a141d9a9aa6f701090059c1d84897451e5d23a68c5fa1e120205ab2bee1889801a5488780206b90025fb2a43be0193d4070fb34abc0203a8cb9dd3482b5e3e720f93dc07e981ebf6108ab7a8210d20f5842008580ecc6f83cdfaf214b8b)
(k 7 12 0xf0717d4790182c03094b210529fa391f573aca622faecc6f74e81dcc04ef809df46b7a967174623404524f0fd54716969a26835b71505cbb078a7d8d8df4d234a5bc0a6556e9f6962b89fb1a0044cbbbf6607884c06bfb03c5e43fda78fb8262b878728aa214d984ddf0a8a52d7eca3a73b))
(br 194
(k 8 12 0x1953a428384f331541685071f14403a694606ef87aa807cb7d8554df297901c0fd0c832c21a30862d54f90c4e60f9b33e94d79088a0f068ca3102839a93a1bc0c933f1d0969a01e2070203c8413be03c4a2f2af39615508d1c8f87e129a37b80f113810843f09df1cb09887a30aa830f3ab40c0f82534c226621fa02c091cb08286193310f901031af2117e4b570c4211fd783d84241293ecdea9adf4684267051010f0961a30075c98b799bc09014620ea7af39a9)
(br 154
(k 7 13 0x2140228801df45ca9083361184e40799d18a26a0a20fd57269853d451952109a2fda8d8544042427b897514b5713d4005442409a30862dbe42169610b01d2a0edc8b93c84c05440e9182a3d598232100a589d58ae51a68cee11c84316c37e3e15cc2692134c27aea9c85fa4da3a925)
(br 178
(br 111
(k 7 11 0x1d83b7b8d1c94610ef8420951c6821144277c4510c58781745048437b3f9af6109d0f026bd16c219d5ec20683e4ece4f493206fc1f28d0513f07c0c841227826fec3c09024cc03350062e3121af12c39ed2abc83b1d6f4d)
(k 8 13 0xca9d214167605838130d0765425898c827afbf6852ca12c1c640c7c2681a3f07b0848328ab0894e4eb04c1f058963decc9ef1626833130243c332fb0951a5fa2b47525c80c03818b81ea3f0fc3d540bb2927223a03d1a07611166146d9a684aaba7e85ea93df4fb15c334f901e4d3f5a1886431b901eed78aedf15d5466f20263a5cd29f98134f30833672964d34230644c1d03294b22c66570460652f6167be4fd571286606ef807a38b61294ec55a48401e13523a07c748c328ec981e192181e766b84f191f070335))
(br 42
(k 7 11 0x3884038097e42c21340f298d3081a10c98080fd7353b04fbf0477e9318554049b21310c202963e1bfd8403d18e5343fd150e4a4078e8153c038c59e9a26a781ea21f59bd557ec07a8fec3ee1ea7f8c8aa861faa703)
(br 234
(k 7 11 0x1004e584730cec200a6aa855a9150053f6c27a68541489c68014d3901c3e039a8525521574fd001518493c03210f5c83a250848ab931058430103330164201126fa06ba01d214f570ae42a9150845fa572913df)
(k 8 13 0x94008d4a4e4084bec545f703c0ca634ec54894547bb6004524f39468769d0855410879493f7c1f2740c07258b4d07c020ff480207108786a1d81a6f707c84808b2b90989bd23fb8bf5aa1e43be0643403e64e7fc0905a7ad48813b295bdc045903c02aa031fa3004e584913793776cf00a13b7014d43bd79815931fb09e3e5f209947d2a7094d49301bfb0f03e4554fd2f98c227f8a9547ede4099383e5a4c41386a2d0f2ddbcc9179348e887bb04cf4643b876ec79555ff07a430f33da7ac290749b434d6f038fb)))))))
(br 194
(k 7 13 0x1fae803d4243e3a9616e0a1d09229f8267f374a9cc4498e82c7e1369cc77c09098620a027150e03461e02405360549bd93f078828021141cbf37c90b224887848998b7980f1014d828c79852016f9133101a851a948425d0fc24cc745d4d85d17976730a0486898bfc16bc027b4523a3b44d29d9056f)
(br 178
(k 8 12 0xf63f90fe55cdf3d95c575f9d507e7d60ebac7e67b3f904a5fa7a02818d9bf88967ea3797e8fd84ed1928c7ad362c5cab81fb5d41a687f21a50e3a9a66aa5783c445af98fcc354a86205efdba7da58c22144dd46f85ff9a9a18a7da5d989be1009612bef8e655eca41d0677eaf3132747f3024989fe7e22ea4c3ecb9bf04e6c334980b7e098766e7e40ed78fcfe5943fc8a221db87804744d8bda4029726e140fb4dafc344d3a3ee0b15)
(br 154
(k 7 12 0x58a228d787887ee5703c47ee6eb7d5c1fae6a8d37b42519d5e0087b0c589fe00a896e00d29fd8aa5916cf0bb74004fc2e2a8b0f3d0b42d2ca188a068481c94198b50cb21f0863a59254b1042eccd900152adf658443129eb7a85fa7f90c2faa8c3c94145b828b8a87c84a2d174268a098095e25ec84a9a04d44568c090ccfc04a88668625af390fd)
(br 234
(k 6 10 0xc209610b0b7895e5fa149545fa10555363df340d184cc6115a30f3066aa2bc14431d1500585074cd544126c820a1315a3db07469afb1a43c5a2b9552c16904142ca704c846f70931df)
(br 266
(k 6 10 0x2ec5f2692dc130f909ffde098fd9365f23d014261f21e09c4da4c4134d8833fe178a182626eef95d31621d1a340997c83313436f306629eb6975)
(br 250
(k 6 9 0x90a5226f75244c40910c41917518b798821682c052a92d7801348668626ea1992226623ee155373c0f901faf2202858d7430863b263310d36275e10c74290cd36866f13752f1)
(k 7 11 0xbf494af0780f4134c7eb27d61884c9136696bc91056943c7ed849a096129a1941631211786f7930961df095da028550f0397d8a83e5fa098268d165a4bd40fb288413d43d167c5d92954be942a8fd927d722c21683ac203bb4aa4a10fac296f4d92659554b00f0a9b314dcd0820c555bcc4ff219789d7760861eaa7f22a814262ac226c824d814cd545501c9407318b4da3))))))))))
(br 46
(br 196
(br 194
(k 8 15 0x527fc701b220b471449d03c8a681b0bdccc8a55110094fb27e9ac6ca42ac9a1410e4554441c0c084546d0a454fc08dfc8e2a2926801858a82be97b8910522a6d3fa5144512457cd3428a69fc9b4be55405ff2f17d5b0cc151c330aa06229a02b6c38d905f62a7fd2fff681c65cbec54bfe9f7464b824e40f116df40b713b4964182c54bc5fc0360466fe039ce38fe7d0fafe220e9464f6c4fb76801eff68f889f6144253f409df5525a68d8082ff97ca944fb47a69b61c1fca3fb424a8840bf8aad8060b055f31ba9)
(br 202
(br 180
(br 200
(k 6 10 0x14ca9a49527e8a5c4931685a1ee4fd0b5bc4521239775ac09d7101a3c70d2093f4ea3bf81ee1f842108780901df2fba34d)
(k 8 14 0xd1020a023b81e3db52fe0125e23f2549f98121127e9fdc51c1261202a93f2a47e607034d1527e0f1004921d930fc3cc147b4510fd690fcc521fe004f25a330503d31dafe35ee80d2101412023ba1ea51eff44d2f982fb4700535ff4168e4fc1e237d355200ecbfe97cc7ec0927e9357fa1d88e162e0580a3ee069f611c240b11f75a5a1fe0fe16c50ff170477f0b00e0c15dc030fa02030508e164a9d80ff1f70317ed0fc2e0107e02a207f9b2d2b21faaa0bc4fa2e11806fe60a2287e9e87e5f30e43f473fb15))
(br 182
(k 8 12 0x3024040084bf95e084dfe3a164747dc5983afb1f9009012fb3fb880a3f969f98d2058280e4a014a501628a5011ffcd3b0bfc860787616909521ee076e2029fb2a1081f5201092fb02409452b47e5a0042c15fd1f645b02b1c030440526028ff85e950e5140a024e404becec228b484090253f404728eda11952662a6144414554457dc01d2882116d2fcc7f67e79e5293ecb208906a60c078080246009983f3cf2888952821f887e67f600abd53ed0c548184a423ba52d4d)
(br 164
(k 7 12 0x801091649f249008ffe8fbebcd2fb3b0843f3ff8129fa0239476d2e44239084028e3591ced1fd9c87fa001273e97e9f8f68018fbebcd3b3d03e2d210841091ca8232d093b1263f28b08b214304c76fdc1c0f81c369f8968e89f63d1f9d28b71d24db4a53d270fd4afa0cd3ec13f69e823c509c7eda7e213ec3f6da31c2c5df2fbeb43014d)
(k 7 15 0x1044320c082c0ccbe7b406906a6040d2085828033a8eaa200cea3ee3fbf30f897e81786bf8bec9472108040f0487e21ffdf2fd0425f64a393b092931f9a41f8097d9db685e3b004bee4ae2e68a5219d92948a521808420550c0443ed5f70040fdffcfec54af53feb6c18a5212d4710c430110c431f75f70074a3f936c1801804be66d3f1a52d4d2f7))))
(br 111
(k 8 12 0x1d421043020f2fd1cb0208d3ec6c0f389020a76ba97e8a8e53381c54e71c529386c4303f24e435e8869f7be24c24e4541110f34a4ec750f8438d9987e5b2e066ce06ba0fe06e22fb87e722ea423b24c5a05bca671b2192733462445bcafe0b4ec7e72128e21b347d219f883b0f3fb3425dc40cea3e8b4277cbf41f93897afe5ea7e87c4093f8129fa771265da327ebf990fac3f0b53f52d1c0cc5c052dbd0431b4fc68c0f8b897e818332fd75ed1f9c582143294d)
(k 7 11 0x708c03c2a2814ec5d0386943bcdb829a50ec4e545d110ba2211cb4ec0c7c1c894ec0f11c8939a9a094722a094722b8e0ff59a7f2fd2762d340c19a394fb3b1509a1e2429faf47e6e15b94ac978474513a06b911c9a23ce00cbd43e0d332e40d9e4ec1b11032d0b4169f99384416e28751317952921))))
(br 206
(br 194
(k 6 9 0x3f0c8a869270af4501510027e257193d01cb66905ffae021b46dbd0a7ae4401c3d4622a6d19035510776272ba440348aa803012aa8803135b1b)
(br 202
(br 180
(k 7 11 0x13c7e0f50309d9f30355024c04ed0ce22e09f25e2926a17c8222ff7f0351001512a9d81788f9a5542c1fd4f9f83b43270768676a7d44d46902c352d470963ee0cddf685a290882d0f59f33f846873997c8fe81ad83ee1f93fcb6418fbbf87e01ad86903491ff16c4916d3e4249e178b4a587e41aec3ef3e607ed5e16031fbf8d21f2f15559)
(k 7 11 0x1b25b83d45464d91fc556419032163f16989f63f107fd1c9afeb2aa0647e0fbd9cf16e86a50f88512ca1a580196a58b617ca940dcd7cc1903243135cd44be41967d285a412187f4700c3ee355c4b585ec2f1cf59d907e3981a88061cd44be56c010b4ae1a7b591ff8700c035783c045783c05449d00f742ff10d4a075e005bcc0300d78c89d6f310a2e01af3fcf3d))
(k 6 12 0x82680a893a068c24d012d5900e2f0f80584ae4d176f503f85b8843510901470053c0e65c128e37a8399705aa3010947870b25a013f30240166edb1c01473dcf)))
(br 216
(br 170
(br 111
(k 7 12 0x11e7383030a2a6596b9f817031f83f3f32998a1841d2a281118a954c0c29d2879836c794c0c6cd73f0063f8f2594d0d6c090bdfcc29be8fc171b451bddce088b4fc3cc23d4df48f398d8183fb0fba594a1f9fdc794d0ebc3f9a8847d68475e06a61d845ca8be940184b7eb584a5084eb8efe20c0cea09471b14b06590a6a3ae7e17dc3fc0a1f40d4c499d859a34709430f)
(br 121
(k 6 8 0x93102e5c2f11c2434a300c5abe6128e4c2620e62806722d85af206d140d8401c1a3888409283606da09ef52c233496c25af24c5b0f51e5452c20c6c860a2d038f3b)
(k 8 13 0x4ad721c79d8160e1f4c4262e8887e39bb49c3666c79d87679094223b5d2544a9311e36060e2e3e0fdbccd24dd782ff0c8443476b616c449d3b0b168435b1e4643b03ca8b8431d81d3c43291684e1684f7a961480e9e2d8f195cac82d3082ddf570f8878e220b55c2d610702d694190e3cec0c8409865724a1a6bc963f309216364310d6e098c928b8ce104142c5a032296f18f1f9f58af271f91ed33f20252d0d64169e41e1f2bb1c4417aca83c1c08b682e20d3c44232d8f3b032f)))
(br 180
(k 8 12 0x17fc59beae0c806433f2d0b41627c140b16a7c9f89f2548280a17cf3830fb10203f140c41809f97e90752045c43f2d13a0600aa4fe0d1dfc17498ae1fa387e0f51fd2d15e9e3ee0c96c2e048172fb4f570fb01e0205cb60fbacb7f8035ac2088093f014707dc3a17a97f4b36c036d8aa03a31f704257df006c201c0d5c3dc00e3b6c01b8a3d18581102dbd40f81642ae478f0300537a8192f5f6ae6a0a38e7238a3d487d8b60124ca26aa92f1022b64c954028fbeb80828c2e3c7d117123c1c0c0463c0c1fb51a97f53)
(k 8 13 0x730fcd216398323f335a42cfc43f11f4396e95c642b8cb9afb8095781012df27eab91c2c3ec7d0193f01034160416fe5182ce6399f88038bab91c3ec00c0803060064d1dfc3e401c78035723bfe97cc013ace6be7ba018060f51911f75228819f8787f5e0d5ff4510595ae6be6d201d6c2d938084ca4e941ea324ca4df4d43e54c19065dcf6066ec7dc0b8c8580c8fd842cfc43f0c82205a90fb0222e1f808191f80a3bf8835b0b64e02004141100414fc18838a57f0119035355)))
(br 194
(k 7 12 0xf2b8ae3220a04160a019fc0fb8036b2f56ff52b7980f5fba0be42c05f5b4c7d8dea14b9af9922478cda45122d781e699b1a5b23d00db414d900dec01c7b6adc387f3511d40ade62583debc05a7f96c3e45b16d3fc6f32da88fd84b1d0f41405a880f1d9035b8f1b)
(br 202
(br 180
(k 7 13 0x29be4490b05c3c402cb808b6b4a0c3ec931a9fdcda452acf98d25b1b4aa325f22699d26117f0316c3fe5c87fc4182d1c0534816b6c27efb22c8fdc38190300c05049fc080a17aa3cc12070607e128e1c51e2c02eeb585bb8d27f30789646f91be464b23a01c2ce269174b)
(br 182
(k 7 11 0xfccf64b07ecf6b6018b2961e3347372095700196bdbf99aae3fe1a6942d9f30fcd4a5e204814be400c76b42f951041ad0f594b00b068782806435b7b014b904aa82e510090f2d594b47d907e031107e3343dd47b25a8333085a3030661ff1d830b212018fd6e4b52c0490d6c330247e67ea06e69a00c741f80c74642501ad80903056d)
(k 7 11 0x174026903fa5031a4861fd2a4a894a0788980e5d0314a6617c80afb82f0d6e49c2ea484c074b0201efe60616325d866411f703442924bc577da22f282f1320f3c0882160a05c041f47c4456c07050f9)))
(k 5 8 0x1a802161fb150ca50aedea29534ae3f616b9a88a2951f85f20fb09433f3))))))
(br 126
(br 178
(br 196
(k 7 11 0x5ff12852ea1fa6c12a281a0b01490d48f93755900482c043f33494da584d3314929ce290138a0f13329422350f5243a02eaa200f1013e8aa99ec7f06635035f55ff00e9701c0cd42697a5c1d09337519a2a2901a26098fc068305cb97e8358f4d2505)
(br 185
(k 8 13 0x8f23c7c43601d0e2eda13605060b4b03ee3a9b0fcc36155101c5c63ce0b88607dc9880f4ffae8245d048fb97217651d19431b9054244ccc1789f88133f18f04c62068596e0f91f98fb8f881609d7b809dd9f4cdbfd4aa60181361017164a3e20f8af4131520c171ea6da01fd0f29fbd4c5405b09d47c46c030fe2a6da3033b90187b0bd8280985e20a7e2334fc63c541b04c620184dbfc13a5155317a064a85d331a81b0bd83a9b1754462038ba594818818091f71359474cc0d9c40712b381821d2b28e8881b4ff8b9a54f5039355)
(br 207
(br 158
(k 7 11 0x356cc53cb5d80a0114a3ee4e1a07dd220e091220e2a84b5802ca2a9024e432601c8a038bc0524651941c0cd4132e45e5522ae83a13210744e1266228bc2f3fb9548aba0e89125132109a39950711)
(br 200
(k 7 12 0x26c64b21701707b8a141c312a848927b42836120fa8c54e044dac85d967e4174424a4a819963101ef87f8529b18a982f3314c28a2123ee2c8531929c8507170323ca73300a4858927b04c070a0983)
(br 212
(k 7 12 0x58663fe8e01948a61a87c741a03a2f2ab901cfd823220447419a7da1d681735c14569584298580bdd5f51fcc3a3fe1544644018b93e0b4a9ee0287e2332a9fc83f0b80954355c80c14542f905c042a88cf802dd396da3)
(k 8 13 0x1703f62e7a0b827111d6d07dc330b048350f1787c3fc6b07c3fc288788424598a86e167ec0280aaada1adb63eb44187b9065fa9a0a80ada029b42fd3f34d5682a1cb68fcd7d57fc05ee80b3fc878816a2bea3599401059957d4ff48501632030503d190b01e2c2ca1fedfe23a6a7b8051f7058264904c92fe61a328e87f5d0aad60e2119251f111fd6478f88946b828d91e0d4140db405014df0b02d7d53dc18829be03462513dc4a26c168ebdc3d03c4188cd79b7cb5dbfc310fe029f05a51553))))
(br 75
(br 262
(k 7 11 0x251f1438a21205074388b81695ec52a1db4170e9274af67e064f41ea48754af6620384a12d1b7c7dcca1780fca1263dc9ba3710b0bc2942c5f94e2f60e906270a03a02a2129617c82b1e0475dec2b8a9066f85a3806734ffba2a9ee194557cc0c8fc5fcc191f18f3d75)
(br 240
(k 6 9 0x443a1902c4b4a3d814470d57fd7d5460292818195287c94a253d3101d51189990e7b1442404289f8710ff19294b0558f0f50d423ae28836df202eb83f68fa53d75)
(br 251
(k 8 12 0x58453fb08ffb60b0392802d240544244d8e8171143054110ff24e146411106220b0f8085ff7609c9d29f8a21a8c8fe2e17ef906e201ea2e86114e22e3af617266015153144241305030240480c054c112ca94fc710054d0a32002037b71428b80b330531011b71fd016ec4d88afb85d9b02d1822170442fbe20c9fcb28bb4b3d8f67f21b1ed667b06044b33f97b910a4048aa380d4557124ad033d0b75)
(k 7 14 0x1d6b812a2128b8229fe1d022e7102e8a28dc9fca717ef8b98305c2dc43fca6288496e13050307c2107f8142e81c0d2a0ff93170a62aa20864e14fc3300805d29982800d2999f96e811927c0d0717310f403b75d81251046dc049993622bee12c0b7a0d40c0a2f91fd5dc089b150dd18fb8423365cfe21b9144260c08bdc8812dd2b83f6e3595cbc490d0b75))))
(br 64
(k 7 13 0x13ec177b14454fc6206c2a26ea4211408b2b2c3ef6114549a967e3d92c91afb122f626a59f818b2451948a6622cabaae94a2ba589229818a858850fc9a651143ec1b0ad18189aea1f5d12a022fc4cbaea1f2109295114980565330b6f307b258188a951ec3d5d5743111e26ea423352433030b1ff)
(br 53
(br 240
(k 6 10 0x496f3d70df2030f107a83ee65d71d154e21ae2b1e6ba5833036b9eba80f115369ae7a0a3211f0606028f89d4963607554018c47dc14470855d142eba8989a672f0233e933fa5)
(k 8 16 0x2413e708e1209402a985e9f24e3deb8fb82c8304aa6028d8180d83d7af72f50752919a8806624282c15bfc628bc0d3b4b2e568274618846441608a744894955af7438c5b9d8a14822aa9ebb60e019260e3f17a1f9fc81c080913831f02133148b8110304475543ecb82b2871290cd5405cfa5240875552c4b1ee3083a53154252c1119ba9fa83e2154252c1119ba87b8048fb994cc930eaa86c8b6da34d))
(k 7 13 0x1072e6557dbfa885153f0ba077f51745d10809220eea4f81cc4002ba493f71f98fe5ec291f98fe47ec210399454fd842ff967c175b72f9a084058417cbabc08921781b5859722119c3cc210ff8a55b9331723f03811f)))))))
(br 194
(br 180
(k 7 11 0x10f895edea1e21fbc880107abe4c3529ccc0c1fb0786f015ff911d033690304830b5808d63f3301e202337d4951084fa8f03c55f604a881f1870321c277e663681f9d455f43c41f100cfde1c040487981e37e3e81a2ad8a23d0de8216068d57e0fda7f81a9043dc7c40f1577b7ba9726c83e0b51a50d915ef6f3f00efa07a8a202660041c47b799a4076f97350305)
(k 7 11 0x4c430fd9f837c0cfc714aea21242f937c0cfc7145c99ab8c80b6f30febc6f31fb04c82198866a07d60ae7e2d2105bcc3faf4f78f050e6660107dce66d1909c6f019101d033328a466c309cc47d90fd1eda03de3d34ccd936a29b24d0331eda02b600d840300d1f64007d68fb2de2086a0600dbcd5edea0d40e3db4a5379abcd9473d0587))
(br 202
(br 180
(k 8 14 0xc170f10640a1fb5505c3f17cdfcd6c032f987e3f6aa1fa2f987e593f7873b41fb550fcfe2a5782e1e20ff725d1902818e70e0e5940781c1bbafa8ca6b20c028385c5dff807e1fe09d5011980fb15550fd16c02c183c47fc1ff55eda34f711bba2290e0a3d1bc4048797daaa38b6170283f47770070b41b081207b858b3068e17e51c0707bb0eac39fb821a3a8d54837715d9024fe60f11a40d09590242141c0c646541ac8e85d7fb1f9c40183976145969174b)
(br 182
(br 204
(k 6 7 0x499f80c2e818c87e57db8645c0300c647f3214430933209fad8ca0495e6a5a410120245cb80997350305)
(br 228
(k 7 10 0xaf1d5107e6f91d018c80602c3d04141d0063b5a024be544170743ee5ab2960b42d45a97544980d1ac8030f0b40415ec2086696c203dc1987ba5b0a2e8c259984203b883a4109ad1744b111aa8e2f3534018c814529fb9f80605834143f83e4fdcfdec0f0aaa32a0120abe603ee120bdfd6de0b4be42d1905c4b8780d1d092d594b47)
(k 7 9 0x16c3c4061fb08603050b2ad035b7b0174fb511a5652c01f3fe12f6250d2b296ae024090247dd063a9619a3a96ae3fe1f99a4a1f106611cd6f00dcc21dc95403171640942af98090f71ff1d4b4d)))
(k 6 10 0x72e804d20047e2570043c5241fd281a881e205f726692174cc0c078d798a1e0232174cc0f503c4041935030bb0a0d1300f6e820a0b4065842d05647d01c12821f88ad80d070555)))
(br 154
(k 6 8 0x23ec8166cdfa7f8d9311b28e12864890c094297ed440f90fd7ed7d42fd99a1fa8fb27a1b50c04a8812863f7d93f3)
(br 182
(k 7 11 0xa0e2d809722a8ca5926430d63a9320aa8050fb33d1c5b550f106943594b09012b60752205d91ed7832594b2516441053641ea0893afc6d255b0b07ee4b610e4610f7d5066320cc64759e21802660adea0cd8e2fd6d03d9e053d01cce8503a594bb94d03bd6029fb92c336d618b14bd65d83c523b22ec0a61d97b1e89b194b472bc1e110640f505335503)
(k 7 10 0x1a4fa0789f44c436b81e22f12703c44e92009725d33031909c0f119066fdc2f6ff0825f22140c64ff4178b4c7d90a410bc4d1f7811360c3dc14311056c5d0190b5d03a082aa87357015342726b7817a487f35d032704e06327a418194ff2a828fcc193d4f71de3f72f9245a49102a689a0485f2913f7470f9d9cf))))))
(br 121
(k 6 9 0x4263a284d83cb4258e1a22d341c04a586d566eb340485a3ba94806cbdc251c21428518717b84c790a4785ee8e120a0d8cdc52f7293b)
(br 151
(k 7 12 0x14a690a0b3b03c1c0a72c295193a5ea1e8e0705a9d1103e38662d2748b07552aca53417bab7344e9fe92b968e764213a335545859c692eaca53405888720f8e09d4516c78420badcd25ce4ecbc14a5ee5a552f10cc3f20fc76f25d2f11103c0f550fca2c1c298d80d84c180f470bab291f)
(k 8 12 0x1554d5623afa98e33c132e8e03a6ba81f84ca495c74ba38527306d3b060896a6a599e20444cd0b51e54bdccf5685a9a0493a2916caa3c79d8348dc789616c3acc4d2a80497bcd94809792d1fd21c551b5987ea7aae40ea5ee25d594a680b0fc7024a7ac7816c7a7aefe692e0d393b2f5910fd69301cce9301df40dba97b89b562204cec0f2a059d40b77f347276135d4293b2f7136acbc254ec225e207148052f103896bd479497b8470bab1f17)))))))))
(br 66
(br 194
(br 111
(br 92
(br 155
(k 7 11 0xee6f044de1e60491a1182e8eb7bc51b106e0b0509cc40b51ab044a2119feeb54a089125fa418d978121b0e41e3e073f2f72bc09ef423b1152f708c4e0b1e4f6ac448586e2305d895a99ab1b470cc2d8a97baac05d8aac6d3c0f306c1e6de0162a1badef1bc151e93de86127ab5f)
(k 7 12 0x9913312d8fa931f4a937311f4447407884c28898e8f57c0540cc47d1e8ed58893720cfa1e25b1b01b0a8f8190d54640faaa40daf91dbc744499836211742c0ca935c966fd913dae9a0798d88adc380344c0f0315310268a0f111ad97b81f5139f84e460788c40f1331b8980f048f902a21f48c1f4fd0b0305))
(br 86
(k 8 12 0x9012622bc214853464b550458c2a8aa1e006ffa363a420a9bdc351b00dc1d1ad7a4e41fd6d7a45e1e135a05424b7ec942231be798f8471512d340568cfc4604f5f3460affaaa1768401aea6b19320480e8c962d88c23a3ef1b0f305d511f016a25fe03a3e621085fe1e05aea89f80baf04c7c640f0283d1f1d631f500a150fd8d82a2845436be9ee0245ea7e61b5482a1b5f1b4361c8a82b529ef460646c47a94bab)
(br 80
(br 160
(k 6 9 0x188640c35d70220631015b4964e0bfc5e60dad938a3aeee06c0c033f0fd01213def192c05b16f)
(k 8 12 0x2d8161d620280a2adbd12a255b2ae86e17f85cb80dc88e90855be8286f7d2f7007566212520dc22320691236fa16ccae242728237e0864406bec093fa6a11950706a1f61a837c6060c43eb120fd6106c3128a7a824e2a3417942e5c19c494417b81956139446d24d4078753d42707ef09b84ea8310f41c310d2704c0a7b0d4f75c3f2d9debd490fd0090f324c237bc62d8740b49d96f03211eb0b6da7312767bc3103474bf49bd895f))
(br 84
(k 7 11 0xa2dc38bdc3cb1d88123ea0c842a91d08574a40bc7e123a4b82524212ed78933f3141dbfd091b009319318a126a0ebe2e80539389141c070f83e110318cc4842ff438147220c6c7e63a12aa4b83e4e87d97c0287d97c6f143f44912070daf96c743a45e6fe362028642a87dd8f19c822890f80f35b035d4f)
(k 7 12 0x1829542f8a91ce96dcd13a8a1f18c8e035146ed424098fa87e1c63714046a4c27e9d0f3145b54878235b0d65210e4bc1093f144e858683a02d1d1a1a52034858431006360a559913ce65c5b01ec2424c86dc408b897851bcb081d18c4a04e65c688738a08dfc08e339954507c7)))))
(br 126
(br 176
(k 7 12 0x26dc09db98a28621304a4260848e9980e450e54612c7016ba6c84e08074109d3828316f304c60848ba1c83c4ac109af1d330256e39aed6f5e20c74c11331451bcc2602734726622e387d09228725987dd79461e4a095565f6129ce0828a80971d8aac0c5a243638ec1074015bcf0d04188483109c313a729)
(br 180
(k 6 10 0xa4090260c13998a465223a07984e0fb82cce9d6c6f03347c10cdfc547d106eec4bb198d40c4be18dd0a2eec4ccfc0bccd24a7410b05)
(br 182
(k 6 10 0x1380487ad9980d198ca821220858280a6f28e3dc940b109171c3f049562092ae86d0fd9eeacd900cf6f4074cc1a134e0a522286f052d8492e22d3e3805097f47)
(k 8 14 0x138c8030b2949c15b4bf2064bd42fa52283f810581d3f349884a04aba654f51cbf8128797d8f70464cc02c8b9ad102c3dec54600d767234806721268a29284b820680309124dccdfc14540288a3ee0b1511f60a4b00c96be619b753dcf43d0fd68c058bec193d334bc104531028fb8915f327b9ebfa3827b8ad180b02e8c810587b8a803053db10652cbb087440c90803051884a7e8188a90d19283a210df0a3299aea68310e9083d5db2cfa0a31096b29))))
(br 121
(br 99
(k 7 11 0x3a4913f4d69ac70d7d52f9dc5f6f6b0531c0182b58054d21f1c6b90e12d21900c15ad3d554051090a79104060ad600c843102bce3f3825094ff49ab60196cbdc18db8d70498afa48b16f09d24990305450745f44ad8abe5124120fd74307dce67744be86913a4836bd03054f)
(br 105
(k 6 8 0x50620a07cd9191222424cc1f739994143221b48e817f048c942fb04cc0d450164e894f2f03e5ee1b05e3fa70c4a7862ad1c831ad0f450949)
(k 7 13 0x608e6c0f031cc19651d21041e50f503bcaca03bca1ea0e9246c0ed783d436ca0e81e5ea7d00d247dac1f5c12ac054107c7737d78fa1ea3a9a12005576f74d8480f189f5243a3e0e87c048ed78061ea9a9e00f492f4f05f31790b61e064222115240280ab79b015263a2a8fa0a235b06c8a5f06ca525ac245b224758e39c74b64a422480a8a211ec1d4982527499b094f0d)))
(br 151
(br 99
(k 6 8 0xc40443cc41d18816855b274508afa16c64f30a0a0590f260d8d23f4311550d3262e9561e222d9f462110625b1381854f)
(k 8 12 0x3321c923f454b8785b0bd544517938e86221aa87908c520cbc8672182c63fc31d186211f903f4e65abe6acbc2d87a849a71b036923f4521d365e161e9e07cbdc1f09d965e3a2acbd540f9943cd6d7444791952e07944bc18b48052f51f0903497a87a86e5ccaba662ec5f860d25eacb2f5d110fa32ab04e22aa03f1a1e6213466790fcb19061127051af18d5c36225e3e918e908324b87c3f17a9f5ad743e9469d8e1f69c1125ab31d543e8fd798e051b0f0b29))
(br 101
(br 181
(k 8 14 0x16ce60b4b019b48bfc9474695b8927455412e83f32dc184b1203c88e9f891234c9040d6308c130d693102ff079900704adc48c4345b4dae807992e8e605fe9e335b891886f08fe81a3f07eaa18b1de8a2631f50fd13a07466263e52122aa466e1888a9d41079516ce620c743e1e205fe1a075b13a2f24c1e1c03af9e81a9d17c18ec4826074e9f82c6410cbfd540be0d227e0c89f22056f57e24741f07d7421cbe4b121ab63111)
(br 176
(k 8 12 0x1989e135104a1286ea90643558a8ca10784227e1bd04fa12521fa24833e912ffb8207c12e62897d7a7912144240dc19fb7812f08441e7de86be3a07a8fa0b5708c0f1320cca3a3e198aebe0cf84240be44c3c151ccca665f1d1f3729c619947473131f1bcbe4a1b3604ebcf24d01fc313c730c4151c11860a8689a78a201fee7c237078261b366607d3fc1e2398e626a2be621f90c7f24d90d943105f2f29d3f831267e0ec1a47a406848c1151bcbe9a4a5e4a821af8a9269a4a1be091822070b55)
(k 8 14 0x34523c8641ea06a78981f55104469510670e618cc7d4653c10cde730d104460e135cfac690c8a8129ffbc5426b9f5bfed687e06b49061e241934073f6fbd5f1d2740f110dfe1a9d088a89a1f0941286c64190897b8a85d1904dbfd3c34cc0f8a83d42bf58114fa867643f97b8af78e10897b826337a1a04423d91fc54157fdad046f41d7d6c15c3e7f860c83d44c0e8c998a24303c1a269e148ccbdc0644c23d604fac04dbe7adcc7f04cdc1307088af78220f10c3073d91bd5f31)))
(k 7 14 0x2dd3c68b1cc71297bb5d1405cea7a88208343c4a517f859822f92e8833135be586e17f85e3f581e3765785fe17660a0988c0c899982561a784ac33caf88812c701494be1a1747c16034bd42f9bb09299b024095989f9cb7451c412048fc808c29ba2af841092904a418508315269288a78e99613cfc3a0453e6c7cc102ff9f5559ba2928333706848ab2ff0b55))))))
(br 178
(br 180
(br 200
(br 155
(k 7 13 0x348687a16088240597934d63b0541f72c944bcf04c50684a7c8fe1fc2e2c0fee370427059625e997f150ff0103b048bb82021a966dd3e43e85adc4e1fe8a1ac2f98a8feca3829f22e8173d0b0ff330b2272740b3b7d218a83bc11065e0b0f7710c2a2f3894f)
(k 7 12 0x5e060f6ec19818feb282b1232149f41330c022203c040d3c99044ec439f107dc030343ee46ca0ac487a1602194ec3e0b7d0ff17cc218882223039f100c521199beb48890a44c864600e3e4a9d8980e331480e0b01231fd09c64132184e760fea0c7c162200e178a05ed84e0b5d034f917))
(br 236
(k 7 12 0x4902e2605124791703fa2e5e7066f3b01165488926a218865e03ec1f2a462e760b85d8832288d40cade0d652405879ae83850237fb0fe878538fe8f82c293bb10d64e539991c3b292f30ff04c3e998169eff60265e61fe4e3fe6b9b47fb218fe178f82c4f3b0f0ff151789)
(br 170
(k 6 10 0xfea31023e22f33b0240bd89d83fa235d82493238475f2a73b0462ea70480e7e5944f9588243790c5c8505031f700a7600c169c057f0b15)
(br 224
(k 7 10 0x69028260182b691f67e602e027a1f9aff87a02c8e7a5e7520983d40b5380b017f3d154f722cd63f8a2cfe34a2d34fcc030060a162ac25d99405155ac2c0285e9c0300c17ad650f40a030b7f15b102e26052ff8f4170996e0a56d8803050040305173d1502f828d027c82c08fb80aca720921e2035f302717c106b828e5f3fbd36f3b)
(k 8 14 0x2f955a4006167a6903ff126f83511f5ae8359490bc3f61983fca9ae2c8e4e3fe03fc4c2204f5e26111ff1514e468300ff270224e8e3fe578223fe2b123e01c8c290a954bc00ae81c9c0c3e8729f24600cc11fd1787f82a9f20203fc7fa2392b163ff126f00ff952547fe2421b4c08a939d8a7330fb82023e87a1e8fb87f81f06062ac882f11fd590b17005c59d9e84e138482ea4b702c760580b2f13b5f310d3dcf4540e42330472513fb4f9153b6f05)))))
(br 124
(br 111
(k 7 11 0x6e5e1a87d94212f80aaa9a1c6352a4a88b261c48d242c2545c8c2c9b8982a2305c9e581789112f66f092fa1315470aa1fe9a17e91c720c925c4f47dfcafd00b962243fc7d340f82e166f8b2257cf41880e7f0224858957b2fc4b0b5833689b54205e5c17895d05c872c2545c84204fe4d747c4b12e84496d224967a164a8974249817811a9cb689db53d3bc1)
(k 7 13 0x2ea5c498789e6d2bc0859d90a428bfc64a25e11902f20772a460ce05121dc5833194f132f09e2a838278fc89f6b02763fa13a4c66320edce46332aca8f8b82e93cd8bfc0d0bc1707272f8c177556fb00387f93e74596933f09e83059397bf086e03c9a7464498cc5c0e8dc0e469d2795210f32609e5e6e2043f241a7979d80597c0b72b5c162dac9e45074935))
(br 187
(br 236
(k 8 11 0x2112d343881455fc3ff49d2356f34f1b64d40cb93c438205e0bdc4bcc6379178906a9e0888704f263960147d4273a53c846a1f92cbc1701fe2f125e60a47d5d216411174f2f13cd43c2bcb84b0c624540524b69be0929361276b1fe499261e18e084e5e63fa6e17bbe8d749350905c498f109865448aeb9744a80849e080892d735e9bb0d46bdd17983fb179b6e0938290142eda028a9799e4311ae09186a0b9bdc720d2575c0e88c78f2936278b898113912822da295d2f3b)
(br 216
(br 54
(k 6 7 0x2e80f1c80848cbc14f224bb00c8dec09e7e4fed2dfc3900dfc9e4b9126f82294fed2cc16325)
(br 68
(br 186
(k 5 9 0x3b74dd8bd3ddde2e1889e4f71705cbc3eaf61ec973fd93811bb27f9fc976274f7172f3)
(k 8 11 0x63b1007662f700b665e64a0c48c3708dd9d825090032a7487bf8023bc1a308a5e010070400c953ccc0080cec59c15d00406fe319de27ca94fedec03046074a0b87d7bc3300c2e461f53f12f3066dfe4f902676029ef3f205cb20381bf80659b19280bbd89962ba767f30229dec018b8fec4980c5c229ee0bcc089dbd9fd87e499da7bf4dd803d1248041dbd8bdc7f4018b84a3b3fb0ec069ef765e2c85c2c80dfc033b7b0fccbdc348e8661dbd8bb191952c11f565))
(k 6 9 0x5884a0417892c40bd3c4a789689c103c47f230fa80527f9187d5b43f2f702f12c60187d4816105c3113d827f177b890f7ef)))
(br 176
(k 6 8 0x89db02317890274f78b3d1fb029178900a9ee3fb3d7b0134e3b22c5272758e4331d89b1014373d883d313f6d2cfec11006aa3fa231375e4e3f64484f25d30460689ef0061f74ddbebb3)
(k 7 12 0xd35e05270236d037b2583f0197fc035897fca4110bc0d55b425238a401ac4a48e0a7a598baaf1fb6c38fe611fb81f53f7396dbd8c141e982fcd9f58520b9549f26f934cfca0cfef6d2ea40675e0fd978a7c85e2290ff1701fe2eda0c4fc3149002720887d41dca9185deb1fd7fb006461fd2f1177b05c3f627b8fc400c5cbcd3e24f73f7d307ec1904f279f117ebdb4b89))))
(br 173
(br 200
(br 54
(k 7 14 0xfe814ae81c9c038185f58c3c11ac01199bcb822131e9c266a8cab2e9a2505312d6ba15534556b0703b4a0cd3413256d0a9821ee248271335e0c5e253c189989c894d26c540b139ebfde85214b68542ee085bde9ddb4c1128aa7846cfc87a162aff1ee0660b5dc101c7d05a0e5d3c4f0a8f5fc3dcfec5512826c5c4b586a0381a7813017fb3)
(k 8 12 0x1086921a7029891fd3e8a70f3181ffa726c4c1a784f4920c04fb82304c1bde91787d45bb4822013ee0825bd1784a3ea3ef0227aa4c7060343ee008fe85cf5060ed987ee2434d98267a094d66612948c10f134a78fb8524f5487612a96cd8e0c1b53c134f9170ccc431b313c7ee26bff4c01ff8600a89824e4489f5c7f44cb309c169f7b79b06b125bdd82df44e9f8a1428c4b19529d0f09205adcfc43d0a630d8377))
(br 192
(k 7 12 0x1d81a83828cc2e0be7277ae2f80739af27bd0948f5205e4a3b10a5e1710a4a609d93c090ae9002065eca72216f47f7b62a138060a9b2145c25a987039af0781d80dee0c58a7bd2905e018ee9c4a1d84e1d80a7be09c8c125db1563)
(br 204
(k 7 12 0x14e34adfbc14b58691325d32dc52833909e290f526edc5405e0c3d40b5d89f24f6e0023ea2f13898271300b01df309c3fd260e25dc0b9787d44e2787aadc17928ec2f9f90bc3eaca0b0ba4f6f3600d220b0f101e24a59b7050178deaa43c5640117a275e4e03d6f55207063e20064b162987)
(k 8 14 0x1061114bb8b700e0cd4be1391ddc0287d83ea47c6cc01134cd6e2789a0306129354e269160f712bd06435e61549eae5394803db4d1f7013896f30ede5dc15427899780f3d55c11448c4069a3f76613d5c774d0cc4f8389b1630734e26cbcecb70070a7242ed92801019c97b94e036bd6e07883eacbafde07d40d6bcff4dfe5e4a09edc1f70f100c0b7702077362c80e7ccbc05bb0fab29c8853f92ed8f88b7311e40f5313b35ec5dc7580fb07d494befbd3cc10129ca45b83fa270ff13016c10ff7d778915))))
(br 103
(br 201
(k 8 13 0x1ac6d8b8174b50877a11513742da3dc1136da4d9482ff0b80edb5858084742f129a3282c1789c10022e9309b58f8057718ce58204c8a5255a904c394506f77820ea6c234f921d510a3bb1978a25522474841f705d497a81f1702ea4156986f1777217d2507f56e6d0bd4bc0501022aa06964045cec07f0e66961513cfec11fc3dc170f4fc7f7b0961c174bdb0b04c45814483ee898d0b3b6164e34a1cef0f7214d6c1d300aa217012f03)
(br 215
(k 8 15 0x26c071702c330592d48a2498b80801028995336491240b0664a7e6d79befe10140bd4494761f4cc2e6c3b490ca09a02d51789cb014240bca5dcfe1ee08590a1703ea4421be092b7d8592f54952014904c1425076cac14730934273d17b51fd06325512a8a93f245f4262e17cd8893a2c97812044bc2c868fa9282ea4304edf4495101b72243d0081c6960eda24898d270691fd0f49c3ef02890210f11912f1f4d20f3fb041ee0386b7f97db0b03)
(br 159
(k 8 14 0x3fd1f99f80c1f0480e8cc11b6a43ea2303eb535e03250b25e348fa12144339b1f51792d48043f178181dd78fc07de07d4958201019cd19820904b1f5a92501ed8fb8d21704887590b9d8c6173f0225e0722179ae694d9f85e063b005174d9f98276ee0547d43e2f03e027e0b804ec06721fc9485388f80f6d946304e42d2618044e2e3485c63af0fe331734bd9185e6118bbd777151fecbe610abd84e0cc7e3b677154b7d05ec67d1386627173d89)
(k 6 8 0x2105bf816896b02713a9109ce330897928022f3b0162f009d82ed72a6dec432eb9376e961f42713178977))))
(br 117
(br 195
(k 6 9 0x1264c271309214220e295fc4682c240ed63b8e4ec0417c24093b1302c05bf89454be925e0243a0a0240245005e5078b07c57dac9b4f4935)
(br 85
(k 7 11 0x4c935201dac7602176d6926a0244c3b492f0d2122f0f8a9097f02f39096b06909a91a9291217e2489efd33b1d35c428bc483b05e25b4890bdac4a52de00bc8148bc487bb8008bc883b454d828013b13a5)
(k 8 14 0x578493531b4b5c31988c6a3120d5246b05d063e26026a409350ec496b011d096de0d4bdc21630f5051593ea5eb80ec8c263e2f12ee6b93e45ea17fbeaa47f0108c262f4a03a2a66179499a39550ee420bc3c249401149540cc5dec9712128f452de2b85ee52eed617c0f012fd0e5847afedf60d2264e09b18bc13a90be4f49350ec0fa4bf809496b01e11942f3b08977548f8aa5f4e009847afe1a8125e4b6a3fa0f83cc310583a0262f12ee3f4e25e04ec07a047c16058a985fc1324aa4452f1a83ea2f212511)))
(br 186
(k 8 11 0x9e0cda45d8bd3d8c0c619862a334f0cc9c5c088a8ccbe34939088d17bf82e0e05e3e15138b98cfcc04690558c139d81c038b80b7f8c6171fd0cc5f071dd786b00f117157f011a57dec8c1a4723feeb05cbbd7771513c1a8b8084f170d5a47f401249a48dec1500846662493a5be8498089e2cbe0b8a2665f09c1c09e4ce4eebd3a11f042f304aa73f1bd0278ff9501a7b9c84a7fdb153d)
(br 175
(k 6 8 0x1f9a614f2004dc0ed8c17c59521230ed522ff08bf2a108048cb7bb9318d5205cdc12e990d787d013f311)
(br 87
(k 8 14 0x30947d45e25494763fb0e28c2251d8783e88863bb1fd2f907a89b4b1feb831c3028123529013d22f9b6f702e963f03d4c43ddc330c70c1793024d41dc982e27c2818123b35cf318386351f524c3ea124cc5fe870d53d493b51fd0046a221a80657a4129b9c217c53cab21f3b0d41c8c1705e5c1ea9b2f391ac5714c688c3ea3f81c9f46279824da7f482e19a340c3335bb0a47d52c4f025375235824d4230325db)
(k 7 12 0x14b5b04179814d22afe03ea129a7f0028d0faa69fc9e075ffa3019d787afcdc850706bd2124a32c5f253700c164bc6a6e97254f12d623ebb87d334986e62721231807c29d25d26b2760ec8c4d008fa80f11f53087b89e609de98760d49c00ad47f52bd21f50939a3274cb2598617fac82a55a91a929b8060d4bccc618d36be68c28cb806623e944cd2c0dea47d435e92509db1f7))))))))))
(br 186
(br 214
(br 111
(k 8 16 0x93088b7a45af48482de96505ee51831e4641a5e0eccadf45e28c2b50d4c9762f3905117710e73dec22838bc3290a380d5d807611ca197b8a87f845b08e2653b0e48a0e0e5e51b2faa1c48b1a075147d21f786d84722ac606f1b2e468e43eaca9f8e02645393f37b97407d9187d4845217982e310fa87da7a68367ff3142f390c23eaf62fc1c5e1ff1603fca2360d97b94b580bbe82f22517b0470ff08ddc1fa2e1f4fc7107c3fc12ee3a360ff8162349378a207dfec5c4331152f77f)
(br 121
(k 6 9 0x2e7b0c83aa2248647951066dc679e009833e86a48b70d2302a524f432f70431709f24f43492f70c8fa43511b)
(br 151
(k 7 12 0x310887f97b8a39e219982f4302cb717aec7af21118c36467608df423430643a2f70dea8c62f715072d1065d8bd0c540bcc7e3c6fa0667e3c686e6218bcc510fd1b086079d81c5c62c69e18c63511b29)
(k 8 13 0xe8a8cc520b5453c6b9d84411330460e3c9d9681104a266e6617b968a86bcb0583676520885de3134f20c5d130461fc8d1cdccc49a487af21acec1d07232d08c1a538a27636521ed24bb2889a78f8b8118ba18310ca1898c669708647443098a221b98863ea3a2201a0f431308c86511d3704a68f58261f218d6361186e5846c37d170f21a62521a4342e90c4c5c244344cc53ca70d8f420cec52a27e418a4be45101df4194c9ccf47318c346611431d2d21))))
(br 94
(br 101
(br 132
(k 5 8 0xd721e1a084c03de4b544118fa9861be28f20fe1878461b9607835f45c6931851637331)
(br 104
(k 7 12 0x5e13438c89d43e137274ec2f112749de1018449d19086228111d8721d0b98de282f1919a745132d0c443c9d0ec6e64e91022601f728ad97b98c4c66fc0bb8463191305b191d33c30d)
(k 8 11 0x741ea1b104bf0f1f0262204da464bf188249925d504d5e0ea7a83a3189888136919150d0740ca1899b893708ece10d0924c1c068484311075b03622060781e762d868060dc9b2c5fabea85b1147872641a39839ebc9681b5b60804a2e68da73a12b9a236ffe0450428b98d222348c8681fb771f50bcc734f71b150343046714c14121435dc1303a470ee6269fc6e2c0967b141be7bb817c51b13a7637994727)))
(br 151
(k 7 11 0x17bacc0b8b48fac8d13cbc1f0b0cc0b4f0f1901276071d04f2f058771413c550c1137c3b3c070a49e324b81d0c3dc3fbc138385b14bc8cd0c03938664f2f19390cc0b57cd2f646917cd2cbcc5b0dff8affe21a7b98c63d9ef0bdd0e1761e229e04c1e9ee14c38bce3fc3316bbcbb27af9b18fd8d8760799)
(k 8 10 0x453b01e5a27070464e119e4b41308a28a84a968e2193337471ca8a11b89480e898dc525db141fdd8788e1a780b1104c148b43d2a461047c9f866e03a1b4f0463e520921e85232d3759c102c38969d8a20cd446c232144cbdc541cc398a491472c6ca41499886229e0645bce450790f2d13c593a9e02c6c820d29590b4660b8cc432d150bb2f5658b948431d05c851d134f632f)))
(br 154
(br 111
(k 7 13 0x6338cb88a0fb88382a0541efded3612108f2e65234ca5f69e012861e13f2c1211c24fd409b51d03e8e1487e35740fd368f667042cae84219aec598a5d4f4d10c262183ddb716611dcd9db4721d161f84ff3f0bbe877e58b85a7e862e90e1c3f32c97417991ff4730bd81fabd459ebf87b99309ffc3881c7408e5afc733da8aec585d59296b)
(br 121
(k 6 8 0x88091d370644283c5a684211924dc4507c70126e071b5ffc078b14b581d2d12c0d7b494f)
(br 101
(k 7 11 0x6584690256c94fe2d8745b131e42d9289ea9822a2209874dc112d9063d792d0c1574b304f41984db5ffccf2f52c4bd3026daef164c982ee2a4e34859289f86dd104cb21fa4b1901fc34117c11041e5d6b1867d412ea6948691a78432371d06e3233176142ba598cd21a262ff4f)
(k 7 10 0x452e4f045744f3f8b24961b29b84e2281145251527838435d1486d99aeb0c3f1484a5a466e071415d2902a9e259485212118f882166eb3820688627070dd820c9449454524f01a4e10c1cb4609386e5a2a4ea78860d29590cc45027041983c7bc945427474dc85074f632f))))
(br 226
(br 22
(br 92
(k 5 6 0x379de39150c272208651e1c1e9743202215f)
(k 8 12 0x7cb45b86a288ab5df06482632397c633d00ca4e4db22ddc1e8387aba726f8ef0a630dc209e838173d5d394517e1a00d3dd1691bc14b7b498fbf4c29772128c35019c849280197a84d742e90809020e1bce642209a88a090d68c726e0847c390908464ba02be062425ea1a482423200ae94a6812afc1c712ff448408e2afc2f52481ae938cc2f08714073ddf80801849386e666101c0935009cea8e10c92afc2edd825a69608212eede87290d4420740e0d110244efc1ab68f4941ed073c2f76d6f5f6b))
(br 58
(br 132
(k 5 8 0x65642e4a0c6850f8c8b8c3410698909821c9283925413b)
(br 48
(k 4 5 0xc7074f61b8273f040b9b87a32997f)
(br 216
(k 6 8 0xe8f41d2df08444937bd882129fc4c06882dfde0031e2d73b39832f704c2e4105c091dbb63)
(br 34
(k 7 10 0xc109c94841680576c6761ad146325071acbb2d99e4e3a09c8427354109182329d8760d090091d3d07350d60d0901304c10f710edfde306859ae6384bccf73242be2f81a6641ec9c2033d812198063c4091debc18f62f76789b68396b114ed5c35bd8092f76d617ff)
(k 7 11 0x268ec0cf381a8a632f0331d11524dc59249823f2e73b15c2d4d1186b1d1ed24f41cd4371ee642d07cec3d071d244343f704703322d84c5a1a3fa0fc8331d370268a0e076446f1bcbdd9eb61bc24f89cc7a322d875060e96c4c44842f70bdc3d490d18c64378092d3d87244def6631d01)))))
(br 34
(br 86
(k 6 8 0x15272d8b2d20024e3a9200644def604e4213110deb22d0ba464e6e04d1cbb024ba4e7a039e4682c4ff618ff5041e8e9bfeec411745c3d1d9163)
(br 121
(k 7 10 0x1692e2dcaaf93c10ca8591cc3cb872cb8e24a352a00e5c0e2084f287b0f117eef5c249b99b58460545a290f12149f7600f2a6b0f113eee7f75c2915c5714a08661ccf3de519449373325)
(k 8 13 0xa4120a5ad759414b58529f2e2651445c705d87276b2783849cf9f2b5c651e8c9745d8eb19d8047ae13450708e394f6518c9f2f8e03c5ec2eb2a5dc4073904b5808bf4ab5c79498b96c0f1632d0472a312daf8271d0ca062e035956d3c13d41de5d15193f4c367468452ee68a8e64942358ce6d3a307b84b42518074bb487bb0e38be290bd54a6625d75c413138a6145f1056c6277096b21)))
(br 176
(k 6 7 0x84b4521745c131d4f0e642118845e1a234f22ecf190f10a45d4f33c4f618e978334f03bb)
(br 164
(k 5 10 0x33f50027a07396b0e534738388702446493d0735109321ce38729a02be47)
(br 182
(k 7 10 0x3984a0c8d403b608505bc1bd7d9682f600e7d403856bb9ad8bb4b1bc7fc0d0c9e8037b3f706e8e2e9ed3f6c3f01a7a476f0fdece4572693c5d9121465cc5c4889ade7b3917471428cb98726f1bdec61a4c8406e280b9af819c3186b6bb4b3da789ec7471d)
(k 7 11 0x2d82e3784c7f8b6eb4f9771c847774c8275d9b49f71ac7dbddcc30a9c94d786f692785d8bc2bb84daf0a93dcc4c4f01a1e24ff259fb8125d84eda6f85770921a16c34822a6f390064b4f99830312dc1cc827c1ccbff9bc0115398491301ab6008ec18262d8760c54e609cfc21693d2f3003226f7b5f)))))))
(br 250
(br 132
(k 5 7 0x5dac249a85c94609344a2e26894c4840bcbdcee725f3b)
(br 48
(k 6 9 0x4501fa1b2168e385f37408218a85aee36cf210862acf1b42a0fd1b09c107fcde2197c43770dc2e05d0714bdc541d7b7f)
(br 216
(k 7 11 0xfe26b62484d440056cfc1c9d87fb0ff35494301d8b8b50d6c1fd5ba880047f60d447f1fc24393b43771b114019f4b422ad8097ce401c5f43a261c734404ad9c9280d0131ce24201d0d8403108c54f916d1f61fe0236fe5ee0751a420e8e42402d43a2612110c1f1c10838666e0f12563)
(k 8 12 0x5b1fd27cc18788260fd10403a69ac761dcc311ac9b9e01e3061a41cc87e2198886921fa068846f830250f3c419a4746f2196c3b690e1dab811969b82d19074d73eb0852f107f8e81feb60345b2ccf887881fe86105bc86cf064252d5b876d03406a7c83fd6c0706404d65a21b1b9ec82f11ff3059e631fb0015bb584b05cc03825ad82f64884f9830f121c02e60120b10c8cd40202cb42642dbd6244870e0488402de73d95f0ec0f102642125b4d7ad7c09084dccc3047ec5b771b02cca0961017ffd5))))
(k 8 13 0x876c803a68e89ab66373009516b3fbd8176b608ee4a03ee63770d8b8c48476524c9827f6f473044a094220317211d83fc1ec8a8d93be090e5f33b933d6fe8e5e63f9804f63b83436520014b41ec9df041b3652dfd1c3e92c6c540a9fb9bcc4b12bb8091fbb698cf64718c5474873b92c2a32064f6bf33d609819b58ec39ec13638ae3d6b26f580497eb5934f663d9013bb63150c1268b8c484393b29739f1))))))
(br 170
(br 176
(br 111
(k 6 9 0x5e8de24c6eb6c4ec031c87f67d0f3620a3900e0f33fb1945f621e366a83cc3ea1b8e05b620a3905e05035d4d)
(br 91
(k 7 13 0xedccb10f00c6c04a6895740917cec4a1a2083401828b6c44f10c963fd588ad384a3eb662083c1e416c4ec4102c34144ed041f94586ab8d2c506aec6e9c095d9044e8480d753415269297a8397f10062b4e25d115a76068fd40da12b8063f500d9507c5da8dd39161e4fc37094107d57534508a934972c1379d1629210e40d1caffb5c0bc5450e4c20ec146c3b2971c7)
(k 8 15 0xe114a8e41e18994071fd4aa084608a31a74bb9898684a4d5d134218bedcd3c4a134233717c1d04a70f03f4ec705f2315250d0274b13134593b1b9746bd284b221b3609c4c82622d4f50a4ba48868663ea0696869138698f08fe83ea3111093379f82e861481223693c8f2bf8a0a71c77a68206d854e71a9cec3c255d952120c3b1708b6f070500e2e08c1c14e44f53805b13b0f01207390143d0c2503ee91274d5d03)))
(br 196
(br 151
(k 8 12 0xda04a658ea71b014023b2e858814860f3239ac473016c78d7534179d38660162e1fe0242802160a1acf20e3b08a46fa5b62371600b4ea1b11ce9fda328cbcc05b17f005a703de86c5a247d80f46519798051f7b17f0f1df4e29f8cfec231d8a79529d3d5fec16be94e1a9d82cbd89c83fb7f077422c48c3fb5b2fb3994258bf8d87845070d424e50ce30e4b11b7f0072d8bc7dce495745411036438e006642a2655a32d8808ba2236fe02397b1539c8391575a1a645b5d3b47)
(br 111
(k 7 12 0x920bdacfe16359d8992e9f8712f05594ece4e538d620b56233393f0b42d714b1f034296b0be2ff28dbf858952ea66f46b054e6c4ec3fc1687cfc2578c148dd8b58588d8abf858ca35ca9d828296b1d85f14b584af19fdac4ad472fbf9346c7d518fc961df789205b14309)
(br 121
(k 7 9 0x58858129a00a490b0491b2909b1021d984bba2d2dac25ddc241e04868771c91886926e458722a6980b32be0e4a2f807bb4108e29873fe84a09bdad06c49290b739150930209ad05b13b)
(k 8 12 0x20a5c260e0d9d82d254bc4ed1c1d9c94e139db994e3902216fe362a4b948a704c145a0e4a9d825371d948a73f8587276251529ca713882be0bf7a820d290ec4e2d2f57c09ebc977a523fb6a428467e42a5f09320121a5a9b23b7592f09b0ff3f024945b4d8a402c3d0a09792d1fd166470f3047b31f9cc83625d98fcc369c772e885e199bd1a50a0bfe64ba3fb2a14f7e1f07d756c449c293487622168a42ddf389a42d85951721))))
(br 216
(br 198
(k 6 11 0xbb28b492a0c484449c28eb84b2f3270e6161a98b48680a3905c07622c85c064aba01e4a962c44a6a0104a6a01a14d86e01a531004fc5fb3980e725d0343)
(br 200
(k 8 13 0xb10f7c7d0661e0d832c40383434f05906c1a184827c1dd9766bd8be8b2033f1756e069696e160265b5127f86c1938060ff00d3c0faa7a3fc3fb4f99f929c4900a780201804de69f1fe2d9621a9f30686bf62185ba1ac83fd3fb27090f23e89c342741a70820cefd092c2bb8628183cc8ff00151316ecbd3e41fe0440c3cdfc6283cc7c7f28d1b2e3fd2a787fa0fe90e943ff1c11fe0ff0f031113e4fb4b4e7f600eec1f743b11b)
(k 8 12 0x31d7a4e0d72fdd6f79d8a7510484328f79dd787f60602c6a1ea00e9edc124edae6a0fa0bae013c5078382b481dd8060ec5c7dc13dc013f5173b09e053b037343b11b006d207a87ed21f54ff08427eb8080f1b2e8180f500da6f4d75fb6f935cd2e6b60d9625f00c027fae41964830d9a87a85e0c81806731cec4d5a6ec0304a2603af2d80a732f30b64a2f31f5057dbc095e5a01c19c81fed70250d20d7c1afd92641064bb5e0373bd276d)))
(br 236
(br 200
(k 7 10 0x462c8a4bc99011a80f84524462e1d9a87d932311d83eaa71751c523eb609c271fd04a525eb25d8b7bb7d0d89c5c3b35850ba1f620d1c525d5b00d4f95b85b1da0841b59486c7f9a82d0d0780eb81a2187801bb1390c7f45b3c974430fb75909)
(k 7 13 0xb87a85d2295ee2051709f376b25f21a8623b012dc358ff092447f0a05d70b707d97996ef416c851e9cbb5ba0c2c6ba656cc45b1337a5e67e0ec4bd6129ccbcc27f869748b034ba524a16e46474f902ccded79384d7d0fd8538bab962094d730fc05d753e40a5f21293225a7276d3f301798fd8fef8cfcc430774a6a17b11b))
(br 200
(k 8 14 0x41a790e1a5d03f8e6b094d70a0a4271fb692a783f9b00c2f94ff870133b8500f29254f833f7d3003bb5900cfc0ba097c90e2f96b80c0327cf5234f201879042cc389c367dc27c69e405e141ff7617ca7f8784ebb13cbd44fcb410b30e13fd6c9c340b5d1f13d062ccd80327fa7878b2138ba090e270da75fb09c61a097c84eae2e88217caea7a6b98a1215b62c0ec8c1f5d271fcd96e2f9428662492866ae20b5c01336d4f8399)
(br 204
(br 103
(k 6 9 0x18060a22e980693909ae02028ec5cd704edc0dac009f805b7034d10442028275e2e0325)
(br 124
(k 7 10 0x16e3f17c81d93d3a3a7c80b169387f803736929c493704f4e77364a9646b0b494766a188fc4e1a9d818ca4d00dac04144f064844919a3c4dc1657c034f1f1e63c44fd73b0d4ca4d01fe3ed76b0183)
(k 7 12 0x4e42d285148d3361e43fe0c371d802522c89c9ef06722bf5c1ea006ca25d50469d3c5debc2806d21e00b2a5bdf895262e5b865645bac85c3d437caec110f15f1262e049ab49620f191d7106bf62d8c483af730845fbeb2506a4a9fe93270d20c4670864c32f5906629138c80a0847c95272a2e0280e9fe32cbe40298e3e18c311d78470609f84279505253541)))
(k 5 8 0x1806ae01a68322786406ae00f8d34be44d01c135701301e34d275f73)))))))
(br 176
(br 88
(k 7 14 0x1860701cba0340a1d2f56a84916a401fba22a17a9f62d845f659f784bb3772107c3f2e72290b1607eacd3cbc2329c6e1ca28ba13520271985048a86e9e5e118ba4507426a45fb1ca2c074f2f0fbaf167167790824108e5353da44527857b3166722b5200f420de84553cbc3c0788a82bb62ec125d1539c1)
(k 7 14 0x459344d4f4b5884f412e87e80a87e9080392ec62d3584279743f41041cbac76080f4f1632d7ed82c71501a82150355c134d4f4b1e49fe09f62263227868788f94e1e43c3ca8a08bf8f10f944371c571ee08580219a96b315a70725915c1062b2afcbec0fd2f570055e694d4f09))
(k 8 14 0xe1129f6684596d17535dc911fde8bb5316369a2a3c163897545d51b1ca9a747094c7608941f89ef57e7545d244013f13dec5800cbe3813828e7a3084d172cec8a5190024ebb594b0f67e2ed64b7194beb10a2e59048027f861f832b50b0fdc7ac20be54a17c8ff8ca5a7f807c145cf45b0bf62dc28c8b82d23594b250941692804016389755bd4910b4c741592d9480483fef63d017f47059c3414f0fd87))))))
(br 154
(br 86
(br 176
(br 84
(k 6 10 0x54806b404cacbb522e80c593c9d0747ec964f3f0ba018b27813ed27826227681fb6fd8b5a80ee809f69b81e670847406b47cad6f83a0b4752dc6298011d89dfed09)
(br 72
(k 7 11 0xca10894164b83c3f51c9f88bc49d2f909a902c449d1f8230784cdc223fba194b70acbee5c6f1201797dcbb7ca8a9912db191b6123a0589433090fdf03e198482ea42308c263e066a21d150937033c5279bf19860f83a126e114b0f7)
(k 8 12 0x3541e299f82c4a02d943e5d4f83e11b7c94df6c7307e93a1f354dea4ea78e89e0aa78e1c9a239dd013019f0ba027e68858018d0dce4240271e7466ed525db36c20c4c68e41454f442c29af6b4971c02d473e0204c7cdf253709f1d07e82ff51094754c440ea980e3d08a807ea094cfc531f08672df6a103316919b8d4094a6dea37ae7987e8feea405e88f2b50af46241d4b01db0288fe19e504370087ec74390fd04c130500237151d53c73d)))
(br 178
(br 200
(k 7 9 0x315ba146a0644c268fb99474cc0e8cc86920b918513f06796198f8c898087e352c83549e108e540eb484e59491fd03a661647c4c64dc513489a570f8afa6004dc435ddb1704c31431911)
(k 8 13 0x8ab82b520a9526396298462e05054640a8fe844321e20a9f8f83dbb94d1c154cab8587a0251db40c4ca0ba9533b8aef9425482c128e14c2c270957d500f8ebe90c5c1319027131903a7ed703fc64d713fc65f41f98a18abb82e0b97889251086222e664e93aae9e02f7add3d0c5ae2182c118e8f8b80f988e9fa380bdc488e6da8436c04db653f547150e40b80a3952a605979b6d19420bcc2fb0a5331597df7d4a2db40260ab26ea915db02b97165b66e2a1382e5e6dadf5725))
(br 164
(k 8 14 0x354ad06eafabd62b85691c09b51f774d004dabba38119682d6fd3f1774dd98f36c04c7bb87fd420b4dd5dec0044e2c2d5dc723f1e13b065627571fb0022d43022864e168022632da1cc7fdb2013b28e39a6d69c61f895cf7125a91e2fb471f8ec823ddf651ce32a76536b57e4158ee1609471de3f7c3e444a0a64250ff859436d105c62e858251c2557d51c4225ff398590b9ba089ad312aeef9f9818909744404b397404a53989a3f1688b85f26bb27580bfd04fc49ef4d98f89044c721253d)
(br 34
(br 95
(k 6 9 0x1ce7210d64a4255a87fa27391a85a174dca5640e9f81e9203b618a5c510f1a8ca16afc866e1fecbac81e028e0cf2d8a2c8631f210aa4be59461d482da9512ccb82b108d54443593757)
(br 88
(k 6 11 0x52198547a720c70c9d21084471cd90b2ee6fb30cbbb652570c429596d0c4192108c5c1308cc56454210b9e9b83929638b2151eed986310b96423215797)
(k 7 13 0xc3629871a6727846111b82357951438e08cdd5e3484231a85a1108ca484144fd046613a904c1e888cc27521f9f987a5a021f60c4fc32249a84965548b8262d4c8091a468325335eea84a46f750802d78e0cf0c97295721284ae5095ca53c5912e73520fe5c9739db5dcb27437230448e11ab8aee604404ba23157d00247199887349125be47369513d0b)))
(br 50
(k 7 12 0x111358e0226d38629faa3534619babcb8560470c462e3502a4fc7210741f96cc8421e021f6619758e278538a089076c358caeb291a0be8856af2e6d9b7a26d174a4c76d9e80e58ba4c8f233062395ce62c8027e2ea48abe84731104f653513d0b18e6d8b8234b59370de2af2e4a0b2fa6e098b667520b47404512997f8da8f03bb616fad4d1c52d20090cba1d4909)
(br 26
(br 194
(k 7 13 0x651c5453d6247642b87e8e66062867e562a2470ca253de3ad2cde22b83f19833094337cf7833d68e2a248a22652bf22753c4dad03115c726c682b1527986412894ab908ae54a48a49e6a02afab6055f4c4090f422131f5103e3a7e2ff0fa923e8884715131901)
(br 226
(k 6 9 0x31374b88e02b205cdc11019104c013f20c30f2dfec31a529190234ff0323f866e27f94aca585949004f67e2c88eda26844376d83165961cd0aa54ff31291977)
(k 8 13 0x5a290a564189b84684371de7e0c95916a41d6b8fe632028e13d3e4ba010c50c39290d4222ff29c675dcc0fe602a2912c8b3069207404ba0e9a816220ba3e02372307d440091905641688c88b8972904ff41592545cdc19e19047d5d0af961884a1d48198ea3809fbd8525d8cea4288995e792d0104e6219822020e9aa896524004220b0fa8882b29f21196c1f5108d65ec5c011a8fc41f887f5062a004c507b22c813370a5647c171e0feb64e639a67ae7c63fc1fd5782286088c4991f134f9194b)))
(br 58
(br 194
(k 5 7 0x22a88ac440ac7d24dc088a93451292100c8ab7cf08261444cfc7d27c555e923e9d01)
(br 226
(k 7 10 0x9115209ebfae0c6404cdd3e14d086e1347191504c209b804b67e34d0532b20b26e260f8024e0989cdcaf7329194b16454c19f95224948c8922484f0632da28465cddc414c882490ada644410cc826e013f7b)
(k 8 12 0x1642e821b8ca6454510ab9832310128e02004563249737702452208743b87e8c9ba580c9b8331fedb47d08013f0dc02328e10cbc441248b452014f90a9a719d773065d60c94a848fda0b89243098c83a49032668615b4c4ea4b70576e922643b1fe7e0dc4c640424b3904098044dcb3147cac423252966380f9db0ded47342471228604514023a92238334724b1cdc02293f7b5f9)))
(br 194
(k 7 11 0xc31930c7c350572b1504ca6a445010f2820fc8402260fa837735491f02ff153d0b51064964f004547d0b0135723d48fa023eb60fd5c1ea41186ae6e11124d40a96e333f24e1d48260544cfc810fc549fa9490131)
(k 8 13 0x4c833fb62a0670cd6e607f44190d53a6b4973770dc1047c166eb2088162322999b66e14b580a587fa2cbf8e101210df154e1189c14a084c4616809f8523310c0401131903d401a9490fb02d010b25d41a91445a222e13c74ba920ad8661a18744b9caed482d1d4c809f8c3830cc4c2d110080aa7c96a1feee3905b1e2ed7b9948ce584159144591d39a485aa7f8e8f2149e544b282993f16c5b2b0fe8565daf05786798307ecc315a7c801d34ca5872991513191f0a282992648c1f9893273513d0b4f7)))))))))
(br 78
(br 176
(br 81
(k 7 12 0xe9f45338662b1f9c93e3cdf91a569ea178fd1aaf30de57d445338675746f287ba2a3ad07f2ae19d3f4727a1141c42c2dea68ad41599d096604e2425b33f957186820d01c74f421618b0a20113056c5d104e84bf404f0d7d413dd574f12e13808e802353c968ff215cba088a3d20c1ee96af1115)
(br 88
(k 6 8 0x618c32b711dca6078a1f5433ad3bda40aacc96ee17ba9959095a6f5142ee56857bea62a8b2f)
(k 8 12 0xbd5a1793e2b450f7084390873c2e560ac42aefffaa17f85c00a880143790446a2faf1d00564544e8ccac954b8a26973934bee49f034ad141591684862c2680806d095c4c853c3c908bc579aa1fa7a1684201510bc4a18334ff2bc9fe91b11d084108e9989d0f2a41fe82a2a612a8a0e69802335321613f29c054887a3c82a7fe284f0d3383c0f9f3bf00a5ca9cce9ff8a1785fe2f702cfe9583267bf8f10020a663ca745319e7dc976f901510b)))
(br 186
(br 104
(k 6 10 0x1897ed21a269d211c71ad11cc4ae88a97e83e0fe65c63fe277652c9d3d94c4ee5a18aa3934040090e0e5a14ae601e84a13f97b7d4935)
(br 185
(k 7 12 0xac273d9a86f9bc55c28bdb0998ac846d3980ea90e4bcb31b74c873c11df85121330fe210d2b7b34c2e49c595dd9d48566bb6734b8b17e16dc6220b0fdcd48566a8e1183725c3564bd525f90972099b97e510511d116f97b5ffa673213312c3fe4cf59380990a887207cd5cd6c49172b8f)
(br 203
(k 8 15 0x3fbe8422e098c8cc00908220e06aa41f13fc2c06fec250947e31f210c86fcfeff65a3af6ce76e259b49c1909a1ee773990ef84ab7139cb1e261ab47c66e20d4b44e1780e3f729f390021632c17534e30ea47382f94e2033e8e2181ff0f1fd6df44c8ffac84d01e65640f7135dc3883cc8ca58f41087c1632e61781a1f05808ee439f1e065e562250050c0bbe80200ad85cfc0703c34643d8b89c01109f8621119cf19f30f2173f03564830840286337e066a4533890819119f2f115)
(br 194
(k 8 12 0x375101198d12b2a4cc61344f4053d4249a9c833210927a0200f2d68610e808cc152667eeae2f9bacf430808cf653d40fd9a9c87b8aed905b451af9656926a065ca66272128c4b611e8081fbdd48288090b08270fdad8c5b5fff543ad0d2c7a0bffaca9309fb82a57e7af649a9618b69527a028e00544159a8044e0acd43bd6a7405f524331080417fa64054419d48fa02b67e1988402124ac16c7484ce0c1a884cc49017d1915)
(br 212
(k 8 13 0x13e617d084c29f5100da15107df5dce6992a46b6e00b1091aca445c579fd847a3f8168e618f0222e2afa23821bf6112ef2af6fd16e8f7fe351011241610a1c21177d2643a7e6611802b200be8b39e08584d5ef03a4301db39c3851013f2d044110b564bc08db8b4219f99d48b206856fa5949439a9c8c32dbe8218091ac82d119101a6a1e8ffc6020ac5b01177d4888ab2921082da91087a02fa2890d673c2c9a817efcc808724b82f548fc6084447a1fa18771)
(k 8 11 0xce8856478cb9bb861268f63d2c10c7e78ee43b9849192cc799e2c8652d1ef47f689dc6880cc849510b465cc12e85dc19d0b9c5819d1258aafa8566fd0ae84248c964211fd0af163c2485894962a4ca5d4e8fbe308c2dfa1099e844c958992b97df19c4b46264f497e31a885af541861f661f0b7996cc44f81ebc075bcb08619a88f233144445cb3965e092563231350f4e305685dc2d08c38792d33d661adea28cc490b9587b83f623855661fa0ca2c2a4777dd1f39))))))
(k 8 13 0x437e2b0691f2b1c4d24200a38e215b4c59880ab115afc15b4c597e2b8f0b0bc11b4a2d1e424ada138867e609cd41101530b642af250a6fa02b01530d3393858023f3299f986270a6fa271e40286623149c2c270294c94210b41e027fc62a3642c1702c0d1f1a85a020a7a4c9ad46a16883d7b03fed90b690f4e43dc734c92e213f12a87543f61c478391e6c9b564bc1fc7908da3d0103e72b303c0887988133105b38261a7e7526c9b21eed5153aa7e616804f6549c952ad713d0fdcf)))
(br 94
(br 126
(br 176
(k 6 7 0xae03a67be9a268f45715dbc43e457536f50092dc9414e404c7e34bf41d25b8c338fee811abad5715)
(br 164
(k 5 6 0x3651c1314a268e7a0c43c130d339f987b571f47b43ed0337b434789)
(k 8 13 0x32260243cca3a66520729eef634824a6774b4701eeae0c43ea71a328c45182848179b7dd6929c8a8577b25816514127e15d2c65041a2e52419369ed6ccca4510b8a21ece50c3904ddc74130ad44b6a67e0a44a724b04c2b08ad8663aa6322a0567ea6127acf407fbc85538d19c3309570a414bb87bb7ce5ec21a7d82084a6bb91aa6968e0e55708696d7ba124251a6bdf5302e7b910d696a220d3fc8621a585465dc4702e2a1fb6fb15cda7bad1ec249be58625109df39ed89)))
(br 101
(k 8 15 0xa71a0f9af8c0981a870f78d35b7d8cb0387e2cdf6b0a6f60fb9c6d0c48e65305315e3d1029c561f189ea60652ccd68b9417ff08653d4f740d039ada253ad06ebf0587f9487091a49d4b4f0fa7e19b4a1c8bcfef12a2e19b4829514b0a61dcc37158a2520344d3a9ea61ef124585a06a7b994c3f03cdf6038c8447f755ac6ae3692d161a7141487f58c345b9bef1809410243c214bd47e2c3dc56a8dbfda8b634d)
(k 7 10 0x7b0447919068dee851d3f73748e20a6bb8194913df747b16e1d5c294d738912d6a27b8cebeabf61b8440ee6083160e9ac60cd8a08d581aa226bbcee731f092a217120969e0b43dfbc724d034a625644f1f94aad1f0580f70d0907c128b4d632f)))
(br 58
(br 88
(k 7 11 0x57861f8ad8c82d590cc65dc1fa17db3419064dc12720fd36c5faee2a3d164158797d8139a14b58c310b8e9821684dc139aee96368722a45872db0221f62b2fd1577014320aa2db47a3e209b54090244c543703e9856ee975655b45aaeb025f4ce1b8641ba58ed7872d20141c0b1984878258fc87ddca3db2b63)
(k 8 13 0xb4138b625b421c49e8228ad5822c3896100cb98858b027352d7e45c9c60ce601306ef9a049cde80f07d984845609df8903966afc8f84b5f903f71272076277fb401c410995afcc480e9f42712bf23f16c62581d4b330963685696ee39cb1dd06811f8b012968f569a22cf457258ce03a5948f628a5f68daaff1b59f4ced07e8f4070cc25ece40fd52d348f488862b196d7722c523bbe9ae0fd25a891e249483f4134b19738902b851337881f6d07ccfa6398bab6b))
(br 176
(k 6 10 0x330f0cebc855f8ae4ae272c22a5ac4138907b6356b31f6fa683d5d15e5c0517e8f41c695f525)
(br 164
(k 4 6 0x32c3d6fa6832431f981587e5813dd673d6b)
(k 8 12 0x15e431ac2535ed81f17494fc4e4641c928a89a15b587f7d52513416259100ed60b16c95640cc28921fedf00232394283fdadcc0a45fbaa4a2aee108acc23487b8d2fe0b2d20715ed8ae6d83ea928e600484312bdf1a50bbad6961680203be98a7e21ac857be0cf237e1895eeb580f1db05adddbe505ac23d397f7b0fc353102e1f7703ed29604d2cc3be9a158860e2583edaee390af7c05b68038ef0bd89ee2f34bdd6b0147f24b014727afe2bdb46d1f101c569615bb83e073907c46915cb97e4507d525ab)))))))
(br 170
(br 78
(br 176
(br 58
(br 89
(k 7 10 0x4c0e0103cca60717cdd5c00819645429d89480e1480e063e1f41cd41bc186f362f89813b1292f076f2098b4ac043dc2b0a433031f0520e6a059851a034601e2404e25cd7e40f01f56c41318622014d9864d1373bd8b)
(k 8 11 0x213218145300dc47f57219d388a9f2fc806a7de388e23fa6185237b90b4444d37ec58620b41c7f431b90c4474484b90dc0f8603bc9a8427106ee49d1b8477c9b531c5c24d987062214c8453711fd0debe59b9bd1bdc2fb997e4a7a2136228a4d82ee43dfbc5161d397a08891cc56c45909b1632e890811210ea22e25e820bc65134ac5fbed5b1538d85e07a94e07bb310bc6e0bc446f5e0f59b530f))
(br 34
(k 7 10 0x7908a74c33284303110680a2b0c6c402a08b5bdc05e707350951a308977c8d4a8953f40de980d33c5b0b7e811579a78c3388c6832a0888261889c44377c4681b7acf1742421c8341c9fb299c30838722b0b4373f2a0187e9d3906cb82da5670f70018d87cf88d4f0ace59416b9c7e51a0b67a101)
(k 8 14 0x422f09416c1a6c84152f411865e1a094799735034792d1a53c8457068dc1761637da078a82822b9019697d887935128693ca08344d0f2100c054d85979fdf181086988941b0313c12d0806a13915b10f304a1b14c374216823429a42708b406f68d8030d9c8a97d3862033992c3f1cc0c1f01a5bbc3cc338fc89c11114ce063e00d3c74ab806361b8223f43a24206cd126eff685a03152fa7dd)))
(br 196
(br 34
(k 7 13 0x70e4040ad89a82b110441c16c472c062502396088fe634290780c5311df6b4590807392984937a501d7c2480dac033911350a606858724682c3c0cac6b0e4ad946b07d8720e256d61f6063585b380d08450711a6b1ccb83ae2b2ce41c0412a7e8223381836de24a94b590f180e4700c29750d2223714c6908061e4446f1a39350f7)
(br 58
(br 194
(k 7 11 0x1317c66b617f8444da0dc93801504920e375f02b4937a500e2b491356c44d449125dfc23adc8070dc7c1692ce016925b1102cd67fe10d126ea0b0f0102b0b178081c3e86c7d1f011f41d9c1f46c053a070f03)
(br 226
(k 7 10 0xb9713490e1b8a5a7bc297707c5a0f8b60d0e0389b988e52949b4a505829d150e98111f239fc3dfbc891d40a4eee17cd408858bedb45b2487c270b15730d07f4290fe8eeb25e2d96421d6cb3dfc2038de64e59b920c752711212e40ed101d861ee5917c37a5053541)
(k 8 13 0x104dc148689a82ee00d1a2ae619d4742479c4ea15e300cbe1d4ac07446c28e853ec098050b012b04c06423b00401784047f4dc6d1fefb40084714da52ee0d8d26b6d1b62c03b68dc498d1573b10a4da07b8bf41fc157cc54413b882155f34b1b8f5f5126020ac040c01b907f22977398eda70266e0b9f4330501b1016560097c78d87838d09782189ba89422421a06e3c25350d41b8f2f41df)))
(br 50
(br 46
(k 7 11 0x3b0361f2e0160a751ac34732e024b9ac8f4d0cc954505ca5042508868d63a8b6e98f14a687908338909472da0cca61e414d00da2016a202218b80ec47f6360fcd3405a0b681ad3258dc782ff1b1280622bfa83b71e739152f)
(k 7 14 0x5f4e0442a0ec54bc371ac8e1e2384434869c06d94ec111ac0412ad9a958658881e06d635b29344a4203482ee1d9c94c69856c496365f1e027012b10818ee4a1e7421c8421e0301b4e34ec63c2c8f0a8a4974411158b29d970b6566a034734e1cc79788b17ea683b3ac781a0fa747210f7))
(k 7 13 0x18847f773989607ed7cdda3abb83b0f10182aea7f38dace57d4750860f575770433f10ad0942157539b307d0b011d65f3150309203a57594bde7583d4fe5d45b4b538f0dc7f210560635134843dc2b166ea43421e60d8544739d98335b138070f0353a7))))
(br 186
(br 214
(br 34
(k 7 10 0x442b0fd3c1c00cc53c5a1686f752b9a7f183121998b4734f82d3c3dc840ad0dfecda528d9a91a20c3c150dc683995af4f036060b054c54c0e41c0f21953387f9c2073840f21072c20f2a0361ff398d3ccb8398d3cb3f180e653c8720b2b6fd01)
(k 7 10 0xb42a1185a152f0302d41470441ba20a93c5b424202602da10c5c5d8ff968d83fa00be85383005f6ec370dd6e8a03d847202862a00d06131ff579a53f8c168d8bb150d97888f17736c183fe8d03c5062099d0cad3e415002bea361f8855cc6d0a86c15737106ce7be1fe5b854832d1cc1a37336906a011519ee3f153153ad))
(br 94
(k 8 11 0x2b0ac6ce3044662b2787b878930708b7ce4ce1cdd49e399dabf35a0d99c0c7c0fd9b40b47ec6c136d03ed0a20193c1866862a5e2789ea635d68d7aa26ef831258554dde6f836eeb7c4d3dce840a888dc11c5094340fd8d9cd423ace7c60b2fbdd054e60b604250d0b4dcbec15055cdbc6b7449500aa1bc88c34cc0d27a8f21106ba80d31692b00ed25a04cc45fe15c363f673434f0f721)
(br 226
(br 34
(k 7 12 0x4389eef3b80d18a9aff803b3822824e961504d0ee61293c132f915af8c3f0347ec0f109988bfc570b5841c3dc8443a5c6430d6a959c610d02b0d6d01b062adfa038e52e0f0c32e1a03b0d1a16a1c278acfc6020686ee31241a3723c5afc65287bb688297068735)
(k 7 14 0xc8a01136ded04a1a9e0e4bb53831504a76010bca61e01c95868204e425d87ef3e21fe1a463d600af8028ea6da0054d2c068db5f161883fc02bee62601db384fcfa609d3e5ddc4a50d505a4008343c44ea6da2bec1fe0d270041bde0449c2d80dda98a88e1fbbaa5c184d7387ad))
(k 7 11 0x339bf75401689a25e2e253142e2006015b1341a9b680137cc18ce07f404014f55334811037107f5f5443f004010ff0821feb60047e1fe622df2a982380bf8568ba109745c50c543abb8153501d1820ba91acfaa0ce352b085141c6e2680a987b82a5f917c431553d173))))
(br 56
(br 216
(br 58
(k 7 11 0x218080213afb9839ded1894730065a0682806eec458ef9062df784e6973bd2fb2f4a5b43700c0a10ba81a0b9bd287859371641d7c14286076224f5dd4063c18c082c3a9589375194c75c04490056c31271cc2565d7350043603cc059c1f484043a958882231070f0353)
(k 8 15 0xb0423f01879f984a0187e039717895b6f40102d31059a8f22e03971d416008197896c78c0886e11c508cea250d2118a165f4e0186a0101a99b43cc0ace42b0f4e8180397004de25e00c3c1b1ee1608a172e019580642ea25c1ea64b1e0083f2e903d44e3f8d0b09c869d038183f233f485e14b3b7e849378d7500cbe3f30b9c51f8324f7750053a8d03971d406ce0a42cea1c8197c7f1862751d45eb2058c45c0703a7dd))
(k 7 11 0x1cc01d38066100ce49e1294f18d330b8c2c0614c3caf0d258f6d17e2b0b80dcc5f478d2535ff15f346348d31762e600c8f6217c060b6753f1813210863c370dc857c94bec41108ac0f078928021643c44e42621a45c1092ac82367270b296dad))
(br 58
(k 6 10 0x445a421fe978078f5e806a68a03d8a8e00c681ba7aa3b788eac2ce3fa95c03e3e84375325df1c406250031a4767a3014ee4b0040081d9c0d4c5f2bca38f011b7f)
(br 50
(k 6 10 0xc200200d287b090829e2823216913a061ec230cd402732e30c84734e03e845b30c466a0353250944311402a618aa2038f00a5a00c142ec46d84033fa83b03e7392f)
(br 42
(k 7 11 0x406a61cc231f80ce4fcc2946d3d2cfec00d160ce66f12340300d7cd4c3dc17f8c905723fd0048e00c6b3d185b4f757893013f24c498bc7de3edd42f03cec2f0703390fcc551858234f77507e53a4e8bc1c0dfe3c2886ae42ff190bd642f1d81c3217db8b80f0703a7)
(k 7 10 0x2f2e0e111cc453386342256f10a64a9fa08c06ea34968a4951492a9f47276353c3dc84a130e34a51b39cce254fd01c25290979c38cb99c6e8c691a6c483530467f67e64bba80e06726a3882db9389c81e1f9ccf91a1b079081f9ccf8c53907450f2063a93c641a0187e0d8ffc697ce65c06e34b639a1184dee1cd0d287d03e76701))))))))
(br 70
(br 176
(k 7 11 0x1ba376ce7c65006b43900f76cca62992b099aa71bee10d2522ce34f096b47d5c1740d3a1687dc67bb01b305a02be2cdd473e33352d3c00a5948429d0082e90abc7369e34f14ef8214f8097c4b29ad4d)
(k 8 13 0x4b88400b098816a281eca020e4051c0c0b43c009fcba395d3c2390d38c24a0061fb1470a63e3aabd39424b5a538977c033382d01002728e8a0b16d11784e51c45574f0346e4a0955f7c010e514ce0027e03459f0a602ffbbc6027cb370fb448456a85ba0237c24d401eef426a4a520a52c2175096362fa98210122d2f740480812004252d1d17bf420054c211172e4bba836290901dfe34d6f))
(br 94
(br 91
(br 42
(k 7 10 0x22d0e685fba10c6ab8b6f8dc69c607c5866429686686198982717125ab7c0f2e5062d8d340681b2eea50f190ae7198b49d4f00d4c4f02c84168381d9c4806338f819e8f683313078a813114fcb6357)
(k 7 11 0x5faa1cd5a80d57e8d81b427203c6e342d17e81e21c498a0f632f505d12920440c3f18901e5eac7421dc5a680781e5fa2a03415b7356a8d04e0508b9616b38ad081aab1b390661e8b05a3f6198990c218881e2e240f01e5ebbe3903622078b634d0446d1307eb16339c84e13d11506fce1b998090fc9c60c8b872d89196e301c6fa3da1982d11d103ce454078b6357ad))
(br 101
(br 176
(k 7 9 0xa16e9bb1a1ce86b43601b2c7086d084e23bf03c0d6fb01826223e0785a0e129362de10886ea80e0b4df46b55c2d3b4330fad05a3ed0a08033e9687ef89f0356b7c074102622070f8b4d)
(br 196
(k 6 10 0x6ce3dd6b468a18d1513ae106c0d2a4e3c96c582750efa64df3eb8c3c4e81e64070f8b4d0223e3a43dc1bcc83eb5340bf2703814a9d8362c2987811ad678d47)
(br 186
(br 42
(k 7 10 0x836d2bcdf21da8856e516d3d0c540690a27a98eba37e06406cd131f57268fd8757713d4c29abe888e10e3ecee27cc82731535722d343dfac0b685ac27ace863415459a2562d2753d5c2d4d73)
(k 7 12 0x5bc2250641ac4c324e2de10d09425e71f4b41c2d007c601b493cb823cb049969d9747335421ce8436d68d1052e8d471e44737104474b0d88a6ef86209b55bec188a8264e2de109c5a3208626662d370b41c1304c1333169ba382fcab87b8735f90229f2930261b9667bd270b6877906c0cb4ec16c99726e2e5042d0f111ad162d074dad))
(k 6 11 0x27f1b68db5aae0962c168dc6813a9d6a3861b899d3c032d9683fba388fd41ef5aae0340d470b65c01cf232031f1d6ff7475ad57d115))))
(k 8 12 0x2dba651116c049ca649c0a0e08a0507dd4d02b89194c8c64f10a722a360590a0b270288d1b09c1712632bad1353a08c2c3cd7ba760643d6a0a99a2fd55b692a341b1b42ba20a9dd32099a2e2bf3122099d8d5c2fcc498d340d026326e1102b124b5f955a389923065e405a7f142b0f0702b530f33888180d6306427c189e138c89e22271208b1a7b8038fe845bcc7562648c8931bc85318c4d36ce31878880a194c856050f0703dd1f)))
(br 42
(k 7 12 0x203408dd9c69b7e3c0300ebc42fe1ab4534c3dd121843a8ad09bead8c67126338fe864069ee07b7c7f1820e6d695a07e56b4207fc9743671e029324e17879d5da40adc071756de05d8bb3259667356c69a0d44210a58d9161a0286d6a8d37c031f2948603a71e08402cfc6896b)
(br 58
(br 176
(k 7 11 0x13e59785fc2378853ca6b98792b02d882a14a59bef47f4145ccde5e1f534844410899442b9b02963568607d6a10ddcbf63fab74b0ab394d6f2f4130ac3c158184ab8069b22c4c09c58e57e535cd9c6f3b4ed2fa7d8a25f55fb7306f037d002062e1c47f40b0305b11b)
(br 196
(br 88
(k 5 7 0x9d33a1413034bc493503fddfe12113a8f992181d080d2f274840f03e3)
(br 68
(k 7 12 0xf802ca6fb17c44061384e2221db8010f8b03d4be65b9fcc797c0700d563f5e217ef63c534ed0363d562f8be5633c58bed7d5b4110185fb8cbdc48a670f89cc6c5f5013b724c0c3e85b74c32b899c00b287c0773b8b7d84338c5a8a6701110bc09c44752c86a4e8493e3010434902e5965126b6e0bfa16517b8914354984926734083d9cdf430315)
(k 7 11 0x991337abe045c5bd41cd00197ecc8219933d5c096a0fc6640c859fb06eac3e2c4101202219905f160dc787efd099a0bd04e60bf43c9fb337a39dd2478a401e101879081e5fbfc64083ce6044840535410126b3210afc2b05fa4316290fdf0f7)))
(br 186
(k 8 11 0x410e74316570dc941fb3ad2c5704d35cc10c244a0250ce4251cc58a82f12fa68e4d75bd0b9f7afc9324b01b4d128ca256fded1fb22dcc048845e5a0925e06049344d12d09085e6a561c4018a849c80d8ef81f25758ae29af0b7ded3130062e490a6ec13249384e030270a32b706284afde0fe8208f9386ab706722a265be433864845e3ba6494134d271dd3376960563217018be9a261765a1e4b57d3417578773bd)
(k 7 12 0x671177ce6018d2931a40c039bb16d000abd62a203712f1c4bf2b103c0d9c49db886068b1e3389fa391f016b3a0e28866d0d8197ab96e1901ac4119a83e0f038f1b4c51c8070a058f7725))))
(br 176
(k 6 10 0xd45e148949aba2b8689a251a8bc250d09a5ebbc6328e2451b115844a17ab81b4537a93c20a787ba68e6150bc6c21179685e4d0e4544d1b4fe3b100f5717535dc752e85e1a6f39ab)
(br 196
(k 7 10 0x410dc787487c7c7b9620783fe3f90ddac787b8e617a0842ed991325a169f8802218bb10867f23b8dc7f19c64ca692829bd06c0d20803a60927fd774b1b8fa1006bb86e3c84018781b2a24c3c1a1203c6d6428440881a114965a2822e25e0650515d591ee258fa10243dcd40ad888f8f700f712fd3a1034e209e30139)
(k 7 11 0x51402a887181433680108b8c7978bee0843c0d5c2bc79620b5fd63ce4940047ddbe420899749c14bba66ecd713c4c25296d1aeae4d1344dcc251520c524b398543904c96294d0f71ac15396fd7f104621179684d2110cbd3c389781b096b0b4369a021681b4d0106dbf41b36a388a03406ec2b430845eae25157f1b189))))))))
(br 178
(br 58
(br 86
(br 102
(br 190
(k 6 11 0x9c2e46008981ea0bac8d7770f1356a498d6dce50c3f1274bfe20c7c4fc4e49b02bb8960d70fd09c91c55dd7e4178bb9b402b68b22a3e3de3205c050bf78f8849ef770140f5172f31b)
(br 174
(k 6 9 0x621d04c9c49cc892a5124643a3e1b010862a0c83d74c3147d26643aa48d9a83f11506c056d2f3106b7478c8f886d1fd7b59)
(k 8 12 0x1a936641923664541c9c24697dcc826322a2395535642dd945e09709585bc98ea6514aa1ea0087a47bb87a72321e99465471d08a2a4d991f10a218b9182e0bc6524550335124262484e04446c0be8467470b2e2e7d30f4e485058dcf81f06492ee1b6701a8fdad09429b33020d6d41921432722a0d67f435e519f4c85396d2740b990d50a727a428d817a593e2fbfda10026a853f54d0f8b)))
(br 84
(k 8 11 0x17af05dbc0bb78023f71fb1b007f9fbc79bc8f6d49771b45f3f0123a920447c5cbcc0faa42101768fdb190a074864c67036261d2123c24cc0747c2f3309126131919c0c844cc995808630d99cac1303c7c844417998132606ccc1f623c4c7c64226eea13a643e1b03ec098c80c7c8455074fcc6490901f61f21064658985e06ce560785e3a1b09a90b2120e8f81b090aa464f51f1fd06c1f604dd28d011f19374b)
(br 48
(k 8 11 0x65056ce020e86c350926bde11e1092021319371ce0219c05944f8081b014eb2d181811650b2fe16404dc9f164dd94164dd971464249bb395206dd403210116419338088cdc3c2c1a87487523383cdce07626d49d04e3a6bc26e74b9cdee07544fa0e988781b98a4b3808480ec4da89359049091d35e130c2c98898c8169f30cac1304cdc12ce1d67c42090f36c11a58627f756511a129f891d011124bdb06b12b577a901e135ff0da3205d2426361d89111f)
(br 54
(k 8 12 0x12158331b090ac447c1984819132b13e56229d6506d0205ea8de90631a1f3867281b8d6570c08e51f6b2b10c3a0c874f45f6d01692171b0f436eb3e00cea46a5d083a0a692621d4b3a9e82ff0b198d848091a258198f1750fb0331a16119287b258e864619c2464a0950c01098c87c8ad083a01f424bc24492c1305928cb69ce0e83e63190109263192b02a5e6ea04c04132b4b00bce2b253d0241709202131f0162b49098912426960cd242607e44c64330ef08921311751b37)
(k 7 9 0xd11c8722597db68058f0bcc6e727a1de241b979ba866963604aff26e7380293199b8d17703e3a236cace04a221d43ec4a326e7202a943251a24964795495b4479c9e80a8f12cbcc4b1f11b0fa1)))))
(br 126
(br 80
(k 8 15 0x1b4b05c5887828031714b6225052f3438432f33d034068388475bc428993e33037b03a0e00c5d9ba617f8e39a42e9bba582e2580aef6200c5c03ba829798d9481e0106f8401178c89a2be98ce1f02c3c6cac05b743c9b3e25934028cb69ba2fdd310a0d8903644e41f1126ea4b2f30168a49a685e0b2fdb11b078b014056d15d2c6def24c1349838651d0924c7b3e7200c5c4a0bc49bc018b80605b17b03a9a96ee0147fc056105c17b10ffa580152c48093f54b771b8f07e090fc3f1d1880c993e06ec4d409330355)
(br 88
(k 7 12 0x13124261a158c809448e8121a192704c39057bc110443cdae337743026563203309db1f701b7f124e11444115f9b826ec7e4388683a7501b38439a19cac1d33839966721d30be4de33958425a95c58121501e0cc7b6d081d8f4dcd770aace03a22ce6e1a90c1a12725e1243403190b)
(br 84
(k 8 11 0x61130f89391310ac6d9f030bc939f6d8db220cc0cea25aa825e6bb812731eca13bbc72474782f34b7d891d1de398f318398f44802051cd89e8060f8c7ac512da338ea3e2db20d361787d8addd2c64630ea5e67a32c125e600c1362eeda03e53ec09db075e9179bcc3c2f2b774b431ae2ab08488f1205ccb623e20293e8e8f0151e1220d1e9217897707a3e203d47fcde3d2f300b025f9c8d895419979923628eea1d7a4218d6f833979938665f1617987fc17778f4b1b)
(br 94
(k 7 11 0x1f2fd7780f0747c0617c84d8847cd4b770ee328f8d88553f9a3258d9120280af66324c22ee890ce52550ce56ee961eeae1143c190e8f8c6a3ef1122a016c47c42f94b1b8d114620790a0e060900652bfe0cc52e26582516240ee581c1203e8d0812895739)
(k 7 12 0xe8480250ddc3623ba9843d14cd34546360ff68c13b6ca0323e1fe87ece21e49350c406651b88a3f26114c4459c1d02806aa0447cbc0339c7c08f3b0855112f7108602031543f26122192636750090fc98d67d45f312498d45f3ba01f741e35007af6e83e7d45f222c28a2e46a11e71d5ba0c41f260188b0aa86e2f91362f9dd61456739)))))
(br 102
(br 176
(k 7 13 0x19c67aff046ce4a01d9c328e8647c039659ca20a474323e6a189841f37a68f404510f88b02f0f8b193f9bd03bdade3a4338fc9783e43515c48c8e544f693ed0c542b8e9da86f742008dc37048e97a0f25e7a3f6008cfd233978a8c80113436fd390040fe8b91936052689b0f291d03e49b41a58c8723df6ac51e258eb87b4fb754377)
(br 186
(k 7 11 0x3caf16ee1b214e411948ac3c8c8ee36063e0581ab20ce225211938ac5cbc2907917492b350ac034ec5833f69dd324f4e3bb35464a15b34818b4d2103e1b8119c2f712522d340917e02351f90ca670480f48171aa75c4376700d5101092f396fd)
(k 7 13 0x1e03c0f8b1b8d19c00d78afb802d788da65949b0043c3e0062e0501af1014571e3020d5943e03a0212716fb02f4935b7074441d033f11143700e059c810797e99c91617d947449809026fb70f48e15bc093cc83a992fd1be8b9911fbe05e062c6d2d3406c083e4990b034bc4e8e89d210d1f925)))
(br 94
(br 91
(k 6 10 0x1d6343dc28d084cb53581bde37d9c88d1c8a92c6c5e241d0f81ef1a39630062e2706eea89d1046130730c1e22c6ae1492c07c449c373314c481b87b8238a3a0f08507cb39634d)
(k 8 13 0x165702c220fc82d5c1c0291836520706c1a24c6c1c7f413a4c0d3389318c91241bb813891b11066790b005b187a987429388d88823058783818f8370448d291f470a4ea9a12861b3bac68111f1ba384e9b420223e8e0644e2ff2b0dc031f295707c228b00632529a0abb4292bbd81e67069d4271d77006ae01a5869271d00696098aba8d8038c93ccd0c482a83abe880768ab81e1d4d01edf4d536321))
(k 7 10 0x1d8853b1471282fa6d0b446581a7f3023f8131b2cb3c193808ba8d834050049a3ee1659c1b064e04dd8fc8ea6b3ff4b7804808dd2c5514d883537250656115185ec1f883dd84a14db19f63)))))
(br 50
(br 86
(br 124
(k 7 13 0x3edc256368f40b3a8dcb9d28d0903ec02a3e342534040b24c6a1ada8160baa8144d02ed4047f435b70f1aaae4d0b32635b50945773c685fe4ef49964bc697aa7a81e93158d6d424cfc842ca49af08fe85d934e8c92617fa5c319359002926b6f02006342b1ada8314d9084d49351fd0d6dc244e82e371a1a8f6d42308d3a423557953b)
(br 103
(k 7 12 0xe2d31e853750fd8d8371a0ddd2bf8d0164bba8ca0ddd53fc46371a5f6008dccb43b61e9b4126b2d6daee0f41f23e2018fd819778f02e3f2434b0070a0b02dc205b2dab58567080c68d9d828cb848ece93a40bbfdb079d080b93d2c2c32858ee34bed1cbd479542484c656efee1464f1a0043ecbc0c590446e36761520a3fa54db8332f03094d)
(br 75
(br 180
(k 7 10 0x6f0de7f63e27603fd240c8e87628a442c5fb624278045c0588cec124f0a2168a92961a92e4619844bc228b8551797016a421048bc0497118d4ec2c0c0462e031f93885303351f10022e03e57fd12323f61a817a2571575)
(k 8 14 0x57704a9fb6029236a9526c444f4add9a60881ea92ee0953c00a88bfc276c7f7a4699d9189b7715f4cbc2b98e24a94b135d45731aa45731aa4fdf4c099b84437bb06a9295088921888dd8923fbd234493365e009267646ee2541f212f4a78276d0c2f11dfdd962b8589d3b2380aae49ba4572f3f7d312c036d03e51e4480db43d40ffa58014924dc5b564092168e7ea15cdc023ba11577196e912a786e0b97db1902d3a631a8150f9010ae2a027a4010b47a953))
(br 159
(k 7 15 0x1960989003d20c9789c1fd13a1802462b9357dc5591013d22f6577002ea1090a430284d4a9801370040d964886b761aa486e02761a848d83287d8251c1b87d93a03094d1344d59085951bc7c8423d11f08d9de292e0aeea1f625370b29d89122aeee044ea6ff8951a446cef4ce92343ec332532d3a32fa5944a9e1b8031a1544f5011fd4af481283dca23fa6e012709db)
(k 8 12 0x588a39960b04d495202c5c45944905824dc2793a1f6060184a6817131646a9217c8937e6f033b0470db9caee90021f796ca9e04d94220970cdc0fb6591a3fa2372c3e42487db2c064e498442c04ac01e184403012753c4907d894dc2395f94ca124ddbc4e91d23f20dc69fe9fa85cb9c21785894dd2776c0b47970560da7ed8370b07da3b2819b28bd3a1f69a0bc2f2f56987a84997ac09ada6b2018851f9131b3bc519)))))
(br 94
(k 7 12 0x11a6b32934390ac1742760683ccd609fb5169a1d516294d0f71ac1d4d4c827d9db59346c4711c371a14a687bc49424d29b1b44846519405bb9960b53192349a378a114cb1a6b0d0243f2e903ec129a32d4c00a8a0616371a02eec5ea37de5955ac3c136e4061f60ccdf2c1b0fc9124ee90939a91962a55509ac028ac6889391d21e1b9cd09d87619c498d16554d2f)
(br 70
(k 7 10 0x3f297048855d8c8f149467512d1e1342024d4090150b182b7f73142293cb862421f60743148a3926aa3f213529a034ac1d0903a12aa8b00d1632c1342961363dd5bdac044dcd44206e6a21a1630dca1dbd125)
(br 102
(k 8 12 0xe835dc4b1b6b07411e0435b770c7bcc8178f03e3dc6d341c5951eed3010942581329a85609045140d08b8979c80b75024566a048940ebb85636d62c83ada6f4c8968f71b4d2102e0b93add14248b9582e1d4f2f0241aa781101712f0b202ca1aa14521ca7928273503a360db282405adbf624284855c12a5f64204874710fa157126b2571641eb429aee158ca06848080f7907424d4710258405009e8ca8f70641a4d9741a19b38f51c4791904c372c3d13e3dc0dd301a12f3963)
(k 6 7 0x841b2b27036560d90c68ea429d43ec0f1c86d84bc65826ee058d9086589868641f11b2b6b)))))
(br 86
(br 102
(br 52
(k 7 11 0x76b78188ebbbd8311f4b07d3a8e1bc2393d652ddd329a0647c0f54e9fb84507c81fd2231f4e81ea9d3f73908d3a76af9cc9e822118447e4864285fe16b217a90a0fc505ff020f0b030460797a48460b03351b)
(br 68
(k 8 13 0x231540219e90d4bc11e589b5f7045fd4bc15f28fea9ea008c847a604193fa83211e937164be07aa74f4030d6246c10efcf6063100adabe63d9b6251c593b51e44d7e9e9f888621b9dbeca50d9363143e106c0543b710289e50b3269d65004b25ea322b3e1ac598f2fb69127a16eb29d6d1d4bf03215da8f891b3f70d4351b39c64851a8782fbf287f50c2fc062464dc54fd46f3d83e164be6aa5f0101e068a2143e2db4370660ca58106596078dd037f5e1a97ccc61ea9d3d20481594ea385fe43007ce47351bd3)
(k 7 12 0x5e998102c0bcb0d47ea5e1f420cb1787d81b675f76fd810427ea1e9a275b47ea0cedbd2319f88166702d12310f15a110a7f96d1ee980a891e82ff0b59026111f9218b8dcf81f00ebfdb49d3d0313f028260f54e87c643ff42175bf47ea9aee0188423171b6b0b27f717fb96fc33f0f4842e98147)))
(br 126
(k 8 14 0x96152a87c81f3e13043d2339388111076267c044708a0acfc928137012708a265e0727a662e8dc09844f4e74701270641b1104d76edfddd42e809165e014aa1e2ab288f133e0672b0127174bc0f3286b133efee1ee7e8c0c5d73817464bd3f1e6895c053d0e404541d01aab29d2d12bcb8e9156d5740098a267c3f2c892395489004b55d812728c1d0cc485dbb651f90bb6bd20e4f4360c86a37068104d1e22b451e267c7c93004de670d8ca2f194911c650d43c6c2f190cc022f670311c19d78822931f9b55d0b)
(br 111
(br 48
(k 6 9 0x321e1605afaa741cb6872079c59d5fdc0c87fd541575064bf0f339887df08ce029d54c07e5352c7a27ce5b4130fd245464177a53f125a94c9f39651d1f)
(k 7 13 0xf6ea1889f0696518057505df9c39613dd497422a4e85410ebc5c3a5e61256e2a0fe3223153fb750552cf40c87483490062ef60b979c48a16b4b6d0660fb751740b8995e5856067481d89cb01e22317028c6a325c59540c132272c4b1558c0a065ea7e607346064be5aca740dc62ea25f6ed8cb271187e53f02092cea69903e4ee63198313e1acff5749fa3db1c8565db5891f4d))
(k 8 13 0xdee06e10f42a8b8ded803c3158842286c0c2d5c0370805b14aa2e37b602c3d0205c29027faaf2e0d8923f10789e83fd1f9064c419249aa38650f92847e5d20b571f27c21188899f030fb1543901d8bc52aed9f989e538fc83f2ea0e9a9760cc3f22e4e06360070a967515abe58792e87c8ba4187caec7e5d29f1f4d4e8098d4676c47e102e8fc888b82ac60bc742f4935186321190849c335310fb04446350363fa17f8cac8581d8925802d29184c42351fd06a1e24d646a8fc205f5993c32e831c4cf866591f913191f37))))
(br 70
(br 176
(k 7 9 0x1023ea31d4967ee5a8294bcd77032e6d48aa981187ba7d80633b7ed98189c8024b77b38b072531fb01ee0296aa9a07ca44b12ecd345700766ea0fb80f94fb834b0f74f02a9ee0840203b312e1f11404fddec6515619f)
(k 8 12 0xca298f8673d8181467668cf46a61559c8a729ee10986078aa3e062a83cc59c8b0ce01910f707c1fbf12fb9ca2b08963682aa632a5e68ca1fa3a70cc07b6d84c42709c4dd408a2e032613998181e751143ec7b618b07a117509c0e3dfccb2fb803220195594bb07caff802228673d01275dba8ca3ab94052dac0fc819474e25852ead63f80310ba916294b4d0f70a42bcb1d4be8b4d043961fa7a16f))
(br 94
(br 126
(k 6 9 0xaa15e899aa6148bcdde7789011670f74b15c228143cbec051b112a36722948fe6703fca0545478d22496556b)
(br 176
(k 7 12 0x4d018f81d07c9ed5c9a0b87624bc073441f60ee580e065e3d92d0206876247cfdca103f22f0f4f822d087e69499607db2c8417878184f19338346e06c0842068453c3c7d5c07c3cae1eeed03e6f1d0231d450f8b4d770963e04cc43e4233a04230f03034518a94c6896a34d53)
(br 196
(k 7 10 0x4d116343a07b8799c670a499071fd0890a11684a61e1648c76ce1d031f0ed22050078b4d01ad646b3948b9160686b756729592f007a38069a1ee66936862c3aa380fb383b96ea520e87617fa58d806a7431ad121)
(br 186
(k 8 12 0x4d778ce1908c75dc46a783f61d8a80e96ea36199863309c8c336fb0662923b51fd0ac4e03c99d20b3319052ee09c4c6c4b0dc68369a221885c771d07d0b4fbb8c8af3f9b45ca201c4cfa3a36063e0754405a78640d4293ac81e0d00c22ce3306e337519da50a4e2ba78b978450fa382f0f4d007ca01ba86729270261a560683e6e9eae01a52f609d0d297b09c574f4b3f71d42a0dc9c7fc5f327da58dc684f0e89aeaee279d43ab59d8fa9a361883e9e2b13ab8f60ec542f14b1b8da109d99e71593c8b47d121)
(k 3 4 0x1b8f823377557)))))
(br 102
(br 176
(k 7 12 0x2257cc9f666d987fa45ed19c1e9e205bf433d9cfc58230f054f60c818f8ce2b3d8f667610468db34d274f40433df83fd20fcf9a82287e049b0f269bc769f89ed9831b327d8fe4ed3d7b32dd206e321f60d4d97801118dd02ce00b286e5f1a19c64c219e94452b817f115a139)
(k 7 11 0x1ff1fc8031f16d0354b5fe0283a521f835d5e502c5bb86a21258d89fa358025e22ff8d2051b169a3381a8a8d0458108dafb5fc41ba059ce13846efe28a2a01a143a80b385e8ba6721a82b35e511e3fe1d4852c6c05e2e15dc2f3259ad1a279bc96258dc5a68190880c7c04f1781c51106979d213d24bcd4e451b39170a0d86ace374f0ce258dba86a03856b6fd89))
(k 7 11 0x5f8c5559c1aa4c5ec28a728157e028784bddc083dd40749efc0fc52287d801bf0793e8ac21c902fee40b94738a46a28fbf8076701a0e3e2db10a420649caf4c4290827890581b2f9fb0be441c65898161e567ea2587f1b1f13dc6849899f6b)))))))
(br 186
(br 50
(br 94
(br 91
(k 7 11 0x82221d8696a3903437da0445cb6391522d34cf04dce4d0543d6ea4ccc70434d03f67a72c618d0c6fb41d8b87aa21d90c6c54229c4ee2cb41d9e83f6361f98343dcf16c191fb1bed076728d044723b751501621389dc593839114f)
(br 86
(k 6 10 0x25cca82186fa493737db743c0ac2e8207898758c62b2a5c6b0f1ba9006a601965dc1bbbe7812165952f8a0f0b6ee1f2368e1f46e0fb6301e52ea078a456060d91c6e29094d)
(br 126
(k 7 10 0x1cea801e18b86b26b98e56ca42da98e51c034861272064fbda025351ddf3c1c87d8579632c844c0c98876e45114a8407507b534258c29999640679c9cb9018c612663a0980c5ced01e56030a42e3e40fd3e4923f61f603f2c137e6f5b1b)
(k 8 14 0x596c3a4d4e91a6b32934a4110e2370a0b3b1ac170dc684a1ce29711b8d0514f7730db59d8360d9387d1b2d0931b118b02ce187be94a682d4dc704f0f13c362c590bfc3c1b370a214bab98e63676d604d8623370464a4f0d13a82278789e6e0ac949e1aa613ec46c1335b9e381b131380f792d0b43316a39b8a613e7b49636229b422fcbf97470412d4e82d3708d0836af56f147c708f2e958d0b42d3703c440f06c462c529a1ee0ea0b07fb3fa5b1d04ea6774111066ea25370c4a1250dc7d121))))
(br 86
(br 202
(br 180
(br 200
(k 8 13 0x1443e8b82633da7304c3f0c80cc8521127b849351ff15051af12f104446e2349a82e3b45c0667642903d40ff592da493ee018e8cbb8015b0462908adb48021163a48010887d81fe5e2e3195338e2e1a5447114ad8e22f14cec83551006647fc018ebbbfe8b6008b814e5cfa804648ff16c3fd253dc430c8018fb8ba896fb4fdc08a78115b0746413498ff124c50cbb82fb29f2bf20d435594907e3fe8fbec83efda2e6e9be422015baf5)
(k 7 9 0x10c320b9043faa234ad8010fb96c5c492d8c8fd9b4031be43a1260c5c6f909c4da5441fd191ff002a208884168e808022ab600f839f7510d4359f7590ea48035b288a33ee27f8b6bf28e586a01031d1977))
(br 164
(k 7 13 0x1da6d1dada8e02cdd5c07ecfd534577b0b63ec3dc0fe96804c0a38bedb4b52d4ed5c178808fcc37d83ded48e5a035593b04da8192f51f9802b27ea3f604e127eada9a03a76ae0d46e11a124c1ea00ac812da7ea9a7e204c1e3b57064bada174bb411f904441199f7002325d031042537addc0fdced5c13a4e7601ed3d99)
(k 7 10 0x3ba8899170445237510a4e6148a8c822249b8a6843d41d4c8921d730a429730f51241d27151dce6b60a83a209f8a283b3500bf9819908e9ba8f0809cc8123bce24d4514412b03a65193714ab81753ed0c011d4b075ec57d302a3224ed49337a6ae84d011d770934d019959)))
(br 190
(k 8 13 0x62522c808015907a8db3b898a8c84215849ab91939d8dd040b27ea029a2c924b652155d0ae0115990fa83150262a3fe238fa0ba660c57642187fc7ece69ee378b20aa4905d4b55f89efba368567dd6ddc6c0a83d4152f119208798f11f75c2b130011fb13193117b164f2a4540565ddb1dc6856ae2a07b0cba9e5f62b803165e8a93c7ec5d8c3d134aed3002bbb60db3e2762d53405de2c5d1ef4c159743ec4109db104ba197747cf)
(br 226
(k 8 12 0x4e7b5709cde7b47004277f709c0302004dfe336e2a0b35e4e370091800ad9f926995909c2b07889c54660c138bc41ea5613e283c04c9c1107aad8c96574a40c52cf68e14d1c5437075648c4700147534c8ac181e535a0571cae006ba529bc60323f54771808198f16b88c7a5a104eb0647888ebaad127b47e27a4f9e0089a263994ca41d3d25c9dc50b452821e20a504cf0bae833130ce0c333d1dbb63)
(k 7 13 0x9929b3c07527b4a67712ceeb212f64490bf683b2988a6455f4158135e25e22ff130eca46c751dca60dcdf2a2910f194cf581b0a836de3a2009584915095bc56a6e14837da7607b8367ea9a3f6459528d150419f13b2973))))
(br 78
(br 202
(br 164
(k 7 9 0xac15914dc45389d81cb89d8186eb25e4b8e21c97872ca762640bd1712b0107ba2058d25f86ab91cde213ed0caf12d4d0f715c570ff017a2e210c3fc1686d1d3f12fde34d03baf1431280f1d71a17721)
(br 180
(k 8 12 0x16c1fd0c85cb6e3b209f2b69f63f613e544015b16c0c8e96d3dcbf3b2e61a45c9d008e43b0086ad8ff8098bc4d91f71734a880f1fb3e8c81fe695b021690cad86e09868b81acb8bd24cb0bd24062e5be31ffed1c4034f07fcbc410808dc153b0ff0594f9830bc3fd2419a78b61fe7e16c7fc390aa7c8061f91788d53c95328bc3fc65dc16cfdd3ec17885e31e22e4fb8dc67b4329a886b909c2eb2192f002191fad92637068045c843fc1db88032b350b45642d21940449a18bfc8403354f4b)
(k 8 12 0x59d845970ae1ee566a06e82111a80d440d7386e660543d4ac641ba2ac9781d0f5114bf576886809869e81a2fb3f7d311da2194cc2c8fd9516843f25a6bb8b61b8354427158cb9908b60847dc52cb9788c8b6495101aa2158bc6784035be5c4d2f59011ec69308e7b234a68eb991cac84e3ac9db436e585e76e6323a2c8e67207f4bcfa17acbd8b2d20440c029e2e1781fe1e0d0696d2fd31c846108685a0d01735b87)))
(br 214
(k 8 12 0x887a3f01019e44117c80c037d30c2d2990804067a548840226623a4842117279512f2d05e5ad5011d13410a6c585426c5855cc7685484792d27f184fbb05907545c5316826430030b11b7be8232f127c8af433787f93ddc019e50c07fa189e1e226c62e4b8a6118b40396032107de33f701fe865ff77319d8e8d8762b119f41364c3a4235cb4ef8c5498cae2c1690a380ff470b4574215daea9c67299cf)
(br 226
(br 46
(k 6 9 0xf66318c4f2e4c9286313cb8943b002c32e1092bffea84219379ec3b90e785e0685f76662d63ed04597032a643065db18a83330c5c255b874f)
(k 8 12 0xac442b3b13cca2b3513c5a31504cb0d2b02d410de37f08e86bb81a2b27a9929092e2b1ac2d3c9be5c3906b28726b2b016fd01a423513c563518486549d09e3fe2b3c808468735104865c3dc30ca882470828b6a561051cb93997a90ec54808b403684cc5a4a50bb47729a3a6908069424e2d21106e62c9167976c7da318a978b9258c87527cf3184886ab9348e4ce798c4ccf3d2659e5b872bad))
(k 8 12 0x2bc825307ec6d1675a399e0f10b60bd10103c825fad968ed9407a83423109b998b4947b298e22d8b6a26616d44064e019681db88662636de369dca7d7da11943a61b0e236eb18dce7c62c00a998c61378d88c7a2a5e0d8de8e3186c01859944afa2a3184ecf31899327a4c851693a8db780d774cf5f6877410875b28b49d46d320ca67ac630ab9cf89d631f68010b0195c4a2a47532b))))
(br 102
(br 91
(k 8 14 0x22b0ea86cd45114d21feb9c278c35a107532319681452f8e3d6237da0b48481458b0d53c0061fe6907e424b434908a212560356ab76f91047e43cc78ea293c3dc4507c80ff3aa29c4450f9d301a8a0196892575b42018b679b700d5b45270f28a2884892e25a4fe357114b647e78354f04406bc9686a9f1eb76588351ff8f0441935770b25a0693e78352b22baa489e27b2808e686a2822e3960896438864d41b0c8896b853a0486809c8564eb8c492d13b4256e2034e50e47bab8c0b95b1a283a874f25)
(br 111
(k 7 11 0x1261f2b21443cb4b11b04fe913c3cb40f04ac84b075de3c630f9074c762361ee1ccb404bbe7832170261d160cf6849b8892131e964f1be3126718360196c79a6848b22d0b71f21fac97e0db896b7eb29c81bc53885d1f908d3fd0d168e83f20d8eb8ca81a3911e730e0b56cb1511b0907fa126fdc4ea361c9581e969c91f21c968db281ae7096fd6b)
(br 101
(k 8 12 0x3a01a843d4b203de4b42ccc83c0f9dd2641ed25ea0e8462e1693d8c03c4cac4eeb2603cca260e2066a9309006e727237d03c1687b9c65c4e9587417f958fc81e068a1e4473215a08f216c987a697a0eaf7841f22d9d43aafcaf63d6222b374c3dc9313c5a3a0fe39557275c62feb48731abe98a1cf0ad8ddc94b11dc2d8c944eae60e93e44b3bbe8dc78361f21463da6024b404c793e78588ea7c83fe4b05fb41f931475dc1f2b17d1be36b)
(k 7 11 0x2715822089488c0cad85e1c1963bd1cc71cf1ddda36174446f90be302c5d8508bac791e4f02caec43901be32d6b1acac1265c1b06f8e55ac8c031bf58a1c8e2b107cb5d09686b792b6501d2d9501da12dbf1053216cac9e1e9a125321b479a68077e16b29c83667a1cb4492b6b0935))))
(k 7 10 0xac4d06eafee6100089bab98025e2ecbf18b94b8878ec41980d1672188363e89d057aea4207d95861b1a090643209c90624b7ac46c588da384d68009bf14840095bf88ee1bb10014d32908723aac46c241b1362c1b292bad6b)))))
(br 102
(br 34
(br 86
(k 8 11 0x520c8a82a831487a932b20ead46dd304c1e099939af8523d052821dbb126821e2c61e80f51926566f42fcbd85b730fd5f2646d77cf023d94b04692ee34d442357aa58130fea88d2b67efda371e148a22a149bc2ab23689208d6c84022a249bc4910804e61fa5a0a8414c8a87eacaf875afa75b73c104b63f547150b62d8fd9b4fdc4303fcdab63493f06a22bda0af383511ff07fb09a898a868e11c68a87e8bfe15771bef)
(k 7 14 0x671289c63450b01d2327850449fc50795831b96059c508ac3c0749efc255c85253503387ab81e06145719925cda105a090dd9c090633ea2d4f5126262372a1413c202c3c0d155c47007414561c70f721047450f701))
(br 226
(br 176
(k 6 8 0x188262e1a88483752d45609db8ba0813310f45c39899060089988e62e1e21d42f063d0f9190f41ee08bedc590f41c04852f8b20701bb1d)
(br 182
(k 7 11 0x120d138272d0383404733792627e108908f610535bd640d4ce216942938c86f21008420124e7cf964401c2872478b781f9e9cbd8e56b83b9c88416f59172142100c882b65428c9324e8c90a7e961a50b0242878414d096f0e5b2297b5b)
(k 8 13 0x4f84d81078591f17e68e5141cc722a4b192910a9a9f022268307c5f6e035663d140980c65220722a32910f5265067e56055848e03326969a0560ce40400d3464a43dc1906e322a1f89615191f265060c9487a826098a802231d05665670421446969a15148ac49cc83467370342405bf42d9260c991301ff5ee6398a4133f9bae0dbc078f780d507842306de09b99f88922d8c8262a24b78920667cdae3a7bda16e64691a47dae7a4c801273f2d83a92da34b99798a50e87b8823f37cc8d2e60b6229301397b5f)))
(br 258
(br 176
(k 6 11 0x831e9c8fd9cc09b9dd83d1fb39c8811188743dc1fb0a80fd969e8567c14444bc6a82bb3915d462b8b4e4149ce6b9d88d73c84d0441ac8c81fb393be78131510d3ec13730862a1f77170f9)
(k 8 13 0x3957264721c8b9e8217ded15cf607f537643ebb95faceb3d8f0a177c123cb27d7127ce62c2104b82d72647c5c3f3e87a8ef1f8b966dc428b8c1ef0f8e5440890be8c1d9598f450fc865b07a84c6a214640c0d124d50a2e5626457cf9bfe808a6bba663fac0f700fe90918236735771ca68fd9391e47f58391f8c2d31ca4c781ee390f97b23cf4e6be4c9cc04a152c0fba896d0a334b58fb207b95fadcc07b87fd5c611487fce5ee3c0fd15d0a091c83ff421cb7ebd8031fac282da6c78485f668ff94ad7d9a173ef87))
(k 6 8 0x5e1c4fd42fa163cf803711b8e738e2a0897349f308524b460bce7c2a47012191d505dc9f730f934caf730a223a18a87e9dc0fdcfefc1))))
(br 86
(br 132
(br 180
(k 6 10 0x27c5d9415a3808216db28072c11cac42ca4f91c041118632920c899bba9da773fc805d267f0c443192d3ec37a3c5cb7da264f91c04494f8ad42475f90027d51531f)
(k 8 15 0x6e1b88428d787d4c3c0f80d0b3e1472c04cbc4650f5bd7f707883e7203d59714acc3328911301879083549186b2266e320ac043711805f41396c3e2a1b8bc6a4030dd2c37150f51900206a21b837131500d0d659c591886a59491240f011ed667c04c7c04ac1914c826242be3c83e2444c9f031901e22b28898659f036702f1d70deec5f3861091a09880a878a446486002e63206ea106f4720821e24315ef00cce410bc4a2a743731763))
(br 111
(br 180
(br 190
(k 5 6 0x18c633f172d88d064e454770ce0f1575475f5)
(br 202
(k 6 9 0x5b19064d5171ff03fc1d3f03fc65dc1727c8a2730aea87e8be60ff76816923f0d4652c0cbb8921927ca5a683e0902c37170dc659c0fcf81642090f47)
(k 8 11 0xbc576d731819ed31b1d7d41928a989824dfca898c2bcd47b40dd47b71d7d45153830dc2e8ff05fe8eb22c8166efa198981d7d536f0bf2fae61788a22a27f8465e21d398558ced01fd8351218abb82e2d9f81fd83510fd06e560584809e705cf863368dcac05e9cfe385b1fa8a8830b04f6809157704c861fa8faa0c9b2157d02afa13513545b0ef68a23ead8aed934330bfc2da20789b4fdc3ead82ff7d51154753ef)))
(br 176
(k 6 11 0x1c8510f0ac099f390dc131bb619e35a38e2f401c09443c3a07426d40f9076f4e76c5314c7ec1dbdc73d02e1e1cc1f2bf22fde8c8732d2c8e816874257c3dc53dd4d)
(k 7 13 0x17a7ebb670aa7442b549c80dc663f1db67a164337a0fd6f62d3400f9373f2b151e93e3a06e325902ea4bed9c164fdc3fe3d9f0868a5921126e943090f4700976c688673aa2d91bc2a60b649818306462277a0f9053199f03c09ded1832725f6da0a8b43a0f93d27c931f92634e1d127c2d51b44bedb42d0ea3cf71c399fa821730f71246fd1f1b564fc42d1f8a68f49eb4d5f)))
(br 105
(k 8 13 0x7e863c2462c86c4c490b8d551750b23a1647e5073c1327450362e1aa1f1b17188986a288da481388cbec549a779bd1c19288d8465121b18e998098b8d817b0c5c4c6417412b0931ae789ac612036126a920948204a1e781e4d63232d01e46c308c129201226621d08cb413e710c3adab2384b2310bc94748d2ca482d2c97db682d2105a431e7b8e24849091d1c2ea098323a3e127c23a12420b5231f048e81f131921aca381f2103a12248f9a809bd594d5f)
(br 135
(k 1 1 0x65)
(br 126
(k 7 13 0xbc01ba10f0fb0f8fedf0c173e09444065c23a6786114c60b96c6ccc4e26420446c33b5a4c208b96c626619d96144c07c83edfe07d3fc4b46260886f14178993417656716cc513189342f91f16d95070cac7f90cc4c0ab1849350d51d141b3199878413d0d91c7c31af4fd4166f5d63c1b474d09)
(k 7 10 0x65b3e019589f27dfdc0c0d8185a38561140cf215e184c16e9b6ca67a8e3e0d403330f5acac793498a45496780b6f74cf58e7c2d1acce1687818417f72183e17969ebc845af1b43d44c871c4107c3d1e429685e4e1948a061acb437961f2b0cc620ce665e16c3d140c07a284c3ec131f214d))))))
(br 94
(br 91
(k 7 11 0xd07d8e108680c898b924dc76e7836ed0aadd49980e3763aa41bb1819072bc3de8a24310c7b9e04a15170ebf25a08839cf20c2be0c657fcde37da038229b1614c4cea2a4e288720997e46c671c8837ac62e0997e417cb88e61d6c0d1ac0d1cd08d6aebea537529)
(br 101
(k 8 12 0x10a269d0c4440ce785c621a2d8c40f110435b1b0d1513d4320edc80f5c71d5348716c4c7c44065e4478e27a8655c3407c8982e312337331c23ab906c19d6e1de432dc43ee444090d2e4dc3e90cd58757043418135e383968b9332e44409638689a0e5e89a5e61fb01c9da50466e072f97703f6af339e1e845160f6f5320896d4d1e1c3ad28077d21888692f30beadfda53131b2718c0df29c4cd0263211730db18b9221329988070d9221e09c7d9c4c2cb38169f0f037529)
(br 126
(k 7 11 0xbf211dedaa7597df78fa0e864fa434715f55dc15cf6bf250afaf694213abea9c9d614817c8fdabea8da5f7de1eca4e415dfff540687c16b6172973870a4399f883aee1c9ddd609b9cf882fd1514f785739edd5630e439359982635ad9587ee77099489a0b74a2e1905622a54f97107eed130909c875b294262f0abf25188aa139d51b)
(k 7 11 0x19c3d3e5729650ac0493ab8160d8894838111501e6b071bab8098c9ba384118d9dcc131b290449a470c6f252064de641fd418a5dc2161c645bddb1b9de803a673c1116fb46dc413864de157e41d0d89f158124f8a0f0714c05bc8c867111b29031f))))
(br 78
(br 176
(br 226
(k 6 9 0x1cc1e909c5b60dc4d9c641bc18f5041d2dc02261683a027b220383a2f5f0dccc6727cb2071d01bb)
(br 214
(k 7 10 0x988406cf04c0e371705c54098748456054c24d2115888ed1337331141f670070301c4d9cc48d0786c3e079141c7404b9018fca5910ccaf79f209cd0c07083a225074bc8437b904311009081c6ecebea0f4440e0e50f79f4501d52d)
(k 8 13 0x4883c46504d9c040f15d9983620afe4541b51803a3da131ea44418e8ceed7e401054c54c9f05404be48aed7e4bb02b5e662a7d606633a88e82206fa45862be26e605e827d153d810a09f454f69fe0585e23741098fd8fa13730f66b80dcc7457bcf9cc2b4117431cd16209cd0c27225aa7ca91041e840b6712815d4a0a7e8c004567cce1efaa10a7c0119a1a4401078a0c07133153ef)))
(br 77
(br 56
(k 6 10 0x1602250c3e725210044a452b0ac0119e987e41e5e0441c06094ac4507a919461f392908331101c3cbe8403716016b0bc3c1c0785c1c0587d481e025618aa42b0137b501f2b0199)
(br 92
(k 7 12 0x47370ac1c0703044562f83978c20db7d8bfa633b151c0dac9038a0e43b14ac4934c7e45f2337010548e0660ef51e69a283714c051e1c769bc17b10935f30743fd2c1fa2dafc83abeb1e023603b0e168c91ebd49015fe3)
(k 7 11 0x362fae98019f2fd01c5f5d327c074d2fd8f1841363cbe02332fd01c662680b7df185a009b84f50123c7b6a4d2b6fd34c6297ea6835e283cac0d8783da82fe18381bc52b1040e9adfa1581c214517cd3110571a070f2f01cce07978588a671a81e5e1f6084440e3f4316629046111a065637670a18121042a92fb36e84dc9411239bf552330373e6fd0165a3)))
(br 59
(br 158
(k 7 11 0x7727d80f011987e42f351cc4e01075f5135d61ebd91c0386fd6fa1f8807d67a2aa62f84d7584321d9732383300be8aa98be09484cc6b4f80eaf7807c31a2ee993700e833e1094257370cc02ca0fc49f6e6772f3fafa89f329420fc9b81d9c4bde09f45a1774cf6eac7842078041c20af8355f199b83413aca44048c4d05e6e9f1f90426e4a0ae4d215f08a9a4e010713bd)
(k 8 13 0xa86f01770052c05c063cee0bac4170cc7f6afa8038780717010b65ea97a6a8df7a8e008663c3688adc383d369cc1fed1d01e420d10e6f351083adaf91e3acb48f277705b7bb601cce78d69f08435b9e7172ed249a8857c370dc94439781e420e5a19cdc4266d2239b43d1d144cc734c86657368e96e3c5bb70fdc7fdb399685e0859c5e5a23d7a0e8b9e1bc1c5b352fc8429939c7801071adeafbd800ea8028e1981e0236358071f0101c3e199290af8e8163308a0e6a039144e33215b53))
(br 158
(br 226
(br 197
(k 7 10 0x2b33d30842b0663a42fee678c5144424958e15b1bc74b20788c8464e421a2f964074922a321e2228ceec08f9c564a1f9124d49cdc3092c6410c9ac892192c9788fe15b58b3723f20c9a856042322a1e2bb3101)
(k 7 14 0x17c1b8e92464b2198b2258c8085e012711642138dd9cfe5483202565e20ae2fb26d4804ad3e009b8fc8271b908912ba90564e7300d91d97b013101a374b251524c8fe3cac2290af81a112702e4b6126808389848f0908422689b1e2589938423545072e4b90fcaf81890af999b89609ebc545b01f27220f17b0123))
(br 202
(k 7 13 0x9909b869f730bf4dfa2684684fed1771ac2bd101d215c9791a6cb0b38212f0c50161674fb33e3ec3dc7b02acea14f9f8801bd8bedf41bb3a8a7db980168b39acff3234684aeeebea007a11ff07e40e20d18a8e61058454fc427d16844fa287bbb81a81c5f2b6fa5906ecea2f7de19e842b6fdedd5)
(k 8 12 0x142477727d83f10310390e8cf8b98a121088e6770706c062c46b3a8c0d9087acfa27f0d13bbad9df40108c1a7d8a83d688fd82f1130024f066f1b3bf6afa89a1ef58ae3d7b0ac28864273f370663a2242088183d01fad8408a484207a2022a3b80a8098f5a3a98de45b45cc434189aeb34543b2e606c051c0d4dc03110fedfa10e880c185173022420306fa2021e2fa2aa65aa7c1990894cf4633d081b6b6fd0dd528d2b80332a130861331b8425723958c20e9f450f7d5ef)))
(k 8 13 0x2d81f371141c740200822078b99b56c09cdc7333211d190dc3695d19acef1bef4052419dc8020e1b9ac0d10f7d4cdaa19a39081a36889345f6a91c056e1c0a87ec330546c9fb8543dc6bd101ef5b0b6023a3608cdc11070440c3383867070317d64bc3700ebead60ddcd482b19b59a97ecf03ab91186f7fa653250ccb66a044b41c5134f3cc48430838dca90dc366b727f21d5217e66461a04ccc5a6e0c30e7d2d0721a369)))))
(br 80
(k 8 11 0xe6361c73ec4521dc6e3c4d0e5ec1914b4d2c2b8a644af00c971e32e60663c0117134de7b5b870724e0bfc9fb73ef4bd0e73e225832ce0dbd75002ee360f8361e3b8e41e2c0dbab3dd60dd899f7bda1c97ae639c38d94b0368ffb4ad8264b17ed07eb604a48023fe4b771b8f5f50038504a692c03122ae3a5b7b00f93f734c7ebd6ae4dcf0014315bb5c407dafd6c2423cfd6c031d851b5f9)
(br 84
(k 7 11 0x32b0bc7e41f5d5cc17885cfe46c2f104aec43f143c7e18b147d0cfb348f678878f1b0b616e3c761c24038b8c58c1b27c8e62d8dc28658263ee7de0d9967eb62c716214139e5780213087de4b588e87b1e681f607d88a1e0e0758d9e8f09395f920c190655e8f7573032297727c62a15ca8e4109dbcd0cc0883a830e0e0939bd)
(k 7 10 0x49811192f39c0c8897b88e20307e4c242f0bdc4b96700424b40279c09011f2702e0b9788d813aadd16c2a3f11cf5edd0633ea2d0f2f10fdcbe585143d23c521f872322a0ca5de839150652c1f8af78290aad9760c9fa147e40d0b8fd50960663db4748f0a4118fd503dbd6e1c176123a133303c112f2d062bf2d52b6325))))))))
(br 86
(br 111
(br 180
(k 8 12 0x288a3c21f9d444258fcea6e25b68fa1e23202632ea031447e2ff81ed9347ec4e8586e0933708263fa0e8145219a38185183085f445bc00c3ccf8e4d03cce8e0cdbc064d23ec8165b1f8652e3c02dbc5407881e38e3f6c602e0c831500f11fbb53f8262bb636a3aff816bf908d6c030518c1e222818eec883110dc150f11902a1e2faebde2a8168e0bfd578c1902ec8a52ff8373fed8328e2a9213750f9)
(k 7 11 0xa31afd91f437708c8a95e02205c78f938a9e83715b5c6449118243c04cc83775188243c6584f7a623fa376c57841527db4273d27cda0e89927bd3dc704927bd0adbca41fb7b5c6f75125d7c69a3ebe4980c17c81857842700706321888c527e051f4eaa818f08ce0f0293e21048e8fec9b60fc5f7b62a0c4845f6534619cc4091d4b63))
(br 176
(k 7 12 0x7c561884a01fa24217f8767e84549b0e9ff4f71c310878d3444230f4618c84454fa01431a11503f86133dbd04a2a058df7e384b13d78c2423618847d34dc211946e2b0261ea426207a80790f192d344b65030ac2b031bdc1367345424d0f211f29)
(k 7 15 0xf9493a4d0f88862178e836266e082aa6224958841f2a86c5b07d24ac1d211102b491503292520a83f629014931f4a0fd3d1860948c1293b612a3457b14624bc217db683a49096f4f71c1f4d5f0744d05550741f048123ee04bea48d9b9a8521f9221913e6f4d27d943d4191f294eaa81f1457fa9a220640aca144ac51211f291b03)))
(br 78
(br 176
(br 56
(k 6 10 0x4982c1c071f0dc208281e3a0e6a17d145607c6282e955016ca1f292101faa8f894453a19c94166e0aa42060b0f2f00e2f032741e310b19c371d1f01)
(k 8 14 0xb378d1de5f078a92831210080c013f14686ece0380a0308302422a4a5f603b26021a838820b1fdc3c8409808620ecec20a80f6a05802ce07616fd00e1b8a92f184d210aa22029b978aa311a8bc2f0ee98360db785ef202cbc321b2bc500442005c4bc3e841c4bed44ad36fddf29c5e005354e0a55c7fa5f72028022f1d02c07354100e6a010f450045caa83807031f058070131670f7))
(br 56
(br 111
(k 6 10 0x8742310360652ea00c6c311f652120431e903ce55f89217028a0e2a85b1b030b6051b43858e23e2041cca03b58e203b58fba9586e030266e3e079c48a670b2f)
(k 8 12 0x2d889284083af9023e7e0b154c407e87a22931301a3fa0c79c1a070fd237501c070f01c4407e306e2d83b2bfb8112b204817f708838377f7088788f846015be1c6f0b6322a02b6aa8aa0141c46be1e24083d422903f4f5d49402cd80ee75b00e8a92161f44e2a017adde3687e85b2b0141c2737bd5f0270c816f5b419028aaa989a80c59c84560c484312b652905b21551b57b0e2204415315504c350f1b0f4116f870703))
(br 196
(k 7 11 0x2b17808d4290e2562101031b20601834961ca700cac12ad8ea259121550551a470eace022d85224cac040e3606c840e6d870302483c1d7c951a6b461fc854038e9f8ea3636c38119117d237aaa0de29ea2688b59024726826931b7f010fe024b00b1e3fa3c380897c8815540f8c1f8f82cb903ba8520701c6c17c8aa818378d350f7)
(k 8 13 0x1091cae01ac77c017f35c03804640c030640398b496ef49d54350180e01a8d9c5e02abcb6fe02361281f701d701c518e87e0d03919080dd1bf8093af801a8a28320249803a4a285fad6a335126625b0108a511ae0b51014901a6a0a80adc7af9225116e3c6c1f80dca6b51b681b03b10d4071eaa27dd401085849c038d8220db96c4077555031b4aa1b19c24b3938080119033deda1b03a3a10fd))))
(br 70
(k 7 10 0x889534c50443c4e0dac4217506c9d34040127d3a015500f019f1b0304137350869c0880c846a0cc24272b1080a68019084109089aa687bb783e4e8183e020f8671f03a70854eafa20c67c1547e7c0c9f15c7c9a429d04657251553466a6909b83a6104762aa0247c9300d944887ba2b0861554d9f0163)
(k 7 10 0x288d906aa2be88a247075329ade2a836220701f446b236848e23822298709c0a08adaaa6b781805ab8380f07b95c44229c43cce523e2b882c5044188f99926aa1e0d82343be9a421c80a0440c3e520fd8821fbb125aaa68aae51fe852ce048679672d1572f63)))))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, true), (90, false), (130, false), (154, false), (170, false)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100100000000000000000000000000000, 0x4000401000400044000040000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, false), (116, false), (112, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100010000000000000000000000000000, 0x1000000144000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3.result

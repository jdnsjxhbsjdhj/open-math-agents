import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude 3 prescribed colorings on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificates have 63247 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 148 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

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
def choices : Nat := 0xfb80c52061b00c49fa130102c1a097b8541e047abe400fe0c88421108107618e770c100c087888e1c1774838f8ed12bbde6120fc19c60a758bd34e519bd8630a8407852d30a355be397c061e8162709a00dc13830541a11190a02b773a850f22f3e9b62c5b335b28f1a90dd8e61ebc05ae03837596fc23871d0376b8d9c8321db78e6c76d21c8a3812345a0ce24b5840c31fb14dc8271108748427928f2bf1831946cf2099c80685b974682e2e350c4c84d8f962a95e28170d234b3102773a1fc8c55608f1b06b61290b4bd5527cfc442ba7568c95727890654c958b2ca5ca7096ad5d934a6af6217ca8ab26300e26d489ed7cb228a950a66309f4b06f319d4a4b5302c1665b53a4d2ea1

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
theorem closed0 : ClosedState (140 - 5) 279 (0x50004100040000000000000000000000000000, 0x1000000000000000000000000000000000000) :=
  (br 112
(br 126
(br 88
(br 176
(k 7 12 0x743cc176d009cb1f0507e31e03da83f1cb1f4509706cb02752548ac261183b532c5c6d5c92c23056e4234b170ff487e4b0040e11b508c5da50c2d60f9ce70fad8d5546582db40881c116d1d0ac222a0aed3d)
(k 7 10 0xe262bd2d3c40891dba0e03e5f78018e87e64921243cc131d077b32dbcc2f039177603924a63d3a43d0fda901c7b9604a162f52df3a35543ce5400731062925e31b7f29fe074443e328743e920f4743f32124546d0fa3c74620ef60060fdc5a187c1f568e808369ea3c7405151883a8823ad40443298189e8f6d8b0531f1e8180b3d6d1d9529))
(br 92
(br 180
(k 7 12 0x8f9f27d76fe0393c461701c7c0c208d45df5cdc5826eb27d848c7f2f5d087521fe898b700fde83bb3a07d328e3bcdb540bcafbcee0ef626c7ec69708fe9dc0e03ed82f17d9dc1edcce1c9b48f07d5510b00e6d1d0741e25683a7f6359b2f3d)
(k 7 12 0x76900ed201cd3df3bba03c524222481e4403df97e4de6ee262e8ba3d03c584416da51443d00d8493ab424e945f49d04d3a09a8d09d94add0013fb00d9e3aa274277b741304c3f68674a26a0398e8f931c7d444070b8f44d660199411990081c03bb9b235491f9b700c0f81a485ed08171e7e60f108cc86dbd238541cfec69677b29))
(br 84
(br 95
(k 6 10 0x15c0c6172a15ac67e60e1e65e175dc75470bd7514a3871076303174075db1978ea4d85b6815a3ba807470d571d)
(br 97
(k 7 12 0xc80cdbe582f67ce8a437c3aa60a2317e5afbae80eb6d365eeaa25a18ea4187c44412a6063faacc4af38bf53db2fec1801afd754cbfb963a81c14aa90c2c29250244307c54f2d7674bf42f736d2c36d5407450f32f27)
(br 101
(k 7 11 0x509498c1a068ca6c03ce6ebc0d148161e64dbcb688e4d82602465dc5996135d828c81323458be54232d4bc6d2dc6474457463a2de4bb0170316322edb49b14c64145e1e64a179362b8c8585e0b05e1e7aa06b2b684d8644c963a2fbb27)
(k 7 10 0x15d172a0e9fc9173a265301ee7f2bf0bfc2f311a2d3e748320e754c01a2cbfc40d4a784adeed35a2f421c588646c604844a427c5ca8184aa98ca4b438b2cd024b23254bd74232b4231613aa8678b430bb5))))
(br 86
(br 158
(k 7 11 0x1c647889aa7887f9e014355f8cac8b769b52fcf44c1f0329521da8da05591a52a118f1251e811f8b16c312dbd97e4fbd9a9197e7b1dd8c23f78261f534bd80a1f1e847ef5f5bf351d29)
(br 200
(k 5 7 0x317385acf98afa94814806a2beac76615a540107e2c1f23295b)
(br 228
(k 6 10 0x7799e19e16beae913bd0920920efeebeb7e5602dd224956177e572a73acc3418ac86203afad684e312ec0c7c0100d1c3107b312a07b500ece310185e4e3e1782b071d3dab63)
(k 7 12 0x621f50c4061f5b33540ed2ee74f385eb7e468e13d8262b35cf90d0c51e00c9f2d7511f27c075a15801d51ec1d46cc3d690f49e600f6a962757cd59c6af93dd9831590a6a23fd39f2c69e23da34e313e3eaf61e80d1cef1ddec1c3b898f6952baf31c756188073d697b38c3f28de95fb63db))))
(br 95
(k 7 13 0x1772c77a90c4ae028940527fa553c63bb2f318c952b0c4a72c82fa6aa544c8c6845d1f50394f5a5509edf4a6fc15ba807772908e02ef4ef321a0a8da051d2903b9a4b074658df76ced0a809573685e05b6bf98dbb21be51c0d664a5dc0c74fe46b8a80e13252638fb179c7a80ebb2b00af23181e582757dc7d8c66f7db19c4e6f9cb0b1d69)
(br 99
(k 6 10 0x5e0545e0ec60081c866a1780207219a9fca5833022982f8fb164a79611cfe1a11b197ca7c825450fd08a5e6225564253f805368653417d)
(br 101
(k 7 11 0x18eec5b3faec9c08df60408e56d4ce9e369c2c236bb9d29b11a7bf98754a97ea6c6d1d0f30246190f70b01a0a4a11ebd76339e5b42322ed6540ebcad4122225976b725f48bb817d195d)
(k 7 11 0x352a45aeaa407bdb83f1b7cfb4092222ee49e5245b1cebe810d74ee498bb72eccb1900c1474fe426c46068125a18d201c18fc01e7da0d029e4b0c606059d6340312a18072a3a4c8162de6b4328ca472a669a412862e82f3f9094505fe4f7d06447036953b5))))))))
(br 176
(br 86
(br 178
(k 6 10 0x652b692133431390fc8d8ca5282ae84f5a15e8a14f55ebfb8ee3f218b9c421b06d8b4482a1575ed6c0faf897d44217e4697b7fd5d0b510805a4be46cd41f9089d59afcae89d2fba13b)
(br 82
(k 7 11 0x210c41f71d3d03a96589bfd04768fa97f8053b63ec820686b2b60c84643b52dba41eb4ba63e4e916d7c73c3d2cbb9a8310ed999a5f523ac7a4d22b964b11d5f303abe63497ccbea5fbdb17d5d22b0fb01dbd7081ae9fe8994db690a021883f3101de83a7a86d1d7763)
(br 190
(k 7 11 0x2c4722155cca3d82a9ad415c7faf672d2152b76212aa57f6cf1fece9d80207ab3cd4016318c6ad20099f3ab13b5f901c1aa492835493190a1ab28760b6aba12d1cc6b53d1f50d4570fb2d476079ad8bac76213c43d59e0fb5f5f5)
(k 7 11 0xda0281ed4a6719c66dbd7b1c6da50b857c56c692f89a8b507ed98ee0fd34bd8b52d405a4d4b3349d83f301e682535b1dd88eef69ea05758a4f08368fa84bbad8d43f71b84ee0fce57ced7c6a471825e35f327a831c2ed86cff78425718255f31109c7a251901eb2a1dd88189e60df387be7b339f8c03853fd7783))))
(br 91
(br 82
(br 56
(k 5 7 0xb10cb3461ad1d00a179d6bc80b6266ab566dc16c0c7f301caac8051db14b)
(br 46
(k 7 12 0x74c4051512c2da1874be4bd1d8eebe25fd9558afa81b2ff07e72a0307666e42b0da0642cae79bd3c7e2d8051d5fd588fb3a3e60a80a3a1e25e67695c1d1b40b3242ab97b88557076ae3a065fa07aaf0a2bc484f051d53)
(k 8 13 0x74f5629e4f32f98570ec496eaf13f927997cd3e414b0481893f92f9a196e138ae7a3a0e8fe4c72c1bd4f5ed63660c4643cdc97994c8ff2dcbcdbcc571e50d9631d0ca6c2076dcb72ff0f45779b90753cbcdec81074df217fc09e8df240c4a183a8953957d0f2760c6e4ad4f2990df674659c21881a050df4bfa0ae0722bd00c5fa2387b32321ea328323f399e13f90ec205f4f57c40e9d83ec032fa87a7e62f77d3f99501fc9d8181476c41bd43ecfe4457d9dcd)))
(br 88
(k 7 12 0xcb2f92f9a99a15e5996dea66b2c0a95dc9963e6f57b1b429afe83e47c96b6074bcd9a6585e61f25f2765f617f347e7f01a889fd273f2c7b08ef6decbdd1f4cf4893d43e44929e59587a8fa73856fafea1fb74b13d94e68be17d4c7f27603a8ea607d1d278422a494caf2cff414ce23a8b030539a0e8be575207baa9638a9e5b299aa95a84cdc9fc14541c24c78965f8b00a8b43156d77)
(br 84
(k 7 12 0x458df0f36e8a43dcb2f322cbf4491922c2715cf4bcc3d1915cbf41667774012b07fb960095ea8d58c2393b22b20e81d034732d8a497b82cc0c59163d8fb50ca1d3d164028e9ed4a5837cb5d7c4956eafed48432fd497f5f4291160257d51dd946d3295d7ccf6e8a4ee473286502ae8ca57cf5f5fdcb03e4b8b17caf0a0ae06b21f1d9d53)
(k 8 13 0x5629b7881d23994bdc4f2fa9d489e62f895814c7d62be258ee8a57f42f32fae6b78829ab81d2bba238654f5952ba90beca25a4889536d17f42f75f14f514e5909ba01d457d2f70188cbd8d4fe4458cbea5e58771f9588dde72444b3fecfe8ff40a839b5ddf5eca40f913cca46697ccbdc3683e21f5cd7b1517cd4dbc46d1152cbeae739c843683aa7cf42188861d5314f9df72d6c0643d42b63010f5b42bb7b8bfd8e0e18c63d25f26e8a457625fb3a3))))
(br 101
(br 82
(br 56
(k 6 11 0xb14b0724e5f51b712faa627c4018eaead827193507e6e30312cc58d9c1dcde20fb3185994578fbdb1798792361ad)
(br 6
(k 6 11 0x2e49f521bfcbfd7cc4d9e831c142f625febea384f5bfd7f56c6318c7d4beb6615d62955fd0aede61ddbcf376c0fa9bd5fcc91db9d3b)
(br 46
(k 6 9 0x12a7a3ea37be8eedb33c37a97cb7ce9d82d97cde8276aca88eae463e92a5640b79de6c952255ccb1d2fd3f9086b63b2f982ff5b08ceee4b54fb1)
(k 7 12 0x6429430fa8321d2255dbd46f06a3244abf0a7f8019dc7c83f31dafa8893f38f97d11d7a1f72a03adea1f57b142772abfa11c81d52dc62962385cbfdf44717f9d80fb70be98d3fc001474b190e9fc816052484f9b7032dd321b72dfccf4571715c3a89817d7bdb1da4f0b87d96c279e83db3630bfd6d7d42e4fe4bfc9e77620ed4b279037a1f6353f936c4087433b6960ba7be89e2ff3b9d))))
(br 84
(k 7 11 0x1295d4c0f320b68776d3fcd8066d4484f1e895b4759483174dbba8e057a90f92f917f57c5af3937533a2b83e53a41b1996a94b17ed4fcecc084e41646086c4be0a54894423293f181f21a8c821084bddb4964601e796bfaa79fbe0e49405210058c008c8052113918ef364dd4a58055d1eda84102cea99580513a7e8606812498c174ee0a8275b51e471052d4f2461d5311)
(k 8 12 0x152018159ea91f9d9852222dc820bbe14ea4ac13f496600d364fd2c613ad9be259580681194f5ecb67f3061383e6d07d2d0c10c0c5f05238100c6d459bea9230544a99084e37a84fce7f21284a128f8a7dcac430977c539f7117d09c351106a96620a86297d24084e4940e79026217e0c5222fb9a17c442a6f8ca03314b09456ce3693825df18a9ad8251944a7e62b671b46d110442c2db68549462862b97c29afb81b3a3)))
(br 111
(br 82
(k 7 12 0x58b39124b2b8fa43311706d9902d96063a196fac6627a0fe6cc9d509f84cab9ec4d68d25b85c86537d0627b720b8570bbed693203ab9ec4827099471d57189ed987d188b8f52d7c43d0b1670c4f6cc3d10b4b187a21352b4a627102ae422b9e9dd7d8228c52c5c112f217b62f3224163161ade9)
(br 84
(k 7 13 0x56857b33d0063e3d2242b4521043be1095a4872da09c57ba0ba3e59844f72cbe4210fcebfb906cf4788efe5f3056ce3db92fd8b48ae568ae7ada11c3e53a2b07c7b061ee5b1962925ee023211e9587ca743dcb07c7abe29608516d45f33e81f2b07dbc6742fbe87a2717dafe857275f30f79e0c00b18e485218e48e9b57cb53)
(k 8 12 0x3f93d8d2c60077bdd0d73f2ca53e8a65fd2f99a9484783804faf60093c58c23352b213a48b2487fbc20da3fd0fb3f922c623693bebbe583f6d07f26089df5ed2a966f1dd10a4eb139c13bbbebd948677b17c9c5a9385a93aff396a4b0da4fcef6138eebe2fb7a83f4d4fe4119150a861b4bfc6d892589b230eca932be4e2597d4df60cc72d403128f4d7314b22c6ebef38e43d576d4306d7be726c02076367b3a3)))
(br 151
(br 81
(k 7 13 0x2185c43328866b6a1dc0f149af025d88fdbb9281307884f1fb2f3299eb681fb18d18926d1b05e67a25e58983e1b43c4d92f3299e9dea89138a498c1c111887a266a3a2d50ca61b50ca7aa0c50cd62ce307887a261081e2765689838266b1203a5e61b02cec2e21083dd3f9365f68db43d0ae7a760f44c07dd2151b182e12896ca7a0b8d87a76038cb4b3f9a37785)
(br 71
(k 7 11 0x16e8b1e462990c54c358b06a3a188741e3f52c75bc96b161d16a8618d6a874663720744c3614c6f9caf10a8d8c0e89a74d46907c95b3a11a2e54ecfc1d8908421084fcecc5b038426acb14a0c0ea98f890243b311167461b311f)
(k 7 12 0x12eb48418c8156b68e8daae5a862960ef61f46cce8195a309b014a8810f335eb5b418b75ec9b954ba30c4840095e0413ad002236331170045188c58c6d50c213181e60858c6ab6c4abd68296451d5c1fb528112fd0b15d1cc69e0eecc223798656d7b13991d04dbe936be2c626627a45857759e8e83b1dadb1)))
(k 6 9 0x1b336728bb522d065883e3a8b1b22cec3cc4b5187c1d3503c48a30728c2c2109631ca95d1815a37f53f315c23c220c0b7da38185))))))
(br 171
(br 86
(br 180
(k 7 11 0x23c3f1312155c2890ae41893c442a216a12f0cec12f0bcff412c04a1578500f5a05879979f98a22e856620e1f8eaa481f8988c85e0fc6dc9662c3b2f609b950b511788327b3f8513103ef1725e277bd909742911fbc4f51a13f0190151264ae062330a03aa004842fa147e1)
(br 174
(k 6 9 0x8d49092a64cac87f32a9abc48c26d0dafeae25850160a651941b12a9b08d551036167eda0a3c2f612b541b658d491ed1c8cb507e250705c283f071c2f63f0b0f32f)
(br 178
(k 7 10 0x115ec2d97d87e6f74a044bd43f27b3f03f34a07ccecfc5b0991edb11c936e0648c4717ddfb3b4bd802007bc25a5612384a11db84b1e66bb4968f2f1498d212b40711e15db1e24988d851092321e60a18c28114db680201af44a16c2470948a474923a1)
(k 7 12 0x67ae97a805a8b08468f1a4288d02dbdd441788d45a6a4ba762d42897d97e5b135905f67617ad9ed499e135d2346ef42f550a941f899524c31a09225e70a90b2fa52f514c1f8a4da8c23eb1a5f61da34fc6109f720b3fd0fecc2473f3187640b178a8525ec11d6431b50bcf6a45b12a7fa518d2106167a8c68dba8070f30d92fbbd2d8d5492f5184229fea4bd918a6b7478f61e247855d2b))))
(br 196
(br 151
(k 6 9 0xeeb51d12ae13d1c0da8a59186d30ae81ca4118c423b513d4d848ede09ea66a93c0f12ae099db4e626a93c4f4b2363)
(br 101
(k 6 11 0x1e87f059667a4f63016633d3b0c6fe18d442dc27913a903f97f3130463f60bdfcdc2fe4d8f49e1676421483f6de07e7363f64f63a10234e328be8e760985f473b055d)
(k 7 11 0x540e2583cdb226f650c8c0f36c81e20e5e44ab81f8ccc784289571424e210f6174a098df4eba4653803b1d394c963d13311917d9aa30be1ea05e16de26f605f5f514f9f2c432fae68d9d24ab3ccfe44e347797ecc1383119b3062a33b5205bbc294ed0e6d3818d4977a4a966d389b18630bd7c2f518f13c659ebf9754c5dad3b09)))
(br 206
(k 7 11 0x52962248cbd85ea08e325713bd7511a423b14b9e832887a83f82a48a28e3246a94a21d85e363da89fe84af83200cfcc014107ea99130573f3993fd5f90ae7e60f108a7b85d7b5895ea80350a7806ba8e09f3e588097b89e1500754fcc0cb48b762429df3832b1e95163)
(br 66
(br 216
(k 7 13 0x5caec444c1b1fe89e0b11c0c4ef42380d4e189147afa27421fc0e0653f79bc53b79af4b5e602a0e4e43538b9b70c3b262189788fe0381d289be9de9d032d20fe97dc6847d701d2908478d5c80696360280a9f9e0b666c0147a1292942f11cff44f239f98b93f978a4c6af87fa6f148d9a305fb20321ef14e9ee0db19a74f7ef11c47ef29a163)
(k 7 11 0xf444de6263fd8d08f76044fcdb27b42de529de6c8f624971a1b1b2b68d3662684a47790af4bd14d0b180edb1d86c02a489ed724ac82f149095f0bc41bbd146449086d245f60af7c683f28d6d8c253d580df6940c8441449d5a129cf))
(br 216
(br 56
(k 6 11 0x4e1498c0cba0194e0c13df4c45f66389296ba12cbec5d1f524bc4a40930823c7728c85e25dad632b44f592b4b2165eae827dbd68869662de262f8fa521895d184e086de2612e71b)
(k 8 13 0x1b4f70bac25b5f88e9ea268d04b0f12389de80e0f5ceb63625d38a7196902247190ae92b20fe56c01470903d11279895c0c4d443ed386c3fb37b8a51788c83d19bfa732898450a8d2934e4a88c4c36ba56006d35a7289ea568d232a2de260273ab35901c8696182b34f7ef0bc5de560c5120c5148cfcc22d992cbdd44669c298c834a7bf78ae8f0462b81bbdbcc9e2dea22b5b144278a8b78990b194e6908cb6b108eef51a7635f))
(k 5 10 0x2f4a4b6750a21644f3105898b9091b952b04c091b06cbc4ef612908f151b5f8d))))))
(br 161
(br 86
(br 180
(br 206
(k 5 9 0x2fd9040c5b2a427427b2147031e541063160399d507ea08a7b8ad3c4d44722aec454951)
(br 196
(k 7 12 0xff403109487fa0180685311ca621f60bd79485442fc81884a4be47f2d40c0fc8aef5ca0c8970a3e2459fd14c4568fe90a329b3f8a20600d0aa22b310fb2145e234bd90f797a2b2a47b2bef085efe522d14a57423f78a4212383f6afde551a1)
(k 7 10 0x9ea2397c94a34d535431072f12b04c098a5640c0b270249b7f1059880e1bccac269ea3fd0c45e2a1291f109d16f451214a4857f05e4f166b97bc2c4fc58d24b8920614844ccf93e3a2f0fcca78185310072b14f28526a958f890a6d455d7b)))
(br 178
(k 8 12 0x11ae703f9e4681892634207c48a2ff7b5d16b0a361883102d2edb9c0318d08f636978a846c031894bb618d086d1d1b43cc6cbcef449678891f10b48311d1316a1f69e700c621be1e65fe315d1621e63dad57445bdf78d87eb880ab12165444ac898890304d5669810272a118b3da380e50afd9edb42f90da1267226e41b73bdd0a4ad8238d0981e6a627c82174aacd4b15b6751b68a10b01f21351edaa9ba19f4927)
(k 8 11 0x929b16e9438af6fcfc9b0ff525ec11d6b53c20bf292f6bd099591d0bcc47844c565c8115ab4822315a87ebd8e2b903f41b697b4ff26cafbcd418bd81ea7618442f63ea03926365427bb3fbc30938421b02c9ee41167823c2e2a21791c08b888eafde0d44ce5239080b8d1b513f10a62089840549250d91abf15c4e76bf61a9bcc2118df947841791c2cfcac09c3fcad92b86aa216018c41f1b41016b93f9bbd75)))
(br 196
(br 81
(k 7 12 0xee6c579783807897838220b355d0da350b1abde1d8da362151110167736ea1fc43f61da36bc0e0985b08cea36d2908f42a7b08c2112f6f39485173552d1e3489b0b6a91eae214fcc5ee63522281cdd6f534952299d4ae6d384aacf48512553cea69c1769132dc452fc80fcbaa2166c0eae76257349583a363)
(br 101
(k 6 11 0x1888431898bfd2a0b9128e42314f29e94548849e761f2368c5145697ece170757e955f5e9026334e06419d538f382b471c57c441a92f33b5d)
(k 8 12 0x51af452ba8ba52e204ef467074235a8ec60798b8422940e4b0fe60484a5038ba1886630175a2f4e3bd8d2b479a0983f607a30a9633b2a44d7415d84a76313311479a258871651c2f288122c5886812591a38d2450c687ca6aa3ab8d22e42321d39677bd8a6cc12d8ea41798e6d38635d15c84ec2911a220b77ca83fa535108aea1ea65997d23de69fe8d9660bce82e1dced48954e87b9173417e91309)))
(br 206
(k 7 11 0xd941a51b292f60c97226ef03a158c89f49a91a192281f62f51fb5294a0d99a42d203f4d352e945350188ca089deba8e50b915440ce4e19855113c2fb4481902422283a195d5fb0ba3e246a7d0a3dd8091a5d2868f006e913af52f9224bdc892c42aaf5b07f9f9cc8222ea38d917794ff457aa354163)
(br 66
(br 216
(br 170
(k 6 9 0x10a31a707d4d24203f629311302226dd1c4a48414f390c6e341844c0ef4131080313738031fda7b10bc476fb1fba1)
(k 7 12 0x1ba6eb8af424dc9ba01e9c6c426a6e82a6d1bbd2f100f14761042d20dabfe04d7bc09988d205cfec61311309cfef46fa0987f613b3b490d2827bed18a5c12397d827589fca9c3f44f076c4bfa710a62fa274252238bc49e229c425e22384fa37d53d082fb2c53de84212f1dd2900393bec18faa1291369ee290448e2935a71665212c7d56c676921ef63))
(k 7 11 0x2615e8a078d08685bc4ceea84073106f50a3ee90b180385938c402497631a362380e319263c9603c0c688b40c6d29084b450274b8bb1a129041bd75036355c525de355c436125c774bee340a83842bfef3503f8ab0c688101839ad292aa5215141d4f09215d5b1a129cf))
(br 56
(k 7 12 0x2482c49058987d831131440e360d978c6ca84e2798a8c51146346dd4ac00dc5de6a8365e2931a520ea8c089383f46c1b29350246303138536f148ae4f060961909b12ec6218d742c315891445064d57524b11bd3cba06b20067f60587e88662962e260ac4f00c1fbd8c41b6fbcb12fb29a3024ba5e8224f8d6f0131651be9480fdef02e260fd29351b7b)
(k 8 10 0x1f69c36278320e26126dc038246c07133112755743486fbcd42106d4e0e3549da42f7188476103306e44c53974bec1f711d841fb58a893d44e84070d9a427ae88f42238189de8692e44c446eb489ea6f31fe5444d3e35bcad0654c34a9902862294d3e12b6418530934add88d2349789442feac56c05c0d45a5bc4cd509c2c588f88122e066c854031707e9ba7f615eaae9728b568bb131931a763))))))
(br 151
(br 180
(br 206
(k 5 9 0x4115c07c510b712353e2c4f5747bb07e2cd431255ccd3599)
(br 196
(k 7 12 0x45a788b23aea081642c9e518b174751c42a7cddd8ef4daec2c9f32022bf3aa6c8751c2c8751eec2113c215f966eaa6d5dbc5989817206f4a226107de5109d6c4ab8e22169da47913d32573d131d07)
(br 216
(br 66
(k 7 12 0x6ebb803bbee8fa82481f754252ef00e868301f743fd29777d16cd362267bc296f210d21ea5094859e96d83a3d218fa80c9e8ea2da5dc4c4f704289eda7bb78a42853dca4d41fee58bf66f303ecff44c3fd297709b432f7215a4a94bdda7)
(k 7 12 0x2d82310f75bc0fd8bec5ea2b8bec5eaff24f101c4f57dd6f5b21062ee2ff17f42393dd7c5f423ae465a5bc4c6d118c4ae3f115c5c6f12c5eea2dd47a711c962388e0c22f75dc03eed98bb038f891e0e8c378e93c47e2148b2de8e1713e9))
(k 6 9 0x93aaa215c1c7c47e217616075150a3809ab83de808c5c182b83de916038ebb898bf203de80f1aa1295fb55))))
(br 178
(br 86
(k 7 11 0x138b1f58d0d31bce01dde5fbbc692a07a55b01607779de376c5f8dab74a039f89203e79dafee2dc450ad22dafc4cd4071c4712fb498d2103f34a07f9a87e5b1aafc80e6d1f123ae86d3f2d84921461138e8397c944d424ac494588e838a72b1a361b6644a079a48da4da493d49c23cf8c236e7a78c246afd86b9e9372bda1)
(br 196
(k 5 9 0x6aba0713c3d9383b32415d0756a0ec20d81c0d9c5ed75dc416d)
(k 7 13 0x20c45dc9851abd6d8620c5e4242e597d05d744cdd2160d674604f5af217519460545f38ee0fa483a0e6a364683f5461ec6abfa4287e80735cb1b1dc0e83bd8c22c40e96ef1a3b81c071b3513cf027aa27b6812e55dca36d4f25096eeb5070d4b938c691a357735685243d0d5425389b65af377490c29b12cc2470f4876bb2cade36862cb3211cb70526464741d31077bcd)))
(br 170
(br 196
(k 7 11 0x14f74475108e4dbbbdd38777b0a6c2778d1b00f917af19a457dda90d3537e08de3a9dd1c75291839d08ed27773a89d8a92ef4861a91dc3fed48de6d38ee179a385743613f919ac26bbb4aef77e7695c9b3097b84d9ed497c5fcec32da9dc57618d13)
(br 216
(br 66
(k 6 8 0x50a7b88e831088577a7dd0449e215966c4481dbcd845dae44411778d05f15f9fc9f53de84238e91622570c5121d07bd13)
(k 7 11 0x2189c34a9ad829f188b5369512108ea1065474377dd1dc30beb4a8d383d8304927516908d3611b0bb8d88e9b08c4f1d1f891d8427044643ee38e3ec3ef36617713d40891d853dca3420c2be71e23085a6c7730a788b2cb2a3de91615c8b2bbfca88591645849653e344c772a544538305c659b3093661510ae31ad175642f7a308c2bb5c88916614f8d130262ee71be9))
(k 0 0 0x0)))
(br 164
(br 198
(k 6 8 0xbcf02c9ef520d42d44cd02c9ee9fe0593dea42a85a88d99a2093dea41f85a89d82cc588d04459f91657472b58423b50b13)
(k 8 12 0xdb04454402c4f1151130a6a20fd1b6681b11022491b5155cf092474f702ebe634e68e35de9488983a0ecab52125546c473c47156d43d2a88819554951e10aa0a6ad5f11338556fcbd42d48fde51a903088a8d4898535af38d8ed47218d20c9ee0de78211120c881873c4c8b1b108584f7679fc4c6107a84c6c99211151350afb938e788ebfe10362241910e22344d5c2c4684c7cc34a988dce362111513b3f))
(k 7 11 0x1c6e9e101113e1550b50ed4a7bb77bc3db7bbb8771374954913f0701de30df483b1974f080c89f0aaa495e8b12831004b0938c8ead4441c4f04b59d58b08922d2c4e37a4534188b8d135501fcd489916371a32865cf13089d9fa08138d08dd5329393f34509d9060b3536e1f1f5144ee35540593d8431717b4995)))))
(br 111
(br 196
(br 86
(k 6 12 0xeebeda10aa34203a8fde777b2fdd8ae1b59b377e25f91f88762b9e8851e542c028c6643a10a7e6816d02d8d5c1c138f409b0b8cc6a409df857513b1a5bdc85d43daf4c6da055d)
(br 82
(k 7 11 0x1a6ecda160be544ee0e132ee161f88741e54691d97a69bf678613515cec2b9dcd86a2bc688a8ba863775d0ba516f51fc8ec37a9dc1823d77695efc5dc588c0b57696f14e3f931bb8f6bf2fc7b7f9bd3bb7877630fb052161e95dbe845f97ede7f26921cd03dcd21642c9cb73104eb2175de9)
(k 8 13 0x8b57118a7521ee6803b1939140ee16dac7663785d6f5639d11e0e13dceef6161dc2d7c0ae7f5637b0b6f22d75a46f4a8c6dd6901c8bbb4b0be290b6dcda70c6750242c57319321eaba3af63d5b459b532c579d530ae8a236eb48636d0fc4b21d992ec636d8b0c6da463783183c7ab694c1eba9bda55ea436ad49c570bde54f734ec01c9c2f93f3c18368581f9ecc03a9d8c215f1de776395cda3)))
(br 181
(br 86
(k 7 10 0x232f507c46f613ffbce13b898acd429eaa0cbf13077bf7b11c0f1a572a768a20d5273cadd45d5c93e02dedb49c02d1c92d253575f39c8ddb1253f42267b42327210d49f0d49dec05b95d2904c98cf8e8319f2bc28b5313f163)
(k 8 11 0x597cc6299086963176e5ca4183d83b96f130fd42f97bcc8ba4603dd72b31e5823771dcadf6569c05ace8c2e8eacc5de505eec1884dc9739e27d218ef413770a4c64203dbb136f01ee1297fc7894976c7421085f8301c3ea7d29a317cc6cb0ef0234be8db42534e0c4a566284a4df720398c8d6fbb137b03506a167f77495f3a84a0e8394e7e693e2867d76c6047527611d3972bb2e7a44d74289d91a56085147a5d3575e1))
(br 86
(k 6 12 0xda231d6641d57063578125908ae046176a4b0993e539a255b43fb6ba83b3e3e24e01c7411c2c755cf43547c62c81235d0ac9b771a895771249ee4158839eea95bd1d4535f5725)
(k 8 12 0x17cc6299081fa0f8b485769432ccd20fd07c7544931ab93916974e09ba72b950953fb776326421476f1300e09ddc2d6746059742b95148770b2ebd89f482389ba87a073bb78ee03a38da070f15db183da110948357507f2f1490ff72ee355f08d16539e2b9bc299f11692fe5294e4a97e8ddcbb18d364f621608ec689573d08d1642f79a015246a20847bf1dde8826aea1fe8b98d528d73cbb3aa8af847bb63e1))))
(br 86
(k 5 10 0x3d05fb0212bb2f4c71d118d43685ae43d5ca34f6b6715f04a3a2329050bc7a31ed)
(br 196
(k 7 11 0x7b9a59af88bbd2177a5bfc0f9a3544de95031cd7ba13f90f43da100b160291ae9d82572cf6841882cba5ee08396ef2b520de26620b1bd2b439b4e18e868c2048d1aba8a4fe44c0994d3716233b21)
(k 7 12 0xde5db19096a0e9ec186515ca98c329895dbc4c234c826159ddf4c72b4e176620c2ef2a30b7858daba2605d18ba3eace8c02f54572a1aba86d492913cfe91dc4fa9e9dcbfc41d098cef762ec4c0b5f0bb137763031bb136f146da65297b3542f104616eebe7502aca6d1294e7e68f635025350ba2505126ef8f3ca2be09e5d47bb6308e5604ea47a5d3575e1)))))))))
(br 127
(br 111
(br 161
(br 180
(br 92
(k 7 11 0x1b472c10a2df639ef14473c209a0421293384d7f10226620f96a29de2b1a54440eb8999ca129551fd12c22eb189020be384da4091681e628a478c5547ec14cea540f9db372c205547c5540988984089989031f52ba2063c22a6954065d058f88a0f3107)
(br 192
(k 6 10 0xcec104cbe4e16ebd813089fd7526ff21341e26e607e87e9b5d0844f78f11fdb9757bc31072b0d4884be4fc1304d542e8995242d20487bd948e19351)
(br 202
(k 7 11 0x3a49a114a6e909d347cec6919c636a175502416310f07dc24982e1e65ab3aa80b83155c3a21fb607dc7c4da07bbe81fd50a78e1f1111b48d2d10f07d4236fb1c853a96586767aa76427082ed23b344f6e11a45fa43336b953433afa8310f77d081931cf0b4aa9a2831d9f47d7b08a337d930f13)
(br 82
(k 8 12 0x1fa8164631384452384f761185b489a763e114a6729302da45c2b07c1631e10fb5f2178c9de8797a26b78452d1149da475a9914ec18858639a18aada855310c47d4d3e915da45c218188ba2310f0f5305aa13f28fc31a0d54f52f9e10a9692f927ab780bb96e4be4a4fc2318869551f082aa05b48b855218184593d11887de8fc8b9e110caa3ea298cda6552f10cd8114aad986a9fec7fac46d2046fa861e1581e5f2953b21)
(k 7 10 0x5986906aa338b5552294c7cec1e14c7c67b512b6a1f3860c2f12b55518660703f2b319d17c87d583318aa83f311ab02da2ad1d9811e04be6ac4b07fa2993ab9d2a5579a1e07f5447e388fc7138f8888646d265acca93841b965f207c44432301a6606a9c0ce8dd7f7953b21)))))
(br 187
(br 105
(k 5 6 0x1d840e5d3ae86a15e069c943481aae222521)
(br 97
(k 7 12 0x16e2aae96e422a80f30bcd9aec20babdb8e6d71ae830b9b2b8fb83e22ede90e2b0ef2da54e040ec17abb73f51567c9b2bc0888bd7549857346f43dc5721cab7b6e398af9ea3ef8e24dcc730881ef42c205a6dc5c942edc90eae00faa5a234fd61c2920e8b097a15c3f1c2ff172545)
(k 7 14 0x69fa8ea0d111b40d0f0444525178102421899093607dd1a29339055574d721b50aa121a50c3c43170ab565990d1ef83ee078aaa9135381ea72143810526f15a945c4116e276aba8a466380d432aef8e657812f4e61608a2727a263b7c9439818ae7325a30aaba155feccb13638fac7b725171d)))
(br 201
(br 184
(k 7 11 0x14eeb1ce041bd384b31a34508435a3d30e5c205aee043a17cd5d66692101a457b0355c05bd8d6f47c4c2985f32955519888c39c091446d22a851bd0fb084a33114662faf7661384e4655989bda8bb5aa7e6c230b345cc3f289041aae094cc4b23189c83f60b1365e3aa1788a4d40b51bd0f)
(br 170
(k 4 5 0x19fe090a2520d7f284378daf)
(br 178
(k 7 12 0xfcc564d9a40b233507cc0f4fc80b0f69a50ba7f61f9859a95e2f99a47f42085919cbabaf721a96a13062f74e0fa50f63d97da869c0bedaa127f6208fd8289f97d858797980f02d46bc3f17a9cbaa6baf7a528469f5d70424612d54a75309989f984a12918c43ce4539a835130956e765f2538fa26620067635e546ea876a7a327)
(k 6 10 0x3f57a6c6a4dca80789de97a27a82c21dd3f0840fb0743e943c6bc6e9080f1e107e1f7a26fe7284ce50e43c484ac15e7ab540913350d))))
(br 159
(k 7 11 0x455e027021d3f8581f89d2d7de82511058137b08cd81607de8161d17753502313bd03a138848cfc5ed2878d78179100ef482489f9a87e0bc881735e100b0f13bd110d2d426a727c161e024511a859fa3cbcc11bf9c86a0d435131dda884be435672ae8c9c40a184e8a03f44c0b811d1729)
(br 215
(k 7 12 0x494e749351370940626438fa3d467588c2e1fc355c8410edc2c2e4475c2fd62bd54d1132bee42ddbf5055e11d70ba2936a51a9362611e16aaa3b96b93626d56dc5cc6d41280c7462059986a21438c4074257a4db9df13f029abc72a43e247dbe899cc05eb9ce0d54373990f063e0c4e6128ba697a1484b262f561084a585eeb948bd2f4ac4c3435c4ca37a7393d10f)
(br 110
(k 7 9 0x51042264da89f8a202c9c4cd4213847d0fcde8982191350d0277a0cc4e449b70af75410b49c29e291350721202c6736391fd519303449909266eabdd0de9337510a327963381aae2302c068591da8530d2288a6e0eb48b842271f130f5)
(k 7 9 0x5e6c7d1e57a285e8d5bf42c67077571e02cfd4176fd1f9b810eb025db3dd3e059fa8f84210d9816733b8f112cc5b898ac0b26dd439933f5ab07ea1c8fbaa85a1f713953126c1fbaf2bd2672408939b3f50b23)))))))
(br 153
(br 167
(k 7 11 0x7f3603cfebc11e049e67e3047f3f476910383a61070409204621f610bf88a21d13f0f5f0126e0c5043c41136f00f0918a047ec1fb3907ec838203e740f511561f618d4d3884031dc77090f50242d1887db454442267ec603c76408480fa5419d0d3664204816848763e61f6213f04b023141130d)
(k 8 13 0xfd5021d0d245a52048a3f6f24d83c078fde983f116d330660ee0c07824fccdde46f11581f06ea0792ce8761b4eecc843687eea251d03f6761c8484ab94133012fa271089411e3dc84a3e36a84427ef2261a11edf661048e869a714c1f06025454e6e1080d03108489bc8a20f108822666de1fca33f51dc7c0947a886f450fe9a2ee1fd4c7ef5425471103f78e24e8c827ea72048434641c19f))
(br 165
(br 105
(k 5 6 0xe639694728c7673d3134a7730a78111bd6d)
(br 98
(k 5 8 0xc29b13a1858df13e394e6e3a31037274b1f)
(k 8 12 0x3c0687f8ab827f31544db6b6582264e2e4d8170de50691708584179bdf01e5fe3f82f23647c390e5d43ccc07aaa9c069877d3603cbfc7de4c113984078fcb066d0c7507c750f1f9330b26c1158409efb98782a9fcc4c555b9bcd8b8e813179de8220f70471dcc69de9cc2c7c0b5e9cc02e0472730f130261ebd045613fdf282dcc7ccc1414bbe1bca608e6c216310f8423980d835e8e4e6261e016f43fdf2861050b731f3341)))
(br 177
(k 7 11 0x1d40ac4e540c01dbb692a2042d75e4a302c078b8287379079dc0816079d8a727a317414dc0b2b41e763445c144c7410e7eeabd175cc720a37a5405ca8950b16f020e7e76398e5760a062187ec162181c440f03c1fac62b4ec9c230360dce040b108161e05208ad2707ef2e67626da6623c318884b6339a39f31)
(br 181
(k 7 11 0x1fb1d63c7fd91bd840f0fd813699394c2475538d68c0c2eb7aec1447e591e160691e4eaff1a20b0dbd616d0fe3a938ea3085a19e40c6102e4e3649d0c2db48c3647c1f2b4adc70841f0203605b23e7e204841e3f6760fa26f204edc7c750f090301f3a40908f22102c3c4c0fc35cc41bd319a88f0ec9dd54404c7840899d82c817f3f076d33)
(k 7 11 0xbb176070f1d68c0c03d1935833e1c80f89b08477f750b1e475185e6bc3087c4c726998cc32a0f91c477f750b030757f3315a27e54790c2107998273f0121e66fe5e9aad939610b6d23))))))
(br 116
(br 161
(br 96
(k 8 13 0x116e9a820c88394694109f82a607bd06226a2bc6a2256096831f21cd906430b02a6a22a2ea3a822470d88a11d7df6e0dec54bdde866d4d39fb787e2b16c6da237882229afcc7d6c088ff4ac2385e6123f233b061a19c54664096a8a1a9027f6025148682d5150130621c08dadd12a599857a587f8eb4b6131071544502f02aa02f033a5502b3a553f1a83d58aa361ee9433cea882a28afc9ac18f86a0f83e17db3fb06a2baa311129)
(br 102
(k 7 11 0x35007a550be96c4b699a948aa0cc333fdc52aca8820e1060413da856dc44ac29e38552da98489e666d38a217d856ea9eeb703522fcd31a349a8eaa734958f62b1a8fa8273504af9e58a51f92856da6691a6a2a1204dea7ede1a66929910db3)
(br 103
(k 6 11 0xa20fa52c20dc9b1fec1958952695d587a92a057367fa1a2901d2a29aba52752a7514a886db4c1852110a41eacd5542b35d06a208b6e81ab2190641b7885211ab1f2441e29b07351b)
(br 99
(k 7 12 0x1bd44254d70188ae86d2f3450da5e69b01222a69f6e256ac6e974e1a834a7142de0d5b37730819b298f9b4292043c4d734a997aa8579795e8e3e1a8bc5d63886fdb7152bc1ee08a9979585e17ae07c967335e900553b7091b)
(br 97
(k 8 13 0xd66c511446d4ede1c4b4a45e95d055e1a35c12298a41b06b635edd0635d4c02db92fada4408887a9a8ba08a6c1c6f0a6961fe0d895853e9c25a99761ee2787d8516f0d4371502e62a1fc52c578d91424251385978d75119c0fdd73527f44507e81b8b2213f5d0306b6388b4ae107aea6b641adc7153675526ccb530b72fb2937ad85d27cda5d3830a8b7835530d067532f7031c47145d71fd76578173471440394834d4e637d3)
(k 4 6 0x7b9150e0439b70d4436153))))))
(br 91
(br 153
(k 7 10 0x2bc21ad390362191578af0f3f117514428b0889ba59a8908435a087741138ab546bdbc2a83e740f2c306916f95b2a596421a0f4fc038f80e2fa252a9c435201123b7cad87c182e2108e1e29f0f27c6e1bd307ecc16f07d3c479f53515f)
(br 157
(k 6 12 0x5f5b219064f0bf061b3a09e40b8c523f61a9f93b681f5af2255046d179fc8a61a424eaac9d02f9986cec18780dd707a1a4539550dda84f3d1d65210b7978363753d3)
(k 7 11 0x14db43ae08e67c27ae9b45d11c071f0f515a3edea79f1101eda1cd6a1a87b6889987f0fe81fd3fb110c22a8257ea8395e0453e4afd535354a4116c8a5057405b0922225b8dce6540881b8d0fea5d84373938d2f5e0ede0d504d5085c471ad0b1b2820bc10e29621276b4e414ea59642ad01c711f3511752f)))
(br 175
(br 92
(k 6 9 0x5307a9e2f128f8a613c0e2b0213e7c5e2fab8f8860f2998eb9022bcbc3d571f890779715c07df0f299886f2f1f45)
(br 102
(k 6 9 0x67331945ea6628114f5b3159c2f7550b68796b31f0cc33a90bdc1f7abcd2a82214cfe8c2b3915b81)
(br 192
(k 7 12 0x9f315f0f94c128fa18b607e52bf9a2990c4345a93ac3f07020fc525e330291f87ea8ca5fabe0f66ca63103ccc175b4301cbe01c5c07d701d16ac175beb0941fba97a7c7c6c5a998ca62178faa8561b4541b6506c3e4a1a07e0c5b1b5f73)
(br 212
(k 7 11 0x1f1586107290cf304a6073506be1e0ced765b50c45cd71f0a47cc2b8b8141f834f35505e188b85e3eaa2f861812905f3f81a919cd727c54af03061e05ef3060be0c7dce748301ca49141af8521887e7f4038fc1aa81a2fa7b83e0d83735b)
(k 7 12 0x2f0bc5c3eaa730341841cfd2e521e6b914199847dae07ca2c8809435847e0c178b87d541df3cbe6830d731223752266810fc186878379fdc7c0faf9bda46f778d1bf8c0f8881f83570d4f15b)))))
(br 119
(k 7 13 0x5e32d4ccb6915cce43b71f094ca02c7cbf1c2f16c0e2b869256715d4e0c7c3140a9a96e0c7c94ca04f820e5f8e1063e4a650c2de5f021e2b67c830f0736a1ca9b289520582ea1630894a4bc537584fa9af8347d5d542f3c8f26e8117c5f2f305e4b023d1fa7)
(br 77
(k 8 12 0x178d8fc4b5328bc251f4f0e4350d13ed406928f998652b8681f00a39830f0d1763e2881f835b0f07dcdbccc7e21a672616511c23879bc1ac2ae1387c66220e03e5abe29378655b03c7e2129b56e946a1a4a9ca7b881108357075f0f03e940f26ee617cdd55457cc0ca97b50fdfaa906e601ca42fc0d48ea12cce04571f830f9d0beda0525f25f1b0a554c54186ce6de25f307350ae15ea43ca6622bc1c07571fa73f)
(br 147
(k 7 12 0x3f93e3e6081f6f1ccfa98399f18e3e7a60842221b9ca9a78c73d1fcc237889366117444470b43042220d9cc96eed31361fdc1058c7114f473d1f2509e7aad0724fb553650ea3e03f82397503f82dea65e0945b5feb219cc2a86d7c876a06dd49e097830d0ef82be567f252b4bb719b1f33)
(k 6 9 0x3e3b2b64e83dc5fbb25c086e36998ea5e1a8d80eeb4e81ee6d331787da87a378d5470ac297f0f259f0346f95fa986aa9dd91c5f9f0f571bc4b752f1f)))))))
(br 156
(br 161
(br 180
(br 96
(k 5 7 0x2bd363fa20b8cc3e1603815d52088908350898e0f9a53aa556aa096563a511331)
(k 8 11 0x2e9a47cb53b0a3a2e619da453479d908eb2e81cc422988cf031e0411ff2ae8aa3c7e9c1f05c3e26026d36a8f732dc1fd53b05c6a4787f5428cf94c115d03988958f0bb3d3938260f89c42469f29c51089da9848531302e42a75083fa9419af783a811880f50d0b51e17efe53bc3181712b11d7604fa53e53e50ef082e10914d29fe1ca9a7c0f884623e2170c4be40fba19b5155))
(br 192
(k 7 9 0x8105c2a47251116bde160b8614f76ea443c48f3603fef1157838c2054c47dc61271bdc91a50f9b02a1eaff11e942282560ec6c1d0d959c22b1302673e91de78560fb78837060793fc0fbf0233fe1fb7b13910d)
(br 190
(br 187
(k 6 13 0x5a6e67208836a20908224606a854e0f5288e64f52943c2504db8b94d8942c15e51454ae26f5ee2052a16ced513feafe5411f0e23e7307c823ee098f)
(k 7 11 0x26ce618b88622e03ee20f1131091a01cc5c4440fbcfa83ee1ee5078817c1286ed3fbb364682e0fe5088221fe822a104cc1145062e21107de6cbec8d039232a2dc4484154c41e94a21fe26c7c1c85d547d0d83c3f4299686cdebdc9b289362a83c42e559c068fe44c0f155310f5b504c4203d7853d529cc4b96a8c7940698878cd91a732341521e54161))
(k 7 12 0x78d781f8148888981107f81f09470441fe471f91307e46907b76a42387d83e317b11d3d47b0f9c889d381fdd09909f81fd0fdf28260fdc083f68d3f311a1284e20cc7cd53f173de5f65cad43d4b90ff1107eebc048d8b40721475120c1084e047e67603d4a0ba043f59f50789b881ea523d4171187c244d1e440b898151ed85fc130e3be21e5471fe10d))))
(br 157
(br 170
(k 7 11 0x84230d9113f2d5c51429e5c3911388382e3c9c130462113b30b5109fcaac4c6c77a709016254d82561397902ed4dc41ce8841fd4d387fe303d65c715c92ddc1e8661fe4df19dc7e4fc4c3d2f8971b0183fa22bf9f88821059b510f)
(br 179
(k 7 11 0x4b84f5a048e5049f93bc8bee10487e1aea99c9e3ce12957c18ef8e6661fe1e4d80a0ff0d45b8dcbb699873111c8663d090cc7a4f1f6a3740872c27c2dd3fd039075284f7cb92e6ba61f87ec95b903c9755a50dd278f07d38d49b0487333048fd8149b711377)
(br 176
(k 7 12 0x1e7273795ace8b52f9a19cc7139928aa38938762250c121ede239af9839a8e23b046c2f23106c1e271b5079ad3707ae24e1fd9c4793f31e584243c985ca4e3ccd83a4b046e4cc3e44af38894b53cb68151d8fd9c41ddc090e5e43bc226024aa15b4acd7cc709c836132a8d553097104d6e13d47ec3d71d5273b21)
(k 7 11 0x543d44c8fa723c5fb5e00dc4717b46812b5ef03d1e2fd04d4f22ee23ddc5ac797e91ea51fdaf0e515a5412b01fb388d8fdfc078928d32ac78fe818a2b08428f6d7f391c4c21b56ad3278faf1c51e832e1b40d95a5c54729387e8809390249cb434c0f390a87acb851e3717f5f))))
(br 165
(k 7 11 0x47089699dc7c35c40b0624e0d4476ca28472b3b111f710e4a7732a8fe4f1f3e6c8335282e2722e205835dc39c783cc787890434d461199040846ccdc40baa8f20b0e8163e273278f976d0aa77158886c877966c77113043f36c9e444d5742736486e210c0feca2898b877295c764726610c48390f790d0543c89bb94297476f23)
(br 177
(k 8 13 0x9c13859fbc9d816d5338c2ab1e150e669408ce551b8f016d5145c6547f3942cfc731b3b331ca1beb058c40c1e8f81a8dbb8e8e2761087d6a3703f721e1a98a081fa71d85f1b0f8eee52b3f93862ab1f3e2ec7c5d8fa3dcce2058daaa0fdbcdc5c5507c07b8f8ea055a5500b6f130f731bcaa378fb8defe2c1711cce4cc146d2d4aa0f2d41ada07dc7c1e066612c77376f7923)
(br 181
(br 133
(k 6 10 0x3a0694e690cc4c03dd47bc0bb99f87d4dbc0c10a3cd90d336d11f660dd443621ef084ba4501226ee3e10af8c25091e3f6a21382b39ae87ed4d1faa723f8ffaa35419f)
(k 7 11 0x378e35a388a76f38c7cf80b0ee268f1c54c241bed5fae3e8f616f0501661790b9aa05aa8178f1eda172616f1d03f71a0a9e083f50e236124e419425d1b23a982f938dc78be714780e120ac7f4ba823f3e01c845d0384b68a8721fb07a72126a8d4d93892241d5244d4341af4a5c2c8f4b8ba7f91076d33))
(k 7 11 0x68c60e0637cf80b0723c8f0f10d6d13ede4f8381663bb7f02eba379987333390f2de069c8188247827478e8cdc4b5478858435b411fcac21b82764217147063615ca39c57c145cd8ca13fcb9c8421c57c732b31f28397f97419f23))))))
(br 161
(br 96
(br 180
(k 7 10 0xa45f23744252578774e178a4c84ae74354c4d4554996c853fc2045c0c430b18e81155a908cd1d0539b022281d2cc6a4511a89f258aa8e0d424347c0c730f85c18576f91d8432a8f8da66060cc3406270b19c018a736045522a59889b4faa8be24b4321132bc62578ec62102aa40a190a7f82bd382a86425e63fa0480d1f470a5454c0fd38621f539bd1)
(br 184
(br 181
(k 6 11 0x27b812a20953c4310b7db1c41608f8fe7e10b444a5f62a0c12b251f68b4cd1b50f51fc161a9297936351285135170ff)
(br 153
(k 5 8 0x4d8e41242a24d936422515345ba0fdbf544f8fe8e545841f688256127c8454410947)
(br 202
(k 6 10 0x625268cd97a160a9c55e018d236d1292f4171fd0a8b59f028ce8fa33609e6c2ebd0b1f15e42689482b360b85a181fd9b6886ea50b73)
(k 8 14 0x8a5aef811ca45584488291cde689a2ce3129710e626539b94fa3362282614b7e8689f05d2805e0624a74a40aa94a8b1f602f02aa456fdab04b4329869541745dfe51f0ab361486f374a528276718ee8ac188f9d49ba2b379d07f05710fe2a058520b1f05611143fa0f1af02f22058a6940b0ba39297ad1058c263362628c944517884ed584e4694a44f6f1566e9c1fc47d23360c24b184fc7ed825f2389ec613fa529351d))))
(br 170
(k 7 11 0x2389e1e21f90b66e29011335b83024470f5148af12ceafc8986826244c3362598bd891130dbd07f407cb16456c2604f051fd9b26c9e4761031885e2d32386c26424d814094b07d2f11b0990baa8818d494a0c61136c20631510cc6203245fc3f203ee4536025764761028fea8898634e0720e112906d446e8a7342702047d79b1f4b213f)
(br 176
(br 82
(k 7 12 0x2286a3f21f31fe87f089fe9d8d107cc3ecff44f4f53f0166631016fe4711dedca3e23a0c1291c0ab866b147cd3c436deabcff447841cc3d40fb07ac18ed3c41285b94ff45f907a8853d4ac3d92c1536c08384781110fec2e312957afa0a8246c74a44737f94090e2663ee0363e1ee3343095a231451d096093307c66861a8fdff431b502e4a2598a28383112813a28a0da041fd1431191)
(k 8 14 0x5e9fa94a4b53996abee1500c260c062c22bd7af4fc1ebba14c3d4ac9e211c3d4070e806310f52b41c89b9066ea7a8572220c1ca40770af4d141c88f99c29113d5230612d237a1fc8e3a57e1dd26c2225489220f101c1e38ec2569e241922561eab611ccf5448e809830d83ee80ab7896c1c0f5112b0740e2b0120625839105422189bc4740f9bc58a3fa0fa8c7e2a0e96c246c7b0484a2b06526a149222b07cff252361a47c9111d121))
(br 178
(br 212
(k 8 12 0x6718a7d430ce17023384826272e42c2397f90c4711d7ecfe22fbc7251705f357461285cd14b30988e828a79e287b1f55b03f49fed24e871d15508413cea282eabcb566d8df38a27a8252c2517ef6c552181131ca1fa728aa3fabf44710ae2a38fe4a7f627f975483063e063ba3936b0894831144c128bc090c2197f67fc2510bff914bcc7f443228d157aa2d788252f951b68fee4411d84547f6d12ce41bf45c623345250f103e8351cff86131b59b07)
(br 192
(k 7 11 0x77f1280f3e603b95b40ccfecce311d0cc7c220f92c1c3fc072a4427e07f5c40715bf055b63f338c54403024fec62085a55fe378be8d8de20fadc1bdf78470148fbe63fa5199c547f5090623fa1f8a8da1210c7f40709df07bd48308ea047f4c5151f41de909131842230b044b1fb1d02e7e1176d46557f907ab2f9)
(k 7 12 0x13a70723611cbe45f6263f20d8bec1b11cfe265f23e6308cea3212b0bc40189c88c29117d8f9de83f64707ef04621fc3fce70f90d9c625e25380e0f7db13fd061b67184c7bd4400c627f661a903f7724f55e806113f97c8165f617d8fc898624e8f99a2184c6a7bc18df97dd384d824543139070db02489ef4c44845e87fbbc132f9344361de3fa163e68a1b39ca71d50720b6131513f)))
(k 7 10 0x13b4a5490922261c42c72086e45f70b9b5104aaf729442c8248894470fdd7889585b4f70ae1da52b15c278ce6c744c0b51bd0ac3304a886336430a5e53d9442c3f28cd8f89ee2b2e42b1f1f8265f227c4a3e9f223d9067e2bef1b42e1f8c5727f15511135))))))
(br 76
(br 103
(k 7 11 0x20c553aa4cac18a0d542ac9cacec3b1f39d0ad0612e540ea3aba50bec1f95413859dceba83607c99f4c05e9ce896735f3930c5bd4403f265a311cd745bc98919537e68173ce342996896637e2381a460561abe622576a61684c8cabe8138448c731f0d3b13)
(br 98
(k 5 9 0x3f65f6a70949b150951e940f516e94a53f7500fd958a8151b18eb891470370ad86956a793)
(br 99
(k 7 12 0xb2ace85109454132635c25bc4c0583d4ab3a01673262aba9bd442b05a2bd60b05a9f21226beb1a0aa1f75615aace74a1bebc01c99bc15479c55156742b39d28ea70c99bd448d3d81c979fa80c0b104251e4c3da395803096f08c2a01b681de115a451c344df42a8995e529294a1d1024a5eba2a8ab4aea562bc748248888362a1595e9ea91470d14e53096f5b)
(br 97
(br 170
(k 6 10 0x20c3d433e9a89560977e269eb1ea628bd4f628c68830f50621b7b1fa8f3a7f584452beec96023aedf6bb5782f5809e75479c1b5b09)
(k 7 13 0x2c4d3c4af2f51e941111c2c38a381b4b128acdca84f8d10694af229a645c50d9f84612a3b4c825ccddeba802cd8e61f7ce0594a0b189766cbd295042acf87f6662b9cd87ddf8163544c23abd2a0c6c9809f779caa3b9d15e409cd854c2ab61cc9ea25afbb447347698545e829cac24b7bbf00a914dabd1c8108fcaf6c2b6315c4c5613b130d))
(k 3 4 0x5317f266f15)))))
(br 86
(br 180
(br 177
(k 6 10 0x210847ccd610338ff210847dcc2fa47826621fa70a11f5a9d942425adfe85d7ec3102e524218806310fb29f441103decc87bca30b8c4470b9097c876a7a13f0357b07a9582635bd0d)
(k 7 12 0x1499bde5a8844c1f90a882eaf28dbe59a0f65efde51215b02e265105a3e8f356909ee2be103f061ea12c5c4c2b70bbc04bd949a80ac3d46b5e599d8f86b4603d6bc1335171fde9184570fec0852e203d6bc0d149088902a30f84c390f510ea8c1728f8564114889a8111cf083bbb1c8fea8a985a3905a6a0f909497ec2d0423e8239e19f))
(br 103
(br 84
(k 4 6 0x42513fd0342b558279d83750f51d4516f769)
(k 8 12 0x522f705ebc53e09c2e633608a0c8c03d480e95131d60c3dc09e544c2783cd2f43f21ff66caf309383e2db208bca81eac57948340d9b18428d78fa423e32a4183f41ee0a44ff11039ad58f827cd1f42e2686367087d13bd0e409edcfe6d44289ef9d7e21be9497a0f520c4c421b663984fc7a0cbfc05d79180b35145560b023e2aedc415b908755f97a8531b5e5b83dc3305d59cc1713a19a88840db9a88e6518604a49b0d0769))
(br 187
(br 105
(k 7 12 0x1a0e94821932d86c1e21c52a5ee37cbdc3dc8bd25e5f81c2b048ea587b5b06cd4350a2309aa4c7c7f7a424c6c74e61e20290fd2ee2b5c7b931f0ba3ef033606b561b1f07ca451939f69022ae7353)
(br 98
(k 4 5 0x385062b8432a0d2b06a1a7b29)
(k 8 14 0x2cefc6bae1edd4813d9481de94d83dcd7df0bfc461d670d5b0e73649cf81a93571273e49abbff8817126c449357d70863fa5a16c134f9f48533e0bfdc66f444d8e88c4b6eab6769029e90504bd223672f0df7108a1ee23ae499260dd7571c446ce388440f3452d531f041079ad93ad3020f8f6520e8680b1d104b61282da6047f41d091305603b4a3f252fa04a811f295b03eea93e11fd589fe9510c3a3fa74db81f1d091b17)))
(br 159
(k 6 8 0xa90980ba74fc441743750171d0455f84a9016091317bd0d01c22db8763c092051e0e3eb9c163a431710c2e4e2c20b351da329)
(br 145
(k 7 10 0x94e40f10b9529c6a953a41b0f1290724dcc478242c29c79c8441c87883908520f31c43619928587313bffabc8caf38827351b01514931c4d497a4051d1712905531f294388f8fdd5261f6944253462747d952b2745b811f71c5b1f29069abc700ed30352208fa9f23e84b02d22603c4d40e2afa41e36e53074070527f75e3e410f71b17)
(k 6 9 0x13cd80e2d8ce540d5721045d72b8952506addb81b064f8d21ee13916ae047c0e4825f98f951041aae14914410d1f53))))))
(br 91
(br 176
(k 7 12 0x1cae228e9cc230399b2a73b55182b91822a6081577b10e557c6444c845b92cb74192fa47c0d7a47c2ee609e65fd13912112cda530da7d0300d2a4f0746b65296c08c0d8ab7460c7d23e262df4c5b92c7e8c86ccb50f923a6018519f9a7897d8536f96687aad83eea315dd61f531050c84a90e6bea17e9131b3141d399a82229ca90d3a422584c41aba98f826d74081c4111b53b)
(br 66
(k 7 12 0x229494f1e09a9c5d1b1701c29c3df841103d7db7980d948b95c5d11069db94826c65e6e9077b0a62603de9e3c31d38b8fa632195eb12a3f60f92281c0f72e81c84130382b2b6a86548ea4f95389893953d80e776a03de9ca95b219d)
(k 8 14 0xa65b0dad44c4b0763e9c3098e54635707c8361ee2b8862b9798788390926630863f63322ba88210bad4f08264ede81c12f7d56a4769a56ac23ad6744cec1d91d98512dda64366418be53a4e908d329045d544ef9c10842263604b639d1747d387503bac876a14fae3ceea4fc1152d8c0770ad9cc07709d8f61ad58295f517d4e66a3789d898d956628c651e13b39c793a1d2d9cc3512abaa6362e18d6c0735a3e9)))
(br 81
(br 176
(k 7 12 0x274831d8c61b2452b0746b63e8da613ad4621da87dbc4155b1b1d8765f373351f47611038a6e6169a6163e0ae0f57dd308a3a576d0d58c5c4ca3043e7cd2d8fccb1fcd18d8724bb303e561587a83fc2599ae3613910d53a7ed22dcffe720387d2c1b433b21)
(br 196
(k 7 11 0x738846f51334c42748981fa1302edf213e93f9559a8424d9bc3ec57b98879c5a898858ecc1aa75cccd0bcda6811734cbe23e2605d5c866997c47c85a414d1ea3cd610bc849326dbc3ec10b495e21a914c619bcd6306c26510a4c60e31cd9ad381ea5d147d2289194ca328dbeedf639397566d8cb703faaa2518426d30f28861e25f2520b44410a8858d209e9821516d9b753b)
(br 206
(k 6 8 0x442182c44d4114666a223d9442dd43523c49472185ec30bda885c99d29f14e219f16a86a6a218e2321513963)
(br 66
(k 7 11 0x31ab90d6c76108633104c5e9e74054fcd02b69329d8e5401e6436ff6f329c433a0fcc17812f07cd4ac32a52039bcc37988ba9a85a89a9d46fa570d4464f3c693383fa5b348b813b50b8d807b8994d84039ab1852933180e6b1e318bd382194b08d453948d46d074659a9c63570d52259979853360e09ec73e0da18a3b71711217b)
(k 7 9 0x539f66cc653b0a58691705c6c31a7350171121b496607bd388657692f10b36327c6b8f4ebe64209826b63f9348361751b7c83e1751a580fb3a87a8167551026a326290bca30f88a4c07cbe584a36d2935cfe9)))))
(k 7 11 0x4094cc604512a618c44c70da055ccc0395d84576331211af020698ca61e66b92cc68c01c854b022594a31cac0918a353b1988b840e68998c08a9822250aedb026600ee2576129d8cc48475031074b9b11d5c1b24cc7c3ce2583e2b633b498ae616f1a26351be904c1fe10b184f533b88cf3657470d1f15c3f618863b30d8b7ce3e1a07a31f7))))))
(br 151
(br 133
(br 170
(k 7 11 0x184348f8fb8ba0f709132b442538fb82e0c6ae9e421352086262e2244cae1121cd7b01a45f4c8fca218743c46577130d08408421270fb8fc9444da4511b0c2ae5f10c7369cfc0494eee962d8be63fa707c2ee6a6187ac96df55896a7310245c2582dd77e23ad8f898512fc4c7c0b17d337)
(br 164
(k 7 12 0x135e8ac3c5ba30ad463c848f3aa0796c3f13a523ab9a72a04ebc830ac4c15a787f8783713d32bd1c7c794a9c8a30bb697a03cfc76a3a62b474146b42ee23e8e1657906e25682fb068d78e0c3c176d15b461715b06b71f470272251d311)
(k 8 12 0x4f07ec61620cec6e5784277a657bb80fabd6cecad07dabc4c3b27a90b180b9f982fcb1208809110f336d0d018ab49c551f772924c2b475dc47550794a7912a30b805418fe81f8919ec8bd336d08702099b80f138c8c1f18784b1f2184e660bbce9876158cc3c3335770d2507ec0e6a726c2639f1a67ea7308867b216299748e28851d36123c98aeaf145858d3c5eb195c090b8ccd553d90d39)))
(br 153
(br 170
(k 7 10 0x14c251087c6e1e1fddc3d9300f10fe33b81e2c29e07895aa2078eab1898420347ef4c06c18a2a7109f866811fb0f15bd22fd2f421633b83fa0f1613f01e3023f63e89e19c983c584d377911301e908fd8880d2790b283d21d55309)
(br 176
(br 91
(k 7 11 0xec6e5fd00fa79a2603e267603908266dad0da0fa913c3d710ee767e263e60dafa3b668dc4e44bcc910f981eb60bdc7c4f5bd695a3a27d202e0777131020e1e6d2fd15fc6244442166d7ca8e4116d254726da507ece27536a381ef1d783f6da396553)
(k 7 13 0x4303eb60e7d23bd4bc87c3ba3d5d6f21f1f338877271e877330f1fb1309eb3810f5c41317e267a15b3c1391813f213b01b9287ad8c61f2117cc7ee115817779105c255b8ff48bf4775313890796d0786eaf1d86e1bc1c8a9ad8ddb31663eecfcb21a3))
(k 7 12 0x299dc295848e73264487f48e0ec21bb3f9b384895139630ab121f9d804a3544fc0ecfce2ffe732fb26c1e2ee26d30513b2fb03fadd0789f87f623b0b8bff8a209d68a27f661773987838ad6980f754feb51ce40f71a8c0f239581e27b68af0903c47b5321473f1175)))
(br 157
(k 7 13 0xd6d03f4c292781c0789edab6350da303b0903485b40e424f74c8303a76261b0e4240d0943fc12a1bb94a4c09b990d12096f0f330244344908124b51bb85213c254613908f2221ada6c819b6869bc4433378c2520e1f5a0295b774b01c6e1e622f49e51cd8a30f30fdb895e7128c79e5730e81279116d0d042295d1cc34e41c87a2439096f53)
(br 165
(k 7 12 0x7f0d1227f0d1ee0891c71ea78f8730f0f8279fc35363fca2043f721547ef764cc2193ab429a704c810f3313e09e0d6fd214b082e8e2624dbc278d43f427d52909cd91f9de85c343c7e241d44403efddc0f4f2910c3789224861fe0ac4ddc7fd30d1f18b89be03c356c1eab77dc41a86b9906890a41a911b0355a6e4e1a8437dd307438c9834dc3cc40fb00d5b374b1fa3)
(br 113
(k 7 11 0xc61fb0f6d07c291b5d5761e0a03815fc09e04e6d32d1e4424087b68e6eb0d9a78e723ace47ec569c8730f6d0e40f6d910fd848881abb1dc5205fb024e3344eb58c1c2b07927131086ca8e61f059b)
(k 8 14 0x1ca0498ee5af191078946a606eb626bb05016a3276d14f463a8151fe3f5a0bd6fd0d34c2dd47528f66b453c0ab40f01a292709c2cc2760d4368de5b43a8f875353b1d424a51ad1d7a7809075180b75052ec69f191dd6bdfcad2594c034440b036b43fc3c078fecead0b08a3baaec23ba8340489b18380e1d4147f4c1ab6aec708ad6c6a6985845d44b07a3711d414d3c172a05dd814bb98d2c370f079b31))))))
(br 171
(br 96
(br 165
(k 7 10 0x51b7c89729387313332241b3d8f118f12df354fee52708c36661ea639bf1e2498a415eaf1e3c6941eba6379e437d9e9e4df8207eabe29a54b838e2230b2f0fd452158df6de0f9a94a65c56939bcbd0b2953e4c017d63797230cc1441570d6109e464499c573d150bdbe57ad47)
(br 179
(k 6 10 0x711329f84f3b1fb3887a37e747a28cf4bc896d65ad27c8c1bd198811a7fa4cbc73650bee6da0244ead6d0733)
(br 193
(k 7 12 0x2244fe8d680555a7eae263283b752f02476af8e7a0d906ae02a9dcccd4491212ad37a308a0e1453d4c0ec871c363acae2a2ba9d59ee980a66ab88a17d5e8a0e5e44918b80e733ac3d07398980e73093308c2f86c7c46f4618d7d5e614531)
(k 7 11 0x881a130a3a636ae036122aad070521bd31e9880e0be8f73f0727a28a2038985f0717057c7099e908a8579fad05732af80ec28a63a23153c7a27a293e3c90918213389e7c9b106be4e31d7d5cf45463ab8f42fab89e7cc4311ca5ebbeb0fc091d8d83b1b83570835b1b7333b9))))
(br 91
(br 76
(k 6 9 0x16a5307f8928e7c9c9f05dfc175d532334c13ad1a64e7f16a9ab80b56d18237f0595a45071715a176a09c2c0b3b02eb5e4bc0bf15122783cc96a62e27e84893141dfe8c2db515)
(br 90
(k 6 9 0x97963cc1ad8f226234b6be1e44e4f3c39decc7663c87cc2374a89d226767e0f33a5b09b2876ad570d166835b55)
(br 69
(k 7 10 0x8f9f0e269bf96e75119f2323c1dc794f4c532099c54b715b6e0e89175a2f22e96efea6c2ca058ea088596e08ab5d5fc1cbc115fc1c533cb0806be96c8454d503b18b31304cec211bd357)
(k 8 13 0x2b53c540b2301c2adab4c3d4970695a16da16f1e0ec2ca50ae4108d85c2cbc0da96aca30a636d1cfd5b02f5255a719636b314c55237d29c0db3630639fd0fab86a41755244356c842f284c16abfa9d7831d99082e7913ad5715a0979b4e06ad8a9084a81f341a26114bccd3355156cc29978ce41333bb51b4463f82c0e5e6980f6eae2e53ba4568597423a73f04c653b0d799d))))
(br 180
(k 5 6 0x2088f11332e4166d1143fa0b072f04410c7ea95a211313f36073157)
(br 187
(k 5 7 0x45174f03978ad3d045aac120a9ab9828923)
(br 159
(k 6 9 0x1f4b6c70d8a645044cc1da242d94894f95a3e8ec9c2c8ed403ab8b8b68300f4a53464a9cc0e5f97ed22ac7c4e6776a08715c38e00e964b9092eab5f5b1b8f)
(br 201
(k 6 10 0x29ca43f5460f1e12c844c082af6e4b213ad2b1e15e849f7fa3531942088df420be8eefe548320c220769106e77bb320c3f1104440e7e620ec9dce86cc1ceb98462f37b5)
(k 7 14 0x3616be0d03756212b085442d254421b97136511e519f14cab8f6523ccc44510680a3f20693f26f6118fb93e069f9847b2773601b5f3d0760b7569fe9b8f3d19ca8ce8f12f2603c6b4fcce27a4a16298cc3b3d4f0fea606c856a6623d463b950455c21eb3d750177f4535d8a0a6d4971b3f38f3ac8a3f622a3dc3b47b9494603d47ccec2c3b7f3f072f)))))))
(br 176
(br 91
(br 153
(br 102
(k 6 9 0x2fb281c2797e9aaa6db9e1b4ec5b1de58c66f44891d3244541ecc3690de441071bdd04753079d8329da9e586cac11dbacc0f3f12a56762549e6b603df1d2afa12ad37d43cd9113)
(k 7 12 0xede42eda07f4ca6c57f16ce83d530830f08ea6beefebe07cf306b72dd024e2d0a353af28e44f5be41383a363da30f43f343691e914732a99dad8da1f0ede4af668ee473b2455eea66b79e8ee1b244767a0fc36f2176d37d083e072f5d5fc172d13))
(br 157
(k 7 13 0x7da443f3771fcd8ba636399d8e61c5fc1c3f5f0f1cd46139cced7ccd41b8eed46d7906e09e417133830b0f9d08c9d830d82a036e666da75a9c795e05b6bc87a0b17dfe8d6c070e616da39e980b6d0f506291cc6c44290d838bd52a798656d42b42db5e44ce714c6c29b0be80af3c8ad81dc79e9e4c15b9054fac0eea596a73a208b7020f58abe077f4321)
(k 6 10 0x14c829306d7c544413a13d31d0b750503c162b7a5cce9b913b9baa47b5420b9a2407ce9466ea69e2a044cc33021d551b0a18591b686d1107)))
(br 159
(br 102
(k 5 6 0x18e1f8ee04218ae88150eccd0cae36066c5439113)
(k 8 11 0x8320e94dc14b760c6e0dcfc2983a50b10666d1091418d99928f2230870266160a84611e3a0494149985d28338106a8e95f860d22369e2b66785313e382e4b999a2ff2363a4d8cc1c051188333811e4833305b458a41b98dad98e0287d0e99a188333731b6f1350f2573a48a867333054cba247a9e43150c8c433984482361c474bd4329332508c09cede4741cef4ee7e2099cbd4ff29330b13))
(br 165
(br 153
(k 6 9 0x3e8220bf891257919121f41791c55e60a08820e2e06d539e209bcef0607a959073a2120c467138cc2774113d9)
(br 147
(k 7 12 0x26866620506263e06c5f81331fc08e09129fc69f337e8fad89edf06ccc07b998fe1bb493e247c544f0f77c8325c972910c8c4c156c8d9987f19ab41156b7c833134090efc543847e41ea26689a87e811973f9d64b9f35b1f71054098d9981362998fb99363fd8e34f6f92290c8c4f151820b432287fc1891f17)
(k 7 13 0x662739833710cd04417f1433c8e2163050c0ac0f8feb8dfc704746089c48b8ad25de9822b17790239e37155022630abf57dc409987d5a309381f1d171fd0b20c1ea1483d56c055fcc4b273304e660b1f31fc3d44c2b488a4842b0dc279e1582d267fb4a3954a5615c8886ef363b83fc770d84c5c431535d923)))
(k 7 10 0x6d3d36fe227888435e1b97dda2160360a0f55b06c84614d89ea1e87a867f15711302621891846689886e5055dbc057823a169b1f884f1b904c7fbb27183d47fa510d791d5dd4036833f9849ebc3fb1565146413120ce3308e35eb610c7c2e26fe215707))))
(br 165
(k 8 12 0x1ea02b14429e194c2ee0b19e469e6a038a3cf3b858ef1f329c330f1489dc7e41f31dc7e4bec29c14b94d919fd8c42a9ad1bfecb9481f31fa87c4c52830f49e1dc4f8c15bc20c3d65c488981ba32101c7e603b883fa47230f52b02bdea90b6e3ef830e51fd17ca7b86f31fd2be102cbe20f9bec07f8e91f7e79aba93e1f1fa904278b80b771153c7c141a8d8772b3f5a300871cbc5c29e0593c14398d9ae780dd5a9c6a3a732b2393)
(br 179
(k 6 10 0xc27e32846da0cce14f3bb69a877ad5d8eeda7ebe930240a38aec6cd6b29fa4dbc0bc0f5ae206bde38a897ec8552307e9e3a1186a513f336d75)
(br 193
(k 7 9 0x298ab64da0fd8eec1ad18fc1c9f418a42941b8904288a5c526ffa2a45709a70521209a2a0c7cc2ba28ae12a27ede159269e2364bc2199b68473e6a3687c36cf9183bc24ddec6d353f5175)
(br 207
(k 7 10 0x50cc82da9e1149c6613c66129b13c15941fa287e042667e3f64f4116c2621107d6c73d09576f0acb62f8ed446d66abc762608666da6a077365e5796ca213573d15cc4558ae8c7907d5c667608e7a4f57092175)
(k 7 10 0x66c77611c3e5e1786d0915290707c7e0fd5cec2ba30bcae12ea098ca0a4f8bcca28ab84b783f413181f89a0b793607e7cd5d4af38853460fa0839885214a78ee291053db493bb0c28aaf5608742a310ecd5092907d1))))))))))))
(br 109
(br 177
(br 145
(k 6 10 0x2bc7a3e1607e4cc61e82cfcc3760798c633f18c0d8799f938d92931ad5841c08a2e791383a2cfcb561870ce0f7906b3d4f042a30f35838a855490f42c55070f339)
(br 125
(k 6 9 0x496b0cfa602ca19c0430808f4642c013c826320e008af798b2bc7acb7619c3c3cb5803d395d194f1e9a0ac5ca7191101e75e190fd4125569dfc4936567019f)
(br 133
(k 7 10 0x29c5521855011f0078aedb80d38c8584d792b8c20fdb194e1e60282518c649a7364861f55486436a09827660f0260fb7a7191e55ce407b85ad4a707cee26b54304c860593eb5e44303637431f0375af3a603c5b95591b20b1b2da18675901a02036542d0c7c04c34135902c2e5b37950363ee0f03c1fa5b371f794b03)
(k 7 12 0x1102ca720abc3cc04219e47dc3217e27a51dc9047dca7194d0c632033e4f82c3e04ed45aa1a04840f1020f3bd63a70112c1e69f4129c3f46062aa8c450a80ca280a4d38190f2cb5c020f8b61e8aa34b2d453898553f37ea5a85410d14069cbc4b54f81bb8b))))
(br 167
(br 145
(br 171
(k 7 12 0x1462fab4241fab8c612cb8fd84a210257dfd5a2e04a8c079097cac0f16308a2e9e1f42436a30453fcd5687cbda91ea3053a21fd03fb35f7f09ed016966718cce2e3084a2e3384bb0dca59e42e7e8a258eb4b17010174b5689954fe612660d94e53db8c6af45010ebab0a44b2b5ba31f4975b1b06ebf4e1222966ce0486e0fd45a7550f3)
(br 161
(k 6 9 0x319220f161104c7b23304a3fb2907e4fb96cb180593bac5384fae46bc7495318353f94856350b25331718435308bbb21615a3fac2c60ac3d46a0d46d46a791af0f3)
(k 7 12 0x1487f41505abe5c299114e171e35de4b514e2af23ee09410ab7e668781497c8d954d4555f304b0904e528a0a426a43cab3a0d55e121ac786aaf45a73f2bc8f63027220591b5f2a06a2fb2af051ad03cd7655e12079939498cfc0b14435d9293186c9481ec68a33b5616b)))
(br 143
(k 6 9 0x29ca30f1107e19130610fe86a0812e251aec3086845e4293a849f87cc812138680cc8d18c282221fa9468f7f3949)
(br 125
(k 8 14 0x34d4e3586b61e90357b2ef26981a6b79670069387bca8c951e0aa06805bec1202645dc7d4e265a06325de80412263ea70923d078246301677112c1a94878f40f0103c1af4938b697464a265460780d38c81804bc99f4ca71569d79033569d670f919d4efe28c34d6015b0f01e1a00b1801171ec683d06b58056c0fc5c35fc4d5c479498c468fa642b0fe86b38cba4bfa3d3438a4a643e06468e23e990491b2bf1c9c3efe8f119f)
(br 123
(br 153
(k 4 5 0x121b02260b81b2109d3)
(br 155
(k 4 7 0x132aa1b0b8c5131b86eb5ac1141)
(br 151
(k 7 12 0x2b012de9e12ab41a8fa082435012915a020086b18c6318f85f76bf48654e82078a6425dca7032c213021593c5fd5981372522186caaee4cb1a58218dc5c31d9886122180d689827dba4421cc8788490e98598dc4edc5b8496e02aa79b5)
(k 7 11 0x3929c9c2b08a08394555013ca8e5146c0e516dd540a5236e263e2a8aa6e0e6dc6eb5ac0aa3ea7b71fd29e44210a69c55a60368b236a0203947aaa94eee26b50874edc1ce984c553e839ab3724472376a8a0db4c1b134309))))
(k 0 0 0x0)))))
(br 157
(br 123
(br 103
(k 6 10 0x2997eb116544caa12ab2451327556cc45114455f1f1758d809d3c028ace092a8790e51445db511b27cb24f8088129451337)
(k 7 15 0x16d65549328802413500641b70060fa0dba053fc7f420a29bc375d1351a2cafb96d3c578e64c59710d24c1a0687a947a40d28a7fc883a358753c3c44d3881a132e2dc3fa911f2c84b358f8b66b5941165140836e3e6612f8e16864500d6425dc4c025053e8679151661200d0fb036f52b6fcad7d13086ad091b0679d006ae27135937d3))
(br 125
(k 7 13 0x923d128924d0c2974b09d4c34149a87f413a4c880d78921299c3c21892cf5e020deee261987853a44d3e929a493d78926f0a649af0d570915c271f53865d781e53250d5ba3030220f1079e381179af1edd867290254606092135e8f112bcde93019f)
(k 7 13 0x2f8bec26388811bd0903c06d7c3c26127a3581f6b614b004960d5055e921e60de86198091fd07885bb898663d0f02c8600c88265e76a061483e0de12861f1307818067c010052421dac080b4d00a5ddc586b00dd81601f934914aa6288f94d780879804bc92b6a661738eaf4531cceaa3d0f3392f)))
(br 192
(k 7 11 0x3a031ac1301a6cc804cc818d60f81e1b1d492fcfae8993f11784f7f103fc5de3119f0923e578e836b52983daf1301a5daf0f11037500609314878e8189b58270d81d19c20d268171125c9a114116d6e03f6f4b63a11030f001afb8bdd2c03b7130261eb6d6464a0929a0f80822878be376a2d7688cf802431365c25008889f875f4115)
(br 202
(k 8 12 0x3d63994d0b407bac7b8096f06c230f751fd1bd3342225c85249675a80cf82209e117117cfe1c2493e2d3514496b0c326630c6ceb51fd08b163f605f1c63675aa780dd8579f0a4040f25812be03c84095f0f91fb29c1e4b0ae1e424d29c290f0ae1e424fa1c1ebe11a68fe809738ae1e42118fc57c7ec49cf8052f4a8a17ad5da0b94c4235878468fa70dc1fa61ee3c8360487e987c82f27ee59c2fb576a2a785f2f3d39)
(k 6 10 0x14e462f105b27200dd83e20f30262c6b2d05f209fcdfc4129a7a105340217d344f3900918025acf3e5389707c45d493bb0f3f1))))))
(br 103
(br 192
(br 88
(br 90
(k 5 7 0x7e8f8fa2a3e83f4ac7d07c99c06be8a848bc0f048d39e22d3634359fc84ff6b694313)
(br 83
(k 7 11 0x453147cc51507f21fa56314df222629581fa8b5222c448a005b4468b150907dc7f2078ed3fa879547c415097d02a1200646220a84b7fe689a00936a40f924ea4accd5499a22dfcd27533e6af116921032c588d3cd54a96907dcd67f208d3cda62ab4811a59ffc3f4fe63e455418d6d2a23486b8b3f9c513)
(br 69
(br 74
(k 6 8 0x2283ee3e688a8696b07958010f2f0154f35f51fcb788496b0122a5ee8f2a4bfa14cf8c3d58122680e5f76b8d13)
(k 7 13 0xab132fa5c5d0088802132fa5c2eb585a024fa699a8355c3888a8122f0545a22ca0cf342d33483332f0661fb570e114be3c1c038080e123a81cbe5608cca8a1144e1fa831f1a44f8b5a6a427fb4e6a8c8351b7881981c04a4075d335d76c5427c9c1ed219a8f348447bc3e85a16a29262a038fecea56d352228fe41d47c4476e0c4c83e02755f71351))
(br 97
(k 7 13 0x8afeaaac5ab0021e1f203e6ac42d21a53fcf61fa3a81e64f9688c044d03cc9f2d1180d58d2423e21149feaa0f91da8a1fa279b6c3babc50870fd911d8338747d581f242d20bcc2721c3d7f60c870f921c3f423005265d6b03f43ae787c8791e9a16c3d59562ab4908f8888bacf07c8ba076b3141e079aa8082e038ac39781fa45aa8d29a4183f4d7ab5f713)
(k 6 10 0xca2a045322a658727c090d21047d58489e562a4c82afe23380998d63282b75314a6ae1c6b00817b9479b444cc1e65e0041f287152d07)))))
(br 84
(br 82
(k 7 10 0x768182c45d4291b4021a750503594018a49a6892ce6ba92208082e8291ba8398698c042d178386b4b1acbe419a7cb9ae87e0d6689e2cf6b751f50ff09241650381cdad749a92148080aeabee0655e1783ae99a713980e056b751f58d)
(br 70
(k 7 12 0x34d20f7181ae3db1a41e8228ba8076b7186b76d48bd3e403b5bb44d06b9a081a03752fd0bd32178389a03e7ef181a0380e5603888f882d5fd0062d555f3316af7c070097a08012b6f8bd361783ba8f87e5f1943d410d0e6ca178cc1c0184964beeea1fe1d5ac9b1a1a534759d43793b4516b124bf40603e8807012d67)
(br 52
(k 7 14 0x9ba2b6b0eaa27e117363e338223eca5ee45802460146407028df55078f818ba698bdca4040ca481d375c028c80e750301d34bcdda088640e158a47dac3fc02c642a57dc45e42f07750045ee525fcf01c051118c4e9a018f)
(k 8 15 0x2ace85e0e019348413e52574be0a16819cf034bcc5d17f92c82756b7682f71f7258be2f725e785d75436f5508ed088bc5de34f907176c7ebf98bd045d16baa2832218188d33066f75dda17f92dacbf414c710cbfcbe0fa97c807c61b42c5a823585ebee11a1ba80787cbac443307db001a1de979bb44ebe6f211a2c2f271b5162d17b8833da248bc11848bcfec07e30da460d7f71340d3fba16321a9))))
(br 68
(br 82
(k 7 10 0xe6ffecd03dd73ff8047d54232280e66322a8d7d67326c0a321ac4fd613b98673d7dc4f832069201ba85e0e0b5940e150109d3a13b982305195f70e6eacd05ccd41ceaa82482c14cc8a323eb1a06419b9210546b3995302462dc062d74650f80316358d77e46160023f505332062ccd45a259432809d473bf230343)
(br 70
(k 7 10 0x1c19eba7c9de82750b4eab907c5adda5fa0082f5f355e282fd713c38f85a43ef8bd9c17c390e0e05a1c645f00c7a1fe87ab01f26f97b85902e327c904016fb3c3ce87886df17867df00d32a099cea9e2162d9d73)
(br 52
(k 7 12 0xf49c43db8f4478f5313526ce0bc3e59e1059a5d2f870eb3a4e011030597b8221063dc165f0e5254885d4befee0c88a220f900f91f0ce387f8cb9f261e23f14c5438282fb2e2b38118f18c0446420284d8f214f337c2f7478097c65028884205199355)
(k 7 9 0x1c45038647d422c09d482016040e25a1b58274b01604fe741d7bc19a7c904a4408be53e40375519d5514c432982ad775054438bb7011544e5f0c93e015fa1919da4d008a6331e10ca70e1048c7e3b50c7d43c53194521))))
(br 96
(br 52
(k 8 14 0x3b66cca3e0ae682b230185d09067741e2ff20580d46741d544fc4997c245eff21f2022524d2ea48960211645de1fa8ba97c01e388b9a0cc3e19b72289802998c9a25d1f551f508a679d0edb7688faa97b83aa89f802ff21f21fe498222f72900e060385ba8654e83d15cd115fcf13aba0a808984fec820e0380979482a0473c83517502400db888826108804bca4befee02a5fb7271125f02cd6f587)
(br 82
(br 83
(k 7 11 0x688adb83f45baece85481976758abea224341fa671cc423d753465c11e8a6932448ead61633c561f635d4b140c06cce8afadf8d10fd08f3468b7993fcd1133a2837ebe2106fc1fa37ca5e28fa81188ba81c0301002ff219e688a1fa11806660cc352682be245e28fa8034d805042f30bcc0e748bc5917d)
(k 7 11 0x4f0d034da4d490ee7f903d4fc36642c95411790305ba82dccd7674418f80a32aa0f5d4037e66a74d18300cbad7b636c0cdb5d03e9e78a00dd4037ebea1459eea018082219910042322de5d60df40f9cc1a39a683e028c9cd7524418f9cc04018ba2a0a2f071f50ff))
(br 70
(k 7 10 0x68aa45e0064c2b0d1f51155207c2da23e26f72f7344fa0085e0e3ea1fe3ac33520059c4e3e20f92e525f0e3383e3142434be3ea00d94151ccbe3eadee5ee6888a22afbbe808afb2806020bcf4320199838fa87f8028a8cc1c32178fc3b788120f90243fcfa0483e4730ff139f42c2f26800b389c7c45fb62aa05b60a9550282757d879d)
(k 7 11 0x9e60a8fae6875917358a3ebb60a80aa1a7980acca185ee0491a28fae68264bdc7d45e2b8ade208c114bcd047d48410c571c1f51757f51445db08a43231f9de3ea439a10c0bdc150d8e2a218bc66ed451f56de282f71080a076e5f510c9681bf086825d0ba8687290140df48101d3cc81bf6b0aa43b710d8a792e80d7d40aa188a9681bf3f9da9))))
(br 60
(br 82
(k 8 11 0x20b28104544427ace608c146409197343ae897881509eb398aa339e104327301385d634092a813d67308c66321559411a5c27ac19aa866eb0907165cc19804140e321fe0640eaa6686784414d8d1f508c4522dda15eba92648bb720a680ee1068469a32055d40abaf08340aa0a6ac85904cc8ed090146432ec8440e068276856dc230abae68239b132668b05c8c140e11a2c8b0fd655543)
(k 7 13 0x10e31cea0bcd0d3cea4870fad5876a8ba93ce0c46888223e2198c84659432fd05f56752ac074177033561fa8a03f674ab209561fa8aca0bc7d47512c2f3b74f30bd8ea45f0c81eac8554178289a2a154341507e9de829b06e61542f74daba3))
(k 6 12 0x5fe30452f1680a660e9d02b493319014138ac27116fb2968527519978f8ea028884d2fd584eba8f99c756b0a712e3061ea136ac3f433c182f83db0ca525fab77bf55))))))
(br 82
(br 83
(br 157
(k 7 10 0x6dcc4d8096e0f5394b1441fa14c0dcdbe449aa99a3642d540c7d0584979801b903ce200f5b1d74546125ce4021c81c48720100372421620f87a87e86872de060a802ce4f8293e058139836370059a01cabe9b21e96ba36872961b8aa720900cd60fdcd2c8285919324c89b7616012169a0483f4e606de02e4cde01efc8296706ede292f961018b)
(br 177
(k 7 14 0xbcc3a85806008adc67e3addf58ba8a7ea00b882b0b104bd3f50359333b45440dd8ea71830169a0581844140d83fcda3ee1d47eb025961109762a0316156844201bca1fb050cc11216d5d07d5d3cf287939ae9bf0402063a80c020095875050f10b23)
(br 167
(k 5 9 0xe29933007dbdcb087c4d08cc9b2cd011505)
(br 187
(k 6 9 0x13f320b25f275610f808a8119f07c2c4ccf80f16104808a9e42aa0adc2f30f0d832d2424600c44036f02a216101264021e8add4f2210b8b)
(k 7 12 0x184e48b5fdd88a64021c8829f0fdd40dbae783c42c392c8733e072ba75331647c2c00c2dd57716e20f85d27edd849f1f1501e164d5dc5888af05a68196f4fc98a41fb066ee9a1a066060d7d0360c059bca21e7eeb32264520b3f502d6405ba99dc42983fcda3ee02dcd862c6cc0c48d12647dcd1610f10423ee1f11150105)))))
(br 171
(br 157
(k 7 11 0xbcd2ccf721c52c21670b1c40b9703c97097305003720f6e46f88ae828a82c4346ee415a4a7c0c02d88572a1c4572a96735d12cb125d9e2baf7b70df62953fb26d3201370b2312c422aa64661629818420b9703c484e0906c76229ccdc9f13f6f32010dc9d3e40ddf4014db70f48a4f675a4c8025d08c88bf42797592d)
(br 167
(k 6 9 0x229fa9c43f54905330612dd3c4414543d3ac6c63d10442c0f0140f25b346c0f0490dc83f63d1152f)
(br 147
(k 7 12 0x298348a460689f0f1086d3c540b5d8411b4d331b80ad3d3427dbae9185934932bb26a296ebbd63715110535b8d9a20b9f09f6eba4626927720305896ba661e8ad886f3a87e2b5d2303cb21b03cd6ba4c9e8a9263587eb20fe54b81b0f12e369aa266e60b216464c9044c85816ea5db73319)
(k 6 9 0xb10b5ac210f001b703c4ece469a169b8422c405da2a8e00c8c08afaaa4616e4e0f23eb036db999148c648413cb28a6b2f08ab10123159b))))
(br 160
(br 157
(k 7 11 0x448b28902db48c5d059340b018b0e32238de8794b15544388fc8e34b9e5238ce3af4934c35dc0d154b33656122821551ca4044d998f42e2c02eb5c44906fae1adb12063cb3461088d77922a69120601370e33b791e914024e448f48a124c88209f347f25fd27f86c8a5c992fd592d)
(k 7 11 0xd624a691233093122e8a82115012f0711202151327a013769af200554862d1c02c13954cc84590fb8dde40c2a91485b48c158aa363c85886ec2105b6847590599a059799081c582a592f9b))
(br 204
(br 28
(k 7 13 0x6b1bdd8124653c5740c808937726048647e3e854b1092e465345e8ce68024588d74230bab25e60fd0b376f07c11b640cdc0b197505032632324819057501fe05a7c5dd8ea318245442028e4b8b2d92492202ba2ec2d4f83c522028249930733b58849642305916066edeca03e9aca00a240c030bad62a0be5bc04146b2f07)
(br 39
(k 8 14 0x27c24442514f0214f15013af1622114a2b9110a2232e929a2789e2f41135257435b649a937607c2c3207d3c9206ea36437514f0acaf9349032ea160c86ea2524585444041413c2a8b052ea4806ea2262eec29449af16588245408f5c2e3242028e016932e2088202ba22d5e9227cb4b25e8186e1b6b41931241d8966e3e11012908b37067b39a061fb3458c5916ba6e0207a8b19dc82916062d4d6f65)
(k 6 10 0x5f760bb3e2a8e224084550404bc1caf084ba20918a84dbb1624880a0962449bb781c583fb07209752e13e02832600c1c58db8094803cd1641b094d6f2d65)))
(br 39
(br 226
(k 7 12 0x133267513c49a22ebc145842d5e7e72944add415005bf49f0cc655e920795e92015d93f32232600464d91f9064011f9b90f602ef444047cca4230881587ac88ed24d95ecc8b2890b37a33ec9981e22a021a0a0f93c54a4d006af4908b0f110b7650435b9ccc983e047647e54a520b6f43ddeabc7caf0b5ca77620f454012d110d65)
(br 157
(k 7 15 0xa7162d0590544a2c5b26290b4347c5bc58b445ac016dc3c00c588d7b623701e3eb11b87a8b101a50fd0061f050611f058912c8c258192e9b160f96eb802414344b0f80de81f21044b4b15d612ee6c5400ec40187badccc7a1e018b56433116165d0187b8f4242d348d2535d3773)
(k 8 14 0x16584d64f8093e9a4b86e5901666a20192253011f13c0a80c9d89322319125772ec20ba46164f13d3f320593c06f4068b203ca0bc3d65c4f8093546bc0aeec5e9209e12de9923d9051140159114b2462ee2de43143c7c844b8280901bd00532c62a8e198bcc33eb2288c4f35804eab216e058b11976661e4588cdcb2f208c64840c8281a1f888baaec0ac2c8c047c0127dac6e59159b)))
(br 167
(k 5 8 0x12f36712281a920787affe4c848045401ef87c45568086e09152d004d9332f)
(br 157
(k 7 11 0x2d0b011265c3d8084574264066e731adfddf48b08f377600d85244d829371732f611616021100316061f260fc422d010b536610cc1fb7203c7ef437730302c28b9818b25a9ade07133448583eba0a4d82303dec7d620a06025bc91012d0d)
(br 177
(k 6 10 0x211ae802190b0b3162dc7ae6660611411eb01fb6ee61e019b816b2f211a2cbb5fb12d7419859546f8a0043caba23d1f265a222c3d74541f15423451921)
(k 7 13 0x1a22d04bc588c2dd40fc9ae93232125742375030514f01e3b27ede2242dd4450652532569642e4c04030a8e20b23055d42b164fd320a878808687e51158ee7b0c89923d90d1265d34143882d1202009240126acc58b22ea2918bb8b7901e3e420c7762c8ba037fe56ed1cc6e12211547)))))))))
(br 102
(br 88
(br 83
(k 7 14 0x7a587dc22aed3fc45258157f136dd87c82a8b1f70150f0f9116a42417991a2d55f423001230882aed1f15d8787c9263ab8526222b023b9157687dc22db9391eaa068290d2691603724599446161e21fd904ea11c7f8461ee573e6afa96928c720352a468b012680126b4d49da5b9181f251803ce522dc8d3fc7c447b4d488aec072a88b0f70f909cd)
(k 8 14 0xbd5459afe83e4aa12ca0044403b317cd85e0e2882a5ee02c173c1fe0ac14ca0a9b43c347d0683e552cd08a461e32aa9c82b3313c46a3cf918b534990ad94cd2a9c80ad953646722d010da469b2a025146603ce4665e0a96838f895603d7f43b5143c3e5a42a8182d554db31f01188a2a129a0728ad20cce5f43d7f40aa68a3390f4ff14c1143ce45eefab30119ca28796e4ed3524d91e0e4da988b29a3cdeb))
(br 64
(br 98
(k 7 10 0x1f70008bd96540e3e2114a41a4deb09115161cb389a12fba295fd07c869d8c8325f0199b03b1f7b3c0393cf3c9ea2687c445db88b1e333e21ffd7d4178bbd8c45b19fef3a7f95831c78c97c634ff2955)
(br 84
(k 6 10 0x2feaa4149457f53a20807094f9a93f09f24e014cc6745190f42434891680113a291a6817b1a8807630643e9a952b0fca42f0f8ce8631be3eb1f256510f901f33a08afe6398f19a955)
(br 68
(k 6 7 0x27cd95df197e1f7139e83ee27ad0e423450344d45270531e3b5eefc9b0ece1c87dc7e21e8fc41a6b87dc7c4fc1f11f555)
(br 86
(k 7 10 0x9a72004e43d41cdb9053cc1587ab8d943f117e8e20a0931e2319399b1c45e17c481f652d070f72a4d294677b71af82d11a6cb8fa0e59dc6f7260085e0e1077c2f459b631f509a9e602e4d2e11c1a3fbb701c07b7672b0f507b2be70ca569bc60081c76a2816398f9b633f)
(k 7 9 0x3392eca068384e3e2ad2a3e2138fb7880116e22067e0b47fa61a012fa9e70e52024fc0fd7c094f94f371c380578e5c4519af828239157c54b535441e9f84e4e848695a152287dc4e07c4ff4fd34e3872b)))))
(br 52
(br 68
(k 6 9 0x154dea7e17c4f23948adfdc39338cf9a1c99d8e8f261e054141f889182d11a8b79520c8fe57cc7e569a0ab3a23d547c29b7eb5c666c0f0467455078f8651c2f0763)
(br 84
(k 7 10 0x520f908c3fdda758021f200795a65eee208d7c15998c9c8aa269541ee22e9541e7201a8c9d942a84e7fcad30703f103270c9340fb87c84611f28fc43fc23390f08c231f10725fe7e2ab3614c8c958b00755009347c40fbaa81c663c230f40c0217ea8ca6320f1f47)
(k 8 11 0x17c0e6507d8be0fbbf1442d5f004ca569a17d4403a45d432ca9fe9585f1f4e83ef9ced0a83eefc0165cbea22b4dc520417a04a70e1788b72f12f9a88ad3714530fb90226ceaf864016288d1c3322c7dd8b364e8a22b9565097053307557d064bf23f11be3e8e459afbe11a587f317fef92d7dc8b22f7efd41ee3e209667022706fd7655f904f5ea2fbeb83ee123e23f10abbe1f7479d08bdf551a21f20aa4c539e87812dc66ce03ee2bd619c7cd0f)))
(br 46
(br 68
(br 167
(k 4 6 0x27c9998e2a19818b41c97ea2427152f)
(k 8 12 0x718aa534f91de568223a6dd41d94c1453650ec4f37d62a94c5507a09d40f0bdc4611a3a6c4f9cb2aa8f885332a7e1c9f09e6c3fad7c11aa94c11aa916a73614e2c468e321c4151e264021e2a3ac5871b88ac9f00888280f1523ca64600c5a385ee030048e6c01c488f550789184597b9798038be77103c548b27659f304f175e158cb120c8449f2b230bcd122345b8bb405fa3e2452f117601933f0f15bf43))
(br 84
(k 7 11 0x1141187baa80f5f114647c44b6f87dd0c072be630f1f56df581e0689ce263e30bd164089672713326c668b1797c82f0ff4685ec603b8f1a7c8724bcd91c159c98dfdc159cbb5bd504eb3a0472e1e4b8374cc63843453d30bd8d3e40f757d)
(k 8 12 0x2043295856ea258464b1944611888bf1ced7f7b74f322c5ec6fa1192c8bc70bcc8217baa2823c99b6c6975104f6e3ea593f025f92dc5ee25918f8841104bca400f393e482468a5e2758bf0e1387c5bedfe08d0d02821be2a8681bf0234308b36652709c0091a2dfadbf39fce86badccc7b021ee390e2061efc4f71789db6e757d032823ea8a08b2f30a978866b75f9fce815cf18f741f16f0f943cd0f)))
(k 7 11 0x17e95a334b0bc6341450cc334b63a7988a4f30e486db37f88a437d00f915434f30234322af85e218ac98434703b18fae68783355045630f0c62b4500aa3beaa1f20cc129a05ec62695a2aace9d810ded8c439309a46be1e19d1486320463e2752b01d8c0166a6c8f26aa0c80e4f95b9381938c9834230463d1c118c87e6c2ff07554f369)))))
(br 202
(br 32
(br 157
(k 7 11 0x3900f1ad2d071265c870af271fb38bb8d6b10ee3e24387cb146c072290eceaa572a1682d0440cdec43bb58d87245073c2777b12e72498d5500c275e8bb1f08b591272161f260d85a8f1ca689a6e0111f2d1b87014711cc4a2c3dbc8703b33391ea1cbc006362c7b2d1129)
(br 167
(k 5 8 0x7c5a148535a15872ea1fa90ee2de29331563c1405aa83d0e2a88ad60189001ad0b0f32f)
(br 177
(k 7 11 0x4d00d2e6e134e6c42caa8c856221b8f400878a49ba2154661d140f4390e43cb9b80f39b11767232ce2ec561fe378fb84d55d11d42d0f3a268024af1d9802562f004ed75113b42e058c6ee05a1e5dac05c5b8806ec7c08bb57a199c828330f1db585e032379)
(k 7 12 0x1ae2c46045245602c1e8f3906419491c808020d9c52407ac8cce6ee4c0e4ec36194d002f60da69b8370e3b42e1fe1985e1c5d999c87b781c85889b4391783c477c68880948068706e732e1789924dd819265ea453e43a9eb8162e023e0043c497bb197505))))
(br 62
(br 76
(k 7 13 0x2b9b01c03b58019b039380f8a3e08ce41dc5b5bc80e1d43d4a54f35502b664248ce4cf3ea8444bf58a0a164588cdf65039760ac0459236503b3846f214c04ca0ac04ca1e624c0ffd71d5c51c6fe55ec589e1123050304d058b05ee5207010a92e278440b395f2cc39008491ac53e8894b29687d5587)
(br 164
(k 6 11 0x7d100c0b52764381c2c805f45a1d9f40d0e0aaa1a4df5505038f21c402629ece60c393b1f8281c2c5f9f80515014beac2f83870f)
(br 87
(k 7 12 0x463e2d204647556905e0e763ea1ac08f450e3e2aad202bbf0e164bf58a0343f390ed21e00cfe44584a3823d1194b47c4ee0c07d6fcc68734aa89a31a842fd15512a16d676194cc8b2706612df0317e1c3eac1680c22e6c0ec6d601a6b98bb6b008bb2f9343d4d20a178382d87655500c652d3bb3)
(br 65
(k 7 12 0x1348300a6649b5833e34db373068df8fa9a3ce5fd581ea26d6d98134e43d6ac5f935887265f26a79bea1c140096ab42e179aae1c16b9d98faa8c22249c86f210d26d61579cfc2721bc85865290fd7e1c1387e207ce194a4bf0f061385ee39030ca525f87ab0f)
(k 7 14 0xe4a4be07b78de9225d2534da9f1024938998380763269a56226866076b3b066123b2187bc823111785e68a1c46ac3296a1ecc7c2d589021e2a459266f55848c5ab3b40fab117915455a9056ccb44882f073f0f0caab2f0e0fc3eaa0ad010555932542f0797d12f90769a27e644d652d01ede08ec66b3b07bc818be5587e3)))))
(br 52
(br 87
(k 7 11 0x6c8c2f45114ec3c1187b9145f2f51143c393b370f911400517443fc0bd1744e4150a47ce1c77060bf9c2fc39ac5f2f51ac095fd37880497ddbf3a68d9ce08ce4dc01ce58c03b1cab59de28461798a19c3b888c19c3a48282f45248381c9acec2d4dc56555)
(br 76
(k 7 12 0x448caa6299181cd09190e2d654501b4d8b01272464397bc8021d62cac0fc63ecf20a3ccd893158280996ec4b0960a0225b2ef825715ac0216872f1f09324c145aa1394381e1f2c51b15)
(br 164
(k 6 8 0xe7873e83eafe1d141b5f8faa827c554b8426f458a3eaa761d8360b01b481b690f901c0ff1ca1c1413c38fc1802c38ed0f91b1f550f)
(br 65
(k 7 11 0xd22a26a4c2d11bf9a28e7870f901104f5f38960544457d69b8a3604ef23af1c4e2a21cbc468ad231c4ed21f200f1c3447e22019f90f9002520fb797e1c0ae389a4e73061e588642b4985ee8f290b57c2d654507c4953ff8b9060f90f01446e30f88444382ef90e172fd71f55)
(k 7 12 0xcd6f201d34d63e760be3fb0621e0c0c3c038faa8365529809255acec1ef221c2f34e3878d20787cb146c542a865552bb321cbc0acf892ca0283888f8454089cb11b1dd48974998c3c3e44d2540a1f3bc502d65450025e03994447d54be4027a95fd62a69acec00ea5a407f818bf0f061e27cca071f55e34f9)))))
(br 76
(k 7 13 0x601802b7e73d87c87f23d87cd08299c90f9c3c81c685a034da91253ebb05e722d43af8728f503949340735a5aca8a0040d0e1683cd0eca07670b4950302c039ba10049500858524d03c505f6f0e3eaa138558b11818010f92d07216031dc3e5f4498047cf2009681fb234be64cde078a012f21f202aad0b98790047c73050b0044d1cb296839138f2e6de5098aa13f29033b)
(k 7 11 0x1a46f531f082381a86dd34c50fe5a40fb1a4eccd100ec60545fa97c5e7b33f02a23b481f76905d117e46945a381a6b986567589f4bb6fb48fa34a7c97e7d45a9550b5c228552f201e0d663e9a09af306b30e48a26bcd4a7c868979816b885a728fcf06b3673b)))))
(br 212
(br 52
(br 96
(k 7 11 0x7c3229032ba0cbaa08533209e2a9abe1748c2ee38a9c8468b3c80287174e4551c2f828563e389acf2178f87c88a228f8bace1fe008a52e5f8712ece790a9ccd81159d027ea15b899802810f42454330321c3f5330cd298731d0e722a5e0e0e65cd903ae80ff0102ce64c2f588732e054e41ca44382d3423395f65)
(k 7 13 0x1e42406462f17f9a24c04061497a9bd8815df87d93400a2872174e48c292fa297a92e752f8be1f77e08c64befa4b97d34140502b4d1f810660a072667ea5e8a0e1597c2fb5e948be29bf1145f22bfbbe803efdf797c0e60e5cff400e9e27f76721c7c7c427dfb8721ea4f33fba3914ad3595543281ca400c064cbe6f50fb097053d0181603374d10227790724d3d157da3))
(br 62
(br 96
(k 7 11 0x1764c5601afdce7f9e0c9de6b0b01948281211a18ca4ef22f8be075d1508c016507c8050907884e565ee048eaf213b159ce40cce77c07090309e22b1cece7389c7c413221a0c81ca4bf0f0637c7c35c588de46b10cb25fa41e282802d485e52461ac162d748b1af7c05090337)
(br 90
(k 7 10 0x6935f44d690aafa1982b0555691f501a26a7982b0d41015d5f44d2b45633ef8bc2c5ad3061adbd4069962c07c50193f2b24cd306f620c34d61f7ce164d65fa41802565b7e238cb161982ba25d054db3)
(br 86
(k 8 15 0x11804230fbe75f93417b482b691f51f53cc17b6cea4f37d0acaddf17b4c195a049d426af98e32413aa79be84fdbf393cec4118c97da6a400958069d404acff4a915e782d2e8bd79d1a174e48b437d29370569abf0436d114079c6dbf344569acf660a17c99c15828f88322807020a6605815ec9faa2a04bc1c3da34fa52169742922be8fcac2b14d98724b0dc372fb34eb97e39f5cddc68b5203471a6f781a7fa56178f68d2b298365)
(k 6 9 0x485829180e5e01216462d65059056708c240a42d7cc9c02cc84d5f36500e412b1ed2252025a234a4012b031a41a4d04efea4d3783b1))))
(br 76
(k 8 12 0x1df1789e217d3c6a40d3b97e0c2293c404ac008ca5cbe520a1783806848bd1fb0611424bd2ea1cbca417c162401019762c012ca2c3e5a56ca08ce49a26823650b2700a01194721580dbf390607282ca569a5a00e9e673c8489f45b29581d88012b04ef2138f8580929116ca5607460260c7d22f140a90404058e43594b43db28bd745f26e54790a9cf7800c58d65e1601e21aca5a46935753c44d772b73)
(k 7 10 0x17b9942f45833340aea5340300c7d6fe0ec4434181fa834502b054d0541fa3c855060dcd46fa08b5b5219c2f1f83551be9a0377e0dcda44d18a2f5e725526d603ec9b3fd2b0d1948e32c585633012592b5d6882a6b998a11846ca5fa0b74d672b03a3b3))))
(br 62
(br 232
(br 167
(k 6 8 0xec3b3719dc7075a25eedbe0a60c447d946f8aa023e8903044390b68827c92e82521e55872f)
(k 7 12 0x5c581e2a17a2c461b82f743878ec2f3729001bb1785a1e0c3bd11f097292a5743ce62b360583b2d458687e9fe0ed221a9727fee85a8b03f7c2e918171613e514b4241c85a1cbca4059fa4c934bee8914b90e7e1e08824eca6ac10c4f6e13a58787203169d88143878a90e1d87637ad2d45a90725e234384f5f044a4371bc3d46fe3972d8365))
(br 190
(br 76
(k 7 11 0x3eb285e0e7381f98682be9fe826a78829f46503004ca5abe6329f8ca034b4060246b8d8826c580d593cbe80e79270b015162f8e42fd0d652d0010b388681b22072ca1a7fa06764580d8b030f)
(br 64
(k 6 10 0xbce1ae60f8e60a10e8e16a2f780a073fd6719487072f10ff40dcf3f550349a1f0349bc6069347f7b6134bcc2fe7673b)
(k 8 12 0x1369a760bc1c234982aa93cc6701d7ec1f51f79c342317b8e405118bdc23390b0f0d25f60ec0c670b04e77ce1abe626ac6440085e0e6503f0b7505550ed62454d1ca470b0f066ca054145e1f0fde01c7e3e86801db1f4140334b3858ca5aaa1cc5ee069c858797e7d02a0a2f0f873fd83046010bc1c178be9a4144d65550ca3fa071d4bec75cf01c7fa50aa97c4fc1ca7c82339674d3b0cc5e4b8ff4753b08cfc2c2f122c9a63ef030fab)))
(br 70
(k 7 12 0xb11bc6b791a3f5f10e223f0d0392f0f11bc465c198340c17261685a0203c42e2c4b8591916237901a1e2a8e3792fa21d77c930f117858ab0e05e16033b06616870f03ec5e4319bc110d03254864e1d52aaba2871f0bf0e2b36304e23f0d0fc6b796d81f6e1180d0f58bc9762f1f3700f332fd13b38585f330343e1c6f1be5cb59425ccc149725eb419010a96863e52f07)
(k 7 10 0xfb8db637b387fa970f0fc3f0d0492fd0d671dd992a1f87766e307e0ffb77684869a61f52849a59869db79b8073f30471e3174fd7c4c9f80bb7768897a3f6503f652d07007d829fb987e39b281ceecc373c1f892970525c1d5476888bc3f4b828662f073bd1))))
(br 190
(k 7 10 0x89c9772615406920ca5c2dd43926af84975016468b5f3c81b87e8d83e370f588aa382ac58922a33bb18c2fb9301006921187f423790b959b04bcd85806932a1b26e1f658873b20188a5c3e4c0e65c773f0b5f6503b2697c7d94330304403752f8288707c8d8ceaa0fc2cec0a924e422ea0aaf8aa0f632f07)
(br 70
(k 7 12 0x90fb9c24d1376d4c40995e43e7a1b9bad1972f81ee45348bfa691f5044062fe8875eb3d0f90ff1bc473287ce5cbf0e08a3f64649a5c371fb038a8879733390f03d260fc2d7c179e846172e00f9c1fe039c9bd18c605a1d7cee1799c1c137df2eea9321d7c142d4a8977d43af81f0f3ec9b2aa80387b1868878892606318087f8ab2a05784aa370f215930f39b1)
(k 7 9 0x1c0bc1cfdd4079f81b3f71e6af81e4b81f266e0de4e8c033292e26b2a292e4ab285e0ece268b19331808ae68d60f0d8de6ea3097654525c97650bd1e0ece4b9bcc62b9ade3ba25e1c1f24794c1f1137ac54cf9a19f34ec6dcb8159369045673b24da43e4339784b839260bd62b9a1e3b4445e1799c1c07d841f0b930555d1)))))))))
(br 97
(br 177
(br 181
(k 8 15 0x2a2c8fb805e54cbb420c38946aa0aec585bc117504e5032308ccde48b119160620704013f9747fc11d39582460a1d62fb50c0fc5562c660ea2c8b5513a68ab4d0ba5ee6a17833c52f885ef7e2f8e5899d85ee128a4baee02a98bc2ab62a86c274ed60ba0a798b8707e28e3b44c8315bb0741564f4009bef2c60cf80ff0f1783958c105394020646038abb401e417310f4c0c8ccc5ced02e6607fa55e40045c3fcc282052304af2bb8b19)
(br 163
(br 161
(k 4 6 0x1ff261764c5d2b0f30510caf171d)
(k 8 14 0x8b3a85e562fdecdd1589f22510f9331875970658a53b7a83dbba447cc0b3aa443c89bb87a9443e4c5102c3fb51a7630ee2f411d4161d8404ced4e7a0ee553a1318e9c0f27a54c6a2163a98dfc57458c85e27c5c39f8ca0f47425c39fc515f14cc209bb9599828a3792e59c4f410eea3490eed63f0b198b4d00b27c5a54ba5608b137b22c3dad460e681334902e669e0b260fc5643fa33580b47716303))
(br 145
(k 6 9 0x6c544e051243d0d5742c992549c1c3cc57ca80b0bca839f80583b380e146542c3cd8402d4657043ae0882f21587)
(br 190
(br 82
(k 7 11 0x19ca9a1ca460601806ceca920061ab60329206e082a7dfc03046030d054325124152d82a86821045c160ab8bf8393e198293e02d1c660a8627c742a231708c64048b1661605e7fce6926103d21a38587a9f16060795)
(br 73
(k 7 11 0xfe2ca24efe84a5301cca927f6128e69207fb0594497fe301738838794d04038b7824a24808798284a410946a2d90da4172fb8f2b6430f06413a1aca5818250f064ca1ab957524148c05818ba0b16ed)
(br 64
(k 6 12 0x1740e5c92803370047e0086935643d194383f0c9d80d017b6947004009f93e034d023030f51086a588f0700b4b18b2014f80c1c41404d6167940c3cc129fccc0123458ca493eed15)
(k 8 12 0xcc7a68340303cc04011f70044a3208c4a32268761ab2968e4a80401690047e4f80d340708c04352d8c01094025ee3040d77257f094174d359650c03955327c4e1f8ac9ac5405d820b809ca4a06128c9193e3a00c324b162285104a06b6ee660978c77671d1762c143c0e646060c316395348c0d057414e2c0e54016321a0a034cc492327e2c0c946b03a920b8abf8d6194101838671d08e0b192319c663385b53a30f305019f7))))
(br 208
(br 82
(k 8 11 0x3bb789f261e663893e1fa5a08162c953187e10f94ee6ede46255248249828473f82e0802babfa54fc643f1074ece2379c4ee463488c7683fcec5d5b5903d73769d8c8714f111c716591265bcee1e0a1a2185c4e4a996767a4a8181e868280c943ba2c0c9308261e5bd0ec1a749aa78a44ee0abad601874798b27c3db782b7b807054f80a324f83a0a7a028034923177f4a81fa05c2b3abea22c0c4581afad98065d07714dc2169434d)
(br 64
(k 7 12 0x1518c9ee9fe054360c1d9cd565b6f1096060a93a1c1500c1eac035b830ec035bcb0f502a9a438d62ab74a10fb2439351f7425cff744d3fd137bf2c8401bda1c398767c03711cc1534636b51)
(br 73
(br 52
(k 6 11 0x7a5d00e7e28974c695c11943817298ec15342da995493cb05d160dfca0aa353139da0f332d2cef74b14ac19266f5103)
(k 7 11 0x79031f885b0f248281e43ad8be643adb4a7f91e3c9048c0a9e61d90e079aa8054d134d4ed7cc26a1caad23c90e0a1eb19d0f41e13b584a074a98c0f6f03054038b875b8310e0641674192281485a40bc3a8c42b62997cc028c90805590baa6d6b6779600c0a9a01534aa019da88b725806a21f3a1d5ac118ef96d10d047ba516f035b37))
(k 7 13 0x2d8b6d22c8641db14456f1351096c3c7d4628796c2daab4a798b62545dc16b03b0f94e87818769bba0057f0f14c9f2d73b4d35a8d583367066ce5500d476c034ef381fe7fab5882ff62c5832790f0657ea4aeb90d4c96762689aa20871623039d156ada4152583cd61bc3c9606b70604d590fc4652c2eac8fe9519533bcb))))
(br 82
(br 217
(br 160
(k 4 5 0x458c849292f58c0b8b03)
(k 8 13 0x264c11eb5899050d0422e19011c4012e9a98c990d030143f16fb02d3e051f1015fc43d0f42d3eed0844b168e76a2c0c8b41002520fdbcea01471da0a7106ef2d7321a9dd05bdc0d008796b99209da25c58187f97b8355080ef65250b7846c62e88c06990d014150e8b80802ebc159c990a89f29f9473d0a4ea11aebcb5ad80b0076b268e8ea3f330504a1d4d9f67025056b3d046169f01c4625051900e2519014469a0741cea256b177f))
(br 83
(k 6 10 0x629e975d44a071fcc07128fb9da1d0f08e0ab21a4f88e593082a695e05010c28212c376f8bf29c412cddbd2a1646ed1ac95af72544ace35ea82581378b03)
(br 160
(k 4 6 0x510b458c84b69948a2c68b03)
(k 8 14 0x2e8943c6e1543f46e0a0ba081865932380347230d024cff6f4eebae60de9819053cc182a7ad60d47dc0a02c8c64041771476e28f705acb21070464028c808ee35082662c8c8376f12bc91a2dda063ea03eece3d050945c1707dc1e0a1a0e9fcc3ee9f1e85d344fc588c3d118941465fc08e954211bd94846a16f08d8c3f8288c340eeba073a82b380a7a23847bd7509542521dc1516baf2d61cc8c2a1d015b))))
(br 64
(k 7 15 0x3da84032ab1817eef89dcc7651d582ab651c7c8aa3b0ec1e61db3ce8030f35b831dee63b0061e6b7961ea318c69e2a3398c63b43cc55bc43bb747e72c01b7dbac87cb29a721c9a00c349a871ec9ad28e7689b3e2a0343ecf7a74a34c060100c8b028c8681a978726ee8970358f743197cfcff43fefcb1550e5242268042b9fa1c02e9855ac9b32439ac9afe1bf4c92630351)
(k 6 11 0x4714c2e53a7a8b3d66149164c238965dc5bbfa499828470112847a48c81ff820a3951ca21f9443e40354ec696d39506cce258bad819181716ed))))))))
(br 167
(br 111
(k 7 12 0x1f89244904c225a03c14bf89b7e8527ea4197699dff0421a398ba79821419ccaf952414cc0781fbeb303fd1a609ca1afe26110507f0d1482e56663adca265a2f42e1eb300d773abfa54378d1389032504a5263238251304c1769472358e2481058347f07f87b4c14045b8257f830f0943d451323d2405a390245132d57)
(br 155
(k 7 10 0x278d6645446a789c4a5a159771a8f0e217970d6bdfc749944841612ef04b61c431b8242b2e886df0e03dd0c3c8f0e2d3090bbf87f0516da238bf84878e89715208830e5a220aa268202647292492c4946568524b1215844090d6fc5a64763711d03)
(br 188
(br 116
(k 6 10 0x11206845c40260c3c418496ab81fc3d524cc27a080d8938bf8921c47f50c7a222a0a0445c7a028222e66094a4de129047e614a84a52aa4084a47830f892f)
(br 126
(k 7 13 0x274e09d844f7022632f55295f79dc5297fa9ca43b8a47cc079584e957ef6c83099225626816c6a38a05e1ea353b5194f3a31e2825274feadb4b3b03fc1a86bf87c183f0952cef2c2937dd04cfe4302e1eb2a07f6c2251f31da22a23b4448f2f35293743e6089a8fe57130d1b)
(k 7 10 0x660822e5eed0ff00a2a33433b5fc0e2220a57151952c629695c3bbf82899121d224660dd79a19da1d0ff0146606c14740f882906af12fe1e1a6382c1589024967582c4cb46134c3d5d898cc37158d02cd371012922e7198492660842e1e71157f0fe09158f054d)))
(br 67
(br 96
(k 5 9 0x88b82e40ad8609aa4896ac2504c182998bb050b70604dbab9022bc180b826b2f89)
(k 8 12 0xe856a70872b19ef9a8281bdd6585b52929821284b221e75f2a36574331125704a4a76306a55109f80b8201554351b33872f04b1244a38822b89e258c10e240c8f054d09240aac48e6572d876902dd18e8189c4c8e85a248ea6876a38ed47cf19924868480d9901a564a12a398c0e82a486622938c6fe219e097b581a5246c145b0e960bc3cc0bec89405934dc0d94b587f0b09051d0056b1b33d3))
(br 210
(br 34
(k 8 12 0x3dd6e1eadf6cfe601886bbd206d9898099788a25f6521ffd6c346c24998e23a0d57566a30265e25d068db581aa48d8711d034d1f70617b46948ba1b6f06c132d0d04a57756b01a0106c5415342d895e4ce0f301a8e5a0b7022712066e008828a8bd6c6cb31790c381070e171f73450c147e22a07f7121c0838ecb3c1828f2172f3305c82bc85b13171b688673fb0942b05c738818e8135d828922191c7c576218981881872f890f)
(br 56
(br 192
(k 7 10 0x1b2f35806c14cd240c870fc43c0622ea1581f5c5d11d8222b1b00692198b4444d74018fec743c88b04bc034913ea448780a1c1d2491c0cbe408a491c079f2a34bd74d32381e5fde520d83f0ff1304f3c04cbe4f63607e88884f1afd0edbdccf7b2b0d)
(br 202
(k 6 9 0xd5e4d394e521e34bec2f2f1291357c06f3d0e0611751fc3f836dee7e7b012687e60ea78442d47031121e1b876f)
(br 82
(k 7 10 0x8d6f3b806045d43c2f100c5f2ad64d2b38cf66f701f6561295f8c2b6f743045c603f4406561fe1dcb47e21681ca8684d7700c035783622ea4d2b37803db0b4b92b8187d876361a1ea225da4680c9a388884b78890315d1c2d1286606221a0cf946b8d291f3)
(k 6 9 0xbe7e0ee55dc00d2cec1e26d185f0f832b09ad33704e5643c187896766e8a44d41d88ec2921e0c3c7ce7407e87aac178080c0be752cec03a33709c1201d187b0378d3c40d1f30f835b))))
(br 45
(br 96
(k 5 8 0x2503e4cee25681f125178903035014388e4b1204a02110ff0fc230e2e5eed)
(br 76
(k 7 10 0xc75b8091143050025e1e60982e8604c06dc115b92c228689bb8e22f4d2860657472d08e2f9d07985f023b51c48892d1788d2911a520d010ad34c50357ccaff0ba78115bbd090501243dd9c12278a0981ae26f63d880905d3031d)
(br 116
(k 6 8 0x1ab14c55b0ce0a2d112deae7c52dd98172f0860a2a219dcb46c0892c920a57156b3892fa7)
(k 7 11 0x7bed93fe11c51304e9c094eef2267605a534e3b09d982f0f31685ae20143cc5a1ee0bc238a2e3636d66262e826534e098bcec178798cc8309968dbff80d97b4f9c060d574249dba883dd296b06d1e0d84cb4a70d92da63789828558e8981a685b1b05367a60d8ecb69617cc9e6b66b05a9e65f34d130d090bc06698bc753b8d524d300d24a5ac776992434044920d1d034d27))))
(br 116
(k 5 8 0x4097d3881ab014752f830f08e088b978823057dfc431105151060a6601b25034b2d)
(br 126
(k 7 11 0x18a2a221782226ba17924232a1047689889a826c53f04c1f608e295ba82f1fda36942f01a3574379accfec538d43f5060b445fec7bb3e51b0bec5e2a30bee0f74a40882822251b01227132d0d)
(br 96
(k 7 10 0x4a48378992c485b23b7972523a144473f6f05407f9a8feccc7f1d290100c0a83e53c8618abe2afe0a9a0547e2821f88851c49124dee4367c48710ff0156c740c343c85b05090ac122e3a034860de7852fe0a3141424542f3311)
(k 8 11 0x1d8363be739c0c62b5cb469eb8262e598a82833d70b81a68135b09a26760cc14ae0996886cc5b098d868360309266388e9661b090d31424d3e882e151b0e23a069a3ee0bf9ce703194020d31292061a04cb40d84c740d349c088a8132d652b809eb8122a272d1fc2d3f8a82a6816edc96265a570222ad305094de079f284b1a5e0215c0b92c0898d704d6c147412a487980ebb8696293cd3b031feab132d0337)))))))
(br 56
(br 232
(br 82
(k 7 9 0x5e806ee6a1fba9da0231a120216cfe3a890301535bc2249469eb89c740cdb0d4f6361aaeb585a2f0665ed330828094825e30fca41500ae3c64a816fec37a06abea36128dc3eda6014fcc7f116b770d)
(k 8 14 0x5186dc7be6284105558da8c246f2fdd83610e6a37ae28e28881a2f409d90571025769e6f8031d0fb9140d4380f8c1d3f30917eed1c5db5809129681bba5801a069b3a6e2880d5584844d46f4c18a12288a444d46c08887096f13521e7479035bfd0eb706044bfc6418a4be7e1da22525f35ab0f2241499a24fc0da346a52d60291c4f23948872243ca4d4043a80a52c221ca4ba6a25112f))
(br 221
(br 192
(k 7 13 0xc21d1c92d20940c731e40c743c43768a8061f74398c1b1502503890f2ca3a1e3e256249da1e01bb4ac0781f1ef806650bbb45a07dc6c4e07a18a888113280a063a07df1486651501a37a6125e8dee561957bc61121f50f50d2695a788032680a15248695e7803755111a0285dfc74832d291333c1fe03cca5ac079498c0489872f)
(br 202
(k 7 12 0xa6245a31b585b0e16818876f14df82a030bc16179c445bc17de81e7e248be34a41408b78a4051383cd0e5e5716f120f32b81e628c7664ab7c898e81d68670d76e5a1aede244c3882a243cec8916af830b7822560a034d)
(br 82
(k 7 11 0x8ef60202dad8cea0c2f60fb3fd678e3c61b7a045da38d88a806828480af2178b8e91a034747c48d83234d63181836de24ac38db61b1fc7e64f103f3c3ec340b3b4ec57af63bd063018d71b7805bc85c74d1588a80375318830fb0d892b0f5)
(k 7 12 0x588a8aa1f555b482f8f8e293fd563bcadc7061e5e80f7517889a87e32b02b87c3af9f8768f154be3b0ff630630f3449ad0e5e588a82737d30fe87830f9d0c27b2b0340f179f98aee3c617b2c15838d01f5e5f635b0f5))))
(br 192
(br 145
(k 5 6 0xff029046313dc0f3295d6b2349e26303ca4040f0d912ba2987)
(br 82
(k 6 9 0x1b13e78ac3f10a4ba0a22044b42b14828fc5ac1582a68292d0a414042b5689438b39e47456db84f07122e82208bba3d4caaa272d03)
(k 7 12 0x9a318183a0187dd0ed26304a0589071b9031d0f036270d150610087925fc0fb8aa0bb40ceffe1e3a0291b9e92073ee560378a2a07415da1e0de981603d0c545a1681bb67dc05b56d2aa218f3062ad5878fa8880fb6593a1c55d103f5563603cad51753458c02de4745a52220781f8a1d83c9cab1b43958064de3df)))
(br 202
(k 6 9 0x18c0b178111b2903a5e2716b1b587557224bc492f82c3889076f4473f750bd3f3088e9481d2bd6b181863030cc112b054d)
(br 82
(k 7 11 0x7e203185c61a0e8458ef401abcca1f61840cd6953958cbc40286825891c4740c054de304f120502dac9a0ea240e34ac04b6f123296818c6d6028b535dc0bee271687d86c340ed7b1de9123f4abb82b6de276caf3a937441520e249c3b3a834054d1b2b0f5)
(k 7 11 0x31b9878c6aa6281eaa3ea00f8eac17f9454ed03b1ae32b4b3705419b9a8d2c0171f7c3e0c6305e762bc92561f61d9558e5415888575e5f011d11687fa3d8cbc44d01a1f8c875e83f82a6af80a3f5e8683bcb0b60da2c60781fb6134df44893882a024e39c395ce8c6019d9bae32502f0093a1e35c75e5f5b0f5))))))
(br 221
(br 34
(br 96
(k 6 8 0x178b8fb80887b82a18a86b0f70d616710502b3fb0582bc87f2b058bc5c74115d6aa3e22d914740503dc1343038101ee6740c38030f77f8389)
(k 8 14 0x339f8e861018ea680d2398d0631c48744c1a8a4c712318799780d4b51c92d217cdaf6e83025655b890a45b47318e8981849691443a269aaa07e47e0a83cc5b1a0b585eca40f36f055a6130d19c132d0362a0a9a1354492d30b4b7891303370bc14ae83d4f96bed898d3a528803a52889d983504cbc4512fb2904c346c02a4f1a5bd750bb4a526ed60fe64f6949056ea0b9497884730d40cb47303ee6e0da18281aae0363ee2e3d2f1587))
(br 117
(k 7 11 0x9d3841b7218d81b2d04c11430517bf983f410084408a182982895717c39124489e7f054d1d405296b02ede1ec418dc540948e5130886809b8d717176ae4097c4878892d01ee2e17f1624bc06c4ab8111fe3c43ddd6170509)
(k 7 12 0xacd2d304a6c8942c04bc2baa8063747094011b824d6ca0495aaa5763132d768032b1aa8c0195d38b65700c6e8e0b6aa539b81a4b4824959282284db8be5b83570f1d45212e0882293f0c2ba0b12b581781128097c491e0350d31b8b382d079831d98984b8966090244f66b403caeb4940c7f18a121bd3c5f66fa60a0526e6b051b20211172f1d)))
(br 181
(k 6 10 0x7f0fe12c20a05cdc02848de983c5eed0940482895dcb410c6c4dc5370f61c5b4fa81ea7834171424ed0f15)
(k 8 12 0x174a40a4bcd61c2d0541534652b8364541664ca57bf10d21c9a0d426ee1a4e1750413bf80aba524d04c56bfb8c7e6121a02529892f034161d841c4242a5a0a4bb4f1518a120d89e98295c05238614f0951ca443a04170f29352f010c5b7095d84a3a0244a04a3968e20142c520d771ac7109471d4b0361c77d766e3ba62a84a12bb9689d09168943f948347f0b050ea160d711d1303)))))))))
(br 157
(br 151
(br 181
(k 7 12 0x46b7c9871c6fd14d84252451069b2614304c765b8d6f13f8e4e03dbcb90d13928e8de48a7c4f1cc792f31fd034df229f7707f4432c9e6451c4cb412226de1204dbc16861bd0c378e84a98911321c6f09533d8b)
(br 190
(k 7 11 0xd584892bc745a8e3b94a9e4a521128e1fda9b889e6f32bb94a6244e226ee4a1c51c04340f306e265a29c593e47011295c19d282c03b282177940f31b1cca23584f941b06cce12137b350355c19c6c741b0f3af49)
(br 208
(br 170
(k 6 10 0x1f909a61f308fbe0f55b3703d44357ba01f261eb0634decbd4f3644582a26e57a8ea20dc910f23534d9109fa786e1287c984487c99b2517772a3805279fef423250d13)
(k 7 12 0x248d453449c40143e24a61fd4f0a2e33e08b130f5d4111cae23d7a4c980e9ba0c3f38e581f4a1c4247ce741fef48971df09ee2120fecf7dd2348982e21ea2983e956c6909c3bdf15eb6139669d99097a0fe4a0a3a3b9680a07e8eeb64a0792b2202a9b8c48ee7123130d))
(br 91
(br 244
(k 6 9 0x1240d4f318a28ca57f41f2b63609f4c4d4bb3035a224dbd445f30961ed39d293701ab637af4bd0d3701f55b0786afe807d3e2922068faad9260d374f30e63ea123260d0f4f39d13)
(k 7 14 0xe9b8df16069bd5c6706e0c7a0eaf4357724c984d6f24a887a3783482672bc1859675b03b2f31d399ba38988919c1866e622cd70537338e87867c55384f4638ac83a8b531ea581b9491829051dd317ad3411a81307deb4cd34124c98cb4b0f8af413d32916c15d24ef2c4969d99a61aa49a20fb77130dcf))
(br 82
(br 226
(k 6 11 0x97a4aa823505a6bc48023fa9f0154e6445a25840fb1a83ddd049326092ee3f235d28ee00d2ed9caba0943c84a44e9284fa6014d5245bc48823f1fd298272523770d)
(k 7 12 0x7ff8315de406bb85991472d1e8558304a4689790e72620bb91cb57dc7703c6ede578969452949a8777f10d51c356c05bca7fd1b9aca489225864d04095dcddbe340025a89412f4417799933944a529ee6471308155a025225b4c3880a38e225770d224d32ff12d74d3c52c80a890f6f4311a5152b582d2f325b4cdc8d5522445b58f7d23fa45a9a464c41772f40f5770d95))
(k 5 8 0x461aab10452c2156ac5b076ad2c0d16d4f96ab53776981a5749))))))
(br 181
(br 123
(k 6 9 0x1ec3886008868e1fe1c424f463a18c74f2c824f5045448f49540b0904e1fa8339dc81640a4d6413c8a69e8710daf002863d2c93ec220564916b774113)
(k 8 15 0x29c187c460a9a0841c14303dc0853d25640d430b29282218592553c1c70d7872ca193cf40b0f88a75e12b5d5e8612582c50b0377ff62879640dc12501e2f31f317ea455ebb8e2c9e8e8a6182baa78e43016123782e1cf62c23abd74538b14c2559150a62a2e8e8482a60abc750c0556474f6ec12e08915daf096ecaf1e8d9c157dd8350d1285ea9b9ae83e6970b418b19bc841091e84ad75780a01c71d9f))
(br 176
(br 82
(br 123
(k 7 10 0xff5c9c216470ef1eee34102c7a1aa08e620abf8c15cfe906a8e0827f6994f11ab0a7f8fe802e51853c38b95842b77412245904b88e5011c45e72a5638f1a3877498ed7c883f2d1109340b62a4c936f0997)
(k 7 12 0x242cb212b5ce50865d041c43fd82f605cbb38127a661cb828209024c12d90d671c7a2a57803f8f071cce4a639dc161f91ae88ce363d1d050e28e0b3447a15128e8160bdc138b06049eab8bd7b72867d16283e233c184b6e3fbd2129ca5bb7f8785d10adac85bb7409bc8810adaca984259970589))
(br 91
(k 7 11 0x5a1569d98a66e5e996ba19c386eb121cd7370fa5105e4c50e98a0a1e61d854b67407dc87a2d1c6251c1625c8957df22d550487054f41e6259687a9160f3169462a5189e6aaa60bf4dc19c3c1882f241c487d2ad8e92d8d8772aad83c2d03e4bfab636f65c9bcc417797071670ff5c9a22b4703da616be6a12d65160f6cc362a16f2d67122d21)
(br 190
(k 7 12 0x15c358b0be012083b82ce05804974103a4b838e2c9e828a5154d56c431210454010a8d6968e5a6088b890b2be012d47183ca873043c11e1c670f1fd1121efe2be010511c71214b982ae823e231c1e62d0b56c3d4c12f5c6972ba08be8f4a338fcaa0aac8b4158921b3)
(k 7 12 0x2bbc8ee5a821dd4a355b1822a3f8d5267449210516c5b34908765bcb0a5059d0146b4b0143d6e0c21d6c422d4704a8916e2de44b0a96a0843bf89843d2ea1d64590bf061f4ab607ce996420bbe4383cc5aa511c1e62d52ad867096b6b20a2d21b3e3))))
(br 161
(br 170
(k 6 8 0x11220805376f30931cce0f30dc821fa3a1c4721892f0544f239680f37b0e926472dd90e5899371bb)
(br 178
(k 7 13 0x578582a07bc788c0fec21e2a8f1d472f4d110a380795744425ea213d1ca21fd9440953c10ba519129e38a91234dc57ace6602c0b67ef8247cc5ec48c5bd671fd17437223a0a0e82a10c4898af1d099f0141ff0414241ad782cbc3cc0fe92d068213e7c93411508ad6551b9126f30913c151fd2b472d)
(k 6 9 0x12a921229a5ad94105a33a444789079a4ae9a80dc15cf89132bd121332174360a06c15846baf4917a6c86e2be5150d6738f7472d4193)))
(br 156
(k 7 14 0x974aa6402b72122e4267d43dc2084c7d8667a7938c82af0151e2420912049ea38a96af804a26e48947089b909af5f03cc7282ef84c3fb8c3dd82793443cd1212079a243a3fc5ddcba48d311d9e121de2c5b76be0fe87717e87f62c132d472b10426169dcac3bc58b6ee5c2c02d0c145a60a24dd46a092e60a884dbcc2434ee53c5ca7e087a10c48265a8e054842d1341e36f)
(br 116
(k 7 11 0x4a85a5231c1412505e404af9be7e2c4195d7c5213e0c42a76f8913e2a5ac233d7c526a85a16c4f2a092a9914a780795af8d35fbb0b00fabbb2cc84bba76f3f041012a78e4331c867ade0a0670dc19cdbc14cc2095879772cce6a73d6f14c587717ca8498b2913d023d6f89c1)
(k 7 11 0x15f3207999613894912654891681e09a9f3c13774114e488992cb42d994f079615d3fa4889771ec1ea3528f080482998a72f067061f125fa20aec1787983b9287c4e0807c492abf847f44617264c80f3e5410264a990b0b52a0b73e644a9e174d441614929)))))))
(br 187
(br 102
(br 116
(k 7 11 0x408005455f7c3eeaa008150f74f15c2eab8a0786f5115a68fee6ad214cb45f528a45114a7bcfe8895f145bc2d5d915b03f53052be63f4369cb089af10d1122a1ee450bd54122021a2937bd9ae154d6900212815bb3)
(br 96
(k 7 12 0x8a430f92feb484a02a7c556c0fb81f7194f95505e78ed20aa24bdc2271c3e44b9d1d9daaa1fe6f98ed25537cedfc4480add58d28b1b00f71f512f221136f22dfe628faafead9037e2a80115b1ab13)
(br 156
(k 5 11 0x69890dfb30d88f25af9b48fb9645414060b823d7d24136f9f12414061202ac845691923)
(br 176
(k 7 10 0x139909e7aae16c2a75054c826993aabac82e8a72c57133b15da46475065024b232b818173f3244ac7116cd3a238a58b95938ab5a3120612dc4b3890a828af59025a312098ec7f69192301)
(k 7 12 0x166114b2c6599664c04229d96649e5b48c83d930300f74f22964042ca78f4d2062640200d980396d23209796135934af89f82609d996eb30f51a118fdfd1ed23205b3d4089baaec49231d55c114a8d52629250315a56896dc59c98a414179dcaccbe240994d6c49979b482e898a4fcc050c94caedcb429230155)))))
(br 117
(br 116
(k 7 12 0xd7c740a9cbc5b17dcd4e5a1be0d4e2fab8beecd70f4bb62e0804174247dc2e8fbe3a4b98b6ab0db52a78371c13061e1e87ac15b002b69e20fb8b64f3ddb1b04a9e490929b2e32d742fe087ba9d382837b4822ba44a78867a0a104bdc3d091058441c18b9f)
(br 156
(k 6 10 0xdf8237808532ce081f122c94e127a9e25f2c3fa8f048212924c904218782574436089282364c87dcf67c3d0249f7604cfc5892082861e3391e2e3ee6084cf802258923)
(k 8 12 0x26576752642589264ae5a31dda78254f06c12235d490b43dbb02b1725015743c3a97784927329c6fae2e90dda1eb2221644109490244413751f8a6409570d04a1b16a782b1b0d00ac20d46f2d746382a24bb13c971429035cc0d13d12ec6c08e381aae5a6e5d83ccd757175a20ab25d893d11122611259f31d4a31c4d76c23a9582879a21f83c056887ba780ad10d8b4341b1f834050f5d0901)))
(br 107
(br 163
(k 5 7 0xa71248b099115c7727c5b5845571788a60a7c59f804a7c18bd3e0389)
(br 145
(k 3 4 0x3d75094250f8987)
(br 181
(k 6 6 0x34e8c031f8b593e570b4c24b220b40c4c96ab9f81fd5b9295f3e065bc4f750ea5661250323)
(br 91
(k 5 9 0x10e759f11ea93e9e01a48921d76cc80b831e80d0b2357)
(br 82
(k 7 12 0x5715d6416ab895ac991284abee12c68ae25951927d34190e8eaae46a946f611af2c940c0f2644a325915c4a062685749128185759094641aa48940c7d6340b6662c4a5ee15c4a0601abdc5752eb5ad8ae224940e54fcc57128ae2506d28ae9f04a5a234481c7a81d4481e5bb78c950ae16417515d24413841e064d16c86956b252b)
(k 7 11 0x75576fb14425d12c42b8bfd5a4a1f074aed0254134ada8c6b0c9de582bdd40c8c9205a2c5a955713495032513e9e05a2c5a95570465f20e080c947c4ac2502e4a0616ab8d21dee876a20c2b7ba24a6544dc16abbb60c0946425033bcbe300c16baab80323252bdf))))))
(br 163
(k 6 10 0x129b2e37d9c2e326438714f15d2b088278f98642d019399002a2ed0015b1d5786701710910e43dfa9fe8021fd589767e419608fc5a43da8a7b0b79824d3047e249115f)
(br 165
(k 7 12 0x61234aca517b7c0b1324c2b29550ac9337d85f082614959b312190f010aa0f29378263237ec8182b0be561e15d3c4816b3718be565b0e12fbe5e898e10b13d24add40fb07a44ef261d87f3f3158ea5c4fd9296b00c2e2180d838e359e8c1018b918640fec2cf45fc12d11)
(br 161
(br 111
(k 5 6 0x102099f9852492b0d2ba1e60895a59228988a11692d)
(br 123
(k 6 10 0x1a56111fd4885bf0868a4830a4fcc22059798f987121848ce163fa01fee213222604ba43886c8a58c29f905256e21153)
(br 115
(k 5 8 0x35be698482f15d7b04fe360681a57a21a9bc9d1a868351d295d)
(k 8 12 0x1d471308d43417c9a9481230e399c091f995a220602d9c04a58110b6594e1226065e63e62187dc17af0fcc560b9c4a4096f1bec2d9c7f4778f66e2eb585d6b0b9c43ca417cb08b612de1c40c57ad9c744352d8d86c8871290cee13718e1ee670f01652ab8a05c7dcce373e6b90396035c49f6bb0858a6b30ced761133f308d295d0f653a23a9be1cbc439752428e95eca4439a9340fa50d2b89))))
(br 164
(k 8 12 0x1f4aed830ec0687cb00616a500dda6117e960c43b98ef2c21cdd4407d2c190ea31de5f1ef8b606d6c2fd3b5303487451ea5843a2c598a3a1e0b7c25f3fd264874befcb183161902c9206a2123071c7a63892ab125e058349e2082c514f8b00c032785918165e4697c870187a8d4a2925608d740e85a64767a190e10b1d06c2b0b230d0dfa167f1bd3c2b0254d24048e84f17531756486460f4614f0b8b0313)
(k 7 11 0x874c80b4f0f5c4460472c7f090451b438482e2c35538122f1e924f9051204844f443af993d651f329a0fc1a9e2c8241e225f0c3c63093cac710594e2189b0b78160c88af918be412f052d6870c82f170eb7d93d47112c5d1e190799c203c7dc342238818e8489e2388fd4d4ac09c696e67350b495d))))))))
(br 117
(br 192
(k 8 14 0x411fc353e4f80897cb8ee4094487f811e3c10467d2574278fc4872f410fe1a874905d0f119f751ca13e1c1aea0a0258d0e119f991046298a9e20f4bff6c4d46a71040d1f70acf46c894c904520cc4c412b0d184443c04f8492b604d078e1eb217883be06904ac230e0a045350f3e4a0628789a645f1204a1e59130fe1191047a47dc61126471ee41794847041482089054a4f9f01)
(br 202
(k 7 11 0xa9f042c130b786f054908b1fd4fe0afdd86324ddb589227dd863bb182be44b1cccfa69729f0c3725707b0f3ede4fcc87e29f7503f14f93b4dc1405142efae02e380a7a126bbb11049751329e116f03c0fb7344366e520a1483cc4f9908cf8ce0864c22633331ccf620c21fede634fbb01)
(br 197
(k 6 10 0x1110253e732118bd047e2208639904c12829a498a48214d2ac4414f010fc47a233e2b8bcd64d15c5e021acf53e3f111bb)
(br 156
(k 7 11 0x97494c8091d110043fcba482c88a66bd4698887ba7e38719989132e2172f7329e3793d3e227a04c1221112ed7c1a0c70f58d1103cc07a86e3bfa4e084f0fcf0574560d0fdbc4bcfb04131a41e42a54fe3394de6086b0821974941)
(br 161
(k 6 9 0x3f812221485e1089cc8292b1d21e069b89bf82f77124c9fc576148122206f48fe1191b9c70530946723269249b74213f01222a69f6f2f4117129c1)
(br 116
(k 7 11 0x957630566df084ad0460a98572efe1093c4434366ef7411abf821f35b836f1c6922d83d1a116ca09bc1b06f3c16c2447457c1b6c821497f06c4435745b33d3fc1b07a98a42560b6428249cb75)
(br 126
(k 7 11 0xe50fcd4b8229c7cc1a114f071130d490497387d8220fba2524c74f0f9304f0f6108948830dad98e3143ccc4f12b130d250a710461a71f34f225264eec1325fe4ac5130ba3d1241b8a26b63775)
(k 7 12 0x1feec4f253949e24c7dd258221887263f415d0f417f3c87cabd5d13c95641104d8e43413a43f8f8e0866820823e3828613c4d3312308ad7fa210ac42278e4a01b6ffe91f89ba83d110e226821ea6415f28938e8221889283d4c89baac98e11208411375090d))))))))
(br 147
(br 173
(br 192
(br 82
(k 7 10 0x96ba0740f15a20e2136045d55a6341281b4479458ea463601806ba49928043fc4589a46371abee04419996fb045321212a081240c498206dcfbc42be533032f7033d671104ce1920625ac33b8d3c406e795945cc5f7448ccc71d177f0cc1d45e285cc899804aa3613c4f656ba3484a468fb1ade4a47f00c9e6e533106817f4cc482b75230d5b)
(br 91
(k 6 10 0xee413f81e3b0d86a68fe9314877c60ab562e4504606376e1daac36ceba05c6145ab07f4cc3a2c185b9eccc2d878e818346dd48329c2a8bd58eaa71b2f101)
(k 7 11 0x7083428e7b84876133c35d43fb6435741487e99c717501e6e27b690131c19235348c5d63c5823c70555d23170c8fa88887113150e158ccbc40daaa1da404bc34b988a348c9da9c0798654c0d89095e7ac290a43f475891ca4b263db8c22bac200c0d011ed743fc8256398c53b2ad58558762c1867ab19cdfab6366611811235d0824a171e46ccc25770bdf)))
(br 202
(k 7 12 0x102735c9edb260b883671932fdd80feb3a65c46b57866e3264988d2f71290105d5e38cc81b730b888e2086e4af73225c51410bd8d91e1d5d81dc17f175f21caf5c88982b97f974d13c193302e6605ccc67042b49808e569a783726399589e93710375)
(br 222
(br 82
(k 7 12 0x15b444208806212b0de4e3419c98e22ff0d7f0347b578773f8f292c984a75069584b87832f607d92e1e4aaf93006ea561fe24c377bd706dac25178d0cc564486c7f14492c984ad911a2435fd7dc3fcb80b1d25264330314c1b3345b983bed819125fe1b6b610a6068b44d791633712f7)
(k 8 12 0x93069269706ee9b80d7301e2e71372b01a691d61dcc175cc34d61fd422b0dcf3bcb1ac5fa378ac710d030eae70f062357d2e2bd124c930ff4387f970fe1f261fa114acdd3acb81b0fb2dd065f10f936b16215aa8aa37ce49a5c565f0aebc3c2aafa68b8562243e4c1b6b0890f93030ce670ee35615b2c3622c44a13081a1fe8d93b9066ce8971056d22e420dc399b87c984e9ccde4f7493d11ba8a5fc98174d5fcb04aee5f2ba7))
(br 102
(k 6 8 0x182be06dbd84b6118645c5919ccd12e219a2c095b116cee212ccc322f1f604c4d23194481247c4ad912e206caa668917b9)
(br 92
(k 7 10 0x21cfebef63d8197f0f9304611818d806e201864968408a1b7b936109a1901bdbbc7d8eea11acf61fd841d228487c9dc92e60af90e49f0b89b226e5826bb9fa927c2171f6052f6ee609c64c43dd9365ee47e450b797c3ddf9545b8b8bf1f5730f934f1)
(br 82
(k 8 12 0x619770eeb7220bc684c99a2d7dc12b58041ab7b20df65fecee2032cb05bb928ba4d2240dc4fcc01b8b64371266ebea3b8d3647292935dcd90ff366357dc97105321480846890371052d6010cd121bb2b77202416ee018f6e61738c9812330d38c35f2ba91b260d2b0ac2b49c6806090580666191acbb81892f701ede389bdd5e1ab623dd3cc3391a24bfc498bf2bf9f9826c6b78223bbf868f68d384ee910cafb833177f93b94f1)
(k 6 11 0x1cae3067caea3bb78e27f3d844341ff84357c71819cfb8bf95d4acde5f056be110d8fb0221a3bb787f0d5fb9)))))))
(br 110
(br 82
(k 6 10 0x469e6e1efa40948c0cddbc359284fcb06c2416339986404a47f1ac1f77e3517e6eea1ec6b321abf8363a021a1be6402c1b43116f1d4d)
(k 7 13 0x5d8bc8a0cc5212963fc098e216962843ce8ce42d3966e8bf96022bbc517c3ef9c1e17eef6d44e91d6ac011106602752f351a4846c1117eec2fb75bc45fcb03e40107d9157f8aa2a5ab0340ddd6585f4a1bc044f17ba8de5fbb519d3701f6dea1287ede43af8343f0684abe1f60345202f7ce01b3ae637bfb3))
(br 145
(k 8 11 0x47264a0cc46d9415d0d933410e20846b8266821e8826114704cd1216ea225c497612ec413344e0b7c386e0f4386a9f93073c3d22acaf84fb902c7cc49879648d040bb72161e4a2205813090261236de05d7dc7122af744639b9548de9c529c2a849a8d9481fd7517b27320853dbc172f42ef610a894c48609fb79332607cc891fd7507ce4c2c40c4b04155c5bec0b096729332bcc1290f301)
(br 194
(br 82
(k 7 11 0x23162308b114d0e50e81a78864622d6c2343115d6f0038b1120dd9769f9902c5902ce61719111d67187b7818339925c2c1f9059488233107ac16bad610c440fb1b81fe5f3321d8661efe1982ce20fd03bb6d15b066062fc21fc461ea5620a641143044860597bcfc8e5414c87f9cac17f6b0d25)
(k 8 13 0xe3111b2dd71088cca5234113c83116f4c85629cac223e20346f030ff2941135c1df251c48fb03a223e6b63783a9f4e1c4e6dea3762046fd3918cd04116f1cd3f32199074a1fe0c1ea55d396d3ee56539823a222fb90c2aa0eaccc35d5a9c115b1ddf250fec6f2643bb6a2019c1c3a8b797d6c37a7bb0f08cbe2780646de27dd84fbb4fcc84159ad83c2b20c360f33870561a10584fe252d6378526f4f03254b))
(br 96
(br 208
(k 7 12 0x35769e7f2ec417113e82ff160bfbe2b0ac4d042e838d2f281a0ba9187345a089e1dbb1744f269762dbc443f11e403e917ea7a7c933783401c4a79989e0d5999035829f11411794f14ae6352d8df5672a64de35b1473e93a56cc51f51d8689998de5f07c47f4c8986c486095827dc9c4ac0c1589bf8684313dfcac0361111d25)
(br 201
(k 8 17 0x1489e8276b5c2583175cc62914670600a675c7d45d04a82990d0086a06b60960402c8fa4c59d4b4304a6b2dc08fe306737f01732018d47eeb9e0689406cc97b8821accad84a6719c329f219a24321eefe7e609504ac4c451160c961ac94ba3ea430d52eb61fc60ce6fe08dd4020c9283332413f3082999314e7852412bdf003322591466e21bc6c757f1d118484345b7a64730c8063a4a224984532044fc27c88664c25976fbb)
(k 7 11 0x4d4e20e928410742d32ea0cefe3a4b9e082e220a7ae8e2035fc7446ea4fcc8717f19ccc042445b89bc27818742e8591baa640d05906569f9c486a66020ffc21a6c9fc7fe1930cc166a083e10d7f082660b358f708c1af085884fcc944c2299d12737f00c744f579c48c1185905746c9c434520cd12190d0e23a52fe02561283b5e5fbb)))
(br 201
(br 82
(br 176
(k 6 9 0x2c81269d47287f92a084a221a9c53f2226f41fde15b024b2861287fcc93260929120bcc7cc3882d9cbd891fd1d0ea4a8119017f)
(k 8 14 0x1d6f40c0212eff420aede86c4a10574d7398d8663786cfe3a02120e6ba22b2005a28a39ae8cf48193387e803ae129057417c80948022dc18b702eaaa2e81d4b175bc409ea302230ebade89e4a061cc94c105918c902149697a253f8e809b822cc8081635251429e09e7f7420252208d4286bdc948252ba118664a24f86640f51f99cb9e16ead620a6406dcce25ee0237271d7436f4d))
(k 6 11 0x6c8a4826c83a99af13d044412a643fc011bc97040ba1a9367d2f2845077c4f9041d116f1c4043399091c413d45c4044a410f7273211bb))
(k 7 10 0x46823044682e21bc0c09aca0aec6f5d8e803750b606de469e1bf0420aeaed3c0ec25bc742eb7918880637e086e1fcc141df0dcd659135b1b2060f227ca8230465fcec34c14f8d9034f09ed64606982d660ac8e889284f7109e0613f7c19130d13c44940d2bcbb894f5999)))))))
(k 7 12 0x2e0d0322482068833e9b3215e06018467d24894f8be657443cf932033114c89f187932116124446190ba48185d0587827c5a0c397ba82220806898af96244f24a8c2b891d031240897ea081a6b125347dc099d8264da7190861f12b0a4c13f8a082f7c199840c820ec64821622058bee1fe07ea750c20ba88216b6261e460662941872f25)))))))
(br 115
(br 92
(br 167
(br 145
(k 6 8 0x31d18c71e314a46cd68580be29486a16632f3011147b1b0574a0a5565c941b59e3c2f9338b81346fe25c9479ad0b39)
(k 7 13 0xedc0bc4938025b4ab7cdf658d6198f50f16d0d4be0cb180105caeddbecf5f704d17497f18d6da401018012b6fb3d7dc035b19405b081caa587f12d18b47f051320a00949057f171fc0b46d609749df05390142ea301150011b1b2031591ea0b15d4b7d34dc5c0d9380a6ef231852ffe19096079a269bd1d6804a48e40219058f))
(br 177
(br 190
(k 7 12 0x60127b91ea24aefaf98025e20096c00ac802b6f66e4a80ca52498c04319c97d805390ba9263017b550bb7b1ac982cd9ddb1b583bdd85804fc45814ee9636404c13cc58754c3cdd8043a2363116022ed0c431d9f154d)
(br 163
(k 6 9 0x12fde1f805971fa6e580a031c807440dc0a8b4d970dc0fb0fc9f8433fbdb5c987bb100e8c3fb2080746b20ea2e0461df63dd07e761f4f726308167f667636b2c467630151)
(br 145
(k 4 6 0x398dc2b57e217510b39)
(br 199
(k 7 11 0x1004140600e2d1e5fa004f23a009e50d623626802b61dd34015b170ee9af26e002df6cb7688e163624c967736918023a008a9b8f8802c05ec514db107e2161282c0a031e00c0253476601534d6031cc86050ba8c0bb101df)
(k 7 12 0x16c0b63017b0c65e2aa0bf523ba514db100a0b08bae059f4d1c8632739b5c7845b71b98c0c8bc59a17e96cddec319df44a29a019fa587e22ab225596290f70d64a8b461fc14d63901837cb28a540bb101df)))))
(br 157
(k 7 12 0xbad61394c12064b8ac139ba742534368bca612077cd5309124ac0c3d8097ba529254ad26021bddc1c84cb816569b6205e1b552c43e24309390ab62950104e122b4d8f00cd92680c2c06d0c244d370f71241b8dbf895168c1decc6f9a00b95092ccad2c8c01d8806926f1978e375d5302c454907292562f2fd146ee05e580b77370ac02edc6f52d12fb399759)
(br 107
(k 6 8 0x4a5db184a861ea4eac2549974dc2f162120a72124d4b2060144335013168f320566f16159a9288e2386ac20bdf0148f7609494d)
(br 117
(k 7 10 0x4a992658cba2d9a46e158ddcd2473048dd1e1b86c4a0f7a314d64290dd3fac216cdcaec4042482d9bd8808248c5894404bc164dc7b2eb117412be0a723883f715f158932e1241415d891947168e658257608d8c04370ba3e7d4449354d)
(br 173
(k 6 12 0x4d0189a730c8323f61ee134dd1414eec123a008e6725e2e2680419030616b2f72d8321fb0f72282f2b5525064bebab2135ce3c936e927a2036f652938fd1a32e931f9b1)
(k 7 13 0x26d88022e268663c392695a394783a14d8979808255937bba5872008ba3c5f1c958728f0e4ac7c4b1175677c59bb037624f80514ba12129824d9f13212deee025772658948725947b7b0a98010672dbe11e32b1010f10320212520cafb6849f2b6437c98a4bccb153012f)))))))
(br 107
(br 151
(k 6 8 0x2436b0ef89c0d4a5843527250126b32298a6561394c259410d6e8c351b86e0d5b730345b1a8ea5439028929b77513b59)
(br 156
(k 7 11 0x836992ca67603e2122704e126e1f20fd1b05683b119e2b3709e0cec06a2d1d2e3e73a1a42b83057073ae60141f23e204d881746ab04f633a6f4a0acdd3a45938653b3d06e6d090371513bb9a6a41f722c9f6c6d44048be70669730ac2717cc26a40b1cc960cec048271d07ab1b35)
(br 171
(k 6 9 0x945d590535d05b2848537302b5f4b929756453309953229a484828e6450ac039be588ab63d17693422fab4ad070b092f)
(k 8 11 0x2bc090b1e92e95ab5b02a4b5b16d4a166f463492ab61b42c3ead958ee9d9308d8e0c4d8f8944b66ee6048f49704f9683630f9ce82b250592e2b9514ad80701e545216a255906d216f2c258353094ba966a76025831f17304b5b1ae58b7067612813ad9def8350954cecad6414f9cdc737d056e6659d9a906370dec4d3299dce832979a7986d688dad15f1b152c4bdc65138f4761b535b090d))))
(br 157
(br 98
(k 8 13 0x2b4d2fd6288afb6600e4a2a12a29b8128315815cb8fce57c6b37a88afb26019621601a5ab0471a67b2d063772c3e3c61c277cb6e8d82a533d090163a298181646561a00497092902c29975f00c3d14f14972f8d84868f981bc695811caa5c2c0e525f00c6eb3f8ecc2c8dc54ac299e82a29e5e28486d2ad81b06d54b202ca68e151f12b0268350c5556360397c3d6286d771b0d5b0935)
(br 105
(k 7 10 0xd2e617eb444f621146c0da2aa84d22aad2d58d60ecbc9c05d1058091b3141b4555ab0d1556703b277f68a2eda8803958bc6c0d009d9a80581cae542b039640591814243414d54b256125fc16122c836120a01c928a532f3918a0b2f015b)
(br 101
(br 72
(k 7 10 0x205bab333404ee9bc1802031c61a01a500546a406eeb5404acc3504748684a5f06be9bb988213c192e06f1adca3667180d4b2d139b80d83007af67b60482c01bba594c5e71a88be6b527602d52958685e179bacd7ef6c2b418d72fb37d0045f30da955)
(k 7 13 0x1aed337137aeb10a672be16cb897d73500762a27612cbe973912c5faeaa17b8a64114d57ac14c0d3e48296e60bd542766ecc5ee65fa1b8820dd04fcc419324b98a808f56c43402378af01db5104a2316a585ba60097ce8e63b3545))
(br 104
(br 72
(k 5 7 0x492f72587aa609c5e5309390341d0a968a657a2d9c9c041b43474548721a43095303)
(k 7 11 0x2b67024567203ee4c04b302793012f14cb31a5564e38804dd9cac3741b442ff6789656d16713e4c72ff450906d532349a128a05ea602c04bfdae6ece3e73a03402a602f012b37670dcd145090152b17a982f370be66e55b36700c37670b51426743924c06ae945319c4b1241514240f73a12520a84e1726020de133a1591612ce06338b40615ed85a039d4d51))
(k 4 6 0x28a7411546ccec049a8d8ab093d)))))
(br 117
(br 98
(k 7 12 0x9073700e6e56159359a01d0d5a15a6966cc0d15a522095808860e6e4a1f4e40215a68020de5d3494eb3580e9a7a3584a024da5ab024929fcadd42b0d0f54a5200e7236868d8720d3d093846f8294d25640681afe361496607a95869280ad86b5b0ac2b6fb589a0d0357d4dfe358356c4dab091b35)
(br 104
(k 7 13 0x279f2b0e64ea2046ce37d8456a66f3a104ac146cd9c2fd5528e61be71442f45ea95938296729859966532ff0f117928b317b393d2976138b59c36c20962c1b2f2b37011cc3720c6e4ea24188283739d1b44a029c84a27015b59)
(k 7 12 0xd60116996a509b973a4a026756418dad453a3d0c65f3115f47d268fb8272c00a02578a00a896cdc5cc52898a51b32dc785e3f109bb39d0fb0dc01511a80d8303dece764cb31da4ea25c9a85f158d4156d2565cc13824d42f0fb85e127a00a9a01289d66a5b5300e6a4d3d17035072f07e25617a28b6864e098f1b)))
(br 167
(br 87
(k 7 13 0xa24814da9a3f9b434048ed8471b713818630303c5b404008f88245c6d3d37c326f9243f5a61a806b6974651806b404895b4190677c12931e056295ba33ac8a49052fe229fa9f8b8ab458f2b42b17cc69e2c5550c513bfa4849c863ab6c85d460b8d5af14bfa288a0b93928a3c5ad012f)
(k 6 11 0x5b738112c2462bf8bf4b746009fc5c7a00802249ca29781fe7f0e4bc0bf14dc25a3699a62d0e76d44830d9aa28d2179b9cc3bd39dad0da4b036725eaa0c97e80da8a481a02095b8f))
(br 72
(k 7 11 0x2946a970732e526ca5c46025d42981928047434049caf853049c8388947434de06018bcde299a43406c4178a62f0939018251d011727c020084c7839890561bc20ac741fd5f17cda6a926faed7b0201aa64a3943664d7012d1d4da7a00434de06b986d29b10359)
(br 62
(br 104
(k 6 9 0x5feb30fe1a93cf25d27a20bd64032fb8e54c2d09830733e16471cf6d1fc94344711bbb263f97a00cdcbe5ec3da3b5634a40694010388494809680129126f64d6f0351)
(k 7 12 0x5982f1349f2d520a5a06cc279d491a1785e9e6730605ebefbe47ad685fd766aa049af020125e75a3b6e52c2f22ebaa9b8be971781a5f4b849ca6f2fa5ecc2f85e3faaa2497c7ec2d0d2b20d522f25cbe126a4cb445503513b5908a9f203128068ea7989e7520ed58412928aada4179585609025b4252fa500d44dd5406a7982f2fd697317))
(br 87
(k 7 11 0x5f3935963ae1bec51e3586e6fbd0fb1bcbe5ebce58df8971fd7c5d3473598be6e08da137290df46c449a097c5f2f52c6fc374daba523c37170dec41cd88fe2f5268b8d1398fab0372ab88e6c4198f05e6e0bcdd545f6d44ab39801190f4e2bd2f36b9d8016b34c5fab091b35)
(br 77
(k 7 12 0x1360bb59722a8ba686eb1010569206d24bc1b8f3902f59735189ad2b30bcc5732c80125a3370092901345c6090db103717550068d63574a0b893730a4ef44012d05e7a2a8b81b558fab0926f4d0b2c2a5158085e0d87a9a47fd339db512acb20ae0d57460ac349a6f17320da41e966a4298c89aee2caf9e587b56762ac2469bf89a1f3468f1b35)
(k 7 11 0x53a30bc5c9b458bcf51e06f62a60b89b1d1901a6eb24d73074b28334ac41f16f8bcdd5453075a37d26aad5d281bba935ccb13b05cb2aa00dd499249bd376c0d85eaa2e0e9ed5a8826cbf5855170aa3e2dfa32c8e8594d348ec359db78b98aa6928c7a8f3b1935))))))))))
(br 133
(br 88
(br 107
(br 91
(k 7 13 0x211a96c9237a643739a4a68152110c4c078888beca755b0d00aba4c9623739a48267319c55bd367c4f4f93faa265140d31c996124d0933729a0680f5b09dcba822ba0a08b5ebe0261e21a1ba4e8974490b65162d12eb295d1ce408a79be45b89b4cbcc49579be72ce0e53eb41fb784f75475703)
(br 96
(br 171
(k 7 11 0xdc2f8f88b70580cdea41fb55844ae2f844563e3b6a25788a9fe17d485e3b0f91a40b5f0ac355c5b87c45e6df7d136571f102c1b52d28642305de41f08ad7c04f51b905afbdba80f55f970572b1f120cd3be1ab612ebfae63a8561ac54313)
(k 7 12 0x264920d6a4273e2f83e48682084352524ae8565693cae164c90816218bbaf82af05c1735c7a913c4e7c0fd74145d9b1ccd504440b8e8864203fc7c44cd1efad867431306a61051946a4a6f9b95d04341b9cd2410c9856108895c34945104ca28e19d6ce643357503))
(k 6 10 0xab07f520fda711c6a390962089b0822920a1262c471acccf8fb8c22ba38c26a6985bb72095ea4d3df19c9627361a7361ca98b7525396f7c3c449308c28e9b113703)))
(br 147
(br 99
(k 7 11 0x1a9fc4964c12c98162549926355d0f1104c0445722b607dc741d43130f1b45f75090d07ebe1255409cb87928434b398a61209aaba853499f3906f132d99962a604ccc41369d42d0c0c4708904be0cc9e2a47390dc8227a38a213776f03a731308f671bbf86e8e121fc74e68f11494d)
(k 7 13 0x29dae4c1a08a6a49d68c0db102609d3ad01e3758a98df0f011211264352130f9f432b4432114c9f1f7035b68c2454730beb66d3885b0d2f8f88262fadb98b62f9cf5b39be5b848ac5f17c5f0d9f35b154fa3a8aa1adfe26862a806ce0344c26c40343c6136aaa19099849c705bc7339c8430e8ff45f4f35b0d098f))
(k 8 13 0x2481610c1eb6130d33650be18ab61b1e66013d3d90d0111ee6374915124be47066e607a19a80147210df670d504cc00e582e9c20aa90cd8b820a98045c089b8d61580a385d6b082561e6a17c4e9a6b04e563e2b309b38751ae086eee084ee861f229e8c428a33ae848a80216e678f3909659f1bc93338b61b5e0340bb7270561d8689b3806ad81a26861e6604d628610d2c5e6c271066c10e6c9d9c29822554347172103)))
(br 82
(br 157
(br 107
(k 7 12 0x952a164aae80584966552e2e89416520581612de7204b820789c839972ba081ccb95d04bcc5bd89dd9c3c5d05789ad0b590e4ee2103c574392b8584868721c908d639254d0b6de1a96cdeaf033bd0d53928e9d6378359c6739b115ad60359d6c2b39950ef2a0fe6c121443dcce6edee604aee1a2799c39e09c69e0ef8ddcdc0b096f5703)
(br 119
(k 6 10 0x79ccba18aa099501e090d57b704f099503d0d2c849507296675b1bc3695ead770b0d5759)
(k 7 11 0xb2182390f3312e82c7590552103406db9f8df2d7550f331b4aead0053696b206862e8e4430301a1caa85fa39270536f9a0615b1072952181908ae6d258da388fda18a2732ba384b493916ce6d1108e61d5d05596700d271bd5ec46612ce40eddc721a05b7abac82a0e40c259c8799839032df1c336759054f8592901e59290b00c160f0a860a3ab8ae420b590d6d09)))
(br 177
(br 107
(k 7 12 0x34704df0d2e47eae3581733868782207886ae8190f10a21e23f0b2eba8ba9a0a0efc62f5d1dc0f752541284ea04585740b4a83cbc1585ab9c86e4f1f8110cdcc2587f90dddbc0c8788e61731a8a4a6841d1126e40b4b1c67715b7d81a633b8a456f762115d0441bb781bef8b86f29284f6104f7b492934c3415a48c11f7124643c42b0b639503)
(br 111
(k 8 11 0x2a420acbe95a59b301a4945072bab3a2598ba8a358bdcd177f16417a935cbf50c15ae9d4e554d13f02b65aeac84b4a96286064a83f6864a0e6e44740aa872758b9652d74046165873d601902df66165878895552b490f656952e47ec66f0ba71b5ae2a938d22e1c9a44bb7072aa1ee020ed2c02c355c0b27b709cae599f4e5556406b68720a37a080a575900f0f139011c6da1c878a4a2881571a41ee8bd74321)
(k 7 11 0x1e1caa896b21163a9f872961e6610282ba0b0e6ba06b20a218ae43590aa0340c4a1e2a9099806d10757564159ccb334cc1ba480401cb1742e9c2dac852aa4202d640121965cc410fb964869634ccc7d2d8b6aab22584b7d2dac9550c840c044bdc115ead816861a011771587869286e6b036c43a2c88ae87e22868e5d40e97b90c82239c9bc10a39021d7f494d0517)))
(br 117
(br 147
(k 6 10 0xe65d790224a5d1703ee3717588853408915045dd73447dc73092e6566b87dfac5c2ef58721749c72643919e6867be861e0781ba208ae80d432109)
(k 7 10 0xc707ab80f67250d1250f410240f10d1c042b848ae1e73120843c4d688841280b2c428e0cc3cd45cd3093a25d1700d7d2da19084b685d6b03d96d1108084f11086c408928865d34d10442bb15d1121e218490ea9a20a4c61e42a217402208ba25794d730050c2e87812414f11359f))
(br 147
(br 164
(k 8 12 0xcc56165d0a624998b85e6f22eac8186b9b4cc2c1fb78ffe5e8ac7ee61606248f2590cc3c0c198781e564a10cfc561603c5dfc347403df461430b0ffe163c9646e0f73066550b430351315223c81e2e7f1fc7f3fd28859ccb80359132126f9fc5c15b6d22ba03590fe2e1bac8ba0aedd22830d0f6ffb90410c33fe175206199fc05c0b0ae9f8058a306721e0dc997d0b595519)
(br 170
(k 7 11 0x862c9c8a2792cb98334f17064191c85c3d42587aa890a7c210c26ef21705c171f70e6f217374d01e266210c25fe08a78393b3f7913c5c2411ef40c13c5dcf0439f28e62282b2308cae8718789dc343ac45e42e6e1925)
(br 176
(k 8 11 0x21239fd223fa45c47f7703c4e4588ec84ef320c9c21936459711c54f8c5947164966cc0b0a082e074242f62d90e23517e5495d049531702c0256d547ea62d94d8532b21a81e38210c5ff62e2307540c6a9f99e82160b2e2864266da03c210e43d9cccad1fc5b9f77d0c0f1059c8781642320e6b475a18e44b6b12d6cce1ef2105f4aa1e49e22063e8fa81df1905fe4b332789681df0f1725)
(k 7 11 0x4710840dfe8b885fc91410a29e7f12d6e25a8909c8974f2b06419210921d8d1ca0f70a09278d3c40b1fc2b730ac641cc5dfc4524d5743902c85c442c422e5dc173505e840d25b4a1064846cc8a347e41115464d4d94111c9672ba0b8910f3918ef2088bb58a14f030ccdf19a4841610b192529))))
(br 107
(br 192
(k 7 11 0x34195d06602c2266c232af750308b4d49045d426c5cccf81a0adcc2e9a5e826a49a4cc5ce6320569a5d730034f69ad1744129a76b0290dbd0bc5c4b27b58b70b2e43f42e5b82e5ee3a0593cd4e871f25b97dc110b896d6861d41ade6b6be23a8220b5d730f25)
(k 6 10 0x720e584532798534af14d85d40c068c25c8fc642dd55c2eb580c4912dbd367c68a27048d391bc0c05dd4678427de8ac1d5d22ca652d60568aea290f0ac534589e7241974d25))
(k 7 11 0x814319c0f15df4b6860612ce46907eb88b095b8900681ac9543f92c9556cd2860c79a0dd32ae06c45c08372860202db4228faa34fe104bcc1f645eba180b182c9145682022e115fec449f9a643fd824bcc4a036e16f523f01df3902c0b0fc5691010d5719))))))
(br 91
(br 157
(br 151
(k 7 11 0x9f066da19a4f4c2ce4199e4e419b684236ada9b4e54af1d03f6a60e24302896d2dce55c3416ea4732f920decd42d86d7893af1b475db9cbdd88ee159c8f227acd7ca92a290e51c1c94e9a8a48590c2ae420349eae39b1532581ba8ce95af221d36f)
(k 8 11 0xba9210a6410cba49bd3460a98742137cb98a0e82c3c45b38d7af8686602f1ccf1e722692e0aabd7c346718e93a260ae80dd324859cbc80dc357c54e20570fb72590d782d87868583e2b70eb0ff4902e5c0f1ba3dd7d2ce62457817266f0117d462e8a8939929bc9a6737590e3ce67cb1043cf385023f615e0705644b892123c9714bf8970d0340d5f9d166c485240fed4e479094842be7212e52475b0aeb289210d0b6d))
(br 117
(k 7 10 0x106fb26cab8212f79391240de9d2744c163908c1115d30532492eba8281c8be883925c489ed7c12117c22bb3e0e6a29203d45d48f0928a1fa26981a22bfd1a3c8169a3d4447a19ccd49c5f21a9cdd279acd96e6ba125344f9272c24c7cb9c8ae0216ea489b30d216d)
(br 147
(br 164
(k 7 10 0x5e2e8f39068bd4f3780d354905535491913cde02ee69e5549510306a92248c82de7d4b2d7d7469a88d4d30ba721f561d8aa3b1baf9819972f83a6f565fa05d547905f5dcb593b1540dd33733c563ca78be2b0d0f9d00c550cd2d245517e8ab8a5e28b680d7910d5683330f5b0b)
(br 159
(k 6 10 0x23c452e1445111b105cdc1719294913ae61702c2e321ec8f689aa482af79b1cd47e1622be38962cf07f9028633d5204a62d80ccf042923c452447354fc8f110b0d)
(k 8 11 0x198782153078689f3205c42a6de0470ba8b781805e765d440f351fe9f44511fd7c533f8465cdd0d214934417212fa64de2985cd31cd263ce67c3571d821cde432228b878170f15311006966ca7c389488a9b788f30a988e25b0879c856112357c0d508e25883d864c9365d587a82e2cd98672dc47ac33964249b647749888669c0eac9e4175511fd619a73ac333c8e8643ccb7335495d)))
(k 7 12 0x1672c1a0b6d4f822ee86872069f5701a2de585366da8929c06abad8bce8b640add66da8f057815b17b10e432d6e05b405b6c786db789430610d6d0ae86164903c57810863934c3fedd03be086c6396d45045630f9114c2729602320341e751cab8222643ca69b3e1c99c32570304d193a8185d49045d48f999f3579))))
(br 85
(br 64
(k 6 9 0x6ce89226968c0c99ec43982acce80182acad800b3cf859896504a85958ccd91e01b1d64491905a7164596712c0a12d640545471921)
(br 73
(k 7 11 0x1cc73339e6c437cf0de54170d66905054dc3d0c2c5460a1e68c3e73c3cd185e544d8fab0f32a8f2246b7943a70820b05017c12c8287841796b008b29b05c1400aa61e26ef206b6368594d0505c0bcdca847175719a55a965a1818aa116a44bcb3b1921)
(br 145
(k 3 3 0x174148901)
(br 46
(br 190
(k 6 9 0x59299dbc84344878a849172c819ab05e74590bad87819351d544ec144d8087f60b0fee6c94790146524b126c0a32834e0861efa2540d6c01d384903552f11f801193b21)
(k 7 13 0x432cc4854b13ac59653b7909dad3b31ceb170c87828035b1e4ec84892280cf5d0c3c531703c2e8a4785d6c142689ec444800dffd28b92b443c5416c0ec476f202d0c0b0500a33628f00fd8f51ba68490fd318c8926ca5c95ade69c011e53479030794b125166c454719210f1))
(br 190
(k 6 10 0x1f4d248ad8aa065124a3380878fa80329ac8643ee770a64279631ac572c0baa8ea1e3a9540287e08ae7e320780817013aa55ac11c0232825f4dab)
(k 8 13 0x3cb62db48039b2f8347d46901e5f71081ad86a49cc97f3c10a68de06a3560b2ca5bd10de9a09acade06a26e12c176d5505c3c21190842a83c0d6d3fc210841f25b9f94785fa5108be6b9e4d842320112b365f328be429ba2358de060a809480200aa932d60b93d45fa5328be429aa35609d8b4e07cad8051e66f446f00e6d45bec4f8a806f213704061905a50f2a2ca16c1419a711da6f2166e4e96c7947d383b2721cb0f1))))))
(k 8 12 0x9ae6a7264832d92878f2079e4a2726d1500fd0e6a43de415e063f6790de3006a18be3e206aa90c48210d0300c722ac3c97a700c7c4dde43c4594f84310ea43e21e2bacc48a612a7873be59792b6509ec15f0324b262a868aa5e499269213d357c5b37c3c0cb49086f18df790b8d4420543ce4144421ebe1086a68f217030161e321e206795b22caf86a6549244790b81892324a09e1e595f0c93e4d51392b05)))))
(br 82
(br 117
(br 101
(k 6 9 0x6aec238826e1a792d03f337a43f973989003265aae0f44f79392f18e922b00f4763a788d5741f71e8e4c701930fc010f5951d32c70d05)
(k 7 12 0x1c474170ac8406976562e6e0a01053410515aae2f390685e0b60f70d5305792cc0d03ddf57c41b3f921090442088978722193e732613cac0e77d3e5d34c727a641ee197a46597df0d0505e105be9e2f050bc20a782dff9585e57090739a4d00e22038685e720bd62e00ec65e1f65c471f8680d439305210f))
(br 157
(k 7 11 0x7ef20189d6474592d03f791d084b25b2e0ddca3840f8d3c401a500ef25916444d57444935e405c489e0b2d590723ba696cbca821038b20b12026c57a913b8435a309d2e627592d016c96245b398287825e416c7e414308480d880227591d0d)
(br 167
(k 7 11 0x992fd1327bbe5b962021218ec4264f42e32db2a0283c00b1834240287825e42eb6036f4573d036c4570171c0581177f1d06a631d1c804bc1ecc80d3c85ddc1085c458c0698ec47a3a3ac841a9dd245e240c0bc48973baa8fd8d5c092f33)
(br 177
(k 5 10 0xb21919801a70772f73f8ac2201bb2ec0ba3aedbdcb67f81051d)
(k 8 12 0x318c6254cac802810aac6009164d655cb4114087e2b23200d2ab22f89264254cac8725e3b66404a1e3a064ca5c07818e86c481117ba827194f8cc5e92122656504d5e41903fcba682ee12a8062f71c5fc3e4d243c8535b095fec40c14d1db4030229a4ce24d030a78add88084868e802892f0e34f10e68d49355d064824cdd81d111c928192f3065cc064c015bbbea981928731ca3808e689990d5905)))))
(br 85
(br 123
(k 5 9 0x1b8289653210b81837138169c048a9085d342b908c8654b04a99055359)
(br 119
(k 6 9 0x5b171666b9bceac82817053283ea833502a2f5601ad8785b6517d7a275675cb60a760384e2d9b9480c270bde746e0788ca7f529a008163c0559a7)
(k 7 12 0x1cbc3d0b63706d885d4e0e006c4b2ca04bc8933f9c6ad3a2ac0d0f946d88371dcea9d675c792c8bf4ee66281e1b3503f55379d0444d0897b89aff562e2f8f2170d5b051d012f2048b803cfc1ca4170782447bc85c1e0907110097821114c94e173723c04a7108483d0387bd62f883e50f345f06ad811db170f0515)))
(br 88
(br 102
(k 6 9 0x11e044043900d6968556d17998650903ee45092f01a1e4a41c0720f581a86123c84f4cbc83bac0f9430f0515)
(br 92
(k 6 10 0x75af8a817eb1687409349fa682e6e1b8bc40763d34ff2c1b535db1eaa09a2a0a0a84ac417ceb2184828a80a011d8fcd)
(br 72
(k 7 14 0x4a32e68be0a2fe81a1fa3a834be32a195f3644ed83138cd03b221a0e03714534905092ac7809150a62a1d0523c09150be088d41a1e09150e82c88b807c61c1ebe1f23a83c6e1fa0f880743cd4140347c41e3c3f6442f0281a35410181a410f3b43a1785f22bee0ab7c80d5f05098379)
(k 8 11 0x23c8a19a3d9c14d9603e6828b8a82a05f2e0e86e5e7e1e8a8f6580acba6a4c4d1fa2a3c3f5e40be2a0a1eb117cae2693c788aaa3b4ab1e17c502e3a8f05aca8a0cd959c018ea3de76d443382f82c38129a2a2e17c054387021848a82a6c780601958bc1503cac5fd61e5d61fa7707534060ac548303f62a82f21e3e3b60145c4d8f2f8f223c56ca9a031d0268a828b80a4d8febab35))))
(br 91
(br 102
(k 7 9 0x96055696808044049ea65aae5695c5aca03845125e0380f3a18ce44501a908a02319ce689731d7c153410d16a40098e3e2eb0517e68782188afa5e653a933421828681b672218c579503ca4e445011f55b15)
(br 92
(k 7 11 0x4797994808bf763a17d5c010be0a5759478e8b5941498c63010885c751e0e1789a3af20ae0e7e0153d341b94a54442fab8bce411022a64f050da22392f7912400978beae5e608994aea65d8e4652ba4cbac8072f0bdc5d4f9058f15)
(br 72
(k 7 12 0xcd144b078e857804744b2db147b28be8f3343c5466abc3ee63b092ca65f1d01a3a2e0861a2a008ec78281d0d0342f5f737c8be0a8682b986fa78a829111c9781a5f578610d051d0f79)
(k 8 13 0x145e158700ab29afab31642f79038591517cbd14dc83235ce6f622c40e05673b17c150d268be3660a9642f79370018d0bf9cdec6947706663368bde5f4269659cec4d195641d04454321e11e0e07965959cedbc4d4331782a2e0aac843bc9780a0150564c717157d01ee0b660345aed050145d54157a4a62d76829d82f4b0b43a45650b40681a029638a98e8282f3779b19d))))
(br 157
(k 7 12 0x530ae1f5a29bc82b90aac7827ae57c14722fabac8df1a80c5db9a6bca3c06f598467af4795c4eb23a2b87a3a2c979981a0112e1eae084890f292f17c6e4bac85d06bc8ddcc972137cdf30c7f81a5ee4b9c8833553ac897eb219087828a94e1040c0362212d)
(br 167
(k 7 14 0x1be076d24b67b1191e8054f794c80a01bb15c7a1d3312c1348554e6922480a1e3331e3c95c6fa9e1c0877c34923fa1d3c3c07878cc84fc100dd828a829151381ec21cc0a94d3bce081092e4b9482878a9c88f89012f)
(k 7 12 0x1569dab21f8c78bc018e8bc9f03b12062f3579014d6ec434930b7bfc62b4902f2e0cc997eec749920b8c6b8e904ac014cddac84901f1534556878ccc78591d2f0500427cba4c723faf89e0d5d89e1e3326a81b829937cc11cafa5d3c06b9a4a08281e5d80ab81abaa08a402a79c82905012f15))))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState (140 - 5) 279 (0x400000050004100004000000000000000000000000000, 0x1000000040000000000000000000000000000) :=
  (br 82
(br 66
(br 196
(br 200
(k 6 8 0x6cf489ecce0e973927b3ba44fecc90e54c6d3240d3dcc91dc899e4f713dc915f5bf0726366377b650c96f700d3ddecc99101)
(br 102
(k 7 11 0x218640e350bc4072fb8dbf00e7f23281c652f152b497f66f61845f70ab31bd3ef2408c66cc619feefda41f32cd4af627de4bfca7b83e6c90fc99203df8048398d98324f75fb4bd99200df8721564a7d80103dfb4c69fe87b0717d80f2e1ec1c5f60d7f9166f601cbd6fc01c96f91)
(br 46
(k 7 11 0x78d3d9921f91a5ecc94f83e60f1a2b6fc3101e482ad217a832f6004140f1a6e00f6d92039bdcdcedfe4692048d170637e7a6f979e00c56dfa7d8ec3d8fca94ddfe6f4c9348c6c94fb1d83d9b8023fa5a07a337e7b0649f63bc90b0ecc937037f94f7)
(k 7 12 0x46df81f301dfe6fef41f33a49f793220b49d861901c0087a6e0e4f701c058fe80de8f9802cca767fb3abf27ee06ef60f4a07fca547eb7b87e5eddc3687a0e3e6378073fd777b0191f3771fbc698c070c3071f3373b5fbdb))))
(br 64
(k 8 11 0x215f6464c07649923f34a1c8557a1244406192f50dcee84178487f2fa0547fe840ed69621d5908c676c169389203849c8c9ad13c4079121031265a2117885b4202621645432024193d7d50c89bbd86e168327a2f30327a371893831ad0da127a2afa0c83fe8f915a113dc64b7b8e25ea0086c98bd8bd40dfe6448434435082d0532a987b4949863425aa0477b6b200cc4018b6d5aa31dbad6b)
(br 75
(br 176
(k 6 9 0xbfb103215bf649b8198505b6a22964247ad61ea84ad25150c4310903dcf49c1a86285ef52501c311d01177d)
(br 126
(k 6 11 0x1efb617e9fc85a5286584ff6d4452c84832c9039e8622e6182407bbe8b846c33d3703eb5a174fb0067f25fb0d419d68f7249f6254f6fe845f5748777b469fced812649e81507177d1ff)
(br 236
(k 5 7 0x8d4225396180b16c6aa48d489084fb33a101)
(br 216
(k 7 11 0xc32789b264c890986ee4a8d4199ce4d0800d08adf94227898601c890986ee6180c03c9a11ff07fc620547fd9efec4019187a1211ed806014e4f4013ace426dc0109c2e066201814150104b3be83fe062ce17b14f16d9da090e6b42efbd20648c1e80a2efaa19137)
(k 6 9 0x125b46dc1c32f42d5c8b1d52f18d0cd9207350351d64999929f4202508428c8fcbe84f8c81e140b1a07fe8724e4a10e42e06686f43f2fa24687240e828bd1d071d24e39c98d03)))))
(br 185
(br 176
(k 7 10 0xec3f2de62f512aa93b0853b1100c75f47cc6110a777a096bc2f51d87cc3ff7b9f420b4fdcd67d64d281ffa55088e29585953dc16b28fa1f90ff82debd8064903b6a0e8ff859c90ec2b684605c3fe14d60e8c41d8559250031f31d64962420763d4531fba10191)
(br 126
(k 7 12 0x64afc1f54fb10596d200e4e1203b397dc49590624a0bcc41c5c12e4825c31882c1cf5f402f3a0e2f58d0dee3fd0747e5ec072c8f9bb92a56803b51707a5db0f60dded1a3e6ee2f1324568183d2817a5cba912a0173f24fe40756a3e67f24aed9d865b53701e23ff961887fcd53b5f1a1)
(k 7 12 0x6d8d126840380a5e202a14072d64bbc6825c90fc8c92503c6d281ff25a103192073543a952f18d3243bbd3552a1d05726368404711940e5a4f81c03c6c08ae180b8ffc08b121326b43f23710a12198747fd9c2d1940e12230256756e480e2e52908ff988181ff071685a6127e050a2b86019a46e1ff245bdc4f7214077b7f22c484bc41ffa1017b)))
(br 53
(br 240
(k 7 10 0xce049228424e41dc31934264c6818c1306847fc31339863ff7e05c0d86d2489bbd83bab2c8219fc32fb0ec692a4ec2464b69240c34ab1a57ec6ff65d487f342119943fe5a85c74a595db6b)
(br 207
(br 176
(k 7 10 0x3a5ec15248c9096d35cf19235cf3a40abe8ff9adeddc42a84ec6a36968540b4150a76351f352de83a00df4cc24be9fe8c2198924f9e168857e5941d11a1494188445c478e790a3e742210191)
(k 7 11 0x19c09244900b1a3b64849c89564849a4170b44592661aa0b1b6202194b42b86214edda0059c4f92028b8189200a16494f849c81ff670fec8e1f8c28145c0c15c302e11649989160d0d880bd8662707fc2d6567022663e8ec3dd649508c540a2e05a7c4a953d6b))
(k 7 12 0x920eec47a64849c82a21a281682c6d8992660209d940a50e48184e21364570c0b6d415690b6c4c916998085b865f624865093903b922d0c48e0517030570cb50b8628a1080743623259ccc05ec1735d6a8a4a894b50bb491694257704a160b80998c96d12a54f5ac0848db464d88742a0e918284e17030d)))
(br 20
(k 7 10 0xc854692100233153ff186421c8a864f461b242bae6497ec4213855f4259c02afae909311a5d27d1625e202ce0287d41ebec89bbd87d34b38124fb590c4d2373d6b2a44203dc4259090478e313d7d0d)
(k 7 12 0x324cc02c6b245419888c8039fb9a81d0a978c69aa310fd8c13f3b100a92648fec627e6674202428743385e741785310307a5a07fcf4541e8ff824870c32a14e432a14e6443385c0c9f0ae18ff805cfeccc0c142789629ee91a11fc33352f1017b02d188481d4ff0753ab7db0fe63e59ed49501494f5ac0f724329fdda83d7d150516803b51d194320333c1d07f87cef4219101850d)))))))
(br 84
(br 196
(br 76
(k 6 11 0xbe5bdc00829860e3e6009860e0e8fc81d30c1e34fdd7ec67a6c0ac96d3282d6500a7a99323420bc35818eda82d4f50fccfd8656b0c91d48c32dc5)
(br 46
(k 7 12 0x13d54446d600f329bb50b2030a00918c81996e794411b58732fd61add6660e0ced50b924c88c02321c81f50d01865b42f070b2320c8281d92025f29f20b67ec18c241c5901850648c59167ac3a072144633b6164333f600c288d3e7541accc1c2cc2e4802231941)
(k 7 10 0x23d70b8da1194c049c072757e5b861fb87e4232108e84641f30597e6186ade25f25a0fc87ef7e01c7cc5f33abf62bd40e1f10e968d95ac901d1fc84c28be2f4804f58742e1ee4e29d61d33c01910e4029eb9342be2264514898db68403e76b3bb60ce41b59d3f91b6b)))
(br 176
(br 75
(k 6 9 0x104cf6a0a0cc29981665018b56b1ff09c3217851d0042d6501e1851828ea541d1b8b80385190bfa32952123)
(br 64
(k 5 8 0x2e47e41f95f9770323f2c917c83f21b2f5bd0841b10cb97e644076d417b7202330a7ee1ffa1)
(br 185
(k 7 11 0xb9c5b421475b6e40ec29284a3290a1db96d2f53245ea1b6147e65c06c747e5920045c171f9648850ee497cb7986fd0517802c26482f0a198740186f1eedfa428bf6e4bfd8e0ada3e77a6183a8530cc25b7a1b6145a169b938596d1281d911b6f4045c02de85b224f56ba1)
(k 7 13 0x328172532c28991ddbdc976f027cfc9650500392128cc29985a650182fd6b1ff0124e09c044a3217851d05aca09c840f0c090282e6b2309cd6171d6186e03a126b9685cd756bf5f10dc6b1d4aed813b6968842ebfa5ea013ae04938e8792317e415aca92116246128e8b9860759584657700c75c29987403c36d2db92ff))))
(br 76
(k 7 9 0x396d05a020a650336b92768723f13796202965f600c6f1951d05fe279798296aca4601803b551b2e1b5802076480108d8752965f60fe40c5e03e188dae340e45a17a94b08c1d11814bfc23e56b97)
(br 126
(br 64
(k 4 5 0x178b1851dab28b51d1ffa1)
(br 75
(k 7 10 0x7d5f50f5861e918fa97e95db28408f3d3c671f23e825590bd08fa82d350cc19590bd0edce8662cea8b2821948d863ea235dc656ad0edd481d17880f2efa11b6c1e918b29fbaa2792f6a3311a0d49466188d3c233da15f1)
(k 7 10 0x328bc330063b46018bc5acf6a198ff8121ff04a51771e65c1ccb86619147a4a8c1170125c2ccc64cc92e4aee1e9d6c9331b63ac9326a5dee45f12876cbd4bfc03a0ea277178c698c03a7b93d45e291005c70751971e5aa6aa5fac0059e742d6adf8e866b5c91aa462d95a14f)))
(k 6 9 0x54885031f95e833279dee4bf58828961dee4963e60e216a72634198c85b865f8bc57c4c92ff19207014b35)))))
(br 60
(br 176
(br 75
(k 7 11 0x1298e17b919074244e02ed5861287419c3856d13f40e1501c9c278505b2204938547594368965c3a084044a32460749cb528c3dd56676b0756a8503a4756670909425493cac829869f108461928ceb90a0e9dcb409192714631851703)
(br 185
(k 8 11 0xd326d1d0d93f71da11b41d00d08050ff4292c881ff0fedbcc6d1f31109eb421ff0da0a3e6215b69476f412885251f313fe2f96f310ada3e77a12d28e86d0f942a965c7e42f90be65c016e40485251f30940ff02615b6946d00824011f36285a04894030a9eb424c85a0bc280809856dbdc9014056125dc430c28c76b0749fa8559052500613c2e48060b87fc147404150b42a64afbe780a5694ab967650ff28c5a152f42ace048120a2517856d7b)
(br 64
(k 6 9 0xceb8122a568f49cd60d61523190f49c3dc0f48c6bb519ab1ac1dad1082c8ff828a81e8a918cc788420548d0a321084e7b920f49c23197bb9)
(k 8 14 0x6184a3a0a8848db4270b8184e330aad41d2305012611885f5c09ab6296a084445925856d02b0a0759c67bf1096b28b22716864421703027ef7590121eec52d5beccc2c89c7fc541447993d425a5970b42eaf1282e0a3a0b70cb20bba424d4c31b8496d08594236192cb801128b8882a028b8ebd84e210e8096d850183a049982e497f82a211ac5f70aac8859c6d0859462368b2022cb2f58438e1209d958e313d6ffb9))))
(br 126
(br 75
(k 7 11 0x1873e1c833327a0050c3a360382f7771fbcc89fa025a19c136a009463a62328048c1ff32e18180e00c6a5c03dea5c11b681c031abf632c98619952a5dec2cc9328ca7232cc88a5a85ccca30bb253c068413f41e95429725c7e44fdc90f42e00ccac70ff30d0c3dc1708e8f7c05597b25)
(k 8 13 0x92390085a036109c2f5ebf1dc27230ccc91fb9385ed4141e939360517250a301e180f6a320163427ee38c5fc00c69fb938c76f967041056d0083fe4a2e5184a27e965ab8e0f7273395e00828464a2e5fe518123d5193823eb638c8076f90cb3b7fdc80a0b55e04b0b7c8a31fbda93f4143d252705a048b5855edf22c93f433b50567004030757897072d404142318928ba78299fec5a0485da8c81f25927b3))
(br 76
(k 7 13 0xe4037a0b59644c1324e694009fbb268408cf93e2f0700416340905adf2250167a0a4e1eb3803b7c814b42a0a8c86d87b93802ce5fe168622a758cb7fdc8004b6449c2319b305a025be5844a16804b20a4e054059c01028024a2e9e05664118c9c862230302ec94f038083d15c34b7b)
(br 56
(k 7 11 0x10a323baf7240700f3a2e0cc14a36ff258cc6819178af89a85904e4812e4b386f9012c805092c97f8b8a3c319964a36ff19b916e2fd0516724038480e4eed02726b4168384a329bc07259c03849640cc146fad0901174f00309070c40200848064fd18ace481208c3de8ca317194b7b)
(k 7 10 0x1c9893e1671ccb6e0a2280cb7d70fa8625e2020c8f42f1e60f4640ccb38e125f20860f709211398b7f801eb164623a0c6ffc02c305d647d428888623a5e29e37c648f35907b3e5f22c824012f103272018f3b70120604b7c035901314b)))))
(br 102
(k 7 11 0xa0125ca2dfe61942b9012ff2c469bf4f03181bf27e89f2d23ea0093e56200c024f96ff1b064062e4049f6ed25e2048a31a009a8090101801231969164b52048c653ecfc6908515b35961827b334b7a8270675c2cc28ffd98278524465a72413c8831231223f19052f5245eefc558d93f43ce1865a4d42f5278110393dcd4fdc693fa90d)
(br 48
(br 126
(k 7 13 0xf43e09fa5a33d60f8d2533d0b4c407b8f8f41e9283e0f9770f68453af72d4c40f496943da12f5db1b67b526e4e194032361952869fa2082f5373fded89c2308c0cc47c18d49860f708cc47fc17aed846c37fb08cc4dcf52c1f93ed7ec0327d85b6742a903e962fd29bac03bba845ea631ff34ed80b3d228169fa05b6da49f627da985bd6b3d5007860033606460380eca01d2c9f6b3032d31ad)
(br 76
(k 7 11 0x27c90025fe30f5d3c0576802c3d74b1151e6298087ee39038ca032222a36bc5905272d19c3e27d2c3f860291564540d07cc2d41cda3e6bf67e02803afd9fb9dcfe341384edee51f03dd2c039bceea55fb3f7b0967ac3016d4d704a95d73d114030f7271fa12d4235a9f80f73d4ba919)
(k 7 12 0x1382b423267c413e4d08ff8b11f54798322591e7ca652f94f913f4c4ad07a32d27f5209c4b4f101f2785004b724339392cb107bdc8cc68b2c307d5e326a0c55a4b16202ce5a0f93f7ca12f6cfec00b7b38cbd8c96730cc959ad1935a0075ad3b608eb6a464ffa4228049c271d09face59618014fd272d19d8659150bd4b3a1190d)))
(k 7 14 0x13f42d189beffe0ffb7c8b8194fd34938311751831cb4fdeb012a3eb6ff05a16b0abc4a6aa8c149ca113cc144a03b24c75e2e27c060e578b56a020f76c62a32540edee03f280ecaf613f6a5439217885e2deee557b1d6a78311167c53c59618a7d809ad138d8f8569895b461375a0c6b47d68436dee1382d3fb2d4c6b5941927c862dade57b0bc5b6a163b3))))))
(br 98
(br 102
(br 176
(k 6 11 0xcb7b1ff053711cc2a552f5601356fb8a0c92a97c33b30d5600ef7cec3cb0961543017adf46c6b87c40979dec7e1473848a804919c84b091519b3)
(k 8 11 0x48ab0c6c0fea1ee33569f610d86ab1b3b01c0a808f80e63a7f82309cb19b307a123100e122198bd8c35fab27d8ed314a89fc35f003925f64297cfc310f890d7f62299c879604e0e6203a1bacfe5ec7fc2fbe8fc4a81c7c5d6048cbdd9e685943618438561be88603e71ca681118be37d8e3e2eb97c33b18631070c4317f50f74fb14c6252807a5cf4880283d293e0735ef5f08c63c397cdab0f))
(br 182
(br 200
(k 7 11 0xe8447217f93c07252a005f40c87c9d802a780c8800e4e686539009d97a9b8793764a6479649c83b37653265491192069ea0280b1f69e02d61b885951b9d8cb37c90ec1527a80726441d9b86e1bb6e497a81eb6e49a868f297649924bb24e4c9012f53f)
(br 88
(k 6 9 0x4b828ce03c312c3e050165edf04b38e8b33f828056b0fd0dc1afa2a0370c179ff0cecb56b8f007861a9bcc0797850f)
(k 8 12 0x468059bc6818e687ccdd674a0c694340ff8ef240c43e940b8d373f1263f23506f1ad69e207acc313fa8defce0c6943cdc912fc8fc378d3b5fbdb063560540b393296a3107a500300cc41e946f303cbc88018c41e94304bc1e5c7e4188380635ac07c8e4dc1c80c1e4460abc1c37649c8fc801919300e2203809ae78b96f30de6063f25f901ec9370da063f34a3501c023b0171f30337910d7d)))
(br 192
(br 176
(k 7 10 0x157907981ff0b0db682e4468471328583a4b256d0643e1d86c7417b507e166127018504e1b1d06c540f323c1915094023b720ab1d853b2f52ff03bb60d8ffa598a3e0a027b925bee689faab3b23)
(k 7 10 0xabdb5f00e0fdd080e49820130ddc8109c65860fd262862c900e9fc303f742023ff9af603e6fa2200bfc82503c280415c31b0f0edc950a7d9be3119c3fd201c2463960fbbdd21b20fdf97b60165eac6dac1ff9d807ebdf79863b01c021e5f23610a5f2024f93e4f8adc8029f7fc3c53f))
(br 112
(k 7 10 0x27d86d920057b1b0d7d0cbeb5983a03a489fc3d97d15001a13ea18b86d1193ee34c602d4a9b23179505d7c048540097e825659c593b40eb4004c40d0153d6614048680905013a4092fd031d27c9cd)
(br 132
(k 7 12 0x8a53cd00131894be4f9a6207b914623faf491a008bd6845f6019f40f7a131cd4fb0a6c7dd004c7db312d462fac50ca0617fe38076a7603f7542629fa7dd59560d0035985cd27d9ff8dd4fb13eccf3be9017be86d91e7c5244ee14353f40f8c8052715e2e033100c97eb6858496b8c81da84e3e3a027343f1310fc4ed7f51f1537)
(k 6 9 0xa9be69ac19668320cc88684f3748b586e00e122e128c8682ff27a4cdccd976b1f97d30c62dd072fabe0484a03c302a0e6531370be9e0b02a8531074fb0f))))))
(br 74
(br 102
(br 96
(k 6 11 0x43d7911d97e8279c531ded82301c7e1413bce18414333114c30f71997880483e31fe4fb9f1d71f54f30e7c3090246d5f0cc1c7c4df3189ffae2f3eb0826686fa0cd0db67f569)
(br 176
(k 7 11 0x46c300f7f66490f9c24096923c9d0bcd4261c051ae3ee270307e1c9d0f84e2dc909b336c52a7f80afea27f812feafeefac90030a2f350122e391384e138cc14bcc236187bf3a7e8bf6900e3ebf0656684c2e4d99f821f38480961beb6c91e74fd3b)
(k 8 12 0x3f6613818538503dc454b2d49e743e21b48ec241fc300e126908c1214d02060931b3156d25f6004428381d99fe681539608d50124a95a4758499c47cf87b821ea8499da47ec5b83e83ae0897c38b2bda34251e9e16a28478d3e88a7d4ff02a1230c2fa5091f900e1203809ad5800dbbdd98178384fb765090083e829fb226393f49d2197c240384809c3971f91943f647b3bd8fa800dfbd8bfcb8d17f96ab353f87)))
(br 132
(br 96
(br 100
(k 5 7 0x1ea294c45114947c00eb984c404b6827250229f2db0a19432dcc7f868fe27390533)
(k 8 13 0x1c03011bd43eaaf10023a33e94f91947201410091d0aa7c8bfc978e048bfc4fb04a792c00e399a4b091f518e1380c280cfcc43f10ce063a09411051d1f370250a0f24b0a1a0381a4a221aa4c5f6ef0a92619db6d2f62fb0d7bc310d85011e47e20286206111d004937f902a1f4f91de02ce2298bd801405153c02808f86c28fa811008e807d5b61a0f9025143fc1ffbd149e0d610102c0b650183801156d853f3ff))
(br 91
(k 8 11 0x80200b3a45fd47612c07349900aad5ba7e8070f30714518c8e69b8089605749cbd856a14745696988381e85b2833114b83c41ce418f386683bdf7833052be52c315b9d242d7883bfab353ec0798282e0b82bfab34dc0f33b013f11491cd23c91258af385fad209c145a153702eade905e2e6aa449f9c171382f33ad7d4fd00a660bd527e4b0f307a5e61723cf24f920d485e654fd853b0d)
(k 7 11 0xb4056727e8ce3e03b3f1d2f03cc145c509b85a31014fa6e0c53f405169bc8bd803cc16f46a9fa36866a11682c889fa761a669821ff838cd3ec1f370dcecfc9c1f0b4920b5941b9ff8e8286e2145a9fbd227e83a2d3791017b2b43e04ecb5a312d07e143404e17568098968170f80c281f568084ead071d3f03)))
(br 192
(br 116
(k 5 9 0x4102403225fa94fc3f0d1ce7d090f7228857690a7fe42d487b7888a8f0b42b9a7dab)
(br 176
(k 6 10 0xaa143f2752c1c3e07c541f02e3e660a05c960e014047cb90be4fc00828fb78c287805853e8ec3e8a8270b998362a0a00876ca5b3a05ceeac248503f0b1e038043b652dc3)
(k 8 12 0x608ef1d2588a331df220e3e020ea14038ffc750a7f60750a0a8f2f91248f3073111e0e6d23d833f86168120a0743e0a661681f2231d220bde0e21434c280a363e1ede201e0e9601485ef0f1fdb017b0621ffafc8157f05f78383ddc8b53dc47e9fc621ea21d8764e0198aafa8f9bf805330b0fef0b4549d9380a3100a2a1733c57e5fc3cbe40423ee4ff3202aca5a0bd571ea5b9055fc1c039682a2d21462151697cdc90a157f01c33f)))
(br 202
(k 7 14 0x6217c5cdc32896910709114061d7e0385cad0480937173f3b10e1d80a3f1df3a7cadc243f310d5331d858c4ed874fd0dea2a4b8fc146c00e94def63b0111f05618057f153f370f0ec04bec382d370570cc6618e7b52d0245cecfeac0059cdd7e30c450a1b8b86f7e7e49a940507d40fc2e3f7885056f7b21485053f0fdb)
(br 212
(k 7 10 0x6e3393ef357e065479dab39bbe8e74fb07e879029bbe8b807373e835860ffefcfb0e2a034940e1c83439069b8a84fd0d0740e060a028068a1b7053cbc4e707e4077b00ef7de03ded481a1d619b9f87837cd00efc150b82a170d7dab)
(k 7 11 0xb50ec3b6765012fa07b9d8ffc4f83f44f876b0a1da1c09d94ef0de4b400c940d228087f8025e0761a12870743c0587bca387625c441f010f9b0ec18c2b7e8fa3bb507e670f808e838b837cd00f0a2f8a653e43e0393e43f1a4fbbf0ddf41b498bc41b01cdc019306c886203812dafe3f9b86185873f0f15))))))
(br 66
(br 102
(br 80
(k 7 11 0x4f90f298a78619adc01410647f2465be1c084323478a681b714d02836a18c1c07839861ef1e4a9185a8a620cf1c5b8889fe1f531ad12b0a09e9fe06c330cbec3f95fd9f98b38854f30034f385c900385c93f90fac08ff96a648fcc40198d68d7139f8c9ef6381b3)
(br 96
(k 7 11 0x3ea090a68629a59ae75ea82a63418108c008ceb8964f4f91bf571e14c718fafb60a8e4c7aa63826df0c4b01ef0b8e093136dd607cbfd82193e457aca61227c88653d533e3801d518e53d55b848fe60c9983e5b702460cc126bb3ef8b7eb810133263c7c32c4dfa33df813326331ab)
(k 7 10 0x19db90a2f4107fc035aa1855d8e18432303c73d30cdfb70460f1c76fead68abb5186338517e38c31ffdf671255632925560e01055860ab0d7d43c4152c70e7c2492a036e02a878eb1d5231240721fe036e4627e14549fc31909)))
(br 96
(br 52
(br 109
(k 6 9 0x6700422318397dda18c1c5e14074fb8459fbf4c825972f9320f4a0897c91073515015088e594530e9bac6030a18d9c018503c9)
(k 7 15 0x2e0a251161c0b85f0217e85fb520bbe848284a2a462988741430063ace0b83305c5ffbaa90d0892863190b8180e03819aa227a114561e043310df40667593aa670319486eb3d0910c7a0ea792c431e93c3d4b03adbd513c3f4cf7f29fe218f43d3f0f52f24875fc785002258547812cfd287a253515c3))
(br 76
(k 6 9 0x3386baa4fcc4540398863520c5f6469402818c4fa07e26115313eafa98601c54c76cfdc31c9)
(br 94
(k 6 9 0x3b851708b0e21d176c54071ca1c018c41cfc9f2f1a502a2e052140a038bed9a8078503a0785031b60e6202e5e2a00444310785873f70590308a1d318081cc40c42f5c72152585c9)
(k 7 13 0x216040b0900f0a620c89febf0f4008c874fedab8f0ac30548a622597fde21c7bc78501cc4fc766bb6055866b8ec050aea9b23183a0c2c090a0cc53d58503090779f88812049f838a98ce8253d1640c030907a033f25e38018e41f3ca52fc804fdcc7228012fd7f91f531c9))))
(br 80
(br 132
(k 6 9 0x1f803ae00c084881850064e6242a7800eb82701818533166018027e9f0a8ab21663a067d138ed0331ad0315911284e4a1468185911284e4bec0ca5a4681e7d489165a13fb5)
(k 8 11 0xb23e8b83f4ff350061257c8280917066d5040ba1e043300d1426dc0381ee2e2a621883e602854d764630306317852d41463a78d22e2b03de3bcfc8d17d97e3b3f1f36fa92941502c68fea0349a843901a4c7e4158d7d370d45f61ac3807673e8591501c0343178d0bed8efe40385fe5aa788806270900f74f113b41cc6b4332dc7f612988886b43a78631f54b07179d1649fc31fa1d7c6700c240327880203dd6f51d8012fb63951ff))
(br 76
(br 132
(k 7 10 0xed021d9db9fbe09cecbc450903ace62328fe6036544bae13c9978d60a87b9bf4c4f400942122a1149c0115078817facc9c04bc2f886806270117c68552121e601b5c270e8b406020190c07d709313ff0bc03058e80607997ca82d018e8c41c2f04eb25a1be49676b1d65b5)
(br 182
(k 7 12 0xb41e97afc1d069d82f0b8f5ae350e00c2e3a1e98be8a11d0c4125acace1f96b4250c88079f503c40e940c914cf6b7e5286b0b82e7f67109912452ea51f97d284bd3f0b4ee1683ce847f9e7603804db0645a00eda7b9fc682852ed8db427e6490813d1ffeddf93a188fcbe962028387e876d8d15)
(k 7 12 0x1d09cb40b8e8fa4e4d83a2e1930cb6d41d9c6f4b8c25f16fd0e80f323093e131a7d1502ed60919c5aca0ffea45e37ea64c4122a548bc120a3fa80905d70140c6b3fa83ff2fb82eb97af38091d27c546b058d02b2202864076bb516a03050a8bbe9224f300a3b423382fc35a8d6627a3ffbf0071f3014ca07cf91022b583b3809071701cca933d1f97daba5)))
(br 84
(br 112
(k 7 11 0x220a01e4c68592fde49f8343f46a752ad60491b9277ca8c9353be373c5f600e446a1bba618661987eb5444091d004012fb06d8803cf3583d6bef0039e913f004031d42bb4bfc12e7a442500c6a7e48d635c6cad08590964807172f86b939e09c7427852b407179d0d7d)
(br 132
(k 7 12 0xcf40e866163d0901da8dd0d4b8d71380d5a3d0f35a9fd981ee79f83fcf6ed982fd2846a8d8f90b4060e653fb234de836a0e4fec019e83f28d598f985a91da390910bae169cbb56409f3b70a5e69b0fe485dbb7273ff)
(k 7 13 0x2d07b51ffb3809170656a065045ea4277684a07173ff850b45987996619b6c0499d58ffc332fd3fb1940599a3c1d06d4140316b0c7fece019590bd48011700e665a7ff3a2fca84a1ab59877a95086cac29fb833c1a5fe3f059d00e023f05b3a1a7fe168ffc12828b81b2e5fab35)))
(br 116
(k 6 11 0x7e056fc04ed04365008881c7e22a3fef607ee22078516827c7fc7ee221153c1e143681cfdcbc5634004440f0a0440f0a2a00a7ce9652d35)
(br 151
(k 6 11 0x5927045d5b3ad0126367001cf06d8acc9c7431348ee6100e018d284fefc31b327857685ea64c6992f624724345689f26ccb43f27486f631d584f074af4846336917)
(br 101
(k 7 11 0x2792a7204f0a052ff2853c444b4a80442a788df992188ff91a00e4e78965f6324bfc966b92444933d8965f6020dbf11431d704f9293cf620342e3fe0752a2fb7d21f81bba0b50a8bb65f842a2ede49fb95a248a84eddc91ffb3)
(k 7 11 0xd3f764d88850ff5726cc2de14542e7f507dc07b7810d4f60d491ff16e67272c40e9f3119362b32d05f67bef06649326c6acd2bf664d499264d5993620ffd9d09c8508ff87ee5ebce3502ab1ab0c45ea36c8997536669c90d09)))))))))
(br 58
(br 76
(br 132
(k 7 10 0x20412b20181fa7d271701d67005ce7d27592bcaf0117310d64ee704eb2179882401c0cb25b0352014940131dd05e17e7d2834530c88a02b38247d4d6f6fa9fa014324e13f384e1f9ef9cfeabf66d80262004c44f7e019af9f7457925142718a7803013f00d9e953f7a11f)
(br 182
(k 7 10 0x9752861cfa101fcfa10fd0a27e3f9d287b52188afc3189e84e6fb27c80c7e86fc190556407170327a17ab0321a77cb81603499bde947e5f461bc8bea2fa87e8afdb0df3862fa0e0145c0fd738f809ce73838055f51e86c3f4038faa6fcfc0abe81f15bf878d)
(k 7 11 0x8d23433b5cbd79c1acf6fc04b597c0a9ad267a02a4c5c7e5f6ae94310d81b1fdb2bc271b2976e341718805a1db04a8fcb8dd580a0620edefba52edc6f389602914b4790447c64ce0c87a1f6b2f5016343dabbf001671f943827bca98a63d676b0a51f96bab7d51)))
(br 80
(k 8 16 0x2c9887f2419549a831a907e87eec91927ff537e7e016743fe508dfe3f1f907c5a033fd83e1ee318dc9063ba0622f1afdd1ff0bd5522bc1d525f607c0685458ca16483e0b4040fdea20defb2a5073054a8dc9dd3503ea907e87243f403dc8a3e4e10c7fc1fc98f03e6334ce83e31c9176f50b24fd5300e454b1fbf1926645031431ff05463922efad613afea6a0f81f159d07c1f4ec69adf843177d87)
(br 94
(k 6 8 0x9a93fb30594fd09ecc09690d00309c3cea6ccff9c08a962b0e2346a2d872707ee1ff8f03f14b1ff8707fc3fc927b3bf)
(br 88
(br 60
(k 5 7 0xeb1152e0063fc96864212e3f203c69fb8963389d647fdac210d)
(br 102
(k 6 9 0x24030523c0a5f210bd62200c050cc40082886076e048131a3500f731092f802034330c3361818ff39f82f93f3d85a85350d)
(k 8 14 0x3fe07fd2c25839883feaf07e0093f582e79c6801508347c0e17a3c4b2e01c7c47883cb9efbc038493f54403a59da3e03e0a66357641fbc072aedd45fec0717a7cc4d41f0d286458f03ff1e00cc47c9dbd425e84fdc13f59c14a16d84bafe84d5a5a892a004145f600414bc5b6a20285e07c17bc1c01547bc04fde34cf33dbcd2e004bc407ef5135e70fc971fc681a5092b1a1ebdb58ff80ffbdc783f06c7e180e7b033057bef6b350fd)))
(k 7 11 0x1e80f72f910a036e12048ce19c3dc24049381eecefe608c649fc3d90663ec303e73f0f606429a83e7f5c8794f5a53f70be42f9353f0d07c6a8f9381ff3d0fa183fb730df46ace802a31a105ab3e19350987043b70fa834430fdc1f352787212045ba5a189c5e00d2c4e67c36b4fd)))))
(br 50
(br 76
(br 132
(k 7 11 0x3c9397a04151acbcf4009159c7a17f879882f4a84eca76179e83127074cbbe18964bd9ed413f383c09c74fd1a76168bf079fec9c140f2fc1e9ea8a488fd1a77b60077e8a3ba13ff00c0a17ca80608829280a4f228082f25228140501a11f)
(br 182
(k 7 13 0x7ad636c3d6d07c05ae34359399d1a2d59c7febea0f43e4e07e460416a2b382b1bb77e23cc5e3598b3964052c85fe0aa7bc848032719ebc23196d863567afa1f82d05450745e1ee1b38c30d0cbb4c36b793b2440d818bc856a4377a3e60f48c62028de79f99e91932465c310c6bcc7903a1231650c41ea4317da50f)
(br 202
(k 7 9 0x1403c88489e01005bce84150259e1c09189f43630c62367e1e00a852e138fc641e761e83f212508fc5a76036732e931db26ff218863527e1f560050ece0b5143e8105a8a0567bf1d8f63f0fdb)
(k 7 10 0x3f4672c9260564434be212fa0643432bb41bb60cd49f9ac3c32b38d6178249de4ece72d48d1f0fd2d4b501cbe270cbc84be89f218d48317d9101cdd8f96b0f06236894bc9f20c5af74189f807c318b5d4878057f700afee1219c04bc8abfb9e812310f7daba5))))
(br 84
(br 96
(k 7 12 0x4f59d70fa5e00a3d63d3e44b90b6f0c8547c86e8972f86429d4f9208484231e18960640c336b8384e4baa418581074461e8378ebe190f58212300e152c23d3e4cf0a18c870f1c19eb90a31909190a6b98c870e06ac094783a3e22f8fdd562c8cc850c2f8fb916741390e18d85e3301b973f70441392829a91edbc9853ff)
(br 176
(br 102
(k 6 8 0x13d523720bf0cfc0d87fd642f70d87ff0f5c0be16cc9c6bb88b2720185961d5271685f99750e1d48410930c6c6387df0eac231ffe7)
(k 7 14 0x214bea6b0c8278115303663d15a3d3f2583fcf4886b8f535516b47b661e627c9041fe7a46cd576a2c89cbe27ff92428021e21913aab27b8365f555a7ade8f98090cb7984b27968bc7cc5cb79bb8fc19a1cf1629eabf2019f465a10dc89fb8d625e3cd649d0905a1356049924e7fe12cb46cd40b2fa3b9230cf4c31b8f1ff))
(br 196
(k 7 12 0xffc7a324f27a234fdc0d7ecc910b020bd514465c90647ccf48d1fb90a429fd90baaa200564d51dc903a908cc69132a3cc11649449ea63990fcc326a4640c068400b0e3c6c118c8320702403849f986606720397ca7c807897c93d4715101038048c80918072f94bcfdea9da1b411ab5200d0833431be721)
(k 6 10 0x15a8dc91924b0135012f25a914d520bc9fb8b2450133af26a2585e46ed906d7245686695090312902c94a9e8ff85a2099cf2120be54f6ac1ff115921ff59115921ffadb36b))))
(br 88
(k 8 12 0x34a7b96610a036ed25e21a98603e73f1233a697385a85350d11e6a10b1e3f7e7c30fd0dfe4b2123cc9f3ae90125915091114f479ce89615024b242861afa218696ff438f8631f273bb41f0fddb074ed1f2148f33fd8f8ff2bf2d27dab0c4088f8c6adb6a207dbfca2db214d71c82d59fb8fa4207fb67439f4bf40fd692703e23f735cffcff6d203de15865fa86074fcbe1f055fec7fe3b75c1509311f70cc122107c518505459d0f)
(br 96
(br 68
(k 7 13 0x5eb71fb99223c85925e70a0462722a7823194b210438f1fe1264a76044312c5ba5bfd88622c38f7ac24018f8063d43bfd90e3deb810544a873b52c31c2b0c06128e97983bae23cc7d044b408d77fb25e19ae1785e3ea5e63f6e0543a3ec367c7ab0cc3521434c9390463cc9407d9e140c35873ff)
(k 8 12 0x2f7272dc618fc5ffd68613e63fd14961213bac2597f81eeebd73ac676e04258f90c3f2f87ce7d700c5e6eb0ce065fe8a4f8bef6218884c32ffeb4b1aeff610f5a1848311f7228311f7229798c30f74b0321884a7c8122fc2eb85fa87d7035607cc39a55fb4383f25f93f70e40f9a82978816390189612cc79ea401c288a63b60fc39f84b04c09b611824c56e4e12f3dba86be248bb44f13f70622515358f33ff9d))
(k 7 12 0x2a8f47f97c84816ad30c2f12fd0c84db84f8385fa0091888461519091fec099fbe73f30c2a45054159f71f664eb3d56e3800c7fb7897f664e0fbad56cf0e124244f3d03212433fb02d5a218f8722709b702504ab67096270958ace3e4051f48c7b10c4e7a1f33c2a7a86869e7034c92708aa50ff9db1a3515114b61c085677b1ff1a8ab481a87b3bf3ff)))))
(br 154
(br 26
(k 8 13 0x2d05b0eb327374850b25c94076180d55c8c2c392e18a1c7e4fdc3312aac270ffd864b526a188250a3f7024d5f43c1101cfcd90d07f9e0245eac7ff0a3549c5a0c83cbf40d0791a07dfa5cfe14a1793f70fc1689c373c1689c37742ffbc9faab6b01b722ff192fd00fbfa91ffc28a91ff87ff577e01e4b1fd48fdc1c2d0d9d79351433a13ac4347fcec07a1dde7e15ef2760cdf80cdf97a8ed3d6851a04a3342bf06409157da537)
(br 34
(br 54
(k 6 11 0x569423fbd8c705005ffdd31a3fe06a5c8d21a7b80212bba873cd46c9f6285de5ea8d2ad8603f564a334a6e0970d0a19e7e162f53f703f3de6913eea46f8c47bef8ff17fbe82a851b350f)
(k 7 11 0x21f581bba4f13506b5adea3646b9cdc6b438d6360c95b0e9f605ca61967cdaecf4a6efa0c4370a2f10c50e6184a3e31ab3b46c3dc1b9919e7e0173d2e5ea7ee188c325264c6ac038c4546cd43c27565f43d3e83d27556a6fb4a6e43afd3ec0f7618c225cfb8c27e620d58518e79fa5c374b97a9fb80727d86e15861033a4fb0731350fa9))
(br 94
(k 5 7 0x7859d16c38a9350d53ecab6dafc970fd2e3f27ee028220d15359d0f)
(br 80
(k 6 12 0x17cafeac0f1a81f561ff0fd03f77d350122e0fd5fc683f21f9afd425ea028621f35283c682d0881c043f28d356b1aca9bf3f07e42d8d8707e5529307c4a0398aa4314fd350f9d)
(k 8 12 0x6b0ff90f3a0d6a4270624e02a58486abf34c08258fb380a57a1d14874b0904b0a8700a3f27ee128c4d606ac30c94bdd0e40902672500f3ee9931354fd9d0f04e07c7dc8a624681fe935f72d526812f7eb3503e6adea1afa41afa014fdc1f8988663e6a1e25c3c1649d5afa4287ce86083dc1c3c0f03df4c6aea40f316823dfccfa962582bd8ff95a6701d057b4ba59a80fed9a80a3fe07e74851ff01270858ff0f9a897853f70f0fd1b)))))
(br 54
(k 6 9 0xc9b80125568643c3750807970f030e7f397a9de018d0c25ea1f90f3f3f702519370c44fd34ed86e4fba90fc9)
(k 7 13 0x579887805690fcdc69bfdb21c37bf081690d86e627e1e7ee032bf813704a2ff25e393ec6e1f9227d84fd29f39b81a068d93ec5a93f59c430069ece2e6efa27e802620c819150bba443d70100c3a4b568024a018ca28f9803050c404052fb017ac2828d9fa885fb06c61312f50fc9f9fb87ce87ee2082e02498bf24f70e4025ea1f93f3f70f3ff)))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState (140 - 5) 279 (0x450004100004000000000000000000000000000, 0x400000001000000040000000000000000000000000000) :=
  (br 184
(br 107
(k 7 13 0x1a0fcf45a1e87c640f4e545ac0c86a7edf829496441b0f59d07c690db984f9287fa1460c888fc272bfe26025136b4fd0db7a82d4b29494256b11c57214251f133719bf7b124ad2bf0c32de2789f0a27a38323f06e33c27ee720cbac279cd292c68d60470c136b253526d3a1ca88fdc3e1cab95a0da76bc6a3fa0967ee353d2bc6a63721a93a429af592819850b0f)
(br 97
(br 96
(k 6 13 0x2f88365f10fd0366e1f21f82f1b91849644150d6e325044be20f931ab09db65f13727e90a361eb3a10a020fc6e444c400cda142d4433278fe7085808324a6a044c4190b3f7)
(k 7 13 0x190d868c33f064341527eb589fc33587a2144c00ec9fb938c9bdf81b0d63612d2c88361eb3a1acc407f4066c2d441e89fe36e607c9fc5f1855ff1307e2d6c304c9fa1476cdc66fc28e293f401128d80c8992f490a1adeaf6064dc01411a41a57fc19bf130d2bff3a6e2a2ef847e7ef1a1fc0c9985808326b2535))
(br 117
(br 192
(k 4 5 0x13e7d364127c224125)
(br 96
(k 6 10 0x490f7370dc3f47fe2e4bb2792c884abb0341b9f13db8ee40d3f0f59d18b3a2ff8633b72a23f8c432ad3f7)
(br 204
(k 6 9 0x6623f0826d60bf1c8f520484a5ff3eac8277da92edac6c2b4e4258661d4b483f0730a8e263ece80fb3905a72c2193f737)
(k 8 13 0x3986c340c8680c9c9f9aecc6b0c8ffcdefc511de946fd0734b1e206cdcd7761ea105ac1a16674266f220d9861c8d87246046ab09a89cbfe9b827a89c905ac1bf4fdce43644c3d644ee13ce694343ec239c872363641951046a39e28f09c804dc2d5c8684f3d6b1f97d0724a1c8250f9c883d674310d8dfa8e2604402de569c802009c98a8c788720734b223087ace839c70d8989208e7ce546e40651e73516f03f67351391bc5139bf3f7b))))
(k 8 13 0x92670f34783f530c6e6b2e4347e5f46b2e4341e9b9f87d8716f30c94250c6b4e5ec6a0bfe2628b7abd86e1cbddf95a56dabe8d5140e57fc4c0d1bb0efc0102dac1c8f889cdc1afa35672d16a0fcf70c1cab99402120fc4ae6b25a2fc363c57164e42792982119388e12ae168c416a2022e1cc3912c055e3c25288021a0166ea2722e1e03706b9ac808590100684231f71dfc9c068e60f33010b147d22c9b93a350f251985))))
(br 188
(br 182
(br 116
(k 7 10 0x9a0b89af2a607ac8365303d667c47ec1120a6c0503e744d79d502a0a92a5044654d3a4fa4e87ac8fda280f5f10dc1e9fe9f11f40aabd3fcdd7d43ff07d59e8184bd4378d3fd06d3dc377fd4ff07ff4a2743f8efdccb1ff8c23f4f59f107)
(k 7 9 0x286346bc23f00a36330f1f41e5d90784ef07977c2220ec1f52a13f1903c3707d4a870c850e216017bc7da59bbb1360a0efbd42cade2a4ec6e0a90ada0a828d81f77dc9c6344d995f6941c330798761b13d5c362071d494d))
(br 192
(br 165
(k 6 10 0x882743fbc914f7117b0cc336f3779dc0da183fc791e43ff7443efc130b580b850b595344d1e817e8bde460bc9e8cc2d04231faa4436a781e5ea3f51f30f4664f4f711e1)
(br 164
(k 4 6 0x880a03e0ee9443c11e1)
(br 167
(k 7 11 0xa93b05b3a37de3e81509b798dc88ab3b03e3ee9d1bdd03fdccfa8328f99bce75e77462afc8bf3bb221a23f47ccffa4eee836474d846441e6e4b98f727b88f7bd85a3103cc2f61d78fe1eeee39d8a20f887ae1303f11f11fab9f5157ba9177ec8db587a0bcc57fcfa00a4d35ee9447cc6c05e38c3c7b92787dbc47f03fc86af32ee91efde519d0f)
(k 6 9 0x1222e55e63e616a7b8447ebc25ca44594f1fa83c7744f033c222488b9168f990a2d4f7e105e16d510a12594fdd0d41))))
(br 202
(br 82
(k 6 9 0x3b284fa0396e18467fd127847e2bdf9766da1385f4643f8548c151b0fe920bbb0161fe7f17a9867f3b18e22af8d076b)
(br 62
(k 7 11 0x1f23276028cc620b0f07f33050a8160ff22c3377607f9fcc11f906cbe206cbe53fe343e611afe31eec72f5076b02c2205dd8610527a486acd927048d0c4bd44403cb9918fd0321e0bbf72f56107870fe0b04f918fd6f21c8f17f05f5e9b26efccfe5f21fe450e214621e371fa0e5ea02c1cde1f31f93f)
(k 6 11 0x8d1f749f61d8a35a857fca9709d98a12c4f071f1b06d7fc50aa58a50b147cdcbff7e07e60ed660b847e42efa478f23205c0921bce2b59d8c3372f8836bfe0d8367e870f90fab)))
(br 212
(k 8 14 0x7b874706e3ff873f521c0f113d1ee785ba3143ff873f50ae1fd87476e8383da3c3b748f04d913bc7ba3e1c873f23dc62acd0ef67e136ae3dfc1c1ad225eac24dbb10abb2387ea47913bb08dd7f23e092cd8d60c936ec8f35859588ccfd41e3824d251461f926d5ee83db0c387fd7b6b1f556134d7710b5642898c3762f990a264bc21606833c107eadae10d1f900afe212e0c685ff09be85ff0967774314f3371bb3a13b14d41)
(br 82
(k 7 10 0x5cbe813d20d2e5429a2e434a14d4f50ecbf33fec68d6a91ac6c028788090d35a3bebdbb81a2344359110ec34509d9f5ac494d052149a0590a1a0943fd25ec1288c6a3f085a4d1f89a035f5ed3dc094652d3bc5156d6363585a1fedc86bec88917d1f8362d0589576d60da6bb88208c19a93b0fd5f414358d9964a2d0867906616e42d1c06be8850d2d65e11f9)
(k 6 11 0x9b3d8893603bdb08b51b4d01e3e1ff8aaf8b2c3e8d89b05dd9bc193c87fe2a852506cde3f070f9f1036fa268bc48701e15bf43d3ffbc074d8330b769953400e3e7ea1b52dc419b97b0ddd))))))
(br 176
(br 192
(br 161
(k 7 11 0x2d4156d04e1d11a18271f118745c2a1e6190247f6fd01c9c070754239bf8491c0fd1ccbf42e3c27048691d03858b8b92fd138cc28ce150270711c752c038a9ccfc1f91e46e5940380faa916fd0fc9c07b5852d)
(br 167
(k 7 11 0x773f847cc88e3a163108f99050ee27ebcb580f1614084b2847090cab96a581f60b8d2048d8ae787104dac6c0f03c3ed7e43d40d8fec88d6075946b2f0ff06e446aa44540f0db5df980f9d39afcee9f8270fb195e40fb03c9a360bf95abba770b0120f2f310d585570363a0afe3e23c0ff489dcb5947f06474375de64365aae678df63347ee9ba19e7bb8447f1d05b9)
(k 8 12 0xfe50c8e1470789020f9ff785fc74821f87e3dee859baff360dd7f859b2091e590c51f850f0b2f08e6ebfc2870dca396ab91e1461e205e14fd5f4193b09e1204c78dd08ae608bd4964fa10cc4657b93d01d43428b90a1d8f0fcf285190b061bca155d2c090470ee4113f2d6d0648212f04b97723854410fd1d94b4b9354c3b9278126fb8f0cd083a1513f5e4b5b403cf95cc0f3198f8b915168887a792e47ec47dcad49fa1f0b190599)))
(br 182
(br 200
(k 8 11 0x17ec990fd53dcbf71e24f5005b92fd06e3d1716a9839051905a1787885e7e7215ce40b32428b4053d4ec5fbf289ea1142b685aca07988eb5079a48e415340513d72af0555e615ca381d9bb7ba3f4fdb40b4756a8e0b51ee42dd90645b5e0204cddc20151fa964f4f70648fd4b5c878867b7bec9f9c87d8c203c5e41115b904492064dc7f7320a00b9e1e23f50921e232570323b26ef87ea0f1168647ef94e40f10939e7ea3faf2f5)
(br 193
(k 6 10 0x6c805847323c781f07178507c42b98e22e6c97fcfa2a12308bdc0f8399a143c00e3fa531f1587050030a30893b20a26c14f50e320ed5c0a308021f63b3f2d)
(k 8 13 0x1785214646101f838f8a82b0c07e0e01611515c5c1f8095c66147f4151675a6107997b0c1b0ddcc2b804dc6437171f40086cfe743e143ec0389cdfa8f1345c7f407e150439038737e7e1f6621fa83c43f5078f08ae0fd4bd4eee371004476cab87da58364b54ff01370fb0dc010fbbf00785010e594ecfcb42388e7fca0fc3ad9856d0771e1909fa9619385c6765aae5791e363d230453207d8330f3f1b13e62a06664cc99233d0923e8f8705b9)))
(br 212
(k 7 12 0x9630c7897ec713f509ee8e720defce623b067d4f20a8676666845f97a9f89a2fcfcbd41f61b8268f8295d7feac3ffba0fd47e6fb0fddc9420cc38ae5b825c87ea3f6d0fce53c3ff15ce572054326f0e07594ae5a8f22118bc825709a8e0c833b20b3217fec44f23ab9c80b5ff28c6eb1ab019850b136de1)
(br 112
(k 7 11 0x16ad6361fa2584e0abfe09c6c015bfc9d7fdbd437a898dea3604b0537ab58d87e80d836deb5a5e0799b4757fdec0159c054b130144e4b1b00ab2bfe3b87e49fe076b4b21f2568127a26016b57fc02bdb740f302f080aef462a0130a265ff177d0be40ed0b75233a15c4e5f202d8c785785173b)
(br 82
(br 252
(k 7 9 0x428058f747ea58bd405329f82d5ff384eefa621b48cae851f4c40903e0ad6360e2030a05002e2ca5b7226c01196c87a81d16b287db50f82832074dcee178457168643ff42b69b26fd99770b)
(br 232
(k 7 10 0x1d21b13cc369a30cb4239dc3ed42321dc3ed3f6fc6d4d85e0e17b8664fd0648c3fc7fe0a2b8122e07ee1010b19853b00891ed4140ca3c287a81b51e140b421e80a862387f89e4785b991032b5050fd4194711c04eb0bc2264140e02a5922038150c050ffb9777d)
(br 60
(k 6 8 0x11c5c9faafc811dca397ee5fb5f91fc0b4b03fcff72de6ee4c82c0b4b10a16032730aff1e2215fc3637982abf33247b9e104405991fa81f611c3ddec051fa8f68e9602a163c53dc053f90a4d475fba1)
(k 7 11 0x9a3db7a8054286e9ef423a4361f6deae601519373f2682d4709a8e1bb79bb815372fdf083680464dcfc3ec192fd85ea6aa7b87d6cc3c938f432e196a025a0f51cb50f828c9bd0df8197f032ee11f08598e5a3280a0bc280a173701cf5fc191addc1d42f08586b0fce5940bc2809687d830cbf4b5940c9e8d91c8c939324c87f832736a0a0b802330b420e6275fd2d1b3b))))
(br 222
(br 52
(k 7 14 0x7c8852143e47d8631214853107ce1cfc0cb020e0185618c78e754610f3a1e7fe4eac4fa32b0c65852d28c17b5ac43e4f4ec09438a321403829f87c3f40a9f87c97ca743ccb6b1b1f41e1e9fdcfa8707e843f4a10b4760f913ff0851f47a0a2a190f0f90233d19134fa2f960f45ce150be85f6e31f90a3f7f50fa337)
(k 8 11 0x1f870fe83bc71180f0f91bb904f5e57ec807dd5cb885b827ea0030a1f387057610fb076e4b51c6387e14995c80e3e0a329b3ce38a589a01d94eee4b40f310ffc6e4287c3f183679cb44f6605b6a0a853b2cc87bf0ca09d94bf4b4ecffc3b3eaccb53387c1f2fd82b58546c1f05d7c44296827190f93b05c1f2fa6f4203eecc7fe3703ec7ff7e065b505429684e024bf5d25a7fe29a442e0f9370d9d90a051b807051b0f3f))
(k 6 9 0xe311d43ba07e1c6db9196845c8a9044b2b8741c079ff83a2d1b857102ada0785e153c0ca767e0edc9683ffbf5a8ae656fd874791)))))))
(br 182
(br 116
(k 7 12 0x3d1e3640737e9c407d9ad0040ec26cd7b2968732cb2804615707c8d070052c528380eca2781c05845409d0ca20260a841f61fad7ab8b82bc2a8a0e02055028e1841c7d5c66141f01c3e6df28f04f4ca6db4170715ad0fc730f347d79785696b28730fcea3e1e0f32f47807610889f0a1054cd93d05d241b87b85e6863d071f1505)
(br 96
(k 7 14 0x6607fe0a7e269a8a8461cc2867867a07e140f8a88935861ff807d93cc3e5467ee337db047521fb8ce338c3e57c4de7426c07354d851b1369a112170cf5fc0e63c0117851be43c838e6b42081c44d407c97d4dd3454c40ca31073f390090a07fe093f39053307e23e852c44fb33230470afa3d190b)
(br 196
(br 48
(k 7 11 0xf4ce3103e2a6e378390c6ec4431072f706222568ea7c80e3e4e04085c293c796a0ffccc0e4e5a9b968087a188f63c0dcf4a10dc3edcd94b70c03dc8dcc235ad687e2231f1320a5a06e3fd21bd093823a13d19)
(br 84
(k 7 12 0x190f513059e787c84c64a9098b9386c088cc04d483e78b5db17efa4075f1023b6452f89fe8996966058b7a436364f3cf42e60fe02d0938f4640389c745c1d1e81ce608aca3d394c9860e265a6e0f4852d6f70d90b171f30f41cb280e025a1f6478d8328bce63f4238bce53d4179c93e619af2f5a151)
(br 90
(k 6 9 0x9a165e51a33c04d47f47a68d8e70b5ce023fa3d346c065fdfcecc1fc5adeede21683607e9697aafa9b87d8c20dbc80fd8d9c87d81d27d83a0ab789b80207c9bc4dc3ef3c1d4f54da1)
(k 7 11 0x7e5529f61b06e741f5486c670647c2e1f60653fcc30a9e82a3e0a8ba685a2f53b85a2fa9887d86e34dc0da689e66ff6d97c5ce054d41b0fbcf9d2cc360546cbd4188386e354415fb64e2da10d81907e840f99d271686c3ec23c4c3439ea500e5a008c818cd8e8b87da685fb4f50d87a1785a020e1882e3d136f0fb8d375ff))))
(br 206
(br 156
(k 5 8 0xe80f172816c456b2ec9c96232f2b65040fd41f7f270549)
(br 76
(k 6 12 0x17a809969df18135900b0c2fd8987a81fa30cfd4ec4f0e4f6fcbd413c3627cfd88d441e2054f45a8e721f74207dd28721b044c42b9e42a7200a0968473d11d3c4f49a18d)
(k 7 12 0x48ae1124ac866b5004af0a320b70c02d88cdf91a2c863a7fac8b8ae19828cbe80b7e9f60b22afa361385a053ca153c485279d5c61aa86fd7c40b86545620cdf899d858969d97f1a278191f320df9af48858f07c5c27e99ac4b41da8ac40bd685456272122ff871a94bd41f6bfe0b57cced4452affd8ac89219ac6844fb0249fabfe5a0d47666b10b19e7)))
(br 156
(br 200
(k 6 11 0x7419e5088716cb2b78471f9b5cf2b10cf28cbb20a85c87a9b86de444e403cc9c36da0d8fe5c8cc3e0f33f5270549)
(k 7 13 0x5c972bf6490e20e495f902a2ff5d8883ff1100a2a36619edc9da631a0c44f0fc0952168dbc86ce797e6e4fd40b8e8b5721e20b96f3cf2fcec89e028fc0bf8382a01062c2078848641d04d40ccd8d20c4fcd029f6db07ff7f523984cbfe017319fb0f5460a988fbf91cdc3ec168e89f673330a81763bf8fd4c5f41c654da08d92d3893c059b39a5))
(br 76
(k 8 17 0x1841fa80832220caad3d424b64bea30dfdeace4021861e23f539008b979110f53b32c1f202b788322487c844c2b106d3d7fcc30c87e80c8441e272610db7d80c9cbc81664c33f53b0b4021e8cdf97a81dd893c046fb13e61b6fb2e49f3f62e4548d44055247ec3f31fd0f1390fba10e43f213d3f623390fba50b4c100e5a0277c60237d7f72ff0c032162d7f77d39a506c11310fd4e20db6c26225b1a0a93b19c1e37fd)
(k 5 8 0x1cec20080fb012d3b05a590c80802c302c5a33320c4545a07985c5a4e058b4642dc30735)))))))
(br 170
(br 202
(br 196
(k 7 11 0x13e91b8614f8d03ed4267cef3819e9186961937314e90fedd2f5374f8d13ab213c05869601e75b633cebfe5087cd1a17fc37db02c4dff5ec03a7d90e7f6670463228432262a6e5eb7e0451eca23e6c23179cbc8072261646320a76044c407dc88629fe42b0f14dc851b06e312ff8621b9d4ff00e018561e2ed9865f1ab0f)
(br 96
(k 6 11 0x2797883ec5f6e301462088642dec4f2fc8bc5c75630d0a6e3dce97fc08f0af6e337215a47b5ff0190b7b9d4ff186028f802c34b7bc5db)
(k 8 13 0x3e69e27a28363fedb8d10c7203b7c8140b18bfe85a0b30e3c52c0c9edc84b131b1861913bf058bbd64328e5a2b444c458ac85758e08e4642fa5ec0676e341dd7f1846b139afc00d787d8ee840f4644f088bd44e35ff45c84635c607d805193ba12fb07a0f7047216322584e32259144b077d9d07abea50b983d4b01697df2b97d016337e26f66e0331a9f6628dca146a7dbe8120b87983febd9a79c22bfd83defc7c650640117859fb7387)))
(br 82
(br 196
(k 5 7 0xbe93d8193b27ddf876bf9103271e97700fb371a5357fc0b3b1f9)
(k 8 11 0x5a1f10a0f5c1190470c4b5cafea41849416326ef60897e40fbe311c2f9affafc7c06c7d1ee5ec7b2bd7e43d434aff8ec7e53403373d22202a681d070280a323f97e5ff1f118a9bc689ea11c238cdcbea788ed4732822850f828665fb10a16477b1dafc3d404415c4150fa38f9a6802c893d57edc607d97d8bf1f17e8ebf66a8326f705f723f6b1474f77b17e8e2fb2fcfaf6e30050fabbbe83277bf5fb0f537a1))
(k 7 10 0x21c170222a17cb37a10ffc02a28cd3ec7d658d805cf58b2cdc719146e03a6d78169fd8c41c463427847a44f4d10ae258a3d08b9073642c9e3b7640f1f93df785ab91993e44fc7ce744e82e7d5ff5fc6859568d85c88c6f4bd84fb7d871ff)))
(br 192
(br 96
(k 7 9 0x1a40a0cc293f47fe0657fc4ff690fff14348f95c323f27ddb01107310582a4530c1c054fdd0464a311ff82237220581511cf1fa8ce83354c0885813d0453a622ffa74fa9e60c6a418a8bebfb815111bab)
(k 8 12 0x31df436dd09f6010b2082a791102c821d8c8479f8427d8ef744d94523878a2c8d98abe200802c7cd44ec66a4fc1304cec0589aac731d81626f205c0a7883ecbf17fda403968f21f2313fd96d29fa03fe3ac30707f7e77e733b003ced58f8ed65ce8ffa7dee88220cfa852cf8aff84de45713ec3f93ef3dc0ff6fb5ff9b36507743b2feaf16441f264337f374de63fe0ae8f4a1fb790b0fe5ff4f16287f466221ff641f1141e16b))
(br 202
(k 7 10 0x1fc8e21c362a07118d13d49e5c9aaff361100b858cd48f99d8224f503e40cc2d488e4f06e4675bdc3c27abf88e2e5ff7040cb99aa1e07a3f55fa9ea0fdbfebfcd86e0dc3e53a1e1873c26ff2a50b0175a19117b)
(k 7 14 0x7112781e2d0595e110475514af0b43fa37edc8883b8223876391157808a3dc3c6c3e65f7aa03cdf65e160e2bf42c3d85ee8f68d07c38760f1b1fb03e371ffdf86e1030e0e22903d61f33a088d879ba1b3bab0f50320de45bdd7e5ea48bdd28064bd4197b34df81677b61b0168dbf0160a77c21aefc761b9113))))))))

set_option maxHeartbeats 3000000 in
theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x50004100040000000000000000000000000000, 0x1000000000000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x400000050004100004000000000000000000000000000, 0x1000000040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed1)
  · let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, true), (114, false), (110, true), (178, false), (154, true)]
    have hbits : (mask true fixed, mask false fixed) = (0x450004100004000000000000000000000000000, 0x400000001000000040000000000000000000000000000) := by unfold fixed; decide +kernel
    exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed2)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1.result

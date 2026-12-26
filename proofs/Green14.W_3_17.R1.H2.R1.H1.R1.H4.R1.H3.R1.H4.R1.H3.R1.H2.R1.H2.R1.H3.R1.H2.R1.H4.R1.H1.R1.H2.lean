import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14, W(3,17). Exclude one prescribed coloring on cells 0..278.
The initial masks encode precisely the positions in the hypothesis.
Each round reflects only the cells within distance 4 of the center.
The branching certificate has 11897 leaves before up to 5 automatic splits.
A leaf consumes one zero bit. A node consumes a one, a seven- or eleven-bit pivot, then
its red and blue subtrees (low bit first). Blocks have at most 144 leaves.

Checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H3.lean
at 8f2290c13ec0dd27234bae7203073cf96614d209, based on the Green14.W_3_15
propagation checker by Michael Siebert. This proof uses a new table of split positions.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2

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
def choices : Nat := 0x7e0e0e841ea337fbcc4e0474409680015bc45b081c8a608f87786c14e7831c5b61e12b8028fc063f9a6df7b3957ae10b3d0242f130d44034520b19a406a8dcd8186b8e0d6dc1d9547cd06c8c99c2420bb9a431112c5863d5f3108a4f23b45baf24aadc86c624a05c8de6035150cc67ab97e2a0d321f4c53eb98b0c1328c0ba734ea24c859579a06c793b9b8a6696c2a58ecb5b15d1a5c2613572502f2c1923c4f261d8e21718526ad4ca6dac445a8e8964655145947f31198e4b261139766751108fc63492acda7552959745f59a84dea3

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
theorem closed0 : ClosedState (140 - 5) 279 (0x10000000040006100010000000000000000000000000000, 0x10493000410000000000000000000000000000000) :=
  (br 180
(br 126
(br 163
(k 7 12 0x9d543fe0f89d232744e3e0c80c12669e094641981b68c212b209d543fe1989d26bc3318c7eec4c00af6771606e724e4a1583d3b3713877e529610dc523d95b4ab83e371ed0a774f938120489a1dca775a88727dad8327f6b215dd99838ee0edee747b1ba5b7b3da300ef624b687ccc330a43cda41e8884a1f93b5f0b)
(k 7 12 0x3f27ea941f11609dc8f8262b330f6268b34858291619e3c8838215ec4c85070d21fe18516693b7b570a71c0e1c3490823130302c7fc541488b1fd9e89ca1298708b4d0ff142e68b07142f67e6eae17c2c7fc39ad9327e2b83d98424ae3fb53398b07eee1f8eb48ae0e9a86a7f603858710b3f251f4b))
(br 186
(br 111
(br 98
(k 5 8 0x49eda20ff929a42d1287e8120159412b21979da459015a50c188045e26905291d)
(br 102
(k 6 9 0x6e1d0f511db40fd328f98325e28b2503a1fc05950ada34c7aa70eb687a029d8cbd8f603a381d7b010941)
(k 8 11 0x73980a620ec7e58661d88c404311240404bd8126a18b2ca80a2080bb96a13ad5dc1f00cea7f9e80708c07efcb5a82a18a63bda9480e0789192a7701c4157df1f1040fecb48e8f645b683e5a87b892ca6c93a9eaed22694e0fd6d07d4d9195640f72f34f12a1ee651d69a33d09c691d00ab241ed07cc1883aca377c594580ad27a86688bc43e646a082bd4d4a0ee23e1259469713d3325)))
(br 121
(k 6 8 0xf22d5f1f90f2be54812d1005b7b4b504bb2d845159300247003da828b7f2d250be023f08a86002b62d095f47015731fa285f2301851d)
(k 7 13 0xbc64656e89a85115b16c2a6b87cc320f261f8cc854507c1ef4224c57c5e328f9831258b02a420ebfa0969ac0ea2c3e606404623c87cc329fe7a12c32b28b11c7cd0c076320ab23683f47cc6d449e807710649a9fa3e664a2cba425a691c7e429238e978798b5f04d071f1e8f2195f1785f471d6997)))
(br 196
(br 202
(k 6 9 0x8a04c5a060214a0a5a5208b3a5a0822d01030711d0c1f33490e94dc191ec3f470081816f482b08a5050dd4a1e60087a41054f692b)
(k 7 13 0x7081802431eb08bc57009ac43056908a116b75082cee580a9d992d0010340984b4055f5729dca9da52900c27f280acb4ccedb80e0f9196990304d2d5f819d02d81989165a458982a191801a0a2c9e22e588b333b426e0be027e6b114029f142dd5f3f810b4311d1780e0b52e1d5caf03a941e875cd3bb8a46bc07dda32bd4a5729010327))
(br 206
(k 7 11 0x1855c0e118085a2a046065a09a18460e308314f6957053589e1d1a6dc45a10d20aa15bcb84603a082d412ac8c042d0829ed20a066bc90ec01134da0a06390b42de9610ca329a9053da4cc010a9ac34a555c13da55c947b002f6825a0604f691698819acac1680978246bc0e0285a30fc8ab3431d27)
(br 216
(br 66
(k 7 11 0x320c884fe5e0bcae640e4c81c310091c542f49824fe5c090128a012d812b47637148b7374709c153b01031266d2d0140e1f8489402b68023f092d0300081b697cb4450084c0a087f130420a4700226093f97014010a4544c009f8486e27070369)
(k 8 12 0x16d48039334464ac17a948bddbe5e09c0e132f390bc9401958940c98a043d9e819697d042700a6a0e8d0bc4c3140882065b162287e0bcb40e060215932c9169485a6e0a3e60d2022d0315c079715e04570645b2e3d8d96925033d1642c81848250307df3739c06018023759391fcd607d8ae157f970e7653d83d504372bec805573b03692b12caf2b84404019708a4b020180efe05a07038b31051f4f))
(k 6 12 0x12e810626a8110caccb374708652358049e14af2bcd6867e0150c1929d051313a0a5b9604c150ca4188767f130510cfc7ccb372bc0e1f2703))))))
(br 108
(br 111
(br 98
(br 75
(k 7 9 0x3888631ff3a9182624968273d16ea80e490b0101cc54381c9c92118d2b2910926b9e2a2a87fc5513839ba23490b0f064ba1cb28bab211974ca0346a7a396fdcf1a4b203e1c883485e18729f3a898b415357105)
(k 8 10 0x78fc0a2882d52a89f8120797cd58685f213896a27e03f140fd9ab6710c671ff1fc27070f01c69910ce63160a09714d204894d30602161861e017f1d487258c235070f0fc6fd501091946181a7a6a32b4f383d0f70540f861f164a5840f732a8446039bc7c072939051101e1600b3a1a713197c80e1a4140d011317c4650979e1a3f6070f8300e1fb2078025f35f104e0d32878fd81ee4d071149))
(br 162
(br 102
(k 6 9 0x664a410093d415d07f6d04a08580511108333d4108e0e150a5754cd308715a20587ba2109071784bf00a5e22c7843f4ec82beae213962048880a42a2333f0d)
(br 86
(k 7 12 0x389eb8401d300f531350982f5ed6384ad8160f5a5440480812e205e0998a41c00b8223330f5a41cbe405014f41e351da267197348165d093b03241c1ea27e0b55013c246820260e0a03839131f82b480b3f4c84888e20a9c99e713b49b1c1f876260b861eb1c0a8280f8fc21741407c7d13521)
(k 6 9 0x91d401cceed5584108d974139d86563a4c4c8401ea60e25ae8488b39c83485878690f066da260989a690f273b04b1aa69a46c6d0cc3d4d958b485aa807691125)))
(br 170
(k 7 11 0xd204876c27a1320f6d591750cc269027da07aa4c0f71d84ac81e860144c3b01a567390160643c8d040f5081318d09382605134d21e4676348892801facada7a6a999286d1b4f5942309412d)
(br 178
(br 58
(k 7 10 0x901492c225e94020f1854a9a3080424d272109540f024056c0f146c41c08c8421410508c02aa119d409011a43d6c2e8041ea237f9fe838586868b2b68246e8083c74a0954fc468808820ae28d0d2d)
(k 7 11 0x4c2721a6da825a1c25a093b19a672330cc48402ed414eaaa1a03c0eb124c423fd2fb00421c76781e212ada813050781202b74a08414aa0781202b617414230108c3c1c2c345d01e0083bbacc0d2ed8bf8809079b3ac8198880d29c8222111a73827843504d5612da9))
(br 186
(br 58
(k 7 13 0x2d1db2e65256d194aa2300eaa11a09689255970ed4e08ed554130ef0e0c2aa0d943b23953384682421a00eb5e74883595650d6908c222141904d247750412d6d0b424d234d053e039d922249fcee2c20f0f9d22d230dba2307090d0f19416869a48c23024441c038681a25c34c40486896c7140dd1095a5540d037440d694901)
(k 6 8 0x25a4faac86169989a430b4cdb494049d954421081ee5e20fd4f0244204aa9981ea0fd05505212f1d70d))
(k 6 10 0x1204c8d3c3f04da4134a0fc4c08b4839295659012cf4a72076e23f0d0af6d711fa096808d220835673084812614d349c86d412d26449150482a1da7c591a3f2d0d0f))))))
(br 101
(br 103
(k 6 9 0x2a0f1098fc1fb3b09583f690de1556c58967e01ee0ada26ce7202a4d1a30c167c4b3f07e162bad0d)
(k 7 13 0x13e06c056739096360b252549e1a128343f2ddf19c4a1892c36a47c00ad81419259f89c5202806affa0f145a02167a0659c1ab38621a7e0fc042cbc00ad8fe0a028042c1501f5d4b024067c2ea5a6938ad0273e0afe134ed0b090102a5a03574252c8cec0b08f2f6703b5b155fd0bae25f8d64c35fc674681e64d2d4b07dc488f1681f44ad191b4053b23c035afe0fb49))
(br 141
(k 0 0 0x0)
(br 161
(br 81
(k 7 14 0x3493f4c4697f07ebf221d8c801acb6a178add5494862059c4ca0d451f0c432b38c9fcbc1919e440f834ba8e2ad6bfc49a61fe4d9c9a22269fc1fafa2e44671f93465245d0f5940d04da609b395d688a7e4d21)
(k 8 12 0x348fc3f191089f9133c629e0587d3e22db42217dc4ecc4937f33d260e3ba773e422603c216e83cec21939f6983b08989fd1f0c891888411988709dcf90b88fe21931f968680897ad82f92f9324c0d07e46256949785e1842085b421d3042c2338a058a43690864ac192fad0562f76b0a24311086cba1a76035140d7f9313027268b1881ea55c582726fe224ed1661c9c883eeab190f67))
(br 126
(k 8 12 0x369a47e0641f69b060058a4b244962680ad81f65912d0cfc7c3487f221e2fb44d201c24069ec1e28085aa8090f07e1e2a03e2c3f203f167c2a879fc881fa501a3e1206e133e2d86f569a09eac5fa7e1e971217c3c0d7143e440787d97c1a8784808d10f0381e2129602404354b01e1f616c6a0212cfb633c3ccf03dcf1a878486a320207f3d863b4e4cf3d091aa5a680256e1c2a1f68e76112b63e4d00e3e7e8f21)
(k 7 13 0x15b9e1d9164c1f2f8232b0fc9bf82b4e4441f8905ec50f878228e76fe1179cc2229c59e22c99d988ad27c7d14844c4888a764e33db45f914901722213f09256126e4beb48e6a258939f24c7661113115a3f0f9115a2c4fd2c9f1f4521c3224421091d4c491091e475d11e1fa63248da8a2165710ed862123ab64c213f2d))))))
(br 164
(br 168
(k 6 9 0x3f9d0d8364a0a2a78212a1b38721a05b074c9333a9faa1282312818ea19b81bbb00d5c60919823ee30d2b)
(br 192
(br 111
(k 7 12 0xdc741a074649a4a5d90c165e1b8413725458560b0d10c165e9205b645b0580e8e03c70c2387b8357a6513053b0741a2510cbc44048e87f327b98c494090d00928868fc5a0918371d4584f2b9789043a0e8585b051f0d04c164b2f21)
(k 6 11 0x9502032264a2b050dc0d2f8586e6baf42e5cd6204dd14392f83e1a029281a56669a35a04fe314712d022b02f12530a58dcf801c44340b22159222b0d4b9889a0d3581d1181453f))
(br 228
(br 24
(k 6 11 0x561d3d9081d030920c052b4d0ac04888ecd80319006169a4a6f83a0d51c3654bc2b0164a1d38caf7c61058798162ac34accfa42f1fd)
(br 36
(k 8 12 0x72586848969a03e72422348584ac10c5fefea551305ea350d318b6ab090f0252cbc090311c93c8434ac4b086260a5e1752c8a050e536567080a25aee7979de732285a6e680b790a25f0b1b05e92892b9f03b3614705c61a3596c0dc4918f222561544d8d4ec12beae210c8c130488f0978b63c8bd82432317c5e4f317c3cc2f739c612ce22168e028544a3c89abe04c623f6e3250b19c6b0d2b33)
(k 7 12 0x2347790d8588d2b0e824337b016128e3c87c46bc95a68d605025c63e1d410d03e9a00a9a3e1d412500aa9a38680616058fe978499711263208fa68099cf18cc1500a1551c1718f89e3d04206bd330b0d02c33bd08be93e054451c218e44c0731032f67)))
(k 0 0 0x0))))
(br 92
(br 204
(br 152
(k 8 12 0x122e0ba881a0b0d83203177302c0305130358e451e436974b0149602a55c48e067e02c1d171102d2e0eb145c64330e82219171b03a7f709026443f630301022190382f8b96018ce1601c445dc40b8886c7e605d94177117a5f0d32dd80703410b0147a480309a067a050b25c0b02819780269e0b011c51cfc0c19018280d070c6021fa3848d8fc38ce41318344e851011fa08e828a790cfc6583858f8c65e066b0f)
(br 173
(k 8 13 0x15ef2268c9641c7910a0e326a5b898b822295140d910a4560ab145d7e40701d4cde375f78505416070450e13ec441c038de2dba340ba141dbf2c4f85edc461174685c4141702a56379b12d226b1e0ca5eeb06856379ba50b606890640622260707e9f71122220cc1c28061d13b422f76033426a138b04417190e20e0682160200d9185053591a6f1dd3aca1e8ac521a0a474012b85003561563030f)
(br 103
(k 7 11 0x64d63704c790d150366f1e0183191898a814c1868265e058162a3706f7701f344ca474440b1b862521dc2e525e320e8d828059b048129e8b00315c705b17630682898c603fc1f1c0a453f1f)
(br 187
(br 68
(k 6 9 0xbd58609f0a57360d05358630f0143e0e0787d3c3d0fc58c40b03e5c663070103001d7d9848031f0c6cc191c5c66303010717)
(k 7 14 0x9c9af445878c82a0b97358262e4391a2a36235c40640c3d7271229bc2eca2341e0a18607ce25070d0fe0307065260d018543d1ac60b602360780e6f010308b071f00c045c24ec1b3585c7fef2cc2a0781f66154f03c2b7ee61b414d602bf887050a4161e21414c62a06260a8e201b183414c404838738e44c159c050a86812360f672260761f20eaf09030111))
(br 117
(br 222
(k 5 7 0x37879ae33152b00e0a18c0c54bc1b02807cb318a8f84c8eb38014c8e81801071b37)
(br 236
(k 7 12 0x4d8f2266b3ad422e16dae020a4b50b0f11cfe0e84808181916c24046cd62381a8a06bfa34541c03329962fb83802471c8186c24dcab054523a038c91a290c46b03077136c0167b980ca1314386787711ac0e80c4c06d594079365f3b1900d6a9a82439ac9a02e840333018505)
(br 201
(k 7 13 0xf00d7f415878681b1fd0783f17e9b804742407839fc8a4b6b84c18cdc5c06620380a1a038d87a1d030107a0d9c8fe83e049b9760b03808e8de5a9bc0c3e9e8c2293f5c15132448a7e01cc62a0184c14c48902742ca0b8480c184500848011d070a814d61c934039f8721d01090341)
(br 215
(k 7 10 0x9a341d1d8e4340f0c62e021209834011b35813051cc3c0c0901402262e09a14eb0d03c02134f460b806011f7283e0b3d02fc6720d8bc1604c545f5c1b5285fbc91729831aaeb26c6a160f053588d050781802839a86301091741)
(k 7 11 0x5c1e0d2cc6e121bc0c378983c14d60081d3709170061e850a4341b0045c269e8c08a2622848bd9807828bc17d60db7c382e1305c04a41151c2fd602b78ac180b0c43c14d60a8723ead71886309010341)))))
(k 5 9 0x3705a94268d234132ffcd244fe1346b28790dc38362b360f))))))
(br 228
(br 146
(br 117
(k 7 10 0x5ec5e688c8318c4141c31828a8248e908c64924c55b514368e8c63df38180898020a9b514ab6e83b05151145f01490b05497320631e017b0ec1ea9118828cf9118a2839a83742f85ad8e8641c040358d140701b30b6016f63b56622acc63a65017509)
(br 173
(k 6 11 0x22f79cc6e8c808351599015030c8280619010b0d46e9cd160a2db74040c735f804ac5f8d63c15457910a0a01190702a37954040c457932c016f1913)
(k 8 12 0xc5d42a0b1e479870acd84c0b0544c099c88a3af20260a3a322780bae8b1b0144504ce4131d790dad908ea15062ea15990584c8f1151603af2030cd18cdcc7c846d1b504030750c75cb09004865f0b18a8a025e4571e01864041cec9c0f901f2060a45032e69618c0cc519011b4048d819426319012da3192c09b8a381826f211d64647c09818cb0b1905870141901dd004010484c0c09304c51613797555)))
(br 98
(k 6 10 0x2a02c7c0b12594338ab18781810d46541f28bb818130aa8ea836d443e86a631dc85343956719c4ab3da96ad7650b05)
(br 114
(k 7 14 0x108e01415723002ae11d443c0149ab0736ba48d70f91070475119b98490fd7873bc1384ea30ee6034c61fae9609aa2b60380ef66f3b08808d8629103289b38c80d91850d4329a22062a7463d0d560ab8396b0e438136f0da6444bfc1901a5cf5441eeaad43153430199b0709999181e50ab9434a10d4d922855d443fc0d64617653201c670ade920a6b)
(br 162
(br 171
(k 6 8 0xa5084f54409acd9ce46f128711d511bc4e7a078631113397704c033e034d45b03d3825033d33)
(k 7 12 0xc6075c9c90e0083998630f068c6004241ce69c0100c1f68e3a21c0107330664a319cd3802471d3fb10d0e12ab81e790f59627258f6024a0091cee671d070aeb6128741e5c570047719a9c941c6c2c6f0441d21130de471606874331b3b8717b0b731c4e609bd9be1c3986b16069f9102c3a04c4435fc7b134441d194505))
(br 66
(k 8 12 0xe608808d9ad9c310ee08eae8c0aed846eea2e63109879aa43d589761d59e8e407cadaf41b6351010321c020080207566b00421b310422be00a88ac280a02b38054101444055547092115f850620a0384c621e21c1c62021c54c87b521c042704e0f6a1e1041c9205124aa025fea209c1c09c1c92eeb2125dc8f2a5aa7f88e672d5dd44f4248113b93ad41c3c0383fdc411b50543030b)
(k 7 11 0x959c008fa8925508878696675008021125d50221a0221a1e062a6b12c0637446079e911e7a44e9040edc08c54aa210305442f32a5f02b8782a5b87898040e0c198906554db268b2e70311250b))))))
(br 196
(br 168
(k 6 10 0xc521e9b81a03496221b5f1730403e0958459d51863510710664dc0ca4c5d1e578220e024e9e04a7a6e0443cc4b0ec0d3c033d2b5704a028e9b83a06474145c8f0321323052b43)
(br 192
(k 6 10 0xfcac2e330442c0bdd106225729050cc039183a2f110b7502c238584856ae2642757dcc2c5c47034137)
(br 216
(br 12
(k 6 9 0x2f8660daf9b92a088140b27a8b64eea1a2e0ae221e4846511830d006224a7a0b8246f004826e273b015030dc64148447156623f7513c1602228040a2600e0236059b111d)
(br 36
(k 6 13 0x6e43074050d0b0ea01058fcc8d1502b7e056446e627ea2202595360080cd61ba7d220b9ab60582ede15814066e468205852ae14b7c186772388fc1985603a35b7500cdc451527)
(k 7 12 0x1141b8a55f358200734161501602153b270f28a0a829081d291b801069e84ebe2e005822e331b99add0a93a786e05430067a0d95ab888112f8b8dc330042a4e374f0150c1d46e1b170dc1e8c2c8c4f0581d754f50058b8e849b81715a791e2b8896ca60c2b19dc80b80cc68c08ad8be16020183a166e0382c993f715271f1)))
(k 0 0 0x0))))
(br 212
(br 103
(k 6 9 0x1c916130d0da1a7a02824362e044320a5e0a91b1e0b8ee8d064b70a8654c4ca413026062a190b051d)
(br 117
(br 168
(k 5 7 0x150ee4a06324b2ee3d2906213052b0b745132ac59450917)
(br 192
(k 5 7 0x18c745e061e35ba80b074382ec927b988a7f5c8988e173105)
(br 216
(k 8 13 0x4c8b800818e9480ba094e480c602063a4e2b04c122e9e1e8ad5c0263a129905ba87507d5819ac030b80f920b82ea64c93a78451d0b150a4164681e9e5705a080f4f2b80f1d0b535c82f490a6b004948e808d8723d00e020f41c2c31808c60a523a03aac290505978184513009d782c75d4245d640b1644e02858e84d050a9581943ce416065e0ab7509af08eea05990048a050b171f1)
(k 6 11 0x186c2f0b0bdba1517014d602a990a03c07bd808385e0a066b0b0123a360144c3180356397509174f1))))
(k 8 13 0x320a6b09e311c21ea023a0321e573108e1e23abb9958184700464245c8d068248d06806008d84d18057300cce02028a4742bb98c4ac5e048ba981a00602163a0a9585d0572002ee33057874f2b004063a360c65b19b3ed803a7958be7c3187818a91e430be02162e4e760b82f660ddb90e0bd990e04cac2f665ff9a0b9ac36ca0d8783205cb9ac39a98e65636098b918d6158d81613172789)))
(br 220
(br 168
(k 7 11 0x2e0bae4530b97de480360a986c11175903656ae0ec0fa99083e3601222722eb20a54d06148a6722e2986e481aaebf61583e2b1b03eae1a10e9c1c9799660c5d3cc15c14ac0492442066b1d324ae1a188493504432b20e10c743959091741)
(br 192
(k 7 12 0x7cfc0c23826067ea7f0535805830e829a9410ae6c1f0c5ae56ae1a08c071100e26d7490f01c468e034ee85cb2b82827a70362e5cd61603cea059ba591645938273f1107e3e8f02c14841c3f1590c170e363c844a1144c93921838f80b870067ea4d35c5238a98310341c9125bc1c1407062827ea4d3717)
(br 60
(br 264
(k 6 8 0x701030864ea60dd1f3209ddc1e60ea203a726e6b958d886d70bc3a7a162d82b262a8188a1c8dc250c08ed84e11f1ad953820e0b60a7ea559905e7ad70b17)
(br 216
(k 7 10 0xfc85110fc5fb2e0dd4c079b82a4e024dc0f273d2fd08e0e0f410308c921d89c922f190dc412319482924c8820e4e560e44c390904e093f51d6bc01ad8083888b85e8b00119170040c4a82160786eea35c5fa8b27089521d210700ef66f0de5251230320a0911011b)
(k 6 9 0x3047a42c784e0e00103411d0b056138e8fe74c2b0ec78370f9c90c0f329071b0ab262a8184e5507a1f99cba84a18924360d7808a39c83f08eda18ab8200c96ea4e0e024a4033d0b17)))
(k 7 13 0x298220924e9d0b07d5c0c0f69bc9e99202ab94833d4868d8099497f245f9b00c0a02898fd0c4917dc1c0a0641a0a0055e322f36008020612823a19c0a888fa2c2bb38221a9e67a4a218431d53d186e01f521aae0fc741e62f743530a40b9ccd81aaf060ac5c2515868570e47d52c0302824046d3cc0521a1706258b1f1))))
(k 7 14 0x7a2f2a46c1b1706c1b176f15903c8d0782a0f914070a82cdea45e1c8b9d9384e8d0344e1e08e4d071b0e45c244287c48520f9295217952ca09182a03c785e13468280d13048f9080f2701a0659059480f033d006262e0141e065e92ee058360b3701b397700e9e0b330a40d5101a0e674e3e2780f81ab8682481c197c4a167a2fb7))))))
(br 100
(br 98
(k 7 10 0x93971fcb22eb686759050f0980103a59a8351f1128470f4d59d641d51c6ab20780943752316416318a8b2024e762ac1f61e07e0854258781de787809aa4819d078e6a3e41b4cb202c543b0735052103)
(br 58
(br 204
(br 110
(k 5 9 0x1916a5c991b14e83192f9044a1297d8583633a0c36322d29)
(k 7 12 0x1224b1b1741ef2069683223bc8b409174537a790025200c045c171f1f702c09174b053071f01c04071954d9e0a6676418065a824601cdc154502ddf738585c37819482a328e41a36b66d918281b3c86a067201c2d5de706c032ddb0d1f2112e03770959c991b0679619929145d0f0848a0107ef8254d2fb0b0ba96cd014cc18c8266020f0356948590d9a80301131749))
(br 192
(k 7 10 0x7229682687fbe92464d4350927ef32e6b0243f9101f4d835ca58d80e6b06e1e02998164702ab812437511a1a5900a3e472d412312c1489c343c6f054906e9606864073505184050d1f2103)
(br 60
(k 7 12 0x2e40f15db489352f70366a15a0f2f7893d8cbe8668dc2c475d175b40c5e9abea087b674b8420243faf67617b823ab8021276464910b68d809c7f5959e3f85d05b417c9182e271fd108fe17417b0339154a77d19c0d8fe06aec7a76d25)
(br 216
(k 7 12 0x4945bd115e4210b86c64029981f1986ba89c0a829082a0149030f21a67aac6c03868ea41230961a92061e0852c018061e1b06019f49401a98e44bd21c821050846c65036701ef222de84206a72a6a0211f1f43c1c4d03654046c24311088e533551ee2109f82171208286804eeabeae2760e21a764a0f27f923077cf4ef60d41032d)
(br 228
(br 24
(k 6 10 0x6803eac0f150d007540c9c0c42a210462b06061188e050af0a34b4341a9682a8f8922a1a06018c928581a7917)
(br 36
(k 7 15 0x13790d8298d9c8941b02ec6bf25080a152353331f0cc1b172e8429ea0b462da974ec8c923390d381f3a97434ce0699c0aed81a8e6dea90c713fd87edb66676464901f1b6721530324aaa02aa3ab061605de415108153b109c818057859e061b066d80a869d9540c941d80d3b25032d27)
(k 7 11 0x7d11524488280944919255c6c24998929ea119f6d454053331e6d4ec340336b391a381b210d5245c3ab299ab9210373a0144a360316a99181b44918850c7c451ac0317af19a07030b8f80f031527)))
(k 0 0 0x0))))))
(br 146
(br 102
(br 86
(k 6 12 0x7e436abd331e2a1f210eaeeb1232a83e2950541f376b101def87e8bc6ecbbe94aac5c40d4160729124cc04df1f53e104933b13f)
(k 7 13 0x79a906f53b2f62f9b28329ffea84635328025ee44879823332fc0e0b29a95303ea652124ddca84fa71b20487c8076a52449eccea564653d8d47b1a87b86ade6124d4bdc1a8040a0a82b32afe51fb948021a85414cea6c4d94a87e40c8091423dfdeda2114ccbef65057cd917d9a7521bb65cfd24107988227d5195021ad48df548f8c9dd8763798bed5273f48021e29e41b161))
(k 7 11 0x3421391f10420d006841b276723e13d37603f4340705402260f80424e6c42183cd4c93092726b7604e7608c2504340044c1202dda984241b139031621a11c1ce426f32a22412e9c24ec24a084e118388eda093b033959))
(br 162
(br 42
(k 7 10 0x1a836c2021830300de7841dc1c2ca4215e80e0b1b330d027034ea26765572a78c60d139f40b55154d4cc948102834595d04e7621030449af4ae835e407c881e9618c3c090281e0737025748c5d318eeb91983939d8059906af60d07211b39)
(br 26
(br 204
(k 5 9 0x2d0b56c050241a4107006961f75d0ee1b1f76f230664afa1c99c0d0321)
(br 228
(k 7 11 0x150fd820928cc3a982d1527024211b0cc552f90672a1b5b09e3335070d027bdab80e824655250943d886556e825a062a80d16ef96e9e0d9ce68de25aebb80cbdc392e050d8399a68352d014ba032246ce4bd0046c412d0d47)
(k 7 12 0x37be470e59c2d09c7c409c6ce41b25338468eb2ee1284e1b6e01b25330951c63deb3a788324103b591b3900c1b0a9741ee01a091857a4d64cdf49401a78665a1aee1a8a215c82467d332500c331b39023108fc1c0c0b1b0db753)))
(br 204
(k 4 6 0x641ea9312c0d1f70f0e41a121852a0fd0d2d)
(br 220
(k 5 7 0x41848b40d1f17704a3606ce44aceb20d89d290db7)
(k 8 12 0x12c232aab8e20160c0795cf154090b510d03c752091884e43b1281bc2b72d00e361dc1c14ba2085d510d0b4d07707052e86c2e806dee3395f302d7117544342d1c01d6c6cbf208246550b9d06c2a4e660946c1ea9300cce018b2551fd00d04e46981f34257900cbd4355c00c7767413092849ed87f46c067201c0c072f50d0f10639030956c9d868d8484a174ec421fc080733150d2d53)))))
(br 170
(br 42
(k 7 13 0x4902024040cba5a00f94125d0a48f39273944eb70f15c878470056c9a9709cb236ee0e0941f7a125bb97c2c5f0f8808c0d9c072e49c6ce5641b05db87c8019682a0e09d7c2ddc02be9020341b7d517c0f391044a3b86ce4be9223ce484337db1)
(k 7 13 0x1cac43e22f8414f048376eb1399509c1f205db87362138066513db897629e356dd5c94208798066d036192e80e1e6a649054322f3273b00e06827d2502a470300f3b7b368073b091b3959))
(k 7 11 0x2ed89c97c01bb83e479b119ce42ff97c530d3595c900e046836a539516a1e011b0d1130abe1600a0601ae8334f100ea607dabb80b623672b207982c01e06f6825884faac21fa2fae80fd20bbac420bbac7851a04e8a6a3f3b70d2d))))))
(br 196
(br 68
(br 192
(k 7 12 0x7d02e8a07110162e0ba1918038888ecc450585a03073708e460aa226c1b85cb4bfd4400cb42c2e7a114b4a40b9681a05969e8452d290142d175fbf05703819b80a1600d445d3dcc0d423472db311c0e23cc9b806889088e2287ecd4b4320a1283406829681988ae108561711053f)
(br 168
(k 7 11 0x697c2451046bfc604d354f11eb15e461a8237e3fa7432d018cca367402e581d4cb4a43500d5c570d014057590c5c065a560b4d4432bc092c813e85a0500604062342168040a5f80604050323371033e2f8221a0c50d265a0641c5a022e31b1cea87024372d010327)
(br 204
(k 7 11 0x16eb0070d2b8f150225a8117c2591444b5031e20406228e6e01f2dce03857bc14a2a1d1a14838235308e742dcc190641c114d969888a3121a640e50859f828268896c5c0896cdc5b298107f4f711030a42f5e0885a19050110d0916818389d14ca412c3fc44de842d14c14cb030713632409022203090ff4a69d2d710b01)
(br 216
(br 12
(k 7 11 0x4080d5c944e80215272d01c167d052065a6f5205434230dc1182b98fc23012d033d04e5a050122d01012227f02368240c74004666c310042c75270d0027909002123abe4e8433789dd49d5190c0e6e2d829886ee628c0e0b3705b112771012d17)
(k 7 14 0x318a80991246ffbc039bb9817911b988ea2b81cdc05204042c7e6018fc543fc3ca6c125a04b3ad8332bb9111c47e05ba8066e27d14549c188fdd427478a815731f8da620a421982c1719b782a4e5190c0e02859b9190279074246521138037b005948cfa102ea01090469e5a1a2508e3a09c465a2ebe0e824da0e9ac2d175f1fd1341a7d6795))
(k 7 12 0x4ccb43a4e14c150d359682d81ed19d5a3a1604844f20666c08e2262ea24444042474051d40202445ff5c4750c41455328224e03c25a2e1ad5cef7505a06020886d11212683ea33488c82958be138a80108d1c23150b1d062010900111095f05f16698ba8229f05023c2025a2e03d8191a380a79112d2b95bb)))))
(br 168
(k 6 9 0x370362e4e09d3c2743211d09c274309d5cac892258c235300c9c941700c2b0ba8938a4342713c0543377d)
(br 204
(k 7 11 0x73231c5d614c78a88a8f1143fc0482b128e455b1960488a3a99f4dc37158d47e088ac66198a70c5d350702208e18d5c42d1a05eec10b88590e8601a16422b4f148767d128c60d2b3313050a43719cd8a23e99a782e33bb0a42f5e1988c2f0488b140499ad8380d037115b09a100611090713aa229710b01)
(br 216
(k 7 10 0x4189a97270211300c24f413a795cac34272f01222fa0620a16571b8df06158cee403388fc01ad82dd481059b8168f228a93f481d939f4940cc9c96a4118986cfa0b0fa265207602064e7a0122221025f4dc3f271d3ff)
(k 7 12 0x15c642c5e004641d1b2706c533f9178ac2b5b1d42a4f120d9142b5703217058e832560a42178310905c8e8aea04c781a308c8569a0997829364d074240444934f80291cb88a05933b2255c05ab83611010901b230b0f43a4e4a02af45605dd4172b54414131a8a889782f117d95bb)))))
(br 204
(br 68
(br 146
(br 102
(br 163
(k 6 11 0xb6551344d0fcdbde745b0f11109a511497c44aadea01a48b6c50713468a4998c93f107c9481236c0af858031f52f8061fbf1422249d110a71292f87c8be509487e661fe66913a25fdbaf)
(k 7 12 0x1cc331511286333f02a4223c71f034a1a705503da08db7bc190ad34be1fb1023e4d1f512411d0d9dfb984fb508888cc41f0cc54fd14085ca1fb06e427fa34f730dbde731b514157fbf04bd9090697c21ecc481ad921318f0766a0588854628c84411156f504406154905))
(k 7 13 0x74849ac2084fc6240a786879618697c2c134e4c25f0934d2b0dc30e44d0c45632c2108ba9a1a6a0e0080222004d4f20339004f2032ec3703abcca9e5781f94b323cdd0c01291d61031071f59896950a47404038facde40441c040c34008886e79955f09))
(br 111
(k 7 11 0x1ea9e00446123a078a9370939035196720ce41a83d46435930dc24758402ca4351f03c8d232b4d06a0a1a8f908510e9e8a56614874044f096ba4601c2d547c24342a83c6a3e0382587a6a49b9a62d89e0ee60c934fc19010b250ec4b008024b1088c54232a8fb68c29a0462a561e85892050094829d3a785d02ce8ccf47c3401d2c3c4d0107d540123092d)
(br 141
(k 0 0 0x0)
(br 121
(k 7 11 0x40a1500614a10a15101553f01901490b61c01a102b7e0123ed0b1cc854fdf809110c90a5a02524893e19afea40b0fa8137e76264161f57305b427e9a8a0c807426ac44de1e1685809b81d9b0a8320b4cc25142d7f044320174e9a9f2d011f)
(k 8 13 0x1c1fbd8881f03c4f98bff81fd2563dab48e3b360c624426af211ee293ad02c5d4db883f273e24817d67e5a056329e0647b122330a0e1f8c664ac2103dcad217b428ecd81925c321442108030a1fd3dd344407268430a560aa161f9b0a58407a4958148eb0be83e4a322288a4213584769f7f01ef69f312d35035937f033a78a1c441c16424993e7e20088462611d88821931500b879d05faa29d5d1f2d0d05)))))
(br 36
(br 117
(br 98
(k 7 13 0x1c66f025641603d46fc055087c4c2ea19882844c141e268fa1815a303c2a0781a8886a517eb01f7e528082b23016844ca40105cbd59a8f1128092ff148e85a995a490862e56a8886160a2fc093f45024060403c75440d540144c125d82c0b43350160b363a1a92878824974750c0698c2a0d43c0206a21f3d00c354080c7d40934c0c042b484141f031339b9)
(k 7 10 0x6d1d12836442cc48ec291947584646d15a330582861051f9b0c4da1744c62761a42698964a04cf61a7261184ed340111e6e0f06ad3290102e3e3714b0a6c740993c740e80a066ce41f0f45c1f0f5462e29832cc23011b0d09))
(br 152
(k 6 10 0x1340a00cb80b8700400858423f0e493b128d80d414329a87a897804a19440a048d8399a6338c38f818160d72db61d0b82cbc17a88167a33012040a0b0f19)
(k 8 11 0x8495e5e148fb8cc4dbd00701091b09a963319094131d8946c56128125e322374c973512e6b7a258dad86e191ac45098b9584b371b0f189064970cb681f6199b052916d4b803394d184660c3f83ef4c7f3510a9735bd0d85e07df804c23312036c69a0d40cbc19b18c9da483206c173d06a569ee6318f054c55e80cd404c340c6c0a4758418979d8c8284b1b0fef406b1c4cc735031f21)))
(br 212
(br 168
(k 4 6 0x10d4c7732486a60dbe9483a5317)
(br 48
(k 6 10 0xd4148102878030500c3cc4438886511150143c4c1481e07c90a69444040ec8c03554703e3cc8d0844c548d0140226148788868a2330aa0203c6aaa06164a7d)
(br 0
(k 7 12 0xf1a9586c0c978324a1b0d61e5646074f4090123a17ac80ef8091d308353c0a9980f7303c4c330129a900563009785752015525e4a178810b80848ed383105664aee4448f00e6a8d278c43506a8c7f0e86752a615dc89829080b5ea041d1b017d)
(k 7 11 0x35172227d0226a078f1515455ef0a5320c8bc1d1ae60ba6416073110c4a06a5e434607b8ff12149085222a60555a577243aa89828720c55a0a2a81a8822560fbbbc621540c4c2c7d044faa2076fdcc26521e0254d7201e5e331200c6616058cc1d5414c2807393787a160b949788816bd4080b091b7d01))))
(br 228
(br 202
(k 5 6 0x2993a16044545c14130380e2e0fc54d3a16020588707531f)
(br 186
(k 7 10 0xf5b03a842e10e260398e685d3b1d1f1747ee41ce88e0e0f80a170840c05193103ebae7467a03e0107710040777a872c491f8a1dc54c4f91a841e1fc8faea889d27d748d424e8781d5d1f43)
(k 7 11 0x11e07a3c0f60a98948f30694a76fb054d64038570415a595513941744c0531430620b83460460a8f5d511acba1be32b31ce24f8a8a2150c70f3a015133da36f1b001075b0270e070527c554c18a3a7c21035d1f06cad0f112c36098c9084b1b09a0e3292016641bc1454a145064044c010907a1d132fd0b4e83304314353071117)))
(br 244
(br 202
(k 5 8 0x7dc9200414009b8aad85c010f85ebd1a669642511e5c366e1707)
(br 70
(k 7 12 0x1c0300c44bc118516d662c8b80c361203c1e2964901e96225501ebd890065e852546f5909112a80a7b8a50385e966a0d8497a0881cbcc9f336b305ebd07179837512f41e96540507f924220bd2437b84888098e638f8127ab312c9223070bb9ac8fa85b25f58de2e289bcdc01934122d9f8aae6a26f1f4f01f6952b0545c17ad02a2fc65500c56de0d8128a2106c3ec21031f13)
(br 58
(k 6 8 0x1aeac92a5cd689beba32b045d66f1706cb94b00a0707d1b79b83ee990bb33724c8bb726fa30060182654342e9184495442e928b9599be51f)
(k 7 14 0x11aaf0f95407a5abc31ad8f9553dc5b1b8935e55a94243181878b6234f86f560e022ca1c03aca6e8c7d129b9881f4b0a83e8a0bc3e810f38c11170f838094a5903c7ec090fdd498f28de7581f825614d74999d378f85b63b08ac1a2e2580cd386b9ab29525434230c74e224a07f232fa3a3e173ac1a428354d4e56a24194cb3c901e23a2e0321b7d17497347d1d1fe54f))))
(br 260
(br 48
(k 7 12 0x8f00c8d46941f18a1887461026aa23180109810b8881e3f703552bc1e5783f2408c144d0c04e583e0294b8d2a980189f685e02a06f42f0363639280184829768ac1c4d1a2a979e483905ca54c510b6a203a994d38a214819ed28211101c9fe6898247c11174f0d06b09117d)
(br 0
(br 110
(k 5 8 0x1286c331b863a6178d63ac20d9acfe40d80934d60e3217a0c3d2503e122f1d11)
(br 103
(k 6 10 0x360d8f4370ba7b98c44681c8d0cc1d3dcc7e1181c23153f898221a81864c4141515a22190535a285e828543736090345b636380d9345131f)
(br 89
(k 6 9 0xda7c8131f2500f5d327c9594e390354e3e4a9e1caa74a068253c1987881f4fa32f3a902e5e1284b73098c69e8c61539525ea6b203d2cde09a8c5c6117ab44a7591f83)
(k 7 14 0xd4bc320ca142e07a34de57061e8092f306a785604869844c090c9884311ea25d0245cdeb25e0d02313188e8949e01cfe4b7301cfe263159a3a713c429c8afdf2f590e414ac9791a1b0da90bd4237f05ebcd63a0347c6e2f25530344fa92a45e4a18464121360a5e65e3a1e20cac2324d42896a31710ab20782e034a522683ee4b091f8311))))
(br 12
(br 114
(k 7 11 0xa94181ea3b4f0623e098d8131f37c1ad83e0673613468287c3fc1501b36131f5b2103282b08268301ee769e1a4203dc3d6561192681e27b99227e20c3d40614443f0081319610de0a6b9b49)
(k 7 11 0xf81f19612949f20da8c01a78069d3d1f04407c844e94a60c34ed1e87a2283314093b1b7d0049a18a381f631cd47a7c4f174f52c07330261e207a3cde9226a14443d7d37250122207a59bc0640eaa7e0280a7e032100d2c7c09a19ca43611701759731b4219313291d))
(br 110
(k 5 9 0x246c37228ab6f42e98cac76106cd67f21a8aa017b07190bc0f0911)
(br 54
(k 5 8 0x1f07c65840bc29c92e4a1a237a48ca5c378290b080f4b852b)
(k 7 14 0x40cdf8121d820cd682a89782d9f8e81204838d8f83a08978b80a8f11ea34a024445cde288cc942897aa88d232a8dc8d078f46f8f0385c25bf03e4a9ee602e2a5e0ccfe0a4a2604686ba6f01494c68e9c0cb08c200bb614ac0120e3e0283e2652c210c5c530a3a0110129004ce14e40220e323e37250260a175443d8221d0c7cbf098e6133b02f4a0f01292f53))))))
(k 7 11 0xfa3e937be3e170051ec500e5439252f05e921790954197ded0e40f10866fa31f2507df49507ef4a6f0bac97b181f7d0b219171540cbc247d0b8a4350180be2ac8c97e38123101e03ca0b92a832b05c0844d4c7e8ceb0bf2a782ba902e272a720aa0c16088b81508ca87fac983a5290d)))))))
(br 168
(k 7 11 0x6b10832fa01276211bdb0ec02060121e22018a9acf41b074299c8263b0a0cbeac87706d4803771dc93bc1d13432917fde02807050a9ab981b028ca5d8413affbc07a7b980621130d2b03a120e89827130d17)
(br 48
(k 7 13 0x1a8ac471a818db514087ee06171111c069311c06112f2506c358488be80d918592e4e358540a9980191a386cf42c050d958ea13898b8688e03cec540a878ad510b8288978020dde83a4d1788bedd8e60480822260142a265600a42260d849e84e4b8e928123d7d0631d81878811101224422b544c92911052f77)
(br 60
(br 216
(k 7 11 0x580f02a88a2525e448440f344544c198291e2ae61798d1800a27465e7a0881e08dfb982a45130062202523a857a266a6002079e81b78ad512bb905e01a64442f3b0f0bd120d8c60622024e06c247a2f7d)
(br 228
(k 7 13 0x442c21898428f0223f21ea25e056242200c3c4c07f18cdce8c2b0d85614e32162b179d918660b2107a2f510317547430accc454c730f58405718ad1caac140ff568e221ea25f72078430fef03c4c0383c8a2ae605c4466024e00e02162f7d)
(br 252
(k 7 11 0x1582b0521005732b02c4e3a2215f5a2ac2bb64e3a224f40c888854c15272b610329315e243d1110d542c008e8f49c9401a380a3203c66244e0282e0f00f5635051903cea0b0d4140d541a826320a422ac521e0a81356028101662150a4045c290f452160a225e08807014480b01091b7d)
(k 7 12 0x64e3a05512420acb80513188c9580a1487803292188e0142c7fa223f3de0281e7a0183c064142f7d0cc402d0d1c0b054e43c3f80ce4144c06a7a293b0a62464db02c5c55a8a38880978008068f2e3da24221eaa8c85805808c93801110c50c03099c97928091b0020f09110161b01197d))))
(k 7 11 0x64616985e6a19890453f1350c908ad07828882a6b03b19089e85826352f250223b10b6875078a20222610901935050157a193b01e260c414d40f09112f1d0270880838660b01e2130085a981719844049e1c138c884546c1100c9c5e0482f030c89cec058c80c84190030212016ec165e223a04dd48d19e42260a572b77)))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_singleton] at hF
  subst F
  let fixed : List (Nat × Bool) := [(128, true), (150, true), (134, true), (144, false), (148, false), (124, false), (130, false), (154, false), (160, false), (112, true), (151, false), (145, false), (133, true), (184, true)]
  have hbits : (mask true fixed, mask false fixed) = (0x10000000040006100010000000000000000000000000000, 0x10493000410000000000000000000000000000000) := by unfold fixed; decide +kernel
  exact close_prescribed (l := fixed) hq (not_goal hs ha) (by rw [hbits]; exact closed0)

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2.result

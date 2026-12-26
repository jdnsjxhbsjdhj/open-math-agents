import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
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
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
      exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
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
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
theorem closedAll :
    ClosedState 0 238 (0x43004000000000000000000000000000, 0x100100b0018400000000000000000000000000) ∧
    ClosedState 0 238 (0x41006000000000000000000000000000, 0xb2018000000000000000000000000000) ∧
    ClosedState 0 238 (0x400000040106000010000000000000000000000, 0x100004b1098010000000000000000000000000) :=
  ⟨(br 88
(br 184
(br 139
(br 137
(k 8 29 0x555572da2a45c91f4fcb28c11b252c514bb21a4b8591522964782f97e28430d6f0a55941148b0bf47c2ec9f1323ac6d85d98296830c9713a58c4589fa9a2a4609651b252c5d86a34ea394f0ab92ea188f811497365391612ca59cd48cd1b656c80835242a08759471262d28f8bb14a2342650d272364508db25412e56c7711613e96a3228a4e44f93f1723352305da8e2e43998b2f65ac4d89707f56c3388b1422f66696f0a130c4fa4a18222ca08bf1422ac978a929e47c2e49f314574a19690cd18a2a6505251322324aa725bca28ad8bf4bc2dca29414045949c8770a9294ac96714227c4589316e8f89ca4606d99aa390d23e5848c91a08d48cc115b07727e8fa5a23e53cb996525e5848c8a90be4fc4194125a6c85292129e4bc809411474942c8abaaa2b63185d96e434b78c530c1dc494bf07b1d64597257833480a8a5a46c8c52325049c88b2964952b)
(br 117
(k 7 27 0x1391668c95522a51ca289707f4ac2e4af04090d0a6539a6147454b295b2165ac598812b22dd4f0af4bc9f81ecc511e459722ac3f92f27e18a9697f2d25545a88d22a21c4ba3e1865689595b14f29c9f8971664d8bb1b625628a8f94f15e6086095327c4e4cd12d2062ccb295b2d22a48aa820ad47d21)
(br 102
(k 6 22 0x2724e54f51cbc94314736c3688116608f3150313e55c4b96d12f2864e50d1394cc264b48ad136a08a2a165644350129a24a908d9)
(br 97
(k 7 26 0x29c2eca510e5f9330ba34c51d4f1822ec770a517c4e50f10625caa85796e24a16e4b4775144945b93615e34caba5628e40c6d03b9694944c94b3022744b8b52164cca696d25a4048a9420af51c5d94b21e4ccc092d12e2dca2a1a2564e4b293f232454859212664b44b91612225cb313325a4949590225a5144856722a55429caf1362e65b90f16622ca793f272ac84b8af50c08f16e9c89728a4cc8d93f25a529412b2454d9)
(br 89
(k 6 24 0x18b27e2aca58790fe5844a9652869c90d22a484a092d24a4ac4d8db12e304145364b929c314ad92125a42c9591b12a2ec8a8db12e488bf)
(br 92
(k 8 29 0x2fc59d392562287b21e4fc4d91b29642c9995b25e3b96b12524c508b49b214e29e5b92329617c8788f15e4592b12225c4e8bb0daa38a12aa26ca195727e4bcb797926624a116a789d35a4bd1f2162a84388b11e2645689113a2849f8d95b44343511f26655c3d91b17621c4953f25e43c4e89b11e2fca50a7a3e28a5f8af2de52ca389b2c242cad93340c2fc2ed4516e42c9f047c5f94a50ca398b3b2734ce94b1565bcc689b2c261539564266a2959216584ad9432aaa68338bf2862dc4fa4217622c3589b2b648c928af1470c4a592132a1542952b266206c286d4642962bc2f92f29c4885d0d656c8588f0f616e4d90f15627cc5)
(k 7 29 0xa389282ed4722a115494ad97e2b69786998a2dc9f846a46a784c9825790b2424cc968d909297e2d46085796e45453ca927222c4995921a4b44b95e07d295030af29e919330bf50c508c122a5d8548d65ac2fd5b08d246494ab07b5cc5685ba3242c90a3e0d318a24ca1979494b694d2425648c9392164cc969360a528a50c48d412bc999212328085289921a534a08c51614e4495191562d45bc27257a8a6d82f93622c5097325a3652b)))))))
(br 135
(br 134
(k 8 21 0xa2aaa59c254991424ed2f14550c30d190bf2d4ad84bd4514e30c658a12c28a88aad622aa88aa94547c48d4f0b923e4548c93b4cc1232e48ca9a6245086d102544464c30c34ec608cd2262548a8b53142a29da3628ec18a72462ecaf9c6244348b914a1042645c8bb2fc44c294db4bc51d610b94cc132245451724d82fcb918a7642c8db2ca58450a9e25e6188fa869285f8d2a764cc29dbd0f26146152f18329e32caf9cf49444c32d25176a281b6c3a9e514898e322c1b551c5a8a112aa7b320b944d510cc8cb2ae53c452662645a99a18a38c44cbb1966ac468cf2be8f8a291356539)
(br 129
(k 7 25 0x14f23e59cada462a433d531324fc999431b230405e8f9964bc54c9e95b2d647cbf17728e53d5121627aac84394f28642c6c95928e1b64c99a2722044b8a92664bc5f96a534294ac98617d56432c6da722b6a693d1476d4c59852ca5d4929634645dc5953928a50c97a7628a4ed57)
(k 8 35 0x17223e9289b19a61cab94b28623e19644ccb2f65789b29e295472a4912ce66c4397b14a918122b595e6784f49424a515472ae26d5507d664b48d911f5645655128609722d3d09b27a5c865889916304a294b2b659844d3d153554b58a52544944d95b33485867a769f94d093153494a3a3624a8c892892a462ce1f448d252cc4949928e5aca2a7222a13e494608cd27650c7d12533d2f15d07d13a59c3989b2a6674b2a4a52c6091b3025aca789ea462cc5b85147d2ec678152454b3a8a2dcc09652b657ca79692324f52532c465591154ec5ac9129a4e457422a57a4a27c5b9691325648c84f2a625c5e4bb29a3048d9161792646592309b1e49c999122534ac93b33422c4ec7d29425e8aaae6d8bc8d923e2e44a93923250d3313b29e56438c9f10e47cab91917e50cb5125276618a7)))
(br 143
(br 117
(k 8 24 0x2764390d29e55c4c8b51194ac874348b40c91a5619c9689da321f440d791152a44f85a98214740c2f9152324ec43ad618a978992bc2bca394611e5c84f9a62ec4ac4ac9c8b951cbe8258af0ba2744896b16a5a45489f1724c84aa162b29f97e0872fcb31390a91a645a4213e1032fc674cc2b24e458d3d2f6918832d2264b98ad1722469589e9731034643d8670694ac698832bc4ac4e4cb63c23281af227a2b4488d312a5589597e28a5489ea162322e4549592664e5210cb1724f8869665382d55914a51c8596b1474345181b4bf12a53852895484558bb0be284408b327622c97)
(br 137
(k 8 25 0x16e15e2aea990b12551cbf10215e4f85f92528a0d44685514a2ac4089516e4b892ad227e9c84b8af2e424a5c89da724b49e8b71825a4bb1461254fcc51962e4718af0b620caf8ab2164f87b30e1dc4a9470ab2be2555312e2ec598992364584b4991c61471221ecb595f25e5fa4a27c254599430f62948b2de2ba62896aae166b389689fa4a2349793b12a5ac971462eca90236a397e928b714655c45a42086aa62dc31965242272a392f12a5f8a3116314658811842ecd9)
(br 92
(k 8 24 0x59d2528e14a978e31472fcb58fa29c628b70c5a06458b3aa62d69e8314bea06654978b72a221aba93d56421a6294316e25cb310d46c24a12234d4f2da18aac852aa2868e315a4f53b034d3b2ce29cbca4a5dca19692ae544b695918aaa855a7e16d2ea8c93b15e9589c8ad15d4942952f2ea4ac9f93d2aa908a78c542c2061a697a4a34a9c8c51462cc1ed3b27e42ca98930914844fcb7086a9eaa8a39214f44346992e1664e52b184434818d32641dc244bf11628c7188f27a2b44c88194e0bf19e868f627a25c4185f10e23c2fcaf1c60d4ab04599e2ecd91250a543429d2327c29c5f9571163649989f2729586790d3145b8819572cc33c5b9334ec53c1753d276858a39234fd45)
(br 133
(k 0 0 0x0)
(br 89
(k 4 8 0x4348c9032362765b92b15d55c5f8a7)
(br 87
(k 8 31 0x574928cb27a2344885cc5faf229c1f5590a729462869434b48d905fa1a4c8aca2a3369f85d97b1b2304659a32ae61c5b8e32ba5485da0210e2a4c3a561161a4538992021169593d2541763b89513938c494831324049f04ca8a4bd032f666c6595b306254959914e460db30bb27c51d651395aca1897ab221a4ad232022568a895aaa232a988193949440c60a363645148a9522dc56432d252a69f834d032be20cc597b2a612c5f8773364bc2d8a38f62ec6c91b22a5dc4a8b74f54f24216758c3b8992d65a49e85aa322c68a95329e2428d89711b2dc45490a7e0cb454ac89928a25c5b9192a45a4549820ee46c608f609921d2b09f9966c8164658fa23c508691523648a97629e4fca98972365449095d2ee4f45b89934d3b)
(k 6 27 0xd328a284209510524943c8a925a4045b94f1a6679652a6544ac8b3ac65acc189110e29ca39032ae1ec464bb25a1a6bca1a13e2dcc515a13a7185d97e27295890a3636440d3f)))))))
(br 91
(k 7 21 0x1230a08a7aae9d8cb2f634c96a1a2fc4eca927a4849f99e29c1966da269d94f0b25e4868b92ae24c6c8a12b62bc618eb2ce29c89a3627c4fc2762549699e55d1b2023ac405212cc276434928a129651d4f26627ca28db24229cad8c32268a8758b914246ca78d92ae434618a7a763350b)
(br 103
(br 167
(k 8 28 0x15e528e319a404a595512a2464ec5645a92f464b28bb91615d4ec991155544ed2511b51c34d4312f30c66a1a202454929612f25f4a688116621a4d891186a08458db5149c85c8435671729d9592869983ba7a2769f8b998717e52caf9471a9332919432f2564a692f2325484cc7710ea98618ae95e65967544a69632ba52c276b3a721fc8d89290e55cbb8c1a7e54c4ccbf28224a9e82729da32a18564c32d4578619962862e44952318653891a02246264b4959334494a19011524f54513d23611e9290127250d2f40c2cc9c95f11951c658a924626cac94112a4bc8a9533644350b)
(k 8 23 0xcd1668d8b90a51234950318624a2e50d10126c5f8a713f1551734fcafa76434b38a717e50d771433025cd5913d4e451c81a6615265848d0d5146c88d8a3a8a484ac99713696896a162022bc86857ace8a84ccdb2ce71871a422e4458bb18a4546997324610681a7636421a6199654cad86194e2fd1912319627c6d8b314740c53945282554968c313610d4ed1b1454544050b55c50c9284c8c2ab249426cb90c329c30cbf0bb286a2a1a28a9193d1b2454554ada3621a15b2948a85796a4953b09f2e430d6517e3651912324a50c818d93352f))
(br 95
(k 8 30 0x2d47592b21a8d834d45494ac93905d8eb36c4a94d2fa56486857a3654ca58a7aae21a5946d8e3136544a525a8c88693e4fd2f04acaf27a2564a92527e43459c75ab2674b2857a329789f45459897a42272264928eb14a1b6494af18a1475cc969571f42ca92a8e54969202564968a8aae24ca68968c24f49c87589715e4a80d9574ad3f2d627e2ae6d9250c2a78928b59474ac8709928a25c718338691821cc4e89112e4a8bb2865343c93914a074629254344942a48c9765aca594f27c4b4a69661474952144c24228e28ebca4a8995127253ca693d28659c438932d62d4969012b26587593f2724348a9254cc14a4552f24a18c8093d2864ac698b513a1e4899331591b4b5895aae6181322f951152968564c34fd0b12b053d4709a3b8c32265642c8911a61b50d27e46c8597227a4049995927231429495a424b44352523254503)
(k 7 28 0xab8b92b251c6282aea293249477434a6943060a1a254b2a825449685c9254fc9e84ca022725a8970e330c4951922a1827584aa3625a494a91011869088694e36427c3349b34c5048d92d272564a893d2463ac5652115227ca1a060549764948a8e314750444d571463e8472562844d8719825a41f47927225c50411c952864ac668a112e27447919264254b51a629cdb)))))))
(br 178
(br 134
(br 140
(br 138
(k 5 11 0x4bc698af19625e1d4a715d3ac2e44e97e26c6190f2c219148d33)
(br 98
(k 7 25 0x116ac92d28a23ca690315650c318a92a62cceb13620624c5588f9a6174b90d31726785c89151c2245c93e1a63ac8d94712d2a46086d2fc33c968bf2bc2a29ba1e29e2ac7193317e9788f9332c24b4a69471c62ccab92f13333c5ba760b729a52ca19d6266518bf21e33c9789f1334ec608ac8ea2289985194a20648897a2e2ccc3)
(k 8 24 0x24ceb13726621c609513225e51f19e32ca9899a7651c968c321e28a34c27c9128648c47c8b1461165b92d1c617e5d8af05ca2e56ca68bb3ac1a4c30d31229d84ecc34bc5988b95225a2245188b2464bc9d8b735217e5785f976234db046851d335448d9991455645792f6a49694d11267826ca18af34c2e8a90f624c5985797e0e4538410c23ac33c5c94628a4889997605296842528678c329648c3f9630f23ac3acc125a43c994cc8198d2f65d4a196f296574a89572c626450d0f19618625ea7ab21324888d861a5e4cca714d2ae5b89995b45c4bc9da3e12f2bd231332767589d8bb26651c3b8cf4dc75)))
(br 166
(k 6 19 0x14753c87af258c7592f48c19675a662269b862af2a7897a8a554208691165b4b18eb286504b0a023029d8611865444dcb9)
(br 160
(k 8 26 0x4044684c99e07719a24d0128a2752f19640c8d86684555908b8ea16d2328a0cf48c619173144e88d2bc3329792625e818cb6a40ea2c6669811d62348ab3244821cad90313a38cb0ab244d3b0a91d69995953c8995b2ae104489432be604b69630b251c979c128a224548aca2e9688b9661a922c8989920624c309331525148ba6e0448ee0968922cab23a8a319e13326e4499a15e12405017e2ca5a33d5905455d550771164cc669865b41dd450c30d445ca90c227446af207545c6692f12d30cbc84d11a2245f89d0c24dc2506086d19aa28668bf26e29c3088b1d63a897a0632c45c8988b1461842e86d1329685788933c2243683919e184c51794cc9d88a0b19172a46593b2a2d493718633525)
(br 146
(k 5 18 0x4b448d3f23e4b54f1560f68988997e226a9aa21a49d99113b2a448866a1e27ebc8a3a2e1726192f)
(k 8 28 0x13745c5494716e33c8190f0c2664a18b91164ec544a7853cbf21e57ce4973312454c093b514629990d218a454a91c650c2ed2f47c0d651c9d98113a08aa9e67972334274350b9294538a7a6e13f6a4c50cf5755125e2a48b97948c2247518613214e5ca2e1dc818cb2fe59c878b3a2656c4dd1f09fa2e22891ad61d64c82e9c614338c8b0aea6eb986bc91ae651cab8e325e9d8b994325e56c8ba2aa289d1a91d44fd5511514a6184ec5caa2a7ab214329ea293b5841729d92f46c28e5382bd1f17e2c2a2a9e28ab594b2861d69b8bc93746c4d861177132898bc97f1452262dc578292b651c4b9951b62ec5fab215e4c9990c2285170bb057ab2a7a5e0992b267a760ac9323a8e304a1043698118a29438d61142544c34b422e9698f19643c619372ce50c4e91f29e58c6683513254c9d91b25e5743a95533245533)))))
(br 84
(br 109
(k 7 28 0x4550f2a6534a091b0a615e9793b2da4dc1ad272b24cc4c84792213e368b512e20c2c62e9452062745a93326e5f89394e2cc2bc8c8bb1062d45b9272765285b8af14e45c20c5994a9685a9271c624c8086b1664b45293611e14c4484da2a13a5785788a40426c992062fc5982294e09b9221fcaa94124a9396a6782fd193ac26cc1)
(br 129
(k 7 22 0x93a8a0a528a67a5a26497941141494558bb11719e57849d2329d4325a51ca793f15629c5782e9762743692f1325055912d24a4d833d4536429c1a4910da4cc4e88d153494a099623249c5394124a32c4b5594dc29e494b095b2ae50457945266678c512e9d814a8c8a722ca090122e14f49d1b13210c5f96a17e464c1053a3226e5f89713a2bca393f2764bceb)
(k 8 27 0x4641174948c97e5786d0c545d2505da2e968932464dc878b72ce898cb1170cb4b48b2022346c88b98228a47c609171768a86282865797e928d91965744054526e30541043a4a4b4cf0cb1171765f89719e14cb30cf25a4dc8c846d41494878c11769d84b45d94a998459173ac2762c9012324cc9b92d1d64946c88d1824c85b92529c28a9f82bd2532c7195729a4dc9688aa3e352ac851c51d252f6624b38730d623ccb2d646c4b8a544c4fc659b22b2604b497929a504c112543c8b8678cb24a3649d89925e48ca389713e304348af4643aca72669387189b2262fcc08eb14a2aaac95d232534b5)))
(br 174
(br 109
(k 8 29 0x7916e33c208b546430849276334b494508c8792f252a720a7a4a4cc10430a72528229d60624793b1961a9010bf4f4a09150cf23649487917322624bc9511792029c94d22a0a199e2ec60a9e25e5f99527220c2bc911964cc9b84546444c658d615e45c9d9d608a668ea27244c929411264ec67823d1321e45c8099522a604759512464cc9b9412ae4ec53ccf0a4308c1075334a293211323643c8b94d2a2a792f21e4cc9b96710626c189034642fceb1a63a83486a2b22083ac751ac1d46794d4ec5e58106949423c48d3922e0748d8912a22729299a17e33c5b8a70ee26c1a94f27623ca8831184a0945134494b30750f22fc208eb079464529411225681e469a72404658bb2841c6464452264f4a092514209a4c8490ea2446691a1324944e44ed25284809192862265f8a70cd33c6d)
(br 129
(k 8 32 0x22e0a5675590ea2d4658a39d616316a27c4ca4654c34c5792f2cea28b31369e89cab616745d4348c579972fe264cc9893025a4a992f2b66d4c29792861d45a99e08fab26795b19655c9989b1663accd0eb70448d9112343c6193b0a393b16627d2325e364a2a9e22e28e8fa0223ea888ba9a19ea0880a3614a27e919330b91865a52f27629ebe9a113b604c88912f25ac58d394942cc1b24dc316679a63c8c119623c294bf1142681a65389f2e4c514521c2fceb0b919e46c4b8ab17632c5f9220da4d82953927a5782295a0455148d08b8bf2e4b193215948c9e94726e25c264cf17e3a89e8eb2724dcb50af43c45c758b323628ea794530c53c9b93349519)
(k 8 35 0x13d2a25151f24a13d564a59452b65450f1a62a215e91a2a276af889a6e23eb48c317e20221e599190b344c22633c9d966c389faae30c304b554c54d1b2661c6978898b3534a385d93f0ac866a262dc4fcb918a3b8ac9a60f234c6297e2d414d430c52b244c9b1531162cc5d8d318a8089291330c47c4d9133ad39036936a298105f8b722cb92b6184a50f62ac5990f1762442693909328a2cceb0b21d6368990eb2b4468469822d43a92508b30c4dc4954353c4e459aae0624d8758cc9b28984789b2b651c1454314e2fcac95e15e2952f09ba8a47c34d591662fc8982292e172134bb18209f0f25293324411a618b22644cc9789195e3a834d45182494ad13327224c60891136364928c5166368ee8c91545c2268b844c75a024f4ab8a71964ec978cf4dd41)))
(br 162
(k 0 0 0x0)
(br 54
(br 194
(k 7 25 0x29c22e9cb62126898d89232ae8089ca8e564c09690b92b28c8a11131d65653f1bd27aca8caaa2116a7889986454028a884a054544991b6226228b31b640c3d8cf06234c3c88b334335bd14e23ec083344558420666aa221e45c599360d9104b0b2a09fa720d6b4a2e44cb90a10d312340cb905436c8b859ad28a840d2746448a4a0c34fc8b822a7227e80aaa0914e4938c31324646d9512aa6052d)
(k 8 23 0x16e25ca0848d1f22a4fa7e2728789fa364bca393314e15729e56c771134b48f88d32a1d65c8489665a45651511336449a2e1b214e2828a966a188988a966a889c87546414e59a7a14260444d592322443b88799622e668932826d84fc8c94726e2a2a9ad609440d3315b30c2fc6113244c44d410c522647d17065561364c094122a544b1a4a22e44c8d99502a4049d8891b246422a5a0c529c818bf3ac494808eb26e4f4968a136c1271b2128b0b0651cb90fe22c518a71b650448a723424dc8194732a314dc99130224aa8892a8250cb49992b2404cd0cb36c6b12e2dc8d85914244c5d8d910e34c608938a71828184d98a28e8f8bf06297e36d17053a2e196819472a62ec4b8bf2822869f8658c52dc5085fb02758a086ca2e6685b88b9364f4658e30772fc5388789650cc31d5ad))
(br 44
(br 204
(k 8 27 0x690db29d3d2722066696d0db44ca98834bc2086916b48c33587302654a78bcad25444bd41057a5ea986da365a89c83ad390db44d232821d68d95322c40d331392268b828e3a89d22655cbca7a1b69c848d036a427cc519545ca88ad0f22351907520627c9789921c23e1065788904e4ac97e6da2622c8796a2a68b81e99a3645688d24429e818cb1c650c89881a66618898c50bc9592823ad3d40c998c315943c15e89a2e19622c99aa632a31519122938a79131b65a427a4e48995e644998ad1861e5592a21cca6844d1723630ca89033345046db02272b68188c313a3041287915a234a8a32244770a722e5c8228932cc2cc47d1711a27e4f89fa4627ea09331b2465150b698a13e3649c89908a034c28a127e0941e96d122174691175652d)
(br 150
(k 5 23 0x1810ee48c718cf16e1049999113e5b44e8a12a65441dc891324fc6d94f1b2654aa8ad)
(br 140
(k 6 25 0x5651749c9e82908a654b689f07a1224c9912d22d24e94d1b24943b86ca2616a1286290e0691221dc244c5134699952da5345643d2ae27c6c95e226a88488b522650c5b88b25e61849a2a13a5988d)
(k 8 28 0xeb4f4978eb36c2fd1f13e554a78c30b48cb1426d99a5a84bc9996a47d531b22e422cb303146944c538d31765546192f2663648f8531728b99109b9220af09c83a8192245c4d07a6445c8771661e5590899172d4bc95318640c59805172a6828e5aa0630c5c8d929a2cd8103d454315511132b247c759331323345085f92745c5c8c30bf4540285f82a15e7194f0ee07a4f93d1661e42d08996a40c3b8b30f2128d89511725681792d4b489a6689d08229c2b6b4b026546c84e9721723349f0990542745387b22c1a5150f222e4884e966928b491a13213247c47a0616a8b89f382644ac97918615e6688717214e3c8538ee1132d54d08b2cc8a8c393332a53ca69695446c9250d4ab24e440cb913745c44cb5089a2a7594d274334ad0b90cb33475866966364a691a228668452b24bc3c8991c61dcca9d53a2704de96929e644c08b5a7a27cbc94d1b623501))))
(br 109
(k 6 20 0x399251d653c8095129a4b4c09192b23341dc818af0cd23c20c9d02213a9684488222e598a30ce5285a93219a3ad3d0cf23445d551392c2404759191125649689a06944d1515a0f222449)
(br 89
(k 6 16 0x116234294a71b253c4b83c9861b21531e4cd302928ad30c6788314623c268cb11a17c758412da22c9d2aa1d68a899)
(br 138
(k 2 1 0x9d2e517)
(br 156
(k 7 17 0x13a2bceb3144b8d315733c49c7721e1966194d40ca98cd08f2862bc808b3a4e3646691f45c27d130b92342ec6795b16e27c8784491e47c45c8f95b21e23eb58b51869f82253754c1dc44a261127184105391f45c6794323208b33d0313754c2dd132b623e718a198613e33cbb1a4a50b915e56c758e323e5e48088d1125b45392f2aa56499)
(k 8 25 0xa692d24e53cac83c98a11e578929b259ca191f2d233424c2329394a30c30ca798a2b29b83c9d611949ca7a9a11a66a0624a26847cccab225c6c89f3624b4c08ad13a234b4a7a27a5a9550b92a25dc53d611d644ccc857ab255cb695529a112968b54fc206a892d264aca06664c084946b5a46093f23e22e27caf10313453c991d613e9e8148a71965a85287a24a668c5031559464a78cd3aa634e49c13623c853ca516a448c6925584495130eb31a44ca994f2664bce49b13021dc9fa9a13f6249793d2866c40f59915e48c8994f3023652d13d554690a51d64fcb39a909a44c8f9812d2264aa93d13e5645a8ad19a23501)))))))))))
(br 166
(br 98
(br 134
(k 7 17 0xa295e3ac619590af1868c9131022365b9230bf4cc4ec8b11332c4bca10bf6044fc979030c25449b83d8d34ec1a54115130c9c881a66246658a393f2ee59cab9370c25046188925ea298133c818af464549431264ec5093f2c258c4fd2326626697981226878508809194aca18a3a722e644c5fa6e226978579864cd17)
(br 128
(k 7 25 0x2329ca0621ca29132564dc4bca093f2265f95326642c5b86aca992b574b585d24619a528a2b826b45499528244c408a0926232bf8a13028b9392561cc3e90b29648c998cd26e22c498ee28c598b4a7e54c9d8cb0bf40c6149199e09146481185284c08b21662bc619332262269f92f2824e52d)
(br 204
(k 8 25 0x2cc2cc5449f4e49988ba5a14745cac90227e4b4e312d50c2cd3d11916745c5fa560a5464a90cf12d26e4f499939139615270912fcb689bab245c66a060898a92568b9552d246c9f92d2b2a395106943c6789f12b38c2253d2bd392564dc4496d2a24b49385788a3ac2bd130f22ccb081a4912a49e820467a06574a891325645c3c9332aeca8cd147564b48ae972dc8879172c250c9393d28433c7192b0ea4f58119105561449c89ada334bc88cad21165089ba2e2a4a884f50325645c9f9332ae2859512b2e4645590c29222dc999514b4225811644b541)
(br 44
(k 7 22 0x13d2269c845a1e134c8981139544409c125a226ae8aead250c2cdad28a2469589392b30a85881a362564b51728224e548a98b51861a4b38618eb45cb4845d4525a54cb48b555c31e5790f19e2dc9b881166ae88bb2a22e49895a7632c19e9392327a544ae9391275149d89f22e4ac9b8930a73ac30cbf40d19)
(k 8 26 0x5e4a991310345c40d5d27642ca29ad382604b089ca5a14e5489690b2c24cc9193d38c1e4ae88928a1d55112717e45d2b1135a44b5432361452a541046cac8d25043c9851669e90215d2bd4716e43c4988b45cb984510217e2a52d11754cc196f2a222e598959c64ec4f93d07733c6582bd2712729e51c244a915e574cf0eb4dc3ac5fa2e81858c9b8a3a4e3ad031635442052d25e186304269792de2e4938d311624c188af45c4f89792724645c409521029e94e08115228c8d94f1823ac9da4e2bc5b91317e2cc9b854aa628e9693914711748cb98eb22646c4f8a916654d5d0455447192f08126e49d2b6e519)))))
(br 90
(br 140
(k 7 24 0x13b0cf2de658a195e909790e354c5e4b70c359c614c149ca795d2e62368682729da1a87859caf0db33d2f025d2f63cbf0c392f15e90aae27c4bc9d92610d24c4ec7591332d370c124e9584f4a1a4e2944f95b2721469d89398626c5d92b26e2fc0aceb126818a386d95e40d17)
(k 8 26 0x51d3922e54cb18c12245d95b2824bc9d93314740c8d90f29e1b64cc958c1196604a088997e45c44ca92428689c8894dd39372574d89371c64ec3350f23633281991256256998878bf22e53c3097f14686941382654c08b2272584909271272a4cf0cd0892a42c99142c434c0891ac230c66927142bc852886a72604ba9955444354302168ba421b65f9611214ac548c12764bd1320646cae99119e53ca89372f2b48302908678d259c6094f5a4bc91b26e4ac53ca71134bc0896e5992fc1a4b089b11e5e4538a127c0d69cb0a1612243489143c5b449ccf13e53c489232724dc5f99512161487a069e836c5fa2623c3e90b242242a19370d21914f5031522422a4a784921eb0881af245c1c6678cb2864ec4d8bf242246b0875a6e25e5193908215ec891743559))
(br 82
(br 134
(k 8 19 0x1210549596e5610c32062da6793b176276718eb4642441095715d484d899122eda890b025e4a88ac9173626944497940466433d212c2302bc9510c42ae485471c64cc978daaba6441a5894e49126e42c718890d22dc898bf2a24049c8c4a5619e1a52f06930c9984ac9119e4e5195141766d9332464ac909612844bc1a4b09792fc909331210cf43d030bf3ac5b8678892ec5151930226629c698bb2e40821443b94f40cbc93311a2ccc08311726184595228a4ac7591322e2fc618b91244085d8b928585)
(br 144
(k 7 21 0xbf564b197f1015cc30d2f27e28ea18d319a65450d0b1d6605170ad943404cf12f4ec2868095b1724649d9395b4186679672169384b4819573160c43092332a978a11125b49f93b24eba84653906227cc09032164ecb0867a46ae82fd2f4ac56d33)
(br 194
(k 7 26 0x4e49b90f1722dc464cf13954c45122a28af15d3ac5145ca5e1454e4a99812da55caca662ce93849c4524645c5c81d1d62bc99a860db24e599c633424e22822a8e56c9793330c4e4aea7e27243d4f11742c22445cbf056d171148792f30c224cd44c4cca394f3024b48995119a2325f8998f642d2b11912b574a91171b92cca78c32ce2bc22e4cc9c88d1148f14e604188cf40434c959421764b49390111e3344b4cf29e224ac93f14260481)
(k 8 29 0x22c9992726e17e8b8a71a6224e0953117584618a29b2202a192b1425440ab99e2066ca9e36ca91a624ed68939865741a49694e1b29192f0bf4ac364968d31861b2ae9910a9404e2880baa17ebca2e23622e5cca99574dc5f83ea5a10293896854a4e1a68b8bf40c4ecc31274adb946425645c99b229c840ca74642a47d33c578d317e644718b919a25a61875aba20691840aa225a8988c9271c62e4c890b2a23352b27e604ac857ac2284584310ec9025749b89319a3ac899513825b4579573024fcac98d2c222939266cc82c29b94725e49c509394b4364548599022dc4ecc325e25e5f85489caba30c5b8b91125d84ec7d36c45c8b15338c2046c8a7a7643c939396e4246ae8af19e11e9d91b21e49c9785d86108a2dc9c8d30f26da8e8c889a7ed282e4898811d62baa284098649c40d3b05b97633ca91174e519081404b393f0fa285b5))))
(br 70
(k 8 33 0x5840b74dc8792716460893a5633c1aa3222e809a103051920622951092c488697208ab488b19643cad87d12f30c93b0a5a42eca3af222e999a11276445c8998cb25669811519186404cf0aeb221aa7212654a8a10228a868a929e4cc80a7612b6e4cd0404a3a7232c999435e4e08bc855464408aead23828192735a24e5499919a615c505e440d19286a393f16633c958e3216544d089ca021f4c496135a664668aada84dcc8a7230c5c8e320250c408a9332334b4b4a053a325a4b094345c818cf2763348591b21e6b4cc93f1526c82bc8192b2026589713930c678d319a2e46c809382634d283eb126b4d09913325845490d2445e4a88af06a4ec9590d137574d099125e0ea645750a38d911e2bc5b98d25e8c9016244dd991132a451454ad24cd951426049e89c8a924e334c08d927a20541044c658d30b730c6693b0cf3645788aa29ad3322a422ea2a820d4c08a109446521)
(br 58
(k 8 27 0x1170abab638c658caa768c92b1b25a42f28693714232d0112b6043ad2d2821b6908b792122e304a394149c2f2cc9694f46c5212c2664a7890a4e10d4bd733024f49b93314f4b49dab2284ab94125613643c8b92f2664f4969272724848918170420245861a2e4dca78cb2764e56912f2424dc8d93322e744e09d51395cc5652d27655c508893124ac791b2aa88c875897a9e869c125a64495867a025049ea4624e18649d3b13b59c7354321651c1553d3a24fc56551202554508d9282206c092b1194846644dd952ba4aca08a1302b482dd1926e50ca098121a224508d945c484aca260bb4649e969202604509d640822e22d691572429c941102624ac879276aa895996382dc90335a1146c95d33417e8b92b35a4eca18911864dcb594f322544bc95d195434a093d272465b5)
(br 102
(k 6 21 0x14a0256c859593028b93d13b4cc45d791b22668d90f554485410349025e4a09031b2618610998aa704d68f2244ae8a28555011c636caf102242478d926e43c678fa12b20575)
(br 158
(k 4 13 0x13a5c97930a2fc979412663649c90f2b2102308a7)
(br 202
(k 7 26 0xbf16945cc29c11132e49d90f19e56c539891b25e49b86153721654c9392b27e4bcc0893ab22e4b4961514d695d266232a78b492f266624bc95d4044854108b92b15221a8c9512825a4598610822bc448b91b212d5641729ba3217ea8880a8211222c812761d6998cf081a3230c898af2829385791943c7d232438eb11e56c499692c21843c88917253c8095d12e2bc858c1a26504348aaa288093a17244c2bcc306232ca08cf25a9088a11746575)
(br 72
(k 5 23 0xaf226714a79b12a65b46e53926638c5c9b527e2f23729caba4acd098930233ca090b2025847d)
(br 194
(k 8 26 0x34ca73645d93321e272819531b64fc978a30a31b29389cae626e6580628c8d9154a793f2a2578698db26630ca883c89a186608cb43440c4650d2164bccf15219e365550d3484514a89276047d10b2845648c92f30249c9988ba420aa3b827d45094a78d9057a8a40c8695904544c90a720aa26827286a8a4640e8d92423c88c902284584a91a40d2aca0223248ca393f256404a795d5d41510b21b223251d1725e48c678b5a1622a8a484508fa4e52d)
(k 8 34 0x1332e49c8b09015649d9891b205c8b90f2978fa40c658d1aa2184348c0a763acc496126630d0d256694969273aa2b22824047d31243c959525f42a88a08a408439b25a41435e460d911032a47d2a2172868eb2d25f40f46255d2fa2a89b8cf405191172562b6434af14654c678bf0ba754938c499124e684b497d1128c8610d29ca8a0d32e42c94206945c4585f8fa53c6790f26e624bc8612763649694127424255cbe9892a253cbc9192e49b9d137236ca092d206204205011b26b5b50810cf22e07a5c9391f4309d508ba7250445d3f28e4dc919b935a46455046d552162aa4e364404579420fa5489c8b4b32da84ad555d56d)))))))))))
(br 172
(br 139
(br 46
(k 7 34 0x9788f99a3b9bd16656cdc9c530250c2aa668b930229a4240cab96135a69425cc307744c2094f1823325f8b515550447cc5080a42c6890aea2428c88c9523645d447cba98221647cbf1a6554758aa98622693a5a0a54b48588c9372265f92f2826a54506ca9e8a8a28a2a5e2ea9b94119a5cc4bc47d554e447d810c897e1a65ba5a12e3ad1512d28a4648a93930d0d)
(br 82
(k 8 25 0x2fc7917f12d4dc25c458bb1868999119154c4dd670292044349b10d56d451b21b20578a6a297e5485ba6611f16e30d852a634c668b518a4b447d912de9c8a2a864dd3947c3e8754344a88f86a604d28abb1a31ed69032666644356d1025fc91a0211f2022096d34a6b45a99113a5bc3aad22b41011a496a2650c8f8d319a908a186b23e44c3b88f09713e5f90d16d32a4e88f9d617e3e8574d92ec598899861a6629721a92c2204979432a57505791330c6d9811523645c92d49c9690321e4845994b25e4dd530b330c9185dafe28aa197311f55c654c296126e50d470c353c28aa99432bc43c930b718629c5797324248cbd8db2b653c2fd2f1663b85b94744c3acad9475a425c5b90f17e4bcab85b90f1164f87729e2ccce83ba1a5c8b6a4e2e655c2dd272864bc1a52140519)
(br 58
(k 7 21 0x47ccd09e26c7598d2825b82fcb729eab9752321d68a89f93330c19a3b8a711330c8102b48c8912265d52147c8aafe19a44c505012e6644ae94f21a0f297889a322429b9390d42bd230af22a4649c9b629e44d2714323e2fca594f0af5045050d3224cd81097a9e4dca092719a8189b829ebf9d62b4cc89751c5f8aa98632255c3d8912c264c8ca262422326290236c665274b4454d9)
(br 202
(k 8 24 0x26e2bc44ca7a3e56c87889aae2429f827e668b91d68f93729e56c8794b5540bf254ad98512230d0d19a26c5c96115a1554509097230cad94128a9985c8999822fc878c325e504578cd27e8182163b92a4cc8f8d30953ac4d95313a12aaa9911862b45ba5a4345c8fa2a47588113a17e908969864ccb9808fb5234a6e30d894644b4ad29e17e0b28f8db0ee1b68c8b32546b44bd1932256cb09552164cc348d695e6081f51f1666689991f2d43ac8198a12d164ae9552662a42fd210cd4dcb0a822288688f8ee53d151552ae9388695729e554b9903145464c08a0b325744fd21053a0656d3309999a18a89a3e21a5cd374042e4d9)
(k 8 24 0x24c2eceb31a9b93f0c34cc9197f1b21d644d2d13949c669410ce98a0c49c8992d2274568d90f23aca0aae5145152d08b47c465ad30a49c818aa85498a578a28af43440c8f8a915e1b4eb1452b41649d2d21452a62c9190bf83e759810af1f48593324e4a86289f12e2645699a081a32504aa84d1262c89391f204b5145364457145b4154698b50f21f46688a4b52106a08ca8a6649393f2662bc4e8ad14728a9c90b24256c6c88a5c875aea0bf28225ea79452c23646192711515)))))
(br 129
(br 143
(k 8 26 0x7582a0b24a8d90f2caa7a16a3046987702c95e628b397e29e3e88a17448c4f4c52a6c884a89933a1cc7599117e14e97afa1d62649390b314eb2a61b41512a1e46ca7a1742d42918512abc8a924422c175392e4614759a529422c5a8b94840d21653d2722642ba2c87712f27e48d4f0f2264af0fa294be89cb3a104751270c553c698a799e6544e4bf095295010b92423ad0d0a716a4cca98752d65748685ca9e878314b927a13d2d45c8a51665ac9ba4e3ac4f5334644f48caa20c3a324bd3727e1165454328eba827a678d317632c590ee6b4c28791b25f4ba8b92a22cc8087d21a2645299a09193953cb593d22c208678ee29e8c8ba9324cc698bf4b41968691919514a0ee668eb0528ee5c9010a393722cab8a61a654d190cd43c34d3f10b2fd5d0b924e3349908b4cc0c89d69c9015746693f10265499afa1744cca90a94b545)
(k 8 31 0x9089ea8e51429ca948ca75e519266334439670fa658a29864bca993b2824e44652118f26653ca98a528a4ec5c8cd25e3ad4349c51d0d03154710e59c358812a64bd2729e27cab93b14a2e49988c9d634c8690613d31e659674dc4f4b30c125c4f4d92a256c0fe8c9332a2314be87d172294a18c328a5f8938cca7a54ca59471165f45c94519a4eca895b053a6e8694342c28e579374fc4bc2f2a78315236b53d093a9e5d4e295b504314b30956144f5451235f44b4a518554427a9392f29e5153907748425a6197e216a18a78654a916618aa193d10e938b92a22766195d21a24e4ed2114327a286998a8a46c2975054a4e4cd45464cf12716a5aca586da9e12a9f849d3d4dc25e50d274cc5bca513d1162cca79725844f53b1b25f4ad9510bf12751c9b8cb12730449cb51852bc4f4752ba8c85f9512669c88caea27a32c5754530e5aca797548d0f))
(br 109
(k 8 34 0x21a8a95e53c9e82c6578770faab89311eb98732fc7585f9365dc505671514b44545a92e8984b8af27c455230b52945182d5130ee25c968eb296435190504592bc5585793e24412a89a3215e548a512628c5a8eb12e5da5e2269084995528a9b8579a60fa65863caf2424f46591929c4b4b71161d69982aa8a95e0a38a929e4e496a26aa9790d627ccb0cb46454d4307d484998bc94e0fa5985ba6e25c52a4e2461434645688314a4dc59a4e4bc4c8b98fa34d3b07d2ea4cca299a0b546449d3b2d6544ae88ca4624e21a9198f276a788c93b5f41d4ae93d28a268b19191dc11e9da662662d4579672ba1f49199615eaa8a793755c4b5412722864349ba424fc49cc79551274848698b2fe57c979572e623c9f8b1a8a2cc2d87717e8a890897a2a8089099a6784f4590995e44a897a8a2942d44dd5d1768696113b182132a2a3215e4fc8b08995e9384ed5d24e6588ca9e25e4f48695d4e449d6b1274cd0f)
(br 134
(br 143
(k 8 25 0x5297e4644bc698a31f43a8c51432327585da262267189797512a314598eb2a642d4f195274968a7a7e1c69d9392464b49f94514a19e9d8931461a64f8a70cf56c654ab1f40b25d88a17e29cb912e2dc6295e0bf29d6b11517e2a48c95b2164dcaa89d17209f95627c31893246544af13abc94f16626e7593925a2dcb58911464c89b93f2464ec9689d1a65ac8c8969d6658205450d22646789716e23c658b306a65ca89392d65545c8c514a53ccd17b0a73ac2bd4f13e38c16ea28a50ea5d4aa8eb3342bcab13216eb58698eb2a229c4a94f2324b491af216e5986997643c1192949daba4fc9c92d2ea14a254af0cd1d4aa87b1325ac539150a543c0546289914a514aa9726789c91932c8b00b26692f38c9b8a712a32d211472fca7840aa213e8c8491322a448ceb1192946144bc9f4e4b5)
(k 8 27 0x4bc44c658d350466828d2f0bf4b4408b330c32c9327609f95e6198121632d671411132bd570699574bc668c353c2bc9712d5ac25e5796a2424b53714f0d32bca893e0fa12d2bc4d943059454a89372d62268594b1933acbf146334598b51724c81a4b50752ae28ca78bb15e2946993b2823152d2dc2d5231512022e45d9211a6458699512c238c5191529e2465b94e0e314e2fc4f85f9a655c9b94b2de24c2bcb94bc65a32464579472ba50c9fa9e514654a50a529c2956b19a2e42ea8c98627685815e3e95b2d69194f32a5546186a15ea881d52d5049c88593b2ae90857b0a19a2465798a27628e29ca09952aa59d452324e4909162462ec4590b2d42bc2ae9785d2be25c9093f14f2bcb18b34eca389da1629cc098f17e8a84d8a395e4e4539966784544c99e15e0ee5c93b4bc8989197622c2b69184532caa89196a19e9c94f1451322d4cd11330d0f))
(br 151
(k 6 23 0x9da3e56c4653333c3347d2f22025791515a3ac4a857a4e5044b4a70cd4dc5c8ab87d1862bcbf0cf2a52129e4f415e4f92d44c2bd0f)
(br 144
(k 8 33 0x2d434c32cbf2669b8af09b8b32864fd3b33c2cccd1192762bcc30bf42c2bca708ca864e4478b32265049f8eb2964cc30c718a994734664caf96f32a5f5192ce2265b8b302a491b5689a7e22ab59392660b550c5396716e5547586d1561dc598ad13a1169c93f0792bd010af2fa244af8ad2de4cc538cf2ea5b434a82658634be867ada2b54316e16a7196f0fa202b09332829d8679722aa4cca093e0b55bc999410fa1d4528b9202555370af166164cd1010b532d0b49c17e34c5c8a74dc7588b2663345792623244d2d1270a189d93b5b4a1ad6678e311e9395715628cbc9852fa30aa38b30fa8c85aaaa2325d9130af5749c85a93714a4e5730cf1dc334ad1472c65aca18bb2725f92d0a9a3227252a6619a7582dd1928e5e48997308a2fc858ad2e416e5c8cd34c0cb15a93a8e4dc4e4eb29d1f)
(br 174
(k 6 20 0x14544c44cb32a64f49e93e1665b91638c4ed0f47c698a793d27254ca599e21ea1848d134dc5f866a1610b47c898bf31e1f44d99d2764e48096a30d3f13b4cca389f95250451519)
(k 8 27 0x21659cab93e8a93718a254ce8a53124ec1652d02549e8d309a24d0b26487af227a0b947d152765156b27227a808c306ca7e9e97909e1ecba90112652c9b91623e4c88f92313f2469e9016646b52d1554e44548fa321165294510b08fad68c8dc92d5e447d3713f3ac919521864dc2a51f4ecb3012a969014fd2717e1b26194710b33ca193d50447c6793b19a24e9c8cb17e30cb510b23e2dc48cab93b2a24dc6297516b4b4555010cf26e55541199254529454fc2764b4c196f2865144a89713e93a320c34fd0f09f24e544ce87d14a3ac608c3196504b52042269e8a8853d2304529e32ab5a3e3153d2fa9f8919521328c88093d1b26184f4ccb2a714a897d33a32c618910fa5a8a50b5a7e9c9476145389e84fa2a4b533))))))))
(br 139
(k 8 33 0x147494448c5494539612ba2fc699692bc8d96f25e42c44d011254dc225752560af44c991132d22ecb78a95dc56d4f0bf0bb4848d8a716650c4c8c5093435570b53ac15e80880aae9c9330af45421aa390b2f24cc44d015b42026d98121651cad9692564dc9988151428644cbb0ada1a609331662d444cc50c23349ca4620216e578c149c0ba579212664ac2bd0111628a36889925202b48b31026182bd0d11328a5489905b4872dd0b14f5d454c9b0c22f29385d4891664842a9d628e584ad84566456d6f18629e9c9334b42029c92716a304498eb137334ad9432424b42a52540c10249d2515a53c5851326e604bc99919a5b4ae9390af254d9)
(br 103
(k 8 31 0x2b69d866886a4a654cd2f6544aa94b2ea9d88daba18a48915624434cb13b54ca193d0af4b44346695d2a62cc65b320a946c8aa420a795e8d9255e426d6913b42c22a9f89b2d2a29390e326e9982bc8da9e4cc908972ae654a2a0619a2f23342f257a8a28a91866aba19ad08a92fa4dd0d0691529d88aad24e4246a7a0619a555214bc0be9529f90d2422343a8b525a4f438c4d9250fa4b4a18cb1521144a9124cd3b09f40c1f4911036642c9020cd43438cae9bb13a50c4389130240cb392d2024f4cca4646c5f8818832e668ca888f316554a294324a15e60c81a1a59ca98cb22aa79692724cc9b92151c29e9290b24225a46d3f1474cc4b453d034bcab8b3276204c3057a3648c4fd373640caaea5f4b694540503136216a989196613f24a65a2a196aa8599b6152494e328624a9082ceb5a06316a78b70a736c4d93b08932c36ce31669e9390d693d2f251d2514754cd91214dd27)
(br 147
(k 8 27 0x624aa9432a6494af38c999011894543f88f2163ac8186d93e48424a9081fd3f22a3f96d095555212de5ecb38a3a7a29c9188aa9e29e25851c8a9528085552527a4052b2bc408449252561f49b9610b24fc9994f25a405030670a93050b32c314b31252aa6689e8e32562744390b2062cc9b88f0ea404928b51d64c86d92d25c20429c9930c19a404ab96f2764b4af1862cc6289f12540d391030a944cd9021d470e312abc90b44c539332762428a91b06919a8080d29094f27a6591e2cc4c84f5153042552d0751026188591327a5e4d9139314b7)
(br 108
(k 3 3 0x2a642c81915)
(br 83
(k 5 20 0x23630c6294522a59c4f9251524e436d2310224cae85fa564dd2f2162cc908cb)
(br 155
(k 6 17 0xcb32cb50ea53c3b92528a2544f8912564bd6924cb514627c918c51664bc48c8d9014344c8a8a8a23695a2614516aab9330ea2549592525c56c59891a264053b1010cb2fca90bf27654c4f92f25685903)
(br 102
(k 5 21 0x2244c9990c61d44388308992543444cdb1dc5553b23648c2652b089314ba9432a2404b490327a2346a55d)
(br 117
(k 5 11 0x89aae4ec9c9a92425144092d2fc5a97525648cb38aaa8e9f85a95217e62915)
(br 91
(k 4 11 0xcb25a4948089b236104699632665cc4b539)
(br 171
(k 7 35 0x12d0b3af25f44ea1a634bda261328d8972a25a4226aab325d45a886a2a28e36ca909321c408304af27c44d5d18a34d2f1660d2244b492d48428a86a4622a9d81dca289b2ce21c8a89f11a5a52f2ba48c9d8cb17634d0121640c998c31674f4a1981)
(k 8 34 0x7740c0beac6869752f25744352313a9791b0bca1a58c91a060a392353d792a6584a88e32864ac62a5a4844595e1152649312b5b430ccb13925c16313f2fcaea5e54c6184fcaf4949596b2462d49097718ab986d9962ec1dc4b8b524258c578bb24632c968c524c408b311628c4b51b09c8fe4854b44cc084c8c34ec18a578cb2d624c4094527c0bf1a5732765bca893d2f22cca190121653c8a89f28a2724549293260465ad20af4b425c968555452ce6649c91b1454fc4f5c12864b44f95e6744392b18a978968da2868198107d4ec4b50b35a25a9084189091b2fc8592326622cd310332c409120532bc81859d132de59c3494b2aa5a4ae92b24246d470e65f8a311a48c5ccc510e26c4f8812fa17ece86292640c9d82465f444a1a314959432061a4af3052f16624a659331162d4a9)))))))))))))))
(br 154
(br 58
(br 108
(k 8 33 0x68843d0b2364684dc8909aaa8770c24ccb72922045288d9162828b8d70721ec7194308f93e5799a1a24886584f90e1c44d93a15e9586b9411964a89391714a508a7a5e095334a306b94b2dc9d90b236254689a609b254a194f0af4046593324a23c9b8812166790304f84fa1651cb099a23e8789312e50c8d84f9362ac46cb709508b224a50a521e5083451b5049992d08794a33d2506f2bc0813264f8590f656ca18af24aa499d2c22ac4b8a145c19a2bd0f16e7197613110b27cb715e494979032b650c67868a364b46b92b0d112f53c21cd71435842c2478d321e2ec508831ac23c790af4ac66a2e23651986142254b496104a9321426188b4c4a18a591723634cc493b2ce47c45a5652515)
(br 156
(br 134
(k 8 26 0x51caf554c49b52fa344ce8acaa223448a3e2e66186194223e9288b9260d26e42895552429d6119623e564b98972ae5ac659612868189b0abac699861852a4a5f4d096129a45d0f0714bea3e2456733e26cb088d1b654c818c32969d847c538b728656caf292244b08cb2d625e619174b42b29d9492c25349691764447c9782eccd45d691170af47d2b1490bb1a20d2448cd0d12d46588d47cad93b27e0a547c4a94b2b24ac4b8db196504a69551a6345011332dceb)
(k 8 29 0x578db052aae61c8b97e3446789b24e32c52cc311750c71861826caf49c5f8a79b645ca194b25e878b986750353c9789b1513ac6d8d122e30cb0ab21d691847d4329e4b4619491464ac929672969d8b991f13633cad9592864ec718d14844c9d61aca594325661cae941266234498ab1c626c51cb511625e6182451f19e2d44989d25653cd105196a484968692c21dc4689912a2744d92b1c6938618eb2dc24e5a89d25a26c719332064ac61a7624229d2312136c5085f8c313a6982aca71274ac4d94316e47c4a8db0772fc68a2e1163444e89316e2fc4d8c31b665a02071132294488d11462351f2de62c658cf28e0ab58c3d94b28e22c979b52ce3ac4d8cb1b633d6511753c5ad271634849193b1172765649396929a484a4b224ace495b2a2584cd))
(br 164
(br 68
(br 40
(k 6 26 0x14a40c3c92d33c4991521e11455853ccf2bc2c87725645c4f8550d23ac35cd30d70a536cbf0b50b536c6989f156154489150ba3e8559960a547c7597616e2fc559a214a4a88d)
(br 52
(k 8 20 0x43c8b866a3e2bc294d30eb4bc34471a4e23e6b824d1f32caa88f8d130e5043ad1721ab498905da6e5b9225d8d314e2ac468a147c27d3d0db49453d2f11721e938999a217671840d1f24e65aca39245c558eb42c2bc6d8a5404594a789721a43c4789f0fa26ee491711f27a6689316e16a6b857a025f89e843cdb32c5d8954543344acb524e5048588790b2be50c9589311634c5d91b34443d330bb24e8b8c094e4bc5f86690b23e4bc3e9d60872dc6d8cd53cc1)
(k 8 25 0x136678bf12e29c2d4d70a52ac2fd0122a49c368450b534443cbf2942d4db11f19e5d8590bb1dc10336cb50de27ccd10324e858529561143685aa2e21646c8b90f24e33cd10e40bb33d030ee22c9d9270da454228d16a422c5a92b22e49c8a9256040e4a10b50ab2446784394e27c9687911634c758759766a45f88799a658528b521a0ee538494db062284092d61428b81c99a1645348b05515c2295e2a25b81f4cd12633c8b9331a22ac229251366a45b9812344a81dc688a724ab18d724e1a2558cb0452dc4cc9f0cf23449c6b92a19aa786892742c96915504454858ab1263ac0eb24e4ed030a322ca78809b66c44a8d119ac089f1425958937219a3e98214a19a5d8cf0a54bc35c3308a206859410d724c5584f9960cd2d4759a20cd2ec32cd125429c23e6693e2ac2ac7d30481)))
(br 36
(k 8 26 0x27a5648088b8d73448f9372364347596e23e80860a0616e4553b09f36c1a4e32d41b65a8e31369785ba621562dcd307598235c4d92a0d149c8d8819224543f92d1a64c44d99e19e668608b70cd43caa9430fa4346d9c919e1568d92f22e4c4bb0d70d14bc1a234c8d9031164890e4b43b8b70973045d8cd30c3047904f8ab1866090d23643c928d31962ec718cf282334af02c93e434818791b63444daa212f30c8f8299760fc5b8af2942dc1f4af28233c5d9510721442c9250c26a44888f13629c8d0688339965a8689862063086599a23e4bc8794f2765646688791f13e359152d23483494a0b65788f96e1252449b91f16e3c88f9c616436cc103596a4f48f87920c27c808db26e3b860aaa4341961d65d8809864348a9220c329c529561222885d9b616a578618f22dc2c91e23565)
(br 70
(k 7 22 0x7f2bc9721c49cab14230c604a099d1c6a59693046892f0fe2bca123e15ee8850a7626c6b8613729e8558a228c49c953225f4b286887921e50c988d715e1844d8a30fa33ccd04f94f11536c878d12064dc8f92f304b289b99a28c4ab1215e1e4390ab0c32ec9794f0f246c4b8558ce34c21cd72761766685114633c3d8af2442bd5106c4af2846789308a22c4b8a312a1445d8610fa50459)
(br 128
(k 8 27 0x14a2dc40c858c307245cb521a1f42dc8b9550fa604be9611362947192a2ac35cdb0950c20a41c855262294408a203927a4ac3c8c31022bc5934ca085a9961864898900ee0a90e608ee35c8198112e1ec9111e4ec718eb0912bc4d840ca132c0a50d0c147c32c9309521a5b84a8fa22c304db2b258424e2dcc307945c718ab15e1f44a8db23e528d20a591749c978811161f42685b0ee618952763045a91f3444346191533c133244608758f28f94103488f2945b85929625460a2e22e579150eb2d4bf)
(br 28
(k 8 29 0x7930ca99371960a54952723e12249c658b52a246ceb1ae2bcb4aca28c95827cc315e0f27597e14e9881e4689ab2d24dc93aca30c518af06b2d4cd0a117e7184999e0a61a6688d70fe19c659272d238c558af091284770b3a4e8595b0fe618e323e3aca88d325646c9d89315e40c2accd1460a1664ba8cd2d4344cf0a736c47cd72d29e8558da0a3244810fa09e8d2508d319e28c5f9312b236c40a2a1961966693114e45c4386d15e1dc5f8db2ca1a459)
(br 102
(k 6 20 0x2545da1e2548d8af24e2aca18d24c49594103ba3e8b90d07910617e7194a23e6784daa21646087d05b88f93e134658b21dc148971a226c558a51265044892b22e43481)
(br 90
(k 7 22 0xac84f9ae3ac8d947186284c10fa23ce89a90c2878cb1b64aca18bb17e49447ceb0eb46c4dc92a2e17e2c823a9e43447c5d8af27a53d1511516e27cd709b30c0a4a50fa0db09127d3d28645cb28591036a44987d25e2ec5284f98635ca11a42064f8b721638c978bb12632c284c320430c508cb3722fc6d8af25e30551)
(k 8 30 0x1826188b22e6a4c08609a621e3e8410771ac2e8e30972ec564b711e32c25e988aca4e45cd48f2408509a226c344911b62bc15eac8ac845206744410a20c4758811331e4308291761f4488d11364a86186084b9869e8911162ec4d812e2ecc36044993b3442eceb0db12a244af0a113e36d312aa122ac8236618b70f25a4609a2e487d31234811527c57942438d10a1254498db25e724ac8eb2ac2dc8f94a16e29c718a10278d11a647c9b9152444987914b2dc6d89b86b1d632c439152ec690cb35c2c8512823056506d94a2dc929411961f49e89522a2eccf12f4f4aa943256434c326e1444b89512638c6795913d47c0694f4868e330c9b8cf0a2255c9189544988989462ec578190b2304294d70e0ac656460a2e122a082ca2a1f4bf))))))))
(br 172
(br 52
(br 128
(k 7 23 0xa732d0b10b53c2dd1f25e2068b88b8c12bc2bd211c623e698db04d96e9b88b8c11262dc4d90d1174846183512154c9ba3e1cca593329e56cb0955326594bf89316e26c609173449e97e18211740c2751f2fc2fcc31964f4d70819864ccce93b27e17e578ab2c24c4a9847d951862792711717e8588b0bf14e3ac8f8ab1162bd211b632a2fcb703d1f49194a12332c5b91f2421e4304c3132136699654540a53ac53d311ae5f9150fa26495)
(br 138
(k 6 22 0x14e35ca194f11e4ea7a4ec758af16e104718590fa28229c4a93b216182878912ba9892121a2643041e4cb30c43435cdb0e22c2608bb0c31649096a21a8b8d3)
(k 8 25 0x688d31562d50b19a2fc5d886a5e30c5782fcb0a1a56c5794f1c6304938714b442c87a861c6919211ae22e435a10688cb2d46099d17629ca789d24e19a4a89109d14e53c6696516a22e434d13ac554ce86513a29c578d30992fc20885982254b709f16a4ec4a8d496e2bc658aa982104d70d30ad93a50cb29532fc6692112a528858d4b42ae868b9a8f88f8991273044989b1a22ec528c309f38c42c93a5e342908db12748c6b84e94f186304688b7246ad90d4c412c555530ee30c67527216585330bb0b4aba4f88f12e6050b35212e818c147c3348b13a2ae40ca71032bc43d3b0eb4cc4d8c30cb16327e3acb73322164e85aa0616e6088798616e7183895e9384e8910ab30c9f8af18213a818b558419a59c93a1e918498bf10f48c5d9b617e334d70af04a86b25eb99672c638d2723e2ae68969352216b5848a8221eae859d0b58458d230c3206d08d74c53d)))
(br 44
(br 90
(k 7 26 0xaf12f4f475946014a59ae4f84124230c2bce3053334a186b97e4193711f45c12e6786b9022ec668bf1f43345f9321ae2682fc939172bcdb08b19e4788f8bf09f12135c8b90d2163344c9064dc30c9e84093e2643d86523d030cf0b7304a71030af19a6d99619e19a2dc5392747cd10af0fa45c93)
(br 138
(k 6 17 0x8f8cb1c64a88717615e5f8770aa1e435c8118645c24c7d4cc9d8eb14612e498871b615e3e8519161ae408bb0bf15e6191705f95e30c9d91f11645c9927429c8b82a182b284d)
(br 78
(k 8 28 0x32c21c49c8793b30d4f0c8a9ec083109f0c329cc10619821825b8ca16e24e618d74f42dd2d04096e3b86b9b621e3886591f38c1e435d1f0c326247c711b6434878cb2fc3ac1f4435311d648d0305f2dc7185b26405b47c9797e30cd109b9ae1172dcc12864c44390b19e43c3c8e31a232c9322e8f9810360c4c89652964cc9188fa7a4343992d2b632c458e328636c9b8930eb2dc2dd3b21e33c3e9760bb1c44c84c97e21c4b8a722e14e6184c96e18629c3b94132caf)
(k 8 24 0x5d8d1196758539ae8f875a467246d8cf16e2bc30c578579321cd0f25a1913056511f45c40c47c8184d1a222c479271b635c2165f8d711e23e3b96e50c38caf12730c43d230b745c9904a84d1965b90222e254bb33417e4f83114e32c6d89310e344ba84d25a30cce9172ca3c85f90b21e3e832214c59c4c8b753c3ba3e23e858931032fc35d170fa38c688db304408cf0c130c65a02254a791715e38ccd10e1f4698a307e1c4658c32621549689317629c3c88120286921))))
(br 138
(k 6 18 0x4e88f9d613e5784ea7624c49c659b624e9981890222c274538bf13662c8b88f30cae83b82d4db2bc6989b0af30c2749305245c5f95e55c8592322e4044989b39a47c488eb4349910d13425493b02182248d7)
(br 76
(k 8 29 0x4349e94f2b62ac574bf22e35c6988b98622e35ca898222ea187189eaae268389172d49b8ae83da2e2d448d4124c24d330d310d24c98a161822bc6189722e1866b8aaab61829b8ab0b293d12a3050b2d62ac6d8af1d635cad9331a9404bf21a8188690121e49c619a221a27c878e32163453b13729e22e388af24634c609274b49b8eb0f61344987f14a12cab9332fc4b84b8eb2a6594275a92aa4f46687b40c1c5170be1cc4088b27649c2625f8a71566b833d3110f274af04aa16718294bf4342fc16c294bf1c4498e31825a8669311ae2bcb710b32224c5789534c0ee4f8518be2045590d22e49c3889514a33c35cb709d1cc3ac938b60ee4887d11712e5784d40406e5b87d11e16e8b9a933a4343d88b24e4043ac912622743990f19e29c7193b3451f)
(k 8 26 0x12721e56cb389f2744a8e31b634c18627c6785b1c65749994f4bcbf26e0af4f49b9012ce27c6d9961b691825410b3ac3993e43cd10a64ccbf47c30d171162162545799a1a24cc458cb1463ac5392613a2bc8b92323e5941964e93e22c688c32dc29e5791717e13a759510d117e6588b19a8684e84e8c332c26265a064bc4991723e33481032a5395e6792124e21e61853a0224c409370af47c40d17121266544b28e321a45c2451f15e24cbf67426242c42ceb28634d0324649c3d8cd0b645c20c8b10330c2fd610db38c14d0c65fa06254459611c625c6b10f22e6a49b1312b62bcb70af12730d3b0a724ca508fa0254cad90b21e38c4b88718621ea89612ca2025793d30427445847ceb24e538c122e4cc61a5a0c33444d)))))
(br 180
(br 52
(br 117
(k 7 25 0x13217e40cbb16a20c448bf2acaf8d327d1f11626c9393711f35c484af18618212a5d8b51862dd17196216a1845caf1b69582365f97511624c6a53d47c6d8b19171164a88d24223e4e8af28632c6050329c2d5150d11962dc5d9174942ec5f94a0af0b52651f10e254389310a752c2651511536d0d)
(k 8 28 0x13a30c28435c9519c458a50c351ca18711120d729cc110f18222c4a9c61824989789534447c8196a13d16a8f99a21e36c6892122a4dc448b519a5d83352f055cd121e294cd132284608b513a574478a72868fa165bc2d452834d1f33422caf13d35c4552b18640d3b08598618221d2b12a4dc304db0a73444dd0f0c11ae4ac3b84f13240c4a98714a8f847d0b1862bc6b99a1562dc66c21cb542c87821c3b30ca58858b53344f4db32c40c87a4a28243c25cc32424544e8cd14a4945a88b38d2710d1b64948595b10e484618cd2062c62751f1412626b84c8d722433495069a3e4ac9287f12e4344c9a25f83444489916a36c878af0f6668c191e28492aaa1126b86b93a29c67d43136295630bf43449d8b04f8bf58cc32c25bc19ab18a751c52d2b14345517))
(br 32
(k 6 17 0x2851f40c9591521a43c434af0b73ac4352518932c42cab0b545c2dcd306d96a5f85a8b294a1c86691a3124a8c091f0bf584c1)
(br 76
(k 8 24 0x448a73220b625e5792524e1cc2fcab09f17e6b8819861866889b0bf0bf40ca50539865084d4c4294db0a513135c6189f1a2494869172dc35c2951f4ec47cd311f2d44e8db15654c929b516e1cc4584d3024dc85a622844d91f27649c688c138c30c868af12a4f44f8a705293a25cbf13634435cb709a67818697a1e38c75857a4e35c33c42c5197e55c718ab21e2ae5b84a9261562dcd109a126458ab868ac6868b19a617e1a65b8a5316645171172bd1f11f4ec20624e5a8af47ca5a56668624af2b622c4993b1c626c8f8db19e25515)
(k 8 29 0xaa8b0853a4a1c9d66440c52710238ca50ae2dc688cb10d3349e9a90b095521a3ac8fb12c080f497b120c4a992a27a2285d83922e4f91511726e4ac3ad1f0a50c4335270cd32d0b12523e434494aa90d0e49e9a91a2b286891a13d1633342292f204b08af07203949db92ca60893849d814844351710d46c928cb22a5954108b0d721a4accd23e0e4558770da2044d12714a1b4608a3176508154609a240c295252d6116879154ec05786635c5b8a61bc86921624a086d0572040790f0cd42c4f88d08a254312b2a2e45419))))
(br 76
(br 204
(br 152
(k 8 24 0xee8f97e4f43989b2362169585f94e21a318938d728c29cab18614e43c9d1365f95b28e1f43351f2860a726e4948697e7584e9ae13a29caf11f4042fc3b99e81881902062306186baa0635cdc8bab0226eae8e329433c8b09f17e42cb710308594a19a3b95d2fc5b92623e4348d90b1d65ac17eae8b72b651cbd989282da90114e454ce92a0e316e6788697e554cd93d20215e4f8d72a646c8a9b610321e42c959232749e92711610343c9590d30c42db50bf50447d8112a46c8a95d1a440c40d0b0af27c9b91f12a1fc6d94210b49c2a22bc819ae1ae2bc3e89d2fc5b85fa362f69e90b47cbe857a1e10342ca08ab15e30ccd0eb48c6d86d9c616e36c4088b454c1)
(k 7 20 0x3046184eaa25f4ae8cf25a5945b8b511714f0c34344350110342c43c858b6a897524e254a527a1a417e579868d97e4ad031174b436881116186358819360c125a35a4e22a2ca869d61222e857867a06518955042fc9e89b15e33c5a9262a635c6198728e27c5b90b27e50c93891a9e4ac40d1710d3ac8799a10b53c869276443348694f25e6545385f93a17f4bd030d74f453cb72021a48b92712a244baa3e0956049e8db1154bca1))
(br 128
(k 7 19 0x29498a1a0a4772948697e344ae87d47c6793b0a349c1849524621a5089196a186a583e9b626230d150950af4bc53cbf1b68b88589f2fc4b9271422ac5b93b15e8f86b91634453d172fa0f615e7596b15622c5193b11f49c3594b25a34471aaa5942568b9b622e61861927454c1)
(k 8 28 0x66a168f86910b46c6b92321e2bc53c9b8951b6a389bb822ea9d8958af1ae3ad9115123e14a538af16a704c893b32a8686194238c4892708d90f42c35c5297d23643c5084a95622c688910952ea66a3e2365b85f95e49c6d85f91b28e5f4458d715e4ecc3057a3ed0868a460bf256254688cd16e85a821ae868498c30b73449d94121647ce34c43348f82dc57aa2a789112657446d4125a29c43427d3112223e8190b27468822d311a259ca795530c5ac668a5186574b28892768788194723e9389d90330249cb533c36c4c42fd1f24e2066193a2bd312fd5129651c71886a9e26c5b9273025bc2695533c488819a621e6897d2ba5943ac891311a2a088fa7614e508a896a45d25061877182989751261344c58113649cbe89522e1a4605412ba59515)))
(k 8 26 0x1414dc9fa3625c3355524c5089f25a32c8190f0a12bc43d2524e1962fc6095b12f4344bcbb29c33c93886a765ac5392d17e4bc27c4a8d118249c9b8cd53ce311b3ac0b75852729e644ba94b2c62fc9695b13b5444dceb25e8589b875a1a2bd170db2a224c9d89f13b38d2b11b20649c4f88d2d618212a8b94e644d714722e4347594145435c40d3b0d75d4334eb216454a6a4210d334434d719d40c35c8127629eba8c8982206aa852b4221a508a88eb102234659554943acd111b1a49391522e25448a3e16e38c8b8cb0d736c3581ca5e24e678604cf48445ca79a614232c9b0a113613e578816a41265a92215e4a82d52115616a5794a29e14e5297e09721c5a92321a45c6d8d317e544909a201bcbf6051f21a2dc8a9213ac22a938af50501)))))))
(br 76
(br 90
(br 102
(k 8 25 0x21640c578858bf11f17e2bd0311f4bc45c9359440c85a8e17e9998905348ca089b09f38c38d2b10306b58c508b925653c9d98928e38d251694e43224f8af2862044a92543c4ecb188fad23ac8593f14a868b742c35d032761343d95710b19c4fd33186216718a110f2bc448931b62b243c578d7142224a7a5e1569294111f4ac59d234f445c24a4bd3d22e4ec86a1eb883ac55a3e1744d87f1ae5947184d1b62842fc935442a2c499926e15e6b8499d64ac8f92746c0952fd692362845c8d709533ca88499b60c461)
(br 92
(k 8 32 0x13e9e89ea36614a799e4ac5589b29623e5189b97e18c8b824eb498147c4b99d30a5ccd095b2aa43d5921a2caa19332724bc4f49d33c558a309d1d65f822c9d4ac1ac630631844da0609d1168190b2242fc4d8ab21604ba3e4e93e3485f8b321a18c8b8a31362acad92b1121a51508b38c33c6b8b324e564a890f22e454719860d65082cccf24c21a46ca391725e0e4d70c2174a890f1364542b247c830f65f8ab16623e5089d9260ba5784591238cc1)
(k 8 25 0x2bc438bf1d624e2fc21c479ae0c88f80a11e7185f9362044ecc310d1652bc16d1b0434cf2bcdb0bf43c8b8579862568594a15e15e8f8e330411f35c890952bc2fce313617e858719861868a8d206123652c9396642c6d93b05785b28220c6b90125e36c5f8ca6049c81d33c274692445193a45d0130cc0825ac64f44d85fa1648c4bd270fe1868d84891621a46c8b8b651c35c5f98209d4f4690c11223acb4a3e18255813a4792b30c6089b12a2ccaf05f8d24489e9b614a4cc1068f9ae2b24b86bb024bc35c9510130c42cbf13b46c604af169224cf40c1a4438348d628c4a8db28415e33c9292b4eca090b25e23c488579362fc93)))
(br 82
(br 97
(k 7 22 0x6789ca023648593f0d6508a71714044d85b2662fc1dd0d0e229e858b912522d1712f19ea1815e80a2e55c9993f17233c9d92d5645a53110d17ea886b8bf0f24e867a1e19e4bc46d2b11b24a6b9590bf53c53d27035d0153d1712743d0310d276718a79432b64ec8688ba4a46c5f92d08b2847585f95e4acb3)
(br 95
(br 133
(k 6 26 0x8709747cb197f2e6a88cf2de54ca593327e3341dd0f32e45c43c98a6e23c53d0d40c28e5395d3aca184c51f25645cae96528a548aea3628a4cc8b9434b40ee5189d16e45c8096611240495)
(k 8 25 0x2ad630c6759732d628c4994b1c64fca193109596514652c9f931434b5a02009ca72562294347d0313736c6786d91f15233ca289b11f40d0f13121a23e75a360c24a8b291f2363ac49531122404b305c52528a2ac599b53425641e8912726743d92b47c98892a3666c4aaba11f14b51469892a0653c564a909d2cc34ccd595170594eb29e58d1f28e2ca8d9ad2b243c2751716536c9692b12a40533056d0333c0f51b1122363f92b14f28a8785ca661125788792221a9c88f9311a43d8879c62b24ac9b94f40553029d7147cae9431b617c59ca79371368b8a7b3238c35d2515243c668b18b2b224956902f95b2fe8b90f19a2555909d3ac0c436c8693a564aea620be4e52d1632628d88f93329e51c809671ae3349291b5452f))
(k 8 31 0x1465c9370d70ca5ad0d12536c3ba1a4b493857a3647c6684f2ba33220c2e49711e55c66a066782e4d71b631852d0d4cc80891067a0636ca712f4ac25d0b12f2a44089792a11636c6913623612e5c933136204d30b9236558879b207312e5c89b152405170a78a71a65c89315642c808d91c62044a8db1522168b8f601750b29e989250464346150312626257898b6a102c08a98fa05221a9897129648c9c93a2061f42d8af126388b933c26d010451b22043e93112a3ac4894e4ac3d8a122e5983349b847d171ae29c8906626e678111422a459aca54c8788bb2219e5c84dd1723e33d9d0cf2964cc288793222ca4481143424aa990d4c445c4a8db13343491a0219e3649b0a914f2cc4490d25a2d62a45588f21a8f89506516c2246914e116698a117285816ccf24a36c33d1b14e4045086938cb7)))
(br 50
(br 92
(br 89
(k 7 17 0x304759151c63b8af25614e8192509a518ac9ae45c498ada961822dd0b10b1c643c2d98604c5152448724a46c1c8250ba40cb495113a6782982d98230c594a30ba42c116488618d62bc5189713a81867ab624c3362751f18653c498af35d3d)
(br 149
(k 7 21 0x9882bcb894524e262a7a064cd1f27257422c931c61b9305150bf30c919250a8a0616c9293322a5c4758e31268d85fa9e4c4a5a0650cb395327a5ac618eb2764946b91b266454d309d23e2249288b45c13a8189f216216c294509d5c44988927249417e24c8f8ee8b8d20bf42c9289f2361a4d1)
(k 8 22 0x18729e24d0f26650c459172dc6884b97e2d6348a709a38c49843a2e56c978d705ba2e698304bf22e75a3e13117e35c698eb2b64bd1f4941224bca593342c08c9f11649c618d724a5186884193d29e1dd0f1864cc7595b1c634c499431ae26c92a7611f2dc9e87b2ca244498d31d64bc274cf48c22c9793d19e578989511466a4349852e2594928871864ec6b8af27a8d827453a620bf4c44594743c33d4322e17e45ca3a6e48c48d3305fa7a5a49886328653c4f85d2725644993335c1161166796f4f4a797b1461463d86ba360d75943d91b24c28caf33613e2e88da5e0f66984b98721e3048b89309e28d0b2b61ae27ceb0978cf2624dc1dca75443048910e24456cd324a0d6b1834a1e0ee4993d15e14e8d97e8fa061592a26a4cc88b1465a49f0678bf27c7588947c29d651a61467184d09f2bcad89328661515)))
(br 96
(br 150
(k 4 9 0x47c591a251ca094325618444901)
(br 68
(k 4 11 0x5923e6748a91b2bc9d93d2ae0f481999)
(br 180
(k 6 12 0xbf206594349863aca728a2ca8b875a1a28ac8847c9d16c21ce30e317e29c9b03b93a45ca29ae28a2ca8194122e46caf)
(br 48
(k 5 12 0x3b94b0b64bc6193b29cec9cd3822026183d05aba917282574b8965)
(br 162
(k 6 13 0x5640ee53a02ac90f47c959412622a28690b18945449c7590b28226c9d9b5382434988d23223ac68941262404a9)
(k 8 27 0x3324055104e8ee1a48f8bf29cb588d11523e5baea0212759116628c2cc348b623e7185388a8db1a4af0718a721635c8f90112ebaa7a13a68885aba057a3e5f95d07729c348951b652d9d11f11f35cd299d18646c719150c30b312a5389f2bc3490b24edc8579572b66c49b8d728e46cdc85fa16a088aa7617e20255c578450ba1e48a9c51a44559d36a4ec1e9412a5311b933ae49851891a2b896506ba3e29e3b82fd0145447d2321e45c22a858418bf4046907a2bc4c45788a8ee47c59c999d60d2c29171ae50c4048fa6e5385f90121643ce319129e30caeae20d747c24e11a060548791518613a9d86b8879866444a8a31664553d07b2bc2745b11521e1163490112a718b21ae2167593313630ce48b70d2684ec8e321e1971ae9889b1860f4e49a13b293853a2ece8574eb2621d6858c334559))))))
(br 104
(k 8 25 0x5985193123653986146439b21869688b90f5140f2618b6166718166619b24588d90f0b64ac7310f1a44a8db04f34c45c364358db29c970969864f86795925638c699472662248087328a1a42ccd94ec24e494c312e34cad9232364b425d371315148696e1663e8518b33ac09146c772b25f87592510b4c4808db1c65c4b487d13a1cc5b867a7654825c564eb1e49196909121c1180a6258873aca990f2fc71889087364124b72e225427246c914bc398b28b71a42a25f9451a65c4ac8e31121a47d47c3ac93)
(br 108
(k 8 24 0x38c358a34c4a388125e29c5644ec4d92a578d703a0dc28a621ac4188f43cae9512064948d8a7a8248cb8985312594b31534dccf08fa62a281661acc32ea9893d26e38c6b91f25e254290d74ac18518526c489662745492f12a4cc4b87333d0b0b345c45c579a615e47c6b965272544718d326e2744090314313a22d172168089b826c60d272cc9291b23e35c918734c4c28af1594049e8d32dc18c1ae21c770c64ec8d90f0b625cb71011524589125e2bc4d8e327a4ac4a8711a42dc89)
(br 78
(br 97
(k 6 17 0x1152ccaf17e4bc368a30b315e1ac9786916c1ec869251d6a794e22e49c49ca727c5452b06b35c564b308f12c29ca310f2724948b92b0e5030d72dc45893848a9e96969)
(k 8 29 0x4342dd1f2562369e83494e25c28caf2066b90f25e1e43e8910519ae0db14e2442d87194624d3111521a2e29791b1463e8988e21262453d112578b703b8a74c487021e3e9672bd3125a0a42f840caf1cc38843d672446bab215b38c6b88f10629c972666786b9592024dc9791f0fa244eb15947c7734c8186d94e2dc7185f0de19c9990f146a7886a9642c4c51b13e1ac2ea988d30e24b88083ba6241847aca1034c4579172164cc8d8a7a1e4880a728d510d264ca1a3e25e8a96b09ba5a52ca19572624549f851a3e86886b82146b285f16e4cc45495aa611f4c5251312a28d8613ac15e27cc890f21629c8b8eeb4899851a9e4f41a5652165644c52507743c4bd152e21d6b48360b61ac18caf1a645c6b86b96e438b48af22452cad92b1b69c8a08359311b66b90b24cbf))
(k 7 23 0x29caf1262cc3885f8d21ac9991725e55ca590315ed49152464accc8e340438c7d29e4ec405270a3166494912161cc4d8458670db1154bc54ce320646c2cd1f24a578338d624a6b84c4af2542448aa9612226c3e88aa4e518808b30e4404b711b1361f48a97e6785f824a8f97e539031261f4eb))))))
(br 74
(br 138
(k 7 24 0x15e4d94114e114468810c21243687f0870621dc3f9524cc0a4a39461c61742bc7f19e4cc5190f2fc5b8891262ac1c653ca395e27c56c718ee3025f8dc8c0b32de8b59595142bc3105212638d1f07d28ab88aca76224c10a7a3e4ec2d8932861acad8892560af304e310623c8b8ab1cc2bca113b34c75869)
(k 8 28 0x3f90e224719a147c2dd0b3926a4c49391d651421a5796e24c3988b33238c518c4a1a54c9891b2b28f8372b486991b16955cb89414f49389b0625b84f9c685857a060930c457895ad22dcc110f22e1ecb891b282c099a17e35c5b9a9286434959451d64e5330579270af43c4c493a3666866a162fc2dc578d721e4985793e6749699e0d724e9e87f34228c758af2724b46794e11b334819450e63ac869171ae29cab04da625987d15222e2fcca8cf28a1cc689992460b28682bc8699e3e81e98928c6985bab20b713e54ceb27e4bc40d2707f2bc2bd1703ea3e29c9e9ae2069d83b92f22e2bd451c622447c8591724c8692d3049ca0211e0d65a48d9a122e9381dd1f35cb8939276202499331c642c2bc6b99a344a1047caf28242c818cd09b43c9999e2ac718d31a26c8624d728223c2d9a912648c8690f216684558cf17e28c4d8262b4b72304a79273341894533a4b421cd91013ac9c8334b71a461))
(br 34
(br 102
(br 139
(k 6 20 0x21a9b96713e53c928af2ae36423c564b90e22fc595450f222c5f8ee2043884f12e21c2f88f1342fc3918207f5949f1632bc34c6129e3ad1f0871162043d88d13e1b23f88f35c9587d)
(k 8 28 0x24c9f29e5f8b71024cc9d8d11d617e6b885982106574b78bf18256c4588f1ae3f8818a34ac28ce32728f89989711e52c3f87907f2dd0f0b71ae9388798604d42c344bf27223c6b9272ac0bf47ca7a06624988811c63449c9412762ac5b97149433d230932bc6d84ece30112a68f89311f4dc6b4aba1686885847da90bf5a55110230c9392321e2dc6d8c204184197e58c81a1656c28c711ae3ac458c10c24e51f0b733c618689032e40a305d34d0b19e2e4aea3e26e8188311e1826b85fa861a27185b8bf43cb893928221a998c31ac09e8fa7610347c87a4a17e10e8f95e17221a7193948c48c714d486d12e352a395d1160f49ca3e38c5790f1b649aca16316e1729893b15ea88a8afa574544d715124a6449887224ab88664cf1a2204938c32829e85451f16e30825cd736c47d332561722565793d38d1b020d1f2dc679431ae2bcd9))
(br 78
(br 92
(k 8 27 0x1ae4f9151161168690f0d73049986b86ba0625e4495925c27a8fa560f620ca70d73ac35c97a2e08722c930c625e49cd10a71167188f83b93e2ca6096616e20c9790f14e27c3b8c10b651816d0f1ae4545b8e319e45c4187190e1a4c30a322e10e6795e12f1a22bd1f2764cc5185792f45c45c8b08733c5b91534c11f4c4771c630c518478d62249285f25619c1ac51883344c488f8eb1b46e4c89710be43c929151f44344390f0ce5aca582a28f8ee75ab22b242d811ad1840ee0d66b92e18cad9372860c4b793f0521343587d3acb188f14f21c3ac8947c61812c3943c4c51b40c1a68184b16e2b28690f1c63488f89f06230c47925112b4868868a1635c9992602553cac8931868b83ad032bcbf)
(br 152
(k 8 27 0x11b15521e454db0af28ca5829c1b06253cbf15b4f42bcb5ab22065586b96e16e9385f98219e6c85790334c2cc40c59cb325e52ca1a1e22c9d881a4a2fa9585f8b346c5650d30c21c698c097e2366b8d913d5546090b5048d8bf504b592525647c3d89f1862dc5588311f49cc887309f34c2bc111822b69d82c9260c46c8598bf0a44341d5a4166878cf0ee24c8f8a91562fc609a20b315631204b654c1955564b497e5f51f1261a65781b0e650447d2324a4345b85fa360af4bd1510330ceb)
(k 8 26 0x4548f97e1a622e6b96e3523c86c95e1ae9e80b4bf42c918e321e2ce6b92b24a46c878790c65f86b8bf34c4f5c114e0b8a1a4ac8f9252fc45cd30c27581fcbf11629cab0aaa8217e7590d0c2356b293d30a44880a7223eb48808893646908923e9388d86b9a69d80d70946d92f2824ccde8e329e564690e643d55035c9f20622c51a3e4b48d91505f95912e50c6945d85141382868409664ecc10bf027d3d24e538539564e42c8af09f18c258478bf2dc27d691a44088b1012cc419861662fc619a224e2ca6b8d110d21e664608d315e0c893a46c88cf1510a8b12c289ba827046250d0bf1e445d011515642fc5f0bf256c8843a4e2a41128fa4a38c8782fc969d66889399e1a69d84ed2b0eb2fc68896ab238cc30b314e9c812812a3e4ec9393921a2a2d69590bf2cc164c322a10e808792bc7d)))
(br 108
(k 7 21 0x22c3ca62598a70531ae262718da14e6986184596e0da3c8691ac0a52f0d72065186b93d35d1f0d70743f88d26e45c22c6921e13130ca70a74bc770538d1052618221ae54814e989864dc8f8a914f27a494c185303a0b4b333c2cc25caca4e34c53cd70b34f41a4a725e80835883021d1735cb71cc1ae50c719450d21b4c325645c398d11c449c6b8d114638c5991f2ac514891312364ac8b8d32021a46b8a925e29caf)
(br 158
(k 7 18 0x14635c678ba2cc689152e4168811b61ae3685c98622c6d1ae30c978bf15628c5b8679162046d89f202454d30f210e3f8690818bf0670924f861b0a50c6897236c4989d92725627cd72b22065648599920228c408b71b627c8a9a61271c62246d2b24585995e1e497)
(br 54
(k 8 25 0x1910eb22447cbf07d4cc514d71c65641c829c5597e206618d725614f112819a60891dc958d328c49c5b2724c42fc878aaa1634c51d1b2462aa46c999593722dc9190f3042fca282ea9e112b194b26256429cd71868693954442cb311f169224690894ec27ce308922cb911f24e22c558c333238c17e1fca592f3ac6d8d711638c77276434a2a022824052d0bf0d7224930710bf4043e9521122fc3b8791b64b4498a30d7404cf0b907328a0b44788b0fe33c4b8869d68193b075a3e4490b29e0bc40d0d24e4ec25ccf1665c9412721fd65085ae20841e8710a76a4b49412723b92d1260d31165c8d20539822dc478771ae22c42cb49a64e4678e32e44992d724988db2023082e4bf1120a72fc4494630a678791b61fc6988b20224d15)
(br 46
(k 8 24 0x6ba8ad49990690693446b90d0bf4056527211b0c43588310e25c859721f49885c91230c028a1294f47d6555c27b221f4ec9cd0b31ae3445f8e31125f5010b49272765651f1c64c55510b202e085ca1a0d72e4689011c62bc4492d0e438d411692029598238c3992d27625c4394624c408b30a330c448af07a36c3f88588f9d64eca28879d54c447d370af38c619821722e2609452fa86830d3140445aa229e4ac2243b8eb47c6d88b2061724b89f1ae22e999251861561d65ba022bcd30224eb2fc6986935243c9d94f0974e43887f1c649c2e4c31713526b8aab2a5049890118425e579012961845f8a318635c4488b1a667807d3055928a5f45b87125620c47a626a4304e097e33cb48eb1a622515)
(k 8 26 0x2bc8189f0ce4b4ab97e35c8a8cf0d115e698579c6a88810fe1a9312579520e64b8b339209e0e628c6b15215228d1f0d17243f8e311521c8d1310fa808618578a921ca585ca2a564544d70a22043483e8e62dc21d650fe22c19e5c9a62484c5152aa49cb28eb2565a4ac8691264b4688b72a26d84c4b32020e32ccd117e34c61830d89544545590d224c790619a21e812f29cb38ee0a92bc47cb338c408930e34dca586b09314c404d7049a2a6d86d880ab28b82cd312e26442bcdb2aa1c661a1e2ce4bc408a90b338c3f94b0e336c2e5c91173ac3593b26e49c47cd7282958939a20fe21e11c250b31b6434499c1454858d72fc7d2ca5a41c9820808d11f5813226f4a29272fa182a09650625a4d493909a05197e234928fad49390e652c678519a6435512fa624e496510e5a44b8468bf1a6978c12e452cb711644861)))))))
(br 150
(k 0 0 0x0)
(br 138
(br 158
(k 6 20 0xf2094b30d22245389317260969169134ac8cf0439864ac6d0af26233c4694616e13e6793a02a1864e97e13e698d989793e56c558691125042cc6189f054d904dab22ccae85d2e24884f8a10e22748109d0c149cdb)
(br 18
(k 7 26 0xee439890a2548db0e648cc295e3ac2bcc307d27c1f47119d22427cb92ca0ee30c9387f28636c6d11f4ec304930b923e3041e96e182508504a9134141084c123416c27624e4fa62624b294130a5a44695e5c42bcb71261b45f8b9186678d314524e8b8a78e313e4ac53c4f8af11a4bc9598115950c519861c4449b21b22ce2cd170c322e27ca298233c3045995225e304db17e3ad01)
(k 8 24 0x47cbf2fc8f8a91ec4589b027a5e5782fcc492759ce30af2ac234a30af172172988eb2cc4c54b0d2152498b3a761312e4a596e25e2e43b98617e2dc4e92f404604a10c316e4c4808cf13e698b48978eb2a46990d2664ac5b90f2ca6048b869012514939b60d215e0625f9c13422aca89691a62cc619b93029890117412f1b615e1e8511f4a58a317e0bf4c54f276544c28615d4d68578db1461b6c09651742e48d14f5c4a29820a32fc4398512f17e5785f93617e2e8b39d61462fc4d9330920f4e324e1528b82bc54a624348b8eb36c2e4d32022ba1645c89b0a74044591713e28c27c5d3042762baaba624045190d30d5904f9862dcc291f0c319e2cc48a9e25e7192b1461c4d9)))
(k 8 23 0x5c88f8679725984494234c6688786695346c619a250416e2bccd14633c538b3246186879b20d915e9889b2ca5489386ca9e2bc5a4b8a3614e5f87d0a92744d83f8c31526b86ca7a186989330cd38c690b312745d2b0af2824c49b92b25e53c688d317e48c9c93322e6d819aa596e2cc4d92b1b628c548ab17e16643caf0c335c9f02cd312bc6688f8d145c9304e5172a28f8b31867586b9aea899a27c46caf1468f92725e24e2c66b94112e28c49caf4f42bc6ba9e19e334a093922e35d4b25626c2464e95b22e5a49c89b36c29e5c9662ac29e9e98611f2e4a126606ba3e17e9893a2bc4389324e45ca58db186758758db2962ac4992b1365a4999521662acd940c2748197329e224718d915248c3e93113134409e8d9b62366689f2724ad3b))))))))
(br 82
(br 128
(br 97
(k 7 23 0x12e9383c9b24ec458610e250c478a107952ca384bca71a45f83b8672c26042daeab38b313a0ee53d7d0b32bc56d0316723c2bc9394214e4bc4d8710ba56c4796158c4bcd70b392223c5797e0b31e43596e12e2bc6b9168b895946098a064cd592c214b55d2728e10255d3b0af50c50a4209f1a42745b8bf14622c678b342d890bb0d24cc6b89d2a22dc8193b26233c5198943452440d3924e4ad2d)
(br 103
(k 7 20 0x25e8f8a49892722d447d532962fd4f11f5ac5ac2108b2342ccb5a4e0b51c4488db1021b64486b91626ca58bf27c17eb5a4209db124489742c40c42d2112a25c5192315e234ac82916637a8a8fa4e24c5793f20652ca6999246246b0857a5a594605a116717e52ca292d5c413e5aa422c24c4a294921aa9857a5e548458b313e1f44086f0521cc308912961ac338b513642c5f8b729c12a40caba3e42c47cbb16652cb292f0af49cd9)
(br 90
(k 4 9 0x8938ca9176564919272762bc498a1)
(br 62
(k 1 0 0xaf)
(br 95
(k 8 25 0x1390c2292a989f112184c087b1740e45327e23c5b99513a8b830a5a272578225173022ec45117664176274a387e2bc7586316627c6f0771aec489c9176442453118723e17d61dc111f45c4bd9511f59cbf8b7262538eb97d0c25849696b38254cb28e232a2ce3c8b5aa25943d9392a60f24a8b30af09f1b626ca584517c478b70f68b8a7946ac8ab9031034c430830a7254c5d92d13f2bc51a4214923e2243fa8a35c3d9530a61174ccb73323ac4cd210724c41a5891c654851447c9129cbf95326e24ca5875a5a4ac4b93f2662fa6451711e1c4598a31312a50b)
(k 7 28 0x36d831366bc1c8910f655c8f8a324652c8192f0ab8468a32bd1f28e4eca892d1064dc8193f2966c9431c62c64786c92e28a27c818630d620cd947c3989d1225ac4b86c95e52c2725d89784f8ce6c88f0f66651714f4b423ea293124661cab0af4341b2624869764bc9194b5643c8eb29c2966c96613e28d2725624e908524b72b652c9694f21a16ea287b25e12a4bca59b24ec35ceb28648c958e34cc2dc9992d2964bd0b))))))
(br 108
(br 139
(k 8 25 0x2b225ec295b23e26e8589babaac88929a5c8a4afa10b176d494966423e5c87950cba86b95952c4a88f847d4927cb290b0d2704d093936a1eccd0a5a9223e564a38ab0d2104449432166696560428e50ccd1a65245c94b25eb482e52f2b2b892b0698b710e5a49f879149334aea3e564b295e25a61825ccd49c4e4939371764ac4485d8c312e2bc448b73345a5b90cd13c53c4f8911761ec4090e169112668871425f4289491743c86694f4bcd0a4a1856a430a8f83915e5c5490b34ac3344117217627d4b02dccd47c23d37172348578f629661965028a925749996511e30d2f0d316766ca18b925e48c6194b26e5954f032a16aca8a0d321c5395b1565d4938d708927c5d86992a1ec5792b2e230d61)
(k 8 25 0x8f8b311f4941025b8af1162ca49cab96620649d370b71a41284891a1666192b14b2065385393b2624aa3623eae893a8a29223e6692714667c6994b2a635c9b94327230d4f09f0f62ecb7993276334a49432a61bc9389b2ca30d5911b09b8cd94e21c8da0620653d8b15224a3595b2ce50c4d9764ac718d71869785d8c31364ac8d8d31c652c5ba661445993f4c417698aa250c1e51f0a75bc5496528e25c4bccf14f59c2cc6711e262564b71594cc47c928e32ce4bc48a4e1765785d9432a653c3d92a2662ccb292f2961eca18488b728633c9789711b2ec57a4a668a7827d1f22d3b09294f03c1e46728e4ec4595928661a1e0422cc57419e5c85190f2dcb98a111ea78ab17635222ccd045966308a792a2ba2ec9147c5843d10f13e1dcc314950ca58a7a5e4b430d1b2564cd0b))
(br 78
(br 156
(k 7 22 0x40ccf21e4bcd717e35a9e5da062d42ec9f16610e3d8a7afa2acb48819162b2b285f94f43c21d3b47c40c9990f36c47ce306112243cc3067a1e9385ca461ae2fca69692c224c578ab10e4b45994b1b6494618e34ac565210bb28e564a199b2c223eb296f16636c998c325649d17)
(br 184
(k 8 33 0x5219c8b88b0f64fd1f19e51cc299124628c4694b0b9a3e33c6b92328e9796916624a90892a3624a9d9722042ca4bcb950c2428f93b15e2d4b287d32206b9721ac469210f62d48db524ec3e8ab28e2bd0316636c2ca5c99e22ea188222ecc8a89232365fc9f9c129a4ecad96732252ca38db242c481ad5927687853d0322e2bcc31175844cc8fa5623e7188f9172d21ae9f94b1af4ecac88fa8623e8796113317ea39991171365d87b1c64aca910f24429e2fc5187909f52c4583989b0a62343d89311645c5b8a33ac4ccd30252ec0724f9862ccb9102644968af1572969d8db05fa3e30d592c22450d)
(br 212
(k 8 30 0x81a9e1592b234d513025f471a9e5f8b747c558ac90236ccc8a894f43c0bf33c9f1562056b08921e13147c9f21a664bb2c226e90857a360db1a48b05b94eb48224a74ac2fc23e44976584024cf21e244109991ae4c4388794941126b85fab242d170cf2cc4944ed1f1762d2a396110f55cad9210b29694951b11f45c47d2b0f621e4ed0b2a4434c089121e28c97897a3e1e4908892a234d330538d240c8f95910227c998a32161ec42ccf2d44849291b2ce45c458d728e2cc7193b2566188d92f0d345c494eb09f30c29cac9ae276b393331224a4bcac8eb5447188ba9e14e15162cab90d0aa16e4384f9aeac88d1574bcbe832ad24ec21c7b05197e5d853a4a0ce23c6b9031164ec6908b34cc092147c47ca7a561262369d959584b9)
(k 8 27 0x2ea0a9a4a8fad233a93867a7619eb097224440819e929ae4ec5f9171d65494f04897e5d82e4bf27649d0b1571ae4ac538b715e13e42ca797e12e55c51a060f2598911029881a43ca6249c9d89295222ce308429e5a5611ae2d4539d9382644389b622e244a792d20623c958ab15e2fc1c86313e204d326609297243495a762fc9791728618cb288125a2bcc32a266423e1ecb28912862046d84222c5446788b16a26c40a062a447c878d724e2a54f05fa1e9982dd1f2b6114409d945c47d2115b262b0838c2130c16c2994e5443d8911911ac458bb11e50cad985152818b52ae1661f41ecb924218c4088b152764c28eb16e2ac5da3e4cc47d1713b4b47185c92617e2e4d342c33c978932162fc2a52d19147c8b8710f61a65d8551022d447cd712230d0d10b09112687861a2e48c938859a614f1225f90330a2d47590d24e4ed1f13b35c47c5c9034ccec8d2ac8b090325635c89))))
(br 168
(br 141
(k 6 12 0xeb19a6d912112654d72562fa99875ae21ae5c859aba0ee55cc310d1b69d86192540c09236d49053a3e2fc791ae4dc9799524657531)
(br 16
(k 7 18 0x2042fc618f248c9da1e42c9692b1252fc790a753c9d8eb1c60972fd0b11613e5b8a49762d4564cd47c6b810287a922168f94204f9862cc9b8cf17e87898a162dc9692b1ae1251e45783c9a62846b8cd0812ed1f16ac481e50f2460e21e42bc509a62d43da3e23e1e4810cd4ac1c4d74340e569)
(br 172
(k 7 21 0x14e34c5b93719a2fc3d21a4e419e57b524cc0446997230c7914f16a30c7112f4b414e5f87b15e5c4998c32ca4b42093916a1c448d0d0aa1c89185ca3e0e24c4390710c45d8d48c316a4cc9da160f22a85111623e0881c8b517230c458bb16cc08d4a5a1485c90d0254c4088ba29e34c5b867a1e30c6b8c2a1a11f53d7312326c4352d1240bf27c51a3e25c9189895e4b4c28b71864cc868cd9724e4389a91944c481)
(k 8 23 0x17e86a923346d89f262c4b524fc9285cae25a45b8af1422e26b819e185670bf40d7107a64433c81092172b48292a79311d6818b54bc5c4d70792846683e881946c392525cbf2763c8491562dc5c4bb0bb204524b32d21a645875aba2066b8a10613358947c1463c8435455c4249691b619e45897ac62d454caf1422e2284c327648d0f0e20a71dc458868a31d62dc3346793e664b48ab2040de8197e21ad085110d36c5aca78bf43c434b510d21e99853d2f19a4b44188f15648c624bf15e38cb49990e41b6a78408db14e56cb49370a2684a99331568186693e17e47cb38b727e664699d60e525053a0659c759720b934c5096b24a48c9d88b13e2d466a5621a204998b925e2d4d722417e40d1f05123e8788199e19a9f93b10d25696859d1f19a36c9d92d30652d6303ad1f176224af9651b68193312e2d46695b2ce35c71a5e48d39))))
(br 152
(k 3 3 0xc31dc4595d)
(br 178
(br 48
(k 8 19 0x51ccf494ce9910cf35cb0892a764bc46d3325a48c22d0b034a922929985113b42c1e5b125a86886819a86a922cc2899145c4dd612464b54511b27e43c5c861ca596945c9190f25a2849d9734341e4cf166b889da720b3495270758d32fcb9871044875872176318712fc678ee65c21c8b16e2e65a85f96624a43c6ba721672cd3b13349d1f14719e36c5b8a3a9249c87845d4924e2cd0b322246998a485f94e33c5995721e2dc2fd0b22e16e6997327e8f92d53c47c4d92f1b61ae33cdc8b949447d911d60d24493b29e5849c89ca464b543)
(br 68
(k 8 26 0x72144cd1690f61d61c9a90e219c5197e17e1e4a71a923e684c096934c38cb703d35c5b8bb4dc5381e8ab99a60d1f33a0eeb38a12861166b8b3a5e4346985f8cd18c2a68f93e092a92a392321e434db0cd14f2fce30e329e51d61012a3603d4950329e19a2fd0b1c6435890d719a695331a42a43c8a297e24a2890d2662dcd099e1251a4a28a327649c6b8cf3526e457853881a4a0de548db11635d8916164435d0d1256049112508f8391421e8928a2c492d246434525170b717ecf8e30e34cc5156111f35c43d3b0bb33c9387195e13b1634dc97a9249caf94b27e56c8b90d3422b6cc96946c2c647d172ce53cc48e314e1149d96113e36da90e323e54cb399121a2449293329e2a5816c414429ea491708a25e8f87a18c10347c696a42861e8722066b82dcbb17e28c9385119e38c35ca90cd42c0f5a14dcb508b01897e5d833c698413020488b624b90928eb45c6792309f35ca288fa1e38d39)
(br 103
(k 5 15 0x538712668f9272462e4b092d2360de12e5384915286853a6e5a440cb511f16a9c8c3)
(br 8
(k 7 20 0x13e8fae242c2786b0fe1145a8712b214e2486987a5c9911362dc618e33025842290b26e564b484915e1c4630b097e4348588d126548524c31532fc5a9690e20932d4b910b1c65487222c33454cbf11a2bc5388598651c91)
(k 8 22 0x772ec5486b9254cc878b303b94f2e4aca3e0d2718912160725a8a919c29d1b0e243c8b87f27e172ac92d1172bc4981a49335c53ce30b090d2c654a8a5f834892922194459a60d3524549271722485c89994f03d94e12637a3e584969590b8a8a1fcd08712c2664e089115e565172fc2fd2527649c458f207711f28469266644b88510af17e08d47cb485a9c61449f02ec91266a4a061c4390b53228588ba8617e1a4b487116e2ed0d03c872244858831362fc81871352584868b718c11a3c96622ccd03349786697655d631735645254547c4d8e314559c9693b24e48cb085f8bb14e2dc9da1e1c66d824ab622d3905d98f0e4d285b0e2604b09693125645990b1a907128448a1a22cc3)))))
(br 172
(k 0 0 0x0)
(br 103
(k 7 20 0x21e46c93921216494d487926e4b4409690e34e497a1a35c9b92110f3428f86f0bb15e4591b16b42c2064690b292c48c48d329c29c5792524447cb4aa619121ab493929224cb096a4482928f881149434a5b9223e7183d2864dca992d246a7881819a724344956911a624968425c4434c3)
(br 68
(k 8 24 0x2fcb0ad21d68d92316e4ac508af0a74342889124e4eca788ba72176718b49172fa29ca78eb24e145251b928a9983351720424c4cd032765c89b94748407aa490f0394345c96912513345c9f92d2469c85796919a958958a228a4e4e309c97e254ca9913021ec5c8a9116045a8a9cb121451465ad392922e4af93e8f83491f48419a9ca761c6938b08a2a9243c47d6924e2e471a161762dc8114521a0cd2ec8117e23e5784aca390345c2bd0d5a45a8a4a4a2a42fc2fd032e42fc858cd16e2e42fcbb2c27588fa424eda97242fc459032864ac23ea499a3524089c97254c47d8910d5849692723625e5a92126e6b8b182fc57947434c8ad24b421ab491b25a5d99915223e50cad96125a4ad3914b6046152116149434d3b14730e334d713938c2fa58d3932a6444092b24a46c858b51424b4cc9213023ac9d94d4cc35c9b8e349c514818a3ad25849286ba7649c43581175484548392e5a1)
(k 7 18 0x14e978bb33a4942e53b2c26e499843ca730c1a5530fe21a7182e42856112a1e469122754ceb124b4514c38d315b28624d6316e43c9293b1c69c8a391f49c0422ccb921e2dcce99127649c668b52665741ea160d34946693b2c662521))))))))))
(br 64
(br 108
(br 50
(k 6 26 0xa723e43c8d88b2765c4d10be1a45b8b89ae1c4359a2684c283134e48c6585d0f21542f8870d2664ae9712d22dc6b9516a44988912a1664d93d)
(br 97
(k 7 26 0x29a538958a1859a4e53c8b94125a4ac859253021a83ca364e8359760f25b82a9421ae45c8d90e05987927c559690ee104d116e1a22dc3987197650c678aa25c5d11b1ae51880a8a08d27ccd08090349d5926620cc49712a233c5595b30235c9682aa4a10e8d8aca2e4e88ba8627a958a30671dc389491142ec8081045d6040c86b2ba28d15)
(k 8 32 0xac84f8a914621c21c5d2dcd7122048a7a9388732c45c550cb2843c8598d726c15621e2ac9129228d271261cc348891422dc2ac553440d64891a19e8a92f0cf13621c344ab25414b45cb734c122679761ae1662ed0125632d4514508ba1e45d571964f88fa7a2ae9198309e11760c8f2eca088b0f623e4182290e21e49865a4e33cad84a92e46c2849b09528c6b814c24e6889ba2e5441b95d1364eca11464f89ba4612a4388b9ae54c4787b0c246c6788ba8222c5b966166a185992221632c388910825ac4789727a1668b91b28626c5b9560d143ce311726628c8d8914ac0c1a1e24c459510e621e5d9424f84d27646c448a312e504678b7494cd)))
(br 84
(k 8 22 0x4051b4bd1f13624c8792b1062853112e29c12253c37849936274cf12e5992514f24e6143386f24a4684522e142404b703793320222cb70fa0b728d4f14f4942445cc3ba023289b25628a1c43e982182404928a10e4979ae06ba3e6788f2760e6488831012cc5d9811421a47192b1265a847cb70fa514808e322a2ec8909996e11a8093116a4bc3e9252864ac7189b13e2ecab06522a2ccb89011221f4928b512e1e45d9d610130a1f4488a1ae64dc71a4216e8687921e26ccb)
(br 164
(br 72
(k 7 20 0x10b27c49a3e2d467a3e33d0b32c96868a361dc8188098628d2711b4944f4678c21664d90d0be8691766889312a8b84690113430d1526212a6682ec5986725e5648f8a30ca45428a7a0cf334818cb0c25a89328a4c50f04f92522e6148f8ab2d414f2d53d25eb98cb2560d42a8d309a1dc4d8a312629cd7)
(br 96
(k 8 25 0x25e21e4f90b2b240d1f27626c3342ca4e38c47c6689d881a4e22ca08b25988d11f24c42d2b10b2dc334758a746c2dc32c9f09f47c9785d99a4ac8d8931a447c4f9ae9e8968d723e868a78b724e8b84f84fa4eaa82ccb71843e93128a1262625b86ba3e23ec089f27a23616e8699aa88538b726242ca188796646c2dc618539ae938e30a71269584acc31ae8b88b9271ae3e829cd71261e43d9530d210e9887d47d151670eb4f44986b0fe57c4695113d334989c50fa25c5192f2b25c427d1528a30cab)
(br 90
(k 8 19 0x3ea0224c8f88094e8099ea79590c3194718931a220244ac60d74546906589f12628e3491f19d870c30d2724611594bc24e4495925e40c9985592a1125d90f1862a84483105928c1f8a10fa2ec49861996344454eb0aa4589d9031a22066184cd1f05930cd71274049292f0692062cc4a91f1263450f4f424e3e8bb46c1543e92b26e47c46c8a9ae4bd5108788d97633c43c4fa3e22d3d13d504a190d075a7a9789d8b30f6a892b086a3e27a819ae45ccd)
(k 8 28 0x2ec55ca7976468bb43ca384d334438ab1ae1421429892e4343450b0cd34c2ac6109f7242dd1707d4042ed15154a295919e09e94521e5d91b1566683c87b4ec53cb30ab1cc49d0114f1664049d879284206669ae4c43e9152542545d94e0d243c988a725e33c4684d976454ac9452a235c1c8978f234c350d3186166669460671642dc9525e5053d0930e4a199a23eac8690952ac2547314121ca29310bb30c8690b22e1f45384d2024544488a27a4044f4cd3ac3ac65))))
(br 172
(br 102
(k 7 34 0xc10bb04fc9521e2cca88d31766892f0ae074398a315634c658830d6644459824cc1762ca064f87947c38cc3016495186504459331362cc60a164ecb71261c407142c5d90347c9389111e26c3b829126678c8a6221e2dc5594148c27c5a8cf0c43046d4f4268599ae48486917)
(br 36
(k 6 17 0x97a2a2ec5918632c7183930c694f44d89717638c554b70fa35c8b982262558608621aed48608d714e1dc4d991052244a8b424b426901)
(br 103
(k 7 27 0x16659a7a2c93333a59c8f92125e1c40a93a25e23e9e96a13a7187d0b527a3285a9011a24a859b42939432a2080a3e5a8c335c25e48c968b28686b847cb516c3884d14e254189430ee24d1510b10115cb728a081a4e48c9085b22a24c3b91f0fa4e89516e404a88d702a1953103512a4b45b86526c30cbb)
(br 52
(k 8 24 0x2d4b71864ec3e85a99614e4b88b80c332c9f4f52713d16e6bb521868a83b8c113e6598656c8f93a35c27c350d719447d1521a53a6222e43c718650fa49845c9b91f0ca5ccb734c2d4618275271ae659431060e47185d1821541a9152ac1f498b420e330c7113723e24c4593b1c653c2e92f21e1c43e97621e0ab42cb534447806a1950f1569e8e3216454148410e250c6b92d3524848b90d26c2ec5a9170ee0aa4c43694e1948a92221a45c3ad0b1c60cb274968790e640d2721e16a68869a2a4a84d80ee9092321a27c3d9032762064cc8592310e6593d13b1268a8bb11438821ccb1a62a8659c626c03f2dc4d9a649c9527427c5d0950d430c6540413129c3b87d0e24e8ab23e38c274bb25a24c2e86502f93a53c3f8931c643cba93f1d623c459011762dc2e86532c4d)
(k 8 37 0x1e459a1e45c4b9672b650cc30c32ec0a93a1764ec65093a3e56ca193714e5a8e30592dc4dd2d059186a8816627a5544b8b742ca59530e2485311066188b1d64ccb3a4e13e9695b286434115230b708a8f87d0c315427cbb0b726c0a93a14e3286196a65816a30ca19673526c4b79332b6505212741e91725e5449e9ae0359d62dc5187d12226c9d04b2d4930cb21643c3c9171a216a8092a08f91735c4a8911a224c9d1764f48195124632c9689d9171264b46593327a47ceb1366989081864e9672065bd272464cc488b32b650c809452ba3ac459961549791725a24c6991f0ba194a8b420b50fa434e698526256c4789b1c645c5b8a730c5da2a3724544a92d21e11f35c29c8725e2ec688c305b43c13e4e996554ad8618d72069e845a5a21616d370cb48c7187596e50c590fa23e42c7187d21e4549309d45c13e8a936608ab)))))
(br 60
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 180
(br 138
(k 6 18 0x618e313650ca11561dc518eb126254b72ce56c9797317620c4a89b12628c558b52748f82dc69186644868eb13607a3b898a76142498970692ac519ae2cc67945)
(br 168
(k 4 9 0x13e6651f25629c8d90f0ca11446d95)
(br 48
(k 6 20 0xc4eb1366a44a93d1a623e45cbb11e43c6909e96e6b8b303530c1a45a8c111a1344902d53d2dc618ab1ae4c4cd04d33c22e0b72d4d717623ca184bda9206758d22cc254cd186194678490a41c9911b916430d45)
(br 38
(k 5 16 0x8694e6185910d1125b8d119e4bc3acbb0bb0e49d0ba28c1a4cd0920d459945)
(k 8 28 0x2d434426c6b8eb126658c329c35c47ccb2746988fa1a1868b850a1e2162425bc3451f13e9e84f9d627a34c950c343c8b81951f49447d0d2dc2ac0fe858931164944796e30ca18d73342ae3ac92a3e43c2aca72360e44bcc322e5d9450eb45c9e9472824843788b24a23e759762d441822d1f49c16a9389f1822165d99524a5149094111640ccb06089516a668859964985a91e1961892b28623e6b86681dd81104a308b93e2dc4e8d728443c1822aa1634c5194321a4946b9360cb11f35cb714634c4d8bb0b716a23e4f9d6514a70d49d60eb47ca194e28447cd7256206659452ac8904a83046935d1f11e1fc4b9311a22cc29c5b97622e4d898a1628c35d3d09d30c9d94502d4b7224b18ab1861140a92f07235ccd56c21c2425b87622c5d92513e4342250f2861a28f8931462d4224cd38c49c5d86b90e234a089f14e0c45b8b18ee216658469263442749b095514cf)))))
(k 7 22 0x392668d711b0d7055334b7544878c0a2a282718cea4e13e958659561512d48190f4943354d09d09d24abaa422aa285510fa43c20897156274538871a633c9d855a4e35c551461948a89547c49c4a89f2fa5542825b88fa42ca94d1212ac5d93b40433545))))))))
(br 92
(br 184
(k 8 28 0xa79a259c5790330a42ca88434cf53cad89b4bc27c9d0ab1b29593f12b2cc47cb71c617692849495a5e6188b88735c45c9599a14e42d3d014f21d1f59c9293e24ca18cf0e330c8b90d25e8791b0a79472b640c9f8cd45c8793d236a58a788f89f15624c5094321e9799d12f30c8d95b1b22dc33c651662367184bcc31662bc498e319e928b297307d47c819ae58453d491491ae48d4b12322e6684f88d9b222c498b723e21e67965066a1e46d0b09199e8183592f1866ba7ab1853a4211f59c16eb2899a1e9e8688cf2664fd0b0fa27a6188da9627e40d212569d88f8bb24a26c578b312e29c9184fd0b4f46692110b14e8d8c31252dca186189f434eb)
(br 52
(br 138
(k 7 25 0x10f66cd94c46088f29e3ac3389b01a2a427d6130a56ca48d309f23e524b2887112104d706ca7a30c69b521f4a18a586b9161e419ca70872bd2b0ab9ae30c9d96515e47ca4a1a2ba53c9990d09f30d2f12b16352c4ad492c2594ae91f45c45d21)
(br 50
(k 6 12 0x2dc5792630461a1e4946b8988b746c5849b91f45c23e4f85b94e584d104f8a61125b88b0b214e6184d262a48998d923e9c84f91748424c7d)
(br 146
(k 6 14 0x23e2242062a51f0944f897a6607d47ccd0d72369e84f44851747c459313448baca3ac909a127a4ec4e85789b14e819312ec24c4c45543c27c869172ca13a5d90f1166188785b84a2a4989c614e1e47185b98635c35)
(k 8 32 0x6194e42c71ac64ac9d9272864848f94f28a0940859d14b242688d4a921a22e83456930a6543ac25ce3084a799935228430d0310f2765d89313a2bc5a4d73029e813ab4a5ec4829d95312094d09491a2715311311e413e30c6ba7a45c35da95845241862bc4994d29235cc280a9e9b52c24348b86d13a1c81ae8b96b2741c83326653c718bb13d30c5a4d128a524590790a71ac499215743441766892b11238c578ab29e9e91733430c4e8ab23e2848690311e35c579a9126268aa2929c89b8e32b653c43d3d09f3344b8af2561166b94313d2068f827c55136534938971a630c498d715e4ccc4a5e26240d5d19d2c25486692f45c30a95a7221cd913721638c6c95733248c8191b30243452561272b287d))))
(br 196
(k 8 24 0x46c494524d935227e71a961b28186ca9e24ab0871a5648c51d0d2b621ea8852c93a568a811e8b90f2a24554b21a042b08a224629649ca289b1665cd172569c86096947c2d2b1a3e8b92323643c509672b61a2758e31231b2a78c314f1d64e8c3a2a2923e89caba072ca81c94f494206d4937256a89274bc0d90f210a92684c8836421165495611220e4b49513341440e575122284758a92061e4b08114a594e4ec578472b65ac719a3136584ca981454e28052a233531)
(br 40
(k 8 23 0x11552414c931564593322a9e97d2ba3348680593648b29e2759929245531199292e086cb420cd7446642dc49a7a2748b09eba29986e01146b09e4592722a21c08525744a78448bac09672c21ae1614f44f551292458a921a2c22a48712713d43c868a61ae59c4b07219a2e842c8722a4f54f13d16e434549494cdb902bdb914c98a5e13314c154d72446e4a88fa20643539049a922965b9613062bc8f92519a4bd1709e9650bb52445945182274211491ecc092b1a62ac47829ec2b726844eb8a4e4d1)
(br 156
(k 2 1 0x8f965)
(br 168
(k 5 15 0x43d3d25e3393713d25eb787d09d24c758679a64ac4acd70872bc0c45d09d2cc24a8f91b1a26690d)
(br 232
(k 8 21 0x12113e43c8b857569292818250ba24a45c68893112364cd12161c524ab22a434ce8c1090ac6245a10352ca4546b917292c8824d6952c49c6b819ccf16943c698a494d49c9f9954f4ce824e47d211d635c390e24e89bab60b4b722424e87245cc38dca2a56c4f5a933a43563050a4e21eae93330e56cc8a961425b8a598213d6e4d908414e2ba9e85fd3d22a38cd098649468872674608ab2925d4a595b38a9894f09ead218240c998a71ae5bcce9850fa49c5560448479)
(br 180
(k 8 28 0x43427c550e24eb7226c5791516e10e4584b92613eb58d09151ac3042494208b2a64bd5d13a268a903b8af0e447c3d8a115e2dc491525382a92145c68468486a4a135650842f64b8bb15e21c6091711623c368a901442c8a903077206618bb15e34c4951721a514590928678729e98713d34c2c86d15e3045484d22e4ac8599517422e30c9d96b0e314e4542a93e5d421d950da1c9b224a194909a21040da8b92b10f4f44f48b1562dc6899a2364ac9292721e42c6550d1b2a588909e9860b23644f42c93e1246089b88b93e27a9295d06b29c5508b93e3289d1252a43342c92b13a4389e8dadc89892538c45d150358cf0da9e91513a52c66966645c5)
(br 68
(k 3 5 0xba8d11a6664608cd)
(br 178
(k 5 15 0x4948b90d1d6b08cd1c64349f15630c35c928e304a5d5c5122344d095d35252cc0915)
(br 164
(k 5 15 0xcf24a4348785790f40c8f9170b594f4f4d709a61c9894533a4bcb397d)
(br 108
(k 6 25 0x15b5d4578a10a1b920aab09220d4a299d2ba1c5b90ca2c236872342be8085a121c4bc791950aa6689795226645810a9611400ad086f22a5accab8a042c28ae8b26a4c0917)
(k 8 28 0x4f4338eb1ae11c268710f6644910911cc188bb1a62a4868c114322e4ccb084e8591d649cc886b29c3e89e9a24942289e2ea1284fa9e2c22e89e9612ea11f4c4d09374846088a956438aea8a03cb2281a06618d309f35c55ce30532ed611634bca78b09a22c2a695b1829e82443cac253c9190d142644a691723e1142093a2bcce97d30a07730c50c9899e6a433d371271a28f9172b690861a8a09d2c2d094559c4f4b71210710961742cc484b093e17486872dc86b9421ae8f8c88aeb428184ec9d5345854f10d5146089096e4384223e242299270fa674b38d7182515810b09731549888b26e48ca7991334069a7a9095d36a685b915e284b085d0d721e47c9387d22e434929852fa644495212442082749895d6e44896121c5d51519a27aa799d6644f54b)))))))))))))
(br 108
(br 97
(k 7 23 0x2ad171544d827d274ac5d89715e21c27ccd14627a4581e45540c5b93f15b33c45c5ba1624e71871a762ce58c818b71164ec6594f22e8780aa9eae25a4a498110b4ac129431468a880a8a07223629e342879751ae28c670d74acae94322a404350d116e49c678d7362184a189d09443c694c443c5d9150ba1dc4591711b4f4578b71031a2518ca21e3348a8770cd32c2486128a35c45)
(k 8 30 0x4c48b8712ba5249e93f1128f93721e20c7194325646c4d99a5045185d92633c6b89e8e32b61ec4194311e26c9588715615245c8b1ae1e451835c9f11f524d893d2a238cae9612764c4a099a46c14122c9533caf11715633d330cf1463085d9a61761965487913645ca708d8858a92360726782512619e4a9410ce23c4b8514c4bb08b90f2a248c4897622c3d94323624c418e328226c5199a4acd10872742bc8590327e1843794f22e38ca58a933e60c9790f2361e45183799e93822c32c418349124cc4584f27ca099a6749d96111f4c48d89b91f22e1a42787349c438a314e23e6b8224872a42a4650892c28a8439c61520872bc4589f0aa35c30ace345010989a24d8344b19530c2669332362aca095b14e1946b90122a9e89893d284b7))
(br 84
(br 117
(k 6 15 0x8085588b8c13451f28e25c29cb711f35c45d330c12766645ba162550d29e1644490124e2443e9732864ac9791f45427c5b86ba1a40ccb)
(br 104
(k 6 23 0x216a4839342584a089716ec18c10f24fca094b4049192f24223c92855a2e4ac3e89f1b60b347ccf0db2426591b2629389d)
(br 107
(k 7 26 0x12659c7f36cb745445c8916625ca187d1011171f4a096912e59cc127612a938608934ac22a6d93a12a36c4994112e4ac9d943166c089994e22a488659271612dc9da6212651822d174dc4cd2513b21c2bc5392540c4551b093a2a2744787d11229ca794320240c494b721a4cc498a799667826645867966494a32563044f8ab15e32c4ea3e13e1266d8ab24a28d2f)
(k 8 26 0xcb045531245012ba594a086a19c454a594f32c3793324a11453c2f11e38c2987333c4b8ab12a4bc608228cf2dc8b89d11213e0f66793b23629e86883166236818aea1e2026089d8db13e2ad2714116695859c9789124e1144e96b23629ccf1262cc55a3e1b63041454f09a19e9393b0a72cc2cd652561ec419160db33c599674941675749596929250cb989713a49c2ed4736d1706788359c6d9411c65b82025399e2dc3e92528245d211470909b647c4a8b729e4ec37a62574a19232ca12348493a022ba8792b14f24e9290d32caf))))
(br 156
(k 8 24 0x1492ca19aa893319e584ad94314924427c818b729eb1866a464849d89b18618645c3589b146618b725e5093f1b60c345cd119633c36c93ba24ec344a895d25e8f84507d25491a020cf334b38a1296484b19230b2a3e52c4d92745c9da4a2022dc6d8af2864ac4a8b319a32c6793b35c1f445c8791f15e6a4a69492fa28491087a76d09511122dc67a1a08baca8f92525653c9d90321a1f43489534235ca88af1122dceb06690f36a4051f2c256c819a125643545)
(br 104
(br 103
(k 4 7 0x171186084a09a13522dc22589)
(k 8 30 0x668d2595692924ec9f0e20cd26cc1a1e5d93106949c36d01154890ca1147190d2dc4987d2ca134209510e20b726c612624b84d89e93e39845cbb30c3345d88919630cab09513e45847c691b622c1088326256ca18c325638c658612ca5441a8b204f91222e4c43fad224a9d91f12a5d88725622c2244d9a649ca105a4b72244f946202144790bb2741e443d3d2361844986514648865855a4e0351a47199a1144989509f53c13d0d4448d24d9511012e247c9192b21a50d3b14619a3c866b720d2ca8518fa2c24043354928a4ac8b8c30fa4358910f36a1040c87f372184c4a6222e7589d3041124f8a321e1143c8c12622742c87210e34c908db08a094188412365144a9311d65a422447d692ec196488951fc30cb72a2176458618d30824842784504a0c4ca9311d61c8a306587249c4589714623c8689323e3ac988f21644e94e0cb49c669251c65445b9452766248f8512625a4b3))
(br 72
(k 6 27 0x2bccb1b619c5183529c2b89e8fe1348f89b12634c4f49b89b2ec27c4905b33c2cc0d0fa1864545d8c20d2495c91154042e2184a1594285890a25043c865)
(br 56
(k 5 17 0xa092b262114a888b2bccd08945c2625d8c3274142348c3124274d70cd1961c94519e28c598c1)
(br 60
(k 7 28 0x1a9043d8922e23c4d8c116525eb899a42c4491520215e519270a28b92b296334658d32767248195b2a24dc979270af4048591f26623c67a8a10f514668d33a2224939890c24cc4d8a32544ec669331861449396e1c623666a620955c5a90af0fa254695245389d)
(br 152
(k 7 25 0xfa2a25d84f6244986b12a7246251514608728430c2bc8b21a4e8bb25e19c35d4318224ca10d895d694655a43e84548740408f92725ecd8671ae186698931825084d0cab4b7213a45589014e2a95e0da618c100a5094f3121f432b3215e24cb492a22aa09251a43041090f2861f45385b8c1186349250b25046119e684288cd)
(br 117
(k 5 19 0x10447ccd4953b2dc082c480a28c5593315e29c4850112a32c0cd015c53045a5450a2448608921f4618b3)
(br 164
(k 8 26 0x11711735c8791f10f5148d844a4e33c45d1507d28a6181091522e0c96524a11266b125c406a06a1fc9394f1122ecdb0d630cb294b30429c61036c6194243db10c235c4584d30c938e328e2dc9d88b2ea4dc8590321a43c8f9ad6a4550c31153049b88f06a47c308bb20625d3d13d1761f52f030a7a5948d97133445c25d0f1ae49ce48e30af085250d896e43ca191f00d0fa5793d1942ac19ad895e26ca288a8fa4a8d20a60aa1864389e9b67349785d06a28c494cd0af2544941a9156e4a11810c4289450921143087d1642bc4549e8892e2608c31ae29c678410b21f54103e95e4cc9e8b28e3284a28930c242c5391519e40439)
(k 8 28 0x8212643c30c9f09f58c4f5030bb4944e8ad9b61762bca70cd25447c618cd45ca10a109d2bd0d28a0176668d2194a88e323633ca0a4a4356322a28c5388a8a096e6b88b92a3042298119a5d4ab94b2ced487d18246c358c09ae25c40c53cbb25647c3e8a09612a252c8fa021845a5c5154908d484528c49481a7618130515069242328809a925435c6794e1012a22a942c485b8af2ac6a46583792111e38c8a95e4cc3084f94e076558539892848b850a022d24a87d0ab3052702cad2a28809271565143e8a2448b3))))))))))))))))
(br 82
(br 178
(br 134
(br 146
(k 8 26 0x16e3ac538a93062d26b9ad2ce1126443c8a91a658ccca7e2444dda911f2e458c89a861135a54b11358496843d6322656c6b99529e4b43494b152a382cea7a8e3ac508db32a684c88cd2a699859d3306954c5d90316621caf98937250d49266a491f37650c50c393625449b8a39324b451d9f3423525c983296286899912be5a5770a4b1229e8f8679722926b87b1226a48994b3422649b92d4ec312a8969152c08525472d226496af21632be53c9db3e54c4cd67133104b094913b64430d83147334898c8a8628450d0f2d2b886a4cca7e2262bc3dad22ec4e9a13024dc5255b2e259c538db14951c58d2d13f585170bb07761cd597b2de644c49791b62662ec4f97728e4dca18db58c4b83a95e15d53ca59372ce4cc4ba06176548618c543c38c3ba7e1522eca7a2613230c89a5a18921c349a11b61c4a589d2c64b49b8994ed2f)
(br 150
(br 140
(k 8 29 0x5f89f0b628cc88870c636cd728a1ae618d317614eac9430489864dca1a5e17e8185dab60bb29caf0d72a42ec710752242ec930d725e9d85c452cb8af264424922122a78692a61032bc7908a56c28c4596e26ec19430eb1762bca18a92065f84586ba0630848912628b8871157286564995441768b93b15e35cb30d70bf46ca195b152152a78d315613e564b7116146c18a29762cc75a3e23e71829c29c991462a4af11e26ca19330a90d2629450c260c1e4bf166116618d3176224cf)
(br 84
(k 6 14 0x990d4ab2a7837ac223e1c4e099111251d17314a789313a47c4585f95e25e564cf1aebc80a55925e58485a7611342c2489322e274448716547182762dc6f53c8088b2ec5e533)
(br 93
(k 2 1 0x4bd89)
(br 105
(k 4 8 0x522dc57ac2449912e236c50871)
(br 98
(k 6 17 0x3496e1a5173121cc8d8490cf166538539810921a4af22628c1ae5acb08cf2763c88915945cb894b22c2244586918445c711614cc0a4c30913124f8a1)
(k 8 33 0x679510a48593330a38cc885e4af25e03b9326b89722636c4f9533225b8311942e827c9799e0c4750458ca61822c4d8791d4490292442666b84a70403c99e3b9322cc128351225acd08c33020c4c4a0220230c488721322021483913e124e089114433d610db09b30c6117304e99e13aa391323e38c1a8252460e55910626c8081130a604e08d219e208809591c430cab14219e4bc890aba8e3aca296305a0c44494b1464c8b313e4fca7af213a352a887527e30d892a645c1ae53d9923e50c4fa6617928eb890108450d910148895e46d8c209d5c4109220d454d6104493a45ca78910c21b64fcb596318652c6acbfae253d792c22f24f8721044046908992e186678e314e52ca284b91f3ac5e54f08228d5903ba3e53ca896116654c719431125798109113236c7193319e2cc30889124bf))))))
(br 140
(k 8 24 0x9d8a1a3e9182ed2329e0b73144e87945cc198a5447588f2b655ca78bb17e698db10a28aa382fcc514d53d031532c617e8194623e9da6e15f24ca88e32924ec4ca962ce60c4c8db2a6276a38cf46c28a17e628a72b225c1dcbb2a29b89d33246d0f0cf2762768f8bf2bc2a6ac862a7660c60d4f17e1d68b99105193ea58db13733cd711729e29c5d84f99e34c35cdb1c643c9da5e042a364ecb18d31c6978af13a22c4bd0f16640ca8945286618c185b54915751c55c3494321e53cccac6574af875b065dc4997e2a2a59171714bc33cdb0b9604918dc8db3926844c87121e52cc089d4ec22c684a305fac6488489760d2e28d08d36a44b8c32762f2a3848c995454514914725e5f8bb0ce244458584693144c8892a533)
(br 168
(k 5 16 0xa58db17e664d08390aea929b98722648c47d4514f264a18c314919a59cd494514947ca5a665a45ad59)
(br 153
(k 8 26 0x26eb3a9248b0e644878b71372e2a296114958c4bcbb0912244e84e94610f4bc9f14d40c47c8b2960b746c5d9b62924bc5099130640c4f8db6645c4534b948c2b6978db2c252c8f827cd71b6514b1999322274bc9710b967c6197e2f2c2a2e29628a5f85fa3648c5d8a12764fc45ccd146172524cf15d1c653d0f0bf30a8f85ca5e23e1aec3a0612228c2e4bf13a33c5c4bb1dc2107909f274534910c20a4388525b92241d63c8a360c2489789d2c21049d9451a42e48b08bae24dca790f2c2a584899a28845d4910f4bc9191b13a58cc888d9d64ec5254b12f28c1488b2a45149799968422c5e56326451581)
(br 157
(k 7 33 0x35cac99e224c68a31d66ecd489b3562ec859932065ec8d916684525611496b4cf8ae9b629a9b8acac62928795711b52c47d9105ba3e5249ba8a2c289845b0223e23eaeae21124c8ac89912e36c878cf4bc21e978d728a564c3)
(br 176
(k 3 4 0x11729e28453959)
(br 145
(k 5 12 0x18a50c8b8d319a53c388a10c22645e4ac8b94bc80889)
(br 161
(k 5 16 0xa4a1e514b1a2e1125385395e31ab4867a02534898eb14553c4c97111336cc08c3)
(br 192
(k 3 4 0x5d90123e0d28d963)
(br 184
(k 5 13 0x52cb18af19e56c44cdb14540c698bb1426645a51b13a0ee46cad8a129638c4f90f29236d4d)
(br 135
(k 5 14 0x5d94e9b9531b65b4898b3152224b588b0a2a6e8b94f1635345251f)
(br 97
(k 5 10 0x2146946c4f8e31a633d4914940c509a114d62445c99)
(br 196
(k 6 23 0x9795b30e6a4d59af1d6644cd97328aa4853d0b236c197b13762c52563226654ab853c979830b4a5e56ca72da8d9912c64fca2a9a14f47d6b14d1164dd530a728a53c5d95756408499)
(k 8 23 0x79149534508a496e8d9530eb14d34c4b83c9012dd170459a6a284897622e2da5bcb18bb46cab82dc62a2e5e5452241442fc692a41a45150144c0c545d4923e42c8994d2ae5c8404bf14d0b934c5d9a91d68b85fa261a651c334a597946c4fa9e33c5251f0845145188b9a626c34cb98bf3ac8198529e54c8989d2aeac8818698d22a45c9b12c655cc8845c97163296ae99333e51c678e330a5ccad8a2a3eac8a4b322745245346946c45c4b871b0e0252e4a72b22ed694bc4bc0c55142fd1f1424053745c47c97a8e40ccc889a36d082bc8f8892fcb48e316622c858b908b334679322c661485945136ae97314b66c405b515e23ecf8a492e28a58c75959226d3a2e57c565531c62a6678b9a8e292c988faae28e8d8858a598333e8ba9e22e2028990b53427c55cbf4bd3f)))))))))))))))
(br 140
(br 84
(br 68
(k 6 11 0x331161e812ace22897b421aeba85788b16e2f29793e08a1763143d52c3145da262ed331220cc9289d0ce2bc9797e22e1488d)
(br 90
(k 5 14 0x5249da9233c38a3624c5d88db4219c3288b2b22444c925)
(br 139
(k 7 20 0x12719c2e48b2665c44c87917e16e8085fa5e2ecac8af1331ae3648996115e2cc938bb2742ecdb2460c89166ba5a43c2dc5d8578a22443c8991b62fd250194d71765c8db24c1061fc2ac8f32634897afa27432857ace0fe06935c6b1364584d94b17e2e84890e1362fc790bf15e3d857a1e25e75824c792ccc5)
(k 8 28 0x9918a2145195311a404379ae29e5983ca4e26c1ae6293e21c4ca0625c718ab0cf1ae56c4b91b12623c7191f2025791325e28e2e649ca310e514a586b11f28eb5822cc52d623457a3625d491330de5645791325e2650f1490cf274b7047cd728a53c2652d28651d5315359ca6899a5e5f85b87197e48c5c46b36c153514bf2b258c4ccab9ae2d680867a9a24c2644995e2742cc514bf40c4bc679721289b9491335c4a692324e4bc8992d3421a4d90650ccaa6488850f223419e4bcc51532fc690b32dc4bc8713a21e4bd7128e36c9189949426c46cbf28e43c978af10f44c438b724a36cbb14323e18a35c7594b2362dc8788d06f1b2128af28a18a92a921c46d97113248d5d))))
(br 34
(br 109
(k 7 18 0x2762143b8999ae28a1ae8090f29e44c6797e4c94f2b23ac348b7226234458655745185384c99e5643095d2d429c8095a20234c518ad1c45982fd4938c4ec759ad25a24c1a9792b22cc8995d2ec2d433cb721e2cc518e31762028985f9a649d99)
(br 129
(k 8 28 0x22e9993b2a2a595729a46c5a92d1672dea392735c558a78498d928c4486314f0dcad8230ee2e45395733c45d4312e0a730d590a7a964ed3714527649d0f03c9868082d4cf47c30c8f9013ac172a59a603c94634c6c83fa9623c1a49d30a2b24f9ae14e5984588f49c6146985d2e22ac4789f2ce1851f0a322429d0f0d723e53c9399e62859c59d3914f4dcd766443cbb14724646c4eca1a9e13e9b86ca2e4b4365271d62ac364ad2022ec33d0f0cf47c35d5921c22452cd70d32ec928ab09d3ac55d7114e46c314c313740435cb31375346790f12d514bf)
(k 8 26 0x14649c6186ca1e29c49c9da4a146a6a9227443d5d25a18923e9d853a6e8d83b93744c1ae0f23652754c8789b90f2e22ec67a4a47d852460c32cc5c48b36427c6912613aac8631666b8a5a8e50c4784ea3e4044bc9712f2d41acbb0d91711d63c92f0b92ec4798a13a314a491f07922ca790114529e6c8b88ba2b2598998bb1b2ccace08b0fe49cd914325c3149f11e8985c83c8b914e6c89323e564478a79ae3ac4b8b521c2663143c91f61427c2ec458a2514a194f21e29c979b240422ceb16a2b48908311f2e44bcc51d62ac5d8ad04a174359a68b8448b93323ac8991b2e222697889b0a2d46185d8d31d69294304e97235c318ab4ccbf0e30d747c4986908b966ae8e213317e47d1719e0ee5195d1c617e498a70b526629c978a330a6185f92e34c99)))
(br 150
(k 0 0 0x0)
(br 164
(br 4
(k 8 28 0x579662fc7b0664cc6c8b912e3c835c7912e308d30938f24f8cf1760522fc9d94b146364c308224a2486787b0b330cd989f2665aca389dab24bc6511a1d4625d10b915e23430aba24adc85c84598a404a38bb1a435c6c8d312527c890b92d454c6b8a993353cb58a711b2fc8f851a6e153286b585aa0226e8f8e8afa4cc93a2e14611658d4b57c2769c9273126454d11b24a25cbb8c31d658c9c94328a2e44ed3713b49c8fb6619e47cad9011864cc69832976ac82d4870aeab23c86151d030a71361d65f8e306b2d4b189da8626645d4505797eb8835a4e24eac83507717e14c428ad35c25c4911e2ccdb)
(k 7 22 0x45ca59ae3ac5d9472d613e5ba6e33c5182442930c8d845c45ca58f2488d331e9983ca861460a627c678f2214558ad15e2dc5d9160f21ae61a7620628d2706f22e4488b9722c653c8793319e51cc787749434c4494f31e0ee564674bc40c5c8892d433c2dca725e2ac45c5397e20c4485f96a14e498679c61d635c93a862865741294f16a5d8538bb4942fc53ca734c33c8f36c1432442e991744248850756244948b8f2224d9))
(k 8 20 0x13e1168188194b45d375148d83ca9a1ae518a9aa21452b23c8b514646ca697220626e5c8f610318aa2a720bf40cac94b10348cb391f53c40caf14d22e48c4f9333ac40c27d1715e46c8f89ba465985f9592666cc878af28e35c7594d29e48d430d728e43c598cf0cf2bc5b8e30712ecdb0b90d72fc718cf2364cc5186da4643d2509ca2e29e54451a665348d9862fa2fc4cd5915947c6d9432a233c36c6991b35d2f02ec691ae24cab8b317e29661a2e43c9788b93e36c388b513238d13)))))
(br 146
(br 84
(k 8 33 0x17e17e5a4bf3126449192726e4cc9790315646c9d8194bf0e2e293a59c51a3e2d4cc89794323e7185f99e08f19e48c8b9431664e9b605ca7e4cc9b94b24e4ec6789b35c6b30213a4ec6bac219e4988b91b52433cbb0db1723d89f8e316623c910530f621e979133022263ac3589b11e40c998b927633c6bae20871ae25e44c530523c8470a21045c86b19e23c450e4b124f82e9161242b646c9124e104519a93222e41b9811161143dba21c4b4851d490d729653cb08b945c9388da76236b492321e0e2898d262862481a360a643d5310f51c44cbb25e48c0d289a2e0ba4380e51310a6a44fc690a257481b7260425e28af213b33c993642ec53c89843a065f8c49b648c47d3b0e349c5a42fd491b62bd1711f2dc2ecd911b16a2bc5d92325e36cb48bf33c89)
(br 34
(br 109
(k 6 13 0x19e27635c992725243c9430eb17e5a4a19391662ec9794e21e4ece31612a28984ca2e9c8bb13e23ca190319e1c48786b97e44c1dc4793b1ae1e4ae95e33469)
(br 184
(k 7 17 0x17e2469791b1033ac9c94729e978eb3224e46691b1162dc67d472ce2ec91a2e2723224bd4943c3353b3144c8b92ba46c969b317666c9c93b2a227e9189fa8e22e4b8e344c53c999c12c24e4a194727633447ca789999a44c71a7e18a47c418d314e38c6793329246c8790322c69)
(k 8 32 0x938194448b94e5851761743c9b23341e43588f29e348b4b32166c88b4a068b83651756c1a49f17e226628c2b02624718cf26622e9793b2a22263344fd4f2f24ed2309dad28d849cb303916713e22c478bf1a4ada2eb086c862a863acc5939117112938a7176544718cf03951cc48c4a764cc97a9213f40c4bcbb8b726eb49333022a658d493824e49d9470b199a13a4fd4f0b93ac30a9c99125e6b8538cd2cc53cd33028b85f853a5e0d28b843a7233444c66a464ec9f13f2a65746695116648c9d9811444bc4bd170e2724cf9a930a2649c99524e44c9d991302d68a4a368f830c5fa264cc9b889139334a48a5a4e0d252517137264524a195158c58d4715d4bd0f)))
(br 164
(k 7 22 0xeb2c60ee4bca5853cc529645845a4e0eead859c8b51c52c3496b27c35cd945c9988b94f24e6d867887a668d85697317e26d6329e624cd09f40c8d88ba4e52ca88d919e36c719332ce1ae97a7e0f22ec1868b9395c46c84e4a181228c510c346c45ceb3125982cc234cf28e25c3487b0cf28e4cc8f8c535d1b1b627d3b)
(br 176
(k 3 3 0x5dcbb44c878cf)
(br 68
(k 0 0 0x0)
(br 174
(k 8 22 0x15322e51c628410c38b945c1d2964bd130312ee2cc5088726627c8d94b25e6b80ca6c8a32a69c89c91a2648d84ca066685d8cca5e54c075172367588d91f08250c5090f28e44d4f0af17629c678a11ae46c8b94f36c43c9192f0c23ac8fb2225e1a4878a8aa65e44bd1328e2726db120eac083498b2264c871176194469b92ee4dca58492722e42ec6911628c310bb19e6d89f071334c0ad209f47cb393328e3644393719e644c09034ec2bc5f81e4b92d2264c18cd40c2e49f0b954440c5c86912213c9d9c111627c6511319a43ca78cf13238c5b93b17629cb30396441ae45c5d8412d21c9b60f2d489f89f96653ca19472765a42086917229c43c9794332e6445e58714e8182ecb91161e4598cd1b6605170c571)
(k 7 13 0x5c9791423342e44c8bb44c43cc311335c2e4bc92d2668d859d0348c539471790c243c898bb36cbb4bc772862cc5689923651c6686691627c29cdb45c35c2e4b732259ccc8a711b51c9c9230db28440c5d91b13e4bc9f94f0d2645170cd43c39)))))))
(br 156
(br 164
(k 7 22 0x2fd030d7156b183b9ae29c6912e26e818a3834a3e7583496b28654d45025dab1a5330772e44dc4fcbf1441a54b18b49c1a499a5e17652ccd986364b8a2e4ec45ca59532e25746193b1b229647d3325e8788f9c628a47d89)
(br 34
(k 8 37 0x6644dc8f8cf1664c8392b63144f933246624a184dcb30930ac9134dc6993e13e349b22ec9998f2de1ccb68792ae21c468852dc315b912f264364830d95e40ca4face0d64b84f95e0b74dc8f0d907f4dc6b9668b813e2cc1fc7945c3ba26274bc8b913236499a4e13235c4e88926622c698a324e3151f19e08d35ca709f91f564579671464b4808c319e4bc9192740c23e8195356c54c49c29d3723e8b8cf50d850b9af225e4c86912f2e4b685d91318a33d1f2b654d7111724650c978c2a6649c698cf36c49c8f9c609f8e2186d49036146d88943c44c1ae3ad850d944c6d86295e8b8cd16a33c6197910f38c35c36cacaa69693b0d94cd61)
(k 8 28 0x2cc2852f1468f88f8c51665146790f14e40c8b1233644fcc327623ea1897aa6226ad93309794e2fc458d919e56c618d72762768989b2864cc6997e4fad2704ce8792ce23447cb908fa260c45c8791dc3085653719a47cc50c51721848b01d08d3352312f12327e898873640ee9b89783a9984b8bf19a44c9b08b1ae0d6818af33a14e6988d50d1713f23e8785e49788bb3a55d370a14cc5f84f95e21e81881a8656ca293b19ea9aba22630c998a35b42cce308b8a297e43c9d85f891976898cf5749696d36c4488b92358493901)))
(k 8 23 0x3285986288a14e808a31b638d712b2bc94f1174dc53cacb123c95312223e44c56447c89916a796112e1168d867a1606bab26288f97e8b853d016540d25b87214f404db16123647d331170d747d712a4508898539335c44d98528630a6a43a94322e565811270365fa0636c40d4f1361b6898ab0b748c404b311f45c16e4eab222e3daf22e21335c49d0c425cad089952388a117134c25e809864c845d611132024bcd4981286548cf23e29c818992245ac0b74dc50b0aa993317648c2242dcb89ae25c2ecaf0bb56435c9f1372e26285491353c97a2e34c4fccf14e2268d88d9c66c820247d4f6144f9b921630c998ab9b256551)))))
(br 146
(k 0 0 0x0)
(br 172
(br 162
(br 134
(k 8 30 0x5ac42c578a92a61ec978b90b92ec388b3122334084bf5e41e5a913e42cb099545cb594914624c5797913719f42c91226534302a98d625a4fd472e627ec4853a0610b2e68f94b13751c8985333654c5f89b1c6ae81ec2122e29c1a52d48c4b48f9176a412a8f82bd8545c969472e638d2f14711f4bd713140d28b8cf1324bcb98af206094b38b921e15e8995130c1168595b2a245c315530cd4bcb08e3186a182149171430d3b0a70c2a5e8ba721d622e9f8cd2e633c5787590333628ca997319e9c86791614945c9b2c238c2a68b96e18a2dc390912963ac519661f45d8c32765ad01)
(br 135
(k 1 0 0x133)
(br 168
(k 4 11 0x119246819132025ac9d98921654c97831)
(k 8 32 0x1372c226cad8c345cb98bf12d54c51c91a0622ea18cf06b91728662a4e19d0d25cc5388b4e4b88653522e42062e5392e256c9d9952666c8812162b49f9790d952454a3e1b216ea48bca3e2cc45ca90e412f114618c51362fca9a2e8088b9b62267185fab6a9a2e628bb92e28c4289329a51c899233360732a623c539572461ecc533681881a760bf2a4ab12d2765788191749c5686289f2dc5242a49f2b62dcb91c603e98a22ca193b2baa997622e2bca992d2464ecb31b910322e548aea9244c2e9010e22644282fca929244c938d2684bc8222d620699899a7648c9b99e0a945c5b8ae99e22ebc8a71a618a4dc969a92764cd0310a1c44c84a176228cd9b60d32a644c578a324e628a49b64ec969c90bb8a3314568850e22e4290d36844c97914d1534049693b66c3e86988a1c8c289193b315891170bb52431ea495d1ae59caf8a319e2eca38e34ccd093b30d19))))
(br 194
(br 134
(k 8 23 0x12135c4591f274b58b713745c274eb1792bc55cbca9a29a4dc67a16116a182bd4731a5e4ad90b286628cd14330ca78a6a2625e8785c90329e0a74dceb31a3352312f38c29e979812d21c46195316a0a48b899246808a994d18653d5111717629c5b8d728615e55d47146644ad90f19e40c45c5595b3463ac2bd4f16a0f2ae90f1a625e51897a0633c6244f89d21e2dc699691462eccd9165ac59a3e12f0fa38a4222e4844f99d2e40c5512c29c813e8f94f45cb092311f48471866a16216ad84f92f2b6ce82d52133a2657917223e819532a230d3f)
(br 144
(k 8 23 0x12329a266978af27e4e41862ee4bd3334e6b8a6ace292c593926e808b315b1f415e61a2624e4bc99a8630e8f85f9132ea49c5994727242c3988f30c9193923e272898b326e186938db0453346a4bf94d26ebb845aea80830c5f1f4248ab89ba065ca2e0d71a48995716642cad96715e47c408852922dc668a92d45348984e4c31264bc53a021ae819371015d45d51f06914d1c45a99a2ae47c669491524cca1a161c86253712f45c9f91311625e619810af1245a91915250d790aba3e232998a72862d4548550cf14347c8594b1032e4a392316a4e88fa720a2a481e52f22e14b1e4899860c31e53932a48c458978c324e2926b8618e224c5d8cd4cc5aa02be861869a6650c678cd1372e55d)
(br 133
(k 0 0 0x0)
(br 128
(k 6 13 0x12f2ea4dd6726e57cc092f4cc1fd1f2a248c12a9992729a33d0314d22e5982468196e35c2ccc313e40c254bb10a8b88baa6228914e453c3156d4fc534d9)
(k 8 42 0x45d37091a7207711e21c3ca721ecc535a22cc8b5627cbf96945c4cd4f1328f97906220440d4b119206a18a598609135c578a35243128183145aa06334bf94347c97881292a38628d719a4dd2709c98a6788192356c26e8b8c32b620493b4212340c5baea28e4cc919520ab91f3028ca6649ca188ba6e33c2aeb694715e26e939492fe2fa8f92f19a819a129e24ebaaa6316206ae84aa6e27c5196919e0c4ad9430eb66cd68c32c254c5cb1a0d6a6e8b9b209ba068c8d915e684a79492ba47cbaa1e23e1d630c97aba53ca195b4fc11f1b29ca2e60c49d5318656cbc97544c23e9c8eb11949ca794b15b4fc27d13186524b315316648ce3099a321034e51f10f48c54c61b02364baaa21ae53c9391729244cbc88c93727e43ca78692ae45cd098d292ae9b62b644c6d893a062464bd171034cc4dd793023654d)))))
(br 186
(br 140
(k 8 20 0xc519e524b891324649c26e81a3e13ebc8315372b629e9d88193b254a58c1a9224e43ca5adea988f864cc54dc5fa2e29e28656d171322d46793b21e5452f1370a1a2e276b5a3e19e2fc96ade5749892f04a2865382755b534a4a42117204878d719e49cbc95d30c524939c60af38ca892d08140c698a897645c33d212e22a4a49b612147c1028f95d25e6786793223e5f840ab620662881a922426189b92112f47c8792745c36ce32f21c88b88ba4e28c4e8b511740c5254d24e25cbd8bb45ca68812a65e4ad9132442bc932d224e8f897ac622e918a59b625ea885f5492861764588b96e19e9194d48501)
(br 128
(k 7 24 0x27e1020f63c8d717e818971b644c22c14e978b31532ee6b8f250c2bccf14617e488a18cf2eccda42116c0853c690b31e4899531b61d4718d722e3e8c3aa225e6b95317b49c4bd732862b45789797e17e1ca4229239857a2625e4f94f05252c6c8989665c4a89861950fa5b52127e2f6ad81907245c9b83ca2638c1497929e5c46ca9a33a4c8b5)
(br 144
(k 7 15 0x5ed034c49d9372465ac398b511f2ec24e85885a3e45d6d1030b747c4c50b16a24c5d98111650d7910b0bf274a90c3206286bc99e23e4c481a922fcb08952d61dc4592742c5d95d26e45c2049889d9ae17e1c96b0ee33d1f0fa2d475)
(k 8 25 0x29604917e8b8a316e548a7a8e23e4c85baa633c13e8ba1618a7593b0a922e93849d172b633c81ad62266d85853729c2a48109113f11f45cc51760e485853d1f22e758579b2a48ad9490bf42ca399519e254b5b322269189b8a7292718979860cf52487838aa7854b065e53f1761c6968d30f6544a942c9f3426acbc97f2be62cb99631ae5ed5d14e55ca392f47cd39230919b231447d4911f1a45589b05251f254bf11f2ec06947cc513a4080e9720bb574a48598991762ac379b229c578810993344e86228ecc8be89917e548d70aea9e1dc9f99929250c6b89b22c47c4f87b1562649f93716635c858bb1362fc9da5a2162166794749d0314914f43c7195b27661838d2314e49cdb06daf63143144593e30d134c4276ad8d498725e38d1f24640d71))))
(br 202
(br 140
(k 8 25 0x64c395442644ddad08a072b89270e245ca7814e33c754345d9515e43488f89f12638c914b45441d099902808a992d24e4dcb3081a6608a87842a8e30c579b926249c3aafa167544c194f2b638cb98af1262e4488850d22cc2283922e5e480a9a26627ca98d0a3e18680889a9629c5987d08225a408618d211630d6d392818b52d65fc9191317e2042bd171764dc4991f0d2202c48beb363b24c4b38b54bc2d50d0e440498a9a2e52105e4a72662ed2d0820f4568b72022ccb89ad2da4a84354d2666288b858d8340ca915111f11f5fd532be44cb394f12643ccd8a8a9a21a4852f11f5cc314e309b98aa38cd881aa2c084dd5362451cc314d2bd5d)
(br 144
(k 8 25 0xbf2c217d2968191313e5f8a927e22c4fc9b14b2cc17e96a6e3c8968fa21614c5792a15eb084f97223e2163c8e2bc8be8822626854d0a30f22bc8988b26e724d0851a5a6643d88f9221045489b1026a4a68ee26e5bc29c8fa1a4cc690315b44dc2d51f19e59c4dc988a3a3e54c5987327e1c41c4b52fc1022990b19e30cbc89122c42d610bf25e8b85d9370bf47d130cf26c45ca905b5034dca696123e4bc85a664e80d7584988af23ebea7606baae9d8d236c91861a5e45c1e48983497e9f8b503e8d74c4a714d37a23cc59132f22ac5f92334e3345aa8e1570f29891f27e868b094d27e23e99889a760c8578858f24ec598cd1764bc51c7596d30c4ed1f0c31f4208b1af21865b4b591f2c24fc3ea1a2d43926e80826e8f9334c55d)
(br 128
(k 4 9 0x93a7654462a462ec8fa6245c6c971)
(br 134
(k 8 26 0x8191f16a58c5393716e5a433c8fab652c87833da911f2fc9f93b0e262cb39796349b9732da4ed3137254c5b8cd16a5854711f25e2a5130bf2ec33433c34d31296a791f26e2d45da4625e51ca98a945c4b4b582cd3b30c1a5172c25a487b4213110329ca997b2ce2629f97e2d45d84e8d333cc096f19a53c9d85fa3e5a4b181e5910e658c758bb44caba162f2be8c1aba21e0d71c427c792f24e917216a6822eab93b30248cd490327429c89b1a47cb904586f1a46b8c319945c38db930247cc5)
(k 7 20 0x53c9b95128e6b4b590b26629c6992719e30c44c9556ca895726626c49c71a1e2dc9f8bf25a54c19e264968971562b44f93349d0b1032046b89f95115d60c6b9272b651c2657944c2042b653d0325e2ccae93748c9690b29c4cc4fc40d0f574c34c42a48586c92a8b86289d2f63ac27622d5d13a598a72f25f45a93324651c978a98b4a5e5fcb395b15d5ac54d7328e2a69985454f5f49689693a5e50308b45d1f08b96e30c918cf1b638d71)))))
(br 168
(k 0 0 0x0)
(br 210
(br 150
(k 8 24 0x53854a9e28e9b9991325c49d893a9e40c568bf1a65bcb89573428faa623e978a4af2206618b59c61662a68fa162061c881a7e36430c47ca796689847c8b32629e9d8ad2c22dc8593131a5e4718d94cc0cf2263a9271ae204b88a929e8c8bb166634db0679162b45993b1c63645b9271b65c5230274b71d6a996f2b65e4d492f08164c2fc9307729c18a2ee5f9ae36cd487b15a4bd330898968583151f26e42c314d336416e8997629235cb08ad17e2ec51cb9a9e0c44dcd909144c3e871132664408ea1135c46c98649d17089b1a1241225f88b01a91375cc31562b45b8a383928c388bb05f91964c5688b16e186518bb246d58d584a22e54af217e266d8aa62cd21)
(br 140
(br 174
(k 6 14 0x1370c51228f94715350c618b1a661023c8d49033123484aa6655c27d2315ebc88121e45c40c691c63a861a9233a2e6a49211b6978dc96a0af1d60a2518bb314338990e21d46d8cf0c534c25)
(k 8 29 0x9d30c539471e4388932862ec59af24ec05f94f275335c457ada2fa4584f845c3ba665f9232624bca911317e4bd9d16d724103275531866780a2ce95b1335b5710e240840b0238c2da245b96b4a4826c1e48b0b624c5d93b15ea489f07919c22c912f26e422cd32d2266b1822b0225e1523c8b92d26a498927274175b131408a2ae8b97e349a106294916a5ad0317644c9190f34227c979211c645cb8a9a06789f244458790fa2045aa42274629630d26745f5491323a84ccce8e32923a9b60af524408452461c4dc8990a493e4856d14915e2652f149604194692d22142423ca9a274b183566b9174ccb194d2422925352f2d233d7114924258c998bb08a24c4e8692d253c5a88517d40c6da864dd0108185b0bf1dc498af0c54ec1d5310d32044c88084abe8a90454bc4c5633421a495))
(br 144
(k 8 25 0x5d88997e05aafa4cc3e96b19a5f8bb14e8f9232c229a5f8c31e4428a361c498711762c248d791dc1dc650797343e93f16a5a430c3345d86b1a4678a72f22d4859495b429c8140424c5d89119e5e45b89d8962cc4288116a28cb48579392fda909f8f24582ce56c791dcc08852d622c9f94316a194489cd2c2cc82bcc317e1c44b893045afa53891166334918a316a1f4405791762e57301f5015b5a109f34c2e4618b50e21e499913246ae83893617e568404671a61e445a6e17e0bf4c49d8af2ae3c84c51f2764cc69943246ae87713626645d3707944c3e87107d2e69c840c89b1aa696106bb0e36c679a1312604b487710a334cc93f0e22049ca022d475)
(k 8 35 0x33c45d3305fae2644525312a642c4a9912ec5c96d33a55c5a88b31633a365172f254c45d3328e50c1e54927e5ac674eb3124ec1734bd0342d5d15a8f814e1dc55ccf2666751f1ae19461a060d2b68ab1362dc56899204266274aba3e2bc4c9521230f64ec4d8c30c33644ed2f28681897a7e45ca9a1e29e053ca742d3115e2d4b593b15648c75a065848b94349c4e46443889b2c28b8952d62645a8c32f256cb795321689847c8593f4c4274a49a117e4fd0f01ec85a3e988b72f26289908f9494c527127292a996b16a2ba4ec91a2612a1ed1711330cb796613e27e9889faf251cd094931a49c6c8a7266254919c62b629e2745fa1e54ca18ae93916a49d1313745ca49b604090b33c61c918a329e1a42752743c0fa97952988b92e25849f917226a6885833c8f93913148c388b540d7d29a2646d9132e245d01))))
(br 134
(k 8 24 0x11f14e4bc988e328e2fc3ca5a734a19371a944c97838a7255c5b4b9296272808a5a62a78b689694ed6889896a5e61822d2d20225a27ea4a3e48c9789698626ce6a2e1721e454b6214e30c8b93b29e8c9794dca19b1332634d09832de4ec5c8a927e604718a79193324fcc1a9244c389791772724bd171864c55d0e314e30cae97929e44c4b454a2e2e50b10b14927e6e4de9633622e51f262372919815f44dc9793f35a644e4891b3240c9d94b2726054d)
(k 8 26 0xb32a68192f35249c9f99b2f63acc897133a2a4969492d64ed1f2f21162cc5f493a92174bd97912f53c14e53c6695747d032868589fa9a23e4b45b89b1c699829d1f13b33c998b310e49c9b89b1c62dca1a460532262bc5fa6250c9c8d728e22c999860a947c389672fe26c2053714f1e42bd2729a5e4a197d1725744aa2e2e22442868f93b2e251ca908b1e453d9111f684e48ae9816c460495147624b48819b129e124488876f45744f96605b4ccb49b11662a640c59a3e4c45252f081274618ce8f2be82a4a48490821545baba28e3c85d0a91a429cb313a5c8255335e4116599c61c65754d464664c697133a5b48b9bd3024e501))))))))
(br 134
(br 98
(k 8 21 0x26e11687a264ac45d8f0c2272618b991b1866b88b8ee292678a70af06735c5487f17643c718cf0a7a922bc9d9a6978b9889a2e4989d1d62ec8dae62cc188a92f22043c8b710e46453a9629e35c2bca71d644c5246f08a0de448a498623230889966054bf1390c346c408b32764dc5488b14b35c6790f15b46491a0612f5248b92b332998a990b0b72ec4f9511174cc544af1c609d46ca985b0d61fc8599e2967588b8cf1845245785d14269867a0626e44c999522261bcb31490692a42887925e544b48379120f2229530a76242ac6114f2ccbf55c4c4a5848a56284a493b32220581067a1e29e978510f627c3b88997e2dc2e4b888935c2e4c3089604a3)
(br 162
(k 6 19 0x10325e4492b27e42c9d99126258419e2a45da5e808809220af4bd7926625e918978c32b68b9810699122ec489811134046e5170c22049f90b55c0f21098954451c48ccf22e4ccc08412c2404719691021a571)
(br 210
(k 8 18 0x6199e0f21464bc6d99e15e5f93a1632424ad4722644861a7e29e15e9893b2d648c9584ea360ee9f9c62424bca4a161862e22e49c88b274d316957429c9789c9b619e618211394dc2cc791522e4a488792242d5b13b1124c4759212262ec8596e0c3274ada2e0db25e6789da0656c9591322e6b84ec57a364bd1721628c7590330e5ac25eb4a365f88d9860f29887595727e22454a5648c30c6ba420f20529c96614e48c5492122e5d85f8a911628c9c9130a74846d8d7322285894046e435c8b92f15280835d872fc618a48c2644b8880b424fcb18d33322da5c45c9812ae6e48b96127533)
(br 164
(k 0 0 0x0)
(br 194
(k 7 24 0x25e4e49b9330eb4ac878b72a24844982069ca42584a893731e14e9597314745cd70eb29e4e96b2ba5e49190f11245c5aaae18c548b311634c8597215e0de64cb58e316e28c5ca72584909992b6574a889796a22c85a262723ac1885f9430622e5132ec0cf29e818bf146644599792a21dc5ca726188189799e3ad191791712e5810db0f23aca1)
(k 8 28 0x9082164e9721863aad256c5a57925e98b421869d88b2c63a857af22767191716e19eab8930b72145f8b913a8c81c55d7144c5331690c2624468490ba464085790141d55110f07133c8b8af14e38c898bf1b6215390618ea2a29c94215e5e47904e86bad2ca95214712f38cbcb6a35c9998121634c3c9220f60b533d9514216a9d8771162ac6990b1522422d4bb0bb45c16a5da261441d4999171ae29cb7103276408b92244ec679692b6644428af0822844e5792a238c40ae213704f97e2052f24222c678c312b1862cd035a4c09230484958d22ec6d9375a4498a13025e5891894c455d3b2661e501))))))
(br 144
(k 8 26 0x36d2f24627c458a92d6989272da2da8b9912c263481896a2628ea493f09792717ea486793f2e50b050d030ee6442ec733062a45989f465850a922e2262e6d098551d9508b9ae44c9f93b21644851cbb94e4fc9d8cd11730c5dade3621cd25ea489ca2656ca1a2e62417e8b8eb46448cbb1751ae4585f8c20694fd950fa2920e65f90b22650c4bc6b9132da8b8a99162cc55c8993e0d71a5690d74ec2bc96b2a22e5b98627eb5828e6188b1aebd87336227c9183927217e11b35cc319a2dc1c8b32d2c3851d1925aca88927e6788b92f2a5010938b69ae58c618bf22660c42a3224cb99432c246c35c6188f126604ab9731b64bc5f8a90f6a39171425248589da7e5a898898a722e48993b2ae0af49c2e8b92baa385f9a61026b8890a75ac5493f1162d46695b4ac4fc5fc5257714654cd72764c44051b21634c5d89d1c94bcda9272866645a86b8bf4ac584cf32a2e533)
(br 140
(br 84
(k 7 22 0x9586b82056733c2dc691f4969271722fc9da5e6d42fc9d0bf14c898ada562923154753c2dc890a32965c48991612f56c938d728e5dc4689f144d083645125a1ecae93128e4bcd0af20d74045d9b60329ae628bb15e53c978bf08d56c758ada2616e918ada5617e6d8938970f222cb928e8b85c55d38c33cb5)
(br 128
(k 7 18 0x898eb12b53c8d92325a08a9b88b9b22ac4593b1c626e4e51728a21cc50454b4a19711674ec898ab15e4bcd713b29e678204b194929e48c4da2e4ec679762725b829cb722e25e678830b723c524bf0bf244a1835ca18f24ec5dae21c4bc87d36c114408b71462bca197119e46c9585d2f648cb3)
(br 34
(k 8 23 0x4bcc28b7a962ec3b9b230c45d470ad9b25191317e2925748192f18667827cb718a4485f8a3a06958ab94718a2ecb88eb16e30a5f93b2262d6a992f5440d928cc37142ccb502a2959466b84399e21e4f8ab16e644898b5176256599162a21ae958b721e2966451738244c5fa8a31218952c678b30b35bca79b24bc144c493e1c4364a2931332644e288916a44c3155b2040f4a28c2102a8b921894e45f86788f17e1dca790f5c451c8d17628e18681983364b78ad8c32cc978b393e1a55bd531875442968196a4e82cc939b20549692f07924e7545f99525a51453a2e2d4744bb0c20f21c84f9136e46e4715e42dc9594917e5c4bc9472264bce31891894e4718210c24eca4840cb5aa2574a7917204db)
(k 8 36 0xad8693149786b91713745c4b8a323643c4e54522648c988878a765c5b8d70af4ad5d1dc1d0e218a5c81dc692242b6818c22b62ba1dc1d33c3e8574a583a234449160d75244691360c0756f15b0459466c9661b216610e8ba924f8dcb926844e881aa22d42be53cd70b533c7592d2462069b96f1562ec33c4c50f1864acb30b349c33d5b14b2dc52cada2e24e3ac5da5e1173151320448cdc8618a24bcb8af214e4ac49cc322656cb89472f24bce308116e0ee29c4f9762cc5f81c95e214498409c6102ae8458a716a2fd511b95e4db))))
(br 184
(k 6 27 0x16d19a574b4881133364da93b30644cc892316659cb79792a24bcad8899c62a444d0120633c5256111353ca190f)
(br 150
(k 7 21 0x9384cd2f28e49c9b8891274ac59a3625e4f99113f2569182a59f32a58c939751b68b88ba263120791aec494726649ca912748c22481056c335d49ba920b735ca295b1a64ac6292327e224c898366c4fc67aee1132a4678a730649c9188b29227c695248195b3064cca39632a60c4cc94332227c409272469791712f3654f0809891e46c86910354c4f92f22e4fca191330c12f1ae3644514652c5392722ec28db19e2fd39)
(k 8 26 0x59a924bc16619a61a922ba6c8db1a62ac364bb1272bd032a610f524691ae2fc5c85993324e2061452da6c8eb28e8b9314dc36c8ba9e9c86ca7e06ca6287aa25a4b080926da62719b235cba8b92965142fd9134249c4e9812c25a4c49831c65448594727e20435d2f4ac4ac38ca389313f5746d86d9762d430d170c54ed39102584b490b44c4dc45c89891b7233cbe931322584a898132a229d108b20699899a8a3725252b12b2964bc919b20a2bc9693126848588140410e1462fd8919a29e9798310b1cc66ce3372404204db2660f2bca922e42ccad9512a65e4e289d1c625e8593314419a2fcc18e320236d493320bf42cad9511e42e5532661c822c4887d266288ba29e348d915125e95881b6a2baca881a468d82365988353c4cca59034dca3840ccf2ea52462a4e2163148f12e18a4f82cd4f2b640caf06f2fc33d5d10b4ac22c9992f1b26b8918d92363326d92f28a0f50f17944ca9)))))))))
(br 76
(br 80
(k 0 0 0x0)
(br 172
(br 58
(br 104
(k 8 29 0x1fc6191922648c9b89b0e622c938d92ae43c568e327636c698850a995142c69967066a3e49cd910f4cc34d3d20245c869192465b8cf093aea2148c93727238c6d8b72460b44991f1a653811e55a3e4644992322e4e4868ad2767584fd2f23e43cc093719a49c6c93b24425e6193724e274504c10c34ec8f93915a21621e49c9993911e9e88b33a4ecad96e8f8d918250c758db18648ca09031c66688f8c34342b46c8c344c23224cbf07147c30d131364dc9d92324e43c6d8e303b84b30c9c88f1c636c558932464dc8f90d29c9113b33c44c66aa2b282fc4f4b715a50471917334808a70fa19a458cf22636495)
(br 134
(k 8 24 0x12d1d64e9910e2404a894327614747cb290311f45cc88712026b8851c626c2fc5a8eb1c68c8969b60b535ca187314e53c8193b10a1f44d8af4b44895b20242cae89b1c629c5594327eba94b21e9782bca717e59ca195d0ba544899011c64fc8798605fa5a858cf2b64dc978b5274c88712a65f45328617e2d457a7e19e9d9010eb1568f89b1c625a5b90f5544b48f8eb2029c89506a51f0b242cbcaaa5d4a896533410636c4b48c97e3346baea2165b9510d744c1dd012ba5f43688538a988dc85f8db16a53c5b93b2bc408951161b48589122e13a594c31363ad150a099a1dc4c4b712244c7591725a29d23)
(br 204
(br 74
(k 6 19 0x22a609031ae34c679cd2ea33485a6233c7186da2a13e388a71315ac48c8aa660e2d086207a0a6aab3a206a09813222ea35c8f8d31b9454679414041c4692724b42bcd9)
(k 8 22 0xbaa063ac8f8d7164e49a128223e8989f9b2544365231552d40cd38c9b8b2b2836d3123e36491a2a24e2ba4f91f17518248caa8d919e26c56a6216a9c8c340444c38aba34c6ba5e26227c5b98624c2748510310b5751f02ca164586ba6650415e81a4611f0e2206ae99a44c4886693630427cc31ae1ae9996a08197e8f8db07144c698c116e30ca088fa6635d53165404181574af4553d1390938d7062214ba90b1659d23e2aa8a923182364669cd45c1b69e9011312ca2dc4592744c9190b10a117554aea3e6346c95164418216a9e89b40c5691316e36c44c9322e1364288fb025448a8d920417e8b8db0b74cc2dca70bf42c8192319e22e618d94b4262858a712235cd486b8bf44c6749ca2e1828088991f216ca9150365552ca43c9f30c6d))
(k 8 29 0x47c2bc4886928242c8faba50caf27642c9b8b71d61068f8a72666093911f4b447d230af23e6981a65792d2fc5b93b46447c2bcbf2824e4968d313a8181f45797e8783acc120429d270d324e4589e860a3222c47cb513f49c40d751022769894135c40cae99e2ca21e818979312e659c9c8e30fa51c5390128635d5d15d464c310a11527e40c9188aa7a4b4455190db43cc114e42c718ab0c112d2069890f0fa5f8609a626c348cf2541152dc9c92d0ba2ac9f10228c8989536442c9796b0a62fcce9391c66a4409330e2644ca96514329e6ac5198711634c558c116e2bc6b840d3d10355c5789325e51cd78911036ac4f45b1022164597b1d64ed1f0db2627182fc718d335253d2f33a2dc6bb4a2164fd7513f3649caba27aa89413340b518250c9192f4644d87d122232618775744649d216286578d90d933423e9ca262869382d501504428951754b48a8619028b955))))
(br 138
(br 109
(k 7 26 0xb315e5749f95512750c4b8679062823b90121a2ae43ca1a62276b995b28e15e38cb99471562cc4ea2624e55c6789d2dc4785ba6615253826249caa93b16a7195e50c4f8cf13a5944184d92229c4288f4bc8b844d2f097a620a3a5e4ea261ec428a71132ca2144e9522d49e95e52c998cf22e604bf09d2263043b8a316629c8b92615e3729895a15e698998851522d45b9170a92bceb)
(br 105
(k 2 1 0x11727caf)
(br 134
(k 7 20 0x17223e6787f0ca26c47cb512a23e598911c629c28ca91562dc62c3ea462e48ca7602a98845147174518b713b2544bd6f1312762e45b94f12a8791315656caf12f52c758fe274538cf23e21cb78b909d28c858518d62163d8b52f652c27455d3115e2dca791f28e878c30b925c7597e15e30d17)
(br 159
(k 8 29 0x2bc9d90b1561660f2719432466795b0c324e5b853c21c8b28a6786b0fe2aa718ad2b62ad1f0cd9552868fa7a15648d570c127657ca590b282214ab9230c343c3f842aca8985791f2760fe38cc10af2d42a47d09b1a44c4451562b4950cf23e498618878a199e2dcb393d2462768f96656c718ab15a6c82bca927a66c4b90b15656c80a5e2ae5584eb5658c5b8970c633c4f9521b4ae89516a5ec878830be53c438b918610a4d94b12642c504b32fc2e46196525e404ad94310b2fd3314f11f30517)
(k 7 30 0x93a62514a894133662c5590b2ca56caf96f1d652c499571954648788ca7a59861a5e1d6b893b13b16d2625946c94114e23cbc91f2fe939a91574f4465852e221ea894725ed682bc6c91f14e38d2727a4ec4f57128e43c7592f59c9182ae9890f54ca289b12a5f49d9892ee52c75947216594a08c325e48d5d08f8ee44c988eb2fc0d92622dc5191712e598832b644c2bc574cf0d21cc4887f1b227d1f54c568b517e51c978eb24654933)))))
(br 90
(br 140
(k 6 23 0x2ca27c5791f6144e8af614ae92f21e544a397e2dcba8c10c117e2cc3285a174ca845caf17e3f88192621e4cc9192f24e678578850cf164db02e51f54c9d9c61ae2c64889d20440c950cf17e548918932a233d0d)
(k 8 27 0x13f22e23e51c30cd71864f94709d22c5c8cd45c498cf11723e5988f8a62024d8899c69c8db1022029180d24e893664429a131a1350f19942cbc847d3921e2055106213a2fc2d68f90324e30c3d89b2764f893016440b2a0a99e4049191f19ab299915a6b4a98af15638c6093714626c438b7102458d71992466d8718a321e574458b923e3046192344c57449d0b2aa404d28db30a5049c89b92748cb311f059a3e4bc47d03202504918812b62ac4d8196645d4f40e316e2bc5fb2a1c66d8930db4ec8092712727ed680a93644c47cd718215e59a7a45cbe8252540499728f8bf16e51cbb8b1a1626c6193919a21e47d2f4f44a8979b60b4be90122eb88a919524633c2fc4e8bea02685392a25d50d))
(br 74
(k 8 24 0x6b9031a620480a7a48c9885188f99a2bd3d2dc458669a61f4758d7114018a7a5f8d70542b86b1c62dcc1081a1e1f45590b2821a29197528a2e857843c9f8ab4f43e8ad345131315f45f466a721822066690f2ea33c250af36447c1e460a4e35c49d5316e2b475857a2611440cbf10f4e4b30af2065483b82bccd1664c43589398235c678d34f499887a064e4539b610349c6b97510b166365130fa0952d0db1a20733048f8b30f2214558ad11634c578b74f42e87d19e2a5190939828b90d)
(br 152
(k 6 27 0x8a1d668a4e4cc66a3e35c2750f27252c24e4e9520b347c8110303451f1b243d9542c99a7e19ea0869a761276546ca5e0b76545f8c34b41b26196b44c33c4d068a3e43c898a91742fd01214919191b66b4ae90d)
(br 66
(br 178
(br 150
(k 5 15 0x5fa26c98af19e4cc8f8ab1262dc33c9d029ca92dcd70d14ec6981986930c45951)
(br 128
(k 6 15 0x10e1a48997e4887f03e1226c9a21661a22fc9122e17e5393b19ca88679161cc1345f8cf22e4d88f9a62ac578d7)
(k 8 31 0x1d6818e31164ec598b719a5ad1f0699a24ec4888b16e8f9570972cd0b16b4dc4f94f16730c6c82d681a3e54d7327224e9982e50327e978b5b2221636497a269e89385999e27c3f933156364668e316e50d2313711f2fc899852a649c5789f1663345b87f13630c6ca2e24e33c11681a3ea288b9b611f16e24e48c978d914e28d3d3444591713a2bd0f10354467411729c9787f13621cd31171d65f88b92e1264893b34426d5116722c2dd3d1ae23e2665fa0608a5584e93e09d3455304ea4654cb31b61862dc8f8bf0d2718af4645b48589d15e674d4a821221a47193b24e27c458af03ac251a4b72a425c539632321ae97830e5fa162bc2bca711628a688b30722744fc979ae5aca7a3e11742cc32760d14bce333211f4ed510cd1c6918a28b915229c579911ae5a4a78c30b9344c69990115442c99e5542fc2fd1f1a50d)))
(br 162
(k 8 26 0x30d192a64ec454bd9516e1a2899530a9a327197705993656d0f10322c172caa162464fa7a10b0a71148c90f22654c718b70d72cc3fa7a4b4390858cd4f44d04536c8b94105f99a3450d13d0d249c3e8af18648ca097909267939047dc5434919271664cc619392824b48c8ba22e27a5b9b21952fc4589b14e34c938cf0da5c4868d71562bd0106185d4f48091f15635cc291322e544868b708a4086193b1b645cb39271b233c9f92f102554a089ca26be8c98af21a48c4d1b60140a94311659cc281126624c538d132a3657916e38cbe9190d2094a9)
(k 8 30 0x27608a1a21a29795723213a13a688af1a635c459ad12744c4bd19114615a52e416e689b21b24882e44548c1149f1029e887a2e14e2dc9d24e0e46b93f29e2ccaa8cf21e124b92266343688113e6546cafa12312f464b954414f2666453d1c6364a887d47c919ad11f21e5c4c284d10250c8baaa6688191335a5448b93936c3441a22668b8c3166c28af069404858c6aa62726d9a52f263c4095133227ad68cd1146c854466b0abe93b5b419aca84550409715e5ca7a43c8987d10245c345391742cca903e8b91146184eaaa17425e8f99a21e679a1216404bc8912828681649d3225e49993d24e216618bca2645d2d)))
(br 194
(k 8 29 0x44ca890b1c640448cd315e5e4548c11b24644cd672e65fc40d3708f3aca186ba5e38c5f94f13d47c17245c9d25e53c6792333238d27093a322fca892f2bc898244d120647d011132069f85f9b610144c3489b1a62bc9385b9ae2e4a984ea7a23e998809c622661a7222648cd90c116e548758c343565047cbcaca44cae8c326620469a7a858ca12321a2290b19e304939a131a2746c93935a3e84f51f33410108ca668b869a3e33c40ca313f3646d8899171d642cb3047a0629c8991923e36d3d19331a38ca88773044fcae95e0e368c34952b28ca1ae30cad0fa334aa84a232be975)
(br 190
(k 5 19 0xae8bf22e40c878da22c938c3134609391c61744095115e5c466955113504404d9)
(br 162
(br 128
(k 6 21 0x4dd131b24f49982532a4e497927181093b22618d31c63ac38cc10a72fc4988b9b2b28ca1164883d11716e5681b59134a1eca09791b2598558fa6544d9a21b26786890221ab885d)
(br 168
(k 6 28 0x558bf16e33c61b46d49bd2ce5aca19870b9674d116734c9f889a824bc4bcad32a15a9e8af1b221a668669021f41145d014e81a5e64cb59134f4689432ae094ba90d5c4334db)
(br 156
(k 6 24 0x4f49ea3e44cbb9873126744f9412662dc618ca54c595170451f43f8689c633c61d271ab3222bd0f342334aa90d)
(br 160
(k 5 10 0xd133c858cd435132ce2bcad97e2b448ce304a4cc93955)
(br 158
(k 7 17 0xdb2a615a08a47d5d714bb8c324e4b42b51925e23232a40d5d22654c128c118633c6d0d11b68993321e568b3276226918cf1b2334246328c321e23e66a064b493aca21e44d0b0ba1671a244c5b93347c0fe8f9ae33c42d0f2d636d71)
(br 108
(k 4 11 0x47ca98ad2dc6185d2e68990b1a66746789b)
(k 8 28 0x2fca911f0e323e4ecad8eb344898609ae1c65682bcb724c2ba8f9a614e574719722ba4b48f8e325e9985497e17e85aca0790538f22693b2260c41e9a22b65c86b93b24e30c7587598222c698da2bc5e5950d117e668ab819ab289a8f95b32a3f8072b29a219a869952664bc5f8879862e4e30ab8b91d622cd4a3e5ac618ba03d97e668e31868584595a0d48ad59423eb28ca1f4d117e4ec698d715e22c85a5a464a58ab2b62bc8995725e4ecd70fa344b390328614e6d8eb1662265f90b1c65486191305c94e30c5787f2261756519a38c8584a09a4b55511422e8f8d715e2ca498c3276166a98689b61220865f89b15e35c61a1a1468583045686b10d0a747c899a20e5652a696b421b612224e519a21729b8578b92cc9793f07915e4bc6d8874345f85e50d13e30c5d12d42c4343933c40845c5489a5fc6992319e54c758c313638c688b92ce094668ad26650d71)))))))
(br 134
(k 6 14 0x2dc4b4cf2164e94330c8990f08ba5a2dd1f13633d2d11e1b65391314624443859a82578978d70e426e759032262bca191f2ce43ca897e1867188ba021524bc8b90f28e404758a709d2dd23)
(br 104
(k 7 22 0xb324469a322dc4b8a30914dc498d91521225684052726ea0861a1e24e56d392a216e3642cc9723e4bc4e50f44c44cbf061a322a25f9d62262267191f2163ad9d0b70c316e8c95d27e23e9c85ba0218644c7325e25a56869113504548eb4ec4b48f9193041ac618b31c61741dc9f05b0da5b86909124c56d3911f2fc45d132165e4b9)
(k 8 26 0x4fc6d85f83d1a633c6da5a0ad45c45cb71822e40d68593e33c5396714f43c45c9316736c268da18621e36a8605f85f8af35c89a2eb690f0e230c6ca7210b13e9f98718245d5d2e56749cd193930e5ac6d8931d62bc4f4d7166011645ad13d50c3884f4b9216ae84e4b5a7a51cbf95b29e4b447a461666c91740c66551103085b32d48d71b245d4106d1415744f4ad404186368818d31171b51f1c636d9d12320644c166bd98b47d79045cb913e23c8791325e4f55d0b21225689e96654c25ccf15d4045ac9d0d215a6d8e346407b25e1363488f33c998539823ac5686b1468c93f0322663ac8f89715e2cca189b25e8b8912163645f852c6d90b0d696a26504a9))))))))))))
(br 139
(k 8 36 0x30d251a229c438912364bcb38d336430c590a72743e8d726650c95829cb74344d82ad1325c2f29293e09d29cbf0a75542dd5705b9a20d72dca72a481828a6c8d12dc388592aa1ae8687d12250c9589d14e26c759262064b49503699a2fc998c32b428a2ce619531d649c6ba8e2dc898cd0e25782550d2262ca329821a2113344c32cc1a21a21a4579b20b446a4a2244a84893a2f23e8928b250c9b95519a674b6aea0b6a1a28e89933152234b4aca1f4c089ba8a226ab875a5e16ea78cca8640c6c8d9aea4ac2dd271a685866860a165a83b8b328a1a45b88112a36c458c112648c939331b234c30ceb4541a2364578ad23652d652064bc6a440d452a65f89d0851273449122a34c40c4b89d0d9454c30b70652fc9599d1665b57509d10a36475145254595550549225a82b545127344a1aae1862ac2ccd11f501)
(br 107
(k 8 30 0x5924ecc85aa025c44046d8591662045a9472aeb896d1224e92d2f212533d9926216a5689e9822ca66a3608140cd913f24a29e494db1654dcba97b26216e8982029f8252dc4d9b217e2ccbaa0608317e80a8a2065a88197129c609520a915e1cc9ba7e1d4668b51865c4a9889166b3833d1b2fa50ca38679894ed5d00fa5f93a30466927262514929b63652f1654cc2cc3f8809b62bc9f09fa8e5ac4f92f0ba34c998810359525b8a715a3045a82bc5a8ab0fe8d8a717e2cc568c136c4047d28a4a82dd011b252c9b95d1d628c448cd24c24e46d3d1b24cc38a561869c826e4ec9792d17e8d89795230c5987d2ce67836d1b29c46cc105d5145153108d95d2fcbe8db29659c228751868085f8531661944c4932c64bc4e8c344c33c9d8852666d4ce9032725a8e48bc99a40c3089d1261d45a9130ba26d250a74ad0d)
(br 103
(k 8 31 0x2464c4a29750ea254a58599b254c8aa4e38cb895d13109b2dd3f2b616648c4995b2e229c68a4a27a6d8a98b38b329e4f4db13b28c4a9012ba364ad95e246a1939052d2314e55ca19711b654c4d96696848caf51c998919472865942f87727a53c4d9032f63643d95b4bc5949fa6e0a949c4796d2d440c6893f30c42ccd17904953f2f6254ae96d262719532a44fcd91a256c61859a062b621cb50519522ca5993d0db3442a503296206978a588730c36cb517125e4f46894b26230c2bc8738d4f1274dc36c5a99a8d8689010a94544fcc32fc59c5145149d92d186554ad94316628caf2fae489d89d08ab685ab2a1524a8598fa24a515310b50b74dc46d251064e4a185796d48c48d451252ca9d85ba1615e6190311b2fc99892a62668538b313a30c5f8b54550d)
(br 95
(br 138
(k 6 18 0x7d1574c4a7887136113262a389b1315f50d16e054aca9f8a716e928c31d64490d33a2e6b28b510d1524889b10e21432a3b8fa50cdb15727c55c6d8b729ea985b8db2cc5950b27a18699981)
(k 8 30 0xad9652c64cca995d2a25ac699672aa4dd3f206858b53025ccab8aa94512a136152428ad0ea2752d12b28c5a9331a640c61a022566684352d2fa34d4f15e0aba8a2d44a9654fc5193338c274688952aa5b43e8cd3122029886656542c24ce32e22a41529ba8e54c4c5033022bc96866a568d84350b2fa59569066a569c8214db28e27cb3939126254a294e07744c44c934944ac9994f24a40d3d0a90fa1526d92525a34c5382254516a2ca5d45185d2fa2d469a9e4c43a871a4a50caf12d2ca3681a49889314e5790d18234c5193716a1d43e92a26c618a29d62024f84fc8da021a4759430fa4c4d110154436c344988c346d3d0a92724355d0af1266696709d26e9587597d14f2ae52cb395d2d25153124a818898619134349590326285859d634cd2f))
(k 8 35 0x49c4fc929530b3a26216495312de55444d1b26e939a22164989d1d61a26182a69693b2ca494a8a264f9710d95749c8349314f44fd331671664c44f89d2ea4952308da6e6d846d0b434163344969312363489393f2aa53cad9511164e4b18eb1b628c98933216a2a0208528a2dd272ca51c928a912b20668893a4624c24e8d9b252c2dc952e25746d90d29c16e619131b65c4ae90d2064786084499a5a86190b4bc031a8e8189f4bca995d1164fc668c1086a8a12a2565145a86f28e48c43965434b899a50c46d3d15a19a9288b202274e31523ac30cb308f2dc6c95e09d9825b93f13107f2a4918ee21a4485715a1bc5183e92a27ce32861c4438eb12e0892863384d49c5149183f9b613c929014fc48d4f0e354c44d6b0ea1c6498a711e09888629cc10ae4f48096610d2865949195d27a609532ce53c4588f152a389d16a2445b95e5a46ca2a10a454d3)))))))
(br 160
(br 95
(k 0 0 0x0)
(br 64
(br 103
(br 108
(k 6 23 0x49cd153d1b2f64fcb384ea764b49992f13e224ac94511b404658bb14548c6688d2864dc5150b046cb34049f94713e4dc3a88d0b2224979331965149691514e34495)
(k 8 27 0x125244b521a196808c50b5554344b711a0b20618b29390127a8590d1763155928a2ea668659361215d44a9950b54342295509a404688bb25a48c9294517524416a9185aa1a134858b728aac88d9233142dc538cd2346910d16a46c9294616a8693d35c2d9012160a740c3ea4e48c4784d126236404859231064349b8e314e1ae2289528c9287717627c9689b09b23449c4e9965142d4a29a221a6291211a5640ea938930faa486998a0594844698653c2b2348594fc30ca31768a814e62a4e48c9090d23622cc49032d221610b164bea924849185512521c3e83598624cb51761464e9450954c42289b19a234b30ae92f2ce6294b0ca234228a70fa1663393312e136398328771c626c9109b13a2245997613609a454b328c214db069087214b513724e9085389140c36ccb1012625b88a836c8a88694651d4f18a14c3ba3621a44892a424cc2cc9b35ca9))
(br 107
(br 108
(k 6 18 0x5488712216497895286a791b29222c499332762dc3298a2369b83b96622a4d92b18112f704a485b9522cc4f91535a1743286299a22a4da4a22a3348912532c20289a7a12a46d03)
(k 8 21 0x10d1b62dc34c36d2707f1572dd131a45384ec6924c4c58106924e6589e90d4ac27e8a93d2cc4344dd0145c56d251151964f52108524245c538ab46c4f40d22dd154ec4ac9308d96e1dd0114e27a404d49964488a93b11232c808cd12413a32ca293125624c8d8ad21a2c86691249460a06262664be96d15a314a295533a6046590322e998a65d4659031172069393b07f1dcad84da6616a4488da62234434930a718a60844a4231a5688da5608729662a4a0c549430d032be27c499332b23053d09f10e24e6193d1172dc2beb1925262244b99b6112908429170ee5688d03b982598934554914918d4949b85ba362369588691221a4e897897a1ab9893a7622e46d3315729625ecb94f11a225010c11014eca31011011268a92b0a7494db13b08b22ab99273024aca387d24a89827cc50e255c9992b15a224b50db29e2ac9f87d22e24c929372562d4b308692510149d1332c2d48aa4240ca9))
(br 151
(k 7 29 0x85344608b517648c8d9152b64fc9093724a5145650d1373349892b0bb44c44c931493ac30ce312b14e5ccdb09288d8ee24cd08db22a8b91e23645c89a5a137404998554a49864848692512250c5d95126e538eb25634d030db04e93e29cbb25a38c518d318a40c8927609104e88545caa88d27a56c9591529cc326e38c4d92312628c9f8d336449ca9)
(br 139
(k 8 23 0xb79860b2af8932262549f8db061a024b42492512a2021d5491014fcd10b507512a6891e2664b49089526e6983498a2021a4cd0bb22622a608ad1a64fc668c5224202438c128a5cc8a90325a2244689553c19a5589d27e24c30c7309fb4e5992311234c8a94f3642ec8995208f44c52442ccd49c53c4e91336422493a422028a84d949434335330d9292554a696d29e1953350d4dc365451132b69685cd4910d18a608d310b3345689ba9e25aab93322a758a483052721c5252d1a22b4364cd266484c30c12a4b70592cc4589d0c340ca28a4ad244c448a9126808bb2564944ac2cd0111621c4b4bb152224494b72b26c8b9923434334d31592028a8eb17d2ce99889a422065246c94525658c4053324a484548a74dc9f)
(k 8 20 0x46d2322423d21089434428e30b5164538b30cd3ac4348d98a242aa853a8a11b10144ca38d29885a9522ae9989e9331d6858599b208092a668cb18238c5390b1b2314758a92b2a4846d0d4944796a3342c96a334428c146c9999528a3144e8629b260ccd6ac448d929a5f4a38e32968592d4fc275250b345438c1fd1536c304a92462169088089893d55c38c909b623c598aca5a33a27496a7e3148a8469b21963aca944c65aea68a9228c81a162d468ab26d44688591236cca9250b71b68d94510b2ce564a29822024f4a1a460b346cd91012a48a842c9f16e3ac918cb0d92acc529d27)))))
(br 103
(k 8 31 0x9d22a1664fc989570a61bcb996e24c659ae2441f46597f2ca214ad8a729e578d11311aeb386da4626248d431312ec998539252f64cca194b24653c3d91b1461ac478d14bc9b9212a42a4909120d72624cca929230ca192128e365032722d22446c9154f41311ae8a86bace28c24657a062ec9b88a9034bca90aa26c3a93d1868085989118627c8185b9a24bc1bd2142c2a4979230d632c5d8b31b630250c3e8a31ae44854a421124d8d11864e50d0634b72025f450db50e632c2bd2315d434999032a49b88aa166044c43490d03232c859750221b5952421d49c8611122ec2a93d0b72024d8712540cb2bca69652a4b49792b653c808711061ac4789196e29628c9d9252b6594ba9664cc9b88909142c8686d92f2066b89b1864e5450b715e29280881a4628c4f93110a514b490b11630c598911b24e4cd)
(br 107
(k 8 32 0x29244849cd914652c6d877302574a893304a9529884051b24e9d89b92619aa496e40c958405132ca224cb0e2266488a29661221b2b2a72226ba88da7a0435a9594b72262cc809951b21d4228551564e88d90d34c44c8b95a08b364c3024c658c351ca7494514ba9820d221a2b4891562742b5692264942ae524b709f226658a3098a66524db09d4ec1b6998a324c1a45794e1a9584569491494c451a4a49c869652f6574b395f2761dc5598b14e404a194922d7315721c4c480a3622412532caf1f44fd4f2a42a42a4a495a2c8999a61524048d8851262b44a9453023045253345c1572025cd310fa3045795229c4993d0c245cb30e20de2bc5988729e27c9109d30c4fc8d91726650c518d327a30c579b20449b66093d2022ac538590e22446c89d4bd15)
(br 139
(k 8 21 0xb0925147604af22a55c30c712061864893a1d65683490a14730d490c33644e456a8a0d32746c9451a25b88a9452cc3e8ab86546d250d66d9152964349b89f1a25d851cd13ac9992b1134841a8852a42dc2b4af256434950809864948a86f28a25459ca92463ac5787d1b615259a4e11e254b740424cab2b6524909250bb16e5786c9491f4312112a2965404bc9216544954313724a5245c54f12550d471494cc1262bc890bb4cc619361869580d65ba2616e9b92b2868589c966292ba99a2b642c8a9492664dcba8cd24e4acc1)
(br 156
(k 4 4 0x5749f3443354544c2dd25)
(br 147
(k 7 31 0x24a2ae48c3b8fa6d89129e1964f83914e26c388898c12421544a9128a8750a92d6568548a72743793d202578304af4ac8d8eb0a9182598d12160d129cc309533430cd90a914e22c2024392112a6884593627e758af0aa0b38d68992124a524cd068a7e2a51b06930c454c1042a161828a8a713a164668a29b21a2455251d6405311011d65996e0c334465868a46484928db18233503)
(k 8 34 0x46c9090d202594b724a12e26c4f82dc6f1a28990b22a4cc3047d2243445109b184434334951c415e5d9892a64ac9f8cb20630432d811163449d0b71a21c4590c128c56815711319c4497646c239b62744389715a484868771261bcaf0653448192b10628c7588511332ca908a9525744998214d5723650ca89690ea2142099d2ca1c44e88312a4049e89b206484958d319a5583e86696e17692a9212327e6891b2921f4a999512a40c9591513e6c838cdb24428a8191513e42c7590d2422ac958d129c344b30c12421a4c3))))))))
(br 144
(k 6 20 0xcd0d14648508542d2739a034308450851947587d09ea4ec093b22617651cd090b4c42a45cb2a2244645c8a919a33c329332dcae8a491908527517)
(br 64
(k 6 27 0xd228c6c88f1361949998930229c38859a8a1343088915645c3e8bb119244a8833242a32688ca9424c44e975085434084c1)
(br 162
(k 8 20 0x5d810af2869312e4448cb04a5443088b9314044046908b93f2a4d915130c1948091908a3655d08516e1b25c889072114a89a21b24ac98854a2632c518db16524412861112545890678bc8422326c92b2665c9b90621a4808594e415d4dcab93b4649592f24e2f29988ba160de9885c9a212e38c4fb1221a448b48d21a1404a93044bc6b8b28ab166644aba2e4ec6786ca664fc44d2b13949c365231171a48590333444c53c978b328659c818db19a8790b19e38c8093f2c236454897933256364b08a945d71)
(br 202
(k 6 18 0xbc869312114668c110a364752c21b2988cb18623c988cf2365a4a88a31661145b9a1345191720d1465850692a44655d)
(br 178
(k 8 22 0x12746433d3922648c5ba3648c9388b1ae574858d122e2722c68b89b32258445d791ae8989c8d928ca188b93d2ac22e9c9492cccd06188599a35d3d2261a45d8b7312224a115d2a43658102bca9244328694342e28c94f1ae4fc9e93324e434288213121d4c093a19a60846c29e9ea92599512ae4fc9184bccf434434288a730c15e9ea4e24644c9f0cf27e9c886a660b759c464b329e14e23867a865844653d27e164478ab11927cbc90b266434d105b9a2ae835c871191b2434c08b32c2a591319a13e5d93345cb9)
(k 8 27 0x3c8db2a653cc0869206214599610ba99a3045083351b27635c692623654908a5c436c42a5613e36c718b32864dc9591b48c334688ca18d32232c6089f206a4b1227a899170cf0ab17648a322a244860ad21b23448ba020d2224a49694340e49593724644c9992f0cf3445c5a11732a24650d059292348599272564bc8799a5c83651727e5446b853a9e44c6683903895e2dd012064cc49d0f12f2ce44cb9a1a684678694e41a2a495d1b235c6d9913420d13351b21e2145c85c88a27a32913202584c493916745cb885ca1ad28a39132162bc658cf29e4ccbc949122404a9))))))))))),
(br 136
(br 137
(br 113
(br 119
(k 7 19 0x8f4ec969552f229eac93d0f225a0fa4a9824649c88dad61ea24eaa9390de2364888d195184baa8217e272554590f2614ad0691ea15e9c8872c615eba89115a26c5089f2643d419c6f15e2fcb71271391d4aa92d59427c650af2424ec2565d9ea48c2752d23222c4e458a4e3049798613a2f25543e92f2fc85)
(br 147
(k 7 22 0x1162c52b2ca4e4a6a1aaa8851412acc2855a425f83a8f525e3d89b0fe2344081bc4c93a5b8664990de1ac4088b21c162aa88130a5d4c3141119254c104e54f2fc609331325685892b3344849c89c9865082bcc1141334c68c4af220c488871024cc4eac61ea15a289650ad5bc55585141564564550af5d41a52d0c222c1d4c10872fcc7)
(k 8 23 0xbb554592ae3044d8caa422b4592be4ac4a91b199304b294d0ad6145b8ac92b1ea48431962464bf06f11c5e446d5510258c990bb1ac4ac6098e33411629ec193b31c608930fa18e4c94215a5ac508a0a564b4b79032361f5670bb2564e44d8ad29a1d459d6519a2847aa660a115e194c28ab6a4564c1137282264b386537a3e8c310a2aa614ad05098658c8d8639392b4f503e9765bc3f85ba363049d0c32440ee30caf0e615e7a97129e1bc3e86152b33a5bd372ee15a638ab2fc0fa4dcaf2de5dc2acbf2ce6143f8651ea2143989915a186264a098e4f84085bc59254b88750d24f4555390952643284c90a8188c9851822844d9671863d5330f523658c8195134e4dca095f2660ad30aab8b115e54cae8c2a6e4345b97e132654b19512be26c850bb28425a5694131c264ab594264574619032c624c5684788d0d2624ba9691d48695e2ba3e8910995041d4c116227630d190b146c5d9333352f)))
(br 133
(br 196
(k 6 16 0xa0a4eaf8afa7e58c4792325a2ecab8b715d2d63a8c315f53c4f9121d4b19232f232a9f895aba63418ea88b31422dd552ca2a2ac850a5a4384ac9baa2d381d4938afaba4b4318c32fc5ba5e1211e571)
(k 8 29 0x354618cd1a620c106a6a4e0d34cc6189399a2d49f13d3063486984fd3d2465b45089b2ce2249f29e3acb488b2a62aaa686093d24eb183baa225e3d4ad0d34b412a97a6615a254609591ea2844b92d25e9b93226613316a575951865052f12f5a4bb13713220c5d90e11e434ac999122484ac9a92c2704a092b4fc9b90d12aaa84f886a56564b7895264554eb12b34ca193d0acaaa9797309f21aa88485594b429e30d2f242b88aa97118653ca99371162aa9392b242568ac89686aa429f951256224978f20775c44dc8688689527c939324ac44a6625e4ccb892b24221cbb12101552726e5fcccabe6144d98329a30cc682c9ea5885d8a221c186aa87a92e5443e8d32664c84a9822666a85dae2bc84f8910d22feac94d17650444887256484b4aba5f8264a096e2561d4979812d42dc790b216a6182a98227a50c305411a40992425a93eac85044c95d1431e4908b5564ad0b52ecc7))
(br 93
(br 173
(k 8 29 0x1511644a8999aa2ac4cc693125545ed412ba2baab8a0ad22b2618225212ba282919030954cca793b1554b450d851555341f59909d94f564908b32ae574668a13124ac4aaea286b28c49aa097484484af2be2fca188121a654c296512a55497ad28b8aba7211730e58ca8a82664b295912f1d4af9332f24f49c94d2d425e45c892724842ac9c93b2ea45c9e94d16927245d6f24222c5f96a1422c89c9aa2cc2d44aab20cd5055f1411414849c9652b435456a5a6b8479692c6544ae93d2a650cc38bf2f230ca68f52722d51913b22d4333a4aca787d4845989d2c2634bc9533d450555139254af985155544a68b8a7a27aca9750590ea6149c9752be34c9e8ba9226a4aaa5e1ea4ac4e4b532a204bab320a0a422c87aa72ac82c84aa9e30cc2a5a2beb28c39971862cc4b517464ef)
(br 180
(k 5 11 0x2321d43792b0b794d6b4b521a0fac282c8ab29ab288c9ea3326148b185554464c3)
(br 196
(k 5 19 0x4acaab02654ba99d19561456a6e57432a2aa5e0fab083e94232abc89d9de5944e4f525a30c66959)
(k 8 23 0x3a8a78ef2da9c9712ca112d493b2b246c6654124613b2d45045a9aa30c25d711591d49c8cd4bc12f3bc5b8c7246ae88d0a221ca688da6e354b892d2762ea594a19391aa2cd4f1868c82be77a427a84e54f14f12f1f42fd374645749cab20fa6b89786b89b90226e9593b045255191420e29c88daae35a04f4bc812ae144d49995642f69ba462368696a27257cba9592caa08438d1aca116ba8cd36a3d48d92b06f16e3351909f31c50877919224c28d71643d4c307aa72655555448b89c94d03eabe654a696a2accc85b8d24ec254bc87d35e50c5a8b35640a29b8ab16e5c51905b9194bc9c9af0e250c449812da2cc4887d3540d55b5390b55649d96f2c2534b195f1374842552d25e2862fd1945c2544896e1d49c91729a22c9b9770fe594b789d9592045f85d1865a8b31653342d4a10952b26a856495232609ae2ba27a909193d533))))
(br 99
(k 0 0 0x0)
(br 88
(br 153
(k 7 19 0x2ee9eafe544be95d2d624e55d2f0995042d54d1564ec9f22e17e24234c86922254de9631662dc45cad8b729e2649d94d12eb68d498654434ccd4e44dc1aa2ca7220458d5d0bf45c2fc911861f5591652c63342fcb517f2542849722e9f81f4bf19543450a561a63346189c97e5682fc489796341e44e95127a4644093b242bf87f1862d46a8cd11258cf5)
(k 8 20 0x952fc3a89095d554112909ad244c297e58cb6af217e23c509796645644a98225e2ba5fa3227e6984e4bf26e614aa85910232d6505a96e6685a98632a5541bd2f16a272284448d246c908b695f4649d92b1566a85f99527223c578d309faf29185a986272598c3a864ec9092b3bc2aa4c8cd196204348abab27a84ec699de12a9b92325a1a69789599a1a6ac87782c99a3acbb90311634d63057ac6b284649693b27c8d93f1de5b8ac8950cd3d46195a16a9c82d4bf0b53044e8b70f558c66859c7aa56564778b72bc165391545e4264ae93b1d44bc9f35230c568c0a560b4b68f52d24e55554493917))
(k 8 26 0x998cd0fa1dcb393711e598871361d4458ac9562644ccc329e26634c658cd1ea0a43c9192b42742b4cd2ce4dc4d87f4bc4cc559120934e4b38290924649b92f1325a86644c8459222c81d159132188452a2254348b518246c4483d4ad0d25344d9650f52646a84c96a232958459514e413ebf93929a1325a8b2ae226e6a8afa422cc264ac8f516a9f92b27435c5a92f1fd3309993a5597e06515a2e23a81d264a08d52761c44a8a11962249085096a578ac8b6a723046991b1372b2998398f22726184e5332b41594bc591121e5510cb93e2b49c9de1a64cc3acbf2ea554778778bf13e7a90d2a24c96e2722dc449792be17e4c84fa1a122a68c109f58c95a4e18616a2ca4e90d1ea5f96116e2b23c8619426542d5850915e4668ac95d464b182158517e6b8c104c95a2ac5b89111a334951392244e4d545cc4969))))))
(br 102
(br 113
(br 135
(k 8 23 0x3781d5652643092f2c2564ba82b579254ae8910aa3045db2a2c459860caf92a5649994d11a2c4a9a9e1a42664a57914259cb796d166194132ae8c1565650c29e89791b6143e8aea6a2d24a44a49b92a2ce9e99d10a184b09854ac2d65e45784398946cae8de55c9792b5244ac6394b13e584bc89911e256a792f2da12925e9e89921410ab2ab22ca9189aa6615e9398615d264599330bb1821f495252525191352b6186c29492661942c45512a46539)
(k 8 26 0x52d854e45da5e49c3288316927a2649c8b12b44e448d591d44dd3b05695d4f4a187529ab189d897a6ea488130ab19491565a49394d1165c49193b69427a48c9512f5243c98d0ca5c5751032828685c5231234dd190814844bc9083388f13e5eca194b1769c9ea1214dd2919514949c5954321a12949c619ea5d43b88f2e24645da3629e4f49ba6a186998236464af1561d49a94b2425a49c9492524ed2f14149c99a5602ca5e30c27aca92b26e5842788d0aa1dc2f94e15a9398e13e4594f23628c5884bd0d2564182849f1fc608b342c49c24e3c88b08328c9996248c8c97112a524a193727226e434c19412d656cb19790de1943886b28649c2c87714e578919332cc8d99e2b22648c9232e25249c8ab20632c6192b15a2ec9105794f2a24849e93326e22c3788f27620d1b2e22825693913e31c97))
(br 133
(br 148
(k 7 21 0x6790f4f45e4b319656c938d689529e3d4ec94d31a2053726a1164cc498a72f29bafe58cb897d26a26e2ca878cf0995c4909354f5a910f2ce20591053ace32c5987924e418878a726630c418cf0a795a7a9710a70ad2dc9916758c5913d2ec26a9b96d1f421e9388793527c499631763d4418eb2845e45a8a71ea22cb88c30a158c5d98e0bb43c0ce8796a4bc30cf505729c59a5616227e61cc714e4dd43)
(k 8 30 0xa890f0da204c099d3225b49f95d2865c4d49612464f4a087a816432c6b6a44d94f2e22ccae9d92869e8b8ada1ea1c54d33a18ec8853af226ea089eac249d59048a824cc5da1a13e9a887a3621e9585e57f164ad19e25c4095d2962d53d29e644388919365a44893559c3e86b1420918832b653afe938539274342b414e97af2998678186b39752d255ca593f12e574ad9350f2244a714297ae216e24eb18cf46c2dc27ab699d4dd0f0c729e09f58d3d26627a9b893a7e0e29799d0a74344f5411635443047d4ac20c95a864c8bc96962456521))
(br 117
(k 8 29 0x15c3488d27e0a2bc8b52962ea4fcc345c4ad570ea54c9d92f13b1174ac4cd0d2a652cba9572ec61cba9672a62a69792127214e6988b25c4a42c6949764bd4f10e15a4f86ba060ad176ab9394f42829592f50c0bb4a48b9390f627e2187f09f19d2b30a5d44590d2324d44ac7911a2645696731c21a2ecb489b25e2923ca2e4a44f939286b289e897995126264869ae25eba84cc994d4b2aa20c2a324a45a8811669996e18e29c95895a2e4ccb390d48c10d35d331294aca191927a4bd1b252674b38a12ae1bcbc97f25e4ecac8b711e1169ca2e2b4a093f2c216a869752ca12e5d95127a27c419432c429c13e35c8b08b16235a6619c5fc77136272cc8830d74fc8d85896650c958c118e5d527)
(br 129
(k 8 21 0x24d0f17655c4394115e594ba8464bb0992d48d85d9192669e88d90e1ae4f88b9629b89ea4226e56c8ba6a26e2852313d1ae4849a8fe1414dd510a4a6e45c2ca5794e24c3487912220c9990f4bc54499a1a0992ca50c4990f2ae52cb49494dc9a8ac8bb0ae434bb87f2920c614486a9e4ec4d96712643d2f22e484c7286b18870d62bc5d845a461f4544b2a1a5dcaf8a1a7e1221e4a486b2ca4ec8c88f59c5c53314f56c2645d9ae27a4cd350914842551721e6781ae5a8854645257f15a484a09630cf4d527)
(br 135
(br 140
(k 6 19 0x8da3667a7a33d3326e49c2557d04c92a94894b5a6641365a9621329589e9331955756d1295a4b085895d252a68254b51942545db0a12a42842a7212a4a549)
(k 8 26 0x5a99e1951715a55cb495b3322969c9530b185aa92499b52765b4428cf4a45d4950678bb29ab2981312654da9792d260c439572ea254a9b0a1369396109553c15a2c985166284b09622c252d3502ca921a43c9773024d4265993124ecb395727e53d1b4bd33264204bb11a27c518c115a24c16a6b8bb4a43f8509620b14dd6709920c12f33c4996a6155b0509ae1c89497923c4cc46c579672b64d5490d496a9487f0b52c46901221ed1b35cb513e2bc5889910a2de9a96713615e3f9850a2a78a7a4625215e5a9962ce6180adaca1c902948a1246244588bb2cc4cc4a54f2b6214979231792644ccac97530a588b216a2ec6b9294e53d0509490a124ccea5216ac185a92a23658cc097d5bc3f9170b522e6b89a8b226a4c9610f2252674b093d4cc2c5391355a49383cada1622eca79696142d45d85d95ead89eaea30a4286bcce9812da2ec9331d2b))
(br 73
(k 7 23 0x4c92f0cf244509ae194b986b1364ac2661c9662046189995a08d244a70bb2bc284c10c1122284618f215b33c244a7256304619328b82ccbb2361e49f88f14e5889c98e07d0772643c8690ca2145a9192ba2ca9c92b097a56618b145c35ccf14329a4dcb793f2ae5249c8832a69a93b4a42cca1a7a19ea889f)
(br 139
(k 8 24 0x538d718e2548d94b15e15aa4921276266a6899a32574a785896a4d43f9750b496513335ca094e1cc4894918e30c4cd430b12cc25d711331fcf509498626c3f94f2762454d2c46d4692ba6a4ce894a322344a97725e14f28446a92614ba9414ac35c4a53732e48c8d93b2de4bcae84a8a49ea95834a82292c2852d375645257508d94b25ea1aca0b311e7a8b73226144a4a794935c6092f2de12e958914d42849baf21224dd1912b2864dc4384d31a5e4ac91916e2b42287529c25c142479ea4a45b8d325e15a5387f25699976040a66a4a1a13323caf93f15e4bc4a92b2f226a6b87f163434da8bca4e5b49d858a9e2928ca7230a16a4885988f2ec4e49503aa729a825e3aa722d4329715942728c8ce2662cc264558c716e5a4ac8af58c4a89b14e7a87aa520e21764887a8b526450caf0af14c318b30af26c4d4205492725049535ccf)
(k 8 25 0x13726625e2bc11a4889993219c284830fa2cc2ad4321a484d70af4acaf8b10af1e4a73122ca0d715e15c4594e1453d24660caf86ba66534a994b276142a494326a1ad2913b2663796a4bc5085a941254d712129d3d16627a6552b1492bc1222c53d5e44a543165604c490d0b71622445385447515a50cd29852662bc948c135d190b1a6e2deaba6a5dc35d6d0a488f0f65dcd73324aca89890ab29a948af0e27a85b85ba9eaf9761ae50c978831432b42b4958871061cc45a9e4ed3f07509092e4d44288f2c62ac288b30b51a4518a48b24884dd19254244790b70b715626e4aaf20e62c99128612a5786b8e21ac3e88f0a615e8c9320992549aa5216a264b133c29e50cf519e1eaa489121a4ad27))))))))
(br 122
(br 119
(br 139
(br 106
(k 0 0 0x0)
(br 149
(k 6 17 0x4095a589372c652d692765d9572c635c938914d44d55d2ea2d4525551361122b45a94e186a684e8f25048c899)
(k 8 30 0x9353d352543e88f50c4d55509330c419192c45a4712ec2549794b16e46cbf0949625582dd352344d8ad9662143c8811490e2488b282faa092956c8c9612d2564389652ec6189091a5544095d2b4b885f4aa88d2ca574bb35c24c9909d29c2fa9096a49c2f69b8349292ae254a09765cc3697f16e204ae9711060bb524d70b74bc4bc5d9861625985f9411ae137524948a0962584565550925d4bb0b725cb792f1d6908538b149c91a2a13750cb28b732660c448a713624420c9929e534bc849d6314e26c4a94f1325355b14326e26d491415bc8c8938bb4d44dc4192e12e97841a7626e4bc4d8bf12e5e48a8e62322c4ac8790e64ecb309aaca4549797916635cb793b5cc2c52908924c24493a4667846ca587f0be204ab8b150c55850cbb56c9b9630812b4b08912ba29c485550812cc1a4b505da6e20caa96e1e44c92324e4bca1)))
(br 141
(k 7 31 0x1274549d92129a4d44a89d0bf4f42fcb308a174469510e22041d49094d26a2349eb322425885889217ec48a48d21325b8719515a44496314226e4d4d71493548c86b9492865ac2286bae220c2e8810d228c9e8d50fa2c469a521164549e9292ae12a4ec9e8ab8d729294a9e2522c51908b4d42745094e1621a42e8ab0e2484b52ec29e54cc494b2de1f46255d2aa4549b8a896a16aa49764f42245a95a1e438d191323552b)
(br 145
(k 7 23 0x518a73125fcb8853a82286349370a3132564a69621065b8598fe272618588ea2c68a84dc9e8732322ac358a716e2cd6327c2c4eb015a7253c93a52252224d50a1986578598c334c508a693d4ac56ca79632725dccb9830ee5848c95d2824ac5392726e1d4448b52b44f4488ad2324ac558b726e2c4e3)
(br 147
(k 7 19 0xa78a72966e4ca8a1a8227c5994d2d62d4c181a49c82fac629c224a32d415cb34e4a685933229c9a94117e4c84492a14e3a87b04a94d5e419c89276464555692c44f99e2aa455530ad13e272578594996345394d0fa28c6ba52354958a1)
(br 69
(k 0 0 0x0)
(br 76
(k 7 21 0x2a64f4a592b33253c25d430eb2b44bc9e9a65a43c8a09c627e9494d1632aa28c59a6a1a69d85aa3227a554a186796a4ec8c8b31c69c8678bb9a69b89e9150be1d44485b2be2ac4b93723214e9495e0672d4d70d31121fc9d9672f2594ae8971ae554a793716a2dca1)
(k 8 25 0x934fc3b95329626c448b118629c948750eb27c559370eb2dc56d63067875122234b88951564645aac63ac9c9462ae16a7595a0a74a4488cf282698678c32763acd70b509d2bcad88d15a2acaa8579622ae71871aee2244889526e25c588eace8590a22ac7d12e50c4a86113a2ba56c691862ba3884895a22a2c5550952b62d53914d4644dc4b99d4a4539761629e86194116a21cba89b13e1fc4b88510228c3c93f15e6ba561291561865ba5e27a518911a64ec9b8af1662523e9aa030c5d0a78ba3d88d0468865197621c544a685960c1f4ab15a204224b127e15a698d50f29596509788719b5b44095327e56ca193b30c50c970bb35c5b9671435949b83aa9a5e5291662d4a1)))))))
(br 117
(k 8 28 0x31c57499856a364d4aa94b2ae4646397e4846a93b27259a92998830d229e4c8b52862dcad9892d24649c8a1112272948a30b7355271550bf524908a72e24a49d96310b34d1505655529e1dcab9332d260c3f8a710e524a691924229e9497e4ec9c98622a49d2b0c722a57895a462ec0a129cbb0912cc2984b9261cc9185a8974cc478992e61764bc4a4d49151425052b2762b49f89fa6621c458b730c58c5697331c31c9b2ce8b856c5f95f0ea1f49d8ab12629e57895a2a9793305697e4cd1b16616253939176a885f9552424ec4bd2b2722cc29cb12662aa8d8bb4f428c3a83988328654c9e8a312e22ca789f11a5042bcbb0fa4489f85da565448d93d1165088b8fe22e2eca7115244204b305384496e948bb35445c930d515a26c5988113e10c4593f25e49c8da661e42d4990ad2fcd7)
(br 156
(k 3 3 0xc326e24e658bb)
(br 133
(br 103
(k 7 21 0x3f87716a2464ccb31064d458ca30e314e9785aa6e2ae2cc3f94b2e2c689f97e020cac97958ca34bd55048ae2454970a7166698204b1106518b5149244ceac61fc4387191625c1e49b26e30e4ccb09791023a8bf166179554991496342649549c16aaa89d2dc6384d5372e250c99844a92574bb)
(br 184
(k 6 17 0x163292638bf6a4aa9492746aa5e17e348a4a5627a50ca995b2c2574aa9421494bd570aa96e8d846cb716632caa92b53c4894d094a7e9a84cad2186918bb)
(k 8 21 0x7184fca7135504bc95d16a2646a8a7aaa5b93316620c2cc569221a62b4af8b14bca189789ba6a46c5fd271354fc2755504c95a34d8517924426a4c8d35745644d5293540ad114992d42eca19592f2264b492a1550a23c87f09211427c690ba35427cb50952eca6861524bf04e8d312f554bf1432aac68568c6132ab94d24628c5d9860b71a6584ae87912a244a48b129c20ca495f3545a86991e22ca18bb58c354a4a560a225e4a4b094308b52454d2708f18625e3c897164654310a0b1256493b3a0b54a450cc32ba504aa8e25682864096d13e949421123f8be96a56a56448a317e29c2c83aa4e22c478538f24f4248a12541954a4b52865e43a88928230c518ba0a757c3f93d1165348d050a5622ca094b24e0b4479430ce142618510c62343a8bf1a422d351752525d840895354c7)))
(br 139
(br 138
(k 8 26 0x1761e42ed292c62042fc50c5b5292ecaa881274274468b122456c2aab489d50c4d96719e2cc48c992bc2745d85549997e162554bb2764bd4315e2422ec7332219e91ab2282252ac88913259cb092a1322b57118926e52d2b09d0ea20423c9b9120f43f8ab2e24ac4a8450d259c678b30ba2dd4909308d0892bcac976184598c31026b815c7525e4ac468af2de0e4538c331c9f8ab332254b191b13a2dc3b93714e348610a25c4b385395b0ba1ecc997110e112c18ad8fe13b33cab0c75cc5785597612a398204cf4ccd707f12931d2b04099e588418721ae5984e86930c1c4bf0cf26418e448bb12a1c4ad2d4174594bb0f248c9d9710da484a092b25e5744a97d0ea2644488d15a2c491)
(br 99
(k 6 22 0x4bd4327e2bd6517e35c499892324dc50d4d1862c65393509535450c97a562923549bada948a0aaa19e24c9097117e2865d8a72ea534ae9592c2464aa9415e415e4fd295bc4693b)
(br 103
(k 8 26 0x2aa348a19124dc5bcad93726620ccb86709d5548c85f2c42749b12126a3c84e9022424985895612e4c84b94e24e2ecb3083047b125745997626c53ac61551d48507514e48c5995e176b88ad989266594349411762de4cc5389a9364dc8929a1435e59907b11e1a5491355c48c92235c58d2750cae86b0e616ea79190fe25c52cbb0a1afa65cb896129e2bc5897548450c932e60d7485830d717655d3b0952969b9231371dc162a695d1f42b6b193759c2926b94317e998b595713a1fc33ade1ae29e939570d74cc4989715e538a4860d4908350c891495a44c973554204488953125d4b89692c2564ae9232424ecaa9412ccb5)
(br 72
(k 6 19 0x31229cba93f13a21c579b923223cb094d2aa26ccc8b317e1aa1765f88f2f221c4088d07214e2485915e08929e5740a839144ad13b2cc255195243c899)
(k 8 32 0xac81c40dc932fc469652de53c5648f1062ccbb13330c484792922244d8af2c62669588110e0b52ec5f94f106538a09322dc5e49589aad2264a10892d258c4389b2ce23c5b97916630c408af0f22848c9aa26ab888c94925e214ac8c4942594a08af14e4ccbb15a1c44cc7513621457495332164a688d0bb1424bd791335655b16630c8d85d9aa49c9f8810f2264d707f0a79864b8ab29a2dc2746a88b12a1fc4992111e26c9391916e4fcaf1121d453ca685a94230cd726e1335fcb29850fe29c4cd8d2965c45a93529a5f89b824cb11aa57cab86d09236a3aa862cc5a436a9636a3e9850bea864a84eab212a5a9710af16e2ac9b92b18635c598a753433ea18b32fe5bc3b88f35a29c5b98914330c5892b39629e9b89ba96332a687f1265085f81ed4326e53c750a2568a5897464bb0970bb312594890bb1d4598650fa2143c8568b72744acd526a2fc2e8955252913704e97e9a92b2be4ed55)))))
(br 99
(k 0 0 0x0)
(br 147
(k 6 21 0x20c9d9121ae538b10a716a65a521624882c4aa97e4bc9d8b338c53d6112927eca82d4cb5345bd2b089284b58d526a8d8cf28256c4f933)
(br 149
(k 5 17 0x53ca1ade252a79332ec14e4a9aa15a9f89f8a79766192f35c35c9912638c4e8b11a657d1b)
(br 157
(k 5 20 0x5a9292244885aa2a948891221e4a11494cc6a93f2321129789935c5989d16224c71a3633c4f959)
(br 177
(k 7 41 0x13713230ca781a52916a508a7312a795d2a2144428952c25548c8ad2fe5dc3a9491562bc5993522a204b392f26e2ba1765bd4f26a4dcb70a31766a8790d515a48861957264112948c32e22aca198f2ee23c9a9966b88a92f57d1b1a627c9f8cf)
(k 8 26 0x4bc2c4a484dd150b114260c9a88b15a71aaa534224bb05faaa5fc38883242b48ab17926431697a5212f2fc9b87d16648ca68e31228c8cf93750c9e82b5191862929492f4cc4f42ed330f6a78952662dcc493d4a4ca94d0bb4d44884a8af35429d3f053ca12ec9f87f11a618999561aa2ecb31294542522bca74bc0a753ca99694a454d5131227e8a9330a130c4fc5f15e174bb894a424bc5596a27a135284aa94e4dc8c93227a2649992925e5f9ae8d89793e15e274cf0524d717624cb496d1c652caf9570d70fa52ca98cb1224fcb78bb1c6a79430a793235c0d297a925f8a4a2a534b085753d17653d5505b4a14a5212468d959056a5e48d192b633d71)))))))))))
(br 117
(br 119
(br 138
(k 8 38 0x5a8d53521652b14e352349610b51c44f8912e29a87912930c4a56d2b62d22d2949652ba244b696152c2452112b49caa9590d51432ae2acac9712d5492d6286bc88b127504186bca7a28250d2312b03ea565041697e22c919322864785f86193a48cd3149286b381f4c5979246264939952a2504b09432aa5aa362aa5989a834844891176174b52425b54925214e3c8448b223452cb114b254ac8959a623cbc9671322cd1704ea925b84ac5191b25e5a8af0e22d2a19792da484ac8a1a4e5544f4b71262cc2c9290f2234d70790ab49c979172562aa244990c327a35c5b8bb22e5556d13d654ad)
(br 148
(k 7 31 0x2922ec6197d2e25a4ae8994d4c2a56594bc95911e2865084aa5e4fc9d839a3648c9386196e634176349ae2762fd6d1352cc30cac9a62563289a840a92284d491927a27a6a4652f25b42a8ca87d25413f35ca889f2245d95d12a14945c7d0d749c1098d2e22858505b9ae2544e97122c619820bf37a4f5854e4274850a796245c1e49c9861c44a8c1051982448ae88b14e2cc979ae1ae29ca19171621a491b0224cd5)
(k 8 33 0x7d2560fa464489a514b2f2a89c534a5d5632ae1cc419b315154c61a5e61419d2c4894d4bb08ca2e96834959274232a893529c4d47902d2644ac48a7214e9f89692b30a908b091946c4ad231191761948d82ba2e484a68855b448c97ace15f4acb798322e4849f91b0f2594bc899554544aa9692f2564a592125a4e4b288ca2e86830e9592325e5655150c2be45c59b7a2a21a49d28259445c9784ea6ad495d0914e4a68ada862ba9d92115a5b4305192b2a482d4a706b4bcad86091e1fc15abc91227456d571590c32c453a7e15a29d1b05914eb88a7a9225e9d848a6a26a2d4bb1592c6a18a49665542f2464b535c1864e8b31ae50c2491b28229d2d061a4653c48cb529a9c8a4a4218626a5a89d24c2c4a4a569e927)))
(br 134
(k 7 27 0x4e9872c65bcb52ea554b28a116e564a58d311e4ec8d92323cc353c3d95927222c418b310e35c4a85f1561fc3c89b2be26430cd30c32c51708916a6082d4bb54435c538c31662663f92125a54ca591b10e40caf92626a8581ae4e45597e332ab9712e62dc349212565b42a96325a28460a6634cac95112648c5d93e256464a895e15542cc7)
(br 140
(k 7 23 0x2ec1f41f45525a1a42ecc0aba5b4618871229586ba665954f1624ec5689125a524a695f1a650c35d3f1862cd1b2ee13f4ad672b61764e4b2a061624e4619751aa4a435d2b16657c4acbb2ca16a9194e25e14e6b96d27256cb70d724c12d53cbb1294ac1ad2f12b26c24cd72ce40c524122a489716a1bd6525a4bc6aa6648c1ae99a7616e3546ba7e16a9ca2e15a2526b8d50d73043f8a79292c42c4949692c2564950d556c4e52b25a5d527)
(br 192
(k 7 20 0x1823129a8b530c2cd5b1a659ca1955117454568599822aa4ccbf0bf27c55c3053b23629ca18ad2424b4a085da6649cb69ae13245c5d9220ad2249482bd151a4a792125a52ca694131c454675291322b4a096d5449ea56266bc959)
(br 158
(k 8 24 0x4fc638a194e27ca48a195f5fc5092315e5cc598284af19531ca18b34ac89162244978b32be5ac9689598645448caf2924d56714350428691916053a7e50cc707742d4f1494ec2e2ac94f29a2ac9c88914e9984e5a955c18e2fc4f88b2a2ac8893524eca59392662b29686384497e2c453a9e17eab9732b64d490a06b393f2424b4a095329655cb18ad15948c2ecc70d6104539732b65545993b2725b84a52f15525e488a7ac64ec2097746c53c236a49224ec6092915a179224cc8a316659cad89f2825dcaf93b1264cd951764e44ac9ca5e40cac9ae18222ca0894a5640d6d)
(k 8 28 0x4fc535491a9544bf033b529789304c97e4cc6182d33224434b2a5b42ae499ae2ae2ae1421465a912484968af94f504a69ae16a9c89f10e10e53cbf14f29c1dcc31574ccbb0d517f0a61ec4cca72ec9c87915a17c69899962264554c30974bc4384495e8b84b99d16d1a61f4ca93316d5742aeb6a7253457d4b45c45cc113e4fc6a49797e17ea185089a9912fa28c4a88115e5a92f29a4fc4f8d486a8bb5b4c10c109f1f43c8b32fc6549935d290ca8284b54a4550bb2549c84113212a29c9c88537a352b88d2234608ad24e6394349cca95d3325d49d9630d52bc3f8932da1645182bd172865d88b94e22e9984096634c244c314914e909511491e4654a89712642922d5174a416aab85fb2a49c3c96d11a15e2549989345cd706195e638b69952b515))))))
(br 107
(br 119
(br 80
(k 7 16 0x1f44b8af1562b4a189516630c3e8691d40fa4aa524e4244949490d44a52d087ab64583e98625225e9a9551544d42aaa232a1a4b513729e8d9760d246c449651aa2dc938991825d4aaada0d21d455c9310a2d44c93f24e3547f2de594bb2c62243c9510aa354578850b72d49f96112249ca7)
(br 73
(k 5 23 0x45ada8b959276064a98c3272464bb2aa264ad0fe2144b85d9221e43487d27e29c598cf)
(br 76
(k 5 12 0x15b28645c8d99e30a3e9511655b4568419222cc538c3)
(br 97
(k 4 12 0x2561e4909350921a443a2a2d44f9270bb14e9493b)
(br 148
(k 5 15 0xa79170bb2dcad53d352ec3493f15e45446c8b25e2dc5bd1713e14f28d270552b42b48aab2608cf)
(br 106
(k 7 25 0x894dcb895f2ae4fcac89b2b64bc9589f16e29227e4aca18c626c2ac7316e2bd63302292ac89f45427a9793520c1f4a31495444547f0914e4225192d44ad0f127029c890ee26c438c61cd6310623c4697916e1648796d0f28b88a9662549d953)
(k 8 33 0x812243a9761460cf1a4419152dc20d3f0e61c4ab85192e2c24ed2716614949c28d1b50c2dc25d432a21cc598ad1465944f8720a7a4e34ab225e29c51a321463f82b92f12e45c59ab643c958b71a42d84908325cb293729e144559770fe0a745c9b94312e45853149174398b30448d25e49e92a2b4504a308c93725644b020d24882056356450c8d89525615c3a92f0695645988c946244bc8e22ca879761221124641caa2a996a23643c9f844976578484449490e21142a9192a65d8b2050d5b1a45395325a2ccab10e1ec4f8af16e6f4b69514e40e4455592343c88d81a5494542354f27e574bc85da5e292b288ab2a5345e5811154f45253b15d5b41f479011a9594158d15286534a793b25e15a8da2e22e28c878795642bc5194d2b25941aad212a96845d492aa938b2a3227cc1)))))))
(br 129
(k 8 31 0x2aa53caca7a63cb594307531c619570754854f46c4593317e5a87d2864d4b49772da564464c1137254bb133095504305355442429ea7215f16a5c4a68c32665d8792925645fab626e2b52d0c318215a5d92611a2d44dd1b59c0b51029e9766b42ed77151624464c711b234284c31362bc4fa7627a1822b53343c2b2969194fc09a961236508af2b25a49c8532325da6e6344d8bf18659463811a99a6e56a2e2364b4af95b2ae48453a1a1423046393223246c8b89f1862346395113224c9696d17e5dc7f24e2825dc90890af25cccd9672722de9f8a793f4cc49c7b17743c2b240b12272a19171330c4a32b39692f65cc2187b2de57caa893a86504ab97526a58c9f91b59449cc4ab66785189ea361fc4f4892ce43c3c82d4b69712761c4b49432361ecbb2c62143f92d2728c95727e49c8b89f136284d5)
(br 135
(br 140
(k 7 31 0xb2224224750aa224978c30a62dc3d87d2ec67977083174535270d61121f47f16658c25d590408aa564358bf0fa1843d8691d41041d08307d22461862304b51360fa1544d94924c33caf07b16a1644495a2ba2ec01f9764096aa78a8b0a53457867a7e3549c93b0b21b44788d12638853c4485515a60ada2ca3547909319e4c825c9988716630c959530aa58c458ad1362245796a48885)
(br 149
(k 8 27 0x1491492ec4694624c1f4684bb0ea508469669a98d2b616abe8850a48faaa95d29a16a4a4ae89330e1a457a2a15130494ad21852ea53430d49304aaada03d96a8a89311a204a795d18622a578b32d24d8b68449aa5343288d29e2fc3a8851e4544aa95a1295b4ba95d34215e3c8948d20fa5a9550ea1824a5151291764489495a4a8408bb2662ccda96d3321e46a8ad24428c2d4912522bc56861a76354e8899aba9e84984aa525349a8b52aa4f49f82aaa29c81264a9371022b497a524ccba8c722e30c4a5352c2534aa93d0fe2d4428916546549913512a26429a448992d426d551874f41465daee176598a98bb2e22149a8bf1664f4d4a662342ecc30a99892245988d24cb088a9355a44cc5911524581)
(k 8 23 0x5a875302b288d32a999752c210aa687b1aa55caa81a448aca55c9d8595155549c96156c4a5511514d445494a5e252524595332c649cbb88d53c5251b0949264d4990952ee28c4a55b32a2644cd593022669393b33c37a3545a83284a9aa2844c9575b45a5350a1535292f6244b09752aaa98302b1a522c6a9853166264519391872f255c9c8c1564488c31531766049b9261762fcad89b16e2d4244cf1422253313332a2445d9555dc60c9b8b52921944888519e554baa7626e0caa7ada0c354c4689113b574999994d42446a4a79951a44ec4eca115e60cab8c10b36a4bb0912b46a84caee1862542a86960412a4494929a2156d46c1162d44aa5229eac89fae6264998c311a2449a9771263f82d497856af2115590f6354266ac86931655cc31124dc245354553d)))
(br 141
(br 192
(k 6 18 0x5454f304bb1374548927a1535e4ad3322ca8c86a9192443052712a5945fa9e4b43e92b1864cc3886929a4d42b55722a94860a2e0d24c8cf)
(br 134
(k 5 14 0xca8c611299844aa2a8a5e998872a620c518ea25e53519155304468990f2244b296d)
(br 140
(k 7 26 0x2d64bd512f25a4cf2ca614b88af2c24aca6871044a9e25d2915a2ad9513215629c9107d5240a72054f10630cc58ab1461c44c98330a58c3e92b6a4544a6a7616b574959712664dcc18a7b1626eb28ad156534a19530ad2449d976252286b2a4e5a856ada0d51f4c1)
(br 72
(k 7 24 0xcf27a594a68aaa6a2acae8aaa562bc5f819e538b9a7a594bb13d3554f14f54cb50b54ec478a30951425786a95616a598c30b519e5f8c393329e9581bc53a6e938b192b50d4912b0d22ba6ab2a0c21aa509895b4081254b297632c5f8cf22a2c8790a488d45429c792b45e499)
(k 8 25 0x4f45bc5bd6916f2663e96a2bc55827a678a71aa574b5142bc88314654ca186aada448b48b227a609990c11872da508d49792241a53f16d64459460882948790544b52ae0d24a93f2662cc5f93d4dc28d27137554ae92928626eb6a2a1762822669b96d6a4658bf1632ac598af14626a608beaa250c21cb68fa13308b58c5592125e4eca18d2678791830af0bf2d467a6e0e42889b8c20fa2485b90a1822a8608f24fc409434541aab693b4a445433c8949d490bb26a468e48225352da5d8b5254b992f27e186be94d4a44cca31551293542257512f4d46f4b50b2a889985a93325461b2a2aa2a22fa5b4a6a52504534c153c2f8af27e1769792e1021d458ca693527e948c310ec588516d32a4fca09511863f82ed6d32a28d3d16d14e28d150c11423c8a891a1372864f489266bb844a4e9585d8871864b4a095504a9124556d0322142c8750f26a4b28a111a204ad09e96d4a49995515a29c99)))))
(br 134
(k 5 28 0x11229caa95f2564dca794d282664ae91910a604b48872723044d9592d433c990cf2bc4888d2f231cb2893)
(k 8 29 0x312b18c31665345f9762aa2bcb51362cc5fa92112b48c30e62b4ca82d4a70a093b2861ad632bcb98b315a9b8ad9494fc5256d4542843993f0bb50c5f97332a2cc4997915a15ab6a4226a1434fcb68d22cca68a12deb292d16d1163545392b25a534508f22ca4c93909a94229cca8d52da4bc2ecbf1562cc304b710a30c1aa9f86f25e6545f96a1863c83993214e6793b4cc4cc5b4d497d2ca292ad9331162dc9788f1654fc9693919e30d632ba5344fd954a44cc5f8fe22a5bc5ed4331c26e8a858d372249989129a5e43129b9825b458d5d19e6642c92d16d4a5811332aa21467899122132534b50a6a669f89f95e2ca9c856ade4ec63ab20b330429cd517e504a68a113231d27029d5f0cf595631635ec3f92718e64c2994910630ca1a9e057c448cf4cc4caca4bc9c94f27e5a94d0993046385aa560d54a4af060a6633c932765d519))))))
(br 97
(br 147
(br 113
(k 7 23 0x9a8434a48d2c18aa90d0cab494129e2cc5b8a14d4990a22929d9431552c243c9691524425ea495525a584b69892d2654ad1491de3c816450c7921c4544293243d7903e932554608552f25b54d08a95a22ab29232664b49d99529a42c8790d10aac83bc851324ec30842a464d53909a9de169264a098904ea6a34a565b4b090d2ea5e4b28792c42bc1f50f4a430519)
(k 8 32 0x29214226687887b3217ec48af2749da9231c5f957266654a59612fa29cb58409555a49fa2a46c12b4d4968c125e85a1a14e1325f87f18e434b18ad184292b496d25a4fca096b25e54c8d85050b1849dace14914943cb48af4ac9692f236a785392b56c9181a44e93b4545090d2ce53cb4a2e13b0aa93a3047d524b39952163c8264aa9413125848b93b29e4cd352c45b4a488b2c65049195b14e9c84ad332d25bcad93b50c10ea4aca2d24e4608af2a64ecc6955162818b190b5e49486a84e8a7a52b693b3524e4388a792b2642745511a256c0843cd52845b55b1651ad454ad0992526a4b107f1325a8878692562645892210f4a59521a7788a8a49221325f86513e2146a8a498248c6596704ca2a5694f18543ca693920642c99ab210235519))
(br 177
(br 119
(k 8 31 0x34d2b30e2dc9092d29e8b88f286292a88a7a5e0ee9d897ae60d2b082aaf225aac96f1392b48c9762f2276aaa7a1832c4a30be8ad9174d45a9762b6bc96d2ca1a93f0b143c4f52310f14e32853949354264850693262cc4f4b48b2644bc97d2c2256a18910f2182a485389222e458aba1e2aec184c9492dd15091a7a534a19711aa18c9d90f3064d48bace2a61260fa29ca193a5f4248a14ac1e89aad25649d895a425e49c94f09d2ca584ae86129a544959892765049ca462469691921c19cb393b0a193527633aae23cb292f16e22ce3)
(k 8 35 0xab9672bcd797727e06f4a48727228c6994b09d45d2b2f248cb996510653cb789b11e32ca18578b12365dc6596724653d190af29c06b43c53a5627e5688b0fa23c3b89d1962c44189129e8595b08c8b126a2d43ba2e99855d0f0af45c48887a9226cac9732f250c858cb45409d08526cab9872362b48ca7a149274cb09d2cd0f1065548a9672b629e978a727245cb70554a726a2d44d8b130642ca49191265cccb95b2ae9e8c740c2aa978ad2a25948a8872461dc2f93d18e1bc8188f16a286859760fa5642a8692de20c478931960d62b447a162dc8187729e2ec5380d624ca589926d0b2b26391927c4d4a49290ca2928a856a164e41a4a489790a454bc95518556430e554aba1ea79394f411e584ac88b122594a5a1e588771764cc5388d8552dcad93b23250ce313526642d0d))
(br 157
(k 8 32 0x544b08b727a2cc4594b29e1cc9755c568870932bc5185099613a599774acb088f1622dc62c2de9e94267459895aa25d54f1572924acbb9de87897ab62421de5a97748c3bc508b52142ae958991aa4f4a79831965644ad5b10aaa85d8d546455d432ce1de2323bd294fc868aa98327e24c5d9432328d83550f16a998ab93321a8b825c55c6b09745c5d96f25e20c588d3146958770af56c8d88f19650c918b72b28a8878479766389790f40c06946c578c74bce3)
(br 167
(br 119
(k 7 20 0x16f296949791225d4a88ad24638c4b5651432d42ec8b1191469e8568854fc5445da722564e5552f603ea921665893d2a628cc0899272245350b348c0824e90a30abc895aaa2d48ca1e27a594a89432b613a5b4a1a5626c6547f13e234408c11162d4aa8913542aa5d96713245d2f)
(k 8 30 0xac97f2aa25e2450325a484a68998244994bd1b11b296948c71760a14bd3909d0b7899274284851226045bce32bab28718ad61448c5f8aa2526a97503493a9a8b28b517e2bc8daae0a12d4b112931c354bb1534e4aaa1e9e91710b0c105aace2cc428d514955c9d09f62cc089143c568879621dc5bcae96910a21c5694b45c4d4a709728c5d86f49d2ba29ca69691464b84b9769493330e4b4ba9512964fc4889f284245431174bc35445c5f9212c24b4ba92f2de46c9d0bf2c44895e29a4e55505d9425449fab6252638aa93929221ec28910972c44d46511b29cba9c610b615234ac43c8b8409628c88b90321613238c9c9792dca688718e5450d))
(k 8 27 0x17e588a7097ace1853222453f1aa09d2a2878d310f4cd2f29a524b897e2ce65897a721628c85a8cb40c4a41dd2f2bc9684f8af22a5bc5b8b399691a7a17ead8bb08543c4e9152a621d3d12e5ac5395b21622a5b941176524ab94d2962c4ba9c602c92f2b4e331c18e2ed0b50c25eb890f5542d50d10f14e5bcbc8c12fe1fcba9391762745895522a8b8978a1a2a5447194d25a4f450d2911548c5346513d14325248c8c89125a4e51729a5d4a888aab669871ad654c5c49c9554fc20c5690e1234f45892959c4f48a9832424b4869192b638ca99492d657848d1512638c519412d652c5895129a5d49092d1764e4aaade2524bd57053a5e6a8ab89f9151262ec5888f33665cc19732ae9e85d96e534aa91943cef)))))
(br 147
(br 87
(br 113
(k 7 22 0xa74e48d85251b55429cef18548c5988d94225e234ad1822aa879350b126e608779328795515550c4e4a714228629ccb087196488b2966286679230a1aaa8d8c4a5e08a2646595a26a254429212364bca18ad2354f1394645349092d2324e4a498f2ee4ecaf86f22a2ac598cb0ef2648da562aa5b848c979492b48c8c1a1e4ac1f9150d629cc709511a2c45589916633c9c8c731a66424456aca48429295a6a162778b716526a60856a2a48d41)
(k 8 25 0x9116b2828a89a94d306878b30f261c305170c726460d7917e53cac9390cf15517e4fc9aa56ad8c1a521835e5372d66fc4ba1e2c4b38a329e1822b229ab62cccb96f16b1fc6594154c2d68b9792ca31cac9392b62c667a860b115aa18ad9464ec2d450d171592549a8d52821325389a8acaaa58860a528a82643e91515646c488732fcaa92b1424ecb18a326a4e85f9667782d4aa96311a27c509831464ec959de908778ad48c55c4f8a330648c599394345849c8410ca27d030568b6a1e1f4598cf2364eca1a524ac5a8a1a7243519))
(br 77
(br 119
(k 6 18 0x182718a30ce4649c96224687a1ea48fa5e42a98d2fe1d5290a9a6e25cad92331a5fd1510a2525f84e9560b32c49f09c9465381a5492d45aca9a560b18fa5a8b312e1fc9c8a724628c454c12aa2c4d50b32b44a4a1)
(br 113
(k 5 16 0x16287963232524a19230cf4e44c87f10e08725cad14f31c1f4a10a72ac1326796614e58cb7)
(k 8 29 0x9a96d2b25acc14542d2879592c445d8b28253c5b9792321824d56509d2841425b88526a45443c870fe1f42a64cd371065f822d0f1322845587f1463a88a88927c569394a426a5fa060bf40ca7039a562449d9592a628cb28cb10e4fc3f94f1624a4b18b713e4dcd50948d6638349190d658c638ab14e504a799e0b122a9baaa1aa31c4e8a12424552311725656c4e8b7146284918cb18231d0d08b2fcb38a496a2c4a693543c4cd2b09764c10d83097a1e318730a097e25d0331a206aa835a4616e5184a5532465fc3c88111a28c4c98e2a64cc9088124628c588b31161f4a10c729c304830c758c29c43d0314d4cc4f92310658c949961334ac1d4bf35413a8799e2c625c5986914f2fc6589914252c2fc9798e19c4f84198252499a1a07b1325f8b11662aa908658c61b42fc59a1a204508cf2444dc31c6b06b4cc5a94129e18eaa8b71422cc4895a85817e95a6632c6388699e2b48a92d2464dd43)))
(br 72
(br 80
(k 3 3 0x42cb532c718ad)
(br 86
(k 5 15 0x112438ef22e29c224ab16619438c850892d44b8812325944c88d)
(br 101
(k 7 24 0x10b2fd0f0c21fc4cca72f256c3d88d22a58c958812364e93b19e15514e4ec459152a62cc918cf2c69b899a565a8409462565586790d1aa29c4693b2462ad3910350c0d22acbf38c21aaa89516350c908aaa7243c4dd351aa21a5a83aa2a27646d2b2c42d4969392925342d47190f12eb291b0b15d519)
(k 8 31 0x654c19170bf08917e5a88129e25c718558bf14e1de338b50b520c398b322a5899e1c6bf8614cf26a4e4429322869d84ca1a54c5e4067274cf524bf84ca1a8d860d894ac4ac8a8b54cc2cc71a4609c8ea124e32666142e8971332d49a95b0e21ec8b8852c68184ac972f229c67871aaa2cc9a97e1a43e829082164e09d93726a44188916a454c49ad0da204b133258d0b05a97e4e4bc94f0bf524454ef0da87843d3710a1654349796d296589152aa62c5ad672764ac3f85fd792b2554a988910262413a454a999325e5fa920d29587342c2164fcaf94b19cb394f10a454958b329c5586794f3bc4dd632464f83e90b1531374ccbf0b5256538588b266416539159206a19aa26a09aa7243ccf21a4ac3b96314e16cb122a0d229c751435242fcab0f200e8ea2ac348152fc3d88127429c589aa1625992a1c6162679392ca1b44094d05999ea486510a46cb1a321621d4a3))))
(k 8 32 0x1372921a49da1e1acbf843c8a9492fe9497e17e3bcb514f48c2b51b0ef5542d460a860ef58c9c93b24643ccf0b51493552b12b45c14c46c9597e53846c9c96a8685aa060a33bca1022434875304ef21a29c9c9032ac2fc4a4cf2cc29c5f9412fe59c8b8832aa2ccb706792b18217c3f88346c5f90d32c22443d2b31c40c15a8189d1060ea8697e16ac984dc3d8972921e4448830ce59cbf2564f8638e616abf863ac648c51820c6094112e5f87324658c224a32dc26e564434bf2d44f99617e13e5a9932fe48cb18a32563e8658c12cc4dccf05ba6e13a5f8830d54acbf9232c653a16067a6e878ab13e2144692d2562b49ca322b228253cac8ad28c8c94921a1ac418350fc3b8753044556d10a61c304bf03ea9e4e83a92a1544645f87b2725b8570772341f4a10b70ea22c6912b2ac2be5f94116e6583e96633c4ac3a8cf2c61ec508ab2463bc4188b102234568b329ce3))))
(br 133
(k 0 0 0x0)
(br 87
(br 167
(br 113
(k 8 31 0x4bb0a9b9354a4869490954e4a08912aa0b11741824b93262c869670e228c3fa560574ad4311b4849688793e0452245088791a2eca48458d22649c89f0e25644789121c122a487111e5643504488d0ea2c4c127222c4889f13650c3888f1544a42c4bb4ec46c87a060469769b92b0b12fd2f094aca2569a8ca23611a879662142ae4c91b14623c9788d1624e85d90f48c2365f9032c623c468b324653897899246137264a48ea4d49c818ca709925d0333c26e9595d27621c1629b89d14259d1b0b14a490895a6a19e9199617648cb704f92f0c60b4a111a2dcc095928633ca088b1326381049510a2862a82d2ca302149594aaab23a8a7099122468489594bcad)
(br 103
(k 6 15 0x4bc9a96929c9bad240c65844922525630a75fc2ecaca46122b892902d94e4c8a1936236598b8a321874f4b79290ee32c9d8b32b64645d93526e9c89f)
(br 99
(k 4 5 0x15cd529c9d95314346529)
(br 148
(k 8 23 0xd516228647a2e27c9d89b14e54c9f87905997626d0f10a265872f646ca491908e56c9e88f0e64dc9f821c5343c214b32fc29c3c95a2a650c5985d8ef45c4389911e4f45394228c4ad2310f17628c2f89727e4ec3f88b23246cb382ec8b27214c428a113a478ef15a264b714322e14c8793716e58c8d99524628c8913727a4e45695d2b228ca9a5e17611e878d5091ada50cb192f22e5347d07d2923a89793b27aae9710892b44f80e94222e0a32250f2929a83e9666089b88913e1fc3e92b14659c5f8b32de21c4b95328629ccb)
(k 8 21 0x17e2863fad6539872f655cb797e17e77a7a25e4f86aa5628c27c959821de5b8c989e8fe8783a896a7ac186091917e55cbc8b721a54c9092f56c5bc43cd528623c8192f2365c45389115a9184e96645c2468b96312322e0dda5e3791708f376ad91b40d3712f54ca18919514ac1d4958be1792728c91743c58c8b9de2c617e8195d25625cab9532362329794330a25eaa88715129a554aba1e3e86a9172cc1243d8779422366a94e0e62a28190f30250d352ec4849190f12d232164b39430b74fc5392b2c4cb)))))
(k 8 30 0x10f17512f454bd94d32a4b48c89f2b254c3aa6e434b3943022d1b2825d92d3bc304a08a315a4bc9b8ae932274b393d166958850c09515749e8b713a9a88788b3543bcd31192ba6588694111538c8da462d663895a7e07743c8c93d1514dd8709787d2544290d246484ae96b2fe4e48c9431aa4d44595b21e4fd0311251a561c4a696132a5744883e9968793d1aa5bc50967166264ac95b2d24e42cd1921a48ca18449193bc454c710f40cb5024c57490ac64b4ab89aa865d89b1aa2d45990f246ad879043d4909b254b88a4a6a33d6335e2862f831b7615650d9707323c5247924211226cb7a822b4298679260bb1f4a19a648c59a2a26e2d559067ab66a4488690f25250d1352642b2588ad286224a68b527e8c93945c3bc524ae9951de2ed2b11e32cb38c70ef38c33a879232a29b9430ef46529))
(k 7 22 0x12e3bd6b13753ca688a98e23c4ad5d2322cd0f044a1e918358ea1de0d25b93a22a999410c738c465030ef2566a8910b32824e4488a115a24c94875266274d3024d0f3047795b1aa8b85b8ae8879552728b94311523cb1266166518e318e6785a88b2664645593915a5549588718e4fca190d2ce504cb))))))))))
(br 148
(br 135
(br 87
(br 106
(br 128
(k 7 23 0x1d4bf18e5b452ab61fca28b115b1aca39571760954c46b8a324c3052326a31e3048ba5614653d3b045ac629e6b96e16e46c918de09d11ea78b1916214cb15d16345cb30990b32848c8a52b251cb389da3653c6584c91e2ce32c958bb48c27650ad228c6087d30c2ba9d985272146a789da5645d37)
(br 93
(k 5 12 0x14f254d73264ac1c4b309514c295230734c42549b8932a43789d1372328b8c3)
(br 152
(k 6 15 0x2c89a95b4f48d9264c84598e2dc65a322742c96b16e32c4388b4ec264938fa26a508a90a315d0fe5a895a6a51cb58b71868a84e849a564a84a98215b58d23)
(k 8 27 0x17eb58c30a52cc25c4c8619630c34ed4f19532c3789a96a2564d54d2ca0c35c44ad350c324c20a7a4e89394f1fc065265712568c84984ba561dc658d728e23c3f9672b6304594ac96a8aa7a1a44794f0de1543e8290822145294522a16623cef13d1c46088a19d1635ccad98f2748a91961435ca792a1325483329e8a912a53d530592d424c9eac6bc827465d4f09358d3d0fa3bc9a91946c2644993d23653c7791616a26ab583e8b5182c284c9522f28a88b0ae1d53706b8b30d74dc930ae1fc1496728a2d41e42aaf2284a7aba26e53cce97b27e574ab8a79de604a391928a49d1704287f1de4e8958f2284608a9116254ae94548c2563054f1261ac378cb08208229e95aba1965089596a27a938a2a2e08f2765189322e9b8a793b256254a989346424628c8c80e8a91ed4f5e4b1))))
(br 52
(br 97
(k 8 26 0xfeb388b12e1626580189d09d48c9d88523c11e38c99256178658a516c23cc10794c41647d274ac9192c61ec988cb0ca3bc808bb13e22c4992511e4ec6087d14a3884e90e24a2d47189d202294a113d26293855ce30a51c48a92b0a121c328509de2fc454b50b614265824d6309753c959152c44ac53c8f03285923ccb0435944f93a13223c65898a3648c21ce3116b389292b2d223c659a92024c47d4d423650850aa622c4292b1c61c623ca50cb2d423c4297ea485f88514a5142084552561419501101196388638d649c59d5313d4ec275490438e295838c8f3bc0e2a99491f416280841292ae84ac2746724e51cb197e32c6087d4c445)
(br 113
(k 7 19 0xaba8a5649b9492ca22c9e8a49311452a56d16230a93851d450e26bc9b93d19e2ecceb0e08a4c49e85b0e221c9b87724e3285ac35932594a48651964d4cd11e0b38ca4c92b13e54c54c7d0b60de33454c7d21c55cb10d2ada9ba9e2da5249a87104c96a668a911e2d22a4939963045d94216a1125289311e30439065ad68a8478ab88753c4ac4ad7129255d4516a25e625311314dc4dc5c55745525)
(br 145
(k 6 19 0x31cb392b04b2841bcbb1822563586599a19c4ad1713d1965fc3b9390d6808a792b13a31c808fa13f53d590b515d35ea78c712b6753b1450d6a989299e2b65149b24e1762ba808cf4c41f4c296d22e4549593d262274ef)
(br 73
(k 7 22 0x4d8c126a494438971532fc991de51ca481ac67912254439470be49435c5322c5b49289f1624fca497f176958928b206baba404a52563a4a39492b2214928c11f417e304e90be22c779475148d854c7d3344acb509b15b2fc609931de60c9599b01219e5a87d4c418e5a88b10a3045889d0e23bc5d98726e33c6688909535c92a7a12556c398bb17e174bf91b15b58c8f0cf15b35d17)
(br 57
(k 8 22 0x6b996294678b72b24dc33c5291522c15cb10b509b33d2f1735144bd27074a9e16ea285487b35c508ef54c49c6b88712a28a678a113f32c114938fe2b6c1ad629e2a69b91b1ae5d89f0cf26226c22ce914223c1dcbb1de9d8508cf14a2a48098e0cb53c4a8a90a5274808b10bf5149d89f1769588935c9c93b24a0cf2553726a1365487f25616ac194f20223c33ca508928433c9d1623bc990adac653c4293518e306ab9390bf5145252717656453d1b45c2d456d3727627c428952a6144018871531fc2d95908a2ec45c339591ae2985291733c2c50133432c154cf1532244a88713e2146f)
(k 7 24 0x56c625011961625a82c4b510e5b4454994ec2fc9d1473062ba9e8872cea789bb4e2021ad1b26c3e81d8aa5944295928a334224c132a116248ef1522643c85b10e1764e84e97e4555308b0bb2247789b32a49c305150d75fc4e93132e51c1acbf20260c658b15ac14213295ac617e5d8659832746051b2ae45456d311ae9287f035d37152a985755326c54d1b1535248b9011533a4929450b532c4bd310a559ccf))))))
(br 76
(br 154
(k 7 22 0x2a6ceac65f8b514531c669391ae2749b8aba4a3020f5730e22d655c54ca353d2b14f2c66456515329eac82dd4f2ca77856438aa69e89ba4e15166c3b96924a5ac2e9a72f633c9f98326e49ca389f4c4142718a2a621c6a788b9de28c38c7724e26c2848098316a5989899e918779372ba2c4644cd28a2a43e99d14251c4dd010d75ac60d4f07d45430c60a629d85c52516e3bc13a618e34c51b)
(br 34
(br 84
(k 6 15 0x23cbf3227182d1ae05a2fd3d145564778c109d162a785f8a519e2744fa0217e53d2b13d4ec33c3d8bf4c438cad0b289315a4ace31ae27cc7)
(br 66
(k 2 1 0xc787d)
(br 214
(k 6 15 0x254669591d55d1124042d46523619a718329d22ca7792b22a22a9892518f1f41f4668ac96a4c48a889137262b689d92759581)
(br 224
(k 7 19 0x494b193716a6445956d12a31cd598f1de0e95753b016aca9e826a4e3042ca575572da4accd05a9861ecad94735663c1352f0b26253107526280831c588fa33c608cd27a1645689889319a2c47196a2768a939031494b286513a0a8e28752760eab286512b454a694726e3045a89294a18638aaeada28a9389196d4c581)
(k 8 23 0xea2d492aba0ce594a522a1869887d24e35c4dd3b06b96a26835d991644f50115d12a4dca792b1d24e49d8b52c4664b2b561652fc9d0a51a94ec4a93d2da6784a83a86b96a51498ab64942b43d095294cd16d30433ca280c55d089144574bf18e164c49c619e59826a4e1669d82b48917e46c495bb0cf2cc4e93135c2fd0105f92a958929de3058f04f8ee1534ec3f9ae1648080d8978629884aa9e18e9586691e2ba618669253bc2ba678952cc608bd94f2fc35c9715d45c1666789312a2743f94704d27a6542589538c4ec6309f5a43703f99e16a5f83398616a3889b94a3046b312b981c45747d6548a9010b24c4c487b095262574c48b12b2454b50ad2ba6184d27205294525e0f55d1f4c485d49454d650ca2741504c52b13156cb524a51430c3113112449c7d1014ec2b4d716d33c624b294a1126086b8b2aba2b4cd1251625951b0a528e1fc668c30c32fc574ef0711f4c58b30c73a46791554d81)))))
(br 74
(k 7 24 0x29e9589e94f2562dc919af0335759512b14f54c599d2162515b50152bac18978ca05baae198b127ad289e93e2bad68608cd0b249c328ea2f2564aea2a246988d72762b45f8e328e49d5302a5e4da819a8a61c3f852a9e29e9e93125613e8aada2621089892b27629435d2f5f4515170a514554c66a7219e564668b110a224b5)
(br 90
(k 6 19 0xb25c49d8ad8d6112638931d22fc5993107f4545b89d0b333c1c463889276274678a14bc07a4493b17e4547489d0ba588c10338971165f8b310e214508a330c938164988710711eccf15d224d7)
(k 8 30 0xcd0fa2fa03333c358189262241e4cd0b3066248a98fa5293d574428ab8420b284a9293e0a524cb294f0b21fc6089f0592842153d0a5274294cf0a15748c9015c42744483c99e1743893109a19e3e85915a084508c73a40b63343c8c1186284b495d03a275712ca58859455d7129a4f44e93b24e564b6839095ad0bf2e24ec778e324623c4484d2562cc4f93116e31c6188515a3051508515a0f21c4a522a404588c108522a6788aa622747b024aba1e4129ad3324544f88913a1f42e8851823289d9452463389b29a2144596510e4f49b819a4e718a2a0224c2c92b1de2cc1094f07d1ec0cca50b68a98fa4c4d78b333c809ae1664e83d9530e34544e97e04a5883d87d2764783d95a12612633ce331c35cb72a40f22b43e93b2024f44faba4c4508074bf5c45b8b10b28b24e8619272628a84918209daba1887d2324c4cd0a521475)))))
(br 88
(br 102
(k 6 19 0x27a478ef2324dc5189f0de2244989b0aa4ac5087d044a7a174c889b8b225c9d893232114b524e25616a1d4ac9692e224d3d4d44ac5289b2324f444825514224228b50fa1749e8591714d4515390892dd25)
(br 116
(k 6 20 0x294b51dc4a9670b617c3d87f27a61c12c6322c9384ec5b89f1263987b1823bd5309a08b2545d13a0fe508498de45c2a6a28aba7649c4a9871263047d0511822749c8b7142294a3)
(k 8 29 0x24a2297e1121f44b8a14ac174c108f254518958c11bc28d1927a12a61d5728e4dc7183f0c623c518fa1e42a63e97e5941763e94a25c8ba9e07d53c5191927aac8528a98e31761ac8bb0645854cc12d43053b0c3aae2d4ac867146254cf1231466582554f22e4048c8a324a294b705f92b1f4c315d11e464464c30f626e59c528808ee11ea38cb0571ec4b9170a52dc32c5d94230659c3b95712e2dc23ca116945d951955e54f0592762464d4b395353cad9195647513727a15248c7b2ae45c6193b1429385289506e1d48b8b519e27a938479864ed39024aab91e28d4f276254379170cb19c2ae6189b2dc3d8cf13d3069393a05f83b9763e8ae92a24a2ca8a1d44649b19e32c5b89d16a0fa618ad91e49c2d424d5d4dd15)))
(br 97
(k 7 24 0x4d47782d8a138c214cb12e10e22cbf04594a2885f88a12521c428e21532fc4388b10a3f8389760d68a83892632a49cb891b2ca53d790754d471979142a985128a214339012325c49894909d28c4d4cb0bf1648a8fa0a1294cd1150f26085647122e17c2486517e2944b9191461ec228ad11621c8a8c11265a89d8970809c6508650fa17e4e8a30a20ca2fc5188522a1f4590752b48c88c9de2629e85099633422cc123c24c46d1724e38cb3)
(br 58
(k 8 32 0x262112146528e31265a8a791e1ae49c3587145c2245913a1171ec5d9420918f63b88f12e274398388c6164978931463e88b9252ba2d4608508b22142105718237832823c89189294658bf12e2147b32a56471887126164108478e24c48b0a10771f57115d1174bc4592a1822a66b8e313a2fc9586ba4a24c22d632761bc2dd311963c86396927655c9ca9e1dca50aa594b195927a5e4988850b21e43789b16e2b438ccb22a27422cc107d14214433a4a13753d270491c65a93e1ae14a27c8b05daa6594ac87f13623c428950de32caba9e45c938225192d44ed390794c44e8660aa2d49884496b22e5e4ac89f2ca1265a925262608cb10a4e43c85f93a2283b8510a3164145532e25749d9590a50472d54f0c627cca8c111e0dc2284f92a4c416a26c7b1f4cd)
(br 102
(k 5 11 0x1e47719e225170a2624a993113e2a638c5d8cf16a23c24c890ce92895)
(k 8 33 0x1c62b68ba8a22e3897e1442ec4b8a993a1763d85153c0bf54c3396d11e58c731c61ec499231ae44891ab24c49393b12a1521dc3d93108935c8b1471674949f117284284112a293716635cac97113a10a7189518515224cc79512ae0f6a282fae246c2254927608a288952ec26ea78e32ce6443f9251c450835a6aa992722e3e80d639893224b506b8a292528e25cbb2cea99011c623cd089d17345c9c8b526249d2f14626e35c26e448630d64647d202202b28bf0d70cc3392f0892d40a6674399232247b0d72544bc8f07d112388719521c69884498106b1ed2522e2761124944591735c988b524cc718b12535c9a9370d728cac93b0d75744292716a1ae464712022da9889289ba620ccb291924e5988c8e32545746b9251dc4ec4642548935c4f8b33a4166ada2e6785d8a90f2644d29491761fc0e82706263cb195954c3b91b2b618c4e8e925e4044a92535c4f8ef26245c5092311e31cb7))))))))
(br 107
(br 59
(br 106
(k 7 22 0x1530c12de2765a94616a6386b06f2543048f14a25c1cd570b72aebc85b9965b899146654a29590821945286d0fa1c43c8951de4c55d101099274bf0bc87d29e4c8b710e574b30a3454274464a50da5c4478950fa304cf9852ec574264bf24c2dd17)
(br 178
(k 8 26 0x11411444830889334328bb1163042ea7a0ca514e90c10d42246d0e21e41763284096a26c25ccf09a17436a32132508204b52742084bd4903a14c8ba662d41ec672da4088b8b55741843307b24c2ec3bc8c90223c668c711424c8b1170f22e8ae932194614711170c2b3877942332ad9572942749ea6a1d216a8ca2a1171462cca54043344984993207916e4e44b87b274508c7176529154942b29d97126a5e4ae9571321c419c8917e27a4988b06f1045088c94a182808a7a2e093295250564b71763042b4b52024084099a14a4488b0b99163d9250c218e50a923a85a8a996313a2843f9950bf1cc22cbb4f44d86514a2a6778a988b1bc8b82943f8791361749a8cd12e22460845524658654cc5b4748712c626c58d3333c2649992610216e1c45d94a194368b18ea21c4ca320b53a49a92f12655cad8b99de8a84c8a540416e4e9350ea304668a504ea9e9988330264c4995349469)
(br 101
(k 3 5 0x7b274b715a2cc51933)
(br 151
(k 6 17 0x31d632c6398ae906b992b13d28c4c49e94227ab896a2baa28ce8fa2768c9852022e69988d89d2f254d4905649d25646d4914924d170c115b4c525)
(br 139
(k 5 17 0x2ec7b06333c4e96d2562fc228ad0ea2cd89176a48b19265645254517315c9c933)
(br 169
(k 8 25 0x8114a3e88308322d4f142116348730810a493a534b71761cc678b34cc2026089d19e2fc99149051a921d4329592724d49e93b5fc9329222cbb18e3343a8bf13a2929a8ad132292509952d257c9398b0b7a922846689915d1d4564c10aa292a285da36a788dae61329e8a60acb0ea489916e33c5246f27263c53c8b1ec2657915d55c3042258708930a55c5bd63116112b6a7a2564e84eab227a274b1927302614a7b2a292bc8a4a661492251916307346c205492ce1c49999e0695249d9390bb4ac999193a467c53d6d13a5c4dd95d149604ac9670fe56cc79732964e44653b12b654524cf294b518f09319eb196719a6544c9350cf126a88a11492ecbc9392ba5a525)
(k 7 16 0x1632baa58c48aea96149624aea560cf236cdb2a3d8b1867b36b9828d4b5e41ecb1b7e15b2d5270b196a9d82ec0de4e966256319013465cc39b362dc3fa9e29251a9e49cae92b07b58cbc87311668c2cc932e64ed5f0cb94649cb383db1e2b933)))))))
(br 101
(br 74
(k 3 6 0x1ec678b51461a499875)
(br 106
(k 6 21 0xb30969a98f0ae18c3286f0ea3891511e1265184e87f11625c792ba46430c3787b40410c890ba1330f6a795b0c64544195d2324dc599312dc2d45188a142638b89310e20de3493d2ce1146395d16a4aca9)
(k 8 26 0x2b4c305695f4ac9293d0290c4b520432861a6a4545aab22da9e9150ca1843d97126a57d650518810e44788b2925b43e9820ea7481d4c31e49d08f18c26c4b88331222c4787d13a4486f030c4c4ad159594811664e9452ba4d4b709baca668448ba0f61464944487935222c654b50811f4b69652741ec7f0ba514a108928a5481ec60a6a2a4b28514042044f48c88b0ca0ea2844595a618570f222425c7b19b038abe61965106224c104533420422b5e31c1943d87d2cc654a90a91743792607b2d42b8b731226c9299e04d8e61ac5096a1f43787909b9252dd3309b20c4789992e1424ccc108f18225c418652561fc4083a87d2d42747913b1ac2845b08a1c48c9861742750100f2a41cc4489726620c1cc9b33c1ecc70c11864cc930a133469)))
(br 80
(br 202
(k 8 29 0x2f0a62760d2b2a7a25ecb96705327a9885bc9a93f2ba9e94f55c0692d45ba7aad8a7a6629416a4e84b8ea31c9b09d93365c4389711623ca99851465cc9b8933bc254e909d09d5945294518e9284c84096a294ad0750ab90226c1d53522e4944a8a9274528619669586a83d166304548e96042d49294522e49c95859a9e6047f0b333429a4c4c315d4bccd89d15d14a568b39574942a48b91616a4944eaca152275731573025cc6909290224a49a7a14f1a4c108b22e266a78ba5d89d8f258d4f29a574c294518e6042a8812b6254c381d27e22c4b80c54f27a614c133a63c3055713d2cc3049b08b59425ca51523345cca795d30e55c978c12ed01)
(br 33
(br 157
(k 7 20 0x498bb2b66b44f4b511213d29e9a98154c4d56914f4cc408ce9315745758d03494a2656d06925430d4509baba9789b9356d41630c6b795d1164bd3d082334d19332b6294a28e91deb285a8594931d43b13511224c998952ba6a84b8811824dc7489b17616e5292f19a2cd01)
(k 8 22 0x2e2635a32964ccc68e95bc9e9672f214aae9170bb2e2294bca4a4bc52d271ad5b416652a8a17652c928a32666b4b182d11214a9a852a4e14aa292f614304274b71fc0c2224a50ea80821d452fe5b45993d2c628c930b52c656c3f8891313049389525e54cb689e9531124ac599aa2b44054524a112498a50c312b68ca79831121ccad8832a65daae1a49e96a1342e87f1260141a90115a2669a85d94a26aa28499d21aa12e529de27a0825d99726656c295011de0f6a287f1261865b49d1d2a4825eb196a0eca28932026684d83493a9385d8ea14a92aca2c61121a4999634d42251b02a1741123aaca0ea4984c475256174668551364f4999630931a52528a0f64a84987b1864c8a99312ca614a2a022c615a4b94a16a12a4b8731de2cc6193135453c6382a853224519160951aa29e4cc9ea02608cd1fd81))
(k 8 27 0x6186a8b69a50b4c496a5344d8410ea2b43684ea4a1f46698114a254809450ae23c438b70da08c97879274ad8890b710e398638ea2b422e5a9760ea3f86a9814cc0b41a5652042ec9518149430ca516f16eb184f4b516e2b45d89d9864949992b24e3183f8bb2cc204668bb26249c9e83e8309121c44dc692c62ccb50c345c30c56c8b4044d49d13525415c20c4b93a24ca985b8fe3aead92b35422ea798126a58cd18934940f6bc1122de5a85a9aa20c498b300f30c999276bc9904d48b2ec60898a7a634a697925e2a4b68b48fa5141125b89309312a31a449824ac3a9aa16e40849a4a1824c822c3d9765286099a117354b30a31062cc4bc532d45d)))
(br 73
(br 202
(k 7 22 0xc34ac146b589a97109d204c36442a5192b62da9989e9164dc31c5f8b317464c9d963256c785f8e62c61ccc3aba45c52c4a9451531175352b1de4dc9a89bada08b64439a7a2563229fa621861753b1a35746449a93b29a60c7496d19e4dc8ca66b98bf95b26292861294ab93b13614a598e91862ec608c293a14a3a8811460a54dcad1373342ba8ca8a2327784e8cd1662a460a7a2325b5150810d21045291614a2a4c086949565)
(k 8 27 0x7919126e4e8c72945d8551161f429557059a66548950bb22464467a760bf264690a51329c8cd0449aa6084c95a16510e52a4a2ca274105250fa4bc4487b125334614950aa4082393d19e2b4a4a6213a1c49d292204929453021f411cbb1461665289b116618950bb33c274a497e1a42ec890239863544097931c2b4cd14924a2cc4a8450d2354ad899276292999821322b49289d2b29c8204c10ca3460e25998656c928a99061664d84594a1a430cd50a295a12e5297e102334cf0bf31c29661976b28274b3132186574a519e8b8860812ec3487f11631c4b8791122646a8e62d64dc5484593346454cb895b1debc8bcaae182a48a9a7a1323a8550d212a2cd1708133c928cd0b32562c6b98430fe55c9d9331de1543d8cd0c21f46a89711652825d490fe22cbf0b312b2a45f93d24a112529761764949993d4c45d))
(br 52
(k 8 21 0x2644a88705b1760b64590606093f2624196a0c65d85aa664049b92e4ac2985485d23c26a1b4408790891d4b719e4d84d84dd870e24acbb0bb25c4794a08f4cc5955b2c64c44c89719e5ac9593d10e2d49d04a96a1e4a79330b654c4dc97176304cd0c109d26c2d8450b22043887d17325c25d2b16a5741f45a97620c4c515071464c311927a2ecc70529160672942989996e1864793a11e1e4ad86b22a2246092e176318218e609b2dccf13325410c830998952dd6316331c11e4e84e9122546188b0e621c1d254c9d2dcbf08314a20c9514a46429b5e13a3384a87494a5b8c119308b54c418730963a49b0b735e8a82192e2a626c418fe0892dc4a8970c16bd3304b91249498937096678998c17241a90fa3522693a1142f835106609865a84a83392e404928bb0a64cc478c13341f43395217e08a4dcbb22a19e4a98f10e17eb184790626c3c8c71821768082eca522423ccd17549)
(k 6 14 0x1822ec528b71aa999890c10bb3547d0a79466384590e0d52dc8316614f29456818a2a13a5b8b30a23549c98612f204618de0b34cccf))))))
(br 102
(br 96
(k 7 22 0x935e45152513b0ee24c5b8971365c44c8b123c5143508127a264a492a1763e830d8b1320d42394624a11ec5862c750d6a4a6a07d2ae2549a8ad5256703e9021ec4f8a296224cca844a6a1a4ce97108f2541d57932c08a5d8b113624c9d8252e20d42a8a28da2541c9352cc114929ad29a4d44a85d2762653116309aa9e23cd490153c4498f1966a480b3e6749385d2764f4c696509a34979262514b684f92a534a1)
(br 152
(k 7 16 0x9784b99e5a87f0b514a9f826d0b25e5b86598e1965685bca530c4bd3b0b516e30c9787f1422b5250a125e5d850a96d7a7e32cbdaba5a4ac93d29a2c6a285d2921328d82d4991d4930c30cf12f1dc938929796ad450ba2dc6593b0ea3c858cc319942cc091b0ee2545b8bb27632d35)
(br 141
(k 7 24 0x38a12553ca553c9989910a2c4ab8cb30262c9784c8b13822dcc595d0ce24d3d1c91c661925594594428cb25e24db516d196ca8b294f4ec4949da321962ec9505354f25d2b03394a0b6408a312625c509660b228462d2b0fa21c359251664ecb50808871762dc9dada679351a912a594bc87d1322849d91938629411eb2a0216e4391703c88123cb312533c33d8f0b71662b5492562d563)
(br 177
(br 149
(k 6 15 0x15a508b531c9d95f31e1ec30ccb0772c4c58b307329e2646184f55c27ca49572164384bc8596b2de4f94910e56c9d89319c4bd17)
(k 8 26 0x2dc22e5b96239865a461961ccc30b720c1ec871c625426cb507716e21cb317907d2841f44646b1cca39492de1964493e13e659494941dcb522e264198a509f1cc4183196e48c2dcc32761c645cb310e3384dcb72e230c408b32141323982393e30c5988512513e1d442895292294a98f20ce5a88724c19c5888904726c4a87d0b12cc4c83392609e5089b8a121c4bd3b10c2b42249f1262144a83094a1d44387d13238c618b60935e4b38c310626c5983a88912623ccb09f2144c93b142518438670a153c35a1614a62c4186918653c6586f0a50de32c448a127616c9982b4791624bd4512a4787d146808428598ee0b5214e32164bc2cc9f1261a444871af21664d8448fa0770ceab8e30f240451962678284978812d48b8a509b4948091915b23c54d490811f438d6729e16a658a31792dc2d4718d220227a4289330c264498b50ba1a4528f64ecc7))
(br 159
(k 8 22 0x19614a4c99104996a16a174a1099654448a1266e387d2145943e8d218f574a5081126ac8b9a2eb69350cb1264cc24ca55144cc59517404534658b346422e598ad49428e3bc6190116a5ec4faae1668b89eb5e27acc827a6e46419d2b19e5884d8c311e3bc8c8b120225e8b9252dc28e1848b89519e62cc4ada4f43a95b2f21f41c6d28752f262cb524a52d4907f19616a5649710a5242848f1de31c438ac8a12b45e4b70cb1442045886935e62d010b145c214185492942dc2c49711e52471966a782292b0b11865988729e35e2c4b52ca4d53b)
(k 8 27 0x322674da94a2cc5b8750a12549a8c315d5244d52b2324942b49316623ca39232a649c9d96b29e285ab0a112621933056af623c929450fa1b49d9330792cc2949f13c2c43388f1a42c44a99e15ac9819c5990b1dcb71330672cc218b707753c7f04dc809195ecc99ab08623ca48f2674c78951491fcc086d24a2a8718932d413c3f88716e30c1fd5316a32653c508552b6604d78b54ac1fd230674ed5717616224ca361c2dc2cc6759492973276e183399e2cab38690ad2243e84494223c3689516a1fcab9db18e08615a3c86b22e5e44487d13210b19cad96e4ec6783391e2569285b98e53c509336ac4945504f2e22cca4af664c5190a26a494cb))))))
(br 97
(br 101
(k 8 28 0x2d438c971d4ac9272ca6142286b22a5143e8491312d42d4291366082ae1ecae92e3887928a3f89396a59c2c93310223c3c92e12eb285507d4043291528a2142844987f28a929631a413a6093e02f2d4328532cc4945113d2621425a9aa2622cc4289f4642324091530a164ce8a128a5685a82624f93a46cb1a6a674ae8498791f4809452e22148c94924a2b4bf051ca79674d42c9852744f4b522a5143788123249c568a32c411b53c752c60f43588517e1945991524a27c45822a4b84f91e2143f8d222c40450927262358b30651641cc3f8bf166298cb9aa09c9d0d48a162cd79790a10f4938b30fe6741a4aca026048a96213a5691928a5b82d4ca885aae534c291913e4b94524a58c24cb322a1662d4d510a1825684b97e26255c4d92522a24c3c89f28a3f83a829902059284b38d22625f8a307958c9d09d2c52b)
(br 80
(br 119
(k 5 20 0x14915a5b44c8d52dc378b11022646a8731462b4c096d0be5142dcbb53c49843a5621424cc29c62943049f)
(br 113
(k 7 19 0x2feb385aa8e14c514c127a2b425c6094552454c99aca4bcc384b87d10a4f4978ad0f2076608b355c51cab97626a43808ecb92e4982aac627a5245692f10221459c95949294604b513516a4bd8513d5940fa404532c62d61da9e6382a8298d25b497860a8a4c4588de18128a0c2528b11768089e9262148f0c70fa61527)
(k 8 26 0x478a51842025b8ea16e5a95724e29a15705e3a88b42c3044aca509b1d50109b1622092e1356045194510a5cc5294951c31c1d48f2ec24e5b8d211e2a97308b8d2a48412561e4b687d53c428959062049793a13651c1b84792b0e22145718e928178349010ea4d88310a22c6389da56266938479aa10c6f0b10ea294ad05d9825e4958418e22565a88527611e4e9270b628e5192514c55c14613c8f02793a4da9e2c6b388b023d011d4c709d20431cad1324380a34ac7542ca383a86394a355010615142ec6aada4943d8b117c2745b85b962598638bb16a16c4b843116494938b327c2fe18232a4198e18e4c87b4ac25c5f22e28c5697b28e23c93026c4088590e24cc71324cc3da5655c58d1710a51c5b85b1762c44589d11e49c6b)))
(br 73
(k 7 19 0x16612b2fe9893a2d4a992f2fcb19390c112e4f95955c40471b0e1c6478d1856982a385152b45c2f24cc9f92e5fc4c48f2be0ae98a965241b96d2a625d470c15142d5872c62568b8bb5cc2147188f2f220c2569896a638bf847ac622eb994518e10d6508317613e5991b0a60ce4d8ad2f651c479574ec518a48a985da762b92525661c33917166214a288718728cef)
(k 8 35 0x49cb3102454c287b10e4949d20242c4589996306a15c8588126c3f81f4ef16627ca509d1de959792ce00b23f89f22a4944d9024acb89661ac4192f1321a49d0a7a4a12e9593907a26453d710ea464a52142568088522a6384d9461de3045b97609287f13e2653526c3588523217c42c3f9634545d9652f22ccb50b324e588589310b702f2dc428a50e2534570e668daf10e1b48598b0fe31c5d94727e204ae99d2f228c8c9173326154f24a14f26a1651949a9152ec4f9825143e88094a16e1f84f8f2182268a35242023483054f1aa264268b12756709d2cc8f08f03e96a428992f22cc608ef1761342d8871627182147198e2d45d8c1162264214ef2b4052a921a4b28592323c83e9322d4ac83889738c36945214988bfa020d2c08594478d216cce9791660b4209450fa2949890142c5144d0b51325e4209450fa4c48b15a2c4bf))))
(br 82
(br 157
(k 7 18 0xb129e16e2c49b15ab189b0776bc589912325a9573060a496a5fc5b8994dc2d51915a5981f4cf13731c548ad0b72ec26d1923660c8b0b320c20d6b05a88b292176b29631329b96b28a26ce914f4041aa5ba662ca224418931522c43387927e2b45989b10e21448c4d92714263c4391677821c9797655c4e9632fa2b45985455d0a62a4b186713a5f44492f2d4a2a5614f31c418ef2662cca48a31261f48f)
(br 147
(k 7 22 0x28e5a94f28aa490b2d60692d56514913361cad96b2ca4e49d2fc12e224bf2d63bc4089518455c991633061128c8b32468b82fe5fa6620cab96b29e594599172325b833b1e0bf1d24c4b5917132339532ca3bca78e30aac08a494616e458ad1622ce638ab9aa1aa38ca1)
(br 162
(k 8 26 0x14912e2656716716749424c992465745ac4c9426385d8a14cc22ca30ef51c20d170bb3542da4d8d517e28cb705daa2748544bb2c45980e95244992e5f8b333c1324b8928ee1764991710aab80d633c852629f85f9671012cc4793117445cc728e16e6a8b11765485b5491262846390b04397659c6aa56232678498ca099acaa7b0611628ce908717664c4998b1d22843b8a4886abb0e4ac92919266614a489f1022248505210c4994f28e2929884291e07d2a449ae61dc568a11163542dc1ed313062a4c71623a563)
(k 8 23 0xca9262b2a485da9a32a5982754953c978a7b6a1c615224c8d97e22c518459762365996310e32ab3aba2e629ea3afa126568a499516a6384f8990c724c2d45d88b1a42fc4518d0bf4bc3d8b32ae4dcca99d2745fc49952126b485f4b199d166a495d33d2507709d1a4858b5116116548a30438e222cbb08597e5989299e9a81de38c7d18e154bb10e2b44ac9313540497838a7e16ab184ba361e424c9911e2cca129e564a69b32ae69c3085b2be51c3d92f2d62a451833d7314658d255244f8a10bf2cc778ab9765b82d49313a16a5089516628c548499761014fca399913a534a88775b4d5))))
(br 93
(k 0 0 0x0)
(br 77
(br 147
(k 7 27 0x1491422d4ca9650f259cb587d1a45086d1314d477855c6938c1a5170a26084092a16a42831d491421444e97b16a214449520d62849904c9825184095a13a598525370fa55c4187f28a4d44a9191de2a49e931166454bf04a9232d645d5710226a9d8a92c42fc2648522e4f4cf0284beb4a205493321f43f8771c628c9a89515a4549d8b11d407e3a8b18952dc298a315222c408cf13327c9d899a462664d56b0e30b558d3d07d2ce3a4b108b464cb)
(k 8 35 0x4cc2544e9960d24f95709f18e508a499b494978928fa26a1fc8a90112a1bc4e82d0a22b4a9034a4a55c9e8ef24c32a348e911625c4e87f2ce18e509570de21c284b71825a8638a11731426244386b0fe2a4b50e327c304a30e222c569320991422d44a98228c3a88125e24c5d2c6ad9451de4ac1a87513e1c44389512611c9a84d0c123c548ad14625cab83ea6e13a2c45a92f13e3b84996b26424c852ba10a35e27c498b10ea5a94209f1f44dc58cb722c638930c48d24dc3e8970de5a99624616254c91ab65ccabb1618212e2dc588732d4778d60d22b64bcc718932c31dad29e98853cb72023bc65a669d8498988ee2d4b30cb18e28c4284316e154a887708b0a34c49d22e6785a8858ea66c1eca906927c1cd2f06096a4983f9322ccbf))
(k 6 17 0x1797ea989b8d62a6c18a3014cbf54c51a161fc28e609de17e638b31570d27181aa608a59c62054f13a2b4bc96314b31ca122e1422ccaba460d26781f5370a13bc8cad60774dd3b))))))))
(br 133
(br 139
(br 150
(k 5 19 0xad89d1a66949a8d52b2514548c116633ccd8568e61745da9259475971)
(br 128
(k 8 24 0x538509aa1166388d94e618a2a5614e18e2785f58c5249d29430c870de4fc30c5395a2b65149f9632fe2546a9622a429e6196e0a72821c44589d3562b4caa9e58cb78c7126564d3041942274588ad2b224cc107f2cc9b859ca514f2549b9590698a755c55d435146082e9662dccd0b706514314e508771362ccc30b624c9b91e025c7915a61a925f85b8c7040a8a2cca512a654c28d517e4285286388355ca48bb0fa34c5899e18325ca493f29626a69c4493a29214e61d452ec25c730a717ebf95b0c326c4984b91b0bf4fcb326e176998978aba9e9585d94f50c26c26cc32fe5cc55d2b1632fc5393731c12ab18c72e64fccf0a1902664b291b1166b4a79371261b45d8a70815c4348458b126e21c618ad18e534a1334f5)
(k 8 25 0x2dc112418b711625c8d9762d46685d96610630cc99730fa2d4668b32be1ac730fe26c999ea14e4983d5371265cc4d84098658c698c15246385a51b266484668c714e2b4b197f50c31ca193712e3ad5b14f49c0bfa865692f06905225cbb58c712ec58d3512e6acca94d2f64fd1b3520de23c4bace1dc152b1a921432ec61a6614f16641a4e15aad8a78fe2869b8a198e7a89b2fc49c698938c358ce90538a4a8a2ce514f54bc4387aabe136b68b6afe0538c10b334ca29432fed9aae58d4f14529e14eb18be09b25c6f0b18c73d51517e0be2de3f86f182515334ac3d417e2d5430e64dc598b714a334548812eccf)))
(br 103
(k 8 27 0x44a7a4dc3b85149f87d2864dccc89508b2a49091b13f2cca526a0fc98a02132b88699621342dca182cca5404438b120c4dcbb0cd10a176292404918850bf2929f943514c68cd29431c871014dc55c8091b2662fc4e8a9176163574a55fc2d5710a52c46909f95b0d655c5d8b30ee5cd014b41664cc4d88f0b634c1dcbf27c27d2f2962625b85b9622669b8b18a728c2fc9704dac66388f59cb10de28c328cd16a54c2e87d53c4558b14b5e458ca50954c4369350a35c423d491062ccbb14f09720c43a8613e1669f9232665cc438b197e50c6705f0c72dc29cb11430faa7863aae12e378bf09b9625d8d30a087b2c629cab87f146588bb334388589320fe59a027a84f8a3236514549372c665814e5a8bf20cb3871aca55c9685b99616a3341f589236588a91d231d27)
(br 99
(br 147
(k 6 12 0x2fe2fc9b8b386adda7a2dc752821444dc992621372045b5493d41acbf28a1325fca09632b628461945294ad)
(br 151
(br 117
(k 3 5 0x4045f85f9364c49b89f)
(k 8 23 0x26250c9588f17e4dcce87d01cd5d4c4ab9412864848aae625658c988d31462dc608bf286286b285b95a505451a528a5c44c52b524968b18a596314d4c49e94e1c4204a908935412ca10a60a958cbf09b2dc2b4733d438ca727e5444996b0e6304ab95b1322dd630a74aca18bf26e524ae8de2c606b3d43b87b0e61026694938c3184ac6724c204ad0a49c6bc87aa86157334751825a827e674c2b2a61c519712925e4a18a5a027a855c99334478a69632b650cb58fa4b44f5451315755905fac629c9b97613d55cbc8b98b994a2d4bc97f19a594a10d54b4a58b992d2fea186a957126ac8b990122a2e2b2ab60a10cd2b53d28642855d45674204305012864ad49058ca55cc9f8539a63344c9511822926a8ae96a4f48aa6215a2fe504c692d2c66dc4ac7f14561c81098a565e4ab88a2562b4591311b44ad710a14f44ad4312d0568da5ed6330e2c6958218ce8081d4ad334284d53d4c3))
(br 117
(k 6 16 0x9b94250cb98bb2d61ac618b51ea27e57c7a8932fe30cad94e182b89630a51dc29c6997e0bb1a61ac9fa6e5c4ad9732c6ab89f)
(br 93
(k 3 3 0x33e5445392d)
(br 159
(k 8 25 0xb382fd6328a1f4cb9c60a92fd3110e1ea1025aa6e1ea6583e93714e668989821ea2c6538b50853346192d28a52828496a7a2fc990c307190223cf52ba5e43d4b199610222ca10754b458d950a495b14221cf52940eabf8a74c45c4c393d5144dc71932568a192328a34c498a50e667ca496316332c9bb3614e4f4f51aa6acbf98626c5b5492ba48c48d631822fc658af8cb1ea988538a53340c3654a713621ca08c17546ac5d0c31411a5af16328a4c87ab760a751429c4b89508e224a29ea1ac608a916b17cc9821936174d78bf61c58c2844b98648c55c9314e03738ccb17e5a830d6b26232cc9a869584b44b541292528cb01961ab3e53853ac62dc294d68955044988708b2fc5247d1632a4a19ea05094e7a9aa2ca55c4389b0a75e49887d14232ccd05b99aae8c10568e325629ca526501)
(k 6 15 0x2fecf8cf90e50c9696b2961423a95f14b40438cae8cb0ee29ca599a13e258958b51824b4a58bf159405c709f1ea296809151a656c60a6214e3d4264ad2025e4a5849a624acb79431464d85cd310a72b48f))))))
(br 149
(k 4 9 0x4c45385b36e58ccb0ee2ecc0937)
(br 95
(br 93
(k 5 14 0x294ad05226a9889722a097164b13d480849aba9b87494e5c42ca9ba5a14aa2963)
(br 128
(k 7 20 0x4dd2d2669b8d3524418b3262758528b2a5a58ca790e2ca268c28ee2924a89ba6a1d6978d52ce29e2ce9984b853d1b38c438c5aa616e698b394e11e56a7e236b1847a960992b6698e3266238a789ea3616b4d53f4c425c9e9332ccf50c112e498528f52a653c22d6b2ba0994fd31197136675332e652d4509714f46c4b53315b2c4498ad2966187a89d0c221ccb)
(k 8 29 0x6998659c152a7ae27a87d1625bc9894927c498cb13d0b73d5730ee18624d7f0979eaad8988589ea67427d6728a1f45987710ea5898aa613e7481d4588a725a58c12e989064bc4784d4fc598cb1265bc9b0d325eaf87a97f4cc1865ba362d6152a49650c31ea14e1d430c9d4c46a8b10989ea9984e966bf819cf538c1862d4a695b5fc5899615222c61a3613e152a490e14920d2d13d266134c104f941524e912e93824e46d3110e504999ea1630ee4bc308a71123391b5244b92d29426626c3d553182458b119662c5987714a24d3711b0874dc62d491123042649714f5c44bd632b629e21c9695b292718a49d22caa282a4874f430cb1025d2f3d4748872b64fc298c328a5fca50a51271d4a48cb10e4f43d4b528a2a460a625687f02664fca897112a3044496314a4557f1a62cc4b9535242dc5992f12e1acf50c31a654c7727c9697326e56ceb0bf86191654c5395a1fc7598d17f4dd43)))
(br 161
(k 0 0 0x0)
(br 75
(k 6 13 0x29c30c99a025c5011821f4618b526c2dcb313e38c6582847a91e22cbb12f66c4dc698c10fa2d4db8c33369f95f)
(br 101
(k 5 18 0xaf85f0b67aa6610c672a62626193e2d4136338a913e418a30fa15a438418e630527236404b888f)
(br 113
(k 5 18 0x1862945092d10a6199b1661f4528ab99a3d52715257c4593711e1fc8089f)
(br 89
(k 5 20 0x528f24c48da4e2645096e1f44e8831524b45a84e9863046a8bb11e24ccd971)
(k 8 31 0x1ea634cd0674dc20ceb2b61425199d1d24c44e9811524b4a482b5272a648cb99872ba504b884f1d623c1d6508b19a62b4438771aa3354f0ac83b19aa787715219cc597f13649c7591b2464cc3d5010ad19a988a79634fc3552d1d229ea494e14a334bb0a91d65744485f1a4408758b28f52759d0f52ae5645488b12ac389f0772c45058b25e5d8b28a92b44c8bf90e4fc2ec29d3f1162a4d18a32625cca99332ba4bd010eb0bb0eb1a66cc3c89e5388f15a4bc9f94a0b22622242c9ea6683bab60ad116698d62664049b10109b2b64089522a614368a92924284ccad146938699334b41d44c89512d4d48a8b524e3341424d93e6087a9311a61ac9998d24e6aa6e5b813e2b54f23c758bb09b4043c9310fe17c5187725a2629386b04299a274968d50fa2940f52749f09d34c569010d31e4588a32dc5d82ed4f1ea5fcad92327e57c49c9f284a712f0a7a5ea489b2b6404429d224cc3)))))))))))
(br 139
(br 106
(br 122
(br 147
(k 5 12 0x2249d2dca38850632bc35c5323225c3f9330992cc918b1)
(br 93
(k 7 19 0x83224538fe4dca528a4b45581cc8f0a391e5b8870d72942dc4f2a49583f9660e24b8478971665889b8d728614ca489710e2cc6185514e5785347f1623e81c4651bc22446c6196e13c53d2d14f22c1ae458b72a4254af0af11e1f4a193712e294712742ac4780770dc3984a95eb19832c48b12e2cc5384e94a15e2488718e524bf1432e253475)
(k 8 21 0x1432fd4716535c558c703e9064845894e1aec89a90bf4dc1b5192921472fc6195e1ae20c598b213a338a78a724655ca694510a25ca38b10ce31ca49192dc3a93f284b58852422ac5894b14e1ae8d850a46162998508bf2cc25c2fd350c2236538a110a164558b112a4c84844293f0c222d5b23631cb70772da504ce8a10c2634ca850ad24ea021860da2ca9a85924218501096b323a84e9062547109d07d13a5785790a2ae3894129652427455caf1665293312a202558b10ea958318a591b2dca38972560b2418991624cca19122d214e1ae2589b0c71fc1a9060b735c7316327453cb115e1065992326e4cc35d430894aca9)))
(br 147
(k 5 9 0xa7aca26cc315625c448bf0449ae2cd191434e453d57)
(br 117
(k 8 23 0xad86b2921ae0d733a5096e4b44ba662cc1a4bb0952142cc771391429184ccb717631c4ba8e4bc29c598608ee698a48c32b664ca2b8231c8a98f2bcaf97f29e0a134c1dc9d0c245444b16112d7829cc76741a6578870de5986b982186978578b32c41dc579712da274bb1710b795f2965ccb893915f51da9574754ac2646b889083214968579621629fa320a2a92998a715e25c698a798610e27460a561fc51c830b7454559390a12c435d191392ccef)
(br 107
(k 8 22 0x26a1166092b26e2cc58d3308931c1dc7906a2a453c9c8d5ab646c618b31972b63994b0ee0ee958608b5256999421420d22656d1fc4dc6392b6541dc2d44587f2845486b13a17e9991b5942665b86191b53cef0764891dc0e6b187729e20c61941322484598b5152bf9760ef22c3587f1764ad450a718928e4d49c94929a9b8774b432a548750f21f45a96b29e5fc959692860d244a328a94313229cd59950f21fc4e8a1a7e0ee3996f14346ca48b49661f4779190990f24552b11b14f50c4b0b32c6a295e0618b5594405431562dc969422cc9991b28a1943b853cc13bc5f92b2322ec61)
(br 155
(k 4 7 0x60cb1aba9199d25e5ac9c92b)
(br 164
(k 7 25 0x14a14a56cc31a953ca2ab620c6991b14e2cc4b08f14f30c1ad451452cc1f04e86926aa78b30ba21452850a8ac084e8a50d453d6d0d3a8a99861b82808a2a866445a84e8698a28c894e6186f09d2d44d8618ea508c117e959150b72ec5486391213a514ef)
(k 8 30 0x7714217629d455a4b316a2fc91915136274164b10d625e508c70be60c2aea29152ce5049a95d58d2b0ea46c26c284a2a5614c398ab99356c53cbf1392cc57d9d4044649a96b32e5045f95b604af0a929e9689586a142308514af50c31c3b8bb5fc0af53c8d9431663048c95d0da808a1afe20c96aca20230446cbf16a2dc478b35cc0af4ad450b72aea39de16e2424fca395e16706b25e509af17e1c52b2fe31c4e8979364fc47aae5e459c1dc29d1b24622c2755b4045984e8e251d4f0bc9424e4c898d10a3a8a792b2c6a185784593a7789194710111659c41ab650c7f0578a132a8098229e4059d056d4540450c5388b2965c44b8c732a5fcad91b1011321246994a2bab1a9e19c274c110ac08a2853ca54d4b68348ea2022c8a7a865743688559429d1916a2568a8bb1194b4c3)))))))
(br 88
(br 122
(br 103
(k 7 28 0x35a8655c3d87325a2dc3f85313a68cc99232ec3c8990bb3bc2d53f0ce17c404af0af29c0f49b14f0e614c7791924a19ca189d23c4dc53807d4fc812324d86929e29d010811e42c8993342c619cb50e6938809570e62ec9396f25c2744787f19a404b98ab14e26c408990f24649f96612750d33)
(br 102
(k 7 25 0xa68eb1169a94b23658cc69792da564a0895893136564a0895932b8933055d7131a595b5352564ce97925e4cc7527e4644d5370b350c2cab88ab8a1ac622cbd96f24a9a94b03a1149fad20ce2ec2d29a8ea4cc9f86a1421f44988927e58c4d9022ae4fca596323617646c9291e26c998a72b429e5d9470ad50ca09a92f2674c6a4216617c4788b35a4dc9193329646cb182c95e26c1894d24229d0109b2424d527)
(br 97
(k 7 20 0x14e26c458770a64fc3f83e95e23c274918eb0ef2bc25d2b0af0f425c8314f0752bca751c49451c830fa2bcc891907a1ccbf03096550cb18a11365a8268ef13a2d4b386713629c5996e15e2745a8970ea15e9583da420a4248578a60ea1dc1d4af3229a83596e5d84e9472da294b788b16e29c2751b29a58c53ca69852da5949794113a50caf17615e3e94b28a8088b274408931de26c3d8830ee144248550f24b4164750794845294514e114ad)
(k 8 28 0x8f24659cab8972dc1584553c2986b0b73ac3f8a52b6106a19331261f459826623c97404405710c22c6a594316346c3e80dd1b2426244986b12e26e4e9760b2a3812a4583f09216c399890d625cbb08f1e45b89908c106b189d27e51c3d8b7147464b507920211e4e86a232106b1a4e28e46c3d90117c1f451c1f56320259c690f216a4c9330b72869380f8be5497e17e1f44c8b30aa2d4ab02c6adad20eaa197e22a9189324e2d4af04795e338ad83e9064d83387502e9762ac478a150c4992310617c5b89b24e7789990129c11b12355c772bc3bc830ef14c58d7f0c22cd2b0b286b09759c1847516620c249252fc53ca09570822cc4b94527e20c4a96e16d254a50a52841dcef05512e4492709517c4c84b9211e41aca710226cad))))
(br 150
(k 6 20 0x464579c11066dc2c8a11665043a9651373ac4d8a3a4e26ecd8cf2e2186514538af11953c508cf1d6b18a38c33a49c935)
(br 87
(k 8 24 0x574618452422a4338b28b219a9a8448d34ac3588c92b3ac8a8319432d43ac4054f2744a87592611e58c698cd142a2829469152454224cd12ab68668bf2f246c9b94f12b3bc7588d986186154a70a7404498b186197e24c299571de5cc9c91e28e8c83e1d658d590fa1a66989712a2744d8509321565a8c14ac34ca704ba566183e89d116294928950d65f85d8cd186778a790159440455d2b2ca4844a895ada29a9a8ef5cc49430d2b22a3bc4d8959a619a358ea25e20259497ab619cb38952825b4b991509b5147791e1014ace90ada02ac85155b24630cb992f4645cc58d5b30e45495a6e0d648c19c919763bc8098526e4bc3d9692f61633357316e5e4b284b9863a4ac88f4e477080a9e22c7491909959cad8a29362029b89187b1d23b91b13a2eccf0b29de46527)
(k 8 26 0xc32365e4b694530e2943e88929648cb193309924a5b8951de18219c4192329658c9b12b2d44e89292b09730cd30973a42dc494202698979764fc50d3928ea78a7a5612517c95b02136b19861322dcb30fa1161de699653ac13a5da6e25626cb505d32a514529211574d44d53709f8aab682cb023acb182aa020b25a99a5083488f14a1f4b691515a514bf0975642e658c508778d22f88311e2a44e9570e62d4608bb17e2c62d29a822a8a5644044eaca3a40be228cd4645151512b2d45fc20cbf0fe3bd2530c1845f8fa0bf34c334a726c56c9584d57330c5a8bb1827592628e5148099e19a1dd27))))
(br 52
(br 97
(br 78
(k 8 31 0x59cf524a15c4583aab611e3394308f304358308a624a35cef14f4e423c3594a1ea5a851cf512e50c408ef0d619c4385094e5d84383094e21425c6701f1fc2c85728224d2b0538bb0821644283e3285d8ef1c40ea4b84bc478c2808459de4fc9c87f26c4047a92f1de4547d15b0991849c8851de132959690e22369297e15b07c5f8992bc53c7a96d2ca968a791e5085b0a125ca181913267c338791021ae3e8a507d2d41fc3e89a1ae1d84b88e55c2083f83a91e264a70a11c41ea538d62e229c30549194428a7853a024e449543082578a48b4aae1cc9c8c10e22d45785794295856c9992e1ea9f8a72c648c6993629e404a196314e25ca49570ea2bc9c92b2fc2845da5a2586b89b1434e527)
(br 138
(k 4 10 0x2924942c96a25c5788f1ea3bc538bb)
(br 128
(k 7 21 0x2bc3b8974d4a593330e46cb49851ae5b4459451363d446c55d63043484bd890b2a0975256f0bfafaa38ab9435641c541121236b484d83ba364586154f4e42bc4b82d94220d451472f6a58b6939195565332943d41ae508a70625297615e2dcd312b04d54f1d4a12d22ecc29453041ea4792f35a5ccb287d10e114604538871165647a8ea2044d87f17e3687a81eca1294cd)
(k 8 26 0x3bc7725a4acf525c284d30d6484a18509650d61f4778cd24c4944b51923c19c50a92139294e929c11e264938d31d21d26389587e3bca70e64184c8b214324cd706b98e4e4929211de1dc4788312e284749362ca18e4844c9490fe2927494a23c8507f0528f63a52b0be92510a1fd4723cb28ef1ae1cc2d85919a4084290e22c20c3f8770be26cb514312b2424b8f507a2c65a869ace1cc4588f1ae5f83b92d1ea214b70a51425242a8e90ca1e44287d13949c5f8b52bc1143b8590fa204458e22563d4498ef0ef0d71493bc7718e2dc4aca70c714c25caf0f50cc3d41ae7a88b1de369a915e5243a87123c58cb528429438a3221cbb0499ae50c3c84d0e21f4578450ca2d44d87f1323bcc1))))
(br 151
(br 107
(k 7 24 0x50ca5a6ec2a4a53c594732ce63c2fc610a13a453c351655fc2bcb999e24a3b8b29062968cac6176ce8a5a9215e9686395b2ce4e48aade0af5cd2b0891763345a849942454ce94913a4ac298733ac52c5f8991562a41a84b24a4549687719e2dc4e9ea173176a79670ce3acb791525a5249f95d46c16e7a8ab22a3bc9691915e938274e92322325a8bb2fe5748a94112750cb190132a4e533)
(k 8 30 0x748b7182464d319a3bc3387d3164043b8508c113a404d79190ee2fcc587d2ecbf93711e5ecb28a585daca4fd430e946c5149b2b62822022563987d53c4d97f2b631c9f8b2a8634c8a95d15d14508155d2b49474855d2b4e453d37232b18525454cc514a7ab230a34c9594924a3bc34c77b264cc8c94f3ac56c5f4cd0ce1f44d8b52ba45492857a56b987594523296825ca11d64fcac9432325244d8cf2b646c9685598e3045a97320c2d4338a90fe29c5b95b29e1cccc89d1634fc9695714f46c75854a667a88c943152274668c12ae2bca28ef2924cd27))
(br 196
(br 145
(k 7 26 0xa153cbb16e14c9c84ea56264548b285da9e759731360c2639672fe3bc3acc119e11e284cd12b2141ac478774049682853519a62c4a8992da2d42ed4128e4b4a285a8ce26e3a92b136176679ea17d574b2a322ae7483ad4f2ce56c7789598e41927)
(br 147
(k 6 14 0x187524969572ce30461d191ae52cf532a1d4c09192fa4e8831422bcb692d2ae4fd652d2505630bf14c9c8ef)
(br 105
(k 5 10 0x9a942a78285473ac3052b14f15eb385b8d612b285450c126c418bf)
(br 73
(k 6 27 0x5494925a1943b96d2e62644b85f1491bc3f8809561024e93f0d73041d49b28a30a929190a12d4ab8759de0be274454c12722d4779574ac2d4bf0d70eb2a433c9099a2d4a287d2bc2745a8c13a42fd1b)
(br 103
(k 6 20 0x8f17e2921d2b297d30e5a44c9370fa92ac63bc1022754b25a18cf535cab83a4d751c8c9390a90a91cd0108d8e6218a59192da6bc2387b18e25c429572ce1f4929060e629945)
(k 8 23 0x2bc668a10c58f65d89f8c20d47589b13f1420a13ac8b2360d65787a9326b8a48b5282454a28cd2565a4c10b58578f66b98e0b525a524d73a41372ec8f15b17e4a8bf0ae1a84798e6b8c112e16e579ae23c8d83b0ae55cb184797611c4b0a615b3d46b1de4e41766ba561ae5248708913a758254bb15631c4386b0a646453d2b12e3bcab8c208f285450eb2c64ac2786f1de25c5f96d3024b4429571ea2a4a28af26c2e65784b0c225c5587f334730a492d16a194d72e655c428952da5144b8928b19690f24b4bf87f12e296b9a9e2c6ad9ea1ae74842a3229e958639360672ec428871362ac4a9de1524c840407d493d4958992324fc968e91125f875850a02609060af0eb305632ae52c35c3f88f2da2ec264cd0de5b85b8461ae4d8531472aca286b9ea0c652c2f8860ce778b19060c158d2b16329c4b83c86312e514608af2fc77))))))
(br 160
(br 122
(k 7 24 0x2c65b8ab2daa49ae05d64cd7594a393724a242be9452246c49516d5a412a6bae255c13a5db3a1f412e4e88312a1648f02c9761f44789b50c0b253c4a97623c7789b1c45b43d844a861ae2c9570d626c3e8b711e674c70830cf13a4b44993314e2aca19ae4c838855ccc9651c4b889b10e4fc5b8932d4538a524a514969492fc18ebe96516e55ca28bf4045f4cc96d28a9586b89912a514b49010422acb884b901204cd)
(k 8 26 0x638b395b12550c53ccf2bc1ac4c925156204cd057a8a4ccbf0a2b1650d2b06795e4cca193724a3e86686795e4982c852a567489092b2ae1f44a84948092126e4cc4b87d25660489334aea9204aafa17692a9e15ea290e09d4049593624a0ee329821652d2254b397d58c9c95d0bb5b45f9951d21c4da89b139164b507720c5945244fd0126e4e4bfac61741ddd51de52c0eeb19810fe29cce89b07752c9ca4a0e62d5951250c6958578a1a725743b93f1491cc404c72de52d7d12514c18ea18773265bca58c997630431d2b24cb1981594a384d0aa1f43294327e26c5f8b51822646397336a654830a485ba6eb28c996a998be846c639335cca58833025fd95254d709b26e515150575811a65a53717f3262ed6310a19d4dd152fa55c4e54f10615b2ecb189ba8e35c418d3494654928ca95e958e0a8a758a3a4e2ca5152d))
(br 178
(br 107
(br 53
(k 7 36 0x4dccfafe174328ef5b4b396f2be5a4ae995316604ac8bfb621528c89993f3ac808873761c44c8bf92630e58ccc8c72de33c80969316604acad60b597f5253314c17ea4a6a15b16e9f9ea266d387b03d47485d4cc3d95f15e3ad4964c4048303fa7e9283d54946c5244189915e3bcbfa4e4b44b539)
(k 8 22 0x58c2fd73524c08ef0bb09d4cc56c8352c969390ef1421fc4d8bf50c5a4c711b4ccb71372ec29d4f17f14c5249b94f27ec18a491b3bc9c846cbb0ab20d4315b16eb985f9321bd4cc5d8891526782eca518c53c5b99a0f52046f4a131c4652d07427414e3389d68c4592d1a34e49f8c124cae8a484dc298f55245d95f1de9989325a126a584ea722d2638a49061de9389696353c5243d533296264ae8cf18229e7796925a8d89f8c74056f050d1b1de49c49b7a5785d8cf0cf58c999190be1423883891b2fc50d010ca37a4cc9c8ee2863d8b699920c5cc9c93f6bc184524773a41762dd4945458c99a5a2c6578b98f50c11dc5f9261ea4dc3d4931493a49c857a3253c80ade1ea2ec2ec770a120c338418f2142668991824b41328d97e182498c768c37))
(k 8 26 0x4dc27e9b94318eb989b2ce65cad9852923d45f9450f553c54853a3227460856d370a152c4992d0eb3bc23d671375b49c8a7aae152ac8a7a8625a41875a321a65f88c96310e3346085fa8653d450ef29e29e52c8312648c275370eb4cca2847b561dec38a18ad8d6b18479631266f42e9450711265148b2fcf52ec5f5452b61bd430f54fc514a11321dcd596730e4dc58cbf0f52dc53caf143296b985f8af27e8d850d4f48c29e52c2ecf52948d99e1522ec87058c8f29e2ac578a49422e63594a194438590da114d695d0293d4cd0cd34c2bc1d4a130501029c8358c509af33a25c4e9671822bc66a4e2022fc4085910e0d4309952fe2ac418c113a2d4e9))
(k 8 28 0x9184f53d6926e4b4e09192ecc7939292176b785bca12925ccc795f0ea1e44099a6ac204cf0bb1fc42850ca70ee2ba918730ea4e425c831d63a46092b07713cb50a15144c8538d731c1326392d0ee5149c8a12323052706396a4d85d8be98e33ca905398e1dc14e3f97627431ca9106528a38d70a7976419490e61dcd58a199e4ac9c89b24e5cc919de1de69829e7a9521cc4c85291e3a46b85d91233c3b86b85a4b69764dc399333d49595d1d24e4b518234cbf0a1a9e48c8c96307d26a8092d14335c759270a53a42948519e1ae33cb5143454286cfa8a2029c858d392929b8a1a5617635c959391ccaf))))))
(br 82
(br 97
(br 147
(k 4 7 0x185464ad18e2746b853a6a4e43a481)
(br 128
(k 8 22 0x7912e2642284781dd35264af0775bc284310e2132115230c392e48c810c70d428a9aa7250c284a788e16c4b8f531c2896f0ee2fc918735fc58c3d44092e4e86b916102b48bd88b52c29c498af0a223c40939166668204a113a24c8c8af1165d84b8c881f2467a8cd1162845da662561671dc5087113216c7485153c5f85788a12e498b2a8613a1f4508312d21145d88b2867a8524f535d1b0479ab4d458d492f22b653d591591c456d6d27250c53d691572da5a497b2a60521)
(br 93
(k 6 13 0x1dc2788118e2dc358ad14e22c353bc771c42d9ae1ac298c716e0c25381c96a5082d8d718e1ac538ad0641c47f0932bc1c519)
(br 64
(k 6 18 0x1ae704a38970c70fe25c919211492565949190a2365084ad9534ca71194b42744b90612e46452cf525a1844d8460d33824295a29a50a562dc7787d16623c4186504635c569190e2b484d8b312e215ab0b316c4ac77)
(br 144
(k 5 10 0x654a70e22bd4f704d592f2da55cef0d70a73d44187316aa4877ad212456939)
(br 34
(k 7 22 0x1951e44587b0e66ac20d690ee0ee1a82f1391fc2185709306a1cc5a8c711623c6b0aa0ee12c7d06714424cd705f8f217e5784c9264b4b493a16a2bce91691c4264428b312e4e44788b0e22fc1784b13a124610669262bcad)
(k 8 28 0x494971047709650c8c94f049a56a482517e154790520bc1dc1dca70a70934d4a10af1044d595053a8e53c5f83b1164649589b1e4750970f21323b84b116418499ae0a492614924c42afe3c88f1d204814e4d46b829136509191d420ad20f212eca8cd0aa3a43f8d32d223c6b86a18e2d4258538f222c7d03a5492725c4319631664b42d8311161ec698af0963c8ca1493d45782092650c4283907935c2cd7911e1f42147a8b51361888b0aa5a49d0790795fc4288f0ca264579390995a4490770352921dc311443d426429c6b0ee2fc1484b4ac19c7d16623c0c4d72720851d46386b0b62cc6688b05e6e4c28b503112ca10b34646115916506baca7a95929a4e8a118e2d47100912656851c6b1252641e4550920127487d0621fc9c8371a60ea288ab8c235c388918a6aae16324c5992311c398b51d2958698e953d5d)))))))
(br 151
(br 43
(k 6 14 0x4da6626cbf19e35c5d8b518733465ceb2364e45152b14514e33c5d9a618e2d46b8bb2563ac8da9e19e31d27)
(br 61
(k 7 27 0x2c6ad8b4a5652cac89715212c4e91b16a1dc126b19250d61ccbb12b5143ac530c768c1ae5096e1ae4186b97e1635a5431455245152d0eb28a2bcd30a292625a9b8ad97e2c6b98adab21ae17e5da961263ac5314b34c5cd1b6ac2865f8b198e12cf50a6a562aea283ca964b48d8b19d62e677959163176a780a9010a924d1915d242674c792d2b2334d194d1ea4ac80a6e2c64dc7591b256cd88d9a6ca8a18b1a32998a18f515b0fe4e54f0d746527)
(k 8 24 0x12d56cd70cf157404f527e12e9385396a2dc49c8316f1fca28b188098ea5939163286958a18509ae5d87a8d746c464a49272721aea1a661332ec418ef0e67584cc95a8a5a4759a618e5788f16a6b88112e4b44285395a1fc58d671374e4399331764ac2f8359a60bb33c6992d20c778b18932ae1fc9589d10a29c778472e62643c8e912e23c7708318e46c938ad2562746b85394311210caf0ad13a498a29a61ae1ae389765f88a15e2025088f0892d45b93307781e0f25395a2ca9c8750a12ec2c63b9ae01e2bc4d9a624ccd)))
(br 160
(k 8 24 0x10118ea29524aca18e916a1126b835ccf24c0922a54f1015940e8e229ea482ec4b16e7589994518e3ac5b94f09659ca192b5fc2fc350cf2ce404a485daca2d49b8970713ac2bcb71dc0934044512a5c45b93209635cbf8772e21761dceb1662d435cb708934c24d4507133c74899494082b296710a514ca8a4a9e4aca19252425c4388c20d72ce1dc5783d91e32acc91250c2297114f4843564485712a484b88c22cccd0778a705d99a678991dc5488b12e2d42ecb71a631c405431714ac4a86b9d24084e8ad49c6a419e6385716a4094d0c229e9096912156c5a49522c2ed67047a9eca85bb3255cce845a9a4ac5242b99516e6745a8922da80822aca1ae4ac5f03998e59c3e94d13a4084184288a67912112112204412f25a4e4a4a2865f8409327a8a28a90f52052d)
(br 178
(br 66
(k 6 24 0x5f8c712e2846157f2e22dc59871286578bf1d24dcc283b88f28625c66a9e28453c611321c4408a916e11b27e514cd17e26cb303ba922043895a102525594042bc7514910269853a4e16e5c48313a2e29c8eb)
(br 43
(k 7 18 0xa113a29c8c88f0ea25c808ad0810ef29e3d4a110e3ac67976142558e90b522448c5bc4b99e2ecaf09315e548808ad26637e4497e03a29c308a91122fc2fc370e248c9698e27e0e256cbf272166668d70774cc23c810b699a5088ca4e3ac2ecb998e24e9681e45a83e0a107c7799a498d61d6514d3)
(br 102
(k 6 13 0xaf404ae9390612641847932a49c3c95e202598ab11e1845a849114404750b33bc2243c8490ea56822902508ef1261ac9996728611256971020942408b319e0a4bb)
(k 8 24 0x565f4b1a8626a5395d2922ccac8a1a3216a3888c9024dcbb18e11b2fc5a5432e622c9ba021573d4598b516e4cc4e8830dc06e5789d126698808af5bc58ceb27217e2bc25a46d352ec3c89d11617624c3717331cca8509490c22746387720446d5d1371acd70f517e2cc2fc4189d24a50c33cb312515e4985f8b1a363585787f13cd703b95e398490370d64582acaf11655c778a911e1aca28ce2e64b84981e95e5141c448caf2a42481b86b19e16c83049a363092d12e0891748b13a1de338a70932cc1dc812ec4cc599232c63a45a85da324dc4b89fa0223d6f15b2860cea285b2e61ae4792325a2bcc70770af2244c8e911623ceb0a29766985d88928625ca2a722285d88b2ce3a4a18b311e1e45f91b1424fc1ec9707b34c1ecaf07495e2489f840a8624c998bf12e2bc3c9573325c41dc5793f0eaa496f1662dcf52b44644cc35d19286358a4a9e0dc4cd6f25a25c4e8569de12e2757f1424e527))))
(k 8 26 0xa102da8623c7795b2bc7591b26e48c335270635244dcf5286a798f2ae5bcaf86b2b63bc29c972462a4a49372ec23cb48ef6ac3bd330cd1cc29c4789b1de11e6386a20c2bc18d231dc2ec7a86695e598388990fe514a48890f20fe428e911e2ccb987aa0235c1ea60493a865cc58d951522143b8b32bcbf074a9e334759a617622c7a87310a26c4b8af24e1021c8790a731c4c8a911e968224bb25a22c759272c62d44789713631c2143d4750e649c2497e19a698c21ea2bc4b87909e2d44287f11e49c9d)))))
(br 58
(br 97
(br 147
(k 3 5 0x3356522a3045a8e9)
(br 122
(k 7 21 0x1c42ed9f19f29c6385392e19f5a4af16e1324d8a597153d3519f4fc999670ad50c2184d59f51c4fd5b07914f67d211365083889a0472b42b4990fa214218ce07f29c31cad20250c3092b20458ca392b14e564ca8b73222ec2748145453c6749d4b42f24e8bf12e13a928b73224d4b2831cad0a45787d0862ed490a1132214459190fe25c969332b226ca48ee18e25c539353346d44c9792025254d)
(k 8 26 0x419a629cb987f11626c7782924bca10949085089b1049d2b2a780a129d2b2722d5252142852d0923a4565651251e44c84e9821d24989599a16a8c84949f9575a49c9a92ba534284a686117ea4979182182748b4a8624ab289a8f2264ac92d23233563053d5b09a1c4459430b65243e8af0fe264b2a6a15eac89301e8af4d43b94e2fc209691023350109709b0f235c9d45411e4e92b1322ca1f4ae99529a6a4479424e429ccd23207d20cb509d454eb047860a0250c28ab219a525630e21643c8b29494641e42d1ae1047488514945450c5514214295850a4a4b4ad)))
(br 151
(k 8 27 0x564778296ca83ba921689911e0ee5fc191126b87790123225c410af286a785aaae6d42bc7d1572ca8a88ca4e2ca428ad12e34cc587729e46c998bb272b28d731a534ae8429de3ac9385da3223295877aae16ad299a23235c57937272524a192a0933523e8ad4942bc6b8b52844e4a7a5a28658c3e8852e21fc578bf13a0ee4483d9322841ae568891322fc4e8eb12e2bc53d1b0ee49cabaca2360fe5fa6618e0f25f8951328a8a487f14e9685b8af17e5254d0c74acf5)
(br 61
(k 8 29 0x9e2543f9492ec3e8d309a26c4b81c93a4645686d092144254cd13219a638bf0508ee5a81f4af132334c10890932d47a87f10a274550a69493ace90551e40d5a6a25c569ea164bb2921144588509226453c4499a3a4284710ad34c29d590f215a6384297e19a5a82fcd70892bc418eb1322d450982b282dc5d8871d63a4968d3594388c113a1545a826d351f46108907d0fe2bca110a16a4c87905095e264c10bb25c4d85d9a604f16a6692d1425687587793a2544d8990f21fc419ea0962d47a92d31c2b450899182454429630fe31c5a8c21ea5fb3607d2ec3f8971d222c4a8208e25644289b17e31c698cd0d425c2bccd0f50fe31ca716e304748a116a27527)
(k 7 28 0xcd2ec938cd24c4b93927e62c2f95723653c918830e61049384088704a58c108330c224c9f8972e22744c8793d49695a0a488a568bb156224bf0c10cd2ed8113734c27e7a94312e6046692329224c4c98e09d2eceb05699a2ac4e90a0e92b49b0ad28626c198711ae4e4498eb0cd2649a859045274af16e2b22bcab93910a4944996a0893d4a1))))
(br 76
(br 97
(k 8 27 0x15a35a2d48b12e114a693508613a5b8eb13605210cb30831fc5083d4eb0fe064c095908a31ca70b518e2cc10c758b33d46b8a18b512e23c599012749a94518229c184a10a6a8aab84e8b50869283d46560429c5a83217f50c5aab249824c5f96a17e4e83d2ca4e48508c8f51471844d94e59424cad3341643f8cd14224caf0fa13a03f97e0e2478831351f43c86b9024e84529a7a80557f0321241e88310208c1f85909a31c6994e0f5274850af514608428239ea66808cbf0fa29e809331d2214779191662d835a4e9013d4274ad19a308368cd0c223c334230e222c4d8ad16a5089615e4aca12141287107a1342296513623c5b8bf0cd1848c88b10615e1de6995a08a808358ca1665a8b289b1d223c5f8831fc6b8c10f51252b5151dc55cb28d72329382b52735a214509712721dd2d)
(br 151
(k 7 17 0x1fd4526624c6788312a454429271d61d656c938c10fa5cc998cf16aab92d0b73ac9f97f24e3295728a2844286b96a494b8aca28a2d539049a4a4ac4297d29a5649393934a256a28953342aea295940429c5f9430ad15e4993316320ca68cf13f15b49c998eb2366b85a82c9062845d1454acf5)
(br 61
(k 7 22 0x26eb687d35c50d472462fc9583e9824e4af1062540b4930933ac508569a61d64288f4dc539810fe35c2299112a3ac5356d28a0af12c30a5629650cce98d34a5f4a69472da53ca2af22da779271454642bcc13341f4498cf4b419e5787d10a2742bcc10c22844aa0214e26e6685799e2747495731a4048aab214328e55caf23625c0ee57a563ac35c9d1272cc2bc3f97e17e418a90bf404f5)
(k 8 32 0x5a33caf16a464928832720af256a2a820591ae07c89504d73125ac9b8b32ae1ae5789733cb51654041fd1b09729c3c8539012a4959ea0890ab17e229891de56cbf88712e29c569ea3a48c93949c2ca2cc10ada4d859433ea0a8a5798e145504eb0c715224a5a8a72dc2d4538c722a5bc3fab22826986b92719e0678198cca866b8b221c0e9012565b4f50da2045494d1d2a08a09d66249d14d2da5147d06519d504405453041631566749398d2faa095a31c53849aba1f4608af2e224aa3892a8a2ba958b296a4d416e224f52542b4592326682462d49c8a913633851cf51d64187aa56084808e9504ac90a15e2b46387f35a3044e82528e4e4b89850ef4d4428951ea968a1))))
(br 97
(k 8 30 0x4183394e1165b8ef18e7a8b69761ae3b820cb524c4ccb305917cb316e0f48c9571d234c639431de1c44585b28e2ec2d49314e3f88f0124a13d49586124e5a4ac95d22a3684fc4e92e2284e9822b22d4454f5169284a48fa049a564b8d729e3bc4789b16e29c25627976a683f94308a534b288f2c652c8d88b18e1f5010368b7285450f54b42ec498ca16a66856c2852f2320f49693f0fe17ca728a5644996511e2dc274b319a4283b85256514e498b290a2849281696a08b2661c4358a10f226cd708a17c3b88720229cf50bb23c17f50cca9152b64acf51ae2844298e1de079404c7334ad)
(br 151
(k 7 22 0x4d8b294535d6313a19a8d866a92292254a2ab20b524c6692b0c755c5b9d6032ab22d4a6a92998608bb0ce2745a9592e61fc4b94f50c1dc77a4e0ce46c778a724e2745a92b21458d2d224538673561dc29c8f0b61cc8a98709503e498ef0ab18e6789396e2863f853d6316e7592d0832742a4970d746c2d5333d433cd3)
(br 160
(k 7 25 0xb516e29cca93f24e22c568c735c71452ca5a9250ccf18ebe8bea2a0d71056533a07335c5995a16699863a024ac9285d29a7a87a92b25c27e478b30fe2ae4fcae96325422493116668a485692653cda9152ec2ec2cc5d85d2663a4778cd26e4ac3d8c723623cd73ac224759a619a254778499ae4549398220229e568890f54949992b51435c5d8c116a53c3e9272a43d52d)
(k 8 26 0x568ca9425d83998e1422586b9360fa608d302ec770e650c4d8d3524a28a926631cab99e0773bc255570cf3d43f8c4a0266850d7d0cf1aea69151de1126684d0f55143b8c149c11b2ec6994d136404a128649c8cad212a1ae4e87f0bb23c458a91ea25c50cc709d1ea678b61255ccab9261ea334a38eb21433c6084a97626d2d2b20f631cf535c398bb04593a4985d9d6176a288712e34c5246384b96a6684fc8a93716e524c717633c7595205a454778b53041527aaae1ea508668669ea31c548970a93ac3d483115654ab8c10d70831045688a92824c6083716a13a309ae12c5389704986516a0c27a9ae1ae258c11ec35c771a61661145d99a19863867916274ac8ef10e2846089719a93821c6d0ca08a568a140431c678499763264cc508b516629e3b88f0c729c24a598bb33cd709d1767583b8cd304334d315c3d424c3d98e34c678831560ee609361d696815d01215650a11262cc4d8851ea3352b))))))))))
(br 141
(br 119
(br 103
(k 6 24 0x27652852a6261c478a7829a764c44a9561cc9794b1160e6b987f12e3b86313b50cd70a79330ee534d72f24d52d1332644ec4d1572c45185b15724c598bf14e21c93885)
(br 107
(br 93
(k 8 22 0x14210292a9e2ca9d83796e5b42883d8a13d41f52d0a724a22cab09550453ca907d08b15c519a71530cc548892ae102b382716e4cc1f845a820fa20c98a5e1571dc530b30d6194339952824b43094e528a4a5e61c5395724a529bf0e61d425da70de24a4e84488f12a5cca08a70fc5052d165304254608830c2164cd08b2a429454ace14a3d45d11429e4182b9162ba928750a622453c73057242a08a787e31e1f47b07d55c15c4a88b69c0fcab94e34a3d45384e15629e3d9212ba5045383312e2ba53ca08a710c6f16f2e622c4e82f2dc2e625c3314a14a23a6606f53ca0852a6645453a5e3483983f12e2dcaf)
(k 8 24 0xe61325198314216e7a92504321c3e8219161bc504831561822664e8ae16e4785584ea66358608b72bc25e6085593a8a85794f1565ac2dd332821c44c9aa11220c2dd33295730b661c9388b10e15c6a9410d2294299af0a120c9686f28666c5585195a538224b726628c228530e62b42e87d1322948a9531565fccd92b2862bca90af0ee2844588f10215c7f08726a2de548ad0d6264264a322a3d4578a506f29c5592e05392529a40933274cd87d0ba354a093b12e2bc3f8c1132454b3))
(br 106
(k 3 3 0xaf2fc498eb)
(br 93
(k 7 26 0x2295e4c4970d3a4a4f42ca2ba9e29e9892f22aab89d89d95e4586f03d95e5389893b2dcc384784b91211e5b8c10fa59c494a11410d24a8a78951d41a45094e14a9889da6a6689e9694eca69732da5e4ca8a529262c4947312a4ac9e98726215eb589d94312e4c54f07d6242a4ab55c2841849715a1c4b284b9121624795359c18b19d6722c4984597108b2a49696f2dc25a3d93d04229e5486f0ae2e25b8ab29cf5)
(k 8 24 0x59429c7b3d44e8510ae06455873165104a087494a14a44855a5e24cbf2760af21c8a9820a18be494f52c440852879142264439251620abae229d652924bc5915d1143d46d2422541eab787508e2942286d12aca824caf1443043c9660a12cc08a5190e4099a30e758af2d60f6a78d394e1d6af86f35a4bd5710250453cb10af2844985290e28c55857b2e2b47a89285883d94e7a87a9d616252857ada21c494ad2625049789898266a5604799ab792d1422bc598a92dc2bc29c448c395d0f66695a1fc4a89d1d61a4c482bcf52ba4cc918931a619a758832ce49cb115224e4ccb31332dc59c938994bc34c598b72669d85249292f0b310e9e92b2b4938690fa2a48a8eb17ea085f9a74c467)))))
(br 107
(br 151
(br 122
(k 7 20 0x2b43194e2ac29c990e61732d43a8d62928082dcb554c0ea5b95e2e64b8a78de4b45cc9d0ab1066a87d1494cc13a4184ea662d43d97e2628a8294a732212e4e8a4a5a4f4378b2ade2dc568a797e13a8a8730a32d49998630a204a793308129c6a8c306b2fd4d)
(k 8 23 0xcd0a514714f2eccd2d41a46f0a530c16a9e93a4cc4f4ca94e1023286530a5e4b39a52fa644a597332ab28a36a415e29d9513a284c297d25a23c5511217439a7a284968750de29c2dd532fa4cc518a52546a44ec551526f42094914228cd50a7a925745ccabac629d2b0ae94f2d4a993b26628c548a533c6444b5491f459ca4a4e15e33c3d87d13f30a574890892642ed2d08949c75834ac62ca5385d8cf16e0bca685530a3042944496a49c9d8ad5242944c8a72665f4cd0af19e47a3232a15725a4cd4f14d48453ca31d62a45794a0d2608a099a27a14f1a54125425aa68fa29655cb296f27e3ac59d332a6a4a022964ed150a508108155c4b9671a520cb189e94e5a8679325aca085a98614f2ce69d5d4ec2642d4bb35455db51490a5535010b535a29aa493a15a081574770ea29c95a2a0791cc538a51461ec2988f2bd31))
(br 147
(k 8 20 0x14907b292be9832822ceb58a4a6a29e679425fc6a8af1966cca785b8a397e2ce578cb58c9f8b59662ca60ca39572f2a18a18831662fc3f8770692f24d4cb30c50c6599e31aa0a7a06959c5ad814b430c5794319e9da8e29c5783b946614ca9792d650c9d8b31494543553f11530c4c8a499e4b5190cb0a5224ca8772d630c6a96312e13a34a6556d4c49d8a69420952758d16927ec2844a8e0ee9a92d54c1d429c691862649696b27e59c8c8891354f4a09d216e54c9a85799a14e1cc6f05baa652cbf8972863f8c394b12e20c3f93a16a2dd3f0b296e50c3e97f15625c578cd2cc52515037a9e5fca18970fa2649f9aa13253c6a8690e62ac5b87b2fcf5)
(br 159
(br 122
(k 7 25 0x830cc458bf29a5ac32c5f54c2fd430bf28ecd85f8cb21c2742115a10654ccd8632862b85b8572bc404d50fa1320d63494716e9283991e1323553303f1333549705b8b51964e9664542a64c87515a1025a9151141ac4194e05988115c294d52660bc138971bf16a1f8a119623c1cc4595a4e8529321325b8b48a1132a384386729cc30a99121125b84194e2cccd)
(br 101
(k 7 26 0x1024e8af1522ad2512533c4a8a1112186a48d51a92a69e89294e1aa808cda5650c10ea792b2026685052b1065247491929a2ccd78ab0faa98632f2524999410a23a4be92b2862a62e8a0aca5a8439aa156808a704193a618575194556d0ab2022b46193b24a2e68c8af19a5b854d3d15353c53d8913d30c8c83488cb12678b69155043544384aa2a4cd2b1152b531)
(k 8 22 0x4b9aa19353cc316e4046785cc8316e5a93112b30460cb297e266a785a8bf33c2dc6794e2cade85f8fa16a20c29cd529659c30897295490aeb1252cb498f51c294b489918229cc31a433c30c4f54c0b55245b5731a462cb9a9e54d570c350c1064046a8a9a9e29c693ac1ac678972cc55c29c60ada182d48990972941a4a90c12242d5730c32b430cb31d62ca2a644933312494618a52dc4c44c5254ec3044b8a92ca808448ba15a5594213d26a4945292e33c4a9412564c4a58ab11e2b48089e96e2cccd03489e8a64c4a7965316494a18630b66783598212a6a82244788b1ccb70d53ac224bf09d4ec5381754f1324f49d96651caf)))
(br 163
(br 106
(k 7 22 0x29e6188b0ea254a68608518b39823f93b17e8094129615d26a55c4c93b12a60a7a4545483b8a79331862749e9ea0fc9d8a32ec186a48a91824ed1905b1122fc5f0519122ec5d08929c5581eaa79164ccab84e98629c9d8ab2dc0d23f89997e284ca9692960feab9412d45b47aa560fe30c5b99616a28c2fd4f15632caf)
(br 97
(k 8 22 0x1010b659ca18ad2324aca536a65429ea49414941e4bf10129a284a89411769683baae0da23c9093d29212e3d97f16716c5f87916e13a4c8ad14e7a8a79492324acae93d0f61ea478a70ee2ec20ca114630492862256a58608a11c4972943c89d10e2b45b8b51253054f2962025f8a310116a494cc92b2ba4ec9905b0fe5387a85e14f2025745389e58cb599f05e504b493b2ae304a58b5204470f514e2dc4190115a658658b517c23d3507f10223d15)
(br 157
(k 2 1 0x53c83)
(br 153
(k 5 15 0x691ea494a793529a284c397f28261c5b8752cea9896a9e2fe9291517f4d4ae94d2faa488f)
(k 8 28 0x8358c0f650a9a6ac4b9212d629c5a9415254f2ce0d22accb91933c65cbf2fe2c62858302d94657892aae0ab10628d6332c504679671424d4ab9251573365fb8617e15a1a5631321d480b5a25a19a518e295737a5a5410b55fcb39354f429e4f4a086319a4944e8a758c519d608c9496248315e7a8c594f15e04191e33cd598f1d63d42fade494198b61fc2194b12e65cbfb2607b53c4e8991822a4e18b515652c758cb0be1963fa5612d28c3d8a628232c319252564b4a78af1ea2b88c92b0b8a4a4ad4119b4b47a8a692d1ea5c4658a74842fd352ce5bd4316f07f2022ec659062ac578971460835b4a4ace5fcab8e91694ac3d54314f232bc845b0e52ca087a8b78fe25cab83f9971d659cc292d6543d45aada28c668af0b550467a7a07f32c578cf20255d5d1492869a8a7a4a1972fc358cd2de3acab8cb0832ec678af58d53)))))
(br 167
(br 205
(br 103
(k 7 18 0x4b59f2bca532a15432845aa61ec4b4be95114e1ecc394b2642ec6f0a52044f4bf17155c34674c59a925a5250a55741ec4c8b333425c1dc8111214c458ab97e0d2a184c9661f48c8a714a132518578e22a4b51712ca54c478578d228c5bc9732c2d521)
(br 93
(k 8 27 0x1a459b6614c5388b14930cb39d72e66fc178598fe4cc0fda706607e418a48560c31dc6303b89e2b82fc6915a20c8f2862921065283da864cc1ed632a62b410c331531542245d05730c4a89291e508618ab9252625343e85ab2a114811aa20cc082b12550c1dc630a11742883b90e1946f02e8de14c1423f9061ec1bd430690cd1dc8f0a107eb98950693540eeab97e0861dc87125654750710a91422546911e1d4a88c29d29684595126658cab97d2ce14a4a8b30b328c178cd13a23cb783f82e8de438909862ce23c3d94925c54cbf2e22b42744a8ea2e2484b293314615ca98ad29a174549427a83a8d508b294af)
(k 8 26 0x19512a609490d52fcb982185e14c5cd950c11dc5cc8f11658c1646094629c3545395e4e8294bf2a615e3045f9aa2b86a8c14cc2fcad09e95e6685182aa7a2bc1bccd09925c2bca71534acab85aa862569985f9d22de7a9121332fc3f8710e616c5194909d1ec5083d98218c2e88719a598a4a5a0970a71fc871662bccb07a85a949504349210a22cab788306f58c2755307d1d4669960fe519330f612e2cc378751462a4998b6aca6088f20452c354971c92940125092d0da6dcc29a32a622c3c8990e22941a41fccb494a19211a914a9593a12e29c45a660b31fc5388b30e0cc4188f1462b84ad25132354ab93314aca8bf0518ad0c20bc524bf08b2649086f0d22844847107f29c9d3d43b98607f3042b9410970ae22cd588314910e50c7f2662fcc301f84f266618529ea5052d149099284b19571ea5058f0d51bc1a422c991825486099632e32caf07a87494a574c31aa22445895152538504af33501)))
(br 83
(k 5 10 0x594578c30de1064b85d96a50428ccd06f15e30c4c9aa0d26792b)
(br 199
(br 103
(k 6 16 0x1731cc5ccb32bc1cd9f17325c58d8717e102a58528860bf2cd570954b42649692529625cae9462e62bd3b02d9020e62cd7314b58c518af32c58cab8af50c50521)
(br 68
(k 7 16 0xeba925a55301d594c495d0418de2a63f967524479761765f85da8233e65850cb2a962fd9715329267cc994b15c5244f5536ac1aa5d8438fa2dc658c112a2645a9ab0de9d84194317e2dc9d8eb0b652c478cb12e6accbaae0662fc54c6f12e50caf)
(k 8 22 0xde5997d0c11149d10e2a65785b11e1664b92b0df93a6585997e5045a5731161aa2dcab9062aea183481b4b720c5287107f21c3a47507725c5683b9020ee2a4a08c128c0ee528971025982d5650fe30aa48ad1462543e84194a5084595e5d85b8bf2ae5043d8b515e1cc9917307f1650cc6a8279060fea08af0a11bcbb11e3186a85b9062542cc7f07f2944c84e8ea3561bd010b318c6583d4bb2ae4049593b196a18378958fe194570b28b52ec1dcbf2026ac7b0d59aa5185f58717e1e4668cb16e176508b315a4044085d88b2946154b1324944f13d202264a19635044307b0b396b2ca6645484eb6e9696954c1fd4b2ba14b16ed195328c17edba8614317e4eaae58d97)))
(br 157
(k 8 26 0x3790e284d38471d2525870348de4b89508714325c4a8cb11e20c75ade09c2ecb70c32645184e88f12e28c4a87e2e2574a4857492b0e5d92135e1867a8b313c2cc2864197604188b1bc47997204b583798611daf14621c2d8ae043b462789516a264e996f52c2041f56f5cc30cd18952ba65c548ad16659c25d5319a2025b8b529454c1765289e09913cf516e2d44795722407130c6f06f0f4448a314a06f3665d85b11228c57296d582dd650762ca658408972ccb9a661661663789916f21c2dcc3916266ab8a993d25c2d52133c54c4c431946494598972bc5bc579411162644486187e10ecb895152132598599962d413cb73564ccd5)
(br 103
(k 6 15 0x1491cca52fcc38b33223345189e92ea98548a52644b47b18514a25aca8cd2a25a49897d2542c649425d6f54c4b4a4963624a195e2662055d14955c29521)
(br 97
(k 6 15 0x1aa3d5af17ea485db322d2958a305d92e08b2ec6f1962dc2944c8a120c5984395a2fcc8b1a61cc09631875bc5b4230ca2da95898ad225aa08d79964eaa630aa588f)
(br 91
(k 6 19 0xde2845712a1ec5289920c2782354c31860496aa65954131617e9981d93a16c2543f96634651850896aa6352d59872de1165784f09d2fc6fc5b1662a64c9335cc2854b)
(k 8 25 0x6a8891531bc508908ea3d9761064583792a16354c0f12b286cb8a98bf15c5688f1520f615ca30c12cc0fe5f8971461492244b8a90973d4bb15a24a278952ae4b45ccaf03f0c62cc2d87b2ae0ae5787714625c7d15315e4588f2942ec11e22c278af294573562a6378518ea808348b296354c478f520417e3793232625c1ec2b8f514a5cc5184e97ea983b90223c16a1bd532ae594a08f506f3546cc6917350c3182b8f509e0788f2ec20c3785b12e354a589911e2bc54cbf4056f08b12b1fcc38531460a55248c92d2cd33020c9993a15d5320255c578a307b5cca588f09c1cc418bf0ae09a3f85b0d264c2ed431421650a36ac4595d54ca085d0ee5a88f2ae52c5990e17650c519ab32e4cc2b8f52ae5cca588f1666684049710e20c968b315e354cb))))))))
(br 106
(k 7 21 0x1661f4af2a23229594107d5bc538431062244385785a8992cc3f9412a23b9432662da9689989a9332fcf509712a2745499617e21cc18b51761763a8a730c2743e8ab04129c1dd892e60de958448e64cc619632423d4a10a4a624044498b2c629cb58eb1ea5b93b)
(br 149
(k 6 14 0x992864cd7d2965cc558bf286b78a99ea33454ccb044932574a195e0bf2ed250694540673d4238ad132294398cb2745d9860f630ca7)
(br 52
(k 8 19 0x5a97e50c275252920928fea989d6bc3d46f12a524bb2e625cab14e3343d4b70b28a6678b2a665a54327a5ccb68cf19a684b39892926bc6091e1ea2dc92a2a1d61151fc558a720ca188f2669884e8970b52fc508b491e2de5388a982618478a191257858d3515d4f45092d2665248a8a98b4a62a08478f634e808759652664047a9122ba908ca91525a594aeb1212e618e61311dc32839a7a5b49d8f52025bc3e821a8619e2984e98611e538a09734cccb)
(k 8 24 0x2d4cf0fe4c88f15229c2d45b12a2ca9aa7a2948a85d8cf2ce0bf1dd530fe29d2509e96614c21866ada20c7b25a24a2661fd532843a42952529aa49891662ac4089727a678871062ec928678de4cc334a884c942454928f6132d4ade2dcb19833125e4a18a90fe5245389d22a495410af2b44789a95d2921662745698916e4cca196712a2a4a49152d45d8732fc504504cf4ed3106784aa8222889125594cb09a97e334228b73061ec114bb266176a49890bb27a4ec2e96f08a6249a94d26632d310bb23c07d2fc990848a89294e7a81712fc9d3d4388790f550c5692529213a378b79424ec608cb0ee11e5d91530c54c30d3d2922bc398cb2ba50c4f5652828089887b0e62948094314e3d43d4bb14208f5bc4c8b50ee4ccc307b2a6668b78bf2dc14a7a8a11fc14e6192516e6583f8398f6578668bb06f1fc30c8f0bf1ec1bc5db1e32a968b79963ac1cc5d95e2ac330af1864cc2dc8f4ec75)))))))))
(br 103
(k 7 19 0x578b297b0fa51d4f157069152a7b2a5787196e6150115627425cb516614a5d829d650de24c5588512a15e7187d0504b5232494e30a757c559732ca4bc5b8ce2ec2ecb33342bc598e319a9889297e14938c8c93549c504404a19250ba5ccbc96529e2cca99312bccb)
(br 147
(k 8 25 0x1861322d42d45b26a306525670e614a3d4b2a9e5ac5952f0b3af25aca0aa626a618309825f8a309e9491794b4a597e2dcaf858ca698531ebc8b71d22c6a1a320af5e4619964d4a989e9432d214a50cb6af66145387f2de7a8c32fe63c65af2186a9b462a658c5196926a63c5b92f27e1dcaf83d57b2927193b61c655412d61962bc1f4a99430e22245398b1021d4c498f15e7a840a920ea528408b130c74a9e1862bc9a9420812d49a9151d260a8e14d1d450d490f52845498526a504d507aa8e29a5793128215eb696b2ca4d43d55f0de54c5fd3f13559ccd05fa9e5fc8a8cb2865249d98f10e274b30bf09909938c4086f21c978b313a50425e9e8b530c30ca312f0c32fc730aa04caca3d4229412625399a2324bc3a861a921eab489e92a50438d6d0752dcaf0e92825948c9311ea204a5095196334b10af304ad)
(br 117
(k 7 23 0x4fce905925e7a8973024c45b8a7b4658c5fcb1aae67428e748bea629589596d1ac3b9864ac539b32ca2545489709768c358d99a655cc1b1616e3d42b88331e5fd732fc508438af10624c9a98204ccbf53c51a0215c498d310e5cc5391e0d66a8578f52cc66943)
(br 151
(br 95
(k 8 26 0x3a48093d13d58d572e615d1dc930ea404a08e333a14c339630e929c6995e20c1c69e91530c368539529884552b1575747d09894e1f4ab96729a29e9597127aa485aca50ce4f48a8ad14f2d5870c32dc2ae4f54f126454b99012140f22bd4f51c2920d247a9e1f4b88951634f52d0568184a5404c35942fea39572be52c8a9852fa14e51d4d16b544569330c315a2d5491011332e64b8b5a8e58c6ecaf1331bc2c64196a27a6145693a0e2698ca94ea785354711959c8a8fa15a53c58b3a079524a593f16e55c4c95332a5fc4054d22a989ea2ae14a54caf0de4ccbb)
(k 8 25 0x20c0ee20cc331625c51ace2c69d9330fe1c65d8618e61673d4998cd15247813a619ea54ca0a021c61c6b194a1c6a385189887198625cbb1ea15a2ec8f18254c3d4989a6053a5a5f46a90130cb495d1c6a381e8f53523553d0595634045194d165524909532ba66a9e1ea3585a828ca73d44c45888f334719975cc2564bb2242b266eca38892f62d43794e6cc59c2315613ab982e66694e504db87b08e57c618ab58c326a797369c30c5314f2ceab8958bb1cc51c930b88bb169186a78d5126538b134c30caeaa614e3045894711e5e4a08d628e5b8b98294c32ae2d42e87d53c2ed3127e16230c3b9ea069334b194118695866a8e71855ce34ecaf))
(k 8 19 0x2869590112a459aa30ca98ab2bc4ac4acc315254cb524a4d53112b202b8852453d572d6578a91565ccb28ad59cc384c8ad20c5b85787966cc198529a5b45388931e61c438d54ac4c50116e15a4294a51c59c2cc15cad5945b9470312ccb28f23543487f09d53c539862024a89e96a0b4a02b386195a4947116f2a44046b1792ae2dca899f54c5fc2754f50c5a5313d4524988af126504534b49353d4a98fa0b212a51c498a791e1ac5b4c326615213d191662b4538aba4a24a8a9ea3a41ea61a8629a3e8c786f4acb1)))))))
(br 80
(k 4 11 0x48d2329c979572764d49b95d2d64cc6a8d7)
(br 103
(k 7 23 0x1334647a95b2765152f13226c438cd1662ae48cb13bca18af0458af33631d194fc2325d96f18e4fc5ecaf4dc09d8a93bc6599f0a72bc63a4650d1909f53c3bc8726e2ec4e8d751c31c14aa39de27457a4e1273bc9d949484484484cd404b1939)
(br 119
(br 156
(k 0 0 0x0)
(br 150
(k 6 20 0x14e29cad29e3a43e8d72f22ac34a619761463c861b0a0fa5489997e1864c830cd335429c950bb3ac594c124e9781f4bb1264cd37)
(br 138
(k 8 27 0x15e15e5385d12a2663ac77156574304d50d72a41861f4bb24c05ab695a0ea5f8578c32425ac4b8a731e5884093727e5acae8a909d30c6095f1ae2b52516d2ba15e759321621a44713e2ecc32d6262999430bb35c5589b12e28c3885183897656851ade2d29b857a7e0d26986b92a2d24c85d3d4594286569ea55cb38970e635c5c4699791325649d26e17e156ab9593ac3d42ec931a435c890eb2542fca90d71a64d8a298215655c548a31a6514a095d12a305310bf0bf24cd54bc5982a4eb26625c52ca32dc13a62d2b15a174599651aa514850bf282564618ad86195a579351471d4a4832aac8579ea56b1a13e20c3a8ba1562bc690a3156408b31332d6594b38b313e30cb10af09930c589532866a9370af18616c538951522ccab8608d23d4d749c0f224a464b11653d4081464f525651422cb11d2568d487d1063a4b28d2214464d530c598929824dcb3830caf49d23)
(br 145
(k 7 24 0x254a2a8e614bc857a4a2a4558579aa2fe998ae89528c305650af26cb88c09a618215e6695a276618b30a51623f8c79730f25385b8c319a4289d8eb1461fc938a720c2e64cc558a916ea38c10f61fcb29c61373ac9f8d314e4c4a58e94ac16e4a8d52561a614e2dca3204cc8a92e22ccf5)
(k 8 21 0x6b9d6a787594e14e3acbb0a734c3acc329a28a74875a4a292af866861b1615e608ad07d2fc748d74fc1765687d15f0d7674c310a34c7493117e305331491ae1625cd4529a56c988e92e2a58544ac9a62565e4aca7e12e9d8b71d61d66b8ad94b53c1ae759821264ecbb24c6687a97e4ec608b71d63765d8499492e62eca98d52e2ac87a8a4a4aa38a88619eac28b295b694304c28fa276748a39735e5330f527e9893d4bc29ea896b1d64ec9f89293f5a4989590d72caa594d27a5e445a6e15e0c31529594d0b623c56967166305491622562925cc568b11662dc4594a49471a6e1aec79651330c15cd590a990e51c538d7296535451954c55d0b29474ccad87f0c62b4398c30eb20c5fc970a728c524c10c13545ad530c34ec354d70a995a52cac94d29235c608c30d7514cd0bf2cd27)))))
(br 167
(k 7 25 0x7a8e9464a4a324bc6188314e4fc5194328e3e880af226e9888cae62dc3d48f2662cc4cc91a4e2bab284cc9f953051912958710b714623c2e931127354a919557480a32112404cd0af30427d250a4a4e97895932254b99ae15135c9e96526a494a595d27223c5993328e2dc575374ec48d2d2ae38c4e8cb)
(br 151
(k 7 29 0x9d95e5f545145544cc94113b574b597b1575c44d9851694dcac9472c617ec58514af63d152f212a5c4a296b2665e4a69412b2334f5272163176276ae8bf454bf9792d63d4a093335c4ad211472dc9e8b892552435d651214049688f)
(br 153
(k 6 25 0x17ebf97317627c9c81591a54917e8a8938ee6b9232ca4ec4993f25a38c6ad655fcb99592025acad9632be59c6992d2a25ecae97115a4fca38bb2568c86ba4a10a478a3)
(k 8 26 0x54d47090a2a22d87282a49ae48c60a4e544b19732ba2325d8a395e24e9e97127214e80854d2717e4c45993d2e64dca49412ba5c49c94715e9f8a99391aead88aa4a32a14669d3709b8d30bf50d151066382fd153369287f17f1aa9f85d93e12526e8a93f1667a8aea4226e918b10aea328084645a98e619414ac19a2744c88b18254cd72a25744ecbb24a2bc809712724fd650aeafe1dc9e9531d22ccaf89896a34e9b9a30c7494588a38d71ec51921202504931274b454414e93a7e4ac51c8f09b88f2fe2c5871471564dc95a7e2946657b2425787f0b2a324dc658f50ee5fc9f27218e5d863a024b4e303ad371ea49c6b835c988b319658ca917e1690b335ceb2922fc48c9b0eb30c35cf50d74c4b50d725c2a8790af1ae57c5d8bf28a3d4658c30c32643c88524aa886a8c313229c9d2d61fd2b0af24e568c10c74fc58a2a4f557)))))))))))
(br 154
(br 106
(br 133
(br 139
(k 7 21 0x12717e959bd149514478a9073186c497115753c30d4330259428452c5293325e2fd49053a9631c698c126ea28359125fc30a020a78bb294b08b128680a0617675858a5a5d8bf092644508b31a2164284b70bf2642ed4f0a5404555a90a9244638538992242aab4a6e1e453c618b71064dc58c4a94b2d2344bf1661521cc3c88925e8d92d52431c97a567a921)
(k 8 26 0xc325626c49ca712b2fc96893a925c46305f94a17e7a848853a569382cd2743c4dceb2e218e43c5f89130c870bf045a4e438eb2e2664618f51e448c43d27242ac82890f4bc2fc5387716331c40d270fa206a8861a8a1b9565370a7a56528aca861a74bc9b86f28e60c4393f29e49c53a620539869e8a112e14695906262186978b128a808a3a5a14e758979273d49916a40d1b0f2618a9162488932a2284968eb16e51416e339ea25eb887aa462cc3325f90611248cbb28623c6389ea4218e524a28bf404092618a7a4e4c47a8a94ac2649e849ab20b34aca52c22b29b8a29522e653d3109132c49c8943d4d))
(br 139
(br 128
(br 48
(k 6 19 0xb194a40c689d1132574a28a138228a14a81b0a1a2b2861b129c8c4a8211217d30c35dbd4e45994533a64453d8513928ad58489a6594bab5214a2cc790fa186b88f5)
(br 59
(k 7 22 0x4d8d716e4ed491494545392b2ba15e29e5f8a72642928196f22a4b82ad0351425c579660b140c5d9151664ac51caf664206b19452e62c41422a86b2bc538b3164344528990922cc4d89714e618ab94f48c908579471762950f0359035248a85f8f555c448b12ba43c908f214e1fc1669597b2ec29d232aa40ca7a7218613253857966254588c116e2fc449a60bb55c5f92f0d723c8185da1e4ed4b)
(br 191
(k 8 23 0x55a0611629c5985292e34c608609422c4489320c326541242584a2858cbf14e0e42066b88f10e4489718e2c653ca104ea665b82dcf555c59830ca112430c4e8b7166688b29a6186514c10b9ac68aa920bb524619332ae2cc224991624ac6994f27e9d83485d922304350618d6167294bf1ea14a5993b342304449911624847913b29e2fca192b14e2644390f12e1e44d93f1662765b8a11a234c116b199927e34cc7244c58d3332644a29a1256504c495d2ca50ca68870b65541aca116629c688bb30d39)
(k 8 20 0xfaa5a921aca28ab0d74bc5d87110315e609991491e453cf50f52245984ca7e2e287859a7615e2844d8b316e9c8a78bb0d129c559221862bc484539372461454f0c33d46b8ab2760f21ccb71122ec5993f2940f25b8d897614e4482095b274388449a25042ec5787914e3e9990bb3d453c2bc3c8971369c9222ca4e42d8a12cc9d15e0726193f13623c154a1012084288a48622544597112e1e4598712944aca78d71123442d9030619667a8c12648d))))
(br 138
(k 7 31 0xa7157584c294b0890e6645694acb29410604b53bc2dceb1365dc4589724e124b515e1413bc916a42c85ba6e23c469330f22565f8d316631c244a928a1271a4c10d71d65d85b8c128a3445d98615e2d448a76a482c6bf92b0af5154919d4ecd09212826f5430069224699ded48c12862ec54a92cc849d2b2762a4479653326f44898128250c99)
(br 153
(k 7 26 0x958bf12e5549c8d13bc1222fcef142618b1a561744a8790de16a3d8ab0792cc14e29563276514b7147305490f51a2254969397244adb504ea56d08224f5264878a90d707f234618b721e2925f88f1665549d8eb25a5d8a196206f4ac61)
(k 8 27 0x3d4b126e4ec5a8d716630c46ad23443894f1221822c4bb2aa3bce499f352244c498b0ef2869d92728a2d22ecd30b14ac5a5990f51fca78d2a384d09ba92292818ef0b10b129435cb71a24fcf50a72923d4a10eb10f2ec508f54ec28e95b3226c939121ea0e613740c5991b35c3d46f06f3ac9790f2ec2ecaf16530c56d4312d3bc9080e6389ea3bc9598b15e2c65090f5a42cea4aee11e3d4a78b315e9d85d9432c44ad272742944b45892b2fead9731062842ec2dcb10721763684d11a1066888193a0f62c5730e67a9231372b62ce2c4ad8c73d4a294f50c2c4b324e26ca90d31e4164a18c49865ec558b49a22a4608c716a1c431c8912d4dc819320915248792725a52d39))))
(br 135
(br 128
(k 7 26 0x13126432c55d3b33a2549f99f09d9ae99861ace21c4555d0c35545896b15d19698ab21ae585890d14dc48ca52645f87132e59c9b9770ee13a5987912a28cb18c718215e31d6b0ae2c45d8d11960fa344b09224cd2b02bccb106294958a148c6398b0862ec5353928e4cc5f9372aa35d4f0d72ba4481422ccc312640ca59472ca23c65a724dc4ad6b0ee1f4449c12666746b94f26234545)
(k 8 35 0x14b1a4b79b53826c4438513426e45ac5aab25345a4992ce6049399130a554cc96120654c9191b2e21e444965266051c99274a594d14257430c6b926b88bb1661549192713f1334bc4a8b3a4627640d270c38e2658998921ae4bcab8af1265485d9335755905497698821ca968c2841c51525e40cc08bb5a424e4c4ab8873464e9330fe284659153442fcb10ac927274998a13624ecaa94d2ae604a38612ba1525d9752e2a78b49129e84553d1692a42bc8a976244ac8a51152c45a96129e9b81762fda330e35cae94d0a2254b8a7a244448b50f253c998b114a0d21dc3e9331221154c599322284588a52652b0958a3a765784ea4e5bc448a516135c2bcb50995c4a684c43f9326183069593b454b8b0e564aa96529ec481260714c4af454ac93730e35cae965302514818a12aa4c8aca6653ca38bb145224248a50b51894ecb154413a544a28874ad39))
(br 156
(k 5 26 0x1ea5841c92232c5588d18e20250a42266aaa0649c4a8b51a2264b288914e2c4a892d2924ac9f8ef)
(br 99
(k 5 24 0x919472b24bca296326235c7a88b1865549092d12a206a096b29e4fc938a51822843c901)
(br 128
(k 4 14 0x22c9d53cd73262aca88491962544c8c12ae4fd59)
(br 172
(k 5 24 0x2fe29d4927a48caf93b454588d10d74cccea4e1de978cb126484a18bb25a53c4fcf52e255448537)
(br 141
(br 164
(k 8 23 0x1ae2749b9ae51c45ac630e7782aca749c1a4d14f44f4a097614e3e85d8d10698d2539ea0d12bd3b14a26eaf8a38f51d63445287d16a50caf8fe24e1372d62bda935c58cc1a561a6a38bb0fe0ee5f893abe15e9da2a13d49c4f47a8d24ec5d87930c2fc3c8bb08b144b8aa214a2fcbe9673022445d8c315651c3fa6612b2a255d632fe51c5095517630c9d93324c3ac939512be24e53a5e1670913bc2a4d726e5cc60cbf45468c54b4a4bcbe94d2aa28531)
(k 8 32 0x16a6b89f8a716e6b8d318204e9421dc6930c35caf0d72cc818abb021ae658a39574ac1ea3491214e7585f9269e8b12be4ec13b28ebf8dc9834ad3d13b62c5896749d690b1853a5e2cc498bf11654ca38eb30268c4c92709930d3d2d6cc82fc6085516e2d434ad22ce588959a2244ef1470ef1473d498ad22a43e8a5122a18938d709e9ae54893098a7a5f8ef27e674afa8227ec48d4853a622fc978ef2be0931a4658b124e57d690891f44f5811862ce2bcb99322d22bc48a8659435d3b45451c7a8d492f2a4598bf1031ea448c327628ec495f2ec2941ea5f93f25e1ae5789e9d62c4a695f0d716e9d89da2a2c628d270d7294a0ad2142c486ba622be624a392f17e48a6e28e0a92c64ec579a328230d692626b92f12224c4c4bf0af624779994845041fd89052a5651c3bd3d26e4c89897ea885f8a19323c8d48c31d63d533))
(k 7 28 0x548b4a4e4fc4492f2ca4cca89992920c9a9255c2d69393d296b18aba6e5fcb984892657cef2764fca18bb2e215f55cb513a5f4a889f0ee28c4b8af11a1864c8b11a6304ef0b14bc49cbf0eb186b99bd0915145c4618996644dd3b4ac4ac2bca89711266895d2ca4eca394327e4bc790524ef18c5593b4cc35c1a5272a42dc77a4632d15)))))))))
(br 88
(br 116
(br 117
(k 6 22 0x12b2d4619de27c968a718226c15e58c41a365f88da1a2cca79392b25343052713b48c9f861a0640449cb712b07d3bc5388f29e4b49396916a4dc4489b20628e60a2e1a62fd0b)
(br 97
(k 8 32 0x2722945088f16632caf94b2b26744197322a5945b899282544b89672aa15720693a7a0bf49cb49512e24fd1b17650c80846d274942bd2b0498b991655c818b1ab617c5b97e17e2988d0af59c5089b0d31015cc578ab97e2bacd886ac658440d5f03d504aa8c1a722aea593f53c2fcb308d15ea18a3a5a163286b08c205f0eeb1a561590c5690af25a4545b8a72825648196949c53d2545c059aae22cada0220c9f9252864ad1713d29e9388f48c4bc2bd275144aca7a762ae49c28e49d630c14ec57a2e13345d9d11e09315e8bb4a14524d2f093a1aa685d94224e5988b91548cef)
(k 8 30 0xb18a889da1a5c4a093911e29c9785b29e34c959433a25292d19624e4f50311b0c10bf4dd1725e4f41f52711b32c56da50bb12227ca793933caf0cf25a74445c3b86914224c51cbf29465893a063045db7622e2bc9b17113721a4bd950cf0ee24c9590317e528bb27a5454d10d15e50c608cb27a21a7795156422e529331034f45da4619eb18a7ae62c65b96f27e2ac4b94127234c33d4329624c4192b17e8b9230cf244538a117632c9693340426c93961127286245591a6544498bb12732cce96545433c938bb09a3044994f2562fc968cb2cc2fc8aa8a03aa062d49b8a312e2ccd59550b5152514418a32824cccb0e62dc609691429392b0fa6748b97111e24d0b)))
(br 156
(k 8 29 0x28e87887a660a74cca094d20699989322334aa96f53cb495710d27677853ace93855c99a1e5cd2b1a621e30d510ef58c3225bc5ba4e2cd5b0a521e32c7799e1de2b681ab23069f899aca282968b19672aa3bd2f12b12b27623cc312b1dc458d32c629c5b94727e33c9695940440ceb06592b1421dc7196314e4bc9995b4052328614f40492a422ce19a50d3b1365dc5984ec61a1a6745297729a574b2a6624ac189297e09da1ab0a8a5643329992349c5754f10d05ccef29e8695d2d25953b5bc1de3b96f29664cae9911265cd2b14f0c8a767793f2ca554539d60cf434c899d2d2286928778ee49caa89b2462fc9595e0a712e29e514af27620cc311218634ca6a5614e5b83b9332fc36255d6130a0bb1a44514252825d9d2cc30c538d32c62245f94559430caa8b311e5144589515e50cb28bf14a4d8a283ba7667a0219e968618bf2ca5cca389b2665a47592740d17)
(br 172
(br 128
(br 103
(k 6 23 0x14f12a7a94b2ce1f44790312329c5d8bf16616d1714612a4885789b1dc246a79962768686d07d146528919c609917ea2a1e052a061dc8794b0da65cb185f0fa8b891196484918bb42c4ed15)
(br 101
(k 5 20 0x3169193327a8799d21a2cc2c95b2aa50c51871ace40c8594128a3d453921)
(k 8 36 0x24c2fc8f17f2c656c8f26652cd587b11a2545d87d45c9790d40c9e887a4627c17e2fe59caf30c9e88b29c24c830af2b63382bcc320652c998a527aa1853d0f2427184bc8b95553cb295b1c650c9b0bf2aa9b82fd170bf56c45d6728654d4500ee4d90f30cb38a7a6e5cc41a2e1bca993d2be38c4fa7615e22e5fa2a0c325c4f4bf14e38c919661372fc2749093b2b6514b78ab2c629e25cbb2aa4cc419430fa2cc4d84e8ce30e26c8d29617e53850c8198611e5f89b2bd170bf38cf510f28c3d42bcc307711a56ca285792a2944c9731364cc59a2e2667191514e2fcb7040c8f26e9789b1065545990d22a75830ca70b74dcad88307753c8a95327a27c5f841a0628c598eb34c14f23c45d7f2ca5f8b713259ca19ab11a54c9e8e30af43c8a9231d64ed3f05791e07945c3508f43c8a8b3082514368a792a18641881a1600d5172aa9b86b14650c9795e3e81f50f38c4f88a97e3acc1)))
(br 135
(k 8 21 0x1864ecb39730b34dca894525e25e8199d22e1768689e93b2d64cc4c87d1665942c9732ce45c4ba2a0d2778e313b26657c6792333a4bcae89921a206d491710d5145d8529c61c6778ee14a22a619269e91512e1bc938cf13621a5a8e329a29ece8ca8fa4bc24eb18bf1221c6978cf22ab3861aaa29e40c9d98b2e65145d9514dc49d6b2ba45caf18325e38cae8c311e48c9989907715549cae847a662cc4da7a16f38ca7a1a668778ae94f48c93861a1a24c53d5513d40c434cb15545d91)
(br 138
(k 5 12 0x15b2964cc918eb2ce4ec599431764fc43449cd495e48c3c88312727c55ceb3bc30ccb)
(br 144
(k 6 19 0x26e6acaf92f2ec4d9831a62fcec99529e5bcbf88324e3985f2c22a44693b166294a189b1061b49385399a24e4899e8b85d9c62664f90b)
(k 8 26 0x5d89d90d33d170d22ae498cb10b0d394f45caba6e6449f92f3d43527a93e26e7582fca59912ba21aab9764fc4faca26e014a4667a9e8189bb3625e15e778cb27e33c85aa226e2ece326613e3120cd53ca5afe30cad93b22e3ac4b8ef15e38d0d32293833d032c234c4fd6735e2cc7593b1c60cb59d271de9e848845cf52ecb299b0bb4347193d50c4b93319e5fc2a8b317e1dc5594b17658c0ee2797f282276679670724e89f9520bf1d4758bf9864c86796e0fa29cbf87326e53c4b87b11e50c9f9413320eac88b3334f512226649877a4e17e27caf94f1de594978cf43414e34a7a07aa7e34c6197317e23c77a2e5789d90b38d55161216056d91434eca4e154b98b09eaaa8b5b362b6b884fa460b0a4e859862c2b29510c338ca08ada062c21653311753d2d)))))
(br 180
(br 52
(k 8 31 0x12715e7194b30e2acb98832ba57cb88ef1550fa2de579761765289ea56504a98d309da7a61830cf52769fa3624e2846189f17f4fc529632e659cc28ef51c4d895a5e24e668b9860d255544b8a125659cb78668b89869e833a361864acb7aa6186a3893a765745da1e07aa7a8da8651418325e9e97e27c5d92b24e7595b15714b2aaa38d315e4fcb09250bf16328e5ccd998333e77a8626e8d8a3a0609b91ea383d55723652cef1a64949fa76276b78b194e13711eaa9d626c4ec56c9d8bf2ba5d91b4ac55458469a7617c4ed431861fc5fb025dc58c2c6306a39764fc6083d9a69b9432e2a2881a1e25693a2e12b1d65d8cb10f4ec256c598615e45d4316749d1512b2c6196a2832d455cc58c49d572e2aa88f0c324e4bcd389b4f41869ea062067589b88d97e2069388ba5630cf50bb27e55c669150bf46c7592b50d0b)
(br 84
(k 7 21 0x21e9ba4e64442d552b62eca39730af13e2ec979472b642ce3092b024540628ba76958209260bf4ac8a9653ac1c69d91550c4ac5aa7a06238d4515528e2ec8194313a1768b871a4a2dc9e89385da2e644951174ac40c8b91a7a88d89324a56c45a7638c3795b17e33c9294114e579030ad97e7a8af87aa2e2dc678a54844d887a7a21e8a82fcf542c27a5bcad94711b38caf1ea0c68587a96619e42d0349c2565f92722e24ceb58424c6d)
(br 68
(br 122
(k 7 22 0x16314327e4949ba063bc23c49867a761ecef2ecc88bfb522c63b8a3aaa2b640ca708f06c33d250734ac4d83aa1632640d6f0754fc40ceb147176494b705d99e41a2e544286544a99990de4acbb27a42cb58e31062645393f0a349d1b12712540c9f)
(k 8 23 0x45c7796f2a626e46ca530a4bc12762cb394317e5295513e92887936544a3a6e5d8752ee16cd092745c494e3196644dd9a533426ea38ef48424e51c978bf2bc4189f336242b19511de6459511714e2fc7798b1c650d2b0315142c249c9098516e154af4545cd0b02bca3ac619aa285f0e65dd1713e26c71845a1e11e8589096e32c42d2713b2a29282ed3b24a8d9422c622a9b91b17e6949092721615ea190319a75850a7a45ca2a6e304b38cb13733c4189f17e26c19aa19de0bf42d2b12b644b28b0a2a50443c8aa7a2560aa87a4a12e28c8194d24238c4ad0b10619e25c9f10b284a3a4e14149c4794313d3bc4dd173222766788321e8d88b8cf07d4eca989da8e5749e8b196a1c642d4355424c1f4ef13e23c938bf11b4f4859033ad81))
(k 8 31 0xba554c33161cc4a93b2b6504858cf16b49c1d5670e32dc518cd1662c9913d450829d174ac58d2f13f25649ceb15525626cc284b1422d467812e8baaa2d4b394320ca89de0ef24e59c4b87716e45c2e8b52ca8d8cd14256d2508340c3d49f09299a24a9393b28e8783d5170af43d450335550222bc75067aaa34cab94114e3ac7792f126284938b24ac4ad8516a1ea45d250a327c51d0312524e4ed0f11730aa2a6e1272fc7793b25e4ac49d0f24a2d44a8a14f428a45d732ae43cca89b2ca4ed15))))
(br 196
(br 68
(br 144
(k 7 22 0xa7a065790122a26c6787a8d620cb98cd24a3ad1713729e7788aa5e2968d89288bb1630eb098551c2b66751722a4945591b50462d7d0d32762ec8a91b3823ad752161634dd2711715e32c938cd21650867832d8162ce095b16a3354d)
(br 128
(k 6 20 0xab84da565744d99e5844997518229e9baaec0a4614cb9867a1e1824995e52d1711729c5853f08b0cf1f4a099621e7187a91717681881a5e1361acad90b14e698a796b11e4349594a26e8a8979d607545cbf)
(br 122
(k 6 17 0xa795d24a46c9d8a3a5e26e4bca7aaa54c518eb048a169388b9062367189f05d9a91c6495812ba918859962de51ca8a061763bd2b)
(k 8 21 0x14755428e75a1a6ecb78e32162362368699a19e528b1a062365d5251962aa9382762d88dac6929570e340ca296f2b6d293e71a06b1a4ea3941071a1eaa945141336918abade24e1e83aab68688790326c56ceb12745424eb1871a1e9582ec608bf19e5556312b26d170cd0ee24d0b095ac642cb28cd19e694910b78ef4ec38d272162765088da5667430687a9e56c58d232060d329e6ec489552ceae9992168b887a8a24e8a85d9d69bac221a0cb03d2bd3b43c5f89da8a1de46c990af2364ed9513713746cb71632ac62c8695528259cad94f33c46cb290f4bc56c8da061d685877897a3640ccd10f20633c8da4aa888686682994a24e0c151d3b14f38c43d5119ac089dae621a81ac212b14a30581132574499732ae2d50b046c1dc958ef29e2953b196c09035847195b216228550a15154d))))
(br 144
(k 5 12 0x33a4bc9190b22a2944188092526e1b4bf1662d46584958b49c26ccf)
(br 76
(k 8 26 0x1863d42d45fa162dc9d89d9a61ea67869a2a21e4ac5384795e244969ea2bc2747712f43c4887a8d64fca992d2fc2bcc1061a2e3e82bcf5122a08b30c12541868b89d8528a8a787d1222ccd31033ac1365793f25e6547189ba1e3ac8a92d2dc04e9b9410af53c1f52f12a4fcb886d1c643c8a92d33c3043e8349031d661a1a8089daa207507315e4ac2bd0137625c34d0b116348f530c9b95112a49ca110f142244578b71ea704a08cf02249c60a8a09137ab883d5171662fc7195525a4fd0113e22e9588db2a29e81880a1a256a28809d632a8792508a2d493b221411c648c9385313653da9091aa24f8212b60f44187aae210f21a5096a16ac89c11221d4cd)
(k 8 25 0x15e48c2f82913e5d8b314e26c2081ecf52fc45ccf16a29445d2d1014bc2bd1508b95e3d49193b4ac4bc958b32aa4b49d8b538c0bb2fd1742c29e8b95522aa088b8b722a4ec819230f229c458a327e644eb0672164bc4ecbb21e33d1b0cb0cb19e38c53d0f2aa117554f50cfaaaa3ac226e5b90349c3065952714623cce92312745c528832e60a4ad9031762cc498a794b24e7a88d8bb0bb45d3b1716452513b07d08d4047191b22a5789ba820465854512b49cc1))))
(br 60
(k 7 22 0x49c9597eaf881a2e2167aac221e4f8590832e2908ca8f55342fc57a0213743d3b1273aca183d4bf2cc5b85109d83e95e38c909336a49695521646c9394333c0a16a48691721ecc8cf27649ca290122a114990758d249cc10f53342a891)
(br 84
(k 8 27 0x9385d93d12626c8599d2862361064ccbb13a53c9e831a16234f55842c82ec4789b0be5949994745c4aae224e2ecb30afa4e6585f90b40449c8da5e16e918b50b089eaaa9399e13346c3d4b73ac3ad1511708b91a478eb654a29272ce5549583e8f62429e89ea3624e22e2fe9b9251f44a93d0b2242809ea1b446c5d22a5f88191729c5185f82fd631d648ca793314e8b96e17e598b512617e242819231364048a94512738c8583196e6588a9171013d4990bb08ba6e49cb88b32dd3b0af236504979332b629c269032aa4f46584dd1b2069388d9c60af405450af45445c9b13d1368599ed488b8578cb49c5d8b51266745982364ad6122a0b625d7116e1bc4e85fa2e5785f9362d42fc8ba4e2e24cb5209b11b27a6593322e2fc2385914ad48b333c25648c6793316624c81ac292a1e11721e65451d27181534af2ca42c26e8b92740c2067595d266594c88cb21646d7122a24cc1)
(br 80
(k 6 19 0x14728c9710b1dc3f88d13d2167a88f10d27c698a703a95e43c4f8fa2cc2d4b725ab89370971b41d48790b5444a927)
(br 150
(k 3 4 0x434eb1413d461927)
(br 160
(k 7 23 0x6717d2444f83b8eb20c808a71644788b8fa15e939230522cc4040cd4327a5559326e3bc938939c62c86912327c11a8b8692462bcae89f1de4597d10111a5b842c8097e2e84505d33448d2b3d4304959172a25946789b18624466a1a22e21a95886a361c6938a99d60ba3588f0b51644689f0da1ea3e901224434938f525456c8693d2ca49d15)
(k 8 26 0x6788189590126656c5988345cca91b17e4e8b31c628c958ef23622e6686696f2b66795d3d57115720246d0d03bcb18b1a7a2c8295c45993743c1a4164f524c3d49b2ca21a23666aa20ea3d4a893d19a4345a8950d2e0813a5741748199d2a650c4e861a463a8b31a61450116ac093f1de4bc8691b2442aa53d1726e22e5789e8ab90112a38ca39335c4cf1333bc53d0f0c35440cf2a25540c82916642c4d933256b8a9e868aa89e9ea8d8958959ea0b29e9372ba15ea78b512340cc289588a24c8799ad4846caf21626cad94f07545c9190120675853c7513a5345990b21a46c498575012562023e93323613a3bc9f88330c4a9ea1ea22895aa2c882ba3ad1b0ef435510d24ccd294d1262465a895a162a28788db222547a9172242a6b98868eb2a627c0c9652864dc8095e8a927)))))))))))
(br 76
(br 133
(br 122
(k 8 27 0x22e244a395d146062594a929e15d28a26cad94b1d650cbf4bc645892665044f822e5f8e35a4518910914dc5294f3129388914213a106548a31662ce4dca193d13e489a216e53c5986897e29445d4327a4cc5189f30c56ca196736a27c9ba5a16e19ea0a461d620c345555642dc6881bd693328d8a516951cb188325a56c599a60d114a504bf29e49cc483e99eaa9472d230c479431274dc9d29a514ae84d14228c6992309f09d1d41065f9525b858d2319eda84e96613eac8614c459c4c429d2728e0ea8b96e2628d85912238c3e94314266845ca52aa38c4d93d13e4dca295d1224fc508d1146146678a926650c45cb32624b50106192f45d2b)
(br 129
(k 8 35 0x1f18e5393f26667cb792f2e25cc549010a52b68b90f11730430487860a2e9b81fc639365a88b9d214f49d0d10619a49c9f9a328a56c8688726e25ca094f14e7188b9a610e0ee5a99e22e9689b96b27abd96f27e5dcba9452a62944f4c31361acd089eab60a7afe19d3125eb18879633023047d1d227ab48bfb46163565871555944482755543453ce306714e9ba4e1932d698a8223c5653325a0c743d510c35c44c501047a022a5172fc45d430b197e26e938e328e45d1b)
(br 150
(k 6 23 0x15549c999232ae45c9f8b31a631c60ab25c44a8164b893a294ad87130226c750c22841d686aa228e808aa99e4ac4ac30a8a26e54943)
(k 8 26 0xa101fa56b1a5e5bc4f429d2b16a5095931c12e8ba9e16f4ad3106696a23c9f81e53719a5b95943c404246528cc99a638ce19a8d8879160ea29e2565291b22a1943f93f30c9e959117334d308d8a13344788b34446ccf0c728c4e88092218659834c34c8f13628cc31161fc3993f2ca46c9b89722e3344387d28a608bf10f0de18e0fc699862752f11e50c43d3714eb994b21a4cc43d5727e14e5a4868b545c5185a4c4ac63444e95326628c5a93d59438c5f94525628cc105aa6250c8698116529ca29575642c64c48789b30c6388f0fa224689451468a8458a311e4dc959453a430c43d15256598488972ae2cc4c57314e8d92616329eac91718e43c6095b28e4ac46c5940ed3d28410c5b88b334284b31a2275691d20ea98868b3a33c5fa4e1174dc8094714e49c9894317e75826c608d122e245732ca3aca9))))
(br 135
(br 129
(k 8 27 0x26249c2d4668ae95e26254d252e25145954f26624e5944da7271892892a666b824e9896b09e1f4bf30e24e33cc394b2e64dd0d0bf35c4f4c111e4ccb88998a5494448869554e433c9c97111e4893b2741c64ccaa97326e224c088b1365a46088d2724f43da4a2549d9451462bd5102fc4993a4b8370ce5dc438c70b535c5089b30c4c4b593930e23c6193329ea391718655c53cbf45ca695d0c223460857aaa54cca85fa8a24453c4eab22b230d3b2a214a9c90d0bf4c44f8cf27a4cc518e34042bd23)
(br 157
(k 7 24 0x4da4e13a30d3d24645c9589baa230d8912657cae95327a262b49650935c4a284bab28a8345311374f46913d22459461c4a9452ca2444d8c1454448d72e2644aaa1a11e45d471594cc9c94f14227a2566082952b2cc30c8f0469866b88b8d74dc624a903595e6888b99e18658d471234cc3125796513a2442ccc319e4f42dca945501093a7a344ef)
(br 87
(br 141
(k 6 24 0x4f4d71422a44ac5f96938c3b87d26e33c6b88d1522cd5712a3044f4b718919433c7b4c435d651222564f5710cf0694c4a9b021c6a38b28cf33435c89)
(br 145
(k 7 20 0x4da7a19d571422943b9811822b2639c617f4c4b38b71ac30d631591594f5270abab2668d093d33231c5b8cd2c64ada90cd12f4c4cf1122b249d1528a1514c40fe43a9e2b29391714a2d45b8c71ab13a95848945684515151653344c4a299e495890d128a31c5b91524e54939)
(k 8 26 0x494349a101a59c329591274c5631a325e86898ae61a2809c61ec488544b498732a56444965202245630e3435151155c431c93a9e0b8a4a71892aae49c679692ce4dc8095551c494989712b2554a79016041314bca88d132a61d632f660c8a8a929e5c4808b31ae9bae6a99972fe5dcb4971352404c88aeaca3bcc09af3065ec599271ae4c5590cd1ec4bc914f4544a28b511227a55c4ead25cc5a4618c715213ab58b52ba54cafa2a2a215d30ec49972ee5d51539259c9b87724e244afb3a1c6b88ab9510ee5dc488c13025c4c38d126e4f4af94540454417e57557166534d0a6260c27a4e9692d6b995326e49c49d1511222a60b323021fca89270f626c3b8b3101664a98a353c6b8cc9313352b0a2a0249d3919311555d17)))
(br 147
(k 5 14 0x3023bcd125d151534942dd4729a61ca79172723b85f91567438c5a91222c67933)
(br 73
(k 7 21 0x4e85f0e628c5094710e304a51c646cb4860b023bc928a330c294912ca2966b8598c14f44c45295228a8b84ac9e86917e6b9454cc404a2a721372942956530225e548aa9663bd590434b32ca61a2a2620b335c9d12e13a438731360f6c088b14631ccf0a52ca668d481cd310cd2944d9a938c489590a10c338d4b11517e3344e8d22622c838c95aae5dc4d8b3302284a393724a52d3d15954c565331915c4549651124e4b5)
(k 8 28 0x16a4c4cf2d614a928d122e514a789b1373349592318230cc186955c0b531c4f88b0e621c5186394a4e4a284b9662a23e9421443395913a2fce303044acc71d44a871b5245c9b93904335c5994230ea2868ab227467a020cd12f33c4e9392b248ca29170d74047718622c6b2d47188f30253c468690f65944586b93a1f44f89b25621c518d12461c6668c31013047f05f9665442f87310e3444e88b16e28c348c7182202618b626e38c2d93d17e2746050122418653ca99421c66789d51c35ca7a662ba8a8a9))))))
(br 139
(br 128
(br 96
(k 6 18 0x9b9991d495a9e50c418bf03b9592bc999ae24c0af1d49793f624a11562cc24c8713a15e5d45f89d15612c5b91216624ca78c30b42349b15217ea2861)
(br 97
(k 8 23 0x8f2bc770a786ba063b829c918ee43455d5b0fe29e8185390d07c5b95e52836aaa206a58998c493912c1fcbf1362cc2e94b34425c930a794e4acd3165097284610a795e4584789c8c26383094f29640c418bf1ab35c12e184f51ae2fc5b88e4344993b1032769c93a50c074752aa81853ac61ae11c868ee18b2fc710910cc2485f0fa4ec2947a91e344438731362dc344d310322c25cb30791a6508958a531d7f029c693024e86b0ba1e41c84905a2442f84d0912cc388d30fa20c4d88b0ee2848d)
(k 8 26 0x1dc2fc6ba062ac29e579232a42a49c9892aa4ac931ea28a50c9194b2666886896e1592722ac4994310626c8193f5953b0578a933c4ecd70ee29ca589726614e8192b6ac103266a28d716e21c9589b1165f81acbf2a42a53b5fc2b2819335fc9987d122434398a72b26acd715e5bc8a94b1034e44558113355c6893b27417e688f609d2fc2ca7a9a235c5b93b2cc274610689ea52ca192b2061f4488a713615e2cccf2342a44595525653c2944b10333c3d8b28c26385792f0c098e2943e9ae1ec4b8771ea2cc9d94215e4aca78c719e2fcd3)))
(br 103
(k 8 29 0x20617325a978939de57449d892ae2b2818acb22294da93b28aad88db0221aa385f9ea334578c71d216a39ab63bc869373022cc20c6b94b50c56d6f14b4b435d1b0f548c2d46ba06a0848cac93a48835c25cf556c8d9033065dc9dafe1593d486a663121ea24cd72665dc488e91841d421a1ccd750456c6ba5e20c488dab222a42758909113a6884e9de09d5a4612663a57116f282282999034e435c294892061ae3e93b1ea3342d4978ea22856cf51de5fc50d471061ea5990d1d24e4638d12662a48d0689062bc066aa8453022fc4e8a51d40e67a8cd1ec624528b32445a8488f515b51ca79454dc335250f50772bcb389b11e2ac274a717e2dc1ed8928a0f627489322266529ae1122b20e2578591665145a8494af16a669ae1ae2cc2c8b520c2bcd10cd0c248a8219a15e40cc393335c638831a22cc2cc91234244929520a52bc9d9d214a2d4638af17e49cce8d12b25153959449d15)
(k 8 25 0x1731dc6892b2824dc558a916e2fc23874829c86b32759431529997f1551555054f0a718429c891435a450499a8a12b21a53a4e04ea4e15730c5fac6998c709350c5792d29e51481a721269d8ab87d33a23cb2941049986514939994343ace90b8a8ede9430b39435a43ab0212b4349b9814ec04ece94ada95c4c29228a89d828e969862cca7052a664996918e284578a91032d4609ae16a16951ca18b28c30f246d0d322494143094a789151c1ca8216551c6189a15e4e44394314a28446d252b65fcc4969191685710a11842bd031562dca727666817e30d692e22dc5c52525653c9199129c3088916617ecc9ea061ac68a9a91ea1266b93929e4dd59)))
(br 156
(k 6 18 0x49d5738c6894514a60c498a12e64b4a388689294a4fc4992d1a656414a9392533c4cc9128a818a3a8610d40db5092a1aa896510d4047a92b)
(br 141
(br 180
(k 8 24 0x152aba4a5b8b32ba6b8834f43e93b1a614717e2cc9d3725942753d33c3d43d5470d268867a061ea50833cd49034f4448a12d41d47a92615e7586b98224e15e23cbb8b7316534b89431421ea29c518c11421fca687735d3d0751f44992f30c2bc2e66b99e54ca09031864ec4ed472ca3ad510a092733c33c59a6e2846196726220ca504e84ea621867aa7a958a68aa9060af60d2b050a62574bf93d4bc499730c140c2bd3f2e221a4f547057a4e25eaa87316620cd593f2e6689431313064f4a89732ca4bd371371064fd3b095aae5443d88d25e5c4518b316e5ccb293b10e7786193724e4acf50d133ce3068a562d455cc316e18621c832864dc2dd3b2ca33d15)
(br 116
(k 5 11 0xa54eccf18649c9892b27a24e5c449cc345435c988832562d4a92064b449ca1)
(br 153
(k 3 5 0x618931423347a93b)
(br 196
(k 7 20 0x35c2245f8a0a6e678699d630c5453b24e1ae988a89665ad31504be94d30e574b292d2e2344c299eb781d4cf24c25a6b9de24e41893a562567a8619032d64ec30d5503aaaaab97f11251cae9650d1186334868cf24aa882853b5c4554f538c262a087aae2488b98ba9222629585d5311a49f947112256b895d2ca4ed15)
(br 149
(k 6 20 0x988c1282578a91422cc5f8a09512a62d487177282434c314129449d370cd5c4a38910cd35c55ceb1a71c67a861a5acc89d)
(k 8 30 0x10327467a7a2067187a90351cb99670cf17e5b92d09e9ae9b89696619e5a93b1a22e23d40af38c4a95355438d471422d455841a822dccd2862cc2949e89f96a54cbf01a4af16e3a8bf30424e578f51423aca18ef2240a12e6989c63d4b595110e54ca18891d651c7f0284cd11230d3d35c4c4d304f49894d0b3544929ae61435c4a87d16654d631c65789883d1c65285b057492aae2cc9790335caf9371dc4c435c892e623c778b530a38ca18bf1662a5551912ca2944f5a95c49699ecc83bc5f89ea8e59c9b98525ab189d10312e20ca18ab16654cc09852fa61c8692526e50d5735a49ca39651122e64c486a82678c325a1a45089e93a6b854ae219a7593b0e33d5b90cf0ea066aaa54cc0943665311ea5c44e8b30af3bce493b1d64982bc4f5271552e69889eaae4b435c969653024dc939911d4cf1d64ec4f4f50b51ea498d31863343089d1a248815e989712a515))))))
(br 134
(k 7 31 0x2bcab94b2a25c414a8084f9a22d5572a230c779c620cc397b11649cb189da964545189148c998e90939de508999ae24e9689797151c19e93a6e0b74044e8ef24e75828e3baae5cc758c71ae33c9b9452a21d4a1ad222a4982d4684b299e2752728a1c661d4f15619e53d7f18230ca593b2e25cc48892a6629ea88a7a02504125685274c453d4310148c2bc9689694a51d3740c2fc454a19232d23a4498d731c53d2f24e2852b)
(k 8 35 0x574eb454438911a63441d62ae77a62594a28d11dc31c9329e2cc0c73050112b28a8a89593d244bf877a8e9b89794229425e498c10ee9595b286534a29591d224c9e88711e2fcaf0bf25c6396714a53c598a130c48d3f0ef4ec7a88a96317f26e15b4553d256578eb1ea284a78c749c0a114f2946186f10e52ca28832b64fc93a0634c30c9f156345231d614a2bc48ceb55c2252b0ef24c598f529c2c66399a0eb45495a6626e48cb7047a9e6784cd150b1a62152a29272bc27d6512b24c48d3b28626e808a114a3347a94f28e71867a4a2c62bcb886b4b46b955)))))))
(br 58
(br 116
(br 96
(k 6 22 0x77a2a4fcaf88926e4bcb592d1266b8b70c3133655171762aea78bf07727c558eb11722a91891a4a0c345d0b06196a35c21c9f2ea27a4ac3e95742caa8792762344a92d1422dd27)
(br 90
(k 8 25 0x11658c639391d627cbb28e4cd032ca19ca892f02fc911162245187f2ee6b8a127657c75a3625e1149095b21a50ca788b13627c758bf2a26193f0114998932ec98853a7a3ac43a3653cef13327a9389396e56431c498c317e8b85da4610335c938b72a254c3d8c332c26c30c1a4ef19c9184ba3628c49c8b9672464dc8b0ab20c1dca70671442caa496e09b3acc70938ee27cac88b1ae4c4bf0b21ae49c8907f32c32c8d9311c41c465aa230e9f8639174ed150bf2e24bc2ea5552725e4dcb4a7a24c2fc510b217e3085ba2e12eb2840d272565cc3395727c518b890314655c499d627a49c6592b22a1f4758a32ae38845cc329430ca10bf2242625f9765450b)
(k 8 31 0x25e21a4bd031d613e14e8088094a26c559231d62dd21097a664fca397e1ae95851ceb27e4acb18512fe11e458d70a6638b70f620c31c9b25614e4b8770fa1fca10e21d6558891334ec25cbf2d28b835d1756417e81a6229e2fca48a349c49c6548195945c86943256524c31335942c66187111e148908a75d44053f0a392130cd310122ca50531843e85294626c558bb0ef20627c55a461764492220635c998bf54448c9f8ab1ae9e835cc72342941228b9ae4a88b99e1ae4f44587f1064ac9d8978529de1fc4988b1862424b848a7a23c229372be21cbb0932a25f8619d649c6983899e4c51b08906f2be1fc9b8892768d99612140c938450c21bcab81224044793f29cc39c936a1cc418eb24e4ac2b28092e61a2e09394a5644f9864d8a488b94249c9896e16e4584c4ac8eb26e22c5d94a498285b52ea244b89592a23e8699122364686199628c2dc9519e85915)))
(br 156
(br 122
(k 5 26 0x5f9892ba5a4b88d334222452a4231ca390118629e979652a2819671962dc4a8cd1a24fc7792b)
(k 8 27 0x5290d2953349c38c57a562ec2fd73196594a893b43c294a710f29e32caa96f1a26789599a24e4ec4e9de25649833c718a319693ac60e326660c688cf49c9593b19ad48489474b49f867857a1e594a894f4bc51d43030d2714a13a87951434a195d12734466965266ac821e528d353c2295d1a222c558a716e51c9f8cf35258cac92d4040b74053b11233c718cd20656ca192748c25a939d62c238c6794328e4bc918ef4844ec2c6618b725e3ad3314928652c668b9b6a0d23453b1d653d0d0bf5dc36ab189d07f19a345271635cd2b08d25e2ecbb8d11422bc8185da7614ea79122664bccf15514743589143256234aa97109da66618959435dcc48cf60c4cd590bf0348b753cb18bf332644388392860bf58ca799d2862bc3bac2276aa8bf8a55644ad5d30c558a799e3122ac5b94f12a68a022c240c9984d94316e9d8b399a11e758cf05fa024cc448eb55493aca13b19e3aca549517))
(br 164
(br 52
(br 138
(k 8 24 0x12b126274a18d72d626c6987d0c30ee608831ae3bc7d0939825784907d19c4186b93e1264d8bb04988743c3bd5913e48827cc126650c6589b1a23d96a0c12d4e317142c43cc70d724e34426d0b2365b84d8d103d23c1884710634c6385785a9de2ecc106b2dc8090d45c15e4cc8592b0be304359863c8344cb1a62ec6b91718e4a830cd12164ccbd90d2ce49c3c89f0fa50c6b8831a631c5b8953ac22e2dc6ba4e2444e95616e1433449ba2e21a938e31a635c4a89399624e8587d18e5384e88f15e58cd49311565ac458cb13629c3c8950af1f48d0c71821366a4999ae5a4ba8d319624c5d87794e23c35c878688e349c49c872d22a6ba8938fa57855aca2764f86892216e16a50cd118e27c479d60af1f48d0ef1ae4cc5d8a71a62ac6589f16c32c950b542c89)
(br 128
(k 7 31 0x12b0af19619ca193b11e60cc32b22dc6b897a662c68588b14e2ac43cd715e5641885f0d61f44187913634ca192b15729c33852aca4cc2450d30c4a8891a221e29e619572ca608478c11a210c69a962ac2c6618832b235e4d8950c135c4498e09d11e618ab12a1ec448c115e5fa2e13a594a589126632cb88d33d453d2d12b29e4dc6b93b1562dc818a721a988eb)
(br 78
(k 8 23 0x4883c9864783093621a3d51708f4349892b30c438bb29c22e538f61866989395638c12729d1b21e658af11726627c8696e1c64cc658c311b4c48788a28e0f517e6194e1865b9a71175c44c52b0f624e6589593143c30cbb0eb34d0b05fa3632c4790325e43cad9171a692832c618520ce32d331765a87d13308ba9e4bd471de1dc35c9b14f4ac23c910b72ac30c718ab12a1dc9b96512235c5b95e2366983ea1e29e0ee0fa29a2e4cc5b88d9c65d8c1861a4e859420999ae284a796943c5588f0ab91e4ec1ed0f26e4bc2ecef15e3d51b11b5ac66cb724a9e8494b534e21cbd8730ef3aca7824a61a668793713e40c988619c61c6b28658bf25e2ec479431d6256b8a161ae1ae61ab617e1de8d90f4f4c1)
(k 8 29 0x2ec939332b62944cc44a2e16cbb9373bcaf899a5e21ca79030d709117e3ad1b18e30c4697729e4bc68a8e42c6588b90349d650aaa163c8950cd0114892ec618ab1a249c2452f11731c4daca14e6585296e27c4a9ea2864bcbb89f2b642d2b0b0a3649ca105a9371ae184a70a52aa85852afe56cb8885ac6254468790c30c25084cc638c308a56dbb21658c3c8d710e2344a8ce19a65a1a17643442d3725657d0f04ed1b2bc6195913e1de998c0a16284c12622c637a9d9812ee564ab94f21e40c306b2a4e4bcad8438a14345c5332622ace309f25e24e38c46cbb1264cc978d7594468e4982114304b28f521c45d0f34a928878858ab10b60d272be25638d3b10b53c61c9995f6a457d2f1675647a887887ace6688798e23619cef03385117e8d93b2b224c7590324e27c608c325e53cd7049844a1ec0a4a10b16f35d631ea4cc5f89518e3069b95f2ee1ea9786b9d6564a791e9e92d))))
(br 72
(k 8 26 0x27aab8b185146c33d4b1b93d42849d26212b30cb294712635c458cf1650e6174558a11128ba0256c0a28d887a2e51cef112b193b2a61e4979590cf64cd78c32b63d4809572562364e84ea62c485d9d62029684e88d99e45d271652022369e84993a1de668a119613a9692b29e22e758b29ea14e93a663162761c94314e35c5188f26233c61827c391dc2bc2fc391e427c2103b9122889d046a764cc46d2b1ae6583b9171262bc2dab21124aa2a28e45c9b8cb18643c45d0109d4b429d5b0c349c45d3327a144308b283d9125a8c49428186186194a1125a9171a616a6885f9d61120fe658cf0fa25a979171d653806ca71961a88f18928443ca30988925d88b8bb2364ac519ea85881915216334b28cf5c43725283d96a32c5785a986254668a11d119a2747d2e21850d)
(br 48
(k 7 28 0x2e97e8b96530c778538bf2749d94a45429ca30c720c3ac8f0a733c142b896e3c88b028c792941092a276284d311a256668509822ac5d8b50438ee334168c30620fc2a88d13a50cb8821126284d105aa62288c49ae1ae49c8b8cf0426a44a8bf16e3045909325e45c9b92521a43c818cf21649c8088d1362ac539a9262294e88a1312176288fa0a52fc6b8cf14631c8b88d12a2ec5b8cd0b25c4f5)
(br 80
(k 7 29 0x13316a2dc538719865289d0b20499c63ca621316245b85918e5c50b0a54b460485a860c35c4969b940429e8093b2661fc688c116a35c2c8bb13a42c93a2e21e9e89e85919629c1cae235cb495319f1dc6392d26e3bc978b8a1656c71b62182a89cd1360d71644f92f25626c5a8c707232c2e8524c4c4821e6c58125632c5926656cde89b31250c52a4a3444948924e2a89d8d724e45c7d)
(br 28
(k 8 25 0x2163126e49293b43c40cc315e4cca527620c3b8528ba2ac5184e8c332d2725a21e42c8d0ba9123345510d12543d5127a404274a8866aca13aa99331ae15e7593b08a131274c30a5186858b28892342d53d46c11266a2e1a22945fae22ca618a52563bc4691715e2ac518c7176334448d7624e6895917644b48452025c4f508784e98613a9989b99633c2fcd11a63d4468af1e4638cd1ae2ac5d93d16a4055908696a2c8779312e24dc698cf18e2ec558d7092164689170aa8a8b19370a51ec1eccd20649c624a712727c8b9150421141d644a163d445d01186234989712b22747d)
(br 20
(k 7 24 0x618592e246c8a85d0f61fc299172fc638f232c5fc7f0aa0f41885911e35cb894e0f24a88b1a60f230c879712761dcd10229961342c8d32765c44a8d70ee3d4638d12dc11e29c778cf09a34c448951ea31c7928c22c68976112288ab0d714a17c439332861cc294511561fc4d90313a27c0c82d1864c4ac96a131144ac90325a3d4538c30b22485a8fa165224cd)
(br 184
(k 7 25 0x4eca19c51a62346b8513024ac538808fa5449e89996a21e9292d12d25e2fd0d11721a1f4578a71ae2d45d8cf27a594ef02c917093274719891de27c469825944da2a0f23029da360f21f45b92d0ee26c538bf18e858ac87d216404869151ab294eb032cb50fa2fc3b98613a7592515e234558a71366a4288a515445cd10792ca668f5)
(br 102
(k 5 28 0x1172244f8a50d620c4d88f19624c7a9cd11a434108791c6c49b10220d44a87d3924cc1128d9a24ac2c93d)
(br 96
(k 7 19 0x894048a96562485845c44b129393307930c168b29de4dc8591e4c4d8847895404aa93d0652d4688eb25aac82a84558927a20c490a2254d89ae15945c968eb2622548d8bf2662d493824a2a24c858a31f44e82aa7188aa7650c9b9012d629a9784047745c19661a1624e7592d5649591b1122c925)
(br 172
(k 6 17 0x1ea4e9a2554ad84511740443ce310b4b4998689d622c6c4a31a62668a8879830454048a8ad9de5947a9432a622a5195525a6187a89396e2bc8d10d31c79)
(k 8 31 0x49424e0a2d8b123125193a3125b9331b97242fc952a2734228274a30fe25c268f512a23643caf11e15e40c378951265344783d2fc2e8928a222ce4a6240430d1504948a9b1276988cf2d661d890124dc999963126384dcb522e0a2a994a6792b27a4042d4bb11742c8a8d30a56c419cbf0b529cd485a8f624a4f85a8322ea4a8cb0de1148909d0931ea23c5f93d20257858c791c63aca71a610425cb715615e248c497630c5a9a20b421605d912c493b26642d5126230c8094a49cb491527a1347a8d113a2a815ca88929170af15628c498a51445ac8b90319e554a7925392869432d44949f05a3927a86892a449010421769885283230c4eb020c495e28c790618a719e1bc6888f2753106235c638ab176154c084923417633cb518e56c2d50b0cb2fc16a674699032aaa887b1049390d22e1468a90112a29c6188d0322747d05bb024c459)))))))))))
(br 52
(br 172
(br 96
(k 7 33 0x3fa1e2ecd70e621cb595d2a638c32c81a6262cb28d10774bcb3865c9d53c9b95b28604ea626187d48c32d0b25a25ace89ba2e2762ba6ba0221e38c5d90119645cbf09f103274931173ac3acab09f33440c23d0f08a14c438ef0f61fc45887a4e67475853c6b87f2e655c779152351725a2025589f10f22e498d117e57835d3d1763aca18ef16e60c3e92d13756c688af1c634c559015540d479)
(br 70
(k 6 30 0x45d3310e1fce69a126225c8784ea7a4849388313e26c718ab14e4346988b10d3440ce488bb42c34d01053454122688f210b344b70d122e4045792a16e12666aba1a23e8c7)
(br 104
(k 6 20 0x22ea9a5e1fca595b2662ac538aa9c622e85842c6b49c2fd9d10b4c42d49311750c42ceb13d3d442c878e32b65a45b9274344047d1173bc286808b70fa49c988cd1ea38d21)
(br 56
(k 8 27 0x71852a0224c295530ee21e5f871a4e3bcc3030d01294869371de8b87d21e4e9431de1fc4989110f42c69ca7a2e5acbb04bd216545ed1714f6ac2952324e50d3310e2161534046b98663825cc320c31c5f93621e0a642c8792710626d1710f24e9990121a21c63aca07d40450c8693129e48c9d2542669399612730c24e8795e2ec9b8771269e85299a202286998e32ac59466aba1141568b90b1172fc438eb1c61569393d21e13a9190d19631c4d8af22c4f5151230ab95e12e659032aa59443877a2a22a9d89da66878d71374844cd430ef3ac53d17091a1e54c90887a9e50d9d11521e274489172aa35d0d090a6245c9790d18e45432c7742cb5)
(k 8 24 0x404af0be26cc31ea27c4189506b31c8681a94e21a9388b1a624e4dccb1553346a44f4b52b629c5286597e594aba4e2d4b888f42c5586b88698649c5593345c4352d13d3bca180b632c288775849d0cb2d49b8d4a162ad2310b34c48c4dd172ec5842eca5196404ae84915e4a891865a166692226e1864795b1562d4244b092321634c2095b3625745b94a31c5d8e30a53d4a192719a26677a4227a1860d72d50f22e5d4b28d318e2dc4f5431c6255610820ee80a2a21e0d724425e819832768798632c30c87840c1dc9f2c64ea16674afa4e10b2d5150bf2ac2425f9d61965b85f92a2026386547b14e5d85f85aa2a31c5b90b05f922455271ea4584ec9117e3d4919de18623c4f8b72064ec4189394e71843cb522a31c478b72022555d4c43e859)))))
(br 60
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 72
(k 5 10 0x6ba06ad8b0a2a42cba95515617e8088a86b4ac338f5)
(br 180
(br 138
(k 6 15 0x32cb52bc4e9430d72ec638d30639aeb98989262629d84f9c613a2dd0f08b9a257c97853a622c66b88f16e34c4e9d6594468c3)
(br 133
(k 7 17 0x6183b8cb2063d52715545c0a53d51723c4fd2111750c24e50a5e2e655c638cb2063ad0d027469a2e31d5516a32c6089f1832ed650c32568788788f26e484bf9434f432a4fd2722e43c27c87a561272dcf521cbb13e40c618872ba344538b71962d495826cb51863ac7a89d11e2dc978932429e90d07d1a62ec45917126448759825f8978aa93d2562fcf521a48571)
(k 8 24 0x7aa2e12b0af40c27d631866b96508b94213e5d861ac622e5f8caa5632cf525ea3845c579767584bd172563d5251171373d4af89f24a9d895a4e28e9887592b2ee4c481a1a22e07f45c5797627c5290d0b55949f99a12711721ab1a8e4ec9889b9173ac9f8a3a5e27cd11632b665430d2526260892830d4712650c6085faca8d8579a21fc4789f1312c697851d1b4fc6555b38c2bc4ac224f51c619698a361768b85293e26249d0d0938e346c9f9732d44c45a9821ae45ccd0939eab286b9172e24ac4f8cb2a65949f9274ec4348d89d18275840cbb56d6f0938e218e2ec4d9032a658cc31313049598712a34444830ce3334262719655bc6b95d22e4ed0f1431822744a8b5284ae9372d6114308951562fc44850a4e3042748b16b2d49f835cbf1262e261b528d843c43ca12862d5812be4fd2513605d87b2845b89f35c938c73d443c29c33a4e26cd105b94e1264e9d621e6685a9034bd3d)))
(k 8 26 0x6d03e88b1ae4844d8d140453b022d47791b24a2ec529152164344a92719a2b6454b286994e48c2852715615e9289b12738c478931429b8831a6064719532465549294f65443ca50ab9761c68da7614236895071a1e6689b8b5182334aa89b40c2ae939230e354ca793b2b6868608cd12731d0b0e49bd45c878e313e25ca98d32563444d8a721a42c8a92112a80ac212a2eceb063a424fcb38528cb48cad90b23643c8a8bb0eb4ac6895312a2349d92716a334e69255d42ecf5))))))
(br 44
(br 80
(k 1 0 0x55)
(br 96
(k 6 18 0xd71a21f44b8e330c5f89f26e8789d9de1e424c951d613a8b89d9172dc22ca984f96a45c6895e1372752d564564cd)
(br 48
(k 0 0 0x0)
(br 104
(k 6 24 0x2fc5a95724e5792f09e1e44188743c2bcbb11e2346987b16e15127ccd12e27a778eb1ea053274274af19a8b84e85d91e49833c478c345c8588d2622dc66a42ac889)
(k 8 28 0x15e27aca97e38cc31dd172ec7a9212661c6858230430d6148cb0c328c15e2fd950832ec118930bb4cc5302fd0321aa78ef25a4cc87813c7a88f2ed170c328c65b622668a82fc4f11e454659271d60a4519164e84507195e35c9990d22e29e4cc6791724619e7a90b13e38cbb09b93a21c4b9464547d0920cf22e19e819ae1549985d9861869e85fa1613e28c8196521671833c833342bc4c4c332c2fc619d65a845cc311527c65a0204fa9eab8a320242c5f899a2a22c2492a1961545789f0fa21c4792d1ea24c8088b91a3d8e249412e45c328eb4049682912634c8694326e3bc858e319e1bc998619464793a2544188b0f63c849d3124a4549191b1de4aca3857a5a12c2a9170be3ac3b8930f635c3e88d12a6045d8cd29c202254658a71062fd590af594968d7302154268771ea5b8879212ae45c778651012423bc404af3721354f25a454a19cd1b96c571)))))
(br 196
(br 184
(k 0 0 0x0)
(br 48
(k 0 0 0x0)
(br 138
(k 6 30 0x22c871c658c498332164bcb49652d47595b104654390923bc0c8910916446050111a2546188f090961244608c308268880b52009304908aa0675516048b9012c229cba96511a44a1a27498959)
(br 113
(k 6 22 0x2c6a7a1e1548d83d85713e8189b10f3442c25a99a1144352f068a4e858585474845a4f505519a2dc9291a21e808528cd25489042274254688f514aac83342a9124043e9593046186550f09a30531)
(br 96
(k 5 23 0x22e809912bcb08412aa42c518ab12a144090922841086687230c5a8ef13a1f498959)
(br 80
(k 6 22 0x51c9114e8b91b21a43c85857aa21764987a83d1f40e41f4a32ac45d0108b9a626c6b96e1693d4a89a21ae5a827cbb05d3bcad90324a0aa8b8b70ae2d53b00932c14e658b749c891864c44e821)
(k 8 23 0x878ef33c658931763ac8191b0d142c1226887d16a46c22e4ea162a25d9470cf35c545814dc2448d12d21a46c6b9471766e4c087d2542442acb514e40c8592d11a24875a4a15e2060d75851b25e17675853a4e206ad8a8a164492d18652848c23caf24e2894f2462344f886a16b084a9a12a2aa95b2ca21a1c92f32244917334344858bb0af55448877a4a7a82fd1b10d0ee276878f511a5d917216958344529032ba234d499d16a14ad097d29a5d48911b4944e90b48414a9190325645c8688192112145caf21e2a69d8d71962350112321e134909a14c42d61c89396a32cad9652762ce7a92f2421bc2948b21e574c88434bb24243d2504127635c5787d25e4948daaa14a4a82a8f53443025a8669ea5844787d21a4ad1710323569)))))))
(br 212
(k 7 30 0x242988af22a5449d8f524645c778d30bf4dc0d6809a213aa78119462062bd0d09d2463448b87b25430c830a515e26c4196e10349ccb115126336818d324632c518ef19e15e5b91e1a22bc8b8818cb104778cf09a4688b903146638654b8a4645c489a13342164e8cf16e4ec5181bd171d6579330f530c45cef18e2ca66aaa3c91b0c21c45a8a1)
(br 104
(k 6 27 0x24e678b718650cad8ef0b745c418eb26633445ca717e24c469210cb2ca3ad0b0af2422fcf556412aac9820843b8bb1562d450849)
(br 48
(k 0 0 0x0)
(br 96
(k 6 26 0xac95e28c778eb28e4ac328710ee20c4591a1c6404858872546b8cd09527c998bf176604559251422745a87d)
(br 74
(k 6 24 0x478a52fc5187b16e15e6984f99617e879151e4564490538f2404c70a722c404d085112223c6b8217344b42751730232db10cb1141e55d0818f24349e8d728e4ac8d89121e45ccd12716e998ab1761f4388a1)
(br 204
(br 56
(k 1 0 0xa5)
(br 32
(k 7 29 0x3c97e49c26d0f0c345c999250de15e2fc531162444c4cb033ab2a1829cc328c43c489de1964684549d34c1012bc791961bc2292533c50c9886731c2fd0d01215e2885d06199629c4194709a1dc7a9552dc6b87d1563345a8a1)
(k 8 35 0x8b90117e0f65288321e54c4f88f0878871d656ca18a7a2e808ef1174549382bc3555432c910988cb32255c9d20245ca1a166184d88f21e378aa89f4cc4585f885986404d309b0ef2165388328c2fc7188b14e19cc702bc8a8cf23d231d64dc8688b22e29c8584ea5a4cc7796e3c898aba1349287d16a2840b1976528a11ea675b92aa45cad8eb2aa2847790f24649cb2893ab63d9531ea112a883da4ad084490f16a4f8e32664f414a4493d4848a893a1611449c9d09d53cec8684a74c413a98922157106306328c74c41891733a5943595109a50c58caa8cb3d45949130c21e48cc326621aaa8c70de2ac5d92b1ae45c9287d16a28591077a9e5448aae20292fd010a21c84ac2894a2441a87d334284929d9322434ce9c13022dc2896126222e4e90104e94d4c4a78a713e45ce699133a22ca195b30c13a1ac7a8f2494190af322b88274c32448d)))
(br 36
(k 6 26 0xaf07b584bb1ecc89251694ecce8f52165284525a1dc658ab1861c851302484048210a74c45648d27a2448a901)
(br 28
(br 40
(k 1 0 0x117)
(br 184
(k 3 6 0x1ec5189d21a334a8915)
(br 208
(k 7 36 0x2ee434759123d99510d4bca989f11a54496897a5649cce9252420f6103434ab93b1ea5d92d24e286908210a727ca892533a52849cc593b225b932216a38845cb524a6443888d33c2d4869c630c9e9331174044888b9210e22d4cd1de7649189d1251868791517f21e405311911c60cc388b528e5844f99d2424f44695526230c4889d22a4cdc9)
(k 8 28 0x8a94f36214cad8e32a258c13a5fa1e574268f513115e4cc7a877871a6250cc322ab085789797e80889067ab2698454c328c29c929760892ba3d43f9431ae4b4a7b726742090126230c8b92331c558b29ad2d423c8d10f2842624e8c324631cda93d0c317e8097f28e2346b92b22a2ac5d87d24a46c5a90f142d2829cbf14a5fc27caf11a1f46549b95d244d292536a4f4639c915651c6b8bb16a2844c5014844349294f2b64549e95533a10498901122275d108aab24340a315e4ecae99d4c4868cf5650f1554cc2fd0107931c8b88d24a1f4958d73922ac5d8b5142c88928e21222d4cd))))
(k 8 31 0x910cb0cb29c8194322e3d48693709b22e67893a663bc6984f8c32424547790f2626194326e4b4868d30961cc4d8d63d44986190f2bca786196e16e379172fc9d08791aae8538c326e21e8094322e3bc7183119e4ec434d31263340ce808bf2bc458b729422e528a719a4184548090b29c5b94612213a57821e9195b2424ec8593325a2447a90312f27c40ca722e1ea77857a864e98633c5188b23c294334b392d1d649ca7286554518cb10623c5f98e3c9250fa1c45a8a1)))))))))))))))
(br 82
(br 128
(br 139
(br 116
(k 6 21 0x4fc5b9230e623c4d8832924e43b8b333cb795714228616cc32562565f830c5f27627e6ba060bf30d4b05398658d330be967116618a11562a497)
(br 172
(k 7 19 0x1ae0743d52f0a664c3d89b0911761e43b83943c0e4b319e17c9f8478832765cc438410a63d42889b12e33c8b0539861865994312e1449b8bb1ae5785d9561b943c8185f15e5f83c8c303e35cc70a715e31cb70712cc3d89b0ce4e4bf94f07250c3e90329620c244d730c2bcbb11617614e6192e23c8d)
(br 84
(k 6 19 0xa184b1acbf2b650c6ba8a17e1aac61aebb8b7a9e2742bccf0cf24c35cb30638d659c599ea0d65d85d8489669d8818bb23433c8b08f13a2bc3f87311231c918bb19e2ccb7)
(br 204
(k 6 19 0x1122dd491165d8a097e3d45986798e1f4ca8638bb36a3d43eaee1aeba8970391e40d63c8d730c50453d611c44e4a12420fac0971)
(br 56
(k 5 10 0x58c5dafa9db42534af12b6ac9f8ceb0a31c508a0a0618658d65)
(k 8 21 0x10f0c314e639331562fc19cbb0520be59c5d1711864b857a760ba458b894218e478a089715e5b81dc8918640c478f52742bc6190d29e284298ab1ae2fcd493b2fa23cc083d97648843c3d08e16c4d8830be0ee58c5d05d455174bf0999763388f0f551c2fc790a2a165b82fc7916e2ec970c716e17625c7b11e42c5948b2840e65b91a16e9d84b84792222c418488ce23458c77035ac66b82a8912ec2343b95e11e9d84588a17e7a8868471ea50c958a711a1049d89b0fa4e986348be8638a189d27e5385d9ae1ae5f8b596e348a1a82282818878894ec23c5ba9e1a46190305a104048295f4e087929234a50d651664886b9772822c25f8b3122288b0b221655149d8d717640ca499d0bb2246394f27e6ac3905153435c5fcc721a2ac0726b97659c0a4b30bb1442bc9f8792fc4cc6b96ec28276308292921e56129a614a2859aca4bccf05d0638af1762dd6324234895b424fca699128539))))))
(k 7 25 0x638a7224619430c326e4bce928e2ad0328218e8693f1572dc59863a1612342ccf0c71662b2618891e42ec3c9c618e2cc6b95218eb583c8e94cc3a48593716e5f84bca1a0635d3910315e2cc5b9450c22fc538c31c63ac86a5a0f24e54912f10b4dc9ca560af9869588f0579529185797e1869c857ce356431c978a218623d3b26e0c31a4d712b21c4cc8b09da565985996e33d0f))
(br 78
(br 84
(k 7 23 0x144438bb11a224328929066b8b30bf2ac8789b0f225c4487f15e03e8d2d49592827192310f42c938e217622899ae224a0fa35c598e24b44949326650c35d7108a2244d99e28e27c9992d24643c4993b13335c5791e1ec35c5d9332dc2dc8b)
(br 28
(k 8 25 0x3ac3885d8d743cb49591ea4849b8619de14729e4b4a19492d25c5390891ec1e5252b28b861a3612638a664dcac92323621e778ab11229c5a8ac92540c5783cab6c181e53314e224a18879de0f246c958f514643d6726e2725aade0e2266564bf27621c558af16a2725d8ef26eb28928ef09313b1e444a1e1868d8b51ea4dd5126207906330d0f23628ce32162722e22761dd3912650492969434a192d24224a266b394f2b240c9694928656d1703ca2e7a8909460e29b8ef23642c5653133c2bcd309996a45c594712b242c9886194e2922ecc98aa22e2fc6110d176624ac8ef0c2594ab8b52062bc9b838a8e33c98a1e4881e5710a749c0e25f87d14e46cb4abe1269d8538bf27c1c42d87b0844ccd708da7648417e8da8e56c9181e4bf4342ecb507138c1b21613330c0ec7f08f25c9284508f1ae3b8b394e0fa3d8b50bb2251703e91751c6b88ba765c4478b52bc1f45f95634c69)
(br 56
(k 7 18 0x266224879ae20c4f87d2ec1a52311724a5a4479271c648d412a22663c85d88916a23caf0af4343527188d1462ac4987f10623ca8a3621e8584491733c27c4693106e35c3f8ef25a24c4188f0d21f4510771de5981cc6b8d23bccc8eb29e144a888ba722a2998e309390360d0f1691ea8583ca9a0d24e4ab12733cbf)
(br 172
(k 5 11 0x85a1643d172665f8af1e4b89390c338c5a8104a722e2dc43c5333c6b8bb)
(br 212
(k 8 21 0x11b22440cd71864ec9880908911b2826793b2b6c4861ae205ba92448a7ae29986192f1ae34d2b1712663d4d096513e4c4a8899a3635ccc9212d2778999a143c29c484891868584ec7798626cc48410fa2243acd745c9098925e4b47a93726227c858d32dc1ae225171d66249897e22e57842c4497e0fa618b718c55885ad23485b8c338c0d67787b45c4ccd70b62bc7192508d9ae818a49ea0f646c7d27226e4952107d42c35ca306b8d28782825b8aa38c859650c21948193b434891664c4bb)
(k 8 24 0x2fd3318650498a3624a53d0f08919e6b85b8cf0af43c3d8a49864dc7a8b7a625052712756c1375251b11e2bc9f8d72b6544979d60f67183d49c9125d8a3877a664344cd3907b38cad8999d634d2b10f17611e718933224c47a92d10f3bd9913948c0c30a210a921a50b11b484495690790c32dc23c5397e256244bb09142c2e21a549139224272679664dc4cd2b1561225a848a1630a5d8ce11e2ec4b93b0a22ac598bf19e1125b90b0790842910f0f61449c8f52d227292b32928891ea504a78b326e4ac3482913743c2590b15634c5a8bf1760d26b85f91e0a24e44485f91e48969585170a197635c8789b04f9391123c90f1ae5f8e326e116488350bf26622c418a727653c9b8e328e208b506b88333ca30fa19e9883cae22ac4c4928f530c2248f0cf34d03))))))
(br 168
(k 8 24 0x40ca49472568689d8b19d21424987f16e0f529c958f25042ec5107133d1b07494e2eceb0818f2ac81767793729e31d491ae40c6104cc969ae2ac578b5186564a58b717e51d0d4e40934e52b10e3bcb19592364dc918498cf4945249da8e5a50f0c311a26e2bc43d0d27e31c678b71e43e8712722064cca096519a4b47794f24a3d52f0af48cb49c629253c1e50f19e56443d2f32a0f2a6874a46858a08510cf43cae887a9e3ac8188d9ea206868d48f549491858d1b2fc678ef2ec46d7f091a1aa7886a8a2164193f1474bc33c9f14543c33c979ae12628238c8590e95895875a364947787211b33c35d2b206494510a2a462563ad1b2ac35d4d1372563ac818e321a9d82887925e38c8592b3d58903d21e9982c65f8579768d94d21633ca28b7067b524ad232767484950f14f21e51d0d4e489)
(br 178
(br 48
(k 8 29 0x24a0ef46c9b90b27652c698f528a2362ac939aeb19de31c53d471a62fc4789b12649d171a41a50d1250d287a921ae14223611b2ecd2ac6449450d749d4919e5393f32268430a5d90f05d9425048590314743c5185391ed488db422cc6141a4f550c42d0d0a749cc499112f49446c2dd1733d690a488f19b50c3188dace1768696106951419ed196f35c9d81283d6249388592248c6250f224670509220d43904216928e5dae20699de2fd630b649c678349ea40c6bd0f09142c5584888943459a660bb5246383d94e19c67829d690d62cc224ef0d2a08211362487a8e24b424a2dc998ce21eb38a116630c7910f0eb45d39)
(br 68
(k 8 31 0x2763322beb18d2684bb93f1526041ae4ecbb5a43bd412168d877922514758d329e1d642cbf20631c9782865394529e2a45f8830eea38ef24a349aea48d317e53c5f56733a42c2d4a10a293b21634a861de53c5f871286bf8c2943604c889b8bf35292858c4b2a45a492b422861a4910578a194e2fc6b87a59c388725d85fd4958435ce90d316e2fcb08e94cc2bc6991a8b817e6b8ef27e4bcaea36c486b93326e38d2713e28291815e188912062164cccd5044f92527638c919270726250d0938eb495390b199a22ea290b08b5a44dc9290d49c2ed3b0bb35c9ca1e22e3d48188d0ae104228832ce28e9392313e35c388a1a7214711ea0847a3620c4fa4a22e748a0881ac6858458ba24a87879141434cf)
(br 103
(k 5 12 0x389528b90d052624b494909f1063c8a387a0bab888ba7226e878b5)
(br 8
(k 6 13 0x29c5f88f02125c5787f1ea35c5c4419d214e4f83c8291492844f8d70a70f220ce90691fc2510f0c623643c2525a48cac8ab11642ce313313e17e878d71165482fd4714930c6694f1ea1c491)
(k 8 29 0x4dd5926616c4f88f23620c45d4725a49c91874a1625c690e911423c290ef11b5242ec39a6e27c8792324e21cb512322ea788b8389de21ca18fe1061767489210f4dc790d728e284b89ea06b1e42487f2b653c6b90f0794cc50a1a0ce24a524508a312e21c968348a111a8d9232ec8583b99a1423f8235711ac1a4490690142ec748b317e2bc5186725a49c9190310e5649987a1e44cc9f0930bf42c6b90d29e1fd0f0e42841e4630e24cc0e499a7656496831a462ac8583c90e7188783910621e4f82ed1731c2ccaf08335c48ce908317e9288585797646c930bb2dca908783497623d1712630c1e44110d2844ccef079152a38a4892624104b5133322389222c622e0953315e2449f95b25e3d49692712548d3911616a34c0eb1dca2a8e53cac96313926c3d8b71e42bd2711623c2d43c9425a445c49c79234558748f535c18ce3052272246749762464f85f8791562d45d85324419c6507921ca7)))))
(br 172
(k 0 0 0x0)
(br 68
(br 208
(k 8 27 0x5fa56858a92b622c5a831ca72567a9432ec5a8a917e514c299d3222d25bccc99d6044dd211223349da2e22e42ca09611a62d49d8cd46c1ae17e819762dc859d22b65148d8e91174ec4850313e6788b89d91b2865d9de2164ad2716112b28e8b9031de27d250bf23624a9393b145624e30a19d223695a662564ec42cc08ef1c65d93324a87835d732be3a424ceb28654cb795b28a40c9293b13b4cccc94d24e86845d0d2425345bd3b28a56c4952725e2765bd0f1174ac50cf514338d39)
(br 228
(k 8 28 0x6b8a192540c3d42565da824bccc8e92ee4fc3d53312b2a451c8196933a4acbb9494e42ed3b45c2bc908c749c4cc126b4a821cc418bf0f25d46990d1414accc8b0927256749de22e9185392727e3d4978930bf4cc9da36272578d32761ac51cd7106664ce88f17e8b93f0694bc9392314d32a434909693bc2ec99a0664410e5daea0bb48481ab610d51c5192731c3911b22e34c2ed331d223c5b8bf13e22e9795b18e4fc4acef13328e7a88da4e236909230e940d6f08b92f2ec9c92111a27c9292724628851d0d16746d8909343c51443d2710f4ac9186752746c46cf538c0a349d2b24248c8d8638a397e8b8e90f523c1768b91b28e49c4f9892429793f09343d0b092a066e45dc1c4488f52425154129a8b8d4a3638c91892a1e12721e23c8b93b1d250d391ea484918ef14346c4887242ccf)
(k 8 26 0xa90b733c498cd1423a4244af17e0a08fa1d2458ef1d64ec5bd030f48695b22e5d8ce8c210b10b45c9f92f28aa094d15646c45cb724e20645ccf21e3349d8bf5a411615e8b92b16946c5b92f33a53c9296f1471f43892307d3a48597614c868d219e5a4e30584958d214c41a2e6456924e34c9194d17e2dc5583399e206748a3a4a19a1ec858bf24a2ac478b746c3d1c6434a705fa56584509032361425b8d715e48c45d211564ec48450440d8521a5dd1727651460485ac248c35c7a8ef2568d9762c27190f0d72a4302c492153c56ca390f2ba585250bf13b2dc6b85da0628e5788b3a44348b8f50ae43c4f8a0a164eccf6a40d31a4929d2505331890c70a243c5486b8298a731d171de4ec698b499e15b614919612bc45ca09d22d229ce311b1d29981a4bb2ac322b48e919a266b0a4a06919c2e8932fc3d0e4242818b390d26621aa194f45c97892a1e48c26675a5612540ce31693d539)))
(k 6 17 0x9d9032b655c4e50f25a2c64ec87a5625a758f514716a7789ca4e21ec48b4a420fe16d1b0128f617447a162724942d87725a6248790d3521247791b2164dccf10f25a71931)))))))
(br 102
(br 68
(k 8 30 0x9991b1a956c498e32564f4d0897117504758baa1e48cb09210e2544678028590d224c2197614c398aa22e9092b2a61eab29a124e43c9e95107d286719230d71bcaf029d176a49088312e0e4c71172824d85793e21e624951a90b2518c0835d473d4518cf2a246cc89610f55248785d95b106284a8a4a1415a54314326e53c6b91b4f4624952668188b90f24285831d0332c33ca18eb246484658f52a222e99a7211e3128b8ef24a32c5388ba464845251b2dc1ae9c8a224a504c1)
(k 8 23 0x2ec349763d42ec615a4c893304546c7186b8a316e2ac164af25e16e33a7a27a2dd0b0a248c114c882dd0b1822ad3d1225255912554428eb28f2b48f518e2bcb08e31061e48595908a4f4a88910a227c93091a0645c3094124a0f28d96933c2852116710c28a7a3442cd5924a1f4478598d62dc4f42aea7a4a4ac8d97627a4ac289591fc2669e9172b24985d92213d1a46126233c3ca1e051d172763ac9387959453a4a9c8b491b26235c6789f04143c45d392422458913b02dd0b24a2bc978d21856926633c4885126248c8d90f2a21e5b50a121e1f4538d11ae3bc42d2b30a64443d253124cc4892305d8a71563495b1ea2cc3e8d73224855919e4c48d9511591e5a1))
(br 104
(k 8 24 0x9704ba2e4946594711749cf51362ac20d1b1174ac16e4da1e1f42164cc8d9662a47a98909d4c4ad82a47a9669e94721a4049787aa2e1a4911472dc9193d2a20d6ad93126616e8584dc9d1226788ba8622e5988da5622e3f89f3d43e92f1c65d82cd5913e24c958e311729c8d9890f525638c458d32362849e8bb25e0911e4b18d31162ec47a02545490f52dcc3059448ac634cbb1464fc9e88b24a49c919210c32741692ec690b249d1b0f277829c9592232c1c4ef09113343c929231414049d1332ac3bc9b2b633ca88b712a282448f54e42b29d8bb1c60d27789d12621e92880a4600549c3194d22e0e449a161425484b893a1e2845d8a91f45a50d02121a5243c9514c42dd1b3040ef56d592721de448a924646c859a113e49c6093d2a2404eb)
(br 96
(br 128
(br 117
(k 1 0 0x123)
(br 116
(k 6 19 0x2bd590fa434b186910632c9b92b2062a4558a309316f14655cd70d622c9f9360a1654aca9e27e42cb713e22e91931)
(k 8 26 0x17121e9d8e328e4bc1f4c329e56c8190b3024c42bcb282bd171e40f28ba7628a38c9d8a313a27d370d622eae887a6242c524cb5645c457a1a22ae89a107f0d6918878af4ac44830c43c5b1962ac5444495e22e81995124ae88b27e48c1cb1209b2844541f48f0fe5ac658c3116286ae844a56578790a11865b86193e22a718658e325698830c8f25620c978e311640c9989d0e326c558791429185084495e6550d0971592dc4f85124632c44a163486544492b28a8b8cb11654827652dc943cea9b132a879610e254cad9436f49b88a8ca544c09472ba53c2bc04d590ee284248a3a9214261a2e27622e1a92f2a640c22895142184389516e41a4551171421c834a1a040c090728b87d0ca125892242e6548895142ec4486b0fe32c4983913a28c508f616b4548694533a644c094d2ba9888aaae6b843c49863564d0831072624509811521172a49795107252498854b02564d70a22ad99)))
(br 184
(k 7 25 0x7189d03993a5d89f1a4154a11462cc3bd8932a2b2a28a2aca5443087d069104c30bb0868d25049e9c145428a34aca292a895e2924949595153c51c9998922e30221cd288b93aa48a7b2a184b29ae22a2ec3905b8d240cad89328645c598cb29a1050b09f6441a4eb12301a4a135cc49a12ba504459231d6c099512a2b28a87d28a38c605652165480d724c7d32a4fc4f8ef10e1ac91a2a42ce9)
(k 8 25 0x1c626c6192724645c998b31424f4e099121a1e4858a91d20ac86b38c594bb15935d4909e8824980ca34a92b49b534218624aa49421e41c824d153a4211650651491ae42c49a2a26cd09b51425a421282585451812d249450b2a06b9120293327a4543c9492c2309764995e044778b3092434ce9253221e42087729e26c5082bc890222a4189911421e42895b014ac8a09c611b224748a92b245c87ad2584da8fa1761410bb30d4927a184d38a0959196284ce86157cbe95d36a3a421e34ad210874a9e494a68a91569885783e9c630c35991072534508e904a8a1124d71d65a55114926221a40c2ed310a225c4f86534245d252a2292a08eb0d75648a81106b1141a8610b76449d)))
(br 78
(br 97
(br 22
(k 7 26 0x4cc9794f5242094327e4c4a0880a2e3ac778a4a4e09446d251815a41a47932a1392dc338c201596e28c3d8411c64c4958092848d82a2727a85d9391c440c8da4210124477a461421a445c8194f27e32ca742c06a29c3ca928a845)
(k 8 23 0x2e26590e1a94112645c13b134651a41341a8a626d59062141164410cb15445c2562c996a48518c213e1281846925e46c919211214e42081a9226840492726250846c1a53d60498898ab64cc9c8352a238d250b89592164043524e3523486122a3c856d012625944f9a111426619638c43a7642c350874f48a86913919445d4103528492838ad218456445149142154090e40ada621a84c50f053276488318e20c45922e60434ab22064d92b04894e2cc4188224c494959421420ab2a1de1168b92b24a18445d492e221c5091b16e4e4f510b27a0c632c6e52124645c2682088a26ca88e304a4e40a8a48caac9810aa2925086108086ad096953443c51c525152e216524632c67134791ae20c524bb0694e4208a4947244285010ca53589))
(br 93
(k 8 35 0x6a50329650caf91b25642c53ca090b256495a929a2ac678515240d247ad24541bc478321750a16a4224d71a49980d0a29d8615a90b41c835c8f0d61bca90a70de1541c8214c40d71548919c0d214292971152b493165443c8b8988ceac823c19c891a48711611e1126b8731060c43685109a24c108390ce194450d48d2284328c216922a42c8689720208a3291e1bc4f82a9de11e988613ac2b29886a2020a2c09591660543283504224c508391a94c47b14606535c24a329d60b21c99511622e2066b97327a1a8890c23881128b9ae22c228350b2484539431060e4598a110e48c86a7226608945ca09491bc7188309da2e1b88b94e0b24584dd6924222ca7839266308b312128445d2b0714c44852509294214499a3611e919890b72664ac6b8b8890a8e38c8f2022369190b11627ca91034e4f513905543c14f43cd75641bceb15e0e28b89f0d729c91)
(k 8 26 0x51d170f210335c518b48b729c141594672449289f11e6783ba6620c0cf1e4af1129c8c4b5216c8d9010fe4949589f2243186d2864c4ac88306a19cab06ba723884e48799e23c758d710f45c928712d22dcb307aa7222e5b818ad20543884532a624559031841644bcd32843d46787aa2e2243586b94e1ea2849094f24642c8789728224c5787b2cc958832a44588d92b1ae20c4f90d2d626c4895924627a59859a661525587aa7224aa79011311ae8a88d89b24a1c698a1e12205343d330dc26c48a160e6459960878cb22e3bc530664347a9210a946c1cc35d332842189ca461d646c4390f1eaa390b1c65b87906f14e4e48091522e1e4af101272698879221c469)))
(br 56
(k 5 14 0x958910fa604cc91b26253cbb1263489c9ea3a4858e3)
(br 84
(br 99
(k 6 15 0x3383a51535ca188345c2250f13b2ec1f4439c62065952509295e679310e342c56d6327e4bc658af1d635c4b89f1c649d653427a88588714f3d48a9251ae43d3d)
(br 101
(k 7 19 0x8aa6ea088aad6494af0a9a36358a092253421e104cf2d656cb30454b333d331252ac9594f02bc4f4cf29a1acd713d4c4448b746caf89f29c2465789728e53c959412662ac5ba0226246d2113d2364cc809ea21e49824e5388a9a11f443c892bcdd867aa62dc4193338c2dd0b)
(k 8 27 0xa71ea045a2e2cc51a763ad0114912140c4550f23621e9e95908f4ec4586b13e2dc4185088b2764ac1c8ca43ca29431224ac51a2a21e3e895a2e21e2bca1a0201622e13a0622ea78358d48fa4489ea4a15e599ae27653c238b3a1e27a9886b106918a38a38a3b528b92326228c5b89f3d42bc2bd1716e759760328af10353c58cf52ec52d731223ad1712f48c22a8b9664f44bab605b176116508f528e25c558bfaae2de9595f08b40c5989f35ca78eb0861e49f92f4cc1cc59845c9295e4ec458a11466b88312227c9312311646c559412c64848a9332762dce314d1ea938448499664bc9092324a38c35c7d1451d26a49d9812b648c9090313b28a40cb896524248d430894949e8912b209e48d3129e1ec4dc3e92329e38c929012ccaf05995b2bc448579c64cc8b89f49c35c8193d28256ca18e3116254498d62b62cc8d92126238c9183392221c5189f29c22e5786b2dc45c8191e6785b8eb24e2450b)))
(k 8 35 0x5d8310126d48b95b2ca2ca929333321b43090b27a29211265a0222ed4892ad25c429c878af087a764ac919212165d83095645cc4845c638cb6a4891a134c0af1545ba2e4bc2495d0da4fc9188b24280821e42d694f48b8d36645a5651a40b4438d328a45cb28299120e42e87b19627a188dab2a124308b324e22c5909528c1211a42ed315a49992532a1f4a8845c690b232d010d4266404519ae27c53861a4e34c3f94726242c14ed88349762a86124417106146c9e9212ec4592725627c45d0b0c338ca8ad20aa808911667a80b623c5ba2e43c439271de434908d25c42ba808610e451430922136b29251ea5453902aa2e46c3d94e4341288f0da1cc4598615c9b89b13e54495881a4e1fc40cc726649430857912045d0153cada064dc869a124a35c9992b2a2ca863a4628c558699661864993b057a025b8d09de11711628cc342ce9))))))))))))
(br 106
(br 133
(br 138
(k 7 17 0x2d2186c48eb1574dcac94307728a575311275f44ad7107716e8986195725eb98a48a91621224c8b32c625c9f9570c729c7592617e186aba1e12217e4ea4e2dc4494e1e4418b316218c5189bb0643ca28c7152658186a49474ac588a92ba264bc88f2ce604b99431d68b8a295118632d65)
(br 144
(k 8 24 0x419490b116e28c4792d164bc9011421034052f1d65b8b511a2cc309b52f213a6887131226c528938873125088f34224d3117f2a6a182b2988b2404899a13125c44d8b114ab489392e3029e85255f25620c4794316244c808bb34e09d21c978bb14a12228849c9111e1f4b489713640c3891325a2ec5b8ea1e444cb12fc9e85fae2122c18d224e244a905b986202528cb2f218689880ab22fc204bb09e9a117629c529491a4b512b2a4c705295d2d2245131691a4a69432961dc44d4f25e40c53d491d649d17)
(br 152
(k 8 31 0x30ca749c9b82fd273d4991822ec5a8b712d0b5aaa5fca39230de23d7b0e65cc5a94f2baac85743116a4981d49e9a1122939422b20691d44d8910be9396325669cc188f0e614e5749723628ccb1272b22842b29e9012646246896e54449113132bc8958939ea9784e95929e4cca295d35a69c2489faa25e497a9216a0592745d8b314a5f88f0285491d45d92f2dc808348d396e4089396a254518a511e25c5d9221c4918b71823444992f2e65747a8495642dc4d0c2544165793421472fc938a2be81a25f9275242fcbc9591822d4991270472fd2d22614949d2b12612b0e65cc7a92d2d658cbca9265a9a27a2dc398eb14a4dcbc91313624c4c8c111e20c4dcbb2a42565e4b1a5a574979010b20a94bc9b94b25a50895a7e1366586592d49c4ac619ea28e4bd4931c2d432cc31661265f83496e31c13250895294244a908f21d0f)
(br 135
(k 5 18 0x2ca93a061dc5189310656c958a112732cbc92318e0a348c8f08712444843a6e2d28d8a9)
(br 158
(k 8 28 0x28e12215916e3a86189d2455549c554a3a5a28e8d8ac90625a5d865a025442aa89ae225e3069395f2664b44894214f24e1864894e5144d92d2b2a48a6a562664045d96650c5944fd6716e2c4a689b3065ec6084912e615272e22ec9b95d5645951b04884929c5b8bb28a24c4b89b1822549695952444c999121769589396650cbf14f27e17e9991e32a53459d2748c44c7595928a4b44dd491862929981fa46bc8bd88930253c9b98b12705924e24e538ea21c1ac5a8a7ae24dc388752ba4882ce2ca5e4197e50c91897a56122478a3142256598c12025445493225e186918b496a09951ca717627e654a2a561865146593725a2255f15229aa489690e1365f8549493d45acac99549cc7)
(k 7 21 0x16e5c4e08a3113244418a918e52430c2c4994ac5245494e2b2528899765444dc5d9493ac23c5fa8e2e21765b88313251c4b9492a229d2f14e8b8b71522c45d8b30c228c6588ba6e44ca99591134fc6548998e54431d2b246132625273d431d43))))))
(br 139
(br 128
(br 140
(k 8 28 0x5944d4ec6933a0c42c9b91ea6043e8851124dd4527e27634434b2a2724dca593f33a714c692f2da595690952c46543594b27e50c618992faba8be965204345ad16512e40c9c8c291608ad68310af1a22c840ca51025d857a76234295691a6a685b539102c48be8c71b4cc89793f5c41f42049d8712d229c458f53021a4a54841e4589a10c197d24629d21266ca83c90a6744ed453125b4514a689511410a3d5215ccc085fa0614a469650951b42548912128a9cac228a344c117d27222429e5d88912b0526387f09721425cbf166052579b10fa176b894a34c6089f93962549)
(br 202
(k 7 39 0x3129b9912e2604dc97d3525d4113554b9a6e2347a9832c655c9f94112aae9670f556c918a71225b4b28449573726a4d798b2762344a8912ce56c91941584484a51662062841ccaa8d22cc6085935c294c31414bc29c52a9a0fa58cb1276344c28871ae27440ad25f4ba9712464bce48591866e4d48851562344a89114a5b4b294d0a55045996746c26ea0a8a0b1505992665e43d4a39670aa2949b89faea5c4ad8952da594a69451e43d52b)
(br 138
(k 5 17 0x30d2b27e17e999750914dca295d0891a2b29a12fa276a083b963264588a4b32112308a4ad209152521)
(br 184
(k 6 34 0xaa9b52fa0c4208511024e8b718e2ec589913826e4309a931a6144a9ea5b44698114229e5055d17d5e4b28a52662daa496109953431caaa8a3044fc79)
(br 144
(k 7 21 0x5a4c48bb1662fc4294f372584388d114a144cc839122164a68d394f0c35dc698b328e624818bfa660a2c08a6ac650c142a7a6e3125f4598bb4ec2845d0910d268a920a51e5a10f52c42fa31c5f8d21491a4249864dca79ae3fafe23c5f93335a4dcbc98d27e53d1329a2cc2c8578911662ec61872292645d106ba9ad086a4692c40e4d10d755539)
(br 156
(br 162
(k 6 19 0xa6a565f52b67caf94126e07ec78a08a525c534be9a2322344c31132564dc6d046a9aae881a9650c3458305d8b12bc478d716e554b0a7651c5842fd034cc4dc58aca26e5dc9d92b266614294512f234549)
(br 82
(k 7 24 0xee5b8c71662fc618af6e44882902a34a112228952d250c692f208a1c88506959413a4484889d256084a794d0a25e4a19a55245983a16e10aa48c327e31c819370c32fc5984a8290a25784ecc31662557709544c254216b40a2a48552ca29234862112254b4965684594488851661e4a68310c2508229a1052cc8b10328c726e5b58510a2849d8bf2ca4c941)
(k 8 28 0x5d85f97651c978d110e2ac958bf1dc4c85b8962ae4fca388e62c308c744c3525b9420bf4cd5529209792b075264772bc3083b9766184ba8625e538208b12cc2bc164bf4dc15e0d15352f1625f4b595714e5fc912964ec18650a565b4a1a9e0bf0b105f92a51c148790b2344911dc539432bc3983b986154b68c71132ac598618772842cc61103156bf8b69491a2624d493a1a8c494b29231aa797928e30cd09431a2554b294129a4dd690af04d92a3489d1562eca68b30973448d0d4a921864bc9127e2069b8a10776842dc790a76244dcaf2ca2645984c96d31cd7)))
(k 8 25 0x12a12a488f535c428d31362925b91231c898990992cc124c31036f409d3d4bb16e44c638c3166574550d713246c898c30da1c4ae82e922b687a9bd1121c85f4ba98d33a4ac69a922fcb29bd18e1ae538d116419d2aa1f45b885664f52765b4c492b0f548cde84cb52574264950e25784c83d4991dcb10bf292114d496d0489ea2ea2487d1764cc5b9a21540946d0ba2141b4b10d12343d4951bd4dd790d114e1a299a8a166594ae8c70721a87a93b1841ea9b82d0aa594408d327e55c3990325e214468d713a2ccb691b0891f41c8af186b4840c9d93f2ae264479c12262dca289b14e1ae7a91217e4285b96230c5985248925e6389715e5e4a5)))))))
(br 138
(k 8 25 0x1612a5450b22fc6987730a28abc89da426045048926615e958b0ae615235c4e8b5214cc85d8b50a90fe1e4b30e616535c9d282136c08538af244419471a61ae2ec3ad6f4cc256579330fe609564dcc98b711625ca58c723614c23cb31a620c449332fe9d8a2a7e16a90a921661ccc897528a52cbb9473425f52709d1226185a52b26421e598d4b165f4b396955c1815253728a6d4c29910af5e4de9ad0d25b45046124255ccc8c324e5f5430d70af5149087525626e4ccd715649c4ac7328e50c6196a34c30cbf077286a087909d2cc12c698731662dcb49412bc31650d2712e2ca999712d24dc478b713a1dcd10b32342cc5b94312254868a8a2664aca28ab16650ca089b8ea34ca398220c69d215244ac1f4908619ae50c3ba92504ab8992664bcb8aba43cef)
(br 153
(br 140
(k 6 21 0x9c9a6254850eb22c548459ae4fcca92d162538350852342252b2261867a8a3a7640c878be8951034e4a58d310212a2945f8c325e2d460a922fe588c0ae22c2ca8654b11029697614e12aa48f549c4e521)
(k 8 28 0x9d13930c4d8a930212c4487f1d6504a288181a4b714a30a6b86509d26c758d30d72cc488c31a20c25f8558b10f630c4d8a111a1e50307f2ae34cbb4e428481a8a16a54a26206274778b30a496e1e4409451822cc4a9ae25c2749093614a5089c97f3ac244a487d28a6046091a2a5370758914e41169c8a4ac626c9f8bf3022a53706ba72a18a4a8a292a094e17e1862245f9635244a9de214a68ab16d2dcd09410bf40c598a54e444cb11524eca290f1829385384697649c5f9a10c22c4f503d4b1554598a72822d4ae93b0b71a4a68bb6542da4eca0a264dc2a4f517658458a5a05fa2626c4b95524e515030ef166294a29792142c5411422a49d88d3023d49909ca9217f525711426840bf4e4a72644e4b128a3d4a090f1526552b))
(br 163
(br 93
(k 8 36 0x2062264788991e5545287d32a5a44696b2b650c6ba6e3043895e11323ca914e0fc2869b97e1555a4538b72d62fcad9412867a95711320c1034dc8f31659c15e53d2150cc39652da5553b054a823f94d2961ea524b89652822fc9ca5a13929252c9697e29c3583f1062762787f34c44ca19862724b4a09430fa13b2bc478ee918a788f2243d4162bc9691822946b8bf1ea4ec54a6e1f4ad9555141032bcb58b70a6524a1a6e2923453914e52c4ed2118211e2bc6ba5a2865f857868a7253c2bcbf0fe664515231824851311315e698529868c87a86b8a4a6e2c4be9712cea78bf2865045a9651128d823d1910630d0f11914553d2b)
(k 8 23 0x5fa2648ca194d2f24ec3c8b71275b47594f0af5344a8b20b51dca19224ed3913919c4e48305fa42558bc9235141dc9711311e25c5594b28620c6983a97e8c84ba0610625cb68af28a50c55965122534f505f8ee5c4418eb24240d411194b4232a29822068782a52329e5c43f8a0ab625c3d48312334cb58d709cac6a18614dea726a4c487d2b6242a79552d22a4338d725a9389193722449d3f09ca6ea28968c352c4b4638ada461f49093716a53c2bd430d749c35d4946418696a365382bcb12e25f4618c72e635ca482e92329e5046ba5a50d2b))
(k 6 23 0xae9372a5213425b4ca9650fe50c4b54d12d6642a44921e4bc2c9450d6969451022accc9692423064ed8908129c1fca512d52c2fd430b15c45c46092e16a6197f1654bc87a3225aaa8b892152423296a561524b541)))))
(br 145
(br 119
(k 8 31 0xeb594a89392865e43e89114a564455131822ba5888aa824c42c52104653d51ca391527e9e8d15643e8b309f49c15951c3b91e59c59a1e13d2b26243e97951d5b13f27a30c68a9a0591669ea9e27aa888aa6e27a29e6892227a45543058a1ea281f5155041f52b1594c44ac8c89b11649c9886311a514a08a512a4845a8b11222a4a711314e2545b8791512c5390d112a484345412864c4acb3a21e46490a765784ed3d14e4548913d1194e49b9152825e43e8aca6224490a6613d1125045396e4e4ad8732561f49894b24e34c3f93328628c488d10b72ccf50b74b416a8993328422a418f50b52443f8c11512bd1b)
(br 135
(k 8 26 0x4c83129da024f4afa722c232cd89851462dc5a95f13f57461a262d46bcd11964e4689632bcb7889a762d4274c362c44c8316614f2bd674f55914f22444c9d89da72674448b32ec18551d131132e65b94f2ae5854d0ae96f2722ec44c8191e9e9792962ba979570c494d5753b2cead87d05aa8e30ca50b7a7260cad8bb0fa6552b09da729985786195916e4f5395443445a93d14f1862d456c9e9a2578808528ee2d55d07728413a9c9962b2998a911317653c6596e10159c6093329e2a45d9572762dd474c42b263cb38ac9969ea4e27a5e4e094d142674598c118649cab9511a253c4c857a62a284788513928441857146132958a50a11843c9031122d49393b28a32c5498e27627a11e4fc9795b2c25ed592a6344be8891595951333a2cc3e9573125442252b2ce49d15)
(br 99
(k 7 26 0x26e4e48927265c549215045a8c3139284a28ada562029e89ba9e5449d85f0a10fa5444554128a4c41e5210af53c9e92b1522248c8758a55949da8e13b12a89976051d3d11a4c84a94a20c4f898942202bda264842bd192762a45d91e0af404a78a91122849d9364b426ccb2be061a7a2849092d1524e444919276479371963ad0308512a5146594d2722845292115246451cb514730c9693b2a29f8959192ca53927)
(br 76
(k 7 29 0x13930c9894f13a544774bc9f88f2ba2a44a89b26e0ea10156444d194bc548acaba608eb30c9396d2b252ca895728a4b4a095d2c64e49f8d32e62a45595b2564dc8a94e19d4549e8a12ba1b4408731a622c4d8c10f628c5488f2a22c49f0b140c114b526620c59889)
(br 157
(k 5 15 0xa3a025ec8a857a361d6a38cb2b61d6a78c31364fc4196e4ac9c933)
(br 91
(k 8 28 0x46d1928a4b4a09211525644fa9e294618b52621164a94d1a29b95e1fc6988513a202ab880a820d622c3f25a8984651b18c9989891920227cac92d28a30ca7023caf4dd1509baf2504a893322a59cb18632364b53f04ea26465270aba2649c8096f14e5449992d24257d3914d2264d84857f14d09ea02a78b54dc3d5191a25448a84d88f59c998899d61365395d60c2244d8d11424049991b2ac4e42254d27a22c478d328a1415749096751c6bda70c6272c195f29ead8a08d126629c5596613e254a085f102214468a11522ac988c30ce1864e88913926c3d4a72b65449990132c44c5d88f1363d483)
(k 8 24 0x8a94709383f91e1f44592156432a8e18c3c9892564642ad0114757c232a3a2a1394044e4bb3124649f91559d13065a7a272404559625445d91940c2ec2ec7d25655c909270de404a09512b622c8a8794dc4bc5d9522262c460b0609d49d1b12f29caf0a71674548183453922a24e8c9331152ec9683ba0614260a5e22ac485d8a6a4e54812f44d470c3404505672bcb29192a24cc59d151473ac478b3564159455131064b4658a11664ac8093711e55c819512669f88993917628c4188f16632cab0af1a228c60b062249f)))))))
(br 157
(br 135
(br 138
(k 8 25 0x61a56152ac86535c578872ee2dca395727e9885aab61ae3050117125e30c4099137255c2a4b888712f20c5795d30e22d592a62e2959754f44c45644caba3b8a29752a62d53712f594c085d9452d21dc9b9592f654cb295d62413254cbdad25c4a29a22b23c81666887116a4f4ac8abab62c49b932a882dd69224565270c11761cc6388b2d62dc3b8cb10a166518af0518ee1ac6586915e27c4c9311661c44996a24e1c44288b2d25945b8a327a20c478b319644cd11ad2343685788f0bb4cca9153256a28598c14044f4890732c519)
(br 147
(k 5 18 0x19640caaab268cc09614f4e092b1593444a96b04b8b713e6057b31e9988928a624a9919)
(br 140
(k 7 20 0x2661dc608b313e3053314632c4f92656ca385dad61cc4a81dc348952ec4594a05ab1623c5994a1dcb104794a0e26b8b327e4c43aa9e0b55446ba560b4952a78b11962cc1c95e1624c8594d729e1643685992a1e43889918232c95860a262bd010528bb20435cb508330435cb329e3bc2d52b0e232cc305da2612a404a88391662d44295e264d10c49461625484cc812949c89929e25489)
(k 8 32 0x4e8a789915d4e45b4d111665c57559302306aa9612e2809750815344ad451de2ba5bc9d2c656c38895142978ef1133446596d2c222ca697534661c4052b30253d3d025668a7a5d8b52a409d5645a991272534528950fa978d13123bc2d4a9116c684bcd129e24c4047d2c2514459813126a5370d72aa5a4ae99d32224c9f8a10b55c44e50114ab28b4829e619552ae63d69101574489952622d53d1de27a6893f2a65351b1010994e4c4aa2166294b28f20a92eca894d22415e9e8b30fa53c4e5512c42722ecc31122a446ca528a264d787d12215b44c262bdab2534a29390f22244c8339665749f94f12e54c519ae1ae17335d594bd3313f171196584809032e656c779374f43c8891314e4a889e96251547))))
(br 137
(br 119
(k 5 12 0x1331520fa909390d30c12bcb11a21624cc9313335c438b31332dc0b757d331cc35d1b)
(br 88
(k 5 16 0x5a8b71220c25d8b4a564849f92d26616a8c98911b22c9c85b9a651c658b3)
(k 8 24 0x45422aac99111b2ae574a695518234d314bc4548908aab2176ae9311692f640cbfaae4ac44a7a22ac48b88f227a90852a5a0d12362cca2a2a2a631cb725a40c9088711e8c82ec8ca5e504c492d0f225ac19211325bd4f0bb4cc16a2248c9212e24ccb712631ca9061d5715e6394f2064044551b2be4cd47031d3116d2e24cca28b7465154fc22c4c52f2fa5c4a094d25a20c4889f22a40c1a65d8b725a22c81921186ac854a662023c92b1334fca38891324e8998af0c316e8089310e51d392ed571a4d192b30e484ae85da6e50454881a8e22a448790bb4644f86f5592621e48c9ab24261c4f8b892151c2aeafa062cd3302fa06c48116ac93a19649a7e14a2a4304b531c2a44bc44ad26245993746c236459652d661c9f92d25e4ac5a91913a578274c126461c5da720d24cc509892ae2729f89095e1dc4490313f25e8d82bd391e44cd610a54642cc528911564dc99404d7)))
(br 149
(k 6 29 0xd30b54644a9710f2284c4aa2514ab9610b551cae8a4a6218e4c86b93a5544bd3d15153435d2725a4e45892127e3bceb115344a0901)
(br 99
(k 3 5 0xa092f22a53c96931)
(br 141
(k 8 24 0x8094715e2ac458731865b89924e2442ca978a624c1031dcaf0be1cc4589315651c6b12f25c998a927e1274dca393f32c464608bb16e1c45786194a2cc4f53c51d150bb29216a8a86b12a9785a9151f42bc97a822624547ab1229e22cc4897aba4487912f2a42a4991a905da5e55498a9261ca39571329984489d4fc0d26082ed49274528a11561465b897a6615e9f82999608953c998cb1462ac978c215e5981dc52ca1146624998571962dd4f30c30c8a8f216e1165d8852661ac558711962cc5786d2424f51904ab124ca026b81f42ec8b186292464618be1162657f0a906c504b68990f2a889789d1d42edab15d59c465150ab55c2dc5d8d6654d48a5232304298f52021f52f0d611c5b8990fcc184e84ba029f85493d1762dc5583f51cd705e24c5890627a2faa79971a23d4418890d64dc2bd191262c54301a4d74f4908d32ba1dc528911563445792d2822dc5a4b1232624ef)
(k 7 28 0x29e2ed492ed4f2ea465212862429b89513228e484b528a1eaa085a8c893a19c449591324cc4a9512ae9e8809821769686089b8b522ca90a909d484af24e4fc5892f40c4cd151333bc598cb0d7116254688cb13662c5088f1ea4b4a795110651c5d9012dcaa931))))))
(br 137
(br 128
(k 8 33 0x2b24c4528811324e93e1cc8d86b8a513e1868797609927c950995c427c7f0bf3042f217c3a9710e65f87d2c44cc9b04997e5585344988527cd10c12841a49c8d11765042893f156214b70ab8b75645cc991414e48d9ea21e2c44c8d71362dc509715942ed190991671eaa68852443498b1364f46ba722845283bb52122aa84ca8a2344a8ab38a57cca8abad228a8a84f5155c44e52b0c30c34f49f8b39790a2674ba9a25c4b494322a2946bb3205913235c5ba7257c469c112a654b88f20bf264564d11828c8689191863e8af99512a9882644e97e35c3e96913e294319372ce11e24cb48a52e24e4c32fa2342c4b71761755e4b4a9a1a255a82578a08254af1793326094702f2ac528aab4e2b2c294d2ca28ea79321424085285090215e3a9861325945f8da0c32825e4af23220c3586f0c226c1b4ab0625a45b881176294508795c4c7)
(br 138
(k 8 21 0x55863947232b293d0a928e878638c61229b8878fa21e58c5d89f2369885113757c9385f8499566b85a95f59c21e2b24c4c71de35c9993733a50c931d430a5a44c8d14f435c692ce1f41a24c8932b29884fae2112a283b9621863c82d4852a5570ac9411dc988a90c65b83489113e2c4b5830d791f44d95d16a35ca197d33a594164cea82122514d10a3845564790b111e5486884c83b8b254ca28fa1322ba345730a21c42fc27e5a90f1f4311536e5950a217e38b1e58c7509326c2652b1ae2ec69c564b51825f46b8bb0ba3488f12223423ca94c4af)
(br 93
(k 8 20 0x1a21d4559a2579b913969c5044914a2726186911215e30d1912d1395354f15914d4647d1192625a85595937254cd398726e514a78a925aab82c8a3a9a2c4a099d2861f430d19152554aeae20a94b4c29194cc5cc999192d22249b95757c534639b90c75c4a187d32a5bcaf8a917e8183a95d1ae5341cc6b83797e2be819191dc2a4c712a2ae9986b90311a2557107524c2be5a9030772450f0a692250cd114f0951522745b93712650c8c9a21cc4788d2bc5345a88318e4cc9c91930d3d)
(br 99
(k 0 0 0x0)
(br 140
(k 4 9 0x12b2bc529590ca4e49887710a5a8d3)
(k 8 29 0x4797e3ac2642b25f8994b44e4852061622acb390f11a7646b9227043885b942132448d116a16ea284888911a6544f9550d75fc758b52865649315930435ca94cc564479a929e578a0ad24c421e2d59932a57c318312d250c448731365f8951a62dc1a4ab0b75c49d2ba1b929a4b44aa720a38b25f8b71de3d496ab228eb884ca82122448ab9a65885b931136654b892b12a2ac699420ea1334e44196e4c4a38991025742650f13624c558ef23c4cc4f9522ae2dc5089f25640c2b23997e43c5498216a2dc428ab28a5742fc9123613a548a135c2d407751c9912626cb995d0e607f264c891b0d224c39927554bf11e051d0f1dc558931360b23a96b12a504bf27443c5a8e216a264a10b53042dca92bc0af26227cbf5e47585a9de5a455824c9893a9c88d12a26c2f8a3a861243484f91215e358a91822845b9a203f8312824c4498632fc229712720ce478831ae2044d8b71424e87730d3d))))))
(br 135
(k 8 25 0x9716e618589152a227a4e4c32ee1dc5aa566743e8b1a3256c256498c30af46c1dc7d16e2ec2fc619590fe2dc5d8e628ca582752b20c548ac89912b30caf8a9142488ae94a9884991e15e2e62653115955ca9a6e4cc30c30caf2be284adaca0af46527050a66264c793110a2fc5cc272509862fd011121dc9587d1591322a4519332722ecb50994dc2d4809572d6614a295d1764545487d2bc30c4c84f0ee4ac5a9514642ec61991272224b48afaf24048d8bc93354c5e54d296464d195114a202a296b2ba4542653724eb29ae09912eb3a4e5f9790ee204aeab257cb889514624ca2a7a5a4a38bb02bd3d30d011522245087d10629503)
(br 141
(br 107
(k 7 20 0x133027491524a71ea4b44a8b22dc3d4349020692dca91820d2524bb4f45252107532a5e4519731de294a6941132525690a34dca887904b8a530c558af0a92ec5a8c1464284ca8bb292988488f50fa2d2ca8a5224224548692ca8a87a87a9322dc3488912a304524a1061a923d5310b72fc284911332ac534288ab2ec1cc608a32bd01)
(k 8 32 0x488488b194226423853c91132989865cc264f509128c2eca90a12ac5a94e2ce14e5d8fa176504488d316a1769888c94625c3c8a91329b89e91224c2aa4acc30b717634d4f156a387a8731562945d89112625c448a12c434c2a4bb12630448947162358464af1734dcc78892e2214b2a2a14951c9891549c29483266232aa89d2322545b9ea1cc8a8b12e611913a3f8b21ea3c83a9655a455493093035555630f520c3d4410b51543d47d26e29e958539762824049094a27a4646b013a3a95e4c8770e6202348498c333a5445a94e2dc5287d0993d45da620f5264ab03487953d4909928e938a788094f2822d459cc34f45e5312421b44a8ab14a0b25882654f1ea15c2e8b10d6294908ab51c3c8350fa2429989ea4e2ec8a922224bf0a496a3045b8ab1864b4b288924e4cc3f9d631653c398a112e20c8a8eb1462a45587596a122938c10a52dcef))
(k 8 29 0x18614f266aa9272d2504ba8809625f943152818c72ba2d45b9312b629c8ca424546b8aba86a3a622b28c8972d44557315735c232594b55c4aa9451a64e4085464a2aca244ab94e1324643c9551362249c94f26249ca29462664e4f512a1025288c95748424ca903ba2a24c5f8a32e6294a28d31ea558275152dc4cd491153041ea8c8752ae588a13bc2fa989a915730c608bf1222c49e96b2ba5dcaa94529e29c90939282284808f5119292284588f55cd2b16527223c4895715e2842bd032aa35cb394326e24ca8877a7a4ac9894128aa688a89b95728651c5a8a91064cd031ae2dc5396528a5d84cc58828c4294e618af33a62d19106164a18a128a2446b89d2aa2ed2d))))))))
(br 88
(br 139
(br 184
(br 103
(k 8 26 0x24a5948b20cef2b629a8791b0b219c20cbb1192444954724205e1dc25c9b23c1de2ed0d4cc244b322a0d31dc91a021664649986716c4cc8d95b1662a45d95514c49503080a0658c7789b2ae46c268b350d3b13b1de58c5649ca9e464928812ca5e4aba9e11c8686b1de1cc209630f217ca513b24a434368810fa134b285914e598ac8995544e480936272264a189b51429cb533414e9284d85382da5ea79390ee4ec7504b8f65a94514a09929cad89ca762749522a5788197e2e6514ad8990b21d4aa84893926d2d059147484e09a9082644809652c257424650d592023498914b14b4b451cb7a7e50c4850112157497897aca8c88ca4a2b2ab85749958c24acb892ac62656912d5140fa9292325e6244697925aa08538af25a4bc9290b2de2f89d961454f5)
(br 70
(k 8 31 0x4acca88b15253c908831f4878ad30a6f4b494d1d6a39390bca8e5844190f1252c27796915253c4d92b286a284aab224423c1f4af21e2545b9192b62a4568a129415ea38932322548687788f12a9c892b3a2724653313b2ae4aca12ec30a5285ba8a8090b07921a264548e945412b2ed251825bc4a9852164ccac8d30b2434a6901242c0845415ea392b2729285794a126998ad2162324848aa02618b712a15e5088b1525384643c94a2a4369150a96042c84d12528460aca1654649c92518242d03018a32264508bb2de5041132c6514a7a4aa3899b0a5bd392ea12546450ab65948090b3340a1a325a49f8791d24957556c4654713644cab9b534a40499895b2a454245651422549c88199a3047513b1232ca534b48a6a7ea3861ade11e8d8a725e27e80891a8a4ac4a892a8224a2ce9589b14e4fcb0a2a42cf5)
(br 59
(br 93
(k 7 25 0x9296324657d132063d4a595506956c5052130a51c7a897a76349673823bcc894b29a514ac9555a48d843539072555331452665341a5214044e4b30a296f44cc496524a968929394ac4bc40d4f13b44c9985fa5a2cc12e7aa562769282bca519a9ca320d22547a8b3a5a85816a958d24cd15)
(br 105
(k 7 16 0x4cd2b30c90ab22444c96544ca78809d24e44e48aa1a2728c88a9820af2fc5b92a0753bc8a92d0ad25c4a93624244c44d2d22a858859152cc554cd09d92b30c6691927240cab92d1632764e4898b35944d9790ef2ae26c5b8a72f22fc598ad51525)
(k 8 22 0x2bd25053d632065784a8752062949692544c46c969ea5f83a8c12dc6247aa2a2725a88a93614525a4949929a50499a7615e254a593322a5b4528912324e4e912d42c43444d331ea42c9c9232764555908c94e2268191512617c5093b1ea4942722663aa2622abd91914a11e9291b29e2b2464f513328e8192e2be2fc55d4f2064e49996a2364bc5f88f1cd3953c912b65141649714a46c7a9251822364182e8fe4544d86722c4ccb703ea762843c957256266489de20646c5b8a72b44ec998e91325944ed150693d41552b29a5148691916e48cb194b40440440455077a8e44cad9970fe3a92d25625c25d2f12b45423c969822024e47908991e3384e43129c0fa8c85916a4bc5f9132564895e61814a9da420b29990b0af554959412ca514868564a51e44c851533133594daa7246c1e419d6323624c9590f494cd)))
(br 48
(k 8 28 0x21e13b2c6165255a4a692b2f248c4949095b44c3f8bf2de43c818a729e34cb1a322421ea928955e42269c942276495c11256544649cad216d465670993825d4668a729e5b4b094d1395a491a8624a95a8e05f8cd27ead9792c2929395042945e52124a334ba8f2272a288c89da722cc4d87914e34c5f9574340b751c4fcbf464a28794b44b4869821215cc14a25d392321a51317329c5e45390f17e5043aace242ad8a2a86179294ef1471574e44e8c119a0d43aa561222324e44094a335650b21762fca18c12825145092a19a4c8d594d282484509432d4465c13529983a96942c43515)
(br 150
(k 0 0 0x0)
(br 180
(k 8 30 0x2264fc898d2204c69850da19c598ef654a0a425d4569c5322534748992ca1ea8a92b2322424aca51155144eca096714e2cc748a91022643689b2aa3345694314a43c9f945494242ca8928a72022544d92b1a4529910f55941869da2a24a8c88ca9a05d2ca8aa8a2022fc5494d15a45492a8228e2ba5049594d28a8082091626ccd11542c2169793f28a51ca1125276284e9125304350aa95722a44c1d4f516a32a168a912f2ec52903484a694556423c2b69793f40425e2dc668ad505652e629c4854716659c3d52b2162428a8a58a3a4215e9daaa29a29485903226594a393f2b22b4c88992aa6154511514f4ec4ed4549418658d211a61645397530a2cc858ad29a594a292b1325083e0cd46539)
(br 96
(k 5 15 0x2268a9d292b2a664c08930ea1cc618eb19a28224cb28755e45e42c93240cac94d)
(br 191
(k 8 29 0x80a7e2eca09232ae4ac499392760f52fc910be46c2fcb505fab617c9f89320223ca51012cc3e82b27a84b92640d4708f4043587d15a2ccc30c343c30c0725f94128a494f52ae5b89d92b2722cceb0ad9412ec959252722fcb985daae43c8d8793bc40c9d9a61ea2564c9590992fc6987913b3a5151361451392949fa2656c595191794842fd0d2864ac515852aa2542fcd30934543ac9596a1868784796e998484f507aa8e405591474e44e5572ca17c1e493133202599030ef2649587d1366684981a8933343d4bf12534c3d56525e50c9c8a392f40c19a4988c9862d45b8bf4cc4d94e1264548694f28e50cab9332561d48790342c34c4ac2a8a5133434c293f16a53d391ea1d25e49f9611364e4298b701240c5690f1a6928698cd4844350b10d404a1)
(k 6 22 0x8ca06ac96331a5bc9794b1de3a4ae890a6659cad880aea4342fca39211223d466a821015045a93f5942fd2b1595142ca4642eca951c4d8b328240c74a4a42c30c7a93b454494a1)))))))))
(br 178
(br 103
(k 8 20 0x6b28629407534c4949d29a244598a926d4758d01176116448aba861524d886a1e5749c94a1065a8aea069d8295592729689388f1362ccb187753c0d34353b55446c704a38a52025653b2aa1d4cc9850a72d48199a465011dc25d0d2f250cb0840aea34c9c8bf29e4fc2050325a5283b89a0ee36a8a2d22a47492745430a928b19272b240c4d9452769c92d22a28a6151915d0d4264ac91524a1471e44c8b0912bc8a1a322745da1a2c22e8a79d222a29ca92bc575372769288132227680981123564ab99913a4bc9f9550bb58c114a18af30248cc4879102244209912ba40515266102a296115d10258448979504f5)
(br 128
(k 8 27 0x43ca92bd452864fcc496f2ba14aa586685297e818578cd10d2953b05f94a1a8ad0cd34c508d48a54e43346d1369b8464bf1422949d8cd0b72769c86d2ae3a8a2982122614c322a14a2a44c91546c4dc4ed15554464ac8bb282204a28cd3d428abc8ad2e656ca199d36a2f2c8852b820ee408e92d246c9f98933235212217e5489b3322344485d294bc8e91321648a8ad1991b49fa822b2aa8ac8ea059504f530a3048c82294b4e52f0a10452344086d15a20cbf94b2364344348c9764545493f1360c329c449812da2845d94d34c5984e42c91a668ac98243d23)
(br 138
(k 7 21 0x30cf5286235991762dcf51de1127597315a29c4d89292f30c5983495249c2864c88925e494bf5a43d59115524ab08549225b41632eca92ce304619810a950440a8a332868b98a1a4e1ea9196d27613b554a29676a4698bb1a94cc60ab22d2564e9)
(br 122
(k 6 25 0x2761332fca78ad2ba4ec778c314ead94d16e49c9793f1032349294f20646c9194324e3d8a71432766196718d5b430d4d2ae60426ea1ad2285470bb2442a54513766446481089334aa941)
(br 153
(k 7 23 0x8189da8a0ea35a9d8a74e45f95b26e122a18574c324cab8a10898ea2452d08905da326189b21e8689ca9a25a4354134c9c94d0bb142898b73321761896130215aa085d9d656428289aae27e2fd0311949c4653b0cca32408cd8792b25852d13b2a4a50751453bcc1050a725fcca8812f256496aaa0ab97ec28671d62944d889aba5842ed192b64ec5498128229c608812865a80fe2dc9da72528b521e2ae3a991302564cd)
(br 163
(k 8 25 0x1571fca194a1d45f8ef16a4ec44d272b628630d0d0819862fc4e54b1131869382fd2720634d4303b98640d2310d4ec34d371032864ecad9590314dc919768c89f8c31de758a188caf21192ec699634dc748691424ec5bda92da14aa28b530aa79810818930be2fc758af114a694b28a0af49d0d2765d49f8a91194dc69ac21191d4a298246c15e15e8996327640d3723649ca19452b6604a799a21a0c3434a51522d496a8225aaa89c8ee3bc5395b17e2a4e89372c64344094a2ac295951b74641fd89139152a08435792869385793b312204c2b0246c4e48c8a90c24ec99161232a78c1044d7914e59ca1a726845057f1426243099506d49c9d88121a43ca798133525057a4e1031d23d8d33328988992660450ccd1d62329d89db8255c2ba2a4a52aebc8a1139514a093f23655569)
(k 6 15 0x1594dcbc99930a574abac643cbb8b31194ed250755344dd6112523291892a8223244c418b3122534a095221a2b22a58d11966d2d089a4aaa86691914158cb50b3113494418a12c248c478cd03ba32a28359595048d)))))))
(br 160
(br 128
(k 8 37 0x970b497629ea287f0d665cb78a71364fc6785f0bb4dcc18d315d5ccaf28652c9981168997e26c699265d4514aa96933411e554af17e574b088316650cce96d26655d1b0cd28a9588d969132514c302c2959691164cd8f296a29ad3329c84dcb3a5e2b299a2a0994552305b8514aa97614c8d97730657a6e4e45695b2ae5bc3353329648c5597309730c2bc9b0a54fc0ee2644d9231cccf09b2e62b42bd1334c44c8312f26e34c918cd186a782362b537574b99591865551516d50c15ea2a56176236678cd2cd3b0488a52fc08f255450a292a2744c97e48caf1955b425459ca55d45389b08114a618d314533ca18cd40c44c15447815624b099d2ea0b41cd59286ae8a511a534aa857b329b88313629ca7846a8a2baab94b27e2cc574bf13a204488b495933440c5fa5e0975a44e8b34ac2fd3308d30c274990595e4f5)
(br 138
(k 7 25 0x4ec7724a5848919e675372ae554bb0893049389298629c5f89b1661126648315d2d21646d57531a2ccceb5a15e2769b9521322242e87d136634ab9bd2c22a449caf276a18574ca98119c5da1a1ea33c911951526b5590494a397f12a25cab8f523c3f8a19de5d8d314e33c2249924e2cc4189b1862446a559234234d495731a674aa87ab5a494ad)
(br 146
(k 7 27 0xaa976106334554bb51d2129e2f2898c4ab65d444cd320626c334a3b522fd2108f53c8d890a4ec0890a766e42bc67ad2449451d207756dc11ad4acb085a45795725a2ccbb1821b43e8a38932560d4748470de25c2c8730be1ac418a71664ec5b91a16667857a4e26ca905a8ce4c85d8cd2b49c8678ab91305daf225ca5b1a684ca91b51c5cd8925a3a4bb94f2766050d)
(k 8 35 0xe9654228a51396d4ce9810b9a8e17951d574844e49509320c654ad0266aa9612463b94d44c57976242678a3857a424bca59231062b54f019e9199329e24c6196717e57a8e554a5848c2c95e49d3933a2045492f266a283bc4e4d0a26534748ad35a604b198d19e2a53326e2d433d9536a2bc2ed4f4ec2fc25e1764b98d44c679452c23a55715a8589d85295ea18898bc99551c67a062662ec24244834b2a2a4b4aae51c55d4505da1a564d49692865553b13b3a4818ad56c5149c8aea8e42cb48a94ac4aca290d0aa53c4354717621a4c9394b419aaa94f1361f4478a532a28eae93f28649c538478cd33c8933a4b521155564565330cd2b43082c93a0ba488ac9332d2cc94529a2344b4aa9025848592b12a264f51790679035e4969b92e6624549571a63ac6186b4f5564b69991822d45b88119aa395533a42cb389928a5744a9611d24ad75))))
(br 146
(k 0 0 0x0)
(br 166
(br 134
(k 8 24 0x5790f1d4479768c92b5d4575610826d46655534a4e42ea2d41d53b5649c9611345d49dbaa32a2289dada21e15e618bb25e46db909da8e2244d8af17e4986553b4cc09ac592b17e44cb0a022b22d4758932564ccadaae0c32ae5795b0af134b188b18234c4e4cf266a2830c7713b33c2d52711a19e5d8b0926186a2b0224e4acb0867af223649cbf0cf2569c867a5e15933d5b0618ee99857926276698ab8312b6584c09761228c94a2b211649a160754e485861b02404a1)
(br 144
(k 7 19 0x2d4c293325a704ad9613125d42ec2bc938529af4ec818bf51c968b1aea6342946693b405190a52dc224490a19012945b9891e43345a8bb28423c509014e44045cd1921659875654268b5332274b08b317e1f43c8910b3564ad8ac9de2e6a18acb024b5550a517e2066792d13b404a9)
(br 64
(k 6 25 0xcca3216ca39430a517633d031191644489b0b343c958c8ae626eae89da02093a06dc92b2e6b6867b0a2063ad6913b25a26c878cd24c20212e8192746495999152334f53023a451d552ae4cc858a1)
(br 133
(k 4 9 0x6785928e1843b8a113a1543a985)
(br 84
(k 6 17 0x19e1f4a517e26cad84d16a4bc7589b8bf16e4ec9587927e4bcf525a8c88c8ef24c24417e8c8b521e55c9d90351d27119304aa933)
(br 224
(k 7 28 0x1473d55d17629c6994b2ee294ad87aa8a3acc796321e2029592f24e1ea4dccc92f24e34ccf1672861769b90f28a1269581554556c758b795b2ce2cd276140b2a395b4b5190a38b27484045d9792ea58c939eab49572764ccc0955)
(br 14
(k 7 27 0x1e42a8bb2944497509a4acad9690c22648087a9432361ea2ec48a464acb98ea19e9789c926604ab8a12764cc11e53c95a7250cbc9611eadc94a2dc4648313343c2955b089404938a11825d44c861302c292d0b25544e85d)
(k 8 30 0x13724e8180c4a3a02101155191a650c598c12340c4cf0ba2324ac465852da50cad99a17305919a2fc9b9594e418a8e1f43045fa0627415e8c99e5a8a28cf5d4514a11134cc093b0a4cc95901166105392f2229612b65281f4699892de48ca791314224499a8a2752d14720256cc49610bb5e46989125655c998a11d44053b0cd554c0857451cb50a3a4e4dc96a0625abc8a392d24c4884d464aa93311356450957014ac288aa39b51425e4aa863d4713740cbc8b226c5f89ba664ac96a721d2c0b321034dd5d16e35e9f94b12e1ec2c8eb1662ba5a8bf24e20c49c9118626e5d92d10158c3352f2da4ec6252b464c081892b5a4aa825a5dab646cab9272fe4bc9f8312b250caa8791325a4b1b324ccf5))))))))
(br 70
(k 8 23 0x822a45689b27e4355d1a642cad92727630c8a9390b257897a1a2b45991524621a286699154ec4558108aace4fc5997f286ab8464bb3d4938869190bb3d481877a662325847aa766184646790f25e3acbb1222bcab952a2821e618af2aea29150bb3d41dc4b8a722c930ea0a3a8a8697315a4e4c2867a0624c2668c9032ecad9812166941f5011ea5286155d6341194dc5694727e4555b2e655c97867a763a49390b18634d751952ea306a29152ae60815d464454dca198127655cb994f1361b48595b1221543a9ad332204ba99a2aea388c99e294599b92e634cc088ca0615ace89321645575119574c28568ba9190e65d8b713629c5999d2f252c9f92f2661d45d4833d46e5130ba93b3d4598cf14e54856c7930a4fc3a9952264dca78bb0b233d0119a4e521)
(br 82
(k 8 33 0x3cada42ca593327e58c9191e24ea180d5011de26cb199e2d40eac59432fc2fc3c8fa1015d45bb0a186568b3034aea6981a99a12f0d4bb25a908413220a44a83388f2c66442089b2d249c4b4bf2a42bc67853c7a9b94849b92f2ce50c4a99d404a38d6a5a49c187404771a62d4a18cf4cd1905fa6e2969998d16e6a44dd6f1474fc5795725e1e450c830f52b4c893b216ae85f8cf43c43c818968af58c8588ca8e26e8098106255d450969270ce674b58d32ae4bd952fe25a6784b8af2ae49c4595b30224c968d35144b50b1761025aa1a32a4fc6989525a40c0d4f51021d4d58b519a33c1a47aac62c287896882644998ad1765a449020234adad282289513a0e43c8cf33ac287b15a6c42555d15d2443a96f25a9c8ab9032762bcb78b532a58ccc89d0fa0c45485f95a43c48d0d10256c3a975216404e9)
(br 26
(k 8 29 0x3e976334051ca93d47d25e25e57aba4ec3c82d07b3345686d464ab99924e1af15e478832462ac698911360bf19e15e4dd472162068085f8ef55caaaea51d2750c6693f2c233c5b89b2bcab98d2265745694b2664ed7b05faaa6349d823a6648c3e8aa99a2aa3383c95a0f64e8bb04756c4d9ea9085792a3a47504dd5d2556d0a590f1d50d14727633c1f4618aaa6626d2117556c20d0d11355c8184913b3a46090b2d4464550348ee4643c9611362445685526640c54a8a0188bd93f4855532a49c751612bc9196d16a64426c9514355c749b9127514ae8a94542bd39)
(br 162
(k 6 18 0x61a06244579152ae34c771b48c8bf6544c923122868255954b44642507d12a4d830c538bf40c9d9232ae2322c92d1222a84dc5793b464a1ad22b4654405193340543d8cd33c7a939)
(br 58
(k 8 25 0x51c61957226434bb5d51925a4345f9132ae32aa5829d7556c770808ee9789da7e50c96a6e50c8193b1363a4409632ae4bc11eb795b20229c6687313613657a421475d480a1a678baa1611951c5d867943484749614cc3ac4345d9432ba1768c97f07740475aea44c669222425d465d4f31a2ec4656f21634ea389bace26ea18e9322b48b1842d2d5d5270bf87725e42cab8bb3d49d8491d2164a192d2b424eba95d43c1068c8a3a0650cc895b2c21242c97517655c858e92d419d4dc808cd5d49996722650c938991d23d4c895d21acc86556145429e938ada2650c585152024fc25a11e9f96f29e44c50d47484334a712f4541dcc3132644f5077286b980fe1cc4c99e44c618eb176644f54cc748b19754ed55057aaa4ed39)
(k 8 30 0x2d426ea5805a9d94b11e5e4b68ee90830cf54fc13a7a99e55c0fa7a8e9206a1b5a42c2ba58c808eb0b53325e35a938d680b5ad4051515d43c44c859432665cd5511928e53c8793f15e4ec3d5232864ccab9272540bb5d5194344646ac7a88a968408574539ea3044bccf14b24c51d2d1363e8484b3902418491d203e114969520ce2a8790c317653c2ec7b24430d0f0772b425a908cd1de5acbf92f17f24c5795b21e24444d011d2678bf16629c4b96f29e304b48d327e3344d90f12256c7598915e9b8ad276aa8898b549c4b46d03b87794b2ec5d55b15d2bc1fd3321e4fc5d52f25a8c85792d33c1dc9113319e4d8b49d611951cbf90f49caa92a12d2ba49cb194b09551d194344fca79371ea4050b22aca85a5b910d08a4dcb989529e3ac4d96a404968c319a55539)))))))))))
(br 133
(br 184
(k 8 33 0x264b715a1969986598638cbf8932865a4748b529e59c539031331154fc999321e41ec4887d4b43b8b52d21365494b1d25f90d1460b70fa51caea264545a8c30d25d844cbf34c26d230c31a650847854976ab88695714634c5a8a90f25454f0898f54b49e89b1d22841d50d1221f45a91559c71844d2d50c34c86896946539031133052f053cb722a619431c60cb44d3f27a2a521075829a1222e8754f44e9892fcab8a32a21328a9ea0ba3e9210c35a52f2c21e453d0d16632ca18e946c1d29fa562062d44f4bf29e2dc3c89e9968785092119629c3c8f528a6681325753d20250c8a9553d4b4881a424cc8d85aa1a32c3c8a91d243ccf)
(br 172
(k 8 29 0x4b44b41dcbb1a63046696e04c96e2d44a89b11e3045d901286ab8d218c4355f05a8a68b50c628c3a8e326e538afa6653ca092149c479961c64f46589540c43490889a5ac1821a5ba5a44c9092e24e32d1512310130a979ea29a24e55461a7a434ba9431274bca299d1034dc75857ca393f5549e81a44ca1a4a886ac25144fd8329a2a444d214b444c49d0d29430d552ea5fc9ba4e5aca8893a96504529531322d4999472ba29a90893a9e50d810d311629cae8eb16a50ca79331964857307545444c352585154fcc295d1415e44559117653ca69ea24e2c68194126e2947599d31e50cb995d3a44fc8193729e434b3947404bf19912d4f44f44b88d254b992313d5fc6554517f6b4c29570ee2ce818bb29e5747487d2864344b4a509540449c7a99a12740d2133c2aa1962545f8a92d43349b28a22d3d0cb30c8087d14a87832d3721e4349095715d21e13e7a9371a64348192114e55d2f1d633493)
(k 8 26 0xcb24e5147597e4555f1131369681f8bf1027a84cc9694b23653c7592703483f8bacc87d25a2d44a9ea1ea81830d2f434bf11a334992ae1862ba5f90125a1b48688d1525b84f8be8950d228ccf989102574f51765a4434a515526c6584c91514a488205232da1b42c97921a654659554044dca91274b47499e08d14a3b85b23628a3c8992c22a444c6597e284334cf14540c33cc294b2365843c9452ba544f509bae655c9e9031523d5470a528a6645095116a9f889a5604ca829e8a119633254a4e1615e43d45fa020faaa8c3127282538250aa132a8854b3227440a5a16e0cf3d45a8a149c2dd0115d2fca2ad22d4898593322944e88b49c618eb19a4cca197327e4bc44c31372584508930f24b521534434978590fa2448191b25629cb193f1d62aa938cf1022c2cc8cd0cd48449c484cd5a4604991693d4968ea24e30d0f)))
(br 145
(br 119
(br 122
(k 7 25 0x5a9214fca195d2f23ac4f93b26652d592ca514488cd29e5349b9253124ac5bcaeab24c97914a096538c599e2054712a4dc5694f1229f8a32ca3ac938234cd0fe28cbf8953322453301f4c35c4668450b24ec9b94530a4cd2507f2cd1905a89115a6649596312a485192240b26792b1564eca69612f25c492a821228d8a9)
(br 157
(k 7 17 0x132ae94f24a544ad94110d4cc698929a336250c7594126638d390aea1e34d3d10d49c9b89c90d4848d89391b2b22449e93933c44ca9058c692dc2dcc112202d89b22d3319ca68514c31dc0cf5649cb4a6d4ba94d4fc1bc9989f49c9581dd4f2bc51cd326e2c68d8b293d49519)
(br 103
(k 0 0 0x0)
(br 85
(k 3 4 0x8989f25660927)
(br 59
(k 7 24 0x618aea325c4289213025ccba8950ae9868a9252a21a695a8e15930c89a8229aa28b723627c8793713d07558c869370f213ea289ea1e21a93835a5646cc108f4e4af12527a4bc999410c14acb29272722b4418a712229463)
(k 8 29 0x332a386f12a2d461811e3ea2658c759450f23389113e0fa4581f46713e4a86b13d186484869392321745714a232a68890a31865a8a694216a2456551c464d30928c78fa28487a8e0fa5a89b33419c4789922a3d8464668910f2a38d32564848a91b4dcaf0494af30ca689112a46c5a82329295e564a290d266604cd29c28a53c515652361ec434a5302578952824ccd591549c144318879156042849f0cd16c2bc3c9322b44196e2e20fa4640fa619322d4144cd0c334c508950cd29c1e49c89118caf0d3184595271a40890fa18cc108943c5154d2ca21e4792b142578454899210c657936244528b314e08a63c529212320592bc2a91266b061d24e450c0b250cbc89f4f4b29510f2534ce975564595191421f452890a4e19a9b8b1a7e22a4a8a195943429c6687d34c09e23cce9532861fc8994f0ae43cc324451d2b05398634c5089521e9c829ea390f13eb884521a4dca19891824e5252bc75))))))
(br 103
(br 138
(k 3 3 0x50d3b43c938f5)
(br 129
(k 8 24 0xb6a392d3d44888ece99a2bc1a98b08f4f43d45512a124928bca4e19c9c8404a311e4fc3d418caf19cab89524a49c9cace19a868a396a14f5e44a9592724f4c590d514a71711740b511e20266a9e5393914c43408b27e6694e3d4bc84b0e62748f1524e45194a0793d48c8cd0a62ce938d611251d3b03195e11e27423c8b09258c698b50892ec9289f3161642990d15ea797328a20c9c85d21e3b89e8a92723160d693893a728c8538d21461dc8f14f6744f56704695e245010a711c1127a8fa1eaab92521a43ccb)
(k 8 26 0x24e2365e4a28b093f2b293a7a176a88730fa15e4650d14d55c49d4115d4e42d52114f29a1f4b6939282564c2a020ea96832c4d95e9284049b94116a494968af4ec5393924e20cb39432b65644d94529443c599672b650c202594a1a76348b528a6a4cc9392b226c404a73347a8b395714f12f4649f16e49c23653965464909592824cd2706727cab92d27614ea78bca6e24e2387aace2f646cb39752b64b4a092513a55c4594b2663b8578a191b1435bccf85a89549c4086d0f23394f0af22c4ec9f25a27499a1a29416c8d96e1ea47a8e0f529e4f8e6242033a7e4dc5b93b2aeae8a715953c9e9ea29a8689514a4b4a08579528088c88ca4e4b44e93b2ae418938b3286574bc92519a514b889513a4b4ab9592829c82d5592a24e4669251062cc8087743ce3)))
(br 135
(k 8 24 0x97939266454928b315a4f45188b07d32c1dc911360ee6086693219644c6696719c29ea286194a13932c3e89929e254239751d44cd15059c6732c50a7a1471862cd7113a114be8a50ea92853d3b24a264998a114a3b91e27a434b38a918220c5d95b13d13266861a4a2545a8a794a1dd030cd1964ed27011aa29829293d2ba2449589eb3219a5a8449964ec38c9593d29a5482d42ca7a5e44f54f5644f50103195932c3b95f2762644e86596a8a86688996a16a3b93b2022844ac952f29c89e91524a4ac9c9760bfa26404af93d0f64548f0822843e94f11543455d2b30c59c9e8668cb4e45489929e9395e182448e924a4cc9f93915261449515352152a291e0ea53c950af49c208a694a2b429e9d8af14a1d4a693926c3045b0af29e4944d99a07719a899271364948311311330ca11731422543b9660b55642be9ea725d41a51524a5e43a58113b4349389288b5141a430d39404574a932cb7)
(br 91
(br 147
(k 6 15 0x19c8988995f32c464a9a36a38534c34e4514a3a8212a44cab94125a608899594549984d9d61161324e95a51cab8f52ca2b49c9671661bd13113334af8a12664ec9f)
(k 8 30 0x1010a9a8e1ec9689f1062b22d42bd412ed13075284a593302fa2623c8687f2324fc4fc44ce327a454ad92129e464b195e6182954f46c46423c808590ce579ea28c28444c8f2363d48a9d62261429e8a31ea318a692d34c3ac9b14e0b22024785b1062b4ac8a71d66685a95e2944c8a10a54051b12a2cc658a70a7a9a2cccd1a655c29486a821ea9f97f13b58c4f8a68bca7a099405411474351326611944c86a8a232568b395d2a2614a289f21a92815d334b6a9a2744789524a578a120269c5195f4e44f48c95714732c9c90d2a634c598a714633499ab220246d21030499504a8840451a76c48552325b42654526629c598e934e202afa2a0af30422ccd21a4cc9b0f51462d44a89b28a5449e9151192bc1bcbb272284998d33ad37))
(br 117
(k 5 16 0x12d1763342bd4712a4547a851ca71d4b885727ea79151ea4ac2885f11e618609332d49d8d3)
(br 147
(k 8 25 0x44ccb4e48d94f20603ea9e4b49128a4ec05132d4d0fa4ec869862542ae40cc0b0a694ba93b14d50cb28a5564c18ab0659c6464528f51d4196b2a361422accd14f2b24ca8e1964f8af9191eaa393f29e46ce315660cb395b13e1d2434568a112a2947a9213068192d26e0cd0ea2850314d46cc18952be9e88c9322069c8b311b04c8a52ca81a9a0af464909c62b4c329c44c4a9453044842c8ad1663a44c8c31824ec32d03504434668811d22a45a8b310d30c8ca6616730e1d44d8a72bcaf9571064cc7a8ad27659515)
(k 8 31 0x2c61dcbc8891d42697328229428e3aa065388d8ce28e6086b0cd17946d37053a9e4f481922254a285396a232a886693629a4f93914734c92830c8f2ec49430c8da9eaf91515656ca192b0c30a39863b9630e618c11951c773044d8530de1329287aaf603e97628a4b48a986132928ee26d5707757c0465d8808c6176ab8532ac1d41dc479861828a9652f65fc4712506730d3d1471860ceaba7e1152ed370671866984c96a26e13916469a8e404a895328a0b2ab98928211e2290d3344041523e976136378ac8ea18cd394f15d1308695751c132618c10c34944f8b519a4fc6657f27a1769b8ab8cd4ac30c9144c504448a925a464f516f0cd434a71432b24fc7aaee232404564cd4840ae86a9e0631861cd4f46ce3)))))))
(br 157
(br 119
(br 134
(k 7 21 0x484e30c351d270c3534aa8ad9761868793908ca5eb8857a9e2de5ec8795528a594a3a26272ae8979a65442644490f4cc38c515335040fa464bb19e1a43c8992aa1c6418912668d8594a8a32504c11412724bc99a4a2ae5da2627c9c9471225bcba9512b258ca591911943c9b8eb15e13330c57a4e26e55c4896724e4951b11b33ce9)
(k 8 23 0x15103f25ec593708b12e938a2a7a1c6b38c1a4a24a47823cc319a3043b8b70bb3a44992128e998ac9712725b4bb925182584a2b3a2cc2e657c4b8929825788caa212555d7b25e15eb39770972dc559211825b49c95b12253ca693a28259c488672b65644b95e356958e914d54423c5a94d1123a4b28c15bc5bd192ec4e49f9161822ec9e9210bb55c5484da722aa66a661654e455c418774944cc9cab26ecbb89293a142a68a1a425044ccb792e232555511334f4284b334d130998b74649b8959334e4205270b2ab236857952256aea1e0b649c478a897622c9b94733c58c2841ea349522245c57d0aa2d2a094d0af4644647d1194cc4889994a27a7489baa22423d492b125d85d94133c2ca9e8b8ad2122a097d29a33c3c98955416e89a1e1775442d53d26e5844f52508a1b44095d26624aa089994a594a19553351b))
(br 135
(k 8 28 0x4cc1f4cb1869390129e44c9795756c5991328e55cbe8a529a4dc8198b33a29a26c8995743455d7513722a5ed6b0b5a2aaa899a9e19655cbf8af2ea5549794f30d5913729eb48ac91512a5a4ab9892fa55497aa20ada4ea68aca5e4dd450a89331134bcb0a1a9c82dd3312e284ab98b25e5546197329e7053f11324e1532f68c9511472aaaca66159435370a909d32c5096a266a78aca7e4e5651371591669e90d12f56c6598b29e554b09015742bab28a912a29a6bd1946c404ba9451963346188693249cb48a92725549ea561334f4b494d2ba2442dccb1862944f9452c24e45dc5653301a533274a696e2c29c84e9228984fd132ee5984d95e21aab8a68ab96a1e4308cd0c1264434c32729585cc7719aa384e50d53c4bc9c99e35e32c6a4a91553a43e8cd14a55d1b052a9a184ac89931e4cc2d85d9661f458ca792a2566685999e29a32cb546571)
(br 103
(k 8 33 0x1122a48c95d15e1bc4c9752aa28e5a8bb46c5c4b28a549414a809d221aa293d1014e411e8c9374b424a8cace0e34655b0719190d6528528fa3a4a292f50c2a4ae93d28a2d49102dc3395e4645d9430ea2d448a364a8748912729989284795526e504ae90d2865951b2d24e4cd071a32ac8a79253d429438d191224181749794740c2da2454f09128e7a92f1c6494225410a55dc8f27e2bc5b852a6e9085d966147434504b2a8646c23671a323a420c7d2aa28e2f8aaa6e2cc998f513e9384649090d624b89332d24941565793751c494e932c15eb285da828a89b)
(br 79
(k 6 21 0x434718a89590932e215c1bc8912a5788a8fa304479760af505011c616ab788c86f4cc2ae578912326684cccd4fc4943e8a8aae25c2384b1062649e9a697a260ee938b31d630665947)
(br 147
(k 4 9 0x2bccb2ca40c58ca38af30c9c9332b24ac2dccd)
(br 153
(k 5 19 0x56469132334a8a262249c90d24a464508e929614a6996324216c518eb)
(br 159
(k 5 19 0x8c9392b2594b197312220c5692d1363d4928cd11b24a254969c62a43350110140c908eb)
(k 8 29 0xab88094116a146a68671321dc3d4348ea2945089515a2cc434568b333490a360be494d312d3a42e29e8d78ab8b52ba3044051b50569101434a08c316e3049e89928626d013a4294808f5106ad94b0f51d29685b95d5440954054111330d030af10130c9695112a2d44da7221a0b69c93d09e6685d8504a287d26e5d95e9285ba421762dc4ba322aa15d21a899732e258cb28972d64645a97620c7a87a89d2e66194b14626ca1a2a1d2464908a524a16c3c89d1ea26c4b95a0fa11e619372822944a8b51364882dc2ec5290611c56c972f6899511134f42bd6f2862269b92120624cd34bc34c08f2ec59c7d15f10616c698931366183b95a07d2ec4d88315a34cc120621a9b82dcc325c26d551ea15e5aa5e48445a263355911b16e2cceb1571874349e93915d5bc759632825dc9b89ba324852b0a6a366588d969232454929211d656547))))))))
(br 184
(br 119
(k 8 32 0x1f46181e4cd2562eca88672c62345b89293a244ad89b3a4668bf0f22641dc970a55345153944d570bb52c9f84b9a628c454a6a362a49e91909922a22a7494d272122335631154345484b94a0bb44c668bf46445458d7328c2944cd151572fc4ca362322749511b2d458c8d91529c4344c8572722548c89734c44c339364988c9394844540ce2f81d1a63a4ce9551c65449328652c9fab21364ac509d61594542648aa261228c8ad11b334558b393e0fe2a54d1632aa4544789f28e5647596e55c9588da421324642323f9151362b453a7e6194511550450c50c9749427c7192b2aa4f47595b22a50c5489d28c286a599e284f5)
(br 135
(k 8 24 0x2c640c5e4ac99a55433493077494bf8dc92e2a29589522a0ee50892aae0928719322ec5b19e578a10c24049e93912b1bc1f53305297e6186192b25c2ae4e4e33344354d5145b8b18b19572aa57ab60cd122665631794f4b794d30a2e68c8adad24048a8a51523a4a897f2ce4e4aaaca6092b13a25cad96b0914f49c93330a6748196513d3344cca50954643048c93d2a25ad1508a9324e5671571bc50851c790f62844989f1652a2514991512b6b484ca661545293d07b09b55c611792d24e8a2a2a07d3351909b11a7486f494144a6852a0628446c5f8ea55c5455d01929a2749e93912e579760cd4945d93d17e4ccb712520608f40c9706715440d6725605128a1d57955c55cb290d45416c9c94a0bf19d8f0a533e5142a919534454b730d13)
(br 103
(k 5 16 0x14f08194a5a47487d4054f46c969452ce2fc928f52b626c8a919)
(br 149
(k 7 26 0x1630a797e19c54b1e1151255142d29293e34d571253342fd6b0af30c4355d29a236a082ea7a898ab9156742bd391972ee8c8a295e27caf99731a56ca990127a4e48da265ac8c95d09fa8ea097712e2baa68b55cc5cd2103e89b46438c9294515255c4b8b512a4048a9327a88988997d2fc2f89f1c626c338772ee2aeb18cd2422d4a18a11ea498ab85a9ea53857919242574aa91513e24c608cd1ea4f4eb)
(br 138
(k 7 25 0xb65789e90d505471325049e93f1572fc4d8832f62b4b2a4a282494bd93e126bb85786f25c58d6b02d8ee234bd93f30e20c4d97711e2742385f92e5943498615e5b8499194cd130a08bb0f2244549592ca2b48c96f2364fcb593344d670bf27a758a705fab2514a894b1d6316ad94124a27c2fd551222d4348a714659c549ea0bf2ca5789b14e69921)
(br 129
(k 8 26 0xbb4b4ae93f13614a3d51b11b1d4748a92d29e95914d434a58a6a5a5f9391134cc4f4a10bf5442c61a56534c1134044c93926634c53ace4f450a8a17e29ce30c303aa2634c748ad14e514a897ebb838d391d2264548eb2d25bcba9512ca59c7aaae2b25e4999412722a469a4227a3d4549911d2404508e321a59d4305290d09e19ca089d08e29cc313d34c7a92d2862ac71a8e2ae3d4c38a11a65443794714e17e5446993d28e29cb28f553c9f13d2366687a9332862ec718cd2d40a955d1316a30c569332429283a85687d44cc1)
(br 93
(k 7 18 0xe321a3e86f2365dc4b9510755943083ea4a4cd1305921a2264949c9772bc5a9672fc2d24e4af3342dc579d60b72b230c578292aa5a42bce914210d3a47d05b9d280a2628a53ca6933122564418b51d654aae2ca2ca5fa86157026a665b95344c515250c223261939142226869434b429521)
(br 105
(k 6 18 0x269390f24643495919a9696e5085f2ce464488672bc608579862664f4bf1568985f85f95e53c8c92e2ae4d90d1264840eca7)
(br 80
(k 5 15 0x3a8f54f4869570af4949694b1134cca18e912d23650c868952964cce31462d4908eb)
(br 137
(br 116
(k 4 13 0x671268098620c5689f2721cc7589112e4cc4e875)
(br 102
(k 5 13 0xea494bca4a3d557272294af1264042de3d9390da8c87aa823ac48933)
(br 79
(k 5 13 0x1ea7590d2fc548a50a617e14d330eb1f4498af2ce17e9287f)
(k 8 30 0x2724941a8750ee5a4a68392321591d47b2d653c9c95e15e50cab857a1a48a8e1842bc930954044952d13629a55c1d55554424c96a6624a2f2a390d29a5649e89ea8215e4983ea666085796e15155c548de03a8910aa5794316e26cbf1591a44a8a914a17e3e857a4a29e3c84ca1a4e42ae9686b0f624c5689b4cc9d04351b2fc6083b87d0772f64794303aade8688d0a3aaeb98b70d601f2dd5f0de5784b4bf4cc554ad0f520c4d857926618ae89b27225a9987b07f17e6189309330455aee1570ee12a488f52fc929191252a455cab15e1ac1dc548fa264730750af21a8093f13a2a4559191364e4488ad1061828dace13d15e4b4999432fcb389312d1f48c9d61332ae618390ee17c3588312216c498ad09689115e3a8b72a2404498ad13a1862a8391551eaab8aea1a4e41b54503c9865282653318c2f2ab8bca66928a92fc4a854901099494868952722ad410b71bc97))))
(k 8 27 0x15e3ac6a43e94b29a2b4c49531862c8952ce574b18ad2961f5793d4465511731862552d1554844b5332025f861a8225aab857caf1630973d45688316e55cb98e32fc3e8792a20b19533d431a8e4045197346499a9e0b738d770c31191325543588f0c6244af0f228c164a90f52d4a705fa9e38cb999d2ce5049694a0694f4c105fa9e3acab8953a429ea692d2965dca08e9146254aa97312e2dcab8c126624d0d0664f52ea2d4408a5534999511014f4b28ad1262448694110655ccd)))))))))))
(br 166
(br 122
(k 6 20 0x911262442c97e23649ccd12ea389393e0cd58c938c3236cc8cc9d614f2bca1a5614640a3240caa8c2a024cc5653d28a132a08cf)
(br 90
(k 8 27 0x8792715955c2fcb98af5642997b13e4cd0d24e15e608811de2dc4e5570b9ab2ad824c99ab21fc4b8812ba5a48c976545131191195cca8a361d2a08a10312941648d8a713650c6788924e90866418b1e2dc998cf24e142ab8a71de50c4094124266861c66b324cc779c10c3654ae8810625a4a894329e50452aca04c8cd43d6326653c958a78812d28d9430bf2aa1855e4b494f282655651021aca1a2619a2bc3108791b164a11369e8a909b1342e97e2a44089f0f64dc448a724251c20ccf286266748678fa3048d969282272b289094a15e5085497621e44ccd40c27220d13165464eb)
(k 8 21 0xb49390af564908aaab248a722869e886a323325395e2b222817ecc95eb282ca8c8cd272564af574564ef0ba95e9089c9213ac4849c93d40c5949090120696844896aaa464811012b244d3312d2847515204d44d8507489c9764ac488d317e175130e93124e49593343c408a12d25440c12bd0d26633c93a8250c2bd2d16921e2349395214e66a8a17e3a4959692a24e4a08eb096a72434c31134642e66191915e3ac9b96e142308508bf1d629c818932869985f8a749c0c4909de0792850f10d12746c878ef33c4e42bd191de232878bb0813a45053315f102968a95945e48093321e184ac919334a5)))
(br 178
(br 103
(k 6 16 0x25a5a54f46c74844a1e5444dd392b623c49cbf28621e9288d9de15e544929591de5751904ca1e4d915159127464f5)
(br 135
(k 7 22 0x4048a8aca321392f25f91909e514bcab2704ad9192a24dc9396a4047485fa2a28a2b28aa1a1866088a95215e5b9320ea9286194a28a508275132f22d49c8892b61dd5f13926e16a5e4ac9454f443493142294c28afa024cc9299a13d28a899592324e4bb)
(br 85
(k 6 21 0x2a48a9392325dc1dc7aaba2ae8686114351455d032ce0ee7781b47522a9397e1de4b88a9823523d4a095121a28293a4a0ea494cd15d2d417e8d94e2042bcd3)
(br 102
(k 6 22 0x1dc55c9912640c698a12021e42ca722341d8a52861149289317608aaf8630754046989b062514265412bc5050d44c8d959)
(br 49
(k 7 27 0x15e8d9151a615a232a381648315e1ec749272a2a38b71d4a297b15a4b49914759c3686190228e5484eabe17e86a2630425c56a060929325a51323654555019cc346c718bf29c10d1d44e93f28645493945282164528e32aa4dc7a8a92bc910818912b6544a09bd30a8995914e294a2a7214e1d4504f52722048c9850c32365284fd1314e8aa0215e5d8ac9191122843d4a312e2449c8931192ec6991b21a304ef)
(br 96
(k 2 2 0x46c77959)
(br 76
(k 8 24 0x7a87921a0c4898ea1341ec1d12640c9c95e0912d46115d3bc4496a184e0939236226489012d2544969191640ea5787a21a4d886a4e0b51133d44da824e4449911d2624969692a24948c8ba1225688990d1062d4ea9892725e4749512364949d09b1b444cae81a5591194345095109114258d391d4504f501a45944c8c95145428cab8a13bc40d2503aab24e4e094116a4948ca4e6188a8f505d2bd4508f09b889454809512325f8a1206758968968b722a7044891928a898ef24a6989e8454592ba1272d5195645090321a16a929012a24b49cb0a12246c5a88c9ea4b4a9)
(k 7 21 0x574af2ae6248088ca5a55417b4f493a26ac858c80a5a868a110d232bc8a89de167545151592028188ca4a5a40d25da6e808ea6143c89313a5f844aaa12e5684655d0da25a2c9220692664647aa264f83a94e1d61d65d88c98677815a8c94166450a4e2f24650d0999512948a8913a423292889aa249c8d9552025b8bc94134c2d2aea8a4e55f05f90146ca9))))))))
(br 80
(k 0 0 0x0)
(br 172
(br 129
(k 7 23 0x26459d0d29e27abc901332544699751563d4a09415e48087d33a59cae82bd45434488d313d30c6655118b33a59c3e95d154be861a7210d2fc6096a21a52a262f23a85489397e33d2d0ab24e3345a90126e53826e578ea5bc7593314749c1d57313634c434cd0478ea5f97d156908678cd24e26e5d8bf322514a890d50c2d45f95f21e1d4e9)
(br 144
(k 5 15 0x164559de57c8a8d333a33c5da3250c9b8e321a40457957)
(br 150
(k 5 13 0x5d952ca81dd952dc578bc95b434ca8ab2de2fc9eaaa2a8ca94a5451314e33cba8f5)
(k 8 36 0x38caf0bf10d54c468a52825ec435152649e89113e4dca89392c65ac2a64e4bf0fa5a8ab15225451c5faba29407c9e9392a23a8aea8212ebd84c8c32dc1822fcc39322aca189b4fc43450d3d34c34c4dd7367428e504a997b1f4a893d14730c9c9765785fa66898a88b9976a7871a4e0f63324999a28a454b595d11509917b30c27cd38c1176244953229e88696a2823e99d2ce89869857a1e4d89e8692ac5289e99a13d44caf90d49c544a397924e4f4a09d21132a64ca6e1132bc5aa720eaa782829e8a0a1a4e45da263350115f17e9994b55c5389983b9390fa5e486967156ab94b14634ca78cd24e2a4ef04c8bf2bceb03994f266644c2a262d48c8a713e52cae8a182aa5f8ef164ae8ad44c4688112a4b86191938c2749e8b528230ceb1460994f4a994b2c638c8c8eb15e294a90a30fe234a995b28e4fcba8593344ccab3d46a4bc8e9122434528a295e52c4cd192b64e4a7927286404cf))))
(k 8 27 0x95a3604ab2a6089d0fa4347d27a4544d88313e40c9c92d15a27a8097e1552fc2d05796e46a262ea128ef0cc95528649d1530c454aa9d60af434b48ef15226c8a92707a2546196a0ba4549105aa1a514ae99a10144c5543a50d5e4529512d22064355d2ea22640ceb058cbf6545ba5a2d2a29392561034f52713d49490855d131d6674b4a2aaf80bf1dc468bb2bc182578ad4943048a95e24cbb0fe12b2bd2527e5447d0af46c515330c6a1a9682747d27c51d2744c44c9112b25c24a2663e94528e25ca1a2649c6097540c9082bcbf2067581826a4418ad1324e45489155c8d93f24e898eb3bc0ce899a61765a849499334ab05a8a922a4b51b25631e939250a515e53d2129c2648185a89914a21a92969334548e925a236495272722c67789b22a514cf0af02d48a9756544484d122234992a26e4c48456649686915633c9588119a19e908ccaba494f5))))))))))
(br 160
(br 76
(br 133
(br 122
(k 8 31 0x16abc95724650d1529e49c2466792738c9b88f01acd112e5f92207f27c9194d29e5e58914644c27ca715d13f344b30bc96a6185ba0224e2fd170818eb2fc5a88b88a48c9389112a234ad13d1374544c42dc7f2fc518912662cc679a60bf3446792722e184c4a5a28e204a504c46d6544bcb694329e20c5a88126e33c599232aaac9a922e404b893a0b74f48999a24e9584f937131554c099d1151a2ba85ed2f594a684fa7a26e518cd09196aae94f20655c2fc979572469983353d04f9952ce5f93a938a513114a33c5194311e25cab8812ba34c6692324424e4f966059274698a64bc8194326653c2f97e24e898b509d30c498a514e2444088d12a224228cd2b456c6793d2c648c518b312240ca69432a653cae9575c44cc91a0222a1064b8a519e2d4598eb1014cc9394d19a8b83445fa5e2448ba5a27a95b3227a13d2fc898e327c4f48a8cd51c4789896656ca1893a6e30cae92b22e5c569)
(br 129
(k 7 27 0x12d28e56c4d95f2a652c668832aeb3a1a4dc998e90c725a98898a7a15d4dca295719eba8b52aa38c9f94f2860528b54bc9fb2e6049192d2de50c9b95f2ae51c66a361a21552444f4b50a7254238489c61f42a4e914a4b4bf0a7334a2866a8e31d271230bf49cc10528cf40517)
(br 152
(k 5 19 0x7751c8986931c4ad2712727417c9329a96863a5e2965a89fb6a13a9b84eb0218e8a8a6aaa1346794f)
(br 150
(k 6 16 0x1d64355b27a244baa5e4fc8d8b30a51a218e548c116657ca98978a513e54c594852fd1328649c51d2b0808ad24eca8610d629c9505cd59226488b710656c4a8ad45c0721850d15218e59c698c321a80927256a28cf)
(k 8 24 0x25c538c7049a262cc5b9432a645c3e8672fc518b313648c638339a227d0d1653a48505f88b294498d11864cd0112322e244cd0eb53c3445f8a516a38ca796d1d2304668c34fc4bc4344993f29e3446096311e50c8b9d62ca6692346c294cf13728a93893827d654dd810166b3a4e31ca394b29e24e91891ae212224d1b2bab289522a4053d02dc698970b744c7589d4bc5485ba4e38c2448d9172265749f8871363ac8a8a521a5f87592722e5a88f13d3a449cb318222ea1aca4188991714e3ac6889508a40447873136604528cd2b449c6386399a2463aca793322a46d0d27e18e9b94310d45c618a7294719432aa26c9e89f29e4fc9991740421a5b9a227e404910c72a449c6196622e294669a630449c8d89399a67880880a2e4985642d16a2446691b0c329444d230a553ca193f2b5570c712f4352b)))))
(br 139
(br 128
(k 8 32 0x4a825d2315a5791312c448731161fc2e87d2aa2ac2aa2bcf529e2ac2293a13312d1506117e5282bdbb2cc2951b04b8af30d570bf255ab0bf2142fc4349d24c46c308852dc53c9f8af4ec1452fc59913186259a609711e9988997e58c0ce6896e55c4a89d8b334c2fc9b15727e5289da36bf84990315e63817e819372b655cae94b23650c418a725648c8a9331664ec4b2a403e9991b09d1841529798e40c579ae0b7344344c30d12744a87d15235c8d11b0590ad29cc311e15a5f85784a0f446c930c31cc1b48b0bf1844487f0ad2dc454d30f517e53c9d1390b72742eaaa0fe24c5389b1ea4a85394527617e7a88d1362542e8e9116428618998c3434a505ba5e30caa9ae3b81dc4d9572ba2343e85292a12aaa89ba8a0a94ed152bc50c6b9561a24fca18d72767a88f1230d10ee8d9662463f88312e1165f94b12f2aa22ca193b2b68184bd3b4e425e5798e34ccf)
(br 103
(k 8 22 0x92a7e29c5589120c5987aa765b4ac87316353c3e8a925a13312249cf52b634cef12507120ca50af4e419c51caf43420ce907a9229b84588a95e4b4928b71a631c529362fc57a4a4dc5995b2b2514aa88135a224ae8a38af2964bc448ef23649cb512a5bc46c52a1a09d1d286a662e21472b65e4538831664e95936a0b43ea1a514a68ef12a9684597b1650e2a78ab12626c1c8ef28e5ccb79332a45549135c0b5434d70973bc1cc2bcd72dc4785398e21a4d8579ea244cd)
(br 116
(k 5 19 0xb1a1a6b8b315a4e88d2ba604a1959186998c7594aa9250a72a45a92b)
(br 138
(k 7 19 0x27475a6e0915e5330599262bcac9de2b61333ac914344cd4b17346c59c75a462b25a42bc3d4c32b4488c750c2744586116a18677a4e0913d42450d1fcb29261c41b4bf3125d4408a918e344c68759451eaa38b2aaa0d29387d0b51752509d15a2d4a192717e26c7a91212218e9ba761de14325cf51432443891b0f51dc9187d11212529c639d61eaac82ea8a10a868599634ec3aca28a1a9658c8d93b24c83)
(br 180
(k 2 1 0x43565)
(br 147
(k 5 17 0x5b86d164ef3443e92d122564b68b32ce4ac5556f28a40c7a88114a53895)
(br 173
(k 7 19 0x35c608b719a25a3d59916a15e2449f8c713a0669a25dc979a91ead5b322cae094e08b1dc5d12a9290d18231c9789326e634aa89513335c3349294f16acc8717246345150d1841ea538ad18e3046691a21a55d8904983398e538c117e4ac4193b2063d4568b5224704d58d1122254528b50e25484dd472aa4bd59)
(k 8 26 0x6b8c316623cab8a70ce3bcb384ba861a23f88d20614e6993b1734b459461a8a55c8d9332063bca192d02bd653446912a294488639ae2ce35c35d3729e4ccc69432065f4ae97512a669590b2a6eb694e17e8986baaa2d5470c32b20ce8a91565556515a8988996a0d22289c8e60b47587d4cc2a4a52742f24b4489a12fe2746b96d102254ae8b50b25648994351c389372aa664449ea1452aa2a4ac967356b28830fe53c46ade3321554e5333124ec51cf54ac634aa84e93307249452aca5cc3885141c4a50a72dc598c104594a32aca20c9c8b2aaa31c928af2b2bc859452a66308950af12612c89143266515571572349d8448712d50d))))))))
(br 145
(br 129
(k 7 26 0x26c6788915a4ecc710a514929391463343592713a25eba96503e26c468a340431d3d1012a44888095a1867a8619a227a31cd30239272e65799e262a28c48cf56c9c92529c9f81dc448a3852a025152f3065349d8a331c928f524e2b49c8d11221344e86b4dc2a429ccd20c55c669564cc5a8c1)
(br 137
(k 8 25 0x27413a698baa5e1fc9baae4544589f27e54c558af31d0109d4f414c54d012a41126396a11254c4689115221c3985ba7a3acd10d14ec598569de08927e15e4f86113a20c69a2a4ecc108913a3d52719a0fa08d10ca392b27223c4f47f06918415e5a9511dc9398e24428a32915067254a886d122494d10b53d44f4938f533449ca38831ea4ac3b89f1562a43d92f16e778618c713e4dc6687b0ce4048b0439864e8338c713a5ec2d8731161fc778a3a7e609c60951364e52f1064c44896325660c2695315a1845986b1de49c608c309d3452d)
(k 8 27 0x514b18a710a4f9372862949881de4bca19992bc42a1aa393306694e759271634f43bc448b53d44dc4549f27425e61a0228a0c338d1524430c758c71a64f44a8449de568514af16a4546094f10a274434eb1a24dc9f92715aac8638e32a415a8a93f2025653b02bd2f27e29c9f15751ca594f0a72a4518b71a628e6383899a2949389eac613a988b2a0227e49cb694f2a21f4528cd1a64299e19e968e91012f230c86931067a9e4dc4493f276528eb1a62ac608b519a2cc2cc5a9311864892513150c38d270b718656850d2720c748938d119a2247488318277a3618e95939)))
(br 149
(k 6 24 0x2fc608cd2ce56c9d95133a5749c9451ea494af4bc63859ca393f0af23671a5e25e6388090a18ea889d90127c404f51a63ad1310e604968d71de29c99927)
(br 151
(br 137
(br 113
(k 8 24 0x49c5a88f3361bc998a51562a430c832c6404bb90313e2620ee8685550d2064fcaf06d49cae8950af20646cae8711474c4b19272d45743f9520ee4983393e5f8338d159c2bd3712717e5cc773564dc8194d13a2a4670f624c9991b27626c3f8ef3040fe2249f88f11a5145295e2d45f830d3f3d44187aa4e4cc2bcc11524ecb70c387d04351ccd8a3a066c49b8932bc8d8610964cc5289110612a9399a0fa224b889327223c528832365dc548b713a404938e61521bc4787f11254416a339261063b8c307d08e5549386311e16c3b87f0de5785796e08640d3b0af2fc544aca720968085794a6385f95519a0834c4c716e24e7a8ef1a21acad)
(br 128
(k 7 23 0x9113a5f9551dc8aa1a17e4f89b05f8b209a8695e09d1dc6b0ab1b44089521a5787b10626c8193327e1f4b39433162ac4f9a21512e226d992ca1242f8952362245ba7a0432949309d16e308988952b42743593d2061fc3689b09d2dc5688d90d14a164af30c5547a8931ae2f640caf28a594b38ad14a204eb0528ce15718929467184aa91512e0ee4293f06117e5944b09214a5786d27a6385f8c715a0d69e8932ce274a90a921a3448d)
(k 8 31 0xbf0a50772449d1d24c4274b50bf28ec587d12a0af274d12ce27a9381264b8eb2362d53335c9b8731361a21ea1f468a663a49887313623c4b8ef2ac10a34947272544528e92625b816c39b264dc9897d2ce4ec928af1312dca387b27c2944f9a625a5b8ab152515330de4dc2d8f52062444b8af13d34c2bc712a249c778d10fe2143e895136358434529672fa9993f2065449c95d12a5d4928ad28a2bc7a8d122427a5a982182668c70ad1a223cb39372c62a42bcc1051cb555c388f51d6344b28a912e27417c930772b49f88da4e12ebd97e26e6985699527a5e4af89b2aa2ac7a91211206b3d4ce93d1525e4ac89d2625544d87319cb70b74ec15e3acb284b0fa5cd4710a5e49d98e28e0af3044788d2b21f4488ad1ac6183b97e1fc3984e9561865a8c727d150451471561ac4d8891a25c4569670a92dc698c1061b1e5e4c70b88b72ad550bf1a63d44e93e16e9da2a4e46b881a9a29483)))
(br 156
(k 0 0 0x0)
(br 117
(k 5 13 0x1011a2334609ea404779332fc638a395e2aeae95b0a39de498a7a764fc96903)
(br 99
(k 3 2 0x28e4c44c4cf)
(br 147
(k 5 19 0x81a62332aa8b78e3594595472762f69697f31e3a48a8719de8d94b27e4944fcf52ce1ea99943)
(br 146
(k 5 17 0x454a284327e34c6093b1523345b8ad1ae4f4a895b13a13a718af)
(k 8 25 0x19e6b9371c62ae30c9333c9f88914e12abd8e32bc33d4f0911ae30c8a8d15c45c48a90a09d12214667a7a27ac78e31265749faca16a748ca214b88a3352594498ad05a4542bc4992222a61a020fe46c67d3314654430c519a64dc6b89991b2e65b86ba9e2a4ef0b51150af344b72b61ae6788a922186519331d222a698f54ec4c4618b519e544262329c620c30c7340c4fc98936152194418ab2ba15e8a89897e3a44d8f51de27c6b94d1f44042bccf15a5944c4bf1c617e5d5711016d49f8b51a64cc7795d2942762626ba3660829c29c5a9ae4c53d14a4cc9d9890fa668bc8c350c1473344e8a796e2fc334c30af38c998669260b53a53b1014c4664d11552628aa363050d03b98616a16a4b8c315629c5b8a33527aab208092a2ca86a9e3a4ce824a7a2ca4286bb6a29e5c4d798921a3484aaea2c699853ab229e4353b0cf56ca18f54b434545)))))))
(k 8 28 0x15a5493a898e3077a26495891012cc7188f4054f1de2d4448b78e9434519031de54cd71125d53d0a549435d4333c3bc9310615e688ad0d744c624c11a619e668c346c29e08d33c6188512a5d498a7a1f46895f1c68d8891264fcb395b2a219a56ad213344c9f8e3564554898ef4e42bd150e30b302990d2bc988318d26b8930ee122719150b734433d6910134c56a363346086093e0e32dd672a627a77886a4a40caca6e0b79ae8d877a667584c4430c257ca79712863a4ac98d3065bc499632a24e48693d1ae3ac6792d31c46c2d28da7a3a4ac8832ce3ac13a4551b312aa89f2724cd27))))))
(br 70
(br 139
(br 128
(br 122
(k 6 22 0x978ad1766c4da93f2c25c4ce9952d259428a5d8ad4dc4598915e2928a8a2a5614aa6868a462b2344712f21bd5f491)
(br 149
(k 4 10 0x1524ed451a64cc8d89d10a34466973)
(br 138
(k 5 9 0xbb35c9dae65487105da764494515a15a618d30c316633c9b)
(br 153
(k 5 16 0x16e2ecab8a71361dc698cd18624c1a2a2ab2664a68caaf22149c949)
(k 8 29 0xaf5744b88314e52c819570ca53cb88a7afa15e12f40c5797616e25e2c28d94a306a28a78a925c3349b2869d8868e227e4ead228a428a29a604da765b8a934431a46d692ac2ec548d12b4226aeb1209b25457a461452545917d66428a57af2145344b988b38a24c6b8711362145789113a2b452ab216e2b4e90a51d2344a695d332624bc8490b248c52d5930c4dd3929211b2245245491b2dc224af169434cc8224a91745d95259c2251b0725748696104499a2dcb389704a2a5490da1763082bc890d626c418b70ee24c20b32328528e20b72a4850af5e4334c3052952918a493f0da5844dab22b2334389220af2a4408910464341a88912433c328b214a748cc8bb2c29c854871112294ad0cd10a30c5589b344113294919792725d86b05496e152224bb35c3685490a1c4749591a2334248591142bcd359414a4295d13644c3e8bb12a5145b8970fe30c6995919a1a29c8688b2274b3)))))
(br 138
(k 8 25 0x28e5745e49d22424b526347a8211665c440835d3724a4489b0b7274248971662ac4182d175154c10c1564305270721022c8449eaa482246a53b1d6584bb1862ccacad22b222471008a2ab024492a2f21762bc2ec41829a865ec91aea5c4665950c74fc458970e2214f51822cc6196128a292ac95a0c30e6a48cf24446c758ef1265e4418912925cc428c719e2e62e64cd650fa65c2c92f053524514ad0914ec449ae1de3ac998c712248d271612f2a1849d43564a9)
(br 133
(k 5 15 0x978bb2421229b844c7718e449491822a41654524e112ba8ad256334818f5)
(br 103
(k 7 25 0x25c5289cace40cbb28622c499271d229c3a4af08f2ac1087d1360b71d24084919a564bc88935c1aeae9332b223cab85296e1aea79391335143089b43421a4ec8195b286524ba8f5224c692a0bb35c5386b95e5cc4a8ef2a416356ca731c2bc13a5d88935c2bc7d27231c4a8b209d14a1f49f8d313649c7a9025144a86b9524e4b308103486b9121ac918b32ec478851d25288b24e1f44d8c720c2ecd11391393bc91)
(br 153
(k 7 21 0x5649d1d246c9f8ef28a5246508929222c9b8912b23a41844496e5289c8e915642aca4ac908a19ea24235c388ef2563a48693f2cc2769c92a0b74e4bc95b0ef50c539491ea4ac7495a2ca35ccd1822261ae748592b64ac488cd15a40c428f526eca8a9)
(k 8 35 0x938639373ac438499ae1d2618ef12225468819c57a4a6692b0c318e86874a06089484f50a48d72565a42d9592062bcc32745d444ca78b1b1631ccc8c319a5fca184991eab8b31ae1fc2242ad212bcafab656d5726e1cc269870c21c4a1961246274b286b32ebc85e48915413b58d5b6246048b1a60af4857515b12f5954b14f46d252ba56452c56c8943451c2b6b18619832fa55ca5a9e06eb293b4944857926ea485289119a5648694f2ba9c853c579632ca35cb498f56c2a95929a5749c91b25e5d50302ad210a195a2744792314e53d7d36a654b39030ef6743354b1ae4493b0ada429b844aca2fa488478e233aac92b29a7a892852a1a2a4959032763d497a8a0af4e44dd7529a574c68a9052a1a40cc6b2a5956f1392921c4819751ea34454869254bb055d0d25660481a8e28a9d84956352451ca92ea564c1))))))
(br 133
(k 7 18 0x24e5b8b73445288f0a72b45d8710b72a44b8c12064385b8894bc0d2618cb18c121654872be18718c9084490e568569821763d44d92725e34865a5614929454a9a29a484cd31c29c6089110e20622ca90a92dc2ec4284394e248438d20874c418e43a2a2745b92b2a2594809034fc9f0b712a748638958eb2a4998e95c44043d46889120632c59a463a4548c721a5142a51524249ccf)
(br 145
(k 8 34 0x569212f22262c8bcb2a2ac224eb0e32049987f14e24a8194d1212944888988991253451d033824ac9d2e213149cd104ea062dc669791a2cc8a392746c455010bca2648480844a2a40cb8a5e2364842ecd110a13a6585398e2cc8a99e236454ef080b0631c5e54d2765c4958b3286494679211de9c8389312f2494c117944c7586b1062b4599430821a5151de5345b892a764f4c088513a4cc5383ac69404488cf0cf13d53d1b08d8c12bc46ccf29a4ed271132944ec32c679432b653c8d9815e452a4225e49c9088514e33c778a51634ed590af1134948092b1d63bca293b4c432c4c433cbb0ce5649389f1de4acaf18ecc85689117627c908890af4943e9010af23c5286b10681952055c81b06c484b1064ac5d82d1a91dc288d4a762ac9794d2242c8224a510a32c8199e34448a1a27a14e8188699e404e9)
(br 151
(br 137
(k 8 29 0x10657cc393f0e2594dd9372a224a4e95b1ea26c224cd0ae8cd224b711b3bc50cd307d3040fa5d89d16eac8608b74cc4045b8c20f55ecb393f2022bc3490d30c2b47aa720ee688549010809762bc9e97509a449710534544cc771221ec6989b049952224808612b47a87a9864941b4cd0d21522249c8f524e26c6993a17668892982168248afa66494274610fa344404cd182152638bca9a5c45e480a72288578d728e18e56933272404778d113a31860813eab982254892ca4fc699030a9494a193d26225c3b8712ba5d90d1362546995e1ae4e92710a10d2245496e3d41125492b14a63854a6624a568910488c29c83eab228a6885787d1a2669561a630ce9)
(k 7 22 0x619ae514988c1514b495b22a35c7a859242928e91252a42147a8d314a30ceb13a4e438caf12516e938d119a534959010ad0af1152eca90890af2a48693329435d271153041a48514f21a1bc569271824549eaca15e35c91086912698449d63440e2579862ca6685942b4b99712fa808e31524cd3b21a254958d10fa063152b289553c988c152435c5492b18274a362063d45952531a35cda9312f256ca893d256454c7))
(br 137
(k 7 21 0x2ca4549317634537404a913138c1828a98e56ca28f521a0ad35d25405154dca196521a3447a89f2ce56cd491221aa8855c5749b95265cb89532b6224d74f42cc56c9e98e9086b9751c64fca89655644fcac93d4cc31c92a9e2025acaf89d1a64f52b0d74e455c9289e8e331a67c4895f2b2909450c14cc27aab95f2ca3344289146c4cd3927e4acef0aba663bce9)
(k 8 29 0x67a428186b8cb2c2306aea021649090d1a2ca9250a91129e8b2aea14aa889895a182334e32660892f69b99727a304869532e230d150ae9654045686ba2a9f88692527a2142c8b8aca3449982ec892b4ef0a913f4043b8cb166214698a30cb274528d119a30c568931c641815a54ad23452713724458d8f15a6798349c2258929631aae86bad654d1514a534be83ea9e21486833caf1261f4528bb49424e8aabe27ab88ef1bd0baa2a67c778b71826753721a17652aca24a4c53f2660c22a49989d15a4c44a87d186344c4a02a48928770ce3ac478612ea4cc2bc692621f452951112254608d31863bc498ad20274a36047a6e304419652a23a4989271ae8198e12140d591034e44852b))))))
(br 64
(br 116
(br 162
(k 5 21 0x918b1a029793f16632cad88b25a54c308ef18248d132564c45392519e18685927)
(br 82
(k 7 20 0x13e29cbb12e5248ba022cc7792713b28c3584ed0133c45c8d8cf14e298595491168b853a4a6b8a79d649c33d230cf42c4d92b27421c4585b10128c3d09219e5481a49d34c0a65d86b89983d14f594bb0bb3ac939754ec44c5b0fe2b4518869a62a4858a72242028b85d9ae8182a4b321634c85)
(k 8 28 0x26d2f2de2549f94f10651c9892d2fa27c9d0bb48c03996e2ecd727448c8711628c698eb114654cb09a1169e84349d4bc9b93d2ec8d90327e49c478ef1361f4658a722e9285989529aba8c7091b0245cda98d0ba0549895209524a1668b94d1266b97d2b651c7786d24627c4399e1312542eccf42c0b43e8cf194494c306922e5cc4492309d44c598c718226c618150a909b1049290d0c23290b2dab2845c4d93a25e19427e5349d2dcba9ae1f4758cf19631c61a020c722e3bc4b92b24e28caa821a6b99e598823ac6989f0d22546190a2024cc35c918822244f82d14e49c4051724255485835d312dcad)))
(br 84
(br 139
(k 7 27 0xfe80a066b8672ae3bc35c5b13a07153ca51222068989307d4b4bb12e2cc35d7306a3042b2b9a2a49c24a6093613629c8188b0a65645590a0925f42f91515b4ec6792324e28e14a5d94f2e6928c125a6386b8baa02224419592423045d91525a5b8595372264945989b2022dc6095a12551c9997325a2152b)
(br 133
(k 6 27 0x1ac5999e26c9f92d11627c26cc711e1f44e88908a51427c42a2a20ca38ad2021364b5130732dc454bb08098e4ac488b5106274908bb16652897ae20a731ceb11324c4acc1)
(k 8 23 0x2453d22a6b87d2022b43e9370c62dc4387308f244692ec2d4e311224c2dc5a87d20219e929331c623c989960d7454c10a7a0275a3627c63846c808932be33c4f95528a214d713d19e5a8e327e49c9989b40cac827d3d13a494ad8890c738ca792d0dca2a4849691b3522753f1250d718221c39a7a22ca28a510a25c9f9de27a658778c12364fc5b94522a32d330aa96e27c9891528a2cc7189b15a4b4a787d4051302b53f0932ec2684993d09a4489d93a25c35cc144c9392119e05291e24d3b09333d1b113404404aa93128a49cb793d16a46c2693f266275030bb29c534b293d13a33c8da5a15a0b66b92109d404538891d65b8ac8910a731c5289b0e24282d4594bb46caa89b25a31c609255252f1011214ed2b05da264fc958891664dc5a88d8bb4ec938cb13648433d0309b08da4e2b49589b24248925202539450c4a768a84fcc73ac31cc10a522a44c958ad3bd23)))
(br 164
(br 133
(k 8 28 0xb51ea2dc594a70412142685f4c313e4c49b85b9d614e938cb2743d501045159594be95a196274951170ba32c5d92222a56c9587f0aa4f44a831cf52d49991b25e53c4e89e9a225c24cbb0c734c6091210616698aaa58c910c229c2291511e134244850ca0b24a84e8fa0b24597116e2ec2f8d113631c438a50a5404cf0554b51142e8c704598e45cc695a12d262ba94a13419e9890d5f4454c10f521ab282dcf54044c496848a7a59480a9a248c1917454b292f29e32c868892424f4268652fe4b44e87d14a23c8099e5c44d8d31d622e5d85942950d0e68b91517622e5a89f1966182d4b717445cc108ba024f4908b5159454aa93131c69)
(br 139
(br 52
(k 8 26 0xa388688693a678c325a3bc9b8d30aa4ac5d87aa020414945a8d32023d4451a223c3287d07d3342d45d18e2ca6082d4d71123acb49712ea30c638d317623c30cd10fa6246098133a8a83d4b983d0ba30c4596e1865388f1061946387d1a24d84e8cd24e4b48692a17631c9b9431123bc23cb708924a4bc9392b35c0b6449061764896e56cb995712e3bc4794312a5647a9672da574818c726ea38c585d9ae31ce48a39869084044196e558d306b202398ad94711e968618d34342245b89710a35c959c90d7274489372de434b50b74cca5)
(br 36
(k 7 20 0x4b8689360ba5b9250c20ba6682296a16a5387a9152b41685ab3a46c539752564fc9515a5945a9272424957d0b5534224a50cd1652943d50112220268848a2a6782445a8a54ec7a87215a3045b82da2a1544d0f50a5494b292719e3049985d0e62d5030cd18e174c49150aa534be8cf0cd3445a92b24a6047a8a52145352d)
(k 8 28 0x18d07a9ae34c638871de4345dafa23c488c107225428e5297d15b4946089504124c494cd13621a999271de0b435c689ea15514e53c8d96a5a4ce98d1762fa868ad12ae49120f512e25e5289b1560a44793733c598c326634c286928b311e024268931865d8d118233442959122b28ac90d24a274cf14e56c618971563065b9471227a95d2d25c4c499d0aa254225811821f46889b45449cada561662dc268bb1a22e85585296e4ac2dcad14e4ccaa89d1365648a831cad14a4ac2a93312e274f50b719a1c8d116630c4285d12280858c7a93b2da555010fa194499331862cc429712fa664c48b5302174488d11823125f4a7a1aa692d)))
(k 8 28 0x67a0631c6ba5e65c4395f29a908bb07aa5e664b18d31824fc4ed3710d13440cbb5bc435832b64f49896520245435c5b99b1a257c608b50a229a25eaa81a4b70972d4248479462cc56867a863044e8935944346698114a998ba9af27e7789e9c69d835d3b4843629d8cb0fe24c778ad30638caa9330d72753103793d35d15040d3d35c3f88b28628c6587d26e2cc438a51de9381a5311ae5393d33d6535c328e31a62dc398552ae51c1666ba4e3044388520208a8a88ab021ae538a68fa2ea4a84c53b554590b721a4c4c18932be2ec528939c632c43893aaa55c9986ba8e4fc8a94330d1b11b4b440c978778cf46c638ad14e18e5d95b22a51d2505956f2ea4949f92f3568d88312e244a393313e56c3f8932064345d88098e26c778a73ac46d2b)))
(br 172
(br 44
(k 8 24 0xc19132a612e778d71a69e8cf1211571ea56a2a2ca81849c67b5235ce697524626648d6d1233d48a93a1951ea59dad1232165a489a2a134c09452faec88a85aaca4fc2a8d31965d4a282d2fa242aa9220d24547a95520642c6a49d0fa4a84e8d4aface97d22a7a87726e1945692329e31c3d4b712223c538ef31a5944aa2e16524e674ad35a96832c9d1ae5948aa1a0cf25e53c999371ae634abb326549686ba762169387a8b52ae0e45693b48c2dd0d1153bc33c938c71768184e9231353109d93d6b4a29552ca40c759231de4b48b9822621861763bd1304542c16a7a554a290d09d45c2b42289a262be9a213a29c759451ea4dc488d70a74546596519e31d01)
(k 8 30 0x1e96a1142a82292a9e8d712623c3e89b0ae93d2d47a8cf3423bc22d2335a9882d53d0e4429cd0d72aa29c5b89b39a3325546b9c52169e96510a1ae554f52741829e9557644c4939752aa42cb2ada216488818cf21652889b3a2629688aa2e16a19e294698b712a20c48b2a554a2965434262898912aa4fc4ed2711e1ea9787d06535c968a51de45c35caaa1a515a906993a4b4938eb12223c3e8a72061c4868cf12332c2750b08993a21cc31de1ae8b95d18e1486b89a0bb0e21f52322e66842cb51ea6344787d39a6a4ce8caa625d4a28b2aaa5f48b90d09a6882a8b71552746788b94a1ad2dc6797632c4dc8998e09545d5d17d4550105393e17d274499751ea6b88f0f516a65835c9d684698c687231c08a5a97620c668910b545521))
(br 150
(k 0 0 0x0)
(br 68
(br 196
(k 8 24 0x56c33c9da460d67a86791b25495891a4e081aea80a5e1951140d7254b71762b4ca9370ca80a2e10144c9389319e344669171963e84e9a9206316ca87aaa26352511b242ce94512f1132555507aa0233c77917126514aa8d11962ec8d91e30424c35d6f5bcb72b623cbb1161a4808934ec4d8919d619e929451a634455c9d99a1342a2aa9453042426ba068683b903202344404cd126304658652ea49c7a94509aa68404405174bc9f8aea6e434294cf23649c958931a9514405551968582546b89b0d240c3290b3045d08bb024044046086b9764a860926494b98608fa654638c096a2b515)
(k 8 32 0x14f45d2511e5d88b99e1172769288f2ea5bd210bb38c16aad93f2fa2dc8d8d162ca893d4944e9ad382574b3b522766b92b28e42c2062de5d92b27a1ec8596a19eca8455b42268193b3525b495a020aa22e9da2a2ea544858ef1d653c958bea4a49c6546ba2a1b432b3a24a1034051751419a44d0313e42c938b71ae4ec3685d35a5744e93d1ad6042c8d122a206a28d49011ad29425e5299a206928a19a21b416e9798e1746907723d6513d2ba1f4a384522e42cc111321629c6088f13616a6b99622e22a344668a329e9d85d8b642c5388da0616477852a86174959272da2d49e8c11964a83bc858a728a34c60a5e4dc8091510e46c4d8eb16e45c95a1a1de28c6384392a12a6790111e27c4d8d714e4988b8a716e3bc9385aa4246c4048f090a8645d25126226658b29ae454ad))
(k 8 26 0x16e45c8089f19e22c899ae22a4048310e27c7792708991b20d3d25622671a7616e4d84049723c2ca9e8b53042eca711719e8582eca534c33d451270a79762d5171564f42d4cf1c626c698c140c42c8b8a705d96a7592b28a23c6189b2026884c4b51a613a1dca28b527a4ac478d124e38c77a7614a27d030b743440d0b1364a84bd3d22a22a9090106745c6993f1824acc70a393a4ac538c324e3046390132c454618d118151cb690312f31ca290111e1862d4a509d1ae65853a564284546188a98e27631c3d8c326e42c9f91744c3f8cb2d4308c12ca22a4f8391364044e82ac9d35c26ccf24c40440c9d94f2944989f1c65b4958cb1012142ed0b24a304688b5092aca9e885a4e484cd)))))))
(br 84
(br 128
(k 8 21 0x3585f31c5ba2633c4bc449ae59444c2ed3f176b09974dca794905ba2622ca795b5cc44d5728640ca584ed1348d1704795e54c8187312628c4b8224d71465b9230d74c47584fd3b44d1b097a2e41842c8f2060fc5587b1465244993b12e25e8d9651062dce306ba2e4d807345c4993733d3b0ba2765b97528a4c49690b05e44c4d8eb2cc40c8b94321632a478b31c626cd58972a648d3312d09798e899334ac21455c8188f0a652c5b86ba3625e1b857a564cd170b333c969532623acbf)
(k 8 22 0x8b92524a8b89316a28c19e8ba763ac5b867a4627c8912509f1d644aca1662248da4e17e638678bf28e81833c894cc40c5f9c64ac48c5da620bf4c45d9431d62cc5b86910a5149b88b2565950b0e318e51c28e979171264488526e49c4884b5794844b50b2560fa988449274cc224d7092a2e45a2607d1ae1c4958935d49889516e214348af0af33c7196509435c7f12621c4d87b11e928830661068188b8cf4ec5b89f1c64ac24a5d91744c59ca69491d250c9b88929e6d4be96516e8585d50b24a35c67a6216638c4192b48c35c35d3129250c9b8e30532dd330cf17626c7189322c9d))
(br 184
(k 7 30 0x11b024d2f634d899d2924fcbe830c53a5e2022dc3b93b26626c41a2e25c45aca4ac2ec952ea2d4e91634947a8d24b41a46105148ba0234c9faca4acae8b310e3d496925052d481d28b8d21447a88515e3bc6392d26638c3090d48c435892420bf594979392ae4fc5794f2fa5d49092528640cd713e4ac6989788b16e5d92307d13623d131220cf25644ce916ea98c31a41a4510c24e9990f55e4a8969)
(br 68
(br 134
(br 156
(k 5 14 0x55c35ca2a2e33c97a024ec6794313a5792514e56ca88e30af2768186b92f48445ceb)
(br 128
(k 6 19 0x5a4b4a36c696544c669991695f52f1175245353b2c20fab6845b123ac4bd0b16952c33ca3917296665230e95449582ec8ba5e5bca58c7a5628ca893b2063acaba8a31a5b533)
(k 8 26 0x18e2ec5794d09333c51c24c55cbb4cc74a2e25eb498913316e266978c7286a4a9224cb989d13616c5588511e53c5794518e7590310622ead8ab94519e57d252a2176244e308199e4f86b85da9234c478af36a26c4190331251489899aa227c9289794938c6688b98e56d3b0b6a6651ca194f29a5e4ad9252929086389f29a45c19ccf0cf2147786391710612ca98ef2b65cc4ea261de9d8759d21032ecd3125335231372b624631d4726695817649a2e34c4e88514e53c2d4cf097aca66833c53a5e578b7b12266818999d65441d62bcbb2b6544b28d319a33d2315f19e908da82d4d733d3b0af2423349113b27c27c91841a76244999c62764bc5757735e52c7594f2b638c8189f52415e6254725e19e0ee919762ca7185da061764f8b188ba9e57c908e313e40d4914919e9da4a1765cca893b1c64cd2b6340c71768b92608731d031a955c27ccf08722e5b89ba924ad0b)))
(br 146
(k 7 29 0x51c4eca19765d44d8bf29e0bb33c959030be31ca1aca51c938ad29e5d49f8eb10e4ac3d9062fc4d8334b3a8e2ac5b8ad08a2fc638d329c19e0ce3eb1a59c9d17915c2ed9d52450d3945c17d56d214bc4f855d4744c51c8f041a2e40ce90bb38c91951)
(br 144
(k 8 26 0x818a58caa6616950d5b2ea15a749392ae12436a348778f634caf99917e28607b22cd730e9b8e92aea389b99a8b83bd6d06b9eaad98d24665450ce93123ac5bd1b4ec206679494bc14735c9d874ab627c488ad27255c91a6e22e7a9753122dac694919aae89d82ac8715e33c3b9762744989b11e29c50cc716e7a8e92e6334698bf2728b92332abe92b07aad220656c6a44789d29e4fc938d30fa7a8d72723345f8b510a27d7915d31a624b48cd26e4fc578c72ea53c4fa768982fabc96d44d0b099b6a4bcca881a166354d)
(k 8 34 0x9795b2364ac5f94f28a0ce99a3d45faca2ed1b4ed0325e31cad94b2fe28ca99ae236a186b94b58446d7d2da55c50ca597f2c251cab8bf16e46cb6858d1753c438ab0d6ba88da5659d4904dd1b0d659cab8872a657d7517e29e2297d2566d4ca8f5664525891d54e4748e312f3ac3a5234045955d0d697d1a655cad95113b4bd6912b75445d8d32a276b6897b122ea918979171aeae88f1013a4405992ca5e48d89d44c36a898452d44e42ca3a56316534cbc98713a4fccc8f532a8b9231de46d3308d8b193f29640d492da29246c4798936a9d939404ca8a19d25147195d10148c45cb51374cc4f8ef33c3d4b488ba5e3ac5251b0954ac478bf26651474a1622693827c45cc75d47d))))
(br 36
(k 7 28 0x13724474a2e08324622d651c64b4488b532a4ac9ca1a544525272620c2928389310e32451b0f52729089ca262921849c83108a494ae8e924644c22e20c5a89f1ae334c185116e31c8990351c4393b19e1c69192b4342f28692132a3a53310d544390690c21f4a8804a89aca45c3090d2f23881a4612545e43090d524bb0912fcc194d13625cca88719a2d4ab8b313e2dc3890319e31c45a1a2ec5692b12a1d29092d1ea5450b)
(br 164
(k 8 30 0xb2a768d8cf216348858fa4cc7788da4a25e22c5b84dc912fd0128e4cc9d88b16e1224eaca1226992b0d7494434cd16631cb484949d2664ec5b97526e1cc4587d07a21a8089508a2cc638cd33c5684a9768b84948b96527527035c928e316e31c5d9371bd404b49271a5652eae28274245171a4e28ef08a56c7193324e4341c8a208b9653a49d2d40ce4fd1724e7a92d0291841224ec690e61229582510b2761c89f2861743e90315a3bc7a93316a4945990d03290979)
(br 48
(k 6 25 0xb52f25f4b094525a3d4149512ca9c9b92462b445c9d96d0d24ac391ea48c5b8cf28a9c97505248453aba704d49313122728085f92a3bc8d90b)
(br 74
(k 6 23 0x9789f9570d68b8e33529793308b862748b4a5634849a1614f1d2baa0627e3a45188b14e2dd230ac9695f481a760532ec388a22d22085d9ea226a293907a0cf5149f90b2363347a9892ea29c914041492d)
(br 168
(k 4 10 0x2768692f0e4a78bf1ea9c9a925a42c80969)
(br 20
(k 7 20 0x5d91710e27c9587d2ea4944e89b17e0d4b2a19e4cce09a90e951c71aca14545c4e91b16e4b501434809ae34c4b88525a5147a9253526646688a4ac10a8093b03a6656931231c5d8d22b433a8b90d24a3ac969272465e539)
(br 56
(k 8 30 0x4cc5f24a33cab8e945c3e8671065e4938eb26648cac89f09bab26d492a064ac2ec9d87f1364ac4188f16627cba97924689819a162da5a4579865349d4844959917924642cac832226968909222ca229311c64045942d43ac4190324627c4ecef15e21cbb14f45ce93321762d5590cf42c27ce3049976664ac9652062149683b88f2bd0108da024cc858ab19e2d4cd08313e10133cd71de59845d6531c34c85922868ad0b283926e33459a6633cda8451d24fca796f25a4ac939252f20d73d52117913a3d54711748c0749294d28e48cbc96510a114274919ea4fc5796a24a758869c640539)
(k 7 28 0x15e57a7648885404778244c335ca987d11617e99858d0b34c0c4b71c6334928c716a86813e7497e2ace08bb27611b3a426674a2e6b822e6b92b2fa5d45d9d249c228e36b4635611864e84344d86ba9e2fc5b84bcd74ccac9d248c968cd28a49c858f51c63bc8199e3484bd011d22882fa2ec819d25849d2460c42e8450a238c5b50115a9c82764bc9395b29a4ad952fa4b4ba8f524a404718512724eb124c421a21ad49d2ae80eaf2072cc969))))))))))))))
(br 82
(br 166
(br 133
(br 135
(k 5 15 0x2ec6395d1861848d88b52425ea495d14f3a575081114b5874b6a206ca8b7942514404a9)
(br 134
(k 8 23 0xeb2fe5f88d9331423ad0123627499aca2ca419322d2b184c8922262fc890bf33248875ab2186748a397910222c9b93316630d271a50909272fc7916a58c44a922c6c08284a716a3a4b98809864f85a49889d5cd2b0892923a4d311325658c5a8aca4e3a4a48eb1224cca78b355c2dca894326e21c4b8bf2b21243a5451d630ca49312ec20249c8533c28ebc8bc8ea594a194509f4cc33d010c748c458b52a246c14231d271432fc991274dc4dcd31492ec31c4bd6322503)
(br 116
(k 6 19 0x2422429391713a224a89372862cc958931a624e81927091524248498729082d952264ae96716e5e49b9511125f93f0bb33ca2965)
(br 162
(k 5 19 0x59a2658c549531a629c488cf4b45d92725640c8b8a12ba224b4959)
(k 8 28 0x17e2f2809324cc188d312218e5496324645c58c8ba92484cc8899235652d1471c6938acafe12d2fd2b14333ca785f82fd49122264408cf36a2852732a5448085ba5e256ae83caf224e20c2025f9472262d95d11624c9595223653c998a12a252cad9272ba19d37091a6e25e9597934d311011a6564388b71422045188f0852a4679660c71e4958971225944e863a0248449c5fd032ca54480893a425f8809d617e89838cbf53c458b71792926993e11331c8909098e2dccd0c71322a4cc95136a684b497927e5944e83914928e4491713e5a84c52112d2264c4b711a28c2dd7f25609f40cab92d36a2ccbc9851491429596549c1e4485494fc09b4847922626444d2d1634acbf927332101127524479132c2d1850a426c45656b32a262ae95736a3a96517f5e49f98e1594049f97f2c60a4a19652f228e4acf545cb49860bf4c445c8925a3d44c53717961cbb)))))
(br 139
(br 128
(br 134
(k 7 22 0x30c95b1e6047496b16e5cca489d0af2de9c85ba7656c2565faae12f2bccf0af50c918d5a9615e6ac8b04e9ae284a28972ee22c1d24889d30d3314318e4cc9182fcaf30c2bcd713b285870aba722049d9592ca524bb0b6a9253cb192b3425dcda9953022ec6188930a5a51b)
(br 178
(k 6 21 0x44c9b88b114c38c31362fc9d8a488b29e4ec488af2e2695191632a44095b302232a5897aea206a182286b9329f9571195141891b)
(br 116
(k 6 15 0xd725e618af0c34eca189f99e44cd0b4a32ada9711731f44b89d48549272264b89792ce584a793f19e6049192b2b2c2975)
(br 97
(k 7 25 0x48424d392ce484790fa6d4ba89c94b4645d8ee266d88a193912c5243b88a5bcea831276244da9914e57f1191ae469610316c2b729cb426541ae9c92f0d718e1887d2ea23cb38b194b464a197f5647348cae22324cc9d9715145242905789725e2458517b30a4cc959492ea5149c95713a0c8292362341882a60452cf5142272bc969)
(k 8 20 0x45a6e3d8cba7e48c35d3319e15e2ec8d8891ea9d8b7342b491913b5248193717e55c9589d8af2aea79131753d4509674bc6e57913b0f6a28524999473220a4acb4a242067b42979772fe2281c8c2c2a722ae33c408bf276284c08b30452a4990c2a3211448491ab2112c898d0895a4c08a12f22bd7703210428891112284149c10454bc679794e4188a49025d455c8193b302184488a1062225453344ec5ccaba5e5d40a8f513246ca392b246604a4979266284a28315c433ca48a111209c99a9088b07919e35ca49031564bc3088ac28908622a4da89090215ea284852f16333c498909421fc878af1162868d8972b25d890ae23d48d)))))
(br 103
(k 8 25 0x16f1374cc24c4ca66584115191a69d88690a4fd6513753cac9571493344e45995e292b184ec571328d82b96729e58c8d8e949c0d749d6514e4fcad94b40c40cb8a460ae35d4324216317648d653bc204229ea2de5fcb39431d22bc50cad8af35cc69792b22149f95716349c53cb18af4e466945093a1a4eca2a66081524a7a4215e7a9034bc464a48991ea13a5485d9024cc2a4ef2c69688c88caf25b4c6999302584a4a8e1710d75e4ca861434085450d74bc418bb099b0a5e4ac8614e4b28b89022a4488779474844845d9376348d)
(br 153
(k 7 19 0x8d25a3b93a09d5f4bf09caf2524750bf292778498ef2d42fcb288d1423a45391217e878599a61125d82dc469ae3ad371493d432a908caab24dd6110322620693a862b25754503098629cca8f515234cc095f2c23bca2a560c644c938eb28a2925b8b31161492fc4504296e4684e4b74ec2cca10d31ec4ecb28a116529c4094930c2ae9c949149284bb4342be9c92b21e4fcac94325e3bccd)
(k 8 26 0x10d1d42968c98e938b387b2463a5391ea0ea9b8938c323449cef09946c558b708daca5a84348d93949c9b97e2329f88c8d34ac53cb297927e35c508ef1164dc3d8af1565c434cb70c32fd2d1492f26683bc6851930d210879491ed3721a53c391ea3bcc08c32c250c4092b0bc8f63d49694904495e15e488d32c6094bf94325ab28408c2112204b18cd21e22c3388a8c88c952186685210911441228c91b2424ac3e8a15c44e559090a920892044b87b2b2206d08914640c2d0a5a1194bc9d9c92f2564a492b1864345b88b142b8ab61de4dc4dd0d1ea102959715a4144449491b91371714e46995e1fc918c32420af22490883144224c69023bc7a92b51c22d0f0814bcac8a9234bb01121ed3951c4b4ef2ec524c31d21864c86197e21a9793a2424b577))))
(br 145
(br 150
(k 6 26 0x18453b0a228a919e5c4c093b2c6484b0867a36514ac8548cf4c4938619ea236a18b30cf34c29ceb12f2ec958548c70c2284a18b32565c45b8a738c998ef)
(br 134
(k 8 33 0xa70614c5014dc2f88f2c255d472e25144f83aa4e1c4b998e04c94e9792220c404892762dc29cbb1471422254313726c2652b16617618e4c92744c31cb505795916aa397f1062ec8094b2a24acc084049955c2653b0c722ce30e32a218680a1e276778878670ae1dc409511562d4438b716650c9b9271de0e43c93a17643c4e9d21d25e4ab93713e22533097976698264e3276132808bb0f220c6250f07956438d450b53bc2bc29d011762d50310f3a4cf)
(k 8 22 0x12f1dc5794f2c24fc9b9869094e1dc598cd3025e431d6521e80933087a729d92719e46c778409331063a429ccf0b32ba26d0f15765cb091b2f24ac77857a2619e1064e95212153c3a457a264dc998cf2f246d014c44045753912f0394e52124e3a47794204498e61ca191b21e2cc9d89c99a809332142629c8a930a584428892025942cad18811391324aca38912ca204c78a95745d89c91613930c54a0253d1309946c4e53b38c262a395b1365c4a18ef1662dcb28a911238c8992b176272809ea09138cb08e9152272594b89032ec678812b25454529ca288f0fa2d4ac8c325658c2967185b9764acb18a93d4a8857a023341a69796344c0745398e20275858d4727e30ca7a0608151c4e4f549c2c62ccaf19e77840844a022d4578409c62a4778f519a4286388d99e40c468af0b549c77a7611b2bcad8ef19e11e818bb48519)))
(br 157
(br 128
(k 8 31 0x46415143d3323654c1764cd1b53c8189713e2bcd712f5144bd430e959444c8f1364aca3887897a424b49098f2ce20ca592f09343c3585735c5d945464ad9432562dc244af14243461ce930c16e8694f11240c30caf28626c9597125a1032042d9431122144992b15e8c8a926446d3f089976558899192362bc9f9660fa7189586ba36758434459762647189b2c2464959692965449694511e18459a6e1521160eea79ae5145592110320c4789b166678204acb4a27e8c88cb2a5149c99a1ae17630d4f27e27c9c8911661f4678ab2664acf5)
(br 113
(k 6 18 0x5fcef0992dc6693918e51c46d4f12221a9588ca7e2c64ad490c740c524a88af2ba53c489452569b88d92f33c61c9c88123630d27032912548204c34b43bd33)
(br 103
(k 7 23 0x15eb9a1a5a4a89874bc4d96b2c251435d39152484264106879270b65a8d31368c88f077262599430a8a1a0b65ac498d330651ca187d1de8c87790d262634b5a4223c99a360599735bc9988c8fa4c41f58d46ca19592b620c9ca9e16a4649f0b5a32968f508c90658c9f95d2365442d4770b634c968af0bb22c9988f296106558a921e31d03)
(k 8 26 0x811034dcae9491134cc43d2b11e4fc5785084cce90f221ca391943c698a498e21ea789911e2ba578f54c42ed4525a2a420c185134844643a4811262bc24d5d29243c508618f22641f4a919a7783bd3326e544a39390c25244e45451915e58c3394943c176878d325e818509511a658ca19474ac284c709d5643c8899328689592d12f464418959de23c5993f3ac0b29ae8ca8e634668b311e2749f937183544698ef14226430c7946c43c5d85b25a2146193a3ac8d96128e21c458a911e6b93714218441830c5085b16a749390f2264750d726c7a840a325b855c90886aa24ccbb13a176c69451221769c93f0b540c44c779893026449f98715253ca19491ea2368196926e544958b292f464639ae03128a204514d29651228687d11a5d8cd152878992244e527))))
(br 137
(k 8 29 0xa22ae2ca2ed390ab21abc90f2b65f8d319a26c509322e62ed0313f514a1a660a25a84c8fa204c4899ab21268c8a90b72e22ed2d05d90f4e461061a1ab485d86993a21a24c778bf15e214548812325a9120aba66c29453464ac5c5195447a88c861aba2a45fa621632d42726395e4cc2a97527e274a886388a2ac5b82d5392ec13a9c8c216e434310995146689c8b717e634b195113a2ed311395644c48108513e204998b51763e8bc9522ca2bd190890a91f4f51334b44649c93f21e4cc9389598e132a289c9761844882449943416c8105b274969867182acd717e0a7ac62745b90a5943891b112868a117923662571099312548b88fa0c4408e92d218e4ac5787d4644cc2bd0d2ec2a53104992e2744d8bf26643c9586b2062bc3e943176284464812623a42650d0af244c311933501)
(br 135
(k 7 25 0x4c99e9892b2e65c46b9890f2262509852d23a4548a8a32186939490bb9aeb286b91206192758ce361c1d2545312325d8ba9951d22a4a39852b64648694956449c434c327430cc892b262a285250d4cc29261881a62514b48391763a44484ca722a501)
(br 141
(k 8 23 0x35c525011ea4ac51d4f1424c9731ae4dc958410cf1c44984ca020f29888096552469a1a17e5d8624ca85307b5947536e7142892b1322ca525012241ae4c8b52c64acae95215726551038d8b3d4669a51d65c45756310114658d4f14f34c988a3a6e26258cbb15d21a4c52b1015cc594bc9de10a292808a935c1dc29cd733c34c3d4d71764c4679028c86248c881a8e574aba9e1472248cac617e679a11495bc988ef1529085954f2021aebca660bf2923bc938a93d430cd72ca58c7582ce6c45daf2808cf149464b199910159471a9e4cd2d)
(k 7 25 0x14959459449d6312235c6796f4644dd510990c4594bcaae2ae999011494c449ca118e16c9c8af1852925d4d28d326290a9e6844d8bf1a52ea18e619952fa22454a02156718a3aba28ebc8434bf4cc27ca4aca112668b1ace5449ba060af23256cb18853ac508992ce5746b9312a238c869734ac1a62fd471d635c5b8972de31c57871ac6524808a91224e43bd273d440d45053a321c4a78a126e524bc8e30624e45489d2664052d))))))))
(br 172
(br 133
(br 162
(k 5 18 0x8b8931674b4679232c249cad8e927e21a9b9432922cc434bb15a4cc878a9)
(k 8 37 0x25a1769b95b16a6044b5731c65748194f2920ca8d23a89509d524b98a4abe2fa5495d34218e17e908cd0bf12260cb195d0ee2d4668711d45d848952bc84cc618994b43b95d25e53c5a96e98810231c5b8ea2064382d95a2d45d85a92225a4c896a4624d3129c4c4c1a861134b4a194f2928b84cc9361414e2fd470bf64c29c6714626d2d12d40cb595d1ab2d4909131a6334598b730255ca9898a6e53d9530624e4c57f14745ca18bb29286866d37262524f511712d49ca59692ba34c668b32a655ca78bb3064dc9f9332c644c7a94315a2a56514f28634aa48e3132214ab92d12158c4bd2721a0d26693722e594cf17512f44c5950d54409d264a8a064fc25e67a928786390d06314f33c639432664fc5995716e0b753d174844c8a4a1e21e6689f93144c5d55110d214664f52ca8082fd7532a43c5d8cf26650cd09792a24bcae9852ca45c7595710a44ce9))
(br 139
(br 128
(k 8 29 0x8188ac290f2de53c5f8791225e565292292a299514933c5155f0622724a9991432ee604b98931766b4a4a1a9b95714513918e2ce4ca2653c7a9711655243e8b2a3256cba8a5a8630a818a2902978a48cf2de2145b9ab2ae4ecca9a51ea5941af4dd39114a2a7e0f635697a6615e30a9ca4609788a4cd8529e50c9d97113352453d991336544bd7511925ea283116729230a9c88b434c317912f3d4c28478d706a22c59b560beb6812d751f416eba8cd0e4464a387d27635c77175654276899612465e4a4835da72ae44dab29e5d4a19861762dc598851165b4cf1ab4e4356348790d75fc679cd1cd4bc5e5750853d43a83a8fa2da18622a760af5b4b09632fe33c5f8c72f26143d97535a4dc9f8bca8eca8e2908a18af0b73344e84092223c2cc5ba42242bc89ca1a10a2dc9088316623c9c99e1944347d1391864846790d1392ac9f8e22b41a4464cd33222c4e9212ec8d10d186244e9)
(br 103
(k 7 21 0x25a4644dc40d2d13717eb98b313b58ca19ae232bf85dae225a918418359769089689697648533019d3335c35d2d11e55c50d4f2fe4fc9792721abb89b8b52d4938830d648c9d9432fe2a44a8cd2b62cd191192ec7492215d594598b1937122a4a1e26640c5f85398e2ecb194b0624fc9392d16a2a44095751c176b290f2e2204488571654354509191910a49c418bb5945488c8f54842cc9d2661f44591a13759539)
(br 134
(k 6 16 0x17649ca48e90e243d6512d65429c9316a6149d92f09125a12221e51c7116e48cbb1651e42ed490d711a3484590a15d25a19cbb24d190918bb594c292f2749c977)
(k 8 23 0xbb8d2ad849322152978ada32234c284094730a5756509d2ca4dc0d69ba32a48a18918ea13724e4b43917d2463a83133255caeaca5dc4852f27e5389d17659489893276618450f650cbf9690bb4dc2ec8d0a95dc979ea17e29d3909c872748d583a9862329788d30a07912149c1487d25a264b4a8e1144648d3223a44a97725e5382209d15e9b88c8e24fc9d927292292968274c3484978951215dc2cca90942ed450484ae857a7e5c5191ea2541e54913a242968e929c288a90a94bc3343a8e25dd790b9a265e49b9650bc8792ba3a88caca6349f89693a28e9b8e96542ca3b89d61430c969193d43349b84a09321ea59575dc1dc9683b9eaa480e4935142d4a38d717e2ecb08790ee0965952d26e3a4a705493a5946b8cd23435c4789d33a1d4b3971176226234e912a29cc896128a9c86b89fa32a189095b1de13aa490f276334a291949d33))))
(br 145
(k 8 31 0xc744c5b863986594a18b3098932644a589b30a594a29391474647a8e929c30c9393a242668bc8bb53c669712ba58cab9532964ec5a93728a61490849ca746429c9f2e65444189b40d0d096a8e50c4e92f16a27c9c89b24e23c899d64fc40d33139034976988e943c25a464c08f51462a455913276a390f1662d4669de1034c4519712a6594a292116e2a47483387a9de8c8ad98e23c5985793a0773bc9f13343c5d9391364dca199e13f46431c6787d1d49889d04e96514e4644584e8f2a39332fe34842932072a28a3906226548579272ae4fc2bd131162d491045a8e0f2579335444b41ed192ec464cd0792b44344e8c727e4ccc08a92ca8782dc6392712a4c448a262ec678b314e50c99a727189085451304c47940c869512a6a798e2444589b9d63344289097638c40d19302594264f516550c5993b1212ae3ac9d96e2ca9f89894f0f52645b8a317667823d0343c40ce9087b0e9c8818eb4cd01)
(br 117
(k 5 12 0xd713b2d4a4921099276132898d34cc4e89d1764dcb38b328e99a5a1014bcc324e22c868a7)
(br 157
(k 8 22 0xa3a1a1764b53325a50ca2a5e2067195727e19e40d275944a84795225ab89310af4049c81aea392f26e818a924e53d21030cbb1a4ab9392662649387915225a718b563451cb892d2024dca78b52723a5510be92d2ea51c2d4cf21a9095127238cd29651d22644352716e2cc9d14757431a4bc5a87d13e7186ba022029089090d27438c99a9e18677873080986458639474dc598274ef26e4bc6b9ad5d44a95713a4b4812e23a431c8b11961c4854f28a1ae9c86195e2722bc3e88b28a0943aaba434232779220fa35ca92ec4cc4b95116620c4088726e2745b9a6898ba8b79768199ea894708a725312c22babe94938a53c33c9baca066a928c96d16633c30d134044bc67b1a2025b5710989765450d11913340545044d5d694b2a722a430c409512a661c2ed7529253cb893a1662d68693949d0f)
(k 8 29 0xd30d733c5e4d89692fa5d4d298512a2a49b8b52ba5da3233425d272ae17d2643a95f2e21f49fa1e12d1ea1ec5395b10a8c8af1d2a88a5a9221a9c8a4939404434b197951415e5257521a575310cf10235c3995b12e7792d1792ce56c4092d1145597116e2ec2d4e312a2a4a78cd24e8c8852924044e9454cca184344e9c629e93851d4f4b4334bb0e317e49c9ca8a30c4c50117121ea48f51d250c5493340c2fa5d8f50af594b882dd334b44cc55a7218c6549916515e31c575732ae40c3d5331762669694f1711569c9c61324e43e9372863a4a78b51222049893a0935e5450c31765f4ae96f0e34c49b9432be1c6a296543458c265452d22dc7a9870578c32655727e46430d511851569c8869761869994f405131310e252450cab29654c54933098a066795b03c8d35e4488a916a1a4a4a322069385250d26e5d47a95b63451d6f0a728633c30c67a621143e8710754dc6693340521))))))
(br 133
(k 7 27 0x631790bf12216675a1a54cb69910624fca18638c31a6244999432a6899321245da5a2a2c084052d33c348a89d221ab0969292030c458ea61ccaabe60c438cd4349f88926633c5a96716644c9b8ad28a265272ba28ea48b9a6652c449912c255ca797926e2ed0d1663347a9432266848089b949286584999790f24fc4354724ea2831d0d2644b5810c33a456a2e2025490f)
(br 139
(br 103
(br 128
(k 6 20 0x3494527258c4089b2769b92f50cc29991522ccd08a29791d28689c93255c464a5ab653cb88b4a363d481923)
(br 68
(k 8 28 0x93a92574a294f15e1e49793b14928646c418d30d74cc1ae20ca1b1a515b911a2ed0d1392645cd492b64649d95d1435dc4e44e58b276b194f236232408d213935c994dc4ed232ae0d321a3354924e2445a9de1027a82929c9ae23c5f89d0af14e2646389b11e2fc91a6e176778479ea04843c18cd71065743392f14534c9f8531de348af1321d74653b20646c7a9575a40d34644521a5744896d2ae3bc7ab420d3205910816040b71065d8a496a2bac08771362fc578b4a6e6a46927e176978a18a1ac6408ae9274e42ed0d13743c47a4a1ae0629c88316a3bc4888f15c2bc9d9d204527226646c77a6ea48752461769289c9252461c4c7b5255c5254f12251474ac208abc8a9)
(br 84
(k 5 15 0x599714943386b11e5e4ab94909d51c1e95d28a2ec8c891)
(k 8 27 0x5c5194e418e0e8b51668c9572763bd5d1ea09c83a4ed5d10a2cd25075434991711044356113966431c1aeb89329687a86b9395a4869611c45a4335391272062bcaea325c4a78f5052c283a86ba324084190f17e3d4bc84509b35cdc8b30b718e34c59885204434598ef5142fd63063a329283a96315e2fc5984524a2483082519a4ec418452f22cd3952415d24c1497929e4347117e22cbb1470d213226e58d2d434264310451c421a5b8af1ae3d4bc8b3372a482209b35c5988f25a434075391390e22cc4784a2ec570bb0d70943891a08f52419c8125a20c389221ae4ec418bf2321144c8811162449283a9a674856d0f28e3bc5388317e5e40932e2a491b1e423c598bb8fe102228991162bca79d2194d71762440524ca5a08229e3c891272938348e227201fc792dc5f865524ad9571762cd332464b4ca98b30249c524ef2f226ed094f0e2495610713d49d))))
(br 128
(k 8 33 0x1125a4bc94f27e228c32922c65247931c3f96712e2847a94f2ae4343d5690c722c8984baea18e9f88199a1165589c95729e464465492bc26e2296e604690a3b0a465a114b0c71ae52d393024c8465451062444c8e9342644cc9571664fc6190212f26e1ad491421c4ab9793425d89bac204d9ae43446545186a487f25e272cc97b1ea584a793f2aea189bab610228a348b311a2bca196113222c43cb72a45dc7a9635c42ec1e4c32b653c978e906255c668b1945434b08418b3122264a927e9d8b696332e72c5f99b2ce53d1b0aba264648797729631d23)
(br 153
(br 70
(k 6 19 0x224a18a11362145988113927430c4095d15a464a28f22c28d83c91617c9f88f07925c7482cd3934c292b191b27e224514d30913a4ca98110d49c1acf529c5486988b136224cd)
(br 78
(k 7 29 0x3a44787927e50c5986716a6b9131163ac9d84592f5249687f10a604bc8b30e95c4ad86111e4fcd70d744c524bb0f65b889b421c42fc990bb2042fcd30a1afe524c306ba922fc618d316a6049b89922677817e2997f25a4dc1acb323657c1fd4724e4ecd72262926193f2ae0625255b0299ae40844cc334c08e6b8d318655c4b899226778a496a605ab152226ca8f5)
(k 8 27 0x10d13628e51425a49ae21769c8ee1764484b0bb0c4574b5119272c28448d70ef17e3b93f19346c25a920934e42e68689b524cd0bf34c478b712d2049c88f59c8d869a5e5acb78bf2c61196ad7312d6bc434e908db5623d371196045155b1632e64dd771491ab272a29731ae2d49b8eb176a58b19ea55c9f94e10d4b4a48a7584a1807c912324344b8a70b51141888116e1864585f850d3914215c458619de51ca716655c8993b34c14e23d391366686b96f17e29c2b8cd045a7217e878f20c41a4891021268693b2ae3b844a360d35240d23fa722cc0fe8c872142618311492046950f2365d8b18a4a729793f5fc54825e66cb19472d686945464ab8a2862114448a927e3a4aeb2a11935c5b85d16a094508791d234c3a4bf10d6ac548758bb11e22c30a721a86188b19a3d527)))
(k 8 25 0x29240d63112a18a117e1dd252c248c4dc919d66544954f1493d434d811715d453d6913955c5250d29615f17e3bca594f2b6ae9235145149190d5bc5c4a4a362ba5253f0c2b422c650c778bf18e1ac488d23d48186389116a2fc5ba322725094b04894330231c690790848c8a110e52c8190a2724c92328a9385cd49232163525271494dc4492330268ca2820ad25bc868929d234c8110d085464b78ef15a232578b397e34c9b94f4b413b58d252965b4a28912ae106548a28a2ad255c81a8e2d6cc82747a8af2762b5251de434465a128a53d4314b28a699911475e4276a496328a55c89b72149495610af14329c6397948c0834ec9195228e40949296245710b8a4a24a9d92346c52ca49992ae44c87a5e179184204910d2284b0a5a2ba0892bc4e8d629c1882308e1a62325793b1ae1c8578424b41ae1dc5f90328657a6e1a9524c288b25a508578a71ae21c4e92d24ab890f4e4bb))))
(br 145
(k 8 25 0xbb0e31764ed191190bb26e2290d44c2268c94353c4dc979391d2818978c74fc2ed3309c94e9386389ca5e4fc748b529e4cc938620ce12240ca1a323a47a99e19e19e9ba3614e49c638cf1c64088c88915a2d41228c98646c899433bc44c9d0a711910229e67aa23a49f90d0c35e5011571134bd0d404c714244ca1850a364c9810921a4b09391161029f86793a2cc16e9c8910d25149d94721a7192726615e7784c9a62ed2d0b312d31ca91010ce3a4678a916a4cd0f0578c72ec3aca125a176a189b13a23c2250d1662f2464ad88315a52c9c9632fe57c7a92f29c699330a39a638cb08891522d4899de26621ac499a1529f8a38509764b4a18e915220c61a3640c434cc92d1065e4548c71d22cc5d89f2064e4cf0cf43d25)
(br 157
(br 134
(k 7 24 0x12702cd1b2b6a48b0a4e999812a2236a1893b124b41264895113e2dcad8492ed3311640ca394315e31c30c5c53353c9b9270752251914914746cb090325a56c3ca4a12231ca789d15e11935c44a363bc6695d24a4c849863a0646ce313324e758514e944c4bc4c96316627c678a8a5a43d01)
(br 128
(k 6 18 0x53c5b8653068d8a7a6e16e67a32514748b32ae0c423c679524fc30d39061a32758b585b8c32e255ca295b226644979ae3a4508b327e878cd)
(k 8 35 0x1030e351d4925e5a4418b314223c7a8ef2a650c5254f2ee6851b020640854a360eed4a326ec389ae26c478a49c656c599b1342285330816044c83bca38f529e5dcb489938250c50a3624c18ae2186638e92ae2d64b4b38cd12234c7a8e33425dca18c32ae3a56127e5141028ca262c244c9d03bd135c49696119a34c5b8791322249f98929658c9796908c952718cf0a94dc2258129229216635c4799e0caa39371062e2718cd0bb34c61a369284e8bb3ac35ab69732c253c998409335249f92f28626e7585ac8126653c49a2628408a8c932292a29573123a5510930d71334bd714e41ae46cc69632ae26ccf2b64cc508eb13a19e96a4e05a9332e2678b8ab6654a88c7464525270af3bca389918623c508e922653c5c49d1130c42d63388f29e30c8143c29250c6396927292856d13266978b8b225144bd0f1335bcc09372a23ad5d)))
(br 141
(k 7 19 0x24e52c318c2a5aa78f52262d44dc57d4925a02dae2a48d31716245a85f99e2ee9689953c4cca91d28c89695614e4b48993f2a6265734b4bd8d32c619ec397d1562c6af8b3aae232a584ca665fc296968995c46695327e5a45aaf21672928c89911933d5d)
(br 117
(k 5 15 0x1712ec8c8998c289903074a4a4dc8c9475442ec63103264545010bf0bf4049c9474b4938a914f514a48c3)
(br 128
(k 6 23 0x29e12d3f30e54ca89370a8932a796b44c7185782944c56932284a195f102545450d2224749691534648789697633c6685ac4b91916e4ca72186132a294e206a48f5)
(br 137
(k 7 18 0x1712a26244cc498a13a4574b514f5a4489760ee4caa25d88a5c44888524e2dc638d315e8c85097120446440a5a17e31831caea4a4e4559711712fc2bcbb1222844096f09ca32969c61d21569c92d0935a4b889b11e2bc5f84caf22ce35c5d9512d21c4478ab17925a4c8451123a45a8624e843d251ae50c2fc99176464a905e42fd3315e4b450861494a9ae2244698bb11250c9ba1a0bb2be5a44094329e51c54854a5a1c64cae254545)
(k 8 32 0x5389d35cb893f33265cb99892ce56cb49790cf28e7a887a96928a1053ac6968878d32d28688c90f4dc4cd4310f16f4cc2d91926e5e47a8a1286a485190f62c3d41868694ea787a94f25a7186198e24a5781c687a4a668868778ca94e8c8af2be2849f82fcc78c343c53919524a1a4e27e2dcab15714f35c508a92ee224275491332fc9b8e3286334579762de43c3394b12650c548b51d24cc9f9471865e4969371ea5450304cd0d29e224ae8a926e545030d35254505153316a51c61a1e38c525272f22ac5392d2c63d539)))))))))))
(br 76
(br 146
(k 0 0 0x0)
(br 172
(br 133
(br 128
(k 4 11 0xb32ca48ca595728a304818cf12f43c86917)
(br 138
(k 7 23 0x989472b62dcb888d30e5153f22659c348772e66049189faae24422630c2be9895516a5f88d2ca514f52ae13e2b4c717314e1cc7585f2a228cab8a924d2f0b52aa31c868a928a244b299e1ea5fc639572ce33c75a2e14660855c5f95b246b996543c21527)
(br 90
(k 7 20 0x13f266102938952d2604ae9310971864389118651c3aa4e3ac668c70e32fe31c5188b2a652c9999e81874527262a784190348c33cf51272cca189f8f51374cc93a261372fc5b86728663c429134341c649d3d18e27a899231d23d4a1aae262a8917)
(br 134
(k 6 18 0x134a7594aaa5a4c4678b70c325a16d51d652e25352726e52ca7913286aa8cf274669850b7206a289310328cab89198e13a59895)
(br 162
(k 6 17 0x58c5fa26548cf096a2655d7122e59c49d0f26e30aad87d166674127186335952069eaaa25e7a889a8625aa88e9)
(br 168
(k 4 5 0x55d1324659443d030b8a2651d2d)
(k 8 37 0x12cbf10e31d3f15549c3b89544c51c555273065ad3f2ce5ec6648b30258c850bc9674fd2d14723ca98b384fa2654c4aa665cc13a68a4616e5185f830cbf14e4e88734c2fc5b95a0a349cb318225a44cc7048aaa67858c718f54fc998953025cc608ad31666a7a0ad28e9f8aaa4e5ccb3a2e246ae94b07a87a97e5d51324e53cc284293aa6827e968d1554c69470ee1eaa693329624ea98cf1c65fcae94f25e28e53ca99131c62cc9992748cb9a6217e45c930b312612662cb394f30c5753143c186978e30a7aaa66cb49233425e4d689b09d2ca5e53d25a6146686689d2142fd6707d33c878a30972a4244e312a31c1365f982938f522e81849c27cc74f47a871a1e1f4599232ea45ca6aae09797e2dc61a62594e90bf22ea1810a18e3a8cf2f210a54aaa9697f30a2aa818c128e2ca87881a9e20666896ae64bcae840d2755c2fc930345551365d4a3b568b84f52f3d45fc9f90348d37)))))))
(br 139
(br 138
(k 5 16 0x12f19e56d0d30c57a862665fcf530c8697b18e539671663bc3b83a99e51ca2aaa2d6b68eb0ef27693923)
(br 128
(k 7 28 0x9c8c327e50c469332761391d49b94f21e52da91236444e59d1635e49f94311ab29a208d5955d2da2caaa8aa90a2cc2725799e29eba8c702d3044cc23430c9c88a14e429a231c4a8c119e5c5450ab95b296a28cf2aa1d491a1a27621a33d2f1865d49191930221a3aa9a1666b89c8852742fcf5)
(br 70
(k 5 16 0x1031d51918e34c6195d08a194d288528a3448682149d1192ae2bca71373347aaca122568c1)
(br 103
(k 7 25 0x3d95e4ccd718e2fc598ca164338a7919102434938b31365c52d1061f4aa83988f10650c5f8ea1192bc599220ea15e8c8ef0911945f9a261443c488d7514464cd05f94f56c9993b28648c599452ca51cf512a01ec4d28628641aca2cc398cd0ea2bc4aa3258c9f95513a5a83d8d125a15b2326b82d46949c6530a1f44b555155094244850d15144d89518d3344b4f56240cd1d5191eabe85a850caf4dc8688512a51539)
(k 8 29 0x15744c42850cb69732ce34d6525a5c44b5551894dc7a97f0d487529e435474e446495137514bb92f29c2322aa3a8f52ea29e968b4a8a254a72ee1c497b9205f89126e34c4d8af15a2cc0c87799a644749695940b6a8eb294b16e58caf97f2ce55c818c749cb78e92d2618a3a9a2d27a97512a5dca725ec680b2a8653cbfa325bcba9672aa5391325e938932ee2547aaf219335268cbe98349cc49a5246614a298f3025cc4990327ea3858d473121d45997127e5d51929c4a8b51ea2329b97f2765dc97ab618635c4b435c1168c8972b4a393f5940ab3345fa327a848a265acab8b29372744a89796a535331ad43c09d3d49ba6626644c9312aaa82a52d53c52c52c77434bf825e4986b93a1266199110a9989528a53d391652322756902fd6512d56c7495516659cbb93f29c40d2f11953451c9516a2b6a297949dab)))))
(br 145
(br 113
(k 8 24 0x21cc711327c868639865442d47f13a244778ab16613a6784fc9f45426d3320215718eb2a1e18e4585fd3b3344c4ad0978ef21e899820c089dabab78b533e5eca188b0b51d4b9a8e1a29c83587d28a50c9e8a1a3253c305791666acce98149c28eb793913b3bc97ae211a49cad04697b44d010c323c568489a22a44294512a6ac515712f63325ed274f43e94d29e28a869512ea87831d3d08e2722f29e95344ca79372a2214a697528a62c5987d28629d3f14f28e27243c9b8b524e6043e88d18289901286ab8a88c3ae6594b79672ae2ae9f9432768a85a81fcb543c1863a8b311a29cb68b72a634422901435312bc2bc3e9332965145383a99a50c599150af27a274cf1524c4f5)
(br 103
(k 6 21 0x2cd5b2624fca38cd29e3d44fc9d9271a28c86691e19a86898aae29c968988d67a83d0b2b38d310e53c2994e54c4f8772ae43c5588340ca193710f40416329d032324048a87726e26cc7)
(k 8 29 0x15a89883116544bb98b26259d3d03289793f2f2594999372b612a93a32a38a928a4b4b8939048881a8e1949689d59c7a9a92b64cca892d1d43294d23c4f9af09562c655310cd514748989524e53d15627e3acad2865384e9660c34f50f10f2d444cc10182b293a3d4b39a91d24c46895d12a2d4a29192769e9332dc07521e6083f93e24456856a7a2d4758d30c3274af2661572d48510f4ec20c50c699750e2979330fa55cb39453d444cb30f51223aca7454061a5a45547262614a689528a50cab95129c478ab1bb31c4d9372262cc8788796a8687a90f0b74dc7487d29e50ca885b90f182464519711d44f49d07531ca6840aea13a3d53116627a2ba98860a064647a86925425e6890a25e31c31d3d10a3d469a2a25e2dca70d128629c9b8c743501)))
(br 117
(k 6 27 0x44d332ae0bf2a65f93a17c4d8912021a52f10a55c51caf1311fc2bd510c324c09344cb531c274a91668a889a8a4fca688994f28e54d2d26e2ca9c86393916a4b46b94719a30cad92740c868a7)
(br 138
(br 147
(k 5 17 0x2fc851869eaa6aa9432ce57857ad613a86a2652c44d33089aaaad93b4bc59ccf16629c77981)
(br 113
(k 7 28 0x5cc618b296a11c3e8c32e2404af13e1e44895715709331cbf0c30b63f89f9672a2594b887d28a1e443ca9122c986193a2f221e5a98227e27c878ad13a39a262621dc2e2ab97313e898c3276595630b717e7a94b09f4cc5187a9de2268685b9332ca434559512762bc3b94533c1a4a74bc28d43)
(br 103
(k 4 11 0x28c3e8d32667789897e31c429452762bd2f)
(br 169
(k 7 32 0x5f8ab98615e55c1dc8792e434c297d2e2ab8e92aa2d82b0b55ec5593b2ce15a20cc716e26cb183a9731f43484e90a0ea3985b84998e548878d616e21e2d44649f2bc20cc310126cc144c17e579ea14625cef4bc4049d95550c3bc5fa661ea698b3)
(k 8 28 0xab8999ea25cef2fe59c6393b4bc5543050f15d30c4ec17e5a95eb897b33227e638f52e611ec39554f424d7507d03aaba434b395e28e5b9a513b5d5690ab97e31d5115d58c25d010f21552629e87f0d23a4868b70e223c3b8730fa59c9d0b51ac0ad30d4721e274bd963276258404af21a5748d0254752bc5f86913640417e3a8ab1361e4348a924cca8578950e62c8578fa0ee4e84a81228e25827caf0e61fc3589b234c14bc25c609de2ca25e9d9811ea3bcb3897aae27ab5a6689830ca895e21e2ceb59a32c69d86190a604555650bf3d4c388993b4cc30cef0ef52ca282329790d2f652c58d0f28aca98751d5b09d9793361ecbb8c31a73d4af12e604b99651165ec4395729628c99a8609e81930c398619de24c429450d21f44d8c71463052f262698999660d32743e8971362444987a97e2a4a7)))))
(br 151
(br 137
(br 99
(k 5 18 0x10f2d53111e1f4809390b55944291909e554a284da1a1014c49c9431ae6bc8c95528a2d4ad2764b4748d3)
(br 105
(k 5 18 0x970d62dc40a7a1ec2d8730d212c428c11562b49b87d26220c25cef)
(br 116
(k 1 0 0x101)
(br 113
(k 7 35 0x43c4f8c315716aa3a1a234b39372a6694a789f15a614b893d13121aaa8a91753042a5652bc2bcb712a4cc2bc13e489a92fc8527615e554f513d1372bca38951ea26c59c8f21a8183e89e95e24455440a6280898aa227a2454519d05b8af59cc30f55c48694513b554555010b526c5553112a6bd390c29228c83b8691864cc4e9311451f4d78911260ee2d93b206304d11450ea3985f89f11a3447a87315a49c7b03fa6649cef)
(k 8 25 0xc31391ea4f4aa94311e4c44a87d0e626c6b855cd12724c49e8d72bc35c930752b4182a290332a28a6b87b35e554b286d10a3d4568911ad010bf2d45492712715623430c5a96e4045783d4b70ee24c1a430cb72fc8185c4bf0c635cbc95e1cc1b49108321435cab0b710ac283989127635cb54f430c27a5a88525a1d4bf5341ae9e90205f8ca3d53d2a42ce5789115a194ba94d25a1acd10f602d4f4c10fa15a6196a15f2d4bf3422dcb19a92726c4c8891346404469692fa5d49d9791a26b53107516aa88469314349d)))))
(br 162
(k 5 16 0x1c65cd5727635c194214a92453d33a1863350d0ca922aa8579d2878d314e4b47a943)
(br 150
(k 4 4 0xcf2322a4608a593b0a72bc9d)
(br 83
(k 5 12 0x5944f9ea678c329656c99a4e35c568b727231ca8901)
(br 105
(k 1 0 0xcf)
(br 122
(k 2 1 0x2d4cf)
(k 8 25 0x3444e4bf19e17e2f215e61a0227a344cf0d70ea51c9c9034dc33c851552666686687d2fa464998e92541f5511335349523224cc393f2a220c638c128e2fc938ad1863a44d96a17e3f89e9010bf40c5555b1869883445f99e59461a1a15a0c43988118e28c868618c119e31ca896a332b289893628e5949c93329665cada4e15e42863861926d78ae84da0630c7b12729a2069894b55c554950ab95501a26c3e97112a5790329a27a40c5796a4348c99a718718ab94b20649ca697b2fe54cad85f89315e3044c5032a6b99551d424cd70754ec4ed651575444c4668e3255750b50ad654435791a213133c5694718261cbc8c30c32a65ac9c8b72b63446ba1a19e498ea2eaa885a8c3114749650499ae09354cbc86d2fc9885a8c340c938a91313442ca57ab64dd3d0d7206998998e93521f4c396b2ea344a89392629d835c6196b5d50107d2149d43c4e58506789517e38c38d271828c8a32aa4e4ef)))))))
(k 8 31 0x8c91933c6912738c9f9572fe1335954715a2cc595430b2a32b588688a53c2a621e939a315a58cb3903464a7a6e27a98833c8794f2661c65a8951a4a993d6347a9550a9aca4dd45068aa6a894d0998e324e2b4608b71668c8ef05e0947a93e21e2bcc310d1523449d10f5c4435391034b4345012ba16615d4049698212d35c9c95d26e465651333444c4e310f1de59cba8852ba51c988f528a464bf90d2724fc719862626384c4e35a421e9e9472fe40c8c8c121a38c9f9390ee4dc639262724b4a189d54c4c480b1289843d271a62ac608ad18653c89845067a3249d3318e24e7188090a2268688990f101574a790d4dc232719de1ae44c578cf2e25348090d274345391133d48d)))))))
(br 133
(br 116
(k 4 7 0x244b540cb69452fc698cf)
(br 128
(k 6 19 0x8b92d11625cb18a32a243c6098119e31cb68b728a2f25488192d16e1dcdc8814c4508688eb20650c999572a64aca795d28a45c5993f1a67a93d)
(br 162
(k 5 8 0xbc8cf043c595e4a8a625b8a719e2fc988651225e50d)
(br 150
(k 6 15 0x2f2aa98651c608b32e66e43d52b4c4b19c9312594a1b56554698c7336304eb9950c21dc9392b2c689842aa20751ea4bcc3b325e49f9172ca614428b31824ad37)
(br 171
(k 5 21 0xb4a5646c87b32244b516e48c9992722e3ac655791661947a8a93025c43e989)
(k 8 32 0x4bc29c56cb7166204669332a6939851635745a5370974fc2d42a4f549c5389d26e334698811a24cc918c14f4618c740c4dc31d0351c2fc0bf6647aa622d4ae8d314614e6694740c608c7068a4e23c9f8971a62fca396e3a8bcae626216a28d992465950f22609d2262a53114e499171694ac51c498fa0ea4c421e40cb50753d45388d0b53344485aabacc9732ca6148b87d28424e7a96d72416a988cf2ca2445b5732aa8683d420d0349cd597315560449d2b32a45c8790a23644c879472ba3d451c2c65ecb3a5e6cccf8932ee51c599432da8d96f2ba4cc2fd1312343c43ca16643e8aab025a49588793f2f25745498e45c75ae20cd046cf51d4918b3182688269520ca4e83a94224c8992b0a143c194b50c217558c95a1a9895d1124fc429652d2c485a8d12e258c9598510a434614bc8eb24cb689eb3233c9f8452ca5a551))))))
(br 139
(k 8 35 0x1341345799e4cc558b30d62fcc887f1265c48992b09a184d290d2029c90a30454830c68b0a2fc5b94f1522ca2fd0119e305190320914e4cc8e91ae4340893304a1a22688ca4e234638b30c2304448cf0b43e9690234b1aca538818a91422cc7b2ee4ecc889ca021aea185953927e48c9d94330cab83f8a944c2322a5014ac2264ad014bcb886792f1864ec644bc9654050d091af2644508c12ae4ad5b0b2a7240d335140f614e868cf5157509119aaa86441ae40cb192f2aa53d854e4cc93333cc495b2e244c508e92864ac0c867a1a2323089c9865a8898b5206094229752aa5a433c6185a4044293a0cd2d499913256062ba87d1d2204869012aa19a080a72434cc93326e4edd116eb288d1015d4b488919e1f4d118221a4e8a11d44cc67851d191ae4ad4513a96816549c5992d35c4fd71464b195511a5145392b18925a5c49d8b7256a38669862e2b48a11a2664999ea33234581)
(br 145
(br 128
(k 6 28 0x30d132064f4ca9512866048c81ea27caf344cf13a5d46990d1421eab68678fa10a598c107525a63854a1e1892bccd87f26eba8c11d45589f16e0949e8b32a6174e088d0ca2742c8451a633cdc939152988e9)
(br 129
(k 7 24 0xaf19a2248c8d151c6789127211929c4f94f0fa42859c759511d26049b94e31d651864b47588751c698452e22246893912220cb293a18130ca288918e328186a78a126e9783298e4786893628a54828e6192d29c8c867a4e22c5184b12227c4085914220c9b8a93d4878ab0a74cc5a8c1)
(k 8 25 0x8daca43c4e84299a4c451c15d51ca7464f50f527a31ccc89d29e4acc0b0a0752bd51127152304638cd12f464b5051ccf4648908caca31c9595d1869d8879d209f8d3186164f54642e287a7a9c89ca6655c758878ef09d2765ccc318e3050d11b1d24cc6989f2564e46694226296848868a62899391acbc98d2fe19a9388f16650ca7897848a26b897513d1d4ca82bc54d27244638c108a1d4ae8b699a8c9810b54c44ed2b05aa724ac678a710a5d4cd8a916653d570304c75bc4398514e2bc4592b286508b285795d2d49396d102214304598675c454a1e1750763a8638c31de54cbf8b719e5a97103d089194c4ada3325084510a8688789889d2bc678852da19ea78cd2fe5c4228892a24ec7d057a7213e2dc5788d0f646c5392b0a730d192662a4f538c27c304ae94f2e24ec548a70e311313e57a321843fa8e18e9586891258c225390e3284464f510d2ca224a88a143c749331d64b545)))
(br 157
(k 8 28 0x80866a5e55c4bc899014c4464892ba232a2897a7e0af4bc778b326261ca78f52aa3ad3904b8c726e71a561de4c4aa90d2ba3ac4352b206a38a3a662026b84c50143c43cb88c70e34c4999522322a4c4a5a11930c998c7152604b290349c404e915516a35c7490f1314ccb29273024b45487d10a4e85487196a214aa9811123347a89d4f45b48c9953025144e5031d646c7a95d1ae43d69098b1250ca3a3624ca896b2ba6b89b05b49cb184885aa6249c9e95d1368790113d5c4464cd1191f4c09552662327496910a16a435390854b44354512f3d4cf)
(br 117
(k 6 17 0x1332263044cc7d2065bc25a8d9131a65c4912d2206988931de152638275130fa2dc98ab6266a38a2aa2334938b5)
(br 137
(br 150
(k 5 14 0x16e3045f995404428f50c231c2ae7a8e91225549c8611fc508930ea28aa8927)
(br 78
(k 6 27 0x30c4f46b8b20c48685127e58c168892d59910f5cc3047d0913446644529e4ccaa843cb99c6329851b52aa6b4c2a720b2b282c8d15c4345011d22a442969)
(k 8 35 0xab95d2064fcc59532c6344468652bca793726649c4894509c95e0cc95ebc963316644d789f1061c92b0ca638ef2ea46c3d4c297e2ae5b82d539434e30b70429a22fc4895e43c408d718e5c49ea0234c01fd73126808611126d45593755d7927a6084cd3d2caa88e90cd13d1822dc5f88d0ca435795a45e4a90b56542ca49cc78752445b8472ce0b52fcf532a1ea3594318e35c748d32a28c821432a60a02579852aa2fc5a4a11523d4999511f40cab6a68cdc93955cbe96315d40c4697324e54cd88a928a71806db917e1947195f2b6284be8913aa6648d8750ab90120d752720cc96a4e4808a111a194a29c6da8b9b5a57469af228a688b98ab1a2514488bc95e1145f8a92020ead283a9011520c59504a2ea404308ca55469b42332a884ad990e340cb197f2ee5cc8c93935a3447797b4f531)))
(br 162
(k 4 13 0x17b304578b730e284a98c343c999432565447a92d)
(br 134
(k 7 23 0xca8bc9952d444867a1e54ca195e31c9385789126e50cb5186142b492b0cf35caa9715d415733caf56c0ea1225a8b718652cbf9432565c4e310f186b98d72b6c789ca6609112b23624467a623a49c8ea808451272142458510f59446cef)
(br 153
(k 4 10 0x24c669571de2a4748f52725449392d)
(br 119
(k 5 18 0x5baae1ec6999a5ba327189f2a64dc25ccf0f6554a195733214e9e8d13d43352b25a2846089d)
(br 156
(k 5 12 0x4c48192b3164b4c38d130a29ca78f51712ba4045398530e3449694f1ea67927)
(br 147
(k 5 17 0x9885bc98a069e8896651b28e214b28e92b66149f94b2a618d38c878a746496943)
(br 150
(k 5 14 0x119344a70fe24d1b0b3af258c30a9e2843a89d3323a417e80aaa50cad951)
(br 128
(k 5 17 0x11b2fc3a8cf256204638c313a2f2689892aa284749572a240c2f254c4e9b919e304aaa3630d31)
(k 8 30 0x465312aa3a4bd98b1a235ca7979020cb54645188d2e64dcaa8b54c4a38a73a2464398932ee4dd3d14213130d0f1a627a6889e9ae3051b0b508196a1aeae89b11a555311a26782bd0f1ae0e4508d12ba15e3d51916721453b2a14b2062450f0cf1952f653cdc8932e6574c49794c49b8bca1e5946b88c99951d1b1d435c38c1d50f2e61846887f12698947087b32654bb8d13165cc7a94730a5fc9b87f19e819890a70a73d46896346433c53a9e21eb299a0ea464508e91364dc38d0f54c19e51d1b2962325f8c718255c508a3a1e236aa8fa50c1572d4cf1571d24f4af2f6554b29712a6ad82d4c3a7a2321521cd1b1ae27ca795e3a52b0f52244656908d96a51c4d8d72066143e8b198717e26ccf3125a4749432ca2628caa20618b5372152819891d2114d6a1e16a4083a9a2988a8ba21c6a78dcae65944296910f5c49d)))))))))))))))))
(br 122
(k 8 26 0x2ec6b8359a25b86b91e2449587d1232cc22c970939312dc8c8e30fa21c8192b27c35d3315611b2ec9b87f11221c3e93f25649c5385da3277852cbb45ca91a633c4dc2249e97649c679170d126c558a712325649c5396942ccd13f24e3c82a54f0891644fcb8a2e5785d90122e184335851125449997119e34485a8a0592a4b888131250867933179464aca720452066693d246544a28d32e22a49c8eb2261015249c95915229e6b868a762ac4e4d30ef4642a45122e1126796e1427189126697816438861464a2881116144719593421343a9652a25ac8597127a0e3464b29a127e5e4b88eb06e1bcb58392164f4a92726384bc8c92322e0751e5492ca1849e9711022848599a35cc3)
(br 162
(k 7 22 0x1852f2564b496525e5c48686848b96546480969142224d116915499824c9d9123128b92725632c39154b29591335c4224d106548c434350f20fe4bcb8840d1729cb295b246428289b934248c454e419a8c9c62724644499e0bb08409a8caf20e4b492b112404b89891014bc9995221a858464855440bb08480a1a49cac82dc32a325a4bc98124e55c659a222ec28329020f297857ae219699886892102988a10212a4c1)
(br 152
(k 6 24 0x5e4c30cf2bc9d256544ae9a118e1169d93d1c6464558bb0fa2162ec818cf127274559a22923088c89d48c04593a40c312164ec90891156ac95d1c41e4c1087a9242c60892604748a1)
(br 62
(k 5 25 0x1994bc4996329e49c9599a45c9095b14e624d093b2e2525191a2284c08e928e42c4890d)
(br 144
(k 6 19 0x1b115e48d0127a42cd099a5d40c879079654b488ba320e2274652760b3464ca92212233c558bb16e28466819072688509d212254889)
(br 178
(k 7 25 0x6893d29e574c299123652493826e4051709344d3909253c44c8908940c5e51b08ba26dc87253c20861139244759030b346c248ca276938cc86193316644c6520444d2333433d190bb2a460866a160d15c58111308a4f48d90b3023a48c8a9102d0845ccd23644ca78a115226e2149794f15249c509a2c487483c89d25e204524652450d16121a46595)
(k 8 30 0x2722ae2c8930921c5390388594e42cc208a70e47188a574309b532a1a2818b89751940a8818bc95e18829d5d224cd0979c6608938c72ba224a793315e33c6090f32c214809391d2224ae84d0ca2a838c489a235c748a315e9d8a188093945ce28512b23a49d8c1112a488bb4a204859810c326642c42c6792b23632cc0949246688190aa16e9d8c108594e26c6b90f2265449198122474a7a0ea8684e45387187714e5245b85107226d751d222c998050ca4f44f48990113e4eca48bb1de68881182ac89105a224214552742242c8492664044053906a42c409420d756468867af246c8091918e524a9))))))))))))))),
(br 85
(br 117
(k 7 22 0x2a4839452a225ca1907206a889b26651c8b88392e9795708f4f480860a1a4540fa505372fc4bcef09b97e3bd3105797e24d1b086a5a5384dd0348c27a8b92308e19c809032664b48a93f14e25a83a761513bc9b91528e18c499010ce27c4687f15a1cc4b9a613b3bcb3)
(br 131
(k 5 18 0x236a089f16a4e47784c92e45cb784b9a61a6678a99364ec454a39654fd132ae284538bf)
(br 145
(k 5 27 0x3b9a64acad93d2a24348a94b1164ccbb86925e4dc5095714e2d46090328a4c4658989de2fc5191b)
(br 95
(k 6 27 0x1414c4c388315233ca39151362b4bb9011372361147d13e1a531136554a197927a594ad8cf28e0ee7790111aae90d266564968e50ea49453917)
(br 129
(k 5 24 0x1431962543aac22245698b2368b9151172769b95127a4c45087f0a88fa5d83ba8a4948688b9a620cab8a7)
(br 101
(k 6 31 0x3e8a92b21dc3488f1a94e51722a8993d24a1fc5090d1120f4959572c654c8d833a8a4c49b84b2bc0af1f5172365145a9312444187507d27c538a3)
(k 8 32 0x4485da624e4a595b08e4fc868a29824f4b386f28e5649291715521a17316350cc12720de7793729622c8d97f27e1ad172be4c4418a34ec24c2ae5d9de20c8f08da624b83e9424b45993306996345c9f88f14654c999451de20c5999e12b4c44c8b515a284aa88f21a4049e8832b62cca19590933bc9992525a9788a93e272699010ea2441f83527e54cc394311e19c1cce509146c4dcbb106152a387f12e6788b18217645cef1362d434865492829ab22643782e8fe1c4cf13b07a6f4929590cf59c8b8771f40d4a9a6224a3486785dace96845c9b26e54c3492b0a62649109111a1dc4c92e22c4540f96a03e9762344d91727ea39de0a926c469511de2244891517654c4b98225a2ecb089726e21a8b89914722e2991e5789784b8ef2c64dcbb24c4b412a9694325656d1712659805d1f4550925d8530d223c5689b0fe1847293f11650a2626633ca7)))))))
(br 71
(br 97
(k 8 33 0x3a9152a619c4886f1dc4d8ad02765da5a19d130bb4343989129a2269f95711a4f4a9a0e264599631153ac9894b0508ee40d6f28a24c318732a6455070fe4c49f8534af8c65789927a26ca59572c63ac598ef4bc2ec40c4c8770bb245071de2849f8cb48c1dc55d0742c4344da4a1762f2898969d64f4bf96324a4c4598cb46c4fc5792f12e53848d2f28e1d69f97e2de0ea8d9ca0970ee1a4568cb1262bcc109a1745286091a5042353914b11a5041e93f1f44e56916f27e41cb49d629e15a608c227e58d1b13929e4cc4b95725a4ec15a9e9d61825e5bb0972cc8a9631162a89ca4a19685825e8995e11c419231592fca58a6aae1c48591b24a58c4992d395170a88a8a5a4f4538ea3ac729472ba2b4468a52964fca289da3606c50893202454b18cb2664c48592507e2bca3)
(br 103
(k 6 17 0x28e898770a92949e93146ccb19d42c44d4f14505da2653d3b4dc9781dd4f2822649f8b72369689daae07d1dd070773bc4cc8d87f45c26245c913940ea1dc9125c45c9b)
(k 8 35 0xc64dd1b09145c3992d27253c4ed0115a22e5b8830ef4c42440b65787d0a6579871061bc0fc93147534509de0b6a797603bae6584af4dc2a657a7e1012bc6311a28e4051715a89851d3721a2ec45d131164e45084740c1390554045083d22a1a4af23622a4893d12620d1732c26e45d131de4c4658ea07d28e45caf1961d52503f8eb2ec65a462268585d8912cc3ac5d9ca28c15e8b8579224b819c8089106e5797d24a54c919452624348591b2940c2af828a0654c5096f27e46cab93b12e18c3787521a48c8b91514a8387583ad0707d3bca0976494528cb27c0b788a52c85a0e244c113e154be94525e28ca990d22a57499925166276778b70972bc2e8752622949b13729c4c840c5794114a98840491a067594d0ea1233ac4995b2aabc875a664b4a38264eb434216488eb21a11cb387f16e4cc4d886a5e24c4b94715ea783889941c51d1711b494bf)))
(br 57
(br 141
(k 6 18 0xb889311628c598cb2264dc938998a50d31dc898af33c418818cb1d433d0711315e4b85449126424e3a8b3262264c309e90b30c6596526e41c58d1519e8b82cd3716a304a98a317659c8386912620c619274ec2fceb)
(br 134
(k 7 31 0x11719e89a0227c1a5390af55c33c9724a20c67a2e22c3088313e494608b72b651497953256698808ea1965a84fa4622e8a832c348972462845992b26e2494a52c8584e4cf49c19e2de4fa2620c318b329e0fc9d92712655cbb09392e2dc6598628c304699d622e2bc5289f1765149b8cf2fc49c2950140c564a687d2162bc6197120655c9daa21963049b90128a5444bcd31d628c5d93b2442e64ecb72ae24e3ac9f25e40c5f8a8a5a33d07)
(k 8 29 0x2848ba264b53727a4cc42d2726228c8a8c11173ac4880f52d2b652c9392322a504278938775149e88b26228cab90b33c4d88598624c44c4ec978a1514a592b21630c9f8eb22a19e93819c459762dc9f8eb1362643788315a4f8a28a125c8b84b877304136a292683845d3732c4b48b97e1272fc968eb22a26c6597127616a8989922e4cc858c340c15d12e254499032de5045a89944c2dc8a86b45cada6e1769993f1a12fc61844d3732c0b74dd011ca25c5d84dcbb1ca25c9f9172244a93333c4d85ba7255c4b5272bc4ac4ad0b4944dcb395e9793d0bb4044d8911662164b8932625bc6592b14652c2ed2726628aab8a691348c33d1512f24e4c857a76276838d312722a8189398616e20e4f8bb3ac098a063aa2a051535232fd53)))
(br 134
(br 43
(k 8 20 0x30c9d88390348c51d1709113945d330c32ec9b851d1729a564af0af2b29788ba5620e276a8941112554618cb2564bc5fa3615e2c2be89d9de52c9b90722a4b48da4e19628c5d99e15e4ec9995313e33c9592316e2ec518619a64b49794540413e9789312211626634c7716e7786192e4dc25c33caf45c46ca38cf1845344987796f4ecc113b45445ccb09f25a9384dd2740d131070de619652ae26c4b9de22ea793715e1de5d85796e14341c458d328a20c4da5a15e6088391a27c0ea9697e2464b5030b72de5185d90349ceb)
(br 96
(k 7 23 0x1071f47788b12625c1e8451121844f81103e15e3bc5d0910489de3e92d1071de4a8968494bc498cb5142bc7115f16e3bc9d90713e3689b92f0e26544b8912c2208bf080ade254585152965047597f2261851714549c2bc3e94b1164dc838831263bc5f86124e4944f8971a41f48d0ef16e4bc818bf12e49cbf95528e27c0881f08a0f4b5)
(br 36
(k 8 27 0xce778615ccb287510622cbd9152c64dd1320e55c85877a36106285170b522e9683f92d13e55c9b9d60770772549122a494858a51425384b93622e52ca89de46c4196a1fc5092b2ae2665e4b728a27c4b92d17616e5453713356c30d070a0a6697850a16454d30bb053a5e61a0629a2c22ec57d394ec969372f240c85a4e1a629434d3b1765981125794a3bc838b31064b42bc9b1161342bc4133c1274cc9d9752ca56ca095945c564cf2021d49588313e4dc3f9232a252c8d90b22a40ccb)
(k 8 22 0x151061a2a24c7d17e674508a38a12561324b971202a288bb6252c2fc57a060bb44ccf16317652c3a90355c44c8199610719ea8a760a15147588b8cf06453a7218654c54cbb1461832ed370192fc659170af2721d4ab93b23628c5d99e1740ba5784d12e2a296857996284410f419630c9d8992bca58d22944b49d8839861a46587795e25a30c65a2614a4cd390cb09719c9d87d45cb50d30fe25c5d85f8d31462ec3a9d614e3e8cf1842363bceb21626c97869a0e15e2ed452264ec4e45fa2e0ea468a31de5792325a4ac4b8751362fc45d4f0de28ca88d8a0e0bf23657a5e2ec13483a9a2364bd0309342cc30d31174b4b313b22624c4d95326655c919512c642ca294b13e1fc818a332c91))))
(br 77
(k 0 0 0x0)
(br 141
(br 43
(k 7 20 0x1a64ecaf0fe15e228972f248cbb28e15e8b857a4e14124e7793f22e838699d620e5185786f0fe61841c939864bc9b822a765389b9262449688d1422942790328a44cd312e2b4938a198628c5b0a718622a594972cc3945d87b1a64b4518971132bc4b52733c45ccb1310ea11a2585f1313acbf)
(k 8 25 0xb98fa5844c9252664f4a195e12615e9b897262264ef0988af1dcb50a52cc146779821de53898a7e26e8189ba5a0ea658ab89b89757c378cf20648ca285f2f24bca09872661264dc678cb2064947792d29cbf033d1317e4f4af2ae2d54709116628e578a31062d4498c14ec33c5aa0e2be07141d132622ccb18978929325f88396a48c41c751964ecc30578579229d93f17e4ac838ef19e1fc4b99945c1c42d47b27a2344a87d0fe39456897986144418a316630430c60a2e1d43082bcef28e1ac9f8a34ec4b5071527588b8928c34ec4fccb17618232c256a395e9389da8615ea2951165266898a38a71765a47593b41c49d31077113276578a11d629c599153bc5141dc8986f1de2cc269222ec19c5327a544675310ea41c56848a5a0a7244e533c49))
(k 7 18 0x27c57a4e0ee3051715733c41d5113b2cc55d2f2562dc5f867867a7649d150bf29e505311174b440ccb08b1d624c4f93b5743092b0ce1d475ade1169f90312e13ea09271030935bc75a2e22e5982ec5088b22e578de19e40ccb44c2bd25)))))))⟩

theorem closed0 : ClosedState 0 238 (0x43004000000000000000000000000000, 0x100100b0018400000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x41006000000000000000000000000000, 0xb2018000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x400000040106000010000000000000000000000, 0x100004b1098010000000000000000000000000) := closedAll.2.2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, false), (136, false), (148, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, false), (109, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, true), (100, false), (88, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3.result

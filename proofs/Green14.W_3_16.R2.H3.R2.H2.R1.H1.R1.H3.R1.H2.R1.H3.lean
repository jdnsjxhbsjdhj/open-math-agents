import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 4 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3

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
    ClosedState 0 238 (0x50004140000000000000000000000000, 0xa1118000000000000000000000000000) ∧
    ClosedState 0 238 (0x1001050084000000000000000000000000000, 0x1000100a1118940000000000000000000000000) ∧
    ClosedState 0 238 (0x1000050004000000000000000000000000000, 0x1000110a1118940000000000000000000000000) ∧
    ClosedState 0 238 (0x50004000010000000000000000000000, 0x1010100a1118140000000000000000000000000) :=
  ⟨(br 133
(br 154
(br 123
(k 8 22 0x2562562569d8498cb4c58706cb0e5f93f04384ea788693715158c7f13b1a427c434a7ac24f4a986f27e43c53d37282ab9590408a7926959651b227c838772b24ed331c926e9183f89931cb31625945689907f2dc698bb10d53c99879937584b783cd371dc3493b09931c4ec9f44c4ac53d5718e46c918bf56c50c9b90d0d953caca5e25606a4f88d122256598a71b62ec87887aa60ee8d8c70d948c7305703c9025b8b511629c6d8bb49c2dc568d596a29c4392f13216a53d570bb4ec2ec9f24649c95)
(br 121
(k 8 34 0x13760c4f2b6554a397b2b258c28d5d2de2e43984da1e5b94321a09f2fa1d4aa8872ac3797315343c9b9470ce61c09e9f9961dd1f0b521e2e4b312722ca894b08f9b262d1b27624c5842ea2245c9510e64fd1f2ce5b9872aa53c4990d11f46cad89f9964eca1aae26e2ac519511721c8878558ee17c59943059856438b9a3651c4d9132ec32c4c8a316a44c4d8b326e4889b8f62ae5946c9511962cd410b28d916947d274ac53c879a60ce4345a89315a2644192b2264fc938a326e34d2f0611a146c979630771325bc318b50ce27c3c8751862cc559af10e1463f861a1e2265ba3e28224d4b10f5cc43d4f11f21e51cbb09ea226981590f11f15c43d37262584c7973106ac86990d32c9597e25643d33)
(k 8 30 0x5fcaa82050513629c48cc72a2262498910a398e47cbb0bb54c31d0d11f1622dca390f20e2453f0bb1629d856495ac22445f9530c720e4ad3721a26cbb87314e51855495a3e4c421caaa7e20c31d23222559960b531cd08b129e2ec83898a8e48c419692568994b09fa269988f91615541c5694716e8d90f4ed1f0ee21c5590713e504ab95932c5893d0fe44432d47296196919331764ac41d1311653cc313b26443c276408a72a224d312b644c32c5b92b2ae4ec4450f4dc2dc5fa3616e868ab11341c4ac87a66698898bb2ae93850c888b48c30ab27cc395524614e5190f11b51c46cb747c89887a56262a79960b72045590615a2fd5310f2e41041249f10e2249198e2569988793249d631131762249e98b1222b4aa9632464aca894f2b243c9391b1b247d2f11112b49c2dd372aa26e8794727e2223981d50f16e2648293e26e658aba0e24cdb)))
(br 131
(k 0 0 0x0)
(br 152
(br 130
(k 6 16 0x123123424979030cb26e879ee2345c95321e5d4a098e21ea5895a7e1dc21e95a765e426e65a2629653c97a9a1030b34dc5d84988d28e22c5b89f31ca9aa21562dd3f21214e2650f1031625c94b47c30ca68f31ee27d27)
(br 186
(k 8 30 0x4ecab27e364610e634c9505f4acb3a4a8f3544a39270b743c6d89f0613dc2c84a8f212a2acad0ab0c25a847c8d2062b4a191327624ca686522249c6198e0504d91ee4ac4094725e5b89f18636c0a8933125355516a2885b8ba12a444468590da364568c75e431c4889a1264453d12f4342d45686d14e434a18469ee588aa8b72b25049393b28e1247b8ad1025449e84d06a1565890d18eb088d93214f27e57cb78b509336c5f88714e2644349f10d51c46d0f0e621a9593d2b27b8a38bf4444fcac95623661886a4e0bf46d1f11f17e4ecc78f325e1ccac94710243c6da060cb2ac44c9f0b228e564a70a724c308568f222c619271661265a98e3a83368f959554638931a640cbc99d27a4444c94d0ca134b9)
(br 147
(k 4 8 0x14d20643c5588517e5cc8f8c7)
(br 74
(k 7 15 0x29c7b89f11f2ac3dcdb1d40e4144ab1e63dc6dafa1963ccac92327634c6d9464ac2b48f902156a98a888529a5b8a732c3a92f2064ec5449f1323647b85d8ab1b252cf30e636c8d0879024bc8fa7a23e4dc4390f03096e0c27b90f32c8193b2222fc4f8beb6a054b5)
(k 8 25 0xb744c959962b45182593e0899267bae615a1f5110e623616e7ba1e2e434cab0cb31c9786f1221d436c771e621cf728e2a69595f0fe1969f89f13216e9b814e7ba368787b97216a43ca991b2b29d82b5372ac43ca393f0ab1329b98eaa87b97909a31c6505389ba5e1aca397f22246c599431961fcc740c43c5b8958ad1760e4558a70ab31caf8b1032d63684a793b09e57c3a8aaaa891031d5f16aaa8930e622ca593f1722dc5d98b1324f8638a730c32a3e04c94731c9787722647c618f31d448d612221e6a985aa9a6b42e97d04c8b511a2ac6c8cb31e4447546c5c86c93718e22c4387508d40c2d8771a63cc27c5588725622d1f2222a90d08a194bf)))))
(br 134
(k 7 33 0xb5176959334ccf3205550d6574a393f2d22fc45ccb1131449f0b54bc27c89042947244358cb29c544db04996a8d89f8bf19661895a22186918a3029c5f8a32443f9961c4799562ae5b8aa8db1ee4c85a89f31d4123e49cda9a530a5d45c8b1)
(br 92
(k 6 28 0x24645c899271361a449895966244519110c2aae87853a764c8f7296244b995f15a28c8892f16643c9d9e650c5d89d93e16e8f8bf20613e638b12ea2ad3d0ca0d4828b5)
(br 136
(k 7 23 0x5349b9962cc429572962ea878b524649c4c90316134c9789b8a736ca0862cb7933534a08615331329b8c29275843cd0f0c2a6e264d32464bc5d8c3095a6e6d96e1e643c468b5296574979272ea30cbf0c24f46c94b2664acb096d0ca5b8b114d36c3a8bb2b230a8792308117648c5187332c8185a9a6505530ad13b4f44584f91a214c706054d0ea51cb690f4dd1b)
(br 90
(k 0 0 0x0)
(br 99
(k 7 32 0x2141e49f14e1849b8b72343b9530e61c45988714626c214931232042dc8932c27c7b96d2124ec5994b2ec2ea555873924ec9b8b32b621d0f17544c51d4d08d23e55d171632b69788f84bc7548d0308511404b47c9dac63dc9f9372ee5b44f88b16e43c898a3264136569869e9050f746c27a5589949c4dc65)
(br 176
(k 7 20 0xb12aa29c24cb70952fc12695a6650d3d13d44cc29650b3a5621e9389321261449d052aa40ca79432b42aa9baa215a2762144489517653d2b21e34c27d0916e0754ad5113d5345f8a73dd3724e34cc294321e5944f4730ad3dcc09571b217e448b1aa253c1669ea262c484a4629a3291b)
(k 8 26 0x15327e49c0d327e40c7b8f362ca5a2e57c87824cf748c5452b1032fc17e6589f91716e22cab9e62065394b21e2ca4f87990a8f85fa5e49d3d12b1942fc40ade46cbe89d8d928629cca95d33236c5f8854f4569432765b56511a5a4be9b530a17e4a831a6c93b1a6a097d23e5a4da9a574428eb495d26648c5f8ad2ee53c8d996122d48165245bd31a6957962449cca88523ed88ae8b6b164ec8bb020ab8db4147b89f2fa66495933246a08d32eeaa846c568db1961fc438a732a5f46989f2564cc91a822aa4a848d3d1e628c438a72fa51c3291b3024acbb90a4ecb2aa21694ecb1049845cb723e55ccb1123dc5fa7a2548192707053f2d24cc255270e69e9e613d27e22c518890fa939b611f61551162ac834c9515d2a2569471ee224254bf42537))))))))))
(br 123
(br 109
(br 141
(br 134
(k 6 15 0x205412d5311964996134a614aa8891812769a84293214ea288f0af2dc4ec26a4795e13523ccb1662765389aaaa58927)
(br 140
(k 7 15 0xbb5343aaa251c989452561474ac6b03b29caf17750c9895e97a9a4ccc084bc9354c9195f16e2c4b30910d220c4298113213541244974ac8793712a2bc5b8ad266144c2846a0a658588cb0af25c539811322a256aba1634dca194d153514c697552426527)
(k 8 24 0x16218ca692b1262b55517f29c9d94730a65458c5cd314dc4d52729e5789a8aa19424c29c7b0ca204b513b12641843caf0452654503ccad24c57898962204bb08d15a4ac4189109111a538730b125ca192324e57cb315311e1623789895a4acaf90f12b2bca39960ad32c4789916651c9192f14e112349ab24e6543096e2621324d4af0ef2d4798831312b4939671354dcb984c4ef27614cb7898a6e3cc99a5e0931621ccabae659c9b93532a1545796629e2ec1f4b12ce2627792712e2629d8891315243285392a2642ecaf5342e22be298954c4c786710623c2cd0f0a75145799651c770b72622645792b12b2ccc693b5044ac3a88907a49c378692ae4ec4acaf1025c4684a895a077514a095731a2249d9221845d9434142ec49cb71621dc56a0e20e4ac85)))
(br 140
(k 7 25 0x9e95a1492b4ba95330a5149304d2dc36a8287d2f2999952824f45d85929e56c9792b5442b4251512542a90f10a49c1349ea8a21ec295e0724f44ac930752ea57839af2184b305d926868a288f2c40d2164999412be18c2e95e1242bd4d2925a84cc9bae6254868b716a0c2428ca26656454c8796a2b23282d28a13315e8693751c4ac5110f6144cc8f08f2b23184ad955044c54d050cad4cc95a0a41ccb)
(br 135
(k 7 20 0x4bd3711e1fc4489713218c4acd32a60e64d89587f0e626cb10a28fa2b43bd9b30a5643b98326223caf08510211a4f47326223cb71312d454c4ac17cbb0ea4352f15e2c4b313d17620c338b70ca5e4ac87d16a2a68490d11e3489d9961493bc554868d64dc254d329e21a4189593632c27d672b25e44f49d9374c4234b30ee23c79a6a1532b2d89650fa5249893b4cc15a2445d8b34f44f44795e26aab8a994541c41cb0a0a102329090af4c523)
(k 8 31 0x15ea293710e1acb4a562569c9793029a8811452145d849966564a08550ca14f504a387706a5ccac93b13b29c348992be1bc9105952b13629c992dc26a498b70ee2143cd332d41845893b2ae4ccbca5e2de2d4cb4344e48d12a03aa92b08b72fa5ccab8cb136574538af2aa5443993912a8485f44bd7514b4d42aa1a564a69412be1949d8772924dd310b52129188491e1234dcad09b82b4af23cada461a4309790ca2244688128a424514779312565d8b71665342bd650ee32c499492828293d))))
(br 91
(br 101
(k 8 32 0x2824d86b30a45c289752aa154428899170a2634359792541cd39117256a988721226a23d1f10623e8388b966256828998954641b26cc9b12a18ca981f9050c6a88b309a8d84f5135842348d94e11f3cc3386914e4e41083d1062ec930c58511262ccb388f4cc4652b23e50425cd90f21f440828a0a134b28ca29a2368296311e254b0909136448219132bc5844d4f313d45c8c84d91922e3985509b4143288d92e29c9c95a11a44cc721a2262e25352b10f414a89592be20a8b9071454642c8a2aaa106a988686a0fe4389a9160e657886966262232998f323c24c8908f47c4c48795f0b21b49f90723e9c84e48d12621c2586d1125388b89aa362a84d5050aa4649c8792b4b1089aa653ca490921a554b5833a8e6acca84995947c8388fa7e23643d3315a0c62369990f28e4fcb299528242483ae22624388da2e5a44345fcb108944c8390f22e4240b5192d2262309650ca9584d50d3ccb5)
(br 121
(k 8 28 0x30a27c9f917042a9e5451b28e55491a625bc4493f22e564930a2aae9c85f95929e27224c3e8b128289aca2362a828a9886155cac94111748cca9852ea5944488f0aac08499131a445d330a394b515652e62ccd297d31a654589614ac9c9592620d4ba9550aa868b51a110d5953504fd732ca91a0a28a2ccaf99d28e1f4439553025dcac96327259c4793f26a31a98a9211312a9ea4e13f55ca4a1e2360e456d573322269e8aa9722d68b92b11b4149c8651134351f11b26a2b49c89702aa364f49a93648c9f91f14123c5550f11b5bc4f88d96615a8b89aac22364484d91329a0d4ae96d36a694c29952ea594b102fa3647d05139194d9)
(br 105
(k 7 19 0xc293d32a5d45a8ab93d4c4aa88ca0a59444d09157434498a79762268b8a986b2e54f17e39a2e54429aa2a322325889f2c21a45cc58a1a0d65a89506b2624348110d0be8983096695810a958e62cc478654e457c49a6a13129c5149ea1e27cb39132a6116598bf20e1a523)
(br 93
(k 7 17 0x48c218a747c23c232c2514a684790622ea484085154cb09654ac4f8a713631c6308714e398b121a10d1124248f9054ac7791718e23c9305691e2c4af04b8af54c58853a3e1cc46a56224a98ef23e25c4bc8311f65447c4521a45c8292626a63458c891a44ac29d1f49c58c83a468d8288204daa624a8732724d4b28c709326c26d171575142544c49322e5785a85a43513)
(br 52
(k 5 13 0x27d3d0a2194318b52824242e50d26a266bc8ad13d47c17c67)
(br 89
(k 8 25 0x10a4ac848553021749391b0fa2ae174250851848784284d8c25541263093d4ad4907221e2682354521e232a88ca0a2ba81ca0a13e4e43f96206724c9391b0722c48c8792b424d0d1574d42a2959231164643c8ad13323ca991b27a11627a9592313e4290d12b4e457c3f90d4d44cc95ab68f89393928a4348486110d23e1749197215a32935282b284ac569262342e49f2ea27a2a9411362c45953544c1054d4b9a56424ac86126215443822a3e1628994d2925049c81628d8aaaa8250512141545d27a194d9)
(k 8 27 0x12cd912f43cb78bf22e10c256b98af0d623c9311721e338a392b25e23c169175245dc4ad5521e45cef0b19b22c64993315e0b53116b2e643c8b85b15e4cc988e612643ca3a4626a4c4ad09921a31c8c8811726149932a1ec850c21324483510f2c41ac9f88110a468a38aa2b4ba89516a0451024ca6a0832bd4d02aea590646d470ca2d40cea28b926220439951272236a09770ca2a6b18b54ac4e48c95135a0d4a097527a1944a87a1711445c87d1622244090d2564f820c994d433a5144fa564fcab895a7aca8bb8b50ce504d78a88b54c49e9652a618e9c93529ea684184188a614b28c5b2a55c9c9352ee27d2306b1325692606521a4252b27e48c939af23250408d1f563674a795b2f20bc9e83e8ce2b4255670b28b95f44c27c264ad21a8f887)))))))
(br 79
(br 105
(k 7 18 0x588810ca23c98847afe4f416291ac21265f8255194dc1d5090bf13b2c50d1191dc0f69d89544c1024a8772325848690a32a08f4349326a57c2c4caa76266879091195242aea0a2e21eb296a11e2142ed170bb48c8d11715f0fe5cc9582b26221a8b92f10622ea490a0e4589352cc4dc99)
(br 153
(k 1 0 0xaf)
(br 83
(k 6 16 0x2466391a215452ca2d4868b90b911e4349123ca29312565ac4d52f22e465491492cc4bc772ec48cbf26e26441893)
(br 69
(k 5 19 0x9d8f64991f09a57c4280310611e7992313226c6c85b0bb4341d4b115a1263bcaf0bb21c2fd37)
(br 119
(k 7 23 0x6b11750c515832ca1dd5f28e594a489321e23d612ec4d91f16164c5348fae62641cca29650fa5548c89927a5c85d8a88750f21fd4d05e18c2048534a5a81acaf93b08545c2c95523e5d84096a2656315f5e4438ad24620c57937)
(k 8 25 0x9392b435652cc4d8550652e443d0514b1d4174890f62544bc9a96a7987993212a5249c93524eb083d8932c42d48512f23e47886a8e2c25684189b2321cc0ac8f15a57c4c9071620bc438690b947d2309312b29650d3125e43c9a92713d5249189eaca102588988f308548d610b11748f88f8a8a625945a9071220574c5130d22ae9e9192e448ca1898a0a5848482b23255ca390723c55c5052b28e24415d1320e2245ca1a5d89792310d2143492729a25689899212464839472be47d3702fc4d86724c29a264bcaf90711e1ec9b8992922b4c709b93d2cc5694126249c8f9472d641c848c722e434d90751322b49b8771062cc5a92312a57841c1728f90d23c3d82987b44cb08a1a8a08f47d1711f20e4352706b48c47c86ac62ce23c14d1326c21a5c88705e4d4a389724625425d6128a9584782c90228ab08c723e16a8690a5d88315a4dd3b))))))
(br 160
(k 7 33 0x15328e0732361fc868ea4d88511e4146988128a22c46c5789619c4888708d9874d49888b28a1c4b30ce2563f93b27e1bcb4895902236978598ee1664d46c91a2ca2d4850b528a555170cb2243989b91e21a9985fa460832cd3927a26493045cb524c871490bf4ad050bb34c4c49e92a49cf3)
(br 88
(br 105
(k 7 22 0x12b45d451454eca888b9765349987f2722d43a9351060815149a95f2e68689597329a51c5c849a0a1d42d86f25e48d1908c9394ad371660a745c8c92e41c16c21a9d8de4dc4192f0be2d41f8671664643fa1e22e3b826d1724625d13)
(br 101
(k 7 21 0x5152b14e23c8791f2a21d50d1454e4aa88ca0a2564ed310932769b82ec93256a984984795e43d3509322e47c8113b57c28a869e641c2321bc9f9612ca564aa93924ca393b21e45c4dc9b2b40ee4983d9190de4dc3a965112a39072662b414d3b15e57c2051744c51c24cbb15a4d48f90f25629c578550ea57d1b)
(k 8 26 0x2cc2cc934c44d92b0de59421c988af15a5643787548ca391720e44c44d3909343426d3510f25651c4390527223d3b12e9d93658c750e211e56847a3e236d685d47554426247c9723423d850f35f4005a532a11eb28451315345b44e4af5142bc2e86f102ab85cca8a1a49825c9310257c8788904ba1e19c4788911a438868ea06a3d95911b15448d070af44c4348791f1bc55c9d9131dd3513b0f6126798a1a4626c8b91b20e11245caf414bb0971121fc174770fa1764d84991b29a4791726e3ccb5049d1b1728290d32a4dcc295902688a0c48787d5145a9330b344d1911b2644c4a7)))
(br 67
(k 6 33 0x1ac9318126c3e88f20e4c8b334c418538d214e45d3b0419324b834aaa0d4b90b91949a8551512343a84991220a778ad0ee3645d85bcb32be2249b95b2964ec468ef14e8f8829962542568696a31c938af)
(br 86
(k 6 25 0x2269b92b0de6595507f2cc3287991e0973cd6f2b20cb3cd051721e69195324c8390f24e1328b8ef0932bc8c90927229c1ecc7)
(br 64
(k 7 32 0x4c44c9e6634b195509e594ac90527a4cc6592626a5a8771121cc358bb0d256cb19572664f4f347c2d52b2a651c9f95f0cb4ec8490f24e1669182cc9345c21a5995520a4bc8390922e1549f8892be49c879471fc3ccd31de31c0f482845d3d22649c8d91f2464c4c690d2641c8612aa234449090ca1545a97216a4a86f)
(br 90
(k 3 3 0x2264343f897)
(br 83
(k 5 17 0x1174c50520e0b4248730de0de8793734c3d87521a4d44348798e25457939)
(k 8 36 0x2cc478972aa989a731a3651b22e4cc23d390e64fcac89a9174349319654c46c478990fe32c3997717650c9f93321e8286924e7995f08da8aa3810a8b90f0d220a2a242a3244c4695911e554329726988291212e9d8698de28e6388d85f8c711a184329552e40ba5988511e488bb1b22252315e1542cc469171de32c5d82d092122869592c2132a995f27651c638890de15c698ea1660ec47844d355f445d710962ae2e88b0b348cb286510a0425d9592a63bc658d30aa5ac3795f28e4ec6388912e3d895057857a2e5f93b28619c43c8b98e17e4188c83ba2e698369221bc4c48693711b2e49a88d9375249d93311734c1cd2b0851ec9393f21e25c3f8d93cc4c4cb26c052425d752aa9890546c1094311f4d4ac93913945c9e93f1514ac919e64985daae3642447f1121bc524c72764cc77811e499372a25d4839091064644690d176554b91661a4d315e2552f)))))))))))
(br 108
(br 119
(k 8 39 0x1343aa6a0eaaa89aa3e10a5393711e11b2d62ed450734d497a621a43c88b24651c2b8c71262044793d0288a6aaa0a40298d2468d94711e1e44093d26c51c9926e47c4b96e18c2ed0f0ea4684c9120932bc950af2269d88795a2441234d4451021f4249550f622c2a89b1370d45394d04929e2ec21e4d8ae44d310bb23cb1030a6391f0aa5b93513554c3a8bf1765851316257ca688f4e428a2c69196e8384785515e2c51705351b2566543e937102594ac9470a357d554242dc8710722e11e8488b92620c4d8991621d4458a713b47c5f93515a2bc9b93e13211304990a1541395105a8d8b12dcb293607309946cb74d4214491352043f82a91e10a4493910e49c8f88992e27c15c9ea2e1263a88983ca3645cad0ca01f46510a4fca497d2dc4da8a5d4169350ee2045693d12e1c44488f23e21c9389f27210a4c9462364888d917254f3)
(br 121
(br 91
(k 8 30 0x1460e63e92b414988971161fcb495313eaf93315625c3992b09b17c2654f2de27c3f98d2342c8cb07711a47891aca15511e8d8a0a2625c4f9532b2534b292b30a4289a87f1964ac558812d2584b695911e888b308517625c4494709baf22ac2ca0a27c9996f13759426e8d91e2cd2708f28a9c8515372be51c9593f0d656c59a9202295689a7a113236429311594d4ad08990511e9b84d49b2826b4ce99531a534358b32265d51b29226e9e88d90527e125470d44dcad8830d6124bc8a294d4c44087f14d51ca996f32a614ba96513e23c369592724f4889622222220732ac77105224a788f2562cd350854f41144c95a4e4ac865842aae46c5988b146898828722c51f13d2624fc48ca9aaa2aa8d97520a0552044b8ab9322cc4da6a24646d9909f0e4b6a1e056a7e9e9752728b85e44153711e5248d23e28a8b95934a2be988690f2204879112ea5b4a78b305159465)
(k 8 30 0x1350ea488b129a54c95939156544b328224c4dc58cad1061f44d8934442ac650e622c4d4c328a1664e485003e5586745ca394f32c2a9352c620c978931361fc4590f25481887a4613504aade554670ca2151f12648cb08912a22b4459452ec1969a95525e214489032561949189328a2ad31087a3e8288b8cb2564bc989350fa214398ad16615a3c9511164dd13236224222559321765188b826a5544890527cab2a64fd1f0f62c43c95111620c2ec9b256194498a32362648d))
(br 154
(k 0 0 0x0)
(br 74
(k 6 29 0x23615d1f32c5184522244c9b8670c34ac9d94716345c4448d0f62649788320e819091454e440881a1e2b44b88495e24c4249f)
(k 8 31 0x2364e420a24e9888198644c5790d0a314e9c98e0fe9589f16e4449906a20e588b30bf11b11b18e4ac8d41ca18a2a1a5049e9090b144c889961031552ac7547c2564f48491122649c5b941234550b120647ca49110ea424a093d12625c4d8b315640829d0327227d1705b98e51c439491024243890d0bf0ea414a494110253c4194722241c4589b40c1e84d0ba0e244c4b8d207520a44445a0623c2287115e26c6d12f24cb28c32ec32c4093d13d2c50f09f04791116621d312d6654458bb16224c27d071d4ad0a898e47c4588f08d2dc4b87d08d4e44089321e2cc618791940c340c9925e0fc8b93f0961644589f1962b49c98e194a70c72dc43953102434478970a288f206424868c32368397624c2dc538c317610c958cb21224ca3099186898b32141464e48d21222c4d8af21a5044988527a44823647cc324e2ec9790f10a23c23e5f93b0ba2344991325e49c9ba6241d0312e27c1950d15a4e491)))))
(br 93
(br 109
(br 119
(k 7 18 0x12f2764f8b513d214828ad2e64d5132aa2b68389da1221243c5395552427c930731268c84f95e15e414a688b2a219c4289325e4782d5310a3514514b1131524255191430955bd3b1532764083b8b723493898893232978a497108a57c9d98f1a40eaa4a1224e11a9d8e215f4d4ca98f2e21c4a693b09a2a28ca8230a266a28892151b)
(k 8 29 0x5156f2ca2444187f13e63cb194d29e51c3384e5571572f24c4d88a2aca66c515532de46d2712a5586f0ba5943d94f0b21fc4f88b10a2b44d5472bc1d442a1a31e9da2656449813528a89a7a9891b2f228a99857a1a236a384b9e65252f10555413e588b528a15e8685aaca2b4488570ce3cc4995b2cc0af2dd0f13e43849a06098aea262262baab215953c8292f2bc2c50d13346d0f2ca03c2bd0312619c8f0ab2362ccb293311e434a711b50c122a2847a7229a9a8ab21a4bc524438b749c434a2a3226a4bc8caf22c42d893a0683844c8690526a5bca3a7628a2328690a2323b8a290254c9e9312662dca48978af2922cc9d94346c49883a063cd51))
(br 121
(br 119
(k 7 20 0x11b4155713615144c9f2b65dc4c4b711b1332dc8d09b51cb289aaa62a69e8a38a0a36b081951f49c47cc308997223e8d9620b113eab9652aa4cca4a8a23e55d1707325e4c48fa720b62728b91e0b52aa13e829351862dc4d5531548b8450e21a4429452364e50f)
(br 135
(k 7 21 0xbc90521a555311574d40b6a7b325942348da8e292a29390b713127cd30658aa47c2188528a524ab93b22647c102b091a2d93e2b45c88f96226a34cc316925c24e468659a6445992ca1d53d13d11f2dc4509b1c427a2764f9590f656c8b95321a2d4889650ca2b448aea514b30698ad25e2e4488a34f423c9f23e4345989721c2c29e94b27245c919452ca244bf)
(k 8 26 0x24697824d1316650d5702e93e1a409f55c5508655889b4e19c5245fade0aad783297d22c2e4be9732465544295d6644bc9a93b2462553d0b196e9c82dd3d54c17298a068f89aa9e172a384151f11f4cc9394b1a65049c94f23c04f2ac93a3e07725cbc92a1d44f9650e22c422cad47c9d9430ce2cd5711f51c918ab93915a2d4ad8b1a461cc9a94b28240c9d93328eb788f867246a784f97234d1113d58440c49d4751416e6bc4292726616e5a8971461514c5990ca4142ac910b723d1f2464eca29411474bc4d8ab96623e6188f9628d84d42e44893e664b28750ca8f8b124615c3886d10a444a09452628689e82fd3927a53d1f1394344f4b91635145d48f04fa269389e85f93e698888bf10a24cb28a48ce32c21833a3e1a69c92e46d17)))
(br 119
(br 97
(k 7 25 0xac8f62bd452ca4143182b92619c268551160b423c9f16e584328a30ba14445c5191f2042de204951d412a51aa62264d8c710709147c15e2291e5f4425612a20e69588791f4d447c93a0a50454c2450546431d132b428a4088b89b0b634c89943256114b188b1d4b1)
(br 91
(k 7 25 0x183212b899d2b65b43d8592ae50447939102194a8aa64c423d1908d12aa28a291f4bc4ad3514541cb08c708f95b4c4b6828aae504a79450b514555d1913569c20ca6b2a15ec188f8632a2498544955c42148fae623e8484d836897912319455241851746c22ca891915e5850509ea3e21433933133594a09350b151466c9aa3615347c0c48308e4982b5570b4515170952bd13)
(k 8 24 0x54444c8b90f2e48f8890ea58419c3a89212e8d83d9160f6988498ae08a2e82e4972b42624993613347ca30934649c80f64ba762244d85d28e28c4196523e21e46c6f0ce23619c931164781269e89b2f2266b386b0a2a6249cb292f2f23ba2624e8488f13b46487847847a7a286a68310aa5e424d0945c2ae5cc9a97927628aa6a26a8850d090ce5451f13b23ea4a0a22c1e9550b14c44c4191260d44896516a0c6a89170b553445c102a4a0a1ec87913194348518675141129a91a4645553d2e49f14526a1a43987b2361c44986d15a254af)))
(br 73
(k 5 17 0x15e979652b62145c94f15a24499a0651c8b88916e27c658b1)
(br 105
(k 8 31 0x166a2a2e1bc8c92326a4c49e96108f08d13d0ea48cbe91e27ab093e0b6448b514f2dcb2840a561868685989b09f434b1027d471dc9e94344d0f11710e19c478a716e3995309792a45caf1721472a653d0f2aa4ec3a87110226c8b9432824c44888d07115e4c48887730ca68b346c4344e4a386f2228b93d2c22e49713115e8188b8b726a48c378871162449889f23629c2f88f2ac4792a989552824e41694d26a414888ab2dc43c8d21a1349e8752ca22ca18b32762e4488b113630c81ab616123625e8ca92134448a4aca48c4cccb272514868999722562ac6588d244272559452f21ecb28b72bc2ac4496240d0703b15e32c849412724f49888721a48ccd8618ce2e4ac8910478c2224ac87521441c5590d2465645a8872c49d89f28625e81aa212343cbf)
(br 135
(k 6 25 0x53c752c4af0ca2243b91318e50c958831662145a861a0e1965b88194e15e4d9650b756c29c8d0b915e4f93909f4245f891)
(k 8 36 0x13123614e4f527276504a995f22e22c3f88113648d3b234b794f0fe1ec4784093e2c6a490341c08f30d0716a27d2710e27248d1713511e8d8be90a514a082ad234f448d3111f224544a297226cc7026293ab62628f93d28627cc317220a4692f16a8c861829d1f4ec9711f25e5b824641c4187328249ca99432ac9c9092b652c8b88f0ba469352361bc3d96516a5f83aa1a0de30c4f88917226c488950f62dd1311744447d2b09391e998ad91f06929c259070ba5144286f2bc46c4f48f23e45c839532964cc21caf12e26c9a92b28644c9793921a2245c8b517e2344fa8e29e41c2a9310ba4445188120a58828a9193929a62cbc858ade56c8b94915e1028489aa3e065515190b72562345f93b46d0710d1cc09f14548c3087b234b29172125bc5697921a40c8d95b41cc728250c9893d2a623ccb)))))))
(br 143
(br 121
(br 88
(k 7 23 0x828cb16623c9393d2ba5d44149997254caca620b756c4dccb43c818aaa2e2aa8d84b931156154c30ab444132b7a7220ac28be88a08f1d49d95b1560e49597d2a62e48b8ef16e5456521a0cb4dc4f9532362248793b25625c7784f0ea2acb5)
(br 119
(k 5 14 0x56c91a6a49898a0a54c958c321e25c44d3d24e4e43a93b)
(br 91
(k 8 26 0x21a0734dc1029f89525c2050d32c5c89906228c32c11aab939154188431460e61fc3493d2ca28c3903110d204b512a5580fe1c9510c626e899170c26590d166264398f20f203932cd586b29226441498ad60725194f4fc18b5e0ab2a24dd33196434a78a30622d8990f218c4f8531023f84b0ae2144a85595f2e648c9e93110e2144a8d62cc2d87312e1565c8ce0e608d32c971464484cc9888924c1d85b0a62545f8b311e53c89849a1a184a9af61633320ec2263f93e18cba86b32c8686113228c5c9532f6878618619324cc6584492a2cc5189984cc218fe28c4a8672ac9185b24d5b11321a6741a4b90c226621cab1664581f54d0612543c88111a2e4d095103faa28283c8954e42348921a328254298fe2ae9a84c8d62049e97321e414478b92f69385d53127e5442ac82a4e45d2b14d2625acaf953256414aa95104a92644c5e444b0623c61a6a262a790d09549d1b)
(k 8 31 0xb610c2ac6598b2b63f84fa7e4cc3983f8ee40c8d8711321328da6a4449c96527a16c3590d1223386b0991dcbd92b2ce45c1889ba36558518aa22eac88b89e9265950307f25c3c8b50ab26e58cb30ab19625c8690e166a789f2fc13e5990a13d27d0f11612e26a51c439321e42a885146618234488992fd530ab11b2aabc8910d21e446d8d09340c4c9a10ce1d44388b22e4cc9390f1021aca98971864a82cc43c829110a245c3593332c9f236568598ab13140c8d88b27649c4b91e2621cc4f84dca3a6a5dc3294640c9e86710a4cc4597205aa6a5f84d4932e44794f2ae40c9990f1021fc28c9f08f4f49592727622c89))))
(br 85
(k 7 35 0x2461221a89503e5a4be84516a0be4690526e46c5888729c48cad1466588b030d5529c8f13712c4acaf0ad49c6388120e1335653521a4442a650d494242c5390c311e2bc3aa76081996ac93b25658d1708b1462bc6192727c2d49305395a5b913)
(br 89
(k 3 2 0x1622fc30d0f)
(br 119
(k 7 21 0x4e42e46b28c8b826449a26a38ad0c712328c3f86f22c3a891a861131266390f2662c43598614e2d439a762445556f2de53a7661893096276a986711a2b45a85b1722245b97b23c28c3986311a25c5a8b92764bc8b92316ea58498650b92a29188927225d2b08783995e9187f2924e4a592710e1d4a193b18629c9f058c578b12dc449872ce1dc9394631c878752762451b11b1232bd37)
(k 8 27 0x54c9588c8b11961fca58a323ca990f20e819864e428d0d0ad4dc41c5198e4bc2c64cc428c332ca69270ee2544793e1964b80ea5889732ca68950c340c8d88522c40c4797e20e32a5f51b146236828ad11b4ecaf92325e1968b8870fe22ca9937102488478a995a4ac3388126e4986590f2362fc958a32d414e6595310f40c8d89323431d1317226a48c4a840cc356ccc93d2ae244998b110312e2544091112651c97a3622c5c9130c3206578478d64ac14e8197e4c88d92b21a5b848c9f2362c49e89921a44c4ac8b12224c89)))))
(br 88
(br 153
(br 119
(k 7 19 0x5cca19552a620c9b92324c6d92721e0ee45d1b11b3cc46c8998528a4149a91917260d3b03a9b627c8391715a4d45b9272ca4f48294e4e41368d91e2e64ac8994613b23c3f90516e29c2688b9266181d436d0f23ca695707645c6989890f46c46d2b23226a1354512341422c48c4b2e44dc9315707b2e49f0448698fa4f4368590e25c93944c23c3a83b20caf)
(br 121
(k 6 18 0x6593e2dd172ea54424d450a8a8a86888a9e40c4453118349c8d886a762224b85baae22245d2b13b2ae8292f)
(br 109
(k 7 18 0x23613e5b9390af2369a94527650d1319624c479232063a9350af32c60cb309944cb292726e12e9585784f4af4d4b70a29114d58509d9365a84349b34c2d44347510223ca293e0ea2644d8770f681a1e2362324d50f2b44c49795727e15e9593727a50ca28935544dca7)
(k 8 29 0x186a2857aca28a828b52864dc9588b106534a889caaa4ac3088332c469352c21ac29d1b0fa54c5c85795613eb394309f43458c8c8b728c9389911e8388b8b544414541ccb26a2ac4689b28645c93a2625c4992f10f0b746c5186593e4d44d426ccb4344b95311321a978878a70c6264a394d2364bd1124613e26e45d0f2041ac4d96514e4bc8b8832e42bcc304f9672f24348c97111a414a2a2e5584ac389372bc1d90d27229c3a857a464bc264c31162342b8811568388c93527a4c42d51116e4148d92f55c43c27d1711658c4b93114e9d89d8aaa6e48c9795303a93e868b929e2ac1d445d3726a2e45592f16e20c43d052bc1d55711622e5a8b624cd303a865a6e4bc2b9571562344b8a7a6a6988f2a222c9388c98620653887a3624cb3))))
(br 163
(br 109
(k 7 28 0x18325630cc289b2a65c4a689a93222c5194b14548ca197513555455c8f0cb18111657a362369f8a7065a6a8388d846996265190b713943d6511b13d2bc989192860eeb692b14e9d8ab8af91b2bca18a749c21e659e61372bc21ea291e8189d9572564bc898464af4dcef0711193bc93)
(k 8 25 0x918af3bca794d0114af0579de499675144ba2630c43c8f0ea50c4153b12329c28a4797540c262819752aa22c439532a25349d8a72566584f47989724e30d450f35545654d3028b86582467788f2bd0525e1462bcb746427e82a0e24644c9896a11e186838619e69c845ca690f18623ccb1192dc9392f12e24c79a360af44c459072369a821e9e94d27252c8da2e2dc9389f25e2e4619354441dc27a5ba6e13d15d2f232102838b785b8fa464468a31264bcb711a29cdc89ab0255c498f32064ecce8762044b91746c4f481a8621e0ea8b92f2a667425d4323288841d1b10e25c4991127a21e8b8d609b4bc53827ccb27615c818af43c95a62082a464091926a44cef0ef13b0af26d0f10650c2bd2b11a15e5388b12e2dc58d171e622e22c4b9262623b89aa3613546c8191724650d0710328a1c48785d0da545192225c88791320e9c9a6051a8a6593523225c9892f24e44c5b89f9264450d))
(br 129
(k 6 28 0x34c3aa2e43c7548c1d4b35945c88105923448d63226464a193110624c558db1535d424687a5e0811d5271e624e3cc29cdb2b4444a28af0d421e578aa09ac2a7a4145a907)
(br 158
(k 8 28 0x22e0ab32ecc931124ad92f3624d434c790621847511628d110102878ea23c7993e65897b0a196a284b9861370b92653529a3cc8b96e1e69381a63ca1e58c30827d170ee398a31165449aa760a326e2288313e2dc888ad11221e3a8c315623c9394e25659c59cdb10f5e444d27087ace9186998632c1e53113723caf03a92f0db23c50d3b2622e2b0897a6a11a5ca1e2aca2aaa069a8a87a3207548c45d3726a4ac988812864bc43c6d92f26e2049aa7617222e9da2628a8c9de22e1de798ab27632c6d8af12f4e43cd3707a29c4784b22220c5689f2aa46493)
(k 8 28 0x9584bd351865e4c291921a2d51311626c3588990623caf0db554568478a332c10c8c83387d41cac96f1354bc3594327c32c46a724344fa0e26c4193b15a272a585aa32554a18b326253c6d88f0af46c9f92f48c13b4d48c88f1355650726250ca709a83aa761fc4f9712de838b311e4fc2ad2f2864c50511b21a7982ac5395b1164e55731e50c479812e62ccb290d1862b4658f316c554595052864348c93b1962b45393518634c930931450c61d4169432469595f10e2369d88ca6e28a4f88d98d2e4b2891a0a256b8851a0e26e3b88f0b188346cbc88713e51482aaa276568698b9a0a798499864e4ef)))))
(br 129
(k 8 30 0x488cb27e9fa1e174c323c51467172224978438732b650c839a6246b08a3a6e1328882e49b932958830af07256845c6710630c930619172b22bcb088311624c8f22250c9792b26232c750852341d4b30b92fc29aa39572c65944196126649cdb06585c47545c8ca7a2e44f4ad08a22c498db25e41c419112ac1b69b8b328e41c61841d37464214b92caa8888891a0e45d1b00de2690a1d4aa965112146106428979265ac51cc322245c4dc8b91111143ca393649d3d14f46c9908b8ea5583501fd552924c9170d60e4378830c323c4298514641c8d9192ea5698e21e44451d791225944288d1a62fc5c88919428e6d96a0765bc3f9770be43cc714626c2384995e2b4938870d650d471b61844492b1662ac6191717e59465a0a538f3)
(br 99
(k 5 25 0xb18a320e464a28652121fc4b89b11624c5c9051122345a92f26e4348889f22e2cc6591b)
(br 85
(k 6 36 0xa2a3648cbf96f1a64f48493922e28c3fa6e5ccb39432324ac29c970d62449d845c911164244c93916e48c95a0e20c41d2f4cc4cd5f1171d45989f9861bc4389f15e49c5f913)
(br 101
(k 7 27 0x20e99a2e8788b1365b8910ea1bc3d89da1a19c4389714650c4fcdb15e13941ca191b2fc3984890d2725143192b2b615c398a313e1ec4394326226cb089530c16e9991e24ca704acb729c7f02487343d3d10209745c9894520a79913)
(br 136
(k 7 22 0xfa5b88d132254518b924ccaa6e6849a87515e4bc878bf05ba1e264b29230fe2fc8b8732a6434408b91e66985ca1e22e5b88b126539312c253c5194317e154a988115a25479a7a09f43c8b8710fa204568bf1e65992709744c43cc3)
(br 97
(k 7 24 0x2768788791e1ecac8b712653849a2e22e3b88394621eb08b315a49c2365146d92329c41d0915a49ca0939262a387302654543d3d056a2e04a8d23989195a28ab29050910b4328250655f4268478955442e94e27a4c88388524e3a899847a1e5348485d20a1c428ac277823caf0ee25c8daa61de8988b90228a23c878fe2ca36c4cd1b0e25cc8987d102868f3)
(br 89
(k 5 17 0x1172b65acd316a1ec87a7a1849587b12e28c868b92b69d88b0b746c9395115e24ca7)
(br 158
(k 6 31 0xb922e534b28910ea69845d3b45caf25e654c294d2b6428232f24c49a88f0af2543b9192866987526434887a125844994e2fc408ad24e44c11729cd306a1549a8752c254c5b89da262b41ccdb26e204848bf3bc34cf3)
(br 95
(k 4 8 0x7793528a1942bd0f24e1dc8689f)
(br 86
(k 6 24 0x3bcdb27658c959472b641d1b26e1263296510e22c4f87317228ca71353cc3cd312724243cd1721e1b68987f)
(k 8 31 0x1411074248c90f2b24e434d2310e2444682bd0755ca185b97222c9890d02652341d6524e0d65049ca2e0b702ca568b96534c4784ca5e132918b2a7210a5a8a49221a63a8830e622cab87b24e9982d4db4ec4994e0a4a3648d3725620ca18db16a798499172961bc4393b25e2bc458a32321d43f90f08ba1e3ccd312e49c9b05ba2e22c9a9432764c48491913743c5192720e2bc9f08390f22e69893514f315e4648498f29e57ca993b46ca390f2ca4bc2dd230f32368b85b9052042dd390f320c1dc4d8ea1052ca4c9222323f9274cc1724c92b21c08f2bd3332a5a43096520e4bc879270fe54c4d87326e204519b60634ac4888128e3cc9c92721e14e8b849aca1fc378872d40b98f32dc419412be45d1b20a41c8c92724643c2c93b13236c4887f0ea9991a26e2dc5185195e424a596120e43c9389b9b64f9de0b93bc22e55cef28e4f96129e4fc5192f29650c8689126e1d513))))))))))))))))),
(br 100
(br 158
(k 8 22 0xcb61d3305336c142529ee51c61d3b0c33bc4ccb30c309d2de53c59b0e9385999e2ec29441ca1aa63bc9d832c2bc32c4ed4f2ec7354c1a49d17e8b8aa883a7e6d9470bf1de9381d48118659b6608f1ee58cb58672a62ed6f0c36cd1f1330851a53705d8db1a4928b717e4dc519631666381864edb316631c518a647c2ec5188728e498f70da274b90529729996313354c639272ec478bf27e2a62854b11626c50cdb0bb172838528db27c554509962a69b92528e15532c938753dc7f)
(br 78
(k 6 20 0x544a6a66584ce9270a146c8f8bf2ec266399862864d89db2220e2fcdb19d51c20e5d93e266544c39710e55354f1612829b85d9ee5b44b523)
(k 8 38 0x24a24a2e4a692307a154b092d2ba5049f93729c3388f17e2dc5194d0aa22c618cb1b648c598590bb2846132a24c3c81f83119e24c4b86914d12720e3bc46d37584610e51e42c8b906120426e30872244584350db154518aaa46468728611158d36a2a4368a396117226c4794b27e4dc48ca72ae2444982d10e504a508f97251c65049a4a4288fa8614a7b824ca3059d0724a998653422cca796d19e5d8146838ef25a295332da5785098e0fe9b85d93614d46c3e89b18e55c9f91724e2cca79231024dc429435842f6838daa464eca19a10ca54c9792729e3bc9b8c70c733c8fa8e2ea7b8ea1ca4ccc88c736a6141951f1de25e3948f95527648c3688d2e43c848d5529e1e4428ef0ca2046393729a5b4b08ea0b90ea51c3ca0e31c9d8812c2ba88f9ee17523e48c839764ccbe88f90e4dc644f729551)))
(br 93
(br 131
(k 8 27 0xaaa861caa387516e286a685f94a2868f92507f13e9988d98612930cac94724a16a4e9232044cd3d05aa3e16e3f8ef13e7187192953c51c4a5431122bcaa961534c896711a29440877a8245c4493d2fa14c94a662664f8c1a4a266a78998fe186919420e34b4b09330ea5c4af94728646d4b13317e4a45b89f16a2a48b8189025584288b94a10a9489f1122744685d0ca3947187f29e52c928a3a465c88d8564a923e2ac5788d06a2a25344297209e4ea661963599e09d4cc8f94f1722a4a69732da50c528a112a978b88a6ac61552d5470b52441a4ab0e62864e8449ca29448d4f2962529684a4b512928450d611411cc50cc310e2c24e9c60e550c9695d0d65f4ba92314a978a3a4a0e62aca69294f4db)
(br 143
(br 101
(k 7 24 0x2a26389512e45c948a12ba12aa69a90fe5b48929e2869e8509331ec5383493e2a64f46bc378ca29c4f9294ec4a424c9995f2b24eca78e62954b08927a5f8a596e05aaa6408a5a529689292d252214d486117e4f43890e1854cc14a8da764885b93308294252c9293e194e3)
(k 8 23 0x29a46a8682854a7624aaa8490b9394204ac85d21c1045f96a10e3a8850948824a8a193b28e4e8a697d29e4bc2ad3b2b22dc4a9470ac38c4f9711562f8234e32524bc4b8b713e18e5a92d13a4ec6903d87376c4e95529e4f45083d8d22fc4a59914d5b45b95357c55438d6d52c9984eafa27a5c97129e99899b2610aa98548a61728285d0d60de5182e4ae91214d1b0999522e4b305a97d4cca591b0b5104358d2296b68a397e2a64f48733d5929a51c9295d29e4ec65d532aa266598559061d42997313349c968e30e350c21c951424884ed5d25e5649e8a125a4cca514329c31a5087111b00538d552b25442ac9d0a12d45cd6d13b29c2852913352c534aa94b276a385392927651c410b50ab2145185d22e24cb909d16e2ac518a514e20d2d14d2a651c5b8e30a64ec12cab191254b685093a0f6172a189dad62c6418e316e29c734f4c3))
(k 8 29 0x16a25d4122448ca138c48c9d0b527ca78f72d22acb19c69d8e520a29421c8336d432362544f49b065493a867190514a3dcbf13d0db48c52ae62bc4f5332be2768b816a51ce35bc579860c30bf48c4b87198e17c4f8f714a20caf93322ea194f16eb38cf0af8378cf54d171535fca888ba5231ce496333a5c43f89116a46c9199612317e53c4a8b91865348298b106a19331561fc5795f22e33cb38508f724646c5a996aa85cc5fa4e53c5756914e2ac5989dac24f4aa9712be29e9989112715e61899ace2a6658cf1433dc96a4a27697816136c2fce32e614a9e8b916312a284c349c36d291265c5430db286598a1abe18336c94a9e54449c8299e14250d2f04f4a51c62d54331c50c7194f18e33d67058527274638bf1862ac296449c61862d4912e257d2513d5542e29d9551726344e9792d631cb394d25245c6792f46cef)))
(br 114
(k 8 29 0x8b8955e4a88a72b250447d1732cb511a4f4204b713d1161fc5b8b52ac4f85a97e51c5f52905443a87913e8f96a6389e93623e12e9e8852a22dca793720e2449993a32d1b25251c9d88d8d659ca7899a3e1c43c8c317e20c4289b27a31c4689f33c5788382d5532364a44689d0f28f93d14b2525f84e99d1c414a8d92223625ca70c32dc46cab09d214578c728c2aa4f44d986674a889ea7627a4e9611434a417e8da4a14e2993711226e5594f20e5c8a39b618e504ac96f2a251ca7907156494a19334bc47c5845c89b15654caca86504a79370db4a52701569393a2bcc314e24c5f94f0a532cac94125e36c9b9660b50b523e12655a660b4cb09a274468751362cca392f15e2e4939421594dd23)
(br 79
(k 8 37 0xba9050c74a43f92d27a8f88b2f629c5b8b30b52fc4296124a16a494f712a2acab88fa9623eaa9c60a947c6d1360158f61ac3a87d11224431c9d2ae4fc4a8ab10a52c369c61724d89196620c53a8657c578549252962ac4295f2762d53708b3bc28e6789541c28d2714a24e2969e90736c31caa85190a4944a8cf32c32caaa2e127244b894d29e50c8393d33e494468890fa09e174b912e6342d4548f75543585651f27622c938f74142e54715e2dc4a9231b6295330aa9370b51d4448830da718ef22e2ac5289524a214839272964cc488a71b62cca1)
(br 163
(k 8 29 0xb187f47c529bd17138c610c70ac4a95713a4fc1128dade25e6d94f0c72bc47d530ea1c6938519274ec7b871a4616e1e94b10a16e36c9e93b2862949714b24a60caf9431022949d8970ea12738cdb10a5a84194e31641c9b97517e26c23ca72aa4bcb387f14606309e22c5189d46c9393b2ce5785ca7a53c7b84d98e20a2248333c05922c5188f2d43887911a20c554b92ce24d3310723e4945c88f8930ce28c3c83c8ea12e3b8519792be508bf14326c1de47c578ea3488f8fe143534bea525a83a94e27a4a48f8b52542bc5c90612629c9e8c7294159494b524652c3f8a735a47c50d4d31a4b43088512a2944193d274c304b9c616a574a694b1375543197e54cba833a8620c5789b10511b2d4c709b4bcb094f1ee3bc2d5270af172838a50c1a6e918679614ec2fc839b61b69e8578a34cca9)
(br 103
(k 8 26 0x1592ea20ca987b18e49d1f2822828d852c5aa3e4dc9d14e4a4579c64bc2cc2cd3702448b38c8d95f29a53c9785347c348af4cc53c2a4e323620d8d08f8b52c255c539292822bc4e94f38d7f11b26c5644cd632369d86753311646c938692524ec298c70f26184885049117247c968a338c6195913a20c9492f41c2aa5ca7a1592444d89d25e28cc697f10246c938f727a9284988d9221dc3888d1362fc9e8c3106274c58ef0914ecbf825c93a3e5849b87f14626c5793d0b541ce308312249463889236634bf90211755446d1f24e2cc3396124a25c228f727a5c956038c9b91b47d7908941c5bd5122e2acb51361225989b9ee1b4388488f216a408449464f4cb)
(br 148
(k 5 9 0x13a498b720e548a713d2cc3a8c70bf2464cc838a753c46cb9)
(br 184
(k 8 29 0x718cb2ba2551f25e5049d89b1664188b0f22944b8c313a5bc578b503228fa0a41c658720b43484aaf233a46854aaa1d423c8f88399621c5c96a1722d41d497136574308a91bc47c4e94a1c6579221962454f1070b511b2fd1f29e5385a9550ea4cd230e319653ca69172824bc38d3310e26c9d8bc96a2bc4ccb711f2e4b08753dc13a41cc327625c5792f16e2a48d94f3bc172565791ee1e4a789d0912fcc693b25e928aa8ef0ea1e45b98d2c258c8392f14a4947b9b60a992f12abc905244ba8af1ee41cae82fa4898653cb90b55543aaa22aa494c7)
(br 83
(k 6 19 0x51a3638d5524a294a10f2544468892fe4dc558bf032c732fe15c7188111e1d4912d424c439520f630cb90a32dc20c9d)
(br 99
(k 4 6 0x1432464dc8baaa15538c20d1b1968f8a5)
(br 158
(k 5 16 0x294a68a11b650416e2fc831b68396f26e49c8b8af2964ec2c85198612a4e8b9)
(br 146
(k 4 10 0x3faf25a95f2b23dc468db0ea2dc5f8b9)
(br 155
(k 6 20 0x286b191b32d1f24e0a95543b88129e7b89b12a4888729e5dc8d92710a26c5a95320e718488b21ee4e93b0bf48c082658e3266598829721c6578b7)
(k 8 32 0xa19860da87511e5aa0e5455514a1c65c98d0b52c25449d17e1551c6838b52465193b2be4bc59861a4e1862e6564439430ee5a4af91729a274b531a2b2528aa97e5741564e8a50ea50c4ba5a0e328c4e9721060c34cc559222945fa3627e32c8b8ce1262745c97b196598558244ab58cc584d1052fc2fcb513a2e4ae95214330c99a4e146978274c34ed1f08d83da662cc918c324eb196e13f1d45a95e0b716a6592724641c9d87553c18647ce30e309341c4e9272be998b725e4ec5488923653cef0e30aa9c616a30d071462cc4cd231416a4a7922634418b715e4bc529b62a64fca689d2a4b792d10a2344b9692ba5442acb514221c528b324e16332d4347c9792315322c47cb92762bc4d9611b61d4f711f021d1f38c478f72ba2349114a55c8d91724649c9d92f2820409c64888d14aa189d11f59cb0871a9e2763dc978b72aaa885f9661c65c8af1de1d57f)))))))))))))),
(br 137
(br 129
(br 103
(br 139
(br 92
(k 6 20 0x24a24a4653d2745f8910c52a45d9690d62ac2ed631432665a833aba13327a33aaa4195d2b20a41995b1764941b8912c21ac5589297d69c5a9071662ce9d95e2c62bcd516b15551cd3)
(k 8 31 0x9d5d44b94b16232ccc8c9176be96f27a27c349751922fc548ad0a61746588f2ba9288f856856afa488ac9635bc2e9751965a86498e15a1bc4795d16254c9e96f11a0dc5485d19625d870951391625a8f22fad2865b2a09daea928792fa25465892b0e25c5d8ce32a1e43249d2141665f49d0d631c558a98ab47caf046ab62b6a996f0694f43297913e32a4289e90251c5d83996a23d6916f0af4f4665330af60c5a94758454ca191f13d2acb794b28e2c65bc9108315e998558af61c5d48f13d1e45daaa2663249d93928e628a396118e174408b50e669857832c6f13e1eca592a2d451c8f07931c558bf091624ae8244b5154254810812cc27c3cb2a314d50b50b315a2fc4293d12225c7902d95a41c298972e22fc5593a32c51cb105b2ec578b089f0ce31c9d8ab34cc3))
(br 131
(br 97
(k 6 17 0x558a313e1225d83a91b2b43558d2a256423c9d2f227a588488c71aa5057115531434c4e97d2e42be34d7904896aaa9952b29a8b58a3abe34c558d626a17699a4e13a1e4a08a992231d39)
(br 90
(k 8 23 0xb594f0aaa6653c5496924e52c52c52d5b58c38d3914d36cbea822ba56d350910bd9224d55b0aa1a43997937a52d5313316d5356f18a1415b4a989f26aa197e7195e27cb09431434ccb797d2ee2de9a94b1aa23c1cc489351b64e84e97626a2bc559a62f2b58a9604266579412ce52c6992713a2c4b696328623c548bb65419b50ca795356c53d3916f30249ca59774d4c189f21c56ca185da82af8b908726a2f28d8e3083354a696114b2e41434d4871724e871a7210e244b109d1222bd3313331547)
(k 8 25 0x24a2ad330d26344294d17e53c6389f152544c9125274a384286055b2f215e4e9674945593d1552eaa8848a8e2aa99a820eab6849cbb26632ca789f15e4a828ea09951022fc613542729a8951225881ad4111e4d4b395a16151ca88af24a53c9e95f2d246c5692713d54cb90b90c214d5d14d314336575333121ad590a08449c65e43a95e3542bca913a1961ccc51b615e418b58d657c554bf0bf0bf28d430bf15a478504af31c314d31432d646c555532f2558be8a792a588ad8a9a364e49e89ea9e59c15a9aade26a23c6293d4cd2516d0af2443492532a564698d55746f)))
(br 143
(k 8 31 0xe30bc94d1022acc88bf1125a93315a325271855442365a95d31654c399b52fa2b4a89693223245fd334d42d229a5a95d1922b5271a4266ac8bf2e2644a894f26ace850c4d4891262fccd9335e4c88c52d22b4a897229e2a617230e5dc20a360c26a9532d4998a39c6266da9514d4b38c7554b6857851c598a357c4b96d2d22ac718de9e85aa961122667194f0ab31c2d48711e2fa4d4d50bf27459d4b02b57d2d5474e4286555630f6286c38339222a65789d13549c275390d25c4a796703298e38c50d7d09d54c5f55f565872ba2c4cb9693366342b8c92c667c554670e65ace698b18a6dcd389d15e1726382253565454ccaaea5c43494f46c61d3d15f52d250ab1594d44d5532b62b6939250b94cc4d57d0512b453ccb04ea8ea589397e11e2fa1843a8f231458a7232e122c28bf46cc3)
(br 147
(k 8 24 0xafa9eb49766a95d2de58d5b2f636c718ab31615f51cae9872b2b08d78c54cc57cc90ada8e4cd9b2da59c4d4aca722b2928af9356444e4a38c50f22744896d2cea982d45e4719bd13e47a8e6bc998c917e49423d4d2722ccb396d5f40bb51ca98ca2fc51d6129a2ac398c90c94cc5f5391122d6a793d133645430bb28605b355470ab314ae8d4a4a28ea9861d472d45696d46423253d471c64e4c68baada214ca84aa7a27a9a89e979494244a38812722ccd516732541)
(br 163
(br 97
(k 6 14 0x1a62bc488b096a31a3095113a5e44ccb10b513a2c4b913d31423cce91913e4f44f4c52b229ab0a761aa2d4628ad32c1dc5c88f15a1d4208610b52043c8a78cb33a2b4b109128d3509d18a4f539)
(br 160
(k 7 16 0x2a431caf53ccb81bcbb1672bc9114627c176a78cb2b6244639392b499848aba26aa7af231cac97508f18e4496915246cae96a1511bcbcafa0a92bc2d4910e22042d56726a18432c8f38c18e5a9332ba634be861152274692320952453d)
(k 8 23 0x911352d661cd594d1962f2488afa9e2c22ea5c8e306f1ed5505936ca5a662f29e82245da665546a84895232c5185c8aa1a4698c21ac2bc5cace31c0d25d90e06dabea79694ec224378791024ecb39432b2354308b11464f4638d310e15a46c6a8b92455d0b90de2329d93d314ad9752d25642e53b1122ba2f89529a238c70ee179172a1858ad2214ce97d2ee5648c90e266575670972ea1aa69aaa36c08eaa95e08e1d4578891045649a94d2aa50c2745794d35699823cd515428c412d20f4ba85791b25c354208630a64ec568851025c8578b92861d4ac86e09d2ec3c87534a2045f18e2c8aa96115b5f4a59672325a44ed4d1355ac2e575089104ac8d618523246d3b31429a9994b18e56c11d612d21d48c85caf25545783c90a2f22e8cb1aa0c21a8d25a82bd7d1690b15f4b515d53c358ac98a4f539)))
(k 8 19 0x2761aa59cbc95513e20c5788f1dc629392864f419c5bd252862ce2fc498de23c4d4c327a4195a6d8932aa2e2618d510a1225c8b19a632430c8d966c38a18fe2ce5787189cace6584d55511e5a90e166187565674cc32c5d8ad11e27aa98a5a72286b08bb8d315e2ed55062aa28d8a59552a2b38276238770469985928246cc925c4ec8d93926a604ac9832d6494b78419351265648d85b56c0b64ec870a62d42591b61c1e4c30c334c2a45aa960b636cc50971664d4ac8219065d850d2513b4f49a9552e4c7))))))
(br 131
(br 113
(k 7 32 0x4f89b95e658db13625c2784a8d22823788107d1ed4709f2d43f8a38ea26e4995310624436c9d32a5bc0b55349f0db314d50db2b42d62bc9f2a215e4889d1062b49c95618a36c8f0cb1565182bc55942254309251b62b4870459b6314ae8a314267c3f97f2de26c578b12665cc5a8ab13e494bb1350bb51cb917f33e1fcb78ad17254c5184f956bb82c54724a20c9c8c516a5dc5d9a61262b4378a314d13e5a8bb15e2e4c7)
(br 98
(k 7 22 0x13908b1d42c4b694d13d5bc8d8b930c55430d472725dca59431b64dc6312b28e5649b8a91a6288b792725654c2953717eaf89e8db32c1b69b94d27c13930d4d12654cab1552724acb509b8fa63854cc1ab692851cd52ee6448c9873161fc4b8b91592aca59374cc5bc5c976316698c730e5545785db4e2969b9534f4c081894b5b4b18a3a722da4e54d0af1f464827ccb1562ec32caf4cc5fc639955644f4a38bf56d17)
(br 93
(k 8 26 0x6711e4393a2b4509b62b26a97b53c9392b30c30d8b0c324cbf8458b527c21ca5061a8e4acb90c311ea889a8a390e2829593924ebe86d8fe09f354cb0b0a6a50c51caa8bcabe14a3f9950a5354959732daa086db3e2bea68a79261b6bf8cb46c4d4a184f55724e324b99772ce295412b24e45a9560c351c939735bc282a393d29e20c648cb17258c498ab2de5782a5413362c45c8c91265fcac9392de5dc959272fc184618b931c504aba4a14f4f453cbd98b634b39431121fcd58bf0bf14353cd32fa2c2d396f1412bc505392b258c92a2e09aa8e236a094f2721b6a195724e5bc8f19229412769cc32bc36c7f2ee31c51d1714f24c1b6af9772fd5b09f1832bc2b87b1361dc30cb092e3364982acc315e26c49b1e0cebb8479162e411c2d96f11e8b9510fe20d33)
(k 8 29 0x6749c97929669d474d4a19372c64943f8bf22e0ce244b198b1472e26994314229a9ca7a28e11e9c91b17e5184b9520af4d46d97d2d453c5796f4cc18660c69a725582c45048d9832bcc317e9580c42e54f17e1dc5798625c548a516a1fcad0af0674c329a1cc2e96d1223e8aca4a62ca18a92c4c9064a662fc6d9633541569991b1162b44887f24a2044f4a91461025a9961622be2c4bc8b51522bd8b1361fc49457996284479431722fc9f0af99628c9989f2ce50c32ca50ca1d44a97517e56c478529b621421cb5224aa81bc5f4a130c4194b26e16b2c4bf0d616f51d790c314d4ccd504a95eaa82c4c395330cca94117e5a8648c62e44e517156162a18a924c2da5693928658cc7))))
(br 139
(br 99
(k 8 28 0x1046297634c2fc870c620c3989d8d62c6598932d61aaaa9372962b49c824c598751764e8a134a3c96d2a62e63a95b29a5ac3786a97e14a548811662145d98a14a5ccad9532ba584b48730ba234c388116634cb9026ca52ecc3831ae6356358b7b522bc398d3166176c5852ab65ad7515a5541ac5d8bf0e62fe4d85291e63c2ecb965414c8304e4891262a44b8853144195515a21c468820892743549b1721045787930e1ccaa96b10634a7a0478af1361e4a695332a2153d2aa629960de6bc4f8bf324274ba8411a62bc4b89b09d53cc30bb2c62fa555390fa1cc3c897356059a7ade8b5ac6a589e996296b9865a6e19220c258449962e58713d30c20c6595e0e6ada3e08909ca7a5bca98ad16a5d4be93a8f852afe0ce21493173342b192726e23e6285553d26ebc86f09d2ec27d3b09315a5f8629965045acaf09f34cab)
(br 173
(k 5 16 0x27a5d91e5045691f13a24caf32617edd95705d12664c5d95729657d711922e44093b)
(br 105
(k 7 25 0xa11760f251c51d37314a51665553d0d21f427cc30d894a5c8b50e621c4885291a28e2d45d89114230c9d0578b51729b91214ad3851d3d58431453ca39392ae50cb5a7a1ccb896316a2e4a68bb24a1bcb106a93a4dc318c32fc09f4dcb08b92da142584bb4f4b19551371aa30c3f9a713762c5f8950fa2745d9632da6289e8de56579027caab42408b931e5ac5795616a5557d)
(k 8 29 0x4f49996f1565844dc2ad5d2be534b797124a0f2aa873147324be892ac2192a98ad2825788109f11e5d83784a98a1544d84d3021a4478730fa1dc4386135408f51cbe8d52aa5b4a09532bc56b0e06f1aa5783c962184910a9a72494a19412fa584bf84b0c2194ba8811aa2ecb51431554dca097d2c265c6a97e4093a648a10ba254498851362c22144999925c158478b31361f8cc9622fa54c5892223e176a798f69c6647709f18a15a4794f16269c8f9392d44ec57d8b2f60accd8ad0b61acb98d5156c9813aab93e52c478fe17624d6f11f27a43823c9d6ac53cc789b15f51cb991f35613ea58a6176664ba8f613352c458c516254c7908f96ac384589eaae26cbf09d18a2c45049cab214a6a85599215f2ed471262fcaf0489623244099661963))))
(br 105
(k 5 23 0xf238c5f851ce32d43b88d2b618451c871662e49e92511613e379670f62ac6192b1222ec5895f)
(br 99
(k 8 27 0x16a23d9538ca18a514d2ecdb0fa2b49c81371d4b532619c478ad36c38d4d0b532c8d8a560c2b5510db24ebb89eab61b6d39710b39c69d96b10e1f4a92aa0fccf97f0c638c3a96b2de10e0bb504a91125ac3e8de1c65794d0bb5749d8ad04393b2ec4795529a5643f8550f21f45796a2e42e43e96b0bb4ec2bc3e9630f2224a889d1462342d4b927a7193ea3828e6d8933065ccb693b13e56d413246552502ea4e8de508b90fa1dc5986b1360a6aea26d473165acad8770fab984e88e0de3f93909d25c3c91b2a22bc9d83b92661ca598614f4ec1d45293b36c418d51761b6a695b2d65c4464464a7a7614a9b9791aa5c452d390cb4f42d46151c9298a04dcdb2a64ea7a558a385a53554c64851c875642ad550e360c51c9f0ad5c45754d2da5441765a9254e40ceb585ad4727d7314d2aa5cd4f035ad661c13aa39762ac8d98627251d4b0a397658cc39690ab186b5855b065b451d4f1969e851cb54dd1f)
(br 157
(k 0 0 0x0)
(br 143
(k 8 25 0x18b32e59cab87b30e53c6a96357ccd96b23660c4581763b8ad1264e44596d29e2fc6294b27a49c3c83baae4f84397d29651c4787b0bf55c11d332ce4e85f88511e28c3d8cb1564b91b30c30d531831162ec33693abe25c5f93d13554c49813ab985da7a5a41b87715a25cc32a624c1aa6590e22d470e628e8d85f9334dc5c95e1425797730c93881172494bf96316b27c6853910652c355330c227262813a46caf51cbf96317e5884e97650c9b8891565a85589717e22ca909a848a6663cbb9270b54dcab02d4a595659d6b12649c9ea9a18a2d6578b9236a385acc51ec32c8705f99646d4f19b2a65ccbb1332a64d4cb94f24e9289c89724e494998ab23ce3)
(k 8 24 0x53d3536ca088f16a3545185587195d36c36da71765bc5a8b7a9a29aad8a999553cb8849d3d57cbf09d1aa314478a34cc5fc6a8e316259c6288f2a6c189ead60b14cca195718a6486d8c918a675470bf2e459808ea39392b259c4ac9ca6615e5689b1764e85d9791664acb3ade12b51c5353d2662d45d98a14751ca0abe4e45f95e306d598f17366c5686f0961ec4d91e28e57ca6aa613a2fc5d8b332423caf8c917e3149713d17e4f82293d27255881172618a795f5442accb))))))))
(br 101
(br 103
(br 72
(br 90
(k 8 25 0x224478631521ac2ac318db0f32cc05a3f8ab2a45e4af0318aa0d43287716613441176288448f20e35f4512ac618933826a4438bb12e054208c209a0881c8448ad0b43287a26a10853c5faf21ccd09070f2194108429124a84a8390951841944d17923c1843d06b1045d089057912112718d61762bc3509511c26839a861123280dc891ee38c0a9072ac6911b02e92a0f41a95d38c1a4ad17e1dc0e49305d134598718391ec46cbb04b87261825c8b9371ee1443b88910abe91e372224650bcafa308b20b20972241651f2a650cb69910c21c85d1c9194478630ee2cc5481ec429124aa9a3225f42e86110e5548b94724a5649a94d20456415e7196f15646cae8812761d55b551176d69c509a2a2a6a3217626a83855a6623c41c2b2722be3dcf30ab36c41c5d1c6056579620a0af24fc4793b17e5f4a6939184d5)
(k 7 23 0x2ec559aa26ca68548ba236a3855afa4fc448bf08112a588db2a20ca6486a8aa176428c20bb184970558c2544a78a313e728559372b49a8728a19192829e81aaaa15a5f98d0724e43083291227a2a82a85da4a5883948d25c0f5790b11741ca6490a1624a81ad413541ee2869e8ca27a4a8bc8722f24289a82d2248f8b12a46f14f0ab0892a25689e9aa3246f166578838af0ad13c9c8970c2394c3))
(br 60
(k 7 20 0x1922542c8f31ca27c598c315a28c1a4610692d4a888916231432a578c512a15e1a49c96a2b4b68a3154324588ad2da2d44f8a32ba1ec871172da544650af372de829ec2882324548c322e54c478d50a6882628aa8321aab080c9621aa5f4a6a320fe168518b50c42a4690b15b559)
(br 52
(k 8 24 0x650af4f411425ce516e24c4104bafa57912234aa8578a2568310f30941944a87215a4088d88112627c4797628621424c4a85510a2346f21c076077254b38511cc2d8f70fe4482d0891941884a9021265583987195e1127b8ab1b623e8d840a7e6e4ce92e5a879825c7191b1561fc891521dc2787b0be5a84a91e2f23684a91a21461024c731ac1a94b20e102238398b215a32857a6e47c4797928e27d170a90bb4f4308ab13e2bc7288d26c061224851762824682b447d3d494a904695e47c552da06b4dc2bcab17e728428bb194c9054a7a1544f87f15e504ae99510a10a2b4ca8550ba15a4aa66102468251175641c8871c42665d8871363cc5f8ab16a6a8c3)
(br 42
(k 8 28 0x10a112628652aca58b73242bc6d17e2cc2bc8d09f164308870de6e43f8810c525c204950e347c14621c8912a194ad0e23542044a89b09a5884b8e50ca0c45684a9025a8228c909b45c3682895a1fc24ca30891742146f0c9194324328510de5e43247b234174950399ee408a788921c12e4a8b31564e410e13c8928c5685f2660a25784d2d46a82bc558ad29646c4089f1461fc232c58109f9ca4f4588ab22e26c4f8d527241c368ad0e2102518af30c10e2bc7b96a1b44f8ad2721bc9e87127e15e2aca195d18652c9f91b15a26c4f9621ee52c9f9921122044f8c928d6d)
(br 97
(k 5 14 0x873944112651c4f9390da10a5686120e1c451c9f94612a578d5)
(br 32
(k 8 21 0x24a314b09525f4308398a0ace2faa1899ac247c890a945c9b82058d3545045497d26e234c91750e3495a10a91412b4b0a6a06aa9e3794311f45c7196726e5f41356126a1751bda109996f1cca78579c62eca596113692ab20c54e45d8f30b78e6648ad5b48909a2fc5989992e21425cf317618c5b8430c509a2acaf12646c6a85d0ca184b5143159314a594126e15e5a91b04d98a06b18a2285903396a1e85723e38c2e89b11a12489192c08710b51846a90e0ce96a7285f1e651c4493511a2da224ad06226c578615442553d)
(k 7 18 0x1810da1fc798bb15a0811cc579512364fcb504396ace87113e26c72812e40889314225350c549425c5796a16a1942e88d1921c46290e3542c45a86518a1c46a84a1620a81cc5789a3545a85891a2b59d0815441cc311ca1523241884495e2c42ed251aa21c728da2143986d09b15e628398725481c92a1524685915a0da60c6556d11a5883790e0ca5a8e506216a26c798ad2962ec7286ab0245c18961204664bc96d0c95055106559)))))))
(br 123
(br 82
(br 52
(k 8 19 0x324578b7176316b791f18b16e5e47994317e61cd517916e999410f34dc2bc5d8b707a3cca10bf15a2ec9b98e11624c6324a24c5798e4cc9289109123c4588103798e5a8cf88157c69857a6e10a3184086998e234b7236448638e523249447cb511e5e44695d0ce34c4b88f9792a41bc9106f284ab1192f234c4087912227228627ade25c5488d97604a50d3d11a0623985d87d0fc2a4570e4244574a0a2e4dca993b2d25b457c9d97658c684c91564ac72823d5d3cc6d4d0a723428f8258bf2be286a791f0624dc34aabad24941042251f142558aba664ac4dd414f461)
(br 140
(k 8 29 0x10e1ac2c95116e24c128890b154cd09793064ac9b8b12c622c9997d04f585b910a2dc7996b0bb286af8998b2116b6969133544654a188f2a6575411845045bc2446ac63a869eb725842c8b996f54413d50d532ec122bcb1e0ae5e5c104a1256e4b111220e0d6af90a1435e4a9a365a46f08b89316eab831a9e5984788b147192176408b7256614a88648950845892515edc8890f26288b8aea8e05d9529e93727e4cc958e50615f4194c96e45e455d3d2564cc2dd4f2e2164850c528e4ad412d25b44503594313762c3188f1221c48956449479847a8254c5d53f26e1e418c892da4acb5)
(br 85
(k 7 22 0x30a6627a8b893282494d7848b162144f58d0b1893244a89251ca57579048a7a1662a4a8872902309590542a2308820ad1ca4e449a7a504b39790fa4ac4503e90a204390f3094394428839224acb509e8ce2b83112509622e09e189ca184518d30e52d454847922504959120674acc50479123163284115a3148f8b30fa648569411922ccaf93312a2044792b1e624469837935394a1)
(br 62
(k 6 17 0x15f04e354f32d2564a79171590c56e49aa721ca508852661e6928a9a821410f52b1611e61ac248d5236204a88e52546e4670971522243c8af10a46cc9)
(br 195
(k 7 20 0x8a545b90c71943b92e2441787a116244a902043d545d51254e4574251371422a44089112b3149508b5e4798390a92c423e4b82453d117372bc9522c4628a08b22566985f4954e44f4c90d51925083c98e12e728c2061244958b1125204b515d0318f257c7996f16a2443d15e2043105f11e544850b50e531c5b8bf08157c23cf30c621c548af22447c628711461dc5b848abe2fc6487992e2c431c629021263cc5b87718e548378d52bc27)
(br 90
(k 0 0 0x0)
(br 66
(k 5 16 0xbb354cc95757c498c70b6494d7822d795cc478972365f430951)
(br 160
(k 6 20 0xa1236664c693d276544b686f0bc9aa0c28d9515c42fd7d19323c4ec9716d5749593913d3244e5531394dc40889)
(k 8 22 0xb68d282a51731d730b118e4e479947286ae8ae8c727a3943c939114c28aeaea5bc21cba89eae659cbc95728661495845a764e4ac9aa2724fd7d0b74cc2e69da3617327e8b9330f6478508a78651160542489106aabe53c9b93318444a7a1222a2b6baa135584b991f11e46ce09370825b444859114372b996d26a4ed391332da45d7d09b95f2c204a54a7a2ec8d97d1624d4b689aaa22257925436a9e91b1ca5f4ba9854acba96d342634be9532364a8c910254a2e4a91b26e3942088b32254cb697d1140c4391b50deb084a96212aca85854f5444f450af25649aad22724f4b094711e1422a8f32de644ac8a38f2244be95f4942badc8af8792a23247308f284b589c8bb57c5094727210454a7a6a84f4d572427647a6613d5ccaeb6612e28c5d8a12042daafa360a9255690bb1a624422d5f0c428e8da4a0a15cc1e4a9286638bc9252725a4ae85906531499b2202a2669ea6e09116245a6a2243d)))))))))
(br 106
(k 8 25 0x930548c54e4ab1a628c438b7179152308bf0a92bc2a4790a116428462a560c5214549920a1314c38c925634c458a30aa1a48109589a164638d316e1e45f8a31761046495923430a549220a9122bc811146614128792725344098d26a2fc4d8af061104950379171cc468710fa0579225491711e2dc629421222ec9594d2724a8bc8912fa6b4b4879102624a69391843144689328228c488613243914120e2ecaf90b2b228c4d8af27e4cc5b8ab2d45a9222fc5d8410a91c44397116e152958c9272152b485484a2bc155350915643c95d3222ea62854936204c6b420d61522bc9106923c3c8c70912fce8854b2a152518b7069204584c9054922a184885a2862085508b952266558b70aa574958a31e6152a083d1a631ca10a906b2442a88130e28c63a3e3153d)
(br 100
(k 8 25 0x9116eaa96d0ca54c548a12ea348b116f2ead995130a2d25d4b687a1840e6579ca11b0e62998a0a1394228590825642a97d31a2c41cc438b10ca214c55c416e62a320b757c3b87b2b223c9d9714cc534aa818ca917628cac93d0f69a8e5232b082365b90e1dc4993b1ca28c22caf0e51944ed330b15c453c5b85790e47848a1626e79b0e26a0aa3e8af1616741f4652ea5c454ce5232276998a998ab58314a915e1a4644852fa10a4883ea6a2fc1463b88f12625c1f57f2561229f8ad2ea1463286107d15e628b30af47d33073272729560a12ac5b88b0921541e879126204488bf0c22cc104409331222842c89995e1849e83f2862fc970871225d85788f0bb2447308f27a4680d2cc9124ecb68b328655c9eac215e568b103e98a5481f4e519517)
(br 91
(br 62
(k 7 22 0x9f92b3220c22c43f8e33cc5986d0f21cc4293911a19c5a9352be45c8f8a11022a6156429e6448b11535e412d472a419cc50971421cc628508b519c9c8b10956ad9904b8f32722344a9c61cc5908122c152494890723145894726657854933162478509a60ce57ca9a3614251cc7)
(k 8 20 0x1121765093510a2b231cb511a2540412856d11a21487041141314105350894cc4d5790891849589cada21c5984d92a0641749a895067314a16043cc5d8951662344d92b26a2849986127a2a48102d1762b25a9621a61e64acb50672c41b44b0b11cc38cc514746c638aa2848d95327215e22b024d4be88d1621e4498bf11e34c46d6d0c50aa564c70f32d459302438652ae2acde9a931a45c9292b2da2b29f844a662b23c8a91362b25893d2b42a45d8890a94944952b0a91844f4850ca15e4a84aada0a1504428af27e22c549332565a8398f227a4953908918e2044789517e4d8558559c646c2acc7125634284810972343c8d495226cad05d9121b46388f11a2bc3c8a956469))
(br 85
(k 8 29 0x57d370894fc1c9223143589b0ee1a49709119c1533943f1842bd6b1554945348511b4ecb5062a7e8b93d0911872d44d9170d65acad0ac8ad29a488e504a998728c718a0c747c1c8b30d2185251cc08725c5195aae82251f0a64684ec48a3e4dc998f32a61dc3f8bf0de2bc4786111753459a720911ac5988f18e2bc5f87311aa0806723e2442d92e1846296a5346990231c428732721144a88d1f409145cad1c410a4684884d54116a1dd791261351fcc7ac626c9f842a2e27e9288f3cca693b18d2c29c81947d0fe26c498772da4944888f22425c19d394f44949a8912bc5347198a548488732764d42d4a92ba2664ec9b93f2a645d390912bc568b318a58842c472d654c5ccbf16b4949d85794d2825fc468b31122049face13b5ac5bd8f15e628ad4ac57c9c8bea824ec6395d1024ac504f318a2b4276af94113b55c394f321623caea4a0faa987283798e2bc488d345ca1)
(k 8 24 0x18721cba9732c20aa5a96a7993326a494ae83392b51c8109b1e6479621024b824a2b9525f85a9ca2da162409761522ec490aa88f2c42793912e2fc5092213926a4795e0fa62c509471161dc4688f0ae1b443814c1390e276534f32322764a93f08f17e2544392620e5a9332c4429c605fb165a8d21372d41021fc459ab12a1a4428a92d44111a054478570da2ec6502a9610da2443e88126e1fc654799172549a8798bb14645d53232588651ca2147304388f8bf27e799672667195f22e162a98a88b11121a49e95f2669b8af2b428e438811395648b90b31424c2ecb526a654ae89d95f5b4998af1528d8c7))))))
(br 131
(br 113
(k 8 23 0x3198a31c568578bb296588932a603f0c64f85895a46c698611765b8a38613542bc27ca915a0fcc78bb0f66548b07d27e52c57854ad69985885d96e5a86295e2c42ecd30a13945182aabaa385b92623415e5bad615e5485bada2d427cd50e61523545896d16a1fc910a9b1eca8518c742c510a992e63c5ac9f01ca660ac7295e2dcab1410c64e4116a58930de4393508b34cb79a716a354244338ad13e55a460de1ca4e53f0b648ca99571624dc559471571520b65592e46c2ac9114f21cdb09106715a153174910ee65428448a9a5784b87727c535331332acc3)
(br 133
(k 7 27 0x30c12e5f44f8c314663d3f09f256604aea82157256c995d34cb982b4b51ca34cd0a662ae919561565b84092e2b4588c931e61cd595f4fc2ad172464f4194a316e5acc095d24a4aca0aa62a6a385183fac257d630b535414a21d6116a5d88b88b9ca2da4f8329515bc4fc6313f534699872c25cc15a9f95914a584b997f4d445d3d1535acb195d24a2ec9198e0c91f46a92b27a2c4bf)
(br 99
(k 5 18 0x27a63c8d8ab30e59c3c8a907355cb787d16a22e9f95324a13d27d370694e456935)
(k 8 31 0x4084383fade2be29a57d1b2ae4cc9ba9627c549392c421c8b8e61223289b92e236544af0999172c45288515a28c6982bd3925652c8d87f1b648c568a32a6aa95f2f23944f8972ac2dc1564394f2a64ccb78a913e14a5796212e3496d4f424c2dc3b951192284958b109e8d89f2da244ac87b13345c919760548951232be35a7a5bc959670c24cc2c95909a2d4bb1422ac3e9aa5043f892b8a2a4b48428a918c8b8bb33a27c3281f5553545d5ad2a22aaae8575376148c895b52a3843b2a063544ac94a10eb68325415c44fc6484fa82558c896d302a68a386ad6d5049b96f52c3945796d2a65c46a8b715614a4f873176bc93914d0af45c3984f9562feb785b8c230cac8e514646d3308b0d30672bca58970e628ca98c91421525d8b72943f82bc155b42dc854f4c50b518627c568c922e4f46a8a90a917632444937135545550ca2acbf))))
(br 139
(br 155
(k 6 29 0x9f3142995f1421a4468952da2dc3595515632a2c4af09f4fc164bf0961ccd31262141565886124434cb51922b4548ca9ca5f4b791f)
(k 8 24 0x810811aa6286915d1f42945f0d50da9986b27e1dc398b71222d4558152558c99ca2b4499330815844fc0b6ab9ca0acbd9531ac23c358861523c8558c914a2d4730c531a5e59925c5291227e629692d62ae9293b1755cc4fcb70ab4f44f4790890894fd870b518427c930c38891522fa8f88f29423cb706718450c9351cc70910f257c9f89f8d653cd30b70c72944d89daa650434c731225d85b8699766aa162c231c2eca10f22cc5a8b70e62444a9160d350ca08570fa47cb08891ca4e4568c915223c55854a7e5f89e8d51221dc5b88d16a5f4b08730794ccaf01365d92530e23c81116b08732722b4488bf15654c4ccaf2c40204a50a53255331e15e6aa7a59c91857d6f51c27cbd8d5584355931ab52cbb0934fc02e579562e615e2fd3f05794a5553d29627ca196227e634ab8d534211f25c5587316e2fc6a9734f4a08b142cf3))
(br 143
(k 8 28 0x8716260c4d49f0d78de29a27c970b718e18c5297e17eaea1627e25c498b119223d870c709f55c2dd3f29a46c6495629a5c56b0ab10e5acaf0bea8e9c853d3912645851d570af1ca9f95328628cc30c316b5c54b0d5045a8e2ae6198738c54d6d24a15a5596f18e2953d0b394b1562d4618a596261ce30e654c494c71aa46c45a7657c10e9d82a96a5784132e24c3693d15a54d3f0c22042b85a92e057af24953f27a51cb713f27c30e2dcaf27250cc28fa28eb595d15357c34a4e4598812be50ca38ad2d557010ed59c657c9d95e204c30e316e55cbb04b9c62dc38d3f22c09e6197d17f2d4d53cc544578e527e51ca591b04f9565185a98e0c738d3b15957c15e4ec639c65e4648a527a4d5874dc554be9572966dcd194d2f616752cbe84b96e4dc9f27e16726e4fb1e23d33)
(br 93
(k 3 4 0x14b13e22c6a8a5)
(br 153
(k 2 1 0xe32acdb)
(br 175
(k 5 21 0x872c65cc5295718a2acd313e2bcb11474fc2fd5110a15eb78e52960af2fcf312e28c9d90b)
(br 99
(k 8 21 0x302a38b713e34c3887290228c5988736ca989b0ad2bc5a84f8ad2dc5185b95717e27c930629352822fcdb16eca84653f12628d4d0ad1c42765789d8a3a9a54c890c2147154c52f20fa06f36d3707a504b788f0fe1848709f1ca4994215528462ae21512b430925234e30b735426e36d5d14b2ba9289ba325bca50e52ac30e504db1aa3063f8a3166294534bf0de33aca8a393e4944fd7104496a558b8ad657424aa3a768588589d9b6534b794f2da4dcc18b69352ea294505471265749293727c36c858c218a42cb50db13e288c195a2aca909f02793e29627d4716614a548ab10a554c504f94a9c89b95a42d3d)
(k 8 30 0x15d2364e4549c63cc36c62d3d1fc5099731a23c928910de30c4587727a0a95c54738c2bc6b10e54442a7e04fcb736c618af3cca394f15646c2dc8725c26e2446188729e22c2b9c6a587987197e534618871565449f0ad3943061cc4f539296574558974dca697134c15e5a86131a5e44789f2ba3cd67043a7e26e4b94d0910471e67194d30250d472aeb7818ce33149d86a82b47f2a455a1627e2b418a46d372dc5290b27a27c729262162acb59231861fca3))))))))))
(br 143
(br 119
(br 139
(k 8 23 0xc915707b3146195b14d52cac85791230a9dade27a4cc57c9d14251ca1b32296cb8225852f25d44a8a52862cd7d08907b29a4ecb1ade20c2bd7d12e18b2bc8b0ca51ca58815cc13a618970912bcad0478ad1e6294a39865a89c96e1cc16615927225cb693a5d8c932ebe9912d22a49d95d30e5549e99e2ad6f55c3289113a648c8a9a604ce9792d2574ac98b08b52c61861a762d467859afa51c55456a865c835657a7a5ecad9432964ec52cb58b54ccd5)
(br 157
(k 7 20 0xde3ccb394b10e5a4ae98b07b1567182ac9727e4cccf11b22cad88d96717256c55abe12e09733c9295d46cb98c90fa56c59aee0ce57da70af99e15d5a4b996b1165bd771dc3245d91b07b4945a9ee2362bc2d4f73545dcc30bb3061565a4caada324324c30fa0ab5b53931c2ed47)
(br 154
(k 8 22 0x1592ea192aa94729a544bc95b2ba2d4649512aa4fd1b0f62be5d94711b56c56d272d6127245332b210e6399e4f4494aa93f29a544ad9792ba2d56f0af38c61caf8ad9e638c4f8ab2e64f43d8a31922cc5787f16e5c86393f286534a89792b62e4ae8a31662d4328e328e18e5b8fa18e1225d95b12713a2c45a93d5ac644b90b928c4f9792662cc1955d1c64587195f28e31c2d47717318e57455ad61945993d3545bc614554adae6cc84eb5e172e289f077244c18e314759caf94315f4cc5444e8b124e3329c8912b42ec9996b4f4c3)
(br 163
(k 7 25 0x2ed8b352294b3ae23ccc69792ea272939830e3574564cf16366c5749cad218ead849d252e255c3e8a552c2faba9254fc5f427d5d0fe5c4b59432e4a883e97317630d4d0b524aaa95f1a929631431c8b0c3664af8a54f41dc30d7312638cb395f2864fcaa9791b54f4d5)
(k 8 26 0x16318e0ca5a9975f4cf15e3143e88b0c730c5b96b0ee2b6b9830cf332a2246297b15d5ac5b97955c4e4d50f35bc56cb78c52f2aa8c18bb3161dcae8972f255caa8752de998b90ad2b622499a7e27e186b999524a5d46299b2c663c6397b1392dc678b9ad6156aa93338c3cd51093afa55d4b1731860578c34cc9e96d5ac30cf355c5f5270c8ae6d8838cb727a5b4b4b2a2aebb84cc7b8c72d25b56b66cb389e97633c17366c6493d3764cd954fc2aa99a362d61924e5732c660c798bb24ead8ad83ea72ae84496908730d4316b236a5a9a0a318a554b78c29aa2cc6193d2e261cb3a662ac488ad2da5e4a592506aab23246791b50d5f)))))
(br 123
(br 155
(k 7 19 0x579563162d5632aa146568a55ac7297e1ac2d4d5013a5597eb58a117260cb316b66c2ac870912aaac8ad12239435845a724f56b2a24d4438c738c0f65f8971167982fcf32d68d8ab8914cc2b57b0b54ec17e2e4ab1e617eaf8af3365ec8d95110e4ecc9)
(br 153
(k 6 19 0x15ecc8b128c4b8b935e55c4995b30608b2e44799216cc591b1220d51522bc27a8b8a920c4fc530a92b29c8bb9c65b87516327c4887715a5585c8c92cc27a57cd512e2b4488b11162cc8da6a61c4e53b)
(br 139
(k 8 27 0xbf55431c418b10d666ca9a861ecb395b15b0932fd3f13d53c33255c488652da9e89d18e62c2ae5d9ca614c913f1992de2ed3d3142c4648ab61c11624a214ab31cbb9931623ccdd9ab2c659c2e2639932de1bcdd8912ce5d89729e6d45b864b3266c2ad3f18a9c816c498ab31d3b0aea7a54c478ad1622d5571575342dd3f12e27ecd84b972244ab2de1acb38b7ac616b2de55a4a2ba3066fcd9872a7a70cb196f55c9305ba7abd8558834ec2554f0ab56d730c710662c5c89116a1dc5f82de9e95657863b0e5ec122a997656ca79432766a81125598e25c55cb73365ec5d89f9a158cb38b7aa62445c85f85c8832eca695350c3d863ab62865989f89f98ebc86395e2f2684d55f418f14a5bcc08732ae554112d232454c1a59929e624c088a0d2a68b7ada244574a698d30272cb496d65c294ab15a58cbb16f24a2ae6498315e1fcb494d0f663c5ab165f462d6b2b65655f)
(br 190
(k 6 19 0x2de5f95d31e25cb39831c63242d46a8e354c2d4c70b521c5d8458c95dd352ae18e9f8b593530e50d390ad97e13aa18691022c4e287b1422e450d7710e60caba4a11b1992acbf29a21c5b9832ae5b4ac8b91273255f)
(br 175
(k 6 16 0x8d9534f49a9161352acbf2b229ac5845a8628c4f8f31aa5bc54c6a93b16e5b45c96a17e07b2fd1b0b33243b8aa9532acb6973172314a78fa11653d2723666cbd95b0ca5653527a2044398b29e1569d8b730655d25)
(k 8 32 0x31c3ea762b45f93f0638fa2fd3914f2d65884f96e27229e9daee276394c90ab2babc89f9e64f42c4498c913e0f6324b70d62a6244439772863251b0af2ec5c8c514f4e42dd3d5541534f555027a6aae8142559355ad3909750c9393f0a19c134e5d86f4ec4ec9f13518a5a89a93f5e42a65593d18e27ce30b33cc8b15b27623cc58930adade798799c61566389a96e2b25c85baae244c1a4a27a4ecc19771ca554554f316b38ca78559922768d864972c384ecab16b0a5314e8ad64f4729550de70c509165bcda9994e455cbb13d2e427671962276b389dab60c5574b72c624424c9ca9e15b2ac9d8b92365bca98499766485d89f2d42fd7914f49c29ea993b4fc2ae664cd97f1ca46d6b12258c9f95b29e5545ba4a192534f35cc554a993f3225c4ca96b13a2724fcaea9a2aac382d4e34ec9385aa864f4d5))))))
(br 121
(br 155
(k 5 17 0x6346ccf1c61ecb52de2ac2b86d0fe0b546cbf116236ab8c927e17e8b93b)
(br 97
(k 8 25 0x2d8bb1aa5445285d8861562ec910bb1fc4085791e2e41024b85c85b11e4f9ca13e2ec718ab89722e5787f2745bc2ece364c5a49f93926a5ac3e94332627e5657311e4ec8b0b113f2ae204e317221c8b96a09d27a51ca8aae5f45644f5170eeb48abb2623c9a95b286c2827271871ade578718fe354408b90af23c27535286c3822d3f33654c5795b0ee2ecb7057a7e13e2795a0b6678ad813c5b2bc2d4970f65f8574b796b28e69c3950b11e2fd3d2764d4c38cf16eaf83b97327a2dc3d95f15a518a68558ee0baa98b517d27c4f47913965c26a5795328e718565833265cd3f16733ca18ab8af2da1d44f9432b52709f96a55c428bb13f38c2d4cf15a15e9d85c8a114a28c5a96f1744d4b715169d1b)
(br 103
(k 7 16 0x11b2e457aaa42cc89812b25745556313e13a9c94327a4ec15d2aa54d1b4d45b93d2b250d5f19d3662a6b5a4e0be9531aaa1a4e488893022ecbc9912b22e459d551060a6afa6a12eac8c9aea1a454a1649469555155534a38d52369f88d95b2bc2fc71a7232e61c59cbb4ecb5)
(br 147
(k 4 11 0x9c88b2dcac88b2d25789f2ec4a87f30e38cbc8b5)
(k 8 24 0xab2e4d5a7a5cc489632ec24a9e8a9aae5642cd7d13d62c5689e8f65795b0bb28c2cc9cad654415e275174fc8d857cbb28e1524e4b72a29a98705ba6a272a394d13945c4fce3091146534c08b515ea998b1395ec28c6cccd9064b816a92a8e5d8a3abe12e45cc396f1c65347b09728e534b6aba216b58b79632a255445c9a86f33251c5babe9e83a8e52722e4aa88bafa2729f89fab65bc71aaead976a396f302654cd8baabe62cb984fd756dccb8a3ac60b2a896b2e22aa0ca5baa6534b695746cbf13505b0f627e51d252ae5c4b684b29a2ac8b98b2165f96b13f22c51d5d18b1c69c85f9661562ba5b9672deaf85593e3e80b94944f85c92e5bc438672be272ab8ababa544bb0fe61c56c498b92725ecaba7e22e5596b2fc17e5bcae9512ec8f13f1f445a862de2cc8da761174e456c5d9352ce1765ad471c65781725da2e4f85da761552e62a45da6a8d8ad91b1461dc3098d27a2a4398c94fcd5)))))
(br 82
(k 0 0 0x0)
(br 113
(br 103
(k 8 22 0x61a764f426a4ba7e21c5b8a5a4a14c52c731251565186f0852bca78a58c35ac3d84ed711ca2bc5b9631252d652c555872c653d4746c4ec3d8c34e40b54ed4b2a24f431cc32c646c378af2eacd88d9252aa2ac31d872a64b94b0ca2a4bc8c728e4953f16d53c4ec610a3a7e5b89f9af1bc34a5a8ab2d6cc89fac62363d8a694749c2bc61a6a0ea0f65896d0c2604348a94e56909715e4d48d99b36e5dc9384ba7699864d1b2a62ac2454b34a60451c9297549c46d7111b57452d391755ec4e4938a32ee1ec3798f2e252ccd97b2a651d67139296b58ac8b70af535330731865349c9812d6b6afa0d615d46d4726613e9a96d24e4fcbd93d2a22663d8b6a962ba9d857aa61332443993516e5a44393918537)
(br 155
(k 5 21 0xd50ce55cbc8a5ada15e4b89d15aac93d5acab37260c27d352f61565b88723651c2d53b13b2a651cc7)
(br 99
(k 7 18 0x619732a62dd0b0abaa6a595d30e53c54d9b24e05d4f4a793f16a2aea588b24aa38cca360b930c569475ac5f45099b16a4f4aa96d14b5353901c973665350b734e0e6b8852c9f2723e84f8b51a4c38ca8dace9a96b2da26a5b54d2de27e858acb622164d5952ba61c5ac45a7a16ab199b2a6186938b1a9ec18b68b5047ada618a336661c52d1b11a4953b)
(br 95
(k 7 21 0x28e28ea795e25c8d8a35ac5a8a3a6a5e4ae92508749c25434a1629e9f89f90b6542546190b17628d5309a96b2723a893a8ece828e6191b21cb5b0e29a25c3199513e2b43996e0832dcbb85baaa3f85acb695752c3d8730fe1bcbb84baf628c5d91b0a3a968584953f2dc55492abab885b8b917629a5a89f15e6a8a983da6a2a6ab8b71254fcab)
(k 8 22 0xbb2d62765587f2a627e51cb727a12c2ed2713b4cc2ac5b07d46c5ad8709f52c2ac8b07d1ec27c5c43d96e22ca58e610627d0b13b156204a589d1422a43a88b1ca1cc42c9f24c5d8af1dc15916ab89fa1618c9d83f07f12e61c8f0912ac55c5715a2ae02e5790e1ec21c535332165b820cb70f22449d8e530e2765da360ab2bca3a4e12712e4e9331ca2da5d93b236a581745b88f2161ec971561f41e86115a09122c938872ee66c9d87b32616d391471224cc5593b2eca59626183d89d93e0fa2a56d0fe4f449c8f0b74cc27c9712521c4ed8729622c2781f4b710e1e46528c13e1462bc61a9a628578c618a28cb708354c2bd3b13d15e4392715a24430cbb26a5c84d4a327e1d44893d0b730ccd85b97628e46c9e93f2bc1bd27058d572bc1f4b72ac2aa5f56b17353447927176998b89474ec156ab91b24e4fd4b13b61cd5)))))
(k 7 15 0x4d4830c750c1469db0e26a488c38b925c54ca7a4e276348928c730e2cc4b9274f452cac8b90c758cad94d0bb4ec4b98745ca193d2a657d6333e25cc38bf1722a69385ca76296a89560ce4f4518b929e21d3f09f94b25c2e45a89e8f2638771aa244a78a59764ecc3))))))
(br 157
(br 119
(br 113
(k 8 19 0x15634cb793f23c2ac48cb1284999765044a93f29e2b86b12616a2ea2449d282704d517514214215648c48b3a5784eaee6181f4af09b2ecf708f1863786a8c321c34c97055cb526a5098e35e31ccf1572ee2c4a384f9a62ac5686d8610ad2d4bb1233dc4386a97231a34c2d4ab16236c548971f42ee3b8af30c30c358b917663b161a60f65d8578b927c798ad05c92e2c46999e2de1d4a39192b65ac919412964cc488cf0c2618618678bb2d4c708913a42863855aba34cbab1ab399d56430d2328e12c4086f0f60b62bcbb2960af27cd30a92b22e4d50b1186ad81bcbb36c51ccf05c9764acab0ab92e498a598e46cc5)
(br 141
(k 7 17 0xb089994d2321a6b094b18a60d972ae2bea08c72da50ca78af0a5504bb1b73245cd33296214a68b8aba29ecd8952d62e69aaa22aeb385057715a18eb994f2de59c324a1abe254588639aa18e629ee17612e494cf2825cc3e8a11aa59cf3)
(br 106
(k 7 20 0xc30db166998d327214d5bc9e8ab15d34c5098a10a26626cb78ab275930b498a4386997228e4cc8c9411364f4598ab2ee21c930ee1414f4c709d2d53d2ce62cb09592de13c5c8692be244bb8b510e2ae4ccb38b52725649d5ec6f45595d16a5bd4b05caea3153f04193a2ac598852de2a43389318e6781cd3329622c2bd3d1561dc274c74d44cc634c70c72d46985497215e9e85a99e156af85789d314f7)
(br 183
(k 8 23 0x18a5d49589b1222955f18e176679432725a425d3f4945d54d0bb55c33c7903999e31448aa219e2d4b10cf56c294d78b34f425cdb060d4f24ab99ab0c72ac6555712218e55ca3a961e4af93f246618b4892a96b582ed735745b4638fa02d97518a5d8ab2ae48c9d0aa5cc3ca2e17616716666c62aea26c8b94b25c51cb39cf35e45d734cc2725884e917314c89571172ec45c7324a22e30c3e8b52d25443b93f362654aeae628eaf8b987d25c21c8bb2e28e29eb4ace15f2ecdb19d1426bc599672ae3149e93f3229982cd2526608f494a889514a5aca78b514d191752ba4644d8f32c25445a88ba7a2ac589352e46395e28610e1766289b4946389309b5ac2ac8b8b1126b985599222e918638499923e84b8c953cf7)
(br 158
(k 4 12 0xd36e4c499124aabac25ece994b18a244999af)
(br 197
(k 8 28 0x574a39331622ba2d452976244578ab99208b3256b0770529625d86995624455c9305727451d2b30c24c448b5314584d32749f9973225ecba9771ee11eb995f14228e258a5a726749a95d1662666accf9c934a6449a93f2bac196918a50d250abaa2a08a885715f3dc7d07b9764cc3e8910c92bc5685d9022d4584cf15728e618b318a0ab3dc629412662455b45c3dc3dd950c557457d5b28e2e68b861a464d49f8a3a961351a45cd714cc54499a325c82ecf70bb51c9f8a3a4a1f45acc90cf30c5ad5b0cf504c7)
(k 7 27 0xa398d142b08abab666cda93305c5332ba2aca15cc50d7b28248caf975324b897f2ae6ac6799b29a5749196918e26ccf93f2f63cc5595b59c5754b0ab0c922e4cd6116a0a11566388f24c5889f13533c488638cf2e450d5f0c726cf7059caf847a3252cac9432ec6385088f28627c618b90f24fc7b81e98ea38588c094211e5a9434e450d51256b09a61923e9af1512f62bc55d3335e52c919412be45c559660894e4c5)))))))
(br 123
(br 103
(k 8 22 0x2865045c95d11e3783b96715e24ccd991282928b38b3abec58b391b162244c896d2a6176a78b60c9504830b7936628af9a62de2b4af93d13e314b691b2a6558a08d32a61a6a798e14f59cc596d2a65aca191b139504bd8b78d317263b0e35450c59d250e5675610a098a9b91e1d49b8f310a5b43489b93a1e4548b10f322420d671af13e5d45f19b504504799221432ecb388d9372c2798a357c3ccaf15f15e7285598a5a84945d8d091e51c25ce55a42a4a38c21e42e47719222424c4d8ea3264a8b109b16c5a88518a2bc48a2e2c246d33)
(br 121
(k 5 18 0x3248f1422545493d3544f89726e2945696b1721aa4586f1624943555f)
(br 113
(k 7 25 0x4acc51594e4508911765585d8298853149e862a4a23c558b926a6c43c93e08f5bd872c47286717246c4b8a928e1ac518810f618a558910d21dd6b055a820af3152521c16a51c9d2ba2a4439352d66349e8c51726a88d8ab0e61bc27cd30c51aa5d93f67c5c4a387b4cc18a43a9e2b453c9291a0fa16a3498e2562ac729c124a5c44a8ad1622e493)
(br 155
(k 5 13 0xb55bc4f8af2da2ac184e51222c4a08c90d353c9595f)
(br 105
(k 6 16 0xd2cf93e316629a730e142a08971461bc51c4f8832ba6387709f10e2ac9f96a18e2445d97218a1425dabe1aa15f5845097623462a9e28613e5085ca7e314b1)
(br 88
(k 2 1 0x52935)
(br 99
(k 8 23 0x11e1764f8a51362bcb88b9a36176c988dad650c50c4f85da8259c830bb0ae2bc7288e17213e498de0478ee1959d19b50c23d8b0fa2bcb58ad2ce648548b52ce574a886298351c7299315a22d8704386f23ca18af56c5bd1724a2d45688b10e1f4a38a398a2948f2b617c9f89b08e50cc3a161165cc4fcb392530ea087d2d62bca314f0851aa4189f2de56c85aae0a30ee505690ad4fc8b96b09e61c2d23255b2bc1dd73236558ab8af0d527a56cb38c511618a4f86a9361365291e09f504a30b513ea184798316a28d8b05588b1dc4fad615e5bc5d8be11715624c519350fab793f15e13c419411bd23)
(k 8 25 0x69caf98f2ae624358ad1412043254d54c45c2a452a9eb48a0ae611e468a192662c9a88baba15613d11455a2e2aea7863c8f64cd88a0b2e24c5a5432be1162f9aa2822828b93e11eb784b9460c529e5bcb6aa616f3256926a29eb08a305ca9e47847926156ae9af14f5cc3249f1bc2da575172c219d23c6295913650c4f9512ba295750451bc564b90be16123ca08a52a2564b68a12864595f1464d52308f2da294508912d429e648b98c2116a18a50c8a9e379612da59c3ba3615645ca08a10a127d25))))))))
(br 103
(br 139
(k 5 18 0x27aba94108f52c9f8b0a66296358b31ca34cc382d98a8589ead62cea38b595e1669b82d4d350cad893)
(k 8 30 0x2b609d2ce1a430d8d1122c44e4c519754d593aa1e65fd8f2ee0892d4db192b682e5694d459d3314b2d259d250c313934d61584b39a32ee5acce8952b64fc489871862c2de9711aa5349a9512ea16f2255f1675a43155d0619c62ec9f0ac96114ca584529a574ad9512e267442987186354b4972236a18af93336c614b797736a354b58b3aba2d2a691b15d296b095118b5d413d43143125464db0354b92ce4fd69674b551c5983cc31c39aa26a461c5749151c51d610f32e425caf2825a827d6d0a61ec8d9611e651cae9c6324c693d4dc2725a9471b62a42d46d8d52e22542d4e327c2ccce9920c516c59895106354a98676bc16c5493627e1dc4dc3b9352be2d4db2c4324598c72b431c9989f1a63486d8d796631cbb0e31765c85d8d30e619c6a8c750c2ec3b8b326a564dd9532de5aca198626a2ec9998742c2a67191b2d64dcaf0e359d4f))
(k 8 37 0x13928e0b523c4fada544a397f4fca693506d8b6b995d14746cb58a338c30e719736145bc574a7a8e2245196b2a2b085ccdb2ec56cc396d09ee089195716d5a56707298a64c5694746430d4b0232b693e24ce096738c5ad472ba23c528d515628c64a6e2ae61c9f8af0bb56c8b0c38a5aaea3a7a14727a7186d8ca9283154b15d5a50b0ad9c65ac518a533e604c991b29655ca693d2a26546a90b2ba2ec4f4c92eaa0853ce18a793d61c9ba8e2acad87d24a1bca096d50c8b98e2c4998b313d08b9424f8314a12b69f86395b4e4a889fa664ac19c910c72e41172750b1a411e28ca52a21349996112e2c44a8911ca146558b5256448b084fa7e4acd5855a664e4a895b28e4dc478db1dc27c5048f09f4f4999aa0d50b1142cb93e62c488872ae1145c8ab2ec18ea39ab32e2ac5d8b08bb4cc25d3f2fe28c478629aa18aad8d38e6544af12546c2bce334caf8f3))))
(br 171
(br 59
(br 123
(br 153
(k 5 16 0x15d1562344a89d09e2143991b1de2b45494714a24c578b9)
(br 106
(k 6 19 0x5910b1e62ac5d85e282b38a504927e5c871a6e22e4a8639422b62acbf2aa1cd790ea164b8969172564c891730a584aeb02282a78aa8f321654cb794f13a51c7d0aa8b92d69ea9a29e4f52b11729a1f4ae94f14d55539)
(k 8 21 0x8b1522b45888b8ab2cc5f5250ab2d45051b0bf2e415a55a561524f94f28e2a6504a38810a097e528a3abe14a5a94f23621c9597613d4e53f14727e858aa8b128e2045088f27e27cef04f84f9565f9710e617e5c8a104e1744088738c0fa5583e96a1941c49d0b12544689b92226e2e8a39c616a4785a89d22e5f8c70bb1565c9a61761567289514a1ac394a10bf2cc2e5530fa18e5a8c588d9223a84791b142244e31231564389fa162a4931554e4ca9512ecba8c5a7a1ec45d5b30e2a663859ad64fc95845a6e1172942b42aaaa5f8204ab2464ac9f9371667285354125645c7d14122e23d0b161126a799217e2824a85f94a2e44e4e510a15e5086b2ce22c274728bb25642c408b92ccf3)))
(br 113
(k 8 25 0x1391955749f8ae8db4942acb526615e2fcae9552a24f4a098627e36d4d0bf2ee4b83aad642c29a3945c857a4a5cc4b8b52665752751c2acd30619422745345b8571ca234af043a8e6d8b90fe2fc5493731c51c2a5411aa284b39332d657461ae20bb2fc9f1d4b59590f2302565470e624c2848711a2244885593e2745c97f2c6394548478d50452c42f96313e5d827cc336c2bc7f0ab1762d4589a61862bcc741c22c3947d21656ca88b12d624e619e61864946d8418bf2ec6a8b913e24c494a913a15b17ea696a1e6a5897141176274928b52ac61c30cab17e2e46a89f12e46c4e8b75dc36c29a5aa6616e8d8ab12e5656b17129a638a68ab34cef)
(br 133
(k 6 19 0x9ea8e4bab263858abe48ca98529b60a95057113f4ac23d3341c5fc5f13d27e4383f93f45c598409612fa69cc793f2962a45c93e10e4fcb71332c24acd393f53c31e8394f49c3264b84ea7e7996f)
(br 93
(k 8 23 0x14d1231712725342947f51cada0e13d41d270de24e22c9295e20e5454f0c754c57c9e96e0a7af2554db2fc2e4bea2e2b6b385ca7a2b45599d24e32440a2e5749c86b1862dc1bca12ce27c6d91b2a2799568ba0e52c4b8b50be204379770c327c45d7f0c357c5b87315b49c528a92de24ca78c94cc45c5c9770a513aaf8f329a2ac2bd6f18e56c8d85594b49cb68a695f2aa5dc798ab18e46d7529e0bf2ad410c32c2958488b92da61457d335442c2998999b649c958ab2ee3cd9508b8b0abe296b78bf18ea3a4a2aa232a398929a1644896d4f4ef08bab64ccb3)
(k 7 21 0xb91664949390714a24c6d831d0716f17e2bcdb1792dc598a09e653c998bc8b32de2b4478a52b641c578c945c2fcef4f427d67274aa8498919472fc16e9e87f0b73cca796b0f356cce8b545cb78db17927a93862c69a8e9c84f4b941c34cb305b96a4f5370ef22e62cb789311e4fc528779722cc9b9271521cd332c44b9a645c2794b1721fc438b728227c5f93f10a5bc2bc558811727795308f49c4e4f31aa31cc3)))))
(br 87
(br 123
(k 8 24 0x1692943c8ad07293a28e555410a546c45d3d3242ac224bb2c44385d93e13d554b711753c54c5597227a51d2b0b911e2ad330bb2a24f4b314127a51c59a4a07324ce316aba91713e48cc28e528e316aa96d2ba5bc5052516a5442d52b29e2e41de3f94729e2ed3d15f22e1ed3311b117294b3314294604b79332c62d4ab1ca2b45993910e60c4289f4dc27c24c54c6f24a45c548a51925585d11e2b420cb716627aad859a9e30656cbc8831725452308b51c54ca3a3616e7198e2822aa2c4a98a515b4e45697e2cc5a8aa96e2e43252b3cc18a4593d2be27a504ab0459565c57905fa72798ad8228bb1e69ea2e60c3cc5fd532ce5345c98516e8d89eac20825a855a662462e4ad93313e2dc8d9472e23ccbe94d13a4f4e313d53c3149e8bb13a2369994f4acd5)
(br 113
(k 8 21 0x16b0974fc4ad3924e272a99331a608d1b64ac9f9de2fc619391555a4728b90db54d7109c8dfaa6a6a0e2729194d2ba2245ab022e4b49830b94f4929410b94fc9189cb7a30a534ae987232504b4907316ac92751c9b85e4bb0c32726d8a10bb59caa8618b1314498d313e354a88498ae9b69b89b8a094760ca9a0e1a62fc25d0762c41d1b0db4ac870c191627251cef0419865d8619412d6919370c331c49d2b08734c2ecbf1270933bc5f89f0e62ec919aa18e6551b091a4e2fc21cb8a722b2998b69a74dca6863a7a28e4e4b11732ecdb1d40e50e553093af2919631a61765f85c52356c2fcdb0b94942d4b71075ac5acef256282a8830d534f449d332ac2aa5f9950ab564ae86da4e18645846d3f5e451d6b0baae66543995d2b6464aa8a95042fc93a7a0ab30cbb12748c4acb90c32dcf3)
(br 119
(k 8 24 0x127302a393a3ccde8a52da162b58b90e631c6a8ab32a53caf91756c649472f25742ac699631a751d6b11757c6d85bc3b2ec6545c9124fc45c6a91618663847a4a2f22aaa3ac29e8bf92514a574ca95f1725bd710a798a31c9ea8246c162a387324a28e5c91b29e958b59415442ba46cb796b22e5b49c92716f4acc524a3e84f88f0bb4e4a694f2f61cc639411aa5ac55ab22b2534a793f2a21769e9ab11656c9588b889256c589eac20db126c199d1a622c234d516a314464c351c306b988312e57c354d316f6ccadafe2e25551b0d50d53145da8219224c534b32e533)
(k 8 25 0x504a698b2de53cb4a4e31ca995b24655413ebc87b1251f46395551c8d8142619231161f52727e6a831c61a8e478618179765b899a6e6d84f9233144dc62aa227a5ad171725f49989f1664f427d6106b2ac394c516328e6aa2e23c5ad7b13d53c958c1a7e13f51d1b061976ad8064c531c4fcdb05bab29b88b8e612b51d231b7544d30c722e4ac4189515a1a46a8bf13a20e5487919230c4b8bb12251c598b71624980ecb9a7a176459232725bc17e8baf65ac9595527e36c5589f94156c3e91b09d2d430cb72ce544f3))))
(br 73
(br 119
(k 7 25 0x1762dc554730eaa08ad27250c5892527a4acab1415ac598b8b0e12e5285592229a504f30ab38c2dcc70b71e65c84cc9d18e2ee5d9860c707530c2d8799221f47bae638c5c85c96e1b63f84751c0ce5d85598e46c548f712e244799060b538cc796b2564e4ad93d1ee13a3cd4712b2e422c4e9560e2638c32fc2ac2ac9d2f22e62325fa7a23c5485dade2d41729e98a192a08458bb30d17)
(br 123
(k 8 23 0x2ec508a93544e97d14a575410ab494958604bf4dc355390ad224102ba8ad13e2145484f9124dc529924fc2de5f8bb53455551054aaa9e812a53cb792513ea188f2ec5a8e316e4dc9589e9564fc5486b4640fa4e88b16a324508811725745b887152598928a196a6549b84e43997d2fc368b71545c88b925294aa95d27e2a44396213d2eca790b30e2048d87f2d638c3e8b51474ac4385da724944285f9564fce508b8a52ec5050b2460e62947503eb02c38a0ae21422ed3912321c9f89ca6e2e245c598871ac51c4394f26e8d8a788d91e4fc4f86b316418604a11920fe4196f17e5598e08335533)
(k 8 30 0x5455315327e31ca50c92fc3aa8e1bc1876054727ead96b0bf1765a89e93e27e398729531f43145a8bb11ea89b62a291860d3d2a65349c96b0e68b84e9222d6534b919f2b65ac4fa9614a0a50faa08912c23545c93d29a13ea58a095651c31c549b72b6354b1a7e21d0715a4ac2fa1617607512a3145ca0e45c9f0db36e9f8ad17e52cc30c312322e52c488ad2162d44f53924a4ac4395928e83ade14717617663d410de6d94b2de56d1b05c4c70ea45c5c8871aa42d0734e2fc31d61236a782ec488c30ab2d50714a588b58638bf13e5648d96f36d370810974fc9c8639b62245f93d25616a9b83e9ca16a3c9710bf2444389f88f1221449b96213e56821cc72a427c6197229626e5f9aa27e2fcab38c5982e413abe8b24fc9589e8f61765997e5bcb58812a21f47187196a4dc2d4db2ba42c6a91b15222cf30c70a221c9b85a9e618eae8a5a4a2a45c86398653c459171765b933)))
(br 95
(k 0 0 0x0)
(br 80
(br 123
(k 7 23 0x9d0a3972628fa2dc9c93714a5c44396703ea0e58492852a2e558ad29e6385d96a2865549c937394324a7a7a1929984ac4f8b911e5593d3544f4b30bb2c448842cae88b5fc5587309f50c2ad0710b22e9f94f1662ec50c5591e35448ca3a564f4d305da2e2b4504ab1664fc5c92b0ad2c4999de1412d69191b08751c779532564fc9e8caa665bca78b538c324f3)
(br 119
(k 7 21 0x998e30e35dc648db2720aa4e8a086912a1d4528c32ec2ac892da1a62ed170bb22e798aa8fa2b6a18719622e6b796116157c274ad24a20e1c64f8b90fa24e27c7507531c3787f16e2ea5684117d06957c890b73cca6a8e1722a4554c50fa2c26a96d24a2fa9c8f32de2ad2b)
(br 121
(k 4 10 0x22e2d4548e52b61fc7185b9723549b8db)
(k 8 26 0x27e718fa50cc70db2a438c2a90a2169289112a11e528e51723242ea718e50fe234398911723244a93a3545582da549b6354648ab17617c5292b186628b32be4cc25c5843153d1062e4c715b53c2d4890b90c74f44e91b15657cb70412cc584bb13d23c1f4e325669a7250c48cb72965f44b9772d62cca98b1a164aca38ab0db07f172294c72162ec59afe0fe4582993e1aaaf85f11e4cc7291749c16758457cb729e69d172c42ac21c6d93d08f294428ab24e618ad09711e5c8890b91fc45ce51520e62866997627ab785bcbb13c2ac6a93e18a1225483f0fe25c2e2478ab5bc2acd50c321c5347d0b134ce30c32fa19c409532de2ac4f8a9176928618de0aa25c7293f1aa46cc912310b5042884fb0254ca685d98618a9c97f1412729f8a909e9765c8859aa0b919c6d9c62f258c648e527245c928ab1f43949cade2ea2e49d31d070e305b90738d552be574cb8b12da5bc598998874f537))))
(br 123
(k 8 25 0x348ab0c54f49c8649564789d1de4aca09761fc71854a4a17c1a49f0ab1542ec9505d9521643a9510fe38c410e31524947d05496e1a44f96a2ce3bc4392b27262ca189f0fa3244488f294274ad06498a2ecb30115172466493727e5ac998ad0fe1f4e509190654c43821cb793f45d8b1171764f89f8bb31656d0709f1de22ca895329e5056b0b746ca3845972073314558548fa62c23ca504b1ac43814cab5fc41c7f2de61c59a161167198e0bb4f49c87f2b21d4529332a23943e92515a224324ef2442ecf3)
(br 119
(k 7 25 0xa529a2544f8ad2a25d8b915f2c24e971614ca86549d494aa87f13361c9f9790b9544c316a04f2e4c503487f274529aa1b68d85d8512a409f5bd3d3cc1726189f08e1fc2248330e7182951725c30aa68b731c2b6cc861a2e1869f91b1955445447309d2949295628e5449106915b2245298727e5442a8910fa35541)
(k 8 27 0xad27a5e425cbcb526545492716a6d86d98a2b2a684f4ad2ac2ac7291220c294348ab1cc8b98e13a294550e34dc27c31cab2824dc9c92b1ca2543d8a5266324618fa0aa92331ca6a8e4e4a78c92824ac9b933604488b92be15a3942793f1aa1bc1f91e3946a94d0e22ac5293a17615a4e8712e222c5598e1fcbc8478c7082548638fa2d41522087d0aa6288587f16a2ec830c50c736c7912a1162746d95f18a5342e8951522d43a87b0a527c36c4f97651c8926603f2ec21ca90ea2ac2a8790fa224e30e317658ca89220fe22e619728385e4a913a18e4483e88e13a49c5689f92e10e548b5266718a8a6e29449d5f12b1722ec6a90b192559172dc2a4b304f51730cf3))))))))
(br 87
(br 185
(br 123
(br 106
(k 7 19 0x60cc551cae89112628e9e853d3d54c2dda10635e451c4288f2ba284628ea2ba306244752f24f5230a38ea48cad8b72d44f45fabe2fe46c4795f16e5d89e8a9aba46c64a0e4dcbc92b27a2445f9270a938c4f4b70bf57c22cbb1812d5411592be999562ba5046485096a798674a38de5c4c293329a266b09372de1f4615391414f42dd4f1762822ecf327418a4f4b703929e51d6b1393cd17)
(br 72
(k 5 9 0x49a9e5299d1625542823a8a51ca648b50bf4dc9989f)
(br 98
(k 7 19 0x11b2dd5f1361c62ec13cc716226c9596f26ea38af9376544dca092727a2c49c8a096a9184ac8d94d2be588ea17e6489b8a12ba3a95f2a22d45488548c5c8b71236545053d1415a48d8b1a9a558a091b28e564a50b583e96e564318515044aca50c930646c508ea2c4638e31ca1ca5a85594d2de5c43a92333a9c93d29e16ea3aa62aa1569e983127504b794d29e51d17)
(k 8 28 0x18e18e19f57cc396709a5aca395154c6dd7512aa088b8c95544d96713a5ad412be5bcbc975152545230d7862554bc96b4f4505690c733a928b90638b62464d88b09b5b43257b1472e44f0929410e65fa560b20de64976116246b68285535045c92529aae8478a994731cb50c928254c4f8b517251caf8f316e9389584594116a57cab4dc22e5b95f26e2ec31c9b95f22e56cb5992a78aa8ab26e494568f31956bc5052b2c254457d4d16a2c45ca3613903e99246c8ba82575551ca53c5c92726e18e528950ab2d47192560c11b2dc558a355533))))
(br 113
(k 8 25 0xc70721469c96326618630230cc732a5654101cb0646d6f2ba0b73bc5191b32e5ac730c31393bd670392ec28e6191b0399b66395d1762c4750db25c22c3aa6e29a4ccc788913e0c351cc39b660c8d93f172654378972a60ea9b89e18f4fc1d53723658ca98bb5b436cb58a323627c5c8972445acb69c322cad8a3a7eb88b5b2a6dcd589cb0666ccf8a096e58cb78b79832ec9185c5535ec8da0e06b0479862c46316ec1a4e2d624658d4724e4dc5197e0cd9b71224f47793f31e4795d0de28cbf96749c056618b693f314458bb1225050712324e5b89f13928227d370b736cb58504c54ccb19560a113527e2de9c85d27a51c3c98616a4d98b11a938b92d656c11ea397e24e5b8164ad9632fcb595d0de1dcdb2367986388d8bb2dcd3)
(br 53
(k 6 16 0x4e441c8b98a18e9e863ade26e31cb919216236cc32666993d18620eb789e93572431c9eb6e24434cb117222e4b93a18e34d510b591b28e0e4c721418e6d95228e5d927)
(br 119
(k 8 35 0x8f1b618b4cc16e47a66564ba95b3565a4db2c622c5289f51cae97608f30cd325648c4e51714d53c9f94105d2f656d550c31f411e6484cc8f234b482743530c458a324c30c5b88b11226cb50998c9246574a689527e0772ecc31162948f0a52840f6998fa5b49586d96a1766996217613a6d8e613a4cd510d792729a51c4999f16e32aaa91e34d3d02151724e6485b93a48caf8a31763ccae8b52e42c49c9271765f85355f0db4d4ada3603312657c4584990613a61861a0e28e066338ea4f5330ee49c7986487d45c2dd231a62fc5c9aa27a27a5d95631c534499230af96b354630ae62c1aa4286351c288afade1d4b392712e1866982756f2ec1169e95f24a20c5d96712e534a095613e49c2ad7119258c838b72728b89399127e48c48d5d16e4e4a38b911719c4187323c282458419566385589346cc5)
(k 7 28 0x2de13d45d5b18e5ac9b8ab15305498e5589f16e4d4a3a0e62c28eb599f18657c9195333624cb795b1ec282ad9161a641d2b0f30f316e56cb396333a53c9ba2e41d7b0b70c751c9b86393f62cce8b50975544dc7d36c4dc31d0746c0c89729a5846a88f26e51ccf8db34c4e55d2fe57c9a94f00c9a65b84ba3618a274b90c54fc398a910a5bc648934cc5ec299761e628251ca992b6bc51d8b1475e42546a97967430c7d29e59c5f95b26631527)))))
(br 168
(k 0 0 0x0)
(br 192
(br 123
(br 98
(k 7 21 0x5d0e61f4504c591b2a631c512242141047d2a5332820441a84d2325a4929391951245493a2d41cc3e92a15618c26ccf13e1bc4a8ea0de2a65b8aa9922282a6a6863089174b70ea33c4f864ade45c638b2152254d50e315654cb595d24e2a43e9172da57cb114131e22c598bf18e5b48c95d4dc45c648bb1ca4e44f8aea8e22e928518518c71c6a99632d2395550a7a824dd5f2842662782792b554559530c94dcb9)
(br 149
(k 5 13 0x1412e22144e9331665ac5d81625f89f5547516b3942fcf312a15a928b5)
(br 78
(k 7 19 0x4489119262c136b397623ca68649473244a91e25c998ab12633d1706f13945c9b8d626a5880aa6496e2ec728952f22c49b83aada5082c2939aa1ec5b96a11724cb306f2ce2dc54a4a6a89324620c588910ea2d4778951ca4649b9251c65b47d14129e1c65b8ad146224b68e50aa2fa4285b8934941f53716a63892864a4e5c85e49a9253cc5049326e09b505233162ccbf)
(br 58
(k 7 25 0x2c6558f315a2ec5988b9420f312228e4991711723c56c2499734a49cb0ada2ea728a315ada802d15447849554cb8b333a6548ca82d08b6ad65342acb0b6a28c288a1372aa9470b08915548b11a18e248ad2e25641254d34a5ac93b1a648558934cc5acbd88b1662ec9f05a922214478690b25a4ac95d2c215626c71942684d50bf2542ec23c7997e1366789116a38cb1)
(br 208
(k 6 16 0xf315616a678b90d22dc2c4bb0b11748b8aaa6650427cc70cf2b44d42e8b90d2548a09332d6648589232d65c4b49532829c8d5)
(br 182
(k 4 7 0xb1224b515a2a45d84e4b12fc174c914119e2a579)
(br 68
(k 8 26 0x6b1263cc5d99227c2ad2328e575551ca5d4266aa94f4d451d2514129e2aa8b855a4a1745698e1243bc9102508a22c9982d0fa548a091b29e5744597b3162b44d855942245370a10aa39448af21524a8214cf26e2b45187b24e2447996a16e71833d5526e31cb903118e4944b8a10aa1ec5a93724610a4891e1562d41ecb58a315a6497e07991b16e3d8fa2d4718b92664dc518678ba12a5d8a10c923cb10bb1414945c89393608e7994f1421744f9470b945c479230fa4dc8d8ef1c60de4e4a792531d67)
(k 8 29 0x1f45899e45c478b32a622c4cc7d16e2fc72b1a48c395271372665f4679222d414c939950de2aa5f8b75e45d85c98e5d43242f2a389e664b08513542449505fa8e928bc8ad1a43554113311a2c46a81105a10a5c8ad07989a3e8428c916623c5f8ad4dc2b4692ea1ec4a95217d3322a4b085d2c46384f2823545a8950d210456a6a0d529ec68bb1225044a91716a18ebc8b724a508354a08b51622a4128fa1a4324911551542d4e524e614d685048b98933a5a4ae8b51357d0915d4504999794943542acb12669a84895a1224ab6a0491aa154da97128e61cb5858afa2683ea6a394554ad28217e31c5ba4a25539))))))))
(br 113
(br 163
(k 8 23 0x36c9994d366254cf8b766c4b8a30d541c418489415ac13c8b09a9b62a4618b133e5f9230f31254e4cd95d12560c678972dec3833d3530e5f44896733e4ccaa85b90e9b81bd411711f4244b50692d63154d2323cc5d936272272b1ab61e62ed2b1a709b33c5b94f1a748ca097f0bb3cc958bea9a9382ce9998329e5047989e0fa549251060ee1bc9717622c53cc316218f33c9117e4ad1b15b05346ccf9370b74cc4d8d50fa14146c9b90e27c9192b1072ecd3)
(k 8 22 0xc197949d5314f16f4dcdb11e1b620c4f96e24e458a09e62825d893a4a26e19eac9351162ed3309b5c462c5554f534306679335ac53cb38c694f5046d9193164ccaa96b18e6185554f2ba5f4b09713065bcb394d1168d8569391e65c44498317231cb595548c15646d6b10e30e918bb29a6986999511b5049c94d18e5c47997e26649d5b0ab24653cb398b18f5ec698918a799e355270b509b5055b186aa94129e24c56cc729a1569a9372c65ec6a8ae9722a45b0a0a4e5d8a0a4a24e4591b0629795056b19b16e1ac4787d1422c46988b17253433cc51862ec9ca668383cd270c31e648c3a9252aa2fcb595b1a6a0a561272fc3ccc313548c498b916e31c628d31235ac2d6a0a562828d86d9714ccef))
(br 153
(k 8 25 0x4e86996e28e5051b15a5545d94d15a679721722748d0970b145c6b0bb2a40ae8b94222c16a6993e28234c2dd172ac1648394115a2a45a8a11169a8aa8379566485e48d8b24984b8fa23c46c33c4ea0e284588a906f2ac4dcb711e1a65c95f1162ec9598a15209d26c910fa23caf8b718a324509aa13620c33c6a91b34c2b86995f2dc34c630b756c27c9326a4ac45a9e15a6d5270bb2cc28c6791b29e5bc6a88f2be1048c8ad10a1a64898611b26a534b887f5545585596224c3249b1220a399eaa95219e4e99d03aa6a4945894224e5989b9a61924581cd37142244b50fa08e618584a1282464aa9791266a82c91e6d89a8648c314d23c2c5550ae2be39ac253c2c24eade2e42e4c51552fa36cd50478648ea225471724982254717259c4ba2e2d636c6a9a615545d3914724a8c8ad9552ce8d86a947504ef)
(k 8 29 0x15308e5349d1aa2ed0704f31c5c96b33c3e88b1065e4ae81126397b33d4114130c41cad87d0f65b4929632f267c8c95d2825589714134c26cf314157c14f33d411a68d86997e4ac3cc8d9de13933d1724604599277850a4e28c5bc56cbb116534b092b2aa574c30b713e5d4aa95d33e4d4619a650418c43a362de49c8d98a2baa988b93924e6a83249d1862e43bcbb0b9314a989733e46c930b524a56c5485f5252ec23cbf0b558c6995d2aa504a988b1aa46cdb06b2aa1720ee589a62364e88398a2c6a9837ace1e6b782a54136c58c9f0d545c36cb502c93a314a6a7249ccf059cd31725e44296f24e2a4aa99e63a8e0b91642b9412ce284478b70db1ac51d1b14731cbd9271464ac558b30b534c3e88b2da2fd37))))
(br 93
(k 8 24 0x2dd550e357499aaa294b1a8e1c63dc9d1564e4958a7a4e28e508718d524e2ac508ce1428d8528f72b224c9c96d3142acf303dccf26a3154f13546c1167b8cf1565b8e31e6a98a388d8f722c5f91e0ae8f322c56a4e9184f4958a6b7860c458aea32294b095b2c64f49ca8e49c958872d22fc5592341c1e6a39952f246cae9231565bcad8e359c3245092b0ef27443823d7d2446d8ac96e2deb68acaa62be528d51232ac4f4f316734c41ccf0a146cc30aa95d33e28e168648d20de489ee5ec568ef26636c1bcdc8750a9314a507ba8e5f8379a6133336a394d10e49ca796717e2ac91a0e09549c49ccf236314428a52be36c77986a085bc6296951c2c2799793121bcac8c51754cd5f17e0b757cd316f41c51d6315d5b4266a397911e49cb78ab24653479ace27a23c939475043cd5b0d353c19256ca091e59c122a38a53542dca118a282558b39721612dd4f3dc2a42e45904aa0e4e8ab33d17)
(br 147
(k 8 26 0x7793318e15ca984d96b15d3148b8239862b4cf0ef4ac2567799b2be33d4714719e314b705306196f18e1fc459429e8b51794cc5e4ab33a0e6679b61564aca38509472ce7989e9352e49b8a9a461aac58d599e28ecd867a661e633cbdaf21862dc679b61e62ac8f0b731c2ba6297f246246a38f315a31c9b38ccdac2b58b959caf8530ee16aa985ba2e1642ac7d0be9063d88b16b4ac5049a89d1164ac99b3a0ab3549588729e20cef2460cf26d4715d12b2dd7b062956c584da6e0ab3157912323c26c5352b246718719e62b4f7)
(br 84
(k 8 18 0xef0d48b87997219e9285b92a16e24c4a8db22c4496d554c489996d1e636c4891e0f751c439071de2749b89516145cbf0690c951c7794211e22e1a88b16e5b45c95a2da14a9298e11619eae8db14a19e798bf15a3787189a9472c42b9070f73bc51c9d13e24a6d88910a1566386d96e4cc5c8fa16e17e718db18e282244ab1262ba9984e93353431c8919e8d84f8ac99e3dc9b8bf1065b4a995f0931746e4a50a548c2ac3389328e33c8708322c19c6f0cf45c22c1f4ef324c5)
(br 156
(k 8 27 0xa554c919372da2a6a79ee2745f89116318e2793f2f634c92858d6b2fa61cc596711e41cbd93f26e8b87b8ab2c45a84285298a9984e8c71073144298624a2d4589335bc27e8b9e608b04f16cf720e4cc3d8b512230c69863937336534c5162a389f9372666d8588690c93dc5588918e274698c52da778648b50d32541189e9222741ec8915619231451c3795d41c2285196a30cbd8489a65b4471672d6064638b23cc2a69b9b608e314b133c53c31d3708b27a8b8f314f56c9297b1535bc3cd3f16a22e3bd3313d34c4ccdb0b50530ada667b9415645bd6d09b45c9f8f31a6678e62c2504b792b1422dc564c326e4fc2d4c72f61ee998528c70f220e6485096e5c44a8b514d3142acb11253cc730f71624882c55b0b14ccd315318e4cc8b8a112228c554f31865ec4589e18e314389611423542689d0f630c958f32147d)
(br 66
(k 8 22 0x2e47b9722dc51ce32a61ee8b92326c5285b9de2a66484484496e3248b04da8257c9b8e36dc33cc315d2b25044f9b73122c6a99231de394648c32ac1eebda565a441ca3a7e1aa7985b94729e294c5979186354478a11de58cdb13a22e57c7b9672462b29b891a7e3cc9581ecef51c51c51ccf36d6f0c8a9a464b49610cf4dc959532828d82ad3d0ab5bc7787d2b638ca785bce31869f85187651c6551b09d2944fcb90aca821f4b793627a29e45d8322cc7)
(k 8 24 0x3e8a3a365ec9184da7a2745a86796f36c9f89f91b49436cab16f24617246d4734e56441d35107274a68ab2bead8839160db4f4bda9e2ba06daaa30d470c5564cf1164d4bd93d0cf58cb395b16f53433d5f15d2ac4dd3f0db53d330cd9362f626cd31164fcd388f126282ada2e05aade67883a9e5045b8a08e34dc4589b9b657c5f8719a615533c69a2e24a45cc916f18a77883a3615636d3f1cc19ea382797e798314c511e4489b97210652aba2542d53513a724b88164cf2b44d4e51892ba7984d91b14a45c7995b16e505470a9937314a10aaa6653cb102797e17e5a85a9e63bc8b8b70b526e67b6e26e488a38aca669284a8a518a2845049293311733c508af96e53c730ad89e5c8914f45045bc528872fe2dc7d1ca2b42acb522e22ca791b15b51cc70ab324f712328e41d2b)))))))))
(br 103
(k 0 0 0x0)
(br 80
(br 192
(br 123
(br 105
(k 7 17 0x4d8730fa5a8b308738c9f13723421cb913a31c494a30bb23c1d4d515f0f65b85b8bb256a786a8a3962b8899891a8214c6a8b598e3144792516e55850d6128e5f44e941272136638ab45c584a385b961172999232b65050b)
(k 8 30 0x13a6a88f2a62ec9191712627c1646911609d24c4d4bb10a648ad15d1aa5c8274931363e84f846c9b2dca990b09f16e549390613145185914122c728b915a2ec46c4f9391ca5ad6d1b515a648a08d521650c4f90724ab884387293628c4188b1765b45c93a20e9b98e1924d42ec6a88924a4cc4f8ad1725babe0418c713e3787d2dc314bb15a176648b90c54cc2ec8b2da16e959376342ec7787b12e314438ad1362c22b4428972be204778870fa3549f1d42ec54d2b2da58831c7d2364dc5c92b1365e44e8b112b2dcb309a96e0e65d9e60fa4cca79532d628c60c3d9352a618e91851a3649cca92b26625c26cb51765b84f8ea2c4799c62be15331d4120cae8952c222cb68ad0f62749a9792be2dcef153116278a0a2e282938b124a18e6292b0c74dc57d330c75bc31c9f11e15222ce31532e422ea088d0d224c728952de4944797655823c598ea2ac548891161f4bc8ad24a2d491))
(br 119
(k 8 28 0x116478b893a5d4499860d224c2a972224b189a9872962a4aa9921463f84e8d336c324b751c4e44498a1cc49cd50958de36c9d19924c3d87730c5b8891521fc4b84d9761cc30e2a46916e2cc429912ea25cc9034986698b798a18a186518b508b3246a8b314734cb903a9762dc309350b73142d4d51043544e9251f42724e8b92453315548c2d469a820c517618aa7a66244438932ce5bca594324a22c798d30fa8d8428d512a24c9587d12245c2a89d1462c49c96b24655830c4e9252f2314bb0fa5b4558d32d648cc709ca4e13961cb1a9e25c2dd6b14616b5e4b6a9626ab78b089aa9a4e853d414ac53c95a3618e698a79411a652cc39672aa1d53313515b49ccd96b12312731d8325618e6989aa9a282a58b0a722c69984e83aaaa3157151ce3)
(br 121
(k 4 11 0x72a8e8b95b2ea58c8d87f1c64dc6d8d5)
(br 131
(k 8 27 0x18636c30d0b23c6a88596e29e3786d8fe0b7104c52564dc998a69430ce5e46287518e18c6a9a62b68b88590e0699b648c8592b24e4dca98ad12627443b1e31cab08d9861b66994125c2aca092b09b10e354649752ba17cc51351aa46c5c89d5e426cbb12b4cc4893712ebf869842cd35055f0bb07f29e698d518615f34cb19335f453cad0c317c46d6f040976498a194652c37a8e2c651c5054b27cb794d2464cc8d98d28e24c23cad13e6183a8e62a430c5d94d26e2a45347336c1631d44e96a3e82ed4d2445c8a30c513546c9c89d2dc2a4d50b909d2dc274ad32a1d46316f13e558558a796e698998a0a9eb883e8b70d22e49b93513a5e4b785a9aa17634c751222ad7f0b90c52dc618ad13e439c614f0b507d2dc399171fcd30f61bc5596f11e38c38c9f1922ecb1)
(k 8 27 0x1464384f9930db0c25b83e93e30e5a87538c1045f0751fd471aa63895b2a5348b8b31562864dc6d9621562dc548a326a24ca782dd1724a4d4498fa36d3304fa2e2aa4946a88b18a4ac478b51b6a38ad57c2966397609f4cc6a84f94b1aa2acc196d2866392b29e858911371b6378c90a38c79c6639352f64ac628bea6661850d8322e4e4a68ab1624ac9995f56c1d43f8c195a7184fa165ac5598e3629587b1622445c8b319216e5d83326397553c1f98f2163145d87b156618a3abe19230d330e3354518a3a863062b4a38ce07d36ce502a96e4791749c38c1c648c9398e2784f8ce57c36d372965ac5191b01a1ec4892b24a4cd6f)))))
(br 119
(k 8 23 0x24aa394d16a574a792712732a1f451ade1252ec6d95d3cc51d6b0ad8d33265d97b2baaf8a39aa14d6a4de8d50fa9c89722e61972a395f13e2b48b8a91b61b66989704eac227c9c9550fa5c4c90d3224534c515b29a4e4a585c8db51cbb0d31765284e922998a3a461525e541024a9596eb89170b657c458939767b81543e8a52dc5c86da6a2444d8751a65bc79a360ea18c5c5231864d44b8a3a9a1f4505952d66382d6574c713e2e4488d31767b91b2be49493862a565bca585ca9a4d44e8b12ac48c46d3f26a2a44b94d14165451ca31472c49c8b913e0c322c5c9e614730cb694d2ec2e4b698a18a30cab0ad1762e44f8bb96a254458750f63982e5474cc30c5d89d2444fc4b84897630ca38ab2466d84f8b534ce3)
(br 123
(k 8 26 0xce13e63817cc720c588e515a4d83f0b112b2dc859370b753c27cb534c10b27cc71629195309c98e39445d6f12a4ac494a90b5294568b112e49825c933245b41cc6328c13c6984b98a28c648b11d40c23a97613e0d2294bb27e16e4d85b9465bc8d8de16e34c4f8b908b1bc22d1726e176a78649532828591b57c2dc458a0ae2136a38b90b734c5895338c354f32a657cb197f2ba5b43a8bb256a089f17242c9e89b0ee5bc9b96b1e60c74fc5d96f48c31d1711e2827185d93f34cab13914f16a494548932ec91)
(br 121
(k 4 10 0x1864e90b17624c7191b2b64dc6d8d5)
(k 8 28 0xb72360ab22e5b8c914656d3f15b0b92da9e8c30fa15b5354f33613c6994d0ea19cae96b13f56c8db0610a3957138c654ab13d17c16e9ea2e63834cb72c413e4d4c742c50427c5ba2e3249a89329e42c71a6608ba6e31453cc72b64ac4493534c31d0b06d98e19c8f0d32d4558629263944294a0639c62e2ad8a91264ac5893328e9f91b21645c6f04d87d22e638d516232438d3714a2e4bd8672b652c8592b0f646c51ade09d26e2e4354c527e1cc959a623c728a32b62145491b2deaf85bda92ec18e5b96f49c4885d89994f04f2e4558ca8398ce4fc9b8b923cd31522366482dcd3354498ae95527245c6d98a0812ec8dade28e4f86d8a518642cca85f1995bc45c9f1a61f49b98e0a998e49d0b1bc2d4a795324622c49cca8ad30c5186197661c30eca9b629a488a692a3542ecd337a186558c504f95656cb789729e5c82e4c70c727ca38ad1ca28e6289118c5046297d29a2665c8c32464e57138d07)))))
(br 98
(k 7 23 0x41c5451b0ef1b6a695b11e2ac5f85a9de8388394651c5489297248d3f1711de30d4f1075642e46aa6627e51c5ca961de1b66197617228222cad96b08b3bc5d93d24a5b8750712ac2a4559b66386389c9c64cca3a6e18e27e6d9361b627ca394b14648c27ca39791524f4d297532a48d3f16f28e779330ab2ecac8c32942fc9ea161ca42d17)
(br 170
(k 8 19 0x13f2365f8519de0ea638a917212e52cf338c958778c72ec1c631c648ea0fc5c94b2e2a784fcf32e216aa0aa236d3f23658c9594b20e3cc6a89114632463041ce360c4fcf34e431c4fca79721de5d88f4f43545d95620e5050b13f45c06923c6a8732367791717242c55a6651cf32d65b4a785b88917ea08224691442d4751473168b8348b716a5bc518b153426c2fd4138c0d247976192136ce87d4e453c504b518e2e58709f2ba28c568391525053d08f1729984b92515a4ac778b517e2c45b4e316f4f45d9332ac2fc8b8ad16222e649332442ec448b5254f7)
(k 8 26 0x12507d08d144ca95d5c4ba89526a2d4998ae9aa2ec5f4c30b51041023e8274bb13e2d4691d42c4910b71351f4b90f71c60f71f45890b2ba5f8c7176558bd90b1925acad8c320e4dc99a2e27e1225a851d3f15a67cb19872464944954b38c58863a161ee8b8a39511b65749589722e7787b14b2ec9983e88f16f4ccbd8a30f652c5f9860bf33e4f4f721627c998c31b6b58aea36c587d28e4fc6a9ee4d49c86722e3bc4289715a2365c84dc8b8fac593d14742c26c9f15252c1367b9761253dc428a92162ecb707d36c42c8b0c91acf30bf13f0f73cc5ad172965c83e9461de3dc910911443a89f8bf5c4294db09130c9984898321648ca993d0a53dca593316e41cbb06925445c45cf30c63dc519621c62c45c93d11e25c998b517655831d470d61ec488e32a452c3e8690e242c6d96f27e53c479330b92d4548a09761ac2e4b720e30c6387535579)))))))))))
(br 147
(br 129
(br 87
(br 143
(k 8 31 0x16309f2d41dcb99792d259cb68ac87729a9c83c8a131c5689ca0e618ada4a20a31ca710729a99860d5f20a4cc5da9e5ec2ad8b031d5b57cbb8a310662c4f97b2c6438bfade2e428e61835a665b4b1aa61735ac63925266314b698b2f62e53d1350ad4e45c83d8c751c9293d0b918e19c2587353c2e4d50ab0f21cc4e89718e6181047b18e5399e11a2944a97d27a29e5688312228c314c92f619e438b90c327cbb8bb12e5fc4796633651ca6861a9e1869996d15a5fc2253927a2cc8b05596328e679c606a8754e49a8c930ca998b2f653c5d8c72fc0b58d21c42898d3025d44299508a0b57d2748c86a89a2725896930c30cc50ba324bf88927aa68a520a62cb78b94ac0750d51dcc3156464549760ee648ad1121aa9e86ab16192bd87308b2e45a8830832fa2a4259853165aca69670a922cb69391aa678a69392cc3552b3cc2ad37)
(br 158
(k 8 27 0x62a4612330c30cc519eb68cab0a2b65ac5d186c78b112e2ac4588f1c6a68718bf36c2853511a186568275351e62ac4f88d2ba2ec67889116348a90cf0d21e69a94e08b5b4478f3176234538a90d22b44506909a8d2618619762a5330bf0410c32840a85d1c6a692325453c348f31764ac5395b16b0d223cc48bb1b638cb48a7534568a9214274ad8db1794d458cab26e4885f8c596b6a4628c737a174caa4a14e29e618c71e68b811ea798638c6385510628cbf88d1363cc7389f162122428cf37a4ac6297351c01a142149372e63488b08a1042a9bd2d238c678b318a12b1b6a698922e684b9923654ae9aa16b51c14ce71e614e6385fd351e66849d95b494b90a7aea494b493526e15a638e311e59cae85d8a166c2744aa9a1226a8f30d54aca3a820b313e20c458bf0e23c895a6e256448619b62ec504ab062942478509aa18a31ca905d9862b4a392b26e23c911e62c4a5)
(k 8 29 0x2be24a14728cb58c514729d2b2744cc23d2553d1914a4eca097d35e2c2b79632464d44f8ad1e6324b30b124abc8928b30c54ac538ee2ce558adaa6050a8299899a7227c569632562c256d4d2f221d0730c4485092511e2562acb698a1612fa4e9667383154f2e41ec41cc50b90ba9d9351415e42764e9661062ccbb1071ac315471aa6789a859ad65fc4792f15b4ec30d4713e26c5598e14e6d86197e15d336674568b51724acc295b4cc6a96f2825a4b697926a31c5993b17e5653705da824e4a798333656c53d7f27629e504519b618aa686797d41c4e53713931c122839393542d4a6a8e3064ecad0e74ace3)))
(br 78
(br 97
(k 8 25 0x17683a9e23cad96f0d639cb095f4cc2b69c99e2664d54d1532724958d17e2cc33c8c95a31abc89cac63cc1ad471392be2e627d7515f20e1d44fa9a3cc284615393222e46289ca9a20e999762fa5e4a394f61c53d051752de5685d94d4640714e4538b3564ba94d2ad1f0b7a3e5350b15b4ec0a393e4e51f2c2a69252164ecb78e71722945fa561075f4da9970ea53cb98c914a634738db24645c9dada1761a95d59914722e26aafaf226ae28bab122de799392565b4172ccb420bcade529992c214f5e5350ead682154f1575cc9593b30eca84d452af22aeca92524423c5bd1f1662fc7992b1224e54d232195244a78bb34241c6d8a51023144d8b3246464d54f44943553d2321f4598cd95a3cc9c92b17e15f0711022b54f13e9e87d166564ab93b21629eb38739e620e9992b5bc564af8d523241cc909ca0e2fd5313d51d41)
(br 67
(k 8 23 0x39d5f2943f88f9562b43392f0d52fc56c8f9411566487391e15b31d3712209298e5d93728c1065a93e0ce5889a8da22c9582ec9a90b2b626a558d52fc4588112e4ec4d94714631ce314e17679853c828448792b29297e26c2fc3798e1764ec4f87f26a5343d94e2829c8379252841ad0b1aa2865a87d1e651c649b6355412325f4bb9232b256c9b9351254e4b387d11e54c978a12562c45c8c923e838ad8a088110625c5c9762729a8ac8b915b2d47994f50c56d3b10551c23d0b0d50aa2c4638832da5845ca7a17e7389a885a82464a39c6286172719161c620c5f86f0b52445194e2fa116a78beab22ea8c8aca0a3369285aada2fa4953916342c9ea3e08f2ec648b9214cf)
(br 77
(k 6 17 0x3545f96a6d8a515a1b6588b919231439d190858ea2e462a4a26e39ca090b41442c9c8e32ac32463a7614a32533041a8e2ec3789e97e4bc8586d1624cd1725626e354f3)
(br 72
(k 8 37 0x9f0e72fc4644cc9d8f3494176aca0a19947cb7a9a33257d4f11f5b451d350bb41c0c2bea721922058b06f28e7180fcb520a4599e1c64dcdb0bf0b62f26da7a17e1566647199e29427cdb146324509aa16a1c69283531a2554127205a9e95320e42c9d95a6243e838d4124a35850d4127c5bc7196656c958a08b54dc2fd730b548c42d5f20a51c2f26796d27a534b123228450c33cb52a651c9e94f0fe41c3e8a726e8f8679922728b8679ce10733c7187114245c928f219e2cc739193cd631250b50da2fa6a86aa8220a4498b147464cf1253245099117d63438c67c799b51022de8c99e51c38c33cbf354298a1192a68678cf989564a3af218b0be8f65a99e4ac9b92314a3243a8e75b43cca79472fe5cc5093719239d350d519e26a839b616b2fc5ad3514a38d3d61c0cf67cda98d3025e4b9a4a2b49a86b14648c7385a9e65b4b9)
(k 8 30 0x2be9a86789ea8e54c7192f276276739072864657513d48c7998d2fa3244288c95328e53c7b0ce2343b85394f0bb31c330e24ec598bf4145a8a393b26653c4f20e1ac5193708338c33c5d86488a738a3a4607229cb99231ce28c9b9e619251c8b962ac86492527a6292b0e70d4a4a15ab190533c33d3d10551c9586798d27671873a4612533cf35842ce564bc88f1624cd2518a50c7394715f14e18e598a19b618e3a85f956214478539069e8bfa6e18e6a8f30beab259ca09193244f4bea7217e9585589e89f0de2d4c718a20c959812725643e88f2a64bcbe93341c4e4a994717e354ad92b19242c2b8ac98a1bc31c7d30e4cc3988311653c59a3e5283498e2fc27cdb3aa2ac338a14f4398832562b4625391625f43a9531921f44655923e23e5a9610a52825bcbe92f1161cc5a87d2a6564b094f256858649e618a678e312ab694d)))))
(br 69
(br 93
(k 8 26 0x1a12be5aca997920a27a9a97d282534ca82e94225430cc52da081315593021362e4679120c52e4c90ad0c924a488891d435448a7205a2daa98e30712e4b10539562e4a5061a0e51c6a8f312b29e7386d94e286a991f17e1b67181699e10625c598a10ee26c958c514a30c5692311e41c538e317e5caea15b28653cb084798d2e423d472721724399e172838d52fe3cc4d50b09f4ac4e46a98b17e9e8489b613e5286d94e39c54c739c613e29c8388f0de2fc9b6ac2e44f5612da494958baa6a2ea9d939282266be86a94a2564654723e19e36caf8e71365858b0a19b67185f85ca3e38d53332de80de8f99e36c2ad6118626c958a6a0e3548b84d46a99e2acbf0bf54c4ace70db0bf2446a8b938d63)
(k 8 36 0x3141865f4b52324f4408559c62a6a38a3b1a19c629610b321c4f99e16a6a89b09f1562cc71aea4dc33cdb09118a5386189f16629c9711f2acbc95b276b184718a1f43597333628419c970ee2b64791726e41c2c89b1662c4918c32e41bc538a10d248c448ab1661f43a89f1b62a4830a924a7381ce61ac262c9b8a71c63552b0a71ce45c8fafe1050672445a86511e548750a95fc4d8c512e30c5c8d52ea26e2ac6d8d527c2a52b2fc38c1fcc32b454c51c8fa864ec7390b0ee1f45689b1565cc47cc30c34ac6d97f27a4dcf30c5216534ab9410f6234569350ca214958d515651c8f84099e26a5b4911ce648a98ab23e29c6a8a98db314a533218631a8f8b927650ca397f26e354648b31e639c6d8b68ab1aa5e4618b69925d4438c51e6678718b929ca3))
(br 60
(k 8 25 0xc30c327c958619661a45696f2c61fc4689533cf30a92244287d0b53142ccc90ac98a42c6795336c314971ce152528418b314e488859632fc3145f8e74dc19e4f9aa66423c18653ac23546288910723e6792b061a725f8b30cf39c47d3728c1865b4a392528c354912c62949b8694f416a5888d3325d49e93532a2143487d12e2b42fca92fe4ac5085a9aa26c629c621627258c4fa7a0fe438db28e33c3529e86194a2fc691522dad083a8db32429ca30a1192ca8a3ab2216448679062c63e8a386b12542c9b0b50db2b4e309b22e14aa399516a33c3e883314c7)
(br 51
(k 8 26 0x3cc5685f25e26ca723e38c5f8e70c31921125899e718870ee4ac2f8bf13e11e61861ac21c68f8538fa25e508651723144a88393629447cf30e339c15a678c92cc33cd561c9b8629371c6354db0629ce11e678db20e2fc4ad4f1475042e4309c62b642cbc96b2de294568e71392cc26d4f102136628b926651c33c56a2e4ac6486da6e2c2798244cf355870ab09138c3b8a1102314598b913e41c4d8d51e651c21c4fa9e19e7391758c0f6798911c628c568c90d62543e8b126e2fc6d86d98a539520b933c7382e447a4a19e798955d4958c520e5f453ce30ab1c62854113e2826a85c8cf4cc33c12533ca7972354958c917eba9070de5b4a091f1c62987994e0b92664ac8f90728235453aea5286a8e336c29c73a2e16d28423cb90a72b4164a50a7324588be92e39c2b45899e26c314d530cbb)
(br 99
(k 8 24 0x2da1254f4494892e47f17642c8b83107b1648f8c316615a2987d0599761fc5d09f1761c94a14a508204a517214a8b8a11861f4678e217215a1e89a0831561e88932a33c4687b1d45e43aa0a09b2241884f9721c4a68cf142628558350b239c828c526e41c5984494238c6d8cf18626c26c5c8cf1024385f89614a3a87d184234308558fe6a82e8a08c24d43287d1aa0c23a85fa1631a5687320e4dc679922da1743d92f1c639ca387318a2e43e87f19e29c1f45cca70a547c859050a24f85395a0f62b46f15b45c1849299219e3248b9aa54885829a3e27a8b86110b26c42cb50de1f415ab1ab60a53145a91f51c42ca386f22e184ba99217ea0845cad0972d4cf09e89f47c6d89b20e618a38db38c55)
(k 8 31 0x10730c6486197e39c11e5899e21633c870c92843145984ec9710e42c5189115623e9c99e146ad92b14739c4d8679c61c66d9370e319e83842d2545c1124897e5a88505386f1661ec79961192414245530e32e438cab0a721451c7d1360fa2fcc50bf2942ccd550cbf9672b24e49793b29a51c3b8b31aa186a79232e656c9586aa0e19ea0847ccf54c4d8254bf16225e2b44d93b494e31070de27c448a118a26c528e32141aa8f9e62e658453d2324a41c3297f316564be8832b61725bd1f25e38c5f94e5d8a785c8e32ec3f8cf39c56c53ccf45d6311e25c43)))))))
(br 131
(br 143
(k 8 28 0x1fd6933c719872de2448297d1795650b10b5ec31cc52e619b19e5d8e33165ecdba8618633d390b589115a5e4c39252ce4fd9b2ba57cc695616350c5d96b2be2dcc6ab627a38d4b14354c38ce513d2a69a8458ab2bc2ac1762ad4329e54c7193933c629192e652c27455ad6272c193d0cf4d438ce50fa2b25b8a54cc2866190b26a38cd513d15638cab9732b64d47293926624441afe2b22ba50ca598e354438b729a54cc905aa162ec518af1ca4e4bf1ee0b6a9a5a49f9564e52b)
(br 87
(k 8 32 0xb9ade20c9d1414a4378619622345286b11619e4f98b0ef29a5dc9eac212aa99370832e4978619562dd3317e282534a78b510e4bc4f8b731e7b8275233544e49e8bb5fc1d4254565232fe56cb194d3024fcef19e19cc517305da664195355c156ad9ab29e2b4b58a731c31c5d9ca27263c639ab26c1624587299e63c564678ef15315b30d8115220c9f862b1e5589c922234604c78adafab182b255858a6a5f5390c327e458bdb1e58c5489111ab9855afe0c32fa4d49bab64fc9e98f282234b395a07d2845596e05a104349630c62a448c9111a2825b97618f3158b0a795d1522b411d8f24a60c5399e48c5d9362662d49b93f26a5c8a68439762dc629aa1ca4e4b68b915a24463cbb4bc30c568a70de2144487524a22c62855d5b33c284a69ca234c586b31ce30c32822ec2ecad8b71564bca9a661333bc5ba7a28c6795713631c379920bb504538b52c24cc7789f1724dc9e8ce94d2fc9f95713330d2b)
(br 80
(br 185
(k 6 23 0x10b504b093926e4fca795b31ca99431622ea998538f620c519691c613e2467189c8e33bcc39750c732448d630c742cc6871aa62869f98610b5755f0c7354958324b914618a2e4bb3dc2ec7b8619c657c91)
(k 8 25 0x3157d50d290fa2a45597f1292eca09371aa3244881f4458b926a154ae8b787f58cbfa52314c712313950c4894126a7784d4c319cba85d9ca192314a98b725213e6a826cdb1f4488ab1727b92515b4ac4acafa962ce584a999b2c6634628b3afa2829295f10e2e46a8a098661453d4d0bca829492b2b685856d4d2c22b6a194f14648cbb90b26e52ca98d51569981d4b5161272a68a79ca272488b12f229ac285d8e52c6535751612ce36d3509c9352fe2e472937274548a729628c870db354e310b2521b65a93d2862b4478a910b3540f25398616a488a719219c4390b30ca58950fe2442b4730f61aa458a91563149d10b2e4106859760fa5886d9de216958ada661864e49197f1ca29c5d8ab0fe718858538429ca2b45892513a2d4548c50de6d93311e3bc7188722557))
(k 7 21 0x3f8628e66d89719d30c4a55310614ab388f10b2e41bc5c8e510e27c4193d11e5584e4c338c36cef0db21695877a662660a566c36c891992e4548cf0e619e4397613e3c86d8cf0ad6647793305131d3907d0c314a2e43e8ab12e205992462a4c919e30cc5a16254b093926e27a36d432a646453d5b04198699820ccf26e7184f8bb1fc4ccef58c42d2b14327a4cca68c51c62e4e521419e5d9a108e3423e8891622744786d9de50c64864956488bf))))
(br 133
(br 123
(k 5 13 0x2825ca9e5bcad8f316636cbe9292a60fe4cc5593f2a62faa094f1665352b0db354678bf)
(br 143
(k 8 27 0x38c5345f827c728d2654cf4f458cb50e357433caf95a56c1634a49a99933c29a7196e62cb78b51aaa78b48e554c54d5913d0831a4bb04593a648a982fcac8a5946618ab0ceb18be9ca19e458c94fc2ea5f4719531635648299e2fa9a89a8c22faae82ed0532454cbea4a16b4fcb50e3394b992216ebf85f88f0ea25c638911f45d4a688b186a389f93d0fa22c6a8a930e2cca98a34ac33c2a638c6a95b17267ac629cdd99b0a32ec29cc91ca4acb99a72fe51d3b14a1c6b3ab24d4b5929041b06194b716b16a4f89daba62cbf9790b554c33d250b94acab85ca7a19e4f4bb0cf27a5389593f1765589eabe13e4ed730e351c29ca38b727a6484fcc312b27c7d16f2be2dc9498b2942be6199b26a5cc9f8a6afa61c3e95d1522e651cb5354f3)
(k 8 29 0x1810fe958792b63140a3a9e1fc6f31e1e4558d527a958e51922e4ad96e27a2f92f27e584db2fa5e4c59732ce254349531562445c86792b15a17cbf8ab0fe354a38912ba71833c5049593a2ed3d1ca4ccb99052fa51c9194e19e4acf312b57c5a96f25eab8798958a78bb29d5719e4f8b9a2e0c338c29cf323c2de9595b1c64d87193f13e2944d97f1b663853d472825cc9fb3a0c31c62e4648a114a0e329c588a317279ace1dc5d92b33a3146388b15f56c3e8b32fe5bc9793f029ccf336284a397f1529e8c927c5a9172b29d8a589d8aba962c65387f0de61cb7947157504be8b738c2155f0e336c2dd7f0a72944f85385645999e54cb79634ec628c759c5bcafa5618b29cbf92f2de2ac488b911e2cc9d96722e50862d3b16619ead8b513e1dcbf94717609f4ecf316e4ac6d93619e5045385394238d4f14128e45c5b95b13e53c63ae6928bf)))
(br 130
(br 119
(br 143
(k 8 23 0x25699983156589b52ae56cce97930a23cae8d5122a194b30c30c2ec619924fca594315958cbf8ad16f274da8619aa2d695a7613e4ac62c5c9767383255918a2bc5193f05ed735644496330a28c5695727eb7a4a1251869da6a15a17d2b54333c9b8a1a5251c5bc2c4d097261c5b4cf1564fc534c2a6628ebc833c57ab29293705c94e33cd503d8b311227e55943324419330e64dc4f9791ce3e8a32522865cc959670af574b69352ae684518612f22c494986798419472c62bc8c8ad0e621cc7)
(br 115
(k 6 22 0x5797633c9d0ee2048c8479e626ca59596643b9733165a49f93515e28c4d8678c316645cb993f26a5656f2325c86da765b436c8c94329e30d610c329e4cd291292ac4cc53ccf4dc09d30d4d2c25052b1471b65f8c7)
(k 8 25 0xa69392d2584ac85098a28c1912c2c096d31650c40a9a2ad2b1222aea384e92e2b67b8949661423143b973172548528ab0f358494891172143284c306da8e958494f31b64a44309c95d55c8b973266ad8428c34644acf72ec5ccab8a31522ccd50c31356052317e5754d2da56447925166246a79672ae5e49a93f22e504628bb18617b5bc9a93929a5f451d2b2ba2565c8a3a321aa479414cc24699a6e2825586d8c34a4af14f31c2dea18b922e0d236d250c520c4a92f09297636cf31363544acab16359c50c6d88f34664cc18d510e5cc4dab628e355191434dc2bd230bb5042de64a662d21432ea272d595d56c9a98324a27cbb37a4fc579863165844b94b142494559372cc638a39392d294a7629a244cf)))
(br 139
(k 4 9 0xf739c61a663246a8b729631c5f923)
(br 99
(k 5 16 0x5ccb69292724bcbf9572825853b16653c2ec9b0fe33c478bf)
(br 145
(k 4 10 0x998bf2bc798b74dc3dd472b630ca7929)
(br 95
(k 5 20 0x2ed8d16627cd087d23e494af8db4ac39d4714e55cae8c32f24a46789584ea3e36c6a92926ea195b)
(br 121
(br 148
(k 4 12 0x2e6b7ad26a4a589b2da614a18892725046d961)
(br 143
(k 8 27 0x3249a9331eea9861ade1865347b8f629abe85796b66c4498b11e6488914e32230d4d09d21c5288d16214e7b85c9ce14e399850c32baa18ad08f2662aeaf8ca5d82b56f27c2cc50ca72ba20c56af62760a33dc9a87515254c508b124a2743f9764086184fae62a4578bca666a42ed8515a558578ab4fc266a696e2f6574c393529a5a43ea8e1535ad3704e91910661c53845ad62c54336a232c88af3524fc254beaf20b95e53513f5b42e53716d62c50cba96d18653458b0a15323c538532c64d49baba678604649b131a205910fe2a47b96d162224c58b74ac50c9f84f9860c34643dc4895f4ac3ba9a51c274cf0c20eeae84a8c3684d5)
(k 7 22 0x2a5432f652c568b71562ec3e864ace1dcbf833d3755c9d814e5da326a87b94336c18b3dd6b2f62acbf8bb12550ca694b1b63549d96629c5999257ca196f30a5b4b493729654c3253932a22c9f92513e39ca0a560a6a5650d3311e2ec9d89b2da584599861662ed73)))
(br 103
(k 6 19 0x30c5996327221ccb96123e73a862723dd4f15a26c36caf29e738b12862dc438b90d623c569352da584ab8c94dc4949ba9629cb395b)
(br 140
(k 7 28 0x1331ee50442a8654c4b9a9061a3e57c9796f1465059b31a23e9d8619ca2b4b088fa8e53c5ccaf16e26c479670e74dc54cc92ae14d39c18a534e715eb096f14647c39cb92fa30a53cc32ae4cc6496d4ac4fca7296176ad8d5)
(k 8 27 0x2de9589f585634dc27d2533e4a4a993f2be4bd3b12f5cc504959672e66a89290a0773147d0bb2b40bb54cb997f4ac649a70fa4bc519372bc2ec9b09b4cc5886d8959425b89792b2824a4a993320c6742666485298a4d494942494bc94353c478959532665984ed2b30e5e49487d2be4fc999472a653c9b97214324a654cd98f2fa57cac9764d4949372a661cbc87d29e4cc59a3e2a656450c4e422c52d1f2ed331b60b7534b6a5626e4ad413144882ec72a3e11cd499d11f614928ab2de4e4bc82ad331dc9f8af30c3dc9296f2962dc2cd372f22a68fa9e1764dc4ed2516eb086191e2762ec9b0494b92ec4ad612de2c447a8e13630d2911f28ce706da5617cc19790bf98a4bc5b8ab20c58895ac25b4a79372de4a557)))))))))
(br 140
(br 115
(br 98
(k 8 23 0x54c2ba5d9c61ee2ed2329a33c5751f0e330c7287193b1862dca99231766054714d186186ba97213a395330ea5356324662cb587b11e3244f8a9a9e394c297f17e1569b93f1734eca395e32a45c2ec729412be5acae8af30c2e5331b66f4bca7a17630cc09411664dc504e30b90aa99a56087504ab9692c24bcac87d2be0ea9985fa2e23c1d4c30db5fc5bd3b1592768f8ae95f51c18e598db12a2749d82a23e2fc619531b65fc479372ac4cd2b294156a185b9c62ccc68c905b9c62cd3308527a38c5d98626650ca50e327653ca3afe2c25a4448f22be3dca3a5615e2cca18c927a564478db1865885d4a527525)
(br 114
(k 7 15 0x48c2ed3d2c23cc3ccac93d51c2ccdb05ccb33253307b9662dc638ab23c29e5993f17e6184789d05f2ac3596d17e1e69b99e30c5f8bea8e5bd4331611eb698d32a684598756741667b8fa19e266618b718e36c274bb2c2bc91f)
(br 146
(k 7 25 0x2869996915628e7193727e4f48b8478a3a869d8c593e1c63e89d96629ea08a7b1a07d51c6d93f14723d6104ea863dc588bf192bf82759b29e1d4ca96f15e4dc528b31b64cd5328e618c92fa2e430d5313b26cb589f16e5fc9b8ab1765a438d8b2be2cc51c9baba19ea18678e350422430d332947b8afa7a7987195719251d2b)
(br 88
(k 7 22 0x2ea2fc6d94a2bae889da7a6f4d494d179134b485dada14a2a84893b1c65348f84197651c9e97d30c4ac2742444e94aba91f26e4f4a394304a2562cc18947286244552d22c22682a12b6e4ab91f342714b496d13a574450a91f42fc584c36143cc9596e1e621c8b95d23e1f4b696917e684b90c32545ac558af12a2eca398517267959)
(k 8 23 0x2cca5186504a985d8c947c5489e9b623c9b8bf0294b308b23c3e91f3244d8ab1172fc5c8295410fa7248f9a527e634b49334ac294b715353448c9512b614f704597630c6491f51c14129e5e4a52ec918db27e2bcc70b718e2e4e30a698623cb086195e30ca529a0c3564950c35a447cab0bf11eb08bfaf21769e86198f0815f4469c6ba85d8a698651c9991f16d4f5d50529860c32c23a9a929a14a64838cc323c5351f5d5b50ab048ab226c9e9610d6618529921c62ecb322c30cb717d14a228649720c92ecc706494a254650579862ecb497d2666044f90a1863e93a18d27450c9996f27a7984ed4d2824fcef17e3246354f18e4dc63ce313e186a383595e2a62559534a2e4cf)))))
(br 143
(k 8 30 0x29c5a8bf16e1aa0b760c9d9c62944ed5919956c38d4713b5aca987195b5f4c31873dc565790ba8c95645653b4cc4cc5b899aa656ca6aba276394538af2a61c69999e28e30c5a8e51564ac9993b18e3244f8a72d629543071a9a69cb798b2f65cc3166d53b2f658d751756846556d63cc19773163dcb79632ce5ccbd8ab54cbc861cc35f40b92c4ac9a12f2a196d5ac5f4a98ab1522d457a561aa528beaae29a648b71692f6a3838c50d5333d5d05ec91186ac93b14a2dcab8ac9562fa648acad62a65c9b52565fccc98b2de2fa6aa662d6575371570832d6a68a6b2a324bc95d2669e8e53cc5ac5597b30e1f4649a714a5f4c597316a5649d95d26e2b29989baa656c9594b18a2fc638e557c4cd4f)
(br 87
(br 119
(k 7 27 0x61a764e8419e699859ad64fca68244588b693a214419929e8588c92ec2ec6b0d524a5bc64b3a62c1224eaf20b114c9b0a391e2ec9e9162e6518b78fa27a5585d9b64dc29a6a9752e428e4f4ab94d3cc2a8a526e614518950d62e42ac7d2242ec1f4ab3dc14730c5ca665a87b97e2c248cc707d4ac51c9295d11662cbe89b0832ac9594d11a16a6d84a89d2ec51cbf24631ce3)
(k 8 32 0x12359c504e33dc5888714155c3cd5f13e2e45b85d8b717218c5287b2d627cab8f34cc16a7195d5e491192614b698d37e5ac6295f17e1e49e9865a4b08314f71e697871a9a091aea2b4c597f4cc4d88711a2e44f96b14a5a4b694d1922e69ea761762fcdb1530b738d371534fc2f67999d2ba504b488915226ccd98b172234a688717e36c5295f19217e7ba8e266a78a982ad531e6494b49ee534a3a5613d5cc29d3b2ae53c9f94715a324958a9abead82e4648c30c94f4a38529667993717e1ac6d87d2b6314a79aa17b026c4bab255caf8832822b456533096b3a7622cc58c916e51c1bcdb0b35acf317653c55859a6e1ac6295b33c3cc2ed3327e51c3cd7316e53c9d8cf45c30cc7))
(br 123
(k 0 0 0x0)
(br 99
(k 4 9 0x7199ea6a7a176718c90fa316a39793bc7289f)
(br 95
(k 2 1 0x1175fd23)
(br 98
(k 1 0 0xe3)
(br 91
(k 3 5 0xe35e4852b623c678d5)
(br 145
(k 5 11 0x38c9e9aa6a96d3bc3bcc91ca1aa8b8a34ec429470f35f438d5d)
(br 119
(k 8 23 0x5d8b91522ce2822b4b393a9d98727e6187f0bb186458d22c42b221cb795b1c6b38b39721865d84d9165cc5b06a8cf1769d8872cc33c5db164ac2ecdb1251661045c8a515211e33c5d8d26046a99219e2149e96d12a29433c6909d30c9b8b92fa5749105d9922ea6793f1b64ac970649763b84ccc31f4584244618e333c6d93f2fe4ace493729e1dc6a9b516f53433c999810b35855b1330ee36cb118b33a2e4c3969282355470f313e2144ccd52562ec44ae6162ae96a10abc8a3)
(k 7 27 0x5bc648a1a8e6349b86b13716c588ba96605b3cc79079a864593f069394558b79472ec54cc30b0ace9999e2142743cd670fa23c598912ba4944492b0e30d2ac9432d24fc4f8a5146354a3ade1e6a684b8349c636c548a3116394b189f4f43ccb30c320caf86a8e35cc3cca69631ca5fc4f97327e5b4af8b3584958ab0cf4dd3b0b62c4a72f2152274588db2fe2aeaf92f29a52cc59792a64aca38e327e5bca78b511e3b95b)))))))))))
(br 173
(k 5 20 0x19e50c325236b4ab9693122ecb18b9a9e284be8a1a524bc5cd332b253458c9ea96778a1a4a246728c7)
(k 8 22 0xb31862ecb6861afa2ac5f5291293547b8246619ce1864cc9d94d29627cb30c315eb3947073986728598f33dc2cd7f1430692bc4ed7f2ec65cbb59c2ecb30a72aca594727e1424787b9365fc548c52766a8538f72dc176214c30c32bc0d26a9921fc55c9d95628ebc8619472d652cc530e05595e3cccc99251c3b94b2f22f64ecc348c4cc9da861365e44493913e25c578a90bb0fe628b314b61c1fcab12a739de9e839d3b31e55c5b9471220b94ec9995908939c488aba8261c39d4b0ab26cef0b529ca98af33c584ae8aeae61fc5b99930e2c2a38a19472e42766198a166af851cef0fe57c9f89b52c4f462b1604e94b30cef30e664538a59222bccf1435f457c6797d27e52cb098b2d6315790cf3dca9a4a0a597648d3d31c48c1aa919294f4b598b2c22dc928c719e54c7ba9e0a796b15e918ef16655d3d2c65f46395319e494bf)))))))
(br 157
(br 97
(br 119
(br 99
(k 5 14 0x5ac9d2eca597116a58d1f19e19c929572864f4a3939)
(k 8 27 0x5bcbb05b56c64d1f45c45c489352ac58c8c9aa0c55bc6a9722326985d96129e99847c5a48f9762c29984ea961615d5bd0bb4b451d4f07b26669a2e26d8b16d5441415d5192de9185dad62ea6f4969ab23c55824cc91cc5bd9318a204ab94b1612e223c23c96b1a24cbb08b0c92bc2e89528e48c4091f19e314ae9aa1765c8b39a68b9632d69e88f9472f65dcab8670bb58ce30e75bcb9a7a314a095916a204ce8ab3162e68f8b099e15646462a9622eb189e9a623e4596b1c64cd25056567282544ad8b3a8e4b49e87d23e99969166798584bb272214d589115a5ccbd89e9aa1763399f16a33c8fa8634a9f8c08a391f2ed2b2520bb87b47c5dd2b0774cc255672ae2567395111f2acaf1332e422c6108b56c1aa57a2e29ea588b95b15a55ca79672564fc928752da184a69412c22c51928616329a8f9571432c68b86730612694894af6544a588c8e34cc1ce8f8ab8ee799761291729591734d05))
(br 115
(k 8 32 0x3942a62cd170b92ec4d8b59e69e820c79a7a998a7abe18e59d4713d29e51d6114746c156929392c63cc2c54732c176a7a861471bc678c724a4cce31611614cc639435cc59cb497329e3cc67a7e24a828a1aa24a425c59c9d18e5cc2542897626a46cab0e36743144eab2236236204bb14c5ac8d8a53945b4a8ae20baa385d83ba369283d85345c6585da8620a4d45da9e17652d3d0b8a9e9c84cd170b622c5d87714664a3e29e40c45d610de52c658a31224e4ac963252544ab93f28e46d230c58c540c2cd3d13d2bcc39632a638c9491f27e958604f32be99ab261c7298d2e65a4b692d282534c19510914fcc98db11f324a18c711f58c495471852be2c2a38cb2862d29688fada50438ca1864a3ea8a36326a78b18c519e8b85791f4ac6049fa4623e4cd3d031d511a7564b58971434f51f14e2ce5797b28e14ea789b14d4ac38d232ec0b94ad5119258c538c709b2ec53c5da6651c8d95340d19)
(br 109
(k 3 2 0x40ccea3653ce3)
(br 139
(k 7 27 0x2ccac94e2ec929a715d2bc3b8b512e2b25588593d58429d4726614e244d09592c6324a38b5172ad8b094f465030a79470d658c9c8c940cd509e91923c9b2a609b53c678b331c14753c5396131654cab96340cc38ab296c98ac90631624a31d0b34c17634d4f28e31c57a361024f54309723633ccb2e64fc33d1f)
(br 145
(k 4 7 0x2bca7a8e719352be4a459905)
(br 130
(k 7 22 0x4d56d2e49127c188b10e624cc185ace531c50d4f0f32b253c7b09a8912bc728a31741ca7199604b95e718a35dc12a58959172274a194a17631c65a162ce4ccc38a11062ac6a8970ee464544a1a3653c9f8c729c196b78bb23653c558c713a6485bcaf1e695a3e34cab903)
(br 149
(k 3 3 0x4fc9742c5d8a3)
(br 143
(k 8 24 0x23631d1b58ce32d664cad863a7ab48274bb3022ac5896b11e8c8479161195b4af11b0bb38c9114e2d25188c8c294e69c61d512a656438d251812d425ca396730e6795b2862529e9e607b1766dcac9c657c6499323229d4f0bb15f34e8592529e4f8c985795f46ccb0d29c654c528c92c651c9a95b14e49479a7e0ee1514f5194cc69438cbb11664c5189714e1766a95327eb99390cb18e18eb98a75bc2d64e4ae92538c63993063ada2a2d08a51928d9331161ec51a9609f0a131ce313f5ac394932ee58c528c0a8e22c998af0b6ac6574a38a51562445354b2a68d8a71924e583)
(k 8 32 0x1251665b4ad96332669c5187d14229c58469c3b30e9e85335e19eaf93513d314a59250fa24a59a9e66cb19391921664f85c54f55d03061d030bb23ccf15669ca5872aae1ec51881a362bd8b0d609f40c9b15950c5848325229e2969282e4628951622d4584772962b42da3613ca98b310627ccf11b5b433d671671cc5753d11b58c51caf2722ec5595b38c51c3b9392a628c4f8b311656caf93d2ce58ccb04f48f28e29ce796b40c5d95714634c52d0b28299869ae61614953f0b3a8e1ac5994316740cf3)))))))))
(br 87
(br 129
(br 149
(k 5 13 0xe320a1ce38d752720e35854d25a22c9e9252727393731e48c498a514e5047996a5bcad8d3)
(br 140
(k 7 24 0xb35ac698ad18e58ca383251769ca995f1bb4dc458ab14128c16a63a3614731d7f063a2e29c9b06294e26cb10b34cc504679c614e5d86391e16a33cdb1e615232429cc51465fcc588b1474dc13a6293654c5451b15638c62cdb0b3282324c70a723ce7)
(k 8 22 0xab45cc716624451ccf13d3544dc5305199e569390e732445c45d4734c5acd38a72ec45c73a8211e2ba8d8932d62e48b8bb1563548b06399d19e539b60c729ea39171921922c4298a312662c4f8d51a66d9412da2cc7d0b11ce5a8a7a661ce79814746cc74dc6796b05a98e539412e22ac59c8311e4cc4f4912722ec6a9c629e16235427cc511e504c58ad5452f0678b318a57c9ba7a166a78459333543e9412b22449a8b506722e2b43e88b2822445a93329445cbb1624e4648f356c53c8b8e70961bc9a8a50b499e58462a7a54c4f53320a18d2c654ccf156294c58a111e3cd2d0414b929c599632a645c8d8ab3244bcdb0e30cf192a798e18b2cd5f0e305c99e21c4e8a311e69c798a52ccb3ab618e25e698c94dd25)))
(br 130
(br 143
(k 7 22 0x279332ec5accb09a9963144994738a2ecc19c61969299251c4e8c530e3543b92f1262e4518ab2361e65ccb58d515a32cbb2323d8568e5192a78648b7ad6958354bb24a2b49588d2ea5b45487d29e574719221525088f13a1e4448a31522b4c90cb4a461cb90d54bc4992b162314a793f26e53813ce331c29a5d95945c1765bd6b2ba1aa8b96d159494398831562541ecc516d38c2ec8b2522ba9b8a6a5631cef)
(k 8 35 0x29e2de58c64a5636c5d862a820e65754f17b14cb793912259cabaa60ad096354cb11e7183994e196419630c93bc4f84b9262ba5183255d2ac1c695972196564528a712636c6a8e52ba4e448a822825d80a936d3728e2ecc948cf70e34fc53429d672c257ca98b33cc4acd30719592ba22c59929314e70519922ba658b346c1233dc778a31ca51d371062b46586594e09c628b31a61372da5843588312662c478d22149c95d38cc715d19219229c69a5697829a6645c2ae9586927e574a789c9411521a45695d38c478a31574dca995926645c20c3dca12d21b63c85596261cb786717654c4f9961de7989111734c38cb30e30f739c4991711a214488ad26a1a4799721566384acf74bc45cc9494224778e725e3cce08e3266644698c5176a88a38e32361c6738c70aca6691871ada1de36c649872d632caca9a28e958a38e745d19))
(br 140
(k 8 27 0x19238d2f17662cb095133caf892ab646c458b396a29a6a8a091b5cc2be67a9e0b199299a4616f29e7398a1c636cd31234f419e8d87398a48d471230c538d3f11b25e4949ea6e2366585a89290a2a4a798e1661766787d0bb29c4f57313e394b188b1362c4639371568b873a560a698b1c679ad66049f8b6ade1e62de6a8b92d4b484fcdb92e2a45d8a733c99817238cf32ecb7a7a3146394f22e8f81e66aa3e53c1926a91b2a22ea8fa660eab089b26e0d514a7993a2d6a382a9622545652511f2ac1e4b514724a48c9b96129e504ada5623e6384f56b11e1f44194128e31ce31331332365383e9225b4959373162ac398e336c4f499a2e34c23c29c5a4b346c23d1712a34c5592b14d47c718b92ecef)
(br 149
(k 0 0 0x0)
(br 151
(k 5 17 0x31cc947c5888b99e314949332fe53c5d83553738c46d671a6564324e72b61ee92939)
(br 143
(k 6 25 0x71aba26ea8879abe644a988d9ee15f574a8ada2a6929331474fc9c95929a56c32c71a9e17658c5a8911773cd4d0de30aafa36236b699d14d4fc2ed531534942ed3315a28ca78b89c61de38cc72b251cadae61969e987)
(br 99
(k 6 22 0x38d572827b8a34dc51d7118a8d88d9a62cc51ce70c51666793f0e309c324ef14f544948731711569e892ade4e4c395b)
(br 155
(k 7 25 0x1623dc558a314a45c929592da504c919e0fa7182751b19e5a9670cf2543dcb187d22e254b388f2fe3944f94732ca9846c71ade25c729831de5992918a34c0f736ca789b2d624c519672aeae8b92b25044a96d1a6314599291c632d2330e1669e95b)
(k 8 34 0xab0f70cb272395732c68b80a11cd752c2528d513a5b43e8b5172a984f4559ee9995909e8bb3dc8f11b33c2ecb326a24cbf85591705da665989b2b22b4589353bc27a77a4624a3bcc38ad19e24c355232a658d5b2a20691615c4b993525a534bf9532829989314f314378871960cb53c5088f35e584b59571ce4cc5ccc53dc354a716248c4e814a999667785d9721de498779369e91b45c56d9d0b961c0629e8c52465588d8b333c3dc99aa2648a30b8853125324ef1332442956f2c65fc6755126a3545a8c29ce5b4558a799633cdb0bb4a42444942997639ce30284588b92ce9293d2ecd31e62be39c7185d9de3549ea8e0e30afa6677947494a89392b65b53f)))))))))
(br 77
(br 139
(br 153
(k 5 23 0x294bb33a62c4f895152166679050fa2d46a8e5142314a98ab0cb42c33cf72e636a32ca99a64fc9791b)
(k 8 24 0x18e1a62c432c6930e56c2d2a18cb33c60d6f0d32aca089f3dc42d5316b58c5994b15b40c58431d6f28e56c6a8d35cc548699762866788f25a504c385054319e858ab246156b79ee246a5a5a50c568b912224cad9731561ecc388f1a652d5316f2b6598314659ce25ca188b11e3545598718e51cadafe04f2de52c7386f18aa79a124618e4785995a51cada069e851c6495d4f4e78b315a394b19432b65ac378cf1969b8a999633cbf9372c62cca5a4a39ca185ccc096326e52d2516f39c5995d50453d851255843dd4712a18e8196d29a34d1b141049a4a678b32ba5b4a69391aa54c699034bc28eb98c917252cb19531a69f820ab09632a662c585371922acb38b32de39d031471bcb58a199e32c51d5b25e4fd190631665ec538b51563dc9b8d512e15c398c594734c0ae5996714234d1b1061f4ef))
(br 129
(k 8 34 0xa398a18a19cbb18e46c6995d17224c31ca920a1e4d89952ba3245589510e0674dcc69af32ec3a8e53cc985336c5686b0b91525fd613162c44589127c3146f0c72ec27d2b1e653827c3e98e7184f8a50d62ec50c518b35745089e18e27c8f0bb13718e4f8d327220c488ad2323cc958a32d427258cc7176a084dcc713d27c58939306324278910de4ac798d349414aa3ab618e282929971a660c2b5372ce1bc418912723cc4b8a51924ac58a5e2ba38cc191b29a544a596d16613ea3a162166a933)
(br 133
(k 7 24 0x50cb1987116678a71263cc419330fa2845a92b0c51624a54f11e4b4c394116a3068d8f31632ac94855a7a24a3145699e658565431e65c8c398e1764f85289f29c4ac4f5433544b4ae9592b6978b08cf4ccf713352c46ca394338c2669796633a3153f)
(br 158
(k 4 8 0x6393328c5d9ce29ea194d2a6494a38cf)
(br 141
(k 8 26 0x9b99e32c8c96216222c489ce28639c519722a251c53afe54c418658b94fc51c4896a1ce5d86787ba8229c5a98e1ee9185c49b9252c56706f18a3dca506f24a28e7b9192e654c91a9e0cb16a7b86798e54c9f91918a2ec930cf2cc3dc9b95616639c5da5e28631cd513708f1aaa393f1765ccb39e616719e20cc7892a7e13c458c751c39d511562a29794f16664867a661622cc628a12ce19c418bb34c1cea89371632ba31d250bb22c33d4f08f1b45388c8d51f438c8314f3dc34c9294232e998718799a63dd670c74a4ef)
(k 8 27 0x48c7793f1c636c6988ca8232c518658b0a9e7b871891a3263848d1961c51d5d196394b197f25e828ef2f65bc4b8d51722cc488b12563245194b1a619279a6e17651ca68cb25e2c43bcdb2d4172a78e515a25c518ab2de2d45d8b3a5e3cca98cb2c29989994f14e25e2393718e1ac458e528e6786595b0f71969b851d376744bce32a65bc6787b8a3867961564c89352724fcae92d3cc23ce32a6285331332cd2512b14632c6992315d4bca589592f4e43dcbb2fe2464795125225e998c914f464c50c525e35439c9f1922cc53cdb2b263cbf8ab2a656ca888f1254649183dd2f232394a394f27225c519c65743dd3716a31d43))))))
(br 82
(br 119
(br 130
(k 7 24 0x53ab65c9928b892a564d4a88f712a174428649562b4a097623c5052909498a9785d9224fc24ab091911623c599b608b325370b348c1cc2ad250de5849b94f2c61f4a394112f464c711f1724bc9589f26e4a49f9e625e2ec56c2c52f50c4a8a19021f44785ca32494244ab18e2ccd3)
(k 8 27 0x4cc6d8f316f1925b4a8ade4f48fa3253c5086f2824bc5a88109d314bb27e12d2eca398e3dc27c1a463a326987b8bb50c2ea214508812ec51c9e9a6176ae88b91e4fc34cab2a20a12ec998ad10a23cad9ee22e5a859d753cc314799aa2ea6d8c75849a88b8db0fa2c45092f1a623c9f8ad1ee27a559430bb3145a91f18e928464d323e9b9290ab10a2c43b845ca92cc5082cd1f2ae5b4538770ba4649194f282314c712239c5c8b50ab2fe1a42c2b9ae26a4508a18c74942e292b2e0c55cd8d11759c4b4a896f282648a796614f2c2929410932cd332961261acb3a3224a9a85754312e5c4b48b8871194b396b0e752c31da932e2b43b8c52664651f2ec0db53c0deb8a8652c53d4111f6945ccc52664d4bb4a42eca891f3cc0a72ec59c6f22ea78b516214c5588711e31c629353065fc2ed252325447993734c53c7b9290c747cd546c25d2b))
(br 115
(br 101
(k 8 33 0x650b6b0e20c9a9125a49c9591664f4a7a3e5ac4f5532822324f5332c21712c225c22cbb25a314a0a3631ca789f2724f5251194dc7992b0b7a7a5b455d410fa29cac9672d64dc9593925a4d4ae8b548c2668f88f24a4e49593d18a55863b3ea996b29617c3387716a10c299231662e2628650aa5cc4f4c912e244998a709116a478b7ac25fc2668fa721629f853cb78833429e8ba95252cac8b7aba4cc394a08b3634538b51623149289125a17cc393f11e4083393310a1e45398712225c31ce527e20c8f8b327c47cab0a94dc8da2e0bb46c505192fe55cc38f32ce18a549171ee53c9c89f2c223e958a38f74dc47ca89613942ec6298e2c22c2da8d22ad05)
(k 8 37 0x15653c53ca09250a654c978a92cc4a8832ec9c9470bb13ec584192e2a644892a560c44cc7905c93a204a707328454c8b05da66b088192b0b31768ca4623c9f82cd6f36c40ca891f1569b98a12f2de61cae9172664948f8b929e8292310a7b82065998a4649b8a71725889192239415630a5d88b0ab2748c8db2fe6292d26a504b09672e22447293f0de23c9ba363cc2cc47ca98a13165bc2988c92e2a6a789f15322c19c772c23cc3cc8d88f8a6538a18e626647cb32465d8db08daa24cd030b34dc28e25d192363148f08f9062365393711e3ccf708f976959922364cc919411162668193f20a1f4559460a3aba156a19192b2544c193927a8f94f0de33662ca996131a28cbf99329657cb18ab30e5acae87d24a4dc3a93925e324b3043a3e1ec3986b2723943e86f27e584b989713e2ac449372363dd1711b23c29e5d8a125e1148b87d11227c9b8c928e81847835873314db31c2065448b97629cb5))
(br 149
(k 6 27 0x798cd8828ad2556129c828c55042ed5b53cb9865b0e5c4196a79534e4314b894635456c495412ac42d3f0379967989f9b628261c9f05da0a20a94a5e2d2a886594f4dc354a98d34b48f9ee1ee9e8b0a462cc8c903)
(br 123
(br 143
(k 7 22 0x20a2521128da8620a8b88da9e0cc45c6490611b2d55315a0c729c358e65d854d1b16a1f46494618e498a8a6e1127988f07299710e44892b8215ab484b95d5ac224b508953cb8850d5d2a6414559421221f47108918e53d9115b30624c728f32d66d4308b529e4a4b893f6a42acb4a2e4e4cb1052a6998638ab4f441453976b18ad3364a4b893f29e1769a95913e3949c8c90c545c799371224f4998ee0ab2e24d51b1964dcd5)
(k 8 25 0x6997153cb7a862a616928454d170d53154f156584314b3ade6584090b0d20c44292d28229c4e8b915a478628c91722ec2f9460e650cb38a912628cb896319234ca7855976638b094f22e99820c47a865c4519332de4f8b882b4c704187a5051b1752448b8bb272236b899621624cd99052b669817644a361d44e8d21969f8b390b1722ecc591b2ac50c9f0a70a742c518d34bc34c20ccb2de4fc489390cb2ac3492f23c2be8d92d25e4e44f95b17217282a66928638d311e9189783486596f13a9293f12a4bd0b3cc05c4bb17c30e449962c46298f11e2ad1b1a64fc4f95b25e929b603d314c9122494538ad95a479b32be58c61c6386913a1d4488931bc2b4e5057cad18a2a44896336c5f07b254104569251221926d8a118e57cab0db18a97861c629b64f8b09052c450cb51232e432cd506595a2e4f327a34d37))
(br 99
(k 8 29 0x18a15ac59252065bd430de4148c88c925314b081e4b186b2464dca74f4438819252c2464729052724e84f48c96b1422049194e60c9f0a70a74f47b2e6125574a8961232c588d946a386295624a56cbb18713a1e44b92d23658c648bb0e617c55a2e14f51d6714724a6592923e09732c18c47ca31262b5870b652c57cab11f2d4ad83951f0e629c4984729645c890cb1bcb99610379963b88b0a750440c8f42c22e859660894945d9911b66a44796d30653c8c91b22e3949c9732b647c94a5e103103314928752c21bc828ada161169ea8e18a9792927228eb8851d0b2b648c8c94358c27a539372323c8470be13e42c9ca2e2e4598e534c36d3f)
(k 8 31 0x13d27c9491b11f11927a8291b28eb792d142236b989f0ae20c398811a6175464b395b2724d4ae959354949412eca72c217246ca38812a65852524621cab8a991b1aaa78c51561570e532cb08b329647c47d6f2c629ebfa2e0d345c9f2be15d47d8711f2acad89ea0628c3548d88915a1dc5cd631521cc658871065bc4589530e28cf342c15247c7995b2e24e49198729622c6999647851cc52a257c568e52522ac51a6e23e9f8574a893928221c968a124a20cbb2a64dc5694f25228c558c5206978db))))))
(br 103
(br 129
(k 8 24 0x699750c2324ca9532b213e588b509d27a3ccb197b11256c71b0e2b627aa79591956752d2a224a9a96d1ad29e6556111769438cb388f08a63c49b3651c58c2d5471672ea5b4b19615bcd28ba9474b46852f11642cad84f5692368b853aa2a18b488f2ce2d5910b495916a5854f12542c8d9772ce1acab89e9ce5bca895b2da51d5f1251c616a47a960b34cc5a88b1066a84e85bd4324c648892c229ead8adab212e2a5331aa5b4224b515b1ac4cd4714f54471a320a1ac60ba5493e59cad8baa8e0b55d519192274c5)
(br 133
(k 6 18 0x19d15a5a95110a3549e97547c47ca19572dea78c926a2969f8f72c22b28b89ea5a09f31c718f336a2b4b196f18552c5a4298612de22d751715845bc6f2364b42b2a19ee4d52509eabe56533)
(k 8 27 0x2b651c969332ba634589510ef1c656c998e72ba9782d6339c654c799630b54ccaf85a9ce2ccae8a747c2ce9991f08a928a39332a25bd4f25224a9e8a38698548e325c3590258c458bb1662ac3687991a1c4428912526a850c5852511254cbb3dc464c50979e69b9350bb13f23253c9b8b315a23c4586f2ec96844a9a4ccb094f0ad1a4439373bcb50b511629c59a520a69a871a4a24a286c38bd94e53c9685aa3216a9b95f11e4cc45a8e3242d44496d29a12e29c5988911a174a6935266a88a8ac24a4f314326e27e799aa10a14e92b1a2c44d499839844a6a928b51de5aca793a05696a778ab97655819d431621dc6a8b308f3bc558779766984dcef2868b8c585a88f2ecf70a916a1acb18732da45ca78b11ee3bc9b88f14e22c598ab3151b)))
(br 99
(k 8 29 0x1a725e6347b8691ca184bf9572d62ecb08a70a88e725a4f9254649e8538469068b820a8f9c62d4a888927a29c8b92324cad820a4f925315370a19763949f93722e8d88f15a26e0ad2d4738832ba7198d2be17115a23c8c93ea7862aa221c8b862a7a1144286113d1ce46cb1a4a0c538c928ce1ce494bb2ce56d0308ba3e4f44b9230f646447c819ce10a4786f15a1f49b99213e13e47d250de4fc574f714e48ca311b0c94dc8b91617628c5a93712622cad92913a29c8d86f1c659861c40c7b0de2a4399c62b46496111e45c29cf70a19ee25cbf94b2069e87babe1dc47ca30552cc4595b27e8583dc8c8e32528d8b523e2b4a385da0a778d3)
(br 86
(k 0 0 0x0)
(br 105
(k 7 24 0x42d2525e534949512da4d442d2d2ba48c71853cf71e64bc5d87b94f50c3dd674140ce959252aca597f16625c488592b258c8ba0a57420a4acb119c5994b1052eca893326a3cc5a9de1de42d3d058a4a4f49f9231422cca192b57c3bc5591e0933cc354e313a28c4194f2562c4598e524a50c62a322329b88c8d50e350c9b8e5216494a3a3624a4bd03)
(br 129
(k 6 20 0x27c3e9191766297550c468b1166192929370ab38c5449120a4d42c64f96a13e5484f09f28c4384e91e738d5)
(br 69
(k 7 31 0xc957c549432e252ca38f317311b3250522e8f87bab6192a983893e58424cb52661eea788711a2c49e9232561ee8587ba4a20a3cc8f92d27a50c918b524a53ca9a324a4bb26e29e63cbf95b14224c8d9191564dc7789f3549f8a3)
(br 90
(k 7 26 0xb99ee2447286f24a53c73a3e564a393f2b61ce9993724628c8592b10b38c27d1925a3cc0812ae4988fa3227cac92310e23c5c47d0f66a8591ca17648823615d730f350cad92b1064ccb09aaa688d9561229687ba165b4448e75449a8aea5214e28c9d)
(br 106
(k 7 25 0x539472ce584ad9464cca19ee0770f725c9495b13e5a4ac89325a4d4a3ae6614b097623c4cd1914348c3dd2b05395277899a7a0e346c8c87d53c25cbb10a23c4386112627c399971c61464193d0ae4aca594f18a8f95726648c299662868589191926e51d17)
(k 8 28 0x3cc8d94d252b3a4a4d43387347c47d3d11950c495372ae52c9f84cd1927e4a4a59434bc4d55d29e27c719ce12e9587395218a29d2301bca311e324c541439c20a71a3e23c7989127a53cf711a1c6779170aea2e3dc478194a94149987b9de1ce4e9292a21028d95b11b1630a72867ba0a1de4288d90561441553143584a888293329e8c92308d8852c64bcaea0a79829d055d445d2d0b323e728728b48f73222cd1724654cb09754f450c6451f29e9a88d91f22e2cc9789f11e56c82a4a1ee39d2b32439c3bd0538cbb0f311b18a1173bd0529648c959251e65d8a71172a49306d1172a255cc195305386147c3e8a690a232b888f39cad93f0de4dc46c8b94d3941428289f38c2ec8b9de0e74152b0f72c447c959461ee45cc912622e9198a2445993511a558408c914f45c5595b14647cc394b1c64fd0b)))))))))))))
(br 97
(br 177
(br 131
(br 93
(br 92
(k 7 23 0x4385d38ce7126252998631aa22c4f8a506311624c1f8a53bc928c72b20ee698b391f33c56d050e71a68b8a3abe0b531c538e309328e22c9690e2e2528ef08711c11c9f1aa1de57d050b889b084cf16b1ce3bc6a90513a2d8509a61715e48cab220a20a678c51aa27c63887162ce87784299eada8615f2e226ccf08e29ab991b29e2666994742c39d23073a864cc8fa560632b64ac8f95718e33d3d2b228e6a97324a2d503)
(br 103
(k 6 12 0x1611a44e8c71aa46c5784e85a27c3544e8ef1ce0eeb792209520448a061a63548d936a384b0ba24c3b8ad1065f4b092918e2d447)
(br 72
(k 6 26 0x1ce2951f2b642c959412862042593d0b5254a78438ba2aa38c710af48caf81748740c174a709d24629cd515a26c38c2d93903e4cca18471424f8544d52de56c9c92b1ce13e719b614a274d308314e24c3b89f3bc29ca3)
(br 100
(k 6 12 0x13a4e9066394228c628a707798e4d84293e0852847706921c29c4183a9424083484d94a55482ada14a284b1)
(k 8 23 0x4d94e4a9ce19c6392516226c4e8a320450d7909d02d90a4094a14e2556f1731ce06a3483f24c1a49f14d14d6444fa5a18a18155c9527a4b45346916256c4faaa0529de5bc1f8ad09a1052d09d214cf8d6136294470b49025441a54d0c54f451ca524a4e48595b2664ad1f14d1674f4a397908e56c8f8c503d29c9ca0606913c47c638951dc31c3496e18e5387193e13e2dc4183498e5a8a390a23e27c4aa160ea1b60d2638b7104a389f17c082718953bc22e4a8c714e4149d0c69c632a4e8c71169e84e8a098e9288f8ef28c2d46145b867206584aba9e47c928821344a4c719d42c4a4a30c53bd8113e2c412c9d27a408504aea526346292512a4f4858a7ac24cc31d5b23e23e818e714f46c7794a5082822e9852aa0c45692538c6288b0f621438c5b87b10a3bc698e627c3883b10e24c248d509d294af0af9aa27cc29792b6494778a3266266b08ad08327421c690811de7187195e4e559)))))
(br 129
(k 7 31 0x5286aa7a465472a26543a89f3164f4b98c95342d49eabe16a16a5cc9d4ac4b4caae213a5c8af98714d1aa57ad219e6985792b3144f5612da31cbe83a89eabe27a4395b16a9185353d55c33c63aba15e244a88c52be2d4568d355468ca79474e43555902bd1f4f46549d13627a698c916a314a3aa62362725bc8d8c55351713d4942a24889d15a306284a797510251c3b8cb1362b4aa9254f45285d49d2fa554698cf29c6485398e1f541)
(br 156
(br 100
(k 4 7 0x39d3327a1b6a98c093632ca391f)
(br 36
(k 6 20 0x1c61f41f49d2bc495ab3024cc1f4d314a24aa98770320f4308e708b2144a4678e315a3495508b1532bc9105792a214ac8e70d22b48f89f1222b2718e624647cc7)
(k 8 25 0x15e31cb89691471472bce3614b08a5286246b687556d4fc284829a613a5659d2a6348e314e2c45856d1962b42e9590da294428bf282be863aba0e315d285b51d4245a111f17d4cc69aaa1c654c4aa7a0a1196578d331454c698af0ba1d4aa8999c66f4ae899a0a4f454ca517112a62cad8739161ac57cd3196266719620e34ccc2922116638a092b36c38c1a5292a64f48ba7e398828a517d20a0fa25529274919591852445855327a16262857ca150463863aaa122ae946050b0ad49a12d233c5693d17e3146f4b109d09d2bca517d54c3156d0a5136638a9aaa564710732b6162b99052d2504628bf0e34fc38d1f1b645caf92b27a31d2504ada92744d9611165c4a39bd1b65b424c8f97d28e5349e8cf2ba2bc2bce726655d290a393a4cd2311f32c60c92834afa4147389d2aa7185290519e1d4a69a12ba55465877085315590e329a2946987196a488564cf1c62d46392913d2fa5289b54c79)))
(br 183
(k 8 21 0x16a498db14f29cad8ad0a090e29ce30e717e29ca98c533c958338498e66581ce4e95346c8596b2561ce65a66099a56398b929a51c4a96e08715a2dd1b2561ec771234f439d3f0b509e33c3b9362461b63bc9d2562a24f55b18a1ce2045fa361b656d292160e22545686b18a174ac8b133c28e6793f31a4f4359791474a45f8c508717ccb11b17e33d5d039c6f4cc6d9432a256c7786dae626646d2313f24650d5f0e72fc1c44ccad33c2dcce92342c0c42b51b4a4730a39ce56c919292565c86592915f27ea995913a2e45ba3e518ce93f23e2d4a789eaaa2864d85babe0f6c189fa2e2529198e56922a98b714a24cbb8e722e51c649230cf2464e96b16723e53c928c528232a718aa99e56c5fa3615a33d2912331c1ec8b93f23e54c948cb09313a8d8cf1c639839cad88d9c62786799655451cc52d624c398e209132c6784284f38c63894ab635871871848a36279472525889189e8ef0c4c189d4acaf)
(br 192
(br 57
(k 7 25 0xc5554a791b17228c6d873a562fab090b12b4a44a43d17356cb896d5345f95f18e1de4a45351f17957c31d6b16955c39d170c76748c95b50c19e535332c25555915f29e45c859a648c928d596914632c6d8d318e29e94863a162364cccf0af4ac4cd71192246ad84091746456c71af218b4ccef17e31e0a54ccd50cf46c5f8a32442455f50431e38657a6653c1b8c72ae1ac6d8d317e57d53)
(k 8 25 0x4f51c0d313c6796a19e5185193e47d331474940f5410e71c634d190ad8e350494b0e10629caf09d0550ea1f46a8db06732c4f94229442c6296a08267813c1dd1b2a622c4094250c9287b11b1164949d38c28d5909211655c4acef1465c82051b1065543a8af0d63490a2ba46ce30762fc4d8db19e3a90b0924ac4a8ad14a50c408b90d534c4e8a3244314204cb1de274314db0851344652d25642cc901d543252508a512633c4e869172282568ab99248ca98a0983172534a791f2f24a55d11b494c71620762e451d612fa266958998cf54c918491aa38c33d290a35044194f2ae30e56c53d4116a2fc7788c92b5845052323e12228d6d12b14247cab87520a16d690a70852e4832742465884193a3bc51ca714142c42c339225544a496a5613a6285389695b3bc584672525f4959534cc2445c8968b92d4cf34c51c5195b2663bc8f84099664853d55050a523bc4585d1724192331c61))
(k 8 24 0x56c57c69a1647c3b94f09333c31ce30aba7eb59531af2be21c5f95927a6d894a4623e5191b0cf2aa0822d434ca114a6a87116e24a5c8699de3244f91f1af38c51a5a0e228c418a196a7387191b1926583249318a16e4e88d9c61465c8519de15928ccf11b2be15a6795327a3bc4f93f244146858e31cec189e89122e5384e8b955c50c949532ce1f4678b9a2e634a78acaaa47cc288f8d3a169e89ea4626c8d98e42ae69999656428e579c6204518e712353caf99651c679792b245c5f96d2bea986797236c0de29d332be19e63ce746c29e99a9a28e1ce99a860b54cd0b17319e2fc5c9af2be5b4b39410b539d2911b1435c4ad9552e62fc859472be8f820cacb862aad78b92e6928a0933252698a08afa364a45c95329e47d870c58bf1a6a095530e48c9496d2862328f95f1022b6584a30af39c39cb94f457c5792912947c9298eae92b))))))
(br 139
(k 8 25 0x2ae46442cbf246684af9731aa54c2b653c639612a69295d51c40cb1036a16a58b3a662eaa693f1474e44654314339c52cb30e731494818eab8bb356204b7a062e4a994f2b651c9f85593350c314a1a964a4728a194f28e4a49fa162dc2faa18c291916a50d4d24a266ae9932de16e9f9472722ccc38bf2e6176275033cc62cf31aa2d49296f0d6559332322b42e899aa64a43cd4716956c4e53f1262dca78c719e57a3e1ce286a58d337664c3d8af2a648c8c88f93f2a6534aa8ad13656c9c8d34cc638b723651c83062a8e05350cbb04cc9d2ed1f29e52c4e52525a29e6a89b15d296ad853a821165a4af0a6b163149c97d31a33c5c96134e286a09932ac4cd6f0b748cef)
(br 133
(k 8 23 0x13f32c628d311620cdb8a190a6794b09d1465f8b724646c99865b025cc0de56cc724a57c798d319653d470a34acae8a397640c156644f32b674c3ccb51e6558872ce2fcae94727c2fccb1355bc51ca68cb2ae40c5a9aa29a4f5291032aea78c791b17327cb78bf50c3cc3cd472dc55c51a5616e40c8b11b52c2dcab85b96a27ce30a18a32d665d6f28e16e658852d222ca58c514e9f83f2e45a95b2ba5648d8a3a6a2b4b695104129c4d4ab1755345d4b710352c51856a864a49f98e0e346c9f9061461565394f27a2362acb11932544d455a06156368d518a15a5c8818a715f31c5194b1c64e84e8a318e458830d51564b4af94b28613e639771465d93f33d1f)
(br 129
(k 8 31 0x3ba8e21c2ed5f3a629ec585b0638ee2bc5cb0e18b2d59b0c75cc3989e8ad2ac236a3ab616a2a69e9571ac2bc4f4c76444b44f4c752c4f4b688714d55c9f13d1925986289d2965f4af8558c75cc56a720e21dc4f97d14a22cb593d32e13aab8b915a52cbf04eafa2b6aa9952a2464b59791725bca98c1a96ac821d470b14e4528c527a658ad8a696f53c568bf33255cbe93917331c6589c956314a70c512d54cbea4a4142d42a65a95a4e44f96b0a753c29d4709d4f41acd506b2ec29c598b5076558665475cc2fc1fcd5179122678933161b49c85d93e0da2d8b7ae629c55cab0af61c0ea57881172208ee0bb2e455cad2b62cc274cf17529c61c9310e2bc1dd1b31c29ca39969aa3e26c73818e9e9a739d2311b17551d410c58be9762746554f31e5dcd3a9a17e59ca795746c46d41172584ad8d32de48d2b)
(br 105
(k 4 13 0x3bcaf9612a62bc9495d1564f49fa6648c5b8a1)
(br 141
(br 109
(k 6 23 0x14731a60ca8821d4317c3b9a914255cce899aaa1bcbc96d2c22b4598bf13338ca7857a4a2aa4ccb715f2ba5b45997925a53c568a314a9496f)
(br 115
(k 8 32 0x314c5961142a6a665b4bc857aa22327188ca8e28ec988caba28eb78534a992d3162d55f2f65acd19872ee60cc995d2f25bcb3aaa17e9a86399e176dd946398a73065dcb5aaa26ace98b2f25b45354312d27457d930772140fe399c6266cf98715f4a4638db92b18a57c1d8a9b265a859d332a62749494325653450d6d18ea88508711721d4ce8a53524a4bc85d9c6274b69435bc0f628c538ab14a274b3a6a50c958c92fc50d5d06154d2be41457d534acaa8aa94d4b4df9872d6286bc95d52c54cae94d4642aa52d5330a5c4b49792da314ba98712b50c6dca598116e1c44ccc915616a508c5252a68a998e142c98a1ade2a6ae8a995529a274639692a22dd056440772ec5d2964a4e98852ba2fd470a30912d4718afa5620ccb47c918a18a8a566749488caf2554678a1a8e5bd41)
(k 7 31 0x2bc4b4578bb33c508b72ce57d4714d14a5c4c1b0a33cbc9772aa5b4ada5a5f44a543156414af95302e9c62ce3cc7314631cc3a6a1c650d9118132c4d471aba16e25aa3a4a1352fd6f0e30a69c65ba662a251cc894e8f82fd472865acaf96d2c24149294f30254d1916725250c9a94f52c918ab97918a6545287d16e5b4af955232285410bf1332dd2b)))
(br 109
(k 5 13 0xd524620a719de32c5f89312329c5892527a50c94947)
(br 99
(k 5 19 0x1050e6b594b25a4194725220a208af2be28c528ab2b648c539410e54f49c925)
(br 140
(k 8 32 0x59ca98cf8eea995936e4b45795715927c5a8d51593bc438798718f34cc438ef20a354b712d6051f1332cc5aca713656c2ce604f32ba5846289f27a26cada8e05f55913e8fa66a18a197e49454cb3a56077a7a4b45c9051aa5ec5a8b734e23eb395918a5d9832b661cbb8a18a32b63cdb728e2fd4d0719e6a08504a9b022a6aea460bb574354ef53c0a74f477976564ce85da8e176c587d18a2cc4f4bf2b650ca789b156494a0b2615328e8fa960ab2bc998a332c2dc38d93196394a18af26639d3f)
(k 8 31 0x172af94f3163552b2826749a9592ba9984cd2b5bc4d94b12b4fc559792c20ce4cd5b2ce779532a221c5f92924a33c31e6dc598cf1de9996715a2fc4f89d16e354574ac8ab2a227c54c9d01c4774ccaf3267196d0f31514d4b58d52da5e4a98bf326275570772a6928b7a7e30a4fc7190e2f294879ab653c16b60455a6628c239672b653cb899d10e5b4b49292a695895a961c617613c438b317e28c9f94b2ba7389f19e1e6458ad0f355ca7a868f8678799c665923))))))))))
(br 167
(br 131
(br 93
(br 92
(k 7 24 0xada9a14d2d2a20b235469995634628a514d5d4739712c2266ae96d133464354528d35644648f89325a9293d12d0870ad4b54719e6441fa0625227a81abe18351cbd95912d4a51706aa8e534d996d2ae5c4ae9592661628c85aaea1aa648b7a7aa181f8b12b227c5651702d21d230932b6584c099d32254439c5320647c51ca69433224a4a8a5a252918cf4d455c8d88527a47ca195f2465bd0b)
(br 103
(k 4 8 0xd52056d2b22bc2bee58ad2444d9290952aab78c7)
(br 202
(k 8 24 0x2465bcbb8db18e2c44cd431235acc7899aae5ecc4983099881554b48aaad655c6d919534534b59292ae8d8478c6a9a818b98e716e66c99a3e206af89ea2e2524cc91a1627a92866d2331646c6d8d8903634698c696d4a4c18a6aae45c9288da16a0816f1d4a68b9a525087114a5d45793d1a41083b0a69424e866c85a862995f19d494438479222be588b7a069a8a185289d4ccaf885246354348b889324434cc52825442450b18e5a5590912c24f4478db1aa23e6391b12342c5c4ac991544c9)
(k 8 33 0x1a7282554c185b31614146d5f40c9499b2daeb9611de31cc9856c81b4eb78830b7a4673823d1b1226997b2ae27a8f8a3a9a28e64cae89d2f660cb791749439ce31414e49a85051b42c57d7308da8e584bd9792de38c9e9252ae27aad8508951224781228d95f29a45d412b62de9eada16f18a5b492a06b98b98e347c34c69d6f1c65ecab8d531a948a69234d450436d1b2de859396ac5bc6386713e21c0ed3d3ae13ebd95712242d4306a902ac812d6349e83a98e34eba8d24a4c284998a0ea3145d14149436c852842289494d282494ba8612a22169e90230a534ba92527412a508e20b530a2bc4db361c45690331a4e4ba9555b4204b7ab225a6a8ac8b52c5690205d71ce2b4818c91625bc478a51dcac8b89c660d33))))
(br 105
(k 8 26 0x999532b651c3c845a66509532b65444a8a51332449327a4fc5ec6a95e15e15ea3a3628e588cf1332d24f49d11b2864fc730af13a244a18c519e4fdc90c52664f539009e5095b35657c4899f19ec0a8e4f4a8b2627a33a9c87331624451d712a216a6a89caaa13a5391b40c2364b84cc9a9512d648d95554b488599e56c4cc9aaba286c98a0a064e49e89d55c534bc9692ae1aa4146454d60430a9c8d52aeb893d32a2e6b6a522a216a99823c9727a24c348a116e33c19c9115e133162c087d16e544b551c24425c8327429c40cb114ac68733629686049ea722bcb590324646cbc95131c09e3bc4e89118e4fcab90319e4143999324cb9)
(br 99
(k 7 21 0x53a7e26cb595714a4f4969030529928f8b893f27247cc693e45c4f4648770c254c9a95b48c2d49eaaa04b48cac834a8654c5791922e1dc8f9030e25685ac9fa3e50494a360fa27c5691b20647c8295b5e42523c89a94ea885689eada678719510ad4f45292920415ab89252a65349a95b1c6324325052e44e448cc90fa5e45c91f18123ea1894a365444e4a19c622c4a471a0a09b4e4cf10327c9d)
(br 90
(k 8 29 0x2f91b13e184a896933655c4a9c633c8193f07513642c1a8cb42cad8b70ce3bc4594247c2c8830755441b68590e1c64f839a2e33c4a9266c4228509532362142296d2b40ad2444a8cf38c498b72062948f048d3329a35492aba2662daa8895554c99030c24d47901e8ea2066790207511e22c409032361e5553144e814262a662741c6ada7e57c8b91f4e457460d852e26549691b045a72b6979102948a6853473a6650c8ba7242c8d95f2464b44cc4984595e25c4d96105509e5084d4911844a8658af11725c968a120c38ca9a72aa89ca06464b108193e244b9069050aa62c84786aa66315ab2be464a88b7ad25844ccb908b5dc33d5b0af2f692899a4642c2de488af8f625d1b12d36c04f4cc628ea5445c8cf18148c8b94d2d257d5d1694e41d446d3325a2e4a512d12d22cb9a862de574b085cad257cb99834a433c33da918a42c9491950547)
(br 78
(k 8 21 0x1b62bc2851b0a140cb79511d43e8f20fac98859534cc40cb4ab206729c5890212a2c4930c2a0646c910a10ce4581e4af18a22c6d99312a154c090a15e5a45293f2a60952c48b13356c6d8a0a062c2afa7214a4d48c9692b24a4a688524a0d2999721c62c2415331b648cb590b17225c36d1b133464830db2dc206a393e0cf6145bd750a10f2c692923619ea896927a1693024d54727e142c68b4a0a4cc464b4ab2204228d20eab68829472e4614852b414a968678ad06712273a66464298ef1192365788dad6316ab89c8af56c2449b13342c2dc4b9b61724f86d86da729fb361ce16213d0310e414a995f22e5a4a089ca7a2b69195723e0af40d6b14736c9f84ba862822e4b4a3642cc9)
(k 8 23 0x9751c9e95b0e22063991f0fa1aa538658c529446c9312a22c4cd390918ce948ca96912a1d46487727c4e48306494e11cac82d0e2568a38999aa4e4b59de0f215a818931de2849c92208e0eabd98b23c3165895320660ca895d27e5bcb58a703a916628c90b67385bd3d26a6dc589812724fc2b53317119960432d6f1626dc9c9412daa98a993314146c3e8916ac1d44f8932de1a446c91654e30ad0b12541628d9220de6a83c98a11c1e45b08b39ccf))))))
(br 129
(br 143
(k 8 27 0xc5126489511472c43f8a14b41dd8b2e60af51c9d14720451d931534d4b781c51b2fc2fcb905327c51c8597131a478d4a4a4cc4d55715952c25c51d0b2ae52d3d0c9b1652cab8a396a8b8b58ad89d51c628b914a4cc9a92520a5649e97317e45c8589f29c0763549e9352bc2bc9d0972e457cc595b26a4782993e5bc2d84bae612b25d571850de5bca707b19256cac94745cbb05dabe1bcab9c317e25cc394b2569c83c8ad16b5542c89689aaaa5d8214bb1429e85da4a142b88ad95f3245acac95126ac585388f27c62cafa7216b2aaac93d52c1ec9c98b0e227c498a727a11caf31c19e6a8b50b655c8b86793e3243090b0af1fc4094b17e2be4b51b2de29ccb)
(k 8 33 0x315532a651c6a84798a2b63f85f0bb1dd170ce27c54cad04b17661cb385b62d3d14733ca595714714e39cac993296aa8b30c4ab6294a69592ae1bcb98e72962aa5aade0bb2da39c6999124a52c598c52aa9ea7211e6d9512c24d452cb898b2a656c33c57a7a1044f8a995a15a8c8db1570ee48c3d9765cc4b5474cc04f6ec7b1471ce4793629609eaea8b9cb24a62cbb2ae17652c5d54756c7384799e2cc51d3915e17629cdb2a24d4c713d5ac2949196b0ce5bca881cf4f45791e8b9512deb897e20a282929551b62949189b18a25aa3a360a74cca399217227451d334ac2be8d8bf2ce52cab93d11b5acae9512b248cb093329a4d46a94725685848d3d13d3543094b17e5848d83c88722e5ac5395526a19c9e99e27c648812164accb))
(br 133
(k 7 28 0x2ae92a86678bb2be5aca692926a294918b727e24c33c658771262dc9fa7a1c65f81fd592965ac972522953f14e55cc693d0e327a69ccc98b14a0e34f482a522523f9ca116568b592914a2dd1b1594942969296b604ae814d5736e46cbb12957c55caa84bb6e62cad95d15a2ed3547c61c16e5651f27aab8bb5cc4d465a660c24f4c90cf1574f4d314d27a176948a52464d4c6941266324a102d4cb47d2b133065a4a48c99a36a38db)
(br 119
(k 6 21 0x9350c6796714e69c4d8499231ecc396f0af2dc34d57092a865d96b16f4146d8414af4cc414e708b38c2de9494d2d22449194129634ca195716a544a392d176958959194fc38cc7)
(br 105
(k 1 0 0xa1)
(br 158
(k 6 31 0x26d4b2aea18bf11e2863d87925a544ba9ab09d67c26d3f14b47c4a95328e574c388b16e32cb79331c62bce72d656c488db)
(br 109
(k 5 14 0x8d9962bc5b8852724cd3f14256c628bb24a51c2524b46495315e8d85aa321dc4d9832de56cc7)
(k 8 34 0xa38a38ad16b4fca588147c479332820a6a368f95763c5293508d9332ae4d45687f47cb794714a2bc5c9ca3249c89f11b36e204648b92962944f9394ac3b8a718f26c534bb0e7564b98555472e2a68730fe4fcdb95d2de2ee99a3e60cc397b2e652c529592724d4a095f13654c4596e27e28e50c5295f2b24d49f92b36e8f8a3af607296b15a39cb79c62d4bb8cf47cb095f282294ac9356044fc792ba5cca989b14152c9c8c92fc0c996d46d1f14e60ca98e738cae96f2ae52c4988d96e5ac648a52e65649a93927e65851c8f94b2ae719590e34cc9c96127e54c9a9832be4ad250a592947d1706055347d1901d5335d45c8bf2965b4bc9852aa4b49a94327e51c3f8d52de57c949052369189494331655cc797724a28ea0855d1f3265056b12952c579832be5cca99590b948cb7935047d0538ccd97113e5bd3f2722946488fa2e464c71472525349a8b32f2284ae9391764cd5b))))))))
(br 131
(br 93
(k 8 27 0x1175041aad28bcaea61440d552baa384e98a15eb68a3a4a5844d51f10b2be51cb895b1de28c6795128219e69a861aa38c5c95711f4d54d151534718e642cb095b2821262c424c5c8e650c4d99e18a538b715b1564784588f0913bd730ef66c818de94d2d6ab89703a99e214670738e647cc915134c555470d50b9414969252825544a82e44ba5ab79610b938c458ba12d1cc1cc751a65444e9022de25aa394d0a3a5a7784ea862eea8853a0611e5cc850b12dc4baf61224b4719510e32ac5c8970c941440c4f07707c2e48b1460ab2e4cf27c40c51c8f48c08191e48c6982512e2dc5283238c3d83111624c4e96232e488ad13e314244d52bd330ab2467046d94313a2947187109d244518c51a631d39)
(br 105
(k 6 11 0x24c9684b95e0c44b50324615542ca18c51cc2bc968b8a0658867b1e54c4d9554ccaf8a3a064fc628628e631d39)
(br 99
(k 6 11 0x69ca9b1a398a193e64c50d2313a2b4558770e685aae544bc88295514a4946794d5c4544b8a0611f286ad8772de54c8b9231362ad39)
(k 8 26 0x7399511f33c274274ad14e2dc478c52c20cb39d390ea27c5bcef09d156968559922a6ae8559725184792e3166545caae998abad61725c96f156584648b0a7265451d5f28c6a95724a1224e464aa62729a85bd711929186a961272196a393e0d547c6297e25a18a9c92526a2e46a99e19225aa3a2e26651d410c5555030cb2660a34cc459ce1468f89f1335ac9c9574fc56c11667a66654e31552a65049a82ca7e60c5c55b08b47c4fd9529a33c8b8aa838a7227cae891342544bc99503a8e609133d3912e464b115329454cc91952a62447b0910cf1e4d515128c54c2b64899e27cca93a9984cc91a7245c9f8911aa2145289f2ba19664956161091324a99191aa48d332f22e2a8892a8229a9684b55b28232cbca8e1962ac9f0c92da29cbc87b1562455540caf0a312e5845c88b12651c7191723e48cb99570a336d0b07194725c9f8998cf28c2ad712aa19e39d1f16757543))))
(br 145
(k 6 22 0x39d3f0f626c6d95f464b98aea6645c50cc711932c4655b1761dea58d31332be818ada7227e859350e75549696f)
(br 143
(br 129
(k 8 21 0x624ba8b93069a99d13955462cc18c553462d4b0772be5bd6d07b49438652d8b03dabeb592e272538a5a2e0c74e44e54b69c52cb585dab68c88c858a72b38a89391511dcb794b2e25e48c9a755c1464e8ab95f2ce2bcd28b50523246a8cb2fc6395531a1057d0b9b2e544bc9832b65b48c89a98e3246595734e59cc69172e2a98578b38b39228c89f2b629c929a9157172b98a8a6a26aaa8aba9617612255a2e156a68ab9961629ca662ea554a99c532e574bc8beb0a31547)
(br 133
(k 7 25 0x1c352c568a188518a62ca5ade314a194b0e213e2d5712f22145684b92262cc68c738c5547994b1dc634a59169f98514b19e92833c9f9552ce5e4f31221dc5695b2ba2c53519225a3169fa8e0972aa23ce331a3543c883122614458750ee254628b114a29c18a11610c2992d25ca896a614598b114e678c917433c408c51626586596f0ee494c28c728c2ce9a94718e52cbb)
(k 8 30 0x6145d92d04e9c66345195b1de29ca89730ee2dc50c5f567122274c3af20cf50c972ce12e2ed513cc6bd8d0f32dccd8a8ae60eead84f96729c55cc59de8c81aa7988e174c9352535331795bc3cc314a35542b67988513e0ba71879916336de8b54fc30a999432da5e42d65dd5131a6045455d2ce4fcaf89faa6535191622ce968c509f8e69a95505d324c38b539c2d4588c529a4fc3ccc92de5549a99607938c18727ce32a68c95514632465a962e638d4702e58b1435f4a696f073af265d532e62a62ac4f8cf2bd330a651c65d3f11932c574bf45c048b4ea9a6657cab82b55703893a554e350c4cc5d17928c658b51051c6a592d16251d250c58bb1c458877266704b7a7229627e8292d27245cc7)))
(k 8 23 0x584b98ab2968b8bf06590342c504d330a28e5f9052c24e4a994326a36c73859d034cc4ccef494176818cb14634c579052c25349a93926636d5b2a22824b4505032c2544a68274f3176beabe176728a339d431364b4585030e72cc39cb70a734cad8739172c2778b0973286a58a3857a2ea9a6614333cd50a1a8e5f8c71b68c819e286778d515a2d44f8cb15e2fa39d4724a4b5333ccad9552de2e2638bf38c42c8b82a2718c516245d4332c7788bb926a4cd8c931a22edb94b28e554b793925a2bd3f))))))
(br 92
(br 172
(br 129
(br 155
(k 6 17 0x4bcaf18a559232be4f8d31620a52d54710553c18a4f84f9ce57d2514745c5388f90514a4955b1511162ac6995b2aac5856d1f16653cc90e323e998a385392531625c5888b2ba45c64a3e4ccf3)
(br 131
(k 7 22 0x19ea78f69a89114a2c445cbb0a728c4383397e2ac45a3e19e7388face14b33ce30b1a5e22cc59a62964d48f171185214ad88b50c2ed2312f51c33c719aa07d19e2ac428d511656d9d09a628116578a90a62d651c8c9ce678ae98a61c60d7324652c5289b0bb25c2966793a1ce228628c919e558558fa18a2ed170e328d33)
(br 145
(k 1 0 0x14f)
(br 143
(k 8 28 0x1ed1727c5793514b15d2ed4f2b61dca995113512d17945ca912e20c27cc51352bc24d8d097274a88d4849a9e5399e29e228b109135418b33c8ba9e25ea595114f50c5f9922f614a16abca5a45cbea8e1554d4a59432de5f4b306b09f20c858af28e1cc448418f619c3b8b31f44bc4183e93e2165384f98a34aa395126a60c82ae619227ca30b52ac49414ea195d2a255457cbb1632d45197e2bab68af08117e678b996617e8b9a928e7986a4648b114a4486510e53c3b86795e5e4a596d1665f4c6829e57c58a8663427d7d2962d4cf3525b49d0a75cc224c52a2332968a328e45822d4f33655ca19512be5e45594b0653548b9532de5f4cba66674a789125a998c53522acd69a532a5b4ae9c9342634a5963162544b788528e2946a8c717e8c83384f99e4cc6284f94611422cbb16d2bc1f44590e10e6a857ace07b25c3b86790a28c6a96a26a59d2d0a78978fa2ec9f1462bca888731c2d41f52f51ce3)
(k 8 26 0xd34bc58c9108220c859612ae314b3955116324af8af22e0c52968c99e22c858ab0beb0a575173322bd71336554978d526a26d3314f5bc4d5531433cc2d49a88520a314ab8a52ce57c6496f22e6392d04cd4333ca587395625e5c46797e22c9685f95e0e750d670a72865c4cb8c91362bc9696731c33c7386797652ccb97f2d62fc63a9e14f554ab8c917658c10c4eae259c31d7325a15252d0542c14338c41a5e25e4b50b1924384bc912ae2fa7396f57c12f53d0b28631cd30428e727459d992c65fcb089aade5cc458d32a62bcf3042ccf17626c698e32e2a7b0618b06d29657c3d92d14b33c5d93a55cc18a1af22cc628b12de584a9a16216a78d345d251831ce5f4c287d2c63cc488d318e5b47196763450c13a9288f2aa2ec3595f10e67ccf2ce2bc9a9731e634c71ab62660631569994b39c9a92d54453c2865d9cb2c66ac7186794f5ed191a631c9790b29656d47)))))
(br 133
(br 143
(k 8 22 0x27c8b2eca688731caa94729e244588831662ac6a8c905f8b197652d4312f15a244e304293a2b483163176558d516611638cc3a6a08338c568d51769688b88913f50cdd8c715641c718ad29ea999e20e3547f1572a619e9f8b71262cc6296f13e1fc5f90728e4bc6f0e316a5184185d8c91464d4588d52a22fca68872f61bca394f106838ab11413e16aa690538ca98a516216a6a8ab1663247d173146494a795528e2c4488d516e20c558b30c722ca71432ee55cc696d2aa5f4c396f0e62cc718b708b0a52fcb195b1563253f12528c2745f8b15342d49fa8e0bf4fc3b951354f3)
(k 8 24 0x11724c2e6979c61714bd0717334c41d6d0f7554b39612b60f731652c21ce3332274ca983192929532a25b455a5a1c63dd4f1435340c623c6496741c5d9552a6584b795f13e45ca18c594d1aa5bca9a5a998a99512ce584a794d2aa50c5689f19220e5444598e60d350538f731e28c4d8873922dc2155b36e2a48b863a861a6a7a0e5bc5f94b16a5553f22ea19ee6848518a2ccb79612a634ca58b10ee4d49789b0204852ec9a8a594f08e26c418ee59c97a0e5b4aa8bf2b624a50ce327e67834c7b9532ce544458b32b62dc6a8c95ccf3))
(br 131
(br 113
(k 8 19 0x24c25e6993f3941ca2acc52bc2bcd50ab62c1526294b0af2ac518a70d24f824ce550c28e4599e579430d51f41f54d05921c4d82a9561948284d10a488588498fa48c4d8d51564185795a13e48c9b8cf27e2b42dcb595e26cc703554729a56c5894f2469992f2865d8a795d2e61563eace1a634c678ad49427ce50d34d44583e96226d790b12ec62d191aa1aab383e956534b6a5a08b33ca393f14b2dc2bcab2a61164883e9aa2b49a8929768f8b58bb13a4945793513620c4886f14629ce7)
(br 143
(k 4 9 0xca5e4cf2965bc228a51aa494494c5)
(br 99
(k 4 5 0x4b4bb0c6919ee5348b8cf)
(k 8 29 0x679474946aaf21944b923156544528e508a29d3329a3144cd7313359cbb0fa1525b8bf26a0a33bcb5a6e4fc28e52d5727e1bc5395b2d626d4313354c4cc11e5d8cf16e968f707d2c41dc830590fa4885dace1762f22ed2d48c604c52a6574a184fc9292f25ca988f173266a58a5a461bc22ca709d33c17cbb98d2fe20c4395129e4bcbe93526e266b1aba1767b82fd4b56c62c458b719e6646a8811122ac538418fa9689b24c2ec5389b1462746295310639433c7716c244678c517625ea19171cc2dc558d51225441565d8a629c8b87d2b60fa6293f26a1767282b0e61769195e6986786795625ca98a316e4dc9f94b1234b485005d1ecc516248cbe88d0c5164529054cc4393517526a494b399e4b4bb15611705350c218af1ca5449a92d2ec5b8ab11c28e494b696b29e50c4f87b3149693505333c9b8b72a228c53926151314c396319e4b45b8a352c5449b27e54c3787d11e2fce7))))
(br 139
(k 8 31 0xa387385c57d2aab1976a19ab30e394bc85dace5cca98ab1533dc579230b34dca389b4cc0bb4ccef1ca1ccaa93724669899ab61a623e73a964fc2145da5a19248ca396e12f34cbf0ae8ef50c5f42ac69a869993712f16a15a9986528e8f869b4a2fa2fa39c9d3425cc2694d2aa5e4588f739416a8f88b2c226c69a7e798c70534bb16a51cb092d2aa2ac6a49b9555e42a8851623147b8a19a62bc4da664fccf0d327ea7817e8f973166a18d329e55c1a65f4a38a92ba2044695710e60c429792b662c588b350ca79ee31c678c515e4b525)
(br 140
(br 123
(k 7 19 0x6393634c5582ace34945598d2fa2142ad5d08522c699e61ce4d869a5a56c1564895e9b855cb32e22b4729471e61666786793625a55cd318156c28c799522153311f2863cd4d09119247c7394d2d65bc5694726ea784946796d2b65ad2f1ce34ca792d2ec47cca92f25a39ca7a7e10518aae92f15d5b4ba95b16d2eab794315d39c50cbb062983574a890a13731d7d17d4fd23)
(k 8 31 0x18a18a5d84dd1f28e394539c615e6a8ad9de1374cd5f0c528cb681f4e732438cbf0e32f64381c699a6e3942ed232ac4cc5a8a51ca704428c92a629c9b9611aa1aabe8bf30a55d43082aba3bc38ccf1ca53cc297352c314428e713a61c538af53448c458cf05d93e2743488910a5a8ef31c2445fc9f2da52cc794716e2b46488f97e4bc728a598e56c4d8e729e9f8918bf16e534418cf34c928918a705faba2869297330e38c2d4cf1aa34cab98d2b6978aba965ac6142a6829930d62dc4f96f3248f94326e2dc4d88b3022149189f5f4548970691c49d34a1462e8649437245a83494a392ca8578a51caa88c98853546548299d2eac68a18a99766994b0e75753312526638c6981899e544a694b11648cab91f2c4f30e317e31c9b86515a324a78d31aa51c1358d34a214738e524a2c52d))
(k 8 28 0x24c54c2a55712e51c4d8bc95e2cc2fc9a8e3274a5a6e2466395b0d515b31c6494b53c2b69ba4a09d1ca51c4d89129e3bc59a6e224e7053a6608b16e5ecbf96f32e51c5793f3cc418bf11e5b4b396129e494558a755ccf0639c63cd8d1331ce5d89a96328627c5b8cf0f714650c3dc9a8852ae5d9e60ab1f42fc895743dd5b0e309426e449432da5747b9923544d4c71433bc54d8d08b1e626850c20d79494aa84d31a3bc57a8e534a58cea7e274ad2eca597733c4695324a1fc22caf08138c31e718f30fe65cb387727c5544514a1c6559731aa1f45187996e1e67b8e74cc2667187199e31cb3055ce333c7b8c719256ca3a9e09d19e9b8998f719e2ac428a350c2ccef10e2bc6a98d29a53ca38c727e17e7394e8f852c9b8ab2d67186b2b622c1ce5aca795338ca39ee23c3dc9b14e246a184599e13e1569195b2d629c9f9de13e3dc4e8a92cc274c9044a66204778c714a48cbb314116798af2465ccd3))))))
(br 129
(br 103
(br 154
(k 7 17 0x175116af9334f48589ea9656c555a930214e4cc57aba1845a811d0b2a656cb59b913a57cc297549450d610a1aea9795108f15b176af8e726654cc59872ba644a5a0e24a554c895b15e544599923322296a3d9126ecda8458aa2cc6383259956c4cce330e3548281995d52d51caf93d3222fda718149458d8b15742d1f)
(k 8 23 0x4f4d318a2f2969995acba89eada5dc6482d68fa2e21c56847c7b5c4225252eeaa892abe25eae8aea0a14e71897a3625aad896ade58446d5111f192274568870a650c5a96f1c622c5f89292f25a2fc6a8579164147192623c22cb0969192414bcb1e56d5318b07b54ca58a9b2a2d4c7864a0a29d330a58aaa2eb594314322cb68b513a584a893310e8582e99135a54c4f4873025b4ae9612a24ccaf8dc86110e5448588935a5752f0a724a4cd050c50ba414d689ea2e5b4b495d2c25458f0ad2c48109e9aa5544497518a28616f29cb58ba1a6dc8f6584a895d0c257c2ea20a6621c34e969612ba5a85d91615e588968dcaaa2c4c3a5e14e15b4b4ae96a22d1b11f41547))
(br 133
(k 4 8 0x13525e354a894726623cb08c9)
(br 115
(k 7 20 0xbb05d03f26650c9292f2ecc516217621ce30874d4152bd89d26a62c8b8b12868285ad3d2fd4751d0526669cca82d2be48c1f8b111a2949296d10e4b52b11717ea58910af031a0e17c4b4a72ec9b89b2d652c598bf18e45c4399214e2fc2bc638a531551)
(k 8 38 0x19945d3d16a27a929a62b4ca85382c94a55d3d2ba654d391b13d31c428b52b68b85f23e5bc26c50cc70bea99732ec489612a255451cc929614b21d350a70d32f6a3a6e15f31c8f0bb0628ba8b8afa6a584b787311724ca885b10e4dc4d93e1761ecb998307614c3b84194e54c2ecc91a610e8d89b26e08731d471512c52f25609a90e8f91b2f25445396f07e56c12531c71236584aaa2e4dc4592b09b92f1c4b12fc11731cc5a7a52c2952f2be4dc488ad2aa28e2ec9f0bb4d429cc907e1764386397e4ad230a388745cd5062a0e45c4d8c715a2d45392b2362aa5d88b19213e8f95e04e89f47cc5a5e56c918891aa5845891926e18e4d96f11650c95a0a0c947c13d2ec4198e23c4ea2e4149b89115e4ac4f8b12cc9989b84f9071362d4a5a5e10e0fa6989f1362d5471021ec9a84f84590e5d84f96609321cb38972fc538a194726e1f44392531ce3))))
(br 133
(k 8 28 0x41c2c24d4294bb1232a2a3a0e1cca5892a5e25e959a62964296f1520baa664d5072d25bca595516638c979aa0bb41d4313e1554d4c18e32864bccf0d310a554958f74fc4a4494cf45c2de7b99219e0fe6989f07ba2e392b997638c5a48bbb6176af9230d352d3d1551aa46c4f88b246414b79352ea4bcbf0971064b84b5c4bf13e5bd6b0cf20427c7730e21c2a4a71622cc27cb70bf24c728598cf31433d9d09e94b20a655694942e2a595f30e29d0714a27a27a5d99219e9a85ba5651c38c5d9250de0dc538bf30e24c2d84f1ca9795b09d1fd1f)
(br 113
(br 115
(k 5 18 0x3dcb717e29c604af0f7244b795d20e8294b10a4d425ccf16a31c31c9b24610e4a4bb)
(br 131
(k 8 25 0x25e54c4b9ca26cd31161ec33ae64dc508872b64bcae92d14ea38a5a3e18a948a908b27c4884f9761622dcb78a71522ed230a12d45cc3d96f12e57434d470d247ca98a9106245050911764683e90a2460de22c284a727c284811231a44284889b10627c9f86325e52c9316314e3d88d8968a134c5d93513e52c8717308b2bd5309f1268f84b8a92dcd50af1aaab8ad135096a965745755b4bc9e8829294dc5693f14b47c4b8a715e50c8d89b1162965d8c1aa613ea695731c2a41a43f93535e61c9796713620cada5a0af47d0518e11a4949993520a568c513e13e314164af1364bd3713552ccf)
(k 8 23 0x9f256071314b79252bc2a48b07a1294ac4d9ee1643dc459231364183dd2b25e56c3d8a726a52d57045274568910971522dc4f8a39161529195b0f65f84bca3a3e7289594b12e2bcd3058d1f2dc778af13629c928f72a66384cd5709152cc098f14e1164f89b28e4dcad99e59c9593f29a5f89794e2045986326e0af51c9785b94226c698a931429c8b0af13a34c5997714225c6f0bf3bc26e5ba4628ea183e90a2465d8b51950aeb024ad052d65c4a88630bb534b993f0a395e2ec598b727e2a499a3e2562a4458a72664fca892d4a42bcef0f750c5cc7b2466a84194b2c2544a683d2aa0ac9f97724656c208ad2ea3147798e16d63c978af2ae1335349792927e2cc63a3e15a24cef18a678aa8628cf6045483d332214308692b62244e9614951b)))
(br 105
(k 8 29 0x671730934b50726e56c9f9330974bc5745b0b196228e498f61ca918728e62466048ba9613751c5b52d18e234a894b46c2da9692212e3149995e55445d174bcb589b41c9e8968fe1dc2f94b11a4b9190de54c2b68395321c5389995e15e918b311e2fcbb09794b08d8bb4a463c3e90e5ac9f8af0c61769794b24c51d5f0a145c51cc08af48c5ccc541caa8bf3543543dd8129621c8d9552461ca4ba0a04a4616044ccbb15e31c9f93729654c50d1b17945d2d12e14e33971166554cf1171222ec9e93f12e17691937123394a5891a6a19eaa92f55c29628e8d8969162bc3da0e19c6052316655caa96e25a958ae86299e26c2851710e13322e1bcb58c52ecb98d50b1244bd98726e26c932aa2ae8285993728ead86aa320914b5231294ac14a4a48ba5e314aa88729a3545accf25648d1b1472bcef)
(br 93
(k 8 27 0x4cd1b5345288741cb59712ba54c3dd692be20e20ea69712ba1ce9796b2a6a196d10731c19e0de5aa5e18aa696b13e236a38e546433d6129608739d23039d4d4cc7b88d90e23448ca52a630a27cb496d4bc5894b1ca948529232fc3144bcb515f2945796b28e18a739611332d651d290a528e8c8599735b45349f12f52cef067a5e2c5550aea0e3dd250b33bc4988f18e20c91a3641c629712ba252a19612aa60c3dd6f0ef2bc8c88da8e39ca991f45c2748b92d0c52bc72845a5225c569472aa2fcb992523e534ab8ef1ee9e8a991b16a294508b32c2634b795b0739ee6294717149446d2d34e52caf87b2663bc47c9f30648c94a5615e284ab92923e534b988b14e21c278c74d40774bca18cf1063244bca517e26c4bd2b2ce2cd1b14e45c6282867ba36a393526652c9e91913e48cd5)
(k 8 28 0x15e50ccf1622a264a364149e89b15e274538b526e50c46c9124a45c25e4ccaf8a127a2c49115e779292cc33d0726a29419c10a21cf716a294549432961ec8b8af12633cb33144649f0a69253dcae93d1de26c6788709714a4d43d89b1de214548914145a91739c0958c52dcb32be4f4489ee4a46795d1525ac9a94716a1665789f27e52c8391720c3bc598cf13e6a84acaf08b16224cc948c3dcb997e12d192166529ee4f413d4715733c548970e61ecb794b033cb346cef13e39cc7)))))))
(br 129
(br 113
(k 8 28 0xa988d1225b4ca9591535ac2597727a59c598bb1164e4b98bf47c928d314e504998214106bf8c191a12ca093e11b3149351c25a659732fe56449a6a5b4315770b8a8e60c8dad66545da0e26e47cbb973166282b58b529a60c2e85452b23e2354714727c2c4bb26a564c58a72a64cc9289b93617683a5e18332c9298e063afe1cc4595b35e2c53723621c2b4488b116a6585f9aa11c4b96b2e25344793317611e929b625e4dc10551c43ad223461d834ac63860d3736c47895a66738bb861ccb066a38932b646c61c9711f49441ca991f2ee56ca3a6620e2598308e0e2254d316611f5ac4b8a930650453ace2666d8b59ce4bccf)
(br 99
(k 7 20 0x598f62726d91b0db13a5083ca3218aa886da5e27a929070c555419ce71172a41365386d91a5689e92520c4384991b26a61c978e7316236698aa9b6678538bc88911e21ca532c14a9e87d126196c58b525e544348870f236c6793e20a33cc184717e20cc59070cf5449295b1422ccc9069192066528a10c627c449873161cc2728b88332c20ca70a716b2248d9830e662c3489f1526788d92610632cbf0cf11d1f)
(br 115
(k 6 19 0x256a397e51c4acc90db5453722e4cc0de1f49d2cc4186ed370ec3149287d62c26e3d8e62665fc5306f5ac5ac6daa626e2f64ac9298a9785389d1331ec5da0e0f65a85987b33c0935ecc50ce2448f)
(br 149
(k 4 9 0x19d166314398a3a6e62cb095b08da3e65933)
(br 109
(k 3 2 0x58a8e97a7a554cf)
(br 71
(k 5 14 0x47c3544146aa721525d8790594dd472e24948f9625551732c97852a0e24c998ad)
(br 103
(k 7 23 0x2ec830ad12227c58897354418b518a4e458a2e162438571926584996611f18a37853176114671912be14c64482919354a098b274bf832c8330e1552445489d18a6a8bb316838999074bc51c3494d2b24142a5552be5aca898312e4d5611591052752503d89d23237899966b782a4648ad13a2c45a848a32a392f16645c9296d18a63c498325195051b08da0e4e46295127a2c43992f24a69851d1b1a632c9c9612664f49a95930e20ca7)
(k 8 26 0x648d527a54cc189ea3ea388d962295472b226ebc94d0a550415d1924a4e43f858a7a1d432c1046488f9070ea58c91354568b1142494b09760538b125a2b91b29a5ac41a8e1a68387f2324943a8fa8b85a8d52740caa36439832d66584723ea886a91f2cc2a24f4cb23e5f8bc8b514e1f49306a84dc9ea8e5c4cb2b248caa9630a3a6e6492513d2ccca87523e8b89d13d2ec498bf3142b2658931cc0cb45c838c51231548c88ba6e18a3f8790fa1d4d524a28e5889316a2749f06a859a6ebd9254bc48d33))))))))
(br 131
(br 113
(k 8 32 0x60c5649b93e4f547246654d793e55cb58f727e5ecb7863272534c195b10e13e4f5632a61cc4b99628e6985b04ba8e8d8919761391965891f236b68144a9176468410d584332c9e96b31c2d64f8bb1a69785bc5045685d12a3f84f13621c4b93928e658791261355e55b2a20964e44d8731265643e88d1524481a88d46c2b49d02a48332c4d8972c41124f98a0658d2414429951625087d2da5644b9ca12e08a929765b8508a912e214258bb1392d42985649f12648cb588712a2ec8b25e73818cb112327c27c8d25e1d44e8ad20a24c9109b1521cc4186328e27c6584d9621524585686a2de388aa8f24bc2a51f05509f5645aaba0b216a8f9222d6b38999630d239c565372da24454d5525e28e8fa7267862821d812ba0e4a884f18a2a4b787332c18a919161d42a4bb1231522ed6b0bb29c27c1cd232d4244629261762d52f08515220c4598133cd5)
(br 115
(k 3 3 0x29c2552331529)
(br 143
(k 5 20 0x20d534cc4b93911e2749488713e5dc8b96b28e4bc9696912661c63973)
(k 8 28 0x13a25a22c2c87d0834cc628a52ae66c5dd7310e54c6392327e8d89f029d234149e8bb2b61062548927c5a96f14e2b45d8b10c6285292e253414e09cd533c22c7314d0d50e660ccf14a13c1252313361c2c5b705b5bc31aa617643810c4f4bb0f220cd52a621c4f88916216c45a2e31e51c5d8764fc176248628bb324588a98911922ec8b89e10a244d50e61414dc1646f33c2c4318c90e6354678ad2a445c628732851b17f14e314728f731ccb0c50658894ccb711e10c4e8b10f61d43196b14e21c9792e13718e3dc91a364982dcbb1551362d5333bc059322658971372dc7333661cb98ef1262de4e92f11e5dd3907b0b50b51ed53162234252ad96e25c25c9b18145cb592312922e5d8399230fa658315392aa67825cc50a50a51a45056d2ecb895d181284574790bb2449f8b546c2946798e03a8f26289116e48c5a8cf0a11cc58d5b354d3))))
(br 156
(k 6 25 0x13319231cc18cb19e51ca992f0f62dc4a52b16639c8ba0a534ac8d51de24c488565333244acbf18e1966788289b9965fc479472b25345b8a554c4ad2f26a7b96d17656c9e91f)
(br 139
(k 6 34 0xc68bf2b65bc299591122d4ef136176d38778f619c4ea825ac5b88d98a23c4f8b126e31c738e52321763245b95b2e69e85299651c6795325e4fc8f8d3)
(br 141
(br 123
(k 8 27 0x1532c62445998d18136caf8c5534ad85aade29ab89790c90c52dcef153584534cf14a232439252da4dca885d81aa5daea31c9288936c49883175324478750b333c5bcca98d25a2846aaa61923e848a0a2d6a68658b89252566d8cf0674db66d6315157c60553554224678c93154112b0db266354638bf6049695f08713c38c3ba4a1c64887b0cb33c4ac9b18124a33c969262e21f5b714a2ec234c599b17e59cbc9512d253471ac62828c82fc41a56a9a8e29a55436c27a8e38c418b71de54c5d96d2aeae899882a829484ccc096e5b4928a51665dd1f05296638c4885753736c574d52a61929986aa562d447c5987d1c626c9bb6e33d2f)
(k 8 34 0x15f1a621cb88b731e4b49589725ea397316653450432c6a8a91052b4574d314217e628b518e18e4289704e91a654b48b11a63142c8b52dd3729a719531374cc4bd29053a6e2c42249d1961125489703a92e5443f995505550f21c46a8b12ba1625498b13a4144dc8516612eb896d0a94bc9494d38c25cc909114e4d84b9a628e6295333c5acd995d05ba566bc33d2d51cb79252668f8a8829cd538c9288b2465d86985a99e0fe5f8c715221429cd51732ed190718589612525757148c969890b731ea68d38b33564b4c797912e65c5886aa52af85f92516a3245890e252bb85b9295ac5355b0b73145bc948bb2d22c4aeaa2246266a69294fc494ca8c54dcef05d94735e4fc599b641495895a5254c478978b89de9984bcbb2a64fc4b8cb0de2d45b8c734c51d2513356c34d6718a47ca5))
(br 105
(k 2 1 0x46523)
(br 140
(k 7 25 0x15d25a6dcb586782c8598e66d8599ce2fc4ccc54dca39670ea414928b136c5a94136e2fcad8b72e24786598e53457459a5e1662ae9994710624ccc96b1954aca6b922564cc9b1375bc4acbb16f28e21c638b519e1f49d3dc9f82663989d10e51ce70bf23c244e50fa176b685998e2d4af9051969189589d47c4f4d5)
(k 8 26 0xb58bf2526d95111e2c4658999352aecd92b2e62845997730627c9997b10a5ac196958c509636c7289b2dd371ce25ca08a0ac671871a4a2565749a8b11334a43a8831ca959332ba2544187516628e589c657c3025b4ac89b1ca7196e2564e88f0833544acef1220bfa6e998b7324266a39261ce5f9ee16f1ce324a889b3bd3f0718ad1ca24c478c54dcb187b1663245394d2824947393f31c4dcac9571aa3144e99e0cb1350a65043e9b6534b98e711e2cc499ee12e5f87baba2ba1ec498a9192314c70cb5bc1967b97529a5bd330db33c9f92554c24671a5e2d6196a38cf2664bc3d84598e29d1f))))))))))))),
(br 137
(br 146
(br 105
(br 129
(k 8 21 0x73041ad652cb90de18b25c3793a314b1a2e36c53c0e69e8af1862ed172be29e45d67163272b288ba7e0de1764e90e25e0de8b9566789e94b0b3a9e1ac59d4b2f26793f1963b8628628cf0de175171765f49f12f15f514b1aae0e51b64fc6792b1fc2745cb2e2ecc69830b35bc1cd611171f46297e1574fd1b0cf17e7188d93f2cead85e53f16b4bc5d94b27a1bc458db1864d455af25955923627aab85db3a2c6a788b87d4e42eca7ace15e508a593956c4fc978ac97246cc50c54ad07)
(br 108
(br 85
(k 5 11 0x1961672cc368af25e4fc9b1863d8a32be4f4a193f22e19c25c9133ca28bb)
(br 162
(k 6 23 0x5ad2b1ccbf9232726a4869792c60aab084184594a3424c8ba57c6042947925c14a4193a4bc2723e89d51c6e4590868ba1cc9105f8ba29e598551427284b8590f21691cc5d27e5657d0a50e21655d10d2ec4ad1b)
(k 8 29 0x59432291935302415614e4a193d0e63942c8b292226452d7907312c4b8b7276565730722ec3694313b34259d5515909caf8b0a564fc9990b13f48c33d5b0bf5e4564b71b12c29a86784b8a630c33c7f04d99e09cef13945c555231392dc33ca5ab6c0a1a2c25656903893a4157d14314733c5b8732763bd1b03e8abab28685e50d2fa4f45e55924452c9909221a25c9d96927a2847288b20e398ba0c31d40acc293a28ebc83ab520e6338e509b2ec458912fa4f4ac8aa2ba53cb492b28e4fcd8a5e1ee4e49f96b04897e9186b3164342745787326a57c4ad5b3521e45d89725e564b727642ce30bb1551f49785550d2c21bc4e8ea176b797d075154274e506f4ac9f89da361c652c7b91b27e2653509d13327e3e8bb12e5bb2a1c62ccae8671221c6418cb0c22eca18971364bc778a107346ca5)))
(br 101
(k 7 19 0x3184384386138d07116434af8ab28e18417ce30ae4383b9220de3d8438ce7b87ba9e15e3f88b8a526a48c8c87f1124f4a197e1452fc9f94f0c52bc718e61ee2ed0b1172cc4fc57c9f9792ca398bf15e4f4164e328e5b8342a386315e1cd0716e8d89f)
(br 87
(k 8 25 0x1c64e9c69da7263caf8272ae294918870ae4ac4e4ef0cf27c56c779862725b8729b61c65f813a678db4e425cef43433c4d8bf1422dc5950d45c33d2f0718cf2664f43155712e9c95f1454fc368db13d3bc9789113e5589796916e1ca164991426c421c910552344349d2e441c6784f52f25ca790d13b45c33d3f0495943c86796a27e718b4aae19e4e81bc919052ca4d50722e33cab9722722aec58e31b633cb70c51c65f8e628e274dd835097414528db1062dcae8511de2fd1b0a3a2e2f2af9050ea38c8d8871170ae2283bca3b4a4d53b1591171bc7107b2743bcab10716345d2309127620c4e8a12946145586736c2245288b9425b8418cf236618869172fcbb)
(br 80
(k 7 17 0x13a21645c7f1b64fc618670a5a2e0c241841a7e19c4d5391765b8ab89d0e64fc51c9c8750ee9190e05f3dd3b16916e45d2f0918751767b9561351767b83b96e4fc438a516a4cca393e0b718142c5d89f1567b8b924617627d3b1454bc3153f43451d1b0a312e2948d84f96630c629691567785c8b91f46d92316a294258fe2663dcb893a172338b8a1a28e778528ef2ec5853907b8fa5582ed172b62ac6db2a27d65)
(k 8 28 0x11733c8c92334e50cbd83993e56c63c6786293e53cf71b108ac987ba6615d45c8ca5e46c22c5586293eab8778cf4fc3dc5d94f4d44fc2444ea2e48c8291b2ae22d8709f36c13a778cf51c434858a64649a9232962ed6f1c60562ec718971ecaf95b1174f49984e4a29360ea3e923116244958b91972ecf707b2ce17c8713926657da7067a8a184aa8e321656c9994b2bebf84e8991561cc3d8a293e13e3e85c90e38cad93305d2d46d8c355c19c4f8fe12e2ecc586f11713253c2b9652c221c4daaa30cbc89f51c28a27486a2e30c6d8972fc17eaa8352720563e86b2f259c2644d8bf3dd3f0678fa5e4359671668d808c9717617caa83516a21c9f87d41c26a9d89da8e2fc6d92313e25c1f4ab10e30c359de3b82d4770be0ce6789f12e46c5994b25e5185c85f27e19c1cc9f2dc4fca5))))))
(br 149
(br 176
(br 92
(k 3 2 0x5faaa718f7)
(br 82
(k 6 20 0x79a364395b28e53c6193f26615c4b98b0fe49c30c9d13e43461c8398b16627c659b61962bcbf0434932fc8393b26628a5789face284ad8d93167b82858b0bb364ef0bb0b8a1a4e4b48d927648cf71de2b4e3)
(br 62
(k 7 22 0x1522588b32c9189f1427b87b87b97e6c84389c95e5187b93a1964fcb51073242ac838a39523644f87119227455d6518358c3fa2e1ee8585fa4e0af0ac9c986186c5848cf713a5c48295310e1bc6195f13e28c9a879a4e4ecb30c356c4fc3252736c51c858db4cc81848cf720a57ca98c3052cbf16d470e242c43927123274c58a327640ce3)
(k 8 17 0x2d465a9e3a9232fcf71393cc998c314742cad9270c340c434e314736c30d8b0e315646c5d9de1762bc6b2ec658afa6625c4f89999245c32d3d2b620e858c0b16196598bb8cb40c32c284813522dc4b93f13e3bcc58659660d44e9ee14b5544d51b2a64fc9e94721640cbf0f713f2fc8589d0e66cc8c95b2061c45692706a718aa0b195e27ccb29e49c234c90c93bc224f71b215e2c62ac8baaa654858d92065f8369691964648194b30c1de6488698649ca38d61ee114b309d9962fc778db1e61ca618c0a360e62cd710812d252c448ef15e1ad850a397e30c388732167189fa1a2e85f8cb1661b45d90b147604ab8931ee30c41c778f71929d90321d45))))
(br 140
(k 4 9 0x933bcaba8a2467b92f165276a38cb26617eb8903)
(br 156
(k 8 25 0x13a40c5c4db1b2314659892d2a29ee2ca7789e8b4a8a248a28cb1b62093f0a30c35142eca12ac28a5591209d3dd4f1652ae1042a8bb2064fc9e95b2e282854c7bb7a51481a9605fadea2afa0a528a628590ee1de618d929e40c2fc52b3a4fc658a2ae27188ba1a20e4cc514be844a2e7b8db1de38d550b99455c4135a121a554d690326a32cc48aa9335f5d113d11238c86bb21552ac9e8a53166745997121a30c4e8d90555149108b923554598cb2ee5942c8c51455f45949d0bf29452d0d0ab414555350e314555435912d486582fc489eed08db0c31224fc939c61c65d82d2779c682877b7236a2458932e6b4c297d2e21c6529031714f499b221575bc7994b1765c41227b93b43448d7d14f2e24ed450f716e594a792756c818db1654cc5949d92338c18a7b9660b24e8838a122e1f4558bf15b1c62090d30c45c5bd572e658c9396b13a2aaa78aaa9665c9990364581)
(k 8 24 0x1936c46c45c90d21654cbf1552ec54d071c643455aaa60cbb9053365cc798c32d636caf9231de4ecb1b022a641d3d0bf40c8b8629472767245d9574bc2364b8abade216c087b9763bc25c509071863bd170be9764fc5593d3365cccb1471a953c658aaa162945996722e5482ed472ae5bd3b0cb58c45d53054a7e1c65d8b318a28c3990b0c513a7ba4640d450f738d3b1661c6658c31762e45b94b15f2fc8b89fab627e9e8b5ac640c45d270e313b5bc81a5e1554fd1b0938af2ae61cb895b29e45d6554c4f50b0c55f449c324ef1ee42c5c90327a4ec97a6a27658c17e7ba2e1eead8e327e54c938ef1734bc32d3d29640c2fca98e327a2de2fd0b0b24bcd951569))))
(br 61
(br 123
(br 95
(k 7 22 0x1564597b1451c4778478ee1452acd90b624c48c9f0ab5942ad270ac8aaabe5585b19649c5289928624d3529e2dc1dccf0af11632c488a513e2d44b8a91451dc938a29b23148f96545c2ec4d88b19663c46a8e29e32aa58d099d51caf8ac88d50c58d6508d63c57c55a6a1566784e4d949d0d08f1452862b4d942c1cc1c51f0061f42d9c615f554a38f32868d84587d08d9b215a46d1f2444982b9360baa28c50bb294b3)
(k 8 26 0x4d89f21a16c4e96f27647c3f8f31de38c4ecab0af56ca198511f53c38cb515a464599610ee24c4885488f15e11a8687d11f19c434590ea1525582ec8111e1fc9115a1767183cc350ba1d4438ad3642ec4896a2be2ec598962be0ee378a291e11e438a38fe2ac8f8c2658514224830c632caf20e204858b48b62b4438ef16606f2ac2bd0d1de76c5988126c2bc5584baaa3b8598ab52c16c658af2441dc2eccb23c2d22d8772c649c999472f257c5590d16650c5b93a27651c5694329e52c599712c216d1b0cb0cb51c4e861166be85a4b0ace154a38590ea2cc8b89a9451dc1dd5f0ba2b62442c9912d214d4f1452c21d48d88f41c2044eafa2b226c4895a07d584a79072ba51456aaa6c8a3943464cf))
(br 114
(k 8 29 0x47c49c2b22e9b258d3d2ce5a4ab8c52aa1c630c38d1f0e22753908f25e244c925e364bb22e26c3696318615e2c8470d62ae718c551445c931274d43cd1b11750ca593314605fa7a554a193324e4e43f8c915e4d51f27c3cd3b18128409d2bcc340c5982bd45082204628e324e284db11742c3645c85188715e3250341c0e63cc5f8771466c89118652c8d861a8e0f349d1f1274cc0a68f9c61768b86ca0e36c23caf8c51662a69a8ad2e22e28f94b1175a430d671171dc2a68f87729659c8715928a5f4b488715a11e9e8c541c286ac9074cc54cac9174e459c8ba760e62ac564911c623c5d8db4bd030599b21fca58a322e4d825cc50c52aa5589d2bccf)
(br 141
(k 8 24 0x4ed5f1b22c29da8e56c718a12f622c5590312612ea195333cc796b2c256caa89314a1dc618a9a8e38d6510352c4ecb3033d2740d3507193547c6797e2769982fd4714224c479b618649d6711f0c633cb706dabe464559872e6644aa9692e253ca5933276415570cf0cf40c9a8af1925bcab89309da06618a11793145147f24e1062ad330c325c324b714736c2bcbf41c156b28db16e33cd4855a76302155610d91fc3658d13b38c1b629a662be47cc08b72aa33d71067a768c859c59a76a284ed673ccef)
(br 195
(br 119
(k 7 23 0x25e4b8b736c414931e645c2ec6f1321841b66491723e9396b0db1f44cc5b93615e26d6f0d92044386d98a08f992b58bb2ac1b25da9618a5186c8529765985d8d91661f44b855aca29422d3d2a63142a8791265f8628bb38c364158a593a2ec6d87712e26ccf)
(k 8 36 0x979760b2a4ea39812b624cdb08f364a593d0a50faab93b0af28e59c5a92f28645d1f0db3142fd0b0af17665843a0615e8386d90228c5986496e10b49caa8ab25e4f4a28590fa2d46288faae24c5193b26636c4783ea0e26c818cb38c176144af1e617c3f8871224ecb78a31562d4858d91c647c8b864a0e2cc9d07188b24e26cb593528652c859071265f8b32e422e52c4e4b8a9e22e56d5314f5850328a10d28a4e9394ec0fc8194616a28c9796338c5b9471030a34e44784d15a5145c847976164aa85f41d034e56b17e2dc569051394d419c591035944b98b1532ecaf88125e176a79430912cc9e88729627a8591708310c2f9451032e4a3a4e11f2ec519e61fc19c2045b85696625c2993a2ac869b20ce2ac4791720e1663e99620e28c9b0b5ace4ec2b95f29e21c8b95d07d49cc58971e65e49e84ea8a15662855a3e2c68683b86351c5b95e09b2bc4b90336ccf))
(br 177
(k 8 24 0xa285d8b712f2fc8589913624ce310736c2fc8ca4e23e32d5309390e5146da1a09f47c8595611f2ec7f2960bb15650c829352de5849f24e81862946274144828afa4e264438d91062ac8f8bf2bc176ab9032e48b82244889913a1f44d95e2e4ae98116a28c5987f10e314718578a3a3e4bcb797e3646594b3cc1066c8418c65ccb88518b652cad88f9565148b88f9762cc2cccb0d91dc4cd651172e4718db27a488b9102564548b51121542985c8ee3143e87315357c6d8cb0a7ade5148f93e25e838559c6156b0a061061bc4d83b9564bc19d352be554584db21a3ccaf0db21a41ca586117247c938e351ccf)
(br 78
(k 8 27 0x551031d4c922e649032f20b414c1d47d206c1825b521bcd79c527a26a1d4be83a97d1022990d5648c9650548fa47c3884a15e6d8bea8a678398db2cc36c508790fa5b8bc8752445e42ed3927a82833cbb2d440c6d91f1224645b8931b251ce30710aa528678c6a065c89988189ca7647c5d87e11f49cf31662043bcdb04387ea58999c622e3bca2a8e1de0fe6d96e24e2845c89b2323646da862721b44d4bb22e2bc408f328e6798620e186324128a13bcc087f25e2ac598b50e62dc7190b1b211e36d03172166364a3a2e1868f85690b50d57067a962726346c8a149ca18db1e60a65d99d2f627a8189ea5e4cc8c97904d03a3244e4718fa126568b512f3cc40c3a85a976294a585aac81d452ab240c5a9052fa4885b882a7a49cbc8778fe1929790b1c640c8f99555d91)
(k 7 25 0x19e40c23e64b2257c9d84d07e364a29de4cc4d43ea061526584f88b1cc1c46d16a2fc3bd232ac40c7797623e2ac515273cc4e4ab9610ea4d45587f0aa2d49783f0e630c99861a8a1de5d8bf11732c8191e0fa27a478b71de6d855cdb24e165471571b62c2998244534e47986d8fa5ec978124a55150d0509765acb9)))))))
(br 171
(br 184
(br 123
(k 7 25 0x1261452e4869761d45697e1cd1707e12c4c91b04b0e6438515172f65b84893e21a554598cb5ac45d5b1230e2514b295b2ce57c508ef1665548d9561265a53b1450e66284e4cb4cc1cd3f0bd9230be5749f8af2d257cbf0961fcb58992b62cc244ab13e2849d88739432c32c8742c32ca9)
(k 8 36 0x2a52f1761745299f20a2b46189f0e653c8195b2be5ac5b89728e2ccbf2ca27ebd8a3a36284659333024e438cd39951a76acb48b92aa594b795b236434829530e339438d3315257c53d2f47c2fcc92860289525788b12e24c508b313f40c5b8bb29e152628cb18650cb2933272604db0e34ec32d0b02c86713930ce32362b46484797610b2ec659b628e4cc9f17e152818498db39430cb941c47c85a2e0b49764e8910a1a8e6184e97e1c62cc3e9432a44cc51cc95ac2ec5f92e17e9f8a7af617e30cab13f186434718488972ec59a761c6b78be9533025747190d1591929ca3e0e30fa2643f88f17e498c315627c598611b66286053346cef))
(br 200
(br 101
(k 7 19 0x15a65427cbb14a27ab187d16e56458d1f20650c5f89d8a52c69f82acf72a62b49e8910f72948195945ce33dd8717e5f4478ab13e4f44f5030af22eb5861a661ee8f8c18fe2dc54d231034144fcdb4e427c578a59ee2dc5f91f0e620e3f97d27e21a1569d92304b38c6d93d2d29c8aca06d485a8bb31a3dd19)
(br 119
(k 7 23 0x3e9531171229e93916e1897d09d30c3a9a70912ac4e59d1695943247d564364569d529e724be9a92aa584b48bf65445c61b022be9989c8aca7a6d93f0579b61569e8d927e2cc2d29e9921569c8d9a661563e8f74ec16e6189123e4cc408a919282824d5927a574aa82d102264509793023dc2ac498fa1564f98a0e33145b8c317e1b338cb0933276434bb054abe6d94a2a62bac69554bc30c5a4e317e2cc498a90fa3dd19)
(k 8 25 0x27a54d071b650cbe94b156594c32aa27c41d8b0d946c36cbea9e1b61569e8b3266628a9a3e41491899a5e266b790d0bf2dc2bcbd8db0db20e654568bb232a993315927c5acb7236554a784fa962aa9184f836d3d29e614aa9762dd2f061a725ecae96523652d810914fc47c55887126204a589f23640c6c89d2c22a47d0b5a7a36c3e82ad1f2d69c9551032729f8aca1a30e4fd7b1276044fd6113f4644e54b2365f883893302272618991223643c85d93a20e41883b0e5548d8ad16a4343ea767183948f45c30c6da161262cc43848c9f9b92fcb391713e2cc568a932a62c409652be558b529e4cc5a53b16e2e6434bb23642cf7)))
(br 192
(k 8 26 0xc338c599552be52c3f89f6f46285b95e20e2dcdb06d9865f83fac650c1c69ca3e15f36c8297323e13a83a8e0c341d2314542c58c5f9451454e4cb1430ab41c6db0e272514c395513e2dca396320e8b89d89318620430c7d2862fa5849d1662b45bc9383fac225cce88b34e5f42bd0d0af2ac598ad56461d450592442456314b15e5f8a38569262ccd93bc1275e5472e652c6594f23e5a4a18ef2668d85588f4e4a28ada8e5acb785493e5f4d38e323619c2d69c9566541dd5f15f2b445cb72fc50c4893221c3153b2162d421c57c9d87d514628b51522be45c2710b1d4235432d22be3f83fb2a276c689c95610e568a3ac66586588696a2b4be8ac92256c4e8e315e998498991c617e7289f0e650c5696923e21c5b90b1422cc9993b2e4f7)
(br 92
(k 6 21 0x11f3942fc3951f2d24cca785fa7e4ece318a17e4f8499692bc315191692dc508b334267c8d95d2ee57d792ca464ac88716e5a4a191f1422cc9993b3dc858c9)
(br 176
(k 8 21 0x2ec45cbf514a990305d046996ca9232a6838caa4e366d68b5083b2a64853d952ee49ca992328e618b392736c635052fa5941cc838b728e1761f8c927a25c81865a2e07e38ca59862a61c65f94749c38c4e50723461c7ba1624e53c9d9872462be869b6ac830c7bb2a9f8204870bf2ac4981f9862cc6489f10736c8595d0c31b227cb490516642c4790749c365030bf09f49cb709d9ee4fc81a2e3eae657c6d93b27e1fc6194b272574b49192aa15e5082ed4713b38c6c8f7514568499662d451c8697e414ef0b49b624c5087d0c323c598ad0bb36430c5493f16621cb7272176434bc9c61668c90b0bba0e1cc5b99616ead8435393dc32c3dd4b30e4fc8d8af15236cad9072fca5)
(br 141
(k 4 11 0x71a4ea39071ee3bc568c92666349d955)
(br 156
(k 8 33 0x38c17e3246295e558b313e2b42e891124c28250e36a43bc6d0e30c4123224af3524782d8872d41c45518738633ab20e31c4d4ade306be85a8fa15e24ebea8a13b1b6578cb22e5287181f8e32bc598b39b6de8779420ef17e3887d2fa2445b98f192764658a5166284d904f85b38c224db186284598f21122fa306b78e32fc2cca10e32dc4f8c53dc0e20e4ef1ee2b45d95b2fa1cc38d4516a2dc439a914a27c1ccdb3b22446493a0e261c9d96928a47c8ba0617d38c8189d19247c598a11b65a4e5)
(k 8 23 0x694718b9a8e22438cc3192ac85794a5f4ea871a8a1456f4d90ef122aa8394939c6112aa8c55743990b13d127514ae92f0c2818838a39c6658574a536d790a386ca46264af93b13ea28e518a4ccf7057afe5acb39a72dee48a38c91ca1d4790d90b7a8aaf9d50e62b26d89f1ee32c52c8baaa2aa828aaae62aad28a29535f40d95157f725950a3aa65f4b387baba4ecaa9c92deb28ac8a29760fa648b50ef1c6b2a3263463c8b95d31a52c2b2b298321632cad92f34a3dcae8acb6e634aa80fa55aaa565951032953b13d49c5bd432fa54d69))))))))
(br 72
(br 184
(br 101
(k 7 15 0x33c4797633ce31e642c46d5311f27c1c654ccf40c9185790727e4f4bf0cf15e5588391f2ce53cae81a8b250c5985791e515391551732eca19532ba48caf89f4342ac5d8f72aa18486a2e18f33c5f85d93f2aa7b9450b23984684696527645c208fa22c5287f0de0a6558a38930c622c37a361cca9)
(br 103
(k 7 20 0x3225541128eaeba2236d48728ee206be88da321b528c72a762aa5d8a393d2745e58d12f082a28a297d6047b81f4ab27646c7b8991362ecaf15301138cbea720e30d45688f11f2063dc4b8ad2721ac7192f216be8990fa1cc590af1630372bc4e8772ec53cad0bb57442c9705d27c3999d1325c83393916740c478ad0961722b4d898147d050c08aea76a39031924e565)
(k 8 30 0xbb1567796527e41c3387323246c8195b26627c8588693f236ae8f72b226c2e9453cc0ee8fa5e1523e84388da3e24c4153938c38d3d0f750c25c798831524788d89f11b174ef11f2b42f2d49432723bd650e09eec087ba1611e838bba0611e40d192fc3dc990ae9763942bd810c925c3185793e1265590b05d40c839332e42c8a310715e5142bc4f4bf45c47cef2ce4344b857a36604a188fa66236a388d88b38c858818971de4ccbb30c1dc4989c9ee6042c94517230cb311f0e34fc8690b1e627238ca39333bc5986490346c30ce50c32e49798713e3dd3b)))
(br 140
(k 7 16 0x24e4f4cf09f1929f8a79e648c49857a5e13a24e5793f2c68b82354529656c9794f27e7050709f9c61c6c8b3a0cf564564af25e99857833d73324ef0a9857ade59cbeaba2ba998e313a46c83aca17e32ca19ee51c4ccb29a528a6353b)
(br 156
(br 162
(k 5 13 0xcb11e1745f82a9121f42fc8d05d364224cf1b16942bd631662fa4e8c9)
(br 200
(k 8 24 0xb19c60bf38d591ad3067993b2de719172ba2cc47d5526a17e8286ca4641d870f35f42ecc3077aaa3f854c7f1c63987199e1929982fd1f4f430c6788f8b7a7a798529c63dc8f05f4a5933564cf40c2b422e57ac62d417cb190333c33ca90cf4cc47c8385e18f16c5dc91ac625d7d0af54c58c9d9a52467183dc8921c38c569861532fc5d9160369962fc0a87f15a22c4188221cbe89307210e22c318aa2a448c4587f10623c1d90531654c5485109a1543536426aac875324364b3041c4d5645bd174f4ab0266bea4e0a62c87531654c47d6f27a0ea7188f9ee126568459b20aa52ab24149d)
(k 8 20 0x11f15e4cc519072760fe5d9870af22e65871ab62cc2d49713e1c62ecf715511f2aa6042fc604ef21c38d070cb10e7b8458e619624e8685915ac79a527e20eb1b5254c410838b238cd0a062deac9c6b1bb23dc23d8f15e2964e87520a0b2a389b27631e51d5b09d5ac9a88b956156d099e1c60bb1b22a8cb0ba45c9d873604b28b5392434e882227e2bc40c479966942ac6590358c09223d730a64fc829232a653cad8872aa71858ccf05b19e174af1ee3bc2d4bb14a22d8b0cf08732c2e86f0a6be8c08751568691221a594c9)))
(br 188
(br 216
(k 8 22 0xd47797e23cbb1263b9851362245145517f4f4918514c945c2a4514bb15e48d070cf27e4f82ed7f2d42ac8399642c5fc8d96527e718658af0bb33cf706797642c6c8a315eae86590b05d4f42ac93a864cc3dd3f28a10e41d531455cc206679354bc47d2306706733cef06728a8b8af87190733c3189310e05432c890cb2944d8b3172324a358c54cbb97d25e3dc8d98719219e2e46199d31e3253f13ac689a9450e319e2d4a1ab22068b867a1648c364f739417423c54d5f11a46c3094a14a43846a8627e3984d0ae15e4f49d13d20c49ca288d3944fc3093d0fe1748daca2b23e8a98892b248cb50cf0553dc778b552cf3)
(br 200
(k 7 23 0x9e9d15bca9abe27a9792305d3cc4f5d536a274998c5a867247457d31a10358c565436f457d811435547b90d1732de40cda93520e59457d8b16323ea989309e9ca8b88b9e626a86a9618619e5aca592311f2fc4982998632d3d33a594c09551ee7188194b2ba5f4b58c92c63ccc69bd24e8d8b398916a4cc7b8cf19647ce28aeaa61c6be90334a4d4ce9654fc1464bc83099aba659431661c630c658f32fc1bc4ccb5224224c69924d4a5)
(k 8 28 0x7299e57c86846a2eac881a862bc4e8751433bc8f91b0a293328662c8da9640d2709995f246a397f286b28a38d2a8a3944c8752be48c8bae622e22edd9653aa286418d923e58c8691b2baaa87b88399e2ac4b8e513a1553dcaf1b230c2666794715e7788da3e49c33d5d17229681a6a2bd870e66ac7b9932ce56c819cb12632cbd92337a17654c658a5a062bcac9a74f4ce8d398b4cc50d7d21a14b4cd6f1332a697833c8397d34a99aaa081aa651c7192f2f664c4e8af2ca70d3d2aaea8a193346c20e5d8479b21dc8d92f0aa91a5799d24e2741557d0892947289702ea2e81845ce51cd4507b8ef0c22f855b2e1cc4e8a59262e448d0d2f61968595323e40c65d2725e4f4bea6a13d38c2fc4795e0da3092f1462cc4f8448e31362ccb793d2664bca287f08928c4f8af33c38c678e613e4984f89791e5d87285519e5c84f4a99ca50c97a0623645c998b321640ccb575a1)))
(br 200
(k 8 21 0xcf0e620e658b1a062ba718aa99b1e69d82d8cb0e523d330553242c68392f1333bc52d170e522eae88399620e45d0b13b2c67989d9333dc57cae965166604a188b15652d270f31de42c14d2f1963dd7d0f30e533c298cb1cc224618bf0c341c659550fa3dce304452c1c672a062bc15a619762668588b0bb32c274728e63dc50ca9ac62c8a18364bf23ea595516a2bc3dd3b14b38c3b89b43477ac6324bd9a515e5bcb38b1aa642c838e51c64d4a79bd2aa0cb50c8fa9619e41c97a761e62ac9d9ee1122b47195d19627ab18bb4cc41)
(br 192
(k 7 20 0xaa8e32bd4b32c3990317d394778659ee2ec891160bb38cd91352fc116bea860aa61c2ac3dc8d08117433c7308922c415141c6678719032bc778659ee3945916618b52c2254322e41c2c94758c1e62ad4b27656c5994f15e574a28a1912868ad840a064e8435ab15e26a4e8e32760b299872a06574a29861e630c578e32762cc9a93317f23e5f4aa9471c61dc7b93b15a3cc4d4c333cb9)
(k 8 25 0x2ca5c8cf0f31c654c7b9a912f16f5747ba9e6845954b1964d452d3b0e517d325336c423e4cc818cb2e659c97afa54d631871cac283f9670de174728679721ac868b31862743e9c93a2624468938972c659c5c9071654508714722c3ccaf2065fc154c92163947b8825542aab28624a9aca47c2257d16627472a964bc4d4592c62a45f4999a120e8193d3a24345f54530ade8b78858bb4ccae92f1e619eb18ef0973dc3a8a96745f4a187526a4cc5f4999472aa28620aca4f42fc5f481a8a2a59d30ae08ae8a2b0a6f4d90b1a86514c38cb14b3dc778d95f4568f325e1f45a93b27a684c4b624d4e09550821d40ba2cce5615a5)))))))
(br 28
(br 184
(k 7 18 0xcf45d451ee1e4568b316e24c2a4d498a0534e4979472364fca197e04d514bb0310db0624e90316e3140a94a2d213a2987d2e43262dc5d93a2a4269035942ec0c4b29722946a45c8bb2fc33cf7097314610bb0a536ca105f96e33cb3917156126838550b22b47b86d14227c439960f22343f89f13a48c5f97d0bf5cc5c91f33a284e50db1763bc83852a7e2e42e86791723e728a11961f4c3)
(br 176
(k 7 21 0x1b229e10e818229b23368b99e24c11e819732fc17e43aca08a6486d9420da08a398f715a27ccb3949c8db16e32c498a12d25143685d2ba41c6551b30c2844e85d062594368c224e58c6196a08d2a42066793a206478a2a362362ac4995d142aa832c671fc2b24e8cb27c4e4b513b45c3dcf31f42be549ad2fa2de3dd392665cc9382eb1a575470d91ee778618779761865b8e322e3dc21c4799627c3dc5b10d2fc20d632943cc13a8199e2fcb9)
(br 200
(k 8 28 0x2d46d87988f9c61fc4391716e3e82a53f1ac1fd0b10330e9d85a89d19e7b8a11171c641c7b9961590c94e49d15a1e45507314c7985d20e45c568ef564b28b70f224c9f8a116636c648bf25c14c4e8ab2ba2a44b9b215914c4e9760ae881272324438d92a47d0aa1060fa648ad274d48275592ec4e42a92e10e2488a0fa13949d592325e4998ad2aa2b25d95d1592d41698605518a408b50419523e82287d3646188209d23e2d4b28930f264caa90b2f6272819232be53ca1ab21968c92f26a4fd7d0e310b49c5d93310327e4b83f9ee2864fc9c99d5f454ca10bb3642724e9791c62b4649192ba2d45d98652838d3b2ca5e4b38aaa8648caf9351954fc979334344d41f420c5daaa6a4bf8f3266ca9632325751b)
(k 8 24 0x11b27609a649272c628a5d8a2a06314658529b232a2b49e94528451441cbb1b27284e8fa2ca54ad210354c978bb1634d447c79a8626ad4881a8a16928a529962c69e8a29cabc9456146d8e534a6b42a98912e2ece893d2b66a417e2855321a4f4d494520a5298d0bb224a785faba246bea7213e2f232c50cbb276528c508353c8c8cf2d43dc33d2719b4ec5f8a299613e29503040c712741ccb51a51f454a721de4f49d88112736c9994519e1ee4f87913a0e68c8ad0c4276299ca14a1f4d907d17e5cab20f2274728839762d2ac82ec6c93319e3888724e1743e8b50aa51472a7213a1f5791de618678931871ca4e44989f0f22a65f8e31b681881a362065089996e13b4ccef1592be6345c97d07d5e440d8f20a5a48c91b28e50d270cf1767b8528810b31cccb0e513a61c7b8819863f87b96947c2d2ac8a3af25541cccb1874e4818e52325a81f5592725f45295d063514568bf365a1))))
(br 192
(br 92
(k 5 17 0xf312e5792728656c8da8a2cc3dce30cf4ec24cc30e358c49d3514228a859330e540c4ed07)
(br 62
(k 7 17 0x2bea39050c536c27ccb1ee3f97b23616cb19050c2594f31431cc818678e31e632cb2a720bf4e4b50f72729189d945286b489d93928a2a5711272ce53c8295b2864ecb89692064cc4998605f2a46d8b3156152418a105f2d446ca38832bc3dc8d9e627c4cc628ab58c184930af1b24cc46a7230d55)
(k 8 27 0x28e1c6ac88f99e16a629451421562eccb081ab29d87b926082112a38bb2068d87ba460aa478291d49989f10e5142e8591261045b8cf18a19c11a27ccf18a2dc1d4bf22e24c339120ba234a90cb2842a4469062e657cb4867aaa5a85085f91e4e84684f9120a68689d14245c438831163682accf264af14514749ca18a119640c2ec67a6a4089c8db2d657c30857a8a1b69d9052462349a8d90b708f3dccb10745c32d430bb2d247c6c8b71962e65796311f272be89ca0a2ac266ac90715e4155f23612e49c418ab4d453d4333c48c8d92727245c79865a8636c8397e39867867847a06258cb15e132138939de21c3bc931b61321b4498bb174174b714f284565170e320651449ce5236408998ab09746c9395b41cc3)))
(br 184
(k 8 28 0x8386b1b647ca995b1062ac2fc6588358caf25e50c5085d91615e56c918a7a3e7b8970db0a13dd3b1320974ec61022d452ba47c5596722e5789dad2b988388f1ee32d3316927254ca797b1071b6998fa1762b29998629e2ec6d96b2b64ec8292f08f45d0309d16326653c678f713a25c32d7d0af5ccb48b9a5e10e9da8a30c8f8a2a0656da92ca1761ee658c51874cc3dc792061de6d95303c90326622c4f9961ac648db176578658bf1b623c551861b630c9c903274a514527641c7b9052b68d842d3b0f751451caf2c6176979070cf192818598bb12622d3311730cb9)
(br 200
(br 202
(k 6 24 0xafab2b791f30a62c8297b17b5f45ec7d3aa2ded28af9562c28c97921a206a99431595948d9c9072aa6b489ea5e2d261d3b1612d21594cd6f2c64bd55)
(k 8 25 0x38cb095d032cab564a799323261d3b065a3e5dc6d8ef19e42c7196520645d6316357c5752f28613b2e69c95f25e868aa8b0ab259c63d071595945f5031552245851910d4ec8f92f2f2574c5886a864f53315d1de2ac5f95f13947c8585d8c32be998a7a2e30e4e53b0cb26a4ecf725e14aa189a93d28657d695bc2fa36c8197729e42cb59a52f661c40d6f27a5a45bc359632ba3dc5a88b1b6614beabe2723e871a322fa869435645092f49c5849da362b20d92acb390714a22c8ba720cf40d3d2322b2a190b2364ec2ad2f54c24c49ac6272a795f2ca2b4aaab203149d3d1421c652849d392d44e50d1272de42cb291f0af4d5530295534e50310d2aa5d835a322a6a18419ca1062b4a184e4bf3dc22d031422643dca536411f49cafab2554b2935246d4864a362d297832d1f19e9d89c8814cc41))
(br 216
(br 172
(k 8 22 0x4cc5e4c518636c154cb33a5784f99e1163f88127615e22c5ccf71de45c1263999630c5c9760cb2ac869331022b5650db19661c468c311e81849cab08127cb496a1761cc8694526649c8183e91e2b41907f2660aa5787102a40c165652949195e56ca788d27a41c858db1de50c9d92713e13e72857992192998ad1e462c324ab04d36c9d85797623e568269862e4528b48795945a92e1760870ce9ca0650c9d8931de51433cf72742c26495328622c498a527632c325630064bb135450af3cc48ca193b1e64f8a79ee13e2955d14533a9c8205270cb514499331de4ec79826aba4e428862394a90e32b654c7292732a174148a50f21ee4e8811634f44e53b26a0e29197913320656cce97d0faaf8998ad50cd9)
(k 8 22 0x1722725bcbcaa6272a191915358450d5b1192b657cf7081a7a46cb393922e3dd6307d4e5532323bc8b90b27648caf9612f264c5d92f1eede8819531391923ea4e13523e4bcbd8f313eb48bb2e62e48c9652de4f47b8b2a86ca8aea6620659cc38af1031e69391b2323bc9988bac616f49d390b758491857caf3dc30c7b94224665a8a30a56c9c9632364149a8d9266206be90d33a5e48f9656a457ca98b0a6a414b98aea8648c8f92f2762729e8be95b5954f))
(br 176
(k 8 20 0x2b69aa8ea290722e13951cbb17357c5c9692a6578b9a7a53cb287b857ae6998618a29b65087b94f24654c8d8611525a49e8bf22e2d88b8839b62847b95b4ec2d45d86795e11ea98a3a66266af8ab10748c45969276658b98718e528e3bc7b8f31451566d8b997e1395ccb4976578a28a12e48ca4e0b349cae96723619e9c94f0b351453d3b1630e530d1740c15e22d5911e5dca287794a1f423ccb12742c2d2658413dc294b308f14a568459c608b4e49397916646cb293d26a5f867a061ee2ac5150b20e2fc5155f1234f4105331c609733d031cc1922dc9d20e13a4b8819422cc5289322e22cc30f7574d9)
(k 8 20 0x515271262ec4f46114232c9d891ade54c2deac93d5cc4f4a297f15a24e9aa061c6828a28d95f449c9da322ba5bc30aaa28a554ca96f3921e49da3663461cbf8a2a7aafb7a6ac7b893a8628a6c9732ce286a988fade19e27c649954ec3247d16f55438d3515323e1ee9d9270bf50caf9192d65151b0bf15a25e7191927a40c4f8c917f4d4a55a457461d5927a5148c98d4cc3e99e15e6289310619e568a51161c6799170cf2cc5a87196e206648a28818e259c8b986142658bf0508da1f44585d93e2b24b85f94a2d47290322433c819b62b22bc7b96f13e394c297d41d39))))))))))))
(br 140
(br 129
(br 147
(k 7 22 0x5946c4648b317e18a362a999e19ea6867ac246d452baac8992de5346d8c91165dcaba8618ac6899a6e4fc36d7f1592d657cab9990c2264488b5b2e6c53d07d1862ed0513d0c909133d4527e3144f9430f28b86795a27a2ad6325629a31454caf256718b08c51222a45192b08f2ec0d6bc887176342478b92da53c8d89133c38cdb13e2faa195d17953547)
(br 149
(k 3 3 0x59cc34ec71937)
(br 166
(k 5 14 0x21e264598931522746494f0c52a25c53b16a19e5d89b9c645cad93d)
(br 169
(k 4 10 0xac9c6314af14632c8b8b91862ec67945)
(br 141
(k 5 18 0x5c462967594c31662ce5d9572de34c9ba764fc7195b30e2d4bc95d)
(br 95
(k 3 5 0x8b95f16a38c56905)
(k 8 32 0x879865d8cb09d33c5858713d41c5a82cd5115e16a4e8ab31a5c4b784e9594f44189eb0e18a33cb91174147b14738c09f15e658bfa6661cb1a2e24c0c945ccb6c443ca39b61a6a88c392e2b4514991172cc51cb9146274718b196a0f682a6e22e51cc38b52c621c9d8a395134d43041d512949e9692c222e1bc3e8579861764e88b99219e4182bd33414a58cca8622e36c61a7a28e45d4f087b0633cc49691b69d8a7ac6a28b187d34c1596c5372e25a4308a331451c9b92a26e5a87233a2f2dc93b31a31a8298906159433d711321514cc751056445a92226e2be53cc355c122ac97128e28e829772762d53f1471c636cb584515633c5d8550a897926e998631664dc4fa6614cb188b27e26cad8c52cac18931b619e5794315621cab88351457cdc92a32a3154f0c52645449fa0a132b486d9a65857d17f28e2d4a88a7992b6851ccf2c2414bb9371711768b89996a55c545872da34d5d)))))))
(br 101
(k 8 27 0x9f19e9d93d2a616c4787f1462bc45cab1c62fc7b857a1e22e246a89c52e2564be94d27a50ccaa7e14d2dabc943166694828c502a8c252d9515f3ccb52ca16aa386d2462a4ab90557438d6b08b5145742a54f19e9e82948b09aac850ca51650f413e54a8a414b68b358421e5296d0aa21c5588f08734c5991b68443c698ad15627c8394615213e6993f45c45c23ca909f314698e308f2d42c8ab2bc45c0f4798952d4a293d1460ca6e2462fc698e319e2d45994321e3dc518560c520e3629e8cf1532bc718459ee4153713b34c8b8a315a398879172ec36c2ecf70c545c7186996e2d45fa5626e26e4089ea7623c2aca596f27e1bc679c61027b81f8cf2dc18aacba22bacc8a1a362b2be84dca54142d4698f745c52c5486b0e62b25b8952bab0867857abe19e488b0a7634c558699a145c4ec730cf28e648579ee4ad454cc4ac4ad0f22e41cc3)
(br 87
(br 178
(k 8 26 0x2b299859c974dc25cbf05615d4dcb19331e6399232566bc8f3165e44899137a0145a4150b2664aea4e0b29e86796e2b22566193314f0f29e94a29a57443cd2ab22669d92325664c9e9a613e19e4b93d3262acb88c324627415871a4e58c9589ba761a6398d615953c458c334a49c5b54d27a64845c164b513a2656727626c12b4dc7324e5e4368fa1283a83a91226c5f81591e094bb09ea4e2decc8911372ac7197107a46cb08528bb5445b54d1334ac26d3b09b9472ba9392325634c2c93b2a25a86a2e41e44b8d0ad227cb788b1765746489151436c5648d8930de244c916e5488b869a664f4478f324e0ee1f4c30e32fc2a53707183ea66a389f1924f4cf41428a45da11a12a4a793b18633c25d5126628eb88999571729e8514b88f6ae85a4e32364aca28c32e21c845c970fa2ac4ac9f17226c5a8a334cc5)
(br 185
(k 8 27 0x7a1475152727665449db112e2a54520a4bca893d2ba5f4135590ea372b699e20aab8618a92dc4dd9d04e9de528d288f32a48c8d86b116534979762da2664a92315d4dc979b61231546dca52764bc8b93333a2647549561422c6187518953cbe83db2a134a687988b27a30c4ccef4141884cca78bb186a28aa0ea5651732431651c398f31566795711e48c9396a15928e3247d2e446c38c9e92f20eab87999e19e7b94d0731ecc50972de2645a8bb1de22e61a560b92449b844a8e2544e87313628e6d8ab07318a4f96f0ad8e6b1897a3607a9d8619334ac4ccce94f2ecd3)
(br 199
(k 8 19 0x169276276798c925624e7b93308f2ec2542ba82a9ab885e4b53a25f4b68751644f5910b90f21744a8169271f43698a15d244a5694938b1b2a4eca397127a2ec5c97d14a2546996d5645bc9b97931a5f4c2b3a19113ab69590ba17e324a5159314a90c52665a4189051762d4b796733ad08565272762a44a8b4ada3dcce8a52b64ac91ac20878625745511e20c19ed096111613e62a4e09f0c324c628aa174368990f451c24c3d03d2fc9e88b186828d8905186174c903124e2566293b1643bc798c93625484797627a0ba2748d87b07a23c5511a2a4910910d35e4ac80aac2684b492a15d38c999471ee2ec48b3a2d22449d89f1521526484f93b1e62dcdb09134c164bb29545)
(k 8 26 0x1864cc0f2a296f2664f4378378f65289e8ea26430d4d0bb3724a825ccf2ce4ccb50a52a430d2b0c92de244528fa18619299a0a2566284b94f18621e3e8b51766985298a30c8b845917294c48f7176234a6a8a4cca795d32229eac81f54518a4a8990b95a4488c2ae230a5ac3149726e4ccb78995440e630c9b94f1ee5bc9994a0d45d8b9122234ae86d132ce87503e86f2fc458c326e25e5b90717649c23cef12f45c64869a6627ecea0a30a544b516d32256cc498d30a254be89e8be862a288bac228e5a84f479b22ae8175b90ea2d4b4b8228e4ed7109eb22a68f769557))))
(br 73
(k 8 26 0xb296f12295acaa69052b626e275512b215a918a291616a838acaba16650c9716f1669793f0f34f44bcef2fc324ab0f72a438c9e9b620e0fab28db3141ee4ad4b12241c778e32ba2ac598c525e5c8879460a78b2978979663dc839431160f7514ae87f29e2dc9e92f20e91976256618828c32ba1de5289516a3144c92f1462ac6da660db0fa21c62a1e2e44ccef08f16a21cab93f30c27c9d12345c4ccab29628c71a7611e2dc828f313313a48c4b8a330c25c1cc9f314558a389f38c2dd170b73dd73)
(br 174
(k 4 11 0xad3bcb88b516643c798f72464dca2961)
(br 59
(k 8 34 0x16a0cf23ca797612362cc31471f452cf30bb12a548b693e19e5c83da1e28c62c618db3244fc36d071463cc9789fa9ab383a86da1e598b689145c46c9b8871591665448d93f25c8292314d43c184ef34c34c2cd0f4ad4d2a24f4b887f29e0993bd3315a4acce93b27e2049b9230de2e44389f17945c294c90bb1925596f05d97e1fca79332741c6778b925c3984c86b0fa798a7a1e13259838d6b29e45c9990f1e62eca90a929e45c478952f248c489472a24fc5a8a79764ccf7133186b382be618972fe1ac5496f21e1fc4f94f22e27657ca29de5da0e2965143dd2320a4ec51d171375642d53f1375e45441f5654cc2ed3d34d57)
(k 7 23 0x266324ef07336c69869aae2b29f92f26e21c398cf2a63a9b512e154648b915223c9e94353c1f50509729436c958b79a66287791617623cb50979a656ca98a91164fc3bcb312f33c9b8c545c618324828b511b594619de5b4918c526ea588d867a9e56c9e8b913e314ab8ef17622c6192b3cc13351ccf26e4bc5d92b2ae34ce3)))))))
(br 156
(br 139
(br 134
(k 7 21 0xc08aa8b9b020baa59a6245332b224c514c90c93cc2ecbf0b99a66283799611a574b695928a1dca51731734ac4ec2bc3f12e12eb58b712b34cacaaa1a6bf8b989731434c6599e1a626cef11f574f73cc4b8bb13a5ecb193f2ae3145294b16a5643595d1863bd531610af1614cd7317ea3833c9b49c32cb98af27e3245f91f2a69b8959370cf254d9)
(br 85
(br 145
(k 7 22 0x1de578ad2c2274c09570f32fc3b93b0d33649f82bcd32ec3149b0e62d42b47993f13e6489ba3e0bf314aa8b31b225419c779a61a65d85f9ca7b8315650d627cb08a132e3168f862ade5fc6348d13219c5a93f07f18a2d4579a649c7d0ef1b22fc8f98613d34d0706289f34ccb95727e5947988f17e52c5989316a47ccb)
(k 8 25 0x14b0931de5f8959a650c3e8ac9653142fd3716a2aa3151f13723e49ccf13d18f27667a0e23e0de9393740c27a24cb29050ea5ac5aa6e31433c818de0de8f8d915a3cccb02b46f4ac778d911e4fc678b9ab22eca584a8c547c2ecd33dc33c4db3a34c6f13a1a6db86793249c564b515a22c1a6578fe19e4b94307f2cc244d923e23c24426c6f40c6643794b2c27b83986f2ec3dc934cc254568e516a2444e96130c2aa3e8315992da0faa28bb1b212472847c9e93319e4dcaf0ce32c4d87d1b23a88a614322aa83112e184a29b10a92cc728bb5344889d171584d68ad1452563bd053242ec5b432d5527a64864a8a24c4c87f16634ca1))
(br 57
(k 8 33 0x2ccc5961296644b9967286b58ba55c50887276274d305d4cc33c6f116083a66379960de4cc4ba5611a184728830ee4fc9789b0fe2744f899a0e5282c89f19e52cb193f1962a45142c9b22b44ac831164cc4d96e09d33cb505a46c9a652d452665d86c8b748c1361ec458bb15e6995513d32cbf13f24c19e819920af13a5850323c9386590354c2fc4785b9b22d4659e614a2549397334a5c4a583249d95314a2fc55c9daaa958892e2564a694b14b595452ba26429a312a2a5652c4b8d327e1fca183f96622854d2b1d43649f9730551b25f98d2ce59456869aba055515551531d52309f1652e65f9ca24629e578c91b2478b499e1453244acd94ccf70cb26e40d1f)
(br 71
(k 8 24 0x1574cc9f94f2e627ab0861aaa2d44f89996641c415470ef3145ed530f34bc25e578c336451c5b93d20e60c4f95727e2cc5da462fc41ccf0ac98662c528bf25e5a449a061862cc515031b22dcb69ab1ca2944995327e2fc594f352c24d370164af4dcb095308e16c4589b94a3243794b2de2ec5bc5d87729622d231262dc1e49f19e55ccb0cb17e27c5988b14a2e26446c87f12e9f8e513a176618b719e8f8508af0aa95e244568a12ca5d85798a1768f93b266364678a796132cf7)
(k 8 31 0x14a2d4a690555cb98992de4cc9d8cf0bf2bc3bcd90f73249e8a38679734cc6ca0e47c1546750516a4f4a10828a5986b0a060ccb069e8c491a57a0626ccb2461692bc7b1b22fcb58932965bc7289d1224fc572562d43f8971662dd3709598a26c4582c94227c3a88d0ee1f43624f8af32c314578cb6045bcceac217e6c8910972cc15e22ccb4cc0c51756b33c256235611ca2ec4f85925e4f43643d83f30c4389114a6644ccb293d08a2d4af0711240fa57a6e0fa33c531a92ae5b86c8998f6a185a9451ca5082c8b52464c83a92328a3945a89f06f2465d8910d92956f13740c9d34c48c2fd2b19230c514a120e5349e92f08711658c9f8930fe25c598b72569b8911852255306596d25e244d331e284c086f1523244991f55412b24ca391f12b364508b99233242fd372746595518a79991)))))
(br 153
(br 72
(br 68
(k 7 22 0x2e6c89990de5f48788f96538c25c558f755455505534498a19b6146458a50b509715e6a4518f70cf554829c61cc4a8a517624e2982b82b34c458b616a15532ccf14a4153719649c45853206574d082d2fa25c77955154498478ba15623c5190719e5d8a52ca415450ab10533d3d0939b647c7b9371461d50d0cb19e414778752aa434c9)
(k 8 28 0x4bd915649397d2d65dce326a0b62544587734c8189309b12a6d867a8a1a6598b18e61c62bc8f10319e36c478b1aeea689a8a6a0a4e8718b32964148184d9a64f8bb9672ca47c818cf13a3229388f43c435471270db1466788b0c327622c579de24c2bc9a93d14a1865aa0627a33d0f07199e2b4970e319e2b824d6f2cc43d4516f12a1743d89f11636ca286d9c624c274ad1665d8678b51cc1b657ac60ce13a3b9a618625c5188f14a60ca683b9b6176979270d355c8f899434590cf1511c62ca6e12a21a9a9910ea4145289305940ca2869a6e28a398c895620a164e336451cb88ab28a58c545371471471648191f21e6793b2ae34ccb15109d14738cacb0a6644994326a5546c4ac95519e51d450af12e29447a6e26ed082c9594f438d710e36446a44e90312655a0e0ab4d4a894d27a5544d50d14a64834d3b0fe2cc4789f1910b35144f899137164cf0cf3bc33d4714a38cf7))
(br 82
(k 7 25 0x57a1e28c5487f16a364648c50ea584598bb0e627c5c41ed3b38c41cd30cb09f38cf70f712630c4fa1a1ee38c5996f27ab591f12b1ee414b717d20a9383d85d97d19223c62b0627c2d4cb16e4ac698e32ae6d89e86c9a62ccae9651a138c434754dc2d40575cc631662768289b21e6986da4e24c8f85da0e1b63b87f06f40c34c9711e3252f)
(br 62
(br 192
(k 8 24 0x5843b8a38cb1ee9d92726e24eb586591a2060890a61190312641ccb15649c6189b60c43c4eca30a33bc9f1522645987712a3644d84111e274b085d0af0d92742d93720a39847a8e40ccf0678aa4685585499e308448679de22c558c30ee40c718f749c30c30d031de33c829920a33bc718cb2847b0770c627c58c3b0e312c0b47f07f15ca284507f2cc32ca6a6e13e4585b8c219e4e81e8cf15e1dc4685713a3d853c7730c41cab16121a1845d0c30a32dc2b34c4dc878d9186594939071de674b89832c25552b)
(br 172
(k 8 22 0xf708333c5994623c97ae63389b8fe2344a8b52961968789316616a33cb71070ee2cc9d071956618cc86657321e51ccf1522cca590611a2c8721c63dcb289d296ab8cc9de28e2ae33caaaca64830ccf0af32c5492f1662dc778e332226c3b8a336423443d270a6a8a322544b08e320630d351b20ee40c751612d4b199e19e20e398b31b238c3b94607a2a4ef1851b27b8388af07128cc5033d9d28c468571641526789d11630c1047711a3bc449923d89781d8a293a4dc2d99e1463b8c316e1ec19e579071ee5585591222c158b0aae07a2dc4f93712c2accb0ab234d3)
(br 90
(k 0 0 0x0)
(br 162
(k 8 24 0x534388f730ed89991b23d815d711ee41c3b84534c5b88d20a30a9a8ccb8a59432c698c799e3145bb3a19e0e24d93528e23c8690f60c276d8ba230a208ce89ba0a5acb899914761497b420af614d089b15223c5b8c30ee274b299212f2bc4981ee59cb1987296685b11dec2867a6a40d6b13751c534d30c54ec60cc920a744b291224e196a38939c62cc4986796e21e6186593b3dc6c8879a653c83869a963065582ea6eb0813638da120e2ce97a76aa830c584b72ca5556b4ac1c47b9271de4bc599550cb2dc59)
(k 7 21 0x551675953b12a4accc9d12a24345b9b10e33422ac50861551554e89c647a1e66c33c51a0e15e5bcab1833dc51d8718322c51c2750f34c43d4315553c2dd2b24eb08b2a969a88783a85516b584b7aaa60c4e96311f5dc5857331ac889d96536434c5446c99e2752f0b1aca34cc78932d62dcc885525eb8838c838e2664a88b72761c6979a534210450935185644aa883883aaa55927414332aa8ccb0a23cc5)))))
(br 172
(br 105
(k 6 19 0x30caaace2acaf2ca5741de7196a25eab87187f1121e4c50af15c064cb11a0a69b87782ac6f59c4e8970e21ac6d8c326c0e2618aa8de6c89d9710ae1544ed452aa32c9b98316433d430cb22c43cb3)
(br 77
(k 5 15 0x1522744688914514c3894312a06a6c89d96627ab282d0ea161276d89ca2c25a955)
(k 8 26 0x23c41cc30c296519e32c7298608a2986198a08923d452aac1867b5e28a3781bccf4dc2bc30ccf13ae68e32ae11e32c61806a8a3144a95553412736d8316628c6c91f1ee4bc718ef1d436c7184798330c33d3757430c584e32d411e38c5982d2ae3d88fb069d84d4cf1124f4ad89f26e5ac3591f2ee4bc7193b1b63dca18b3296554ab01915a32c23cd91261449d87b0b21042e8a29c628caa95718a5742a8e50e30aa3944486d12a23459d370cb4d48787b8cb276aa82a99121e4dc6d93a13a2542c8d91964dc168bb29a2344491e57855c791125a8722764b9372b649c3b8b72d41ec9d0e50dc33ca330643c4586b156114598bb1261672bc4dd5513721e658930ee4ecab8b336c2bc658cf41c2ac659ee23e2ecad0ab17611e658db2aa2ca3899211e224b289319625463c5b96b166082ae8f62b4ab86d8e3196bb849a5e1671ec4b9554ec332678e31267b8de19626ad88b736473)))
(br 162
(k 8 20 0x40c314db09d14218a6d8f61462eccb10511443c931b21663086cb0616e4c83d9160818f62ec9b92f33c598c91b61dc5089339412683a7629e1c69d9ee29ab88aaaea8e36cb299d14d2ac9e87190d4bc60d0517321a5849a99e5542c2a392f20e59c879554ec314678d328c25ed88978c9394434ab10d33cae8b895d362628b08aa4f4675051c55546f0b7089156414bb1066bc498d911e072648cf181554164c18698de434410cf0de3888a09533c992bc2ac43c6d95e15e7b8d91de41483a5617136c7786594d035324aa8678e22cc7184498a15e4c8679de3d8bb0ee51ca199e132718c51124dc6587b1561fc4b84b95e0ee6d9a62563647289d1de34c5d9421c63bc678cb176308699164d836caea8e0f6718972861a687886b8a164c18a689720a9589a8ab1c61c6a690549caa85ba7a10f51ca69c52864f49595541cc3)
(k 8 24 0x9ba9a6788f14259ca89052aa6788391247c5b90f26e3dc309430b255c93b064ec718c896f24e2fa25c619271ee306a8a1a10d4eca110d24c26ab392736c56cb70db4dc107644ab41466cab9c62084998f0abae66d8e32762fa4e93718f2764dc4988f25629a868869553148298713ab78b1af60ab63cd28b716623c7196f26e414cc97d59da90ada1a55c8f8d2afa4d4a19672de23c9b84dd4d60d7714d039b0a5bcad8579c6448c3166284829670698699ee38cb78b799e21a779512c630a57a9a26e82882166362c893a50d6b16f2866148290f12653cad95716e5dc9b90d67429a20ae22ae20a3dc55ce35556513b2ee2fa8396b0ef50cb78b51836b41eec18cf2ee5ac5aa1e49c32c5553b09d30c275992565dd4f31a2aac295b29655c1ed6505a4dcdcac2071a9a4496128604d8c69aafa1c6ce9712ca55d47))))))
(br 167
(br 147
(k 8 25 0xf72a629454d6f23e61cad8a9a1e5845ec6d96f2c23dcb595b1855a5591034d41caa993530a63c4f89923e27479ae610338d2f0d92b6828625692de9e8b98bea064f4598772865bc4e9571b2a28d89530f75353707d51c2e65649a8776c4c78ef21e36cab8d926e868c48869532f63dc64ada434d39535bc3dcc2b526348190f0af56cb18a2ad2a68a687989f1b61dcad8a6ade40c56d695b4c195351c54cb4b2228e38c86ac2147394d91850e55f5591850c353451d7d0b5434c88751924885f5830b73dc4f95b4ac534c88f730a51cd79872b2364514a3ae69a8c89372c28286d8f355d81)
(k 8 20 0xbb2062069ba7a1bd3d26e634529591b2698378e365c23c58ce351c26ca38fa3065a871aae4ec0fa819052ce5541c6389b213a3f8ab91e16a5d93b544414a9ab62e619e3145d97b0deb89350fe4dcaa8d943419e40cdb0ae2cc4d8598de2ec33c8f1de4ec8692e1ee17e8689aa7627c9794716a19e19e868c93cc16439a0619e40cd90f73942dc8790d2b6618c513b18627c5a9ab27a3945d87712e4d56f2962b26582d4f318625cbb8b714d1ec5d8b58c3a064f44ba8e1969f92f0bb4ec32c4d4b73dc5654b38d1f2c2276414aa8adaa615136d0d0af3ccb6838d7d4bc4bc6ca8a206c184bd832de32c829811e6585370618e3206ada9a29a9f83ccaf0cb2dc0fa314af154bb86113234c24c314b7284604ad13755c2dc971de1e6264379b209d324628cb2a63cd3b3dd2b))
(br 181
(br 97
(k 7 26 0xe31dcef16663c5697717e16f3bd2716752c49cb718b4aca18534ef2ce5f4aa943296a282bd6514a544a5a0a24e86893a6a1572ad0305fa068793b0ef10f3cd5308790349d61038c778e249c489811428f9b72ce54ca29612064d54710f2ce18a93a4615e658939b617e3bc48d5734c40c8f8a32a21ac4b94b1de32c5793b0ee16140cab1a638ccf)
(br 69
(k 8 39 0xc591a5f4b28578ea918c50ba54cbf12e0fc2f8599325c40a249a9a2943146f09343ca184e93e28c2545796e7b8b520a18315643cd920a20cb994d0b63144b89f34c7987b9421ee9d834d773225cc9d8a116a9a85f4798a52b254d572965b4cb8972c261cbf9350bf5dc9b94313e4f49d8a132417e7b94321e938918a695d20a2d4b18f3166244ac94327a9393b12e0ab13d32469a563642e86f1665644eaae26cb090f16e779030bf36c21e7b8e326e3cc6d90332c0c554cbf16a50ca58d313e1a69b8ef10f4d46d8f32765650d28e1592aca68f315e25c9a8b528e30e20ca58ab09619c3086f1472fc3b8799b217e7293514d1ec254b514728cbd89738c27cb993d15a51c5a8558af38cef2761962949b96e1963cd0f09f1962fd030e31471c43585f27625c518ef1e62cc508a52751f)
(br 100
(k 0 0 0x0)
(br 76
(k 8 31 0x26e3dca38831263cc4f85928652ca28a90798ab2bc9518a2d4bf21e25e8686c96620a4e8970f728c5087307b91f3143e96e17e8182d4bf36c36c2dc6d95b13a2a2b3a5e26e3f8978de5bc559471364d4a1851ce33bc3bcc509515e26c6294328e5f8a2a1e6985f8ef15e28a5ba4e09d48c798ab0bf2d4978559b625c5191f0e60f22aa5f9c60e6364b717c4f42fc7192321e49ca38ad55c40c930698826c86995e1668f8b29913dc10545146488ad8979271ec6c85f2ca5bc9e96326e5544dd0f28652c3b8f70d08514231f4c095127ac195e2963dc9bada1c60e347caf071435471270af1ec9b0af07d40cd30c8a4e24e3eaa60ea6442d51f0fa2b4a29221a65bc559454eccf)
(k 8 29 0x1370a31a629599315a105a1a65b9050895543688f8ee2cc2dc4115513634cbf08d29ae68d0922342da848ba21a6868a29b25444dc6294519e1046c8752aab682a23d8e64ec2950d0fe36448955164b88c1871a464d49d94d19e2ac47cc59432c63bc599a524615e5f8719a649cb790d564488d916d55438d0564449c8794727640c5285799eb08a294209111f2bce31e633ca290321e34cb095321a6585189591f0ee4dc4dccb2bc4e90d0ef2ac2bd3511f52c8788fa0627625c8789114a9789b9651422465b84ea1e25e7794734c16e918ab58417ea892f1692b2629b61e636d271531c64bc2ac798e314b40c890e323e48887a762fc28c4a99607f5b4a58d49223b88198b584276b69a623e244ef33cb5)))))
(br 97
(br 195
(k 8 28 0x2bc798c50bb2d25cc5d95e3ccbfab233c5b9c611e878b29de0af54cc78ee36cbb8bd8d93365dc3b8db4d459854d6f27e5943396d2842ceb09852b681862a7a1834343e8911e6312ad90351c28e798db1de16d431650e317d1c5511514343654b2b6296434410e319ed08b69320a2559892aa2b2d481f4cf4d45958f1572b6c1855caa9652da2cb022e64d4ad886b1250caa98f21e52d911472da50879ade8f8778719162bc9f9691965dccd98f2ce50cc18f321e4f4b78ab20664571064aca4f49aa0a34c2847187d0ef2bca88c51b232cb398321e40c274db1573cc59838d531664f5270e34fc86a5610d47ca383bade52c9a8db20634ca99452ae2b683a7615e2f656ca584395a28424c9b19d5cc56d070932dc2bd270ab1dc23c5596a778bb10f55c6c93b1962a647c22cad9de37269d272ae52c3d9c61de2ac71a561560af2acef34d23)
(br 105
(k 5 18 0x57a4659cb994b07e16ca195726a06b48ca3935364c19030eed18959564ecad8cf)
(br 174
(k 7 24 0x3162ed5926a514c89c647cb689b59cb0b06434a889f90314224c52aee56c38c86aa62ae659430cf29a77871a762ce2cca18a104395e8f94d10d33cb08bf3cc2cebea8e0de15e77a0a26aaa8a38579de28c2bd271b255c5fccb1ca0e34fcb78e52c21ec4d8a516a5ec9397e23e5d872a8a2cd230bf10d49cdb15723e2ec509512f63bca68b32dc24c6c87f23e60c528f319e40d0f)
(k 8 22 0x718ce38c9194b10e2a287935286246b78a8ace7789715725650c2850f12e4fd0716736415e71a4e0af25671b062465945f90715652c4fc9394b276394e326a25c518b393b2a25d8918fe20e498d909b60c8f17117336c9d89390755c2ce43cdb12e28c5d89da0e62da72d21dea586309189315e7790e1c6c194d26aa3848ce328e16cbd8a321e6584acb99c686859caf16e5c4a39512ca2fc5590d27632cf30b0a5652ca394515681862cef0a3a962ece30e325cc18a318b5bc1fd67097434644d58b3a466eccd95e2963cc1fcbb2dc3bd3b0b495e156719432964ecbb8ad16e658bea1e1562bd030af49d1f))))
(br 174
(br 145
(k 8 25 0x17e23e32c1de2d9c654c9b96a1b47b94511a364568d89590e2644d4945314342c185f8bb2ac0b5a92f64ecbe9530bd8c52fa1eea1b4223c50c895145f4a98b20e2515710e326c509550e32aa51450ada2da47c6c95b055082314e36443dc3dd830f62b2154e321e54d511371b63bc7992714634c879222aa36c6c8cb11e1d45aac245826abf8771222d4518d95645bce882d20ac8955016aaa314a89c55b493b322cc5f8d30aa164bf8610ee4ec489550e32d46c9b111a5bd850756d4564b88b72aaa98d08d31b13146c8771960e2c29270c551cda8b72da5c54516d2843dc939370eab08fa1961ee34c9f9472c215eb887717e4f49390538c38d3b0cb3643dc458509e628c3b8b31b239815e439c6514878f70870acb18b313610e208490aeb78478d336c36cbb13d196a987988b4dca5)
(br 143
(k 8 23 0x72452b0a35e2944489d922534559d12ee665d907b1163895527a0ea1049dab2628c28cb1f45a88907d2dc32cbb1b21b72d4cf1ca5549a84488199e1c52f684674316ce8715643653b0aa3949e9356c43cc2fd4725e3bc5b8c519e4f46109ab5216a16ace93d26aac8a50e21769789d9ee1c6459571bc26a4893214a508a8814ad2b62acada31e294a693d13b32c4bcb78972fa22c9386f36a5f845aaa25e7289796e4d45d9031b22644d4276ac8cca6a7190d0de314b690f12f5547299ec88628b729a564d29472fa0a522c878cf1221dc4ca1a39571)
(k 8 33 0xa98244c296d27a51ccf136818a514336c36cad97320aab8718ee19e5985796e29a2d4bb07d2b250cb096f2ae4f4a388f17622c3ba1e18a508a697320a33cef05baf62ac6d8bb3cc394829b21d45a87314a3ccac8ad8fa5dcd897b1362cc38cd327a5f8a32ce27a4b86993e2849d857a4e2ec1b29a97d0c26342598327a2b69d99e2b61f4b71a92da6c4ef1a11b659d0307d14ab88514af0fe43c598ef0e334c678db1ca25c508ac96a40c9e98a30a65ca99d12b21bcbf90d0fa56c5d95727a5b5474bc26cb988b2ca294ad8a12da1dc5d9ee0894dcad8db1765f4aa93b16aa88cb)))
(k 8 22 0x4b9b62fc838f31de554a890d56c559912961dc379351468f86daae19e5d8798db4ec36c5b85924c36c779421672bc55ac208328623cc587725e26d2710e3149b8a127647d0316f15651cd30ef0d316e5788f48c4344792323e5288f8cf32c13a5d8bf1e612e868579de284818cb4acb6b025dcc68a51121b660d733623026450d1596849b8beaa656ca5834d2f5445b4a111f0cb2bd5517328e3065a51f34254d6516d16760d611572ca6044ba5612f2bc678db14a32c5da7616e34c8f94b24e2ec478ef48ce3)))))))
(br 154
(br 168
(br 149
(k 8 21 0x3ead621c3dc34c7b9769d88d9875cc38cb713b2e459436d3b3240556054f2de1ac59cb592f15611c9729a12ec58a98d32d45ac64ae64349d8ca93b2ecaf05b96a5bca78a29760d45990d32c2fc2a8398bf1962ec7784c9c64354f28a302489b232a53d4b07792e36c698bb0649b63bca3abe2e6308752962645590b4cc1968392f1668188784e95e2fc69b16378af1034ec2090b674a9857a362e50715509d21c8d9261765b89709d36c36d671c64346c8cb2962ccc3)
(br 105
(k 8 25 0x156ae86ca963dc5294506143c64c730bf4dc43cbb0d92dc2fccb07ba769f8e515541c678c32b2a78a50fa5742b87f13e2767b89da1e38c25caf0af15d43cb715615d3dd3f0b732c32d074cc1f45790b13a5343094b2761963595551c4cc338aaa7616a8794b1961964dc33d3b1c65cc7795b5744ec8303795e5d866d330e66c88687d30d1b0ef20e21a87859a6651cb183f9072fe43c729671664e8a79222c69b84e88726e8d8b095629e21ec397f28e5acb18971162c6999122c22664ec5597630c4ca8ab2851c0a61cc6d554458a30c24dc4e90f1143f8ab12258c43d231ca294b91472aa1645d93d06b14d2f06d8b328e46c3d83599e2ed2f2e656cc588b2c230d03)
(br 61
(br 143
(k 8 21 0x618c94ccb790329e2d4bd88d99e27c57d6316732c38ce50ef61c2548184a9de61c3f90d29e878518c94dc3245545a91b33c998b910330c0f4818cb43c38d6f1031cc2bcb71470c925cef15d12e51cd90551c62ac4f92f0553bc6c8cb06f1866787316a48cbb6641767185d8e656c3f8cb1562bc528b92fc19e5da160bf0fa154568875742fcb58e621e1cccb29e2649d8970973242d4398c27b843c51d0333c7788796e21c40d8714714a2ac87ac613e99881ade16e398518e34dc858918d91463949b93329e4ec5a9ee20615e398b532daf0b99de2067054707743c5586795a19ed3877ace22440ccb16a1967b833c974f416a65a6e1162ec9b8cb25e21c5c8c328e5f8a389742c91)
(k 8 28 0xb3b0251c9199b29e5ecad95d08799e3bc2ac532ba22c619b229e8585f4729632aa33d330e6434b28b51861f4ae9b61eea983997e26633c39a0e1ee9b87b8ef5bc16a5d8f724c3bc264cf52c3dc828c251cef32626c5189f0e625cd799f2f62d441ccf0f753ca590d0a3b16cb83b8f761c3bcab2a65bc9b8b34ec33c499c60cf28a5542988b3362a65f95e2e4558b30af3bc36cc30c31764989d9c60cf21e578a99267b95b0cf2a62cc4e8772962ed630ef1813dcad93720e6483985da8e6c8578c31c62ac77ace8d81cd3315e2ac3b89f1221763dc3b8b759c2dc8b0734eccd94710e2fc4cc87a0e30c4cd4b2a620eb793732c584ac96b2be28c3e8811921cc728b9059112678ab1c646c41d3d10e56ccd9631664dd0305da0629e5798b3224f451d0716e4dcb38932aa2d52f))
(br 72
(k 8 25 0x9d2ed0730c5dafa67a061b69d85331620ead8bba7a5542bc2ed453bc1dd0b0cf2ac30d0d10f48c2ecaeace1b621a274c31662245c92629648c4790d32c1de498b90e642c5d90e21e5f93715b1762bc659373dc51c878f726e2fc2ec5f9de6c8555070bb36c7785a8cb2fc51c5b07727420eb995e196b38659793dc554d915556c56d0305aaf29ba363bc77192394b194f18743cb5861a76534d3861a8e192918d913e19c40c27c3f0af2668d96b0ce176598a313d2accf0c397640c8917732c112778c359c2e50d08d99e2cd370b51b225c5d9ee09733c30ca342d1f09b8fa4cc1f51f1de2064c84c9b22d433d0b13341d2f)
(br 28
(k 8 28 0x63276528ab584aa96328e21c4b84d26e2744a90d137674b296b0bb5e4ada3619620851d332e43dca7a8a0e64cc7d11b2caae81266d8cf15e1f53317e32c9b96f5cc41c14c2b4c31b610452945196998998d619e438e517e4dc59a0621eac86485b196918ca87b8bb47ca3851cbb4cc5655d0cb2942cc8d82ad3332c6da0628e2ec208711592545298615e5142a84114a4b89d04bab2294ad0af39442c1b45699e4dc8388f9de294498a30e61f4b90ef21e3dc838438e691832d9323e43c2663ea062cc728f717e3bcb7840c9d30c274bb24664b32266654719371ee1cca79af24647c1546f17e56430c7136433c15928d5d19253c598db1765145283e90329e4ccaf1b2cc881ade1031f4b59331ccb388192e33285881a1e29e8383e9de1852f)
(k 8 24 0x4ecef14729eb996e2bc9e8ceaba8790b1c615e2950713b21c46c7d0999b6398679ee15e5f836c5da6654c6193d1562ba6aca996a4eccb0bfae641c4ccaea1e186a99691ca58caaaca15e19646c8b10e30cd90a532a54d6f04798621c7b8b70fe2cc5f8cf1845844f483a66224a287313220e3e88b15638c438b317e8186790f1ee2943dc2d47332c4cd031de394410e30af36c6593d1de918868878fa3955908199e206a38ef1262dc569671c62fc4c9231ca5c82651b0b5654a7a6e2062e52f))))))
(br 176
(br 105
(k 8 22 0x17caf2ba33cc1b022469d8ae93b43c5749d8f25f42bd3f1232d62de87aca5cc4dc8799621e21eae85da8a33cd916f0d92ed690c3394a3855a0618b1ee6dd232065cc678db28e19e51caf106b189f80f5233dc418e519e51c819692c65a87193b10333c9f90f0cf36443c5f9070bf5bc818cf0c3605471723bd1b0a394f4ac97014caf2ec2dc57a0e42c3bc9f0c61e413d0f50f21638d5d0c315e4b88d85721a678ab043d771dca389736228d3b17320e33c2ea7e12e53c868ef15e38c4e8a51566c85d89d0b61ec4088b1121e45a8b30c20b33bca50fa5f45caca16e1365d99603099e4d95f21e5144f8c087a2dc528cb3dd33)
(br 149
(k 8 27 0xb18a91b228c599a113e56c918ab3dc3dc8b20e42c9e9470c3a8a4b8a79b60b546caf96321e36d690af0f753d6f0c93bc53c2951b2ec42c2fce327a41cc78649ee3bcb98d949c284aa8b192716642c6da9e41c5a86dae617e7186490e30238c7d2763085d85d99651c14a5da4e1422bcef0b742c57cd915615e32cf715f38d3308b0fa2ecb910740c2665795b3825f4599730af41ca99551ab51c8585b92728a48cef14d24c20e998be24e3f849d7d2be48c498bb14a5945c99d1665ecaa94553c206999650fa36c5d8932362e4b788720a5a50f10f0e349c8197e4ec40cd910732cc3)
(br 61
(br 193
(k 8 28 0xbc97d21a59c5097b0af2ecc89731662ac2d56520e49cdb33a5cc2eccb33620c2ec548b543c14c9715614f2aa678cb41c1e4658bb172508838b721e30a6605f49c6591611617949cc34f4186818db56c4cd0b1c62fc18612451d0d2b62e4558bf2bc3c8970c27785aa6e1ca21e579554ec22c2dd3321638c5986799616c5d9ee1c130ca38a91c636cd396316f3525a90b17eb48778db18649843c648bb24e4dc4b8649164144195e1262d85d94221c22cae94a1b65a8509861265c8a38db40c33ce30499ee5ccbf46c15e22c3995f16e59c5987b8c229465a6621c61867a062fc719b21de43c5d8459ee2d523)
(br 204
(k 8 25 0x6d86183b9b6a383e99e21a5482dcdb32c1449308799e6c86c9c60af555071470db57c51ccf166818ab4345988702fa66af88f16b704508ab2ba644c5861ae619e719071733bd270ae8730cf14a2ac729555acad99b38e998bb3dc1552a4cf12e2ec2ecb91ca294294ef20ece8a794763c5bc938bf31e32c49a162f251cafaa60fa2f261ad218682833cc94dc28e818579b6106998ad9332dc5c8619c6266778bf13310f30cd90c907d33c5f9ee20a30c604db30e49a3610f49cae9552c62d523)
(k 7 23 0x11b2bc38d3b2f661c729631921c65b89f21616c498ef0af21e36d2703e95e7b93746cad95924e5942b8b32864f4618db216414a28cf1c65f8ae8ac8a528a48cc336449c678e353c43ccb0ef0ef49c6797228e33e41c6488b1662f28798f29e57d272864dc65a060af30c57c2bd0f34607d2bc9f28653c3657d20621e5999e66c3dce321655433c49caf2ce25c3a9b61762e46d8cf1867786483f99e192288db2dc19e7b96332d33)))
(br 28
(k 8 23 0x4a84aa8a186528b3ab26d89f20632430c9d0fe594aa90b1ee3e88195219251c5d887062308a285798640d3b15d0af30d9d0b510730c9305cd2730c5989f27a1e4858f728449cad0b51761cccb028e6d95e298d8a0e21e41ccb16611e5142ec3130c2bc5489214a4b86796a20e308f70b5097184ef4cc2cc10e8193a394b18e315e5c88d90f17e25c9d95528632c8593328e4dc7b8ef0e62b4ae8a53641f4a7a4617e1ee51c7d057d452865d87d20a18349d4715a394aa8a3a1e654c31b2352654154b533c20693ab226e43c528b2abe2ec48cc316aa7861c5d96a5ac4f8c920a40c618ad32c5dc0fa6795e15e6190b09736c33c1f50f51c30c659c621e5295d040caf30c288cf2161c63ea4e10f49cef1653dc40cbb8939b225c33cf70cb38c7302a95e0ad40cc31c632cb28a50c33bcbb0cf1962ed4d4cc20628471112204518e515e1b438c7d2e599)
(k 8 28 0x23c3995e41d330aa1ccae97620c574ab166284858679ee38c43c5147332c1b6658bb10f2bcb50db073284610af21c57ca51331925c8578afa0613a57a66b2899a0e414438ab13333c6655b127574a994314f51c718c3a8a2066590b30c16a67a6e2f61ca678e326e3247b87d216c7866cef1471de6d84b92733cae843cae9274ccb714d59c51d5b15654c858bf9c630e839375cc3dc5346d9de32cce92633610341dbd1662e4b39551ca32c7ba762b64f430da90c351c548f72c62d5690b517311e2dc4f91611e5590b2fc1961866da1e25c418930cb2fcc7899aca28e938ab26e112458838aa56c1d4154b511620cb29c10c2324999ee3bc28e5793b29436d731331de2d4ad8c319e5d8459721472bc658931ee3bc5a9372b671867847ab638c5f87296a4ec9ba068d853c9999e3bc5b8e321632c7b9371330bf2ba4cc659863bc9b95e13322c733643dc2d4bb2aa43c5753d0bb2e523)))))
(br 188
(br 192
(br 105
(k 7 20 0x555070bb43cac94b4cc2ecd92462ac858918cf38c3bca7ac626630c0aa9988aa382ad0732c2ac4b9ee0ab1862dc719692ba124a38cf364611331ee33c46d4715d43c868fa03d1c661d5d1162744b96316a564a7a6e17e3dc878af19e398319071325acaf21e2ac618ef4cc828e526e48c3e8610e638c8597214351d03)
(br 61
(br 72
(k 7 17 0x1161f4308e510e2acae91b0cf1b226c838579925344aa6609b2bc9916a24e3bcc3067b322868d8b999749c9ba0617e2aa6ca461ee8585590710e51ca993732c53cb9846c7733c5185d9122c64f8439564dc658f7059a365f9230cf42d1f1331ee32c8f8b92463bc93)
(k 8 27 0xaf0af4142245196a4791627c11e24956579691b225c499b51c65143089d16613e3249b02fd1f19640c7530c22c618da0f71cc45845986144950af11e2cc5f89b2345503249b154246579962acaf9652c6554ae82a97612a5f8b518637832c2bc8f166254c386f17e2664d84e9862067189988b5145556413a1c6618cf16a1c6818cb15e0dab18559122a90e26453c4cd1f0a918733d0f08fa8e81865d5d4dc5350708799620cf7163206112878e320e1dc50a4e2be21e548af20e514778db29632cbf1650a62cc458c32c6184c389514255465d0312621e7b8ab1de0ea718779062751b1270af30c6d91f2061b43983695232c308cb93a28d9b07519e0c28f96910d30c30c5911264857887a3e38d231f41845a8c32b27444e82ab3272833c498890fa2cc5596b3248f95d049976619550bb43c51ca308b21e8190b0cf38c19e81ac62aa4c85797e394b9))
(br 76
(k 6 23 0x1e86189d1062fcab33d3720e12446cc316a0be4787314d274752442fc0d083114244f709d0948283a9c620a5b8a38832547285a80a28e50c489332de41c9197f21ea28618e52e430ca1)
(k 8 20 0x49ca3851ccb2fc32d1f1b224e85886865a0e998859072e411f54cbf28e4dc1454f20e4cd0303e8b52bc4984b9b616a5d86d916116858e51552a48908f91b2fc5089d14f49cd490710d4cc439ee0fa24e5785308f3bc43ccf09f3dc0a25797e29e438229721727288d986a285f867a362aa6c85d9ee2e650c9ba0615e30c559b642c33d7b1b68784ea0e22c868afa062e4c58678c221e2bcaa947126618530cf12622cf709311e2366c9de99851d0710349c1dc54c5499636c4cd0329e678938a61964989397e16b46cf70af0ce7790b1f419e938cc91e434b50bf19613a46c878449031722747d2666788d8a624e32cab10f53c5acf70a99ee4990b47c49c8585a9ee9192219f47c395271ee23ea696b20e0ea18669ccd90751cb98931ca4dd1b08b2e4e3))))
(br 200
(br 202
(k 6 22 0xbf2fcbb1ec22cf71968d94b27e0c366d2709926c3dca108199e698aaa5e0cb23e3a8992d434ce35a49994f127294192554838f71c669ca692f11ab48a52fe53c3927a564ea99d)
(br 92
(k 7 26 0x3397e1dcad94f1de48c8395513e42c5b88194f17e5d88190f33c41cd30e5186674a795b2aa718574cf19234c33cb48925644cc9129e57830d9728428cc187b1a638c508b714a5557d03e8e310334c4caba3bc648a14bc26440cc31c6498ef1bc2e8631661f4818c902a6743bd6504a714828452d221e45899081a1e61853cef27c3bc9314a29e34ce513f38c13ee28779925742e94230e2168f87355599)
(k 8 24 0x1990e450c7b36a5f48694a46ca583da1e27e6956529a05d8cb664a50cb2a42ec6593e2ac8791b574e297d49d033949192f21a46c4bc818cf2ec858ef1ee29a574859a547c744c19260bf40c7b8bf97621ca50bb34a65834aa9a0647c5f94f29a5f4ae8cb14d46c54c4d21a87833c658a5574b28990fa3dcd2baa396534529c57242a60d42750f0a2186b788d0fa1cda53925f48691b29a744659924882365bdd10e63944b94b3924884d2ca43443da51c62841cacc95d294d31331271861744e9caaf8cb07a1145488d15d2ec438710fa06264891a1a529c523629a32d4b20a10d47c23e43ade87b620cb09f6644e95929612431032144438cf1561d487865859c93aba47893362274e29b52fa488c929a1f48d9c915427abf8e513d27e50c69986b4899847c9125c3991b296574718a12d215555)))
(br 216
(br 72
(k 8 28 0xa7afa11e4398669c21d4d02a2be274b50871cc57c5d66c57c510af0a241c7ba662063654b19b48c31830cc92ac2a4cf0b506a1743693e0358da2944686a459c503b8f724e2d44586163c3dd1f1b22a8e894b1f45f459ccb1261dc818d923e4f4a78a5aa621c468bb1652063649d153192528a996a19eb7817e5da8a0ba5294b46c294c1a1abf8990cb0fa36c779331531dc5658708727433d6711f2667b8b29875144cc5aa1a2164cac611f58c938c329a28a5d94b09d4f4950479b613e658b19ee5341967b91f32447d0b10b34c42c819b22064c8b192a9b833c999ee42c6195d12736c499231a646c8f85f89d30e564a18ab26e36ccb89b29e1b69e94526627c838d340ce5047a3e24e34d0319621c3dd1b10351450c25d1f33c564950af91e6c86791f1ee9b88f8f716a8685f8cf2ba2d4698cb1cc19e61cb52650f)
(br 135
(k 6 22 0xb533c619852bc33d3317e2a4a18933a253c266678c340c53c9b9964f40fa67a3e1ee43865a0a27aaf859d4526e40caf93d23e15267b5210d1f43dd450732b233d330bf30c30d8503a5a48393d60c1f424d83184064d9)
(k 8 24 0x295a72662d4618ad8bf1a73dc7194d2ba3e8af9ca206e086791242c26ea2ab249c9987f30e3dc8d8452a42e8648da1844e89916a20c728c31592ec3101cd8f2bccd8b51ca5644e96312e184550cf1b615933d032ba1925f8a11691bc2663e9692b2658298af0de5a47b9592ec2243e8a312a284658610aa5a840ca78ab10e33cbb0c9514c30b48b560c2a9ca1c87184a99e1de508f716e29640cc317e0c90d4528051de4f4618b497657863c81a6665833c7295e2a8f60b19775955d1ca4344e87325e25c4f5030731dc33d1b16906d664bb12f2061dca5ab22664dccb0c26983e8ac85aa6e48d832ba414da97d2d22ec72871864b0630c324cb061b0632d032161927794a6651f0bb10e274155590b724e4fc818f71de46c9b90d17eb18ab20a0de678ac9860f7294e5332264d9)))
(br 105
(k 7 22 0x30c28c50ca288b2ec4c86c92e1b2398a394540c910c325e9e8a1574b29072f632c244992fe30cb19ab1434cc63d55048a8a3b851c915cc11224839862ca93d1451969182a87d17640c7288b1865c82ac7d12e5bc4389913d1d4aa8b91ca50b321ee51c9b8b916a1f483883a06a586c87d1332e481850a5e6549e84913a434918c20af5ccaf94713715657d0312e2ec4dd4318628e2943eaca1dea590b1ee28e6593d11636569)
(br 61
(k 8 30 0x6d9330e667a0621c5590b14a4885327a41c458489ee176778a11c62dc4988187316e41c33d0f1ee52c919960db2447b8e321e55472849306664245a512f29433cbb0a521c499052a423e624918b724e36c8185cc914bc999971c63dd5d11f2e648c9990f674b293d754564529b22ba32c438ab19e1342d4678cb1565f49136a7544e9550fa2a81074cd55665950cf14a154da9030fa4344e96518416a679593266749e8a920ad483949128654c1e90d13a1249e8e334a3649907294730666ca5a6615ec792724640c1f5372b60af1f4bf105265450532ba23c438951663bc7b8b71c64f44d88b14a23e574bf126284264d9196b48818bb21e1bc3089d11638c508a314a394b905cccf20a60d8905617e5ecc7b263bcaf90d246142364e319311b49c3f091aa6ce86ca8632c32caf8b99de6d8c499d28632c3ba0e1ca5a450d991b22f88390524cc3)
(k 8 22 0x16332a186a38154b55545c8b1a661864cd3d15d2b630d450b51451f415433caa8a12ca32c7d12a275990b521c51461072a8a52c9e95528e124c30afaba52ca286327a28e618a1aca16a4394a2ba2fc27d9514730c554bb21e27472ba2266332394c32e4390aa9455a5a91452baac830ce3364679932feb292f28632c8d867a8a2b2c193d2aa05aa36aa8a50c252ca2ade159695630c328a58c7d09b11f2361361f44ba8a678530ea2cc33d3d11b27aaf88195641c49d0b4cc2e42696306d5144a90b1963644490e0ef21e67b3a2c64bcc197b24e4f4a2baa09b0c32fd0312608f33c672864bc3e85306710333cdb07342c1b635281a8e59c8585f8e6514559962064f4858518af33c6ca6e1465c8338a31b277aba1b26942ac8d99647c5f9ee4881225791f07d38c4589b16636c859731263645bb063066190f1ca2845ccb51052e499))))))
(br 172
(br 200
(br 105
(k 5 15 0x1c61cc2bcbb0fa5cc5a97f0ef5748794319d4bcb494b18732c86903)
(br 61
(k 7 18 0x1335bc9386f0fa22c5a90b3521ca678f719b40c3bc6590354ca586d95d1264ed23064a4e868729c615e6644ccf71ca41c9796955454c3bd1f14319b47d0324662c5bcdb083a062fc6d91616b19ea99ee1ee8684494d2d440d2f16f32d0f)
(k 8 19 0x1722ed9915e9990b0fab79a70bb2fc548939b620e728b79ee1565a8cb1270f743d530f748c39491955206718b9a1a2aa5fc8790d10e14a5a85a8bb2fc5984e85f94a1042a84e8b22d4518aa8ee2ccc30bb2aa5c88785a9b63e843d6f32c574a79651b64cc5d8578de2667b8879964349f099b065687252c24ea985da663627b8ef2aa11e6c4b2981112648324ef1f432cb509d1ca4cc648ad362022c594f352554cf067ae657c559a929a4fc32cafa1e55433c5d8cb2d436c8b6645bc53ccf0cb4ccc5827ccb14c32c8b0cf3bc81093a3e48c859331b619c47c9d80895e1dc5d8b39ca5556f15a246498839966189f86da4e43d0d0af8cf49c3b94d276554398bb15a24c28c8712e3948390b2e491)))
(br 208
(k 8 32 0x155062578cb3024ece09651de47ca19129997f26e19558ca5a060624cca51a57346052713a24e8682a45d90d61c9394b32a2750f2d2091225450aaa66ce80839935553324ec0965224529d10f2274ce90d76438c47c894f421e554caa66d49b103c90236448969137224a18b557432c5bd33023e2995623c4585d9c6106a2a66294438f61141c8bf1c44ec4592325e52c939832060af554531265a447cbf2e42864f50f17e52c8686ca4e3bc4351f16930eaa8568f2326554ce95e12e364d3097394c308933a554196aa89791f20649d730d63bc6989d28a66d331552fc5ccc1aba30c7d)
(br 151
(k 4 9 0x23e3653329e704c490d10d2d491969)
(br 232
(k 7 28 0x6741125a8ad12e2ec4e9271ca38219d1f0db5bc7b9891023bc858b790d2fc4e899b3a5a85a84130c7294506a4883ebb26c42295d60414f152ceb323884897226647da90aa90f2963dc9db026145990b27e514d493721a40ca19a633aad8488314f44ccd9)
(br 216
(k 7 16 0x11f0b21c4998389a943c5ac58cd4aba4cc47c99b0e0a91c4d493743cc0b3a14a164b508f8149b22cc52b32938d78b1a4e5aaa6878c90ad4fd1f10f48c4fcd32ba51459ca7a66c1822c99a1e57cae98920e52ca792724453c3d8a30720c4c08388e621e998911a62d47d04e923674295a915611f67493a6e52c4dda500a0b23e9817643dc47d3f11f49c718d90bb34c4894b3028689391f08b21aa7865a6633cc082696a2ca3e8c91a651489)
(k 8 26 0x338b91c64eca184babe65cbb8499632dc2aa3da3e3dc5bc8f95627433a8f8559ee274a18b966d332a64dc2de1ed3315e3dca9899ac62c69b8d343c5cd4519d28a918b18a912e8696915510734d4b0c189215a19e24972ae830d1f49c24e4dc8193b6fcb494b28a2e451434cb923e23e7188788a0ba4f8831863246c8a90a28f640c8f8ab1063245a8fa1725686493a1c628a6997713a58c938ad255331676ac9188187b59585040c93a3e23cbd94f186c296f21652c47cb7a66266ce81a9275142d49d1032961cc858d32e449d0d1ca0f72d48fa462b42061aaba36491))))))
(br 162
(k 3 4 0x256c5ad64bc52943)
(br 97
(k 7 19 0x17243c5db225542094715f68447c47d550622ed951720b50e5271ca43d9128e23e9eb06364e504643c5d99929650c3a8b727646ca394a2165cd8111f19b41c59d2714a61417e8fa1e0879728fa7a3d88f8a390f0a56c4c0a0642c46cdb0bb3bc5d10724e56c36c718c94f57b10f23640ca599613d41c604a99552bc61cef13d43d2b0ad95546c6c8a11de1f4d3)
(k 8 30 0x2fd831368789f15a28c36a879760e426c56902216e88aaade66c37664d5538c7286594a5fc49d99644555a911b05f8bb0872055514a1041ece511b274bf999644b507d23615e2e63e8654b546c5753734661d5514a6a44b9a60cb07d46c6d93b21649d954ac1045cca118446c1642ec69887ace65c34ce52fe6a45687b8d338d5d644148a11916641eca507b49c4ed2b1bc4bc7450f3625fca38e50c23645d8e228e116c88cf2e428e234568f716aae8db0925f44e869b6a6c46c92b264555c1127059286c3b0a2560cb22c5ca1e534ad94b236284ae815443c7d2b66796f043cbf47cf70cf2e446d2b14d34c8589588faaa7184594a50c46d4b14b32d915ac2e449c3425f8cf142294b90e55bc0c85c8820e55d2567053d)))))))
(br 134
(br 162
(br 98
(k 7 19 0x11727e4bc29ac0a664acaf0d332cab93b1021e4508d48578792844a82846d60438ae20a91bca309192628c65865a861469595713334c9f8998aca469d89ba3615e38d2722c4bcd31749722e52c1c8355c4448951026840c8a924e0e31965488b5e4a516d12e2a4610999462bc6994f2465bd5105194224c9912b3025446986119624cc3)
(br 34
(br 105
(k 6 16 0xbb4ed1729e2fc7b8732ae1733dca7a562aa9f8578791713652f09d9b2a58959962764fc97abe17145d2312f5649b8a889d9332864bcbb14632d0f)
(k 8 26 0x1c6b2b3671b32939c935e6c4af11733c30857a5e2dab89812161767b9512862a242c678f74dc33cb299d186998619460e62665d8a332c30cae8ef1924dc8b92f4ec30c5dab249c9d89b17e4dcac83393a6d8b915329e7b81196e2644388d93330c57d172163cc57ce3061a6607293861a763cc4d06187d1324fc9b89b22e5799e2e22e2b9a5e0734cccb03d17649c2649d2d645c2ed5b0bb38c2eccb21691b061e657ca596f2b243cb595b13a42ca88a79b6704778b0a2e2b6c09431174ec38ccb1323dc5453755c42c7785797621c1cc7d1991dc4cccb0bb38c4d8990bb2fc3bd231861de8b84ba7e52c5e53707194760ccc87192e28c4d9c1132939b20a994d3dc2968ba8e3644c97e1b9554c08891b25949d9925443656b14610e7187ba6648c9f8719862aeb988ba4e12e97879a6e16e14f5c55343c584ad90b28e49c978cb36d2b))
(br 82
(k 7 32 0xa390f4ec6189729650c9f94f2a65643bc6314f48c95864a5e18693893abe4dc43879a2e28c2bc9793722e698b30bb22e34c37aae0c31664dcab89f24cb92162564bce30649767b8458179865b81520b23e95e52c5d90b53c38d272d62968b97e1472fc2bcf725e5cc8592727622c4d8a30bf2ec22cdb048a76998b71c60c2618ee1c622e7b95f0c621c478792841765bc699ee2668b92326e216548959c62ba5f8b590f0e6ac85daa230ccb)
(br 172
(k 4 6 0x12e2bc4dc5d0bb49c45d3f0d34ec55d2f)
(br 70
(k 7 18 0x1511b25f8209762dc5085b13332d8314b26e49c9790f1b69585908b099b025dae21b22f8678391120fa1bc9b8991043885906d544af03e95221c4c92702662e80a5486d5e43f8f70b2176a88f62c22486c8399762842a4cb0bb3dca88322ae1166d8d90de4b86c83d84119619c7336243c22c97892698584492e25e4308931762249b)
(k 8 21 0x8b87ba167792b2c633c8584dae224ca790f4cc3dd530b0a662667794f12b30c5cccf1322c28b9891175e54d1330cb45d430af9429381f54d1121bc2c89104954c4ed172bc4ac9994712249d3f0bfa1e6c49f9892f257cb7aa21e643cab90b2aa4acb19a114251caf93b4dc18448a5e2561ee9d92f22e57cd92461962ae1b657a9e5ac0a6bf87b24e998658af072678678458ee6983993312c092bc81917c2a6578de0e64c8498a695e32cc303997e32c93857976264679470d31c66184ac7360477895aa26c8c48604052ae5cc69af25c4184411b40e66584c95e55c498d92a40042ec6106d30ca11571962dc8793b10627c498c30b2116b89511ee1de578a11a63e8c08d90cb22c5e51709b2cc3654f17930c18d272445d))))))
(br 92
(k 3 3 0x12647c578a1)
(br 202
(br 151
(k 2 1 0x5cdb1)
(br 98
(k 4 10 0xc0a3e2bcd48bfa7e24eb18d321e46c9992b)
(br 200
(k 7 23 0x15d24e3e9830959962bcf707d65c4ac7b04b38d8113b6c44e8490cf1e4bc9572da2da9f89993b27e49cab8493728d871a3e276ac8938b226412b2661ec412aa46c4e8142939172ba0c436c7f5843d8fa55c49d796042e6c086f47cb693f1d42bdc9)
(br 173
(k 5 13 0x7b4cc7b88ba761ee698c94cc9394b1f4b687ba3655c24d5531256455d1f)
(br 178
(k 5 14 0xc0a667b899a2e0feb799715f49c9f80cadab08c08920c2e4867a6e47c3c95d)
(br 34
(k 5 9 0x13307250c2544ccb54ac59c95a76181186c1a3e15edc84dd592c64cd5717934c5856d)
(br 26
(k 7 25 0x258c916e2344ed5522e3dd3b0f2694af89da1e3e87b8bf24c1f47f16f50c9f83eb3256412ac0a4e42cab8cb26e16a8f8710b26a42661841f4b5106165810ef30c4393f1272bd791a90e22c29d92b2662ecda8c96c45856d)
(br 2
(k 7 16 0x236d88af1424dc9395723e7242c8412d4184951dc6598509a24c1886995913332c6d85924e0ea8f96a0412d4af0952344ac26942c0847c298820744c84d12445c9393723eb680c84985f99621c57818ada5a9a91611041de4a942124cc8990f41f479)
(k 8 23 0x9585b93b4cc4ac75584509a93124dcbc85aa4e0fe8f95716e3dc8b8ef2fe3253313365cae9591335bc25457a4e42c2bd1f049164bc85aaae12a23647d7922e42c6d93319228495a6e01b22e0fa5ba6638c8596f2f22ac9b95913a69832c1f4b74cc34d431336145cca5a765f46486daaa5bc859790b25645653723e05b8fabc8bf22e49c5d8c92fa58c9593b082ab832c0860d6139255c2d52726eb684cc3aac2604af8b0a96276b791715f49c8589da3e27ecc8c90b55f434a57c8d97327e1ee9595931e54ca5ac22c2859773925bc8faaa2c2c495702fb0247ccb97d176324b6af210b2d4a78991b634c8d9170754cce892b1925b53714c4cc959892763724a91f2ae0d317f43c959272aa38ca9979584ac84cd7360c4cd1b0cf50c4cca1ade2f28589d95547c46c34d592aa9bb025b5c1)))))))))
(br 98
(k 6 23 0x4ac9f84d126615513326245787329e5c48b937266694ae85a85a8658c22094f03245c4dd59142254e2820b4ac08acaf218134a209992362bca381927e5e5a90f22b24eca925e18115e42c6dab238cb294721e4ad27)
(br 210
(k 5 20 0x16d0d32d42d5171de1a6b8871aae60c64a66c08c0a4e62449d4709716a228b6a7e0c28f92f1224dcae965)
(br 216
(k 5 22 0xf32d49127e50c9993b25658ccc8250e2625d112b584d48bc87d3024bce2ada24e228c91425c4ac965)
(br 151
(k 4 9 0x62b89d130a704b993b15d564ea8a1)
(br 74
(k 5 18 0x23e36d812fa2dc498bb16128461a66744da98928e2e2a1899a7622e5c56d2b24fd55)
(k 8 22 0x11f0d31267990f2e699a563e81093a55cbc95915913b1f4bf96347d81352c28b0b724fc32c2fc9d95b11217e9ba3e45c4dd2b2440f7605797145e4c896129e55cac9c522eb68a10b085ad81192999371375b43caca4fc5955111f51c43c43d3336c6ec4dc9596f28645d81714ac8ea0cf47c8796729e624b195b322584a1858c95b025e4d48a938a2ec0bb1de5a937142c09a943c1aa666d49f85953f2a2b6844ab2266be9716645e42ae998bf28647cb394f2f251c9f8b2ada2cab98a7a6e0416a4a991f2b6584a193f10251d5d1d427ea88bb39234cad8a11964ac9d9897444dca592b11a54c549c13a251ca193f7151b0d4ae2584b68b093b08b0b71263f8ab0b536c1fc352c69995b2361b6b885d85f1226481bc6d8ea2297d0c314b5e56d099ac2a1b022c29f89bab2aa816f5949f95e52c9b8ea1815955d11f61450d5915955d27)))))))))
(br 90
(k 0 0 0x0)
(br 158
(br 139
(br 184
(br 153
(k 7 18 0x2be2e41bd650bb274a58cf1454ec274d93bc6582bcc31b227c838cf40c52c5550762c32c7793b58433c2cc6f2be558819552be3985ca16206174498b70b93bcca8a50e6b985da5618a284a18b336e52c3c93b0c2294ac85b9b232cd3)
(k 8 28 0x1563bc9d8bf13e62cb089794f13a184c98b71b257c4faf250c2fcd930e3bc508b71263246286148d4506f1de76c34cbf286314aa9a7594514a905796f2ecf31470d328e6c95b2a65bcd392b12625679a960ae94f0ee5647334c2ad4b1263cc9717f16f1b214a5092b145664499a717262d2f09f52c7986c992b4852cd35cc4bc5b82d97e9f8a2a160d929e5bcc696925e534ac9b72aa698c52162aca98932764fc64a0e0d92b21bc50a8a5745f907216594b993f23c5748297333c2d2a197930e1d4829a733226c34cbb18a534b998b2a617633cab11e2b44993f40c0d32bd2329e174a38a516e5ccbd96913a1a6a589717233c4990330c5145d85bcd35749f8cf20622ccb08299515a6148f12a5543ccc51922cc4f8b72962a4364cf1723163cc3999939452c9d0a91968587287998619cde9991962ac4a89d2ec1866d4af1166645bd4b3bd1f))
(br 176
(br 145
(k 5 14 0x3bca15e54513b574ac94314351caa85d92a06f2ec6115d1d4d31993cc296b2a7e5cc2bd27)
(k 8 32 0x256579964fc4b89d1b24ecc195f176a297702951cae8831371d432aa288228abc8e50d61cab28a2a7e5cc173654a38aaab859ab2698a29de2760d6578cb0af284398a296699857c731665748589310e51c9f9591922fca98959562aa67b161a65fc568bb17e1cd030e52ba2bc6c86112a0fcbc8b31652744cd772d26183953719227c5f8cf1de266aa9050ef4ac3bc9315a5c8578c58598cb4ac5d9a616e619531ca1a62bc5b8bb186bc8bb93a2b45e4ef0cb3245c8bf29403faae5bcb583ca8e9593f2ba699035b43bcaaa8615515a2a44f8e50e62ac4d8a14cc5650312663ca38779922cc6f53b179294b490b2da2fc26e8193b14a6591e0bd96e3bd2b13e2fcaa88f2f250cae8bb27e798bc9332e61e6bd96b2b64fc6798b0bb40c40d430f332a4145c89f2845e42ecf328652ce508f2fc1dd0b18b4ad27))
(br 188
(k 8 23 0xab9ca2da478932ca4148383699940c2bcb295915d54c979de65430c30ce515e52867877a4e6282e8a536466c4895914a2dc459522463cccb052a5e52c919731523644b9271724cc2a8cf20a22c839031cc32c2445d95e25cb58a12062946c8b734c4bc2acbf8ac94f33c978d340c40ca116e24c33cd90cf47c2e4b79de16ea994b09f0b593f34caf48c4cccb11f0ab2de57854cbb364a5857996314f30af94a5acd28b7103564499871594fc2accb24652cd3953635b11ca57c85933312534b598f2e64bc558b930e33c294af34c40c6598f41c5b99b1e6364a5a6e0d31ca5545f92f62c5b8c9062a5e7988199e5ac33c274f31ca93885a8e266a58b990328e186a58a920e554c389d54c34d2308f8772eca399b2d616c9186115252c938a98bb2bcef1652ae18a938c31e6564a9857a46a282bd530ab2e657cdba66658458a3a062d614240d933624bcbf9a62d2648f34dda1)
(k 8 19 0x186294a585ca4e2d633c5b8ef2ca2fe9392b1e625665a8a1a63654305747b2951f12f1b957ca69051566a56d1370a552c4ac9d84dcd312e30ca124e1a6394a3a062be3cd2f514276a2a8613e69cad97f286aa897aae14a8f834d2f13e25e818bf23e0ee7989319241409747ce530c40d271053bc316a295d157554828a12bcb968420a0b58b02e9ca0da578cf276234cc84984d11f5bc550bb40c5097218f5bc7510349c1de619031a652b221ca31647852aca8f9650e625d532765142d2778559e633c3ba4e2de6587990328e3253713b06b4dcd311f24e54cb2a8625427ca392730e628678cb2be34c5d9c128647c62a660bb12f5bc549d14cce09691225155505fd3b34c938c90c5394aa8939e67042ec9327e1a66590748c3cc5bcc32864ec999070c340c2aea29de3242465d99628a154b330a47c6dcc8aaa26834ca50da2044e8710c9244176afb2a1ca2a9850a52cca18489562a62094536559))))
(br 97
(br 147
(k 8 21 0x15d23c6283a8e32bc7291e254394c50591b2a29071b640c87ab21762750516f1c6a687290f1b65345c9453425985ca8628a2aca10a109d38d0b0b90770ea294450af1ca2ccbf142172288b5b622ae8582fce347c2e5430515732bed8ab21725b55913a704a19ca184ab9951425a4534c528a51c6c5055bc08a6c56f3657901c87b2de564294915e43f8a32d62e4a18b31de3652304794a2044d9a915625420a26ca55bc48c829422be818b595f654a68cb9032e42856d0d90d920659ab23065a459a5621e2bc23d032fc21eb294750d61191142564ad)
(k 8 21 0x28c38caf0f4a88ab07787795eaea7652c5bca10e33643947710f32c515070af10e29e719762aeb08ab9c6514ef27e1c6ae8adade5dc5084d92e2ac6c8cb08792e67867a0624c5095720632c558b760c5ed3b2ee53c294e31052e456545132206b5a0e20e85a665a428e1c555c8797e818819764ec274ab05592e51cae93f2bc51c810b929e664d3933156678a390f32c17e5c96f61c32c5d8cf5dc2de818b92ae2fc7715d0af10651c20c472ec4593b2665aca59de2ba2eca596e15685832c61c8b55c679330975dca58ad1de69c5b85b97729e2ae2dcef2ec0b24fd7115e2eccc99b2b253cd2a8e71a3e19520a294a10b4adeaa85798a2465c881a7e10e4fd470971fc24cb709d2fc71887a962962ec5789313a77825d032cd2b))
(br 153
(br 172
(k 8 25 0x3c83d9b22445ccdb17732c27d372ae3243a83bc752aab28b984b9275155f0cf2ee55c648bb2ca49c310db21624c9d95712238ce51431375cc1accb2942ecb90af98b2ec4d89727650c658b72ca4dcd30ccaaa6294f12e574af10224c4e89baae5dc36daf28662c5986da0647c32ce31721b6628d327626e324d915541c47cab21645857843cd90912e68193b15512e57871a3e0e51ec2589a6789f0a19ca25c598cb0e6114c910329433c939de2c25349d9972164bc244ef0755dc659760f6364b71452e4554cc98a1761b24b9a62be4dc628b955c6f)
(br 184
(k 6 15 0x678d31b66999e6d8ef2ca4148f882a1e38c36d7725c40c3656b0d93242e93b41c2ec8290724c27c83871a5e5dc6d8b329441ca699628a32d0b0678a514534c77a5e69c515651b632c958c5a9a2ca498b9a16584b7)
(k 8 22 0x2a2c698721e122829551516c4c78b9a161555856b0e32c2ae8ab9552d6978555611552e48f8c5286574938a957d552c249ca59572ba63cb19773425ac6c8a94dcd286c8b5aaad489dade27641c5ed2f0afac2b592b122715450d31bb3865dce32c21563150b1955345489d15d394e89a92dec880e3172ca8e515436c911263155105c96ea68a899220a4c9a928a63d990b95942e4aa8718910552e44c871b4e43c33d8b4bc9b8ca8b942c4e824da1172364e08a92a25aca6a0a20a17297ba20932e45b96b2c647c6c8cb1b6275b10534b963c659a12ae42c549c1206365a9036ce3316a889331e5bc5b9a93424a8a69731b2414499ca173534b5ac231e5acd08cb514664369a10c2244498cb0648daa287532a5dce09611b6b2af211f4bc4bcb928662cb589316e4ecdc84bd5f5bc4154512f0635e4658b71143648294215120e5ac5ba0a45961216594a5)))
(br 69
(k 8 33 0x8195f26ea387329e5dc4799655c4a87f17636432c4b8953cc4dcb730e15e5589d0a32e4314991661429385791f32451c5b9b61775ac498db29e24e2bc5d93f29e36455192514314a18b1a3eac9711962ba11f21d792d2274ac94527e4dc4d94f51c5b97e2ae49c648bf28a3166da1e15228c5d8db2d63250b137156244438b916e2bc5fa0e11e1c68f87716e28a648bf1b2778c5a761deb08d305fa962dcbd8cb1e617e47ccc953152a79371b615e26e488b914f1ccb0a7e1de518838cb14b2fcd30e31a65d853d451e63bc409592c234c53cb943c28a4788710218a5c8d30ef1961ca2ecbda3e2bcc887b3625acc39c60d33bcab1472e64fc9dac215e58cd096b2f60c2699610f62a53757415e628911732fc779610af3252748c544659633262fc57c7315f5845190324e5c52b)
(br 176
(k 0 0 0x0)
(br 76
(k 8 24 0x4bc5b98a34c4bc33c69a8a24c6da062fc172aa895142578d9069a9e25eaeaae3624ec8795528e40cae8d92ca1d53705f9723151f0bda5ee085b89d21e1734bc8190f34c2ca5ca0e21e34d3b1e6172778b28ea1a62e42c90724404147ce51a62e43f9692de1a6a289527e27e5790f103574cf08f9ca6cae2045514b287b16d3145cb2a0972de979071522de6d96d1e63bc93903122958728d30819575ac9f93721ea294b2ba19e55d6d2e60cf1cc9f88732655cb78b929e1e43f84d13a2fd1f14536428a534c286f126979231b22fc9105c9de26c578731b25b4b9a56a884e90f28e2bc439570af2e47988d4bc859050af1723b9655142e52310f11a168819ca15e3a855d2f14651cb28b9314254728af24c3145c942147514d905f9728f8368598b20ee4789b1b62bc9787197e34c47d23172234a289324579)
(k 7 18 0x6c9a616e718ef0d325c34d7734e2baa38698ef48c2fc8fa7e1c66781c697b0e818679034ec40d6f0d320683840caf2de4fc4ba6e1a65bc8389719240c9b8cb43c09738d7921e51c5284f8db12a26caf1421dc514d90bb47c648d89723bd2710b26e2e557)))))))
(br 188
(k 8 29 0x34c8b8ab13e23c8785183ea0e5544b95e0fa8b88f1669989f1c612ccf19214733c8b8bb10e2948da0626ea1899a1628449819e51c4789343c2ec3da0e11e858d904da062ed1716b22c51c679c621e51a6622e6994b13750c5c4c196b28646c85a9e6584f9035b432c7197e55c072718729a6918265372ba2ecf30cf0ee0c2838bf19638cb69571e661851ca68b333a594192b2ad6998d31c62ac5f8cf2da55cef2a617b0c6554a889b13e2fcd320e364558b30d92ec8583e8ee0fa14f40cc591b51c1ccd933c246294bf12e33cf30d945c40c3e8b31363cc5b90b14a2fc3795732417e7192628428c699de9784cc6c8378b98fa43c53cc926667a0628e778cbaae29a51ca109f29440d7d0bb17c91881a5e2dc3642982294f2bc5597d34222c4d889176184978993cc30c8b8878c922e1843688b9ca2345d99ed881eccf41c1ca6788b42d27)
(br 176
(k 7 21 0x14307997e41d4f0ab8e69f8a313f25c16e91aba2d6878a799e256818364b719e40c5090717e28e37a4e1a624c52cc93bc5d834c8b2569d871891a7e27e6981f9e655caf85fa0650c658b599e29aae95103f4ec5450f30c2fe53d071722cd6f14b51c5f8c91de13a3085c98660c3255b4ac34d5d24e23c678c5a0619e9f9431034dd17)
(k 8 32 0x1b15a44ac5a4d32068b8990b88e2618b2a7e24e5295d1171962cd230d950c4fc83aa227e8d834d171969d8a10575711f4b593b2ae1b4529990b27041c4e08de0c453d512de16f2bed09712ae40d173122852f14f2249b84c8b9a6632c57d7b1726a4c493f13330ca995d15d63c958a11048d90f10e27c3e8b70731c4a78b317e324798ef2861644995309987316e34cd9126978518d3176184b912f55c53c9996b2f646c55d475745084ad1b15650c3995f2a6658af9861de36453d2f2965cc5d90f14f41c508cb48d7107192b2a6396a7ae242c5f9692ae266839236044fc9592f2669d8999072162fc618ef10224ca397f27e50c51d571716249d9232b68b8659814dd550658554b1a56364d336240d170d933cb985f93238c32cc32b615b45d6510746c46c6197250c4ad3f0859874bc8b9815742cad894753d9d))))))))))
(br 147
(br 176
(br 97
(br 108
(br 113
(k 7 20 0x17e30e838858a1a363cc83a8a30e9592303d8bb2864fc9287741d39256af98d32e54cb193b3665a4be93328641c2a8f31caa68868869ce42d3505389d2c64ad0d17e41c8584e90723c3c8b328624a9c88592b3955b1232c69e8176ac9ce42cab)
(k 8 26 0x5f492a668386b13627a878ab1255e4a293515f4142f68796620e5d94740c4e45994729a4d48baa620e4fc7294729a8d94b10748c33ca2a1617e28ab786b28e1023ea561454ac5149eace2169f94729a1669c89e99e166879e60a2a964fc5fb125bcac9472665344cd071334e491895a1e5e54f1a931a2ce87a1a28a1e68293d5b41e64149d2726145387910f3945594527e2fc9191b256a181f48296533c8b91b2461d4a38e526a50d29092a8a2cc2851b21614e4797925243c4fd4329443c43c4790d166a189b10d5b44f52320641420d1b27e166bf88d8ee165644a298320a4f48ba5616613f20d2b19e9284188790d4ad4f04b12b1ac5595b0fe46c5d8a357c23c1c49d1631f44384ea561e44d97e21a19c7296f2b25e45f9232bce7))
(br 115
(br 149
(k 7 30 0x1a74ecbb94d1721ad4316e5ac9a9251b613abf892ab625c7295f27e21aa78868bfa7a5787716a2865349aa662be8d8508fa2fc31a228bf2764cc798ad206494a1a8e29629443547022983435452a62b4c69252724ec9993d38c2bc4a8a520a49499a320ab45c1dc4a9451021c50d24a46c5b89ea8e27281905232628398ab2064cc8c90522e314b3)
(br 89
(k 6 15 0x3bc58d0d2323cc56c3933234a818b713524a9993a24a4b8c51c609d43c63cbd95d514b585315656c5f96d00d45c45d2511721e81a7a8b90f1721f4c28c514a574a293926a22e928db24638d57)
(br 171
(k 6 20 0xada7a4653b3bc408f317624a2087d24608112a294a293a48d430ef3142bc5314328e5f85fa0636c51c9a8af12a8d853c8f25c494b50af0af3029294f27a4e4b18bb38c17e9292912a43ce5)
(br 119
(k 7 23 0x21e50ae69d94b10e338cc8950aaac84a8a233c798a32464cc306869af4a43c9391870fe9e8a3a4a0ba5f82545b46b4f48693945c4d4b6a0a199274278db1561fc3c93f0954a49c8a320aa1879838b0a19cb58793141d49a8a6a1e4e4b514d14d28ad78bb1055e4b68bf12a28a579252b228e514791795a519)
(k 8 23 0x5a84f14a20414ce504f2bc5189712a20ccc84d84b8a6a782790e28a918bb26608b90513cb594b2fd3d11912a4e4a287210256443d3d1b62324d85da722325f9052362d44aa86123274928a32362d457942057a3216aa3b5e3145094f15a4d49c93d176718464478db27246d43020d472744793f1834e41696314a0f42ec4ed391b62542e9632bce304a89e08c411392d4176a3860ce320c9c87184636c5308b272306578d628c116479361993064e9232c612a578918ba09e6497e868a785a97e3b81893918a534a38952521f45a84929e60451c295392523144a8a30392d45345ab628682fd2340c1c6919431e4434a2a324156d)))))
(br 129
(k 8 26 0x534438bb2ae5bc5c89aa162fc9f94709d42c9d9b125636ca3a1e14c359230ee28a246b385d1b62e44a8c511e55cbf2d217e5782cd0b2f68b84783088f26a0c49c8b3394a70af2842169592328c5da7a17e45c919470fa314394af1924145d93929e2d55b0bf46c5a44f4bf16a4ec828ad93d2bc5d84799e54c312a2a9e32abe853ca14d433c9d8a10794f48b96914e598d49451594f539266928b48b593f29a3ccb19571b65653d3021e63e8bb16a51ca7af20f215e2d53312b274bc94710e10e3084b976254598b291727e51c95895166cc818ad218a29c5994533c324bf4645d40f29e93b43c3e84da7228a508478a710e54ca789717e1f4d194d31a464951392d49f8bc9af10f33c23cbb4d44e499a4a2ce2841acaf5fc4e4531531234e57309ea6a534a2a5621e2ed630af3245e4958e091ead85189c9562849589b29a19c1d48f16a58c5c91b0954644096f31507)
(br 87
(k 8 26 0x83a6658c8b9871874343f8ab10f2e62553d13b21e798b296b464ef0b1a0e28a8b87f0c54647283da1e2f68687759c3cd4f0ef26a29c8c90f21a1cc99a5625211e3cd3d0d62ae4a8df87227686899aa6276b6899a3253c9597621e4ec8696b232a38949b61194cca392926a1164790d21e5a4838fa0b3aa64f4ef20e5fa1abb91e51ca6877a324f49283da2e5e44f45b2fa2743f94f0de29c5f855a5621caf8830faad822ed389aa76254828a2b022ac11687a5218a2ad393bcab8bb48c4a49d83e8db51c869172b641d1b04cc9d20a4641f46329e1746289712a4185310f1ac7294722e46c7999e2762768694f30e144a695324a4cc60483ac657c4cc9da324fc4654714521a51c8ca4614223c7916721a51c53983153276678bf2d257ca78db4e428e4d51b28a464559532764e52b1ca14556412d332d251cb78a127260cf31234f4e3)
(k 8 29 0x22d0752d3b2ecef27e1e4a78f31661f47719e1454643e93a1cc27483a0a4ac16916cef19e4388392e20e2ec269192862cc3e8ad27e26c4e9b61768d84796e2365f8a7095a364ece50478c54ec4e9432be4ac5f94f27e46c398b714e25d170e50e51b63b89d42c2325994343c1763328796341c2ece328e50c2ac274e327e9c83d98327e23c5b89d43421e4a4559de51c5b97910748cae94f55c4e45346113ab68878b74ac1e4254e325c41c43c9193a8284e8e311e4153d0e31f451d2513d3cc2ec8393b24a314559052523cd1b04e9e636c83a1625649453d0d2be1cc878b32864f48591b27e25d1704ea7641c478792ca2e43e94520a46c3993d10738c4b8b70e355c8590e29ca111920a42c538971e63f80825bd0d0ee1b6838b90aa4d4828439474ac5bd2503c8478ce494ef29c9e93b2841de1dc4a5070ef4ac9293d27650879144ac8970fa20e5b89fa364648587f1e633ca3)))))
(br 87
(br 98
(k 8 27 0x1924f48b9de19c3dd1b2ac48c95a1a22e948378e653c8191911b28a3dc2ad3933c40d470ef4cc33c4793624a2464944951b12b2550311b4644f8b92522ac13e8c87215623c4f12311e294ac93913e53d0d12b3bcab9ce17e33ce513725613653a1e29e39c9992b2dc46d471475142293b0a95349e96f08e9585f2b21ec46cef0ef2ac464b50ab4e44ad0317323246c8f11b29c51d3314f13691882a521368789c93f1735149e95714e4ec3d8ab20643d670a733cf3057d1b21cb38b527e33c9995314739c302a3967106a6892ab20de5589588b4e449420cab2567788c92b40c465291194dc1ce8687329a55cc896926e40c94a9e394183565391595f49f94f21a4a48d9692325345ba0e2b24e5230a2a325ec229672a631e604b99531f4919332ae4a44953b12a2acac93f1de53c9c9e64f4e3)
(br 103
(k 8 24 0x38ca3a3236c59d3b11b4fcac96315627c7d12a3945d95b0aca8e3584ed2541c464ae9474cc40ca9967236574c389f1ee2ecaf8e71b64cca794720a9a86d8a6a6656c9f9471ca46c82a5231655ca28bb2762ce9993f28e5acae94f2da3dcad8db1e69c829d054f440c9e85397228cab8bb1b62744da1e11b116644e31564ec58d072ce20e6493313e0b9a668397631a8c88dabe236538a79073dc0ea719b643d0d0a993326d1709aa364f49d90527243d37)
(br 100
(k 8 28 0x1f4ac8b90e64e45d94f0db43c4ed3305291b2be21c87a1a5f86da4629c4944d8a69995b12362c1f85088e14414c6310d5e44189194e21c9591b3bc4ac739460a736d6706d8a328a868b91de574999233dc4953710d0a92951920a133123434bb20a1427b91914e1f51704f9de8383884da2e4cc6d8a917e1f42489d10d1de4644d8f619cab10f1de9e88d8bb1173dc9e91920a41c878a3266394528a723c46446423d1b0fa4152527e53436c7793611eb9845d254e4365c12ae27e1dc1f5472664652b11723255c9f87d5e42663e92329a46567095a2e9e877a1e11b23cc39190fa2e4a71591427b9e612b2eca390709759d03)
(k 8 28 0x9197d1b2869590ce4e4b4a9e2ac2e65d50d574b586da1e21a8b8868869b648c458d621a4d81566c88b2ed3d20a12a8c93720e0fe36c21c4da364648390508745c4584f0db1ec224b749445c8f20629c3e8b515318b2ea2d451cdb464b39812e636438d4f12529e7b9050e31ce9a85da06145464818ab14f59d2b2520e348d3d26e1c64ad3911b2464fc52a2e2321768d92b11951c829de20a7284dc6b0fa878494f741c12a5d86daae20c9f92b2722ae43853c6714a494ae9ce03a9c66dabe2462ecd911b26c38d7308d9b6a989295628e8787791b1ec46d171632a645c3d9ee1ce1c68d91e41d0d2fc5188b91b206464958a716a1f4f3))))
(br 77
(br 108
(k 8 33 0x56c631ce5f94d2721ee5995d2524dc20c7f2a650c9e8ef0e748c9d83e8b30fe7985b9460e71054ad251e6564a19232165d85f92a43c43c5da661ee8385f94e4d4998b320a5944a98d29a3bc8db066bc9f94711b4a49c89991b4349e88590d236414a3a8a1769d9430b320e434a391b27250cf71ce24a564829e624a28a4eca388daca39c4a899a0e26686985286c18a7b5e53453d292721e47d1336644cca293732a6bc738bb27a3bca1aba28a4a4a393927a50c9d8f35b41f4b390d266538274952161fcaea1e678779330bf42c4954511b4dc828672ba5b4918a71ce4f4a18f32ac24ac190726629c39d2b40c5b4e3)
(br 83
(k 6 30 0x3949c9672864cc8c87b1e64ac56848c8398a40864a8e2d4859291031dc36cab20a45c879731371cc8691b17e2945c8f71de2dc46ce3)
(br 115
(k 8 27 0x3146054d0a7a1a13a114c91e6a285d9c62763a8a7a5218a82845a6e50c728b50a2a1a9c8b927a1c64e4ac8ac9e61925fd3b1ca41451cbf20617e628519b62d525059a461de5d8cf23650c79a2e0ba2a89532a594232b22b43e85d94a1d462891a723dc50ccf15623233cf307d38c9b84e44f4bb45d030ef119514719372868d89c8a2976ae85f91b41436c6288da2e94891845aba5185d89ea067285d8db27648c4a8ab29e3947985d1462dcac93720645cb55b418b53422d4716b4d4a9859a4a2dcbf1ca4e48185990d1eead819259a2e9e8f315625c5a8db10f1032fc6d83396a394798a696e41443d3d3152b)
(k 8 24 0x1c62da799172469d94f0fe27c838b509f2dc41cdb0f316e878518f61665d85b89d9b645c770db664574878e31764948b9990f61dc5a8b75cc12e6d8678db3062ed3b0f35b4c917e5f98313a4fcd787990753c9985f96a17e378771071fc4fca32da46c574ab10e23c5c9171661b671a060c913e2eca107d2dd2b08698a1f45a879a4a1fc9191b22e5345c9052524d45987999e4645f9ee13323619e22cbb4ec92879b0648c7189ca5636c3d8a316a2fcef))))
(br 67
(br 108
(k 7 20 0x4aa4a8d8ab0bf0e750d1712e27c2ed3b125574564918bb40c50d0512542c3bc7b0bb43c45c4f8ef3cc1ec928599923e85d94612538c9f90f0fe2ccb720e1e67b8558b71ee3cca710710b26e2fc42d0714e515251254f43ccef125574a1853a1e236868378b32eccf)
(br 103
(k 8 20 0x26e3bc1f4a7a164798710b2cc3597902328c41c9da361253944a8b32c61e45498738c4943ea3251c2ec5fa8617e53d5d21e0d64ba060672fc728bb1ee43c40cb91e61525990d0be4dc628951de45846d0316e10c4a8f313722ca708b1593cc5f8e52c66a4b698126a2328393913943c7b92921a4dc7796a17e4dc9f9592861c69c93d09d9e627c9f8a917650caca324d44944b14340c4654f11b4145342793566453cb297d5b453c928379761c87996a43ce7)
(k 8 30 0xab22eab8ee13d19256c4aa2e1165690d0a93142b4e526e16627c5585997e33819c3897e7185f895274478204ab3cce701e6629392a4e721e4149a90d2161ce46cbf15d27c3dd250fe2e47d1452cc9b9052b24fc9c93512a2567b89d15a2fc4789f0c550c9485489738ce70f646c85a9e1c63dca720e053c8b0c545c8c92b13e5485997e7392514e51c5c8f73bc314b70e312e508284e328627c838ef1ce2ec5b9460ad1562a4a19ce42c46d4f27e1ec6348f12a25c4f8a121e41ca38a314e3cd0309b9562dcb5)))
(br 108
(k 5 21 0x1ca46cb192945c4b97628c17659a0a1e439c8f2464dc5b90727e27448ce321e42c7b87d)
(br 90
(k 5 11 0x25241c8c83a9c650c318891420f63a85d17e13a309b65d91711e0b6518f3)
(br 92
(k 8 32 0x5d9171c62948339c3b86d2fc2ecab13e4cc5b90b16629c878a114616e40cf320e17e7b853a761763f8738b716623246c3f94d11223ce70de4dc839432b2294368a711642ca398a7b90f15a4d44689d14228c5d8f325c2ecef05094622cad87f12e4d4a189f276232232739662ac778778599ce14a3b8e50f323c4652b2b22569a847a4a42cbb12b60421e5d95926a1f4828ab14e8187397e41c464274478a314e22c508c27b9920ac8b642c4d50321e51c1c42108f32440d432744f84f8ba0aa4084b9121ac558a189d2b4274359431b453c495030c9464718b71f4176a288b15616c858b31036349488196720e4fc9b9474947f0f31de41c9990b2862ccf718a29ccf)
(k 8 26 0x13e10d1b65d859abe4143953727a4a411630a0e2043c8f32843249d0fa23c274bf0bf38c38c5f96e2a43ccc51460ce284ac90b2ba4dc6293f28627c378950db4cc5485b1251767183b8fa23c314b305b45d3b11728e3dc3f93926a4941f8752364342cc23ce32724345493d2ba1fcbf12e2761d4434b32c650c2fd1724617e36d1b12b1de45850a7a0ea45d330e32b4bb050a7a728398950fa25c4189f2862b447a1e07526e649430fa46ca31173cc9d94528e574448972a44787d29e2768c9390f24dc2a43f1e638c3f8bf0ea46c9298a1b6314b70bf176829ce192394a7))))))))
(br 200
(br 140
(br 150
(k 8 26 0x20c2d49511f0529ce5d93b11f25cac8b527a12a2feb483111b2443387b1362d4e30caa3e53c7396e15e53838c5794f58d0708116e478a192b43c8b88d95a1220d65da06618528953dc5488f8e331a5981865d9c69288191b053ac6174e30f6434bb95311e2645ad2916e1ce8f8a1a0e2b27b86d93e09f3dc719251b6958958f725c3dd170af1b639c478958e32748b9072066185295913f3dcad0db21a8797e020ca54a4a993b296534c689594611e47d5910f2cc29c5787f29e929862a4f30a9a0647cc31531d4818a727a2650f09d1f4cc85da525b46650d29620e8d85d8c7a36db8ac89137ac68ac8ba2dc2bc8789b36c54d2506da1e40c9f1c629e1c64a94b0914942292904a2f25a8aca9a14f5351f091102a19e61863dc5a57527a1e4cc9652525699e1462ecb9)
(br 178
(br 157
(k 7 20 0x25261d6929a55c9989124a1c6c68d5ade1e6d398b0ab45c2950d087879b0ed29d524a58d5316746c294d49232d24f43cd535d41dea6a5632e654b19d508a5d4e48b3a4a2949e92b324564cd96336e31ac391735a54cea9c92564f56d0a520a324b9)
(k 8 30 0xbf564d39052ea2e456481a866d44e8cf2b619ec597d236434b38c5abe19e50d1708fab2315530b1a3e54cb395f22e414628a316a2e4568772062babe91b21a6183e88d8db0a21f4bf83a8f330c5f922314548b72d22e54d16f13d5641d4b6a9a2869299215d3cc5c8c336e5f46d892aa65346551b3aa59d4f16f17554cbea1e11b2be54d1f52c324928f32fa2b4b789d2ae48c878a57241f428636d692a663d6321e30a579a93aa94829c64a9a61cb78b722e1ce5f8b90ee5b457a566344f42ec2d1292941d4a698641420a9e96d1041d5872d60ea58d172a60ba5c8408b93142e47d21e13a9598d6644f42ea9e9875bc564e318a24a6187d16f22e3c97d08fb4a22c838f730e56c6299b3165bcc297d2561e42957554c24abaa9e754e484eb1a4346952909b0fa54c958f71de41c4e97919e0e74a4c319250c8191f20acc85285198a5c83cd5752d33))
(br 234
(k 5 19 0x33c5b4559e633c6d922075244e31862545c8c51836642d6b693a2da54a7a4a42a47d16a294a997d)
(br 38
(k 8 33 0x2660ab0ab1c636caf24a48a7a4347b847ccf19220e61a36102a989921a40c30cdb306634bc85d0994f463ce32fa4886d8f2094229d153424492b0a08fb523a957206cc8a68fa20a4e8a9029ce30f2a699712e27c3b9572de3dc99810a3e23c3788713a2d6c6848ba21ee5f9a108fb2a434b71955e4b50168811f4c504d97643c5688f09f0e34ac6790f2f23e98531a56cb79a127ab484883dd2508f53d7d125204ab9690af1d4a591f0e34ec5a53f1532c61ee558ae9c655c62871ad24fc5485a1734ccad9872ae47ca593f0ea745c50e35340f75749f99e3142e9572d436c718f72de5e4b997d24655c73a1a16921c2d49115e4bc9db0a0a938c648c34f42fc9d038d4d0ea62b1aac818a998b7a762665d94b27e24aa19790e73dc8f84ea7a634868ca96aac9b52ea234ccb7a0db1c63cc7d27a9481e8ab2964349d98526648c6193d13d2ec5355d36a0bb535752b22ba489031c61b4b9)
(br 146
(k 7 21 0xc913a38c9138ce35e4598bc9922fc4ed4b29e1cea18bc8e340c4ed67564628622b24ec5793f1595bc648fa122da82444e862c5850d595f40e315939c8393b2ae2aeb18b34cc5f82c6ac9e6b78c50c45654327e5d495aa62ac4151b0ac9ce7b8a5)
(br 74
(k 0 0 0x0)
(br 82
(k 4 7 0x1c655ca7929172434be953)
(br 10
(k 6 21 0x4c89d0ee2bc538bf1d45750315a48853db926c20969186102948b697211462a7a18ac287d2fa5640911b62fc63ccf654c6862174228991ad274bc8c536a5d4b5)
(br 24
(k 8 32 0x18627e95a9a02d98646cb192b5345989f1eea19231b62ae97857a662da30c798579b62b671aea274cd98d22e2b65496918731aac88fb06a685dade4cd3b07515e1757309117673838ccf11e30d3d0e327a33c33c738af2ec9b0c31765b87389b15947cbf2fa15930c4510f1e6274c68c31c64ccba96d2564ed030288be99e488b717e8285a8b68db2fa43cc34a40772d46b2ae2dc7392f2765a44ed0f33216a958799b629ac6833d4d56c1b85137a1a514d3cc73a3e634bc95d5b44f96f2663dc2dab4a522765489b08185d2d4bf1f414eb78db1ce30c06d8eaad8519ce30d7516d47c4e85d27aa69032fa094228a92b2648ba90d2564ccae830d3b20a34aac92b31a6647b8b72524bd4d11a11a9e97d1051144db0a12248c4f4bf2fa204648ad2e44ec6545c92f13e43c7994b1694ec2e5575342e53d13d6f4c5)
(k 7 22 0x2be4bd5d1522cc5c98b22e20aab92930a31495894a9e50c414e70bb40c2453b2fa54c3e8b503d0e71750c30c310f33cb56551f0b53dcbe8c924422854c7d4144147bb322f2e88ae92f19e5b5a907b9225c8bcb1a09138c229851729e9291a93154d))))))))))
(br 148
(br 131
(k 8 27 0x2ce208e316536c3c89d30c4e42bc718826293516a15e5b8bf0bf3dca1830c4147c0b6a764cc8d95e2344116a27c5699e06713d2ec55c36c2d4e446cbf15727c5698d5b4272b6965534cab520c30f45b8519b615e4a8f704a414a10b529e36c878579761573bc2ae479421425b87910e0ea4b87793a1b68784e4e316e5784ecbb2fe61ccaa3e15e43ccf30c53467a662a85690f2720bf4e436d0f2ce50d4d13e4f44d02ec6192a27c9c99e28c778619c6174b282d0c31d41d52306799530c518f717e3bc8716e6c89685b4bb30c9f9532665793d11e21c979231361e44b93f2a650c548a33bc6c821c9e976b184f0ef2b44cc9f0db3140e330c5aada9c8779391bc538f717e528618a525a5344f9631ee27447c9a99e314b9)
(br 143
(k 7 22 0x10b14333caba0a46c4f50b0a74fd6b10b27c27e8d93d2bc3bd3b16b2fc33d350728de4ece70bf3dc534a790b26a61c798b938c2ae7987717e3dc738e31723e81e6678ef46c9e93b1ee38c86872a164d46cb1e0c53cc728ba1e662c29d3f2962ec55c85a7a046739351ee27c5c873ab65b89a8a687d3ccbe896ab68789e93b2b655ca59431053bcc589f2be13d3ccc51ca594be858cc34344f53517e3dca505a8e52ae4d4c314a5a47993d0c353d39)
(k 8 25 0x8ba462ec48cc32965a46da7a4d4af94d2a659cb18a694b19515e9e8c1aa629e738b90b38bf3bcb595f61c9692f43c1e62da61a7a6c853c82a46ad8918d90ef2ec7296325aa1848cef4ec5a81ed0f27655c56d4d4cc30c6d99e3dc7181231d4e71b665c3145fa1e3dd651bb14d2fc9d93f2fe65c43c7d36a634950c52664f830ce71ee43c9997d2f23157316d6143bc5095b29404114a619572ece30209855b4529b54e45b408ab68bb2fa6c53914e4cc50d1721e5a85297217e38cad8b907d4e53543465426c61853a5a48cbf96950c578798fa4d453cb946c55c508b51521865d89e97e1f46c89699e5f4c09672763dd0b)))
(br 156
(br 113
(k 8 25 0x16e1861f5870e2ac9ce0f4be8ac8619ce284ab0b725456c628a31562ecef25e2b65f5350ad9de55c578b712e254529252be6d8c0a6624a36c999ee868a70acb062760a6819872861cc4387b47cc696f15956c4d8db16e0ab5644c9a1244cf10d286968bda9e1569e96924627616a29e5791f276618ad0ea6d4728a78c521c26c458ab27636ccf0c548c60c678b3ab69a86194e19e5349ea660c34ec6798b1b64fca98b516e61d25077092ab2679220af564538a116a274a508fb465dc55899a4660caf86d9b93060c5870c314ca794309a0c3604a11ca2769292f2065da0e1563cca695f16e48cad94f12a1250e23cc9f8ab564a692330c5987d25e394819b2153434618db14e3dc4c96927a176af88fa9a2dc5352b10d4d4a792f2b648cbf)
(br 134
(k 7 25 0x2b2b68ef26a14ac28de8f633cd78a189b60c96830d5941c564c52ae29d3b2be0ee878acafa21e26d4d0c32cc26d170ef08f9dea6a660aea76928aca866c8969733dc3bc61857d070cf26c96ab6276d492510750cdb0db2fc15b4d47b8a539c998c91b24952b)
(k 8 25 0x20e1ee5349d15b43c50c6d8f321e534cf0a9a0e778a9b16664998b392220ebe92304e8b39ee56ca692d11629d0756448cc512b0f33dd171335749e96d13d0af30ca78b797d3cc5f88399e186ab92d10f39c4944cd3d1668b8b78f720e9d91e24a0c556c9298b14258cb59171766bc3e9732d2574a1aa681817e264509b514a819864d4bd89f0839764d4b599e2dd7d1ee3bc7393d2d226a5650f0cf62c495432b64e93b47c41448d3d1ce3bc958db1593dc5b54d073a0abe84cd7d28654cb485655361c5094d2da83895881a4a3e899923286574b592b1eead82d63cd4d10e49441cb195f37e4fc5aab22257d28656c4acb99a52be5ac5f5352ba2ccc39632b650c9ea663dc33d3b0fa3bc7396f47cab)))
(br 188
(br 146
(k 8 19 0x9794b2a645ca18a91434b445d651e639595083a6655c8f886a5a40c5781d4e322e9e84393d15e4b47287b2a46c535286ac8778e30bf40c20e548a5a1a6d88b86d93e15e6498a1b616e478e33cc0f6b48e30fa58c8683fb626189f97d1c64f454cbb364a50e32164345591b29c4349a89aa161c6978f71ce19e5953f10b3cc57517061ab240d2d2b24d430d1f31a594e1a061ca858c922e216c58b9a664fc2ad4b1de9e872873a2e32461a862ae54c2ba9a90725a5d51f21638c6ca364888690b3165a4ae9572665bc8295f07d4d581)
(br 98
(k 6 15 0x12e5c8a18b93cc5590f2bc58ce310f2164b838c4b8e72e4e50af29438c728b691e54a7a27a2959516a564c087d)
(br 150
(k 8 26 0x919653364bcb18f31c6186394d08e326a59cd89812ca3dd590bf42c42d5736a2fea68b7ab63645acab8bf26a8d847cbf62c534aca96206a188594d2b66d836d4d244a797b31e50cb51575dc9f93d2da69433d2f13d5bc919590bb2b4cc85d94d59436c7ba6a1c648c8d94b1eebf830ca52e42e49f0e314a6c8558a58ac8af534cf1765b4b18b7a163642fd2314a2dc5c9ca83827aacade25ea194d2ca878ad89f9c61866d91f2e617e839351721767b8cf2ae43d0d)
(br 108
(k 6 35 0xde92f29e6c4b39872c64fca190522e69ca58cab16664ad98d24633279882ada42c7b9071de5a4ae98105d294da96510738c3e97d2a646c65475)
(br 154
(k 8 23 0x838839861f430d1f27a0b7a0e56cc340c284b70c32e65942890b2b216a8f8f71521f4539c606da469e8ef1925f85351b39c2e63bc99a3e868718bf0c340c738db21a59c8d83bd1f21a26c5c92f24639c4f8919ee4f4718db17f59cac95d10753d9b11b4fcaf19e574be96f15e4889b156594529592b61732366795f41c8287729648c5bc8d97d16e52cac8af246414c30bf3dc2ec9e9b61751c68f8a715e41cb90c92842e42fc9119e2acac9ce728579591426546d8bf20e0e72e54f2d61cea697d2ca06c5035acb995916e28c59a3ea99670648ca986999de332206398fa2a65ec978e714e62c5b9672462fc8f29609547d0b1234350f)
(k 8 29 0x624f328640c85872a9e48cb90ea25442c9798938c6e5751572aca69954f431652a9620a549672b654c38cc58a68ea2948d8a7ade2aeb189ea9659cad8d09232541d55310350c739225f43943bd050ea3dc85897ade36c4f4e32ce27a4151f0afa7a48cab17575414a189892ded291b2b614aa59b52fa54d5d1332d42463bc7989199241c5bcc314f36c7190b0a5143414b798747d3d0619424a95b2a60e74f54b16ab6833238c8ba7ab68728a526646c798911925c8829171562448194b146574be91b30cb3863d3d654ad95316ab29810c91f40819869194b1b63bd3d20e22e6490b1ee27a6787d2ce56c5ad1f16a9f823e0ba1225285109a154458ab08a1b5030c40e33949120e43caf1ce0ba54a7a34aca95b25e2d4a5881a8654cbe8952ca60559))))))
(br 172
(br 146
(k 8 22 0x33d9b30c818af10e2fce52c6206798ef1b65a43cd2f2be5fc2168fa7639c968b194f15a3247292f30e2dc738ef1364ec41cbb4f44ec6294f17e8b83955320ea5842d3d0f352c2b8af1b65fca7935266206628b19732964bc558db29e364bf8c541c41cad041a0e23cbb38cf32c625c9787f13e4ec5287990e52c778e730e4ccc193d13636c618f71caa18618a191f3065bc5b8c519e57c859c62bc2c6b98ef0718ef5cc979172165d8db1733dc5cc718c51867386dabe9d8bf87198316655cb3ac636d2d02c99e15e6d93e0c94ec6787d14a31438cc30cf192858e705d8c9364528c325a248db0f238836c618c92ce4bcbb36233d350db20e42cb79671fc2ec719632861fc6d8af54d0d)
(br 190
(k 4 8 0x61ab67393f2ae27e188d90ba2344fc95)
(br 150
(k 7 23 0x14b33ca696714e56c879351ee39c579a72762a681887a9e21e32a9e9af2164ec598bf5bc91827e4d4878b35bd0319b54c718f72964ed650a9a1e6c8879b6011ce359c5691f30c6d8f71352de678619720b7a068fad623e53a0e13f1768388b16e2ca2eccf16636c36d232ae54ca585fcc339c7b84fce32ae8f96d0cf2c6b58b693e2e65fd350db43d0d067973434819671728b8719670832cce5)
(br 108
(k 6 23 0x2cc4798633c778e35bcad8532d65949194321a11e434b497329648d0721627a8b8a711710d534b49b1332634ae96524642cab0fa21a694de86f17e1f47104a986394568cf22e29c2087d6143a953)
(k 8 23 0x5484ec4109f39cb515e57cab96721e22e9e887b4a23e4ed0b0529668188b95721e42c6282c93a728314e30e347d07058ce76544ed0f2be55c5792a36235e11ed88e7394b489518a0a841c799731ce9e9032163dc4f51f30a2dc5f8895b448c8b90f13f274b58598ef2acad8b798541ca1aca15716f2be36c55a0661485a7a15b4f50707198aa785798f4fc0c48196b1de22c9f93339cb391f10d50c3e98112acc82942e86d15a3940c4894f4268729022344e852b9a199294551432443e9812e4a98af8cf10f5bc9f8f72b619e29eb3a0e1b68694b0bf95b43487a7619e10e33d6f29e5349da061de2060453251f21641c7793b2e47b8db2ced48538869862d49993d1ce5bcae88fa0655881899a3e41ca58ef13d4ec53cdb69c0ab40c664cf2ba53d1f29648c6d8ef21a2b4c38ccab64fc7baa6ca94f3323dc459af1ce5949e8b923e2cc3e8a716a4ccae8cf17e42c819c60e355c818af39535)))))
(br 146
(k 7 18 0x27eae88faae36c654e331a2b479885a565d5352563646294b1c642c8b98d54cb187191f09f42d2d0c53dc4d438d3b6044bd4f16f12b46d4314b0c5a963e8b587d50c50d050ab2bc62c9d14353c46c9595f4fc4ec8f0af1de58cc78b71b6a98a5a0e2a64ace318161c4fca194ab288f89aa0a42d3d)
(br 150
(k 7 21 0x42d570e3535952ca14e8199927a17e8d85db7a236a78adaea27ab690f09fade5285d97210b36cb5a6a236a188590f12b36c618f30bf45c81aa633c5ac5ccbb0c34ac54d4f08739c4f8f70a53cc4fd7f28629e5bc67a1e25630d6d0a52e4286685952162945b8a73649ea3e11b5941b653c4fac62fc5b96b1034ac9f90f654b785aa5e13b1549f97f4d41c69791b23e27c959775b4cc84db162e507)
(br 108
(k 4 6 0x82ade324b58ef2062eca5)
(br 38
(k 6 20 0x47cbf16a4f48190f20e3cc4f454c71a3e6789a8a9a0661c85a6a8f9991352e47989a9c646c4f53f2960c932a43c819534d54d0ad9c6b39861a921e54c71a3e39c7b98516a2b479aba1768b84ea9e13aa18c5)
(k 8 28 0xe756caf8519ce25c8595729a61a3e2b647825643cc330ea993f296b98ad1362a640dc102ae1897f29a8f986d788f96659c302818b7316838579b614615e5a9ee13b43ccf1a31954ace311f30a23e172c28578fa1727191b15a6187190b19ca10ef10b0b91ee8fa5638cb389f1cf2d45693207d2a657d1f1c666c87957296b288793f17e0fa38c9f92f16e594c38a91ee42cad8bf15a36d53296528618b72be36c9f85ca0e2ac5a8ad19e38c8794e0bf4fc9d8e30b943ca9aba20a23e9596d1e60f317e8f89a99e818189ce2de172528bf12e53c3c8af43c2e42bca52ea255170619032e42551720e5085595236c2e4529052741145790522e23c41c9d05a1d44a8a91b64c83150738c2e45f8a942d3d))))))))))
(br 192
(br 188
(br 146
(k 8 26 0x77937137574839af23e38c818b5ab629c60c819ca364ad97f42c7789b9e639c4b4bfa1a1b256883a661c64dd1f0f345cd39355641e663d0b22eb782848194b42c8f90d22e2b2bf9ad2ea5745693559c4b43dcadb36b484dd0b1b62bcbfaae10b56438d4b3363cc869172b61c696abe26e8288693520a55c3cd37206b289bb1a0d9594ba95d2de41c9695f20a38c8b8779375647995b26629c81ac609b5142951b16b2fc9b96f25a2b48f8e31b6a1871838d8f02e55d38d87346346a58a720a5ec30eaeab636d1b11b45c36d4317b22e6146d9af4b4b98ef11b11752c56d0b51446d6f11756547)
(br 148
(k 8 21 0x6d8ab55c738af4d54747c46ce72b652c9b886aae236829172165f81dd3715483841caf1ce998919471e6b6859cc18bf29655c8290b1caa7a8a23ea1856858d0714f38c868e72fc8b8f34b42fc968f71de43c568e516628c8f8f329c41c29e2ad0547cb385c9c62d48791721a20e998a994f29a3dc99945296858434af36ccf0e326e41ca108790b2dea7896a1a2d6b995b10d4cc5156d087a9e46d472ae23ea186d8ad15e1b68794314265cc696341cc3)
(br 154
(k 8 23 0x1de12330d0710d3dc5f89699e14f3162fcaf14287896a1621648c719b20d953d05050a9e38c838ab216394a707b9de33c6d8b1a5a1b6878b910738d3710d2467383dd3719e142b189b9b219e718a5ae620c568c317654d1b0a295933c8d90524658c6c90b40c53c5748292d2d246c7299e21a8799b14a564b78f713339c77841d4f38c122738bf0f65a47282451b3dcb99071c620a57c5ad0f2b22d2b98729c681843d0320e2dc5287f42d5316f5fc54c85a6e8f96925a8197b16a2ec5b8e70e32fc47cc31362d6c5867a1e23ea985cae629e8296f26642ca58f728a36d47)
(br 163
(k 6 25 0x29ac1ad6145751ee5152d46c4b44535a58c47da316d5bc9998521652cab97311f5a42ca8f9ad38a5346dab625a9195921e45ca995d)
(k 8 24 0x1231ee0a6992998f713343d0d082a8a8d98d043d4f14d20a36d5b514508b52ec41ce50af0c9364f313359c55c7b92356455c4ccd942c534e320618652d1f2c650c41c4dc2cccf394798a6a1e5cc0728c9534cf18683a060db1c6a68cf08a3ccb99762f6a5883ace5b4b185d8579c6264b190f48c2ec1865d9c686830d0319b46c728b91ce3dcb98e310f2fc63d692ce294a597f2da58d1f2e6839371562e46499717e4344dd0f2fe38c798bb14559c3cd691a15b49196342d2d0719074dc7990b29e5fc3945d9c62368f87190730c30cb9534878aca46296b1a5a5ccb396d2ae5749990557c0d92b2a28f721657cb38919de53467933434828e514d43c818f32c65cca1a2e3bd6736c6c8f732e46cb68b31c642ccc9570af41d450e74dc509031e647cc6963286395531590e348cad)))))
(br 134
(br 148
(k 8 27 0x810410bb30c3798d16a4e4478a71d42e8a913a234778f72c65745789b36c478b31462a44e88d2ae29ca50a5224224c391721630cd49372ba5f8999392dc2865f873a723e8578db18667852c91a9e284858b1afa6d4519c9366704b993717659d350a50b53529c94b0826282ec7b8e71b629c7511e6145a89ca6a5586196319e5c82bcdb0508826189715255c5a8a71b20ef41c7d0db2fc67c6d99e1b69c8b943c30c5794f26a47caf9372da4ec9181125d86f105cd36a29a5a82bcdb43cb998d25a2725292a19e0320f45584936c6c88f92d2fc1f4950a54e49f)
(br 172
(k 8 27 0x12517d58cb288fab66dd4311f4b4af8ad8db43c43d7314353cb384b4db4dc5cc5da6a3827053b1c150c6d9352e657c9129e23c5b9372ae43c53afe1b62862549a9761484ecbb1866c8c516b1de11462830d3b47cab94326e29cb395d29e6488393e6349c839c5915e364ab9532ce4948b8c39254ec36d0b13b57cb986da6e2acad98d272315850db0b29187b8e318a33caba8a1b647c29a1732bd3933ce308a2942bc6d97e1ce8b9370cf17e8586d96e17653ca18b19c643827afe0921392bd631521b44391721662833d0b0a515e6d89527c38c778f716e50c33d0b29c42c5a8db1f41466d89690b156719172764898d14313687822d3514a5748b8adaea0943e943272514228c532438d2322402c86ab199e3bc228a52fe2fc8783d1c132462891246634b9)
(k 7 20 0x1ce2fd4d09b2d43bcaf1c658c4ea9a39cdb15b11f4d4750e72564ccf7057c508821d54d286684a998a372b98c494a634928739172ae53445cc50c357c5cccf1b229a57da915f4cc376c29430ce4ad0f073b525fa8a14257c6d8ef23e3dcb1ace1b64cc67820966494529632869b92d04ccc51ee1ee9a8a35342d5373b21a937660d4d256719cd2e659cda94324a2957d)))
(br 146
(k 8 24 0x12b0bb45c7b8cf1b638c628bf8f741c59d0316547c51467a1621625657d354dc4ac9a95e0bb3dd5d0569175748392b634216a598b2b659c8fac60b9a8a8593b2de798958ad9952fe9d97713e3cc8f96326e5952d0728b9514598ef2ca4d4a58f72c62fe7189da3e5f423e5da6636c38c6788f2662cc56a6e3cc13e9da063cc598b915a26cbe99e41c7b8b7072a8a4ec59d374b433d1f1452ec55cdb17e17630cd910725a59c9997d58d0b56455c4cc9ba062bc73879a3e4b4c592b3522848d9171175154f11b1de29c6296f26658c4891f1c62b445d2b1ca22e798a59864b4448db50c0c33cd173162de6784eaca2ac999351595f4778559c636cad8ac8be9123dc958ac9b656c5f5451b22fc6ccc32d21734d5a91452850706d9129ba720ee56ca78af1de28442d732fa39c9692b2ba47cc59352caa38738b729e2ec9c8bf19e47c858b4a6a256b79333b22ae5093728e5d505)
(br 182
(k 8 22 0xe74e49d9a120651c4e51f29a5d46d8a3afa13b2062b6594db2ce3dd39216704a9a0e52c9188594746c2cc6493b2be33ca398b41448ca692b2867780db5353919e8391f20a46c85a6e18a30c142619650b751477a361de41cdb30a1124eca196a2b62cea7a4627647d0b0890d942d370a141456c41d4318a3cc30d1f31a51c9bb821b2285174a5172952b11b39c8f8992965d467861a0a35e9b8a712d28c30cc50ad14a83840a0624447c839232bc0f74ad2d3243bc8393b23e6c48b8c95347297206da5233d3727651c77883a8a1de8294b13948c3654316345c738a3a062ca95ad6079a3e2ecad88da8e51454a5276447c891372d48b8a3a46394ba90329650d5d)
(br 139
(k 6 20 0x14553c1b2a1aca4ecb995d2ea534ad95911e16e9c97e3bcad94532e63c999992de204a38c518642c7994b2ea95903)
(br 148
(k 7 24 0x1b64dc7b104a39670a331441caf1ce4ec29e209ca0f6968b507b29441c5911f1671ec7392d2e64ecbf9476bc1ecb914f3328285c8859371e63d93b5a40f62c8db2ce9c836c4e56741d45087a9a47c9d94514a352b5aba1c158d430db216534ae8551ce47c14a2ce3d88741ca38e71e608c5691f216618859ee03d1ecc52962ba2ba3da0a0f636d372842bc6790b14529e6d8b91e638c36d4d1233dc47d470f750ca70c52162ec5745da3e50c89)
(k 8 26 0xabade2de8795910b2568398d10b56c41cb3aca26aa794729a7395f2d24ecb793736264c38d4d13229c7b9a914252c4d4818f72965356b47c47d3314f2ce47cef0b4a1640c999b231441c8f8818db224b99452d22e640da928e39c36cf71353643646d97620e77829c738af36d2b02ca0e5f87190f2a66187194d12d67cd19731ee4cc738f314d4dc8194715747ca10db0aca6e678b317630ca396f1ce3dc77ad69c821cc32d669ca295f1ce3cc599031de62c8794f48c54c705691b618f41c5f95919e70499a8a1072852317252ca6a862e623ea7aea16f1428394f14a10343d3710251c9190b23e2a6e09751728295d)))))))
(br 216
(br 140
(br 150
(br 93
(k 8 24 0x551c5251841c917186324a50db5342dc8311e564324948db0612944a8ea19230d2b07514a5784789a01695e5f83a99e3246d10d0e628ca992916e494528e311e5649b04a455654ba95a29a14a1d56928acc82948b18621c168970ae0b21c4830e32cc5190d0951924783889a1bc5a4ad0da1e8308a516936cb505644b1d46486f16e20c9483913e1ec3101c94a5c8258c922447c494bc91f21a38c7b22e06b1ecc30de08d91f5347b2b24349d9432d45c838d7524a614a28c901697e5a91e0da5184a8a52b491)
(k 8 22 0xac93d27652c4b94302dcc795e564c338c3cca315a16a30c739b627a929170579c6838534bf16a54c30d1f40c38d4513d0f34a42fc869b68789f05b96b1ce5b51f4ac38cf70912cc3dc738db17e2dcad87d13628a294af0a311418925186648a18a193727652c9e91b11b3dc949e61593ccca96d0aa2ccdb0b52dc1b43e93d2b223ca30aca6e4f8ac9921862bc5590d16659c839032b638c2550f5142d643d4516a2dc6488a15938c28d4527a928519252b4cf15916d3248194d0c930cb9))
(br 38
(br 87
(k 8 27 0x1e65a8ab1361f4514c30de4f4368352fe2a4be92316e58ccc85144388b3cc43ca72c64bc9f93712e628678799862a83d93e1c629cdb0e72fc23e23c468aa5d8534f723e5bc998514c554c9293b17695848cf325627c5d8cf4141d45486d23e3326287b20a6485f9330c338c23cbb023d254ccc90db4dc2ec7ba362362ac7199e0f333cb507b1924149b8ba8ba2643251b11e614bea3e16a324959372665f4c29450752fd0d24438c678c918a1b43889916e174b9)
(k 8 32 0x43c3eaf238cc4a9a0ce1e4f320e4cc3a87d1064fc4589b15612c7185a04b2d50d56462d3d0556642ed232fa07792227c538992d4cc89b36c47d2908751433c27831a6796a488a70ee5488fa0a09140c829450be1543e97f2c61bc43c8721a4ac3b8488b538c7788f98648cdc9292fc5b8c18b70bb2442acc323e17e9590d0ba1d46d88f0fa13ce70ba9221547387d23e648958cf04c9e648c870a91e43b8972661d415d0311f38c39d73186154c50e70f333c5387397648c5b83a91f3246d8b53dc31420a469761b4b9))
(br 24
(br 162
(k 7 19 0x5c90f1b4469233147d2da29c4c87924a5783e92210f15638c3e9461a82e8e71322344890322e5657f04d95e6d84d88a41443c81841d6b2b62646d95e4346492330c39c64861b1e60cb79034ac43cbf0564af1f41e83e8c23244488d05d2445b9052a41461545c97f15eac86185488ab49052565b53b)
(k 8 28 0x6785d95e17428c579922fc618791373dc234e3564d087398f1864ed3d236206678db0a723c9b85d946ac9b50bb38c21a16b4224a9e8b9b322b26a51f0ccb5248c5d438c5793f2449993d206694ca855564169862060e69297e0ac95eba9ee3524f4e71d41e49d88a0ac8ba1a8452a417e47c15e4ecf327e50c5190331a2eccf07530c154ab3a2ac81118d6d44d92b2d45345a815e7994321e678db1862ad59132b48778db13b324b98f714647c4ecb52fa2dc5a4bc93d15a57419248ab26185f88ab685ad4d27ac283aa520912d49d8799a5564b484793e1368785a97e5b4228552566647d07d14d29e54cc30af2fcd097d24629a6483249e986b68a94144f417e4ac599ce40c2e8e31861f43098f27a2dd2523e5b41f54d2e438c5b8c919e2d435248d5d31a5f4ba8552d23249b93d2565785ca0614ed081ce948f36a57906f1b648ca9169494c5))
(br 172
(k 0 0 0x0)
(br 180
(k 0 0 0x0)
(br 60
(k 0 0 0x0)
(br 157
(k 5 13 0x479920de48b1228a5292327e324c68a68ea4cc51525286dc8b5)
(br 143
(k 6 26 0x9485b43e8891320fa8293d664e289eb2a48a9a14e548ad0da6944f5790ba2dcaf97d30a2ba9489e94a4cdb903ab2a6f445897112628951432d4d49a1)
(br 84
(k 7 20 0xb78c514f5f5452be2fa9190d236684515372c64acb68a2a523dc9794b02d0fa08426c5e4be98a4145d8b70ee2fc95a8a1762bc9e99511aa698d0bf17648857abe575331ee6f4958a2afa28c9f8913b25b4b998d32a648b514527a9283bcbc96f514b68f72364bc828b52e658da16e4665a9)
(k 8 28 0x2d648c5ca7a0da1c43e851af268422e73b12434628a7848864946739161e69184783e88f3dc9e95ea28b50a28e20af154b38a32da2069e9220a32561f54518448c5bd5338c032cc93721a43ca284592f22e6145c94516e5d8829464ac6658d53409995ea287d2d648c9f9172de4bcc193d14e57cdeb1e4144142296339d7902bd032de1f438a8a184718a29ce1865194a1793243eb0661c8d9232f6246b795d0da0948692f27e14abc8452fe634b19ce1d4515993dc30c091186678e354ccc9852664f4958cda46a28978eab98519993146544cd4522e3dc53a4a1c65bcb507b91b515a16e428a6187d19e2fc628dc95e2e4528b50f629d29))))))))))
(br 156
(br 80
(k 8 18 0x22ea99071ee3bc558db34a27a53cad9071ee36c6648293510e2ccd2a0662464a8a18a9b852a1a07b8f316a36d252d248ca294a47d7d13d38ca6845d656a42ed4d434799430bb4ecb492d2be4dc6c93d23e5f438d0311748cb2ada2da40c1b630c731dea29251b21f4be89195626e8f8618629b63650d0c53dc47c6d82950d174268ad0fa5946c8e512a154919c62ce294778a729e4bc728db0a560c7b8b51b283852a0a062b0ea6873a6a3cc728f727a16a8192f0c32ec918a7a2e3649b9056a585)
(br 68
(k 8 22 0xdb1ce2bc5b840cc52468b93316541487887a3e4a42465791723e495850c6a0e5b45b9c622e9682dc2d2766148f95917605a9292d26a1921c65d8a9294778950fa868838928beab26489a23e23eb696521a2ec9285acc521aac93b122135a90e72465648190520e47c5483b9b63945d84d25a2453d41c8f8f32fa7445390f39a6d4d491724a3bc029290aa1345292d1225a8ac90313621aa68b725e4a4ad9452ca2568b92327a1ce828949b62068785aa0e1561f4ef2fc14d38d0716d62cbe881a664f456553103514c292913d45c778f71ce4dc2ac9e9071ce828f30f31ce4ec1f51f2b28783e93528a868838af36ccf)
(br 56
(br 82
(k 6 14 0x619170af3cc8f93b1b63245d8f70c341c1e65788b97628c6e50515247cc697d4940f34f4b7aca24a53ca1a8a63459599092aca9bb6a24611e8bada0af30c628db38c39c4ccdb1865650d)
(k 8 27 0x45c928e3061ab2838b688a1ccc58b30e3434648b68db2da57c7995329a53caf24a21c2d252434ea9b93141763642d09e1d4918611524d824ab485d35a5349198d3325b5593aa2a85950722e435b512a20e7293509198a45c4ab0a071abe17e8386c96530d5914339c4958f12a324b5881b0a05a798e51654ec9493547c879051692b25f45f96d2461344ec879de0aa7b9250c2a76868ac92341c5cce302d2da43d6520a18a3246194f28641c928e340c4aa8a21a51439c86a1e41c5acf717d6a4778a28de414495370c921c9a8e31b695828d0325e39c778ab13e2cc5494f09b3cc4d4e32561ce5f8b5ada26a6485498a3dc26a8189a8e317e31477986332ac96d2d632440d2b0e339c38d2f0bf3dc7995e14341d231a9135614b59234147d))
(k 7 21 0x8385f88bade12a5d91e36c628a9a864ac40d37083b0a564c697d38c20e614e347c314a9a1e25e2daa6833d255644b53743427aaea524d5632b64ac72857525256c49692ca122435851663cc918565074f4494552da1762fd170be8db38d0310d4a42ec6d9031c64954510728a2fa5ccc3a1a56c9188faca3cc3cd172062cc59c8fa52618434918e60af28ce322e0fa94895315a9))))
(br 148
(br 134
(k 5 21 0x16330c738f726e4bc9993b1b6578b70b2986878a312e2a46a4cf0e721ea68619766f45c84f9b21ce62895)
(br 158
(k 7 17 0x36c3cd1714b30c36d0b1c64ec2bd1f20e618db0cf42c718619e641c5f8610af45c45c6785e4a5286664c318a534e53bc8f8919ce2acc793520e186718839b64ed8313c186a285797e5d85ac779862a4918778cf3cc5b8a197e1e61dcdb16938c14a45a160cf2bd171ec33c25451986314990678f35141e65296315a4d4719862166d8b723e1c65f8a929c3cc30c919ce38c4b50b27615e4146299e5c8b48578a530cd9)
(k 8 19 0x3bc9b8e30f72d26c8a792d3cc26e96a1629a15ed494e3529189b91229a3946197226eae8d4a9610754c43d5b4ec4dcb48f31de26a57a0a16727683a8a18343ce70f32ba56c5790715b1129d8f717e53ca58799071125749b8e52fe71a3e12f41c6d9231ca515430af45c1727991b2b64bc7b8db19e38c96828a5d8a52bcb193f31e4dc2bc9f15a8389b8bb1e656c528e322e42c5b10f20a4dce711b05cb0658ce71e64154302953527e29cbf90614a728ad13e43c2ecf309fb52a689547d79)))
(br 188
(br 146
(br 83
(k 6 23 0x4b454ab2a295f15e5bc5291f1b25f45154315f4dc5a8f71de36c4f4afa0e22eb288ba364345748d9652be9f8aea0a0a556c4f8e526e57c9990b20a56535)
(br 61
(k 7 20 0xa98a989e9c64dc54d4b41ca28bf0e3434a1881a3620682917067ac64b49b94527a858b28b297647cf721638c5a877244578a123e2e46c8ac9b630c5f91b28645c7b9ca0e323ecd9de2864b417267a3e45c7791b153236a286c9ee0b94f4af1172ac564e31b679845caf15d52d8d)
(br 193
(br 17
(k 7 17 0x2ba116394838ad2c6a9881a1615d3251714b57c6c93714b4b41843e8911b64b56511f6a42e53d57c754dcad9bd22e5d44dc1d57552c24496a8a2e6174a913721ab289991a0e5514b290d10d364a5afa21a7389b8bf19254d1f02e96525a434839221f43888d2e4a1ab22a628535)
(k 8 21 0x1923085f9c63dc314f30f333c5685fa5a39418a309420fa618bf18605a9e943564ef12e1065d88917e528478f368417479a8a1dec785d95f28c2fc9f085ab2514a98e72ca6a45150322e6785588b186568514a54bc2b22d4cf11f1c6619071565748d9ca0ce52c4795911b50c839450f34b450d653242fe435652ba5647793d2a69a922106294678bb0aa176648c328a2b5690c91ca0ba05d1ceac9ca154569222944685d9421ee5b86189118a5187d11617d174af2e41c6af86319e2ac4b88d36c16e2d84f95e514206579922cca191711f3bc1b66492e192308bf09f19e3bcb511b21636ca908192d58c578c317250ca28b718a718579ee266738d49531534fcd9081a8a4b440d5927a41c245351b6728998b3a7a25aa591b11b4fc4bd4528616e8b8db3cc4f))
(k 8 24 0x54c9a88917e2a44b8d90a31b2648968aa0fad485710d5fc4fcbf95e1e62a5451452ac40c438ab1b2514e30529926a53717d63415445d594f445c36caf39436c6195a23654cb788ba7e5f456d4526e2b28f8d39034d439d2f26642c364f70bf16342ce30c915e4dc5d94b28a4b4718f741c1d447c0b55302d40d5925a46c4f4b1a6a1634d4ac8ce236d48a995d25a7188baca14b595b515911e2bd4531a2ca25a5945dab27984f4999771b2858b2aa64d44b5450e328c8b89ea0e6358f0af21647c47cb393525e81afa0de6d4be88d05a594ad33c4cc8b9454349117d042ccf13d45c578baac8a31e62b42bc8d3aa5740d47991f17e22c3b9070c21f4ea95f2ba648a9aca1e61c63dc7389f1e62dcaf05b9925183249139450a7a26c559c52c638c838cf1e621c3797d16e22c228c515a1f4828a5142594c313cb9))))
(br 150
(k 8 25 0x236678e315a5ccb196d27a2e45d8c306d9374f4b58c90c25a45a96326a56ca6a064fc1ca9b94d2c65fcad969316137394e319209b9ca6791725e52c528c91e6a297526a1c65a8bf14b2ed0b0e8a1638c7b95b36a614de8a517630c878a69e66c8af8b925e19e36ca695923638cada064d54f0a6a1ea191739c8787d15a29ec58db0aa58c3a8ab2963cc858a31b23dc5a91b2b63249aa462be4d4cc95b1b2324b58e8a9a53ca18bb14d46cc58729721e67b84c9ce17287a3e12316a7b85a97640c6191f1b24f412247c649692ca58ca187d46c2b9bd33c2b236c5689b0fa819992464d4528b70ee25cbf8a10ac9766185d95e1766c9c614d2ac2d4bb62c1b4619720e519e50c478b929adb90f33629461a8a838bf8db16648c30ce30bb28c5a8312c61c69f8a7a3e2b616a9fa1626a6c8858db4dc42c9f14f18645c4c88f8c358c8389713e36d4b0719223658d15b43d0d)
(br 154
(k 8 22 0x23e15347d1b073a8a8693d0719768390b0a110d514db11f0a52ec618ab0a53250309f1922ecaf8c329639d591592b41c639c39cdb28a5285290e41451559132534558c327a7289e8bb17e2accc9371de434d910d1af39ccf0cf1b23bc40d3727a47d0f0a50c31c68f883a8a43c5f8db15933c56d990ef2366c8a28fa2a8e719e26c4b90b1c64395907195241d0314b28c0a83119e8d90711e3dc46cdb24638c4dd0f16a2ba2c686ab22dcaf15a1ce72848caf1545083e94529e25c648e530c434186a2a0e52c738b523e5d8d927ad485f9632a652d6b2ba2645a8b199e8d8c311f1cc33cdb11f3945354f12343c21a5da6610f47d0b11f41c11f4fd8329e564a293724636c5d92f1ce8184dc7452340c6c8ef21e294a59654f43bc8f92313d40c3bce70ef4dc4f483abe42c39c46c839ca254cf23c91)
(br 108
(k 6 20 0x1745285a5348f90f29626e4a8169769e848b321e6b2830ca692f17e47d3d38cbe9b5107414649530fa1d44fd1b)
(br 72
(k 7 25 0x31e16691936b787b1168190b23e2b4e5123594a58afad661463d8b0af1ca9b86190f26e62c3785528641c8594d23e5c843ccf0e530c778e320e2b28592f0ee574a588d5140ab3942b94328a2b457ccf186819b69e97d0c315e45c7997d29654c38d3716527a5d89192f13e3dc9b88715c8d89b966528d09452541d4529ce15e648b5)
(k 8 20 0x8793311b41461a8a36c7191f1e657838d455643081929628a9f89b82b68d85da46a28bf9c627cb1a1a28a9f93323e7385194215eb494320610b38c8388b90f14647c719ce18a778508aa0c50b4528af36c2948b82220645c4399e33233c5296e20628c8f94b2d6594c315910723e7198b2ec10712c36d2307221c538ad0c230c468550b4b49561230b45095d22e714c483aab20af0b56f31e62da911714b31445cbf3162e6b58ef0bf4dc1cd2f10f33c1de9195612340d070bb28443c618e526e6d8b28ab0621b6878f311733d5910738c312ae8bf29643caca16a28594c510f03148caf1765641548d1232fc5687394a2b28f822e40c998e320e389051848588b15a284ac9991122bce52e53d))))))
(br 166
(k 7 27 0x27a10f1349da8653c0c49dab6192b689a88a868d91632545b4711e66947285791710722e7289d90b2d259cb195b43c169434f4112c69a52d26544a96d1b21c4ba97d0fa2d48fa0608aa28d498aac8629427541d5b91690c2064d583d17e2ec4898928a3243e93b2e4285b508d0fa4d464a0a594c292d)
(br 172
(br 146
(br 83
(k 6 20 0xa2a164dce5145224a18c5175434be8ef08947c40ca312d2e453c8b8e359438c86a0e19230c190c3172b48799ee1863bc718b91e636caf0cf1e6548d9)
(br 61
(k 7 20 0x11e6194f40c97ac69ea3e28c478819766785c8c916a4dc970e32b4176869de2dc40c9f0cf31447cb30e350c2c67197e2066d82bd0d3dc40d171531c65bcbe95f2662dc6d85cb523145f8f715352ca293727a8585789108906eb38b9186314a19ca1661b2a78e30ee2ac8b94310347c2a4c511f2bc45cc31de36cf3)
(k 8 24 0xc33cc164e52ca41c41cad2c62243cd1f15b16354c7b89697653c6d93309b29e2ecbd95f266b78618f350c23c7d1532ac2a681a3e17636d7d1034dc23c8f9c625a2a42a45a9361866c8590389b21e6968db0b540c8f83894530c2d44d9c61642309b3150b0b496a2a441ca31123dc0e2439b20c49682c9ca1cb061920bea16678e7286136324db0d92ec2ec190c91642ec57862c184b4bb30c2a4388590e50d1170a92062bcbf19209e5186d9e615e618819760c313cb51b25287986d12d22e18650c4587d146368c50188da8fb06136868be9ca5c823c8929e26cb792f42c2d5671ce514be99e50c5f8af0bf11f286679d110239cbe9d940c2047197d30c15b47ccf186b28618bb2cc4ec2c86187538d0d0c312d3dc718f31ce2bc6951708122c47cad11750c3e88591a1ee869721862e49e93728a206be90d70429e6795326e4342e4c31de1ca71a0e36491)))
(br 161
(k 5 17 0x5142690315a324799631ca47c3942e44fcbba8ab2831664ba97d0e35b44f5cd1ee7645a8d9)
(br 98
(k 5 16 0x41ce31e6578e71ee2a44cd17594ec9690ea2944a87d0f42c8250aa0a89739a0f2b698d0593945a8c9)
(k 8 26 0x19238c8f90f20e11711726e42c719ca2a459c954f4458a7a0e4d45a8e7081ada38d1f172678b391f17239c7b97d2a636c718b52ec26647cad90720636d3d0a2881840b325c88195614638a7a47c1c4af1034b46dace5f4a9847c57976718b530c26a43cc683229e96837a6e1eccc9532fa7342289e8aa45cd90878a28a2a2e1370ea819ca28a87ace4d44a84dd351ca6c8619ce13329e9a96f47d3d2fa2d5a91070c942c7d10f2e428ccf0ee5b45b85ca5a734395b70e5684e089715615c388879b22ca8f91715228a5d8719172fc30c831b69e96608f41ca590f29e16633ce71a93644ecab13d38c3e91f2fa54c5a9373bc39c5b4bf0e353cae9170891c6858b197f21638d3b12d47c25d8d06dab68789a8e08e312a9699e25a6c81b409ee09b23243d8a52da389860859925dcb28cf21e58cba8c34b42248bb8225454bb206da6e52c9190f4d4b996d12a365a906d2e50d))))
(br 146
(br 92
(k 6 20 0x45c8b91f1c64f48139c5f8cf0bf3dcbe88f0bb22c829074b4679631564145b8bf23e17e7b93d20e22c7187998a308678c92341ec468cf2bc45cad02aa5620c648fa29c54c798bea162ec8193b22e2345f9a93422046d)
(br 212
(k 6 22 0x28a276268648bf1863ea6a186188b72f626a738db0bb18a2dc2916a4bd5b2e61ce42c6291f52c42d4f22e41439c7b9031c636cd792b18ab28a593727e6c8829351e6ae93d)
(br 80
(k 6 12 0x324b192b16e8b82eca546c1ce5da0636c6288b8c942c2b4f714b2862ba3d91b27a29c295371564acf30c30573647d)
(k 8 31 0x5d450cad9375948b9c50568f6c28c2a0e22e9e88b8aa08c28d2b34a5f42ecbf18a528c315e2b411e529927140c85520a2ac6cc0aada99213b46cdb6541544b4db20ac2864b1e6944dd3d19b1e6ae8155952ca23c23cc91bc0d53519230ca991725eca8cf20a6e4d99a127a574b288d0ba314ba98f0f20c91f4b288f18a5749e8f331e5789a09f6142506782d23e5cca79431e66e46298f2caca8da1953249a98520a548ca8b299554d7d0e726a2b4d99cd3727148190722e63c8285d27a166b295d30a694be9b20a31172ec551ee234654cf14a594628a90da2b4811c413e4ec9a8af1561ac3994330a1074acc197538a6e48b95a23c2e8aa0e42cca18d90721748f9352963d9a50c2b729e97d00ea5db2a27c5fa5a0e4678c934a5f42d18a0aaae8250ad1b454ba2163294a7117067a1656cb78e30b211e3bcb990330c6288594619e57867a0e3427b8e20c545))))
(k 8 27 0x2ec2e5532d6704b9a8a4fc9d9372161f4f712d41c778e315347c2fd651460e2679a918a2a4ae87190b05d48133cc393f2fe38c958af5145756d0b92dc968628b20af5148197e20e6d88b8c5152528294c52853d03e8a14b4be8a70a5704649a936417ec296a0529052beb589927652c5a8ada8ac28a11b257464a6a2de45c778b28b283d90f20e4ac7995d4ecb58b34f42ea38a0a276d48c55144ed1b05ca7a8f97d0bb38c14a9e89e9c66c88d96a16b47cb795d2b638d5310f27a57c5a9a92fe4fcae8c2ab652c8190b18538c47ca511e14a5991b4d4c3))))))))
(br 140
(br 172
(k 8 29 0x19524a3ccd29652fe9d93d1ee062a288194b2fc2fea28bf45c275470551f433c39c9d50c2bcdb19547c1066187d07d0c42689f05a2fc1c4af1ee1e822ccf1b450c9d8f32feb582fd255bc1b43a96f1ee53861881a8627650d1f13e1a9595471b659cb502f9e6114b1a6e2ce2d4928a528e2cc7b8a313a23c4098d2fe24a1e6a284ea1e1d43cca523e204c31a72a6b18799675bc33c4e93e1e636d371e41c62cc9794b2867983c8e351c51cb531a7444084092e1653cc4082a4dc2bc9f3146490d0c90f30cf09b40c6daca6284da5a13a45ca50a52ec4b42fc4dccf594b50cf25448d0d0a518a33ce30a5145325330b50c4a903e88d28ea29a535a08a58d6514a47c294c531a5b4b9)
(br 162
(br 180
(k 7 19 0x28ec1af262c4f8a1a5657c30d1705f91e8194b14718682895b8e20ec7830d0359c30c7396e25a30cb30c336c2eca188f2de27c879474ec56c54d0f1ee52c54d6520a2daaf84aa2e27c4943595e11ea38478e31f4cf13b0b7134578739ee0f4528718619762cc79aca51cb90990a315eb284d32a2a45957909d94638c46cb31ee5e45e5036a44ec5512b494c5)
(br 204
(k 7 22 0x8b97528e4143146d88b8cf5ac2ccbf0578f26186190e15e5c87a0cf0f4439760aa13e5788b9a72665d42957d07d2344e85198a1b4de95221c28c999721026198932419e81ab6254958bf21e3bd4715e3cc7b8970ee65455862abe45c528618af12a1b5050a915eb38224af55ca7)
(k 8 23 0x9b1bc9e93734e1547988711e22e598a330e2948199e36c448ef0c50fa738f31ee1365d86794619e2a88194a1325789688295e45c4b5830aa0f44141e94ab589683d8af2a4315e422e109c57244142ed174ac3dc45ccf1e438c33c8793645c2a4f314a4ec4f92b1723dca70611e61365d93b25636c51cc51792944b43113e2e457a4a15e998bc8bc88f2ec2ed3b0718c21e831047af252c6d8bb43c0bb1bc6120c1e4f317f4ac0d4af30c17422e7392d18a3088d8fa22e9985294718a22446a060fa9d8518da0fa5c8c303e9331849285521a4ec185370e74ac185432ce2ce8183091a1b44093a18a36caf16d72406a308550c4c9)))
(k 8 29 0x66d532de1435a49d9c651cc683e88205290f54d6913229cb585a4db3dc5ad1f14b5e4578618f73062ca6d85d8bf1ee66436d6510e3cd6d1697442f2b2b7a1b62945518525436d2551c9290f54cc69732fe614b197913229c5a4b52da2bc5b95f65430d171691af2b6618b32de9da5a08b8a58e716661ada16522eb6af24952d0f30c45a451d656f4654b2a8622ecc89695e27c8799e12b4eda9010a8614a9d9472e46549295b23e3dccc8af14a57cbf97920a48cb192b4dc184d293b0a527633c23c50ca51021052523e1f47b8a732a0ea1e9230dab290515e6487b8b931a324408b5314998b28b49864145c8c5a4a2d6628a3822986414979630ce3145788b2d66e48b82ab324cc538c9294186528f2156665950672ae4b5374f42f2de98d2d2be8958e305a90e678529b605a97e5296e14a33c9d8db2bc5e49988d3aa6d4be965324629a916d414a9)))
(br 156
(br 80
(k 7 21 0x1545193d2c6618e525a45c91822ea296f2464b4c3061a8a7395e3dc2ce6189d2c62cc26cef2ec4acf31252d43cca296e28a186839b647c4f53703990720a9293707a1b45592d13a2a624aa28c2734c90ab9652baa29c61922d49692b13a3644a85a89530cde9a90a33150d0ef16538c9196918540c45cf325e3dc7d)
(br 56
(k 8 23 0x25645c1f4d910e19e9291f09b99e9e822abac28db0ea185514ae907314de90525a10f20a5788fa0641c998ac857a0e718719363641f4b31b630a15eac8e31594f4bf14524a274bb1bd28a38c6d8bb23e95aca11f594b79530fa64849456c9e9432564949b887514aeb0a1d46492d20a6f4550ac9532861f52510711f26a719632ae8182ed453cc5152b12b4146d8a2a1eb48b49572dec29252be5fc7195b20e754ae89e85d715451355649681ec9ea0e30aa189ea4622e5990f1b6b288390f4ac59d051b527a1551f30c6145652515e3644a92d4341075658521ac68958b7a0e59482afa24a41c5d9b525a0db41d5b28e20e7b9051074dc5949688f1869e881a3e10747c6d95d38c2ec8b8e718630aa297d434a5)
(k 8 22 0x9e85d873514315252e61569590f23e10f5650d0aca1a41ce331a28abe88f92320e435370db36c99a7a09936d231592ac3bd171ee1927987d27650c50ce71851b695852a0e30a8f83bc7995e39c4f5070ce2b29b8c5a3e2de3c8c49ca3dc294db2fa515250ac95e16cb18e716e2fcae8af90726e5f51f38c3a25652514a47c999632866d42d46d8a5614a285758521edc899a6e1b6be92b4342b28f90d28645c5f9232566d49ea5a448559072ca55c9593d18d38cbe8e530c38c1f54521e1c68f84d96658c619372fab489d)))
(br 188
(br 146
(br 108
(k 7 25 0xde96518356cd29b552cc296b2f62952d2de4bcab9031534cc6f4caa362364bd430aa21655d3707d754be8a9ad20aa38c7282e8ee27c1149b2060991149d0e33cc42d7d0e341c528578912ed451694d42fc6195328645c558b313e1248186d06d2ec0c23e8bb29654c558e33cc268339471d451d571593955d05f9c64dc4f94325a3dc20e2e9ca4d452864942124a7)
(br 48
(k 8 21 0x1332744dc8f8a2a064b42fd350629c69e933394bfa8a51c2fd352d2574b28a12862867b9063bc39cdb16b2a6ca85f8e32d41b65a8fa0fa25a488ea28e42c9994b2864f48290322e36cf312d2064f43b97f142514488e71b65185f85f8f61d45192d13605d0da0b63d8b32fc7992217e228438ee1c633c81aae2dc6d8a12ec2cc1089111a0ee3d99b23e1172fcf711e2dc538050fa2e4458f31423145194a0ab26c4b4a299e2fc6d87723e42c4cd07096a169e851c9b22e24450d650531e63d9571032fc858599b641c41d3d2ec2dea290b25a2169e907394c9)
(k 8 23 0x51caf91728a346ad8b346cac8a39e640c26d3327a42c838728a19ce47c599ee1ce9785d86cd4730c8f99525e42c7993d20e40c729c622e26a50d0323639c38c5f0e32bc17cf315926a54d1f1351350c497afa1e62a664aca0e346ca295b23e27c7792f51ccf0ae9722a8a108a314ca8a19921926e4858e7514b28e22345943907b27a574a28e72065949691710627c311951343cc5d88591a3dc4e821124234990529764d45792d27a08cd48ea05d9ce5cc9691f2bec18e32a61d4ca8618f63683a96a1655fd570d49923ead20819ca46c7199e2d4598b728628c394c328e28446cef18a36c7b840d0b20a45c8f94316a30c628a13cca7)))
(br 154
(k 7 18 0x71a0e04556cae95340c594f71de39c3e8838cf2fe43d3709128a39d0d0c352c27a6194228a19e9b99b14530c87a5a12230cd910d23621a718ef1424ccc790320a43d472a657cca95b5d48290f0cf0771c6a390540c7b871a0e2065385d9471424b483a161529985fa7a0aa6c858d531b2ac97f10f4dd1f)
(br 150
(k 8 20 0x33c8d94726e50ccf2d4868b3137264c2885879a8e4d8b59594f45bc8688f8e320e40d6d2d223e5793d0b54dcbf1371592d4b708390314346c9196a4389b8953641f4ba9922ca15b20e4dc5d10f5645592310e26eb29163cc41c9b8f310e51ce510750c7192f5142fca191f2162be64881a6e26e7994527a21c6c94a16333c1972450b2069b8bf23620ea19230e351c33d1f05499e2ac4f8b323e4dc878a39b62d50d0e3364254284e52dc21a5a8b7294246649ee5383a8e7156394cb9632063ccbfa2e0bf0b6a8e719854347990321e1c643d3d1635cc5949ea862c650d0716312240cc7ab228eb488695745cc3)
(k 8 32 0x2ae9990345c39c57a4630655d4b1032ae5495f17522eb9857d1724651cbf157123514ab0afa462e69985fa062cab5b4e0b940d0b0bb19e2ad8b0b909d20652d452ae28c2a8910abaca87862a8ea18738b305c9e6648af28462c338a91ce295630f31de33d1f10f36c42c15285abe30c919c69e96f2361ce5750d167296a982ec6496f2d22a4d48e534e55c5f9ce3bd5b08190f13d59ca1957514b191f2ea52cb79532b6ac8114a3a1a17c528551ca3ccb496d36452c20a918919e638c6d8c5122a29430cf43c5fd0d1032ae47c628d956447c48d0319e2846c9052363dd0b2d254d370b5a6e40c6a5235f426e15e9998b3322b29194323e5a45150b1429e95b13720a5ccaca963643e90d2a68382baa29572e658c5798b1232fc33d0b0ab36c48cb19c69e8d921a46c515070fa2daa994b2b6978b5))))
(br 172
(br 182
(k 5 18 0x45c6ca76bf99b4344ecc316a51cd290317f47c325370b5a6e7989ba7a3952d28622e5ac149726a46655d)
(br 146
(br 108
(k 6 18 0x718c31c4149ce55c5387192228e5b85d95659c2ecb30bb33c4f93322e192858a181492d14a859e60c927471a061667b8e5)
(k 8 25 0x3d9e61ec752ca0ead79c515627451cb91e6514d4b920c53cd1726e1e685809ab48db1ed0705d56960c2ecbf216176868b918351d7f11f1662fc0e35fc8398f27640c9b99b166e48ad99e3cc494b43dc5a8b493a1f42a9471124b4391032d2042a29a72a64dd57038c819370da234628f77244925a18a2bcf318628ca709d0da352468751a927c9681095e1f4310b290d28a209d90420a413c8f88b2a643471102176188b4aae4dc518bab521f44e8a7112648839ca0579e68b8799ce40c9b879a3e3dc7189f20e10e728a710b36c224c51e4324434bf033d0354c7b9371ce42ca28798aa2d42ecbf28e38c1c65f86d13e28c55a1a4485d59730c20e0628f90d09f39d753121f4b39852064dc45ccdaba216d297221659ce50e52ca3dcb314b2163bc8b98710d56c9a84d0fa4cc7988f14754c1354330a4dc8193d28a2ccb39a570491))
(br 108
(k 6 25 0x73487a6a52c47967704b587d2ba55c7990328e41ca288fb52618ef12345c1c54310d29c29d370aa39452933)
(br 134
(k 7 29 0x3250b09ab8245d2d1de29cb59ad244e499b31254cc68e6a1e4dc1ad4756ccc8c50838db7045f98f1c630d4514559cec95d038a8ac28a297250c17636c58cc370462845332382718b90e329c39d433b259caeaca26e12a9db5213b244d38c92ce5fccc871a9651c9b9432d65751f)
(k 8 25 0x1862ca43cb910f594c319e2547295f514514ab17e42c9684cd0b4dc19343d3314e30cdb4f4628a293507290f4f4bfaca332b395725a9196f2a60774f4e31671852662e49197f1ee5796b2de5cc9b86294e1f4a1a0e06a4e70e743c518cf10f2ec7290751450ce34f49a96f2a64dc4b50b0c93143e8b556c0c461a8a50c5d96326e3953d2ea1d44a87138251c6288b90f18a26e9d89ba6633c4dd0728e2e6a18755942fce326a1f45a96f2a681883861830d5758c9da6a5ac4a8a51925d4574b598a2d4a996f47c234116228551451b430c9d09d4dc66d6b04529c2e4e5059a1e41c750e30e32ec9ba3e21e1d42aa861692e45b89f122324678f30aa395174f458c7d16a3144d)))))
(br 146
(k 8 25 0x2ae2ec79813a958ef30c678b515e10b4acc50414f428a7991e052ae88304689d0822bcdca8a4d4bb0d93242bd1f6a4042a2aa61b2a183ea5a0fa088204f323e42c649052940f346d3b145296a985d8f345c978574f342c4d4a29de28a9e89a93d25a27c5da0e2567b85d85da0e6d9421352bc678e31ee27d450f766cab8a297e6342113b5fc438a311a36c30c752ca0af2fc858cf1f462842d4525a12b39c479731b641d5b2ae47cb287d3241ce2cd1b11f3cc3cc95a0617e85859946204778a19ee1764f89d90336c42c55d1f31455d0529405a1662a8c51348189d89f1923e8a2b720fa594baaae0fa8fb520af324324bf26e1ce4d8a29e647c859071073bc9a8a19ee38c192a299e10b23623c552ecd91c423e314af17e0cf3cc9d0b728c20a46ca32cc46ca110341c28c799861ee858818bf38c2749a94512f19ead8baa7a136858af0bf47c3b833d0341c46d2b10338c57cf72ecb9)
(k 8 28 0x10728615b2be594548cd96d1674ad070a11651144a94325a53a8a0c343ca54f43e95315b28e8d82953d47c62c0649862ca528e21924384795e3cc4a8819429e89e8bf51c6c8829ee20685a8a20ab78a2aa68b8858e308f916b581cce32a6414c3013650ccf1e6a28a54f5170115454f4990a13dc2bc7d10447cb508384fa569d9376549a89d95f2caa289f2ce41c41d031662645b90b10b3cc8f882b160b611a8299e20a30cbf0cf2bc30ca70779463ccc526e21671a7a15e9a96f0fa3dcb90c394503d9769d94b11728681857ada0da558bf1521426d85ca3e21e9b89ba1614742ce34f43e8b51ee46d5d))))))))))
(br 97
(br 177
(br 129
(br 131
(k 8 25 0x2b43387717610e2781d4578fa136338ad0ad1bc494710ad62c21c9509ca4a4649693d2be5344b48ca7e45cbf07d17e2b48b97327e26c9c92b39c9d12533c4e4578655454f45294216a6283162649d4f446456a7e51c678772564e51f11f30656ca793f29a39c6796f2c251c8789caa64657d14a5149c97e18c4c94f07e53448d0f2761dc5346493912b494af13d24673896a7e0914f5191230a14944c919192628b512507d2745a90224a67892a2e05695162c6c9690f62d4a686cad6a995b2fa4b49ca3e39848c9d8cf1b24e4a691728e27a488db5143a857a325385d925123164494cf23e294538c52e459c51c5351f3222e44d83893a45c51d232764ac51ca115a968bb1b24951b)
(br 143
(k 8 26 0x21c990e65f8ad2162ecad92d2fe1595f4488a525a05fa7a4fc358e2a98ad3cca58b98992b645ccf06490eb78a58ba15e10e3b8f62d60d652c8b93a29848c874ac52d1b0bf2363945783b96a53c2383b8e62742ae4c8d61740912744c96b2fcb48a51765688d9429a853d1b51c1223b9020ee092729172cc15e12a12a9e9192561842d8b31b255c3f95633c4d51b28e2048715a294cb0a587987b2748743c52c27a4d5572964b44087d1e65648712545c3d8b323251cb911932230e5f8b92ae49451d3d2e645c9f8812465649c8a69b22aca7)
(k 8 28 0x5141454652b43c9f8b52de2ec53d0b1b22161cc6596729e29d3d10b5642fca29650d65e49d2ee2a28c85fad6338578ee64c39c530f61725395f2ae32d2315929a48caf9022ea2569e969196204ac97925a5dca58772b6172594ad9ce9a8d38a2aae0fcbb98713a2ce55ce70ee42c9f95f2b69d87388c97ea98b5a722461f4ad97114e46462a4a13d23222cbf14e2ec508b318a4ec8587396727652ca69192a23244087b26a959562ee55c9c8e733c1454ace726a2849da361424fc2e4c513a21c5a95312552c46d2d1664ec5790f1ce2b267862a0a2fe9c8bb29a8b833d3d15e46c8b93926a39d47)))
(br 93
(br 115
(br 143
(k 8 29 0xe25cce08750621b4308e516a1fd2b15648c408ef3021242ac532723949a90516a1d4719a91542b49d09d1bc1c456ab22321c84a9061022464e85a09d0ee2ac7110233c4397215a4d48c9220f323650c868fe4e47189d04f20e1cc829062e44594a07146c8b93d20a43422cf32840ee5683b16a14c4089c9421d44e8568de1fc6794608b0fe3b95914a33c4886f12614a5c8a314221a285390e34f45d12b1024cc249352724644e85b14617c5b4390c21bc3f873106564b7)
(k 8 22 0x1470fea188395e0fe3794b0a2a56535331292843b84a51728ea788ba5a3cc15e83a461332ce2c943142204a787738c1028b93622eaa8959554d441d6f19e0999531c62c8b9464a58ab2aa4d4ef1171421fca994f1564a539107332a19232665fddb20a1bc3f8cf2de53cae9392962ce9d82cb061de7995513628495a7a0a395e12d2524a99e48d0709c94f20c2955303e2e43ba562367189111b28e50c9496f1bc1bc7f06f296564c195516a1d48c85f2524d448936050d675bc839365188b9e63bd0d))
(br 109
(k 5 21 0x20e4b4248918e616c3a87113a04f4b4418951ec518671264ec868910774649990b2861bc3f8af)
(br 119
(k 7 21 0x5449295f151435332ba53caa8998afa2e20eb38b2b0655d4513b3cca6899856a8e9c88b939284a58495394ac1bc494b74142854304ed194cd3d1172ac2724a8a524a274b39432ae5cc1c5192562725084596e4f42550514608b45cad47c5140ee52a3213aa697228a51d35)
(br 145
(k 5 16 0x1425784b0c25fc8288b90e0ec4095f41c3389117226c3787f)
(br 63
(k 4 11 0x2d8af19e799670af51c558831262e48d943)
(br 149
(k 5 18 0x23e20d1f12a5788121621c21d1715624c45c6712253c3d9431462b45c89b)
(k 8 41 0x81266594d39993164e4bea0e19cb78ad2ae5149e99e2769294f09999e494b496f2c24f54726a11f41d292be54c5280f88346c09516a1848341cb795f10249421c910a39060fc9d0950cc338ad1e67184a8b604b3cc4895715a5594b0f341441c2721ed1f10616c952dc10e4a841a0e53c5685b8f329e2949d2962ac38c910ce8c847d2915621c10e4a94f4345690524a4648d94b0732dd171460cf47c41c772e414c5b87b21a2e49c87113a1d416e20e4a90d2d22e51f2965bc07213c1994b47c5c94546c3d84f4af0f6a79c62364085790d45c339252840418e65ccbba3e55c8b96f0ce28c559252366791950c14c5b8de05690e1dca284ea0e1742548b0ce08d8ee1bd1f2ac5199e2dc5094742c4982bcc391909d25439857a5224c53c8712d42c2bc530ce2165b84ccb72845ca0e08742d5f12956c9a86f2a652c9d8f334c095174cf2a652c9c97320a4d49491912619c5091b27630e464f31c61bc9b)))))))
(br 57
(br 115
(br 108
(k 7 24 0x8ba66544718b32aa53ca184b12b4144a95d23e1754ad351574f4968958af434c98b6ade27a2d84095652c2864d4bf1654ac83896a764cc4ece312d5342a29ab0222e0e5690a51175156111f414aba3627230a5849ca5650c604a71560aa8f93d28a2fab690d4a44f41dd072522aca3)
(k 8 24 0x830cf2fc9e88292b12243c83a3e05e5988392b4cc5150d11b256614ba96527a244829c628a46d190672322ac7513d0db0cb51446c530db64cce93941c4f5350838aa3b89e8f30cb43d0505387d20449ac211b1b63ea32274a307f14e2e4388772320fa2289317413a9996f12647c658e307a14c5f87f0ee29c488a12946281fcbf2543cc2568f929010922a592314a4ccaea364fc2fc658e32b236ca5a7225a1e68d8a5a5627e9c9172464a50d04895947c9c92b4d42528d9392dc0ce458b70fa1fc54c2f10e8782361dd7141c799460ee5596a4b45f93913941d530bf654299831e638c38d9327629c6056912b4144b44cd2927e4d4a2a1e2521fc53a3222e38c41d1b33c54d5d16728c41c99ade2329e83e8e336caf13d25a4a45185313b5cc665432da30a488a729e36cb088d95120a4a52b13d25691859a8a2ac515171234e4e5))
(br 131
(br 201
(k 7 22 0x36c538d919e2dc34d172461b68791f23614e9d88d84396a6588d9922b448ca19832de29c8f93b1b69c88f90b2de4a59d30647ca989d132af853a1e12c1d86b2ce1dcc595b2f22dc6d9432465182d51b38c514c796729e5bcac8a9a7e4f44995b2723248b8bf1a648caf)
(k 8 33 0xa6a3e4cd0d4eca98812c22e42bcd920a514284a9a4a4f4494969221164f49d0be9392bd291262e620ca717142c20d4304198f0ce4b4a284327a29caf4ac55c96867a1a24c5c94f43c2bd170d90cb1922669595e56d1b09131e694ad8991421dca30af4fc19e22c911062644a89290d3641f8a113a5143b8e322e4fd5f056c9c92532c858de22c1c93f0cb204879171264384593921e45c9e8a327e5b868d2b27e564bc96b22e6944e9432fc46cdb0b748c45c22e29cbf36e9585b8d66bccf93f30636cca96b2f254455c9fa7a2729694f19e1394a54314d43c859a624613d21a9c9552a20b76744ca8a2529f90f4aca6895a860ea858cf30653c8f8ad92b2863d8a99962868d8678b74cc19d4ac872364cc3b8af94e122b994321e2744989916e48c5795b28c28446d0f36c4fcaf9c6b7919))
(br 109
(k 4 12 0x8311687896a165b8b31464ecad85b9961dc928e3)
(br 145
(k 5 14 0x21e5ac158c520a4345781d97e4e4929190a656c3d85bd6b4ad0f2ae5748694b27214c3b92523256c6b)
(k 8 25 0x24a2450b236464958b72dcbb8811262742dd2b0de2ee6785797e2442dc958f321c20a9a9252b22aca992d27aab84ace34fc15e3b841a3611921a0dc9d9431c6af8cf10e7995b22c544b89592864a49d93d1564349f83b8e52bd6f13527a4645a8ad1022445593f0a12dc499961162dc43a161773cd391192362ac5992b16e4fca710b52d1f11f2a662c9c9452ce584a791b19e50cb994b13320c4a4bf1262cc95a2e17e26627e5f90d2722ac3793514e46d1f29659ca1885a7a2cc4188d99e2ba8c8932563f84fccf23643429cf334e2dcb992b28c0a742ca7a2e4f4a19052322bcd3167065ace9684ed7747c4ecc0aae2ce3f86591b15a674b70b712d23e538d916a8586594f17ea285ad2934c3cc9e9331661226594b1264ed190a19a68b82fcd396e28a53869aae47ccf98332e4f434d671292bc999171434348c94b4ad0f)))))
(br 156
(br 145
(k 6 21 0x39c39c9ea0a284a28b6b220ceb08828c22fc9e8990e212c2bce741c9d15614541c9298a2cc4ad5504936c9f883a3e09541ccb)
(br 130
(k 6 20 0x3165149da0e20ece94b286644508b32741264ec9d28a7789298a56c2fc5b9730b652ca18d92b64ece32a24a46588399e2ee79935)
(br 139
(k 7 19 0x1672b221a7993316629c9584eaca5bc3f89693626613a949ce4ec4cc459613bc4351f11f12939d4b06993615e7387f2e29f852d2b25224a798959dea287794b17e584738a71a66b4b2929266558ac89d2521fca584e9de2accf)
(k 8 39 0x5f92541c3064950d14a24d072ae5bcc7a761c64954726a584a289da52574b5892a9e2dc5cd3f086a0e958cd9de12b38d5f12928e5f886aa657853c03e9d97731e70ccd9832be9298741c6701ecaf21a26caf8b717e3bd072564a49d022c4a52b2bd0d28a55ce70c3afe4acb58cb2ac728658658928764b4a99452520e43d92b10d33d071de2ac5b94630e51c4ea7a15f1294949e96526a4ecb594f156959a620e39c6794524a38d4304a85ccaf19eb898710d4aca98e31223bcb28be89151438d59071afa8f895aaa8389596e4f4274e72be2ad330a325638d4b077a1a1de4e9b613f4ac998fe1961222545a89d1162949686725232c4395e54c494ad94f2a24b4948b5142584b3a8e50c2aa3ba7e2fc314e728a52cf3))))
(br 165
(br 39
(k 8 26 0x48d2325a53c9e8b315673891a6a21a9285192b46448d2909d12b4348c9a72fe1ec5f08b45c39c518cb19c1dcb0a361467288d99e2dc4f4959b61023bc65843a3e1961428f8c509d2b422c95166738e519e4650f0cf23e8589d9171de7984a52b28e21a9196923e11c0f87994745cbf8e524a33c9e85ba16464434db0b51dc658ef21e5f87788da5a5fcb490528a10e9d88f99e394948779e62769290b1b62dc39c799590a62dc6d8ef1021fc5590d1dc33cac96d29a4a53f10d32c4912927a4d487877b2223e8692d23253c8585d13b28c928f32e425a434bf1b622e778cf34c21a4d49d9252164e84e99e4647793f0ba32c33c7716e2d4e3)
(br 48
(k 8 29 0x8783393ac19792aa314ad91f0b651c5f87712b39443d3d0cb0e4e72320e728e5f93b0724fce311b1b6d7871a16122798458db5b408b2451f33c073a4645c678991064649e83919c2445b274ef0e711b10e8f88fa5633c948f32165182ac2448103e414a284927a2e4459ce2fc678fe04908b38c558812d253c8293527a4a4919ce32c678f33643cc6d86726a4ac6788c9de69821c3f88f94625a458d94ac47d6d22e42c4b4f31a638cb70d316736c7b)
(k 8 25 0x778e71564b443c8ca360e719c648832b243ca2a1a16e8b8f30f642c2b4cf17e102728968ef21a2485f8e719e28c4992d28a4883cca32862cc418bf19e1429597212b2fc778cf0ef284d30490d61ec6985b15632c4890b1e66c845877a56364489c60a347c2d87f22e4a4b98e5126364968cb12933c698f314322e36c79a1619e3cc8ba361b623e2e4ef1964a43d8d32dc61c9f8cf08b19ce308b47d2b2aa5a4bc9592465cca19451c651c9d96129e43c7782fca69221b2959170d954c28e8d85f2d446d3512b43c2fcb08cb1c62cc1a8722e50d11f4142ca8d91724643c868e303a2e4a2a52246518b88ab20a514949ca1c62ac9a92d2463653d39c2b)))
(br 48
(br 183
(k 8 25 0x8688d9ce21a73a5aa19612464ec47d330e738c5b85b8e34d438d0b07f28e6583f99e2524353f14d26a2dc7187f2c233c21c498e327648c26c3f9ce45c9a9330f68696a21e1dcdb06d8a71fd2b0a693a2acef06592a83851c18c6ca0e2cca796722e1e45587f46c9492b08103d4342d47f43c434b0a7e20e778ce19e38ca68e71de8284c8e50ce21c5391719e3cc2d8e30ee13a7396127632c9f8d951448c6d9070ce2e29687714216e79887a3e39c658e31564fc4fcd94f44ac4141dd2b20e5c8878ba51ca68b50f64b49493b1362866d88391f46c6584ad2921e2b636c77a7a4b481021cef414ab0b742c7988399e07623e41ce71b61fc4e88d99e2e414e13aad9ce33c9b0a6aea4d49d8a61b695867a16136798919de8694626a544a696518309b4f44f50728e1426d9434a4284ef0d941414653a762ac678f312945c29e4fd0d2522845c93d1022ac17245dc14ac21c714b4d3)
(k 8 24 0x29a28d0714d43c4b4b710748c56c5aa8e25a8b8f3083afa6788d9231564ad1f1470cf59d3b2aa0e743c8f8d30db2dc47ccf0d350c298ab28e9a8be841d0f32c5548f96d5344a4db12957c28c7f17e2aa2d69699e14247d35083a1e6985faae2667991711f21e20e8d93551d83050d2d46c6d86ca6a4a45a90738c4ac8f8e328e50c8391712359cef08692d5e4da9a92b66744b54f12d45c29a96a565f49d887ac23bc4b48d8d936a54ca39672be53cbc99d2c2839571572e29196d12d5557513530a48c3f8f31ca34cce95b2aa3bc29ebcaa25348b96d12282850a52594ba933434b685514a1dea289da361a6a185f9220a343c778bf28645c5c8d3464465052aa4d443c778e74f48c9056bcc289310643c539830f34f43d8738a72446594f22e42c1fcbf19e8f82e51f3944344908c8c516620c4d8b914a22ce719e42c8b8ad9a63944f4912044a41d50d0a54f4d90e712921a4651b38d5d))
(br 174
(br 108
(k 4 9 0x10238ca68752b2584a2885a4645c1d50d)
(br 30
(k 8 21 0x46c8b840a325642b22fc949e68688fa0a21a8595519d4d433d4312948c29cab0a6a667788794d2e43cc47d0b29e51c32c77a1e4653d0bf1333bcdb0b921a5548290b2e64eca692919e2ac5b93517e6995e5854d1225a86d0f216a4095118a124ac8ab14a4d4aa9051de1029e8b939c1ce8f8419162bc5590b19e34c6d9431667280ea9e8a389e4d4559592e64fc3d93347ca186711b39c7290b38c4142995923233c3bc3ea6650c598e53422165f85c8494a49a82bd1b38d45)
(k 8 26 0xc44343b47caf21e2dc5f93f11921a738cf1552e4858869a621a4942453b20a7785190b50c464465295342e5350914f42e41b452a1a4f40aa3ea320fab09350314a41b4a109126438a8a19627a8f8fe11f1a6878294a342c28d0d24a4648b88320447c47c810739465c8d32462bce505788d9ce1d8d31e427628cef29a50c8787b2522fc19ccb0bf1533bc4d99519617e949431ca1d8db21633c5b851d0d122554999ce4d4b5040a3e2864d4ef28a23e9f815e2a8ea20c310de10c5f9170a324428c670d62463f85089b4cc46ccf2161ce728779a629cab05a88711626c409431ca7992317224a77873a6a21a6d90b0b543c395450fe248b389ea8e394738b70f33bca193f2162d4e3)))
(br 105
(k 7 24 0x9b0d651ccd94210e4e84e8959025cc930fe1ed0f05ba1e6d85b0ee28a8b90512d56c7988ba762a2a188793528e4fc9d94f17e33d0b10b2ac41c778a70ce12695887b32062508a892b1dd0d083a524f4779471563ccaf0ef28e1fc878db21650c29c4da0e248605071e61fc7292d22e9280fa83a5619c9d93513b43c4d8e51e613a828db0b742c79)
(br 87
(k 6 20 0x24677a2e2744cd2527a62c3cd0525a53c948b71171de7389197e1ce8d88699e2528387b0b720e9585350d2462845b93b2be4f49a94f20a46c9499613f30646d071de1c4738b728e394799c60ef434db)
(br 135
(k 7 17 0x8689d9de146958949961366789d5349492328e2e4a78a520a6750711f3942745184987f36c8f89b16132d3d065a5210232d3525a17c6787f18a2fc1fc9b2d42749d8cb07639c5451b19e4a823e778e72741d84e99e0a747ce507a3c86d93b0a739c1e8cb1245cca185ca5a48cc590b1b619e6586594208132c7793b39c2749689221a8b85b8cf1ce32c7909d2fd45)
(k 8 25 0x32a15143485a6a2a2a38ef0a3534a293f09aa3ed890508fa0e4acb995f19e434a3a5217347c948e320e2e69594766420e51a7a23e4344904e9ce2dc7792b6fc47ce514327638c25238d1b0c9434e727a5147990b28e3bd8711b28a4ac51d071de20e9e84927e42c72a4625616a3f8f228a8685b0b929ca38ab0ce2cce71b63cc4a8e51c642c678bf1353bc39c7f15141447c79a7a1ce5a92220e48ca193b09246c2d8ab12b3bc33d0b0ef2dc3c8bf1c63952510b53c1468394706f33c2493b15657ca787f20a3cc7383b865a0e4ac77a3e1ce33c8f9591de3c88d9ca36c39ce310d2525a867a169988d8a725641d17)))))))))))
(br 157
(br 119
(br 93
(k 8 24 0x86b6e39c4993527a67c4e90f1472bca79250a3a1e9984f52960c0ee8faee34c28e4a50f1bc1dd0513528aab82044e9ce28649894aee2329294723e5bd2b11919c11c73ace08f23e9999e0672841c4af15724c494a29052be5a5d11a55545142f1511725a4c903baae5a53904a4b0aae4f5254d46944e99e1064358f0498714a50f1451194143a8b52aa4e46d85d144a194d0ab21e95a0e11e23211e9e95e6ac16ccf1054e45c8ab2b621a8f873a562ae3b84786713660cab9332964acc8ade27a27a8c9472b653439d331562ae9590508f24c4650d14b5bd7515727a878a59191474949594334d17)
(br 105
(k 6 16 0x43ca694327a1229192b13d204298a3a6a4144e5251291222943690d2e448c45d0f26610e9e88ba1a2646793a2520ee86a9613948d5b09ea465449a9772ae4a4958a72ac43519)
(k 8 25 0x2852320a2469f8cf2864f4ab8f325624627a4a4a789ea9629eb89430a14ac9d14e87887849a7a50cb494f2aa2acad94d2ae33c5392b45c48c8b90720a4f52510513d15a1ed0f22e59c678a747c43d5d08722e3b85a895a8a4d44ad0515a17143d071c613a8f87724a5742995b1e43629e89197b2e647cada46155584a99454cc5594f45c9f97f13c8288fad22baa884cc8689e9a8495333cc4955714543c4f48690528a48c929332fe274798774a448c8ba5641c5fc8b83b8ab22e8f8e72ce22ea996920a43c1c69290f4ac09d28a0aa6a51d2909d1175bc9f90f13322c1587b48c6da725784e84ca1e14c55867048cbfb262de1ed1f13c1f83da665ac3390f092945252279e621eab841a7a578918a722e47c9e8e32ae2b44d8ab2661588b90f01c43c53917172204a189190f22e19c678b94342a65793d5442ac5a91621eab8ad0f42d467a9613a308b618b23e23c8b0ee59d19)))
(br 115
(br 149
(k 8 23 0x2460e64fc17d5f16a534c3917246838b9136324c88a52ca388a885da8a2554d1356b4dd8c18c921c4349a9292725382ecc0aa2ba83888720e9e84a95a32d0f094a1e5ad050c08d6302c18e32b65981512ed0f27a6042bc9e8ce45c6ca8a51c1ad5f29e28a9f8951c62b44fd5b15f2ac9d0378a529e36cb389110e3243b8e32b651c298672ec91a3221a798578970de2b43b8a70b23149c93520a4945a8579762ae57cc396724a9e8af95b27e9687d0afac20fa879b251c55a060bb0b54342ed190fa5545698320a32c9f93943c3025c50f28e9493d1c62ad1f)
(br 171
(k 8 28 0x103464a292d0be1ac4193a14e27aa7a2e57c9f89e9b254ca18af9761168289e8cf28e3945d93927e5fc458412a62ac8295e4a4176a18ad46c5a813c8f1672bcbf90517233c9f933272534a98b32b653c9e9c626646cf30a9945464ac98129a65c829612724d49192943c65839aa629ca288f3029289525a172438529c615e9a87194720a4b481a3615e45d4d0cf184a889a8a1a5a8789c87316d46c791350712ed291962642ece592248c494949232d645c9685089128e43c8112d36c3e8a52d449457d4516946c968e329a43c2bd232526c8a383897621c6490346433ca78a12b414ac18cf0d6286a3830b024e4ad91711b1514e50315614f20c2bc8b9425d840ca7a724fcd097f122b388c99219e4e48186db1646cad0d4a8a2e49927507)
(br 182
(k 8 29 0x1072728698b1725c4408a547ca395311f32425d194fcd096128a4a46d9810af20e918e50679192c254c6d94d2d662c948a10de5bd7b24614c5195f2b612a8f97613f47cbd8af28a45d5d0b398b2ec8fa7a0528c90f2394408b92a63b94f47c7189b15a19c6788fa7a584a28968a348d4b09ea8a4fca595d2c25bc4b54f19e54c9c94d40c25a5bd0d2be47d431392b24a4d092d3cc43433c47a0e59ca984f0e628eaf84ba7e23294828a3e2d23e8cb12915f0e26452d246a188fade3428b886aba3461b629ab3a0e8185d92d52d1b16b11b46505)
(br 193
(br 28
(k 8 22 0x9287917211e3e90d2322ec1469283ea3243465a8a18a508ad0aa2d46442486d0aa2845a9891ca5448f9192544649109712ad686493d23256415d451562b42a8e528e2549d0e512528a4e8c8925694a39a12042e4408e313a2545547289516a2bc912062d89991f24a3946d96606c2e8a10451c48f0451e47194715a2ec2d86b0228b21e48323e244274b305d3944b49509728e2d4578a31762b44885b0831e446ce511f2cc57065ab24949f91f28e5acb09a111e6b4c48a32a24094a17616472a0a1922ec4890f15e2b25a8929ca1544a8b0a8a08487)
(br 39
(k 8 26 0x4088f20e8794a8c95d22e32ca690516a2bc48852a4a286728d0976a98529074e4544b28a52b68688f92527a2eca1ade21a4948f90351c5588194321ea2841d7515e29c2d94d13a2cca18e55841225c8409762745990711e2ac9c95a17671820d4714e15eb38e333e32c9f88ca1e47ca6a3612d052b129eae22ca9c85d8a61475c51b15a22e46d6112d5444b45850d534236928aa25a81892ab62b6a284b86114f40c5da326483aa5210328e518a729e2ec718b515e56c5994326609728ca7a32394db)
(k 8 25 0x41cc09332ce96845a1a21ab79171665cc22ccb2b611e71886a9e29aae871a962ea192b896947c45d0314723e45c838a297656c23d034942b2324a39331c621a83883a3656d2d5441c61c487a5a13a8f95b1ca2aca2a7207d146b08aaa3654443d2d05d0e528cb912d5345453915609b45c9993925a50c87a8a0af46ce31b628a2944a86d434a70231ca4e45d8af2a28282b4a328a17c418999922ec2744785389d3465a503116514598cb43c19e5da2e4fc3991f4644b427451a320eab284111965c7289f88cb625cca5a4a21aaa84955957446487a8a23223c8195b27e2cc465335448282c8c93522746d84115651447ce34e43948c8d88aa414b91252322ec4395a4885383892e14e478a295b2749f811a3e21c598af17241529)))
(br 83
(k 8 23 0x3e8a1a4a2e40d50f11b364b78ab29e39443c8da3e07d46c8793d27e23681ac22c29c814d914a547136554a298525a4a4ad9432b24e4a694f27ab388d93f2b25bca79333765349e9b615651420e37a522b44893924a40ca6a0a0d94946590f28653c46d0723e9184b88d88f3644c9a119650c56896a1e0ba9191f45c1cce316112e53c3b91f2b24e4948a28518da9f9171911b65652506d5d428d2d1872b614528cad8734fc5d18a1324a85f14a8683a95921e57c9f8c912225aba91f15a49482a320762ce16c83a3612e999052521ac5ed23096a2e9e883a1e2ba6d83a8c946421a1d93f0b61b441851a320b67183e9422b243c95063264728e621e27aa68d2ace2448c8c929e818628c91c616c248910a61d44c8e50de1463690e5783c8e51224b4718db23232cb3)
(br 72
(k 8 24 0x5310623c178cb12a2cc1d49ca9a26c5751b1712bc24b2e4d45345726656c8189513f171494728e623e1cd59043b2e48ce30e320421cab0e32cc41135414082b293314a41c649390ee51ca795b2b29682e6cb9435348195b29e48c2d89b0972cc96aa223e21e8397316a414c295d2ca26c8db6223626a38c519052a2209072b4a2821c4788312a1dca9a3e39415a2749995d2ca16d914d459d1b0568a69289a96614a2044a94d45c4355b16f15529692b8220e6d90312326a246868d4a3645ca8a8a236828b220e24a8194529a43c5c4928aa2ec2cc9715a3948297209b24a8194d1511d40ac611b61461dc67aea23e2949712a09d41c7195e1465d8b295a41519)
(k 8 25 0x1355450f15e2ec3e90311e60471925091a0eb096711f45c5448f94346c56c8da9a072a7ab093524aa28b491b21e968a892525a8689291b3cc2b614ab7925196604868e348c48d672360e2a891f27e5357108f97653c2ed0f13a246568af23659c8299327e8c82753d1614649a8b0ace4342996f2b62cc41d0311f46c544cb0a33942cd453242ec8784b8b56447989aa7a9488391915d53c9995121e61c8fa8e11e0ee57ce327a41ca78a7a1e20e1ad031194cc464cb16656cdb059cbb41c4cd5528e3cc51cc38bb22e8795b13338c6584ea3e4fca188389fa1e8682751f4d420e9996f4944355d10f2d411e9e91f13a21eb790d16a4fd2314339432c2ed0712e1b24794328d59)))))))
(br 103
(br 55
(k 8 19 0x15923650c970a6a1aae92d10f6044f56f11f2ecad8a3a9e30e4f4a29770d63149f90f14e818a294759c2eca7aae1c69c88f848a0626c458e526628c6c8832724345da4a10d43ca19674a443c8d9a611b2d24a47193f2da61d4f21a534a18aaa3e684a292d21e8589c89ca062b44cd5513938c1c5511454b4bd98717243ca189ca1a26685843d394a42e440d191840ac5645c99343c5387747c21a8789aaaa5144e8c0a8e1dc3889b1725ac3e8ad46d07)
(br 46
(k 8 24 0x10d0a2a5a2458f1c610d4b4a18a990d1c68f95b1ca9a861d0f4e426a8daae3025a56712d45c266ad9711e638c9ca4a1e64e45390f40ca5822ea2a4a1e48f84a9225b4969714f426c879251468c847d072ae4fca592511740c5151914d4b443c8fa1a5bc698818b605b4648f90d3cc45caa92d1362ae5bc9a92d4cc869512964fc8791f42c2968f93338d5910d071a968d94f3025bc585350794cc8b88fa7221e2d93d08ca3696883862a0638ca583ea3e25a47d3912d6049e88a1593cc11d072329287190323e16c968c52e54710f43c4b8a318a8d95b28a58479887897464ac93f2964f492967272119114b09252369988691b116144a1a3e21e46cb68a1a0e28c710972ae514538b623246c87a0612e40cb95ac27a8b90d11747cb3)
(br 166
(k 5 13 0x7743c53a3238d1f2aa4b41dc8190f1068388ca2e28652cab9696047288c90f51c5b446d9b58441d35)
(br 139
(k 6 23 0x12520e5555515a3949f94729e29e4b9025cca582ec8120c2d899a1a26c5990f10f1026594312546c59cd30810815544958135a39462d0f28611462cb7ad26848d9452e28588ca3e0f69c899)
(br 64
(k 8 24 0x33a2ad2520e2b247cbb1220ea7988fa7e2542b29291b1a60f4c38955551b25a40cb795d29625cc68f321634cc38951cad095111f51c41d431072069e841d2d43c082a895f3b26a42c87113f584a384aa1e47c5ca1a15949496a8a1a60ee11c418ad41c41c7327e0e2878a7a9627a8f88791f16c51c40c3123e43ca31430a740c8792e1b751ce31968c88c879a3628e5fd0f14738c85a520f232c5fd1f21e2362d8a710721e514b09290f6518488ab2ce564299572b653c9294511f2ecd910740c41c5c84120653d2d09738c698a187127a43c8194539535)
(br 133
(k 7 21 0x4b89929e40cb78aaa7e4b4168451725c4b09450a20992b65bc5c9454d469a1a15504b8ea1225d8429a83a9ca3cc9e82d08a2e4b09450a2eb9293420394f50f14b11f46c9f93d25a43c870568ea53c228b92de144b093f28a4b435e34d35434949b93125c4d084ca1e01838c47c992365bca1a6a24a999712c220e2894510f4b42c23a8514358f)
(k 8 37 0x8f87b1462aa8d9252fe394b0a6a38cb794b15925c4d56b10759ca78838ee26a598d31e62368189aa7a1034d45684f166394ab0a22aa8695b29e6d44d8ad11e5ec308ab16650cb48b495554c728972ba55c9ea6a49443cf31a652c495032de38c47c28655a0e8d88dac20a88d843d1b0e54508f8164151651c4489b52f62aea9a0e584b78d31332c28194b4d4b69451e69c88f8879350e481a7e21a46c63d1f1664949f8d310740c6c93d1e64383e8951668c809ea1a363068693f11659c4353924a5c4ad94509a972968d31e625a81959232a383e907172514a58b314e34d29)))))))
(br 131
(br 129
(k 8 27 0x27a238452ac6b14243caf2be12a5d95b09215ca38d916a1231f44a91917651c3d98732a43c9e85099524a264872740af2ad231dc1ac8794712a4089e93610e48d4f15a26656cc395f26a4f44a8ad0ee4e46c8a154c21c9194f45c53cb912b22e126929191b25945595102c8a159c87a664b85189e87b156578b931412e9f857a1e53c9c8ab29c2bc6c98327e4d421d252a22b45d8a146c28a8c8508a7a32a384ba7a2469988da6a15748d39043976594ada4a3464e43d9af13948c6f30e0b557c578672ac5449c843956488af93d2d25349a99129e3165151930e2c85d85d93a4d4558c52e463c9a91b2bea984e852a3246c8b9232b448c68d61091246a792d43c8f)
(br 113
(k 8 23 0x29a12eaa9b746c08ad7a661e40ee4b93d29c4cc8d92324a6dc9111b42c3884b90e0c1a3636c97274302aa8912366c82bcbb9470de1cd2520a5ccaf94d2a261c55d2323e9c8ad04388113c5649d27a46452af659c5092314f24a17d1b20c53cdb1562440accb83f34659c7b09526c5c8ad0d91472bc5648124625260ca118729e5153d23c27aa79472fe31e57815aae31e2f8b94cc25c6955f0be2942386311b26c5087b1223b825d3328618d1f2ec47c25c3b95e63cdb93315546c4e49115523e4b54d13929c494d914742c1b69c8e62b53f)
(k 8 25 0x10e2a29c92d2320921cd6928e2d2bf95e1024a4828610ae538de46c8f84395651857a4610e0ec8c9230ae2048d87314e3389f9532d262c3d89b12622c8c85710246d87043a720ac9469c8de1ecb591f30e2ac54d81106af85457b2524d49f9192be48d4f07d1612bc3988123653c4e4d90a74a43891943c57c45a7a1392bc559450ae2048d89315a2722f89e8c2ab809e9f90e55c9989b12224c8583794e3b8508a70ae324338ad13928c1cc930922044d8911e407712a5d91e08f4a48c92b24a1dc3791b2fe244932f611e9f8af83f2f643c9f91632c0aa5d8a72524ac3c87d284db13f08ba1a494528ab24647d391394cc3091b17f2a621d0f2162ecb5017c8da1e21eab851a7e5091909320c2844889a1263783b0a126c1d4a70a314e5b4ac89114a464a98c507e5449e91e0de57c478ee4b823ca793d24c28a4794715a5949587d28425c4a8de13912a4f495926a8886ab64e8b9)))
(br 135
(k 8 40 0x4d4d318a1ec828a125640ca69a53265fd8f26a324a395d18748c529590ea2562e896ae6206a78950f69e8d915a2c28c8b791e2de4e85648f3cc4f55314d4cc9c851cd32d65fcb99a50e2275290912cc8d834c398a318a51ca72e64cc949832ee52c2091916686832e958a3176574a2a7a4149c95923217c998a991e20cb996f2aa4344654312d51c8d92925c0ad2ec4891923c378d304e9429589988f2cc23d0308d88f25c6706e16c359b615729e5dcc397f15a23ccb95d2b251cb793340ca192914f25269a1612d1b25386ca5654c4e91b2724343886b1664cc568b791e8b84b8bba7a29c2cd9730e2b49f9051474a49ca3e12929c958950a73cc8c8b532c1e69491b2a6584a28c0a565fcb98434a725236ca989d2ee51cd30cb4643ccbb13d25c2ec4b93d0e64e49fa3e2568b89595340caf)
(k 8 42 0x12e4f4438b93025a4949250975bcb998f102798ab1b24d4ac90b15a4e48b87991961c3389c916514bd82bd3d0c93650311b22e20c4588ba662b4858671362cc9d0564f347c8596a232378b7946071a3e46c9a85d11f1ec9288312619cc195e42cbb0a791ea582de818a32c29e9252be4d4a89332964a47991951c1ca8194717648c9693915a17d570e31873ccac94d26a4b48c9572465844950328a9f89290b206ad82e28f87326a8d97b29655cc596128a4b491aaa0798cb14e45d1f2bcb0879a3253cac94525a48c38d472f62e638caf92d23648c4d9192c29f871b0652d0d0818af14f46ca727e464998bb2725ccd32862de45c69939206958db))))))
(br 167
(br 192
(br 146
(k 8 23 0x2de8b8414f31294ac45d652d647c3cca19c636c4cd231cab88b7a8e4d451d2d0532668385c49aaae19699a16aa99b2d6394a1899a16574ba92317614c50d172d236c969912568d9612961763bc838e70f314b2c28b8798a52e49685550b1b6afb2a252918e513220e46c8b894abe20e9998311442c5d0a51a90bab0a8e28e66caf8bf2ae39cc19432963cc7292b216be81b4839a66a4ba8db14a2165d87790b274264e5306b888b9071ca2fc6796719639c9117d2969c891850a1686a8a2365644e50521a60c958b795745c1164b467a2e34c8fa961ce59896883a4620e8d9c636c46ca38d342d5b0b794b3cc2bcd317e48c8f9330cf55c2bcef0ef272498ab92e4b42d4cb17236c7f0728931768b923122594ac89190b13333d7114b4d44cd05079a668f8c8a5a23e4d4b0a722165c4b0a364ad03)
(br 134
(k 8 22 0x1232fe5ba5629696887b2a21e8b8918ba73887ade21e79879aa61fc43d3315b41c23e7191746c46d0b0bca524ccdb1722664d4949de31e5acac9352526788781ed394cc4a55b0a736c4b8ada3e1c641c8ba3615338d2b2ba578969072ce50cac93530652c8b847a1e09e91867a1623620e5b92d2b654c999b64ac5c89c94511759c6d9593064a47982e44f4b45e49c92326a489ce0954cca889d14a5b49c9352aa564a28913bcbb10709d3bca289717e21c21d390b745cac820e998f34a54d12921e5641bc53a5a2fc4a4d94d44b44d5235ac5655b1332468583ba960fa45ccf09197d1b63150746c10769d291e65cc8d91725aa186d97d2465443b8f315e4b4ad853296274c790b4acd3)
(br 148
(k 8 30 0x15a879665bd2b1a62d443caf2d656c3d87397621e9988797e5b41551725a1ce65887a3651c2d89d0c8a2e2bc5d9d730e4b4b597d266414879e65cc22e4cc8286f2365089d1b22fc5688f0ee52d0b2f20a2678c889694746c50d0b26a2ae679390af45c2964a96d0a656c2546289d674c39ce21682a3e23642cdb0a107d1321d45293505b36c918d32b64ac718a2ade578508c2634515651652743b82dd1752c50c4eaae25629c8b89d39c48c958b70ee39cab96f0c252c2489593a828578bb1a6a684592b1bc45cb33bc356176a1953254a28a399b2ca2951b0955cc51ce309d14c2553319628e6d86db0e14711759c33899061295450673145a8b68ea30ec8853306bc8999af12d46c3e98b1c61b6bc9432da1b6a3917534322cdab60bc8ce5dafe2a621c50d174e4254c294d63446c34d792728286449527243c1e9332b44d46c95b0a134cc6a1610e10ea293926636c529055c507)
(br 141
(k 6 21 0x16e41d2d1b633c79891aaa1c640ca9a9a6a51f47d4714541c6dc631665ec5156710740c514db12d54434ca2a1e54d7915563443c718db28e9594b10728e50c798db2ce4aca9a662f256c6c8f329650d172165c4b095d)
(k 8 32 0xbc8b91ce21ea996d1a654441d2328a36c5452b2fa5844ad0b0cda3e719572ba52caf99b2ae5acc596f28a54cb2a1e42c2ed4d10b60c40caf29621e6d81cd0f2fc4e89910f414969732f256448cc198f2d625c4e97f12d11e275332ae54ca18829c642d070bca0e176cd85da1e20ac596b10332438d0b1513942ec8590529a3243d943266564cd95520e39cb90af1c64e881b5221640d2b47c554414af94d132879792e65645452d17e60c4e9a69a82b2b7a3e5c4ae95721e584698c528642d1705ad0714556caa99b31621ebd8cb12336c99a5a5f441c918bf2b25f46591750c798e32566a4b095d216a3841d3528e40c8b97b1a6584b794533c2845787f2ca1dc7394329655c4ac81176534ac94722e7788b92d19e54451cda883ade43d1f13338ca29051de56d39)))))
(br 184
(br 156
(k 7 20 0x21a2568b94d11f09d6155911f39454c8ba0a1c634cf327e31e838a9a066e5912b61ce41c7128e47c1a640c9f94754cab92b23e8b8dc91758422ea98d316a5088b91f2be868e549440c8bada0539e645c4995716a584928599b638ca509d27eb686eca516652ccb10d4cc495074a428ec291712b4a4ac8e30ea394869b214741c958929032be8b98729614294892afa266a696111741545)
(br 148
(k 8 27 0x87852aca674739612ae1f40e679a3e1a65c879a3223e5d8859c61e68d88ca6633c1768791709934c918b33bc868ad167322614678be8a51b6614bda86544615450874fc4944d724b585d93f0a19765ecdd9855144fd0f22e17641cd30af1f4778cb15a3cc286729071de2b479a0a1de1de838a71ca364678cb4cdb70b494543c9995d14539c5147d19646c1f4d951cb2a6656cb597d2d2544a18bb10721e52891a8a2bcab8a1a36176928aba161a672891a2e0db5953f0e733c43ccb09747c256b290f0a747cab94321a42ca29e61761545295a0fa28a6ca8eb782dcf32ae0fa364a284d93d39cb99512fa38ebf87b2d655c5fa1e22ea189591714a5ac999af0f655c930ef34c43d1b1c642c8c85a87514a8686d92b32c42c116d39ce8f8cf52c514a392b1ce45cbd91f2ba2fc5f4f310760cc89050a29652ecc28b518a4143a99d1e65841898d2ba3993d1734fc51cad12b1e56d)
(br 146
(k 8 22 0x1595742ed330a12bc9f8ae8fa20e698a71654ac41c778d31e638ca190d1722848d87d294575450bb28a41c9fa060fa5a85c85516f45c85885a8a286b38db2be06d15a8b89d4f44f409e2aa7e55c8d96525638c40d4529434c4fd2b13a4f5051432d440cb7ab2b484cd592ba0baa289923e15a264ae9c90aa1c4b924672ade5f46796b2f646cac89fa0e7544fd3d2be08f5d4568ef1ce3624ea0a27a8b8adaae11e4cc45d1b27a2365d98f1c62cc5c8d31de4355d06789d4cd0b05bd3d40c738b326641c778cf2fa55c7190b16546c86b1a1e65d442c8d9c639c8c8cb1a6a1899a562fa246818818ba2944ba8a488bd9331ce5148597336e32d470798d30f31f49594328e27e5f90b2ae3944b9455bc47c45c538974fc919432ae34c8c869a163955d11908713a34c592446d8464af39c48c4148bb2a126274a5064a46a291b11742c95a0626641c9eab23bc79)
(br 140
(k 7 22 0x9720a26615e39c8f30e5cc6591b17255c39c8b91f4fd5d2c211e3a947172a98bb08b95954c6994a55c3e95118a5848d8b340c176aea862542a29996a08f4f4b687d11f564599572c251cb491b16a50c4a8ef27427a4e91b52c4cc5791b43427e8187d2b22e4738f328e50caea9a2a251d2b)
(br 172
(k 5 18 0x1a67294722e72a0614aca90b1c6534bd9691954cc09a534b5ade724b4aaa2d4629752c255ca599d)
(k 8 38 0x1162bc4d96d1a61dcada0629626cad96f2165f8878f65944fd730bf36453a7a21e6d99d13d5ac4f5330bf2dc0af91ea29332965fc4196b16e34d3d2ec365430db55445ccb09d08f116818672d63645c95b1034cc22d5529650c658bb16a244e713d15d594ef133585232d255c4b88188597e314a38f31ce3bd2b08784e94a5145b87712642c698d910e2de828cb2664acce95748cb28a59de266a38f32faa881bd0d21625ce305ca565a54d0579172a286a3633c0db196b7903081916478c513d594b599d0e35545bd470fa5b4514d32865fc39cb936e5f4b091b1434352312e21aa69692ae2d49fa0e02bac49472442dc4794a1af294e754c2dc9d2e60bf40cb916f53422d43336176b5850d6f0f6a585c87341c2e4cf13309152c5d9c62ba57c5d94b5b429c879471962dc8389518a5750b4f48d9570fa4ad1f))))))
(br 168
(br 140
(k 8 24 0x1651de36d650749f84caea47c4a4cf07539c68c950b5175074550cf5140750312d14a2fd5f1752cab480e98a27e4a47d01d1e68288d857a0632c6d8949763cc414cf21e21e0eab2a8e28a628a20a55949497f0db6d451d232ea4150710f0b54ccbe8b69ce2441454514b47c41499a0e4fc8195f6544cc4fd0d56457d3d04ea8e4a45698d122094ba88719e14a3e9591322042e8c52e416751d653365fcea97d36a644c18bc9b63cc51d232ba52c7792b2ea4f44ad3f12356441c5793d27e5e481b2a414d3)
(br 143
(k 8 28 0x8284e8a594a858b21cece9432f22bc9989aa0e51caa87392213a4a4cf16f29666466d0b3a662c648e70fe43d3d135256324a38fa216b680b29fa524ac999792be51cf30415351911cabe8cf1e61f49d296104b694740c665590799035e52d13d1761c68387d09aa52879332960b23cc9113540ca395925a40841c5925652c7993d15940c274e34e450cb592b28e3cc52cbb2b65d4ac87f26643c20a1a12942c39c4ba1a41c4acf32662bc55c7384ba1641ca39c61fc294ac92b0fa878578579c66589597d272818e221e55c40c5f84540c3e99b0e24cd9504a1543199328e1ec5b82aa0e4f53514a6e47190d2521ca798cf07f1e6aa89498a5c8b38c921e2ecaf90b2ba50ca59792aa5d48290d26640d1b)
(k 8 37 0xbb03ea0657c5d9072f22a8911ca55440cb91329a8c50872bea288191e14e2fcd331a172a3853881af2b984cd2943439c9692918a55486a722066584ad393bc6755d43c1de2ed0f25679899ab626a21a738f352c4cce310f094a8e22c6d97d2ea555072ae154659951ca514b4a860bf40caa95f11e50c868db1e638cae94b28e85836c9a8d32ba3cc998a743c4896d11e38ca18cb20e63c64887a1621641cb0a8a554bc9034fc41d590714f44f42e443d3d21a4c95d0e318d4f55f15f4ac40d4b030b4e1d46d8cb50c52d0b13d4fc2ec7192b4d44b42e55f256728a59453bc41c52d0f0613bc658e316d39c4ace528a94a4605ca5256cbe9751de5650d33c2bc4890f15a3cca590312e3949ca0a2521b6a1894a8a654324b731e4fc958b790f2fc326968bf57cba8879451a6868ba99e2664a5051e61074a50b13f52c20ea2a065751b)))
(br 200
(br 140
(k 8 25 0x4a59516d4b49e88114d274575b508225ab28b907d414655250b556434d0f2fe3ccbc96513a1f4b695931a64d2d1722063bd2b2b613a9e86252d27a50c5c87a081a9a5d93d41c54cb287d16a56c9595924a584ae95e2064ac9ea7e0a54a41e95ab489295925a4a4be8991025d4b28b51729986544a49d29440d0513d3145a54b24a11b43c1729684aa9a5d8c90bb4ac4a5610bb52c551255646f45d85dab22e469a6614a32a4f4e720623e8396129614ab293319e34cc68c92b24b8968f33625849295927e4ccb50c90b5664b48ad5741904785aa1ea984cd0327445d252ae2a69f83ccaf5f46551b13d34c9181cd930fa94881a562b22b2878ef52cb68ad1e41594f4b296d54cab8a9a9a2068d832a9fa9a958564b2a665ac5993f2865e456c24d1f5352d15907991e47d3d2862b4be87316a5355d2962e491)
(br 148
(k 8 26 0x27e43cc289326a36c9691b24634c99852a0e50c92a0e3cc678e71de6a4b08b92d256c395572564942bc2a9234fc26c6590f2568b84f51720e48cabada2d285869a8608f9e64953f05539496a3624620eb2a66b784151f23636c9e9932660f2679171ce1b68392e2d213a3992526a4cc3c99914a0f4ad0b690f4f49596123625a41d4313d6a443d3311e5342da9697d08b9b74b4879332faa68b4a4a5942bc8794a4d41544927aca8b48712e4bb10f12b0e612d2dcf35bc718cf1de5a446d4329a3e838c85a7e33c878e71de0fe8f83650f16945d3d16561c4a8595695e445d2d13d4d54b0a516943c7796d19e14a8f8878de6a4a69331c614a838879b623e9a8b6afa56d39)
(br 156
(k 6 18 0x50d254b4f35bc3e91e22eaf94b2d64d499873a563bc4ac9d29a12b54d7d0a594d2748ba3e0a74cd61022d1f41c7994b25a2eca99c62d6b695b)
(br 176
(k 6 25 0x12b32a62cbd8db2d66f47194b1f49aa7e56cae867a6641c1c64fcb7933494a594a246ac9990bb3bc41d4316f15f19623d3343c4fd172d22e4b694d)
(br 149
(k 4 6 0x24a56ca58b7a1e3bc8b90b)
(br 172
(k 7 26 0x17643c9181889155c4b56918a1725c91ed1875103246cc8d32aa31440d331175ec274aa92a9e96b13356c43c8fa6a10360cdb11f42c494cf5bc2ec17691857a3e33c6d91eae88b92309eade3251f1b69f823e81ade4fd4b11f50c48cef08f903072a0691848c8f64c5996b4f4c2859af627a998ce96a3144ccc9aaa2f692887a6a22e43cd310333cb4887a863bc6d89293f41d5310b24652c929c621e47d4d10715547cb28d333a38d7d)
(k 8 29 0x23e8ba7a664a689d20e43c206a6a362cab78db10342c5347d13512d43c56d9530633cc9965087972818f32e4ca8af2f663c5f97f1ca1226790f1e65bd1b10f1f42aa2a87d5a45ddbd11f294b688fa2e25aa595f10357405da2e8184598a0627397236c7988f8752aa83995069a2e5285cad236448ce329a9e88788f89245d0510320e34cca94b20a5757d0cf1032469e8b52aa414998cb1b246c83a16bc8b685bcaea0634e57d231e6414b687d2d2bc8bc92355440883a8613341ce318d23e554878b720a324698cf20e534409432f68b8a6a36a988188b9055bc6d8cf2d638ca58aaa1657c40d3d20e9284cc829692ae4fd7929a574ef)))))))
(br 216
(br 156
(k 7 22 0x928af295172d65f4a693517f39ca58b311e352798cb4a50f12b1174953f12b36c6788785150f15a73a6619d45d590565254f41f52b40c45c929225b496843cf30e24d452ce719e45d1f2b616a514bf8af2b628a678ef12b4cc2e6579a61ce6c8db25a868a6933256624b09c624a1768f93f2be43c494d310f32c43cdb17323e818a290345c5149115b5b45145a47d1b6508ac9034b507)
(br 148
(br 92
(k 6 14 0x12639441cd3082a96958b98e73bcd321a4ac5988f12e52c2ece743c1ce369021ca39cc5133236294968fa16e294f30e71761ce7287f2b434ca7)
(k 8 23 0x2c26e49f94b0dca1e47c52cf32743c8b08da21eb98cb25a2668c887a7a23ca589743c43c36c5d89e7387391708f43ca5a5a1ce3b8a710f25a79864d0f23648c928312de57813ce72cc39c59a5632d450c996f2bc95857aca27e8f94b3144b4b08ea21e4d49696a29a4b49eb1a1ce42c2464ac4f0f61fc514ef21647d0f10b32c54d2d10f46c4ac4599325a6c89f9452c250c858a5a5679862d0f2325e43a8830ee1fc368f31de33d3310f0fe534a7091ade578fa1993065e460d6520e3154516a09313c7d10f32c2c22a9b21e653839c86a5646c67a96bf864cb7864d3d43c8d90b51443d611a96dc8f9ca2d25f4ad025cc52322a8728e21844c86d0ea0db23c4fcb51f4394a297626a5687994e364d18d357443c5792d2fe22e5bc8587714e46c308c50af514a19331a64b4f310f25a6d8798cb52c24c7292e1968384b907166718839de0833bc8f8e306141c24c9b11f204188719b25d83bd692b4a5))
(br 140
(k 7 27 0xc496e7996b2d25653d11f0eaa697d10f4fcbc96119e13aa590d1de21e6d89695b24a66c65a0e19547d430bb48c47d0513f2d423e67a3613d2ec82b1a25a47cc90af21e6285653d10f4b4a187d21a4fca69a611b25a3145d94b2b681a56073a4a47c9f98d12a40d593520f2ba97918a29c9591b21a2f2cc877883afa2e5450b713a309c92960af12246d5312626c4c8ef2ce29c8696114a25ca2aba1726992314541533)
(br 176
(k 6 13 0x12340c8395f4d4ae8d90a2a56a68cb1ce33c4fc87a2e5a4ac96f4fc4fd2310552c56d3321619220699a0e13f40c6d9332164d47f0793bc27ea5a2e14e42d5916f5a457c6a50b51525)
(br 188
(k 8 33 0xb743c6990f244cc8d915e116738bb16e34c8390509b594af8a748c34c99a862063d8b2a965ec41d6b0af32c6788184ca1e6d89191f42c61ce34f44cc698cf2de5153515f3244d50d15f15f22e9e97d21638cb490511f2e4868db2da3246998d28aa683650f46c5a4b995f19e42cac8e711f43ca18b51a652cf31171e643ca295f29a46c8196912311f2e53d12338c1b6a693d13329a515652f66142ed0327e43c5a8c941c1768b94d23633c798db28a16647d231c67282e4bb21ea18a58919c69aa5a1331ce879690ee3146795b27e1fcae8af1e62d4a68bb1c6434ef)
(k 8 31 0x5653d47c2be9e92d27e8197512d4946289193f6a465ab28b89ea0a172c284fd6f52c2b2a996b33c2468ba860cf3cca192334c6d85c9de20abe881a0e17671877a562964f4bf9a92fa5dcb58e32ca41495a8a27a57457d4542c42c9193d27e2dc5699328638c779073366353306551f1954b4918acb12284c294b2ea314a2a7a4149597d43c51456cb7a2e4b4b28d31b624a6790721e5ac95a361ce47cd68e31b643c40cb795d4fc2369295d41453853a16564288a1905102698929de10b495330a9a4a839236742be8f9431b634ca58ef2166247192524633d3507f1254d452d2d4345a4838c39732fe22e5c92318a0ba728b2b522b2b49754f49a9851de42c7197d09fa5a8688f89eb263bcbe9891b65acba90b36a50cc290d33ab7838a56764674a128a46d9913f26a4ccdc91b286594828ef36a284a292b25a5b54d))))))
(br 156
(k 6 15 0x27e26a958a5a2e6642955d2aa10729533087a56beb0a664ce9171a65f41fd252b64cd0d14763c45d031175146e4ef1295b45f559)
(br 146
(k 7 24 0x94a0a20c569551ca55ce710313f39d1707d29c4b834ca557419639c91a7e5b8739b60fa678949722aa3cc39d2b38c40d070baabe60d451452060de67a1605792e8d96f51c32aba9832322743a9651b6434a5881a565d8858aaa0e9a9591070cf40cc692314539c39d190fe9989487915952cef)
(k 8 24 0x27e8c8b290d21e3bc36491a2e57c40d4d16f51c1e6a394d1a6144aa94b4cc7288b90f1b632c8d9472be5345d933296858cf13341d456f4818512ae41cbc95b29651c7791727e38c859851ca2ecb78492aa3655910d081a6636c32d6f17e60cb295b1c651d2b12b3bd3516f1e65ec9994b18d46cbe94d28e5b421e95a7e64c738cf0972de5fca195b1332ed0720a10720a45c6794d29650d6f42c594a593333a5f4738b914a1d4629054641ce2566c8fa51c4b8bb18a4d452a1a1052bc6c95757424ca186f4612842083c8aa1727396d0e32bc249de94846d571295bc6c95329a64cc790319e5e445d0b16f38c2ed0718551c34d5d2ea55569))))))))
(br 172
(br 143
(br 134
(k 7 17 0x4584b85f9ce96a96272a18cf20e32a5450f18a21e9a8a5a162bc4e4f3097464aeaaaaa9b2534d884baca5d43cd511394d407f2d54d574519190f343c4e5070f321628d6f11929c2a67995e9f852ce324656c858cf2e23ccae90714e4d525)
(br 113
(k 7 21 0x5c4a3a5a8c854d1930a9e95d15adb96e5d9070cf50c2953d15a52c558d913d2324a84096a2cd3309192a50d39045a7250ca593d3142e222aaa30e2968c9552de5749ca9a2a62ba8c8b54fc10e579192a652cae8b515a24ca19960528ee2e49727a2b4c092328652d0b13d27242ca19ab10b4b4a5a4a1672de5d9830bb55c55d5f2fe54cae93f1b22d535)
(br 169
(k 8 26 0x16743cb98c593345c2548794a206968ab27e798cf052a06b28e717f48c1fd332d62e22550710332c26683aaa0aa5ca7a2aaba84098a37643cb50b98c1a1e0de6793d25a81865aaa2ec5e4872ce2dc33ce72469a840d2d21e5e547043d574f4aa95120ea189993d20e2dc7391710355c9696928651d250879514f4ef08ba5aa584fd752d25ccb395b2ca51cc289f94745c779071760752ca6449687912e4e8b898559d331ce206658c8aba1034fcc29651029189fa8613a5953d14b26608296907744744c51331222a2b28312d250c918ab5f42d44e92a0b2aa25290f2e519)
(br 92
(k 6 24 0x2be54424d7f1065bc3e87327e2b50724650d3529626a8589ea2e14341ca528e17642cb58bf2ea4fca394d0cf50c998ad34e48c2894b43c4b49a925146aa89e9de0c68c857525232798c098a2463157d)
(k 8 36 0x30683a7250ca68ad1e65a485814d23cbf9762fc648f324a16d0315a5544b85d9ce22e9f9831075ac40d0b0e70f340ccb0cb52c4fc5d8f32d21dc5a94b4e56f0b8a722d4a894d27e6782d49297930a4d49185316620c5690e1dc365571672ec4b89f93945c41cb7a6620eb588bab60e61768199e52ca185fa162ca818c50fa2d492883a6a5f4cf13a32c9687f077047a068395e2be438ab97e206b788109c87740d2312345c57c9197d2debf84899518a5f53f0479768589c93d27e5a4af92d0fe22c5f96b24656883051a0e20e5f99224642d5b0aba66a181ccb2a2e15e9c9332fa56ca18bf15a7994b62c4f48194e2864fcaa84b8b79768397d29632c628b539cab091ade50c4cd4b2b6778838839231de1f441d0314e2ccc18ab996b78bcad62fca18b528e52c6793f43c0f31ce40d8b2aca698727e574a590f28e4f4594a50f231519)))))
(br 145
(br 139
(k 7 23 0x1de272bd92d2322e441cab0e627262d0308191e9e9670bfa7a4947f1662e60fe818d315a1cc999196ac575430818e54f46c9192ca20c5a94715a554a1ab620eab853a7e52c2065f8ef2864cc5694b43c34d0d13d24a2fc838d921e554a190d1666582bd031b24344190f2ec4591e2b4aa85b33e64cbf8ef21a1ccae90f2ae4fc4d94b28615a8c93916a0ce55ca197632ce7)
(br 115
(k 7 26 0x2329e91927251c5d955286e28ef05790e2ed07071104b08adb5a08718a839c62fa5c8b506491e46421c9d1723e89292252c1451441b53d15ae295714e244b089516a6b50f17d20413f21c878c528ee295135a868152ca17452935)
(k 8 27 0xdb0bb4e49e93508f10e1d49a8a29612a69c97f192818b08511b287843862a724d4b29a60af9751d44991e514b996519636469b0e27ab58272578e32ca57c45ab61a65d93d17f40cab0731450c45c99d2fa288755c413a488de0a22f87b1a615cd790f4cd070ad2cc23c7f05589c90e8383aabe538b290f05121e324728b52ca15341cd9166819351962065585798a2a68691921638cae97e10734cb2a8608797b2ecb2a0e20e6d8cb04787512a8388740c4e5431072fc4e49690f3562725394312621e4384e53340c65883a7ad389e8cb1fc595192baa3841c69b3a2ec8696510f17638c872160e341c310bb4643f93d2ba4d4598db2dca585bd07043a0e3154512540cb6847aca24a8587f17e544a58928d312557c818c52da2fc3fa8e2be8c8b311950c5b9a755c43c2fc728ab40c8694307338c38d9d2ca55c51d194fc20e6053926a57c5bd2527a2be8c84e9a62de5596527e52cef)))
(br 154
(k 6 26 0x18b1ce24c659032ea664c38951728395b2ae36c7190b16654477945039a1a54cb79034fca195f29a4f4ae94b)
(br 146
(k 8 27 0x15e28a56cb98791060c8a388a09133ce703899ec18a2b020ea4b85d95640c1566793a16f32c5d903324364559a614728a5d8d312626cef0d3153274518e791638c2bc8f1de4f5394cc28aa990e36c19e2744b8d94cc559573065fc5f95b42cb4a0e10b41c5f8839a62d45b9391ca2bc77abe0465472443c9650e6124c08d925a5549c96f2b640d333cc4654329643441c62c67a0614e1e6db818a8e59c365832be5a57b10314725d0b0699de5d8a293d21633c24cd350c0bf2bd0332c2ec5a496a06ad8728818cf2aa42d451734e433ccb1035bc50cbb10334ca38ef52d17)
(br 150
(k 8 27 0x10316f0999962e44b9471362d472a06364698bb0cb52d172ae42d1719625cbd9812ee5bcaf96b15a5cc799572a253442d47272538798fa272aa84b9662fe11759c99a062d45d94b39c6d859d3309b27e42c6d95f0b74cc59cab8f316653a7a1191cccb1b226632d6f167544a68cc9a117228aa8a8e60417ea9a722ed0f0c996745cba8728f34cc59d6f2a22de2e465b5e5e440d4733a2cc4fd0b1a6534c094b1b65549cab61b242c5fc4b95b2de9f8cf2722a651d0f2ce36d0d0ada8e22ebc96b21632c5595508b95e364c187532225c0964787d19251d0317933c33cab21634c518479172044f48b93a1045445587546453452852a2e5ca662664655727221e6d8aa94743507083947172434a2975464a98ad16a394a69552fe57c5f9812725bca590b15527a5c4b79394fce3)
(k 8 35 0x19caf136528a730a41c5c8d31563146584d15b1ce728954f4a383b8cb20ea297533a52c3a8bb41ca295f1c63cc538c196e2c2678678b614e9f85d9653bc33c79aae0e623c1e56514e578ad0ef15e2e83c8ee075244cb10315e55c9f8772ba22c659c936226c4b8151562ec5ca2e0ea268544caa8a2a8578b922e204c510f0f26989501d1171ac7796a2ba14e122324a2a0e8194b1c621e5d8b29de28a65871822ac25a88196618a320e74645d8cf1ca664244b9119176a28d31b63bc4f5390bb38d430ab820a861346c5190ee2f6538bc91941c2865d9730e6ad8738a721e4e50318b2cc4e472b3a52c65a2e544930c195e2ac4f4e713634c658b91662d4a5aaa052b4a5945e4e50ee274599074f4c299d28e30ea995d2ea0eea294b0ea6c850ce512a3145a94553419e8395360455c55d7342d33))))))
(br 131
(br 130
(k 8 23 0x1230b250d2b34cb989190622e5d9510bb38c20c9caaa25638d5719e1262ece715f25c9f89f8af11e1f471825caf176aa8cf46c25c34c47a7239ca312b1234e43c96f27a1842484191e0fa7193f12e0af2de9593f2745d8cf0a54a4d90831232ec9f92b13239c5ccb711b25c236b08992bc2524e4e31de53448d2b2840969c8e24a87389ea5624c1f44e92307d34d7934215746c189812ca5cd5115113d48d551812565c8b28e72e6534af8af584236bc95514a584918a1a7a508aa96133d0f0959b248ca195f11e46c518a11c62ed0b03b15543caf88d99e42c5f899a2e10b28d6f32c39d190518d911e9189927e4cca68e713a544ce93515e46491)
(br 179
(br 93
(k 7 18 0x1250aa40c5b8af11b24a0e2968ba0e2a693907b4d450c99838a8e42c154369a64d4a102aa5ab685951b22eab82a88126a489190a11029488b8511ce0941c4cf10e0aa818450214b420caf05c8aa4893a0a12bcb789b0831dc858a30f636c2a8814ac1644b5472c20e68c90b1474a421694af62364b48ca1a21e1dd2b0592445a5390552164e57d11b2561dcbd896a1a42d35254254388611461cc408719172864b838a524d4bc89a92242ca5)
(k 8 23 0x4b443d3312d0a543c9a93a26ab08a393320c43d6f133236b8896a7a28eb69570732de42d292aa1475bc81a4a3428b811e5189146c869712da0ce8195524a1228591710655d8118127e216b78bf14d40d2b244659532c22ac41848a2e554928818670e620c972ae2069588b90f604534a9a1a2669a839d2b4a47786599e06351ce313325640d6f2bc1ce958b7ae2146a399319e0911cc2752b20c4953f12b25c819b21252bc4cd172da2b6ab94329a38c6d90326a0a14cc81894b0e878914e44ac20c958ee4e41064e862a364d4869772bc27420caf0c425c3c8a110220c4d143236c985f8af272ab84b850a721744090b27a4d4b291b21a57c5a440aaa12ea88b995f1021e8b212a4a44093d25a544b895521a46cd902c95e48862a321614e50f09c95e45c9687b15619cb594326a46c8c93f2be55465d0f21633c488e628e43c9c92b40cd3))
(br 186
(k 8 33 0x24c9e8e3106244a695f1720b4cbae2164ad8d0af22045c46d3622f24e8bcb2a0d4a896116910b1762e52d23643d2b2ca3144cd53025ab895f2de16471174418813a22448585d8a334234d973625e44e88715691821c9717618a5ccb29514cc4e8a686a10225438ade2e62ecaa92360434cb912221ebc92d43425a48c8b8ba53479095ac2256ad96f30a5cc21d230ab38c8594d0bb33c4894725a29a50c91af29a97d16f12e34c248d9312102c08dd9760b248953073afa438a9ad22c268462af21b2818af969275251171172ec5c48ba8e24451d7906343cc4857d616048595126a5288b92314a31519)
(br 109
(k 8 28 0x6f24651caab4a6c5a92562446a4d309d6848598f2a25c44ad4d0ef7043bd7912b1a65f894a1e15f28e94a7a24a14e4f52b0fc43d3f14313948c2752b27eb78a6a060de4fc6ed0f23655c46d5f12b1dc81895831a36434b786f17e19c8795113d4a448a5a4b8a690f11b2864e55f2ca4f56108b10b4949c89293a4fc9e84eb2a32a9687388a2442e2244550c665422af217343c5f5232165ec9284ea72948a234a33ea6a3212639caa8790fa57c3b9191421cc518aa93d4fc4782744988a34ca682526a4643d8a143c11e9ea0608a3153912a24499)
(k 8 20 0x9588d92315e398ada0633c8b9652be64c4189a92343caa94712b2060d90aa8d96f2e650caa90f604611472b6534af9652f645ca18592de40d3906142c9f840d2b2aa23ca187b23243c9c92e10f5dc9284caa64fc998b4a2e0b2b59471de959575bc4183649695b19655cd095134a594859190c491099a2e0f2928d914a5444892923243c970ef0cb28c6111921e738958494e748c39d171714cc67867a165d88b93309913656cb58bb15624422e2e8aa28452a461722ed2512331451d2b15b5a50316105ba2e2865552328e31448847a1e2e8a18b208ad88286b2a4655822a522864e812d2918b2ae8b8a18c6494a54e53d)))))
(br 119
(k 8 26 0x9992b16f4f479947181494738bb1a615e949432ce1a74f49989ea5216c2bc91a724344e54b181494a187904d8912ec4f48121a4a49188f17e14ce745c41573045cbb2e61f5330c96c46992b252544a5a322568290d286544bb24a21c302bd96b29a1dca8a52176ae85b2ee36c7186f17e22e594829a64d4be88b93d48c5189e8b2a5620a519550b61cead882b021a64d8b28e72ec4f52517e38c6d9435bc4ad731472568c9262de2868289d2563cd3f01432ecc1ac2bb95328e5e4a69652be2969495b1553cd171c622e8c95126a4fd5705ca7a1432745d9551721764f4e70bb2bd2b2ce57c9f894a8e2862d67392927e2bcaf9472ce16cae9234cc36c8f1354340e71b65ac9e8f3136d388111e434bb0e71f4b9823a561749fa3217f4ad4b052c61d652d248c4393a6045c8814aca10bf04f17652d2b27e554478a155d0f)
(br 115
(br 140
(k 7 21 0x21e25a9e9472a22063cc57a66236c489f8e323650c9709714650c8b9474a432523014d4d40c879a12ae38ca998724a306a392322e4a4d8a5615e26c878f312b25a48c9503092a5b8928a613648ce315f1dc518912ec5192313a4b4ab92b1848689924a414128310811541e84e9221f43ccb308143c6297207d08ed89032ae51c8696522e48d5d)
(br 134
(k 7 26 0x38c878bf1722a22ad351475849f973286654bb14a25433973116274aa8f32ee5eca58e328e56c4b93f15e9585856721e11b4ad4727e5e43502ea360c6b0a4a28eae96f12d0954ac67a2e2a25bcc504527e52c519432b6624c09cb06a5d4b09a722e17651c5d21e3145293548c4d539)
(br 81
(k 4 9 0x26c9b50d234f4528f30a65349a90515f20a59d5b)
(br 101
(k 0 0 0x0)
(br 135
(k 7 20 0x178b28284bb2dc2a6bfa961745346706745cb586156b4cd2b1e655c5aca717f2ae51c9a99d2d2605a910522e33caf96f26651c799575845851b14b5e44ac918a9a66aa83996514a19d2d09d4e48284e97f52cc089918139462a5605e26c4b96655c2e49112b29c8d93550c26c8f)
(k 8 36 0x4f448c8b2ee61cb48731664fc298972ae9e8b09233642c867106296a18a1aca14348d2945c6d82caa5a2e25c9fa5627aa8828823c732ae5ecaea5225640c9f83717250d5b2ca4b4a8a360ba4ac911231174ad3911710307f4ac50841aae5cc5bafe5d85d8b3a362bc4b96b2a25f46caaa11b1dd330abaa64a49e99e053a2ead9732a236caa93925250c21cbf266b789f8bf2ca29c5d85e55356cab85f93f15e958b719e5442bd291255f4b584e52b4ccb99e6027ab62ed252062ccbe9651174b4c08cf2de4cca8973252af85d8f32567189592d5342968d9552f2684b39832be33c174f305d4b4b48a508e4e4a69612ca544b993d51c1611428d9434ad351550bf0e65ac3c86f12225c9e93317636e2d6c095e9589588e2fe2fd3912b40d05))))))
(br 135
(k 8 27 0x46c9ea8651c5d88f54cc09331969688cabe1e68b94b12628432c8ba0615eb0846ca3a5a1965ad1929c13a999732cc05fa32a9a5a6d8b39032666c4ae9612a24fca595742c6c45d95722e6a49f9891ca5c462981142584a5a9a14e82865822c9d45c5395710e2cca1829d4334c5da4617e50c999614d440c698a3196246578bb1e633c9aa721b6316c48cb17233c518d3232246538a117119e599571675445d9814a42dc9f85b97e48c4a56f10342cc38b31394cc172828992a22048d8b2a7a434948b329c5ad5517610b59d1709eaca4d44e87f1765449696750c1394f4b754ca583156b25c45d1901f49d0c55348596e17c284971832fc9682dca12cc3f8a5a32132499b61532fc5b96f14250c5398312e42c9f94b21c29c4f4c50fa52c4b8a69b609a36d6728655424cb30db61c2fd1725a284858bb55c42c408b732d2b)
(br 161
(k 5 17 0x10d42c959251e645cd92721b2a589314e28c5d8db1172962ec9a93934c4b4949251264ad330e348c8c8a1)
(br 139
(k 8 30 0x1571b24fc8f22cb2afe604ab96118a1ec3396f15e46c25a48cbf122ad8ada1614ea389289e95e65872a6613632cb3a72818818cb2362d24b4a69651362064eab64cc9c85c9a63644b4ad96929cab98715b196a58b4902798918cb19256c69a0a0d315e9e8d92ae14ac09872be24c91a520ab95e7988b13628e6593f252245190af95e5e49c9192465fc4d85f93a86829c585253cc4d8a10ad9e632d2d1264e49190555415e254ab8991ca46cf31365fc3f8d313a2fc309050d34649c94b12e48cb717608ca5a818bb33c36416e648972525c465a4a434999192aa33cb316f1551960595a45bd472bcbf85fa5a0e6409e624c2fcb920a48c4b5191762852b)
(k 7 27 0x25656c6da3251c4b9352fd3f21a554948a39e62dc4a44ac69a322846c96521a4d433caa9792d248c6595b16e4b433c9a92b206c19bb33ea3a3621a9988d92b26a4b481ace12d4fc94a161252569f9572329e92d48c698e52aa28c4b9bb33e60c5b8f32ce25a48c7299f2ba1cc5097314640c92a1656ca994d26a36c94957266b798112d27aa5855d2313228c7991b12e59c478b72d24a4ad95126a4cc509194145d939)))))))))))
(br 157
(br 87
(br 103
(br 134
(br 172
(k 7 27 0x14f24a30e8385da32314a295716339c47cc90f31f49796f1253dc1749f88b26c3cca30bb2ac9a87996f1ee2ec5587213e2344d8bb1165ccb793f18a254799192be658658b1a3e3dc1c8c512a5b4af9192ae5bc9f8e71bc24a9c96a1e6ae84d4a72ba878719b61072ae39c8fa4a0e687a6e0a726e4b45591f494b910f34c1744d90f2e60f67b8ab14e34d17)
(k 8 22 0x10626629c26c99136b39e65d4c1a8e25c4e95319d11a398a389b14f3cd1b25a4dc8797328e61c4f91f23621e548b1ade65a6a15117423e79ada1684948ca8e25c4594f25e47c9b9070cb604398514cb4d44b039a36196999370f32d432d871875b4ae94625228c3653523247c5451b2ac4cc32c4124a53cae91f08d0b4bb0a39762a29a8ab26e29c628f32e4104a28929e609b5151b10f5948f83e8ea0b25143ea9a23eb69371712aa5152d11b17325a29c8798707a39c7d26e53c8fa6a0625c9193244d447cab8fa0b4c395f14f39c4b95d28a25a7988fa7e464b78ae8751e68d92f38c5b42794726e29e96879a521928c81e47d4bc27d830f34e45d83ea1e6d83b91b21e4dc43c6f1c645cd3))
(br 143
(k 6 16 0x5cc649e68d8839762e2db99713551c5ec9a88c8e34cd511194f428d871354a44644892526a29d3f26e0e629c54cbb1964dcc1a1e21e60cac93d30e4a4978ab5744cc53d294e432d17)
(br 140
(k 7 21 0x2ce21c4c8b38e624a53ade7988316925c62c6b1964dc838838928d6122b38f30e346c122929453250307d2068783e8a72a4b386b40c978f310e5445a8a921e2de4d8590d320c4584da9e1529b8cb0d425e54879a3640c2450f2d24a84bcf32662ae1e654a361bc3ccd312e0e646ca7a0651c55c999c614e1ecb905d0e4c5062a0641c558cb45c41cbb)
(k 8 25 0x4b48b85d26a19c3d8a343c7319614e4188b9764cc558e70b51ad5748b8c546ca78ad9e62c2718a78518e71a61220faa38a92c6718659924a439c649e61c64d8a79768d86d8c927a244a99292b29b9871172ac32d5b25e92873ace2361225c94d2a24cc6d98728e38caf93521e8184f50303ea3651c878a32a25c48192f4cc7184718a2369481cc871322e44e967122176418c511654c46c9b25e2ae5581cccb3dc604a30d92365ccd892f176998658bb61c2b6b494540d2517115538c8b9910bdaaa5b51b0922aa558705551c6224a913a2e440c718b91452ad6711b4a45ccc1933122274818b92ed2d41c9a95b1c658cc795109d3dc4d4991352d44d5290733223dca89813241cc718d94cca384944899654cbd9355cd071451c65395f25a5b4494999291364fc7b8bb2da5bd4f25e34c6d8f315343d39))))
(br 101
(br 105
(k 5 21 0x11714a8695925a4d4ad8f320a20a9488b8e622e9e96710f53ca3886a3258c1cd3715621c27925)
(br 123
(k 8 30 0xf60fa58c4951b4d4528b51161071bc1bcb787d0f69a8cd8963a85d04590eac96b041a0e294b195d08357c5a9872e65ac998b210e5bc9111b4b40755541e91f4d41c85d2a6294ac8a925a51494a6e20ea389c93732471aae6d44a98707256c2e96d14a4dc9489128a4b45396f29a53ca88c928e2d4a9a560a554c559570ab31eb78c52d651c2ad2523647c99a2e11b47c9596b20e10647d172ec1ec8f883146878879e60b4aba2d51b24a6d8c184e51754c2e987342634b295b15b514518b09832ae28c3da660de5548ba4a236b782952512c1f49cabe21e256929b62ba8f846cdb98327212d7108749451a5a15b2ba5b4a690f4e454989256152469c151c20eaa8b9a5a43caeab21b6614968aaa4a5653515f0f361c4b5331521ec4cc3323e5644ad0f22e538539254dc2e66244f2d44ac969370e25843991b2baa882089b9251463e99521e2944a92d4a50d)
(br 131
(k 8 23 0x8723618cb9855d812ac9489fa564649b87b0871934dc41ac6116878ad8ab0734cc2345594d10e18c9294f27e5a51728e21a969510aba4a66cbf9351635a52914747c1cd0f4e45cc9f0ab25212521c3589b11a1f49c8e61569990f2365182c255a6643d2315714d27c4698f26e21c4899512918f21d6327e5b4a796b14e18c8c91b38c4945153922e47c9491a2aaab91b2a224a998671556544cd190914b41dc9f08712cbfa1a43c1654f2d621e398929c65d8168492d24f414a869350fa468359121148289b87b0674342386b0ee22ea98e60de4a8168a524449411482a66324ab07322ea788b8ab2d25b4c18a70c64a4878bb29e0d48fa362467183e89ab2a5a49293721e4a4a782904922c9f10d23651c9c92329e0a4719690e6114958c1a4a54c5382f07a22c1150f314a9)
(k 6 20 0x4e4bb2664349c93d14f43d1f2ae27ab094d2a627aa293513d4b44b4db0aea1a0ce7196f2d621ca79254fc43492a3625248caba6e16a958b58a70a747c438b50de5bc918ab24a46c9f9371b68c917))))
(br 100
(br 119
(br 121
(k 7 29 0x4799d27ea387531a3141e8aeaca59d232b65544b90f23228a30a5849f95b1195148791e31457c465454345155d0b0a36aa9814cc28a53ad6082464c096910d14c6295b2b24fc87a9e0c8a4a51c5347ca888ca9a30a584b990f4e4464b911f08f4653d1195b423cce847a3251505086a66ab899827a722ec8d8e715225cb58a38971ec46d5721e5b49d04956f4652b)
(k 8 29 0x2668399d27e5bcb294d2be8688bae24d41e95b11643c8c88f1724dc3e8f706c4e74943e848a324dc495070915ac25c9b29e28a4951710e8d88b89147c24a43c09157547434a79b645c5c93948c2b29293922e414879372b64f44488b92523c8c87717227c3eaae23e48d6d0299232ae4f46d91920e46c2a8ea3141c89d0711f445c9111b27247c91ad655805551492a2e4fc8f9192a22947113643ca793713a36d2b0772ae4f4828c524647c9b883a8e2ba314ad90528e47c9c8fa21c7b90f13322c48c2b0c523e53c8789b4ac3c8f615b24a46cdb0a546457c9710624c7b90721e45c4392b0f62e48f90527a4e4a7))
(br 131
(k 6 17 0x51a668dace54462a061364b8a9a7223686853a560e2266298912565d851d032a23146f04ea668b88d91e1769e9ce1ec498ab)
(k 8 28 0xdb1064582e6879b624c8f85c50d46d4f14627253ca70f748c4e4878bb3cc36cab11b11b43d4506f26c9f853d2d2565a42a96b21e3946c91f4bc22c8f9232ce4bc5387d4646284645bd4f1521ccdb1564fc8f9af0f61eec185da721ee9a86b106998a288c92336d3d16725e21c5392b28a4fc8da4a40c51411251a6e24a14e489574642ce4cc5194e4d5034949695327e5744d8c53025a46c95529a4d4aba9e266a8879853a06ad85391b29e978a79761e62a22a5031764d41d8490de54c45a562d67b8a7838a568785da721e643c5d92b4f446419d032364e829c5496f30654cacb0e584b98ab93f53c9187b90f2ec36c47aba1873dcaea5e2464bca31233646c5190db4dc29d1b434e70f3232828256869ee4f4628d9020d2b0de7b93d18a3645d28e27426c671262acb993315347c5393723246d17)))
(br 98
(br 113
(k 7 19 0x21a25e48c4a51b55c3028da3e0e4a889ca9a8d8ef2aa594a696b2a25a49c9290faa288f9254dc9e89b94f1bc12524cc393710d12c5584f8a948d5725e47c5b43913353c1d51b03929e37a0e04b9de2d43793715656cb89451ce9287ba4647d2b12540c0ea46c79aae2d42a5230de23c1c8a320647d191232ba6045a8671461cc9b91920646cd3)
(k 8 29 0x8ca561dc5ccd343434d1910e51c9e95d43c1cd2315222c4e49e8b1873a5e538a625c2d6398572b25bca39a516a5749995b02ea1e69a060c7a9e33a0a03f2ba4f49f9053cca388ca06b384188b1c44a43cd1910d2a255c9ca4626c8f0ae9a621e9e9230de604868971524144788b4dc2d4998ae94d34caa9291168d886881a5e25c8d88f29e51c498a912b4fcaba4a20a4649e92315221e8d88f2ae4e495a2e08b2360ea47a061c4949390de4cc438392ae23633a0e25e46c9595926e48cf707389648c8b95611726c8d8f647c4a49e829c531231f4a690f20e4f48b95221e434a6a722724f4929a60932a4a507d1454e45d1330b681a8f8a711b4a4495051ee14e8793d20e45c2a4538832b65449e8798a90f43c8799261c5233064586987521e9b8878a922e958a99332364b8798a714222c3592b0ba1ec5597224a29c998b527a0a62468689328e1c43d22e60c9b90712e55c8791e7785384350f4e4a3))
(br 105
(k 8 26 0x46c9584d89b94e4ac8b8959b214a9484acb5284a393d1330aa2743e9751420d4948399ca4d4b943c9284ad6f1768c853ace1474943e88713229cb48ab26e21a6c9510bb4d413cb51554e413d5b1194ac13c9c94548c2ed290bb4f4ef11b24a14c9e8891265343b92b3bc1b92d23226c45d5926a11cbb1322849b86f28e4bc97024c534a73cc3785d0e24ad0d12b43c5585da362ba9b85a8e614e9f93d10f51c4b9b611913a4bcb91b24cc9c8ab2525448d89b41426a9e92b2b61f426e3ea1e2ec8d95140c244c089725648c9c90517640ce3)
(k 8 38 0x246868834949995331e59ca794d10e24d57136244479b2574978778779b61de86877a9e29eae86cace4bd1b1731ce122979e61de41d6d0928ab9de38d1b3dc28447a7a2d653c4da1e1ce1c879a0a1de8c87988b1de8f84189323e4f44789192d0e64f44791f175170364712d6738ef058d0715254cb989b122738ef21a1b43b88920a46487a8a47cc78ab1c62e44e8871ee9586c8448911062950d22e4f48c90512f43c4d8b91bc41c778838e714c26c6f04f46453c8d8f347c5c96d0732468b8ce0a641c8b8779163d9761c6818a31321f4538b5))))))
(br 77
(br 105
(br 119
(k 8 24 0x8b8bb12b0fa2ac772ce4642cc5d8775bc1f41ab0221e9a89e8338faa588d8439666c82ec5c8ab0f2aa98b2de2643d91924c4ac8b94221e2ccb3a5212b45c15cb34e4284970b78a667a2e3cc87899a322da949930f31768d87b8714bc27c1b96626e564d907528413e2e8b38de3387ba6a19e0de3b8f625e6d92308b8f3514b90d90f25448c89523664cc095d27248c7987d26e21c5387b13a4984b8bb2942845d8770de10e498492a65aa1a0e32cc7987b256464a58971562e505)
(br 123
(k 8 25 0x1765152f0ee25cc593918a604659672d258421c4b8b914224c5284e8ee2541d48121e8b89793e1962d55129a14f2e6868cb2ce1dd290cb4142553512909d45c2e48ba1a2ac4c92518141441463d6f4fc43cc5117173435390ab0de4b84ba5e0c2434b50868e64f85a8b4a2e4e44b92f2525cca38ad92f4941bc53067414bb4ac1dc94853a1e4b4a385c92e27e8b94b13e415330b0a564d4829392522d4b389f48c5642ed0f3165849491712525a4a46c94312221d4f0d928c4c99e2d229e6788789e61c6285aa9a17294886ac610f4b54514f25c2528693528aae83cd5d3423149681312225c95a4a252a59612469b89185da1a2d4e3)
(k 8 30 0x13d2d20a4fc9794e45c998234a74344155b0932e49485b0573644dca1027a6ebb832c4993f29c8b98a12d56c575371b65dc9e8470418e628cc51423b8399662865d830919176605470a71761843789321d0f14322e9c94b12f17245cb38ab122274508870de2d4574b317616629c5da5a364ad90526a4e49f91b40c27a9ba4a38c1f427e999352fe5bcac8e30f618a2ee2ed0d43ca58ada4a3b88790e10f4b4948e34dc21e3b9662669e89ba861e69796709e8ee8b8a307715b23229cc3a1e17b4dd2f0f346c5984dc5d18a0acae9391761bd1708138c9a8b610e4944cd3d364cf03c93f45c45d2f2aa5bca89292664344ccf314b38c6c8b325c02289e6594f0e221c4b4b913a2d4598a197640d0f10f5fc929672324fc9c8db1c64dd2305c93920a53c58cc527a4dc979770c545c4e85190e1c46d8399328788796621e5d8a89292d4929471e625d2b)))
(br 103
(br 83
(k 8 27 0x3693d2b2879252a49785b10f12d21e54a1624a5688593e24a488308ea15b12d42ca34fc5ed6f14715b43c495072ce2b44f85b26e4bce713f4e439c3150b25c418488738ea4bc859672721dc4f9c60e743c7192a2ac6d8ef0c912e2045189f09e54453c8b11b51cb6839d0f2a21d55912221e658db3cc46c2398b18a17129e8da4a4e4948db2ce4fce50952b25144b8a326a3bc5589108da0e3bc878f3104d912d10b394928c504732c9f91921a11b32d4313320c42cab2728b8b9)
(br 193
(k 8 29 0x9ba4a5aca3a364fca595d2c211b584ac90d0a1a365da8a26e2585ad1b5c41ee8bab623664846d2541c4b55109ba1aa6852d0713e254a293f12e22c4c95d2d650d391692725644894b27e59cad9074d445d4f05da2e9e82ed1b2de25c2d94b46414645d071325744b8494cb13e12c628990fa1ec519ee41845c10496a1a464a699646c2d8974cc3dcab1431713dca883b1464e49984f20e4fc4f8ab4bc39411b4d5252966c872a2e0a6364ad9672de1f86c9921b25d8839464f44dc4b50722e27c4944f9526583dcd925c364990cb22eae89b94b2de2ec4f8c92662d86c93353c5653f12d1b256c5189929e4cc9f97121a97a160a795b28656445a2e5d88718a2649c9352f64dcb18a32665986584dd0b4948394f38c2ec46cd922e38cef026e8393328c8c89132cdb)
(br 182
(k 7 26 0x8d9e638cadaea52cd098529a654c3aa21768388ca8e3246d95911b5543cccb0bb2b6544a393f2861962e4419ee2d639d070b638c26e7b9e611b2a44493f1223ea5a0bb45d3d1914e42de56c7b9072868b8db4bc518518751164c82ed2d20e32ca894309d4f4a68a31328581763cca29375ad2d2166c88d8a33144e55d10d10b3dc15aa7a364fc27a5217146ce5)
(k 8 28 0xe62a61ed2d07b16609e1515150d0aa464238e3166314478ee23222e7792e9980551849a88b13c378c51dcb904f1331dc7d12d1333949492f2322d83e8bb1c650c16d1b21aae871ad628c7382781bcbb232176aca8a1d42a93511928c3cc7d2d651ccb04645d1e6228552864dc4d5072d61665188b9ca1d4628e732425220eb09512b225d332ba56ca193727a6c854899872a3645c4f2d638c798b90f24c87b8971e645c4f84b8eea785193536c22443c838ab26e5749a9251e63a89d1c626aa288ba362b41ce8b91b25423c2db522cc45c350114bc2247d0c23dc97837a0e0ec24ab225c3996527e5344a865885a4a50d2d29e2cc4940dcbb45c4dd352722ac2a4e314324a8d841d2518f46c858c91b64dc9a8c22a62868daa220827c4086f2ec3e89793328c3d8ad15225411e5d8a932d191250610de2a9720824c823896a0e50cb294d27a224a789526a0444b50f2ba62446c2394345ca88b339491))))
(br 101
(br 115
(k 7 19 0x2c29ea1e20e8d96f26e5ac0ac244a92722de9692926e2da2a28d9230c24dcb50b528438a1a16f272b691e09520a4dc5288f2a4b7a3213f3249b88f20a9289f89fa1a464b593920e4158309f98a52c8d8549ee8b810ca927a51c8b8549ee4a45595310e4dc92a5621a4a429d0f27c24695ad6574b696f43422d1b2fe17c22cb789f204a984896a38c9488b84612246caa8a1494c197622e43c8c89120a06a5d9531c64dd4f)
(br 123
(k 8 20 0x4b4572ba4cc5141cc7d4949c8ab1c633a13d291371c6514558a31764cd051610a7a4a2d41b52b1f40fac8a5a122558872de5386d9370bc43c5f09f96f42d6708b2840531bc7d1422ac4594546c51495892a72628a796f45c4dc8b92528a43d430278ee2ec1a84104b2444087304f14d5845383e8912aa4b4b792a14ca906f1c49c81f50f14a4b4488a70a651494951272308b09b21b24fc8710f23421c43cdb28c1dc4888794e52c1dd8711a1c45f0812850d0710bb494519371295b4558929222520894f0bb38c8f)
(k 7 25 0x8b0419230962348587b1261843ba0e408f30de5bc398a32a64dc17113ca90a94343b89522eac93d18a22c4896f2722b4a190d2ba5d4828948c5a0e6c85493742c4cd1729c42ca192d2321cca31172ed0f10f1464ac489b62ac1e62ec518869371dc85a1e2ac929832da47820eaaa1e5cca792523250cb69372ce60c5595d09f94e8b96f2962ed1b06f24652c5d9c630227c5a8a709f2ecae92b15638c3d96f11e3cc87)))
(br 90
(k 6 21 0x36c7b87d0ba4cc2fa064fca89950db4a499a0e156478aca5e27ea684bce746c85836d0d43c48d1707d10e25c4796d22e3cd1909e1463d92d26a294488ef)
(br 61
(k 4 8 0x929ee4ac4e89122e3bc6490f)
(br 100
(k 8 35 0x1330b68de22cbb26a22e50877a4a52c45c50a364b491845c8f24c21a2790628e2387783bc4887326a12c318b324a48cbb4ccb694b2ce3947727e50c9b8c516d41c48d830bb27c17651c499de60c9b84985b45c4f84f9161f446c6f08c232174bb4ac1b27790e10f1044b4a2a7a4349c8830a654c979634ac77935054a1e8c8a18ce25ec195d095a2e464b79474945bca7a465d8bd96321e8381d42a8e51746c9220464e8ad11e122798458fa22e8d8c527e73843c979ce4948391b0bb45c4e84f26681846d2521e5b42ccf320e5189984794f26a5146296b1de8796d13e26a5484ba0613a8384593339441c39d0349453d2b36c0c52727390d1ca20e928ba20e1bc7984f0be1cca30e52baa88ad91b4bc1b651a7a1466c8ada2e3bc56867266538998a92ac53d0b)
(k 8 32 0x45976434b196b25225cb795d2da1268d845a662cc829230de11858ce720621c8296f4ac9f9372160732ed0f10323648c4f8b327e43c8593713c3bc6d8e72da7985d9463dc8c87d13245c558a705d1c625e29e9598327e38c478e70a30e72a49fa465349493336c0ba53a3620621a979e624a8284950329e46c798e32a24cd192162068b88b96625648c8d90d0f34f49b9071ee4cc8588f1461266da1e08f25c4990b2464cc719566281044f88f2ec859250fa264558a722e46491)))))))
(br 82
(br 101
(br 115
(br 83
(k 4 7 0x564cc0e8f724a4dc1c97f)
(br 79
(k 6 20 0x133166409512d64649c9432ba2668f8878a9434a30925b4ab838d1f2ec95828d0d22c1f48f0bb53c2665d89120e3143c88323e4fc45a2e1b641d37)
(br 93
(k 7 21 0x958de0de4ac77256434a18890fcc92ba2d4928a891947c1194348b2ba48c9994558c5fcb08f73161c45a86653c2051947c5a9250be4e4af9352ae514868c954c2c22483612c43c5710f0eeb781cd5311f4343088b16341c56cb511f57c2b94508117c8716711947ca315f04f5bc3b86722e43c38a361431bc5a92b0ee57c4a8a92fe53ce3)
(k 8 23 0xa89528d845a5a0bc3893716623c448ad0b538c9c89b8479c620c48a8641446c48a3e2724b5070b09672b6d792d306244599394cc26687899a0e9e88f84890708b2e28793f18a47d330a95b443d571834f4a8a321664b491859ade4fc9b8e320ea7864961091464829072d2604398ad1061149c88c96655c798f74956f2c2314ae87720e50c9295321a5b4a594f23e152ba864a7e1664889c9ee1528d8ad0a94dd1701651f2364dc918ad2a22043e9052324f4a32da58c28c488c915a4f55d0ad27e4e48b2ae53c8b8f321c47c9a8f725a5449e9470ae1c4928e310e4dd2b))))
(br 123
(k 8 20 0x494449521128f8e323c2a47711a5745091f56d0d0c921e0f5450a31260f49116321643cb515a0f6514a592941c22cd925634c1bca789316a22cbb0ac8ee2e292a2e08b11e2728b92b07a20c8f95234c5d92a20e4fcab92d2d242c4154f11f46c2ed2911f24ab884790d2c28b94b15b12541d3911b08f04f57c5da4a4141bd1727ea2825630a4a4e48d8b51763b88d869a2e1a65d92a4385152b26e47c22cb52360e68393915a224184911392344788d92b38c4ac5aa1a1dca7)
(br 113
(k 5 25 0x14647ca307a4640c53321a2a43c883a7e24a8596d0f655c9f1e64ac918450c246c398b529e29c218d3)
(br 121
(k 5 20 0x698d35bcb08a3a52539812725dd0f10d5145494b2a659c0f65494b2be48d3724a13e9f8478ee4ac438bb)
(k 8 30 0x1a61124092927e58c4f9332321c4574489594dc2491b21a1ecd30399a62243d933232434358930c255c4f11720d0f23e0732450708388910e5388122e0e6b791f2ba5a4a98832d41b21150f4e443434d610f65dcb39572a64a49291b1064dc3788d12615c4391f2cc43c8c8ee27e4b49b90d1021f42d58104f23e61c34d452560ecb58372324f91b28c27c8690f2361468f8b316a1dd4b04395b494b5843a2e57457c531072529988b9331bc878d32a65d81789c9a50a7574a194f23e2445a90d2328794b14b21c21c2550d2ec47c5d8b546c2c694ad212253c8caa63245986991721a4ac9190523664caf94b16a27d3710d21e3b8398de10d2361228fa4a574a322c1028782b88b21e4643891717613328c532e2839520a945c8692527e47c43c9f1b24784ccb590d0e613c23d3729e55c83a1e2d45384fa7e4acdb)))))
(br 105
(k 8 27 0x4510307d10d2168b9664f89301c4b945c4e87b21a46c9992e56c1ed37145030a3220a4a52b11b4350f10e13e43c3989742c16c8ba5e21e0766292621e46c4b8920671e48b94343cc510621c4a8970c2234488509029e8db0a13cc4353f0670fc4dc4352516a7b87b91208185d19c3e9512364648587a5a40e6508f70de21c6111a1242d97253845cb30a719c9b89708254c14e8790221c3d89d1e646c7b9b221a2d4e343cae9232364dcad90d076674c582f017976508e31122543e8a7043d5d24a498490c26283e85d9424f850a6a10d29cb50e313e5984dd1721e21c4e8a712e6c83883d98a828868b9464ef0c585c94e584a29370a14ac3145f27e1767790d04e9662d93945c718db1e62d4530e31662d4a3)
(br 92
(k 7 28 0x13e1c67988b21e518999de22e979232364d44f4530be4ac3bd4f16626a5088ca0e16cbb10621c3992d2161122569695120e7b8a30fa494c911e40c0928e225ca895d1de4cc3583890614c5084e8551664d48c8ef234bb3241c49f11e2a2448810fa738a7)
(br 83
(k 6 21 0x10f4bcb0a364f48b88912223c7b90521a41c8d9ee1f4ac95127e2b49e92324a19c819b61de4990b3242b8812324a4718b5)
(br 93
(k 8 23 0x6d9330810db20c3d8750e2324970338890b5250db1cc43422d1f58c8584584b9927b84996a16a41c244830a622ca795d125324998204670e22b4ef0f615279854a3e12e858ee1cc31929126414339230f640c8323242c3887711243c568de0530ee22ca79b648c8c8750e243c8f90b0be0b2378910f64e820c6f0db25c9289d0f67180b29288b39c3d90b1e62543b92b16a38c3090e045a1e204778f323e38c829ce2ae494879233648190b2cc47c388c912b23e3bc7190d2847b8649122164a89d16a4f82491f0491451cd4525a5949993d2cc4a84aade584448868d92322544488716aa989714f204e72360922044a8891261dcef1331de47c7b8890e215c9f0ef10e53c38896a1a47c49a0e0724e895a1613a8187b0e72b517)
(k 8 37 0x1b60e616610cb325a1bcc923c9a93920a43460d1f2860b32ae459de19236c8326e738870ee364a90ef10e8d864ada4fc4cc266a29372cc2795323681843c8f9664352b0d91ec43c6c9472da39c3148d91640c9593f0e64ccf30599de3cc3b87d1160ec9316b41c2a50b11b38c324f711b1ce40c398308d923c8390b1261bc7b92225c18a8691920642c9791f20e23e71811e6293d2be514968ad10658c7383f1666d96f25e16c3b92910e126719431ee0f73151f216928718db3cc16627a1e1ee378738db24405ccb3464c923c8291b0c624c3793f28e15c409292164344b8f31ee47c71a660e30de16c3985711224c4598a3d8839372a25a4af92d15a21c3787d2324148590323e43c59a56364a30146a3a0e9292b29e25c9d0b3116728b5))))))
(br 105
(br 119
(k 6 15 0xee1225583b97626a4b9750ae2a89193a2649999d31646c9491924c18446c9492e2ac4ea1a07d1bc7987112933c8c86729621c351352840a70f50f1e64acc5)
(br 123
(k 7 20 0x126126538890da24525102252919370a75644fcad8a317624c5592312b45c488ee1054945509b8ee4dd2527e5bd0d10251ca595d12f27e8b9652462d2829295144ac9b96118a5550f14554418443c629335154d0a725622e2aa5a122252959c610d4dccf)
(k 8 30 0x2b22cd5918a434b99a109a2844986792e21c53d4309ea0650cd39531675bd2f0a74cc20ca78de8b8394a74dca889293746c18a9e9632be414a895b5ac206539333cc5ad290a79e64cc8b96325e8c8a79c64d440c40c2d89d106414a587d14259c49a362169b8a351c1064dc9ea1628c33943296464ae8bb1e62f92309e83988b3146447733a62c2488913d284aa8a1a5a09e1ccba92d2aa4a45086143431481a9e0d4a7037932284b313d2445d88d13a26e2a84dd454d482a1e1c6314b388726a22c5095521a19e5548692e394798a34fc2de3792f0730728c543cc38910a640862a0a2069a93f05d18a4bc48a9e4941f84c92e51ca71c63cd2b)))
(br 130
(k 6 26 0x146718ab5a4aba4a13e9494f2665349a94522e464d888f20622c5d90f0959352ba53c5587d324999293bc538911ca39c5688d)
(br 103
(k 8 25 0x4789708ca064192f1ee4dc8791f1de2168d899a8e2068b850d255ac072929651de7986f2743582993d23cab90d1335844bc96a8622eb38351062c29a9835141549a88725ead82a92226650c6f15a1174355513553c4351f0a7a8610e478b39121ac29e55c4891e3b86f0378f72c24190d2a61dc3591b39c1552d07729639c85a3e14339c8694f0d622c96b061924f83b91f2061ac968b692976085a3e25c4f88f12541c24aaba0608b55c7b30624425c6111f1bc7b8a19193bcbb1321f4ab08312e4b48c91b38c1911541cc9f10611e2282a9e626a878b890322e3cc7791b53c9d15621e4c8a290d2365749790325a4648b84d49d494b28ab07a184252aa3244085d2cc25e22e8c93d252264aea8a1c69689108b5d48fada24a628a7)
(k 8 29 0x5d24647c4588f13e5d8f727e0f61ce59a1e46c4989ea160bb2e2a2a1a0ce23c3d93a0970bb2446289d0e623ce713d2362b4b092b2b658d690c527c999191266044593f2163dd252521769a809e5987b12621d252561ce9b8990a74f43e88b11e8187395602845d2a2534e727a50c8691926a244bb1261bc3e8ad11e1ec858ab18a83827cab38c1ca5392f05391b1843696d114298550de738bb1334343d89193e1e6aa8ba2b41b48da6a3144949d0fa26439439c9ea4a2b49a9290fa4644ca3e24a8592b11b0f64cc509190c223228e83a3e7184b95616609b8da434929ce534979922455d0a722c7b9460bb4d421e4644f8c53244649d0bb4d446d5d25e41d450b88c52b2649354342ed4f0fa264919291c629cef)))))))
(br 92
(br 167
(br 105
(br 129
(k 8 32 0x2961162c8a512629c4d87b1428b845ac6544798918a743c4c84094511448c5094b4dd3d049a5a4dca8a8e246628bd8dd9591365da5e0d4598528fa0872b6166c8a469a85151750c28a9789ba461ec3e9812a285883ac238c26a5f92f4ac2fc8b9430925a49a87b15e1f4c09611c68284ad2d27e54c798a722e42d1b12d33c22e5389717e20c8d8bb12259ca192d25641467a320a297e52d0b0cf22c8d867aca25c14320d172ec4f4a115e1171b49b0f317eb793516558462c8d8cf26a9f89fab617656cb191b14a48c4384f2cc4bc9f9c60c53cd370498834f4489351c658507107362574b492f3024d4b08e321621ce50bf4ad25)
(br 87
(k 8 22 0x1253ccb788b8bf0ee24499a362668688ba7e27e514489472b65c4a89334f49a92d1174642eccf12e4dc2665085da46434514a3a362464888b9ca0532ec3788e09e3e90507b315070e321a4f45d88dade124c089112e4dc22e5da0e1e84d8aa50ae2644ac8931325841a9190996043e9e6414464c50f35449a93711724472aba12928e8b93f1224ac9182294e1f482882a322649a9de0552ba2b67288d1cc45cbb1420d48c85da6a26a3e8ae98a4150f)
(br 150
(k 7 21 0xba7b943294295330bb52c43d8113351c6042d0a54dc488c0a9a21eaa8554c8a2e4644c9334ac256c092926e6c49e93f2c656ca193359422c1550725691887894926a888394326627a5f92b1664bc48d4b17625ce510714546525093252284e310710728e5b9372a22fc6c51725e33c92a3608741c5f8cf2c655495a6a0499762dc2e8492a25287709a2041e86d1225550d)
(br 73
(br 72
(k 5 14 0x979072ae20ed89912a24ac9191b13224ab2825c8d414644a8a322f24e82ed592325450d)
(br 30
(k 6 21 0x18a2e90f27a3bc2888b0c50c5594418f717e3888d902a894d05d464314310870d442c7f0812242a88c8c50aa3e83797628a1554ad812324f438a0a252508aa8c20c24a4a88c526620c379052321f4a5)
(k 8 28 0xab94a286928f321e4349e94d12f4d4268450bf1de1f4338458730fa508aa0971748113d143174e511205912eb487308a1f4cc8a12340c23890e0711ca3093d26aa8819c3e93355ca388594241c50d1913343c514439e620c869513dc1641c5432a209719d3945d9191c41a85d9deb983b8873cc1c4929426041c50d2741f42fc7b06e50c55c7f0f70bf1f46113a0ce378e51061887294e31641462c1cd73252284551c625c5cd071063941f48921a03b93524a4dd8b55c1794720e266b98459ca38c4b93a5b83e8830e541c9a9371074cc718ef1471ca4ac7988319c25c7b1255d42884d4943e95929a5d4ad93d2a24cc8d9471c64dc918ef08a12e7283b8873cc9a8a121a2ea3dc838e32dc9d1022240c23f87d1c63cc50889175650e509750cce9051161348c879883a3648c3e90b21e5349b8a2a3227a718ef1654d408ac0a4a4e84d4e55545093225212e9290d2321fc438ef2ca1f4c5)))
(k 8 27 0x1251224dc4b8e51351763dd0721e21c5f92306790f25246d0b22e21c9196f2ba22ca707310d43ca59932ba5b8c39de1235149b959102184489332aa3bc2a8e53cc28a5743ccf72ca21ca5a4a6448793729a51c5150b096594a596e46c838830972ec7987b98a24aae81550b554a68a3a6a15d1324d5290da8788d91712e264ef6043028590714ad8897b3205ba4a52c3e8622949495529a4d41e80143451c9a8958f321e949750839371e667ca5b025c5232da28eb28b2a1a4bc43d5d12546c28e4fd2509743495895a160f48792f45c4bc5851731445c8d93f28648c1e92f21a38c87aaa26a21c7987713a1f4d88c53bc1f462a9a3082c2859352663cc2a94724646c438c5494b294d0e272942053a162528790716955ca1092244ac9514f42e29593f26633c2395d0bf494a58971de41d050c5123494cc90d28a54519)))))
(br 103
(br 98
(k 4 11 0x671c64594b0c22044789916642c798a7)
(br 83
(k 4 9 0x494c940c4c8e72aa24a46cf311b38c82891)
(br 93
(k 7 19 0x2524b447c83957266818f31ce3dcaa88fa162663784a45520e4351b0551de47c8ca2e5dcb592f03745c9a88740ca594714746c47c5b08f1220b31dd570b89162e22aa3e23ed88b5a362ae378818b62e22288394b0d50b1070f65782bc7b10e7982fd0323245d830773dc6c4aca5a22e10e3cd831221bc869ce92823d451ce0d4c29952ea5945690325a4356d)
(k 8 24 0x28e2b5052de13a494f31de45c7392d0aca4a8188197b1e64184f96620625c3e89493d1e625e488e749440cb321a5644dd4d1694b4a8ad624a1ed5d092a062fc83851d1b38c778a3a2e5bc40cb313757473a8a071a0a9f8af16624a40c488811de4353303da4a4a49693725e8d89940c7187f22e22cb18ef20e4344c951122a29470718e656881abaad88d90d15a51c9f92f3265749290722e7b8434af24a4d8948e30f405511e64864d1f2dc4b86f28e38c73859a5a4e85d1361fc6108b9591e627a325052521e65b9511362b23252d2754b05510538d550a28ac8c940c3794d2a22aec093727e2ae998818b31fc7b856892a3e5449b9291364b8a2a1a4e84eade5550b04c96112f5450316342cac94b136216948b31ce107274b08975fc13342d814347788fb2255535))))
(br 95
(br 93
(k 8 21 0x578e716517039d434ac352460471ee7391b1de8c82caf20f722e9592d25e4a429a1a1174ad1f09323c9eac26047b91b2ca4bc2bc3d943122928919250aa4982eaae5d44bd1f09310e26c448671ce48cba85b294a89e612b2864f441aae4b50f0f72562b228a564f725e9299110d544a6845c554b5551251231234a48d92b45c3cd2f07b8e29687992b2940c48d9121fc45c532a2728ae852a7a27ab689eab655cc892d30246c879612a24ad0309795f4948fa160aa4649292915e4f44389f24642c819161ce9a84b42ca364a4e3)
(br 63
(k 1 0 0xe5)
(br 61
(k 3 3 0x8b8733cc13d25)
(br 114
(k 6 13 0xa29e647cf346c9b88d9c648c26d3d1032bc9a84ea0a2062dc9787711e26c9719c918af0ee1b4a393711e2dc4d91722c28a4b4ab91711e1dd1b1bc40d0f)
(k 8 32 0x21a8584bc4dc97881a0a4994721a27e8b88194d46cf30a5a6e50c9789ba3627ca393d0e645c91ae61ee40d930514a69e6564a88494f726e9490324c4dd23045c93594a39692a259c3795b29a48c85a561b58113d19c2e2949750da50c9191925687812b4a4a69268283b11e434339190de1b44a54527e43c9195107d56ccb95925e4dcf307616c2388f2de3b93d24aab8c090d2de4a4a591725e48c52d3d2a27384c91625c2869291b3025349b96714339cac951246718818a54b49d07b87b903494879592324f44b94b11629624a8592b236604e31034b4a693a0de3cd511ce8f84e9de0da25625cf71163bc4f9362360e67b89327e2448f92f0f354424d4711b43c4948195129a18c9792b56c0c6959ce4dc9693d12e23e27e829c61252562791b20a25c9b09b2564143b90d2467787191657847c28ea293f2a223e399e63bc4594d25a578612964f485aaa081a1647ce32aa434a389121e3bd35)))))
(br 119
(k 6 18 0x99976414464af28625c0f438a5215e9194b0af0c94cc771052442ec9f0ae9e6538998c520a29c4b9ce1929583ccc91ce5985d94223671935)
(br 131
(k 6 20 0x11f0af4947b90d21e629192521fc4e95726a4b440d2526a21cb5843a96664af96d14b45c5b84b324718990de1f4e71221c65387b)
(br 98
(k 7 26 0x3cc39c4ac7d05b2243b91f2b248c508aa09e3695e55c2486114e9290f0414f71364dc8d95712643c972cca894d0a385ba3626ca193338c919370af45cb794b16623e878a70732d273838a1a948878af1c615e739514f429c48cb0a4a16c8f91b1668187b0e31252dc7b90521a8582bd2b0de48c5289f1261f44ac8d9e615e3688194e11e264408550c24587b2968c87f)
(k 8 26 0x15e4645099930256d452b25a4c89612ca1228f84e8959ee2344888115e1348fa3215e368464599ce284c898123e2a8798959eea897629c3dc4347b8e716629c51d2523e799592dc4bc3dc3687d435551173942ed4d0b316933243ca597325e55c8c9653222949b830a661ec598a73cc4b8914f41ce28a39ca69656c4bb2f2564a889d2462b6928ad0fa29c295330f72dd2d0bb2c29a84ac529ce4d43952513a4fc4952f26e1fc4b88b23645c2cd1f40c4349289726a40c4ac8797685826ea294324a4bc8f90f3cc4f8a72ba394aa93d0fe4d45689120625d05)))))))
(br 172
(br 105
(br 129
(k 8 34 0x8394e26e26e27485937244448871160f42ce51c6c45d2446d2d22042a92f052729570248d652a7a21ec08cf45c1556110714ead846aba11a174388a50b25a4ab90725e062bc88a6741a88b96614ea1853a6a21e28e918cf1f47184dca588b27e50cbf0fe4b4a38b310633c578aea1e2451913731422e9e9453365f4af93526e56c4bc0c51712e4d50b08d12f22e21c910fa3145993548ca5848aca1ca26e154914b433c3ead21c622e1897625e45d5713d5844dca189b26a2bc9195b1c6c08b893d2ca584a58528bb6c4c093526e39462a0e17e2ca42d1719e58c6050725a584490b2ad233c459072461f44e9371c525)
(k 8 28 0x17614524a8b8a39553dc9b87d0ce48c45ce50bb43c174929574644dcc51255942ed351e63bc5e459cbb2a625a2ed4b11725c62a0e3b94304dcf321e5745589b12e554488ee86825a85896a0e28e9b8aaa1e4342744518a3b841d2d594778f32ba0ee9a8a72861f85da5e0fa1ca0e55a44588b8fa2a8a726a43477092544394a513c1cc3d05641cb71de21c3f86f1061ec338891021c4aa89725a174554216a29251f43bc910ab4d4550b71224f4969555942748b9761333062a9351563bc51438d7129a3bc9a89755c8d0ef0c617e5d83e9e621ca50718aa294419752a2434c096526aae8c509116e2fc5289d266728488a329c3028693312f5441a93d25a0b25282e9ca1c4544c51221e92609ba7a8b8350d656c13d2ec3996941d2506b46420e25c492ba5a48c8ef31426645d2560448d3511921a29c39a1e12341c86a5a24a0b2919c621a4649292d2d22ac489071f4af))
(br 103
(br 98
(k 4 10 0x3787d1331b45394d25e5442251926e434af)
(br 113
(k 5 19 0x12240ca593f05319c9993e21c79892a8e26c5b8af07125c9d11f174568398af1bc24a8caba29c1e955)
(br 83
(k 2 1 0x15541c35)
(br 55
(k 5 11 0x24a47c879763dc4d44b936176558ef20e12e7385da322bc55)
(k 8 33 0xa58aba8610740c929330e645a3e52d351122b452c771ce3dca3892a5e4fc0ee81aba216aa89713615d50d171de23e9b8859034b428692a1a0ee5985d89d3cca684587d1372bcb29472961dc969c912e5a51904cd2d0af3cc81a4a25caa881a2e5349f95114c9e823441c9d1222325790d10345c0c44882a1f414c3e8491752504715e4b96527a4b487a8a0f41ec8b87125e11f11e1348ba065344952d2ce22e5984951f5d42f8732ec22caf1172b49f839a6e26ca385781cc99a4a584be9732a2534a597617651ca894d5d44d84d2ce50d0711739c42c6051709a26c11e8b9674b45793726aa280a641c9f8af2749ba6a5747383d28e116558fa3bc45c1762fd3516e56c998b322c5689b2c26149785150b4dd0f08b9662ee859371de1f55510b0858a645d2d3dc116189572c2544a69813cc1163dc8786245c9794b27e4dc495572a225c4d8af06d4b43e91f46455)))))
(br 154
(k 4 5 0x738bb20617e9290b09721648ce3)
(br 100
(k 8 29 0x3cc73a321547793f17608d4644e8bb122919712c2a292f20e47c6282941f4c50628c9b11452ac464ef0a541c9faca5547397641c2ecaf2ca122ae8488fe362459573822aeb88251652741070c5b11cc4b81753322e47c4584514a1f46295740ce49610e76752505d4bb1e69289d1242469989d28e7284d29a0a529c8c91f2aa314929172ca9e82ba2943118a2453d10d5948f8f70fa40d9903cce50c45287111a1f4a894d1ee594269075a4c0814e5e4b690d1748c93d2a25c45559513a5343787d15a7388b94a1465b88b15620622cbf4b44f41225fa4a134c092325a41d0b)
(k 8 25 0x1e60aa3cc1548690b0fe40c3d8bb1221ce9ea4623238d2d0458aa4b88ba5ea291f0859172ca47c9b9ee2465589ea0611260c176488a635e2e8b28e2045274558fa7985590355c3cc5790327a4bc8392e216458858972ae9685d95726e39c799471ee55408acea327183ccbb1ed250f3027a2e1ed452ca22eab839cb2a7a8193f10307345c3da6e22c2ec6f15743ca68928f74b4ae9511c67282752527e4dc9e92d2463884e9ce1ed1730238c1245d0672241ce3cc7197618879818a2e3e8738fe5441e89e9ca528838f728e464aa881a3e28a8b83d2a248c25d0d29a20c57438cb74fc1f54308190239ce5072a4a9787992516620471a7a6281229e86745c8f85b0f61368393f29a4342352321638c8c8b71661ca4592d146294a718333a4bc918551ca0e71e657892534929b121613439c83b029988785fa5e1452bd2323e4ccef)))))
(br 105
(br 129
(k 8 28 0x32a9e89785f8a72d69ea4615e628bcace25c4bd1b10f1654dd5d16626a678e312d236a189aac227a43d0515d4645ac558a517655ca591b2864dc538f313748c21c67a16464b098149448c4c9252162c2878f32324dc43a56041a5ab3afe52a6e2344088328e0e68383f88e4642bd232ca0d6d88b38b229c41c3b06b22448d6108931443a7a26e5850b13713d5fc9790732a294468350b27044916760459c8c99e0bb2ce2845285918a9e90b2c6928204cf2cc5acd08cf1255c4bb96338246cc096150c14a978af2c25946794741517)
(br 87
(k 8 30 0x1171171cc3b97f2e656c6793f3cc45d050cf46c45cef1050e6c0879a1a2a8e52ca3bcb992d2b64dc678e32664149a94707326c64c4b12b3029181f56f2ac8c892a36435070999e6d284150718145c8304905511b4acaa8cf1c6b48890d63bc6282a867266664728a118a38862a3241446824a1a4b83b86d22e1329e87d43c22445c868aba4a2492f2564a4508712e24644ac7790f20a464b284726a56d690891bc494e32ec1b4388718338621cc8d18a5f4a68a6a324d41f5050594cc1b4892ca434918e557446c4ad0f1de61c29d292665bc1a899a1a25e5d91954422e3688d2ba4d4928590530d48695114e264544e50fa4884cc539231265841284d2520ba628a32244ac990c5574314a106f1f438c2ea5a1128c88686a1544cd050552443d)
(br 73
(br 150
(k 6 16 0x4ac8396e7284d1166544e85f883a2e43c3794315460c979335441073945d2ee434ca92e1252fcbb10e0aa9a82a8878fa28c488590ce20c4c9513dc45d6503e93a394a5)
(br 30
(k 7 25 0x2ba8792b296518878e621c378831371fc465171192641731f47354415c4c8ef1ca20c2f94b0feab89725219c2045e4730be1fc5d04baa2388bb0a89321fc458812526c4ca84d20a9e80107d1465442e8991063945d9120fa434a11052441fca5)
(k 8 30 0x9d15d38d0743d812de4fc9787f24a3147339221c779471062524b82505fa4a4fc22d0f1deb484b8878e63bca101c49d0bf4943fad25d8398bb1bc6048b83bc3eb0251ccc90f0962a82a9760dc418c50640f717e4949f916314c58831deb995d22ed888389493d45d65045ad2494919573322dc8590f302062449ca055064728c09161f53310d07348caa8f72324cd511171ee3941a83b97e1767787d14621ca892204a2dc879371361bc438f717e4648284d0e516523654445232494c08510de0e63e8aba1e2449d1425746293200d8971022e8892ba7288d14a1f4a710f0ce25625641d692666045750f13638c1e6ae9de2fd7305545c1443790712e4c83e9695941f4830b98aa5d8aeb3213a728ae917232264010188ba5385744e89706e20c51ae61064c99922e594728a71020c843ce55444f)))
(br 80
(k 7 23 0xfa294f72dd0f12e14a5e43d10e0aa7786d2fac085284a16e1a9a12c21169a89aaba2e24a4a718120e6285290f6c40aab489198a9e8990b712b2c657ca5ad221ce087f342584ab895b023029189197611a5291b28e9284cabe264b285106a53455a0e0f4918810aa5749985391621c5289d0e245c9e9ca073072a5a59517116c98990fa4cce49a53023029a95d13d0c4574e31a93bc7bb3214a3150d)
(br 67
(k 6 19 0x2c91a08a368ab28e5455726a29cae87d1222042783d14a16e274a592514e43c398812ba2cc529ca0d462897)
(k 8 28 0x772dce529651c488bb2a638c958a8aaa20ce082aae25b49e9b123216e9284b84a43426416ec99a52de6044d8f72461acb695309724a5d95121a3b8b789712425ca309a22445c4c9222e82a8911f44d40628da948816042357123220ab082504ca564d4ae8f7246465990620aa5e47292226a4a48590f1ee4b49e9192465bc48aa22a2695630911f4770b620e08a5b85b20a234798ab1072ec1dcbf03e8249323b86f102414a71712447355c24a22e5d8aa5442c85d89bb025455710625a4884506a2467284a51726e1f4f314620a1147b92325e1bca390f1223949907ba9625d3327460440813aa685d1dc5504a0e52644b83e90222c4ead212425d511792a29a89e09a0e22a87a08c9050925440acc51dc2d83bac6ab83ba8e13c114bb1375749a89107a4cc1a8839170bba2e3b92b2a25844e8a8a6a4a4799052ba72aca0e62eca5))))))
(br 103
(k 8 28 0x2ec71a4a4789d27e46c2ecc913251c4895121e0968ca0624a3e8929ee23645d0d29a1ee948839031c6244a69531de43ca193310345d810f328eb281b96527e23c4084b0d42324ea6e2069a88b84ea6682823c4d903122929052ba24a4f93521e102244b193f25e4a49b88f45c2864d92e16546c6b040c81234ab0731f41748796613526e414ae93346c418de13e7184e932738a708ba8622e46c4950d20a464bf83ea0e29c779371293cc718ee28e4953322c45c4948d8839768687d15640c2a88da6a1ac9484a4474f41ace313d0f31c6b3a3214725e5544f9c68288789f2de9b95e06f11e45ca38c916e176b39252aa2ac3589b9661764484e8449762ac6d1430bb25c810b31f45513229c43c8195e29a4cc928a72e220ce3085a0e21ea1a6a5952d071883a063cc3795e23c53861132204c5)
(br 95
(br 87
(k 8 28 0x8d8ef2ec22e9e83d9834949790f21a7990707d39c3cc59092a324f49784ca0a7183b9171de4d49192207159caa8891221ec9286b1562647196f21a9580453cc359571c43d92d20e245170a64dc5593524643c8295d3943cc5d96d11243c4891b26a1f4958718ee81827aa213648c3987d20638c4c9162061748683185927a21cf30d64d418c9b0913943d88b0e65382087f234318c90b64dc8c86a0a64e8311121449485d88e1643993510e22e164838de14e7189a89b40c358338fa2461bc3e95613a0d64d86492e4d471079a2e3d83d88721a40c719160f31c6228972646d)
(br 83
(k 5 17 0x29a5449e8e32564882392e2dc3d89926a4145290d0fe3bc4687d)
(br 93
(k 8 36 0x22e9291955c0da8d93a1ac55893122534b192d14a27c1c51945c4a4590ce73892abe246b78b395522ea3849ae65442569687b28e22447aca2862689592311225c3f9870ce1ec489512c65bcb988f2ae9e87388d5742d879850cb39ce58d250ce54495a062ae48c4f5032aa1bcb992b1171ce8d8ee41412b494799ee544b79192e6594a6a1a4d42068d9c60ba1c4478670f62244896f28e5cc7186f2464148d9514bc11e9693510e1ecaf93d25e13450d0342c2747b896a56878a185911219c3d88f21a838aa88f24a0d44ad0720a4f486838a162ae448388a6244249350f61ee3390322c45c4990d2ba4d4978b1a3638cef)
(k 8 30 0x1221acaa93f26e46d1728e56c91892903244879510934a448c9b26a414e525a12224a7b9c641c2450b09326438c6f11739c4687d0f312322e1ac40c8339c11a114a89ce4a497a3622e29846d1712540c8688f55c9a87388f20e5944d96e20638d2d0e31bc1ac7389292927abc90d22e41c9a87193540c969320f345d0f071a064350b08f1032643989108da6e5d44895b10623621d2b0aa5bc21d1925e48c5cd2502ba2e56ca88e624646c3e91740c3dc9790342cf309b9e68782588741c1846f027a2e4d87985b2164b44f92325e1cce324c0713dc83831192604489650d64982be71ad62652d10b40c4d8b721a23c8791722c9d09912e0fa738fe1267783d95627a1b55d))))
(br 98
(k 8 24 0x3cc9321e5187391b236929191f4838f70839c64b87b2bc438b2a32494af0923949e90d21e50d5d10723c28c9b0891e68b820628c719064346d0f623c4394d28449438ca318442c810838f721a48c8794639c7993216539c0c64986f2bc649232ac1031745784916e3cce729c41c5b84ace327a578a722e43c408a122c0e321a4cce725c519662360e224c5b89939cbe94d2961ec458579562cc7f091a1a16e279171ce38c598f7296204309de0ef28ca5)
(k 8 24 0xe27794a498af0b65d8b726e157256246579de20c9b8913cc0ef4cc930922448590f26c1b4e50ef15409788a266bc92645c5793a1c44095d41446c86a6a1361de5788326e4f85794e05d2dc9b90b28c3dc728798f724cb3077a562dc8694210e0b3155174b42ec578ef0959762a90d021c712ec5e50d11e5282a93e15e53937079a5672857937274464b708c94e2444394d2864342a92f28c3dc232c29554cc2ed7124629cbc90d27a9689e90f13e204b192d2de4dc9f89114e46c8c8552ba4d859a6a7387983fa4658c9f9371462564dd1b2661ce5388dae62cc2c27389146451d2d0bb2565a49e91926e5790b4944ccae9752d6164bc8a123650c4b499a4a1ce9588b29625a9793520a42d030e71de46c9787b15e434b48a125a4d43f903083244ae89f14a494539431663e815e8b9053bc4188f13642ca192d12629c999252062ccab)))))))
(br 86
(k 0 0 0x0)
(br 162
(br 82
(br 101
(br 139
(br 105
(k 8 24 0x9291b604b29532fe414ac85da7a3368382bc9197652c9690526e5943ea5603c90252ca1ad24dc9297917e2bda11530de8c84393730227a3c96920e53c5789ea564948cac21169c881ae243a7a578bf2f226eb0905079464c094b0de494b88bb2524ac2f8b32a646c21d070bf3dc5713d24a4885644f2e2584bc85d9222669c85da16868a792502f42c7b853a322522ec8da0e4dc2a6b7a561e69f88192b216878488832343cc2553d0fa434af12921a12a9e9030d646c469372fc73)
(br 108
(k 6 19 0xb79ee3991b41c488bb0a11165bcb73825e417c539031e65988d8d650c41c5ba7a20ebf8418799ee57881883a9e5bd371a112a2493f10327c4ac42d4f0be29c8192d27e3dc3c8a9122082ac9020ee3dc7985f2864f48f)
(br 93
(k 8 18 0xb71032bc2bc2bd0d29e21a4d8b32861587389215e3587382b41c21e5b8e60e641d5f1b11031bc870870e721e379261220f44388907746c3887b89b0ac3588695e16c4ac55152124bf0810731244d85f8c21362a8b390d1dc2fc8696f21c39c798d62a453c670590d650c8b06b17eaf84b4bf21a83886891a0e40caf12b2cc4517504590219c2b0ba2445783ba1a0921b88708b15c9f2361ccf728e4f44187b9390dc598a193e2a67389ea4613eaf85ba6615c3585fa0e1065784648140d97)
(k 8 24 0x3988f4cc204aeade11e60c739361262b8a795d56c4cd0508117c9481e50f42c4f44fb461e6a38798d609f4cd0710b27e17c8394725627c2cd4f2dc2dd1b08f2525f845851d4f23c4b5750f24fc929070d62fc2fc730735c48da061525bc434370731e62a88f2b6152a3886a462729e8cf89e1474348ca0e11a464b484795265cb395f12343c3996b5741cd051231ac1cd370a92a643cb4a360fa0730f61e8910fa1c49285391a20c3b8bf23c3c86f20e46d0308c9e64f89f112c19192d648c3b9572b601ea7a2fd030ee4789ca9e2069288d1375bc6849bb8226e53c878bf604b0847ae24a440c7310354c8692b15caf))))
(br 146
(k 8 24 0x1371371e62e2959ee27c38d2309f55ca785c5474fc4fc578a332a2a43dd5f0bf4ac6996919239d1b14f0e746d530f70b70f72bcc98d31521265da3694817650d4f31e4ac3e8959475bc57ca317e7b84891e28e0b25b9a60e65389f1523250b13f2468189185521ce30a32043984f4af33a9489594729c28e959ee24654cc792b2f21cc4b2064cca58af96315210e5da3610651c9c8bb53c2dc435232fc9f840c518d948ca594f16e1cc5483b9764fc1912b06f2065786705790e418438be52c5485b85b8be29c54abe4fc5f8a38bb14e1cc8194b27e25252c9e8570e6958c62282c8b790e12c4193329622c1cd4f1762a49f9262c64e45ba6e17651c51c5f2561cc5f8a942c55cdb0bb39c2521c6b8ac610ea58a72064dc9990b27d07)
(br 133
(k 7 23 0x95a1e4b4b790313638ca39230ee4344389f17e12934c5753d21a21ca39031224b4792861844ad0711e2063251b10f26e51814e39895a522fca393334c3c94311e46c244a33dc18c5852b0b74b48d8d8a52266839520f74a4bb)
(br 153
(k 7 27 0x73a0a27c41cbb30a594488c92964d49f98325a2327b92b272176414478911462a44994726e6844150743c25a8dae2564464db286232af93d0578829372dc4889f18a838b311e4fc6d8e748c26e479812e2544a995f11953c9c85bab64f4b387b28634c3e93f14e4a47b8d915e4acf3022c9b9e68c8f71665ecb393f2e246c9a93d25641d6103f1193cc9197940c34e59c959e63629b93920e4d50d)
(br 115
(k 5 14 0x8794b3cc9a93d23641c8b1352ec9c8a309eaba438a7a0a20a378a78f327e958a7)
(br 174
(k 6 23 0x9b8f254c40b62564b29472722869e8b0a1a246b8891086a4646c235192c21044084929c2ec5182c96e2fc6113714c4a44f5231bc5c47d1b26044dc4f9392522ece30bb17143d0314768441535)
(k 8 21 0x20e2ec9a886a5652c9e9432a61f4828bf05d93f15e4588f28e918a30bb2724ac29d1934c5acdb1052d681850c732461848185852315240ca18a715e4e495916878918b71e6438d348c9c90d27e20a3649a93f22c5494b0e32ec5185395e21e7b85d90d0f21f49b93f1462bcb78a90e29685490720a50c7b94b2de8c857af216e4388f17ec387985494b16b4fd190a727a21cc18d311e2fc7993f14636ca594727291967286948bc90346c0ce27c20caf1a61cd0728612915e50c8c9371228d9ee20e29cdb12d40c4a53f0f73cc41d352722a22049589e9a640c3248f15f50c60d3712946c1ccf71233cc1bc611392444a51943c284a195324640c21c50a0e59c598f32ec15e91857a0a38cb39530af51cb893910f4a49e869a8621e7b8bb2fd4f)))))))
(br 105
(br 93
(k 8 22 0x43c14c59092379050c624c8906f0fc7281bcaf2441146b08926c46d0309b274244b311b25440c810b3083494d90af126206488d916eae85b90d28424c25ca10ef364798b722c3bc4e9072ba42c4950321e3dc1bc930af394508e20d62d260492853284065072364e412ec09252868185b89f2743dc8392213d40cbf04d8aa284037164bf2742543d1221ec459260a14a4ef07786f0ae16c498870e61ec958450a64e827435ad240c8386f1541e8912bc4cc8584492652c918a14341ac818ef25253c1ac41d2b24606b2bd256044d90d08e50c598920e620c1ac4195e27c4b8b70ae20e584810ef0fe42cb336517)
(br 95
(br 91
(k 1 0 0x95)
(br 61
(k 5 12 0x731f47b90721e42c3f8e51223985b21e46c7b89b09e1f49690b45ca5897)
(k 8 27 0x1030630a613c3150316627d250f32441e8928928ba46c1750720a43c7b8e615e4344992e15e16b2bc498d61264ac792ca43c7998107a2746b11413c9b13e0c42bc1fd3d08c26e2753d0d424c818de1074a44709b2cc46c12529256628b584dc8daca8189f28629841c9c95e26d4721a1367b881a168b82444f8570de8b88b90e0ae9b90f06f3dc20a5748da2e14c4386e2d828e8b873236414a89072164947110e09c93a1cc8d8870ae494778e212615c719170e30c45d1663c9810715742547f0714b4216388af0b61fc39819103544c083126a4b4450820f47d0970591cc3e96511b51c7b892a5242c5450d0914b467086a722368190b0af38c4d89f10e21a498bc94721638c9108188919d5d045c591e43f8868a64b84991b15e26c4f8290b6398438858ba628578a8a063141a93921a38c469051260fc4392a0351e41e4571f4a7)))
(br 119
(k 6 17 0x52d1724a2ba8d92b20e04f15c9aade43471829c9325c4345791b29625c2b0971240929490d0e252c9aaca27448827d1736482919)
(br 91
(k 8 24 0x29c828f707d4941051b15e224254a5a0e14b41d7905712a4b90f042d171124a429d2b0fa40853a36494579420af27450a721068c82bd0721e3dc5390b1e68683d8839b221a95895a361b25189292e4a48c83ea1614253857ab2718174af06ca363e90b21a179254490a11544cc8112b2248781ea3222c2bc718b629d2d20c949712722ca168b9670fa8389f0c64648290d2363cc1f50f2a23dc224e30e30fc45c339571e627c8590f0dc0fa509172cc2bc418de22c49420d1724646c97979117394799370729423584f91613742cb33642bc599171163cd5d03c883a1e3dc3f9423ccab9791c62248691929c73)
(k 8 27 0x8112e22c6305c4791160aa17942598e307326c1428ba0e12e1e438c9f4a414e8180f46323636c1f855116598451fc1028b83716624871885966378a589f07322e2d84fa062752d0a742c8192f1b61f4a12ae216948570a71668b833a5a1bc2849f09222471abe1332325984f9ee38c25d071ec18c8b8410be26c838950aa43412c970fe38c4492612513e0fa338458aa508e30de26c45d03126124228a721c18a8586f13607b2c625c7288320e51c8d92d2168ba0622e2cc2489d12220c5390e4fc6d8e326e29821d071030ae5984509f1f47189d0e33dc27c509363947109f2328288184988129cf3039a2e1ec2990b1ca54c1653d13638c8d9b20813dca30a721a46c4b8892be20654d170491bc19c871463cc4348b9060de29c5b09ca0e3d8418a726640caf8f356c24a3991726e15c248aa256718248e327caf)))))
(br 95
(br 139
(k 8 25 0x13a0774951b26e26c628af0924344787b93a4144b8531de08c24873a364349697612e818164f321a3149b88da0657846c5d2444b45789723c371292320913cd2501b92e96896a1a1e6ae93711b39c46cb30e74145b05d9291a33dc9b95b1de1ba9621a3152b0031ee5b84d8f61de40c3183890e2dc3d88f0b70464b84b8912061043992615c0bb2753d39c1749c91924a3bc448910f21f49790f2524dc3d86311e57840cf32a4868c51ac4ac4384b92617c57a8e0c61ee9690d1265849492b42c1767b83b8e61e42753d0933942ecef27e21a4b84ba5a4dc275030f727a4187b8ae0e64d89e9523141bd470f342c9f09e8a197656ce725a4fc8289728e4a417673a3642d07)
(br 130
(k 6 20 0x538e323251c9e9e626eae86f0f33dc465430a71ac23c718f615b38cef10343c53cb320e1528589b0f311b38c4d93d21613a8187f1de2445395d0f641c4b9262ba738bb)
(br 67
(k 7 21 0x564a90e64e43790328652c4d92b13a54952579030e64f48c8e70a926c3cc7f27252c4fa9e2cc40d0b0e72ec488970bb0e24648593709125c58db92ae5842ed8110315e8d873a7e15277a4a0ee40c8593d2561cc4889717624d0f12914e72907)
(br 73
(k 7 27 0x1f4419ee0fa8d85f1de1ac1ad030e61543787920e25c14c1f48f07a2547f07d5ac2095d1252ec2ed2b11213a2a25c49b90f1c64e48590353cae89720e154710970f22243e87115d4641f49293721a41d5720643c3f0532442ec7b07d10d12323640c9b9c63c89593a2ec4a82e92536c24a6d91e1e62a87b12257818c798c92724dc8787320e03e868912bc3090b29c4a4e5)
(k 8 21 0x4bcaf25a56c9e91913e50c9f92b09795e918246579de2462dc4f92f25a9f93d2869488d9660de2bc5d9ee1ee25a6d8b603195e6d95727a50c7b8ab9668789b06342c838648e512e2445d89f12541c8d92b21643c3787140c2bc3997731658c2455d29e3dce70bb1124ac549810db2064e9610a892527e4a52d12f40c718f71f453846c9139448c3bc8da4a55c1eec48ee29c1644792e0dc0e686a5e4e49e8bba062ae29c3da1e21a5d95e2a629c2d8a7a6e14c728611ee52c4893914725250c3592e40c5daca0628f238c9e91910616c234590e20fa4795e4dc8189292218446ce50af2ed5d11924a1843589b0fe5744a871952394234bb0af2442365794e1764f9ce24a6047b8bb27e43c959512c24a4ae8a742cf3)))))
(br 100
(br 109
(k 7 18 0x31221e53b0649939434a189b0af1de48d2b2b23192f2ae2360e614caf0af55cb985b10d22ca19e611b3bd250a12be1420fa2ca1a5444d9254b44b44bd1b39c29e4592f4f418d0308b0779523e85513e25c154770b31763083e94e1529292d15939d190f714e24d0b)
(k 8 33 0x3cc26c770869193dc8314e23c9e92527e22ca922e1dc308972de56cc09511ee50c4994b25e55c21a8c9252ec9a845cbb26c11e8b9b204f2bc4b94e1769593d20a7781843387b28624c3f93d24a26c37976398364799de45c968a12721e67b8a70e625d370571762bc9689320a4fc8784912e1cc478d60ef2ec9f0f728c3641cc3588b29e3064d8ef06b4340fd891e6244bb10d25c2c28d95e15e21a798930e22cd2b097a2e1bc3f8971de2bd6f0b315e518a78b324a55ca1917266136b794b23c28c3e88b1361231c4bb27c4647991b0b345d370e51b221a5783c8e61b23e877a1e15c4789314246422c86966539ce07d5bc5d8611464e825c4f976364928a714285831453d333127394b2721669183c87127c4dcaf2a651c9589c9332a29784ad2d1174944d94346c4e4a10a74fc85851a6a4142cc50a1e22503))
(br 89
(k 7 32 0x12325618c4987d27252c6726e1e44885f13621c3887f2061ed171ca0b0976409390fa4ac519373cc4e8e30e318a26d1b11e18a8c862a1a22e8290b06286739c4f8a31262844892d1ca2750f01ce5d8ef0fe27d252666d8d93dc538b7)
(br 83
(k 5 17 0x10e9591720e15c3784b26e16c3595e3bc3089b2162dc948db)
(br 139
(k 7 24 0x958e67383794f48c8d840a061de9292d16e5d892a365d82f12d4ac3185d92616c4392314c4ac971c14a420e5d92b0f22243e8570b620c9f0f61c48685d8c195925e4b48c93d0e668c9495e798f73622742dc8f0af4dc8589b)
(br 130
(k 2 1 0x8d923)
(br 174
(k 7 23 0x8687b27a19c9c95e0af18cdb21e1762364dc9c8e511a1842bc7738cb71811de9489b21611e38c9189b0ef4dc858f724c4dd0308739c3e8550c224a739190e24e424d3309227c7b93d21e15e478db102629431361469b90b206798d9)
(k 8 23 0x2540c27b95f1dc1847b0af364518710519ee448530af4cc4ccf30fe0449161cc4890d06e6d8950e24f87988339c4d84a4998e724a8d93d12521a4d433a0e1167b8a30d94bc1787b0592744a44ea561c4ef086916878978ef1bc07d3cd254a46b27256c8193717320e464798c616ce30f65787f2161464ccdb08c95e7b8738af43c2bc798db26e1523e8338f35bc2a4e721e284ef0494ef2bc4a9391024648790b1b63dc7392e0e71527993d29640c3192920e1e67790f1290ef28c739b62048583392e4586d8c214241c9493662883846c9c90f2bc5198a0e3314798e74ac2289d0af4dc4949a9232322bcef0a12ae2bcbc92520e26c2991916739c4789d26e1f4db0578924dc519250fa1144e8a94344950b2dc39c0e71e4308a121655d253140fa14c248b725a114379192bce321e40c87))))))))))
(br 62
(br 129
(k 7 27 0x4488d29a584838c52e26593f32a54ca787345c4e86997e3067389196728e958545672e24ad1b14726a9794721e23c518732a620cb699658cd89710cb46cb49511222749f89325e34d050bf25e7183247188d256ad92f1374cd2506293921ead9513cc13ea78a7a4639c559331c63ccdb0a717124a838e311b5cccd9471e64e42750f26a57c6d90533c154564b2879ace628350bf38c38d250e34cc2fd050a728e32e6487933d19)
(br 57
(br 103
(k 6 13 0xd356c879a64648da9e21a43ccb0f721e9b93910f136465051332368b8799ce24a45c559572524649b869a368388292f2327184150f13922e838e310636c670e310f3cc9f)
(k 8 27 0x196132838f71360bca78931ce2ac20cbf1e646c4d87b2fc9293715656c8b88c91726a24c28a521c68388ba6620a9c832c633dc3cc65a1e23632cd90d922c494879b61c669823c791071e6549370aa4642796e4689593e0f70aa21a798e724a4691920a2acc913923243cc50bf16e29c18c4acf332c275292b219648d2512b4fc3cd2f13f21e3dd510f746413a8792523645d3702d97e5bca69372724d46d86b0a22645b9c627c3cc879a61e634c869b21e643c9c92f3143cc69a0a06732c71a0e3b86d89292d3ccac85f83da528c89324625ea8864a1a24a6984acf33641dc498bf3dc11b0f65f9ee39c7989198a5582728b96b3dcbc95d2be4949493f1174ccb98d318a1accb01c4bf4ac65a0a0fe1b26993f26610532c5f96327e4bd5518a48c8c8e71ee43d0754c5346595927e4d4228a725e48c868db0c543c4e9051ce364a3))
(br 84
(br 101
(k 7 31 0xaaa0a1746496126a58c9693f26e57c4595714e5946c94719e434ae92525253c45c3792d2e64942d95f0ba4fca383b19233ca79372c6b38b717e05d41c4588919e24a4f89125626eb38bf1e6718798cf60c2540ed1b43c21a8b8ab2364d48293713738c5711723c54c67894a4a48cdb)
(k 8 23 0xa39230ee8b8e70d61ec97879a0a22c6d90f0db18a46cef26a21e45c558e746426c3d88d10622c1d83cd174945585fa324bc21e46cbf30a2748ca561063589f4a42ac43cdb4dc46c48d2b342584969371b624421c494ef1ce8c9391372724952f2b22369a83913e718438631e63244596f1565949b87b21e56c4da1a11e2ac6284f9c6838798c509d4147393525245c7192f20e2ac9690d4cc46c9b8d0a1a27c9795920e45cd908f1165b841c798761e62ea4a2549b90708a0f4438978ce0ba4f90526a0e45b9c6236358719b60929e68692d25246426d0f26e5bc4f86b15c26c648771324e87990f26a1e68685f20e3d8ab18345ccf))
(br 140
(k 7 20 0xb483d20a1ec6d86793e17e33cb79ee4fc7790716f192738b70bf34c6559d13c17e2455d19e32505087abab492d6c40ce27c6489eb0882aa21a64a84cc46c49b2aae8c938248c16871b42174a88ab314136d8848c678622455d21e324e096534236c4a92d6945bc9f8c92a222e959651514b417e27a525842b)
(br 39
(k 8 30 0xae26633c7b929192094b892f46c418d92340628d9291555a4ac88dae2e294d2ca25e9a8919961a69caba1c634d070d325417e32cf325e41c6d8e712a34c7193553c1b63dc9b85746c9a90711e324ef1174ac9683c833c33aba20c9b8b097e17e9183caca2726988a09420c51ce2a4a6c89c86d6049685ba5627c2c8584791b23dcc092d2560d48d9921170f4951392449aa1a272174b292b0e341cc50e319b1e6ae9292d228c67864a36829510cb22e24a79897832cf345caf87b9c648c9b867a0e045324ef0db26456ce743439c83895a7e4b49b94d10d34cbf0572569a86591715445c9b98a22e94827ce32c64bc1d8a319234c47a0ab786786792b3cc649291175946d854c518831152310d2f228c679292669a8a7a0a46c9d)
(k 8 24 0x928d32d63dc4e8992ce4d4ae92f29e4ac648f30f313a6a434cab11e8b8a112b43c0e2228951128681963cca7a7210d114a6a2e6558119e117605791b64bc12b45c79a7211286b4222e6289b9070cf45c77a0a4b421e9c91719e9482ba2fd231ce3bd7f1b63147b92b32a28c6792d0c54bce314d4347b9472aa684388591141283517f4d46d867a0a624628c91228d89583cd0d4cc7192318a6a44acef302256b799520a29ebc8db2aa19e4a51b25ab888b8cb2bab487a7041074146495f4e438c838cb3dc739952f22728b94f1e62740f50d27e36c0ce9ba362724ac8b90d4cc4352519eb0951))))))
(br 42
(br 139
(br 34
(k 7 20 0x3592a1748186b32c3c86d13a11e2ec4acd315d56c32d610d3414bf14760413c698cb4943cc69a6607a0ce2668786f2c224cb18e540c4ea6e0f332c9596e3246c8cf09b06b2fc479ce08d04621c368ab12e4e44e8932c64ac6c8cf494f71571ce0d65f85f9b27784b4950ba1c4498e704626c46ccf0cb2ac48c2e9b22744788d0f20c507)
(br 41
(k 8 20 0x508bb206124648648972be48c5f9ee0b27987993a256a68559ce17e1749b89316e46c7391e04697eaa889192534389de1566785b8cb24626c4788d99e40c6489317e3bc6b0a691e628a692b1b123c62a320d923c8d81a9923dc55846996076678679031ac23cc52325344eac2839552ec83a56324ac9570bf4bccd8ef2be57433d030dbaaa9e816d3d4cc314649ce27a9b80fc2d4b431447a3226e23296a9aca88d88da0e1ee3991913a24c1acef11e39d05)
(k 8 30 0x8c93925215c15cc90b71b4e281527aa38c92b2364c08bb16e2fc6790725a25a8d8ef2723dc958479e64a423c631742069b8954141c4818f324c414ab08f10f15c958d916e2ec948ab1ee3bd230f318a46c949255741e61651b12e40c9483b9424682e84a8711ac36873937314248358f2236468658e72842c8de07b19248c3196b2a64fcab9964a45b9631263dc7393308193d122659e625c18a54c4695515cd30bf3bc246818d32aa58c3f8cf26611e798e71de5d894a0e0649471ee58cbb494778972665349f834c9999f246284499769485da0a4bc3bd3714718a81a3613733c40c648f71e6658699760d65f8e71de5586e19219c3887b11e33c9d08b13623c19c26cc932c19645a0e1925b89315611e7988199e34c73)))
(br 69
(k 8 24 0x1252fc2ed2326a57ca394f2fc659ee15c41ca38f738c3dc92a524fc6485d99e0590e69187b1763249596b19e818559b63cc494948db1e61b4ef0e720e48c7b8ef0733cc4dccf2522ac3cc8f05e523544bb46441c1ce838c940c678491564a4aa8b71e623c5090525c31439c1b51948c464f3252ae82dc7386f13e24c2b8870ee28c798cf13641d3d0cb1ce40d2b1293bc56c81a6e2068c8464cb17e4acae8930ae28c4b8658f2324678f620e4dc9c92b2450f0a128e4d49b85f90f0ab41c81a4616432d2919e4648d07106b0951444883797916424d251565d8838968bf1ad030bf12a4b82c86b5741ac7906b20628c7b9231de36c5f84b1e62ac3d89319653cae9121072ec8188390f2fc7795d23c324cd8cb28424a958959261de7992921e284c501565faaa24cbb0e64d40eca12524644b9032351b)
(br 55
(k 8 20 0xe311936c9485ba3639c6788198a2565d82850f2564bd3d10f10541c9491913a9188784115617c8d93907a25c2c89524432c838971b66984a45588709e59d0723204d3147911a09eaa82c8e610e1ac2c93a0ab32c6d8e72842fc4d87113a1cc818972522841646b46c11c4d86b1152512332c7b92f0a640c438cf27a3988197e24683826d074944885e50524a7184a8659424b51b0cb23626c5d9551031fc3d8e20c52543887721e2365f8b20e63151916111a25c25c7112459c324a10632fc3d90f2754f)
(k 8 25 0x20a1cc8d9852c220e8c8e71ee2322c88cab22325d4c511936c46d8326a4bc36c7b98320a1ad290cb1764e4a10cf1234153d10740c3148f0aaae24e481a561573bc6c95b25232c5b8cf0e353c9b85d8bf3dc46d2b464679c10e21e4ba9611ce4fcb885d9b61ce958ef05d48d4708f4f49c89594f26e8188c8c51de5542eab210e978a10730d8a5e9492d1222fc498ba92946c4a52312356421c8f0cf4dc272388cb19e2ec3d9568389c9812d20c45b8d908d8e2364c08770465f8cb13923c46c838f21642fc818e52aa4e42092b0b22dc46cbb20e324698cf23445023c5311a5f8a119259c6793a9290f))))
(br 72
(br 70
(k 7 21 0x20e3cca783b07243c548838549964185f15533c434a7077324b38bb4949f92f362062b88a70f745ca890f2565f89ba721761b44955d26c45c110ef22e33c7988bae259c2e8490a21de8390f2365444120608e7293d1554140d519)
(br 78
(k 5 15 0x2ee92a061649a8db2660b25d8110bf4642fc9520a36414cd30bf4e467899)
(br 130
(k 4 7 0x4c8d60f66799d06b06a575550920de5d88f)
(br 76
(k 0 0 0x0)
(br 74
(k 7 20 0x4f8570cb0bb36c632ce246538870892ac2ecf30ab19c4345d92f34c36c2668693d5e423837ace34d4f05d05d32c9e8ab45c1745103b1b63cc4387f26a21a2b8771170ce2487988e2acbf117236434a88e71ee38c32cdb1b222e698970f32ec28b2a236b68352a64d56b1a620c55987272144979170a719c7993329e6788d90d1961a68b8ef1374f4438ab00a996ca92b20e4e55511729e05d43ccb1172fc8f)
(k 8 25 0x22e0d488741ce31565f41c6aca3217e0d68c8cb1352521e4d419e3cc559172a6574d89a109a6552546c3cc878818bf1ac5710e2ec658f31552ac2661ab2a15658c43a0e0d67182eace14432c590f311d2502068d94e34c2392312e9b9671564cca7a6a05f89a9b90724638c23a5a1c645c55a32bc88b90f27a0c42889b89a4ac9a95d20e2ac890e31244941ec6d86726a5f9391252ec4f4c90f201a4486323247887841d7919e8d87a1a106d4d57915f60410ebcaa22e6b884387a26a9c89ab2a1243c95d2325350d))))))
(br 32
(br 98
(k 8 29 0x25c5c4b48c91ca43c8791b21a6844d09234c2787292e32d9527a38824a268e29c8be9461445f49b11b54406f46481aa24e4891510d410d0f4249472b2094919032723886d254464a894e01bc89675511640a94a4acb826a4ae9032720928de22c6d2240b50d22e325810369560941f8570c645c5387f0b228c1a83d05a18820eb7afa45c4393707a43c868152c24e41b55d27a144a119553433a3885202d9120b68b819c894dc2c88692a1e67284487a3428789c9925358106d5c49e8c28a91c443d6911b22e494a12a219207a4a90327a1ec508711ca14841d711348c88b8622e81264a5952b228cb48e22243253d2061521a923054a7a544449291742d29e99d5743321e8cc8da4a4ae9512d28c8a88b2116224a109712622c5188729c3163697f2e659c2c9334e565)
(br 70
(k 8 27 0x4346852b6745389924645c068574e44945d1610cb1232ed390e749454ccf1ee51c584e314746c81b021963884a8254890951b438892b3aaa88699e32c4901a96128e33c83aaab491927a4a4095434548f71de5348190f6048393d2524e438ae221a1e61e6ab8b71de4dc838434cb4ac3d9290cb43c538399a64646d0c41814e4b08ef14e494452064f4584570351248c99206d21a0c5812722c8548cb0ba2643d87100a464b893913436c46c8b92a5080549554428425699a1a1322c9030cb545350a127a0356049b8a15545544913233cce8891391c48c84d41432443d0317641c558e320a33ce5)
(br 38
(k 6 16 0x451c46d85f91632c3b8871b212454838926142378604cf1a61ec338bf1961241e8e52241aca702a17e284388a90941ac99)
(br 80
(k 5 14 0x1950959564dc2ad2532a3d86f14e32c4a88b1cc34d2921a236718da24a288d906d24a2e899)
(br 74
(k 7 24 0x9e9950caaaa2aa1151716448c9b90311c11c7199e0a443c8b9550e64f46c8cf2640f5190e6912092584124292722e853ccf544128a395229a3799d1334d4564378592e20b2c0b2a1524c8ac838a8e34c9186f26a20c2c9b215351c1235845d2e2a79512fc33c4543401a2e86719e0a48c89913711ca710d17636d0d29a564879392063cc8c92325216e8ba660441742b20a252be81c50d11438d6b1124f445ca716953ccb)
(k 8 32 0x9b0e29293d0ae23630209704f41c2d8549064e4451b45a42d02a1521aa4a236a893507188a48c5195d0a90fc2b89310e458558623641744915d0f46b05c4174a9495070ab22c1889307a15c9a88e12520e39c97933196302b380d1b20c40a95d1ac2494f07a94860c2b8d611c1e84906d1cc33ce50f6878114698cb1461ec498312369288b21e12845a3209b22c5494f3025550508903b1ac6584489215ca704510f04721eaa9191161ec5189312e36871236112358de0da1650cb0cb1cc548b70ee33c4e48911424c351b41c4570623021e8d90923581504a1520da4a4713951703249301a34c679671c451822c4526c8c8929120d41e8251b2288c094f20e38ce096126a19c4d92d1a6544b28870622a651cc39a919243cb793f26e4bc929172720c4cf1962fc4532a1245489a8710d44d4051b46c9192e20541ea1a04507f26ccf1162fc8c9320da49459))))))
(br 2
(br 54
(br 34
(k 7 18 0x21a2063c8510cf0e32464ccb72561126485109a3585d88e0188870d4448494944586f2fc124a88791465a4a78bf2e21bc8683534c0330d325c890ce3590d264468cf1520fc5191b192b084902221c3986b1122646994e0892a41a90d11a658bc89d1121cc43c264b710613465883a4a3bc5f8a71ce358658bf435c1)
(br 78
(k 5 9 0x5b88699e0b26d88b9423245f8a9234bc9190b21a6508a319e92899)
(br 155
(k 7 17 0x13522e394508679a640c3788788193927a4b44491921e45cc929c26c81a0a19e9282de83a4626a8d8c90a743c1cc8b11b21e8b89a9ee08d12a8b92520e36d0332c254698699ca4c81e4448955842545926a22c8689923206a8297e17473a2e21c5b93314633c7b88c9c63bc1bd071231c639815d7943c43c8b92b46c284c0965434116498f71c632c6486f654c5)
(br 85
(k 5 16 0x3dc738aa9de4bc3390320e1928b90d0de28440ca30c91ec32ab19251244688b88921c2fc99)
(br 76
(k 4 6 0x224472fd792326785902f394868a1)
(br 113
(k 6 16 0x8b314459352aa53c919050bc315790b0ac62dc658bb2f2468468de3941bc1792a2363cc89094ac6508590cb06f5bc224a306f25c818a91761ac87)
(br 36
(k 6 16 0x2544192517910625cc51744f8510bc2724aa6621a0bc8b005e45af24ac9992aa883d8ae0ba11b3142f22422e3dc6d90717658c9e90514e11c2f4a44a4448de12e27cc909aa1a1ac9290e11270459)
(k 8 25 0x2841262789709b46c1888ca06628628e61422c264a0a0e64682695202b9165183596e0944684f09a174339121422884b8b224c4188b0b225c20e45c2f02f4651b16f3dc9c92927a4bc435330e662864a0a234530c9054314548bb09b2843503c8f7494949811235445d92d25e4f40bd050c94e42c892862076415331521b88791b06a39c6f1790b08a10d4c94d42dc1cc5385e234e511707a1422884706a4349509b0e60ae4589720e0498ae45864a2e4483508e4340c48d0892545481cca11443148b93520a12e6496908e1344a8a906a2984348b90327a53d610548573149c90512540c1693506a178f220a40c8d8de21a2ca28e818313149a823a0a2ec7281d92a0e6288b786da722ecb4929206508284628e613c949991de434224a90a12ec0c494ad2bcac6018165032720b23982c97622e4b8930ce28c2063c93949429c2ec6f4a4048a905714440c3989522c87))))))))
(br 70
(br 74
(k 5 16 0x18c288090722ac128ee21c6d8b70be22e46c8692933c4186f022224a9)
(br 60
(k 8 32 0x23c6d90d6a4548229521444944d51ca989325e25c3995b2d24f48189ea1e45c7b97e54494823c2941405729c6733c0ce5f82208a4487191b1966c89e8b219e434448228b23bd390a70b09032fc8d85913a1a89c8cf20636c77892a3622865a0a12527e2649e9292722aa8d97e40c51a5615236c2994d1de4ac67912364f308d8b22649496113912e40d250e66988d8585a94345848b1329a82a49c9510ae6588911e0449490506a5b81e6b089e33c7b88921e6844b82536232ca891b0772a45187320664919)
(k 8 28 0x6222c4789a45c8b93721a4945f8ce24c1c6478e633c4b88b0be21c05e228370720949a8ba548128de03420c5f8b70f323c0490f08e19c5d93a12521e11c2289a40c478871061bca7023c4e8e610c458370de2280d0a90941347b0bc92b04a26a6a088228f37041146d89717e0545388b0f632c9a8b20d31649911708b9034946c8a6a56d48251320e49a97916143ce51030371b64e8e321e41c869291965091909d0b7554e086f2323941289914282851c8b9515844593316e3644c89b1420626984199e1648c8a2152324128bb19633c89)))
(br 46
(br 100
(k 7 35 0x1de1dcb295727e32c959730f6dc90f04b2a41f89725e7988794608a6d8bb206152494518bb2068d811e3c90d21e664a6ac26c41e8a30022eda908b1cc1520f49b851092dc90309446d690aa92e39c6d83517640c591b2394a88150525e4c08358e54b48c8a1)
(br 34
(k 8 21 0x2245d8cb08923c25c6f06a19c3985f87a5c4a698126a4ac448a95841171650726e36c538991e6e086f254554e519e11c6c84a48921e41c49844a661bc41833c8b0ce4a8418e617e4785486f12a0f56709529c0f422420d611247288f45c25648c951266c8d60490ee0928b9235843792543454446c878399962ec19686a2e2492910f5a410d32c4936438c47a0612e1cd371ca0e65486f0cf1764a4718830ee448c08cb1525a42380121a3652505da1a4a4ef08b13232c868d941d7904ad6105279903083224948418a39e63dcb78a332c584879332d22a4d085fa3640cdb08f2dc32cd910d33c224d32722647906589727a26499907037a7a32d171e494865ade0e42c28699e604bc82c8011063641c8770424a8e5067952449391611121964a89916133cbc8e52dc4f4548892eda9)
(br 36
(k 7 22 0x629610e52c620c7187322c538d09810b29c92d02a4d48d90d0be8d64349784341dd635844f48911e4bcbe9290a44c88311b1dc1e8472060ee8b99e3645d8459de0d31dccb07723c434e31032642648b91229a419295e4950b198a38c8d90d1bc2242516d2ea6948d9291290a47910320e2aa8b89f30a02f314478dc9551a69b8a725a44833d37604b4899139434e297d25216525)
(br 76
(k 5 20 0x22c3584309a0445189327225c398591421e46c8d31125349a88f0792dc224e5)
(br 108
(k 4 13 0x12a8b92323628c3d8931064d40688b1420940d525)
(br 80
(k 4 10 0xf24bc3b22e1bc2898a14e718db26a0de5b8bb)
(k 8 23 0xa691653c3388305e23c20c6f2aa4342243902f35243c44a9a08b535192464a49e83185e146378f20a24a9813142724aa6a2524640112925a4f48693508b0d5790738719160dc2396721a45d631334d4a786f11e5488b88b26615c9c8110021644782a02f2a4478738398573ccaf82ca5e25c0a48f09b48c8b8f206a21a798832726784aa6a224a710f0d345c15ccb1c62f28d88da9a2f2868549514640ee4aabe2321031a69e92d232605171515345391216e27c918d306a9a8878970e34cccf4dc0bf40d370595a49a8b1a52051254948f322e548e339403989707a45d196c41350d1292f20e48b86f13e548869190a4c5176604aa92d1ca1289b83145346c8392921a0c60f2548a326e434bc86b13e0f22fc8b1763956307326e3787389ba364f49c907206604b484b25e33cbc8e529c18a34c2b92904a40c7908f4f44f9532f21cc678bb1ca8b825da90c55e51911716525)))))))
(br 68
(k 7 25 0x6f2721e8458d3124b08ef30224d170de33c34c338a22646b13322e0085455309419cbf059394094c505b8c5144a925419629c398210520341c92a26482a320591172fa414a896132a2c28d835a5a19c49254254e5554168a111e49418879)
(k 8 32 0xb4835a2e04a6c82997e23c450ef29c23c4186229a459510455a4d28212520a41688ba06043ac238ca797d2aa434c54e49683244517e126b08cb4942741496510d2064e4838cf1148791b0d40ee6284a09a088f24d4828a69ca06d8cb0a64ac4186f16717e4aca7a363149509538c6046ca1a324590624143d022e29c7726618c6d8295847904a2ec6c83d2a23941642688a4d4968720c519c2f86b13e18c6786f0f636c5b8c9196714948252fa4d4828b08cf114a9095144544658cf342584b2831152314be83d8b71a619c658db27a59c1691713333c86961134828511928c82684509527a36c9a96726e4ac3784d18a4348bb824945485112432c538970621bc6281b88b14e27c6d935134728bb20a324289420450b2124869293024d48297e2a44f83d272144398e51b2554508b72641c634c4ca1a4bc9491727a40c5393705332c8790709d464254a10f61dc928c906213579)))))
(br 98
(k 8 26 0x34c2491b1e62e82b91b1364a4798d3156284188e51b44fc1c64f88310360c508d34cc4b88da5e2469588b8974a440d391811241a88b89a0a96c4b88a130240c9cafa10713917411217b0214416c311b45583509a12e248c94942721790324a5f41f87305d284145331ca3249b11e21c53306868970b20c4508730da5ac53d2b20e3dc1c4bf2b22529e841ccb1e60c45585945c12491a0605d45c87a7212b05d4e5b15f42a41b5b14645641750d2ae1ec24865a522685f55902a6e4269192d22841885587b19226c1897e929161171748d92920e0e411256464952bc8511b1464068868b225272831142a6840d372564a41925645311e99812c7149415cb70a90d43245b94211b55c958970f62a427916ca81c448d3d1a66551708927ad897125612b22c1b8c636272845aa20f68c84f08914453c5908b4a44a56906b206c088ba4a112508870a4284658e70920e4678f313621ca7)
(br 114
(k 7 23 0x17e388bf5f4829551924cc6d95d48c3243d05259c268a911e0bb40c6c8f316e33c2ed051a646883a5a0e233d0f041d2321e33c1b8571c45d25211e2743cc8d1031ac998d905f8d66985d8d328411a5096e11e7b84d99e8b84584789d133285170923644acc909c93a2295116411a5f94e1c633c99)
(br 130
(k 7 26 0xf22fc448cf16e4bc8b85d94259c324e322e5cc468a327e5747b90316e3bc22c718a71e65f8bb0e62aa69a4622e978aa9174ac15c228bf25e1240e6458d629c1aa1e0e22dc838a1156b38da05f8d348ca384514eaa8311c616e2389a13348d290998d68c81a84699634c818e319e3cc284bb0cb324584aa8a94ac1ac4694e0f2148369172244dc4d2328d8388a10a13249d0bf03932c8f)
(br 34
(br 91
(k 6 11 0x1769291708d324324790448da4590705136426c8793215925c4c93909a6984487191e2c83c8a90c65e4438470b223ccb)
(br 38
(k 6 16 0x27a4e4919290792fc8d0e240c0cb20e40c79235250ab1364c836c4c88b2fc8f0db1ac274d30cb164274bb0d91962646790d0e218c3986b45c32c89)
(k 8 25 0xd323616c3188343c9292b17645c132b29e60bf1ac1e8920fcac8798a61443c867ac2112ca83c8ce1126582386b1762aa9190d19522c22ccb02745c71095b2a3bc1cd3d26e2a48193925e48cc90cf1760d45491b27a4b43392909943c11c970c61442247936c33c24a5d89228c258ab04932c698868cb1762ad2b2a2071434564959331a6684678f2544b4b3a11632c5f8512ce45c539b224a818b8a5208f08e3885104733c6984ac7128e3cd0d089045390491922c812e2c865af240c478920440a40313233c1b4c908f1446c82560443c14864a2e38c8d9520ce324678cb06723c9c8111e62ec2ec3c8b214448d0304a2a434d0f27a6d823c570a632c3123441cb392f25a4a46c9790bf19224ad496146c59cd308d43c11a4acc915634d1719e1b49d)))
(k 8 25 0xcb45c2888b0971165f82e91214e15899a061c42662e9613246784f0949425d85088d2740bb2250d2065f4949792d22742c8921075a4388b4a2e22e64957045a063c8338c914240ca706d0f745c53853022206149471425e45d99633c3508d36c6586d3525c50d0b20445b97d0258bb1248192b2d25c4d481116e1a84348933c2ec819a62742881962fc678b713a40cb89a90d48d1121b8b089d0a42344486211232ca10b7206cab021a62fc358ab1ee33c17e554508f7192469a90422984d8f211a958d499620ebe88684797e45c818a122c04945d610f241cac9a91c611a2c94e9c82c2604bf362464088cf2342c9690bf654148510ba2845b8679b611a658508623241509f19e4c822c1a8ba352869292ba4e4538151320a428995302164d9)))))))))))
(br 192
(br 156
(k 8 33 0x356869511a61b6468928f71c63bc658e720a9983bc7b99b16a644b9a52798c1ab623c41d471ca2c2b484390d57c19e99ab22661c6c186ca1a8f87bad610747d2d0b6afa614b4a8e30e838771065ccc587313225d1f20a18a278a71361ec498c91a63cc4795b25639cb08db17e81836c799333dc678ef20ea98719612aa534af96b1b64ac4ad5315f4153706154d4a4ac86daa23144acbb02a9b62ecacb761a66c895abe17e439470bb23c36cc91ce16a79834d294144343d9552a62d44c8d30035cd08a9489277899a0e25a8184b94747d0f12b2d232c1a8752b2154a692d0d30b4ae257c73a5292865a0a55441441553176554ac92a12b54cc528e12651c435533bc34c738bb14e314e520e28e1ee6c90712e8f869a6e24a47815c47a6e5850312933d17)
(br 154
(k 7 22 0x5b8f705f9b63645b89b1925bc73aa621e21e244bb10f16e69a562567186da8e2564dc6d82aa5291877a0a09b48c5d88b41c4dc6d95d2de0d44795310738ca399628e1965752340c678cf51c728bb17e0cb38caaa0a5644e891a0e29c488c90cb1ecc386591e0f68687f0bb3dc2d6a8a561968784ace324d1f12319651cae8e713341471895a0647d25)
(br 148
(k 8 26 0x46c698999731334144cd831473dcb58e72fa655071ee8682da4a29c8290710e2744c87d246778878ad9253148d8f70f332d5d0699de468af8ef45c21ab195d0bb3bc3e91754c72841d33322544878f715d45cad86cae236c46c8791732c38c6daf22a887ad212a31438cd31573cc7394730a2d47b8cb22e3954d065a6648c8b9471ca96843c7194d19d315471b233ec896f1ee55d1f07b9631a947c585052f2274b48d311f25c675710b5534585512de4b5472ae434bf06d90f4cc5d8d32e2544738bf21a5a49191f22e958ae8f71c641c4e94d25a256a88e722e3bcab8db17625ac296521ab68a398310f0fa16e659252466d865a0e2a4738e30e34147ba6e0bb59c7196d2b65ac6d9051e60a94151f29a24a7b8e522e4dccf)
(k 8 24 0x61433d5911b5c53320647c2d67191f09941c92a363dcaf9831e6236818164e347c494e551c47d911036552d171132ab8678e717e55c489832ca47cacaba2367789ba1e092a66698bb32a21c628cf2a28688d88da6e8b82349b92d4948190d23e43ccaa5611b2c22a44e88d0b22445f98308a2250d01b625a666550d2544cc36c19e9ba5a41d1b12d61c4b47188da6e36cabab60eaae86d9de5b57912d2065c4bd8db1a63bcae9572c261472ab219e34c6c8f72c65c4b08ef23e8b89998a2ee5c4a39034ad4d1792e251c3cd591ce12b25a998bf28e6d8e31de41c65896a2e48c8195d132a981ee32ca38d353451ca108d9b63dd370d341c46d6711f25656ca98a6942719254b4be9a92ae574b09595a463c718d30cb1ee508831e67144dd7d16124c529172d626e2aa2853330ea38913225a505))))
(br 200
(br 113
(k 8 32 0x48c1bccf33c7122c9c9034144c88f07e4fcae8471392d63395f14e19e4b85eccf18a54cb190e2466c811220d0547cb713924c48c998a71262445b045a3e7984cd0739c4143cc9ca3e7b848cc513229c5a8cf26c4cc9f97b0fa16cd31052465f83152316a2dc6c8d33bc2064fc6c98b494b195129a4cc968a116e32c54d1f4ac4144d9290bf4952f0e556c48c39d2910e654c18bf29a1bcaf92b1072469795d2a63cc7b8ef2ec6d8978628db2a4928ef26648c5c56f2ba41caa89997640c40c2ed4d4b432a9690524414d4a5952351b)
(br 141
(k 8 20 0x24a49453a7eb78731ee43ca892f2ba12f574658ef2de43c999252ca8c82a92e14d4bc2a89721e45cb793f14232d050928aa3dcbb0dbb2a4ccb287d20a25e5483ea4a5bd2b0ca8faaa82d44cd95464b28a12aa48c8b90f1525bc92a5a05fa7e4b46c9e61bcaf9330a933c64882a1e5749287b8aa25c33cbb47c27e7996d2c636c32ccf1764bd0302dd952aaa695120a494649332468382d52d0ea5548b95d20a48c9f8ae9171b24ac7b92d17159469a4a2321e8bf2a20db57481a5e20626c9292e075534aa883919116999172ec91)
(br 148
(k 8 22 0x5b98a5948295119e654b792d27a4fc0994fc9ea0a8f9253cc4b824c5b95f1ca4947386f45ca888f2ec9a87996d48c3bc9191919e4bc4993512e274378b524a698a9a0e23232c4989717634d0f171079a0a464778931f44b8d34cc0fa8792f10f3bc739231332ecdb13d1b62d492827c32cd93cc95a2e4d42a9231de07e464928b71de274b189f17654472935256b789c89296325a659ee1b64b86d8f74cc3cc479252664ac7ba5e0479e6658712f22747296526a4bc498b52325cc628bf0aa8f89989997934c4e4c513e2845491f12e24c458ef1ee27447a0e2725bc9792b17e3dc2fc6593913a34cf30a93bc49897414a5)
(br 71
(k 7 29 0x18ccb0ad98b4f45ec91ade5b4e599b08d5ed172b62d4aa87d574f313d54426d0511f5343cd7d26a073aa64149685513229cb694d2b69ea7255c39c81a6625c2ec6493f1265f43cd251362fcd90d922e9787990327425a574f32de7b8818819ce3dcdb0f716e21cab91723e0bf4b48f9233cc22ce71b229c3e8c5196878739252da364aa94d17e4e48bac20a540d07)
(k 8 22 0x59d070cb13a196699550aaa2e4649f88b2662dc73a0e4ad531171967b8ef0cb22e24c5f865a068f86592b16e21c4f92f126256738ef0cf34c7d08c9332cea992b206554aca2e534be96112b4cc54c958c94bc4ad0314e1f8699de5cc9f8528ca93a828294731242743dd5d14e45c9592d2728f9e612b3dcdb1031031b63cc1f4ef20a2844c93a5548b882a3e31465a460f720e25c7116e324338990c906996e958ca9764f45a845c3eaa65f8a70f747c7309b31465a1e1251f4ac88cace4e49793d10347c4cb522de8f9e69e8971b2206a68658ae41459c9b11739c2dd2307336c464f716341c7792b54c465510f3314aa9611034e56d13920636c879071032d467879a3e2ec91)))))
(br 184
(br 156
(k 8 21 0x4a51f2be33c738bb0bb26656d072fa36c7792b0f330a54c9995f0fa18a45caf95d116528bf17f2d42562c9590e2ec8779b61065da1a06299e57c9793d17671871b0a45c9992b11e8184a57d58434d1726d0311734c7108f32c2a6398822d67b8389031e671881ab61a640ca108694a40ca72ae13a2b2838b728e434a995f4cc30e83ac22fa11681a7e36c45d2b4942fc8b8838c91262dc478bf1ee3cc8bada564e508690727a5648185087147ca5052a524f51743c34c3bd2b176364678db10732c9107394a14a8190f25241c7184888226c7782850f6f505)
(br 158
(k 8 25 0x12313a32ca68d92d25444894703cd5d40c9f89d23c378991231b29985296e1e6878879a624a43c4894d28e554799b6195464cf08fa0632c799675b433c5ad1f21e48c4889d14e34d051de053925294f31b633c5b4bb1ce948738f308a48c62cdb1325a4a88a74bc34c678b71963bc5d92941c57c398a915922c9f9331b224c5b8a71a62fc7385b15d3cc778b693f48cad8489361369788f9232ec5ac83a5236ce3054c48aba63ca696b40c57423d2518b3361ccb68bf2d6918d908f5ccaf9e62a697894ad241c678919a61924e8ef12943d17)
(br 151
(k 8 27 0x10d0c514a949592a6264f311e3dc5d88c9294cc55c8f9ab22e245051caae88693a23e7188f8e31b6a886992e5ac2ae47c6486316e33ca68a15748687522e25c674db1c62551b0bb4ac18f4a4f31a65a44a45d94a25c6d8699c6254294c51535642ed2b1caed85d4ca8c54642957d2d21bc7187b8e3414ac826d1945c4bb6e2ea47c6290d48c2ed5511941c81819e34d0d1c61c45f8a91b6ae8af8f745c38d5720a41c575190d32062b6ab9071c63e88193625236c7190720a48cb58bb0da51c2a8ae9221c64a4838f747c4e8a930662da92562aeca895aaa23e4b85ed8f2ae39c4b8f70bb47cad90713a4643cd294cd25)
(br 172
(k 5 22 0x266ae88731e55cb989723c40c9d28e23229ce71193dc494ef13341ccc94d21a5548b969123544718d9)
(br 166
(k 5 10 0x2ea9f9831ee36cb088f1c65bc3065cc7b98721e315a94cc4ccbb)
(br 153
(k 7 19 0x21a316829672f227448cbb18a24648d5d54ca3985161594c38e1ade7241ceae8c55f440c829c60f76a4b08713722ec83aaa1225d50d10512233c72919634498db1523144b9190ea15c38c732065285742d192829551223c848c81aca4e86587d1423148188f13a2aa4a09d414aa9512c2ca85d9191ce30e5f4f31b248ca885da1a20a7248689d43c2ed070a53dd29)
(k 8 25 0x4f21e1ee5bc2d50f256364b994a7244655116f6f4728b7b0a23234c8b8c530e5ec839512566156d4a408da0a8f89b14e36c7292523239c6988da0e9489492e2de95847d2523233cc190745d3f032d3f1b643c8394a585030e32441614fcf31b627e7390f10f1b27789f9192d632c648699de45d0511b2a6819071c94ad232526a473892ade59c3cd1b11b38c5cd0715361c2a50f15d5e448d610c936c6c89715324658c5b8c93bc40d2b0a9a52244648c537a2850507154448d6d4fc545195944fc47d5313f38c7b90755458c9596f236868c295521a494bb)))))))
(br 168
(br 140
(k 8 22 0x69ce892925e28e4cc9f88190e4bc4bcf32945a49b87723e6d49188d5bc9e8b293225e2c6236979330aa23e46ccb29595097aba32c9f9752ca4cc4cd472465644e96a20624c438e70aa2744c89b16a4b843c731b65f4da87d08e594a387989e246818cb12e0d4d307325226c798698f32d4469334342d447ccb12623c4d82e9161b44687d13225c6496e206564b78799470e65a99e1f4f34ccab9731cca385727e25c6593d26e3268396f1ee39c57d030a3a6eac899a1a6284793332a1074bcb294729433d0d27a5d825e6d8e625c8189111e43c274bb28e5649509487a2fc2dc732e640cb59611ce41cb793f27a4dc2664bcf326c778bea4620647c5748f32c4b846c7d34d05)
(k 8 27 0x26a564cb2462c6ab865a66246b789b2b6718d31923dc38caf97d28e4ccf30cf4bc6d8379760bb4bc6998f35a40c91881aca36c5aa36236314828cb12338c998819ce51c678f716f4b53704892f20e8d8c52b239c4149ea064b8829de2fe47cb490330631491a5628e2dcae91b43c2ec5951b1e64ac828ef0f347c264cf13732423e818e34d446cb510325c2ed0f27441c6dd9511eb0897857d1b0a551d1f079a3e9f8e71de256b092d26a4cc23679a463943bd3716f41c4bc7b8ef23e33c4f8e525c654779760972949b9072ae4ac23cbb1a687a520a525641d292b219e7188388924440ce5033ce32e681ada2be36d6112f4f4b78ef12b4dc47d550a541539051cf347c17e71a564dc4ad3315934c1b29aa4614a0e35fc5fd5d12e234bf16e56c38814ca52ec2349516d3641f4cf4a438c998f32462523b8cf0cf47cba98a1e6176678d346d0d))
(br 216
(br 82
(k 8 29 0x45c23c7191f22c8390f0f346c9b92f16946446d6b0879168187994e22e6998a16e3d89d1223943cc464ef3244d4879190f70e69691b20638c9e92936c13d2b61f496a522b646cc53cc4a50d26a4dc3ccef1c614e1f4db13f5bc45ce711b3dc2d62723d9193cc5393d1ee4d491a3e1c6378970db40cbf08f2366c8a997e949731ce56c2f96f2ca3649a83510611c99886a0e22e918f71b640c4350f11712941c4e90311445845cf31b28f8a10ef46c4349191b0b747c458f338cbb1291a623e4dc9188f16c298e312e40c3b8718f346c838e71de19c7b87196e22cb5045d3d24a57cb08a72fa27ab99872c64cc7b91912943c54d2d3cc43d8910f23e19cbe86f14e4e50315334c43d0716346c40c4a50f4dc40c8d8ae12943c3e9251292b22a51936c4953511926a4b48d93323e41c5d89ea064dd2305d8f32dc9191b2067181065b90338c5bd1727ccb)
(br 72
(k 8 20 0x4355913a8f8b790d48c13a8f8aa2469b89e92338c2d52b08fa1a1969592a21e3cc47d391394351710f13d47c8b9ca1791a63a9030aa12e40c6d8d31b2a98bc8d34d44d53916a33c5e49d08191e7289b89d6243944b9c696823c0ea478570b44dc7d2ceac83a9372564cc6ca1a6d45649d31a61433d7d075595250e34145d4968cf0cf5b51b1765654d1b63246997d19e2a4b69232ba33d1b25a45c838e724658cac8d321a0ea5da5e12a9e85dade1531d49ea660952ec9d0f708f0cb4cc2b8a93ccb192b236928478b54dc46c3e88f41519)
(br 62
(k 8 21 0x24621a678cca3231407cd48a721e948d903152f1de2465f9e647c3cd0d1253246c89f20e25295894864ab254c8c94d4dc13e719074d44f04fd6f13c64ad24b432420cf71c619cac96f1ce36c28a6623296896a5232a468d30e75bc8293f246364f30c918a34c6ca1e20e4f8798aca3e1e69290d21e24a6990709b27cb78ee2ba3269789f2deb483cc77129234a990f1694b44b56d4ac41c6d8d31c69a8e631248c838415295a4869192f218aac8aca5e5b43cd4d0bca0a9a88d8c936c4341c52926a4a9522c25a43cd0f2b21e69692f0cf47c21ec28698ee4b4a996953443c9692f26e434a112f5b5390879962664bca693525a36c3150739c494bf1a62744cd190cb47c34cb08a71966788f98f2d636cac90725a5e4b99c61e648c3154d46d03)
(br 42
(k 8 25 0x21e23e4bc574baa7a2325d5592f227a4649794d5b4828ef12d3269285aafa584f30b70ee3dcdb09e8faba39c5d9e64644e8bf16a3246786f1de3dc6d9355bc36d3720e1733cc7790731e61c4e91f1354fc6c92f09d58c9292d2529189f88f9694b492a5611f4ac9490518a23c8392e08fac68395d38c24a23d0723212d464738ef25641c8b0bb1bc5085d55924a8f8ac9c6232bc8838839766c88ca0a99843c49494ac248d3f1761b55352d0c9a321bd2f26632a2ec99937192ae88c8bb5e450a3629a22eac88ba4a4cc6d93725243d39)
(k 8 27 0xb794d2ca22e9e97d0e343434c95aa61c654d6b1b610327a47cb7aea575190dcaba918b2ac212d16a27e8696f3cc6488fa461ee9990706a4dc9e939029cf340c40d172464bc5ed0d10d34c1c4e32fe21a45d37494979374944948f2065849f93327a22e9189c8bb47c13a9290d2661c4979371a63249fb525e4b694d1140592d53931427aa98bb14e3dc5a97d2c238c9b90721a4cd650c9a5a4cc9c923176cd85d88fa4a38c4cc4655321a4fcb08711c6364f30bb41c1bc9f05753d3cc5da2e24a10d1d4bb12629c0de389c60ea4b89f26e3252d12f21a3bc818792c24dc4b96524a5a8352b48d326626ebe8db495390644fca993727a27ab289697933a5848c896aea5344f51f0b49c88d43c26c57d172465e4a693718a43c969caac8b091910325a594b795d2465aa36071b2a4348ca5a36c951691635e46491b2c2828739072464dc4dcc92c223e5a85aa1e9a929)))))
(br 82
(k 8 24 0x13f26e27e19f4fcaf93746c48d332ce61c594a39374652507a2324b891a6a0e634d0f0494d914cdb89507a46487a0a029a4a9b95b27e4cc8c8e521eae8378a12ec11e9a9371c66e4af8f322e46cae8ef66456c7bad243c7b91712a56c7989f32c6985b88e0fa8c84915d2d26283ccc53bc1cd070494cb1f4629521423cc2a51b08e3bcd91ca1b241c9b91e1de4b85b8f717e37a838e538c59cbb4a455ca389faba45caf9bd21e0fe4d44588b8a651c5d8952b69489f9ce5648c8cab328689985b9ee51c4150f10529c2ed0701ea5243cc393332c34d370f323c4943cccb12539ce310f36d39)
(br 62
(k 8 21 0x5946da4a4149a92b23224a6283141f13e94892891aba6c81aada2aeac87b8e76f436c7b8ee29a32a8c935332a98cf05bd2513c69ad21255744f8b70e339c959071ee2324ad472b226acc94d21e1589486ca4a24a36486ab65644cdbd1251fc4159d0534d41e43d12a27e4d4628d966433c648752565746553f12a415191370f7495691cc2ce3529989fb7a929592ba4d4878879b618d4951913553436c879331b24341c85d24651c43d852aa6f49a92a5489a83c95f2464dd252f2634b694d2d2232a399940c4d495879a5251c9b95d099b1a8689ab324146f48391767440d6d13756539)
(k 8 22 0x13512627c6d8cf1e6314ae8ef20a41d9522e46c0aa8ca6e51c718508a3865942b685756d31425d0f0b698a23836d3f6f42dd670952a45d849a664d5290d318a4dc28ec68451ca2ec6d90f37a5495718948c248e31b23bca69995643dc83aaa0d94d4ea9bd2c6634ae91b2564a4a3a1a1036a417ead96f18d4cc56555142ca86ca6a1b2918ada2e1263244f9691b6754818d91529b94721a575250659ad41c4a93f2d65bcad98d33a4d48796d10d4a539)))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x50004140000000000000000000000000, 0xa1118000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x1001050084000000000000000000000000000, 0x1000100a1118940000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x1000050004000000000000000000000000000, 0x1000110a1118940000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x50004000010000000000000000000000, 0x1010100a1118140000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, true), (104, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H3.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 9 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H4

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
    ClosedState 0 238 (0x10050004040000000000000000000000000, 0xa1118100000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050005000000000000000000000000000, 0x100a1118140000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050084002010000000000000000000000, 0x100a1119140100000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000001000000000000000000000, 0x100a1119140110000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000000100000000000000000000, 0x100a1119140111000000000000000000000) ∧
    ClosedState 0 238 (0x1000050004800000000000000000000000000, 0x1000100a1118140000000000000000000000000) ∧
    ClosedState 0 238 (0x1001050004000000000000000000000000000, 0x1000100a1198940000000000000000000000000) ∧
    ClosedState 0 238 (0x10000000050004000000100000000000000000000, 0x1010100a1118140010000000000000000000000) ∧
    ClosedState 0 238 (0x10000000004020050004000000100000000000000000000, 0x101010100a1118140010000000000000000000000) :=
  ⟨(br 98
(br 108
(br 172
(k 7 20 0x1c49e93709e8e2d496113d5e435d3106b8e2288b088108f9763896511748c26c51137504e70738e29c83491f2bc1dcd708f53c329650ea1f4408e22dc5989f14a26c4c5610710951a4a78cb13e2943e8b31469b9e60e74e485a1a23e0e273aa212a4c575)
(br 82
(br 158
(k 8 23 0x999371844189f1333cca893b2564e4109990329375e46910248c24650497917105c10812822cc1114309f916204c492f14e2bc4b8871ce9b8c31642643cc5926e1a43084cbb223ca191747c22e8991f09922e52c91a06638798c488242447a1e12323e2c83d15610431c228624ec249092da5040b4992725c42649511e5e5910a724631cbc9092821ae99ac2061694229c90922bc9f90908215431c4c98b196254b08f3092ba86ba864e4c899931a24d31)
(k 8 25 0x6d547674a081132a204c69912ea2464cd5308f614a78c8a8605793f105c130a4249994f54444c41af21e6b08958f346c114490d70ba988b09271533cc408b304a32c9b96522e1cea185930a30849c8da622cca88af0b227c3193b27245c6591330c44c3295114e5d4988772c246c598a89966389b8d727e4bc6189faea2647985930a27ea1a162362c25bcf3216644ce9952d2594a998510216495a1e0293621243b89932214e989a90d226287ada5a43cc6113953c54d0b47c1715bc63aea46c209512be4dcd299533a614c88638b20b2b289f13743c939170d25a503))
(br 76
(k 8 33 0x4a83392b2ea54c9e895aa21565ad1f3cc2dd0b05a26e9e98526e44c9589b13e24ca79ae4ec85947296458490570e63f8858b74344ac9ea5e13e2724f48b0e21ed1710e0e21dc9702696e25c399572964ec3893d23c918478b730c26e9591f53481827e5587b29e1bca695710e26c4f9ae1245b91f29625c9191721623cbf0bf0752824dc5f9512721748b84520653c9d93d10a6b98e0f32a65ba1e06b0f62acad92b27e30c478bf40ca70a89e626ea094f3521d48b94d17e29d1b07315b23e8d88f21a03b8fe16c4590a1363983b8d20b41e95617422c958ea2368785584c4831dca708b12b46cbd9510ab26c29cc321a53c8787f2543cc53a462c64ac6b94f2a622c9b95140c0c42e89f90d2a21745127c30c9710331c2dca792314e35c40c9f2fc5b4959652721cc9e86b29a389ce0ea1c4a0820ada30cc299127a6a41348315140c26cc728e43c1c49e82253c26e6ba9a27c81)
(br 156
(k 5 13 0xa697d0ab23d4d35c951c49e8651851850fa389415941a4491371642e82d0ea1ce5b42ea1a06944cc7)
(br 66
(k 8 34 0xfe95895a7a6e4328618926c4d08a6b32624c0895ad2504e0810561092b28f305214f11eb0969382c289eaf21a92ad7d32229e4f53106917435c5b9460e723c7514d26c0fe194b88c20ca738559ae70449873082644638a225c1aea685d0ea124818c712a25c738b2161534c89792d2594cc8730a64243e9410ee26c479311615f49f05b89e9ceb0820b221ce4f8593624085ac9991f0e614449a9a4f46451711721c39c8121e48c1ccc70fa424a78e20c343c5189311625c5d90913e59873a1a1562042045125e27c14c848b22cc818a098e29c1649d91330c0553d08158551)
(k 8 28 0x810710ab23649c9bac25c4d89910ab5e48fa9a0929884088ad493d08a53c9391f04243c8987d0e7204988a31852c28d88f07a1b42490b30c27a3491f2464bc8996113d20498aea434262618695f4262654c49692ac538c30e41d440a8208f1e65843788b22e28c8990b0751415843491730a23cca9ae2c29e8a721a48c35ccb2ac8785057d29a6184790217e5987388a308a688fa36124b49750735f49b87510227c590958e220489aa208d8959563493111e4dc1048153486860d3114e44c8b92f5f40282bce71862cc5389f0421045d9892d21c89e87a0e2a886d2821d493))))))
(br 92
(br 79
(br 158
(k 6 24 0xa6a6645c8586f03db2a6b93f39a064148a696e1b433833818b32b2899204544510b72c44cc1522d5121e40ccc899052408a322e1b4534210811445343915e0aa054b12e27980caa4902348a70924241283d)
(br 140
(k 5 17 0x9b93258d0322e0541c90d32a1543286909913628ca58c75345d9612b229aa386d)
(br 76
(k 6 16 0x2621e628c5247d58c3387339ca390b19e2043490f29ea68539361465b88598e292459333cc3cd0303a4ec4085d25e0fa9183e8ee26ca68e718d31d510d72928482986929a26cb5)
(br 54
(k 5 29 0xf3544298391020bc738872263e8290de5e453917092425651362ecd29c52ea43c858c721a4c49097d)
(k 8 30 0x7cd71872c45588f93314f35cbc92f5440a26b84212b3cc390af39c0623cc9787b15622db15246154d26e44c59a6648c9793f24e19e4b8a8b321fc5d8c72066744ac9392f28e42ccc85d322b685a84d434654e731211f2a225699b620542697d21a1654912b0ab35c9386ba1616491aca40805335d510a310623c298bb3cd3316a33c30a1dd4d6644d83e88ba920408a6a88af16a99a9e16a638a706459433c2dc2be4dc7d0ee23cb785b3cc1a90f0aa1cc14cb50c444cbb5344ad0303131c534e71a435c738579e640c4903ea6629ea889b15658cb78b50922cc539472464ec9390f17631c6790b292b0847c7d0a626c2cc544f353497949564604063a9ad88e72c21893f204bc9c933210b20648c898bb256664634e7204b50f31245acd721a0f6b68a694e2c5310c5a661fc578a717345c7394b24628c5989b2f214d2056126e40ca88bb1622d4534cf4844c509)))))
(br 88
(k 7 27 0x5b8770e222c39c8f0921ec2e93d1367987990240cb589988f33c3686f1332ac4b859146232538b30cf1026984d86794e3385b87d19e23273a2e1171a633c4d8970fea68492ea53c3693d43c21e6990313112e23ca195121a44c8f99e2dc174f30b1aa28c8a887a23e518738819e628c6992759421d3d15619e3884d04d22c99)
(br 132
(k 7 22 0x2c65d50f22625c5794322e4f4d31662fa3286d06988a3e867ac221e959651172aca88428970ba9651c43e85926425c6d0ab23c3f89595e29c9396122e524594a19530854f48b8af26e29ca489ba1e584d31510fa4c4b696528e1743b9272c2524439466b833c992d435c9e98e2925d921)
(br 76
(br 12
(k 7 24 0x2055120645c859c96345590f5246788136a236c29952fa5e4028010225d42888faa2d88256a896d21e3cd8d29253ce71a6714226d498d0d728c33d2723e45c5588596e0c673a9a0222486458d05a144388054f439c4f50321635c5198e1756642ac4baa22d47983e8b71a6518638924f43d)
(br 152
(k 7 21 0x2da3189b2924f44287738a46c931149b43d4d10f2161c5a527e0ee26c670852dc33d0303e8e6738859460a734c1dcd72462ac5b8815b41c48b1c5102638e29e619e268b6a1a0717153d05d5244f45e56d1561e829c5189b17426ce707319c5582d1162d4638b75d431)
(br 140
(k 5 15 0x5248fa2647cba8d35443491713343c6784b98e51cc8840c694f4e488191327a24981)
(k 8 22 0x1ce31d2326e10a665171232049d84088b1e64fd1f25e1a695848d7151c4b844d1f2564ec978ce3624acb9947342144028972e21681881a26e4cc8f859094e497511711723e10f5c52b35ca58458d30ce6788b98d4dc35d270d325644d1b11f31c236959cea684d047ccf0c4959c91ce16c4385116e28c4b8590f41a6d88539ae3626788711e2d43f88b12e2dc8691f1630e74ac9e93b2ac5189596d276204a78530314f42149b12b34c0c45d1465f4f313d31ca3a9208140c5581e99e1362887109a1f42e86348129e26c57d1b24632a559733cc44cd30a79e62e28985ba4633c638b8a5e2d44ac5d00a47c408dab1abe82ea8e0b25c54d06b81ea9e5acf30fe16e2566ba2625c1644b9ce20440c5d11f0f344c8d96b0ba4289b9361e69182e8cf29c44c8198e18e5a8b59a6b281c5131e61748f8959ce06235c8117d21ca693d5d551))))
(br 56
(k 6 14 0x8da6e5792643c858bb1a631c4b92107d39c5442566647d534e697d05a2264acb090b1ce1ce9e8cf6541f48708123cab1711029883787d1243cca3)
(br 52
(k 7 24 0x8b3321dc228b52da204be8b70ab11e47c8b35c44ccf0ee5248785ec8b0ee7985918e1262acb697926e49c6387739c40a9a5d43682157126e2044f49591f08544ccc8359735c5b109eae24ac8f85d18e2050b594248620314ac5b94f2865c41e923232b09593920698f32261943b9430fa42c93296256236899561130c48f07d47c24a9ac0887)
(br 40
(k 6 19 0x5a8f31564ad8d17639c6b8830de53c0a33cc6787995634d5106447728c39926799170fe1e6738b509334c39c5d0f6a6879ab2164408fa0fa36849)
(br 44
(k 4 5 0x1ae40c6988b08712e678f3)
(br 54
(k 5 23 0x645992426253d15e28c539790815248c8a48fa10ab897d0ba2424381100a4c4ac9812a20f40f449)
(br 32
(k 7 27 0x9b45cf31ae4fc2387f22c3028b8732dc638e7204029710421161684f59925c2ac5d87f18e35c7383912e3783507a27626827a26da917625c268d72054f15117435c5cd172e25b4b58bb1ce31c1a83d28e0b42694f0ba2dc4da4208b14d08a90989204e682eac25c4a883d1940e4af14e0de0af3cc698a721640c5d92b1ce498ab0e74844d9192d451849)
(br 64
(k 8 27 0x1a90850f47c3cd3760453d4725623ea4a9a30204267ada1374c561032594085032b226e9e83cd4d72443816e189e6cc87f0834841f44d88311e738798212ec13640ccf31c39c9090b25c3cc8992b12e2acd32a216e0d33cc4592f22640c0c9214cca396b0fe22e3388308b33c4ac970cf17439cbb117062878958a892e5a8c70f305b0e61fc9095111e22c898f3206678d315625cb363409f92745c5d9490653cc6450b2c24ac8b10e0642261893126e50c738292ca1f40d91e1164b899aa20fc126188e6558450ba53cd7)
(k 8 27 0x3135ca328e43c3da66044a781cc9329c12cb50b619c18ccf01889591924c2487229c2d86721e5780c4931a60a4378cf0ce1ec4f05b8cf23cb301bd9916628c2d84b0ce18921174114830fe25c09995634c8184f35c798bb040c3124c5d9661c835802166484299460679661c8b729c11945c7393718e33c93a9a4c42cd4f0a32dc4181514e585990af19e232558a314e2dc8f06b9170e4859031a631c738b529e33c770210a4850b76044d89e90e5444582d))))))))))))
(br 88
(br 121
(br 152
(k 7 18 0x19e4c91f27a4c8ce19e998a50338cf39c4d94d20443867a8627a5185349c9ce33cb093e13214661a1e2da204b70670ea27a4ca9e0920e261ab22d6174c092608a1244f95e136184498da27227253c61851ab66054d06142c605331397547d)
(k 8 22 0x13d2fa27a27aa8a66434b68a6a2651c5989b24e2665f4a7a5623e5b4c29915a44ac93a9616e2b273927099a7a53c8f48c51c9e96726658c8d94f2b62564989eab228c4786d166b08819272665354311f4ec48c07a8d87f226294ac88bb0e5b88d95616e5bd2b0a349c45d1f1892cc69a6e2765348d96909ea9e8fa1e256595274dd2b2762f2899690fe5448fa9a1375e49589256462d9114a22e2053d07d0e445c590550b2be89b9b10b23688fa1a07d5cc9927c21a7387390d47c1f4be95e30a9e8b789e8e24781c41c48b29e2d44d89f39d3713743c294b713707149c898b754d3913310346cb494d0fe26e4d8a6a4e11e1dc7110d2bc5356113328c2bc51ab24f4cf))
(br 115
(br 83
(k 6 21 0x26e33c5a93107d2bc3689592e4fca1a360ee528a3a9e4f446d6f08d9064789f11b43448d3913945c26c58cc343c27c418cb2ac1f559)
(k 8 28 0x6732c4e443ccb13c23d1921a126196279b60931322944f58c11e278d623e3b86d93615632d4b10f0c32c24fc3592711e32c4f1368d8998db4dc32c4e48789e25c4c9272322724db1a29646ca195122ebf86d92327c2ac9b98340c22e8196b24611e6191f09946c46ccb5b432c8687519e4fc13d1b14326caf89f20613657a8e21e1c440d370b2204528ab12e2a25342993f21e294999392324f49f06723643c61a3e06836c8f19e286618ab2364dc20aae07104b10e5590f20657c6d92f1962045780e936d18970871324f84096a05d0e24ca722be528558919b632c458ea1654e47d13945c1568f89b15e40c030ab4ccad96128e24c38b46164a984f83a49c2494f0fe25c2b857a6e1d54d13f16115e5352713146ca893d24627a8788da2e35822cab2a625c5352714f4cc5a861a3651c9ba42958358318ab24ca389f16e21e658339750972048d86123c39))
(br 109
(k 7 23 0xb711e9990b2964ec33c4cc8f56cce95343ca190d1562568d887a5e27a9183a94d08f4f44b9690da4bc9392346433d21033a6e26c4591b156484b394310681833c9f56446c4795927a13e8194e25658d51045a6e26e6784ad4d49c4988f44c4cc6184915622cac9212a2106b18e226e2ac9587712622c5b99124630c5393111e54d39)
(k 8 29 0x53820c4087f1165bd312421568188693d24226450cab27c43d3709b46c2ad5108d87d43d190a344c29c8f14329e4f44d9372262054708b1568b99e22e4b843c4189f40caf10b26645ca588b15e46cb4899ab227a9093b0af44c51d6d0f624c419632a221ccb0cb4ac4f49b856c999792864fca389f4c442c9d9472564bc9f9632669b853aea614b496527a879211375444cc40a262da46c9192f2664fcaf9572b22cc4591914b44ca188125621cb1a2e9b93e8b98b27e18c818a32ae32c2f88b1661ac3b84594e1c4498872c25f48d90b2ac45c6792b25c23687aa6226869a621e27a5343fac651c9096f2a623c5791b11b4648995122e53c95a3e28e19e204918a512645ca988f18649c4ca1e5b84cc25d170e62d44c89311648c0225593727c439a61dc538b724e47ca786d11e54d39))))
(br 64
(br 90
(br 198
(k 7 27 0x4187f15627d491264eccc8cf322624c096911e31c156a493b47c208678b994722e2ec4fa3e262a996f18ea68a4a1a11b39c638cf21a17c478f3106a088f898a56b388693b544ac84f899966594a38415841b642c8191718ea693f30a49cb195933a434b29690db5041dc8196118e51cb4a925440ce3b9ce2567984f93122c55d1f07d23d370b192b2aca399611f25e49ca88a62cd1311f25639c2f88f166262659592c26c414d812a244c97)
(br 59
(k 6 16 0x584e719645c858ab16633c6389886723c39d1f08f93223c679472662544ba3621a6989990317d4c4a794d4fc23eccab248442c544db2b640c2990d11e13e698851962ca5589910b47c75)
(br 212
(k 7 29 0x27c617149528e31c168453921553105d0745356133a25c49991047c3111e48c4b99d6c4650fa10429e46c8592b23e4fd311ce5ccce917246cc9950738ab4ad650956241ce30a1a12b14d5d46994712e2641487d082878f32162ac43d912ca6748691760439c5251f11e25c208cf1a631c85ad226233c33cb0a4e31c8b898a9a1cea4a8229e262a692b21a8988f9810a79ce959993126449190d61447c91927266435591031b64ad21)
(br 194
(k 4 11 0x4cca6895ac26e4d889f21e23ec889bb1220c90959)
(br 202
(k 5 11 0xc88a6585735345052b38254421eb098913e5046c591084148ada1a56464521)
(k 8 28 0x5d54f236724d89993b27044dc9991b27e184d8ae65454d28e0a447d491611ce6045b9b53325452b3122a2be9ad06c549322254be92b082baa1a29242d410e4a92ea818e45c818f318143d4d2de435913b25f4c494725e4dc1492b7145855901d54f2c2c89a528e4ad2106396115654c43d375348596328e46c8984109e679411d446d1f25621e658b719136273867865524e69bd2b262418ec091f1cebe823c4b87f0d6194b193f5d4b097d0643624a91f18e33ca390f0ca6e4c494934a12aa689918416ebe91343443cd308592b26e4cc69a9a0e75857d27e644c490d6d5311611610a0b225bcad91f11f39c5849daa23a88fafaba83aab2754d280d02a12e4a92108a1f4e2b3a12b2cc4188f09272446d4f35a5f453d890a6184b48a4a3e33aec94d332604da820a821814aca8ac214f535911495644cc2094744c14f47c998492b22ed9171565))))))
(br 82
(br 158
(k 8 19 0x1333cc6652b01b1ae8b8cb2465583cce71234cc5b93b5841fd0f10f19c35d1310f0ce858738d740c266b086b8fe1cc619a61515843493e0c339c8b90f25c32c898b3027cd75acf32161c48190f10f53c21e4cc9fa9256490a2e9b8308ad9162c8564f313f48c9d94313b0552ed1713127e8982dc7f52c1ec658ab40c39c1143a9164788b82a9964b8a1a1622e4cc4792325e1648190b34c58c9f8cca2e87aa612135c9d8990fe52c3992f1760d29185da1e13745d0316642cc7)
(br 194
(k 6 19 0x30ce73cd512ca45d2b2761ce9b891ab2236658b2a1e31c545211a612745c524f321e6b873a1a44c858b991b2a634c91873a6e44c0ed0d2be6449090b09743d3307171412b46d1f2ae51c859131e631cc0999246435a9)
(br 139
(k 7 23 0x81aca2ec8d8d31842a85913e3621ce2c653c9f97535d4913e45845802030936196438995244f83211e43469b92664e080c8820fe38895b0210d35c7394923e27655b220fe1d4e885912440cc898123e638a092e56447d21)
(k 8 25 0x434919ce1644b8b718e46c27d27352b293b08b1324cca189b29e30cc4a261ae85889b220e7545591814c4d284ac81855a3e27c5d8871664dc4accb5946392f2625649da9235e8782dc8f81e1810c26c45055f23e9896909923634e8f895ad215661847a06a48a7aa22de439ce08b35cb7a260c21aea0a16262acaea2ca5d4b783b2b221e8590324646c439a624e4cc4ac5b97336a23d1f26e2ea2d6b095f29e1cc9b91f1336d53113e166879c5286798a1879aa26c4b79b521a0e289839d2b47c4f86bb5231c5ccd31c1164c89032b243d9524211f48c47d6b25e55c938b70e757c598631564ec8988594114144cd712b52425649c8b3cc39c478f346c504d30458c753d03093a362b2989412ca32c8990b20648c9d8631a6618184d71e632ca591b13147c30c6b93e1ae6391314f40c69ade13b30d0f06716e5bc4393b25e4dc5254f0de23c4b8c715644c8587391b216a083f92a034504d32656d))))
(br 76
(br 79
(k 6 14 0x7d1ac4d2d2004d30525b4b48920442dc0d07d164165510ab31a5442c90f11e6182ca7a0731165b88311e16e4d99518d1f4d482a092092a496d18e4349e8ea16e4a85d)
(br 212
(k 7 22 0x1ce0823f88b0e233cab1652da3991724e5588b0cf30c3cd4f0b744d1b08ba56b788f90e156858dda1e2624b8559175345250315b51c0bc559030ce478478cf4f436cc71a60a0a4e3cc22d330c209a5054914d26c1853d08b45cab10d53cd7)
(k 8 31 0xe70418530823986d86712b30c511ae4bc8784729e42846c415043782c9064c4770c30d71449b1412ac3cc6791345cb70450f3034870f340c22e4cc2d87f2dc9314120643c5941fcb75244193104f0c4229951342ac8f08f0ab0de164419850fe44c8f88f12b30c8b96e0b29e94f01a4583087f0db19c4585a1912a2c68f301a4c47d0d71e66988792b08234c3b8859ae0341692e0fe4a85d1510d706b214e719e0d7644d30495240446110622c4789592e3a81ccd712e39c7115b2661fc2626b92b114a396723e5948b8b9b0a674ba89bada11b1cc7d09ba62268a0a1a0e69e889839d414c49b8c8906082ce8a0afa11e79830a1a216c296d1414f439cc303a8699ae1f59145c134958f301a30c7112a558c88b20eab494f7141aec69170b2174c7)))
(br 73
(k 7 26 0x23c6b8cb27e34c6388328e53c45d0f1171e635c4194733c2cc3292e23ce72da754b28db2c21dca784b99e32c2ac9b21634c6397510651d4108527c19e13c9785f11e2544d89f2c24287f21e1cc4b8c719639c2996e5a416e428d8a1e34c9f8e728e20cc30d70850d72ac5989f2928b85b98634c4188b12e5d84505d8b61ccb495113e0687d)
(br 74
(k 8 20 0x4f8512ec61afa4f4bb45c58c5b2ac2ac6f08a2c63a8a08e61f42ecb094927a654909a54cc19c428735448784f8fe1762c855861819ce708a8faa245c8792e0e6878db19c909510fa48c27d130db32c41897256282858bb06740c214c32cc262d48ab186cc81865b9b63cc9090305933c3b88f0ab39c39c67a821568688b86719e0ce4298503b44ca487d6a433c7310f0e725c7546c11e39c610821246785911727c5b8a49510de5057d1860341842105505539c678670de35c154ab0522cc970ab0fe0eaea0e625c3386f21e0970842ad6927c43c5908a0423e8308ea2421851709f1fd3f)
(k 8 21 0x33c1ce4fcc31b633c43cb710f13c4590322d0b3cca98512864bc3f8c712e2c6878732a240c6985335c54c7526c2c86f09e9665047391f0b343430cb71494dc1bd3f13721644c9e9910bb4c4b09432064589ba2e242544590bb22e6393e14911679850c47a26614a48999e642c399ae1aeb089391f26e42c770d721cb58b3079a664d822cd70e725d2b08f0650650a48b0f621c3f8730ce1d449c770420e64d8b327c1667989e9a92fa614299490ea1ac44c8f0ee1ccd712331cb08cf206378328d70d71c41acbb13625c5249f1494ad1709f0ee26c6983891e25c58ccf30cab))))))
(br 85
(br 121
(k 7 27 0x2dd312da26c148d729644cb78e649c9991f35c3e96d2de48c8994b24e5448d94612a214a88d62662d88da2e136378939310495f42682522e4f85191b2d454d03075098a3e4286f0854f447c6905f1c44f82922c1c427c4f56547cc312b11f256738b71fc1ce1ac9f2161bc2be989ae5448b9132daa18459730ee2d48f06f16d1ae4f88f34c4c442d9124630c5251b22e544a191f2fc2569b92722646cdb)
(br 107
(k 8 34 0x398ce17e4589f8b1aa219ccf8b2a720a49b88f08b1c49384198e0ce22cbf44c4fc27d331361dc53927232524a18db4ac0fa8992b25c19c858a31acab93303a5a4b298f2f65bc9b96325e254519272b654cb6863286b993b01a1165f93f09e5248c87725629d1f099aea5b4b493f2ca07a4b8a30a349c2483f0a21a44f4850fa5449c97d2928485f52f12b27a5249f11e464a989b0d61dcd309c88b0d654cd32865b422d0906b49c63a2e24e19ca889391645ce7)
(k 8 28 0x49c8d90616c3889711e634999370ee23609e8f95b12e22c9b93d39c4fc49c07d1f14e07e4d8b1b025b41cc9f0fe24e4cc98b1624eab8c5a7a7383fa2627e848a34acb8897889a4e4cc5187711625c8f91b33c27d3b0b7a4e5aca59532e26049d91325e31c8c9310cc8621c439c612269e84fa6618ea8895a368180cf1acdb49c3994b10d47c5185b92e29c44cb998e4ec3ea7222640c5b92748c1ac73881a4e4ec8492316e46d1703f93d534a8a7e1ce2794b2ae9595b11f59c49d6f2e24ec91873a2e50c1e82f0be2866791315127c478a312e61849d2b0c213e81895ae2424bf12f29618eaf90d29a56c459570c747ca9867a6e19e47c86a4e2dc4b91b42c44c4d889a6e26e81898986226a19231161c44b86b11e26e6d95b25646cd3)))
(br 99
(k 7 23 0x428672d65389ba620ceab9272961361c48692342c9f853d4746c1368194124e21c9194a0863f91f12e15151c939632124fc4f91f28c14e818a32166785289b44c44cbf1130e220c8b92323e46c8b07b10f294e710b2dc44d3915107e5943f9430ee23c988a709bac627a97a062de9385a92e16a7383a84d12e1642f8a742c232339ae28251887a361c4db)
(br 134
(k 8 26 0x266a0a264c49d96d16a4bc3084c5130c24bd5710b33c33d6314e27e61885a4e52c36c93a3616e91841895aa24c46b89f0fe186939ce2368f859473a8247d69147124226459632a252c9f9b50e747c43a722821b61ce98a368c8a385448330c6b94b27227c9d933146a4844d2b45c30c39d2b23e29e678a79132662568d96d05f52c524a32625b8164b727252c9996311f39d170b70cf46c9896f11e6d84c4b716a4f8c8851a36124478872865dcab94f2fc0b74dd2b22e27c6191f11e1842569f9ce16e5a8db19e27e26cbf1fcf3)
(br 141
(k 8 37 0x14a40c5b97f12e0b720ca183d4c4e70a549c19d6f2965044393b2461ac3d88f9260bcb98750e726caf93709b4bc518959310b749cdb0db53c20c5f16a0b54ac5197e16e4786da260ea8b85199e17e4acd314742c25669829d3110e6789713330c39d6528e47c34cbf0cf42c33c5196e0511ce988c317e1c4b28ad9a6bc810e519a618c6189511e0ee73ada12b07a5d44796d2dcdb0b753c534698b71492f6678959b66051911918652a1e22647c5949591f0be8a219d3112b544899572dc698989912fc2dd1711f43c16ea09492562fc48d6f22647c525650a32f2a89995b4f3)
(br 155
(k 8 25 0x12323245ca696a39c8f07996a678529ae11e3484f90a17c3e87108f2544b8698d717e4990b1461641fc9888f17e4649792308f44c4fce724e2548b83f10b1e62542691717e39c9f03b8e64989f89b1243cd0f10f51c4b96e01655b34cc7a1e25e818a316e47c939231ce45c5f94e42cd74ec8b87f11e1ecd327e52c93827cd340ca984e50f22e4243385f1365a91f05f93e798930b50ce35c424a725451c4b92f23ea88819160ce51c49c9894643c8c92f23e1e63990912e5b83885b8b29185188b11e1fc1f87b1360f66794712e1466990344c22c34ca329424e9f9ce2b86783e83b09216c2184793143c3392f24622c858972dc9390307339cc38679a629cdb)
(k 7 26 0x27e4aca793f24e21ca193b0f616c2589b22e618a793b13649c8b9732c611616e52c8196d1cd313cc13630cb744c47c45a16a9885a12099a56544458a9a6248c1fd131334bc43d0b2dca189320649cdb0f318616e8790b206518a98959b635c970b519c10f1ad3f0ce0d6459092fc2d4cf04594a1643b90b08f26c679171466985b83a8ce2fc0c8871b61a42693e2b653c8f8e70f636ca7))))))))))
(br 154
(br 137
(br 107
(k 8 27 0x1a747ca389dad257c9b95125e33c9c96b022d1f5749c95106c8f69795e2c65184ca0648436c54cb59371eca691f2c29381fc93b0640c638a32a233c611271bc1ecbb0ab12a324b585295a2cc2acbb19e2e49108b2ba61cbb9671264f49d9432de2eca392f26e19ca892142c17e6784fcbf24e1b42c8b921a489912c23e815b5bc6d88318ebc8b91792fc569321b23f84dccf1663e8b9a8e1725346386742c47cbb13c47c678720ab2c29395f2a624ea387d0bb2065f85750b2ca51cc591624ca18aea5e4e466c65a7e1394bd5b2a21c1544a3903196644b288b30e54d3d0a9af290a8210b2645d99513e4eca692f1264f451d5117240d2b0bb1222e49b9a629a0cb2ca558b94f4d08afb4e2dcd493915f434c08771662bc0eea89672b6254a1afa30a24ebe95a3065cd9114758457c5596f4ac2ac978810774344c89115f2c2298b316149c585672562b4c89b12864f5410b734d33)
(br 121
(k 8 21 0x9392a30c4c9b250cc31b622c3e8b953c3646b02d4b742c4089a27e2ac3988121a5bc1c8c21b23a89f24e5850b23650ca68390ea5bca394b4dc4dca592626e489512b64f459d2102fc9f0bf2ccb512753c24cb495e3425cc5691b60c4c84c96e1329e85a89909e2043b8911842bc8b14709f49c5b8812366181c861b065a4d79371225ccd947c1326c8f613d48411e5688149c4f56316124e5d8908e62c29884f5372a2a08518bb434578254bf04a96e2ec488ee2cc2d4a09912b42cd6b05793219db309526c16a5f92e0b54dc5314730c5cc2b56113693a3615d544b594b1760e45a8ae9024f4488352e417647864527204b19392962e4ad93d2a21cc868a095ea799e26e19c5c95b2f64e4a896f2362bd2b)
(br 129
(k 7 20 0xa88b34bc5f94f364a588f27e32c9d95f1b634c1b229ea895a28c558bf07d2a25c80e54715a134398ab1021726396a0ee28e93aca1226499e1275dc2ed472a236d5b15b28e28e6393111e57823d6111a46c4c8a31362cc4589304899e618ab2a636c6596209915a5fc308b931ca89911864fc5794b0cf484af8bf1169e82c2a399e50c3999b1b632c648ab4cc49d2b0ab19236d37)
(br 109
(k 7 24 0x4cc5b91b4bc4194d276588ad19209942d2706b31c61c4795d2b64ccaf9732723a8950af24c5d891262b79611a6644c38732d2504908b98d327e58490ac6272998a7a1a156378b1abe272488a1a362d6262a084a93e9b83b88da6e3e84d886a7258456cad49c272499650ce56cb0b5216a1bcbb0d293223c4dc9118425c3b86728231c8d83ea5e26650461324cf)
(k 8 27 0x14125e2c24bd4746c9925e25e4f8ee26e4a86992265ccf08589916e679370cf5045a9362824dcaf869a8e54c3088f4f428cad12f1370b951c4a8519222b45b84f8ce67869a866a53f0bf9766c8a08992d25cc5c8bb2969384bcaf9a659828c9931c2cc3d8bb53c16eb18c71468f85b87566c26ea795b07d504bf8c73245cd3913708f0c62cc2ec9f146254cf0e62ac4dc6929e66c9c87109927a53cb91b22b46492723e31cbf09f22c1622ecd317e46c348a512a2ac5699b27254c6c8c916e53c8f8c730c4982fc63886a8e27e9ba164cc9c9962164bc8d94b1264cca78c324e3652b)))))
(br 121
(br 147
(k 8 26 0x30a364bc94d12a8f8299b2558b998523c3646115f23e39c752ac738d72761ecd494b28236d9708f94d5e43c8af2cc3651b0a5af2678a68cf2e44d80b715ca5af258cb7a6e26c5c8c31b64e54f0be979364de85993e53c3e84f8fe33c0aea788b392694de8cf0fa47d3711b5d45c9894c453c8113132e11e2f29b8b953c5757314f61457d6f0c35a49cb6a13130a46c574ad47c2d4b92ca5d847cb2aa62d4d493b28252c47c6717633c5c96f6840ee8f8558fe1ec1c9671661e4b789b15a50433d1b1762059113928222c2d59110246c9b8b94ac4dcbc8af2de2ca958a512b30c408b91765745aac20b558447d1b04d2e40ee4ad1f1b252d652dea385d5531766a4bf8b1a9a1e4ae93b28e52c4d94f172204a09614cc2c64c4598830eec397515e584a9859a36204558c33424ac9983f899a9e2b49588147d49)
(br 95
(k 7 28 0x8689ba3e53caba622dc30cad04a236c096128e5bc9e87f16a678ab1312e423d03029a8da3e4dca59612ae5049ea6249846c9b89ba822ea4ca6250c2ea53d31434b08790b94f4c596942c4fc4d05189747c819ae23e958868735941c4bb05d9751964ad1f1992bcb387b3064f4af9412c24dca5957206a885d90d27e33c3993728264921)
(br 152
(k 8 25 0xae94f1362bcb093d0cf40d3f17d30eb18d30af2ecb385da82286a393b11f68458d5f13f4dc57cd0aae216a592b09930e504505372ae2cc958bb46c4fc54ce719e40c33d431431ec6c55f1a623e53ca1aae1729d94b1571ce8d92b0752c69b9162a6534a393b2be4dcae9b128626e8194b16b4ac6784c8e746c1562cc1a9225844686b8a31845784696ea09b20bb39c5789513e2b43e89908133ca19861a653cb08b30b31f45b8950c223c3f8d91614dc584bb34215a46c6791f30d0f)
(k 8 25 0x1332162669d90f1b2604a48cb0b18b70e634c2e49912e6790f2de4fc3f89f19623c9e8d74dc5d94f0cf29e2be5f4738a7a1a2ac9b8672720f287867a361ae9092221e2a2b78b766442c3fb060b95bc5d87711654c9996915646caf052a1a35c578ad1724f422ce723643cb49371569f835c7394715a59c4f27a15a9b824cd71ce55830c790e61c849827a9e1ac9990b04f264a48b52e42344597635e14646d9920413d08d831866c84ccd7146266658c929e1f4598c30e70fe51cb38872d48785699e09a5c922b1aa254cb394d2723827350d2926045955f1896a42ac6117d6843a89721e5a427253d632365bcd927a27a9b8a89855ccae99155d1f1411564845a94f2662c686936036cb28e724ca398f29a9995315f3654f2825a4b990b27a28c4b9370a88b3292644618af172a7a06126a58d315646d2b))))
(br 156
(k 5 18 0xab25650c4d8753025dca795319627e87858a1a256a88b309336c47cc729634c47d3b)
(br 129
(br 153
(k 5 11 0x9f35c49cb919630c39d3d27650c62ccf25e24e5593f)
(br 149
(k 6 16 0x2d69ea62738a7a8651c97951216156b78939664ec578859a61669b8cb1370b942c3085ca7a5046c8bf09257c2e48115f2942e4e70e72ecd7)
(br 155
(k 7 18 0x18b39cd72625850b13146c61d3b17957c2654b15e18e6d84c8d9236ad82ace70db43cb113121e5a8b08988c758d4716328e5a52f29212f0fa34ca4961166b193b1ae61d5106dac69e86b8e70b11b657d3d15649c658d318e5f4b494117e2d521)
(br 157
(k 6 29 0x35cc8aba5fc4898116f55c5750b15a2ecb08d31162bc5591b13d58ca98c88c3a9e55c579b515646ca998b53435d9b10f51d3130a5249f95124249cad95f)
(br 164
(k 5 15 0x56c98af25d4d6ade50caf9533225f4c29612ee5a4b2951)
(br 173
(k 6 25 0x61ac65c9ae15c5188f17351c5853d0f62eccf29a14739d431b6172858c194d54c23ca7b6228e585410daa7e5d4a69731cc2e54b0aea7e49d1b4c4a896916f484ca95f)
(br 178
(k 0 0 0x0)
(br 168
(k 2 1 0xc753ce7)
(br 101
(k 5 12 0x63a8e988d708b294ca8a7abe28e618db15e4fc5f8ab)
(br 176
(k 7 28 0xd0ae62bcbd8b51362ec8d8db24e534a98a19ce51c29cd733630e55858afa28ec189396630c43ca390b53d3108792727e34c439831722ac30cad4c48d85586209a288a7afa1a464af264427a204bc8510d21c49516a325412d22869095f)
(br 180
(k 0 0 0x0)
(br 194
(k 3 5 0x12f54c5ca9e30cc8957)
(br 166
(k 5 17 0x9ea1e479474c48daea39ca597332a5f4d498b2be55c939633026446498e24e55921)
(br 186
(k 6 19 0x14f09798353d311624fc4f4b92fa0c753ccd9872ba4f56b09e98e42cbeaae35c60c6da1e2ec578b510233d3124e4fc5c860c8f14e324b596224ec88aea162ad6f16357c8d953)
(k 8 36 0x2ba2a6574c18c253c23cb12fe4fc85a169788b15e30c6d91b306216a79772a621c29e858c75f454d2713d39ca0873b361725988593d2ec42c69d4335c2de46c858871ce54cc5a86d083a94f2a65aaba1775bca096b55d994c457581181164a392132a15309f4fca58b523617e59aba504c09472c62ba2fa2f636c31d0b57463d9b16f51d310b96b48d8beaa6604bba864841b2ae94749c1632fa1728790b4c4a5aba6b54f17d2362e4a99a55ac1322c46993f1726dca788b18660cb597f32e52d6311eca831c5ca5e52cb790f27eafaf212f654c0b82059053a7a29e8585c9622acd095a65453d8109eafe7388d97614f42d27574a08c92ee57c90b220a5a621434c4bc94b27e54c6448f43cca81a90b5f45f5812be5cc9091b28eaeb6a14f2e65f57923655cc89816a457589)))))))))))))))
(br 133
(br 107
(k 8 25 0x504c71022e53112e24c398a7a660ce5d50d2b6534575432764f453cb798930a2e4959432b697895aae0aaa392112b282a88ab886a9e06753d2726224ea981552731c19c7d0ab29c0a0a4e98956534c09772b61f49d93329eae898a8e18e908a7aa2b98b19415a425c53cbb09754c2b8868fe1763982a972156218156ae927264c747c5dca7a6e09947c558c72c256c5cd4714f4ec47c7f05da3e5843f8ab4ac31c9f0b933c485410c74dc31d310b9a561bc9d8cf16e9985597e18e4ac599331332768694f2fa24451d311652e433c40a821669ba4e4584c4a795358c2651f09919c2e4a9a562cc9b86396329c3ea1e25e5042e53328e4ecae93713d4c44c4bf0b9484d3)
(br 109
(k 6 14 0xa79324bcb74341fccf0b543c2629b8e62ed6743d37196594ab95130a4351b10f06729c9f95132414e86ac625625687aa626ea1839a7a09916a9892113749cc7)
(br 105
(k 5 15 0x56ca715654c9d89731627c678ab9662fc33d0d19648427e98a3621e584ab9692a2594c293d2824ad37)
(br 95
(k 5 15 0x54d614dc5588b17251d313360ad27a47ca789f28e98986172bb8a3a1a324908a08b949c958c7)
(k 8 25 0x46c6595705599e5a46495721ec296f0cb31c47cb924eb18b332211b1968fa762a24fca595326cb08538cf11b2cca095b08352c52d2f0a72ac45865899116166a098e21e4bca6b5225c4fca586113e4f4a696e54c21e9e97d47c534a094b1669388798716ecda620ee2829793f1676a4cd9812ee54c5996127625c5b9272962450d25614e14e264a0a6249c9e92b4dc45a4e1166489715a574a895716347c598731264849993d25e52ccd92b2a616e87887a6ea78ab94f13e26c999411434bc9885ca9632455cab14f49c29a6793d28252c49b5266c4b84c51b43c43c5c98e29c9597621e23e9b92125646c99a8e23633d835844c95b50c8f88da9a9895111b4ec2c6a19813364ecab13f484999691332e68688f97630ea5867a8219ea7820d6321a53c59a4e0826a44886727e5bc9d991166584a790f55c958b719251cc3)))))
(br 105
(k 6 21 0x16f50ca1a7a2c461a765ac3f867a8e2365d86785fa865aa6254c61d2b04096e9986909903aa565e4a193b4ccd713d5950f21a484ad951)
(br 115
(br 147
(k 7 24 0x5289f16e22c578bf1621868687d13352ca69a14ac4ccd916a30c5c8af1621f454d0d2ba4fcab15b26cb7899a8e31c479790bb05f99b2ed5327e29a6c8ada965243e941061a9aa3a36186236279610f652c558bf28235ca3095a6622c308812ba5046196f28e156868871531d4bc89b17e3646388f1463f8a58ad17e678364a34dc35cdb)
(br 109
(k 3 4 0x12b26232c9994358d1b)
(br 85
(k 8 24 0x4cc5c891544c095d26e1f49096f19628c9f89718e0bb1cc756153316212a5a96f08b2b45cca72922e46781cc5f10629c912c2b188f0958e65f93f46c25646d1f11e20c5f88d94e5044fcd927a438b193626633caf1731361f4b08c72ce4bc9b8cb28211b47c869892f2b18ad2422629f8ada964f5a903887321a122658b2b0223c5cca3322286b48b9aa68f9862c64cc9f13315a69c4f8a312b2dcb4899aba4849f88f18f2a657ccb12b5fc30cc762c26648422c812ec518cb1721f43396f27e25cd7)
(k 8 23 0x6182c632d4f29a8faa627a23d95153484678a897214a27cab87b31c2e4a31360c711e69cafa1e2de6588b15e5d4bc93f2b654c5ca6252c1724c51f10e2fc4d96f29619c57a5e4349b824cb50a728c4d88f8fa504b385c88b11e2ec504d90a347d3103bac66185dac22be659735e4619671623643d96b0fa26ca09a929655cae9616542ec6797e1630cb57c771366e4ca8ca8b92be648abac22fd0d0d3951286594870d39512a65dabe958af92b19e50ca48af2ce585330cf02ed312c4bca3e26c58c951312f26c830d1f5442c53319251c349375351b0910bb1029594328222c3e88f21a4dcd7))))
(k 8 34 0x29c55aa2504b594325e364039ac628c64a366dade27c5453b16526d3717626e4088313723c2cd2133c33cc32ce54c28698a7a26e6584c9ae27a9595b024cbfaa659c588a718632c6791b2964fca1a1e0554ac812769986191b14ea3810230c3e84a9668d87711b124418ab97635ccf0a315c9e96f2a64ac6589f11e8f8599331ae4acb909b96f17651c5c93d11e32d312fc14347ca696f2ee13e46c8f8b311ec38bb187364a592f43c5587f0d2324468b917e2949095319635cc70408991b66b85ba3e5e45893d14e2fc36cc7296276a189f13130c5c94753c8684ad0f1862ec4790d17e31d27))))))))
(br 90
(br 88
(br 144
(k 6 17 0x2feae9592c6654a69610fa0eea384dc910ab26e8fb0a0744dc9b11f08f5843e81109b1340e9e62ba5e45e5a53523a840c8d9b52de56ca393715eb091f33a2452b161294e0939)
(br 64
(k 7 20 0x36c7395d21a2ec9784799e11ea182c2a188f4c4832d21ceac96530a21e2ec9996326e1f4a68db53c23cf310f12e33d0b1370b1a6eb0aa245c1e65648b93129ea681d21e1ce659652a28f886898ac254cab91b2ca36c918678db0fe25c69a6e262978678db49c4c50313107423ccb0d345d1307d10b11324e7984f9b60b48b96f0899e634c6b083294b720639c3f8970830752b)
(br 152
(k 8 23 0x9f2be5f43c96117648cc083a9222968f83aaae6342453b10b294a985d0858d309e22c5796157426ce715d33c4f81245d891136ae9561b69c9530bada9371372c65855925651c2bc2668792746c619611ce54c46c879761f434d47065a368f827ce723c43c6d51b1862ec998db2e62644199e0fa26c859132061060d56319634cab53421646c9b8616d4488489ce5849595928e8685cd27266584698930e748c23c1e43996712658d6140c24d1b17615695847a3e27e53c8f9960d31dc8c92b2464ecab94f2c219c32d1f18613ca39032b227c678db43d75)
(br 156
(k 5 16 0x5d09ba9a3e96913253ca3b0a50ca895d14a3223a88228e544ac94f11e5f4c28391221259d1331e44cd53)
(br 134
(k 5 18 0x9123ea88e72c6044750f22a2c69a93220eab08490fa114ea9c534a65439d7d)
(br 149
(k 6 18 0x544c089121ea691b7045283a8221e40e97d1672a21e48d8520d41ad9d1612a249c9d96f10e4bc4ed472b610ece8fa2a2ba84dd515a45349b90f1968c81f58b2cec88a6a1606b29ea689f27642c8796f33a4651f)
(k 8 31 0x9140c8787328651cc291f26e1f46983cd1f1372f2998e72b21614cd5d0db1ce9783ea4615704144c438575945d89f36a5644c97925e23dc10db4649d80b54f2766d4b0aeaa8820c2ac7d21e5453f30a26c3b82ad1f15146d3b13b51c10616a665f446c0c255a4eb088f89223e46c4f93211f24e56c999830c2799191764784588190f0ae27c7d0ab36c14c3581f43126cab9e619e36c27d4f0c21c8478920ea4c88994f0cf3cc414dc1dc5d8f36d4cc94313e11347c938fa22d7904214f4dc3d1a623ea881aaa60ae1687315626e248189191d44dd852c62f2ac9811a501449d331370cf44c4118d4ec9153454430873841092044b29371d4b094a23223c8d8e72166747984654d53c2bd1313b21e39879b8228ea988991913e5d4b283b58c584658d31b65f4979232c65444ccf32ca39c85ab221623d9111947c79)))))))
(br 92
(br 8
(k 6 19 0x678a714619e59867a162ec6981d0822fc3cc2ed4f08139c44c6ed1b23e678a75444d8478e72b439cc7041932128408d215a9091915109f2fc339031ce0742089b18e29c679192425745d85515a26931)
(br 64
(k 6 16 0x17d47ce711f3cc2ec79a9208a869910b32caac84fa9a16691a9e4fc9b92f0fa28c8594d1669592710945c544c721e40c69921)
(br 83
(k 6 23 0x236489ceb297d524858d321a464ca961242574638b290a534a881f49f27642c21e5998d33c698a30e4072739561a61ceb284219e168ad0e70e713445)
(k 8 30 0x2fc2fccf21646c2ec5310a2cc55823c4cc5317e16c4cc7b0d62ecf314616633c2485b42c4acab0c42cc4123208e214650b319e4643cc95a921767392242c8992123223ea88209362e8594852ac52433c5d1f4122122a88ba5f8a8b2a2681f49123209f93e2ac91134150ee22c23e0865d90b27c598af0bf33c3b827e4893e988859161ce4d8a31442e2a68852422ea98883116144210971ce23c3b8bf13616833c9788f262598a305246424887136228188851a42a24283d8a21dc8993121e42c518af17e4649088b0aa1a4ad13111333c99042a1639cc71371764ec0c5132ea5648c90b2628185589912626287851a16698188a490a0d45990d2c2564ae8550ca1f424c9590f1ce21c4b8bf13e1c8190921a4292b2a3e1fc4242264ac855444138a31ada85457d48433cad0412ec1091917d4c425))))
(br 76
(br 103
(k 8 21 0x13420d191e642cb791b26e53455ca38528d8f320642c9c840a2611e3f88f90636c665312b41345d475232868b284195a1284091f08e15a418269165bc1490d1ac5941a4ad2622323c84f2dc47c8c86910a1062688f262b98618db22642c595030411fc5e49890356c47d4f10b43414826891186478ee098a8e4e5132c622c6d90b1e643c8b82534c1335242453929eb29952820a42368f95157429226af209a869192620e8a78c72a2226a394d292106a1881a321ac8f8419024dc878c20ee1a68d92f29e49ca18a31ce2364bd0308b27c2788321a3ccbf0612364345f4f328e27cc28ad1024e495)
(k 7 20 0x98a6e4acae8971564bc9389521a269e6458610e72043a8a317e27c5449511b1563b843c7f20c24d4d2168f8ae93628223e5f9272ba4bc8b9393225349889544c1a65fa060d60fe8789f286434db2320933cc1267395a46430c7706128c4d873a062bc898739b6061254250db25c2ac6d8ea1366984990612a4f846cdb25e40ca78c315626c8689f2863cd0b4cc58c8f90d09b36ca394d1135442f88f23220cc7))
(br 18
(k 0 0 0x0)
(br 72
(br 58
(br 62
(k 7 20 0x29e43cd892b236a48aca3e44cb89813326d56514934cd086791f5442929b89b23654c6989f51c7050d32a127594979b1312484ac91f42d2b2ca26ca7921272744ac98131267447c4e59d19459599141714ca90d342d48226a6a6e23ea49512b225e5f84ba4e4846653111b23c545951b5634868dd93611f24d531652ad7914d4643cc47c9899e34c658899b62924d88faa6136558988e723e664b19472a234cca8824655d)
(br 2
(k 6 10 0xbc9190ee2fcd492b26e2ba988c0b1aa693ea897647d492620ce2662accb39c2fc858f609f2ec7393123c2cc499131a62accf0ab4641ec6586736d75)
(br 202
(k 4 10 0x6791929a47c535a9242204478b2af2232ac90d)
(br 50
(k 8 21 0x8da6e1569392f5e44dd411b626c5e48fa664e44ddc12a22a295829e959b669a664ac8fa6eb288daba23ead8d292b51c47d391635c4dc989189544d0a92127534ae97125624ea0959242858bca622268c811333c674c426c4649b9661a4a98ab17e5454d0a739c464d325624eb28878e747c47ccb11f126798aea422629cb6a4341667988fa1634c898538e7434524db2621132cccf0cf23e45ca99514642168d85999e144a09512b244c8b8f30a739c5f96f1a61fc4d89f17429c2acf323d75)
(k 8 22 0x29432c16cb195621c575392a2484e722623e43c5f9e61ce818879a608254c95853a1a564a892136c5d45d44d102485a90bca1e40d1909888f95654db553429c5f89f1a636c47d0f0e745c65a9214e24e5d94f0a494e8f9b52f242cac88f226b281712cc672de45c0ec932861ac19da10a75943487b11923d1b22627c1268d8a72fc5588133c67a92a48cf634cc98138a5047399d0cf23c42ccb13326ca88bf0a751c6a4b193b2b2524931b519e32d1f24246498836d8d302a6a6e26e2a649832d3311642cab102485a5)))))
(br 38
(br 190
(k 8 29 0x3525f8ba29c678610d2684b28db1a645c8190f2e2c29412564e4ce98d2ea0931662ecf30d233c5654305999e2ad3714e14f174db12b40c69a920d2574ba8bcaa28985f8cf2ca40c8b98d21e4e45109f2660d2a4a1a11b24e6c57925e45cae832c5d92f5651f21e5c410975272635c51752f2858bc94f1ce49c8b8cf0d27648792b3025d4b89652726a5b50a711b39ca989f21a7149b8ab028b6a67a620998cf5046983911b42c4195123e3cd7921e684ba97125657595)
(k 7 25 0x15111f034879a4e9b9472a210f4dd1f03923c47c4baa6b28b1976a48b28a219e5451304b8c321629c67867956b28393a2124175a10c26343e88219d4ddc509591f246b295166444d31089aa24e5b50db4645d45d551242ca8594ab2264655d1490c3126a49992ee1d9631495cc9f91305105d5243b9531044fd1f59461d8905d6845253116542cb88a4aba6d48c86d86d94e2b44d8a49562924990b0a2c69211792924646daa28d90d))
(br 134
(k 5 14 0x3092f524939ce4c49982fd5142c39cdb30a34c8b9410616549c919)
(k 8 28 0xba1768985f9195343396325e5640e9512421445688c8ba5f49b99e1372fcf32a619e7388d8a6a6e87af2282d089baca26e39ca892108f27c1ce46d7932c534ab3425942fd132728f836d1933a208810690fa5945389b966166658d320636c2b4ab11f11e2ec8134223ea891952452420417e8d8db1261f4bba92b286c56536a66469aa6958a888f8a793e43ca3a6e2a2569a50955d453c0eaca29aae9430ab44c909531024ad0b03f9ce30ca883399e1ce4ad1f28e19e478599e62624dcd30d31ce5d89b8cf1ce8788f90b19e2ecbf0478952ac8109b0e712a538659260ec524811661568c8671a61a6898f3073a3e4641753143c24c33ca71062ecdb0cf23e43cb8a160e75243489545c29447cb312a39c9389b10630cbf019473aea33c1da624eca399530a594a1913684575210538f36ec478a517e39c418812166855146c21e254559031b644cbb1512fc47c7f21645c8c8d354c61))))
(br 188
(k 0 0 0x0)
(br 64
(br 168
(k 7 24 0x1614dce0ac6568831492eca39b527e534ae97529e564a093b1494bc23eb18b34ac4acd30e736c4dc4fc9b94f0cf5f4b29752aeb09232564bc6591f44c5d4524c292b3cc4ed6136a8681dd1f0e733cc706152f33ca69370ee31d0b)
(br 74
(k 0 0 0x0)
(br 178
(k 7 18 0x26e52421630ca388f2cea6a1e1a68b96113e2829389744ca798513736c8b8292922c68799e19644c47893a06638b0a4617633ce712757419ec88558a79961263e88311e4dc8d8b35244dd132ae664c0a3e11f15a1dc418b309236c818cf52559)
(k 8 24 0x5997654c5599723e27c535471b6262a19690679b6898c89e65cc47c6da422c2698b4a6e2c239d2b21a093146679750a32ec52833c8326e44cae88f33ca988314c638e713332c32c9b92722e18e8986793e3b8ea0a4946504d28ab4c41d0cf226266798b72b245d0d0498cb1a63a81d51c1dc5d90d614262a68878ee8f88f94714a1ce2662cccf23e3a8738772ec14d850851ec2f07507547c8b89718e1fc39c2097651cc282207552427d4d2c2654c281d2de504ad85296e5f52b6345045057323e4dcbe9a90fa5a411f1dcad8d2a6e3aa9a50ca7863a420ea959852b28583394904fb2246ca78c726e0a54d2fa4344ad85175504ac8720aca3e724cc96124250da5216654ad))))
(br 103
(k 8 26 0x4dc5d18e20c228a71ce42c8f88f292434b893954426869262478d32a23cc6d85b0c729c8f90b09f1616653714746c26226a1a06527c9c8bf5943f8478730b609a1684b2cc4284c49f2b429c6391b0f647c8697121e644ac88510624c56b2a14e578ea0eac684643908300dc7b16620c3386b18e4f97117e4788195a24c750534c71d48cb221e68688f85949f4dc1687d2ba21e42ca72e2664e2995165684899b521a26821a418ea24c1744b08a1f4578ad4c43105f5b54c446d511440c72cc818db2a244c459264e4868499062b47988208d8ca51c818f315e4e45688318e3a9490ee23c13e9889a438b28830498d343ca729e49c8b90d186236818e721612ca891311b3cc6113911b18495)
(k 7 20 0x6d86d94e19636ca715a2553339c4dc46c7d3cc36d19065a663f8818f323c89899a1a21c27c738610ee2541d4a714a4651f0959e6126868db2cc2bc5691b21e2545390313e5f822e9992640cc309ba8e29424ce7226638a711e4ec988611164bc1d4a54cc29cb70fe54443cf32a61cc868bf08f40c899a60db31c8f90d16e29c6d4a512a5a4645651534ac56886aa2322254f3036d311d4a893e2a29b8638515650b)))))))))
(br 82
(br 186
(br 141
(k 7 26 0x9388119258d4939c2c9671662c46c93f29e31c9d9030f344caf961246226a0828e8f93f39c8999611f545190b126644cd321614e21e2ccd9095b4e8f88fa7e2be85899a460769d9410aea9e52c5f99b31a4ac9197129250419c8fa7e364cb0d944c5042fd0b40c2ec5893334c19653cbb31d3106b1e659d17)
(br 99
(k 8 32 0x25e40c3999115e57cb78bb11630c59d230e24253d15d04c9ae51d3143c0eeab94744c35cbf2a6226a589dac2013d4ecc5aba59ca728e5ac5f87110287a625e4b494b32c216364cb4fc44d65051c754c44f90f2a64fca593b49c16631653a1e28e5da6223c4ecd717e57cb69412d255c2ed2f2b2819530e2584bc85da2652cb293f24ea781e50352414135d1329e584a4aa22161325387f2d213b29d0f0d21c41dcd91132ec2ed0929e48ca494b1868f82cc6593f31652c8fa7a8b89393d324276878bb23e8c8819230cb47ce7)
(br 169
(k 8 28 0x9d94122e49c9f81d47151c45cb0a66266c8889af253c4cc43c2ece71a624c649474aca790352435c2a28f9ce8c89189323c504619332f24bc8794f12b45cd916f52459a563ccb98bf18623c47d471961022c981212212698712c25e48190b1b248c8993f5942669d9622265048c8b1276594a792757447c57c89a2e1e61d98b27e51c5894b30e43c266af90f58ca08a58f3167282b79332c69588f9262264788fa1223e43d4f0d711747d3b1131868c86ba0612632c958911922ecaf85915644c598af48c53c558734bc43c7990311e22e589a61a639c6187911e264bf12317e85a7a266544a79472c23cca488caf2594858d928249d59)
(br 129
(k 5 23 0x29c8794f11624cad9412925448c9631061329591313e34c6b8bf0bf42c598bb1921e42c481)
(br 85
(k 8 28 0x308f324e1fc1e84c87b1048595917e154578870799ceb78831b52ec4fc8d33222639c7991f24e48c9d95d2b2464a48d20932bc6c8bb1d444c918c31e62488b89532c2fc6b8a71ce22e3385da92464898312444f48594b23220c2ca6449388b35d131222fc39923186318518e712e49ca59712c64ec5d9231861fc658e21ae5984a8b797625c2ec7311e48c4d84596616f35d0b196408488bb10269842c57c859b21c45a52735c3f8af1a65c4848c31e61b27395929229c8c92317eb083886ba2e26c35d2b2164bc9387f14e30c399231762fcc9)
(k 7 25 0x85a9e574a0832d7b4cc39d9b1864ed312ca19b39d2b1312ca50567073a566c895aa21cea48618349e6324c293b2a224627a79ade524a091e1e632caf14e1864989e89e9e68b847a264bcb783f28e2dc9f8871614ecc58e70b73cca48b0a4e0d926653d6130a24ea4859184ac9022bc8b89914e24c9791f35c32d1917e0b7976b08731222646193f162524ac91915e2fc9791712629cd3))))))
(br 178
(br 158
(br 143
(k 7 20 0x7f0c36cc5d8a715622e39cd72565dc0b440a261ae58d0b1a9272624c89492de58c459e62ac3f95d35c9c96f0e222e5f89b94e2dc3ccc30d7324324e73921863cc858f21171166b93f0c339cc71940fe798ab1022c4a78c318739c5f8a707945c3cd0f0c772426e3ca16c583f8c70e62acaf0e7156478998c39962ad09)
(k 8 25 0xb78c582bc4595a6b9b226c598791a6082588712922fe40ca74dc29266469a6e53c84ace2ec4cc8113721e62ccc95d2ae52c565392265b4a78849a6a9a2e1ae8589b8458d345c53887a160d6738af2064fc5bca9889ad61768b94115f42c7390313943cd710b4252b01666ca6e25c69a2e26e958710d92bc35d6f10616e28ce711729c15e95976256618b221622642cab21e53ca38a720654c54d1750c5bc1b23cc3899928252487a6e2bc3a9570b139c2cca70cb24c504c345c57d6121234c8f13f26e42cbf10b1532049b885a7e2ce62d030cb53c29d43038962478b78ab13f4dcf30cb26e61c9f943159584498bf13f29c5d9ce26e26e59ac691843d232165e4bf9631921ac5d8d722655c9c9090a750cc7))
(br 88
(k 7 23 0x8695315e21c59886996655510928f88694e14eb086591f4dc0e67996e11e1e69ba2e23e2569ca2626e93879a3604416e2c9912f2184b084588f23e5e4e70921e89ba1e21a46c399a61874dd5b09994f39c318c32044dd03)
(br 156
(k 7 26 0x15636a4fda911723cdaa661dc4d84c95a166919272822bd370ab30c1051f1921e442471079a6e5bc9306527e53845d3743c2ac4908492b1dc2648b0f2124a185913729ce719d2c649c1684921251d530798933164242c9531663aa9266454cbb0a734c4dc8f94b21e1c4598cb0ea29c3c94917630cc7)
(br 164
(k 7 21 0x4347539c9f8999a62b45784dd171e4194b70bb2fc434692121220a74cd3743c1d43989316649c1111b17e4c82ece73244acc318e212a88959373cc27e8b84087311e2be8d8c907f4340e9ce15139c3f8994dc1375b5ad12259cc898325646cf318e0cb45c458a721230c4b8990c627e6b90f2662b49347c10e9b8ab12b1ae9995b2a68188f8c31961a4248d30993cc39c930a7584104851692ec25)
(br 168
(k 7 14 0x12b1326ba9e2ca6e286a98d311f4cc62d372ba25699899164559e61d911f4dca5879ada5c4698b28d86b9372668982c9330e750c53c998af1561fc49a6e86891a8228242d3f13f1b74dc0a662c539ae57d331871862ace710b2668685bcd71b25d864a12b093f47c4090326e32c6389f82bc994acd709939c4fc85986256b09090b09ae156499091372bc819592e234d3314111315e998afa46114618c72ec71)
(k 8 26 0x13e5990b4cc5f96f2da14e9388595a2bc5b8489ce1ce4dd473821ae1ce35c5fa1a424578692065d88991e04ace72ec910c62cc8990b46cc8873ac20e239c5f8221ae4cc9902aca735c5f9372462dc8d8bb09232c250489ce42cc311310b40cc703896620ca391b11e26cb08a734c2262564350b13221c4351735c84886a462b48d83f92e15a4f8111860ca5b90311e4fc6384f8d74dc810af1ae1ae5d8c716632c49d0b0e718e27c478e0ade818b0a4622e52cb384128642cc8a9e1971271434cd6111731cd729e48c8d8a7a068988b92730cd9))))))
(br 194
(br 158
(br 99
(k 7 24 0x25e35c29d470ae55c8f89f14622c43c819260b347d130574790d22097929265858d0b1ac6190912f30e5ecab91f26e8b891891a163f832d4339c42c711132065d83f8612a253c8799918648c848d925e0fe57c9b9ce52481087a3e29c9b8bb1869c885a421ce43c4dd033324bc5d91346414e8f8b321e2bc439712921fc6c91929e4e48b92317630cc9)
(br 169
(k 8 23 0x13312e50c23e999ae23e858c30813cc35ca303143c4ccb719134c8c86ba5e1fc10e264e72be918bf10f2bc3728f8711335648b92f312664849712f22bd4f061a6623e7991317e2cc6991e10225e1e68faf6ab89b8e70b2266c89494e439c618999ae43c6990b1762fd030b19ce0627998727644c5990919634c8585d96e40c918bf0c90413648195e1fcab11f0950fe2ae8b88f1364e4f325e23e878b59634ac3cd4327626e32d0312b1764988fa121e66985b89baae8982dd0f42c45cbf0d32cc73)
(k 8 26 0x8f45c2bc2de8b95627d33162b1959276524c88559ce2fc5795725627c598559868f82ad1f22e4ccf308f96f3cc55cb18652ee564e717e64473055a3e8c94f15b065ada53c9d89f0ab40c5d9635bca1a4624248c58b320ce5ed470ab1ce9790b02ed6f1e6176c887f246558b319642c4f9022062ec5889321651cd30698ce8788b8b72464e42f255cb194f2a22acd74cc57d130b72668586b86ba16978a78a72fc55ca38812761048c90b47c564ab86baa258c408bf5242ac8f881a2e56ccc92b31248cd90b714906c9ae1ec4d90b2b616e55ab29996f33234c47d170b140c5994f17e79881827d1f3324e4bd8c915e6b8ab17e29c3d8819362069584ad3314e6590939c2ee365332ae51cb19090d74ec9590b1173ccc494f43d37)))
(k 8 24 0x15d1621b2a988ba6e5643cc5d95f25e5a44dd2321230c958a75444dc365132be564c70ae8d72be4bcaba3e63aa253c9399116254c99a160ab18e4dc6589ba5654d6d16f6449986139c4e5a91210b11735451f5e42c45755134c196a88d32564dd1b1370d714f4dc738c32bea89272125e4ac93358411b39c4ecd726e14ebc873a9e03b35d33272a88658c35642c4264af15f4cc264bf1767992725e45c272999a61622a27396117e22c6b90b14e124308690950d073ada4dcac92722e4ec544d7091aa246c8ba666851904dcd94e44091b2164acd0a1e21646ca38c71192bca98ab17629e899431066846c95f22e5ac3648caba2de99a062325a49584bc0452b39c9caa24dc40cae95921256c999796344dd0f16d3cd49))
(br 210
(br 158
(br 99
(k 7 18 0x13123230e57c9ba2e48c32ca9abe6b92f26e1a4bca1652c22d2110b4fc35c35c6ca2e5789191720673819c579b2878858a727e1dcb6840d3135c5f9170d944c8c94926e4c851ce721629ca493b22661842c3c8692f22bca491332d090c31c4a7312584bc8610de43c8492f1662bca59192462eca48bca2e30cc9)
(br 85
(k 7 25 0xab91714e4dc4c8afa6623c978a32de266b18409a63229f9ae30c818732462bc324bf0d321647c5f8b715e424cb0815843884cd172ce5bc8f96326e4bc578730d732c8494b2466c8458999921b25b8308fe2bc45cbb14b2cc2ecbf18634cf3019cbb1868f839a6252cc399925e2bc8c9212c24dc9f8990d940c9588f8736442ec4c8e232ce7)
(k 8 28 0x27e2762ecf347c4c857a561768986716611e5f849996057a664bc5992b3648f8bb27e6b8408b31e63c88fa161861863cd0f24244c91ac20fe47cb088f27615f2ec3f84713e4649f8b335c5848f8e62563388f9312561fc9194b18627c9f93342c585131264582da659623648992b25e2cc858bf08b2ed030e711754c50c659862fc89a1207f42c588711224648b82ec8b9312325e4b58651e61fc3c9aea9847a5e2bc30d0317e2644991334c43c6b8d329c35c2ce2b25258d3cc8b19624c8c97b136bca6652c9792b2da23e5385ba1666435d8708b21c598479a61ce4cc59a0613340caf0aca66878698afa66898859030e65ec919131e652c8f9212c29d82cc818699621968f9231ce1a64fcf3133365592262a6909471795249593b2da1b2bd94b45c55c23e538d72264897e14e4cc44d0b2645e447d0b42537)))
(br 202
(k 4 11 0x15d31a4accc91b27e5c4869791b25846450b)
(k 8 31 0x50ca998930265d1f18655d3b2e215eb496b21248c4c893af214e9f86b8c31e63650f11f14327e85ade2da8b842d314bc42c87a961173cc2b4bb14ea48978a18c30ee22cc68aea3e2fc6b89f0ad32c79a624845653f39c2ac6c8992c248485a5616b5245889921e58429d310a742c8ba6e05586393230cd924e22c57a624fc8996b26e45cb494940c4fc798d707745c739714344dc4c8a72d25649f85b96269849ce715a26cb99372964bc9192b2d64ec8b8c710d35c8791321640c698d92b214e24e618e72964ec87861a4634c408a9a3e4ac4ad1713111743d3710d574b591b5b4122bca424254713109ba8e5891b15631cb08691926841e4d7132206a48a48c244c1850d46435c6d42acda98d3422b489922364308a98b1b1616f2acd71e608b39c8112742c6990f4c4364648af0811e48cac20cb14e24d312e22cca191725e44c85a3622645d0d5744ecac8812c29092b3024dd33)))
(br 134
(k 5 17 0x8b8738d745d8d2ec35ccb2162645b8bf0e730c264c7020a1656cbc9a6a087936a2c47991f)
(br 158
(br 99
(k 7 22 0xc8a1630c9195947c10242d1f2822accb0d25c435cd925e1844bc1e50b1642cc2ed2f22e25eb78d740c2162ca6e6645b4365032124fc22d710d710485b5212642c365030c230c65af212339c710e758445c818659ce8c808b42c8ba3e6b9920a0a166b90312339d21)
(k 8 25 0x6196133222cab8a30af40c505132322dc2bd1f23c598bb16115e40c5996348c44d2b25e11e698bf0ab865a2e5ccd70ad15e4c87317e1fc9188bb324bca08c32064245385bd332c66648191924232c959ce13f35c8b08134c22cb32c657c9593b2968f88716612689873a062fc205170d932c90847d6324447d190d917625479b22102388799912f66482ccf32864ecc392f48c35c899a6c5956123126b091925e47c8b8bb14e53d0f09fa3e4bd0b0388e714e658ad12e1044c88195e4bc166589a61a63ccb70a72ac2965b8209968f84aca729653c5996115e5f87989317e32c8fa161562166597b13e6b82cd032262c48587117e132116588bf0aa48c0a50b0d624c4b87134c35ce71170bf2cc6ba5621643d610e721643c919922b82662ccab96316eac8b5ac247c20845b12544b11ae2648494120537))
(k 8 22 0x9147c6992f29e42cab9c93423a9a927e5e424e858d32960a1a16664d725e22e998731a68994f11e2d2819791cea084796221639c9391721e48c9f98146c24ea0a6e2da8c97112f24626e22650442d3735c5d91b5b40ae8591b15623c9993f34c4ed6116d4651f2ee5849991b2e255cb495f27e5044cd1912f53c6b8f326e424e70d32d646c3094b6d44095d2ae26e798c31ce504ccada4fc999616345849d8afa5e4cc919b21ce15e9b93b18e4646b8991c13649f93340d5105d8b120630c498a72862ac85ada644a09192c236559)))))))
(br 178
(br 58
(br 86
(br 158
(k 7 20 0xc707948c47d0b2660f2c4a968fa926a4e49412f2664c59774dc23e3c89bb32a988f8e219e3329b8db2c42648ba7206223e524791b640ca7871143264a093958c0c770479266644a093944c3629989f1625049f97114e4e52b0998a724639c5799919e3c9415846c495831c992928f9030e24e40c5233925586790b08f3cc63831c7929e23cd72f2504c9)
(br 137
(k 7 24 0x1514dcab8972de54c7105325651cb89ae59c5986f15e5bd332d6b082cd33256a795d22e31c22c4b88f2663644f96d49c2a2b09170b25bca99b52dae084c8c72363259110b48c4dcb113327e7051f0bb2162ae9b88f2c246c99b521a94dd39)
(k 8 30 0x32c2c2a08bf3642ad170b22cc878a70879022acbb28e2c42665596142c29ca89b613246d6719e8d90316643cad9230d742c61d672d66a424e6790b2d2a084cd5106c50c42d830b35256d2a603cd4333d491a416667a2e19ea3834873a2e46d9f0db266604a892614f266a89172d2388a88a89162a2998a7069524c90e728661cb10cf1ce2826b9b209931a584c48532a24ac45a92a5a6e21e2c453867a2e545592ba13739cac89ba2e9c833624eb38625b400a82694d885912e1c4b498119636ca59b52b22c4b09335e41492048b8d729e59cda84591b5b4539ce5644dd0b21e1ce216a8932149264da9e6382c08b9b322463ccc90f31a453c958e21673cda90e726e29cb10cb18e265390c95e51f)))
(br 88
(k 8 22 0x919170f31562ec999632f29e8b7aa21961964ad6317623c54d4f47c27e8ba2629e1c43ea1a13e5984ccf333c4dc27251ccca2657440a2e434ad95314e544d305da9e8788788f9961bc538d30774dc4d85389b8698cb15e9e9e633c86a2eac891867a7a56444d392561f4db073953624ac94b2ae9b8ab16633cb1a7a44c14e27eac8e72c69e8ee104ce89bada1f44f54325681829ca79ce4f4bc87d2b2b086d93f16d39d1b0b1b5293881845cf32c61cc409911764f8605172f2236c889591747c5ad6109f61cae9332c673865a1e13349c958bb36c43cd31372e61669588f2862724ac9b1335846589708b47d131730cdb3e13c679bb31660d3723ea78665a92f24fcd296329e204c89332ea6c42ca7a2261e68f9271b62da8d9390878971ad2b16d34d5304e5172e653d6d2c246c29d275bd4d)
(br 176
(k 0 0 0x0)
(br 76
(k 8 28 0x27a4ac9c89f24e1c4898ab2a624c639330af0fa67857a9e1643648f0d93cca186393324e44ca7a1a19e15e8d899aa248cdb063a06164a888b1e650c868db0a749c3cc3e95627c40ccf0d944cd712b0a71ac3e8711b251853ae62264185bd132f21f49c90d26e43c8d88d90f1e6679031b639c418578d321a25c418e71565382c8c215e5189f126244770f30578ee20cd747c1ae5391b29a49c36c59282858938364a344c3cce721e1568194f14926e31c9f0ab23e6788f91e11627d1704d1e451c9590f1e68d8558f310d39c6393d2065785450b23669842cd30c62ac6392729cbf0d726e27c81)
(k 8 21 0x45c47ccb08b93e5d88ba7e2f26c8a305d93e8588fa4e36c2cc13e59a6649c24e55a3e2666d95111f4ac1668f8e228c2acbb35c2cc7994949c3f94b1361bc5d96d27e0fe7991b1b65587b0ab28c818821661e4338d310e184388599ae1bc8d8a711e5bd0f079a6e24cb790d28e48c6d835d272062ec8f95646c9c9510db524c90a8a1a46c6586514623c9b9330fa27ce7113099a7a4e453d2713d2668f88da260bcb317616d3421b48b8bb2869393d2661bc539360e74cc49cf31a626e8d90352446d6f33c08b33ca892b24621d3721a51c9e849a3e25c324bb0ee1367389b8cf27c40c5d8d92ac22c2065588b0c25988f1c427c43cf31a62ea47ccf071544d887912622d0b13f23e1a6958b6a3648c9390d29cbf)))))
(br 88
(k 0 0 0x0)
(br 66
(br 86
(k 8 27 0x9995347d632c25dd8505999e47d37137564b588f94e5055127e049a662ed2b40cd4867af243c0e51709149cae822cf30930ce489692a22568d88b97626e3c86b94e2568181c8c930c6386c53314e244819b6a485449b9431061a4a9a9e3cc618c72ee5648f89ba4e5750b1510d72a69590f11e574ac9172f26a4d908b0db04f19e5bce095727e6d4349ae28eae8bb0932dcb8a663cc618c723e45cd492744c5448f8a08f31b65ac8ba6e6a52307118618e4dce715e1b245949332116d489ba1e0e23ca721022ecb78c711e574e487f24629c1c9b10af524b49591b21e5910f30ab021a9e8594b1b139c8b8c708122c33c790e729c29cbb47c22c3c9b222e9c86715e1ce3cc3c91726e958539b629e819611b10821c4b191f11e2045c879122122618aca7236c36d0b15e5852306c8b722e27c85a6640c5794f1372c25749c86733251ca599e2567985798626657ce094b0e26a51f0d931c22d2344d3d)
(br 92
(k 8 24 0x2689724ca68532861370de9988994d26e8f95f35c23ea88af26e1368d9ce0ca15e8d8b31362acb088fa26534cf0991ce4ac89a4e1792a28991b42439c558cf1fc6382dd1334c4cc578f329646c4b895a2639c4aca491b0de23cbb0312646394712b0fe268a4a4e09a6789b45c47c3cc8fa664fc69ab22669189992b1ce51c5189b23619c41873976544918cf18e5389b9491922ac6395d2265645453319e8184dc6496329646c5193f54447cab16e40c5d85b9a626e434cf1360c935d6118e48c9395942c93264f3322564ae94f2be54ca189fa162ad732be1ac4d87b09254cb890b4cc2cc678592e257c4b95745c35c7f2961171e6999a621653889a061ae2ac2ad1f4ac45c958488a747cbb055885a666b89b15e6489983fa3e22cc38a7216564125372dc1768b8c92a658485869a6e91891847c9935cc70b1a563cca588f0ce26c358cf13314e5d8d8859102ac90939d3d)
(br 176
(k 0 0 0x0)
(br 56
(k 5 12 0x24c8b8cf2cc4388f0ee1563781c9861468781093616619267a7a0724dce7)
(br 100
(k 5 11 0x24e134ae8ee49cae97d4cc9e95311f2faa4842d1f14c23699a1e23e618e7)
(br 76
(k 8 25 0x504c32ce5bcd49b54cca386110f5249c8932a215123643ca49864e51f04136442d3d0b9a3e6380d68490b19e5587d14621e8d97926c40c6d8e71e642d4f0f318e36c6991b12e13e3e83e95e89830cab29e34c2c8d90d60fa57aa62a611f2bcab1221343090b24e364d708d90f2462444f94310345c698ab29c8992711b1ae53c488e71e626ccf11b42c29d1f0c28826a4d94dc1ce6190209fac6739912f245c899330cf3cca48639b62bc9388f9ae868959a924e48c2ee6ba1642433c85a261ae2c9912920731f49193929260c308c31ce8f84d9261ae5388303109f8ee2bc918679b61ae458822e626c9e94d5e45f4c88db4245c551081524ab0d71b63646788305729d4f1490ab4dc958d90b256c535671715441a50f46c26cc707999e12b134d718631c918db1ce47c53927434b7)
(k 8 24 0xa492b11b18c4987b0e65446c9660a330c5915129240828cc32469e819e29d492cc378590c427a4d8a71665e4bb09b0b2048146a48570de19c3e8651845389706218928c2489b4f41513739c1b65985385b11f46c8998634c6b8720f324c0ca9b99e108194a723e3cc6787d2de4fc2cca311f2ec9f1171b64cc9f91b22642c938d314935c266bc8872be42ca792b5050d0698f30bb35c3cc8593f23623d1f0e41b51319e20c1fc6513639cab043c99ac62f269a6e1792cd7d13728c9f8812a25bc5e51b11b2eca989b9ce4345110d23e3cc29c6d90d26e558959a61864182c92e35c308d219e45c86825cb33cc33cc307d39c3784994e03926e44d1b5349c8b1a7a1e6a9845c971b639c58ccf2ac434738a74fc41)))))))
(br 160
(k 7 22 0x1ae85835a4e48cbc9490a49272c240889b92605330d204ab4822c4d45c4cd3d2723645e42da8d84d33c6db3242c5e5273629b96f21a5446193d026d815e53327248c9586b91b117104939b24fc378972661b46da6e6a446ccf11e5bc33d3d10b435c119d0d22469e88b86e4347119d27a434ba903256a489e95125627e54485a6e4f922085a6e5b4a88cf1634f44dc4124449cd713324e48c610fa1ce868c7322584a7)
(br 86
(br 188
(k 6 29 0x11614c3f89721e8f926798cf0ab42c62cc314e40c338db244639614f422830d1f1c40882507227a64848a36362938998b7364c0969)
(br 158
(k 7 23 0x39db12461c4d098934e45cda82a6d89a1322b197735648da539262c6c48b0911e41b6b788b23c48c6d8ce1b229ca486d9496c4c715323e958799592be6246d90335653c9192b2260fe458d94dc14473a7258443c45b3219607933c8111766426c7113758c558390a22e46486f1163643653907929c290510872044b8590d23323884087122c364cc99e1263328f89b19e8b838a7229c45)
(k 8 25 0xa887f29e5b45caa245cd490f13340c47cd71b61b61368d99e2c6c88a8ac24085447f16447c69043a3e10e23c6d1ae164a71510f2144c90794e423e1486199e29cae9173221a41106487f23ea88c717233c4b83f9161e48b95d1c418c40c8d8cb1b635c2990248c5252b0a2104a39392161c49105107215d3247122e1284893329e08da9ea8a6e1e4ac8690e745cc895d3641c41560a2af9711221c5331865b44e56b0f348c4dd4f11e2664b91b18e1ae5f9031331ae51ccf14f045b5e998bf36a5acb693918e30c918911bd5107145c6d86cb5264513)))
(br 64
(k 6 19 0x47cae865a2e16e45d1f24c48a662dd3d0520e445c99a9a1bc3e8c4a12266698b089eb328598110309309a584488a335c8d92318e33d512e40887382c99e308478a499e0c22c9861272ccd9)
(br 91
(k 5 18 0x11f29e29c5faa2664108d30fe2cc8b8250d24988710622c4b8cf)
(br 56
(k 5 27 0xb34cc9192b23ed18c30b32fc3f8371a60425c95924e43c738971460b49c9170ba488292121141c851)
(br 54
(k 5 21 0xa98b926e24d3d082186bc8b94f4868410fa28826a924882113d0b43d8490f24e43f8d907225c228c7)
(k 8 26 0x920635446b88713e43c8b92324e2e48f830c5254921e8f87997240c6b8ba44c4d2462562c851146d8836d49574a683cd492ba44c29d271b648c8b8a4a66192618679466491714e39c658c31a65bca99515346c82d0b23082c8b919e29c6495d42c1e630c9190b302614cc9a913428ab24884503cd4d22654428c3d2460e68190b06308469857166498c90ce1c80f34fc9b95729643d1f1b209f4dc3b8b91a654c678492169988f14e4884cc8788f14e48a461229584512e5841ca7a1275242c83cd37364899a911e9c8a493d0cb29c6d86c84d0b646c4b8731a64e4848292c25584f4a71e40795244d174208110f6062128391a46381a43cc5f8349172ac479234f427c5d16d0ba9c89e99e364a889e8b210424c7d03399239c6785911e29c610a48ba3246d9130a242c2c8d943433c9e972488a318e0447f))))))))))
(br 186
(br 92
(k 0 0 0x0)
(br 134
(k 8 30 0x14b33d5735cb328e3cc6593f0915442d6a893b2465c5c1052644b48244bf52429c591791a42cca78e21ce57844c858f32d25f885a3e5243cd1b09f4ac28ca726636c9914f0f2b082c24a9492cca396f13240855d131b66384592315e2fc6589f1b63cc1e84914e524116544e721632c698f3244b49762f25451914f12b5445993b216262584cf23e2c2bc8a793b2a251d5d266176979b12322a26d8d32c42c649c9f94b18e858bca3e5248cab214e648ea15432c4ac6b8995443656124e4bc8c9491e66857d0538f31ce33c698810caa497d0aa6d4d08d91628b995)
(br 74
(br 141
(k 8 25 0x39c7997b19658c8594b2322e69f8bf2fe49c53c9da8e8f9230bb4bc296a694727e53cce859166958bc95140c4ed710cf58416695a8210f2fc439630a724c818990f213617e578a32ce4ac818ab14d2ce1325584597e256a09ce3a82ac7514426417e5d92f15e43c539b24eca79032821648591a1e60cf19c498bf14e6c88d2124ccb310b32c5b81cc990f2618814c40ea798b72564bc988912824cc658799b2898248792c220404928248af25848b8eaa481663cc5d8cb18626531364919410c39414c52f2c24643cd132924ac2891724ebe86790b0751e47396714e15e658811514acdb)
(br 85
(k 8 22 0x4b99e2dc5f8af0d749cbd84cb225248c8c8a2e17e8192b035a3e7992303997d1666b90b0af3cc930499ae6587992b39c44c5b87124e3cc658e72464ac489b613f39c9383993242ca706b12646879895a2e4249d8535034c49786ba1648c2566b96332c4c445c73a9a5e44c8752a213132c8d14e0ea5359147c12b2bcd70af504a88b30af16932d1729630c2cc65a1607355cbf20648d1336423e798812c69e9692b66a4ab855d2f2668997d2c22825852b2922c29888ba766b81c4d71e6c889993e23e6184fa4e0468aa22c84a3e29cb08bf23249ce70ab847116899b62269182053140cbb)
(k 8 24 0x65ade28c45d1f2a24bc938710a0a624acbc9192ce53c8f94d39c28c61aa608154cd708f2fc2046904f91e4882041ae4094644cbb36c23c39c712bc19657840cbf23c308f202a17e30c8f24e45c8f8af33c4ac2c94d29243c939190af47c9892313e40c164c30a21844d8db19e4c81c8309260a6aa625c6d8670db424899511ce0853d204584cf2dc1232dd532f22444589917e4c461a1614135c87a1248c424a78ce23c9792722e409c91092a6da8d491a6841e632ca591925e48c938db54c19c478ea3c8a6afa5e42a66baa218642c3915e22c2ae4092b2322fc9192f23e23c8b8e610236c912cc1965b84f96630c5d86192247ca7)))
(br 70
(br 141
(k 6 25 0x29a5e4b092726c878bf2662f2a48b8a9649c26c6590f24e5d84ca5e5ec36503246988a4a8e4ec47d4f0e7544365090f344c47d0b0c92cca086588f9ce638878b11ce1ce1d9270cb42c639b645c4acd3)
(k 8 30 0x5788182644da1e6d92716f3cc3cc6d8589ce544848932823656111744c698498989b21b24c8cb146184d70f347c8f08322c26c410a30a323cbf06922e4f844c8b8f32a22ec8f23e42cb308f19466c5f842cd71ce1e6a69515bc9395922e4249e8b792622c0a4488fe17e088738820fe5986c86c8771c4938110825d84894e2063cc859172c42625f94113615e34c95a6604447d3d08217e858b30599225385f8772624f44781108249c5397623e5bc8b962c58938990771fc5d82952414c3385f91629c6990926232855d131964f44f9492462fd610b111732c5f8b32c248c6d9131768c95619636c6483b1462cc8f89f0ca2fc5917e20c98a5e55cb094b2a62169d86b0de53c9193f24e22c3f88f21e2460ab0f281a625844586929c53c5f9412261dc3284114622c3899645c2128591721e52ca792314e8f8309261467384c4ab2ec27a8194b1462ac5da922cc2bc9e99214e35c938bb36cc7))
(br 88
(k 8 26 0x1d8c49314f53312e39c9796313255c2ac6d94eb796906848f06728e73a6242d6112f08b89e9990219e2ac2ace74642063cc85a62a6853a4e1364184fce72c2958658b2067584b30b78999ce36c418b313d3cc49db125e47a9e11e11e678d325e42c799171272ad5912705cc8f3cd6f0e2264ab92b10629c6790b1668f8999171e62cc45d4f21e27a6d8b1a5e5a4b09272b24ac69aa60825e438855a561cc8c94f0e75855113b09b0e732c598738cf05653a626c453d5128e0675749781d88ca1e51ca7a9a54429d0b0e220c23c999968f8d310f1ce2bc69a5645d1b)
(br 176
(k 0 0 0x0)
(br 64
(k 5 13 0xd6559662ec244e708f9666788305d9224782ccab27cc888991731c2266b8e204414859)
(br 76
(k 8 29 0x9593f44cb89170d655c9e97e52c9389b19e51c2e94f1534cc23c4d9e6164262464af2668d873a4619e8782aca320c23c9f05599e58ca3953266818898d742c11e579a611e6d843c99a3651c8f90b1ae4f44f8db15653822c4984994e43c9f9470ba5ec5f9ae16429ca311e20c44d5322e524a794b15e48c2f242d3d29614ea38771ae45c9394929a54451871156364679130b223d031ce23e8d89e8d70d742cdb31c14e2088b1b644c478a682914e46c698cf23e1b64795e1361d82094611e358538b220c73)
(k 7 27 0x22e3162166b91711622e698bb133262798e708b2fc9195643c1ce5593b28e49c478cf05594922cbf0bb2cc22cf30a091933d4f0f34cc64867a2621669ae65ec9192f27e1b4a586f29226ca38712ce25c4787725653c658e71e62fd0f22e8d823cab09b2fc3b88b96623e2fd0b09334c39c6b8bb16665aa626655c3388724e5bc4b86f0d72aca788594e14e739b60ab23c1bc8b9761ae538a30532cc9f)))))))))
(br 88
(k 0 0 0x0)
(br 194
(br 74
(br 166
(br 108
(k 7 18 0x26e2662a8672bc538a34ac4793b27222e43ccb0f32cc27c599270b33cc848bc9914f4879ae13739c9e8b321245c539391961244507996640815e6ba564c853d2b21e27ca388f2762cc659792de4e44088b9e66188b91b1e66783cd2b15132c618bf19e5bc8da1615e1393ccab34e43c1dd910cf53c3ccb30a342c4e4bf1794dc2accb0c8956958388450d2244109391024dc4113d13253c5f9ae15f644a892717e5cca190f2764dc6590b54d1f)
(k 8 30 0x858b31963cccc8c32c69e89ba265644f94932251d3321e1e62a24990b15116467a3e2a6618c3a2e6a45cd212044cd0311f2fc4f4af0c35f412845cb71990925790b17e4c84dd131d94ac8b99911f644908c8a06465b51511ce23c4acab18413e28ca8879986352579990e22fcb8a7a19e8c9212161856f109137205610a4a5643c61917041264b08ab29c938a39330e720d1b01c9514dc558691ce45c544c323622c289532441845c43915e4244f4b896f20646c8c8cb14e39c619092b2a8af21223228590321e45c739792325f4938a715e14e5e51b116584bb))
(k 8 32 0x1174dc858a716f4cc1e56d0f31b62484c91e5c43649c895a661ac538610e755c364cb0992dc6d8ab93342c114b32342dc3cc5b91a28c568bf13e36c0fe3998629c84a1e10f7444f861b326d4bb0612a22124cc3c9c90c26c44c8ab312e29021b255ccf4f4b09ad17912f23e19648d132324ac48cc32920cf1562bca494f2c255cc190339c8580944cabe5e42ca2613e8c8399374ac4789795929e39d714cd5104dc7984c899852559b223c979231c44cda921e1e4c892b09936ca4a72be8998a327648c4f89719639d37206a88392b26c4c484902b53311f42461aa22ecc49d90c240833d51084155b5352644b8981071256b489183cafab084f5374645bda117d3641022a956ca85f4a39590fa6b91717d27a739271e690812623e738bf0ce0c25d8b1af21ce61afa40c47cd91372765c50b544878f328e8d80d70e473aa25643f8d927219c4086921491))
(br 166
(br 140
(k 4 9 0x1ce959b644cac853a4e1fc9b89d9514f4c88b9)
(br 108
(k 6 23 0xa733251c5189b3161f49b8912162166b90328654459848af22ec46829d1b10635c39d5309264429cb712e2c861852086234712c223647cc708f156664be8c7092164149912c22dcc9)
(k 8 25 0xc28f9561228d9472a613e9d8c72ce0c2192bc8990e729cb394723433c8b91f2b254d5f0e728e35cb394315627c638654844cd7b1365841854f0af43c5e5490544654cc458af0fa1dc4d90914729ca78cf05987234c818e721e51c339229b99111f14e2ec38a72048af230a4e0daaa231c991020e50b0488931a62ecc18a72369995918e5248792729e26e798e72424ecc897230e0c22a28990b14e5dc93a6643cb591717253d2b024c5745cac9090fe55c23cab35c619511b653c4dcb795f44d3310358c265390bb3cccc81229ca6e59ca389ba1e3cc819572c6544cc99e1335649c9990bb5dc8495132258ca78db29c0b944cb890f15699a160c220ca78a70a32644790f151244c38c313715e2eccf0bb39d1f08582c9ae5243890f47cc71130899092e4799ae30c2cc8d1b631c8190b4853d)))
(br 190
(br 108
(k 7 23 0x10254489a3e59cad89b29e0f347c8ba6e6b91b08d95a2045b9ce1764f879a4617646ca70a8a663ccb30e731c544c302908226614655c9c91b47d5109b49c6399e26e47c91a161aeb08a891343420c919272365c49993243c44d03)
(br 188
(k 7 25 0x13326e25e54cb98e71632269b8ad20613335d1f15d2a6cd858d2f50c44c2668c8e72062b453a5eb889987f1262ec619432e279aa226e425490c713746c858b92ba43ca996f0b926e999172865854f15d49c4842e43992f1ae43d1f26e2e44d13733c91052024244ad0de89f2445d29e122a48db11622e2286991a09485869212ac88f8269322e50d)
(k 8 29 0x2924252f172234358bb2d2574559732c250ca98a1a46184b88a7851a122ec4685938226e5c8610bc488558b929c2e50d10b3365ec4f90d11f564ae8872a622cb89611ce3cc9708f8b24bcb89320e23253908fa46619491374844e4699431b62648d94923e3cc818af1ce30cb1a5618653c578b72261766b8c72be34c818a7a1622c4c8cf382584a48c623e8c8899265c91f0a23cc378d31660de6d87f0821642cc379221ce3d84885584d2b4810591765849f12f11f39d0914f13e54c97a1615a144498d311e524a18e72063cc9c84bae22ee3795921a244cf0288721bc36cb313e2048d05690223c4f8c915e33caf8568a245827cad19e6186b8bb19e308858f31560a995a499021027385c9921bc22c510252343088f98621a3d8db07f24657c5d89f2726996e13e1648185c99e5385695f1e435c798578a747c698db0e730c3cc6b99e4e4994cd51)))
(br 46
(k 4 10 0x1710f329c4f8b32446d89b99e1e6998d3544b4961)
(br 214
(k 0 0 0x0)
(br 134
(k 1 0 0x139)
(br 72
(k 4 7 0x2e4b343ca70671846523639c5d839)
(br 164
(k 4 6 0xaf102194104bb0c4b190f0825ca7a13247d51)
(br 176
(k 2 1 0x44c8d)
(br 180
(k 2 1 0x30979)
(br 156
(k 5 16 0x16f5cc918ab3221243285d9b243c9b981059564b891a134d48ad)
(br 86
(k 6 16 0x2e51726658c2e50b2265c444c4bd3754445ca70812a654463a3e3128785cb2220632a73a469e86ba566044dd210bca6e46cd9)
(br 103
(k 6 14 0x12f1132a28994710943c9b89eb4e42c90a5e32ac89725753771457521082084409913022e6b89472e53308347c9391b)
(k 8 29 0x7392111f4cc8b92725e468992b243c2b250c8d464109911210b2176544f31ce43c8587937244cb793704992f545b10e7485331636642e47f1b20622ac9d94e342308c884bd332262ac308ccb0e3655126467c9d90f1ce4ccc5a2e0b25446490f05934d8912338a6e4a190b1ae4bc8f873a4236c38a9e468213521990c4242388492160b21c47992113339c9b86b0ab42c8d2e4618499321fc2644694e3642345108990b156328d31844faf219210b13240cd722e14e2ac8b9ce51c31d210e21172ecf315134c31c738d61fc286919730d659c3f87394e266699910a7464e484171439d0f0e7084b90991843c831c8d3657115d1b634d09039d2302966435cd90d742c2e51923e0f2538879b6468f3186425594f45c41733cc4cc5795f35c248a721e4246387990f42c4cc45d794dc4ac91b329e8b88a72162ecd3151564b923e36595))))))))))))))
(br 134
(k 3 3 0x179504c0afa6c461)
(br 158
(k 8 24 0x87a6635cbc96b21244ca08909ce1a5610408678d9585332b42b49113326423c5989212b584849232f2264a791916e4bd991611b2578bf45c6799918653ca59192465c4958711e639c878408e658c488af1165d88b90f29c2f6878f327e5449d8af47c5c41b4109b23226a46454d26656481024af2309190f31c44bc5d9b61b540c1c84923e644a716f27e28c5f8f30da22c3486114e2bc750cf22e1c43384b9e648845c798af35c3a88ba0636c739962da58c33d1314e504ac93b1761d5611033164bc6da4622e6442647519648c2ec71232364932ac62d0b09715a2cca08a30cf43c5796116125645c8991f4cc3cc9197e40c33cdb1992642645987115a2fc4ac9f246664a79a928236c51a160e60d6a88af15abc84c92b35258c8b8aca1e5e46d99929c1324984099e32c818f314e5584cd0b1b622cc49230cb40c8b83f8a719633c569ae19e42cf324537)
(br 166
(k 8 25 0x3d26eb08cb2e62fc909172562168d91f14676413267a323a84c8e22ac2a223253ada53c2c9172824cc6197d2b2488b086fd2b2c6a891f3b21c4d29570d22ac11352724c8842c7507547c1d4112b66045793303a922a8909226585790751b509fa9e54579232488930cf36c5e51715e424c893316e1c899860d33544811611b5102a88a8af2644bb08191b2164cc8ba5611b15e959812c21e49fb2236a1cd7908da565e59916150422e9590a2564088fa760e64785788f19ea78b093e29e5b57d12b32c1aecb94317e2042093b5bcd9)
(k 8 23 0x1229b82ad135b45f5611332045e50b2b61849096d5f42a8af2126c4b48413421c9910559b246cbea561995f519504b89b50db1c14bc658959ae59caf8b6aae2429f97914e12229e818cb464232a19ce11b14e52c45ada28299a6e1ce9186b89799e46cbc86b9568586b9032661792b51b24642c95830a324c8204bd85918652caf94f44cb093327e46c918e73655109b9235440d74dc498bb0e252c6d8e721e56c7990b0aabe8452c2bcab21965448d9b529e4acc09132d239c46c990f21566c9d9099464d0839cad13e2bc5d94b24230c6592324e4ecb994f16b4ac8b8f35b45448f21e6451f)))))))))))),
(br 137
(br 97
(br 135
(k 8 28 0x31c22c1aec7a76b089d2ea2b2a196655c5bd731762c44b8af16e0b140c6b87d2aa214d6aba5549993f296214938b72be5086389d2956115918e4ccc78970bb21c5bb16bd80c46553d2745442955931c31d9916ec88a597e13a2b2638d326c3149e9554e440c9cad62f24ec9a9e60c1af652c528f32746289906557cc896b0c2be840c7988e0f32c262ca896f4e48496b2949aa8e0c54f4508a505f3cc3c97d11614c5f8ba1ae0935ecc89550fe2444b87d09726c472e62965f8728622bcb58bb28e1749c99e16224cbe8a52ae2fc5b8d732c14c4e96f48c24e545352ea194278c713b2cc9f9392ba22ca58bb19623c5b8910912762ecd714221462a1a04c9666b8bf17649cc09711964cca593f2aa2bd2b09a90e5e48f93317e2dc9f957296296799a71965ad1b)
(br 143
(k 8 24 0x5cc5f8239566b95517625c1d5390991dc55cf30470ee5782591e09d08ea996e047272ac99e02fcbab226b8a99e63946795f0c4aaad60a52b26b9552722dcc71730fa54d4713f0475bc6387d3162bc479474ec0ee5cc310c733caa94742c9a82953d2fa40ccb14b2162e85f8f346c9187289da8e3ccba8650b12dc4e45b8e51e652855a460fe4291b08f2ec9a84b99614a4d4a109d16e082528a126a6389c9232b222cb58cb11e0d4a88e518e2155508712e2ec3084b26652c4c84c96e2148d9271ca6282bc7515615e7294b1166e48d8bb2a22b2528a107555432885244e3)
(br 147
(k 8 24 0x34263ca133655d5331a5f44a8c51321ca5289f93526655ca193d33661d770e557c40c4e91b19e264c697d2fca58b70e34acb58274e318aa08bb8c75fc2fc2fd5b2be4aca596118e5acd582999e50d4702ea8e8584d8bb23628c2ec66d1b1614ac4f4ab0958a23e95e0ba46c5590e13a5ed0b0af51c4f47194708e42da712b2d611c03a23abe4b84fc4d322a589e97b2c22c48d99e0ab54d390b150cf31530e351c5d8a112228ea58c52be4ac5191b2865fcb58954340da4e97b16117e4343f96630e518bb13507c11ca508189999e4f42293a5ac5d8a525427a5994b1323c85b84794619c4c84e9565845144ca1a2ec3109d0472aca10a511e28a9f89fa4a254678ba27e4953909528e848af9352d651c2e9390fe2a6b98bb39452c5590b2d614a3798e2ba4f4b797d0859562dc798a3132b9941314d70af1762be5b9a718e26d23)
(br 145
(k 1 0 0x13b)
(br 133
(k 5 13 0xac9551263145b8bba8e4ac508cb18e3cc528528cb17e6b8bb)
(br 87
(k 5 13 0xae94a38c2e97d4e434cbf2562a64b89f9e65042fccb13f2dcc08bb)
(br 107
(k 8 25 0xea12621c9a89fa7a4e82449d23d3f0f35145094a0f6b384108f1dc27a4e96e2953f26a26abd8a10f65ac9d8a32ce5bc991612d66f4658a31fc2641c43f93acb89f89d4ac52c5cca5a7e86834d3f2965ac4184721a63827a52a7e1c44fc508ee2744fd4b08228e95abe13a244a296f0e25544a8274a52aa4c8c755c51cbb15f2562844c8772aa514b305f27e5046388524a5544a96128a5f44fccb2d64e4869352ac2cc4e8a108e40cc783297631c51c7f0b3174868de08f54c50d4708228e8684c88b09e28e869ad0da214652aa0d2ac8a9865504294458ab5f40c6518ab13a294a08a6628b58a99254e47293507a254318870ea28e52cab8c20ecae89709f9466284aaaa0ba488b315b2ae8196f13f16c2647b1352acbf02449521a59c2c9465cc9989719620c318bb0ee2cccf)
(k 7 24 0x62c4c8772ea6788316f294958bb1c62fe5b9412aa57c628bf17e9c84e92e5148d8678ba0ce7196717355c52c9c96e12e4e4678ee13934c9b10a1461a628ccf254564ab0a33140c54e4958e50ce33cbf0c427434d9131c26ca294a9f84e8b117e5dc4704385d4fc4c9671762cc329e61474fca10d32562ed0d10310333ccb))))))))
(br 132
(br 46
(k 7 21 0x14a214d318a1dc38aa28fa1644aca52dc18a5b88b11a4ec509473bc32834d614943dc2bc18cb724e1b4c52de718858d732c25e3bcc51964ecc096f1ee234579260af1ee194868872da35cc51d432d0f05094531495122093314314a306a15432891025cb72645792f246a28731455bc4a8cb2fc2943a93b10e24c858d717e5d83b99e14a2ece5)
(br 103
(k 8 25 0x578710ad4dc732362ac86ad612ca288f0ca24a2d63dcad21628c938b590a216338b5a82164b304c88a5f8228a20ea3e81d56b28a4e82fcd70fe32c778d321e1683b83895a554778aa8b20e2428214d721649c35d2f2cc2b43121ebe81643dcb30ab5d44795a274554bf0af51435cef17543c54c479cac78728af0af5148d09289b2aa598751842bc729452a65544288f2d656ca5a8e07d2de24c7524a5144e89724e39446857a8e638879470de42cbb04c8929451ee1cc468cb24c4790b2a62ec5546f5f41a89d2761f4d694715e1a651ce5026cb3264752441dc4e87d28e0d42c90f1760f2568612ea154b7)
(br 91
(br 78
(k 5 24 0x1462cc3695727e22c57828956084c087735c51c6721626c4ace32460ce7b8a3a4e1ae8792518e25c568a5)
(br 40
(k 7 33 0x628a093621c578a31162cc209065d43395f25e42ccb819ce351d7d27a1646585097618a3c8350852346989e9ae11a3b83145095f21aca8794ac2566285a27a43c298e318e09b31c958d72164188b0da34c658770b2154450c71a61dc4684136a674c690d2da12c168a135a3e87784d11631cc985509335c64d2b2961425d82d0931143e8595141a626c6390632c6ba4a062a1a38c9b8ab11e1fc6b9751a622c46932514bf)
(k 8 30 0x10f08f1642ac1c63b93231c2c85296626c168ce0732844d8da0a50b3264d31363bc638851f4296528551de26c718aa98e142959750a11b4294cb18c31c4187d0a135c658bb0da4382646d14a2149795f1760bb19c6588f10e20c7704f26d250108b19a61e44c94a43c42b6206918e4c88721e35c4787b21632c458b31564f42a86d0610fa4283e90b11e4bc9b0456c45d83910f25610f1846b17620ca53143145143e9424981a4508aa264264a508a214ad07d11a6042652712e0d21f4468970f622c4d91b11e044790421cc1a8590da154554ad10e32c6997e1232649f90a43c938af12e51c518ce24c1a4ef1ee21c7189b18e32c5d86306a0b45f838c77b2a1e4be850a8e09322cd707f2fc2146d1766280a8721542c84b885136124168252ea22c2a879132284ad0451f441)))
(br 85
(br 145
(k 5 20 0x1c5511c65fca99451454ac488cb1516c419c930f757c18a2b4f74dc47d4b1a650c294e510a49c5d92f)
(k 8 25 0x97a4eb58d32a611c3f88711e4ec5d8964fc49c3145db224345f9de18ad381cc4587510e4ec4b10625cb78bb31c38c6b99618f13f5f4b59332aa2ae978e6254aa96b26652d6f35c1c4af16612f314a9a820c735cbe93a2969b89107111e2344e97e1765686394a2d671871a7632c930d70911ae6589d25618e568af12b3146995f2fa2fcf712f2de5844587f2aa28ca58f713754c9d97f1a618e2953f1c657c9391f42c4dcc881cd6b27e4cd410c557c644bb2761574bcc884524a51463ca0b4e5dcb893b684d981684534c3bc6394a0d74bc5d8ad26649c9f9555f426e97a1a14a7b8398770930ef65cc71ee5845699b0d72bc24c950b31ee1d937136a989d8d723e0953dcc0aa634c35d6f17e658a9851a765ac5d8931a62fce30f72a64cc314afa7e4ac9d8b31764bc9391f19138c35cd342c6f))
(k 8 33 0x5783998e54c31d231464dc9f9270d311e1891f0ea21415e7199621e21e698592be274a29610ee54c418639c64ac428cb3dc2bc910e518a1644e9410f62144189791e244a58bb15e4ac6592723e1dc3a9532cc3149312f1362bc508228ce23c4190f13b2cc1dc9310f31c4e8870639eea384a8b3244ef12b42c32c5bcc711e0c4245270f650c5987b91624c9790f2b43142cc4f4c734c3e94a4349b89d0fe22ca58852be51c9387713b2467b89707724d0f11a28ca982bd0f1d424c831221a6858859ae0f742cad1451ee9582b5550f751c6992b12271834cb31ec0d711c6f10b0de188379c63bc7b83dca308aa381bd2f2bc51d0d09528a4ac4e90f2964342b4e324e918a38f70b348c1943e94655435cc712513c4f4af1473bc932fc99)))))
(br 153
(br 133
(k 7 19 0x8b28e09133cb188b1a65cd550b7294929952ea0d757cb387757cc794133cbb93b0cf34cbf86593b2941dd4713224c2b4b73dc16133cb349c23c5fcd724e2dcc506795a2c4da89d32a514419471322dc4587d18a34ccba7e2de49d2b06728e33cbb)
(br 157
(k 6 15 0x1d12ac38ac24344c9ee1cc4e8ab8f734c2acbb0cb2c48d9030479764f4ef23e27e43c778ab1591de7b8b5a1a1ee26cb7b1e1754344aa8e1415855509346ccf0ef0992ace3)
(br 163
(k 7 20 0x4aca59ae3364acf704792533c4ac5132c162a299b3165ac9588b1de4a8458b12ec4dc67a1e16281826c9d15e2ecd3146778bb12e34c8190f26e16e478f70b726c3d89515a244650ef1ee194658b593a284868ea16b2742ecb10ca7284c95f38c69c4c8cb0f718c3a96f1765284ac5c4e311e2e66b90f24e5b8d317614a3a84c8f657cc5)
(br 119
(k 6 18 0x14233cbb21a18c4e96b2b233cab96e18cbe96f21a22cd709d2c4958e315e28231e7198a34c2dc9916b24c26475)
(k 8 21 0x1831ee714d987512a55c654a506135c9b96e46c4899707734c9e92b57c554afb1e27e2e82bd3f1755dc5295b29655c930b08b086795aaa9970ee4ac9e97535d6b16b25658d2720628a71849c7b96e2a46583594a23c3a8931660ea9b8af9a66282dc7295526e7b91f13f26e6b89b95e5bc1a6558378d335c2ac459251554dcb70d323c55d3d09b9aeb7abe16235c34cb70d72943a8911832bc4a89d14c1969f96f26e2dc930244b316e6b9753166dcbd98f0b323e67ad61562fa2dcbd93f1266b98a07515eb095d2de24c4a9972e23147d13d2d62a49b8a5126314c7a062d6244d79272de4fc4945babe16e699c6ac855838c478b35655f15933c818afa8a46c868cb15934c49976162554be97532a13a5794b16e57c5288f17687893852cf71a6504628751ca2ec2dd27256af8b7a065ac5f45b87d1162ec6595514a5ad0f0cf24c7b)))))
(br 146
(br 103
(br 72
(k 7 23 0x7b9629a8bb15e05fb025e53546c9c9970b15cc089992b25041dc2fc7d1622bc9d04caaa5e4a09472b25cdc51591744289a952162d6816b160ee2c4088bb16632c2080509a264398150babe8378f72ea5644d55d17662cd094138a272215ad2b417e5597311e3cc2fca915a62ca99471752743486f1763162e893ab23285d44dafa2c545)
(br 48
(k 6 12 0xbf08a17e5484d09e15460c9b0a91f42c46b43e952164638a61523b86390a10a5cc2cc7531a514be96117632c3ea820fa264d3)
(br 88
(k 6 11 0xb31ec698bb05d25c6582994613a568ab05304b274378a31321dc730bf09d1f42087715a1c83e8ad1523cc3a8bb16e5f49b)
(br 84
(k 7 27 0x604512f21dc5f84d1cc3793f28e26c578872a62eaa09450651a4b09550fa2140f724e2094127e1243dcc71144fc9398d144a297935a5d59527208a1f4329793221dcae9750a26b41c88f0c4ac86041f472b2a208b31611c4bc95d2ea6b424c4c90a23c1143114b5645f9470ca05688a264714d4150c58390a69a8af10e2143487d3225149c9412745cca587d1322969c886b1a5145d)
(k 8 25 0x39839a062ac4d87b126568569ae23c126388992fc10e578fa0f31c4208b20f615e349590a67b9390f60b46b9030e634ca294b0775f4348ef1c49d073045274558c711e1f42b4991de088568ab2be4349c855a961e6b99031a6139132579361565f8420ad104850274bf156388720820e6389472ec3dccb031c8d93f12e49c5f9391de209792ba5d4569321641f42d0725642b49d0ad6b429646c4782d15a2ecae959195352dc1a63b8ba0ea0450de568bb1c41fd4b07134c4ed610ab0de1c849c450fa2a82290a0de2645d8850fa3285fa8208a2c85d2cc1643483cc4995e42c5583997e35cad0ee26c2b43293223c2647f0732142bc7d0ba2e610a264ad0ee15421c671ae15a5784c9a61fc3bcbf09928c2e96e23e6583886b89d18e1cc579322ba15e9a93b25e32c9c959282568d32cc51)))))
(br 91
(br 121
(k 7 19 0x47d7d42cba95b2aa2ac60d5d2463dc9c85da9623e1569f996282a284794124631e5694b28a25c598611063288fa361ee1ac569c62a65047d0ef26c38c7798f1ae47c1c8a532e2842852716662893947296514b095323657c5d91f04619573)
(br 67
(k 7 21 0x2897e2b449ce323628c3e88591b16622c5598e58425c4587932c38c610ad26c1326394b28225c939232be7b84c8d734c19c8d8ba07d0b27b8bf9a638cac83b1de0c26b89d2943bc51ce33143e9322fc6b88f18a1cc308a30ba2ac598af0aa164368a520c1a419c612ec27431c5f82903a14ca28418fa2cc569390611442b49d1143b83e90a1745d95210618ea38699ae16435cad0ba314a10bf0451f47b8cb11e2942fcad0ad2ecb1)
(k 8 28 0x6319515557c2a4e33dc9392f18e1dc57cef0a92fc20c5088513a24c2c8c719634c7301fabe3145089d35c35c3187b99631cad0bf26c8586b822cd727e47c51a965cc638e310b1f435d5510b60c22d390d70bf22cef0d72162b4718d62964e49190b25e644aa98b0e60ee718c734c1f4af0ef27e54d1b0f71de28e5f9670fa5549b26466c564852ec58c51a7e55cc190b0d223c50833a4e2ec5785531a6b81dcd7294aa9232722726987798e32cb982bc833dc2fcc506738c27e7b9362724e8a984e5271966b8e32b4ab)))
(br 85
(br 95
(k 7 20 0x3392728a46c5991f2961c69f830873176dc8ad95a0ce1cce9aaa27e504ab94b3dc9c87b89c95d2be2ec8588723e33a461412645d9272e652c9c92318a10e5498e12755c1523991b18e8fad61522c43a8991225545d9de0ef49c9f92f26c4d48d8a311e21c338b30333bc91846c673dc2ba7b936236554b9b321ee9f83287f31c31d0b5bc4e49793518a2b4b587340c47ccb)
(k 8 29 0x13f32c3f94124635caf8a30d759c4d49d8d70e29f97f3dca99030e534c35caf0a51ae25c4da5e1c68f87191608538d270348712bcbb1321232145796b0a2264698d7142584ef03392f2a66b8859ee22c2696b20638c778d31323b826ccb14a4881c4e3274294818ca2be1534fcd71e640c7197f0c61c44588f2b642c4fc7b90311e38d1f24e48c4c92f2b415e778229961964389b12e34c4c89d2c40c2b08c51de59865d792761bc54d7d1575042bc779ee28234cb19672fa5e4b78774fc3dcb79af19634c5d8e52ae9183785295e49c81ae62ba152ac9751764fc659552762fa7ba3e23e3226b851272264b98a520634c9d25e0e62767b8b59572de4fc9da3e206978992861ee659412b45749392f42cc7))
(br 88
(k 7 20 0x752bc3bc8309326c5997621c6590b2063ccaf87323e52ca19965ecae93517342c9d95b24625cf713b4fc14c77a4e2b454c48c97abe69cb08b092f2aea38aeb724fc3bd390ef24c34c97b2a2724c89ca0615224c85855136244729611765744399513aa297e23e1de3cc530532ecab96b2be1fc8d847a7656c3dd2313b1cc51d450f742c3cd2f0bf2164ec978b30e65649c8bb34d55)
(br 86
(k 6 23 0x1c626c4193249c8f8e51cc1893f13b32cc730657c5788188b2fc9c8a0a8e17e2aa63a460b32fc7b04e9ae4bc9304fca1932639ee09b2ba63ab20a131c31c6712660caf9271c6b088195346c31c9d8af2ec294f3)
(br 78
(k 6 18 0x188f31ae2fc712821942c93b28c28981272206ac852ac226c1ae4c9660de698584d71752fc28a1621c14a5992215e3d8a1)
(k 8 31 0x1270ba1acaf91b11625c7f48c9b21a0ec2b89c95e46c51c6528c3988f06f294990bf2161cd950639392bc859470c21449315360c2653b0c720c2bc871951361ec2b90d23657c4183a8aca7220ca531411b34ca528438cf3052877b2a47c830ba6b4498af0f315e20d472ba1e6ac85f8834d481852a72548591ca2760de4d89710e2c66388f0e242c5f97614a174be8650ee25c24c6397634c850498652165f90318a34c508852762ec799ae27235c8f85f9ee40c1ee4c9a61aeaf85909320c5548f92742c9d8aa92f1263bcc50d724624c9d9523941d4a11761327986290a59813b19c298a32c642cc713b2ec2ed950bb57c8d8779c63cca517eb080ea6b96610b2cc869552b221cf720654c8f85f9de17e578732e638c8d8719764ec7986b9424883dc2bc9c98e0ee54cf317640c6b8a2a162cc8d94a2fccb)))))))
(br 160
(br 95
(br 14
(k 8 22 0x6f3dd0b1c61fc4e9324c9912aa48849246254518bb15a558cb1521222a45d04c98e1fc568c60fe5b84a8e61562164c89b20632c3a90e18a6985b8a909b2ac2dc559ae514658770ba154264750a91cc4e8ad0b22284d8d704c9462a4830a91746589a8e62ec2c8ad0548ca1542e9222ea554eb85110e32c7514c143184628752644e8ef2ba25c25dbd09955439855a062545d8ad1964982745137a40c9b94514549c5684c9a664440d5509d1cc658971762a4cf)
(br 105
(k 5 18 0x35cae8ae8d2104c08870421745d13c3687352cae88d00a6342c8a240c1a4970991841a84c92a244578bb)
(br 1
(k 8 27 0x548cf2566546b8cb31a5c42ae4c88712633cc08210ea1329389720626a9e855a56634cab7a2ec264ad06f31464432cc895231c8187323648c7b8228550423dcb70c72061ecb59571964b8bb55433c0a31f44d8a90ce4c8730da21cc512219e4d88f2964c8c50fa1fc399230ce1742a47b0b321c1664887b24c650488d710e2bc3e9320941c8930ba19c3991a634244678378ce35c8189314c4d55504c8fa35cb706a16e2a8bb19606a5687514416e378950825d459)
(br 98
(k 7 20 0x5742ac6935c8d8e302acd72464c89316e38c5786d0e608a51ca914432aaa8c728e7150b04e8ca084599c50da4acaeb5a1522e86b8951d42dc4c9de16e1324b8c71663bc578930e6eba965743491b24e1cc5788b12e26c3d8ca8821d44389313a6344a8611f448cbb)
(br 58
(k 6 16 0x75d3755456d570ba51c9193206e8d856a4e3022ac4b92a0624e84e8e62aa818bb0b252c1f4244ab15e18451)
(br 84
(k 7 19 0x5c4d7144308ca6543dc950991042e232a8e6344ac11c9904c84c96e2287714651c128228c20b44119e14555095132194ac8ab8ba12aba93507b92a208aa895051195c50229ae438aab1a146678aaa8e3385597604520632d3519e23cba825135194ad1470de0cf12c2b8d72ac3792f2ba1cc512469a89712a5546585d0fa1561c87b10e4881cc831222bc3e8cf28e16e6b9ad15a17435)
(k 8 29 0x4a40c6b8b30ba2ac3089d0e618e0c25ecb193f0fe24e52cf71c657424473144818ca11a2c83506f1545da8a156568554d713a40c951553bc6583dc368ef2aa48835144ab2f64bca38af0515741ae4c92b25e21c6394742c2e8084a389b2161fc992aa3dcb70e61644b8bb0732b404c86d15e50c5bac64f4f725656caa95d0ba13a398a20b73dc7792375c4b8bb10e1b855a0617728e0cac09370aa5545106a48c978ef2ba2bc3985911a0dc4b8ad176498aa8438a22ac5d9c61035549510b32d3500846b93231c559b527a6547798d49cb892b0651cc4b825c65244aa86ba062b42a8bb6f40d7265350b3514c88870ad1046587312a1063085692e13a2641dc568a232c4b8950995543e9222eccf)))))))
(br 76
(k 8 23 0x2ac772dc978a2a566b89524e3dc1a6254771666782e26b9552dc8f0d74dc3a82cc5799e568d38d326e1d44a8a52aa1a69592351c3cc5b88b25619c419360b72baa9a7a40c54c1dccf3bc2f29b8ef27e4bcc99032ae49c568a51068d8419c61de3dc2dce327e28e3ccaaae64dc38c87041a56698b593711e5489512b27a27a478cc8ca6d42e6a2b4e5f42acd313a4dcd714513a3dc958b749c1165b9360d72ac750b71de5998a1de42c554939c619e0ce3a95a25e3bd3d0d32aa238419262a67b89fa8a29421c4f4978972e6498ad92f24e2a6a595515e4ecab12f42c2ccad35c20c56a462aa0f720c859522ae338af15aa398e126042c77156274b34d4698d70facb8ad2aa48c379470ba5cc9e8a525638c91)
(br 55
(br 103
(k 6 15 0x56cb98750a626c3ccba96e1645d4ad0ad51c49ca398e15a4884d5271de5d8afa7a229811ee49c188b327a5749a8bb11a1d42c8d32bc27483)
(k 8 25 0x3bc38ca2a5e26c38ca313a14a57897b266049395f0bb46c3153f26e0bb295470c525c51c6b99609398e38ca542c4bd0309d98a276638e31de2448d9273027b86b8b989b3cc57cd715e659c90cb6043cce31064ac489453dc35cbb0851ee17628a4e24e176ab8f73bc3bd1b0512745690307510625e6b8ad0a532c1d4af206638638ef2ccab0418c51a4314951461b48d87d15e31c2889d1661963148534c2561dc418871361ac4285d94217648843a6a18e5694a1d44a95513a4684d87311a18a2ed5d1a32943dca90bb55c31d3f0bb25c5989d16327e9587ba161762c9370bb32c2144fd35236568778a2a5e51c3193716632cd713d13a51c5498d34e42c514ab18a31c7b86349c0aa509472b24fc9b8a91453dc26c579590ba628459ae1f41146b93a1424b9e614a35c5d85134cb7))
(br 103
(k 5 18 0x1841888f3cc6b8931562ec2688d0b091a0b41895d2da1a49a8ca2442ec9b08d14426c8513a1d49e8ad)
(br 69
(k 7 26 0x4ec9e84b2f626cef0ba54c3f8a326e42c918858779564ac8d9ee2342acc70f724c31c5ccd74fc2ac5d91e1524dc498c72bc31cad2060753145d9c610e35c9b8f711a79846c9315e1ec4795f24665862831cd31522bca515a32c47a8e26a26e23d4510a46c3297508f19656c85a7e106aa8a3a564f432cf712b14a7789b0a52ec294c71350d74dcba8ab2361b4528c72b418426ca5314b7)
(br 86
(k 0 0 0x0)
(br 78
(k 2 2 0x3146398d)
(br 72
(k 4 11 0x62cab27a54c799451c6234298778f32ec938af)
(br 121
(k 6 16 0x5f4aa9ae0da62942514349350cb234314950b746c314919350e6234518b326c254970b749c5147d15f12a5f4ab89324651c2d90b16625cbf9760c2978af)
(br 74
(k 5 16 0x822a46296b35c498b30c53bc2e9271062343bcbb28e48c610cb14c32caf)
(br 34
(k 5 13 0xb335c419471962342885338a2bc1855507d12b294af8d7051234558d351462875)
(br 87
(k 3 3 0x4ac5920caa93b)
(br 70
(k 7 19 0x17632ca527e49c419470ca1d4156529ae4dcbeaea9e9ae49c8d96316e34c4293f0da20ca398e1361b85138a0ab2ecaf8cb0ba3dc1b95b28e0fa2948589f9ae3dc3dc370ee32c4285d00a0c2af96e34c2ddc551458c2a4ab28e4dc3b8870c61d4368a617631d350308e32dc8182f0ee1644b8bb1ae16e2995926a0d555)
(k 8 26 0x12b0c72946598d0a51a66295d10b5549d8438851c61cc4d8970659ae18e4295614a3bcbb0ef5ac9185d0b32c619b284d713614a4382eab889b284512dc368658fa05287e2fa2c9352dd4707d26a41821c3e94235d550509c60c6b989b0974ac5748305d94a5486b8d2136a18958b71f4598418871b418c5592b10e4f4778b3214c51840bb284b70a10fa6393b1561b4184850c740c20ce307d1426583e86e142aa83e8d70a21946588514c26cc524c1ae31cb30fa21c3993723658cb988f18a26da31c62ea9593510a20ca381d0d65285112b55448c1ae338a331c4b94725631481831c6138c2accb07d14c2ad3f0bb23ca107d16475))))))))))))))
(br 76
(br 181
(br 98
(k 7 21 0x28e3bc934bcd313d31c3288fa964dcbe84e97e28a5549593751c24c518ba0c72a50b14b2dcd7019cc734c9b8fa21a4ac398b783127248cab1d42dd1b0a326e1d45294707d2dc4bc7315622ce312f21646d270b30be38c6ba061262fc8d9372be48c6986143c4f48593b28e1aea287326e43c719e61e631c9b)
(br 103
(k 7 19 0x2a5832a43989a8f226ca387721e46c3487d1941d555059a4e3bc8191b1ec2cc549620ee2ccaf04f4b332226c878ca5c44b8b128e4e4578ef2441941dcb334c2cc3c87f0fa26ca390f2e6046578d30ee0c226cbf1552a69c92a26e24e5994713624477855aaa14c8510d0699062b473062654a29390a29663e8af2da1d4c7)
(k 8 28 0x28e0ce16e7189ca6e698a3ade16e3989b9221c64e825aa652c4185f9de47c1c6b194b2ae2cc3d8951363a84b95a49c798be852c6989626e3f86f5144e4ad1351cc34caf0b74bcb785cd532de51d2b0a397e3d86986996e2b493a166449d9ae16e34c579270e64ec79a361354dc5ba7a5cc4689313638c5f8774bc3f89b9461664b8c88ea20c4e43989547c4e4ef23649c3bc69a461ae9d89195a23e7995626a4dca393b12a5d48da1e1a68183a9270aaaae4bc6990b13b43c2dcad5eca3813649a8a6d4559510ea6b49e9912da4ed390939ae50ca99370fa20ca588b23e18c3c89327643c4d8e310f2dc1950b1cc55c4d8e328a14a5f53927a5cc5690b48cc70a392f0bf25c9d92b35c4d89a93b1260f4549392467789ba360ab515270d7166858a114b1f45d50f16f2161f49505d2150d03e9a61cc778a11061de4a8ad12226c938972063ccb1)))
(br 149
(k 0 0 0x0)
(br 174
(br 98
(k 7 19 0x2fc14647c7b95f20c4508587b9365f8e31d426e6394a25e699ad07106f126c78a109794ab181935a2a69b83890d0e61944510e13b5bccc90d6a41bd0b0ab15257c0a97e6b831953065294718978e648c7788712726c35d5f166be8a520c4d8bf2ee57c5cc5fafa38c259ad32a5b4aa92f21615322cd709e5b81f4a190b3dc9391f1de17354cd708f4bc4bc932761465989b3cc0ca9d8f72ae24618e979a62de779271422fc5b9372be3cd0f)
(br 103
(k 7 22 0x79afa5987b8eea28a2a166b4555952761cc5b93d15620cb98488ee1c443c7b97e3283b8bf234578b10771d41067b9de9a8418910b31d5750770f72cc8f0f71af06f21628c9d8ca34c34d734d44d4af0fa2aaa298e514699d1362544d487b0962ac5f8ad35a5dd9d2e25f49d86f27a9c824d5564426cb98488ee2a48517516243d0d)
(br 88
(k 4 7 0x598bf21a2b44d4718ea4ec7986f)
(br 99
(k 7 24 0x418d31ee38c9382a284518bf15e4e4568252a62341dc3dcad04f2fc818e31362147509f9262285549b1c652ca18bf15e2b4d29952a6be82290e1064bcb70750ca8583b8a10fa4e49797111e0ca2fa3b8c22723a8549362dc25e87a460824bc918b72b460c9d8d32c6858e32945549193914435c156329ee60c42d7b15548c48c559270d74fc831231ae528bb9a617b34d0f087a8664d3b4d429642c9e92f35cc18b72aa24e9c90d12f48d45)
(k 8 26 0x3dc6647728a5b88f3461169cafa28c4989720643c9b9666542dc6d2ea11aaa8752de14ac88b79ee17e57c45955296859ae26c17e20c878ca27a5b89caaa52c2dd5727e2be7799110b3dcd30328bf21e1ecb788f4d4818f31224e41e4a513656832a1a17b2fc9a9551422a42fc8315a1f43990d1ee26c799c615b2961443e86712f2ac858ef1c63dc8796e2448689b21438c54c7510e1ac3dc7b1222948785b9a617e598ef0ab3cc4d95e1392fc5496714a20c568699de49cb991f0d33dc0ea5f95e3cc87a4612e35d3b)))))
(br 95
(k 8 28 0x51c25e52c6535c9186907ba8e4d85f4650d24e85b84508435caf1471f41f46b87a16625ebe81691a48820c3e9462bc4594b25448c6b92f34d4535a2b62a65442b6a2adeb193d2ea5ec174bd95b236b9893a461221de21c8d99ea5834d5b296d4a6a177544a98ea2ea544c597f30219ea595717546c9389ab4a38c8583aada1f4b8abe23652cba97b31e48cab9712b65b50f17d1ec638930fe21c5112e46c458710d743c185a9171254348a292f0dc5155105d4f46b57502e8a2e28558b35bc22c9d0b334c1ae2e87a13d136d28558e219c450878ba3e8558b31363a98a0af95654c4584b03742c289ae126628a593521c35cd30452dc9183a9361f595)
(k 8 34 0x7320c13a9e83089f93725e55c218a2a4e515532ee6a49b9572be4bca913a328a28621168587f2dc389ae3bc5087d07f2944d4979a625e08633c8d8f70ce6a4858d32dcaf90a13d14234cd72bc9182b645869a165ba8e1734d46991b2fa3ccb39232e25b4ab95b28e21c3e9951422a45786988a8785994710615e798a1254296598a913512a578850ce2ac4192314a4d8e30e31164f47783d20649c54827ab9aa66a451d5b21a4dcd70559ae9786ba161c69189508f12752cb30b325e69857ca2ae638ca38ce1ee38c9b09b2a24f50f3140fa3b8c51d448c4597b14716c2a452d3543c9783289ea8e3145cc7196348ca98d326c4bca2a362bc22ca39ae1c62cd0b0b31d426a2169786f35c9189b2ac0ee51cf72f61cc3e8e313726c9194a6386781dccf20c4d81d53543c5b4f31c658810e5993d4d43792314a51c3e9731c62c491)))))
(br 103
(k 4 8 0x62728910e22c4a906f1d442893)
(br 69
(br 174
(br 91
(k 7 22 0xd72fc6b85928a4fc9ba6a5d48688f09a9e63dc9c8970c621c10841194194610b11b4348658fa26e878328b12ec196aa8d72b20843090a0a2638429de1ae3cc398f724632c60cc70c7564478209562c41894a2c635c9f93734c1f49e8bf10f26cc5)
(k 8 28 0xab9c67b8a316642c479371e61ac38cbb0f74ec2fc971354fc8196228469858a1e1527786590a3144dcd70ca31c31c4dc6b85991e21e48cc717542c3dd8b4eca288797640c31ce305da76778659221965884d97319638c2169f98e1cc23d0f23e2767785195e1de5d89b8cb48c35c910ef2c46b0c72763dc4786ba162ecd329420d0d085654be86b94a2b23a9430be21c3f93f26e24c918b33145cc1c51f31c294af1453bc29463ac21dc34c8d0a2085104af8510da20c798af1761c4629422aa214699c61ae488124488ce40cac85116624c798e311e4fcad0ef2c40011ccb117621c778650c211a548692d61de48854a7e42c6383a9ae0f6629032fcab))
(k 7 19 0x25aae2fa296a993547c5549da6e5585d2461de7186b9e605098e9b8ef24c2bd470c51e626c5688d17e34d0f0af0f665855a0618e858698ef0e32aca390b12e15c5293b1e61de5996226a15228e328564dc8fa6a1043090f0c61543c9ae28a428308bf15e26cc513718a3bca50af2c48d86298e2ae43cd314542cb7))
(k 8 22 0x9194a2dc530c72a47785893738c5ccb0ac61a54e47702b8c1a8a9c86d26c2a4650cb1d48595f0b70a53dc3a93b16248c879e607521e58aaa0a92dc830c765c2c4528ef32e26c178651061d4930a30872a42dcc72a21e421c79a1e14a778d30f304457838ca91de1e4310f324c27618906554388510b7214c50b1244194628a2962123584cb95328a2769b883294af9661a61a64ec9184911a1443d8712b226caf11e194b98a9122314e507196223c518e51262a4bf)))))))))
(br 135
(br 98
(br 97
(k 8 24 0x14339d232e660ca688da5647c5b8b311b3cca39270d619459c8f12b24e2ec598e723e9e8479ae14a4ec5b961302524a894d34227aa384f59548c9991b2d65f5290b39e635d0b0951362cc9492b1ae49d0d13b1e61c42888534224cc796b2ea51c3e90b2fa252b09430d648c8d9961ae46c328a504d0d74ac9f91b2d69483ea76252858599432a27989493e1ae22c4f87d2861c49d92312a2cc9d28e12935ccb52c14e4c8af0fa4e49389716652c35c4f86310e1ca9493a1d48697e0be93a584318752fc5393b09d284c58bb0ba13a528b391f51d03)
(br 82
(br 78
(k 4 10 0x5bc7996d0fa5ac4f5271e454853a5e22c4bc8f)
(br 80
(k 7 24 0x399610734a41a64389711608b1049302a638da83a09314e3c9a6638ef06320c3f8771763cc81894a6e4ccd289f0f44f49b92a2da168da8b6b4a2e856d2325617431d2f50c4f4216978c2478658c71764cc4d92b1d44ccb68aa0d32644792b0ceba85ac85ada31d1b)
(br 32
(k 7 20 0xbeafe136948e7176a5877ada32861053a5e8d8b5b1a266ba88d92953c132948bb0aa5d45b51b21c42c9792925468448ca5a361f44b9473dc2da94a4e2362eab78a90fa1eeb695d12eca84ecd4aba9e8858a186134c778e716e16e5d89da062b854845aea10eb684ba5e4a49e85a10348c8d90b16e176a396b0d61a60960c234c949363c91b1521bc3589b90e2bc4b8bb4bc27a498f732cc7)
(k 8 22 0x12315d0ef0b731d4b0cb16e79863aea18e69863a4e40c79079a5240c5491b19c39c6b8a715e4e45d8d324e2a49e8ba1ee24d370f723c538d70ae39c5b8b30963c8f70aa25231c7311e14e3f8af25646c2566990b424574a91769786392925e53c5b52b24e4dc4f4771661d49f0b308f31c1fc770d31743dcb711b3bc31ca91960f75747d0539367386385993d2063c8478fe42c778978c735c4bca924c4f49f0932ed6f10b084a920eeb59ad1521f45ad950d35c52f11b47c61d3d07b93b206978ef1ce2dc3b88b1733cc5d8cb5749988da9e11e31d2711b18e23d6125613242c8193b2c22ec8d8a91960a626c959610875c44a86b0fa1fd4348c61))))
(br 107
(k 6 14 0x4c932a58d328617699869a5657c738bf15e256548498bf15255c538af27a2ec4a4e7286458578ea126818cb)
(br 95
(k 5 18 0xb340c85a46126b591b0ba23c9923e4ac5b869a1a132948bb1091cc4249d1de216938af)
(br 132
(k 7 19 0x1a648c6394313e3bc3889708a13218e91869a525984a8d314e3e86992317448c7509592f26e5ac289232643889729642c5b9262161cca11232bc0499a64a8750d64f9270ca31c3097625e1d4c79832d657c4590b2962bc638bb46c15e4f8f732c42c919470de25c538af10e3bc9d)
(k 8 26 0x27a0a64f42893727229caf139274ae8851522b64dc9584d9a640c4ea5e18439c7d09b12f14e4face04a8ee538870de4f43093721a27c2890b20623c5093252c14e4d9ee09340d2f2521449b1425e4a796711646c7b94b15242c438390ea2ec3798e03e95e4f99612612326439cf30ea1292654f12a274428919a64ac9b0ba4cc0a64a88f2964bcae88510e1322893e1265396624621c9e8a709b3ccaf98313a3bc0f3246ad92b04e60c3f8a11968d8ae96642caf9473dc5742cc958731ca4f4509ee21c9ba5e174b70b70990e726c4f84f9ca40caf89d2cc958a715e2ec3cd3349c07d2bc9510d2644e8a130649c818ef18e2a45b8538d34bd6b))))))
(br 114
(br 99
(k 7 21 0x49cd725e13b11c6b8671e4c312334c27a3094b21c24c3e94b0c434d2f0ee25e15d2cd232844791b2942849f11a1a65b88d95a04113653d3b28e48cb387d15e27ccb05b96623c2951f10e234bc94d25a51ca78e725e27c4e897a367b830d1b1a6678bf)
(br 141
(k 7 17 0x9a936b58599266796729653c3f88f0b794e5b869a46166798a790e16e528185572ce0911266994e3065b8c09e621459d2327e19e598a529632cc30c399e97856955246534b58a509d2dd09058a5650cbc8872b61ac848652e61dc478a915a26ce7)
(k 8 31 0x5bca509396140c9d88d0972c4ad89b28622c4986b12a598971164249996b14e2c40c54d11a1ae52a5651cc58af9a610e2dd2311f27c34d2f2744ac699422bc4ec4b49f4dc5685f952206584e71ee2de09d4cc539662b4cd861ad657449d4b2121ac4593b1594b4498c09a647ccf04d99b31651c4796b16b2dd271164ec9795b29e34c59d1f15e48cf311f1730732b44788d2ba16e5f9351ee9b8c325648cb09962ba3dc3b8970ae23ca513629c3d86f27624caf9092d627c6194d32c1bcad93723e15e6586533c2dce725613a296599ae06f0fa7993314ab39230730b159cd3069aba9784a8a91ee33cbf0f33623469d83269d94a4bcb08cf3322dc294f30e2ae8bf13b2a45352b0a6a5651d8714f48c295094f410e52c918f30a20e2424cf17e4bd5d1625683dc6baba664b087f2564f4b399d2462ccc389f1ce21c3cccf09b2fc5885298614a4ec9e9a61ee3cc9d4d529)))
(br 154
(br 97
(k 8 26 0x4a8bf24624e35c799ad16e5249d0ba2061848f1292fc992461746587315e724dd9552f25845b88a0bf2de94a9613a8686b859d6b254a117912a0e2b08b09e62846585d2aa9e89e89d17e2bc5d89127e524a59812aa5748686a04b2fe0d29e90b15e34c658e729a9585fafa2ec0a740c9d48c13ab791e10d284615d449c2ecd715e5ac5b94324627a698e731c0f26987327e2cc578c717652c34c3506f39c79a362461954f4798d74a4a188f12246c2e82ce69a5239c7990324e4a83cc31274a508187513d3cc9d2464ecae98b2a24fc2751f28652c208598a728634c6b98e21c86ab20d35bc5bd2b29e2fc18d8327e51c8f88d93b4a45fd5911e1a65853d07f12a4e89fa9649c24c4b88711e52c738a72468181cc9392327494a162ce6596209b0732fd1b19635cac9671670ba8597328e2965752913b4f44a48da3e2eccf)
(br 83
(k 8 29 0x5d33c5689d99634cb3a364ac9187b254348654cb3dc34c570cf0b42bcf311f40c778589ce49c1224348d2ec4a4589421de34c9913d29e598738b123c17e4687b1321a49d0990cf2464a43189d1525f87b0bf1362547b93b23473927194196679ae1ae2c450858a365b82651b092094458ad0f63dc738f315e2a48189d11e19e9384d96e35c254bb1424381321e46526c7b86b17e2845789f31c48c31cd31034dcb087ba364ac2ccf313d32c20631c679362a47b8730ba51c658ad2fc33d272b22527386996e43424e678cb09b24c2fcf71de2b4738658ba2dc599621364e88a0699261ec599034ec18e598699969193728e39c11e579e60f2a184da5e21c2b26988f2dc31d27059aa29585b93a0c231d1b0c72eca5)
(br 69
(k 8 24 0x14a4f44d9611329d877a460b33dd0b0399a65885d95e11a6782166baba5344a8b12ae2b4579612fd2903dca5574a589b2462bcc714b1a64f4b099d12a27a5d9872ea564f30949062cc698e71293cc32d8715e47891af214aa184d94b2744dc910cb19e818c18f71ce40ca4977152534b194b2aa5d52b12329631c508e71322a49484c9ae2567b94328e33c65a1a17e26d1b0d719633ca19591a64ac8f8679222b2b085893a2bc66c77a360af1e4c7095a52274a5867a3647c918c71962bcbf0bf40d6b)
(br 72
(k 6 30 0x9f05f88d93733c318971de4ec6532a1a647966166a8af257c2989724e184a390b11a3bd7d2aa1792ccd7065434549590cf1a657c4f8ef27648d5d0cf2c42fd6b1793cc738a10992bc528350aa1de34c528f32ec4a8cb)
(k 8 34 0x9f2469496f33e194cc8f7276176778e72ea56432cb70529666385299923c27a949ae1968185da4e2769b85d8cb4ac23c14a9784dae659c4192923e60c9393f2be51c40d4f13e6389d052ca19492aa24cc730e47c9394f0fe23c4ea1620cbe95f35c20635cb333c66cef2ae574b30b350c468771065344a9490a553caa9570b323c3687f13a40c9f95f12651c4f8cf34c33c4d96214f17e33c9389d2fa5995512f24cb189f28e2c452c1ee8589e5eca19552c629e51d0326caba6e10348c8fa761361ae1ee529752c647c4e92342caf9272ae5b83c8d30f655c9d90314a2c56b07791f2cc479371ae2dcab8cf2bc26c274ca9ae49caaa562fa2ce52ca78a54a4f326431c4c86997650c4acbf1968684d833c9b106274638b70e657d7930655c958a51e615e5ac6388734d1b)))))
(br 186
(br 82
(k 8 29 0x6134c618ad16e22c5787785387f0af2ec478598e625e5b8c334c21ce70b763c4ed631963dc0ee4792f42d1b0b30338e66193a16346c69ad6061a465244d8b71162bc5687731e5acb18b09ce5cc15a438ef1265d90b0e752c24cf314b32c7ba364aca3b020f75bc61aba1964b82649d40c166b78b735c0e63285b2cc9d8738f21643795913e2bc4e88d0b322c50ca748c348a112e35c52c4f47932c2846b08723e5d885ad60b32ba29d6f326604b39492a24fc48d47216564b586b34c1363c8d396632c5d91f12e24c4796b21652ca1a0607b34c5750306993d2fe524acade9d9ab12e62ca5816630aba8584dad614e6b8439769784589d13d2644b90b12623cc3048c616045ad4b46cc7)
(br 50
(k 6 19 0x6b4186918d712e23c3829198e21c568770d757c8499e574478c713a1441c9c50ba1bd2f0c32464cc3b95d1e639c1c85d5649e96629c17e4c8911862b57d0a7122174d311b18e5d8b7)
(br 58
(k 8 27 0x15730cc99810c252cae8951425994712e3dc998ef1ce186478f317621c30c3dcbf0bf2751b19613323c678ef0c79962fc9789911e8d90309139c2448696617e4e895ac22760fe869590ce2fc47847c9533c4e8f3206618378799225749790e588378aca1a47cb58cb25e23c5d9ae17633cad08d8c315a53c6b88f39c434cf28e4ac858ef1ee32d0907715a0e62b45092328e2783911a27c658569760792649b1232fcc705895921a0a46b92f0de5d8bf09530c2fc913624244b4a10cf2644e812cc31962fcb58f325c26686aba31caf)
(k 8 26 0xb11962bc6b8cf1662fc568508509a63dc308cb0611ee3bd0d0ee2e65d8bf11626c27a18d3309322c81825c6330c48c870d318640ca72c448ccb97327a26c95933206738619e619547c21a58a5a67833c9d2b426c579321622fc6985f9321bc21c7387393661853a5e42c534f706196266c338ad3cc0c67b99626622c5787929627452cad0a70e45d88706f30ccf46c186c79590538c315e4f4b79622743990315a6552319e23d6111b09d30c2bcd31ee29a7988f20615e7384f8ba32c5d8d246c4c8390b224c278bf1a6588b891b184379932de40c298a712e27c4785d9421365691a18643433c9d35c46c27c6194242c5686195e0bab082d650976468919660e465a124a82351b2be51c4f92f15e564348ad0cf424b70d3069424c7))))
(br 170
(k 8 21 0x9b8a6a5a29cae96b2c61374b49e85bc8f5344b4cf4cc1d4f313740c30d5f01aa3e9d89b93320646839869ad697861823e6795a26d37176428818d311e4cc848c310ac592b2c248c2a412cf30f317f10a618b334c2c46f29632c12652c8f42c2a252cbb39c42c2fc930de678a893327e9d84d9232762be679ee0cf176b5a5e1de30c2a8752be4ec568bb0bb39c658cf424162a68d31e660c568588ad48caf8c895e29c618a69ee264978a92dd1b0612848709624c2cd830e73dc4f96b0c31425b82b50923459cd312d2ec18642a7a564284a70552bc6b8b5846c9e9031ee534a709b2cc5b90a5645d8554bc264438a111a548569471962ec068231a6564538a92fcc7)
(br 82
(br 202
(br 99
(k 8 24 0x17d15f07ba462ec8f8b7a5e27d8713a46c9394e1231ce599a642c4d95b15e23c6b93b1967b8bb2060a61a69e8e72061f44f4771232164ec2b9511a627c9b1769791f048d431e5275744252d0ae9a62ba85a7e25e2ba9d85753b4a49392d2062748d8d613229d6b0a70498c614e58416a762085307926c1ae5395a0a71e571005a47ca74ed3d25a584be89d08422c75152ac813b1963d936196a889f27eae86b15d5b4d589d17640c8da9627a07323e949030b32ce50c2c8ad0ee42c8191f48c5daba4b44f90e0599034f4a589317632d230ea46c9689d85993b0ee208b7152ac8699ee1ee132a593d4a42cc3904c9ce27cd789b1ae0de8191b1ee2ec5649e8f725a24cd313c4f49194e1ee2bcaf8a9274b5a9e2b224627a9d95f0c64a450d0b16e2bc7911e27435cd314b0bcc3)
(k 8 26 0x4bc4b426c9992b13213a5b85734c2cc5b9ae2a4274b15bc508af03c85ba7a2143a8872fa4e8a15842747708225a658ad1762161967b8c325e2ba4f4919a65c47784cafa1cd3324e55cb592f2da25e105511de2bc4ccf3073196cd89e986338188308ce30db10c325e32c588f74ec66d3f2961864984996f0b73dc978619a62bc588ef10e2b86b84cd6f27a4240f1062bc798ef2ce5d84a8b110b30c438b715a478698c327412a5b4cb05b8d63dc5792f08a23c308d21cc4e8992a426c1041a4f72166599112a5c44392f13a3bc7d4a453c5d96f2961dc5b92d3063bc738859ee186b68a7a764bd1b))
(k 8 33 0x2da1a629658caf8ef2b634c4f53b24e0c34f4cf87711a25c939ae42c9b9494a44dc9494b27640c588931521dc918f31ce2b52f57450dab0c32ec2462b2252659ee0f75fd0b13d6641848d09940c5d8c357448c1329ea5e5244bc8728e564d33562869383131c4f52f2fa524c713d2b69484d8fe166b089baae57ca39590d32dc15d31cb316e77847922246738a90b32b434cd70d34ac798bfa161ee6586987f0ae4a8c308f25234cb106ba525db0e246564a38b71862c44b8a91962eca495724e3cc9581ee2c450aba2353d4a4575371225786185398e9683dc618d710a2a58710e1864893a12f61c7b94b16218696a360d3524ae90b25632c9d8b099928e50d3d0cb52c618951734b5090b0a521eea583b8e635c569370c347c5853d14b2ec9589ea5a46d33))
(k 8 27 0x918934a4868999762a427c619030e421a6188a09330c1cafa212468618de15e206619960b31ae618a72742cc61859a7a27a6589108b2eccf01c8578e2618598ea3bc2a48f8a733c3b84508232c738bb11aac81b8c319e40ca194b2a224630d6f37a23c1c8910e6584ac89f0419862bc9d2fc1269487510e35c2164f4a5a666790317622c738599321242fa9484148c4792d2b44242bc849261523783098624430c4b16d4b426cf719624630c3090b19e2442597e8d83799e55c4e8ef13e39c69a524bc5f8aca5a0e695854a1625ca5867ade0f726c9d94330657c979672ae39c778f304b34ca5a3640c33cb30cb0e42bcac97609924c378d320633c4d85397e236658a689229a969672165644e82592e25a1bd3d30c4f4398992b209330c5709227487143266154ab92b2064bc738f314e2645d86715e938378c317e19eac8ad1e6236658a6a7a4bc9107702f56442cbf316264579a125e2ec998ad23cb1)))))))
(br 133
(br 107
(br 143
(k 8 23 0xa493a2645096353c3b92d30c9a9550508f25b84a9593142cc871962525d849443ab2558628a596632cb78bb5d421c295730a91acc70954dc2ac27c3c96611cb1821cb712225c7329e18c8485999e2543784a9762b26585b9e640cad0bb18a15a558cf09709931d7316e3cd2f256093896598830fe0961326384722c4f83908358c18e33c4a9552a6b5a062a62cd930532524bc5587b1bc4a45d0a906749c469552dc13a4d4b328e0fe5b84e876206d381f92a15c2e8ab2aa6186ecab2ecbf)
(br 147
(br 123
(k 6 23 0x2acc51bca289527c5f87f0f25bc4893728a26d2500a97e4c8d39660993147b0f312c1bd4f0599321bc2987912e2544788533c25c5d0ab284a387989d294314798a393e2444ca660992ad090b30f333cad09d0de4248d)
(k 8 22 0x4b46389704f96e4e8a516e619292da3144c94d1e4314528ba2aca29350ab16f2cc4d87b2962344c96315a4a80e45692a25c9689933c58c4a8a119e5484352d2ec284968951762a85296d25a5749293511a2b4a08cf166166618b729a338b58954242ac2dca487913531cb30b9aba56ca785d11a27caf94729a33d092966ac4d45bac629e528528a918c2dc5297618a58cf34bc14c25e57c2e9321bc4896651c1942ba4c8a62b426c690ba57ca90549661c84d4b31ec1524d87b1b428a4187b10d2642d89f11e5585589b11e5d84c84f8de4a8378990f20f2a998a0aa2ac26c9d0f24685589911e534468ca92a8481325987b18a3396e07f1365b8712fa244af95928e166378630b623c3a89f09940c27c9708f254628ab30cbf))
(br 146
(br 123
(k 7 23 0xc72942944f16658429e529a60fc14a4d88b31e1cc698650a620c8f07b2863f8af93e1a653c7993313e378ac8a9266a38478651742a450c9b9669a827465166498968770772ac489430be24c5987f32c1cc50c990de6bc798931224ccc188b13e5684c89d2761969990925a58c4f85d28a65c3799e2829b8912c25644197d13a504aaa6a2964f87709933c848aca5a51452d631370fe4b450c832a433c5d18a1bc27d4709f34cbf)
(br 153
(k 4 10 0x2b2598a79863c8ad1522ac4783c97f2dc5d8cf)
(k 8 26 0x698515372fc34d6b35a53c59d630bf2a4398699161a6ac94332260c2cc096458611a65f8c5136428d3195434ac98f1634a422d612aa116a29370d31cc68cbfade252eb8698caa52274aa90911e5249705acaa9325f8a510e4d5ab53c17ec7aa61531522b44585969cbda8e1665d4a492d2d658c5b95f1060e4275092de59c558ad186678a38529a630ca184f2ce6386989d2b254c6b52c28a4dcb393528223c5488719e2b413a9a9371835acac9672fd4b2a631d030b71a653c6642fcd35ac6ac3513540c52cbe94314a23cb78ab54c3b9910f329eac894b0606b52c5499e25260d630d30a552d5f10d5d55d064c4f52ca392d1361532b4c708740c314a908f2ac0d4c30d629e679634ec1bc2946127657c5989715a24cac90d0e60e64285499e23c368310e2244508c515630cbb0ba98e1361a99905d1265d8798b327417ea595d0bf3141a9a615f2fc24cc514734c5da120bf34cb716333d2f)))
(br 172
(k 1 0 0x8b)
(br 170
(k 4 6 0x2cd092ac5b85593e2fc61947)
(br 167
(k 8 28 0x2965846556b362664a48b7b7a5ed616d54b2e6524d89912f2605632fe6b43dd9d0b34242fa604bdad66cca988f2fe674d307ba8aa6852a062faa88be98f6345acb799d2a2378caaba2965f46297f31a574ce8852a6534b715d4eca39370dc9515f4c099d33209d2865fca69494a45d869afa15cca88f2fc818a59373dc51541083584bca6a13e2cc3984f25625c4e8949ee5ec9a9374bc1524d5292ba8685c54516e6442986d2124bc514f70f26aca8aea16f2ce50c548f31324dcaf93b294498b728e5d533)
(k 8 28 0xa594d4a49914b504a88a0aea2dc428b3aba2a44e97b4bcba8639730bf3dd6330e544ad96129a54c4a54351420cd08a5a12544a4afa212264bd9632fe644c694d2ea184be8ae9762127b8a2b0e2dcc50f70bf3153705b8b314b314698bb2c6949165e41bd5145457d2da58c4d8a915a28a5ba5e2ec56d2b20622cb387f19eb5832cf716f315330574f717e9494517d14a2ecbd8f729a5e4a8a5e1eec78ad32a5d55f1332ba5e44297515d4bd0d0b3a82544a696319e2b4a58c71762dcb59092f29683f8f712b2fc818ad17631c43a8e2ce15d52c5f983292685371371744dd611835f44dd0d12a206a092f2ea5e53508714b2fcc3)))))))
(br 123
(br 132
(k 8 30 0x314c52a65844593329628cbf93f0852aa54c43956494b71552344a82acc52fa2344a87724ac787504bd734aca595f0b31dca50b74b41fc9f8b72b41566993e0bea184ac5ba525f8599332c657ca697d25a2943994b24a4e85fa8e2aa2fca3a6e0ad24ca397d18a2944e8ca24a32c5f92d29a54c8f1631252b4bf92d2e21a6aa8b731c27c959470c52dc3f94b28657c4184c8c52962acba9512aa2964a97e0ab2fc910639662ac0f537256244ad0959a62943b88321523095899252164b712a4b4a68ad24a9385752510a2643288d28a1d4b889f16349ccf)
(br 77
(br 149
(k 5 12 0x132329290c52745492f13ea0846a8e1425284ca6a17e9190d)
(br 103
(k 7 21 0x2a4ad58c588ab0e61bc4192708709c2ea588c713213ca088314c4e837a6651525125634162928b31321cc4a94508b4d4f30ad2dc564aa9414b43cc3ccad2da504cd85bb1a2142dd8b13e94841a1a12ab8853cf32aa5f49a8cb17e5fca19630ab1dc2ccad13531d1b)
(k 8 27 0x4d44193224a4f94d0a25f8970e621431ccab1a274528a114713e214508a52dc17e1849a88727653d472ba1cc428a114a10847aaa1831324f8611064349f94d0ee28c9d97131413513eb388f2ee4ec97937494638992ac554a393f25e24c4e88514253c9487313e2947509916e2ac63a3613e0c25f966282574f3147246998398ab079a4a47894a82156628bf18e4b4a384184f4344ccb708346ccb14716e2c49b87716616e28a2545997e2843f93e29499a4e0bf494495470fa654a288b09e5c4aa85529e1cc4b84949397e48c4e8a311e264398b32c427c950a94cc508479e62149112f11e27c9f8a31261bc488f316253c5b93312e49cad)))
(k 8 28 0x16224a28cbf12e2149989332c4dc56956156a0851a8e4bc0dc51a460a65983993a27c18418492a825b4a688528a51c9994f49c28e5f94f21a9584783799e24c5189f13a798998bf0ae23c328852822acd312b13e5092215f2fc678f3256504328970a297e5188509d2aa1949594512a5984fa46584274d31425747d0b311423cb704188dafa5043083792229e9592d28e6585591e2cc1f5430cb4dc276488a31a62aca195f1661665697f4949787f13e5285dca958c6529e1b44f89195a26ad28a7b2a01d27c4989a95a928194a351cbf2664885f8fa29e588850e6094228950913cc5b85f9a62949901454515152c9a8952fcaa82b0e604f2fccf0cf3ccb085fa562f234caa8f364c2fc9f09297e1c45087726e20c7989f2ac1526790e21453cb712e5745693b22c2cc077037264b30d6798cb14f34c32cb9a56529710b758c2cc9f2465545f98a125132568a38ee15a4793f2c627cc7)))
(br 103
(br 132
(k 6 15 0x1bca30de8f88526e5bc9f95a53c468bb15602293a2583795a5f85d0ad21c4dc4b9730ea31c5d8ad1569785592718e23c4b8a30fa2ec2b5550b2274b7)
(br 97
(k 6 16 0x275670de588b390626a4f88f9762ee59c3788528aaa89ab422d6af88db1e2362e95925a2ee20c968d31562745f89949456c47c8314b2cc53d950b35cc53d4509126c5da4e1292ec9a943125554798cb25c2ccc7)
(br 78
(k 7 19 0x2e224e494bf84f1165dcbf0e612228c3988b1562cc52d7f20c9b88512e13621cf309b2a492ac65fcc697112e2a4a592d282041922378ab0d214cbf2da0b1495a509b5d44c8852b499a4e21c31a939621161890d12727c348588e61f427843afe214b884f89b0f620c278ad1372cc428ee0e64b858952258c706917e2a42c8671325d4b7)
(br 74
(k 6 12 0x22c37810e49d1b53cb1156194912c22641cc9388312e4dc7989f14624e558aa8f3176599364c89b19655449c910992c44d52f17669426d7523e32a32a9394b2aa236ba8bb53cad)
(k 8 22 0xf31352b44c95b17e66c4d56307709f14615262c1bc9940c6997e0e44182ec418de2ac998b10c65688509924e214308272cc4d44b8852d64b49b95932c1752b42cc99194aa85510a1663a9911965644f81d46f26a588964881048d8830ae25c328a31662a4429223e82ccf31462fcb71d43183b9662ac6384f1524fc2d6589e62dc2a46513515458d271351524f896ae22c62a4348832ec1962a5352ea2ec4b92912718e2ec9989725a28d2516e568928b71464284f88d9e658cba84fa5e10abe8550de2ed4514b26a296aa87514f2ec4fd7525e31c4f9592341525897708e59c11cb306f15c458258ee25c4dc2725a24ed283784b1564fc9798b564b88852449b0178651465c44b8b5962564be86f19658c1bcbb08f0ca4588da66488b72c21dc5d)))))
(br 99
(k 8 25 0x9b8cb24a2828487559c929032361e451583584d48929090e426c7b09b17f27e1dca51ac5559114749c27d971230a94948d8ab13a22c4c8b35d44dd4b18615a2de8488b2961f4938c347c15a5988f0ee5048f96324e51d2f09b15632cb19272be30ca3ae614327c585471962a44f0ad2fe58c618ca152294264ca9252ce1d4a086510a6949a9712aa26cad09f15a9b828ca50fa2cc54abe14a6185694109648cac9032a652c3b88d12613c338a90a52dc4d90d186a381bcb38992b4a69831674243e8c349c1ec4f8ad13a2c60c4a50ee2c69384d95218424e5690d51d2f38c1bcaf91f25e2cc849761c60b738c9f34c264a29030fa4d44945184d8aa4f8c511618420649c329363a8929a62122c84c9262ecbf)
(br 95
(br 113
(k 8 27 0xa58aa91b4fc3aa9624c558a313240ca08d324a46c919221a42ce1dcb111f28c4eac610e568b70ad0b7162338c1b1a2ac3f90336a28c488b332a93857463d1b0be1a4a589710e40c498ad2463a9295c44945190326a34c869292462dc5693e09103a93253d6f2069f89d1a6544939a52462dc569354ac13558ca394d32a4ad272a427c5889395f0fe25c599291a650ca08b749449865146234654a92e23e84b4911a646cb195513e67c22c5524a21c9194b5140751dca389f15211aa285506a28e5892715a4884509f24e24eb1947494494b71a728e9aa5e1b929a52cd697d2b2684438a08aa5244e89f28a67c9395f244a3a6e09b932a593f07a34c2749292e49d0904b9462cc6985ba3625628d270ea26e559031524bcc5)
(k 8 26 0x494aaa6e20c869772e24a4b1846d3f25227c929365892b32c4594b13734c2c4970a693e12e6193a27e34d47040c6195311a1f49492b2c44f89732ca38a329622d1f0c32dc30c948910ea47c3792328e57c929372645d85595a0d313e52c4da6e58c6193f2ea2ac5da1210e282264929221225184eac65545d8b74bc24a4e87f0ca1561d49133221cd384ca8a13e918d0ac223c8da4e25246c8f84ea4e2ac208610f22069588191b5542a85f10e26c5b8831762a4c5))
(k 8 34 0x1e629428c22c5649d0b21a49a92928a9391b132284ad9865cca09333cc8481a48513e58cad94715610630d1f13655445a96093a7e618d61c69596e1860fe47c3b8a315665c4ba4e26c9695b28605913a9395912e6ac3b9470ea24c5295311628ccf96f2be2ace321c2dc23e53d272ce23c8d852a9624cf312e9b88d14724430c314a340c548ad0a51530c251c818a359c6288187f564294911524cccb0a28cb2e61ec9592d26648ca586186d09e1ecb892b1662a4519c627cb707196eba84acb74d43cc9b15a5542a87515624481847a6e5882cd0316f28c658ad1624a84f8a51293ccd301bd270a6284528332ea1042e89312ea78b309e22c618a312220caf92b0ad32c4a9032865d81cc2852b13652c2947d2dc5888713a4fc3b895152314aa91b0ea40c798ad12249d2f))))))
(br 132
(br 123
(br 103
(k 3 6 0x24a598cb11a4bcaa947)
(br 101
(k 6 21 0x2be2dc4185d1331bcb698d2e65146285b91f0ea5d49d9834acc39371372be928d70ab276aa85b9294342dca9afa14a2552d0a294aa084fd2b29e5544792d17e4994d)
(br 105
(k 8 33 0x265371661b4b08a70622843e9a1314bb8c70ab1bc9493d27ca68a1a5e24c4684596e51ca98628a125220cc989729e524c095128e1f4c693d2da958958b224616f5c52b0b720c4797524a106328c712926c498871474dc5586127a5285baaa13e314518b30452dc2f85529a1ccaa97e0bf48c514c52664dcaf95329a23ca388325412a948b335c1320ce5295f3265552324416e918bf11e31c998972925b4aa94d26e968558a71de5349688d27a4aca994f25e4a448a761424ad0d)
(br 107
(k 2 1 0x4bd2b)
(br 99
(k 7 20 0x17b12528e9d89dab620c13e14246aaa1661dc2b4e313e28c1c9532823a873554969630f224c3e9532820f44509919447caaae20b886228cad2942cc5b9711323084fa8a16e2de3d95b51c2ba4c96f14a51caa98a15a4ea4609694548c949c618543)
(k 8 29 0x15f2b652cbe94f27e4dc9389711e19cb18a3116184a297d08b2644f83994615a578e348c2ac910bea464e84894512328c9391a4acb195d296a28a32aa2b4ad91f29253c9fae24a89d28a23ca79370de38c4895525225c9f94b504bf1de15e4ad3308329616314649cbf8af48c4789193a12c3398a2345696e0e348ca50479271421ec2c89113d27c5195b25a4a43a9c62b5470ab15e1cc3e88f2fe51c1322843e8af20c4e84194a5bcb754c514264a5a46738b794714253c9b89127e49c529330ea27c27ce315a4d85c4ba9492c25041c96d27a4b4ae90d24a1322e89195a58c9b93f24e5f95350c38c58cab13253c4d94b14e1c65b9430ce438296a293748c4b8494e351caa9265342965144d90d0ea5052b4bc1232ac9e8a30ba1f4e308f294a189511629d3b))))))
(br 119
(br 103
(k 3 6 0x1228d8c717647c938d3)
(br 141
(k 7 35 0x1065183143096e5d87757cbb96b2a6674ca9252a2634be979126584d394f2943e8790bb38c4a89b2fe5c49b85d9661464385d9a62c69d85195e27428c5d8a531c58caf97529a4dc438b318e1bc28567276aa83992f24e19442839a961743c8a715e2544397114a73828cbb0ba2642eca512648828cc51a650c598732fa514a6887106274498e724a2ecbf)
(k 8 33 0x47c4ac51a3eb698a634ae97d2aa5149690d1554947394f0629c69385188d132494a295e0ab2ec9514b5342547392d2aa534af88b17118a8fa660c54ac9294d132a1828d4b1e452c4592721c2dc9e98e24e4d88f8c518e4349f94125251c208990ca5844a94524a53ca189b59c2ec998c716e5985188716626447cc521a2aca19415d4314a3a6e24c574ba8ab1322745995727e634438af2aa534a093721a4946394f2c24b44d8934ec2565d81dcbb47d2f02aca285d10a604c69550f251c58ca33152b1665f48692d26e59cba9250b349c438c735c1bca38b715538cbf092a5e256a085fa1a51cbe85992b3024ec9b86297ea595525a4ccd3)))
(br 105
(k 4 5 0xb717ea68991264ed1b16f2962ed47)
(br 115
(br 141
(k 7 18 0x5d2ec52850a461bc2465d90e24c9f88f15e2643c922554499572be20c8f8bb15e12665ca709b60c21ce330c14e26ca31261f44793711f20cb70a51365446394511e4dd2f11f12220c478519362bc9b8a712a294498990f2b98489272fc244cf00c4bb2cec89430a088e254bf24e214949252761672fc518af2a626c5b92f48c21ca512f31cad)
(k 8 26 0x176a994a2649395727e718495531535549e975055a3e1ac3c8a992aa6a6658426c5091e176718912ae584be93b5345292519c3e89314d50c6f4a78d751c644ad28a14d2de2dd1f2aa514be89da4a1bc49947286638a98c74dc47cbf14b266a082ece32b649c54cc329a2fca0945276968639534bc22c0ce4397655c938529465fc9789f14e1c65f87195e2a638ca105797e568519274dc38d3b058c992fc978e309e0c228cbb0bb2842fc8b08b14aab84d8ad90e2ed3b09794a9384d986638638a50bf38cb748c1d45d8b32ae12aa597d25a12a5f85fb4a2ac5b88509f14351d2527e28a9b95f29a176978d7434079186ae9470bf55c998b724e2ba6389911a58cd29412a25c452c61a8a2ba72a464f497a521662eccf))
(br 79
(k 7 24 0x17e2ecae8730de5693b2561caa584c98a25c3a8850872ac2acc30e52441e4a507b1dc598ab97726e99832c912ec30c6283f97648c2ed4b29a2cc21cab0fa508096a397e2b4598bb0fe51a3e0a318e2ec2ed4d2468f839a6613c1ccbf12e5b8a709d93347c4ed3d18e4acaf)
(k 8 41 0x16e72a364a49192d0f25f4a29252aa0fe4188f0f65f87d2661ca5788b2ba1d44d8264bf244264a70992b430c850a728418a439960e62648d08fa4ea385b94a236ba849ca50e24cc9594d1425d8a392e15b2bd5305f8cb28e22d231761ac9291b0b714222c5986b13629c6112e30c21c394b70d649461a4e4fcc707f1861caa694739261c2ccbf14d4a53d09698e18e9e9470d69d80e654d1f1760fe9384c8970e649cc72662be13842a6e514b711f4ec868cb28c12e5684b94a22c4d94d0b72745088d0ad264535330ea24425ca9a5617ea0843a46129294568970ca1c43a8912ec9da9626e30ca38c724c1164a51f0bb2bca493f2865043952727a24e24635937286a98d3a9a23c9d84f4b74cc2449714e434ab))))))
(br 141
(br 123
(br 77
(k 8 28 0x508c528628c948a939c468b11de1ca5b9ca588ea514939512fa5e4ca8c512a39c4688b2fc2ee72ae21623785f8e529c39d4d1232643bd3b17f15e5685bd3b1ca22c429432965fc3f88f17e20ccb0e52469985294d2523144197f2c614e588bf2faa7824a1bca29512fe234ab1ce22cbf14e09e4c92729a2149994f2ee11e9d92234e4ec94899a9a554116c18aaab65e49994324e214a79292fa264a494516e9296d02fc6f2a44c8b750416615649ac60bc9b9330b16dc58da9085634a888b1ca126a7849afe162aa82cc931161385189626a658494b162c73855a760de578a795a4899e19653d2b1550994d429e5b98a38c9186f18e978a088524e31e2dc939a533cbf92f26e294b393b0af25e9185b94e4d4f3)
(br 87
(k 7 23 0x1ce4bc9d8c517e9289514227446865afe5e41bd711ce0ee9992b155314ab08f196104a50b124c5682793226a31432ca528a1522796f1560de25841a4a274518931325b82a4cb29e0e63a8b733c12223c7196324c2e92b2464d4628831965982948f9521f4468b10c52dc9592d26a24c3789914e19e599e629e1e6928b714e33d2709314e3143797114a32cc7)
(br 82
(k 7 18 0x2cca78659232dca58a92e2a7b462463585ba5e2567789b9431527385dccb1ce29c979c61c639c4784196e24c7983a16e2acad1a32c44884992d2e25b4a08f325e3bc738659569d8a594f31657c3781d15a29c29d3b31c2b4494c71ca18e718771e64ac4c90a19653c3b91f0cb29cbc8a795a61c32d2511e3bc9192f1ce2656f)
(k 8 42 0x4c9410fa13536658d2513252ca8a4612c3b8389161f45048d2861662b85d0ab24c2f98704ca465194d0ab2a21f458927116a998b14132cbf0b153c99855833a4e53c3b85d1522144c8a31665397711e18c53c4289a953146328ab8ee23c3e89509611a6586f099196568ab93a15a2c65f95649c282659272661dc318b30e453c1dd2526618c3e8a32c44d45f8ad62ccf0a09664946586792614c4191f14e2ac8712307b4946789d2ee0ca265530519329a88f10e0aa9665f9932ee2a4429262463b8a126629cef0530cb2b53b01dc930ba2545895505e104db9272cc558ad4bc494a08a72662543188710a2ac5089339c2cc6582649397e559334ac48c2ea3a93253c428632ee4bc9d88738c26a3285d24a12c3e9331462b4379e64885183e96662853cf31c60ec568631425b8c7))))
(br 119
(br 77
(k 7 20 0x24654aaa2443294f0652a42ac8d24e5f8730b7aaa6785f93a1222cc4188d152214930738a30e64c8ab19e29c95093a56274af0c72dc2ccf314a14a2dc799911265d8aa8912561cc548528518de5d87915e50825e1ec912522465497e33c5d84196e152798a504597e9a85da4e1e6959620bb5c4439350952649284c95612259828c54ac6284ad92f31c998b71a633d0d)
(br 87
(k 7 24 0x17e5495f2de5d9ce1627992326e114398a79421766987910e1265389d0f304e97e5593729e4ccc508d59c2fc918e749c1764a94a09d48c498c51f4314b794617624e799661565e49996b27612c9296310e29479892a4e4c83996e152554c7)
(k 8 34 0x2fc2ec4c8b358caa87329e15c0a8938f61fc418bb099166498a928a13a53835155152468552fc152a78a33cc4a8a58bf0c659c2a87511e20c3788d1ce1dc5190e1552645985510a4ece30cf34c14e5fa561662962e9352c618c738599c60f43787724e2a42cc459762764185f8bb2542ccf306f4cc2fc930e323c5185fa5624e4c84a94e588bc92b0bf49c41893a4a1627388697621c4288f1a629cab0a31c61f4459250f22544394f0ee509222fa296524a294d2a62acf33143156105984bcb31061dc24d292764954f2ec3c84513a4dc439a72460872cc4a8e713a22c478931421e65596f27612c38c830932566985593b1ce4bcbb3141845d85987910ea79220ce34c379532e24ac97af61765894a1760963e89d10e214969371622a43396e246294c7)))
(br 121
(br 103
(k 7 25 0x458a3244c89ab04a4a4992c21365696b0722969296649c3484c8fa26e5384d8961264e829d4f0ba588588e726e52c730bb1bcc185894b2dc1749295331e514152378b5962ba853a5e23e5b8871ce14e93879146578be8a7aa62d647c4b0de4d4c3)
(k 8 28 0x5885d0ce294bb16e2b51f2b620c2ce8f91e1bc3e92712616e4c8b98af1ce51843a7e5042bd2b16726c23e5d95f2461e49d9412564fc4c89353c56c4c8a529e978498b74dc47c47c5d85d95e12226c8d1164ace70bb19ca68428f24b4558979262dc0872eca516e1f4968791329389d0e74dc122739462c4a70bb1524eca89530ee20c4289110e4b44c88b24a28c4794126e644498b71362ac5896617627e23cb713753c5992b52c2dc47caf12b0929628faa629447c792061629393f10a14a9d92928216e4a4a69552765ad4b0cb9ce56c558b33065844d9412be1fc0dc2895e52d7d0af24e3785d4e74d416e8f88f89b15e255271662ec5592d14d2c4870604a4a565551f10a4fc3295117640cc19610e726cbd99b2965187392729e5fc1755f3421cebe94114a4d447c3708fad69d94e29a36214a58a4e28c9d88519cc30bb16e52cd3))
(br 115
(br 134
(k 7 18 0x9b2fc4793f30c4685894e0060dc9d8a3254638b719e17e30cbb0a13140eaa59322c64ac4bcbb21424426ab192b14e5f8cf2a42ce5d97619c4396255c4795f26e6949f87d19e2dc428c55bc2965d92f16e1f456d2b26a93868d630a72ec9595e1622444d94914e28525)
(br 145
(k 8 28 0x2fc388672762ecb130c548a10a7132578b3b3e0ec3182ec5697e4582ed6711617615e569552fce315361c33e2ecbf142a5824caf2de628b38af2dc2a6578b7294162cf8a5ace2949d861a8618d7f0e315129c770ad0e629661892ace4ec52a062a23065d8a716e2bc6293b07f50c294e50a72b49b0a5186264398b116e20c9d9330bf2bca30910ce65c5497316e2b460c4a88b14329c51976bb84c8ad0c65844d4568ea28c5b8a52769b8b398e1362825f88d26e31c3a8b113255c529672a61322847295516e31c52a8a2bc505a32a231420659cbf26a2947295526e2ec5b8c55ac505874bc183584871321f4a996b2b630d27)
(br 57
(br 211
(k 6 24 0x29a2dc379292c49d9412864dc2dd4b16b40cbe935126194518ab25e5cc54824a5592238c174c316e24c468a32fc24c5b98a16259c428a10fe2344c89325e28c679361c624a28c3397e578618af1c647ca5)
(br 200
(k 7 18 0x1624cc929412ec628718494772765045d30ca5976a696238c9492f292314a082e94e28cbf1732ac29c5f8c518633c5589911e578b1a8617e498728a10e530ca08948c32ce214a0b2a52c5052f24e2652b09918a5b89d92f1323149b)
(k 8 23 0x14104a8245792a48f8a35acb797e1569985f94e1623e82ac9126e2c49491f266584cf13331417e9793615e4c89596e2562ec3a8b10b628caf94a1162fc678a123e3145790e137176a08e328647c6786f2562bd2704aace4d45585f8961bc5b89314a4b4718a995f15e2ce5f86354d60c9493b19e5883790e2bea18c6a4e5042fca330c2ec47c488a7146176b989b206588b71c6214284c51322952509d91f2c4a1a6a6183b92214eb98b39c614ecf823cc30e367cbc85d2fc30d2912b5045aca09520bf5d49493b2665bcb089aa86678cfa6e2764a4c50bf252505830b11224985058349c152418852dc244a893b11a17e9b8a118a4d8a08b11562ec57a5e12624424483265bd)))
(k 8 29 0x24caaad64bc2fc990ca17e728728de49c5b87d0ad16e1bcc71552a428c4c98615e2a4c50c704f2bc2fc6396e21c5546f0a095abe8579160de1d4578851424885fa4e15a5285292b29624c5f9862822a4a58751c62bc5b88b0a931c4192b4d4644958ad10a2dd3314118649c4897615f15e2ac428b717649c4d95a284504af98e142618c898a4ecb08a54944716226a2bc118c240ca28550be2865d8e30f249438c494bf2564894b1452a45188f2c42fca692614529c690b0a4a938852821523e85f9913142fc418e31ca438a2819caf2544292512627e3b83c98a1621687d26e21c4794208526a618c52dc04187628ca18492fa38cb124a4ecc318a194348719521ca438af69c1c6618af0c30c340c42a5649c6792526452c4c8af1462c49d8872945d))))
(br 129
(k 8 28 0x2ad5316b17d0a75049a837a4e314aa97e1425d98612228217e618b30c8ad6504ba96f1bcd08c31325ecb794b2c25f9512ea50458a6aab848afa28c18658d832a25bc2f94f0a69255ad912ea50ca70b109aae6316be8bb2fd270538571565ed6b2ee63cd09270825d4690adafa55cbb96130647ca896d2e252ca697506f514728c3a6a0992455521c2642b98b3421dca58c310e3e82b4a7166534bb8952ea2ac5d8a91464999e1c626a53c53cd314f5dca08a324e14c3b8ad0c663c3d82fccf10a394298ab24c379671764ac2cce324462a5e0de30c4998e24e2a259c9797e24ec786389618e718731964d8938939329185545697e4bc938e50bf38d3712f0c31234bcc729634ca509b14a50cb38a88b133d3b)
(br 91
(k 8 27 0x1362ec3290e4a4a512627453cb108a296928b38fa1ca3393305893a618b68f226414b2ed5f20c4bca7a561a621ca30e513630c4c857c9790e5d44c8bb53c5495112619cc70a52521861323490e67458a3e0a08631365289914f13653a5eb888f92f0ce30c94a7e1623942651f55448c49cb113218a978a32bc10e5389698e4945888f9964ccad0659ca504518b398a2c469a6e07d00ec9d21c35929395270f61dc418af91e4fcb888faaa0e6b58aa9260ee46872a5e28cbf)
(k 8 25 0x18f14d47cb129610e6382ed275f4a092330c4693b0c703311e938a72942bd3f0d666d235bc3088529431d270a219c3a85d9ca26c4791f2561ecaa87d16297820ca531425e52cc74dc294930b326e29cd30c72466582c4c30832569383d94e0de4683792918e29cb884ca5e918398c315c2642b95a24ea58c50e52a41bc24493a462fa978928992b44bc5895f63c2644b0e522c49cc70c347c2645d21c1229792624e5d97e04997e14e63a5e25e8f9251164cca3)))))))
(br 134
(br 123
(k 8 26 0x62a6618f2be2a52517e29c9f996ba9392da5e4ae9632a254ca296f17e315a10489962e84cd4732a4ec5f8a729e968379ae50c15653d2d24a4989293b18a9b8678d734c51c870ae9ae51ca496d2a24e4439752e256c488c529a54d7d143276ac869873a569a895a4e135494a78e7152264578b711a1dca395319e49c94a5e25e0bea72558b749c458a71661643149f11a2c43e8559224b4b8853a5624c4bcd30b732c4cd290a3a6653c4c92f4ec4ad3513931ce3)
(br 107
(k 3 4 0x2ed331962742cd2b)
(br 101
(k 0 0 0x0)
(br 103
(k 3 6 0x24a4ccac94526a9393b)
(br 153
(k 4 6 0xbb3bc968ab27e4ac3bcd3)
(br 119
(k 7 24 0xbf18a22caf92d2e224c5589f14715218eb894512a2745085996228e938c50939065592728e20c498a72fc4589b1c653c5985b0fe0e43d8af27d230914fc495390b1063244bb14528e21ca78c71422c4c68c524e9b8284910bf16231c628ab48cd304e92251c629391769d828c4f8a91662ac2c97f48cb7)
(k 8 25 0x1764d416ead8589762345189912d50ca59631424d45487913e25415eb1861a8e27cb38598aeac65ac5093b10e2bca309b14b2ba2144d9432a458854d6f5ac53c4f89515e338929465d85f8c32dc2bc5f88508710a29ca90491c66289916eab8a38bb1862bab1a4e919ce2b252cbf8ab2d627c30c5785f936564928a71662ac2fcbb26a14721c558bb14626ca948c30c9d0e34e4c70a598658c38cbf12a27cb5a7e1bd7558ca287d10a2dc9397328e644af8abace11630c3fa962462ccb693210a2cca71561164d8ab95b5ace712e4fc51a560a10a79625f8a72567388f0fa1621c6938a72cc4a839c9b11e24c4a98a0bf38cb89751264ac9909916e38ca313a4fc4b89f04d93e18a494b58a71522744fa4e63839d272ac9da5e1364ac489a614728d37)))))))
(br 143
(br 107
(k 7 22 0x2749289ea6a284274a3069254264c51590bf12d530c729454cacaaa29ea39862a45697b11a17e17e4d44d4512720c4569472745399e028935274528950b98a6ac8775f40392754b5bcaa93e1350a22fa618ad15221c9d3cc1cccb1474dc5d92b)
(k 8 25 0x5d9590f34d44587733c2ac971252cc2cc5f94e21422ce52de18e2c6639635f4a792b4bc9988b0de20c4b9772a62c44e94a12513e489c60c74bd3702ed5b5f431c611392ac54cf313e19e458a721c2a66789f0cf21c248530ae38cab8f32564f4639961375645f442aa613e528952ea53462a9625e39438ca51e63e833c6f0ee25c4f82acb797d12e254bf4bc2fd3705499e9a8a10cf29d550910cb2949b89918a14a6389b8fa52caaa8e18e2ac4c8f30c716b4bc518952b21bc998f325622c670c72ec2ac51336176548638fa18e5bc9d07d54c32cb10a72fd230438b99e65c448ce52c49c8652aa0ea628479572cc17ebe88518a53c4b8cb0b622c9f04f91ea384894a28456c146b59735bca70b119e3b8bb09eac649c458bea7252c178970ee2deaa84597627a79893842aae21c4b87727cab07914654c28c6510e2a6a384c8ee4f4558bb31c6c4cd827453a46b787d2965544b9474acc3))
(k 8 32 0x1394dd6f2a6564a289f17e24c3e95518b49d2f16330c5bd571595fc2cc7b0c70f6d599b1631ca2b4c583ca5eb584f89b98e62826c26c499714bc6198e5544e897a6e6acbf8b11ca2454f0a8936a588b04993731c7296b2ae132488c334c27d3309a95a28a61858a6e554b8ab60f2418b3a560a92fcad9331412445299601ba5e2ac4195b14e13cc717e5d828a9b95b15b1e429c3aa9e554c71272749989114f2fe6192b162a389b93d2969d85d9e60a51323295b26e59c25e52937272638ac9062fe3f84bcac8732de5294e12f31c9b94618e2ed6104389384f2645198e234b08950d64cc4988b14e20cad0bb0e69589baa61631524ac498a71761cc468e518a4d97e09b1ccb10b89631766542a9510ea4d4aa8b11ca2aa3997e4ac0caa28b329c19495142132568a52440e61225f9570fea28c730c21c2fcc727ce7)))))))),
(br 114
(br 129
(k 6 27 0x3725441c9772ae3149396b0c64ccc193529a2cc53d452563cc9f93b16b5842cd2517617e4fd1b0b5a3667843c8f51c5cc9694e11e828ab)
(k 8 44 0x5f8910761ac5393f12e2ed1f1b6544a393b2662040e6644b3a36a68b51761c51f26a5d4c68a993555446d4b2ae4f49d8af27e51ca88bba52958671462364797f1665644a5430a74944fcbf9290da50c339272d61c4578a31022cc5d8db2764cd6f14b025cb50971cc4888f47c518a70fea688108fa369d93f2b2544a393d1663b8958f314e4eca18771532fc9488e25649c9b15a256b985fa461911260c24b41e94b2d42d4bb2ba28cce8b8a462b448d2946c46c91b0211c57ab611e4ec4d52913619ca1a9e18d4acbf97316650c46ccf13f296ad8399e62669093d28e11cd394f2a2b08b389fab62941dd3325a5bca894727a11ca7a8a11e12e4d8af12720c3f89119b12639891ace28e48d432b211eb782452b29c5189596a05e23c40a5a2465bd1f0958e61c42e8cf27650c478ad2468d8b792b136246948499b61161d93b2cd0f08104da369a93b07228c3689515a5644cc929e655939))
(br 93
(k 8 31 0xa99162ad1f28a2b4878a115e10f53cef24a15a2ad052462563383588350c2449486726c464e307321e38d390812862e84a89b21e16ea28a532a2bc50cad9de24e6792912338c50c9d9236944ac87a6a25650c439190ee38c919220af49d251293cd0d086875284558872664848f8a30b7254b505f0b554caf9352562dc9da3e49c1cd6f10e36ca58911dc66d6731a56c8682e88315624486a5a1061068f9c610f4ad61041a1a8c8718ce1c69289290f50c14ca315b19e1fc41895a1e17c9d92905092d56c798b70be4ec94ace4d8878489369184d95a8d84088d8b529e4d9331562bd03)
(br 87
(k 8 32 0x8c88b232a388753c9491e2dc2d8818d619c1d85f2be55cb19551061cc276479e64949f836ca288710628c8f11616c2086b43c53d050918f353d0d2d60951b6b089346c12ea993f20a464a784bb2a48c4cc9c90d27e7985701207c174a704992ebf9472b60d49e9034ac26a54c7325a564bf97919e5bcad90d28e4a48da4e25220648c54cae95b59d1b1954ac9c8adade2368688d86a18156d2720a28a53cb79572aa20c7993f2522c68ca7a2a24ac9190506ace840d5111e48d2d16f256a397e17e4d44b8952aa4e45a8990bf3cc4795927655856d272ba4ecb195507607229c8c82b2ae58d0f24a4e4909052d64ac464ab3bc5449d93f03d1293ccb189724e8d82451b36c49cef29e1634354712948c56c494db2ae2acb5955276a9846d2725257ca391927654460d532469583993f2de49c6287999e908628794f422c958ab2b23cc6793b2de9c836925414e3)
(br 90
(k 8 23 0x1a753c6596b08657d2b2ce5bc9f88f27633cb889fadec1aaa2feaf9225844d8a8a5626a38d670cf1364ac9714b2ba16eb3ac61c633d7912b49c4acab87912a054509632f249cc508b09159caf92727e2cea9ab68d852d1b2c660529040a56818b19de28c20638d23061091ada488baa6a585270614a4c0896b321e4a893f16b30e95847a4255d4708689688f56cab92b10e1cc6793f24a1e45595949caa9512429c83b88f24a29a489532b248c9c94708f53c939290d63bd3315709b1632e221cb395730e948972729597915751c51894a4e29a27620a6628e9686592946c52c4d91e40c67a1e1960cb2a638c910508ba9584992e4a42453b12b2645b8a5a1e8d8a32e653c2795928e4e51f)
(k 8 20 0x43c4d83a95a23679891a721e640d25139236658b68a7434136879de48423c26a56a368f846c3a88b136568972725cc9eaaa24e8c89c87509b1b4559034140e41194a0a523c6590515609311e529950b74158314229c46c538ee25a294919361361d48f8a71b451c9191f23627a4650f28a09b60ca5156ba829d1b11b13c7791f2e61cc9c94512651c9e92d14513687aaa0ce93923ca52aa4f42e8a10e421e1e48294e21aa3a6a3091e36c4594b0a74a42951924e54c9085385287532cd385d46c29cf31560a71968ca8a21e8185291f4e45149a88f43450c69d1f19640d05236569232e64f4a285d14a484a188f21a49c8c94727240c5303a98120a478a1126264238918fa174369de1e840c8f91e43c415190cb0c64642ea3620667487ae6236464ab055a0a40c9192721e5143394303a174b38e609b46c939194341ac5388f21e40c8d88daaa26c414cf21a51db917524a014498ad23e29c559454b491))))),
(br 98
(br 107
(br 129
(br 153
(k 8 22 0x4849397d5345793f16111927c8584fa422bd4714d2ae12d9505bc428a64f92715e22cb0ab211618c4c90f15e348a28a2ade7384c89d2aa2bc9290b21e44c5549f4ec2642045f28a61c57843cdb2742e8a68f24ac53c93a16226a38264db5f4228de12a36cf323e1b624e85aa6b093b179564a38bea162743894d12a2bcaa8458a3aaa36d2108cac2798115214945ad4521e1962751f09f08ca8e43cdb15e8984c94667853c9f09f18c4d95315e39c518994dc0ca2051926e55455d4d2d6264296a98bb47c52c391613cc0af4848f102274799531325f54709d2429d82753d44c465451134ac29c4dca9aae3cc4c96b27e5f44d91f49444d0f0f313b4950b24c2e2be86f2b639c4f9952161e6ac81ca6e55c5d53b1454aca5)
(br 146
(k 5 12 0x4dc8f4ec8f97160ccc93916b51458c7704799e9393f15b55c55513)
(k 8 27 0x1874841b6be8f32e24e49e8e72ae24d4f2aa4eca5818d214dc484a50cf1b63cd6b17d51427d1327e2e2b59ad38a694c696327e4f4ca8a729e26d731ce644c395514524e52caa94d54c9d97d2644f46349ea7e28aa68a6a6e28a5f4b889d27e2fc9094b53c5f4a28de55c53c53d7136a65479927102604b089d1715f49b92129aa993b2ea8c8228db09f48458d7d24e09953cbc95b226214358a317ea68898ce2bc51c4f94a2aeb590b31c29c898c1a16554a597d14a5c454ce71374ec28d6b0daa9a5d4a29a132a5f47386b0935ac5d8539965643085394d2fa5d43c9b618751d3b13d55d190a394d0cb4843b9572962bc5f86b2a6275192262ae13a9fad649c5190b33c61d6d5bc56c55c4994b36c33d6f09ea329d8338bf27a23d0b14539c52a1e17e5f44a94b1464649093b0e6584738409e695810219eabad6a987f1064ac578579e61324f8cb14a2ec518be98e12a5385dade4dd1f)))
(br 137
(br 146
(k 3 2 0x1162bc504a5)
(br 95
(k 5 14 0x349565bd1f12e5644f87f10e33cbc8a30bb16c6d941)
(br 140
(k 7 16 0x5c54128a5642944caba61d3d1414ec9b855d416345c56f0db6044f4408870fe16c37927196678b793d19e6acc085cd3f5d45bd3b1062e6a29474cc4f4658cf1452665bc93302574308a2a8e3945281889ea8e459215e432c32cf319e604ba96f2667b84f94725e3cc478ab19e294af)
(br 185
(br 41
(k 8 22 0x32c5589d25e42cca8a50ae9025ac4fa7625c214990a328e4982695e0f72665591f2d61aaa388fa1621e4cb3221e6d84c84090d04c9027b9872f25acab0974bc518499961966d8a554c1ee354ab1e632c6d99e0312bc2649f1461cc5d8db0db1aa288f30f724e15ea992f27e5587b99e359a94ec8114a1574cc9328e69468539434e185d487926cc8ccada2a69e921153144308a996b47c728ca25e132c786da8e28ea690b51424c42c559572645d89f9b632c5798e15e1aa5ac58ccf266498999963dc51d0b1a125e42cba9ad28e70d1f42424cb58319531aa408168ab36ce18c18d21b42887925e28212c6f14d4ec2acf313f19c2ac4e9b338a6844994714128e156999aa0a22ac879b611e799ad2bacc8610db4245044284d31ca114713b264b69572964ac55d8317632227c24d5d36c51caf18332c196a6af219630855b0e23e19e499474242f6a69a10f225c518610de6dca993b2856f)
(br 32
(k 7 21 0x2766d9162844a8572de434678d525e31c6f0e65bc678971024fc2052f02f3cc1c8db0812945081792a2769589e9961acab0cf28c284af0679aa0dc2b94128e55c52c9715e1575bc8f8abaa6558388655141cd3706312e6384bcdb28e4cc9d9754fc29aa994127642ca38af1394dc8b15d29a2ac5293f15e33c1ba1a156264810653cc12cc1996498408970ca5343083191628c428a11e642479)
(k 8 28 0x9926651c529410baa7621e4991e1260d46394528e294a08be5ac2649524247c2d84c8a31c44f96f1ee4fc268cf4ec17638a3e25c264288e619e358a50da1e4908bf91f19e4ec8108b0dc28c5d8ab312564678858a2132d290a0e27286d90b1161169d96b0e519c8f89709333c55cf309d1ee22c4093b23e558de3282de3485e28c798cf2ae3085bc9f92655c87a5606257831c4594114625e5053d2d655c4b93309742c9b92657c27a54cd08ca8f85dc6d8ca60caf8bb51c2ad210312565786135a8482ac3182d0f21444989f09a0de22c5790f1c41569ea122d67985e33ccb0931572ac7b84f12f27c4b852976276518428b61262281b64988127633c19d6b1274bc3dcf31bc4b8a30c216c6504b8de65865a1226624c0c48547c55c848cb4ac1261cc650c20b4de98d2aa654ae8450d22668f909196268af03c8831a4b58a312e16c498af26e514528152422149507442427e458af13e1bc308714aca1)))
(k 8 24 0x3dca39711e621c27d812de212ab857abe2826d8a098142c55c49cdb4cc4cca68af2a6d58558d61264c8a58ca14755c5acae88499625cac9791b629433c8fabe19633c50b0ea98af93a12e5554104524c6909225c4f89d0da21443921099204529450c2284c70a515657caf02495627c1bc930b636c504a115e184cd8cf0c606f2baa09963328f9aa0bb47ca58a2b5629436d41216998b59092da574bc9952b233c6d94712f0931535ac528872acac8bb15f36d5708495633caf06561c1264cb56b7a7a30223e9ea1e2822de0cb2a6a08bb2be35495aae4ccd285bd5f2aa39450aba0de578b8b7a15e908b7a1e9e9b521a9d937)))))
(br 133
(br 101
(k 6 21 0x2fa1b6279b653a42294b597d4cc665470cf4dc58cc7153514869410528de57c9da5614a26d0f10f42433c8493b30258d2909ea1e4942583989753ca38f308649863a3e0ba0de908952ec1253dd8323e5589f)
(k 8 29 0x5da9e52c5397730e2a63186712e17c6385711e9488512a11e9086713a35452c5cd331cc19c8718e12536c379412a67b8a7a56508252999429b8bf09e96f4a469d214bc4a44a445ae61b627d5f63c0f21e88f2944bc9909e84ca8a5f43795526e50c4294d04caba52ca696313d194bf8bb2aa3dd2f30657c4ac979372864089494a0db24c9e96753d7343c4946104f8db24a1448127a0141e953116938282a5843c794bc4a85118e5649292124caf88710a2fc4f8ee33c4bc508939ee484072b9b56294929592ac3542aca394d5cc86955252494ba95910e2542822aca152c5289919e2fca29e608f2a6a796115319e7b86ab0e0cf4cd6f1564a48692f0a71ee92860cf75544849298e24a5d54126e29e3dd0f16328295a7609925c5d83f25e5bc9b8631aa21c2eca713d21e0a2a59532fe4945393724c1cc9393e14e1323c98e332424ab0ab0a664cbf86307e4bc63b063cd1f))
(br 146
(k 5 17 0x13332cc0a1a2ecf709e196c79412862841ee86aae484228bf12f36c9391f)
(br 135
(br 151
(k 6 19 0x5fc9356c9932a5ac33d4b13a60c518e51ee1dc428a115e06513233c508a70c44c97926e1b44b8951361dca310612d7330621457a1250c438d38a72aa4dd3b)
(k 8 30 0x2524ec4ec16d4a433d190de9d89e9ce424cb24c52c9dabe19eb38f717e26443832d4b63cdf85709353c438e714216168ca796322c379370e54ec63d2b1a713212673a6628a6789990202eae2a28cb1025849d98132ac484ac9310e33c409a330239c9b89587a1969d9795b409369ca7852d7f39c519815c440afa949770cb27655c4e8c717628c438a1272af95504995d2c21749cae65e4c69632de126ab860d5d12a5e4c697d32c4ed6d12b2e64eca79451762fd5b129116508cb91906260cb196f2724dc34932184082498ada564649d8cf1364e44194616d4ed5f1ce5556b12915b53c9e97926e28409d5dc5da5622c47a662569da9a6d85d92b50c2c606922c3f89d2ae23c4184c8e26d8874a458c6f15e39c408610cb2762051929425424d292561848497d0de2744f4e718e4dc7b8bf13221d1f09912920527))
(br 119
(k 4 11 0x126558509b64bc9d8e29e628c2ad1f26e55473921)
(k 8 26 0x36ca688f2e69388515e8c83dd332ac36c830db4fc8486313347c214a092711e2048c89b10650c73a5e2829d8a31421ee4249d90e0a50de47c54d5729e51ca6855a5639d1911618c538d50db424a193b13e6580f7464b09472825549d94d2de354a28a30e2214868a712a27d3332ccf232ca8a314e2bc6a97d28e60c8696d2aa5345089f27647c438990ca2fc979274dc50cae96d29a5f4678ab2ce4bc3b87111e2844a88714e5c4ad94b2764ac4da5226e498266b58b694a1fc1dc9f10228a2047914b24d2b2c621cac95d12b4bc51823e4acab3dca38a70f233c6d88f97e23c4d8b09ce24c6583dc6f13e29c4984da5e5ac958bf14a578938af5144aca30d286b6046d83dd7d2f2a38aeaae5d455d5915339c54c4ea3e51451a668c8a59334e422c12ca32325346d95910d13aba9471ee47d3b021494aba5f4a691f136194a08d50876d5192da196a28bf24e4fd372aa284f3)))))))
(br 77
(br 129
(k 8 24 0xa78d48ca24e27a4c95b1947189353c3f91b0e52d4e70e5176b3853d194fc36c6f14f25c264858418310d65bc5d89f24242c728ca4fcac84f9565f842c990c727c79a5e49431c19c9f24a2848d86f2b642c4b88f1ca3cc7b0ab13eb68458bb26e6649f89bb060f27183c86731c7985a88b12e3cd8714632c859132daa382fc51c3393938a6d9372de2ec26442c7931c5153d06f27a1ac898a317e7296d19465a1e13e1ce3d96d2bc10636c991ce4848588b0db0bc53c5e4db20a4849f13a46c729250e73cc1324184c9b61bc729212b25f87995e2ec27ccb29c36cb787996713228c9b8af43c7189714a4ec9f9552a62ac598cb4cc39c8d8a32e24144b89d15e2ac8593327e4ec8796f25e32d2b)
(br 185
(br 115
(k 8 28 0x2ac6f2644f93f464a19ee2824ac9f94349ca987b9ca24e6787b895a1a4a84aada1e64345d12f5344bc7b8af27e4dca195319e8d827d2b19e56d4b12b23656c9197e27e17693a8e25e9e8798e329a2f28da8a0f73cc3dd2312ab8872872a469484fc919ee56c9593b2a6514db12b13e294a3a421ee49d050f72562ecac86f24636c4f94f27a51c67aaa26e132939234e42b653c2cd2336ca187b9e627c8d8af11b32c5d89e8ba2544a52b09eaba3dc5d88b13e59c4a8b5252c384f49f2365381ee798cb13eae99e25e58d4715b236b584989f1b64a4a586d23625429c9914514450af24150f)
(br 95
(k 0 0 0x0)
(br 123
(k 8 27 0x14cac87191e5c4bf90b28619c285470c74e42e94f04f9426d8559ca1427990f0a38869162d43687727cbb07907720ca514625c23c294f30d51dc2ed0b18e1ca2954f23643ccb09f11b42c878e51e625c518db1945987984f15614132c4793d24e44cb88853949c86d93e4bc2267289f564b6884a8e678848349b63cc8d8b515626459a5618e2ec6584093e5386582794112c504db0cb5bcdb8a0a4a484938232464bc3292b10627c204bb13f3544649092721a43d4f0cf26427ca109712a20c5192f13a538de0d22ac10a4fa824844945d08a35414d3321243c11855a5623c538b329e46caf)
(k 8 30 0x12f26e554868772fe51c9c86121224a4c9192a64a4a79231aa43c19c3c823d5b29e1bc9189f266216cc849a8e2fe3289794d4dcb3a1e54c08124c56d0f29e50cc71960fc4590b14a27c3d86f20cdb0cb4ac36ca30832ac43cb30c72ec6acad8a317622ca39e621e5384c8c746c18e4995e08b3cc31cdb10904f2643090b0fa1bc9d8328639265b44b04615c32ca70a73cc4f83b93714e32d3f0852742769491622657a1e08b3cce315b1373cc85a366783b825d0925267865a661b63394110f29c32ca324a2ec71879a361463d86d956082578a125648ce50cf0af38d27))))
(br 157
(k 8 30 0xf30ca8993d21629c4f8f331658451d2929e4650f11352c18d5b50f0ca9b88c8ad8a743c829554cc21e6390619e5585b50f18e5bc4b9331b659899853a1e8d81949f60c216638f312e5bc9493350427cbb04fa162ec27d372c628c2d9af33620ca79331e626e8d897156718a08bb0cf29c4f95e26e32c798af1ec51c9b90f24a53c438cb1b65b4c194114e1c65bc998a314e8d8679662ec578a1156728418b68c743d23082a1e95891891a1e4648d8438cf60c48d2912b2ba9e8aeab22466d92120a738a78a0a5615e918e718e242979431412467189190b24239ca5ae2246b78d5a6e0999c6e2892aee4dc739432da36d470b7a464853910b1c67984fd2b2b25749793743461c5d89d34e1b6b792b21a4dc578cb26653d0f03db06504b692133c2ac23cbb12e1843785599627e418f31461ec1a4cf06519e87879a6e27a354a115e4ad131232aa2acb796d21e2bca692546c2ec494cf0cf46c738db394f7)
(br 199
(br 115
(k 8 30 0x28e87ac63dcc38e528e53cb78af25232d2329a4ac36d6b1232ec48d4311e2c671895a9654c574c685da9e5d4b796d1194aca59392d654d2708724e1bc5793f21e50c6592943467893893a5632caa9392d62d449929286558a6886a9e29ca99551162cea2943272232ba8bf27e15e9596b3cc4a4438ab27a1966d9422a650cb195b29632d5915b2960ceb793f4dc634aa9391c6284a992b41414e7b9234841162bc558cb21e394bfb524ac394b190f1e6ad8cf2a64a51b)
(k 8 31 0x15e21636cac94d19e7b8858f61b6a18a32362d643c8da4614f1bc4290f11638c8591b10648c9b88110e28c558db3cc3dd2b0792cc3cc9992b24642c879260859c628ca119c2bc799530c224cbb14a26e1b6859052265c42ad3927e799ee28c5646711319ea696b14b54c33d410e525c908929060cf3ccaf1372266385797613744c7993e1c651c3dccf5b413e2793328e87859cf315336ca190b29e38ca59414a442ca090f1474fc458b52125aca292913e54c49a5609e4ac3d8d515620ca793748c43c418bb2562949190b46ccb0c71c69783d8a7887a324ac8583ccd53dc354c732c9188310527c5192725e2ec4394e1ee5f899))
(br 192
(k 8 28 0x56c7989d3061948687b10a354a087987721a25c909370f66796f21650c1aa2164f86d9e62bca10ee4348c90f226534144cf3dc8d8a30932cc21e6794e21636c408a331c1caa38af19e718938e32ac0de24caf1b6a989914a1e610b1193cd473dca6879a261e642c9f10b20c53cbb1133945050914d43413d0f10f0a75352b10f2ee8d88d8c754ccb061cf316743c28d452a6575712c25b4a6899a8621c719913062e2a586da5646c9b9274a41bcbf0cf0a08767b8edab652ca181da562365289329e1bc49d8d0bb9ee868939b624ea39392425c44850515b1e64ac82a1e29638cb795b2a650c5752710246c9b90d4a4e7)
(k 8 29 0x25646da127a2369382d21e5c4a696f08d90d6844f9392e2534e314138c798bb464a29370e346c8784ca9a1c656d5516a4e4a197111b5ac4e56f5f446c51040a36a98878979e638c6796f29e54c9e9262362827b93d10e2ec4f90f10f22ca50f3232a389b8939ee37829a9388f28a5ac87893464b68a725621c9b9832a66d88794f26e50c719270bca1e6d91b21a94849cf313738cad9792d6044a785116a29c9c955296ac836cf724e90843c959752a652c5395527234a0a2da5045a85da364a4a108588c937226a093920a424868459aa089925504f3204f70d529c29cc70e553c4cd292421ee418a9a360de5d8898c727c46c5d9ce23619e7995e1b644d0f10b12923629486a1e3cc579094ac14f4dcf72164ac728af1ce1e69487ba4238c848c71eccb))))))
(br 87
(br 80
(k 7 22 0x48c89927242226ae9ee266a396b03396b4151f11f4fc38d370ab46c3dd0f0f34bc43c27d0539c638414e31763dc8d90f53c0de46ce718e4381c62e93e4bc43871afa23c9b8671960a2b587b0cb1bc8d90f4241a42e8659e69287184f9ce12a798c740c2d68486d1aa13e7989186d2ac3d8909ce4fc51d250727787987386f21ca7)
(br 56
(br 82
(k 6 17 0x1ee418bb0f71ec5ac2b92612f4249f0de13e6584992e176938c70cb166878498ce21c32c71a6e21e4149088739c0943e96d2d624a9d9452261eeae83508a2668791b10e7982ac6f256156a2863a4a5b503)
(br 106
(k 7 22 0x32c4ac29a8295553cb088f9ee514979e610e5d8778871ee89844c8b38c0de898f309e22699aba5d8c6268f30965843b849ae62269d99f29e1c69b8851664bc638cb06f33c94a8208505433c4d0f6908778459c643c338f346c1dea090f26e51ca793b3226b4d292b32a8685d8e326e2264f92727e24cb587bada514be88f8ce4bc19ccf16610663859a1e46d09)
(br 52
(k 8 27 0x9a48c738439c65590928e174878370ab1164dc46c869ce4949306721251cbf18e1bc1152321a46c358251ca43c5d85f22c1381910a14c9289194121e424a792b1342e9473dc3dccb0bf196818414e71563d8558269164dc338270ba1ec7294713c22c478fa1de12c8d90f1c640c9e94f24a4143f87711e31c3d8bf0fa0dc9d09e9161f43cd131230e344ca793d10eca85da1e1e64980a98e2266597d1ce40c07a9e84b24e19c1aa0a0fe3b83b8cb1ce3793e11324c4591f0e355c22ccb0f649c7b8ab1ce22681845a3643ccf)
(k 8 25 0x958998f20799c639443c970ae1cc9b9261ce5d845a6e4840951320a4bc9e93b38c2d822ce317624c730314a44347b07315c3793e2e840c38ccf0e746c0e64b8ce4dc3785703199e6392632c450b306b24c9d02989a11483015c2f84f1049188a1ac5f86704dc9318e32c450de0f4738831ee2fc7f1761dc3d89713e09a4e9561e608a2685d27a274a387b29e1dc1b8e723c2ac9286313e36839c3f92653c479091ee1dc5f92a0e31ce558f30a692a378ae9ee51c5649f27a13e1287ba4a0debe8928f21964ec5599e28e2790a0cf0627192f0e639c8d8790b62cc3d8410ce48c5f83d1060de558851f40cf29aab92f11e718869e61268d90f05d2367b82e9ce08a5581164f8ba3e82e8de41487))))
(br 32
(br 75
(k 5 11 0x1ca558a5302718f71ce2068783d896256598679260452ac498da10e2ccd5)
(k 8 26 0x2ad4116653c999370fe40c504174e533c21416c5d0c64dc898e319617c09a599ce2fc3587b05588a3e8678f24582663799e8782e85e0531964a97626621c434878870f2678b30ba0bc5d9090e40951bccf0d25640f2679595f49184918e5384152908743c228572464ac898bb1c6a38558a743c9f94f2424f49391320651c979372562fc7384909a31c5d87b072378ce0cf1bc3f90329e174738450f206d2ac7714403cc2926e16c5d2824391b2665396b06932c9187995657421c4521238cd50b310f35429c6a84a8a616c3783c96607a268510b325247c928ef214f30d51b42365398e05b43c5f0b31de8987786aa1e3583ccef2ac08a339c623e54c9e92b08b076779764982ac22c5b3cc3593710e19c1f479a9e1cea0845a4a3022493d09618e498bb04582f1dc3380bc8b2824941e8fa07419d6f0f60ce2f87f26e2fc4946b1a4a5))
(br 83
(k 5 15 0x1ac4508a678ce3c91908d8f2428268ba4987f08522c3b8bb1962fc7b87d)
(br 24
(k 8 28 0x1251ce1660fa20c8f12b38c5d94a0ba7b8848ee1e69584b24e1dc2985b1260ee4ec5d29438c7391924e43c8dad63468184f2266f49b95522c5fc4d08b2140ee529aa0c72946f0690ae1442e82ba26096638198f33dc5d87b9aa24c2d93e0fa3dc1763494a1bc1cc930999e63c93a1e62ec1bc4ec7d27c8790309339c6a9092369784bc8296644c22c7d1ee40c3483e99646ccf0e513e1445d8cb09f43c3c8770fa1fc379031ee20c4789d1ac1e4bf0e709e1ce998918d627a779030bb14a4dc1bc9d13e33cf703ea465f8678a509e2fc9b84d22cab)
(k 8 23 0x2b240c1b46f0ef18e4e8429c61e64383787f1dc5f8b30f72664a84991e0e323e3dd332365583781a10625435437839d3324c531141032146f11e14839438c9313a1bcab28e41420a2993e40c14c854947997617c778bf16632c2487b1ee0340d86726e0a4478479ce21c1bcd51740947b90f2261742789b8de0d2498a790e06a23c9d05339c5f84296625421e3784529e6a86e0931964a87310e2ac228378ee38c3589f33c3cc23c798cf0e615c9b8c72261ac931c6494438cb1e42ac2ec354e327c2286718e0f6498be8d523c0a4199370b644c3787b1261ac5d0ef46c7284fa1e1c66587199e2fc5acb316b19624c950931e509))))))
(br 132
(br 57
(br 114
(k 6 18 0x1291b638c52d1f09744c1bd6733c5d8bf28228429d2f26e26e3d824d1f21e5049f12f54c9386d937126918ab)
(br 93
(k 6 22 0x8f92f23c4197329618c3b8c72aa2d471a7646c294ab08b11e1ecdb08f93e9385a84d43c4ec3dcdb21c4bc9d91b1b66a81ee3b93e354309532365cc558a314a49d230899434ec6da1617eb589790f24c29ccb)
(br 79
(k 7 23 0x1ec9331cab8695ac3588b14e58428cbf13b3dc2d8a10bf36c5592f0e312636d2b14f25628d0f13b2d61345089348c2844dc518a725e2ad1f12636d0b03299e514558ef25625e5f89d9b64a53d11f156938518e328229c33d3b0de4ac918a11563dc8505197e33c558ee0ef1b44291f19e3545c49d17e0446387d15f25e42c828e229521)
(k 8 24 0x6d98e4dc36cb32d61ec42822c2588f294539962ac5f859837a7655c6589d9b62fc3b99e48c12933c8595b0db31ccb94f2862529b895a3e19e2f89510b23c183104cb29c7792343c5592617e7189793b0cb4a45382146da7a5992659a7649453894a6648436d2f2864dc9391f0f6b9859c999964843d96b18e4dca19555843bd4f28209736c8f92f1de958bf0bf23e4a4b588512633c639560cb2b64a43b8b314a53d0f1de2fca08ab46c1ee9c8bf2fa4dcaa9052827186789ea3e294cb8c725e4dc938f715638d0b19c29c21d0f2842142ad1f0e331cb58559962d6508a70639b64386d8cb23e2fc8795712c36c4d2462d483))))
(br 67
(k 8 22 0x5590f284498134a131c518bb13d1a4a79ee2568787712618e7787b95618e9f872a6e4bc31c7b9462c25551b4ec49c6a8bb2365381c63892b20a48c9789524c7b9661ee38c5d92f2462cc558a742c1668783da261b6a792f24e3dc46c7721667833ce30e249c7792b2462ac598a113d2ec8509f156be8bf0b314703392b52c8b18e18e4191b1462ec31c2e8bb27c3f9c6216878ab0bf1bc1bcf70e314f31c5f9130de42c538a321e24d230ab2851f12b0a62fcaf9411b642c198670e31dca5)
(br 82
(k 8 20 0xc71deea92714651c054c718d4f49588a0961487717e13a1a44997627c1284f87f1745f42d0598ee1f42591b2262644ec599de055996ea92e1964acdb0ef1fc0d218c6723c47cbf0bb21e2d8c22161841853928e3bd3708593b0832647114632c3dc8b12623c4b8c701527c9b9c60933bc346558931dcb787b91e4dc4ed0f25e23e2fc24cbb24e55c9f0ef1764591b0ef44c2ed0b0ab17627c8598e18e13c458790fe27cdb0f701945d22c4997619c27cdb0664dc0fe6d8e3156638d21c60fa4784793e49c8f93716c1c49b87d0a609e3b8f70f720c71885a3e18e43d830c75042ad2b32c31)
(br 47
(k 8 19 0x15642c3186f10a32c7285d0cf43c174328ab31a4f84f9b6514ae862134309212ed0b32c4184f9b6106b386d9321fc32d571564dc23c9b9471b642c47c7291333ce30db48c2ec3b8ab14e8d827cbb19e938db23c4e95321a4dca79731aa4bc678cb216284f704149f14e1e485a7655c5d8cb142638214bb0ba36ca797313229c6a89321633cab8638cf1ee658879ca3784f97e3481c6458cb1aa1265391b1061c62646598e28438cab1b61c6b98d20fa5f86d87d1666549b8a30de4bc558a719648c509ca0951044c8512147b)
(br 52
(br 109
(k 7 25 0x14d2309f38c3386527e0e331d1313b4f444ccf13d4bc4f4cb12353c94865a16318a10ae13c3d86f1161fc9989f30255c7794b29e32c948a712f42c930bb46c72872863a7a27a3942f19e3544c84104711e5f4650cb59c4f4ef1ee8782654709f43c27ccb12a354b991b0f729d2b09f156938bf)
(k 8 26 0x85a3e1ee33e55a4650c9f865a6e1ee9985da4a2769787f2d62642668799e1ee93865a362c246cab8a729e33c879333bc31c7b90f24620a31cbb1068983bcbc8a12ae6046a90b44c7ba8e3943bca394529657cb394f2465cc858831aa254659570bb29c24d0f24e46c4ca560f72ec6a94721e28e3dc9f2164dc13e5d94e24cab86a91b32c4c9160cfa468f94128e4bc6791b21e42cbf0959562ecba94f47c2da46604a18671de08527d470ab4ecb593f08fa520bbaae7ba4619ca095327e51c8b24e46c4ad0b1772ae4cc1c91323649c9d99e19e16312c9f1766381fd0509f3bc2e8791164ac7294b04fa0a6791b24c42c6788b23648c5d8ab1ee658638b50ba1e48d9271ee508678bb354e3))
(k 8 26 0x1de06f3bc6d94105a4c86d0ca07e5f8389ee21e3b83904788a65818aba1ec90838d4728228c17e8f8cb2769596131a5741150f0ab22c1c82ad810b47288213208a378ab18f32c6d894a766340c55d1550b4104390ee6784c8ab85a4ec7298d24ad681dc278620e49f28a1344287138c3f89709a18c9792708248c8985b01dce328c9923619e878519de0deb98678d6116ab88d94e2566d86d99619e32d450851b64ac4f8f62aa908ba1b620a394878950e461))))))
(br 137
(br 57
(br 113
(k 7 19 0x5d8f723e294b593f2064dc4c8b52046d8450a648c27c7d0c224a9c8a531c36d270bb3544b87999609740c40c9f91b47c478b5a7232c7999e14a2146594617618e176458b526e1f49f12e16c4ccd508b32c22c410a321c22ca55640dc12e9f892a3e4dc2f99e4ac7788b246498af8db1e621c9795d28233cbf)
(k 8 29 0xca4f8db28a5bc9393f4f48584291e102c084cd3d24c978b994611621d1f09f2648196b26e25c1b64789732c32c7d1030ab0a6294f721624c5ac575390834ec5d50309927c4b8cb1429e8498ef2ecc711f2165a8ac9231965ac9d8e51b616c818972cc10a879030d623c8584f9b624c42c49d3313931c4393b1ee9e85dd3d5541ee379ca156204610532063947d05306536cb5033a666589da82678395030b54ec2788519622c4dc879714cc36c832822765d9570bb196294f746446c7b87b9333bc81a5615642c8f8bb3cc2d48197e1463dc5646d8f72fcc086789a2064294b2be48ca093b216284276b997624c3dccb1de3cd25))
(br 80
(k 3 4 0x18ea08db22c37925)
(br 73
(k 6 18 0xc723e43c5a88b26e5cc43c5a9331666d9571332ec4b84d30242c20c2952514622c21cdb12e17c52ce51565cc5a9c61de95863a0624a6583788b18e0d2928339e60622e8970724849f)
(br 79
(k 8 25 0x9b96b51d0327e4dc8595d38c268f32fe49c9e93317609a438d547c778818819769d8718e52e623c558a532c2ce574aa95743c21d3d2c64bc938e32164845f9b620649c3f90b1e618c26e3ea3e0625184096321e4dccb1472fc7b93d24267836ca51962d45b00e23e9c616c9e99e22c174cb16b196558bb1aa428558929c61ac2750b1761326d851c7d32c494aead60fa3784fccb5045346790b3dc2d63e93f0de464819254ec29a40a421025a98e282574ab9251762fc51)
(k 8 25 0xde106558a39b61ec7288b40c19e6da76276858ef0b594740c0c2419b606b33c638ab25c7b91b0bf58c2ac2048347c16c7b12516a46cb58830fe48caf95d2ae4ec2fc9739440c8b09928ce30a30992365f88b1252ba5597928265c598db3cc29aa3a3206f2ac51959246394ca9210e510438cf30f622c5990a0a326455cdb1472fc4286d96622d0f0ab08f1ee19e4b94d1e61e4b19c655c9b91b0de1fc4a90f18e2cc459961ee3bc5fa560c732c11e9da1e1ec558f30cb38c418ef1761de3f83390f40c9586392e1762ac90a4e0b62428197e0fe12a40cbf3123467794158c4e4bd9530c732d452941e66586598e3bc959aa2967189d1028f9450815744195709da4a33c9911b17e348b31761bc87855cf31762cc879161de6d8429aa4f41c620c9f8854ed4115d464464b50ef4ac3dc71af229487)))))
(br 170
(k 0 0 0x0)
(br 192
(br 82
(br 48
(k 7 23 0x13941439d0d1de21aa0828cdb276494ba89d24e21c77a8e1968184390f19663843cdb1ce8d87baa621e3dc55863a7647d0b08738c2745985593b0fe4e4718ca434358d50ba28c11c1dcab2542748708736c3bd0f0b61166590b09d31c43d032ec1ce3384e9764dc9c90f2162168197e30653c8f21a65865a4a1f439d2b08f38c9391b1de0d63f89d1562643dc8707ba3e5183dccb10e3bcdb0a79ee47cb30b340c3dd0b0ab86b54c879472fcf3)
(br 32
(k 8 22 0x16628d1b21a1632cc3f98d53c236d49022c637881aea1e6718310e710c3487391b20621c9490b0de5583397629e3bc9b90b5042ed2515d236504a393b21a42c6d85f12e32c9c8a3a1e156378bb3dc7b8b346c2cc7995651446cef03d4dc24ac49c629694865a8e4e43dd0d0b340c62465a1e1e63582b8630a650c719291de24ca385b24a2725590e42c3bcdb0cb2765186592e45846cb89452522ec358cb1b68787b0921fc92939077196a384992e11b24c6931c24a798b7a562ec878db24242c4a4a0aba25c42d03087b1242c908db2062ec3289753cbf)
(k 8 30 0x1941950f22c4cca30692767b8c70690a63b836c3d4942486a50f1de2ec8f89d8e73dc9b85b16631c4b8db2045f824e40c311940ce4797e17e5181e98e05e658490d6378409711164e44e4652744382da40c8697d272329050c4b09452f221cb899513a1688595d114196418bf25636ca08c70fe12847c858c72aca391912653c878970452fcc893904a2cc4386b1460b43293246c8f94f2ae1ac2053b574a99473124a4c89612565c49c8b894163435a87b2a6948184cd0b2ba3bcab9710d246c9ca4a72443919047d3b28e4dc6390b12eb594f2f224aa093313a6a4d29394141a5451f413e40851a1e1ac5f8878b6a063e8248bf3cc438359962fa5b4b59250655044c88713a8284527217e12840976148478459ee1b63f88690f39c22c9316f1a41dccb11f1ee36c2d8a324a2fcbb03f9160ca3e8bf27c5d14f24a584a397505a90895)))
(k 6 15 0xa9a8255c8118d2a68f840a362a6e08738814a411e40abe18e5092509f51c4a50f0f3142858ae98d14270492921216354828f30e543cdb1471c6464558c71b651873853a3e28436d292be5046794721a42c6f))
(br 67
(k 8 29 0x2147982ed1b04caba17e8db4e1162646129e4e429ec7830a46c68d3b562fa2564ca1a2364acb512b0834653f2ec4a94113e36c9e9432b63cc4188f0e21445aab21764ac6f39c4bc7792b1e651c5fa1e1293cca70ab21a50873a422ae564a98ab14f14231c67b1e2cc909234145190b0f314f42ca9894aba29a9c8354f35643cc5d9572724aca38d538c5d4e515d1ca53c4ca362a6ea96d1421ca4ac9c9592d454c458ab14f42c6f0f34151f10b0e3272799612863dc6d8a2a36928a549c4993b)
(br 79
(k 8 18 0xc713ccb0ee1bc978f717e1fc33840c8f18e2ec651373545cc4cd052064dca308b24e1fc3790323e1765f8f713d2668289224642c8689e91639d2326e4650f24e47c1a52f18d3dc4146f1a931c9490227647c8792911f0db43c638bf2521888fa062669190d1331b69c839cbf19613a6d90d53c2ecf706a3889d827a3e3bc7b8e319606a3b8a321a928018e327615c3b85b11e2528f8778ce3dc1f46586911649c7ba16354276ae939282584a2a6e1e812836d0f17e0fe9294121624c3b83b8de0fa65836c8f1c4311745b521)
(br 52
(k 8 28 0x951849511e0c21b88ca764a423c73a1a276919960e732c718650be20895a360960dc9913a0ab3dc8308b24c0373ccf70be1bc9ca5e0ce1161bc2d9ce46c978831265d8739252366d865a1613968d270bb24a4ac3e8530771ce558990be38d6f13940c0c22da2290b0fa478bb08f24c4e89943c15623c5d9ee17cb588312640c6b16b1e6163174bb0ce36c4188f3bc68c7b87386e2ec8689d0d627a4790321e53c7f061047c830d618439bae5047389181dcf31ceab8830a61cca09561b87b12a1b6b78bb2fc39c5d8658a79b61840b86b06e1fc2792f23e194718ef23c1de4784528e43c5db1a4081f44c92324e738249de2366d92506e1741a82508a42c8190f11f1de1ac6f13a12a5d811e1b8670fe1cdd70f62ac359411ce46c5d97e3884990b0a790523c65a1e5ac3d87f1c62ec3585da822acc7)
(br 99
(k 6 13 0x21632c8186d93a38c5589308646ca08bb0bb14f0fa2ec328a343c21a4ca721885d85d8625d49f90d0f23bc7191b13a92897)
(br 95
(k 7 22 0x24ac48f70020443dce723e5d48d8032ba06b2064948f9752ba39c9912a28c4175453cbb28220c3885d0f207416c40c8f04b21640c178621ee4a8db0f339c5ac1f54f6244e52528212a5d88194603dc314ac40d0b1763bc558189b6574a088f9ceeb90613a358970dc39c8184a97615636c7389d0c423d2512eb784b8a391e25521)
(br 56
(k 7 20 0x9d9ce38c4791b0435a32ac2f86f0fe7b887a160e72cd0304b11e498478e736c3dc739760b32742d92f20642c318db1261b87387732c8325643c85895a761ce3dcbb0e716c42cdb0f732c4ad7106f4a49288796d47c19c8792e5d4908188ab2525e49092712e6a49c925414514778e72ea25ca092b23e2ed1b11b13a81baa0e3196478ef13240ca3)
(br 32
(k 7 22 0x599320ce3e90507d36c318828b640c1f4cb0921160b34347183e956116409ce166778db0ab0963f8620dc189e646c2d91f12608c9d84b21640c908db0de0fe2647b9750e707f174909161e41dc8110f16c0c5032cc65047ce743c858e31ee2f83b8ef28c1211eca292f0fe204651aa43cc689e92320643c8d8db1ee6343121616c659250a628cbb0e30fe2ec6b0cb1de19647c818ef1dc3f83b9761244992a0a625632c771de38c97)
(k 8 30 0x1844792527a32ca39390db1965ad0f0ab3bc3f83b93a15686897a3e02d91f43c3791e329030db0478b30ccb789d23e36cf71de4ac2a67383e8810de4bdad2c6514929332824e4612565993b07f16c8187b9962562ac39d3b0fe40c9286f19619832cf71ac36cef054194a3aeaea8a09390f71ce68c3f8670cb5bc55cef04a36c8193b0c49fa0a11e9083cc8191e5b47787f2540db1f46584b25616cb3174184189760909ee14c8190b184156479b60924189c8ca1ce3f8e31030dc2547b97612a42c718b31dc2790509b8b321e7b85b02532c2ecdb13b42c818b683dc718ba2749b8990962046586321636da31568284f0c45146d90d24a4843291f2dac487b8d64581de39cb31563292519649832871a762ac41871932176b584c8ce1de378db13316c1dccb20651832c598ee1532cc8692f1ee46ce70b31fc48d032161966d89d1e410265890a563bc97)))))))))))))))
(br 148
(br 107
(br 133
(k 8 25 0x29614b5853b1632760284587a132a092608b24cab0052cc3c8a088a13446aba2764a86a88b166254a109d8a12de6aae213e29e9da4a1aa52d0914f1aa294c08c71e62645583134e27d450932b424c2ed812dc5f8458c714e14a5d96f21e4ac4a82ed4f4f4a689ea6a8f86d93b10f1aa6acaf8ab1ee27c9d9429984944aa3e59c5f96f11f4d43f8db1e625c7b943266514cf0db0ad33ca68678f2174574a528a3544f89994f2dc574ab09521e5d84f98e099b323c8a7ac629eae991306b78999375045c4a68f727a5f4ae92542457d1f32c15d47d3528a1eec085fa9a63527)
(br 146
(k 5 15 0x9997116e57c578db18e3bc5f9532821769d91f2865142fd2f)
(br 135
(k 8 27 0x1ce2944ea6624c7293d2dc36c832c625c4ccb308ab9a9a5b8d515a0bb36caf12e58c4acb308a39440a1221c1b65daae212b3849872a56978479ee26c27a514bb28c4cca288d10e354938ad2ce4f49f92f15752c3b9351462dc7399e2e619453d571364f4278a11ce5b436c5da564d452895a5e1767b8de10e1424cca796b2dca70b747c33c6d8b594a2545193f2c6394395334ec4cc738499b65f43553f08d51424d2b0db53c2ba39c519ca408678e713b354bca6a1765289e96e0363dc4ccb714a1acb595f23e2ec2cccf52c179514a695d19ea582e88a05d52c4d2fa1bcb38d51ee12a2dcdb424cb14b25e36c5b4ab94b33c6a89b07a47c529320d54eca291f16632ca694b31c1dcbf)
(k 8 32 0x1412545747992b10e55c389790bb18e4ac77b4a33cd684d0da1743d27a53424c5b89d18e1ee6797d07a5742547b86aca82517617432a999de0a53cc654f74bc26a1ac68998ca1325381e8bf11414a2ed5d2564f4a69aa1410f75750d6d415e0f4f351414f5745da6659c438bf29628251cb58cf13a5bcbea5e50c5384cccb15e9f98d2764f5711331e6938a10d514d4bc27e2ecf717e6052b2be574a597d26e0a12542e87a194a2a120bb25621c6793d17e8c94b11a1274247997123220426b2a4ec659ce0e25685d866c6794b2de58c9f9830ee27c538651761b693aba51cb58b74645f94328a4ec95852cf74bce512b1e639d1f03d03d3cd35))))
(br 132
(br 103
(br 114
(k 7 40 0xa794d2c622ce330e66cbb96b0ca21c8f87b13f2351b08b51cad88daa6274a087f10a59c4990515a4f447d3b0974dc23d3303987d09617c498b197e55ccb43c36c9b11b1b65cd270cb20a5784d9ce032902a691b2d443c8f8571b623e5790519639cb30299c614e8d9330be24ca38871b62dca30579b6978659562be4ec9794724e2bcbb)
(k 8 32 0x41453ca394b24a19ce32ba674bf2da5345e53d17b2baab89309332c415530ad214ad8ab1052cc9da3e20a57832d373dc15f296b89ee5acad95327655cbc9b534a5048694d15638ca3a6613332ce716d171494a593d29a5759513b27a979271b628e778d50196b1a9e52d0b136354b795b28e2bc42d3b24e39c9996d1de5d9450db15e47c7384083117e5a93312538c778d546c1962962dc9f8a2966b890d15b5b432ca75cc4f91f0cb20a5f855c6054b5c4b50ad8bf15d52d7313e26d9713329685865ac251c9b842a7a5342fc538af2162ec2ed330f442c42ccb6343553b13d2b50f))
(br 101
(br 123
(k 8 28 0x1332fa23c5f96f0ce16aa194f2ae1b6a595d29a2768f95f26e2e26349b9572765744fcab94a16e5f8bea5653c34ad987f3125e4a6a7a5b50f10f13d4ac3e93b26e26c409333025c45b5410ab5f5050b891f5b49b87110a2bcae89fa164ec5589b09a1c6529aa2944585307e1bc2dc851a40c8b329a0e4168451ce14414d43c8f254574a68820d2268611051c42dc7d19529a408be993296574ab0b757c04aae95f0bf06b295630932ec4fce714d14a1e42886120a5bb4a1712ba348712664ec268a5354830afa6642c9b8b749414f24cb89ce4aca193315e584104952be5749d90b0e6494ad)
(k 8 24 0x5fa3e55cb99411b622c8296e27c5d82b447cb738c9594557ca193b24627e58d372660a531c5186f0fe58c2985f13e8789b12a29c13e878831b615d43c9e8db2c223e9f94129a4cc2f9532dc2bac693f0fab38a793f14629cb38a50b536ca08e627e5fcb391f31c2146aabe0bb4f4254bf05a504269ad0ba5345384a88a21414aa2a0a2d4928d50f424c829254dc25629d0f26e4d89295a8584ad1f09f4dcab1052fa05723e53c5ccbb43c599410faa593b2a64dca182b54b46c52ce314b48c46c9193612646ca31050b7394bf026ca79265a9231c66d88f9567386d93d21e4dcaf))
(br 99
(k 8 24 0x9793f28a5ac51a1e4d8bb14e2e68587727627629c598a120a5fc53d3f1ce29ea388293e7b8bf01ea1e3dcaf0b38b33dd5709f28e4fcab8ab15e9b885a4e246494ab93f29a4f485a3e10629c2fd0f23e42c92a362ba46cef0e70b542cad022a76b195327626ca0a0a1eed283529a50c9f8829235acad88f9761ee4fd9510542c738bd93f2d44149f96336c2bcab8a129e50cc18a327a59cb1a8a3bc5145da362164fcab93728a2644987715e204a50b549ce3)
(br 157
(k 5 19 0xe35c4ae9b64fc3dd1f0d52cc859373365fc7794731a4ac9e8e51ce4145690d)
(br 86
(k 5 15 0x4149924a4fc8d95d27a49ce32163944f8b70e61dc518b5)
(br 95
(k 8 23 0x7292b28a49439aae4fc2d89717628ca184fcaf46cb186d8bb43c4ac2cc7195e7b81f4db4bc46c7796e0ab48c9f216b194726e5f4a78e52ba534af855ce552c1cab594d28c27cb51052cc4a9250f748c9795b2361c5574a6a162d627e5b87315e21c5a96f16657ca79572464bc8595b0bead6a58418bb2ba52d1b5c42dd0f47c49cb894313255ca793f13e034a8a5da462dc176918af51c2d4a71453bc5144523e3321765751b1661431a52323e72821cbb26c29d370a715647d2f0b50fa194f70bb414e7)
(k 7 19 0x17657d714ac9b94516643ca2a5e8d9051aa1ce3dcb508321c5284f8931944153d2ec1ee38c439471065d8419de1f52b05797639c0f4a131e634b187d43c21c578a50fa59847aae26cdb07128e4bc8295b26e52c1e88f29a46c4a8a721e8f85991b394142828b55cc1e89f1366a84990a4344157d2e239c11e50c4d92b2ed4503d55c1426d8e72cc9b87ba3e1ce7292548c0a10498d2479b626c4397625c5589f10a38d0b)))))))
(br 77
(br 114
(k 7 21 0x10e5f93726624c2fc499ee29605aaea324f421d2b11b204266a293d2e28289f0af38c52819e8795e2cc739b61b6918b51ceae8cf27a1eca684984ccf736c678a743c1fc67ace19ea284993e2824acaf2a623639cab073a365d84cccf1ce4fca9943306294a092b1562ecf313504929c7388117654ca092b51c1ec538b514a2acc19412a639d370cf10f5e49ba0a09f24d2313d38ccb0ab18b33d25)
(br 141
(k 7 20 0x14b58d2515e26ab094125e28439ca08653dc8799e48c85ae209931cb50a29cec184389919c39d670f735419e2bc9392f176569c621e32ca50a52fc5145093f15e2ec494ad1aa1bc4a90b17e1ce6592720c39cef0e72ac59d452664ec7b9a51ce0bf2bd5d2c256c9f9535c42fd251022949a94d1427985f8f328a294a69350e732d2b)
(br 106
(k 3 3 0x42caf2ec678ef)
(br 86
(k 7 17 0x6d31c29ccf0a1494458639322bc053414cf4cc95863a4649c9f12a4146d94b1424cc4592b10a1940d66396a2cd0f1332ec12a4143296d1322bc4e8b543c5d87ba4a48c9306587f14e27d0f18e33ca089939c4cc678389052825b49196324e27c6f11629c4c88298e57519)
(br 154
(k 0 0 0x0)
(br 198
(k 8 24 0x1328c94f36c3d9530bb48c4b92714616a738ab26633c778b31e62e64a85d94a06da961743e8855cc39d2327e22c4e8739422549988299e3cc77a1e21e538869051ee1668793f0e342c4a88799e1667985d2669d92b07b8c729428e09231c9d96d12e42d0f2d4479b604991936c5190d2d44a8e727a9f88124a27e20cab13e24a8287b87b9ce5d88294f13e29c9290f3cc39c8b10f33ccb0bb09539c7990f13e12a4c85d20a1ee5289d2fc2666585acbfa66584b796d26e39c51d2727a1e68799e17643cbf09931c4ad4d099574af)
(k 7 23 0x27e2baa592326633c20a679e626677a321ce2cc5284996d2d4c72462e64c88b1464cc9586536c5f85f9e633c32caf0cf17622c53a0a1329ea1e0db0bb32c33cc71de4ac294bf43c71a8a10f36c738ae9ee50836d0f07b96a638e31e63bc32d2b19e4ccdea760579e61c47799e9285086386d84a9ee3484d0ab214cb1c617e798870ba2ec2accf06592633c452761ee9282ec9327633d2f0932650b)))))))
(br 87
(br 135
(k 8 31 0x53c21ca71ca2b4598450ce05d84596e4ed9f2ae7b8538fe27c9e86732c0b7394498a73dc3892f10e1145989d1341ca2dc410fe1dc3dc31142414a289f1f41b67b95725e5acad89314e9b8b3967514b097b29a4fc499632ae1ad732ba65cad8872324bc4bd1b1452ba6d899818a9a9b8b3a3e2665693d0db12a4d49ea762d611f5ac9795b2ce7995d5b4cf06d93d2ae24c538b31767ba561664143dc82a6627c5088f29e2dce70828952ecef14514e59c9b93327a53c478ef2464ac990568db1ec6586b0f729c829872d633cc706d93263c288ab90e2343d9810ae47cae8cb17629cbf)
(br 141
(k 8 23 0x12a234bf13224c2fd2b3dc2686727638c11e29cbb36c2fc4c8d525659855cf329a57c5598f0db2ec498d53bc5085ccbb2dc0bf53ca696d27679a3e5b4a68de1349a94511e25c469251161f49d8e324629c339960db24a4cca99412ee464af93b0d6b892714e04b36c419c69f8ca82e87d15625ca696f2be19c9f86b1966d9451aa678958228b999e4ec4a9e6256188a11ee2145b86d9aa0db14e5344a8cf1c66a9769785d8851063cc9a8cf1422dce7032c9da9e7b93f15d3cc4989f89524a4ac4d4f71766d86d9275049789a9ce132b68a12b41f43dd25036cf75c4b69272825693f19e4bca28e71de294c7)
(br 146
(k 6 25 0x3cc8f8f334a5045fae25cccb1262825589997636c5996f21a4ec9a95b2ba584919370114e35c4498cf15620ca995b1664d4ae97f2c24fcc70c73bc72945)
(k 8 28 0x19633d1f1325bc6d93b16639c9a97d2824cca28208f72ec5342646d966288b713e23c418ab10a56d271630b399e1ecce9532b6584f32ae2cd332761ee38c3e9051329186da562469b8a783cd6d2764f44ca0a3dca6a3e574282574ca93d276514339272ce208db25e2643e937294ab95f16648cb3a661ee2b53728e19e9393b23e2744a837a7a4ac978a70fa0fa828a28ba72829ccf24e144e746413538d1f4fc2ecef05ad0523e9194f2825746a92f24e2941b6294ae93b55c9a9ee3bcc70cb08c9967989f17629c29a658b709a9593f24e48c0f53526e31c738ef43438c3cd5708d13232ca39370e53dc778e312726e5050529a246a2a320f7414b98ef4ac9f90d26a0f748c4353f06b49c48d6f25e2469b86714f2eca50a528e49c9f8a734a14e7993547cbf0539965149b92713323e7b8e714515636c5690d31ca1))))
(br 80
(k 3 3 0x18e43c568f3)
(br 82
(br 101
(k 8 24 0x11b23e46482846cbb42c42d4127621691871a6e1c6998a306731c4585f93f23e52ca39572324acb69711ca4f44594f43c3946d91f28e4985f9372e251c8f90f1712ec2b83e9ca4642ed331164f83e895853c952dc598959564dc8696d28251c5d88d0664f46103a2e25a81e93d2044149e80f4b8a1e2fa9596d23e308e30b717638c9591f3cc2ec1d10b4342fc719250b72ec9a81d1068d80be3b9262344287d08b0fa5b88f16f2fc558623482661aafac0879066234409373926c46121a57453d3d0bb22c418ae96a1330d41110a8c84083c8c24f43e8b320a4d4e50610831142763b9631196946951b06f43d9f15d23e604d28d61262dc5f18f0cc1a44aa161f42ac254bf09331cb69a52661e8394ab16e2ec8110f0934cc156358c717685887a3ec685b9161021f4b305f8b357425d3328222d3710418e2ad5d1712cc5d85da8221e6a837a0a282b69351c4f7)
(k 8 26 0x236a095d11e53c9292f28e7b88b0612ec4b80d6718ab0e34ac9e92f2465f89d1052ed1f12527c2ac2fc48d1f3dc1660bc9ba3e22c4e8bb2dc310e317e27d0d11b0ee10e27ce331c4dc5d8c723e7789586393e9d846c2cd4f28e4fc2d5573dc9b851ad68793302d51f38d0b06f16a62c9983d12e51c518ab1ca20c4f93b0c71165d86a9c64985f91f1aa2d82649289faf25f443d3505fa7e8d8b313e236a792747cb09451164cc2365c41ad5d10e1cc1ca46d5d47c46d350e3584a283b8992744ac3115d27c5d97e24c9988b55c9d9e610f28e4792b1de2cc4185997649c5b8bf36c46c7b89924a4dc4f93321622c5592b055cb73dc8303c98e718e51e62d48506923e16331ce30db2d44584f92e0c736c8688b12e43d571562dc7788f9661324292b1e639481))
(k 6 16 0xcf20a8f8772146a88fa6a5b4be94538c8686794b2ae878f71de0b33cc8790d236738a190f2d40d4738b521691833d0b28a51cbf8ab1aa43c9f89d1de6385a8e336c36c798a1a363bc7190b14341541)))))))
(br 78
(br 99
(br 184
(br 80
(k 5 14 0xc24d8e30f247cd51c62b42688544c368b70852bc2dc1521e1b63e8828d21c6468a7)
(br 56
(k 8 22 0x1aa1aa1888f9ae27c311c62eca50ce33c4d86b8da0621a8a0a0a2269285d89f11935c9c92121e42c44d2520a2365057d67435c8c89b4b41c6528fa23e494a78351341f46b84c9aa33c1689b20a3489287b93247c348790f633c1a90514420a9292d27235c778ab276134a286d9aa46c5290f06a5784988f9aa1847186d2164141e4828ca05a34882a8a13647c4984a1aa42c3e86533c62c1a4d54ec1848d90b19e1ec47c5120a9286b8b311e2b47189b06a6549187d0f24944d4241bc4c86506a184168878e323e528289ae1f4132ba86f6b40fa82a9a8186b8ad13e1ac294bb1064f47189b3060d4328378d22ac85)
(k 8 20 0x6b857a4a2686b17e0541689b0fa21e1566b88a11a5d94120a10a568a28d22ea3284c857a4a114558cf05a2dcd690517643c568d5136898128451061325984682210a6b86506a26c1c6338831de05e3c88508d46c47c7195a23e8182344544c5f46503ca1246c8184526c26cad094418db0f219c0880d1262348482b4b711424c65415250850ca35c690db0b314c8c8691366a8a22122122128990b0f65041345302229cd52464945f46b94d13b6b49e9751815145386a1322ac65081a4a4d87d11f10e40c21e819361146aa0a3080cc4d80d49319c6115e0ce47c57a060623c87b9b60613dc8f8db21e6b80c5414f4428478d20622280d5254847183793e16638c7d139264a5)))
(br 2
(k 7 20 0x20a3e90f0932bc3b86d906106558529451c633c859751aa494b30d4a8e23e939050d22cc328a51252d69c8a7a1e308598828a51aa1945996b0d224c8f8c2044bb14e10a568828bea4a908718ab0ab0bc568bb2845297d1aa1a5610da264a093d28a27a8283e8222da8f8878bb2362cc4985e20c968af13e2b5090990692146d98334a06caf8872fa24a5082d08a14a90892a7227232846a8a354d7)
(br 135
(k 7 20 0x16d44c2cd051aa8492329623eb588514e0db2be849762125094f0f746ca187ba1614e1ae2fc4d87d36c52a5a10914ea696121a26cb6a7614e56852814e5793244c6b9610ca26c52a7a5ac8f87d2161326796d40c2945791315a26c538a592727e514a191335d35)
(br 80
(k 5 17 0x1aea090531a26c1784b28a38c8f88514e2dc2dd391760ce8486d95a31a42c5d8ad14e4ec8287d23e4d525)
(br 198
(k 8 25 0x9d8d724253cb186310e1143c8e31b608a3094723e1664c89f0fa212d28b0a72528cf0a229c42c2ad4124617640d751de624b18129b620c5386d9c62dc094990991ee4f842d0951c8f8cf15a13740c9794f1de3dca391f0714257d2729294d0114830d227d4d11a106128ad06208c95a21c4daf219c41a7a0624283894a061294bb02929c15a2154119e47c8581114e0e43c8810c210a184919532421e44090e4245047194a0a5204bb312928b589b9c64fca59252f23bc858a52462b57d14729e29c858e31ee48c4d91f56505)
(br 212
(k 8 24 0x690ab127264859ae33c4d84c94a0d447cba94d23243aae60c20c9902a354328149661b64ec7794f2962ec8190b157494d70479ae34821c0a4a555c228cf24e4247791b216378d793630821cbb08720c51d1f082b3a9c88482a1bc968850d22bc7b0419323546d919216cc819c9291f51c19d392163e89286046b15e9a9191aa5148299121aa087190909a354578bb02d1a49f06920626ca70692b410610e6d85f0fe2dc3d8ab58ca284397611321d470871dc388b314e11c33c6a89695a4d89281ca0a3e82b49b2141f49f09f0b32eca50a5aae0ee9d91f29e4640d50313e2b444c8591f1142cc4984f214d72042649283dcb315a23c7789b106464d716e21629c9f0d736c6a84f8558bc9325d4a68a09aa0b46d9ae2b5130e308a20d0513506f3542f86923e4145397613e36c8591b1f42262ecd720a40c9c84793e2829e85d9c653c27d1f0b346c4d87d29431)
(k 8 35 0xe42283d8992825b49692106a569c6226378f721a46c858a3a3e58c498ef09911a50444cdb0de4191905690e0d48f87f1261e42f96b1065146a88d1ac55856966022932234bf8ab21cbf0ca28840cad28a3547791921a2ac354a2a266b84184f5052643486532a20644cb096d4e49a83505a354711a52424148994a13b36c9687713e0543d8691660d4810578e325a6d93b04533c1148114a4d8b58d694d1c4b68fa29e414928c20db2b44c86f2423543e86713e21a6b8829025385288d25a5b49e94d2ea5149a9952f2054168d50a21a4a788128226cbb0898db20a674a78d727e4bd391812948692714d47cca8ef1614949686a8e34ec8591b24220509)))))))
(br 95
(br 83
(k 4 11 0xe51320c26d90f2063cc4d8bb15e2b44f88d)
(br 24
(k 7 26 0x81a264f8e616c598492161ac3f8770f21c41cc4596e4140d25b8c216e2f8818c613e3e85d83e88f2ae678710ae20c6f0d721e5bca79371c642cdb1411ae5586b86b88a4149904e499414128790e623c3e8bb1060e4468351ca5785ba5a0f32ac9b04fa9e5ac6d94b10540c27cf309f42c1dc7f11f2bc27c7181d11e42ca39412261bc6b87f2062d91b0832ec42cab13629e1ee4f8ef16e46c4d8ab1ae264878bb5bca5)
(br 87
(k 7 32 0x11a2647b8bb1561bc36c250de38cb593924651c6b92b26e4bc7990f236094db06a3dc5d99d2b4598398be26c19c830451e4264710479320a81c655ca38f324243c8d8bb0e21e4db33a054ad06a9a85d91f2545125a1f406718cb786a0966d8bb27a14c37869132074a5)
(br 129
(k 8 28 0x13d242a19250c244c33d3f25646c2b66ba4e20c26444ccf2ce53cbe94b69c4c9432f64e4b9945296604b3957494968a693543c4f81f9215bc49d1b36c9b889a5e27a918a093610622c4c8872ac44c7d09e87136ca509a86f0724bcab98b2362eccf1561f452a3e0529328f89f3cc28a5285680a85725a43ccf1e61b4184b79326b85281a49ba4a5acb78a512a534a29ae15a9688da7e4bc2950f36c14ac6a460c23e85646da9eb88294d71e64d86789b15621c91a428588292f25a4642ec4bc9b90e9296b23e54c27c4395642c21ccf0870e2a78438692b41b62899d02a194b58a5264e3)
(k 8 25 0x1c608b114ab1760b4328ad06312b3cc4383881c88319cab0de2b438cb70ab22c770f70da2ac9e9131c62b4848250d21f44384520a4c88d12d14a4f8228221442dc9f1ee25c424bb25e54c51d2706721c2fa84a56234690672d68d87b9660e2798929352566b811e2ec7157c3dc571060444c96d2943cc5d9471ee13e4189912e49c9c857ca5ae25b45993d29a2542dce525e46d0904591b26a2944b9c62ec871ae1f852d2316e51d0f0a50a79ae939710ad4fc8791b1761ae79a162123944c8f725a27292a6e8f8308969e62ec0889f0691c4ef0878e36545d8a513e4e45686505a6d844c8595306738d1f0e525a4bd0904b9e652871a7a09f294db10b0cc2943cd1f46c2646da1e0a25d8718529e61e6858671dc1f4439de2d8598599ae23e79892a2626444cab0ef14335c8b022893afa5349a90507e8f92d38c254db33c19e2ac690712949b)))))
(br 103
(br 91
(k 8 21 0x57c30a3e4e447882aae4bd091de24c4a8f707d2cc4e4ab08116689842c872ec2b4539e611f25a5ec2385da9e3084995623e778850f355cd712536c2046b83c95a13c1982512a0c23e8db04424a47c3ca261fc2d84f1454b47b8a71b622c3103710a236718f71563544689317657835c8f09310e8990909e1ec1bc9509522c44c5f2ae2ac6d8898953bc25416c5f2121ae2988f1ca598af8e50ce36c3f89928224e9695738c1731cc3fa264b4428ca17646c718ab11a424494532bc51)
(br 67
(k 6 22 0x8191ea19131bca583724e2764d85721e2be35d0911336c5797613645822cbb0f64d44b8ad254468e30e314c38c451321e43e8a7)
(br 62
(k 7 23 0x4521e189792b21a4d68ab4d4a292f3125e4ac87710a6b49b02247c969712da6349c82bc450ca26c1c8690ce27c558112b26354d0e50b44641c4878e326a8988b29e42c26a57a3e15e9284b0ce27c1689b4146a48112a42420461)
(br 89
(br 107
(k 7 16 0x86a8a4648f92f24a1322151308524a5144f0f32160f21cc6736c0f221642a8a4087b91315e40c8f8514d4214114812b4394be872a6a4643b90329a04a4c87905a38813d132763ccd511f2ae40c5387910a2052105113519456a4e55c978d55046d85707e2bc1c8490f2484398458c229c95)
(k 8 24 0x15a114af28a3544684287120a5d93512a194908498138851260dcaf1275043f8570938de5d8ab11a288929021aa4c8938af0ad4dc2ed031ee898408db0428e2124228931761dc3d95e3dc670288812a6505450af23e828288ca15e6a8a5a422b50909b22c44c4d89518423e08c6f0f736c2d87f12626c1bc9386e0b42643d8932262586113b4dc408469c652c87896a1622cf30652bc4d84f0fe24c43d37176126494f726a22c510ee15a4c83dc934841445da121263384c8c20f21683284b0e45588d0792045f11923e46c3092f08193b2da37a260de849571593dc2bc399b629e47c4684724c4248b156728ac8db08512c4788b0ce4d432895242204a7))
(k 8 28 0x530de2126b8ef0db40c2b92725a0664291e1268295704a0d711e0b41c92721e4948492d2063795a0623b87b8c647c2b44f0479ee35c35cdb29618c8b0db08f1cc7b0879260e424c7324e0a4950611132166b95610b4249f0f706646c7990b2064848294321e49c7795704a47c3d88b09e468568851e64944f8e5144338bb2064d42d91f1ec238971ae1ae11336c5311346c5d8f320628a87882a3e1e41445da1209e338d507225c9305f0a44247709b1b6558898232063cc9384f23e55c4b8730ee4a815a2f8d72141d93715636c0889b09b1fc1147903a12a1482889a0c41247703b0fe1c42f87909e0c43d90d0ab47c2ac771a41dc5687237844c2d93312e1e4ad0ee36c9a9c61aa4695e15a04a389321053cc468e31b65384d8414ad0d726c1345713c468ab2be36c81)))))
(br 62
(k 0 0 0x0)
(br 114
(k 6 30 0xb9855ae65152f2ae6b89ca8e2ae4586b90e61c1a5052d62dcbb11352c44d1928229ca793f0af266879370b747c7992310938c8d8970d73dc4f89b)
(br 93
(br 109
(k 7 22 0x10f50c878a724a2cc7191b12549c414ef13e1aa978714249a8494b724e19c4389f44c23c7786a8d25b4a094f26a9d8898999de29c7baae16e21cad133166354338ad04d23c2dc3d8a10228486b1251c44a83790e0625395e1264ec4b4f719429c21d2710281843c9a8e606526a478a115a37828a5625a2bc7792b12aaf8328998a222c8d14e16e93884a42494254ab13b05124c8310f106818858a7a4a408a792b21e2b48735c22ca5)
(br 129
(k 1 0 0x67)
(br 79
(k 2 2 0x10e47909)
(br 80
(k 3 5 0x2ac9e812a4a4d44290f)
(br 86
(k 2 1 0x92935)
(br 56
(k 6 21 0x4195629420c6a909354189261840548b1661aa349ee0de35806a8484910912c4d8632826a92a48c7980b91e09335c510af1ec29e4bc498f735c8497d20412652b1a0f62ace30a54e453cef0be95609525)
(br 82
(k 5 18 0xee24c409ae16c2487b1c63cc1281d11a044578850d21ae5983dcd71de4945b9050ca18883)
(k 8 31 0x5b81892b2264cc5786a90a0da498b30b743c338830e60e43b86d07e51c85ae2434950874d41853b35c35d270478a23283543789a1a423c510c25140c26b9064840886512646852cab886a6649c969ae1ae8f96b24646cab0614944ec438e329c2bd050538ab0c64ecb094d4242343790e0e41995711350435ca718435c8504d212348438da21644d2735414e6a95e1243290513b2564648d9792261ac11e378b75044250524656449865166289253dc14e4385b826906424355331266b8e30a71a421c55a4a2cc8290221e05344c4252b2465149e9330ab38c59821c6129c38c89a0a484d50e35ac92a720c2272282898493dc6b92515e07e428010d5044185050da19405022d0f0c2ca9256342fa214b723e4ec9297511a24a4082d0627780c4a72661243686b12a4842888b0c244cf309326a414999250ca38c5392721e3bc308150d72049b))))))))
(k 8 26 0x23c8584794144c459090870673dc8591f2542f8771de2942942844b2cc38c12c8729c1446d93e1b627a14d1029993536c2651f43c9089993515a2989310a264a990931e22c2558d26a494535391445159d1616042b51f1334dc2666d85a898a79532824384d499857a3e2664943311625443a260af44cdb25a5581429992744c24c8b51c2be8794e17344ca29e62e62aca992d13325a7995926a21c8792f43429e9584ad0f242494b3a6625a9b91328e4bc29a96a4e2e6568969e60514b43087f10a204a7916127494528d526e21e4c90947c4b48712f10e47cab42cd7)))))))
(br 158
(br 99
(br 82
(k 8 23 0xa797642c4c95d09908197644d4113b3bc504db19c5753f15e0bb26caf8ef17e4849f92d0991bc8f8af0ae9762bc89966b19390e727c44c9313639caf8871462cc6588543c2343797641443d1f0fe4849689f3dc2eca79231964b4578e72320de0de5d90b24e388b1a064848faf229e216a09395ac2ec308d62267188982fd1323e4f832d132ec5d5a912f27644ca3a1e21644c55a4228653c4c8ab2b654ca0838a4e5152d0694e5090bb21611f2ae40c408a32651311e26c9386b13e0de658859b61767790f0ab93b44c978db25a42c8f9ee484d7)
(br 132
(k 6 21 0x19544c38c6d8938e6b190b2d654c63cab3126845ba3e31a1a52f03116b2163495a1791b48703692636c9b0db0e3234af16b2a67388f9962c655d3b41443caa89a4b490975)
(br 67
(k 8 27 0x9f93223c1bcf72421e44d8428368825e4264ad23e48447c7109b1e45794d1a447ca0a5a1c6414415410b4214a108f90f232a78a11341a97514f35424ea082090a5e4718cf1271e49f8e723e0825792123440c44d3b24627c264e30f23bc858a7a1e4e4a293f09939c1851f04d10a5785686f4b4908878919324fc9094523e0d4811412858735c9c92713e43cac9230a636c7187911321e228010e21b45682d0678f71c60944f9329a8268c228444d7528a39ca79212320d55d)
(br 83
(k 8 24 0x42c4f92719e09942c65a1e96a5e9d94529a5e4a096b2ae57ca794727e49c518db35c36d19042a0a42ce3059a7638cef027d5f35c3bd2347c1149a88284f93b20a9a92d26c578cf04c887a4642cabaaa5141e49f24e1ac85081485031211b617604518ca18e348c9f89a95e42c3b89a99625c8c9360ca6792d10a568718339b623e32c818a31b66b84c8db414464cf2424688c89319655c2324da061ae90885a3e53436d2720a1cc6110f24e47c518bb2461b6819050ee38ca1)
(br 130
(k 6 18 0x15e44d134bc2ed2750467ac65149191f21e0e32bc264710c2bc84c8af3dc9c93f09b1e45043390f24647c3c8f72045045691f15e33c9c86f27e2ed6b06109944c388da0af504a1)
(br 107
(k 7 23 0x10b1350fe8f89aa822eca78a12064b442c8fa4e0d419c979321bc1dd0b44c4f88f15e36c96824d5d11a8789b14232ca783797649c359aa4842ed1904d4f71355051314149c818a0a32484a78790811b42ecad25a554508355d444d45)
(k 8 28 0x13603388a43c7b9322eca08620628f86d15a26c4521632c308428e61b4a7842a7208a1681847323442c89a1e2ec8f8821328c9210194418f723e12cab89a534a086f114428e209a1c82b5550de5344684c90a4082bc9d8cb0c24fcaba26132858418ad0de3994f06f43c53cf72421328c89aa3e2ec5f03c8f727e55d1329e4848c91f0deba85ac9b4b444ca109d8734d42654532a5545d81ee4d8cb11e33c8523e2ecd682d2ea4d43106523426438c9b0ae1ac5d8cf10a5684c80a07f10a4c9412bc36921102184508d209b26a4647390324e4c80e24c8ab106229192420e4af11f1c62ec67921232a786125a126ba85789b13e2ec30a8a284530af28226c19e4ca1e3dcd281c45b85f15e4848f83d19626a6a09b0da9a9450b41c8a08194830da4c8d22ec53cad04da6aba89d9421283504288786f2723992f25a53cf724e48426444d3b27e50cab92d29e1bcef11342cd5)))))))
(br 95
(br 52
(br 83
(k 5 18 0x6521255c8792313621c5b8e71962bc228918e615eb092126a4644a91f)
(k 8 27 0x1161162461768991f19e19e81aa643c7311342444c9912710f33d0b0a28f71cd610cb11342c9192f29e43c6b89192f36c2324fc9792733c49d0b1275842ec6140c578e705d90354d1f23c4242ec9504aad6a69351135748587b07232c5b8818aea3e3bc968cb15e3786591f2d639c6101a9b62dc328cb2341146786f1ce36c1683d2061fc33c652643bcab90315e32c308711ac42c658e72ae4bca1873a3e2ec6d903226484a50f708a2ec288da558898672aa8f93e3dc424ab07211447d1925e48c6d8b71452640746111f21c3bc85a821ca968e7065226514b38e716b2650324210336c84a4e1b6264af02bd474247b90b25a48c909272b22dc36c5788a568899991415e48594f24648432a6a20a51c859410961744f92311a53cb88b7242584ba9351b406203a4880e8858d625865264244532e21224ad030c24e4244bb1033945ac9f294e3))
(br 24
(k 8 36 0xe30e3194a52a622c2884188f2bc424450d617c678d713609f212828cf29e5c4bc9220ce4149195308a22cab0a0a12ae8e720632ca994a0941e82d0b62cc3b90f09617c4d8d70c620c0e86b0a222c2285d18442485ac220a15b38d4725e48cb795319e56428b4a0a2ca8718f20f2414b884515e574ca8ab08199e1bcb8881a16468468e7184424a551408a5045d06f21243ca28bb06113e1f94a26c0dc4f9161415bcde89f116558e2032922a288291a5387188f90b0169c6b78859ee35c55871a262de2283d1471842490f2944148d09b6f44145113e1ae26c2497503a2ac128d61ae678a726443c84844ccf156a286125a39c8f89f132aa811a39c8b2121c4e30db54c6b9610f25d42bc992b42649190b11f32c44cdb055a063288f84ca26678678ab3dc539571ce43d3514111f33c898a711336c294bb09f19e29ce31562b4e5)
(k 7 22 0x175246a288f8d396b42ca29411de3dc4caeaaf89f0de1ee9194a2062ad6f0a0a06b695314510b40d7111f464d6959091a0647ce5048a8a394a7a1e212114d6a4208f1747195915a2ad5510b0ef49c6b8e720643c8c92129e28253c8190f07a254cc9761ee458a719e2b595)))
(br 101
(br 132
(k 8 24 0x578511562cc5bccf056aa63f9b505a7b98328a27d1320a5ac19e719c535a29cda8951533dc54d552ba20a9d859aea2c685a3e11f05591f44cd71caa9a7e10b2da515892f24ed2d0f736c2dc5553b23e878625531055ac9d9751ae514b089b32a738528ab1531ce55c9dac26d4168e348405a4acb790527623c679ee59ca78e75042662265b8e73dc2dc4d05a2262e837a861569d88999e29c44ce310259ca789f2d63943996e718ba61c9d86708a20c9c89f14e2cc4891315e35c7b8aa9562aa42a3e1ee47d0b05b91e87827c678ab16e33242a3e26d050e536d4d)
(br 83
(k 6 22 0x12d10b4ec9c9471ca4d4c592111e5848286da5610b354909193dc9f8b0a062164f8ad0f738c2169596e2c2738878af1c6918b18b70ae28cd51764ac9d8791163948294713e62d0f15e3dc569231ce40d1f)
(br 69
(k 7 22 0xf754ca389714a4cc2dd1f07b15e9da262fe6783fad6266a790513617f3dcdb11f40c4f867a8a2b2414a193529e27ca385da7636c818b32324ac5689b23e8788c94539c24c8795d0af4ec3f93f28e27ca289b1b65ac738cf5842ed230288f72c25141f8771aa4fcaf1ce33ce3)
(br 153
(k 8 24 0x19944d0f584ab1bc599ee2b45d9ee43c569412d62dce50a54fca785650f4b443c9fa320379ae4992b27e25a67ade1ee35cb58e527e2b444ccf23242c910b323236caf0d522682835ccf2ce4fc4f8ad256464b59830d54ec82a3e0ab3dd8b0ab12d23237a8a05294f2c68c8b33dc2ad5729a414464af15a5849c882a565ac464cf176a984fd1327620c3b83129e71833c1aa5992b35c6d98b43c3553f13b21633d4f0ee0d72c625c9593f12a899452426ac85ac254c296899c627e5582ad132562ccc193b12636cb094f55c5846a88996e36c599531534642ad0b1131224a9053dc530bb15a19ea994511e19e558558c238c9b11f0db2dd231532425848292b0cf44c4d8a513e2ac1bd1f0cf38c30941246818b594124254c9c95525643ca2961246534e7)
(k 7 25 0x1ae5d96e51c6d90b16327c7294f25aa0889a562a68286ba4248c42d1f2064fc3dc5da1e29e1224095a0db4848f91333cc5854c5b9612463549595f22637ade21ea28a08679aa5783dca9a26354b792d20648c3dd2b2ac3dce3)))))
(br 103
(br 93
(k 8 23 0x8b0812166b9471b6464738ef31626c7b92f09b26693885a8a12d4cd0f06b9aa5781bcd544c1ca414488af1ce99899a8a3547b92f21e4d56f11310f40ca29352d611685ac222651cb789f13653c578d51ee4ec51c44d2714c77893a1639c9792d504578d70fe59c2b94f1dea98e725e4b4878652665bc15e89a8a25e6d8c8a4249cba851d1327647ce542425a4ec4590323c4248d26639c23d1f0691c45795610b21e458d528e5ac7392f1ee5048c8ef20a23457845a3e26c438bda264d495)
(br 89
(k 8 23 0x8fa3e429452169989306b9cea98b5a322aaab88ca8621242cb0a7628a2ac6ba062327b8579b64d442c819532766548294528223c738ef1ee4a88590f2329788191f21c087214848ab1ce3545b9350af49d1f091464e30e721e4d87b90348440c354af2164d4498db2824bc77857c852164bc9a9410ab4ec7284c95e514a99ae1aa514478e515e5648490e2dc7ba2610b38c2e88fa0626c3298b1565bcba8d71b63bc7b9952c210b2152121e51422cd513308f40cb08b72a63dca286a95e8989a14549c8f90f2664ec819390e556456822a125052d)
(k 7 31 0x47c5793338cb085b2b44f8911aa5145581268995e6b855a5a12a40c6f0af41416e89a4e2123d84aa320664af2da2444086509616c5694b0fe40d1335c7711f23c49c9b13316e0ac4787b3dc35c8b14650c28a2aca38e32764251329e55c969211163dc3288111e6d87194e1ae738719de0d50931cc37a2627cc588b13655c738a325a5bc539432064ed0f08f9c6354b094515635d0b)))
(br 93
(br 109
(k 8 23 0x7ba1e2dc959352ae4842663bc9344c25a5349342c43ce70d715719d030968de43889a0a22672821ce706f4b5270b31ca4ac9092d5ac09f19d3329444c4cc8f2324149189f21e1229684fa4e20a7785994a1ae568e710b5ac3108992a244a106b9452a61ec4f92321e999d329e4d412a9995621e1bcd514a5ac909032bc44c504d514a15e8790b57422687899a0621c1066aaba514828b09de51c718e71471de53c3550f46449c53d0f4b4584f70f71ce918328a39ae2dc7b9051c64647398b1aa4b5411532264b50b0e31ae1ae85ad64586a8d716123c718f71ca414ab8a29de2427394e31e5cc828898ef2aca294f1734bc204f708f43c5cd2b0ef5ac96882a1614744d530899ca26849ca538c5853b0a51ce49ca697548509)
(k 8 26 0x13b42c15e4584aabe5bc87a2614e9585389b4b448d1f0478859135148c8e514d2be51509145028a664795e2be22d1f14a5b8528c611e43d6f043116424b594f28a51c0fcef1ca4bc7b8b0a164088496139c5848c8a321e39d3b2a64584691e424a196725e2269a96f28a116578b194325e93884a564b44251f0a2a268c8aba6611673877ad65587391f0b728a849192765388798f26a57c4ec99a16087a7685aba26610ea9a822169592708751cb5854d3347c504b190b4bc4ec47c99a1604d42d2d1832dc5794e11e2be5793b2de4ac9796b23e4b4ab10f24e51cb591f2668c9aa6b895849a264f84587baae47ce310f26644c9390b08747d0509990251503))
(k 7 23 0x10b089a9649c5392b2668f8858e527e6d43f88f23e44c45a1e21e42d6154c9f9870de514a09192ce57c979272ae5588791f4b44ad6f0a7226779ae0e60e65590521622c969ee0960308e64192b13e899c648c22c718d70de1c644d1f2bc4ac8f9ce12742c358e32ae3bc82871a261aa8c885a1239cdb0a30ab42c8c8990ee38c828858519ee4144c96f31638d1f21239ca5))))))
(br 188
(br 48
(br 93
(br 107
(k 7 20 0x2e28fa5e60cba9272424641266d9ee3bc5b51311f4d447d250998c65283b88fa1643843a0628a7390d12f2be28296897a3e54ca191926636c7796b1ce558558f722647ce50f714744cb590f25e49c504931472ea8f88fa6a25a1c4db1ca2c2929571de156434e706540ccf)
(br 77
(k 5 11 0xbf2944a8fe23c879964cc11c5d24c3785133c5085a92214a32849906282368a7)
(br 72
(k 8 24 0x17e20c3892a0510ab1aab98ef1ee0ec35142254b514e1b41a44b4b52fa4384389a0b53546d8ef1461c42e8a10a64984a8872b638c778a709a1ed450b517e3545394719429c5f86b0d21ec498cb0ba0e42488731a1347b91a2e646c8c85f9460b6918afa3e1ce3b9131164cc1d89320632c3185f9de3cc1dcd52940ca5f9131092949986d28616c4190306536c468930a532c294e71de23e538658b5464508de23e23e818a30763cca394f21e1ce7b85a9aa434354a708b24c29ca14d43dc5288190e2ac4691f15f0d532c4a96b08736c998478ae4b45987711a6784794210e4985f94e85a4e4d4379470ca15c3188725e3bc0e88f09a2fa3dc9a9571961dccf3164cc418a12061b4468930351565043181d0da234329c629d25)
(k 8 23 0x23e0d253c718bf2161350906929c938ef142246738f30b70bf0e65b43d80cc5d38d0929e3542346512606705a848be1b4ab91936c0ab2fc7328e4cc508b714736c878a79de24c85ad611f212212498829ce6347323663854c24d0b42444ce318e48c254e71e64645f9470be6584a96a40c25438ce716642c318f30b312a7b8690d62dc1092fcab16e18c798e316631c9291f2663b85f88d32c194598e71bc1e65986b22617e659412663bc2343316e19c1a85f0ee4b4348f602f32c3b8db22c5a863a0652899853cb68e68f83b88d32c4247f09312c4bc951132cc254b50d51c43552d06539c2f9032ae6788199e47c6d92a29c5b8930cf4247b8869ce38c16a5fa4a0ba1686d8da0d61b46f12516a2684798e04d39c2d90b0e733c8c91a1ce4b44694609a3885046f29e6a849c9791b1ee464519ce0ba3b9470b624c5b91f16a60436c9529487))))
(br 95
(br 113
(k 8 22 0x28a4187390e2d4528c0821ca54b48f88d2fa6546584c8ab49429503052ac65c4cab3a1dc36c7397d1960440a8295252ac0e8990fa33c468b88ca535ad0cf484910b514a48c1f84526a414318b7091234730830c410e57c929b623432d130a5414a79091035ac3b83ba462467b89fa8e2468f840c5d11a11a6581d16a18c3884515667821c84a3e414ad8db1561ec3f93f10632c2d81d2dce511c658832f6434a584694b25c41557246754294659ee06e1f87b81b87e258928e60eea081ed414b423e52a9e24a438294370d61443114e14a739e610910e0be3e82eaea15c159ca11e7996303b0a510e1a8ab244244a70f32344589a9054844c86d11f19640c55837037394738f31222648307d2d414a4b8911e62ae4688b14e2d44c82214469)
(br 123
(k 7 27 0x15739455d4b48ca688f9372ee5352d1461caa988f9ae50c8794706b9320d653c9683129453c3f14e12e2449a8fa26a54ca6923234f303e9e651c8788b2125b88d98b21a5349ba161325a8558f31324d81e6c78d26784941bd412aca38b529a1360de5f49133c51cb70da156419090b743ccb14ab789913631c8f8ab2962368684b3ae2dc3188b16626e799231631e6288a990616a0e88db1214a9093f28e1469388fa0a424e7)
(br 103
(k 8 26 0x22647c9f90d43c46d4134a54c50c32c5591f2450b0ca10f42d3511f5d442c770a34944dd05087a36ab9471473bc12a8d93516a51ce70650e61c4c682f19628cbf8672c22ac3e88f0ae16a1957120a5d5031414b44588f12e55cb99b64fc9a8771662ac4693710323615c8299647c49cb79ce2b64d90916f28640d0f11b1ce25d5f16e51ce504a94e1c4ae94120a26a9288d0a39223e89908a0911bc3d8b71942d68d8e726c46c3991f2062dc4388d20abe84dac225a869e611e52c9793f2263ccab90f23e28a9b8239562ae8688f9ce234d7)
(k 8 23 0x26a54c5aa3614f47c294cb42c0bcb70914243cd2f0cb28ea197b07f5bc14aa391f48c26e85a961960b347c9f94f1fc5385f0f321c398539363389f91b36c216a398e1b62466592f18e4d44691f43c3cc20ca739446d2706d8fe296869ae11b294b094129a6545a92528a4348294b2864249388b18e36c73aae0731ae55d3f2363945290f2b64346d8c744c0479ae3f86dac620c3297b29a065265710a548c8783296a2ad0b2da55c5388f9961ae638e51ce818ef))))
(br 99
(k 8 23 0x1131a4b89c61c682821c830140da418d62262684391a35417c65043136398878879261aa21e6da1255c598ab10f32c4951b1470b523e8795344cf70369aa53c7389911f2d43d05b8e62ac658e70f736c8d83d2063f82128f90f26e40d0526a2d4558559363e839c9b0f744c6592528e1bc81afe09938c82b1a20626ccf07309b43ca70db16e33c8189942c1f40e3514e716629c658ab4243b9031261c40e76a49b2642348704c9365a85a94226a0fa4d49b32a33c0e9452122346905a887126348a10ca0fa5b832956634228710d436c859093546713f2364948f9952be5348290915f1fc1e8ab2fe33c85a4e0fe1ec3e89b0ee21c7791f2065283dd1314142c47ccb0cb26c44d1929e2ae77897a1e23e3dca094f4d45cd4514210b19d0312523e51c8192129cd7)
(br 101
(k 8 27 0x528be96a48c3b92a39c1c47b0da1f4298e314222c14236c8f2461b4b18951166a8690e711e4d87381aa3642c0886f21a5a9220fca29251aa0911cc458a30b53dca28d521a2668799e1aa478710b32943692616a26c8309114a798a684899e1f4528f325c0ba498cf122254d704d0f7294464d71aa5840a51324a1f48d20a21646ca68e314108f294488f329609146cdb14b5f426d772ba2261ae8c85aabaa985a86d9caa69ee27e1b6254911361bc6b90b33c33d6b09140c38c38ca547c919560d72341dc4d92653854c8f8d52ac35d0b0e54143d92321e1342e87394a84820a8799e26e43d0b14f3cc42d5b1ce21e7b846ca99ee528a78e515335d1f0d729c4641fd1321e2d4828970ce3dc2f8a51caa38899470972948592307f46c7383e9ee1ee3d82f14e1dc4986d109284e302f0f65045a86b20a38c8c87d20cb7)
(br 114
(k 6 19 0x1332c259859a2638c6d82e926464a0871a8e1143488c96e23644c6da12226244ab10f22640c3494711e254d703d8ba4d99e48c828a5)
(k 8 31 0x4d4ab87709280fa6a328390c61ec9112a598354968db2cc1a8a324a2542d90e0d61fcb31b629c378710f628c1c8350ba4888711a23c4a87324c12a4993516ab08338931a424c59a26414a399e0b322623d0f14e48c8d89308f0ae494b08651265ccf314a14a778126398ca23c8483996613cb694110b2829687991355c504db09328c28c9390f24a4fcb094e1e62ae8990b1fcd712712d14e47cd53dcb700ca499661f4a393520a679130f32dc4948714a7181ae298a324eb9847cd72123286bac221c35d1906a96e7786b8ee16e718910b736c3e9060ca4b44a85b26c42c2666b90f31a0f4778f324a46c4589744c35cdb24e1ae42c7988b2363bc7b966156848519c62443e89b28411933cf31c620ca394b23e2945a8db0f343c559212464148d90939c2441328d96a1c43487d2660c49693f11626a339951b6114a29750f3254879471ae41503))))))
(br 28
(br 72
(br 95
(k 8 25 0x21a9693727c6d96d26a54c5d0de044be88d33a10e368ad17d2540de2e8db15a234848f60da0a83d10929427c38ca711e1fc8184f8ae2bc418a506e0a60e8928a71c65041688f2ec1e84f8da14e6d8150bb2543dc6f1a41ca1ec7d1252b22e8870491bc0e82b02a32a4a98b0955d40acbe91e14e56885a120f49a99e11f1764390b2a638c2163782d2124bccf36a5f49a90d13e044ca83d02a32a3e8538151c61ac4f89257446a9a11a15e4947d29a4b43689282a2ba1b8bb14a035294728cf11a1f50907a5583d8ab055a4a1a82d0ba07451)
(k 8 24 0x4d05d32c38c1f47b95933c559ca0d20882e94205d33c32cab4943681d067a4a2ccad10915633c1baea0a61968992336c1131dc2b43533ca390b21a9a8438db25433c558254cb2b46f057996174568b30cb53cd702bce31ae212a790f12633c234a732c32c771330dc3699703a6a87194a04191a21c3b94e11a848152820dc1e81d01d29435485236528ab11e4848692322647c858f31de14e7b887254234438da0d529c5095921a49ca09130da0dc3541d38c29c0e60e8a66b89a95a26a38d0306b90a2ac6f09f10a2686ba4a03a0ee1ee569451b65d41d82d0be0446593511a3784d33cbb))
(br 80
(k 7 26 0x1ee999371051f4a29611ca4fc4f86a8299ee2ec8fa2620a569030579e65b4a28a32168795d08d29c978b31de39c0b714c8785d8de48c8987d2bc0a65787296e46c518b31062b4e32166d8b0a4a0e69385788990a20a348bb14e0745698e24c44c6d90b06938c4990e176354738952663b811a498f714c36ca70d521ea78539252ec44ce50e52b48182dc6f254d7)
(br 24
(br 95
(k 8 26 0x67ade3bc1c6729ee1ec158b79b612c969030e320c33cb7b7a15e5bd1f10d51c1e88f8cf43c43c41a163e8d703dc7d11e7193e15c28c1148d25a40c249752824d46b88f1ac5d818d0905591a3cc9391b25a23c06eb89ee2e23cc7f2945c46b15723617c6d8f333c36c6f21e15347d05089a3e9a87991321e2ec5188d14f47cab9ae1461ae0fe5291e81835c5d8832ea0748f08327c3787a0fa11a849251b62dc2f873846a3e16c9f206504969ca328928a20e32349a8db14617cad0468fa28ca7)
(br 82
(k 5 9 0x7d1769991f0d75cc650d73dc65831caf1662ece307d1dc18e468930c723c5b8450ba21509)
(br 107
(k 7 20 0x5142b4b72062bc10aa299615a5d856a6a2ac21e20c5187f1266d4a28a62b4e5125144638b7394538f30de42c8187f13e23c9a92508d31c498db15a17c651131450cf4946590a0ca6d8679ee24e8581288a1ee53832a6ab08879091b6a781dc818ca24a5683b9ca14e638af13732c69)
(k 8 26 0x1947293e574a792516606544c1e86715627c3791e29c0c711e828fa0f46789293e654ba85b9ca848329260fa0cb2dce310a39c8482f0e319444cb312629c21e578671463bc7381b9e616c3489311e1444284293e1ac5399e0fa1ca33caf04a13c3288f0b620c378a71261962bcb310a49c7732c678a30f643c1b8510ae1742d86f0ca23c2bcf70cb2cc38c6b14e15ea792521624cdb23408f8ca394cf18e53c258cb4249a8e32ec03291e5d8d224a6383a03947d5148d1e65d42bd050be1ac32c72a820579ca3e97528aae85ba4a0a65d86590607434833c7d23c1bc818ca19651827c3ba262ec8798e08523447a9e0af0db2cc8d2ae4b43486791e1ac36c8303298e4f8ab05d1252ed610ab19e3b8728c71c65b85587b32d090cf13e53803a6d8b731a3cc6587723c53926398494ba8af1a49a8e510525e4d43186b13e248089b6094268510ca28cad))))
(k 8 26 0x65c770bb073a8a4957326a36c498e6176b0867835c82a1216e92ae2176418352144ccd50a2ae2214c70468a635c6a97526a658b882354535c4999525a5d49a94153c4942150938c1688282cc47a264847b90518e32c8517120cba81d0d64d4af0850851ae8497503a4d44190e0852e6928578d711e658828cb5d40eb1a1ae53c738af1264146d065892a124690303a4d42e97e1aa10e2987a0770850a442cd51b61963688d42414c6b16633c3d86b90e2fc234652541ae9286505a4d4879052b41ae27cbb12a09a3f84a8f62fe414638368e6498368cb28c24c1285310647c3f8bf146254870d653cd72824348f9272ba494215131761ec3587f17128c168af90e36c5f9750954145cc578b34242b49326a6781ee1b8ab35c4184b20a12a578db17e424ba8736346f06b91a20a3546b95e3dc5d8254828c7176b88d538a32d090cb38c2bcad07391a4386f3aa0f45f))))
(br 103
(br 40
(k 8 25 0x514428ca21c22b8a7257d24c65065514575c905d6241959d29e46496ae219651c2e99748453c2b4328e757535056a4a195610398e70fe4b46503426a5f46525aac853c3290a39c8cb6a13523e6b909226495751456545144d86a08521244c2328e174b50150f4c684789b932214578cb32a0d42ba4d51b13523c2b8731b60ee6589f2d42649b05a8db2964b4ae9955c5090458ba0ba59a8a08b194ab232488a2852d8335e4bce499915e21ca291332ab883d35415e6544959d46c169b529e584ac892aa6332be86591b42c46c4fc8f21c4d4e710b4dc2dc195755144ccba9aa29e2b52d18d43432d19504564565950b55d4a38d7153514c085755321e47ccb1453545654f0b50f32bc9b95920649d4112f46557)
(br 106
(k 5 15 0x23ed4b1e464a799d2965cc9789907a26a7b889a821ac3dd570af21c07485)
(br 67
(k 6 20 0x12623c9116611c7985b53c5d116584868c716e1bc2b4450c72643948d0538ba4287d0af1662982d4a74644d829)
(br 56
(k 6 19 0xb309323e0de479132647b9092cc23cdb1944d4ad0498e7175370d71142eccb0e60ae1ccaf03b91f194578ad1324f8228fa43424a4d44f8ca5582d87d0d423c14cab2144245689f2ea264c7)
(k 8 23 0x39832a8a0ba7289f32a3cd193dca091b3944588d8f74946a50d0ad4d485892a3e28a2148da5e0ee5391a13e1e64cc8d0de19640c5589f36c8c8fa12f35ca285a2e647c168c72122ec5990319626632cd7092a8a2ac3799d32a574c6ac208d1949323231a51416a8289836caf15a44c5582d2324c8228e50ba25844c6f08e0f4559590ca11e464198db1162ac8682d26a6b86b13e0caa28be0ab0de0b4638ad1143285713e0ba4c93606511e08f4248f8cb07728a6b83b95e39899234234a70db1ae5684b0be26d7516a0db29c11a22c652cc0e8bb12e1663f88788d14e4dc799450ca2cc428ee0b424abe88d2b439c490fa0599268d9531ee2b49b8db23225c3f87d0d24c829c6526c47c26c9915c0fa2651b232578658b527c5bc1a49923c4644d88d2ac91)))))
(br 93
(k 8 22 0x29a3cc3189b08d39c23273a421963592f03496a4947282e8a2848899331032d4849251ca4f84887ba12af87b91b232394999232064848f95e0328a2898f72426b839c4f82915e47c1b86d1444688b14e174928e51e624487048a8a4d45796110e0d45a9251ca5585cc3289125e31c5cd0344c27d4f2360ca4b50f0e524a7b840c650350ca2999525a57d0b1251b44384896a0e523c8d84396a4946395a2e20a4073534e512617c968af16a188910498ca2888742429c478579ee194a586d28e2449694d0915151936c06b226468f724227d7100a0f436cab0978a24844fad613c15e28a26458db25a3cc9188f21a4649992f13e17d4106911e214a389f18e47c5785d24c1ae4591b2164381c4348ca0a4ca8b711a0344384f42421c1bc932664d83496a29cd5)
(br 99
(k 8 26 0xb316a11f4948182d2ae114348d51434b4c699528ab888d9090d51c43548d15ea686d8712124381892516a1a41f88713c13c6a83123e1449a8710da214a292528432c3dc499aa2dc4f94b24640d4f058c9320c8589f1360b45084f0d2558348ef2265ccf72ae49ca996a5143590315616a6589716623c354831451c42d54f10924e2cc558af1ae1c51f0498a24288d60c53c20c9b0d60c40895708a214a292510b1c47d0899262b43289b1b613e1566b8899362cc19c5b93513e2b50b10b1369188791b36cf70255149904c8930ca1bc1686d0d2534db13e3542844c9ae0fca7)
(k 8 31 0x1251448c8d68f84f25e21c6d8a10db29c728ab35c284f70d73bc7386d95e147515132164b48f8a11566b82995e13cb094f15a2cc144871de29c978e524646c738f724cb724226c3e87112209fa1e6d843cdb04ba2643cd72322327994f4cc8f827d1f28e2d52110b29c43c5593624229caf0579b68d856a0610a1568d9ce0ad36c46caf1192dc0a65ba4a29e8588d9ce1261ca5b90a2121ce4d8912d41734945323e1b613c5b87d11e5a86f26a584ab0ab24a29c2bc8991a4d4088690da1f44d5211145042bc299132848489b0da0f449877022124d50e50ab354713dccb))))))
(br 198
(br 48
(br 103
(br 90
(k 7 31 0xa692221ca7902254249890f229cab96d05d4b49f95d1321441caa68a6a0639d271131144fc7295d36a8c889a822c64fd710952821ce43ac212244c5f0811751b644c4a9221c6558c72c22ec738ef2163489383488139485b2a2ea9285d45d84d26621d1f5f430e89a720e544c21c8143c174aa91f12d2e2a693924a39c8590f1f444d0d)
(br 99
(k 1 0 0x105)
(br 134
(k 5 15 0x25513174b794f1ce464969572da4bc938b0a162fa9c82e89a25e8795d)
(br 62
(k 6 12 0x2c2819b6728b762c1d84910323ca686d95612a2ac878b732c49c4ab4216e9984a89d9ca40ca090f25e1b6a69660e549481)
(br 74
(k 6 13 0xab1664d83911e47ca382fc8f22625a9b90f1132acd702310b5048990e2822786b8cb21e394829192dc35c87aae0cb2ac1b63781c9565f855a662322e9471664886b89b1661cca7)
(k 8 27 0x414128718d610e44c21a4a424878491cc2b84153729c47847ce321e39c5b8f319644c479ca1ca3391a16e3b81e4e502a28c25c2507435c9908716e4245841cc9c8571ca209190f22e9051140e67288f20417c29c46925212728a32261dc479220311160a8e21964d8a989988d2ae39ca792723e464e50be21cbe84684a11e028911270ee2092d2ec4bc2264697529e65844c4392121629c8d23c42c899c61c63b8998be1c44d89113411432ce52ac54c43c43cbea1240cba8399564644991a10e38836c8738c3949b13209a408269225984b48f1021e42ae6b86721e5b81ec8f3942796d0822a63cc818bb22c2b8a30bf2441cc5f9c60912fc7107996e53825e245252fc2fca71021c4870bb1024d89283dafa0e64089b1035d42dce32da244cb0d42043d))))))
(br 93
(k 8 22 0x20a5f92a8493b14e6d91f2061b64385f9ca24c424cb0db43c0e66d8e339c47c0ba849b62ac87865a264089391f14e12a5f96a16e2ac5f0e709516a1bc2548f2166d95523e0f45382e9021344992519623491043a164cca390f23e6049688194721e42c96ae21969d93905d5b4ae8a092f27642ca384d10239c8190f5542fc72a4a2ae129ae0b692a6ba1a041425234730a321c4781d0e217c1e8351ae15636c6731c3cc4084a9ae4d86388707119c778f320a28ea98ab0672064a86ba661de458859472063cccb21e12339c4588d2264ac4a8a9a6642c8689310f32d090bf3942fc43dd14b432c54cb313640824cc711621c5b90f1de35c408638ef57479a3e23e39c47d091de4ec6d8a0a06196638b50292042446906217e968439364cc458b738ca5)
(br 101
(k 8 20 0x13f1ae9994d2b62945192611a21649a1e41424a859561b69188594e52c2dd5714d39c26e9991323279842cdb40c2fc498e71564ec1ca49a561ac8c8b509329453a3e1ae42cb38a717e8686d8a724a6393f23e17c26a264e4418e509296e4689115609297ea99412942fc9b96a16a73845a461569d84894e26c4fcc738c31c79841a1622ca793325614a739192062ae31d0f0bf24431c5f8b711a43ca710b35c2945b90b29e464294e71ae1ae418a747d47)
(br 74
(k 5 14 0x7f23e6b9750bf39c1fcdb2c223e99835c4796e36c9194e2168686d96a11e778738e62ac2ac6b)
(br 153
(k 3 3 0x9292647c4950b)
(br 114
(k 5 16 0x2da818a521248ce30a51dcb08819564b46b97e14f25c798db1424ec4d90351c2fd0f12620673881)
(br 170
(k 6 20 0x10b2dc639411566549d9ae4b49792125648c77847cbf2068984fc8496e2344c8f338c87820509272684818a717e82831c6ba164d8819052442d4e7)
(k 8 25 0xa0903302282968ab2fc40d3725e5ccae93b14224c35cc7494a684c97114f40c40d3906ba8eba96d0529ae20463909694a691947c4ec81b2a14a7787796a39c44c1428998e24a8f8b323240c849c60478c742d250b538c7394e05290938c6550b29a44c4b49b10b35c4597e24c408a74ac2ac40c849c628c89852a1631c38d390096529c65f8e61c61dc4796e14a4d8739b614a498a141424642c8198e1fc6b8b8ada5845390d43c42c5a8511ae4eca686388a23e8280fe6b87d494f304948d2068f93b21a4b43b87126431c719952162685a90b26c2dcb309298e2d4a71ce09b32a39c6b90531c9320c07184149c81882a1610c338da9461a90d2944154707e24a7994d07f1444c81d11629c41452871a060fc3990922620a40cdb12525a85892a1a2e85291a1f491))))))))
(br 114
(k 8 23 0x4985853b2ac9289f3dc32d0f0bb29c3dce710e4bc2ad5311349c9190915e798bb12221c9593b29a4bc4652713735c928adaa648c44d091661ae8787b8fa6d82e91321e39cb500963e9967b89111629c9592d29a494a788725e48c46527166424e31271ce2a66b93721e8181749f1ae2dc7392f47c32c5750f126196798bb1665c45d56108f40c4dd47195554081136658d7aba9b88f38a245130b3226978a3a4a2d4929470914cd1311609e228baa8215e5395713615a9388990e4b4408b316e71849c4cd134dc978e72ae5cca094f1220a67190302323d4d09ba1e51c5d8999c64fca795724e4bc478e728284851c2453f24e4dd1307d3dca09572664b55308988a0fa2dc478b32340e49109b534ab92d11349c739412ac166a58bb1e646487858da1266124ae94d1661263b88144c4cc2454b1162ec8f47ccf)
(br 146
(br 103
(k 8 24 0x25cb38991b63dc1894b31231cae86b97632c2b4af1ae8988591e31c9b8b333209cb12c1a3e468a08e210e3dca592f5f444c429992e240c979530658829f92d24e073114378cb2d61dc5995e0a61ab2a15e2c289822d8332a1dcd748442ca706b857b8a229212fa29c9b2ae16610b1ae09e7191a0823495a23c1a82bc8d1025381c8a21eeab8718e210b1ee4bc338c711e22c599571b63bc7188a5d5954242ec38c9b90a48813e188b70ce46857b2a4e48489110a3e87b91f24e27e8196a15d4bc439132ea868818a38b5ae24ccb08ef44c93893a162c27b85550b52c44c939032ae4fd7505a93f40d2f096a169b82444bd8344c8595738a9d849d7d4345d)
(k 8 23 0x4c85d9b636d132462ae8f96e0ad2ed0318e569731565848188a1ae798ef0db09911a6392f26e7b82266d98e1dc5589938c1ae8594e16109342c718bb0db114b988112f4ec8d0e2848ad554919371322acbe884ae64b42b51f0ee38c818d21b665453c8d13249c3b8fa2fa09e2298326c11a2dd131e60a115a5d88998e4dc4d9b61c4082468fa1b64c84690a1b653853a0657838c8598e484a58f30bb44c094db20659838c538f71666d82dcd742d4108f14e35c2087710a2163ccb70bb0824386ba061f4094b31324dc2289b17448811479b2a4e42c6aa87bb2a4e48d38a57414744cf75c49b857a461c6a08799415f42dc579b623e35d030b7424cb07ba8214132cb08af1c614e63afa5d4caa1a0bb36c5588718e244b5))
(br 90
(k 8 23 0x10e24cc71161dc424258c63f8ad1448683f24c4b9962cc21ca70cb1747388f0418871b6348511165350f2562b4d58659b62ec1f9711134ecbf92623ca10289c62ec3988f06931c5f0534690db44ca112e4cc458830521240087702223c9f0459712dc438fa1961f42b90a10e1f44188b13e558258621ee47c7790d08686932cab0ee27c4392206b2a64dc3c99640c8589f0fa226232498b311f42c938b70de23e58493a1226e4395317423cbb2ba2b41bc21d0920636c998cb1ee1e57d08995a27c969196546550d02e8a70626553721a05411332c4fa6e174538d2878a681ad1324e1e44592d23223d950ba29c1888a6782cc4592224c999231ee10e8789f10b2dc958439062ac21cdb264256434a391311e12c379233dc8190f13e54c979271de21c4c86d89f0a6a6e1dc9c94f1de4eca99270fe279470a204f48c8c91328e1149c87710649ce308f09e5d8a731c27c7d0cb1749b)
(k 8 23 0x1ee147504ac937136584c4a2629c35c7913321e0af44c9b93321e29cb716662c3e9e63bc73844cb712629c739c61968183e98e2564c89b8990bb31c870af2c26656112247c7785b9c655cd08bb10f4b4569534cc47c9912d21c4cd7d14b57458411ab0a6626d410af53ccf06794e53cb79032a638c5b89125650489a5e2d61ae1160822799e39d3310e1ee33c6f0cf29c2ed5d0ab1032bc4508594e638910ab1f52109b1c644c858f72829189d92125e11a858909e639c29cbb16155c4bc9912d2dccc9411534ac32c4da4619e4884cccf0cf4dcab96f04529a4ac9195308b2dca08631e6658c744c48412b35d331068992f2d622c778e720631c4c9232ac44c4587d246264958bb38d95)))))
(br 93
(br 107
(k 7 21 0x28249cb793919643451cef10b40cab8a3a32232538539aa21aad8e706590d10ea08b6a5a464ab8a5927232b08a0a6a554b89393dc3541a8ef0f72946586d17e26c508e70cf22d5d0a9a26908538f72ba8783387112a174ad95d11e39ce515d14e4651f1130814ec318aaa06354558e723e43c4e4a9a429985b85ad732da56c67896a8250c33d4708d21c32d6109360c2cd0f3542340d4d510e135951421dea2843d4539c52c47d4739509)
(br 133
(k 7 23 0x1354ec6a8932d60933dc4188f2d426867b2e19e4d8a08872fc4ed2f14551c4bcf313b2ac5089090f40c20a5f8a149c25a5f8d522c28687a66196424b70d516e95849c898a52d4958cb1714251f0659aa47ca708f0c72fc998b32ba29c23ca12c244cdb)
(br 81
(k 7 16 0x23e415410a7354659222d44987112a28224cb1a266588d0ca17c4a87125a40cb58a719c32ca10f70c433c9b11b18e40c9090f1aa24c504cb1b647ca50d50ee17c5b9271de40c2e6969b633c4da6611a12282839cbf1661ce4894a23e6a8319261226583285994a4081ccd533c2444a93621ea28a289519650823c8d21d09)
(br 185
(k 8 21 0xae9b64aa42395090e316c5985994a25a5f854cd547c36d3315f21e659031e61052fc5085f9ca2824a8529164d4e70234e516d1a50926a67890aaa19e5a83dc3dd2125e5f90f1262b63b8658b333c23d330cf1163dc47a3e2ae2d8818e721a38c79a4e1213dc3dccf3549109126a2844a86a91a39c5b94e1ee23c4588299e16c998a71c64d89d83d86f11e40c718bf26639d4106522c2949b18e388ba890a123dc3556317561c48d411093944146793344c26c7baaa1ca9a86789b2d547)
(k 8 21 0x194d69025f4ca85f2e21c44a9050814244bc7994a16a3544d0a51aa5585296e1051aa4883994a39c39d0923455c58d1f05d39c778e32aa48429d030b5464244f30cf26c63d0f0b52123cc81a263486d8958e3244244bf206122658c70771262125b8c717e3985f9ce122388738cb07f2fc5a88109524c4594a14a0e6af8912cc2342e8711aa5844a85f16a4cca191933c1967383299e4dbb61aa244244770d52d4778cb0cb1ee39882a3e1ce5f84892b19420a958651052fd090cb1b6998398d52121c450ac210e28e849ca07b9aa368a10e21a45f24cb59532be51c3f86524e4bc778e717e2ac4391f2663544ccf329439c529051024d84786b21e4b48193b1021342fcb50d20ba3b93309646436c871661c42f89b33c6f)))))
(br 95
(br 123
(k 7 26 0x739632fa5c4aa94310626439c4dccb1c62644d4f32e250c910cb51c9c92b0ab49c2449aa1a48444c9088f26a554938b512e20d5d1571323ccb890d0fa51c9697d464265230a50ab4d48989a99e51c969361e68790512125a5c4be8990ca226ba90528e4d50b0991562dc8b085a5a6b89a8b521e60cd897725a624be9752e219caa93920a39c488b747c4dc65452a5a42cbe8959965744691f19e848424991361cca7)
(br 113
(k 7 20 0x4bc6da82156b79232ba3cc48c7b16a51c5b844d5720646c95996206518b188b42c1ca5289396a96822c911061dc3481d26414a798cf1562444c848aea0faaa8832564e49185aa8e4144148b47c20c939470912825187308a2343e95d0a53cc3c9352560ec459ce12d23e39c6da4e2444c85d11f2948285285d1e651c8290d42c87087216414a716d20a28ca08cb28614a73872ac24e486891aba246116658919cea290b1754b509)
(k 8 27 0x14e2944d8d73cc2ad0332a4246d8a084c8db4b4468b731261c848b50d75c4b08a098e13644c4892b32c425050cb2ac5c51f11f5742944a9213125f4b095d23e32cbd865156798658d75550b1de28e28e5394b2ae31c939611ae654a090d39c5cd034bc4d8a328a1949128657c26c8746c49d190e74dc3b8ef11935c9c90521243465881a1e51c4d44a8d720a29ca39192427982d50321e898a59031e622640d5320a2ac6b93928e4251f096a3658c4589b24e236658a08ca24e478d71565748490d42ccf)))
(br 99
(k 8 24 0x1732d47b8b889a8ef28e414e311e418718834242dc3bcf71fc58c41509196af87196b212b78604ab9035145a88d4e428e4d48347c2d46f044d1f20c939aa1473dca514128a1363da1628e2264191f0fe1bc9d9272d646c8190b5fc51ccf050cb5276b98cb1665288727257c3788d21251cf72d640c1ee32c4696714247c43aba24e6a9af26e584a3a1623e3dd050f72c29a84399e21240d452328783bcab1c642c8f8cf0a096aa393928a1c646841a0a1ee584d5554264ab91b0994d4a28a119640c4d48d9b649c1791f07a19633cd507b1f44695529c1deae87b8ef5046d889a5e26c508cb20649c21d1924209326410d0b19621d1f08f90b2da48453849a8636ca290f3545089b424d7)
(br 101
(k 8 21 0x7190b09311e1dc1044ec8f09b39c4b8a38fa0a4a51aa7b87f0e311b25c258530ce1fcb084b9ca1e4244952321224799e2764183390f21626ca30e51e64dc3dd130f75bcb586ba1643c57d2307b88b0fe24c6787d4cc3cc52cd744c9190b51cb710f2be95842c8c91e1f4464b70fe4143950911a254418a30e321242c9314b4ac4cc6f1ae22d1f0e313319e89867a361ce7990521633cb79671e654c718728fe898a0a5a28255d1913b14a2451b046a264842d5191c6af837a561ae5749c89112b4251f084a82829ee1e64ac4ad1f27214a728cf10b35cb713348c819561ca2767b90b20a51c918a323240c6b92b23e1aa878f329c2dc33cd706ba825bd1312240c0be7ba1620653885a764ac3dce713b19e30e6ba1e27643c4787709a33c3ea122da4ed1f11f48cb3)
(br 103
(k 8 24 0x2128f90b16a5b8f721a584878771262128d8f30d725435cab1ce4ec8189784088f39447c4c96d51c8490f07735ca08f344c0fa31e47921126718db0de21c7b90f26a25491043cd724c8d83d25a1264887d1ca2547b90d1354ec739091943889b04aa163cc739412061747bae6488450f321c5f51911909144c879ca0992448b10312216c498e72aa4348f97329c24472a6624e9c8518a608d9222e88d116194a2896a6628c555212724649a84521a718574b9a6a5c48592d141514ca9392aa5ac179330f32543e9362f61cc9d8a30ce5b4a092d21a3dc859392fa8488491335413542c4d0ee28cab85b1b624c434f31de3dc47d191093944cce712721eb08cba260821dd0335cb3)
(k 7 25 0x26649a2614e798e721e6b8a523648cb707796e44c529b6023d2709343c538878fe6b92316a5b96142c15619c8333e204a3941425131b64dca191b2164b4870e22e6478ef12b2943283d10929c798771ae6a9ee05aa264192b1632aa2845a94724e25c4ca3e10e598ef14a0f4799c614e38c9127640c3e89b)))))))))))),
(br 98
(br 106
(br 48
(k 8 26 0x13d31c7786f5049d95d1964cc1791f06f5acb087f28e15636d0b09d2dc7784121e6b84f4504ab44c9091f21e42c28c9394e46c4c90e1ae36c7710b24ea7835d0b1961dc4190d2364b825d0f08246c898770a65aca084ba8e4ac979231132dc7787b1561fca50a08a723e6b9e60ce13a558cb38c32cb99133024848d8878fe1ec559611c62fa44d2b13a21451c970ee28c419a616e12b3cc6b88f28c20c5b83109d36c4590d246398878ce1467784283310436c4592e46c4f42552723e46c79923116a783bca734c25ce30a30a33bc5b8d71c653c77097294c3)
(br 78
(k 8 28 0x6485b5223c3d87725e1fc1b86f1164e43065b8639ae1fc14c8b06726d13252332918cca9e348c890a08120a1fc5789335c3103146c24e47c029230fe0c93929c35c3508991f32a504188189020bcd710b15636cf3252226a28798a7116a3879ac21e622ce324629a8d89a3063bc9794f24629c4b8b090a069414b6a3e46d2b031144186c088b2564e436c3787f18e18c0543112a8980d0b753c3cc512f227aa08a75c42bc2267987718e47c4086242c8d93b28e7244b8e20154d71c634d0b226a697908529ab89751860bc1ae558e246d210d715e1bc919391262544388120c31e348b705396b23652c6930c1a8510ee15436c69a660a735d1f0631c49d89311628d0f)
(br 42
(k 7 25 0x10b35c2591635c4848293e43c664f30570042887194517435c7508793ea381168290d27d4f03790a14c5591b0964158125e2424395e15e52846c7125c53c909020af22642c6d89b1bc1bc972dc2bc4a4a51022dc6908693d07f26627d1328a47c32d0f2da578db4e43dc6b8b70644cc1dc438db2ac5b9460559161bcaf1b606236cd710e2945b84590225d4100848b0d24e46394a2bcd3)
(br 66
(k 7 21 0x3349c9b91f31e07729d6b0d348c29c9f12e4bc908cb1ae1ae7b8e313622c719330e33bc7ba261fc4d84b29e1e61e68799629a44c618ef246272ae90f4342d6879a64bc4bc8787529c0c448cc316b6051b09f23e23677a4213e2acb087713612c9794f14e6b95e1a64087b8ef0e344c2bc672361468592711335c4d96e0ab35c09a37a2634c8d8919361c44594f10e2dcc7)
(k 8 32 0x348a34e48591b0320212558109c95d2721ac418772543d9133bcaf11e38c9b88712642c30cdb1ae06194e4e46b8af28e50443cb083244c71946c092108695e558618db25c750db10e53ca39ee15e4e49e90b0a65280d23b95e4ac1790b0a628c0491611b0d25388b1fc34a2e9212365240c83dc69604d30258d3a465788b2422689e885b022163a88721a5048992131c24209e578870ee3a85d18e2882bc4187f12e21c2e8db126cc87711631c7108f0a31213bc6b85b28a18c4f98634c298ab116294310d70db12a4349194e27c3d8e31ee44c226639561ae4b8898fe18e2687111634c44ca510e14499)))))
(br 183
(br 107
(br 137
(k 7 27 0x8f0ab274979472d628e728631ee1566995f2a6184a397636c4e8731ee394b192b25ec18790d31768486d8f621c2149f05325c2ec4b94a0f221cc70c715636c3988112a0c24289f1864dc99093176518498870ba2044b94d2764cc698a328e1842aca505c5347f07315657925)
(br 135
(k 7 20 0x24c214318690ce1d44785d10261882a1624ea784e8851bc3dc698db186528528db21643894a1210e5e48194313a5ac829332be4dca698f23e1bc9394e0991b61dc9487310a5355d2124acb58bb1ca28c4ea5e4e9292561b42e894a0a1843184eabe2564cca314e2be4a50910a2169784799629a7289914a5b84e884976264818d31fc40ce7)
(k 8 29 0x93893830cbb47c23cdb15e4fc53d3b40c9486da122ac30c8492915e242378871ca25c9389f4ac31d4111f1034ed250c326453c2ad0924a7b8a697d296504558992524d8a38f74dc424818b71264a44b8a31862bc4251f32c176908a3a5649c9293713e4a4a095f12e2dc9d8a51322ac728af4cc26484a5e1ee699331cc1894d2d651c6986f1b623c2e87519613a61849cb7214499b710e40c528f704eae2196254a5a9a212605292761470c46d94b4142dd831094bc24e8292f19c36d5f10561c4844992f2ac698ae9093dc0c4498c330634c9087b0610f4a52ec4f84e8f217636c4f9090630e614c4389f3dc97097264494499992061cc6589d1a6584c18504312ac6d8a3a1263a161212946996b2822644395f16e4a49b91f0934247f103105494e7)))
(br 93
(br 97
(k 7 26 0x1dd1f22620446c8f94e60ca095f2764a4a394312626c4f4538a4a8e49d0f2960f6828a785f0ee24cad9430f66d86d92e06d49c8d90538c2e6818ce21e36ca311f49451ca1a161c6414a390b21e1c6a796e24247c60c55a2625616d2718343c65d2518d53cef10306d9672065fc498ab2b6cba36414a186713643ce7)
(br 87
(k 6 21 0x60c5344c424e32660dcad91f2824bc959ee0e48f92913a434828770c40dc4a9de11f2dc7f0e30fe504cb0ef53c38d1b0ab40c14cd306f39c1a412a3f8aa528a7)
(k 8 25 0x1dcab91f2fe49427c339de394378818cb1de63819d0925c0ae47c7793e2126388d8ef0a64b8e228c1cc7b03d9de43c818a324642c6108d92e38c399ee0919ee398ef24a1fc2950d0de0c45a90318e28c7294e0733bc948f72365cc8f90b18e40ca68e349c53c174e311b29c6584cc9712a3d83105524ce703092a23624c718d2534b7049a5e39c9290b2861ac2f8d318e126779130de28c4f84f8fe1ee34c778b70de3d8e32ac3682dd8327a47c8787118e38ca786f0e64e84f8032348e52dc09a53c7327c51c6706206e14c9311b2ad0909f2d48191e15644c7191b19649c7782e96e0e4a68e721449420a2985f19644c8791b1a63dc77895294a78a716a064174db0b51a44989d20446c4bc8d9ce24646cb89ee1ce8793307ba86858928e740c518a6a2617112e7ba560e325c408932940a27b92534c9b)))
(br 114
(k 7 27 0xe30b543cdb26e514a99712ba4bcad96e16e4f9c527a4ac42a4621e7b8b8a9e16aa0887a9a49436cd3038d132664f8d32bc5185b92f18e504928f72ac0b52dd4d46c02d2dd0924a53c4091b21e8f826d1b39c43c2d4af40c2bca7)
(br 79
(k 8 28 0xee4ac6192f2961ec819c60f64d90f09b44c16857252186bf88f102264858931b612b2ce55d0f10d3dc978312724843dd3707324c484849de47c26ce70ef44c30c8f13740c5789190d23e4bc26d03216204899c65a8154af2942bc829131862644088f21e24c6da7a0de30cab1372066587b94e21e1968494b2160d4206428e30d61d4b51092ac48c7b8cb2129284393229c2d449d0914e3dcdb31c0e65a84283dd372d50927a5349489795e40c5fc9e98e14a3dca71861ee8680ec2a8e631c4281cc772d44e56b21632c1dc9b129226a686d43cd3)
(br 51
(k 8 19 0x9d824cc33bc7b8990b726c1bce718e4e446d0d1022363dc504ef49c2bc3bcc344c2bc32cc72944a429495a5e698978c327681825c5a8b722657c2f88f0ee7b8c318e8596e34c42c6127a25c9589d24e16e204a188f18e44ce309b28c82831d2510a1fc718a316a4cccb15e0e349cb394b27a29469986186738578c740c3bd2912f29d470619de186478b71ee39c34c6194a14a39c9b0e71dc1ee858d31465acb08858ee53c7398e25e5348294f0be49c7b86f19630ca70630de42c4a92b196584368850fe39c408899468188294d2750f)
(br 58
(k 8 29 0x43c5747c078399de12e8686f0ef50cc325e4dc2a8f728c859130d224a529090cb53c7388113638c2887f0478cb39c9587f21242c7192f0d23bc30c4c88f25e518f70434e721e6d89709730c1894126c2469393b25e5cc9986301e47c8790329cb51560b6186779270e34e43f8971362467b87b9964bc53c559ce1ce1ce4a87721c2ac7b8c603d38c818e729429423cc351c3bd290ef19626c51a1a578539472161de3c8db25e4dc738e31961fc4b8552120f64d8a5156498126658db137242478ef12e5289290e1dc32d0b0858a68984b8e210944c8f9c612e1cd270da21444c1cc992d43bc4f5132ac49d4114615632caf0cb2ae36c264b529e28ca08a71ceaa82950b26cc7)
(k 8 26 0x1869589323607334c5d0c340c3587f29c18ccb0d3084174770da1864286f1022745b8698c336c2750511f05a4148194728c2dc28cdb49c30c6989d0fe4d8858db09721c8184c8a72064981a63489e8991e4a510e144389270f442c6f0a720424cb70b71b44e8851466384794326e29c6584398ea68178c739c2948492b0ba898b085b8ef14e23c25c5387a1e442a12129174870871869389184398649ca390b252a784e8992364a52b2ba0e629c698ef18e1dd4d09918e48c8d9431a624c1cccb0fe40c25cc312939c9b0cc986408b996344cb5)))))))
(br 161
(br 82
(br 105
(k 7 19 0x21e21e48c9589ea2630871b6228ecc89589ba4ac0830aa621e81844c6148431c2123617518410a122783b10648c9588990f22c3d89518636c40cf310d4a499863a3638c7905d0a61c44d8bb2262ac478d704f0fe308f71860fe3dc299b61885fd4727a4cc7192927c58444d0f1e63bc9f82f25e54c43d4f10f40cb9855a564dc8d8919c6266929290f40d42a88b1761c481)
(k 8 24 0x10b484974f4c7584d72521cc9c8831214143dd2312343c9389d8a59231ee49c9793732e1ee8798e898858a61ee3f86da5621a42c4ac63a4227c8792725248d4f0af9ee8d84c89e94e53d030b189493e639c61ae43c91893226778f308112f24643c8d98e4cc538d739c1ae3395630c4e43bc1ec458c229c85a1a21a6583190644c29cab2420f32d6398cb2261e845aa61333bc8590f46c22c9b1ae1813bc6ba5240c0fe339291b63dc3583f8e2638ab88b0f640ce31020ea204659050731744d8f724230c538610ef18e0ce3f92321e1741b89f1c632c8b053021204908c314e22c830c4bb))
(br 97
(k 7 27 0xd73bca795328223c2989b20a5cc9ea4e55c9d895a52146918cb12738c1c69493d26655893a7e08226c959332e632c7193f2525a8879e61e64ed250ef4844cc9712746c2d48d8a3a1e414e70a99ae51d130cb2465f4a38db13e1211b64344f98f2c646c9d8f353cbb15638d0b)
(br 93
(k 7 28 0x12f2169198b29a4ac93885a422728284592b40c48d7d084a4248c93aa610335d251634a442c9d21a18e424a495721a12c948e51cc42c87a661ee7991b09b21e4349989f2420f44291b39c30824c3dc8f0ba4f8a31962046d96a1ca1ee4f94e0f71ce4f9c6045a424247b8630e6414d724611e4f88121a38c8d8f31ec424948a293e43cbe92521a46c799de25638c8d90b2ac2ae6d933216604698cb1e632e7b9032363bd13)
(br 113
(k 4 11 0x31c7b89f10d28c9093d1ca16a81884a36414858f3)
(k 8 25 0x858db28e27a6595726611326cf709b4343956129e1b6939050c746c8786da0604b26c2087b23624c6d94f25228e818d727a698999de03099640c6d84f8f61bc409364cc9e8d709b214e71e61a63dc8d90b0e732c8794527a35c3dce54ac3cc8186ba264ac7794f11e3dc8793a0ea1746591325c2769e9291e65cc7389723640ca790f0e74cc35d0b1ee3983dc3dd2736c21cef0e623c4250b20a40c16a6da262ae9e826cc7206414e70c724e39c7792b43c21c971e62163bcd726412b49c919564eca389932e23c9789da7a5cc818972161b67b90f136519095049192f2fa20413a849de24c909370820ef55d052922568d86b8e640c35c97a1e13a858878a791b1468498e1ca3dc8687324643c10481236658858e513a5586388121e40c9b8d31262ac9484b23649d730d7206394518cb2820c736c9389d424559051a6212949234f424a6b9e639ca7)))))
(br 73
(br 107
(k 8 28 0x908a527e424778e720a47c2166995644ca58cb42c288810e241414c5529e132818818de4fc1e5091132ac4f81e4a71cc096538da2747798e13a9980a719ccfa7a2543d27240c9989b0994ac2a91308b36ca58770da2750f07529a7288191f1fc0e209b9325284d0da3c98e274970532dc1cc42c8122622c1e88f30c2dc4fcb092510f4ac1b52930c7284c8c6256778949031de6d8818ee1326384c8392ac9b8899e6518878e724244ca997d2b651c116879252261a47f12947c22c5710f1cc43ca994f2dc6382e90523e0f50915750414c4250f42c7789c94a10b22c999391ce23cab045a2643c1a447a0a4a4528898ba0f43a86728a13a8498611329e3bc8fa129781889d28205ca391f2a64e48488b0c628e1d92f0fe39c4cd7d226514024571572264f4c70c7294558e51bcbb)
(br 97
(k 7 16 0x4cc792d4e714625636cd30479b665a1e4142d52110f1b61dc818a746c46d5b0952dc20aa992947c43c51cdb44c0d26d8d32fa19c9d10512b28c5a9250a32ea8f92329e4e455cdb2420de899de20634c4d8db28e1dc8292116e44d0b0b51de39ce3)
(br 81
(k 5 18 0x71a122549188f2161de8796a2ac9d86d98e1de538878be2ec424cb20634c79839)
(br 77
(k 7 21 0x72846cb5132176ad8e339c818ab44c8d87f1960e67380d0694e41b89d24a1b4408739761c64c8ab09940cc726613221e638750f627c9986d13a23cdb0e721e7984c90f13e1b4d30c721227c2e83997654c3b88726623ca5)
(br 115
(k 5 14 0x8f494998a64dc398690de0ea4b8250a39963c8a39e626453887)
(k 8 38 0x13d48c43d0b11b21e4cc4188b36c4f4a7a5e0a62586daa604134cef03a9b63b85ad0f4ac18e3c8ef0ba4b8638ef07712e459765286d10b25653c6d871294b592321a6ad0f28e4cc9b87f1de19629c4b04b10432c9583494e1c48b29618e5d89593d0a21d46d93718e4f91b05d17627c9b8878ef294770bb44c14a14cc725c1de958c723648c4f81b91e4dc8591308214c26e528db32c55137085976554918d331c45aa60e636a1215b3bc8589ea262565d9560aa31c5589947c0990d614cc72fa44c8f9252a646c5588b1065288f9764ac9986d2c2818438559de4e8898ab39409f4248590323e6543b91b2565288b0ce1b47289d38c2ec1d41743a8e51cc9592126646c2a9292962ec4fa120ba43819cc7176a68718a613e8f8438be1324788992e1a65387b039a1e659032d421e6992b0ee2747281927252c659031c647cf30b504384bb2a175092367185f0ef2ec5390f1e6394b7))))))
(br 51
(br 205
(br 82
(k 7 25 0x1e621c3f9291ae22cd313d2bc02f18c43a1e3dc0e84395e25c4d91e0e65b8819ce47c25d370613bc5fd1b0ef19635c7389b082258978af1ce26c47c3d0fe5583ccaf24226c3f88b49c35c46cc31dc869165048294720642c5593d0730d2278d716e44c978538ea2bc3781dc030550bc3785b2424341890612a3d8459361c42ac7f0e725cbb06907222c108310fe4849b89b27c0de34cb092b11e22c7b862484438658f22543b8818d325c81)
(br 91
(k 8 23 0x4acab12b4bc418cb08dafa44cbb10b1dc16abe89d26c1762ad7d26ee282757f32ad684e90e26426c971134f4af83b93d13221c2ec972fe2e84ad2f13e1fc204bb1274243b9c61c6274af8719ee3bd470bb0f349c7191b21e25c739860ee1b41dd7d27a51c868e30e3264ca9812162744a94639424e4bc3b8ef38cad8899ae4847390d21e47c5fc2ea8e5784f51324e216798869ce1e6878579de15e1364e9ae2165387790f21a38cb190b29e55c73921236618798bb2368f85788697646ccb13d23e38c658e71325587991b3954d07b0ef15e0d4870631542e8bb0620ec1b48314e1fc9382e8ee27c4a8ab0bb2264081753726505)
(k 8 24 0x2122bcbb1ce26c458cb1de34c3bc44c63cd7204534e727e43c434af1a646c949861164e84090e0af35c948cb23642cd991f1ce23e35cb08e315e5d85d9ee1844e8d32ac0bb1bc61b1e5384586d28c1ae698a30ea1a64b9326541e686877a261de8d90b1031de2646ba3e21a46ce710b10b27cf70af0532ec6989d0a72ac6b8379ce1ae4082e8ee15e51a5ebe81ae5d9371c61e4a79022643089b21228c578c307310253a0a38caf17630c909612be34c7790925246c8688fa1e1864090b14e1ca1e4409ae21a116619ce25e2d43783b21a4fc9b8ef1c647c938e72642ac5789741430c7789b26e1867992f1a642c7194606920a0e4c30fe3bc9d5ac49c8787193d28a4dc4b89b44c2bd0319647c85838cef2fe42d090e306123cd304d9767b843cc329c2122bc438a727c7ba0a1a639c7b9320ea3dc7390339443c94861a1a5187790f27547)))
(br 216
(br 151
(k 7 19 0xb1a8a4ac5cd5b18e4849b885a3e29e26c2dd7346c2dc6ba1e2927983cd0b44c46c8995e1e629ca593918c5d8f715612c3dae627c5189b15e394d3042d0f31253d454f42bc528859a626d0312b2b635ca793d21e3cc5786f24a40ce702145107224e898990da5b9030512420e43493e16a1ece71e61d4408870af10e5585b9ca16a4f4898991a628c40887174e3)
(br 160
(k 8 19 0xa6be9ee38d1327a31c9b835c5313f2dc63a1639c30c92a3624e0e5050a329c16e4fc531864e8939320f44dc718ef13f4aca79c642c3a88b13229c5a8d749c27d251134f42045384d9562645a95f20a7b89ba9239c49c9b8ef1ce3dc3aa361888985304a2642e8298e226ca51ca1321e657c858772dc42cc70c696e9285b94e27a38cc31de1568694909e93673893855a3644ca512525638c6346b226828e518438cb98c32b657c49cf715f2ac6989b95b1ee6b8c783791e8588990d27c3bc7b94a2c62eccb29239509)
(k 8 25 0x718c712e2942dc9d1761764f8a596a0be6981c6558c747c9b8ef16a53c8683bd1330c73899882a4e47c63a421ce10255a3624e48435d1f42c2745a8a715e47c9e8f343c15e28cc311f2ac870579562168988714629c3912b24239c798c722622677893a360621e45246128c44c8da6e2e61de5a8e706f4148793713231cb68a747c49c14ce70ee28c6b9371de1968791b186e288d9ca5ba9a6ba9a77997196484929792ba1dc4151f2725246994527e29aa78c72123dc5283ba6e1ceb085ac61a9a1332dd6123e684528c71ee87889879a569e82ec909ae23628cf71a631c9f87ba1e44c5cd1f1452b652c9f8a31a653d3d16b24a47c898a316a30c9b99617649d2b42d5f)))
(br 82
(br 60
(k 5 20 0x2164c91307632c9587f0f640c5784f1062543dc6992e39c51cef14b20634c8110f1ce618771e61e640d27)
(k 8 25 0x3dc478d32421fc3588310e25c654950a627221c99043a163bc3b84a88739ca392f16e40c798c3020976558798f71d44c84390b25c1cc8f0bb1fc1e643d4f11314c43d2b1de4cc3f829a8e4f4d3184604af13921234c6384203532c558f313230c958970970945d87f1c425614c8b0ba13d35c870c728e1e6878ab2563bc5d9a62dc4f86384597627c7f08b12a05e478d220a938210bb0459769591b11e484299061391a4a089f0ba4dc3580124221c6383a18e22c6b8f32424dc478ee0e620c818e71ae20a5d82125c31c31c531de6647989f1061745d8728791f25e1bca392727240c7992b1de39c9983797628e3f94129e2dc3b83b92e20831c6f2bc2ac658bb1d455022cd3484810658ab2044188f06134c538c307a26423c5d03790b1563083fa0617c478830611cc1e812932174938530ee13c4f9162bc31))
(br 91
(k 8 20 0x13765c3cc6b8719861e49e8ba3dc58d1324212a1e62e8a321e4a46ba160d62549d10b31c558ab8898b3a162e94b18e39c44d1b21e3dc35c2f1ca9785197f21ce32266b92f49c9c94713232a778a59e618429c9512e21c21c4a8610be2ec798318e630c4a4d72165189792931c47d7f11f32c738a7843a8e4bcad8e71e646c8f9273dd7d43d3344c18ce30734844ad7f2c24f435d0b29e46c308878b521c236718ee0b538c99040a1653844d0f0f349c7392123628c43cd721661842cb524e3cc348530fe13c4a93e1466644e90f26e46c5798e23672a9a226274a78579c630c20c731560d72ec999022663bc970bb1ae6588792539c7b8174a32641328990b31d05)
(k 8 23 0x955acaf5046389712a174349390f653c6f09f4a4719de17c8d90b0ab3dc44d0f18e35c4ea120a62ac7985d4940e65d9212d64586b9ce1e41bca390e0e60ee156b0a4a0dea093329e25c3c90209389640cab1a61ec8490b12e174a38c228e38c5d92921e46c858be98e0e6409271965a84f49ca263bc738f329e1dc7188b20a174a38790ab1849388f05d4244b93207f12524e5795651ca30ab24e216978a30959ee5d8409a61ae28c69a764cca396b236132779030ab3cca78848ee5382e90d24a1c61bd1327a2ac4b8d319656c4a4d711320421ce70e34844fc93a0607935c35c9742c15e73a3608163d0f10d2c243c39c87b6638c44d5b51cc3)))))
(br 205
(br 40
(br 132
(k 8 24 0x514b19c6574a593f1a60964157d0c328c7291b25e26c34d0f11b1a6b584fa1604738c6987f0e646c9790b2ec0ba518bb35c176258e32ac38c728d74dc2bc35cab32c2bc4f93b2be28c4a8d313a21ca39ee07b27c2e8711065cc478d7021cef0a6254a296727e4bcb9a5635c9e89b28c7287193d1ee49c209761deab85a9966d84f8319c636c5190b2e64dc65a4623e4bc9380da5790613a6b89b17689871a362366592331a12f2ecf72160ab2ec4d87b2be21c4e8c6a0a0b40145d09d084aa89596a0ba4c84e8da32cab9b60af976478ab13a4a82ed3d32a2d49386d27c28ce299520a87846c2d394b7)
(br 144
(k 7 16 0x1de36d6326e1d51318626630d051531ee53c579ae0439aeb093f2368584cd1318f42c959561ee58c4fd0b0db38c778de1c61768593e23673847d630c32bc5591b26628cbf8d340c2dc6b84fa0610e778f729e4942bce70c323c40d610bb42c40c5acaf46c1ca5aa6e24e2dc8f9371bd970b715e1bd2f)
(br 48
(k 8 29 0x15611e898b526c2793712a4ac2587f09b43c2748727e1ee36c8308746c43cef2dc2565b9320da0772dcb093d21c2dc4e93623ca32761c6ab90305d96e2accb08311311e13c4a9761364390d2061fc8285a8ea16e4c8ab1a42751f0ab34c44c5b9ca1322dce7087a6632c4d92720a4dc9794f2764942750b23e3cc3a8f705d8a3504ab1ce394818d31326b84fd4529e58cc584eaa648c21d1f2c221e8d84e8d74ac48c770872d446cd31613bc3bc93a1a20a1de4e9c610e2541d9ce2acc3)
(br 228
(k 5 12 0x10b42d1f5254d32ac092316b29aa285b872a8a46d970ca8e52aa5ac7bb0271872a764149e92f)
(br 24
(br 76
(k 4 12 0xa30fe2047389f1ee2ac378b51ae23c2d83d)
(k 8 25 0x35c938da0ac8f84f0771463188f9de16e8290f1413dc2ac5f4b723c48c38d6b20623ca392b1d410a619ce08f30cdb10513d09615495a263dc9f01b4b71ae5fc6f1ce2bc4f90321e4d85d8558ef1b632cab8e71763790f2363f8b191b13a4148784e8561767b9021b62742dcf753c1465ba4a16335cd30a313a13a618db2d42ec36c87aa649cae88523e394b71bc3b84291e34c5185b8999563686b9de0de09e5b95e0f42bc750db39c5a9050d70e614c5d09b11315e3785328a22655871a3e136a788f9ae1ae6990527c3cc8fa4a0852ec214a995e24e5190513d5042acef08f35c1ac1093a20a918d330db10a990b09f49c8d96e1d41fc8107f43c30d4714b5842bd4f0c31dc44c9b26e23e738619ae2266988d89d1a6154db1ca10f2bc2acd726e3bc419463dc1fc44cef2061d436cd721e2d47288995e10f4acf710b17473840a9e0ba9495723e37830cf313e34c728d749581))
(k 8 22 0x15e23c558f30052dc2dc810c336c7789f0c339c43d4f0d74943f8f71a615e72828c852640d2258730ee3945783a94613a7b86992a1ce43d030db0f4b50c305338c6d8d32aa4dc21a899de1de928478af1a67989f1ce10a7b88108f3943bc6990321627c7b8af0db4dc4e96108993e30ce3042a1a23c4e9365a88f90b20634c578f71ca6bb021ae7191f30c659571ce4348d96b14611e6d96108d986a78b50c33bc4d8f714743c16e36c72a2646c46d0b14618c434ab13e24e778e70ab9868f8f76049785aa465d86349d0da30d05))))))
(br 113
(k 8 26 0x15324e5ad132361d51328e65c44d373665ac8d87b9b66ac61abe55c1ee579392d6534a58cb2ae46cafa5615e7384f8af4ec39d290af14d44d21084a4ea490511b12744c4c9053cc39d2320642c4cc8994b10527c859031634242bc9d88b0bb414f70f746c27c8490e2a61fc9707b882aae5d9832562ae2787b0f7274184970f749c2bc8765c1ee5d9ce2fa2ec4088527249c5a86113aa48849ca2651f16b1271ce25c5287710e618579961ec9b8810ea1e67b8db1ca34c4d8a31323c812d3311354c6995d0f222655d4b1334a49c9231392468686187b132294698972923083dd532aeb1891a420c22d4908829863b89d88b0c28d85788d82e15e7987b246265270752920ba579467784c84e8c234c8190b0f24848f8e71ee21d2f)
(br 149
(k 8 21 0x14e7796e1b67b8e525e186798429a623630ca30b70ea3cc408aa1e61e66195e0a312e618c208d96a619ce1864f8408af1864d830c9d1ca4245b92122626c459531462bc739ae13a43c9985b91b25284a960fe3dca50c31b69c83b8990f647c29d1b1ce4bc52a067390322625277afabe9ce40c89a660e75ad3d0b51de8f8579e61ce3788993e2069186d92334c3bc7388725e4f44d8d724e408e510f1de0de5792f0fe2d49d09d1292d50b13d14e27a878f323639c5150b11b264b711f26640c8594a1a62126d8f31ce22c4f9ee3985b8e721613a4b91b10f34c79854cb71ce1c4f70af2943dccb0579ee34ca34342043f8b714a34c36dd109626410e6d94640c424e51ce484ab)
(br 77
(k 7 19 0x1131b65a85a9964a4798811ae1a663ca52dc869532124cc9488b0f713c32c9f1a610a2dcc30fe5d82d4b71ce0e73dca54fc35c12c4b9b69b8879ca0c343c0bcb7132518188db10b4fc5187f16a4e84e8d32065586984b1ce51c3c92116e40caf)
(br 59
(k 7 23 0x15ead94a778192421c41cd1f13a2041c4ab10a28c4797615e5b8b51320b51cacb8a521c1e68f9274f42bd0f0bb1b685855a060af1ce4ed1f28e4349f8a31233bc40877ac215e5a89f0a736c85986186698a284b2c234c9986da061163f8e721e264d7)
(k 8 25 0xa64f4848b721e44c9382bc7996eb9812c5cd8328e32c918db1a613a858a68f91327234c8493f24662c9390b4f42bce70cb43cc30d727c10335cc316e42c35c9f1ce43c4f4a70bc47c991130cfabe1ae4e8814f42088990e534b086b91349444d7d1961ce32d2351434c6186189f35c35cdb057a1e7385799694872a6e0c3153584d70d739c3dccb26e0e710493a4a15b4f46d95326e494f313d48c14e9e8f715e2dc9b97d47c1ae584a726e1fc978af40c0bb13e849414f44ca2639815e9e9ae15e618db2463cc494b719627a8f85d9ce0827b8398c20974f43dcd71a632c2f0859769493729449c35cc18a51a69e8cb1ca28c60caf13d5ac15eb996e21c34c538fe27a32c69a121966d86b896216b0857a6e1968189916139cab0bb08143cef053051a52879131324dc93a1a10e30c5290b2aa1849989926e2dc7b88f1063949792722647d1b))))))
(br 132
(k 8 19 0xab15338ce35046f15e524ef11331c38ccb0c334c8d90f12f2a67b8718c71ee35d0b10b0de28c990e31ee27c6591f1329183dc7795635c878b51864383689f414176779051464ac4789d10e3dc658d352c5b4b08a09c62a67b8d7084c6871a461ee9786ba1610a5e5455f452d0514543c634952920b438ce52dc1cc23c750872743883198128c21cb51411fc1349912a5241c5050ab146368a58b532c604a48bb3942822ac4a899146c096132a4149ea4e6d8772144786f24e16c28c871ee1cc5a8db02135c0f47131a2c24344d8a316a25475051986368ba8a324e51499095414514634e320a11e6b91b2bc5d)
(br 144
(k 7 29 0xb088f40caf27e4148592f1963bc39c6113644c9b8999ee21c3dc9d1b631a176a79ae15e638999a61862ac6b9462662c258c778d330c898d705a0282ec5786129a3a89d1deb682ac57ac2928ad90b09f2066196a0c748c92891a164bc3d13727a16aa58aea46415c509388faa646c738f726e20a9192f18e4958d0da2d4b705aa264cce5)
(br 48
(k 8 22 0xf31a628c8185598e3dc7790f46d4d44caf92f1de43c7b93d18118d35c638ef1eeca8639962fa266a6a3e10e169492dc2664e8bb18e54d0504796e16a4380528a40c428e31de4347b8d317424a43a4631a35c87932071a4e4390d2462146983d1763949e90f206e285d9ce0a30c643c6396e32c8187f1ce0c712cb51a62563cc278632ec9b02e89b21c6b8ea20a0d72749f8c3a364342ece714d43c39d2363428c8f84d24e48c2e8b51ce1dc8718d34c49cef0871ae23c3d08f17647c918ab1d4c3)
(br 114
(k 4 6 0x1562dc2bd2325e4948d941)
(br 30
(k 6 17 0x4fa662144a8998ba1566b8690478ea18c2b8f30b635c5acab13d2bc518ea574d28b532a514698d710a0c9861ec30c6d90e0ea186189951ae60525055b2a17499)
(br 76
(k 5 13 0x4ac5193d26c518d728a4340c469a9a09b4357d037842898be90e4290505a10a2ac95)
(k 8 28 0x42a2687b1a434858f72365b80d0734cc2981d1021e635c618852749795f0c31992043495604a2d4db042986388bea4604a1a4ba834a9a2685b8db0d22045aa4a16e828408951543682d06d0918da578ba96a27a7b8c7081494214d70aa3a830d1b1a626c638db1ee1ac278a304196e8989d1ae1d42a84229e15e8984e93613644cc195f2161025b90f1763cc35905021174698ef4cc47c918578de368818e8a26e285346f39c20a57a4a25626cb50408e66d8398ab1d416a4d89d0ea478b68898cc9b640cba8d315ea682d20a28c2e86d1537143a899a3e16e929ae156206479451de0da8990d2161ce8d8798b610a8785190f21a46d631271ce4d823cbb2044fcd70409ae4e86b9a6618378d715e26ce28bb1a64142a84293e1365a86d1fc3104e95b30c27cb505a21e2147509b1462a8c08c314627c558af1ee51438885246958429c64f487)))))))))))))
(br 97
(br 113
(br 99
(k 8 28 0x52c3a9211de48cc0891a8ec683905b68451cbb44ca48a392327e2b4a98a3a429d84fd474343bc6d905242524a697521a226d593527410651c7785b116898670961cc8695e15344c51cbb26a41451caf0b51f4ca9495e44e45bc91a8e29ca69674f4b182bc10acaae611c4b92344c8696327c27aa394942c51c9eabe2a642c9f93d4b442d43123286948849472422ec9493d2963bce70a0a7e26a5696346c51d4f1051570d616685ae22e256842c56ae22d85bd714ec7253910527ab18859236cc5c45693516a2148b08b123424899760b789e29882aae23c5acbb16b4ed871712aa2de5d94f276a982c63a8ee2b51b47c2ea8493d32a0db2d45294b116214e716f44c8f85aa1610e1e44b92d10a4848f8d2a1610eca8b7a262987d10916a418418299575bd350ad26a44d1b13951527)
(br 133
(k 5 16 0x2924e96e59c8d8ab15a3cc52a4e44c8288fa9628e3b825c9d4fc4f88b)
(br 115
(k 7 26 0x23e2de19caf94f28655c45a0a1e49f88f83495e8d82bd1b36c438578a6a369589191b1054cda101da3e4b8ba92126a938415094a5472761dc46d3f32a4d4b394d2a615e9189fae21e446d8707a0ea47857b4253c778bca3e15e958a38ad4a41342709b56cb503aa4e1b6918f318d46c49d2928a2149fa1a16a3bc9f91f30e2f26352105d8c223ca526a2ac6350528a21d4b027228a3e4a4a2a124fc799351261e53d)
(br 119
(k 8 26 0x4ea4e3cd472ce554af93b14a27c5ba260cbb2a24d1355c2750d2c62769f95309aa4e48caf9532121bc458a76ac31a5790e15e48c8692736c49c43a9614a24e8691f1cc09d06769d132bca584b0e449c65d131dc2bca39952865249693f0db49c8f84e9e6226a58732c6bc85a84ea263086da5213a0eab79632b651437857a7e64c21479883252a983ba7216e3094b414242998a383791f49caf93344c0a2379b62264853b082b1aab8bea862a657ca796714e51c339431b64cc93ac61b69694910513aa58a597d02b4b50d1094a4bb)
(k 8 25 0x9195f033ab18d229ca194d46c2d43a9762946a89728a2de959b652c2b48f109116a392127a2561af2bd8114716e569570af0ea918ab0b50ea5d8c392e52c0de5782b1561ecdb88b2ae2b44797917666d5f44c22695a7e0af13d22cb3a261764b89b18d2ac9494b2c629d7311330625ca492d29e57ca688996e9c80ba9a8a51aa275133cc09a8486d0b658c3c8392524f45287526a16e14d0510a0f2414911130b69f84f5090f449d1b11b21c25c4f0bb22c20a5db0ea792e3496f10e4b4a39392ba05327e82b0e484b98ab93f44c4144baa62ae4fc5b13f2e2554a99390b651d3b12920a4581dd6f2ec0ea348972269982ec9713f5f45b8b525a2944152913d3542717110a13c4582784e21d630772528d8348bb49c9a95e0bea0a4d4ae93914a0728983d1224f44395e274a58812ad1f)))))
(br 93
(br 119
(k 8 28 0x21a14149c4986390d44c75392684204ab07216c12b1ac6a7657c459353425ac56d5307536c1c8af113494b18b0af234c21a23c752925f4a982528a292308e70e6998f329e4b4771611611cc639a1156268c69090bc4341795f26a5e44794518e8783083792553d291631331dd05090a664e81a6a389dade49cc3a2628ea59491e65145250525a4a428aa3a1e35c7394f26c41445848a128f84e89aa1e20a5d49d8baa6a424968e747c43d4d09489f43d4511f2ac274a98af9575351312929a4ec3194325a47c4a47151c5bc849570ce50c6d8ab2c2514c1ac608293a2d49c9555f4b093b2864247394f4852b)
(br 115
(k 7 20 0x35d4f13612a8688694543cbc849a5250c40c670828de1ae87ade2c629e9194e136638ab1292b643d1b0bc8a65194b5ac5aa362047715d5cc8782ad094149c82887722c9186451b31c52c95a5221220a4587b21e9e89195a53d1f0bf94e0a2a56399062acaf)
(br 107
(k 8 20 0x5bc8f08291e11e2e847a8e28e27a2618e1f8c883619115f34d131b6414848be09d2be51c6f11c2e68185d2125f4274472562b51f047a8a4148f8a50c613a9d95f4e434c58c8fae6a786d88f2761b663a5a2664d48990528250cb088197b56c4d94521251d250209391bc198b78be23c4a9561cc534378631452de4083093d4ec23d050ea61c4144156f42423c3f1214b40a6478be14b13c9e97f2be26c4285f24a44c5bd052745bc49c8f31c4844a93d0ba1cd1f1912ad0b09323e4146993d11620a4788f95a26ca18674a41264ec9d0e61c4a68a185129a295992664e9a11b62945b89b29e4d44f52709e93a6045293920ab0ade28613a93a1605693a22ca2a262f62989b23c26c4f513424134a6a5a29e4ec9698e2ea2c24e4b7a5655c9d885a5a136458d35ac5bc4a90b26620c4294b1022b42e8732724245b8a50c744c45a3e0c222c8489514a34c254814a50f)
(br 135
(k 8 30 0x47ade34c2087b2568989593e2bc4595f2ce5bc918cba8e554a59572763622b8a38be1024f88b44c5110604baae898ad16e22c931454b424e0ae9691e22c4b8af2be1bcb595708f2dc9d8b7b1631ab08a39a627a2f94b53c24e4f48f42c28a9689e9a60d35bc3b29c2dc6d9571cc4ac36d4f26a29c29a1a14e8d848cdb2122dcaf91b2960d64d4a28a524e4244288b08242ca596b14ea398e29e1b695a5229e1a647936256272898b512e1cc868b725210c8491b28c4b49e85122651cf31731354f4bf923256514998799452461bca714749c5691b14642c63a8612b28e818a3a1652c5b90915e46d1f)
(k 8 28 0x13d15eb79492764b4a78518b394d31d2d29c02993ab794ea788f8c727ca3a3e514a99672462c23aac616129d83014ca7275050a712123c4b95e11f29d9b0b993a1ec5695514d4f43b9b133625c4fa2614731c8f8970f661c3b89f55c9d829c4fa3e31cab93b2162b44795623e45a064a429a9392d15a2fab89572aa504a59233064ecaf9292668d853d0b2661ac17d0763b95e2743d89694e4a451a3e0af47ca98814f420a8f85f2b625aa7aae2b42b89721a584a39e60ad890a9e818af102a795f1561cc3b85f13e13c35897276299292124348d94e13349d1315a22c670c720c23e5bd0320a5ec9c95f0ce13a23e8d9472bc4187316f48c5849f2a65148490d0db44c49c8696f42c94a562b653c9b03389d3cc32e8d88f93344c9190b13e514b089b06753c9eb3651c3cd2d12b5bc868c72525b8ad829a4786f31c2d92329660c23a8e2b44d83f0be20c9992925646c930ada4ea18d3)))))
(br 133
(br 101
(k 6 26 0xb0ac251429831a5a2444b4d513d4fc5854729cb784b82f23c868b52362945988315628e12e539872de2cc8d9261464d89490e5cca78ad11f2dc4f8d7)
(br 107
(br 72
(k 5 13 0x532746d87515a5bc13cb308b2ac4285d13e2944b877)
(k 8 30 0x4ecc706718ea594525a4946d9210a544c31d5b2ce2d62dd2b14b23c31d4316f5ec16e2cc6a83991e18e5593a14e4c84e8252b45289592a07e23c3d10f09d23c2751f18527063ae65f4968e62549094949c4d8870be52c4791314d2968f839b4e0e65b895a8616e3093b14a42816e939031bc478a7156644928ad4cc2cca18414731b621c074438693549d11e4944a87714a2144d92e26a4a46d94b14a47c1b0a709331c5b91f51c24257c4793a4584f50f1671cc909a627a2e8a29272661dc24cb707a1a63084e90e03a2dc9509d58cae84d8ad12661c3b9ab16647c4ba960a636c879632ce4ccaa93b20624ca195d29c2b48b2f20d35cc8f88b15a4d4bd98f2764ccbc9552ba9e84793b12a3545b8698b75348f8770c24f4bc95d2aa9083c94a13a336938572c22642e8d526650c5ad0f0b325c6347518f484479790d54f4458a52154f0872e650c568a51a615a3c89b25622c9994f12e1dc9f))
(k 8 29 0x1034ac3985f08f8de519552be0e60a651c750ce4ec8d96111f49c9f98e24e4ac3f11626c26cb5014c274969465391f40c29ca511614e4396f0a32b44d8639662fea786396a4a46a83f2368784b83986b43c5396e11f21e63881a56584b994f0ce26c568b724c53c5b8a715619c4893d27c46c4e90650c286c0a2621e10e51cc59450b553cbe89693e14e338a7a7e22c8d853ac28188793629e3b88310f14731c938672c24a4a089b09d56cad17150c5586396e44c8f1464b5272924ccae8af8a62563395b22650cb9829a9e52c47c93ac624e3b89390f46c4d8b315a08f25a4e90f2dc14e8792d13aa3840c9d2b64b4959132862446aa7e24e5584e9162948689f3cc1931e6b388b18128cb791b11e31c5ccb716a36c2548196b2362d45b8db2dea7a1e2562dcad926484a591312e1dcd3)))
(br 83
(br 158
(k 8 34 0x9f1329189198e4ec6b9431562de958d525225c9f8cb1a61050751ec1ec9528a354639392742d82753b21419c910c60ce2085d12660c751bd4d49f92d08124c4789910a14d4acd528a05e6381b0d716c9c86f28c14695b160f22149389725257c3392d2f615859d352065749c93f26660cd992929e69857cd312e0bca513b1032752313b1234acaf12b12934c5189612314d40d2b28a31c6b103286a38579432725844a46a8ce62c4b89f20612c488d3146798408af9aa4ec529471293cc9694524623ccb43c2be34c9685b0d651c918f343c3d96e11e49cdb06590247c819ce13948ca289f12e18c5b93f25239c488d51563b84ad2912e2bc638cb31e514a39051ce1ce8fa12033a4ea394d26628e9d893a462dcaa8819ce18e4f86395657c9f831d0347c40d8b28635521)
(br 153
(k 7 30 0x24243c9d2fa829572865fc4b82b0964fc5b8d310f4a479a9e5ac358ab14328c09d4146350f13ea693f08151ce49a125234cb39414ac1de82a4a0355052062ad4d4ad1f0730a340c7712110549c4a50f23e8481dcef087ace6993f15686840d0f32c14d60cb39474acad9411e60829d8ab35c4fc95893a12434479b614f3ccd29932ba5bcbf93b2464a4cb96105e55c6593f16134d1b1290af21e20c659432568d91f20a40ca294f15623ce7)
(k 8 35 0x10d49cef079a9e1dcb593b2ba579572722ac658531ae4ac13aa393b24a84896a7e25c699730871735ac4a451a762ce4152b19604bb06958a68ae2949396135d0f1232ce49d030f321e8d82c221eb186d2f2535292d640c4a46104a5192b20a738948d72124346d9051053bca791b31c5bc968992c655cd088327e554af90f4acb992514a48ca393b12b35448897126ba90925235c3cc6b8428d516e62c7986aafa27e9489f14c4788195648c848934143068d9630f65cc8189da0a208948ee155414ef11b32c40c2527794d14d24e13aa4a1e95895aaa51c2e9392ce48c7981d494a9a8d88299623ca310331c73a3e0c724e81863a4657c9d8cb1a62dc276819ae50c9f83b9de2ac6a8b9a0a0baac2a38f31b657c828d514a48c69a561467381d52b46d21)))
(br 78
(br 153
(k 8 25 0x3792315644ca3a4e25cab8b72124fc6a82bcf31564ec9191317c418931024344d82dc6b21a494178a328626c919b634c24e5789b25a0dc2d49716647ca18519e628e56840c8f28a3393d11e6d90529651c3396b2264e4938b514d63c5189329226c428ad23e5b836cb710220ca196734a26c5a9a6878969272925fcb792120655c55cb317d47c11e0e991504a98ad28e15a27a87a760ad40d4f1454a42b4ab14514d43d091132a6928939363ccd71572a612e6da361b64145b843c672761d4798a99472449b1a616e4eca4b0647c43c938b527252c9f9433566744d9493165149492d2a651d2b10f25684851c57b026aca593b11e59c8fa2616e51c8492529e4ec6d9ae1361ec578b72cc60460d2b1e653c58d230d743d610b755cef)
(br 143
(k 8 29 0xaf0d749c9f93512755c4996f4ac1273bd4d2e2a985b87995e24c30b2e525050f32b449d4f0318b310658cd53621f45b8ad1265bc4794f5cca3857a762049682be959aa5243bd6f0b79ae9d9470b3276a784f56f2b45bd1343c1029591324a5f4a38ef52c24c8794726a2048991627a4b843c899ae14cc707b14f4ac4085b2ae24c4594b14b0a629a958f305725aa786d17354c1bcad0a321c639ae26aa384991e2564b85ad6f2968783795681843cbc94d2926ba120a792d242579e611c4994b22628c5b89295a8d88784ecd56d481a720de4d4b987b23625c9495f27620c5b881a1e5a8a388190e2068793921244d23)
(k 8 26 0x3bca2895a46091a8a63436c91966246cca9e16e6b852cd728c35d090254612d66b86b96e28a848830a33bc3bc6b15e15e4286d9a66652b43c928598b718e8d88d90f2b411e918b7a4e24eca8ab34a414bf88325657c6993928a25cab9431aa4fc5b90903798e6d43186d86ba0621c5ba4e34c7985792e18e2393b13b28aa3893a46899292565b8b30812543c89590e4e449c9b29e2bea182b4d744c50cc70d648ca38899a618e9686386b95a9d82b8d318e1aca386bb424284e49a9ae1ccdc92725a24c8986b28e48c064409a65186a9e60a6a566b88f0d65c44988716f49c9d84993b11ca785b8d54a444cc725a51ca292319c15757c4190925ac198b1361b42b94709312a6d8c725c1b6898b31232144b9392bc161414b69670f221c12947272568898b327651c7512a3ccb88571460aea698b10a25c4fc9595e5150343d3d)))
(br 153
(k 7 24 0x16e2d4908831224ec4084d3bc3a858451a1e7384ace746cab839cdb0ee2cc8992e0e7296a98d547c46c8f11f1165689b0e727e9e85b8ef34c3bc3a93e14647ca9a065754d27250428d0925a4849d95328e1dc43d031161a69289493925c40c9110339cab873a3e53c4d8ad166294d7)
(k 8 32 0x9594d10e31c4597b1962b45288314b2d45994713648c4794f13e50c92828d4b1ae18e81887ae62966a8738ee2524249f92d2aa5d4be89f1aa39d2b47c16a8790318e354a1af225620ca395324a50d0d09f10331d2102b51f0ce1cc3c9611167384d9964ac5b88316653d1b028d612924d48d9450d620cb98812ae39c4394f43c46cb528e26c478b315a27c3b9b60b527235439a3e31ca38db21aad86a895a36488204d719623c8da2610f4acb088b0ae50c9d92111e4349c95713631c8997912253cef10f25635c5b9231de69843c268830ce4e4b9a9655c9689b2b64aca7921276294a191313e16e6981750f10619c4f95718e53c26a9a18e818db08b2cc47cad1229e86391f07391f4a51b27627c8189a88798e4fc299452c21343789f24a53cd714a23627c7728613e4ec65a2634c97)))))))
(br 101
(br 148
(br 132
(k 8 30 0x871464f482853c9523e16e39976574e70bb31c48cae97b2a655cb38b310e1f4a193f18ea28ab11f29438c87a360638a32ae8792629cdb091976bf85695e23e95829653caf96b2ec57a1e4aca98a310e36c4f8ab35c6345d8c715e4ccb189f49429c9189328635c8d9252a621c5594b34c2ec43cc716e35c9194116a534a997d0bb53c438ab13d47c92863a0a20a9b8a342c5fc5d9a658c4dade29c294b333650c3f89308520c50d5f08521c3e88b0a531c29e5b81eac25a85f4b518e6d82559520a2885d85ba560a61885b9573568788b16a2e84b8c716a3a84ad532bc2ec9e8af16a9d831d0f1632ec9993710e738caa4a0b543c578bb28c2bc639560aa2aca196d1ce2da5a92509728cad06dada494af95d11642c6997d15a07a578bb35cf7)
(br 48
(k 8 29 0xd70bb31c3c8952661f4418b742c9f9ee4f4a393312e36c4a8850fe2ec53c8f0a5234419ab0b50b53dc3f87b2664149e88d1764da1e12620c4287f12e2dcb30539264585d9e627614a2769e93f42c419432565aca99471e62d4a589b12a698b18879a69187b8c716a438859c6031cf72ec4b8b70a638c4794a48c6993f1b621d1b0db0a51767b8e32164fc4a8f343414a16ab192343c7194d236176928830a53cd1f0850f72dc5994b0c736c8288b2464348d8b509e94aa38830fa21c958f31c6534d510d21e53c7188327a5148283dc9b21a5d93307255c428498f625c9f84f0b222c4a91f11a21c538b339c1067b93f23e1f46d8e31ce46c799561ae2eca3)
(br 60
(k 7 24 0x6d891a7a52c0d4db43ca390528620ca988595a38c9298e18e3dc929330fe25cb31e621e494af0b50752bc638f34341b652857d5324a7b83513648c71a3619538c9f06396a434e71532de3cc598531c60fa43c6b24a0d4538349362a64987f1ae5b85385b90b4f47192312e2ccd588721a4945a94b1362bca99432366986d8d59c64cc42d0f1e639c1fcd70c754c6988592e50c4993d12c3dc858e310a1bc5a87d0db26ca3)
(k 8 24 0x2ed0f0f31ee1ee428e318e578879360d52bd0d09e95eb78559ce1768584293d34c354559461ee24c278a515d36c4096a0a742c6d90524a6b8a7845a1e15c22d2308b4348d90b08b24c24c7b9ae2a61e86a90e08d13e5d83d286929670af36c4944594611614a4283d10211a9984b1463587b89b15e2147503d9ee21ca38971e6204738e3256034348731ae36c2bca329c42c7b9252461eea98350d647c2bca329621c4096a1573ccae9332361f4558468398ea8da6eae97d29a4942590a5bc66cbb2bc0d43d0b71563588da160752bcdb0e30ab2565985d8b60b6bc83d10f4dc6d90b59c48ca307b94e6989b90f2d418e8288f52c7383f8b50ba22c7189f0ea16a1a84b1a654c5185c4f716a5d8919564d8878b71763cc1bd0b282296928859b60813dc5194e6b86225581))))
(br 158
(br 132
(k 8 20 0xaf98e2ecb78b32ae2bc17631c5396128a24c52a0a3dcb71b65b96eb788f9263945bc8f98e126394828a250c38c85a5a34c6d865469aaa58c638ad0ad29472a422562dc718d72ec5e46b9454cd5315f2ae2b4638a72de4b4b3a8210b47c71a9a05395622642db711f4ac4a90510e7ba760a515a2bc598ab14e8f90b2c2514a08d31b64fc9f0c72de2cca98b72ae23e998af2861c69f9411a6514968db1213dd4f0811665bc5687f1ae714d994d23e2bc23cb71b627e6389da5a5150f03988118f14a29a499761ae5588f0932da63838c7b5ad1f21e23e9f82314e584a29432ae504e7)
(br 83
(k 7 24 0x5d9472460fc9d94a24c398a2a0a1b4c71562dc438911ca28c578579b63ccab857d2127653c5791f3dc31d3f02766989f98b42c42c6b31c42cf712e4cc728bb0e6528b713e21648c9d8a326a9589ca9a25a478910a508f4ecaf0af0ba1ac7b82d07615c398791263944f88f1762dcf343c48ce30b18b343ce7)
(k 8 23 0x1ee8587b8b721654d330d53262ed4116f23e1533dd412ac17689af62ccdb9531b67b889a164d4b386da8e4e56128a0674cca09c60e347ca7ad61992ae29e7b82bcd543ca59832da8f8a32165149ca0a13b43c71859a9e2bd2d06d85da16505332de38c7b899aa64eca296b26a51d2b085a1e3cc558871a638d230a9a669f855c858bb44ca29212724fc8791f25a63854d1f2c24fc44cd718e51427c79a1e51ca08a3a461ee6d88fa9e1022ec7f11e28c578b1a5a09335cb30ae93327e58c4f9232bcd522c15d20447a1e31c9087190f18e21d1f39c42c5d85d98e23c57847caf0e628c4d9672ba54c5293f282718528c22ad03)))
(br 58
(br 198
(br 134
(k 6 19 0xaf38c2bcbb0bb46c2bd330f742c2bd370f75fc28e3dd6f0e76542bccaa6e2987f1b648cb59750c229cb093b654b19572964e4a3a5623624a51cf74fc2ac504e726e2583cca51b68789f)
(br 218
(k 8 17 0x5a8c71ee2ecf74b50f294a50bd1f0db40c48817a3616a85873976a79130739764cc5193616a14a7b8849ce4784089b3cc2ec424c727c31c43d2322627c7b91f236234af0c72162823cca393927e7b90925a2663dc7994b24642c3fa2611336c918f315e2ed0f15347c413dd135848293729a3cc585331b65ac9690313e39c5392323e559ce36c6cd4d1024e44f88f97654c7989d8db1e61e67ba2640cb586d93351c39c7295616a9685785793931ca58bb15646d2309f42ce3)
(br 204
(k 7 20 0x25c878a32a62b49f94120a21c578b792d27e2ecc70c740c43c5da8e28e46d251373cc6b838ce521e54c9f97f1464946b8f30d74cd130b510f24a5294f12a2347984693e18e6b8599462450b1230e74ccab05bd532ac4f9a92725342bd231761c69594716753c5384896a8f823c8592d14f46c9faa65d4a39250a72ec3944693329e4fc9594739c55d050ab1ce8f882a7243cf7)
(k 8 22 0x5a9ee1ae4ad0f0c09093dc479562568f838d1f2461c68d92b21e51ce71133cc0d47285310625c85863aa623c54ce30c72aca50e346c899ee2367390509d94a5388d0b7a2623cab20635c3dc6da4a1ce31d6b1e60a33dd0b10b13931d2307194a35d4758409e09e8498e1469293306725c499410e72d4ad0b50e31ee6d8c71561413dc409ca4d8878829ce25439d1b0353dc20c39a3e1051ee1748190252c4a9390c2a987b0c71fc5181ee4094a44cd711a23cbb0a398e21246cf707ba2646c4a94d20a40c9f96b246558f321e1e45d8538ce5781bc7298e4acbf9251ce35c394a723e0ce1a842a160f43c93912e4f891))))
(br 208
(k 8 25 0x79863a1e11e18e73a4621e9684151f49431c8712343429d1b0ab1ae4ac4251f28c39c9b11f11f2ec3e8b5136898879131e62bc6392336d1327646c5d8a71661e47981ae379562985585e0a68490511e47c2ac9295a1264690f10f23e7381842bcb51665fc99840a1e2088d9410745390d24a0bc8290911e0d48f94a0af5744252511e6d8a38ad14e2cc439a923e4ec408a52365052d040a2631c6d89da5a0e72d45693315e8d9050e74249b0799532bc4ed0f0d547c5697108f8e51aea98e72c243c829754cca39134acf714717616a8fa0626e16a31cf720a4ac47c6d8792125783f8f615e7994711f48c2d4e720611f2bc7392b46c0de7b92b1561467394e05e31c578a723c44c8f94724646c4b87b86d98e5790e21229432a8498e4cc5588d282568998c725a4348193528e504538e727c28e8f8e714e5cc478a32ece3)
(br 149
(k 0 0 0x0)
(br 218
(k 8 26 0x9f9564e42995f26636c598a73dcbc82f2b61ee82889a1623c4f92309313b3dc478a743c2ac929e60810a6529760d7495030209561ee6d88d21248c9f90b0f72ec81a3624646c63887133294534bb28e3cc829ce276494a983550f4cc8488f89339cb0896a6e23e9189291f40c2cc54d1f3cc0de4ed5327e4dcbc94d24631c8fa361ee8585288105324c4789f2ed4f0a523639c858d52a618e5d8739021b44f8728912ac43d3314635c36c879330da27caf26c58c6382946f0da4fc468632bc3dcdb20a4cc36c7b0898e51b67b9560852bcca94b21a25c3c93e21a47d2d09d9ee8d84e51f23673873846d3b3dc4f9471564145194e14125a579e623e39ca78a32121ec969762a651d0309f42ce3)
(k 7 18 0x14d1f24623e638a316a21e6d90905339c0e74cc5346c4cd250c7146858999561ae2bc39cc716a5685697329e23c4f852a365d8558b51764d86b89fa1647d1308293e4b94716a2bd1f12646c46ce7146226244870c716a6d88da5a1b68185795622679863a161464dca704f354e3)))))
(br 48
(br 208
(k 8 27 0x8f17339c37826c5b8bb16613c2d5715bc438831e64141f84d8be5fc3f9532be7b84d9ae1ee1374ec9b216226829450973547988b0fe20a538799232cd0f1662dcf71564e4bf8d50fa2346987b9ce36c2ec9b106216799030a616e424828b32168782ed0948c16e5d9ae1760765b8db11a47826cf70e242c58cbb1662ac31c598ab2464dc31d0b2663cc4b88f1bc082899ae49831c2fa4a5bc8187b8ab2460bc5b88d0fa28c43a363544794e13635c5b8929e640c5fc530d72ec8791b24639c178a707d4247f5848f85b8db2462cc9d8ab9564348d85d9ce504a383990f15644c54d1f3dd2b01f85da261a44d90b2dc2dc9311629c13c63a761ce798a30f711e4dc799b605b94a7290b1a63cc488a31ce22c2e90e16e6a81fcd32ace3)
(br 188
(k 8 28 0x48c8586aa362168f852976534798909ce246a585b92141418e1647296e36c73882a6620c7987994a2446b8858879ee598468489ee8d8878f316e5d91f10911b3dc2550f28e23e81890a1652c82a9e2986b8e526647cab0b70db10f51cf715634c488d714606d42c8d9760c679846cf721e48ce710f22c9b06d12e3e87f2420e45a90322616e7b9ca22c858e717d22636cb18f65344985d0bb20c2ec5114616e5345187f22647c8d04d926424671aa1ee5386a8e71ca25c529221ee39cf30a5246634a99210ae26c6d90322642c6a8831e6244458a31ce43844ce52ace3)
(k 8 19 0x2664dc4dcf320639c26673a3613b46c8592b1ae44c79a1e16e42c31cbb23c1ca9b8831ce3cc5d9c61ae38cab2dc639391064cc518510d32066b94d2364245d8718499764cca38ab1ae738f30a30e3176528f31b621c55a0a27e51c5d8912563cc8fa26137216638799ce35c99936be81ca5b88996a9988d9761ce8f85b89b11640c528db23c43c828d722640c6d85110e6385b844ca516e728672664e44189c9ce14a8488d922272244a708d98e47c2e89111628c7390e20a7990338c29c7191f2adb50399ce4dc2eca71c621c4793f15642d0d)))
(br 81
(k 5 10 0x2acad1c621c538e71761564995638c8190f23e48c858b32e62ed13)
(br 188
(br 143
(k 6 16 0x999ca4d443856a0a22c3e8459ae85aa68290359c7b8a9a0a2688f04d29c54c8b09f16e35cc709aa425da9e1ae2bc55a4a0c753c6a86ba9ac085b96a14e4847194a11b14c9510542453513)
(k 8 21 0x21e35c7382bd1b266568f30a6a9e96856a4615e9286ba0605a9eea7a161f44140bc828bb1ee3954f4248987986aa1e27c234b715639c484a79ae11a2dd470f725c1561fc5b9ee2d49292320639d530898693dce50f70db2bc9689f15625cad073a36354559262365d820d6110a48c43827aa612c4154f1ca2b4a38af02d55c5398e2987b8849372dc4882b95a1132dc730b748c818f30f739c3dd1b08d1743dc16a498aa6a8999371ae43c8195e0de2bcab0c712c46c99aa61ca4cc488af1e643c6b8ad13e2ec7f26c25c578bb16e8d93f21e7b89f10f1ee96887a463cc53d0b0db28e42c5d8b729c4847b94a25a81848448c8795e2ed4f2826382992118e414719ce24242c0f8908e50bc1bd5311a504d70ab1762bca9903090a6671a2627e2dc738e51222e644c828a53dc0fe2ec5314e6b88f49439))
(br 114
(k 7 18 0xe71bc43c3cc6f16f414f71990e31bc5ba3eae93e99837a3e10a7198124a1643c86e3325847d06b91a1f4930e70f238c6d92d0421f45983e9264588190529c39c8f92222611a0c82a15a8484896a0aa2bc6b90f20644c8498112229a5a87d1a423643c899052340020948d14cba8914951320643c3582520a468210725d43124223e538235135842dc792122d5b5)
(k 8 21 0x4b9ee5044f94d0c738ca39332160f25344686990a5b89294e10a3dcbb11323e35cba8932121f4878410d63dc5b8a226638c1ce469763dd3b05390a494458d313e79844c51c1f51327cad9092665055524a1ac7b89289610a4955307baaa7993b14e57838c9d9232122a90b14e0f44894d0a2174db034a1229a6d8504a39ee4388514d1b6578bf84790e4882e8f720623c5394729a37818d531c64347b06912225821cad2722449988f17629a8791f11f11e3d85d356898738a987923612c878d22a62e8a9a9ab88878f74ecb50b728e4ecb590914e5043487938c4795e35c42435d2514e638958d739c11e2592e16e7b84daa60792bccd8ad18e6d86388f1c613ca088721229c4b85d24d050f326e42c998a713e10a6b8e71221c68f82aaea2b4ab))))))))
(br 99
(br 148
(br 132
(k 7 24 0xbf91b25e4fd7329e878db5744388313e14aa38418514552ec4fafa6042754d09b5b404a7bac2163514e310b21e4ec264db1c65048d89727e55cb504993b294a085997638cb095723e5b4a68e74f41c62ec9e90f3dcad1ae2a651c2ed3b1ce3bcc88db23650d2502a8e3176a28af28e35ca18ad28c56cab9372163bc53c5d92347ca08ada5e2169f8971234ed050db1c628c6b90f0d742d27)
(br 48
(k 8 29 0x5d81663bda12be5285916e14342d6f0a51cc2ed053dc9f8d51321f4438779061366d9371a629e1b4498859322144687ba8a4143a88b02cd4542ca585727e56ca794715b4ec166a2a3629e6d86d8a623c29e7b96e5aca50db0db16d3dc8287526c53a9209b3dcef0b3274294bb43c2be4ecbb1b6ab813a6da1e9382ac8594a48c298a31068f83984f4a587f11e52b2a2c6d289aaa61b4af94942cf70f73548287b8991aa65cad953514a385393d50c1a329c828a327626cf736c9f85853732e9289bb7a14e9395707347c43d4f1de6b8434f70932ec8293d01a47c1c90f09e55ce70278bb26c52849a8e42ce3)
(br 60
(k 8 30 0x16a25eae96b2fe35ca716a52ca792311e8795328e38c418ad06ba8aa184fc29d0f0fe47c4789f1c621c3e94b42c8687a10f2cd1b0ad2dca68a313d21e51c3691b09f1cc4188595a1d46b9360ce46c34d0f2bc46c6995723e50c718731ae7785787d39c1f48789f49c13c4c89d28e13a938530e228c2dc830b20f45388f0ea2b46b91b1266d85b89313e35ca18b315a4b84d836c772d49290510b2b4598d32a62166b93d1461a65386da4e09935d1f2ae2bc47cef12739d6f)
(k 8 25 0x21e6d89f1ce12336c8691b3dc8f864d0531a2ec4992738ca18a388d9762da8789f26c43cd31ae0a710a3dd4516f49c9fa162946a94324e39c8f8b31c624e4387513a2046996a5ac42d2515e1168d850ce323e4dcb78ef1ce21d5701a46711651c738d313a2dc4791f102024b524c52c3bc9335c22ca30bb24a5bd050584a794a7b89f24e35c1b4db12723e48c8d8a615e718469465385283d10a21e5a86b94e2ec414e321a28c5792508b24a778b79a61c635d1f091a0aab8719ce21e8d82cd25147514a7827a1e236b685b9a629e5a8a194529c46c9baae29e8f86b8bfa36298e310b43458c6b91b21e579ee1ee46c26d0f20a29c6b0c581))))
(br 158
(br 132
(k 7 20 0x6da1e2bc1765294e2ac5996d30649c4e90523e504ab8e71ca24e11654c9d94714a4b485a3e0d2a195b38c43c51c93a166b84f96f25a25c419391361fc6b8e52a6534558af2ae38cd312f28653ca38b71cea289786baa62942ac9389d5cc2ecdb0b751c51d870a3926858274db2bc2bd0f0935045053b14716f54c9d9ee28a51cd313b50d13)
(br 137
(k 7 17 0x8781ee2793251d1f1b65042ad0316f38c08c062818f7504bb16e0f728223e5b97908b23c2f96f04c9ee484d718c5dae601a7286a8ab16e40c2651f1b61ac5bc6f1272749d879242394af14116e2ace78d31ee50c338d555c71cd71324985d9b63949a91f2d635447d390f248450527286166b784ca8e43d4d)
(k 8 32 0x10f0b309193b5cc9689b42cbc94a7b8ab13a14e5d853a4214a7187190f2722cc6f04caf28284da9e21e8f95724e13217628e4bcab91f13e14ca709942c3988715a1ac19cab11e36c7194a2164d89d40c12723e5386d9323949f89b2944589d0a738d6b0538b9a1625cb793929d2f27e05e9687f1b61c43589b2945b94d15621c7284d0aa14e908830da55c4e8e334c0931e429d0524225e47c93853862528db42ca788727227cab84992723e54c4ea0609da5e5bc9c9352ae4fca790523e539ee1b64189b14606742c22c8f2ec21ea789923e5688592127250cb59272ac4eca29392a652c9f98713e51cb594f2ae4b4819a66b82ed0f23e484e70f705b0de538919c621e40c719b614e9088791657842ca795b0a7adea394b2761667392d28625e71a463dc728d51ae41541)))
(br 78
(br 109
(k 7 23 0x13b0ad09340c7b8371254248792d35c3dc8708b26c35c4d95615a1763895728e50c928871365ad130a790e424e31050aa49421d1b1ee43c5d9132dc38c4b88b0e25aca092509643481913216212878831f412d654872be4ec8494d0b238c9c87f14d3945d88b1061d44996a1ae6a8348d50a653827a0a514ad87f1364bc93ade5ac5188f21a13f3945aa124945392d1392ac6a87b9ae46c5bc3ea0643caf)
(br 129
(k 1 0 0xa7)
(br 83
(k 3 3 0x2ad0b35ca78e3)
(k 8 27 0x3e8f744ca793710e5249685da3616425e7b91b42448c21d1325e7785348492f38ce52dc42427a3e28e9d8718a0a36234a990928644caf82eca99132dd4711652c2461f49f94930e1bc4395f26e5b90956c9d8460bb0e31de20a9190d13f46c969361dea48590e357cb715a29243884a3e22daf0bb1c657c9d85910e12c8f8b30ea2b50b04d88da265b85b9de20c5984248996e9788497617638c530a59c64b4bf9ab2f65ac9f953286a7848c8995f26e4b4b715a4355b2761095b51f0ad42c45b060e423e718d50962b42f93b10622ca78b355c13520a2cc7789b48c8d96d123504859ee2ecab0bb2124bc2dc8727616a858ad1160e50f0f734c26c519410962343792525a1d44193b1aa1132ac8494729e164718b525a354f715a2828d90f16634caf08721a4142ed1328643c6a90b49c4bc47c59c929ee8994304395647c5cd2f11657c4b87f11e8585591a24a35485ad626c6990f28e53cd7))))
(br 188
(br 48
(br 113
(k 7 21 0x848848a52ec8994112f50c4283d09611e26c828510d21cc7511611b2ecb31092362d4a683d11640c9790b1ce44c388fa1092361bce513640ca490b11639c289430ae438504bb28c3e97527e1fc859361dc3186f11e2124388b0721d4598b52c63382dd1b1b64988993228228e849711ca34c318852be0b4278390de1d4458b513211a439060a551ca7)
(k 8 23 0x1766d91f1ee46c1cc4c84c9ae1d4428b514717652882aae1eea791b0e51f42267b90f1ae438479ce17642c73a3e16a1ae538bb1ce818a624632e8591b1b640ca786b90b47c123584f729e5d9561443a8db1451ee5f49314625c47899106b98858bb2da848ab8e61261446d07b91f35cd50851f40ce5d8db22620cb516d166878528d52be41436c8708742c19c990fa28d4711f0bb3bcb70ab1ae6983bca5176538ee0e72ec778264725715042ed0f17157413d7524214a6a46b8db60c9285da122e614472a261ca82891ada7b877b1a1768186d9a61263949390324a34cab1051d49b))
(br 77
(k 7 19 0x51c2640d4f702a8fa264a983113c0623e9053943a89a2ec0084c9c636ab685d86da1610a8192503146c24d0f2da09a3dc99023392504718fa0eaba96a0d2414928e517616a2881a21e51cd30f7206268bb1aa23c8d8e716e2944296a5ac829251c65b5210f722c16aa691b2ba3bc7b94924a1b4a295b1ca39c558a52da38d09)
(br 113
(k 7 18 0x7296e51c5050520642c73889869282b889307a27c24ca52142790b0b625e5388311340c42d710b547c2bca30a72128282d86b21c0c54b0af46c751092cc0e45a882a12394ad116246226378830da21497839a8229c5a8e71162dcbb)
(k 8 18 0x1ae1b6569ee15a2d43688516e5d8578d740c49cab11f24c4d50b0d735440c8d9a644c2ec40c7314e14e57887069424738539a63941a45fc3e83e2aea98731572a647c5982d13235c870b54241a4bb1ca7b83f90b176424ad14c1ac598a791f2163f884ac22ac4984c96a16a5d83a6d90324cb52ec7711f53c2ed230ab1b68d86da12354176528d7212538558d75b40fe8f8d70bc29d0f0bb24611c9794f3bc09e5d90528640c6d8af39c29429cdb0d72646a8931461b6898d790e0d729cab0871aeb6a161730ee0c50b29e14a5d8e71aaa08598db1ce11a5d9092b4750bb05395e39cf721614a2dc4f86f1061068f8bb2261ee3e94d0a725c25c6b926b988d8db04295e34c529ee52c5da9e32221e3e88f90e0fa398af29e0de1aa578e714a7b8294851ca36ca71dc2164283a06d831494d70d2504578a52b439))))
(br 77
(br 48
(k 8 24 0x8309e39439446cc692f1ca4fc7d2de52487887a165b820ce31ca738342ca94d20a5bada35c264a38ea1391135bc7292724ad084b31a16f394e310b35ca5071a8208c278e71ee35c510f72722163a8db146395430e30a096d3064141f939684718e510b2cc670da40c39427e4ca2639c828ea1c61ca51c3e90310e4847396a43c4b04c96a1c43685120636a3a90636c6b92608d6348983389305a52875091a8e23c9390f41444d4306314a39cf70b713c10a738a231a859760b5067294728d7684d32465ec3996724a4348994b0d636d4104613c0fa4951b20c2353913934c7292124e17c9f98d20650cab)
(br 123
(k 7 27 0x2154112d264214b53060564686d0aab02cc8a5ade43c46d4f0aa8eaae9a10024241ce235410a62dc9193b0a51dcbb08d0da3984286a4843c9390b508c2920f8be9252344f1a62ba09e1f44c8bb16a1e58d06da16bf8bfb422feb88478ee13e698929ae1a64ed0f1095b5950d528c234928a520a4d4d09413944148b)
(k 8 28 0x1f50b10a2b4528ea10a5a885a860ead090f1760043c93924208c2ec35c7503e8464e48196b09f5045190538c28271a2609a90b060ef10253c7d20a2ac6d89e2361563aa5a16a1b88584c89e1d46b8a60269b604d09e4fc779392a628cb59c635c978469760ce3fb06c68a50a51564bc6b9231dea086ba861c636a123542163a8339c643c27814c4f2dc1b83a9321c67286d24c504898849ae3bd25032a1189f0e313c5d96a28cd288d02d4690872346b8e71de4b42d5130a22ac3a89a11a87885132aa89b9131ce43ce514ac696b1030e348d41043a8292ade226019504b896a5349d9051270ef21ca294d0da5b49d8974241a4790b54e449d4f2d616a068738e34341d49921e4844b438d8321e4148684628292a8e16a2648d8b334c2145a9251ca4146d8bb21e44c8b)))
(br 198
(br 38
(k 8 20 0x1aafea3829aa64ecf729a4144682987136c81a260bc3dc5cc532cc15e2994e3bc2ec26e849ee43c8d927206a7842c59863d7d44c584d311a7b90e17624c7784121609336ca70ce34c53c8188b2164c8859662165591335c206a78d71563bc7387ba464ec2ad0b47c35c3f87ba261b62d66b91b20639cbb0f74b40e4aa94925a4950b10b1aea385991f2bcad014472a2639d5d25a204aa90513253c2d44695708d0f249c428fa2ae4c8469ca4141f4d891657822caf10555d8703e96e49844cb734c20cb715a0f45792d0f26ad5524e07544cb51132467284788d07d1c4db0b734c1266d9322aa5f45b92d2a636c5d94d15548448d751a6ca8ab8ad13219c348af27224d0542436c8482d45b939276435570ea03456a2639c55c995ac2bc4f8810fa49c7287329ce3)
(br 58
(br 113
(k 7 17 0x1ce30652a3624c8589f20a11a27ca69051a43993905295e8f84fa4228e27d0d11f17656c20a4793b0a769d2321a26436d270db46c69d412d60e651a12918db11e4e43c90d28e2143088108f294282b795a1469689313e4382b54116a23c2888710611e6d8931468986d89913e2d4538b31132ec258ef09946c48c3e9ce23644c930672de49d0305d93e8f8a389f43557)
(br 123
(k 8 24 0x2044c8d70765fc5fd0b0d652c5d88593e0fa8d897a1ab9829a8e4ec14ce70578bf95335d7316a6d82829195310a4948f8a0a1659c3eae61568994b2766d414d0d654102558db3944389d94a226104338b514e1764f8899ae2cc8694f09f43c10a55a360e52fe2cc6711e214a50d728e858a79ceb085991a1132bc3e92f0d6204a5857a362cc6b8379762122eca50bb1665a85293b29c16c8d9322e65845a88794a2ed0b0a31cea384853b53c16c4c8b51466d8ee23636c858ab03e0ee3383511a28cad)
(k 8 24 0x11f4242992d24e4dca092f0fa46c5a855ac253c8789913e1a746ce70ef11f2ed231051ce4bc3987d0de5044688314644c4f8ab15e58443a0625e65c3c8a30bb48ca712f01c4a52ec539265244189f10e2bc6b84993228d470246ad94a51cbb126234418791464244c94b0b346c558af14144c47c89a76b981c4bb14a1f48d88726e2bc1bc979131326b9b6077913294bb434132cb8610625ec398791462e66d8cc93e28e4fca0ac228256853a1a2d50b)))
(k 8 22 0xef2ec6b94f14e2641ae43d0b2ea3949c91b0931ae5d94f0898ce7789915b39c8194a47c214206339392365846b94a0a535ca3a162dc2ec539b60824688f9cebe82dca51f435c458831b644c5b8a32121cc5d451c8f87116e264930a2534698ee23411e5285e12619c6bb8e0742424145191307e36c931562dc3990929a1445305d94125e23cb08e728e528d711a28c698819b62c289ade1562c220c8f97634c850b521c394538fada8094b7166528e724242c0a97d126828a70a536c0e92706a2d40d5390252645548707a4340ce2ed6f0a2428288fa11b2944248d92f29a504b714e2d433913394e3)))
(br 208
(br 58
(k 8 26 0xd724c8686f0779565d8a325e3b89f06ba8eb085d95a2069183b90e27646c5788739c24a8991b2126d85588309b95e27cbb95f1ce51c9790d21e2988f2860a6538b516126e6d8584ab52c27621d1321e29cd70a70825d8a08575392124b46b8db2ac204a711320c48c9b88f21e47ca387f24c4e54b16a214212b197639c770919565985cc611b629c728851768d8930ee9d92f2724b43e92528e085504710b639ca189f10e0ee59889a1254c15e899321326d88f0e60bca5139226156848279b614a5d88d06a0e45195a7b83326c49c86229c3c94b2644f88987d36ca18930c217646c46d270fa4b48291f13e2365394a14a4384f94713b58c938ab9b629c28d2d09f1329c91b424e3)
(k 8 24 0x2be41439a1624c918e71563947b8858b70ef0fe43c2686d16e4985291a40c399231ce3544eca390b44c3dc5d92310649c1bcd713b3bc468e72065586b83ab08468a510b1b64949d86f1ce2ad731ee48c8d8990bc0a67b90b1f435c7b8e712655d1f0d71c542c5389903a3dc8fa1216a35c728bb14e26419c8783390542c2cd2f35e55c378339ce36c2cc7110b3544b88f16e0ce0d747c5d92636c388b70932641686b1ca5588d8ef32e354a72941fc5d8529ee48c698a72142125b8da0ce3e8ee1ae5287d21a4e48188f584a18d528e4bc8f8832460b43dc5190f10623c65cd51b6899270559ee2d4a38fe2265b852a122644690e1632dc2dcaf8e72aac7852a6e0f45984b12642c4587110a28c18c5a906276a18398e51162cc538b519c0fa5b85514a20c4288b1ce50c87067264e3))
(br 113
(k 6 22 0x21246c2de5794a2045a893132528af0d652c9399723e5bc7293910e214468a307251d1315542c96823caf08d89e519b615e4f84789713e0c27292d06f36c5186d16a214bb12f15e1f45188d13251c9692124e27ca7)
(k 8 27 0xb324c6b8ce21446cab15f42ca39031b64b46a8991044782ecb32365d93921e2344b8d51327794711e36c1c859a1620c65d0314621243c979ae3b83dc46d3b1b640c85882c182eca5103176a79992163544f8831462ac42cd747c42c278fa07710a1583f25e50c3e85d94623c4f8d549c5d91b2124bc1785f3dc1ee52a1647c4685293220c9687b8bb1a42aca792f0d620c4692d40c286a79b60823984c8fa49c1dca30db23c4f8d529c2ec5588f1ee2cc6b88488586d9ee4fc879aeb086b9091cc40d1f059a061c86ba5a1b635c23cbb23e2cc4f9410a548c6aa9e1b648c5989194a7387b8991f4530ab23e4bc9187d13e28226ea989a941584bb94713e7b8b0a166bc2d4a090960c6d86d9410e41dd0344c28c57c1ae44ccca82b088996a7b90307242c24d470ab1fc3dd4f0f736c871231de39c8991b15629e294a385b0c61cc48ca091b5842146b11b44cf70e72ccaf)))))))))
(br 93
(br 109
(br 107
(br 132
(k 8 25 0x11e54ca394f2c652c999431ee4acb096b15e2be2546112f2ac5ad2d0ab49c0955cc5792d05a1cd9511a4e85b92d1261c44d2420c6928a684a93a12823c5cd4f42c578b09de6d4a18aaa26274a48e7095aaa878b0a4e14e126a7a4a256558b9a5e29643c95847a5e5ac60cf75d47510b1463bc879a136a4f42056d2865e4ca8ab16e3123dc73991254b087524e6745795d3022ba92a5212942c51d210ef44c9299b14b27a4e4a68af43c2acb08b31466c52712727a184e708f31ea18a2a928289e92f2e625ea39492662ace5)
(k 8 26 0x29e14a998af2769094b2be1cc979452524ac3dcbf8573561dc9e8250e65cc4a45114f4ac1024a45116693847a0604f12a2dc9592153c9393a1213dc939ab2c69785044a9552562954f1022ee92892a8e22c53c7f20649892a5a858289ce24a7784ad4f26610624c2a8d889322c511292bc53c4a8b726a1d894aba2527b81554d4b4126cf84d2064148f25e878ab1271611dea18b0b360ea4149a94124c26ab09560a24149a97311e24d7d13d4bc27aa0aa607356ccda4a1734e44f48b51c2be93a168985693a23d332c64e4ad8af1ee4f42751310b2541d430a8e4bc5d496a7628e4bc959272f23bc739131ee908908aaa665155d1390de49ce512f1ca318a289550421e30a5217321e57cad93d1ce40c6f12a2bc729134d4204a518f20628a94a0a1ce294a71132ad6f))
(br 87
(k 8 20 0xfe08d4cc23c8984766c530e308f0ed2f1132ac5bc9710f2dc0ec3d9ee0a704d46c0ed335bc2894f21a05149c7b8a71e62b475252076878de21a46c134f72824852d0f70ab1214bc44d275bc53d472521eecd8a71c620a394b704d4b45151b09d0ea4a452a1e25ab5a120e31bc3989712a1fc3d92b20a43c5383aa1a1c65592939c1d4a75bc9a94512a1fc7982907723c3687313e2ac388b70a70ec289de10520646c529c623c898ef21a4a48b12324e3bd25)
(br 82
(k 8 23 0x3dc5387721e0f6b791b3dc8d24eb78494973bcd88a78b54b420c85a1e2b820c9712a2441dc610ec1169493e0ee2d47327a40c2cc4b8b514e0e4828ef2045581d8a713e22c9e90528624e4b87b8b640c899c613e1dc27c7324a0ec4189092e22c408ab39c2865396127a1dc5583b3cc4343985720a4bc3a8969de4a425c538e513e2d435ade39c7f00ba5a8ee7b9031e644c458ef06925c414e70fe2ac9305d46112643c959ce0ea2a64b46125651cef08d8c2a7855c3f8999ce3094325a4f5a515d20481873a6a42c25c4ad3b10638c9e8e726a55c968813dc2449e93e0ef12639c614943dce51c412943c818e32864f8598849c629c95895a3643c459ce3cc42c4fa5a2364991314c0ee2a85bc7f0ee3087b1291de4b92512d20c21e20d2b14c234918590c627c2e90d2164a439477106538949020c25a9132dc22cad)
(br 72
(k 8 25 0x27d3335687a8e66cc6a9e484598b7a2650c4992f08f3cc2263a8b51a65e47990325c3997d2a62568d8e307507b29220c9693521e9383a93520a5144a88d8baab84e90d51c1dc8f08d1345e41bc968ea4f8ba9552425e46993511e2548d92e11a38ca716a7788295a07b23d0b04bc9f0fe878e325a25c499530e69e81c4e32ac1d4858b693d15b554dc99d306848a703a9c65a823c848ea0f65a93a1c6bc81dc4b96a23c538a0a6a8d82344f8aaa283a9e62125583a87b25438ca092124e2b5053dc1d41444f9c61c68d9531460e31d49a88b23438ca706103c2862d4610fe2083d83087538ca789f11629cd08730e23b886a5616a15431a7194527c4d05f0e6498389562b4e7)
(br 86
(k 2 1 0x5a941)
(br 132
(br 52
(k 8 23 0x774ed4f23c9292d14f50c2092b1c607b1dc4ec959ee46cef07b07b3bca70ca8f60968293b0321549710524a38c8991b0ee2984a43d8c27384a87525a1552713d10505a478378a7084810f755418c4795f1164ec2a9450ef28a9482a9021e81cc550b61fc11623c5524a1ec8109a0649f1ca14e38c38c7513a13a9789307b20c9d91321e3bcb50f72525584ccab0b660cd89b52421bcaa92531a18c5a84a93a0a2128e721624e44c728ab4f42552909d4b412e9484d15f1845d2dc1ee6541fce723614c558ef2523a8928ba2ea4a97d11a39471)
(k 7 23 0x1060e75bd2325644d4524e29a9793b2345588b05524c23c1992a0ba388590420fe27c7195b16644c738379de0c4810ab2521de1854511e1e80ece719b3dc938774940ba4a92513a968478468aa22c498ab13e1ecba8210b20f43888114449451447a1e39c77aaa0e349ce505b90b21e17c4983d0fe27c7385d0824096a03f8f6b785587f0de2887ba5a11c2f89791e24c75))
(k 5 13 0x23c4cd0f66c7795327a5b90b0b74bc9d877aae22c43c4f85724c24d25)))))))
(br 107
(br 129
(k 4 10 0x2a67385d1462bc8794522647c8588f)
(br 115
(k 5 15 0x954a50f2aa2ac8f9574cc9e93b14a156425050a7252a1899a4a11f425211454e45bd2f)
(br 91
(k 8 28 0xa23b97b07654c5586321e53c998955cc1886d17334c9a95f4a49c95b10f21257ca68ab0be54cb39274ac4ccaa8e52ea574ad8312be4e484a9251c51d211332bcab843c9d2528f92512b17b43c939912c6252a78af2ae4848f95b0c64e4a9a5e1a64bc37047cb98591cc54c830811063394942cad8631214cc6f09d14d514a3037a6650443d9b16124c9a92f28e0ab23c97a161568f897828a3e56ca3aa6898bd96333647c4a8a32b64cc3194e21e5352d13328e23cad90f1630825395d282266bc84a90f4a44d49b1094bc4cd2510f53cef)
(k 8 25 0x7b84eca195342c3dd291de4bc810ba0f6308c0a8a4b442c931224e53d49d0b12f29c9288b11e2825794925a24a29d1f17334c2c652d2f23e34c1392d3228488fa7623eab8539092864a4b09de25e2e6908ad2ae21249c909574ac42d1f146256ad9435ec36a4ed2f2ae56c518424b1a5e4ec909354ac4bc9aaa60858ee97b36242424ab9a608f19c4d56f11689823d132164ecab97917525e9a9211444bc9293b47c1bd2d3dc95a5e4d4c397f27655c9292d12f44c05c178ef5bc216398be07715a7b90923c4bd7b1354844589a95747c9312124a5348f95f4e44f48f897a12494bd8a71a65849489612b47c94ad65589e849a52878898859572ad3317b252a384a8a998110a584999492ea5f4a29025e4a389325a3bd4f))))
(k 8 26 0x2548f08226c2b82444d93e1dc5d0d628a23d130c613e578a394f15e294b743ca9852a1a49411e43c86ae654cc096f2be4b49d9470951dc5991342c2ce87a3614a26cf303b8a525a4f44bc318e629c7996e2164b8912a626c868c211e26d0311338c38d4b2421292be4f92529e22c9a894a1a4844250b09129c4bc27c6918c42c7b0e30e44ecaf93d44c27c4592616e5a84a8c21367984d84f91605e538b5072184898949c625227c4d8710826344ba1a2be7994a7b85a8f72865bc2f9292164f4a794712e4cc458a71222544d93a10b27627c8988f26a524af9ee4b4b38b7aae1dc2f87f1e640c8d8af26624ca19560c08f74252921e26c9c8af1223cc9088b2260ba2047995326a2685583da9e21e5392b11e1dc4d8c20c223c3b830a424982896a274ef)))
(br 115
(k 1 0 0xa7)
(br 86
(k 5 14 0x1574951f49d051bc4990f274ae94113d10a0942aa12234aa8a513339496899)
(br 129
(k 5 19 0x1fc9f26e3cc9d88f2d64acb0a1e51c8989b15e54c8d89d1b62ac498e3)
(br 105
(br 91
(br 107
(k 6 16 0x2669e983212504b395315652ca39252424bc27459cb7a9e439555245f5212e624a9789794e29e338b9b3a12a59d3725a2568785ed2f29e9ea162e655d13)
(k 8 26 0x9f21a20cad889a5653c848295131322aca993329e20c9f8e52560e58d09d484929491b625e1c68987f2924ac9f89d0612ad0b030a5e1ca269792c254c3b8db2168d858c5252b4bca3a5212138c9325a10925653d0b0a710e604a4a5214ab09330a55d43b85290a4e4498a313a2665789ca2687814e8794a0a54a46a96126a534a393f2d6959551474b45594b2a6504898899c648c4e93315e4853d0a52167989e8958ab3020fab989596a4d51313d29c6044d0ab6344f52f252252a7830a5a54c4a49e8878735ccbf95f13d44c1cd79073184184ab05e23c4a54f25a8488994f156928a7889a7a90ae61cc848530a2264aa855473134a388f15514a30852a7a27c51d2d0ae132ad87d0d544c605711568589f95b13e252958ab25e718858a73cc25252d09226868bca92274f7))
(br 89
(k 8 25 0x13e1348d814a39a1e28c8d94b2869489721a236104ef1232bc4a48494503994e5bca50c22163596b246216968af24254d3d0af3028585d053a52a788b2724cc5184fa461dc269790fa8788112e6a8538ae0ae3d87793936c4d829cd510f1ec9d02958d5c4b19552724cc519212522649587726e25c4e93d2161224d90938c1de979561de13a9ea2612f29e95853ca543c1732952b25a4d48789f146122134db0a61dd0d12b21e918bca9214a928529c60b54bc4593d2824b43398324a2ac9193608529c438392924b4268972aa2545a87d20421e3087712e15c9289f2722ac9924216f19c4f88d27a66c1d90f24a21e289432a64849695735c216528b9a7a60c5a925043a5643c2050b24a35c4acab4a436d7913d27c43c4f92f48c2344284fafa2694913d2f296a120a5184bc90b27a8984d4ab274f7)
(k 8 25 0x14e2168792b0f61ee354979490ba5350f29c4bc9b2860ee42c91a1a54d290a55d4096878910c21ac4c89a2524a84da9606a9367b92525e56c8587b90d29a0ce354872ea7252b06a9ee50c9995b29e4352303ba1eae8951022523987b91e4e49324215b1aa8789f24a4848484d87725629d0d0f748c4c87b90213e52d2f03b9eeae93909b1ccdb0a513e48ce312926636c4da360ee0f743c9b14a38c38c52a364842650910221a38c9f1094acef06121604b134e344c13642c2f8570b223c868932564a4f728c26436d292bc1b6438af0e610e354399391c612c8d8af26c184479212161a4439262049d)))
(br 114
(k 4 6 0x4cd2b36c4793725a13a8f893)
(br 107
(k 8 36 0x36d4f2fe1dc4286129252c539091614942f87925a23c4a83c82894b36ca089525a99a160a7a0ac094925a52ca092556c9e95f28e0e69784aa3e4e44995709489992925a5254d24e6d93510512a4b4b89612b64d45254f42c4cd390b31842cd2f09529c4cd1f0af90a3c89992f2164a49a828a0a4d8399268786d94b21c43c94a7e21e4f4979412a64849295e02792f42c7315e5589a80e6cd8db13693a0a4e4579e64e82e647d0916627aab9673024acad85cc55d410856048f8791cc3b89313925533036d094f4498ab1ec7993a57447d2509393aa383992f42c20a2626443c4f48f84fd3d26aa58b9ad62e64c89991f1aa1fc770999472752b07f2bc2655b44c4cd251360a64949792736c4ac35484a6617529087a565ac9291f26e538899253cca3)
(br 121
(k 0 0 0x0)
(br 85
(k 5 9 0x13a28c3f8e31334e41848f9234148690b14e2264ccdb)
(br 83
(k 7 28 0x236578918af244358872d41ee2dcb558c4b97f11a254458a30b749c4f94705751b3427b9272163a8a31161ec408b72d424424d0b21c5552309d5e43424894a4a405648a8e2565984b9060ea4f9b64e434221cb515e0872c65e4bf85911620c408b714a5a95b2560ea578b346ca383a946584949de16e87885a7a47c3dd05)
(br 73
(k 6 18 0x613bc3a81e9ee5a9290b747ca787ba660ee4a4831220ef26cdb13927c1333dd1343c26c990ef2cc21d3d11625252897)
(br 89
(k 5 11 0x9e94f0fe9c95526c25eaa939099a1e4e95e42c43885a3e20c5289f)
(br 141
(k 7 16 0x610fe24e24e2bc4d9330593dc109292752b2aa15e87841a16b888703126c4581921e28c3320ea9095e2ddb51996840fa5b8c210e9390b14a0c238c5295712e22ca98db5e44291f25610a7b90f12e4cc1d85910622c5287b2bc910db4a4b5)
(br 134
(k 6 30 0x2c6719222142587b1365796b1023a9370f73bc3984d2fe1de9c8670af20c2bd0f11e1b609e1ec2b9c6204a309148c4392b0338625b87b91604890f1de2dc9596a7b92e1841632567b96a85839)
(k 8 24 0xf71ec4ac5183e9ee19c2f20ce4e92b27a899c60e6878998479b61dc2d4e3083504a78178fa26caf10b4a4b70af05792b1361b64191f11e2042590b0f6899c63a82bc6853938c9912915e0af36c719ee4b89488792b36ca50c08af5048587521e4ec26c25253d271ee5b88795e15e719b621e2d4a515d47c4c90e13648c0041d4b538c9f10f15e3dc9092312b42cc39792d619c4289f10613e4b8a328214b44c4cd232ae184948972167194909729e8fa0a10f3dc8b0af38c9984d0be1a4399612ae4fc2089b2562bc25a2653c4f8a7a1e0958832728993a26c0ce27c478810de47d130964ac44ca31d42dc6111321cb510f23e1852912e294459de1b627c3f9350961bcbc94b10a1843d88f0f743c3988312e47c5288711642c91))))))))))))))))))),
(br 129
(br 99
(br 133
(k 8 26 0x1470a552ca695d08f86855f55ca598645c2d8a917e9394a2fe4997129a1a722e52a8e29634d534f42ea0cb29493a2e21453a7a308a392736c2ea54cad94b2ae4eca51862846d947504654c908f98661cbc9512b213aa19772a651c9d94b1275045f8db4d457c698b310e2155f2ba284b495b30e614b894d45ca38a927630c6f15f0a530cbf8bf59c51c8b96d27657d6120a07f23e24cc39632f25745d8bf0b32053d196564d514725a112539171f45e457cb89812ee584a396329a565170fa24c9398a27a4d4a98d514259caf94731636c62977282aa8528b18af94229cbb8cbb021c4c887d0ca2e8470a52041049b13d1ccb084d8472741ccc895a2a44b4618a715a2be4e89a97247cc90735644f4bf08ba7a2862b94b2be2b457d271364f89389f09f4ecc51432824d4b088f25a554a59772a66d88b93d32d25)
(br 143
(k 7 20 0x26a53c9c9430c551c20c8726e2fc21d5f0899864b4b68b695d56454d3715f53ca190552c52c8912d12629e4e95110e354274a883f20a5549a8c22c6ae8472864e4338a91125d818ca193756ca70548a727c928ad1761143095332c5c49352c40889125564d79993065f49c95f14b5344f49c9aa286a38528871261ec6a9761262963da6e15e13e204891766589b9391122bca694732627c6bccc98b20c225433242ec5653729d17)
(br 98
(k 8 25 0xb69670a10af604c487f31655c509592955d14760c4ec6dada0b95757917e1854ed691172a2b0851d5d3545446a8bf5553704fa32ba829ec39752ae8c9672ba52cc096d5340cb575374e42ec6d9732ea93882a9e2bc3b88328626c5197117e2ecd08a71722155d2b227624c8114714e57cac9b6554ba94d15f49d5b13941c0e2936a98a30d622e5d95705752c2849f1171eca524e58c26e4086b1765a4498313ae21429cb934252caf8a34ec1554d0bb0f632c498a914614e5c8850a5aba3c94d51c0a5284698a71522042a8b910a20d17184154548892a6574429790ce51cdb4f427c1ec13e24d3b2262fcca96f5a48c917294bc89ea962be654b79174dc12636c4f51753c238732725e44f8855744dd810a51f454d6109d94a58cb894b17e829550a5152ac88295f5dd25)
(br 93
(k 7 21 0x14f05291226c498bf0c31bc3a88517ea09190c35cc9c8d52753d04ed3d2be52aa214a2755913d2e42ae5f811c9d30d1304ed4f2c69e8a1a263385f8672a232c6a88517227649c499692aaa795757430c545430865650713d15f53c8988f2b22e4618a113620c8387f12614a5fa2e13d45c22e2b4b9a7a5454f1aa30c9a95520e968a38939733064ec4ec4792e9e87f15220ca706f0a566cc08cb052abe1fc4991712d6853d11e336ac8830a52fd25)
(br 97
(k 6 20 0x12e4785b2e66bc4786f2744f8813164d54f2a626c2b4db14752c49c6b0811fc57d9f0ab8a3a9e28c3c93a32253c6d96949d6f14f34262c47a2e11e1bc9309f2be8385096f44d3d)
(k 8 29 0x548b32944d8db0524d42bc5503a89695a6d96d12613b05928e4083391e1fc3a9354f4c68112f207913a6d98b19656c8b8af0fe1bc4f4d3224a51460de03792634c65a7a49cc58971b626ca50fe28c4113d1024d4a929c1a4528b33545b40f222e4494a21436c4d93a1a69a869a0a53852aa61fcaf8a31392cc5f8872aa3542a8c209313e4489b93a5542b9571063e87109336c3f87311719caa94d15e2753d07927c36d050cb214548a31662b41685510e1f48990729626c45cd528414a9d83f87d2da1e4db2b214713b0fcbb9612da538512b25e49d2e2414a68614792ea534b69952968c84f8db196378abaa6112af8870a7844a8e539792825dca58bf16654c9313744caa8a79aa41c38aa203d88f10a1ac5194a2cc409614ec4d99b19614e6d94b17e54c5e4a90a921c1e42d0792b52508b8bf1469e89311727c3e8872e428c15ebf9630c2204a097313e50ca692712e1fcdb1065d4c9))))))
(br 78
(br 92
(br 82
(k 8 19 0xc312b4cc9f0ca2149683f17313c9f06529c27d4712557c29c3f08a6441fcc30c40ca1c49f03893e9987f1354143486611627c5650515244842c9994727c538853225b44488f98610830c9993e2243b85903493e4584514e23c6b08f11257c6109f11243813c871762cc6187121624c30e92a0a31499885859a0a8f8388fe10b4144392b2ee47c7393307b29c6193e13e2b282abe0aa5bd5153c53c1941949f13c8986109f1ad171750694f44d51f10e0b23086709f30ca888907728c698929764acbf)
(br 158
(k 7 18 0x52caba4a65414c61ac626e39ca712553c3cc932661951a53b0f324415461aa29a852caf9472165b4390ca6797122e02115a9a85849330a51c9b8929ce49c33cbb14745d79276026a6acaaa224a51d712da2283cc49af21514d4c32da5c48bb5a07b51cc5)
(br 100
(k 7 23 0x4984146722d252161f43588326e5bc578f647c5183b933186798828cf2fa428ba828634ab229e99a4a30d7104f1062fd1713b11f53c8704729c24a0424286710e1fc518a75649599116456442a5a0f621c2b4cf14ea882c9610771844488505a544c504f5b41ec5397d25a564488692665c48c9172da368b08ba8ab94758436849afa3d96f2660d26189116128c2442aa5a24ab889b94f15a21cb0aa22ea494c522e5b49f)
(k 8 29 0x2589303499d1262ec6529e465430d6aca4a0d2d692b09f4ec33d9511f11424d3312539c29e9d90711f24ca398612b0d64986a216494998aa0c35f46782a0a78cf23e21c44877414bc88f13b14cd69952e6ac8150934ac938a7266ba833c9b8c34142d01152533c27d1f14218445852c7b2765bca390b30c1862290e24a7381c8e716444d330cf2763cc438af20e39c458bb14b4cca38a12261849303524447d371a70424dd7d15a5d41864ecbe94f0d656d2514e34c56d5f2e652c8990726e2c2a3879a6629e5d8839ce34a6a0cf125415591462e61ccf32564dc33c829ce51c308a1082a9e4399111242851c7b12508a4998a135564c28ba8ca9682fc7992642ca192b0fa4ec4593729e29c1695f04504530c8713531a3d84f8e25d462aa21596556d))))
(br 106
(br 188
(k 7 21 0x244531368395f53cbe90523220e4641b0912fa58434b5e23eb98972ec3e88b9412fc5d5bd0bf14f2ec11d1315e14f2ed3315f2ce54cb0a2e17652c6d8bf33625d8b0c326624c4b99b29628c53cbf14f33c89b2a9e8a08c315127a9a9130fac882fd3d26620c0f8710ee33c2587b15e4f86789998639845c9f4dc5083e9352cc564c5)
(br 200
(k 8 27 0x6f2bc548bb25a52cb09512564ecd88451512942957507d4d41645d8a509133d4155c5d9952de544969751024d4a988f19e5042fd130594f42fc712c2256508ca966122204c09852725f4969352944f453c2f4ec2fd0b14f26c2951930c4aca994118a604b89852ee4eca59512c222cbf943061b1e5bc245c526a5848c9810a11443e89ca0a0de6da9e33c530790a5164534c91b64d4389410a526a9d92714d44c8c9612ea28454458d4d232284599392ea5849a9410e22a8a90b409f5049118a204a78619761e4a98a13621145489e91f29507)
(k 8 24 0xf6af97311e2544992d2ec24c358f311e36d3313e1925182663492d1065d99e15e3c84ec4fa7a628148590c233c3891915431432482b0a4d4ab90b116204518fa0c92bca102d2cc8f94616428c790e24d48995929e2c2298d49594646557d25a2a69e88c89f07d1649c9352941c4690a52724d4b097d25a284c917641cc30c31423865d92d0a114ac38c926a1f49b9511351c49118506d8bb534a992242c4e5592a20d2b088b1924dc9683e85229a5651913d4d4bf02c97642c9b87d0bb51c628349022cc508489920591e4ba94a28e4652d1528b85f4a50cf4f44a8912b65c4a88710520141695917e704648af1424e43e8a95045d976679221d4228871162e2309811922664f8812ea544518a918a0621f5610bf1922ec629052fa2042907d2cc1460b541102654148b32c21f4c31412840b51913745d9d)))
(br 183
(br 97
(k 8 21 0xa085e495654a39ad13d13d47c8982d13d4941aa6a1e62be5f94a14a255170955345989b10e1ac8990713e23c3e8950db2fd7932e14e44c8389f11c958ea12556c958db29a8286ad2529a41c9e8af9765f4ba8be95a27a08e2b4951b65f4229915b4604b695929a6a4910f313d28c4d8aa24a2cc26d7d2143cc088592940665298a4081bc2be3aa4a64491093584348ad28e2146d9850e2314828a214e1d42c2b685a414be8931222946d83882d2fa4959113d16627c96905122a681689e94a1f4ac9333222c8f220e1894e3789aa9e1e442a7a1ec95837a3e266be89e91f24c4084786d95b29a2445194b2265ec755b4154c52162561ce4d53d10a31489a8e12a16c53892a9e2044d88514624c7397615a28c8f90728e2f89a9471f427a8f9332265b4959665083157b3224cc4d853a9e1cc8585197e36c4f83496d2b4c9)
(br 100
(k 7 22 0x2bca311336c194932ae9983ca9e4148b92b2da20a24cc50db2442b29994a19ea885690e1523087987b47c4949597e1334649593728e17e92a820a926c51cdb1465388b8bf19e2248fa1615a36c578a917e26e5191f28221c678a712245c9f)
(k 8 33 0x1b60f6529052245094332203d94a44a821d46f10a17c5048f0da2a49989506128c45c6d9265d87d0529524d86d94e20a5680de9d9171ce36c489762543c8a10aa1f42149b15247c3f8ad1464082946f23e45c539660c2238f3044905105204a79761fc798b694624c254a90912cc2bc448aa0d2538c533c53c67853af60a44787d0aa176498c515e284154ad04a2a4358738f23cd250f311e1ac3d8a115a2449587d13629c348931cc11ca386114768c66c19af224c6d88f23e14aa78518a199e73873a2e23e5390e27a42c5d82cc5d8e239c518f3136528c515228642ccf13713d53c839b65f842c378c52fc548a315a1e44d51f0f6204a39330a94ec678a722e2bc9f)))
(br 155
(k 7 19 0x177294928952c260c9d84e4b0a2e494c50750a3294caab213956d0505298a6985293d25a2455103398a23c3d8db1462446994e17e3cd7d0c92b42a22a464b0a4b4be8af1a6a385fa8214622e628f328e1e64b4a92fa2b44a9414cc2965f9612a251ca78a74d41393cc958e72fcb3)
(br 169
(br 97
(k 7 26 0x24a8f95a12223e57cad66c798af92d28c47c9685a04f11c738290fe07c4594b33c3025684a4b4755b44992730e1c57532a39ca587f19224a61c939462449c8a21462848511f4145cc738c945c26c47ab20fe3e89e855314698b69811265649709129e2146287d20a1a4790c51194f42f85da3e3cc5186b2725e44888f2944b49e8c529e26c6d89e94a33cbf)
(k 8 27 0x4d45f925048a4a2bca8a0a51c45933082a9e49c8585d9b628d3b044976126629ce2bc5f9072ee50cbd87918a1762c9390bb24c4289b2944aa2e1763154d0c50a08f6414839b62882725fa2e36c1125298a534a908920a4ec4b93312a5fc228a904792213c448928f60d24a88512e114bb2da1222a84598a28ccf05d8710aa14c5199e294a587310625c4d88514f12636c2397e3a84f46292536c5494213d302528a10a522e49c2955728639c4a83488514a6d85f1361424988c9225d8a32041125d8730611ec224cf0a922c8f90722e2043f8e70f2284498a30fa438928bf2662844d88b10245c14c873cc4f44d49293b29625c148a333cba81229a97533cc696d25ac08508ea45c494452b410a5492d2821eca88cf02991729e9284da0e5b489873aa22328f95e1368588f97e23e2da3a9052b4c9062a7a23c9290710e284d3))
(br 176
(k 8 24 0x2b2678ac97642cc290524a6e45093d0618cf254254af04f92aa7861ae61865385d9a6152648ba84f4c319253cbcabe114b995a10a328a184aa7a5f88389f0bb30c8584fa7a2fc5394f4d42554b0bb15a24c8b8a727a1e65489eb3627a5f93929612757d7d495352965c4be8611165e4ca95922e5349c94328e2bc4eca71768284292520a8c8d20cf1d4b313d2164cca391924a33c204c931431551135126114858d313e15e678bf2fa654108be85fb02114ca95112528c654390222246549294710e50856a165b4c90a10ee3085f8e219e4086794f0679026187117e598aa20a2668c8ada565cc3255f22652ca197919554444d350e2266518a1ada14e698bf0c524a8588592b1ce27c8b88f0e2256628652da254a91331a61ec549192cc7d)
(k 8 23 0x1712b25b4c884294250495a725449a96d2862cc5394132a56c30d2b5ec5649c8cf2da50c5391f3242be5341b2b247c050cf5d42951912b414bc857c618cf4e48c92b3225d4a090b2f29285993934c3023496d2b229438891059a562b42b56d24a5648391930c47c4195e5e4458599a62a49f04d53914b494bda3e54427d412ce2860d8a8976146ad97e28232abf9791414945fd3912523ea189b1392822969995141c0ce5f83495a26c599070c9154650c8a865648293960451c92a3228e95832a9598639c4e51714d56cc097515b5041a5070c320a29cc0ab24a8348439764289c943282b688e0ad2441545697520a5c48b99d2f233c4d5391414944954b23261856981324548a08ada6a4e4bf1415b411f2fc6198123226c858a749429c9510aac84cc6f0e24e48c8932c65b43d97916629c8f8bf2bc4ac2fc958852da8f9050c91555112534c73)))))))
(br 105
(k 8 30 0x1724d45392b14f51ca10a718a155990bb54c3c9590a725448813c22d530ce4aca198a24427651c829725d9390b9224658a194e5285385c94a8b85285c94e438348812e4a38670fa1ac3a94a3149c8cb22e254858792c21f885afe08f2ec4897f14e4d85280f4bb25662c619722444a89711e28e204828752ba554b89772b2534a09352962550b1355842949b1963f8a3895a1629d7d0a71cc2768b8cb4dc2ec8594b2725043a8912a24d49d8792cc176172bf92b21615c9d9390e2164618912941eca11125843988111e2544b8a724c0c52ba8b88753c4b9572a256c839050ea1f4ac88f26a408ada765e42ed0b294928932c21cc598de22e2ecbf0c30b957c5f9e607b2fe1fc4794a578116224a895524a255370fe1c436873314858c30d22fc3c97d1222bc9f)
(br 93
(br 106
(br 87
(k 5 12 0x295172441724892633c6290a244c19730da122678c511e4aca90912546d875)
(k 8 29 0x2e8951263023788f2824eca685b0a620c912b20de3484f4b49995d2e61ec1348111713d23c5c8ce0c41a43884d15f33c4a86d10a2e43d89320a574b99160ca47c0ee2cd3d1bc21648af20ce3d8438e20ca4a8db1261029d84297204f0ce8b8931b61169d9060832e44a95d0621c42501f0e42ba0fd4724e47c998af8ce36c9d8661062d8a088ba7a2544587f037a2e1888f84a2c6418338724ec99b360c61bcb89475cca50548b9272529990a520cb791f081254478459266284592b2765fc8f8b30db4cc51c8588b09e60cb985127633d4f13b3142388f544126489412fc27642c9c94a33c6d86d0a522c4a92e1d4214488b199b11619c628b78d65cc9d9521d44a8bf26c0c612e3b8a7a762544d82d22e244a50524e42d82dade24c1222e4a566c678510a51bc2388f30c4b4bb95910644c30cb904a9865cc54a3e2fca3))
(br 87
(k 5 19 0x450a61c45685128215c5f8890da2a445926254508a70de1d4528db)
(br 92
(k 8 20 0x15a1ce16c3189e0ba2f87f25ca51521860be9d94225a418910611864385086185f2a251cb98e7294548738fe2cd630618c647c4b48729c47c1847f18614a1142693b2a24392618619d051ce9e933147564ae96118a5549292712220458cc32864ed1703384f066528910e22143d9052760672949703117c4991615a0cc828c512e478af85488b45c53d3b0932b4488a309694a5549a89321c4b88f22442c73852a2e5f8408409633364989d88a1522b487053544414c311625ccf)
(k 8 28 0x5b48911953c5f92515144c5b5273021861bca113606933c4a8a71025484492620eac8284c30a52b4631bc6185d0665648b106408cf0a139c18421c8b21414a458ea2be20c478ae0fe498bf0c314a4d85292e1b651c569354b4215790cf2545184884291655c2b81aaea0e44a92d2da294a909108b2f627636c678931ce2148289b232188952055107b2a20ea23c448570ee1c4418c31ce1ec679161524a84717e1164b81bc811ce4d84188913639c6d8cf08e2fc311242ea4081e8a92b22448912e2fc3a97910a28c968449792da28c4999e21c1fca88750e233c428a31262fc5497927211c4b92d2b44d8951ce32aa60368ea5b5b531a5e42b4618db08f12a414a104a1d41c84991239c692b2545610414a112a21429ca932a24c082458a72deac91f0cb2661c45094a2a632c42aa214230c8f204c5))))
(br 87
(br 106
(k 7 24 0x15b4ccbc92a1ac4b8b931666cae98314627ccf04898317224cae99ebd8c194f1163e88c9e619e9d820ccb27629447a2e0d63a858c6f13c0f260c6483893e14a54996172ad87314630613ccf0ea4ec4ec9331413d2549d8712b25e4298452321343a99ea086284f26c29e2949e98a958459421ac4f8f25442484d0a20c4bc9810da154348b30fa244314459351425c8508913243a8cf2823d8db)
(k 8 26 0x24c738a98a799e41c4dc8b15345c59cf30f326c958e60933254713b2be1d4428531b645c3d94a14a266564cd854a2e25ccf2563cccb09b9ce4eca11222cc45cbf0a117e1267391e2fe2445489332a2b92510a254568c524e2cc9d88f27a9b80de1e4cb18a49c9da6e2cca512e3cc418294648830e6534c539c6794e27a51c508911ce36c3a8490f614c9d89eafe4d4a08b327c45c574648a512258ca799625ca687519e0cb45c9c95128e25ca694f26633cc510614a62c3589515a20c4b97d16633c933360e6b78bf1e64ad1f09d9921120a69b8911061f4245171ec2588f15517b47cf304588f24d3307b08b1462763d8cf324478d60f633ce705309da665191f1e61611f43687f19e4f42e8f645c9f08b41c3cc519072be4f48f8a8a6695824c4d4a72f64dc628f34f43e8e717e284be8429924ac1ed1f494b9))
(br 84
(br 150
(k 6 14 0x2451f13e4ecb911f29c5f85c99e14e47c9a8cf12aa38c58a5192858a39372da6843994d192959410a3a664649b8a5a3e4ac8b90b3542e4b68d512554c8f06a86114a6488f27a224cb034a6a4f4ad)
(br 69
(k 8 26 0x12b4cc4ad0b16632c42d172f22fc4895b08b90254ca6a3e17249808cb318a41c738bf33c17e315592c218452c8919449cac9392fa584d197932ab682e4488a360c4186f1ce24c5985c8851223286917e4acb6a7a17242caa92531a53ca1ab25ccaa97928e534858abb2a2b29285ca562a68b98a2b44a8408892940816e43c85d2b65549395729a104b098a33c2044d4f455cbc8c91a454c5643594726a67a3e1a11857d15b27ab6aea19e42d4108323e39cba82f2762e41045c99e23c2e4648cf27c33c8729c06f2765c4af8ba54ca393d38a102a689b94a6293513d6544dd7918d5f45683997e10259857ccf1122cc4949f14a5c864a8218a2e4859aab18114cf14a1124f9130f21746d86f13713e658951aa19e6484497e23c4942e55730a51cba8ac85a5349c93d23e2fc2e48f2561922fd371aa23e2e49f1830ca104448b92b255c0a94a2aa45c2054d1f45349b9595b42e43192b23e4dca731587)
(k 8 22 0x4f4a719e06f19e9d9591e69295f15947c2e467af21f42e54f13d5345642b4b942c4dca697d2722941295f072684309350cb47cc91372fc2e433c8597ea98408b91922944291751c42c67a8228247ca98f31b626c859aa1122aa1f4ba8052726543784ccd51046553724a0fa2e92b14a5b4c50c54f45689e9663c845c5989b17e1bd6118a6794d0ba4d45f8b30612e4438c90c529424d2b5d48f8106628379261268faea2441c92b1b66a85291f2de494478bf1228589a933342be833cd537aa087d0c5112504a7a6e07e19e4b9330b92b46d85725626c8597319608f92616cb919220c8592b14a1bc6d8cb204294890679724787d10b2fc20432d170931bc9d89b17e28c9287d13b36c9e8b794a1264ed370a319e5c98ac38648cf29a4d44897d0e62cc61d371365e48593d15a1a43ccb923e224958928631e64dc6d92b23e45ccb29c67)))
(br 98
(k 8 26 0x36c6492b20a4ec6787f13e4e4a388fab20f25298628eb08428fa15914a51cc324e1d42847b13e4a9790a519c256294c319245847a4a1424ac7117e11654c8f94d2761849587b05a15c6d912093306414ac8bf2764ac890f21ec1e5252c2664398d512a21450a6e2b215f0ea1c48294a324399610a50af94a4ec209162143ca6eae87b29a33c6504123e538a395307f08b0fa2861543e9120fc9f07f54c22aba116618390820aa3885d0f6072368618c2041605590a54945382a9420c6544850c319cb9)
(k 8 22 0x5fc15a618933cca394b07f296618870874b43397215a3a8a58e628e95a3e5040f628e564c92562543a94d47ca71130c329d610f30c320a5d49293d0f24d420a448c328e5f4429164ad1f29a5049d8950ea4f81729e9192fe20ca189326e16c4594e41caf91e19230c3f88b0ea254a692b14b27cbf08fada658618c924a21423c910c2654ac88b33c0fe4f5472be2fc9589993927a5ec5447d0fe4ad1f0af8cf30c9e93b1b626cb387b2864ad2d0ce2ba27c6d93528e21c9d87527a4b4afa6e19e65867a8222cd50f314e33cb3))))))))
(br 133
(br 143
(br 99
(br 97
(k 7 24 0x294531a71043984f9432b4bc82b5431c42b43f1431f4bb30225cae93b2aa56cb794b24e27ac18a1ada2aa8487115a26adb89d34e22ca104b4a195a0fd5f126074648238822ea6a817c459422e84f4811cd570ad13a22c3587f0e21f42b16305d2848993b2da49c3582f15a6443889d0fa0e24f9720bb1662b55715651c644a50ae4ec458ee1634f4a68a6a6a27a5596f14d49d07)
(br 132
(k 6 15 0x9e925252a192f0c5152d09b327a554811523144397160c5bc64aa62bea88c5a9a2866655924e5f461cae98b15a5f4978b1a4e56cb9953176a384e85d24e32cd5)
(br 139
(k 7 18 0x458ad17e52d5d2fa4bc62cbb25a27a948b993d54c564a992d5bca505d2a427ca70a71cd2f14a072508a709e1023588708b1023d8214892b42249d12d5645489e8e627cab0174a525aa59592cc2ac2b4653065b42b4673222a42b4a716614e2e99227658cd518728624ccb)
(k 8 34 0x2c64a5632a61d43b8710d21f44b89313e5b43286b10e15a6484f97e2848b31613e19d6f05295a3c8348a12ec5489d99633aa88d3aea55c2ac2145a43c9472e6ae82b08b2e46292615627c158c61432ac4f0932a419cbb0ab25c22433866126ab818d635e42ac7329c4bc9d89aaba5bccc87708954c398b913aac854c22d630faaea4e2860ca9a93d44c22c174a50fa52c3997513a1dc5f8ad2cc15655d5d37a5c4aa9593221564e9790ad284548bb0c9174564b318d32c628aca0e31696850cab8a3ac644cbc94a4d4cc9714f40cc57d3d09d32469d9f1665c8558410ab1543e8e69284287f0f265c599552e652c548968ba1cc29d7917641c3b89d17e21cd5))))
(br 93
(br 106
(k 7 18 0xb192629c8b952654cc84ac4895249c21ca742419cab0ea0ea5e4a6853a9e4ec9a9172524f4ca92a15d19c9694b2525f4ac893295090ce5bca58bf0ee54c5987116e24cae86f5440fcab92d14d4245ccab052126828a794e5c89685c956294a789330c424294c314e19c970a70a78c60ee9d9292948b9090ea18857d750594f4538973025c4a59291435f430d2d14f4d42de4254f5346742905945c9d)
(br 85
(k 8 20 0xa50712e43689d031a8655cb18ab93b24e16eb1a7a4ac13ac88ee2382850925458c8109aaae13d11d2525a57cb789ea4e0ce9d8a9a9613d54cbe9594244eda314b4bc95af6117172c8845ae62ba5f8ad44c20c5dc849630914d4a5af607e8994306d17245c38b22de828618b2214a9a95927a214c31532a431ea59170952965bd4314b2dc4bc8ba9a0c352d3d12541c44ca9aae0634f5270c514e2969290922e4bc83af627a13ccf94d2de5ed2b1cc0ca9795127a1dcaaa2e54c3186d2aa4f44e86225ece83d99d22caf84092e252958cf8972de56497af60b712e84a5a33e538a595d49c4a4a5a7614e13c4b96f15a9a8ae93555c89)
(br 92
(k 7 25 0x2b2a78a11222044985c5534f42948920a3144f46129a55414ab6a520decc89289294a5343090a14a2745556345c2b42948b85295ab18b3085284aa8971226657912927a72853ce50f62cc4b8ba26aa884b9734b42145088b1262749e8ab95a34e8284989d25643826843174c309d22e4b4a8a5e15a17450cc30f65383788125e49cbf94f28e5bd09)
(k 8 23 0xb34d4a69592f624a5bc5f94745c5b48909154457d0927a26a52d4f214418a793a32c5f84096614a4b92b1952c61844b92229e3984e92a13a969552a21af1bc53ca520a4d4b98bf12e56822c4e8b7294438cb1ca4b4399952aa1525649399e928678810cf275090b99024984595f13a50850c875e55305289d17e4acaa94d08128553314494224afaa64b43f8972f2574938c521229cb797308130c294a10c324c5cc8496f12654b1602956d29aa78b4a2e2dc969350b74f454482b22b18b311764c7148ba96336ab81248b94a2544386d1ca54c5989715a33d791432ae6bcb894d25633c968a712a694629520d22ae2a4a524c414254e54242dca7ade14222c848a707145c1dc490b9a7a4ec2390525a52cad30d29))))
(br 147
(k 7 23 0x13a928b9b0abe8ab252644338730535694a53d2da28ebc894aba0bf16613a9a8c312e94a9e212252494af8b92754b13d0b95f4850ad8cf322be86712e2acbc96d2ba488b996929e314599912be534b6909296a9853a7613a3cc3fb1627653c848a78ceb7830d4f0fa614a593b24a314af9292da4f4e51732761669e94709d3ccd513d10951d2b)
(k 8 26 0x13b2c65fcc289eaba50c575a70a9172655692a213a8292513d4b42a54d2aa0b33956d09d5644945fafa2a66489ea8e1122a452859082156389990934a42a57d05298a4184fa5652d4f102224848c907e24a558848ba214b90564aaa124aca93541925494224abc84182e992538338a79aa33c53aba0ab29e6495a107294929090a52b4679533940ba548e52cc2e4f318b13e1dc298db8733325bc5992b2964f49d18b1741dc83959192be8d515627a798a114e6184997d1aa4a4bf25c52c5982e8fe15c328a70ea1244a84994b2a4298a510a3cc354ab0ce156648be93a58c5684e97e4882ad092b253ca697d28e4d4b699627a2e65b4555092a25754b1e632c2e45b14f4bc2759905ca9e4b56f09d19c4d57d27613a29cd525658d7b))))
(br 131
(br 101
(k 6 22 0x7b9170629533dcab2c62dc55c790ab5cc8b92d2a42ac55ccf39425cbb1a629e4b4558974a42aca512927d3311757cad83dc5da82282afa562ba4ac9e9252a65048b8d313e2b5471350fe638c3)
(br 150
(k 8 19 0x16316e266619292da52c5fada5544b97311e2ac2e6b6a821426185551737aac8a096316e5352b2ec50cad95527a2a4a68a115a51c5c9ee11762c959331634bcd30a50e5504b394d14130ca88a1aae2869493d31c58cab94b266458aa8bab3a5fcab88b1a6535351631915bcad88b0a5b4e62c3c8b9156638831a64ac5bd330c74f4aaa4a17b51c9a8732b65344b9431175542ed3d08e644a58f718e6a84ccd526a2b2ad92929a4f4a197924a28495b322ce2de57c4cccf0fea18afa564bc26cf728e25e698bf08b61c9285556f52c2e653467a5e4cc6a93d45d77)
(br 171
(br 103
(k 6 14 0x379564087912a1332049d0961765685d1334d4274c9122083214db04339410a6493e2661dc4389f0ba1e4c3)
(k 8 21 0x2263243e85318e829290c20fc2897129a4988712224a2be6486d98a294a909315a1a4b186124e244728f615220a21c4948b24c9397f2a63dc6396f2be324b9024c9293e5c9060932a4639aa09d2be5dcb1a8651cc0863ade2b4a784ea4e4cc4a89110e6183f830c8f0ad53c958c70611163f822c7f29e39441284ac8928a52a422d6d1222be5bca797211e6a895a665d8a1854d3d22c53c92a825342754725613a998910b93946a8c50be8c727ca90a526624c6d94f02e91e618a78fe172449764283f893176226479a622649ca6831d5f1a62142846f50423d350beabea589ea562de998a18871333dc4a9352522e43dcc527c2665056f24cb695612651c31d131721567b837a6658c418730fe07323c4197613c14a99a9e2be2ecd516f176618558559761cc6a8871264d461947266156448f717c54c9594f26669857cbb03faa66393314b34c2785da9ebf85589318629e9989127c77))
(br 185
(k 8 22 0xb682a49f11e2b45b8ab2a6565412fe4cc504504bfa665b51314313e8b8b69352bab0889ab654c891723544b9610ba1ec399cf22e5bcaa8b6a8651c2fc9152c4d4d309f0f72fd2b0bf5dc2747b84294b2945c8639522b44887b92e1726992b16e13a5d93528e0c6555334bc324618d51331bca98979a62de5b869a2e12e4fa9e1552de998612f21bc458ce94f5044cc9708b12e1bd2b1952aab48afac228229e998d32c25a5350a091e282afa260a522c9f045a8244cb49613dc34ca088b14a584a993514144cc70a7a8254cbea4e1a62c6979831ee1915052715325ea786492229e50543574a1)
(k 7 16 0x27c5055f2f615557d6315f34c27cbd9534ac9485e4b095d2b6928c349c4d577072a8230c57d7714d49c4b95311352d6f05bd63504c7a2e2de1fc2ac4112e2942e855116574698f74cc50c5055330a294ae9611aa2e4a38b78a9a4e52c569294d45545d8ad172274949834cd4f34c5d8f711657c638b093e2945046715a1ee558d51222d25c899a5214b504a795b49d7f)))))
(br 137
(br 101
(k 8 23 0x13e628b319230c5697d25c4987910a16c2a49a94110e30c4989112e3f855a2e1a6b189d9512aa2cca08b493518a61c499ab27a58ca516f50cd798e0e50d61fd5f1cc51c698732c65bc8b95f0fe4ac48b1e18e2a457c7f2c614a488429ca122b7afe2120e645cc72fea981fc49a662dc529352564ecd50438ce45c728d32a223c3f9092821a65b9760bb54cb78530fa15224c5d98e2444a873039a822be9d956152648ad0ab424958d50af956998529661fcf717d0c915ab08aeaa650c2a5630f73543d8871860a945c4a976276b787f16e27ccf)
(br 157
(k 8 27 0x14b0ad55c4583f28225c568b91425d8999563155f0ab6ac4985d9661567285c89e0afaae1ecc796f584799672ba314558b33165049f08f18a2ccd317509723cc706704e966af8d318e31ea098604f55731ab09511a62acb68bdb2a574a084baa6af8c71bc13a32a9594d3423729e95d55c6145d15f5d45bd510abb1e69852a825ecd1ad229634c338b92665bd871332beb9813aa58b92a6478a59755bca083f0f66bc728d328661d170bd93a678b7855abe19ea0892ac22d24787d13e1765c8ab98e18ac38419e62d257cd30bb24c505730bb35454cc91574ccf7)
(br 103
(k 0 0 0x0)
(br 171
(br 59
(k 7 18 0x22c1cc8f17d15a4f8a69265755311e24c4a8a525651ca597628225c4f0bb25651c3e9331e624c5f05f13e5985d8fe1122744f9a62566a8a684795915a5d8d31aa504c317113a296a09252564cc438ab2dc2e2654938ab5fca598e18613a27d3309d52d6f)
(k 8 23 0xaf97d13a14457cab1b62dca094d09708f36ca90bb65c2be54ae618e4f8af9860c75e47d13d3544cd6f0ab05497651c7b8ab57c4f86d98e27a6a829afa266b78de286c78152af8c316e51cc4a7a2be3395a28631c628b715219cb787f0bb3948916f28e2a4528b916e31ca98bf96f52cc78a0a8631e4181bd4d4f44f52516f25c2dd871872de43847956282799260fa2a49289330e16ca896f2a6958478ad18a3245c8a91e622c1bcab0bfaf61ccb70c325c5982cd3d172544a69330d51bc5ecc31e651c448379560bea0abe11e4cc3786492e1f84b96f1ca2784cca0983286af8b311e7b8bf94b31c316638b71863f89e9d328e63c929a71ee54d2b1590db2b46285598e24c14ca908717431ca51e6156a68729661e6534b727c85))
(k 7 24 0x197133306b08e526a32e4896d2a64ac27cd313531c1cc9a92b1fc6a4aa92b5044aca694135265cb68ca92b3141dcd549c52c2ba44a8e568a19331263545596d197504959ee73cb6a9633e999632b66dc3387317625caf9870933dc51cb0a4e544ac8a594712ea988b97e14b45c9388b89324e4794d2ea28e5f8509333dc54d5f5044cc6754129ab38a695924eb78af84fb263cd2b08f13a24c559772de2fca68d34d573)))))
(br 146
(br 101
(k 8 21 0x55d530bb3946398a2ac4887f15a063abe5c53b19e4242eaaf96950c9593319153d3d0bb164be82a654a9e51c9d8a397631c276afa7a1fc5697d26ab0840847a664b458caf98e54c174e532a27a8485bd331cc4cd7d156c684f5472b22865593510954c244e50c72ed79584c18cf15f4cca08732aa51cbe8529762b624c4798e050abe63a862869587f1662868484ccc5286a7857cc72b44ac479227b85856f1af2be5da2e29e15621d5f13e0792943e89f314d3)
(br 150
(k 8 20 0x32651c97830c698b32e55f18b56c17634d3d30e33c9589b17ea98b48bf22e4bc55ac6604275591a72be2fe9da6614754d5515552c2fc1cc9f2aa6442e4599ee50c5e47f050cada569d98922e5556909d54c4cca38f76d45558d5bc33cbb0ad5bc69a7612e3287317e26c9595b28e1fc51c8b0bb2de3256315952c51d810916647ba82082b4947163504a10921442c884ae25d41d47113b1363c83aa5e1525f94b0bf5544f45495a15a0a226b0213a2a55909d0a13523a9850b22fc4f8baa7a64827d692be30c8b8ba99252caa9592e4c7)
(br 157
(br 183
(k 7 17 0x14124e3c93abaaae634a7863a960a56ccbb10551c32238b423e8970f2174b49873421a4a3ae20f61a4189830ce5a4a78a95742742394f296394b889f2443957b17f1751752ed4f2b6ac9331432c25645688f0a915a498f319e7b8314811224ac5698d12e61451d772865c4b909d0de5eca79af34a5a472893b0e29ea59632663dd35)
(br 151
(k 3 5 0xc757d5726658c6994b)
(br 73
(k 6 18 0x174c72f62ec172a593e568a9166694798bb32629ea592e2ae999630c713e7b9711575dc8b862d7f31ec38baa8229ea98ab)
(k 8 26 0x57cae98f294698599753265749382945c91e6486499e58c3a8ad1ca28e7b822ca5142324c513326c1e62ae7b87710a529631662b5050a71a657c8714b052ab2af97611e2ccc758423cb4a8213657cc28e518e106679671222e49584ba861ec698f31664f831ed39332be4789125656cb18cf14f1022961dc828ad23c378ac99e56c95862abe685570b4ab6c98a39e6504a198604d49f20abf8f758427c7b1364acd18b399e56c8b94311e5584b8c72e25fcb18911565645489b17645c1a4cf08f5ec4cd4f17b3940fa529a6a985d34cb913a529ab1221844282148f31c27cf70c51eca195315a2be5a4ab1521ee7989b04b9e69384b9660a534c938a915a26c564ab1e6c3851d5f186394ba9352ec5641762fad26785d53d2ce33cad94f2e2a085584eac22e457cc7356244c904798e564548f30f226c4f97b30e27a69afe4cd8b))))
(br 171
(br 59
(k 7 19 0xbc93d163266cb87b96363c1856f19733d9724e2cc559952de1ccbb95952c6848297115656467935282bf8af9332f254cbe97126a5bc97b2215a0e65489a0ba08f285911923dc750751523dc6993e34e4f55b1612d295823d8b2b6126dc88b18658c9784d2561bc58c9f19e25e7b8509a66289796f53c2b43584f8de17c4796f19e19e2797115f4bca78999ee1e422c6390e29e9584389eabea38a98a9a8e52d0514734c9d)
(k 8 31 0x26a09313e324ac96f1862cc5b8b931655454cab4ccb395b0398d357d2b1954d56104f97f12e5bcaa95d1861d4a98c524d431611045652f14325e12652d352aaa7861495ad25c43093324e574aa9792bee48498b31ee2ed410a90971052ec998aca9657c58caca822c29393a2943a95a0654d4af92f1092b46294131c2122126dabe4ac939752d26a4e29990b49566553528e50418557ca12c22acbaac61095fc30c59abe5048729e9e8c88a095a4249597918a4f5a119e0a190912f2e448851156be8c714a5bca9961564309a9274678ab2ce62ca199937254c228cc9a9142568a51616b450d9d39299897a0a6540e55d1850ad2744d0615542f2568ea29651cc51331042b5a10ab2c254d2b09d5a466497a9e09d342c58b19b657c419d52a6294629ad33a6554115305d1ad2943a891212574a984bb2aaf9990b1b2aa094f4f485))
(k 7 25 0x5310662c488b31865e49395d57c828d32562e4ad94b16e10e2be4089318e50c5b9352aa414184f351c50c95ad25f431d71050d9731c598d32562dd410d318a268b09690ea50ca58f726631cbe8b08bea824795f047abe50c2a863a826d9712745044e9772ba584bea2e0b1a824ccb095b49cab)))))
(br 158
(br 101
(k 8 26 0x1411ee9d8224282639291bcd494a5e416355c6f63c798584f73242ac3f13b3542a4648d09aa998999b64ac58c79a8e15247abe18f58c6388f1fc4ec5393327c63d171db163324af94710e24cc38852a236cae8db92e2ccab9ee395430cbaa655cd49a731661c6a9514ec1766a4d514a4ec72a66286a08508ad7248b89f53c14f55c25d3b2a4968a995a3142b56d22e678314b0a76134b692d0912c2ae8891612cc3f8949612ec12e31e638914eca987f2c64aca39351764cca10a52dc399a627653cb19860c959cad895025d5f28229a32952ab87b98e39463cafa522be958a1a9e0ce8b8ae9a62ed09)
(br 150
(k 8 21 0xa18a1864986424a9abe55d752f662caa9674ccad884a8e54457d710bb061aae2eca896728ebb9711a6638bf95f52c5d5410a50c71762dca88c96545c9892e2504958e51a6b68ca8998baa821bd5f15730c8ba762e234cc997b2aa4aca59090a2244998b328e2ae554b916e4f864d4b1a651cbf1571531db62c558c9266af8d51b767c57db52ce2fca5ac62aa2a6b69772e256caf93b1ca324cf1770a530c849631573546555331a624275871575a46d8b72b6614b88d314152d2909d8ad17227cc917e5b42e4a718e4a45058f0a52ec5049316d62c2ed790c90c950d090bb8bb2124a55f19e6d92b10951cf7)
(br 157
(br 103
(k 5 9 0xd48a92041d4c918a32a5c872a96085325610c30a92e4d516909155d35)
(k 8 26 0x63c638b4ac2ab862a5208358427cab0c6938910c52ec27daf1722cc19c31cab17261ca19862a2575531735dc52c294bb34c568850ea654488b3156ae8b9a4e1920e532a2cc64a8229ca51a62146f0a521c08a5587e3cc29c14a3198e1bc9f18b2e414e699431e62e48f0c598e144339b52f61bc2e52930cb0abe11e2ec2cc192c791e31d5d2fe6ccd50ca98609e3dd5d4d457462c9f1ee54c55ca724c15d57d9713a744de8afa861aa5c92b2b61bcbf853b165cc489af51c5dc0de64abe27cd99353169982b813ca52ea6187b0c650c628a19ee0fc4a4548f729a5d5350d54cc60c870a532e599470259523dcc90a950414a5d89b54c14aab9531923782e46288f294bd93318662cd394b1aa4986186728e1ecc294d2ea5fc59828b16698ae9b71524cc9f53c274a786a94f2ce1bcc597f5eca98ab1723945993313e31c6987b30e50d17))
(br 171
(br 73
(k 6 20 0x27cbf843a9e6249aa9e64c5c8a7ae642450d8f31658cb0a522522893306ab32a68bfaa62fea38bb9e61734a56d0f72ac51d2b)
(br 59
(k 7 15 0x2fe2a4b198f054ad25b54f30a2be63d9914b3cd5f28230c9a8db2ee26aa794d5cc61415a6d8b319c5494f4cc4242a53310e5dd8b0cdb3262c9499e16649c6186f1e662c30c8f354204a5aa615f30ca090951c1528488b2a62a63246da663552b)
(k 8 26 0x2ee2febc8b71411bc57d5131e2be848b1aa6102ae9890b95a457d4b05caf2575271772b662c2cc5d8cf26652caea862c6a09271e63f8618ab27c17f57cd4a6632a848b731e5a4425432ba554b1ac233e266bb92716e63cb4a561aaa68438a718e354ae97f0a2504a98afa4e3cd4714b0c70c331e36c798bb424439791b65fc4a9160bd433124a55f0a9322a08dbaa6282b38a08753945054d26a21257d470638e514a5e45d95d0735b41d96157c338a90f34a49a96729a538af92908b5fc6382a48312a2945687527c598638fe3cd271872be50cd50648729b6a186114314c20c8b2ce534798c19862be654a08d549c6995358c654699632aa27c729931ee166548bb2a6958af8bcb2a61cc898534e3cc5b94b2aa2c24f8afa12534c5884a829994215d17952d291a62746cd691795046794d1914cd4f)))
(k 7 20 0x354cc8a73165b484993047a5229ea99473dcbd869a2e21251cc725611e9985854b27c1a6a592b26651d6306da6651cc38a695d3924a4c4a9e28ec78bbada1168b8a398e4ac4f8cf95b1b713e3245c94718a62cbc9b153c51d5f2665052711713e23cd318f0a553cbf93319255423cd52da394638db0c74d4a6893a8e54d4b0c7a8eaf94731e5fca7a865343d8671e62dc51cd30be4ccae8ab2c24ac504ae96128e3cd2758ca1)))))
(br 153
(k 7 20 0x1756055f34ab08ab24e64c5b82eaa98bea9a65d5f34232d5712614f284811723ccb898b604be862aae2acda9a1554191534a39a155c7b9275cc28eaf8f324e54d6f15367449d4114f4a42ae84a5a15767cca94f2ea2dc4999333a27d51)
(br 132
(k 7 26 0x94a9e29e6594333aa096734e5dcc58b6a522e4b0850a8e5f4126b99aa7b851d6f55c554a99a330658c2ed411862cc5b8ab17c2c251c538c33424a4d59630e6a194129eaf82756f2be5f4504cb544604558b72821fcb18f722c3dc9493e0bb2da504b1a8613e3545595b3dd2d14f28e69851d2d2fc192a08db1525d45f89f16e3545c88530a51ca78974bc58527)
(br 95
(k 4 14 0x25a34cb38c9252a094f0fe22cbb9812be2a493947)
(br 150
(k 6 22 0x2ea27cf72f6214d48e515a2cc5b8c3332674c5a821fc458b91aa5dc07f69cc88cb6544f9a528eab96304b9a328232c6d89f57ca7)
(br 97
(k 6 13 0x29a0bb55d432847295109d2aea38a39a628e50c6f2ecb18ab9a65049388529a9d829ea18de4984293b09734c9f1871fc51ccb)
(k 8 30 0x1ee1a657c6498115254cbe816d54cbb18a57c5b54331a56c59ade6a432d552fa3799d0f727c3dca716e1fc45a8251c1161fc37ada26cc589f28e35425d6f10a544568b316e2ec55c69aaa2ae6ac398d52a64bcdb0bb57c174ab9520244bb25c4597b4ec6992f35e57caa8b75d40de504f71a62dc25cd795f1225543f97627657cbda8e28e4a4d532d4f0bb2aa979811e636cb48b32a256c648cb12e1e6a98b1b16342af8a185b4af97697a522dc64cd30aa9ee4f88b504a38b92c25dcabae62da2aa4f84ecc19630e6214a8b0a157252629b30fe26c59ada36d4f062a9e4585ca8e17255c6d8c910a50cb78ab57c5b8af9432a4414b68b74bc7d09d8bb16e674c5a825f527058cbb5cc3e89f163604c38659ee214604972ee1aaa38658fe282938938ab2e6af8b99161291bd571474ed4d)))))))))))
(br 131
(br 137
(br 101
(k 7 26 0x7b8cf2acab92b0de1fc578c71260ab5042ad0914155c438972f652c19e55893157504d5a7a1569f8424a098a2b5510a10a333d2554c4589f0cf27e57c489672b22b4a0a2e19e5b8b08c18af2fe5ecb189f1466784b0cf3949a8971a63dc3fa6628227e6392b1222dc5693536ca09aa4f48b8b70c24ac9c8570ca2244993f24a19e999612be19ea58e512e28c25ca515a34d470a90cf35425c9315a284578c710e5d8c3)
(br 171
(k 8 25 0x15618327ea9a7a296a08848c754416f2ac959732a2a9aee1564f87bab22dead8a998351c5b42acf72b4224488ae9ee5f84985490e1567b92718e56cb902145f93a354448e54f45c94b2ba1fc2acc557c56c464a6a7a2b49395f0ab1ac3b89130c3dc638bf2b251cd328251cb68a54f46383f13d36cac97d2723dcad9511395bc958479414942857f05e1422786d96f1fc63c6192628e5f97613d2ac4f9412c660c5d892a565ecad8d32bc2ec618a51a62e4ca9831565bd33)
(k 8 23 0x2be31c6d93926a479470be628ab18628c698b931e18a45c4598f23c4fcc708f1dc27e9986f1165b97714718e6d8a394157d730b71b63f828e49cb791e1fc2745596e294a10a14cc1fd7f2ec4cc5689119230c5184992e274938ab18e4f85d8c715b5bcbf0a9a82574938554ab314958a097e2e4a193314d0ea60caf87b18a2fc43a8e34cbd849976494f727a33c1ca54c6aae627a3dc22c8ba8260c1cd670c54fc3585b26613f5ccb72ac2ac399731ec574a313e2b61569299e5ec5d82ec99a5656c8b88b09d28c5b85d99ea385d8932de2de558b72b631c51c5d9ee31e9388baf6282958959673561568495b2c65ec5b9170f751cb7aa6c089985ba8e6995e27e18a52d412aa1bc4f8bb2ee13e5354726a28e9984f98657d51)))
(br 109
(br 149
(k 7 27 0x2aa494ab93d2de57c3e939286604b686f30e414508a530650cf718a58c2ed4b0fe156c089f2be62c4fcafaa22dea38ad0ab2fc5bc5dcd54f44f4b70f732c2ace75042fa848bf1ee4fcb88d50e62ac3796d2c6654c3ac2316a681527b94b28e848ad17e4943dd6316e4bd5305488492e1a56d16e39cc694d2fa6143a8d514a1aa5d8791422827b8ad4a42745d9862be50527)
(br 161
(br 103
(k 4 8 0x14b4b4bb24e20c4b4bf13627c518ad)
(k 8 23 0x4389112e1d4828ab05f8a54a45044093f0ba4e49489495214aad92f15353cc516f2ae5f4aa95926a574a58c9604488aba8e1935cc4396311625c949ee498638bf2f62444d927146618498f72b409a8c252c4b9511ca1ca62ae62945f926126458ad0a330cbb0f72ae618a52c63023f8af8825d86194649c4f4ab08f1ee4f494a1214a4f852a7e4bc2ee7b89498a1094a461ac62525dcab96313ea387b9aa2ad730c71bc274b989e8de1a44f4851092ac3143505d22c9a9521ee1165d95a08f1565d92207ba124f4a90aa31c1c9990f6244568a518664842861a523e94202744d284bb054a829e8528bb4a42a49e9aa5b4a8830c4985f5bc5193f1061bc3e88b0fe3944d89f14a2a4910a09525f85f8a92ac4a4790a50c71aa7b99296821c949612ecae9531562944d8c504e97628c2b9861864789f0a34fc156948fa2523784e8ab13627ca988f0de1f4ae8c32fce7))
(k 8 34 0x2da2da22d6d20a134438b72be5d4618a31421fd5b1556545048528e534c50b9996b18629ce2124a44e4e74f432d2507f0930fe4b8ad916a78a381fab6aca7e2dec08910c905082159517362c9a99d10e564a954ca7a7e09ebd884aba156458a394f2945689f0de49451d633dc5cc7b97625227ea79a71ca5345189fab25b4bb981176968b9824d7311217e8485d8932a45b8c90e50fa282848ad0bb2dc31c6f28414a424932f2564d398a27ea9ab646456d254bc2742c6554ca93d0c549457c7f64c9c94f0a530c54d6d09f6dc4f49734a5653f1732ed57053d351ee2bead8bb2849e85f13e2fc9793f49c4b455c9315b32c9386f33c24a555472b6153495771565bcca96d30e1464fd0917b57451d5129e2a2282a3ae627a96825a849630dc4d8830a668cae8d52a6544739192aa53d2f14725e3e854c45ae6604ab93d31c544a38a516e55ccb1832a632ccf15749d4b)))
(br 105
(br 82
(k 8 23 0x11713c959472ae28ebf86f1392969f85c91718a9786197e286478b715f1225588b92b5b40b953cbb2da52c52d1717e2525b92b12296a8e4a45d8c52ae30ccc97d0f62dcb08ab1220932e48b1364e43c8812743dc4b4a592645cc70ae9420ab6e44b94f0644094b1362ae53d3313a2dd53099b1618b4b4b91175f40e2a1b3227eb08a187e244c78792a620559051c99a9e63cab8a32a2a993f25652c7b8910972ac5d9961764ac4795b2a618c488a111731caf)
(k 8 31 0x4a4bb17699ac24a4ad9420a295850b1e0ec2847d2a65644a4b90d622cb7109544284750de0b72847b0af31c5f89793331445c9587711658ca895330e53c4aca5a7e51c53c53c7f13628c4b98f2864ac378c5604544c713917653cb194713a578bf24c4e53d14b21c4949593314256c5daae2662dc4d492875135284bb28e2fc63a5a14b5cc84833372544409932ba1ec4587f2a63c8414b924450c14f50c53cb9143424a11361ac2ecab0fa478a1ac65645b84792629e8b84e5734fc2852b0de1465f89489a97296851cc195507e564b08c52ae24c9fa9e1e44886f2fa54c2ec8b25626c8b8a31569998615616e9485085f2662bcc5122658b69333022ec8492513f4acf7))
(br 101
(br 153
(k 8 22 0x549731125b8418cf2bc5d8913161951cc738a3324569a913e0d233c7394b15aa38548ca10a104d519e20a521b4428c52a42bc569751761a4890b71542bc7d12925c5185193e24454c73992c0819e549291a410cc50fa2547b8e50aa152488a31252b4811732c228cbe94a45c558ae867aa628c1ac790fe22cb9862839ac2408a99222a62bcd517115d2ce6789b2e65349f9ee15e2a628cc551c2ac7b94a306a88378ab1025684fc8f86b3665eca589f34e558a30fe51c4592e26a5cc6292d1ce55ca3859394294bb56439c6798623e0ab47c62aa62a62b8a129e1fc31445c8f9525b8629ca27c1542248133c5182ac951ca738578a996118a5cc7395219e5b9510ab24424cd50af25cc91831ce5d8679862a610a394928c35f45d95a0e72a62254d4a509)
(k 7 30 0x42455aa645c458ad16e5844252b1aa9e8848c554454d571092ec28ccf302a592d29e2c6ac8af0ab11654c5b8af2ba2ed3911717d117564c98d52ae534b18b70fe8f8b8a9e16ea898f13d57c57a7e18e3028b8af31e54cae9572c6ad8f71834a44fc378af0fe4b4ce89f05da567398b12b56c639572b253c8b8cf50417639d292963dc3789f25a564bc95d29e45d7326a2a212620d631ca296518971ee2bca792951c314c3))
(br 167
(k 8 25 0x19e30caa8b72c2644655832ecc38b8a3212e978e2a526aca58a398334623ca58948c32dc9793f0c35ec3789f192b9816313cc32ecc18279765dc939862ee638d50fe4fcc788728451d1709b3243149f1522666792f2be52d430a599e534b8861ae6ad8458bd86798f2525d8a950c64861ab652c9faae25e30c3b96f28e63c9f89f22e31caf857cbb1223943789728e24cad8af1525ec5b91652d1f02e4af11613c508999862dc5283f10e16e50c3a95f14a21cd198f0ee24c254cf2745c54b0a54bc5cca598b47c8b97627c4793f0a526ce7073a6631d53)
(br 139
(k 8 24 0x9f18e2fc6295f28e04f47cae96935e23cc797b28e2fcaf8e722c2b22785b857ab215a3a89694a2e451ca12ba0fe20d631021166182452d18651c8c9432c2498488558bca96ac9633365fcd7850aaa2969c93d47c2bccab06ac95d2ce2bab7955272534b082084f33c2acaf0a5159274b08d61722e83f14109e61862a5273a662f6b688fb1e31cbb0ad91f2753f016c6a8ada529698727e27c7284995e564d586f4ccb68ab26c09f916998bf27553039a665ecc18912b619c9c95534a574b787b2a651d73)
(br 174
(k 7 22 0x2a2979832ce22cc08c1ac651cbb0af33c4f9ab099a3e5bc2ed572e660cb68c1a4e1fc4489f25ea1822c61a662fc4f85499e266ab85c95e0a69788f39c39c619412ae6ac4fa5215e22c4896f11e33c9786792f19c2bd572ec68c5798311e5bc978cf36e199910f21acd5a6627c9311f31c2ec499361464cc4baa619ea58f7)
(br 97
(br 149
(k 7 23 0x2ae39cbb23e27294abe27a47c8b0a50fc47c9708142455d5325a51c928b18c91cea085bb0e12e13a51a7e14d2ec9f89724a504a989e1760bea3af609d1768f8e715a2944d92928251c4ba6612e3785b45197527a2b452a3e2ec9f9732de23e8294149c28e4b8c09ce2665d86f2ee4989385591628c24e8f90925c3b84ea5a2849f17715325c9397e09d534aa93909d54ca08bba6613a4f8af8de2ac91)
(k 8 24 0x968e718a24ca988b0f26786f08b1460b64a8488b920ca986b0f224c9d08f28456d7308f25c55ca68beaa64e45649a9552a6272518b70ba1cc8b15325cc1a3e0ab33c9b0ad89b54ca0a4e12228c4589737666caa96328e2eebd8a11364f8c196f12609d5ed592c626cada7e0c70c451856ca317e9c8428ea27e93863ade306338458c717428ccf1911424fc9b04e8c522c488b91424f89395f1cc13a458a12de49c5193325c28454c54c8b2e24a49a97733e5bcaa95113355d1f2be19c274509571224d53f06731c2752d0cda3e4b95625a55ccd8a3ae62fc4b93d5ec27e5189716326c499ce6dcc796113a28c812ce13c4797d2f611c5dd4726a2f6ac823ca11746784e9aa23e5282f9050da59cc788510e13c6787311e10aa68c7ab219166d3512611f11d4710911f18c498cf1022e97204f5bc2b85591e26a738932444a42051f11e49cc709a916245392ed43))
(br 99
(k 0 0 0x0)
(br 147
(k 4 11 0xcf15e3254128626c5f53324a55c9ea5627c4cd1f)
(br 93
(k 8 26 0x4a5092da2445c943147354286354b9a12978b094a1aa4593929a16f424c094b17e1fcb49471474f4a88bea522a24a49299d3024f4a387f18451c8b1632b621c9494d2a22a2a39eea095709ea82544a397b2ae738d196125228e2993d29a554e70774b56312e2acab94b2b65ccbf897a3e23c578ac89112e2845799935ebd8cd99512e2acdb9352f613a73a4a1aa1aa2755915a2844b9972fe1265c88f15647c8b07396e24c4785ece733ca197f0cf55ca597360c26a6789c93d494c19712b225a52c8b0771169488fa9a15666d7f0771424f45b8e750429623c6159c2b4af0af1ceb98b39252865cd2f1731162ae3b9cb2f6494a5840a7a2f62aec5ac229aee19e2bca894d27a5044b9732aa58433cd53022f6a384f1162845cca096e19eb38b98ab126c18408408ab274126a397222c508a68ea2dc5554104e99e2a4b8ace7383554d4a50911f28e39c9295529625c2dd094ad33)
(k 7 20 0x5cc7315e2fc5095e64aa616cf70af16e5189f504a1823e97a12604bba965ec0b94a56d2a250c4b8f74fcbb96f1535549e99f31659cb6a8250c4f91f27ec3847c9755c2aa366abaa627d3317728627c4cc4fa824fc8b1414b455c2dd1f27e13a96abe2ae504c598f15f4f49f92d1ee9289289992647ce7))))))))))))
(br 137
(br 143
(br 139
(br 99
(k 7 20 0xaf18a5cc2d8ac9421ccab15e0465484095a12664ada1d42ac9d14320c08cc31660234f47f08108508d9913b27a5d81569fada50d6306115d19662873186214208a91722cc32d830fe56c5d872276096a5844b0e51c418559861fc32ca19761562b5632e627814aa5a7a27a448850a55f44384f4a927c0a655ae627a224b90b31566485d95a10a6a8ca12654cad8c9156354bf)
(br 93
(k 7 23 0x7352d711125dcaf9db35e2be3d85cb26296d38bea9a5b42faa6b3227ab48294b95ec4f4a68a59332ad6f0bea6627a5c925554658af97d2b258cbf94d1b35bd530af97515e5553d29a5b82444ea7a6a85c872ade9d8ae969332554be8af196a38564ab16e574bb9470ce19e2ac5b4895f45bd6908939539)
(k 8 29 0xab33ca99632e62e4224b7116354a395e1942254b1a90810de9e9851725cc22c6716e628c28cf2b42a4bf0ee1394fcf310e03898a2bd8b19e16cbd90614a31461062819887194578d514a0e43587989e30aa18b695a12a494528a92fc2b4912ac2be57b3633cbd8b92742bc5b8d52da5a4ae9552a62a45f899a7e51d5b17d1166444385d13e324528d52a632cc396f17e2bcb308b0bf2bc628ea1663f8564ad2e657c799532b65bc2998616d2aa5ec5cab25d49294d18b4f4bb94714b54c2dc733066646595b022d532dcc594310a19c5c9832b615ebe845b323cc65a7e2b6b784893d08b2a42dcaf196998274911422a45c96f1fc9316f0ab32ca1845a7e9d8a18c313732c398cf0fe19ce51390b71663cc2ccc322c4dd6f0e532c56ccf0c31fc7b)))
(br 132
(k 8 27 0x15f58c22d3f2861467b8be93a5bca68a69861569389fab627ebd8614cf2aaa58bb24a0a15f45fcab98313e50c498c936a6443a8ad2f2296928e518a4e8d51a32f64fca5ae6089274518bb2a22846a96e2ee9ba6604e8932aca116e33d3d0aa97633c728d529656cb90b6aee2e4535832be50c9295d5c46381964984e8a120452ccf0c54dc2ec429a524a314ae96e2a53d16f19566c3e8c327e2a45685a24a66d430a1324b883365bd3d5fc498772ea4dcc083a95a5c492aaa0ad555690624a1a7a5a4bcb2a5d55113d2c655cb79c532e52c9b989302342b6865286324449712d22e97258c518f72ae31c4b8c91521942ec458cf1d44e9972a25c47295d2b61ca224b8a96604b4a9a49c4949fab22e65d472afa1566aaa62f229a574a59694f4ce95513d2b2534aaa7e176638b195515e31d3714b3542ed430ad56d47)
(br 146
(k 8 31 0x13b038a8601a471302be8a550c1488108a1d455c619b12ea49c5b95314a674ca8b2316d496f275591850ca3b813ebe94b27631ca9ab217465a8e30a51c6109d8eac68296be8c3196725593322dcc68acade99869c5f45ca865ec9985faa61d450d8b2deac8a12d2bc93f0bf05d8c91525fad232cc497f27662c5a4ad056abec08bc9811222f6cb8a18f62d2309835f41eebc9811965fcc58811424ec56aba27ed482a54361427d471852f254d5906114a1d47b8af09a615a113b15632cc74d41c4c507b8f67143dd6f176af87338673c6597533e6ac5b97f1db50cc9953574ca84f8f72442e45baf660c9393327e1ca61d4b15d122654b88c933624cc894b38a61cc7ac62be3255714b31c08b57c578b71e65c4c1af2a39994f41e64ec9d2c67249f95716e324c88a1296316a38cea6a296da95d17d6845c49d98e3149ea721721847b8bb29651cab93915a1e4428a131a174be88118e04b956569531d555)
(br 97
(k 8 29 0x5d90228c3f89726a9e97337a244ac8a594d2666f4ab92633cb90c71e428cc90a51f414a408a627a628950a51222965c8831766a8204a31221432e4bb2844fc284bb2dc4f46a8cf4e44ec9997d2aa56caf96617622c22c2398a4e4ac956199354638bb0ba394bc89161431c9f8062418a30f22945b86b166c88239729e94703a14b5cc6a9b12b633d39071564645332fa4e81f4728a62445c97d13b31c678770f21fc458a127c2ac28cb90b714a12e5c89f2de3cc5584987f28c9d2fc3243c85187f27c2687518734e639532b43549989eaa6394cb)
(br 153
(k 7 25 0x1a957c568b73362b4ab27e22cab8c288b2e26049f99b56cce99718513f2ea674aeaee13a9c8616a4565795f49e85d848ab6574549855545cc2ad5f3541aa5d84b0c6dd8afaf609757c6789d60c19e558d527c2ac27a6ab0665856cab5bc2dca6a960c9172be8bb62c5744f45742e464b164895b0a3354628b78ceb98baabe2de574ad8bb16627829b262be658bd8de71419d8319e9d8298aa96e57d37)
(k 8 26 0x2a2a58f75fc9d97b13b61c5cd7513b64ca18a98a9a7627c65abe1431ecc4afa2a6ab89da9a18b2ad2715527a4d4f31272a24f44094d09328ca596d18a5b8638bea8e9c855d532be2a45796d1b527a628a9aaa18ac282865295f4eccb0ab2cc314bf13b51cbb85c93b3cc52c57caf2dd370c50429469d99d2864e4da8b9a6a554a381465284130655ca387b18e6444298ac28710c51e454ccb8b6a765484dc29a2bd854ec892aa4d4a99962cc31ca39571dc4f94664c5795731a5543f86f2e24e45994d12e21c5487112651cbf0bf12628c659e60894d4429221e618eb994215e196bd89ba9656c9c94d2dc7d06515e1dc5f8d79832e428c910ea6a8cf))))))
(br 123
(br 132
(k 8 25 0x14d0d5214c497f302684ac95d1375f432d4d12b354a895606f57ca6aea2e6b88b7a86a9933029aafb1a64cd392b26e54499ae62cccb8bf0378932ad3d5042745593e1aa30a554928b32564cca696f2acadaae0cdabe494a894129a24ced8b33966acab1764ac87027e65abe5fd7332e2b4c28afac24942ad3308950c4dd2b60c0932ae605532825592b5dc354a69430f6574bc93d24a314af95b08f2bc4f9571a6a38b48114628d52acbe8871662bc314c91222b49299615e2d82b4af1ec27a55a4e1965d8c7ab65dc2e54733c2b4b089d17656c939472865dcb995714721d9d)
(br 146
(k 7 30 0x33d352864fc7992b2ee55c2945d96f2949995b12eaf8b095b4d45188f0bb24c7984e99e14ac682b56f6842ad8731e156578790ab2449fa761766986796627c564bf13b31457cad88f0de13cc18912ae314ac84895e6045f8acac22ae9592709d4fc999992325f4aa9722de3cc28c5799e32c628bf0af24c2751913b23c2e55509f14a508418811a632d5751c0a92953b13b27c50852afa6549f95531c3cc678cb13d4ed41)
(br 153
(k 7 18 0x12b24c27d3b2b62c2559352824645845649d89fa8255abe2562e49db5613b3159d064926ab89d8de1612ac4ec278c54fccb0931562e43099b2ee6757d0509569b82ad5f19d60c3099b2ee2e4ad93b33c2e43787728e698b3)
(br 160
(br 154
(k 4 13 0x13d54cb1b1e4dcaa85fafe6743093f3061f4a195b)
(br 55
(k 7 21 0x1525d830249c9daa6af8bb2b64ac499562aa678d32fa3bc294c70fe27c24cbf07316933a4ec798a92ac4f85499e51c2145293a1966395e23c9e9572aca187f1de33ccb9a915729a1f445a321564e8a9a562569397713b31c32d4713e14a698bf3142ec19455d9d54ccb9470910af2a4418649167987f2ee2044f48711e27c7789b98124e574bf13d0712bccf14731cd5)
(k 8 22 0x2760552fc0a128d535cc3153b232558d316613b1aa5597b3325545d8930ab1592ecbd8ab9394ec47847aee21c9f9270fea989d9a615e5991627626e54c9f8cd97e5597517614cc72e6b9aa657cbc84f27e65c7d2ea1744085f18e176438932fa1fccb02995609ea6e9d94624c958bf1665f49f0599371aa6489d13e2fc4a9e612634232427647b1e2a6af92b2ac5d84f53b2565f43d8be0ab324f31661fc7785745452b24c5d95b2fc24c558779766ccbe8c91665fc3f8bf31c610871522ec628b98873026a8af9192944fa8e18a354cf)))
(k 8 24 0x5796f10a5543aaa64d4a897717226eab94d13e5ec6994318f2862a2c498d143326d095929a24c60c852ae14a3153917365c314750753cc34d354ec24c2e4afa76a38b98af17e2cca194d28e3cd5b0791726a84ed611962e49b8a9ae6508578a11ec142a99471e69382724d45089aabe20455c8f2ac43aa627c4dc43a8e2aead8a9af61de156628751462b4a3828cb9142584b48bb0ef23ca515e15e2b49f26a1de28c4798e2e62e4934ec0af35469abe5f4518ad0e65846394d11e67cbf8b315224ccb0afaa651ca6a4e12613e4b8ab0ea28c599e6458cf)))))
(br 103
(br 101
(k 7 28 0x2bc5842248c9529f8e50892b4ab0c92c25b4af31215648865102574a59a11520b42e8c515d5e5592764d5370ce92e0fe9b91e282308558848fea98574a9102184d50812665d84fd3b35654cc799726a684bc9460ad1ca9f9172761612e24ed8f494a08951863543789d9764cc4ba7a2b22b45b98113d28c488729760de5789ba2e10261a8e1462443c8851092244d49512e534ca86498a2ed51)
(k 8 21 0x4cca89432961563b88512613b5bd250de1222bd8f2f2424a986d847a4ab784ea72176b0a7669ccc85c8c363c4cd090db5f4ad85dac613336d2712554c27c849aaa38998c315b27658c36d3351d9d051848a4a60d3b0ab4246d9334fc17d6049d12e15cbd95f1aa2ac8491913f2b69d8b3a4e2fc49d3d5045bc156999592a651d810fe5449f8612969b89b9273562556f27a504af28e2b6b197b0b74ccbf99328623c6184cd7d2821d42bcd50ab2542dd910ad5a42ac5794324c54d5517e5d8a39ab52c4f53f0bb1fd17))
(br 98
(br 95
(k 6 19 0x1088915e33a3c93724c6e53d1bc648db0ce2dc2d89f2e215e8b849a8e16424c79186354310b7926388a092510e2dcaf95918645ca509a18423ca9)
(br 101
(k 8 29 0x8b0a993d52ca90de5bc338931121c43c94a1169f8929b6604aa94d08b5642a47d31c1f4850b7a4a1f4b988929a4b8731251fc728494a919219ca30c709f139295171462543f92512e23c3995e15e4fc448a13024dca69950af91667c4b95326e19c9f8a315e2962a5792943ea82087354639760af55c9f8508bb354b705b1a627ca194129a5544a9691b658caf95730649431c69881284ab0ab12a214438930ba2ae6d87f14127c5d85d96e1e50906aa7a3068493929a9589f98609f22c9b8930c225c728d313b28c2bcbb0d512c3988b9560a327a6a84b0972ad5f045abe2eca3861096194398931025b86a98630e51c4ec8b0fe6645b9b699823cc70fe24c728c31462ec5b8af2de266a68950a50a23c84dc5586231cb79590a22a61690922551)
(br 157
(k 8 17 0x1730c713eae8a8a8254ca32a229a4298115d51c2bd5f2242b6ae9aa2e65759d16d16950c5313930c50cb7a322de2de9fa56256505250c72de2bcab95f17f5b5370c72de30cca8d526e2e4ce9250a6508478324852bc6d89714622c6189f1692eab489728221525296624c29372da2eaaeaae14a5bcc395b15e28d5f0929722eaae93713745d47049ade45ca09de0b92942945b0de1de409a69e82ee9eaae45cac88bae62de6d857abe28c5653f15151c4e56715f49533)
(br 87
(k 8 21 0xd55045355b2a222456d8b1725bc225590fe0624e4ad93d18e1268493751cce84fcab2822de4992b32e6749b939045926c296d0a095631cd296f2725c53d1a6c18a3a322be4cd5d07516f4ac559571425e44ac22d4760c8c855aba256d589c96e5ec6993e12631d2508b16e5595d55c9c87f32e63c4255b1512ec5a5191571bc4f5251574acce92708f1764e54714726e518b78a393d24c5199d2b649c7b1471472dd8154c2a62e6ad93728e1ac6054131e60dd10b727a5d89f0bb1ec2dc6a8fe0fe8c824c5da7a564c09376dc4659d1a734d17)
(k 8 24 0x2b6a38db1561b6458548e63946192b0f62dc4fc18d4728c28c1f95b11e2966398f1b61ec95aa608f51cbb0ef22e26e638de0932b65bc6a91918e54c2153d2ac2ac950f251c51c54c51cdb24c6e53d09e9564e42e98b12e51d3305a548424851925c8ad93d08490aa995f1d431c504ab10e5284e8ab1ec2ec528ab30c2b251c4b8c7192164729511126d8c314a2e49f09f90a4cc5d87f13e2245c8a52dc69aae29a28e28eb998f2ba04f51d6f18e50c9c829a824dd5514709f2124ccb916e2829b83f8aba126d8ababa172b8a7a28230ca39372d24e4ae98154c33972ab8b7116354319632669e8a08fe59c505691735bc4fd710892824f5552ba28e505815e44cc3f86185d0fe458d31762dd17199256504aa98149436c4f94127e63c9b863a2e2e65b87f032b68a996f1414248b8c711724e2da409572561fd3d1172de28c5b9532be1fc411aaad859cc714711728e63ae622e9992b29428295947674a1)))))
(br 93
(br 163
(k 8 20 0x4e84e90e45c4793b04eb0a23caf24d6121cae85122e504849521d4604618a58a914a4991767c34e3a8ab95221c8baa615e1aa4249d1341c49e95a22e274c72a2152408c08478ef2de4245792b06927456b4e24436d391ca0ba5294218e3bc3f95715e2fc519590d26144ec508af1b64e84894109a185392a22045b8ad0c42745087b0ca204ae84b8ea11e4986f27613b274a50be94a8b94113b31c2fd5315721c890c31422de5288937a14a5ccc08c72ae2b447885146554a69de24a1f87f0472fc45caf2e46145484ecd5204b78b7a2e1462a48f0b72b45bd2515131ccb)
(br 153
(k 8 27 0x2c26d9592deab8b90ae30c378ac84e9562a4db13b17c959831662fa5087f186276c886d95e29a2eaae12a2b2ab9252aa5b86454d17230c2e95b2f6294aa93d27666573282af85bcab2fa69c61ace1b630c2bcb74d44f4a1b361424ec55c6f448a7649cdb0851b62b85093b0fc55c7306d942be8af0a115f2bc52d5933a15ecd96e26ac589d972504ef0ef14a1bc5643f0ae2dc931412fa2c25ba2e2e62c613d23cdb1864ad5722e6a89d8b993b28234c95aae4d45b8b08d517252c50895b7266cad8b0a765ed5f13b2e6ce9675dc2dc57d830e615c4984b0fe544cb)
(br 179
(k 4 9 0x1252ae3bc5053b1573549a97915f49c848cb)
(br 101
(k 4 8 0x494d345cb783a35469a762ae499354f4848c7)
(k 8 31 0x5449e85b53b2f2554ad89e9a91de2dc3bc2855f294ac9ad33a604a697d2b652d5f13a1cc4787516e30c558d52d2534b997133a6a4aa97d2b2caa821532322153d3565c4aa8732f22a6a095929a5f55d55c0a114aca94b1222b6ab85d4ecaa959332394a987f5bc16d55c9e9413066195b4ac848b78bd82955f54c2e89e98e1865c87795627ab785b8e65c4beaae554ce9812b292824c5a56f2965653b45c55ca094b2fa2945b9532b245d3904ed3d5bccf9992f250469963302545350c30504d52de2826d95d4f557212674a995930245d2715311614a5444a9264ac548d52de49cad98126a5f8294354ab4f47786715b4ec478479251aa3d8b90ba5bcbe8458b912a15c398d52c64989396e05f98f2ba67c339851aaab8ef16e9e8512fa5c4b7af2554ac89d8a52be2dc939412c68b8a08ada4e9c84ecb7abe9587795354428293a1214124a5ed5f1b6534ce981126544b793b4d4af)))))
(br 153
(br 78
(br 157
(k 6 13 0x13e1462825788e184519562e45ec6f3244d455d3d16f28cc30b78b93249e96122423d1714d4e427c9c98738a12ec189115e0a66a94136c15aab93922e28cb30b311930cd3)
(k 8 28 0x302504c98d50ae204a389f29625c1412849b8e6224a38c3122288568ea1dc2d8830c328c186be87512e65493109144618950ee66ca58a314724c55c509025b8398d21d44893f1065bc4ba9a2be2b4b89371aa1d45089722c654a68d52a417130d736741ac4d47315222c4f85b2de4dca58971061d42dca30b41cc2f8af0de494a195127a1429a89fa8262c57d370733544b9392de27c499560a12b45b82b24293d2eaab9561563b84f89a8a249854a8e1572ac9709b9b624c750a3942518ab88913e28c2ac772942ae5cca089fa6a6d8c2a8e20c958b71d128caf0ab0db60d253241aab983592622c4f84f9860fea5a2e15b27e2949b9592dc579a60db57c07f1549296e424a13566744f96f2b214a3c89115e34c498579de28c2853533645cb311726a294b9))
(k 7 23 0x5b8a39462828bae61fc5dd572de2a22e53b0c90a3972544a59390ce17c5693728c910ad36c598aa94111760d4723c929924283f15b4e44f49daae28e519351475e42b46a8ea10ace9512ba06745c730fe3065b845966578b08a31de674329392964dca19571b62ac1f8731664b8144c92ba61cb78670de23c45c7307e2ac4b87f1665441bcad32c27c5bd3b1b62cce51832ba2149c98112e0fc8b9411de55cc3))
(k 8 26 0x56cb78c745ca58973065dc3d89f96e14d24c9c94615e9b96311757c6984a88b9aa2e49c8e528445da125649d7324a2e64dcad94b50429ab99b614126eb99254d41869f9de2822722a4b7a2e1b692844a12a38534db17517eaf8ba9866147285ba4a2e42bebca6e4e4b084946b0fe6ac728d529a2e44589314152cb687298642553092b2a21293ade28249c578a51275d4f303f916424ba9691a69595b0a50ea354c28b9296142618d30a24e47994d51d5712b025c9f10a5bd572969296d175504489b10a5aaec38929472bc3253709f2f68b89294628e6988b96f2253b)))))))
(br 139
(br 121
(k 8 25 0x9f82e56d12663cb0a9650cae9472c649cb795b09385ca8e54c56d2d4f4af13914a214ae95930258cb795b4dcaa8a90b193a5dc9389115e5d46a8a9a7a52c9797d272534aeaee58cac9912ce584aa8a932428e9694b464a18b94cc2b64e85395e9289e8459565549b89f1120e65c8b314e172578bf39c324488ad14a24c5c84fcab172494c59521124f84997e2049b8d50bf0d54e4c09932de20c15a27a662e49d0c913a3a8648a929c5d4458c91ac3241acb727e3f8b313327a6187b47c23e54ca914e2669b92515934c3094b1aa6580f26993f2945683087328458d331aa39c5bcaf0af32c2de57ab62662bcbb9521aa2dc568b92ba2951f0b749d29)
(br 105
(k 8 26 0x139052a7627a5093f0da2543f89d31429427aa1a72574a71662fc4ec338ef0fe2fcbb13f4ecaf8ef0fe2cc2ec9e9422e891102274b195d2f2bf89c8bb1a414a3bd3b1c44f4770b696929a554b19592a65da5a27655854d3d27e29c5c8530e65792f13d03794a29ea389b31c1e53f13d5e43685295e27e4989512214a51ca58934dc59853d3d2ec3999613b04f314618b317e2bc488712943145cd3d4e427a6287f25a2cd4b2c65f4398ab27c52c4f4969765b82954b1430b9a9ea58bf27e286bb8bb4f427d870bf1a4ce852b022e6778615375f416161462cef64c4d8b732a5745d9875b414b5f57358c16e2743f8bb4f4771531372952d0b728612a659ca15657a5215f1de564a527e4bcce95505327c5b85b95e1166189b9362ba52d190ee2ba4e4a59962ec2852d1774f459c565614ed33)
(br 101
(br 153
(k 7 24 0x23c33cad14a3244f91f5644195e184598b727a14a4082a48131461854885322212b9939141574ab13f15e23e55a762c24dc9305d14e5349e86916e2cc528ca1522bc911612b223cbe95513d424579760e51862ed5950c2bcba8cf15a15a728951970a91ce15a5585d09a9b95d56447c5b97626e26e84b021ca4f45d90210a8c8c3085324730bb23e15e5053728e50cd08732326a929)
(br 165
(k 8 30 0x4b49493960cae9ab32a59caf81425d8a567c67aa63123389f0a55bc2a68491e116598c32e62da4252d2769e89eaaa1ca4254315308147c852fa17633d61153116928a396128647d8713d2825cc9d94f23e50c4fa320812ecd50cf043a3e5d8c30f23944f86711e488ab0932861cc6a84999e27c9494f0da2dd3702942094f2b249a3e51c4d8830be4b44f88f03288f61c22c9f2b253c5d98a1cc47cad18f4a46a98e18e2ac678d78aa947276c1818863942b69253142a5291ca2b431c730c750433c9116e30d3f)
(k 8 29 0x1832ec6a8c708b57c7294a58431c8f12a26c498e708727d430af98a9f847cb0a764f55b11f32430e57d1f2b45b8c31660e51bc4993f30e27c8f8d5186b78354bb15a6785d88f2bc0868f9db0d65ecb789eb2630c5989113f33cab1872725eca795b2de30c50d5316e5657311f08f13e18a5bc96a762b4578b30d6638cf0a657d3708c93731c6797b11f15f4dc4f8d50de39c558cf2762cd431862bca7031441ab2276152378832b64998e354d58c916e33cbd89117618e57953186a38be84594a948354618ab5ecdb8ac98e32473)))
(br 155
(k 4 7 0x931728f93d1fc4f8cf16f39c968af)
(br 97
(br 153
(k 8 22 0x9d93d2ec489de59c9f85da860a73947f16727ad589ea720e72ecba94d0ba4e44db0227c2ce9ea5a1de4ec96b3a1cebb9274f4a995d2c651cac847a326044f99d136bc82753d56c0d6af8339de5bc9f8a70b6b984782fac09766746489f27ea194215f4f464877a326449493f13e1f89696e2963945b8ac92d2ea534c99532751f16f0b91ce1049495b2ba5342b4bb0934f42e8be942a183c87e0ce648a58e723c47cd506715b64d2d1270a747cb71cc47c47c7392d4f555)
(br 91
(k 0 0 0x0)
(br 159
(k 6 18 0x2da458feb6a96272648c1a325ec5389b50c968a108b2fa58525045972bc95b18b0b952c35959043a864e9530fe56caf94125a63850c8b10a33cad8d514e4896f28e0c74ec8f)
(k 8 26 0x11e29a27d2704193e64c5583f31cc3a7a58c298cf13d049942354408b92b24783f14f19c5bccf08f49c3bca39161726296316356cbb14f47c23eb79ca04d51c4091923e56cc384ea4e154274c715358c0ae4e8f21592741dd631264889b13d093296564ef19c2744785d0f2678294a395b14e58d1f0ba728f61de5f4b694f4a4c1845ae25dca995f2b68f8d0b6e6744649e9ce13d47d870f21024f4ada4e045a7a23e9488152cd089b3362ac53ae609e94a93a761ca29c6791f17411f58cbb27219c3c9531caac88f93d3243bc49c9d94a17c4f95333e31e678731922fc52c930cf5e4c09592fa58d7b16114208313cbb51c2e69e892863d6d2ea51c84a7a10a9d84e9aa306be9533328f8528931769495b13b23c53d2711f11f2aca731d4313d15a1664e89518727c22c9114e3142ed470bb39458cc389d11e54cd594724cb084ea3230ece8a792930e5858119e3a6ad8bf13649c7f))))
(br 159
(k 0 0 0x0)
(br 148
(k 1 0 0x127)
(br 163
(k 5 14 0xcf26631cb78b791f58c5088f93352c8495f16e11e9688c93d23e57caf14b24ca98bf)
(br 93
(k 8 23 0xaf8b0a8633d195f4358ad2ba5349c8a10b94f439d6f12f54c1026786f15a5597f11e2ce5b873a963543542dd4129660452d5930a5352d17528658d5b0ef554314564378c5614614930ea174614a50beab28c8328499026bcaf99b2fecb8ac9632dc2bacb849aaaa98678a72e22a4af823126244328b916e274ad0ab2b29c8c29aa2be574c595516e9ea3e928b313a66ca58832f668cb19a715916f6cc33c8c90529aa9a3e2a6a18739a1286c18a10c2ab6504c195331447cb7b1e20a39d611674cc63c21d532c21ca5844a8a933c238c797f0f6644738b35bca7a7a10215e678ba15627ab092f09d2cc13a9792623e1669e9612ba5c8a591958c24eada8615947c5785687b2e2584aea7a23eb194b28615947d2f2b649d5329447c47cab32e26cc19432c214a9e92713d1bc24d4f11e6384f4a50a547c968af3553b)
(k 6 16 0xc195e2753d1364bc29d190ad94ecc94109d09d2e4650d513aba85c9221923a89789c96e2949509e9725844d88f9aaaa84f8d5102bf8b08b91aaa186784893a1acab))))))))))
(br 130
(br 123
(br 149
(k 8 27 0x5095528e22c1b651a7629cab94312618a5c8d313b3cc5857d1635c42dea0a5e2cc10262aa62ae505290af0929024a45794a58c2b4b3126274488949724bd4f0af2826a8b792929e47ca397e1731262ccb394319625ca392906f156174428a31a6a98bf181494b4a82584294b91aa5d825c4dc299630e66d8b31722fd4f32464cce8a71bca189d504518ad1665843f8ef2ce32454d4f1724dc36c57a8e55c5f91f27e27c2ed2f1a68483554130a1aa538648821228c848b1a28238879153224504690c55845056d0f313e2acb928e5f54d)
(k 8 27 0x2a25043d8ef1162ecad8938b09590ab2c2b789328231c2ac6395a929291aa324c3a76276698a1a1224e9f8adaae15ea7897aa6554658494a79414ec2bcc52be18a458d509329c569470af28c3987f1530a78f615ccb2e631d532bc54c610c729c2bcd50c756c2829d93a2a6488a98c091661cbf92714a28c28d3b1225683d94f28226c31c3e9425e46a89d122b18b1a4a2c654c18d3b3142b45193f50cdb06d996598628c72f229c9f25e0cb53c4e8a313e26c92865ab62cc8489533c5f8b90b3b0e54caa9632a25e4558851615744ed7327e2543f89b0ad32c598498c9274565570a72445f94119e79a6e05394a24c488af1421a95748913a0fa54cab24a1126484995a25e3ba762fc276ae92925e3542ba5ca6e2764e853a9a15aa19251252fcf30929962baad96610650c64a9e17229cab99b2aa5a4a88af1665c49498f2be3549a97718e4bc2e55b17653d791250bf5749f27e4251f))
(br 101
(k 4 13 0x1025d8d31aa2bc678ad19256c34d2918a36c6394f)
(br 119
(br 99
(k 5 18 0xc349c9296327e5dc979672f25049496128e56caa873272276a7937)
(br 143
(k 7 22 0x4e85095a5d93f2aa4642752b0d3ab6214af8bb28cc325e51cbd861a4a09130c5c87928e56c4294d27e22d3b0519e6598af82b4ac94d2b661a864642ed2b25e544a393b112b18a192525c2b4959292762ecbd88912ea583397b32e2cc1125dade61ca587f12e55c4f8730ee464be8d51e6ae89d89594e494628bb2bc51c5649a95524a25c598a32da575431aa14c8c95115ebc8a18b4a52534a392f4242e537)
(k 8 29 0x34c4ac619763395714e5649a97f2ba22ca78b730e4987912225eaa869a7e1fc598126615614acb4897ada256a785b52b1764fd3b2824d4aea525e427c529772961dca793b11e354648832c6a389286d8a3a76156ad94b0ee5d89b0db53c8c8ad86d9769586199214f4a4b315b4bd2709586da8e50458d3b2ec558b329e4fc4b90a1390b6a52296a0884a8e1fca11391144bcb7ac614d2b0c51f44583f90a1762126d95929c598959a65e4ae91924e494a311914e24c6194f2f25bc598a092929e2cc538939864fd4314f25caa894a5e738a085da8e29cae94f1925e4598d32c657850d3b54415e24c699725b4ac9352764949c96315652ca08b727e544598959867982b6584ab24a3cd2b2a29b86d84649d3cccf)))
(k 8 34 0x14612e424af92714e494378a52b24ec338a31024d49d1128f89b26e4bca382749c8d52722dd872bcb39552ae5743fa8e24a979952f254c55893a6e58ca593f2b630c2e41aa24cb951ca695514d2aca99430ab2dc2b53f17b56c5bd2b06494eab8bc8fe13b18b2b49d142156298411574ac3b9868f8a98932aa534b39370c358c9c9430fe56ca596607f15529a51c94849aba51a3e50c4b89b2564e4bf147504146538ab97214e578731362ac9c893a5254cb195b27e52c5f91212615e5395b2865e46193f28252d513cc0af3252717e6d85b9292ea5b4b0955272574a088f13e29c528891025e49b92f136544559473144ec30d2931e54c30d6f1595fc4d8890fe464b095508fa56194b089b1022254330629c30d5117e2bcb3957272276a394125e5e48482052536cbb04fcbda3e574a092517b4bc49c9b1b624aa59e6146558939ca2eccf18e12f2e4d3))))
(br 140
(br 123
(br 121
(k 7 23 0x3794aa989d47cab89b25612ec2849a8e14a4acb789328e5786488fa66978324851f42ee2bcc0a66968579960ab564684a52da5a4b09522ba15e5296619692845865a4a49ccf054a6e266a996d0fa28c4e97725e49d7906355d214b095319ea68558a9992215410b934c4acbf)
(k 8 32 0x19eac8a72864f4a39b65684995e5044dcc91372a64787502bcdb1962a553122505750db10a4953f03a95f0812ccab86f4dca509696132a5745396d4dcb99772c6504b88af26c0e6af98e29e286658f60db2b487060d3736c9f29a25a4cc4b89115e33cb79ab31e55c4cd534bc5f825c4399628c3188311616c53cc71361d4564ba93d27e28c4399e2143e87b14e2fca689f25e2bcc51572745c8bd87718a10e658bf34c504b196f2ce5e4638a72ae2fcc589bab22a626ec198f2de5fcc59961b667867966282978aca4a2ba4bcb793f0ee4b56d29a5582b24fc579562744f87529e998bb9161eca6a3e18e1b6a99760af0c553cb38a317e47c9baa655cb49611414bc36d4d0ab22c2eea991f4cc4bc9f30a4944cd2d0a551d2b1371534cc9f93d28e64c3388f25e50d27))
(br 121
(br 143
(k 7 20 0x13a2e44287d2da4f4ae94e22cca8891222b45593734a54c215851371aa54c658af2942b26145690a57ca189d0d54f45652d2e22a250c4eaea0af5453b13b33c286648ea2ba564bc8cf4bc95a6609d28c3f9a52ae604c584e92e2ac274912ba2b46484e97232cc3)
(k 8 29 0x286678a683a95313b5d4a199e52cb9867aae60c1d492a7a156ca8b749c4955d0bf5e419e9da6e13a3f89e8ee19e968cb1472962749311218724a938932142ea5e53d29429d510a99466184b4b72fa09d4eca51222ac2dce709d2bc25ca58b0a762bc9693d2824984b49e9aa494328ad0fa24474c6d97b5f45d4c097d2ae2bc5587d1225389693d122d685bc936545d4275813061f4968910cade892b222762dce704708f2bca509bb1a2e852893224c90a90b7274738ad14a29c7f13b25a24a4e89d99239c328b711255ccf1751444995125a574a193d32a1044899252c9b88513e0626a87d14a18439c4e92e1c4274791023a813a9da4a2b45b8a50e629c55852aae1466a87f0ee4b41e54319f25cc313719e1849e88927665a662762bc295470b93bca092f09d1d4398bf34c14e24c5cb0228e29ce71aa55cc29732d232c9794b25a4ec36d4d2a25b52b))
(br 119
(k 7 26 0xa094b063a4a5f4b394129ea3893ade2ae51cc324e58ca594d3625f4bb1522bcb78d5127494c385794628e5b8a39a62c25bc928d3152ca8a8a5e176a0a564dcbc84bcd514b62ccc85dafa30c4ed271595749b96109da4ea389ba8225a2bcae9372c24d84993b36c30c4bcbb2fa28c6d8af2ba4dc5b89325a5c4afa4a2fa69893a56998938b785ca4e55ca38db29e4dd3b33234d3d)
(k 8 21 0x2941bd592a62b2bea6614a21c539525a42956d0b95749694d28e5d8bf051a661fcc387b29a51c9e83da86618a98a32fa45852992316186cc95330e266ae8c90f22a44f87d116628b193329a958958e54fc29a628ab0c51561c49f88916651c498c3146528c914e658674a1a669b89292b0810bb3142448f9721562bca30de1fc2eccf0cf1d447a6617ea38998cf23e28647da72da23ec89791474f4c327a25c4d96f15e5d87319e4dc4789d0a513c59a9e174122618a51e41561fc8fa664f4ae89d8f65346787d29e23c4d84f4ab146578bf2242cc9f0bb2824dc9f9591665344d899a8e5b8618c526e5bc448a33242ec27d3314f2dc4b8bf16630c266af8fe4dc2a4791222bc6496d29a1769e8a336d27))))
(br 105
(k 5 17 0x2ae3dc6386f2b22563b9530f251c1e4c317e2cc3dc54c932e42e4910b91de27d2d08f32c578b7)
(br 123
(br 109
(k 7 21 0x504578a715332c4e83f504779a713e28cab141196438578ea51c284a78af2ec504b31712a2979294ac4ad250c925a51cac8bc95b54cc0854a9e2a6678b0a860852749e9de152929294cc494af93d1aa3146795349c50cc7)
(k 8 33 0x2b2615371aa314ad92d0d52a29994129a4f4c988f1465fc598b09025649f95615a3549e99e1463a8b093a1262cc4b8af15a4a8c704f4c923e9996f29e4fcb685d342574c554c47d270959aa948409361294ad2f03a99525e6b4b19564b4ba97d2ee3542a62bcab12f28c7787f14ea089e9725c4a793f17e26d8f0654c515a5bcbe97554c968a72a22ccb88a9a824a46a84b0ba26ca789317e3d8498ba99325e559af2c22fcb385d29e5d86a86d18a4f44bc8f9564fc9490e065a6eaca4a1964a4c19792c25b4ae93d30a5543a94d2b61ec9293f2b23145f89b24e4dc99a860b34ac9f02f25487718a558ad2b253cd094325299867a4a2542c25cca7943102999aa4bc3245d0c649cc78750f621c4fabe15e4b547))
(br 169
(k 6 22 0x12627a30cbb1761d44aa3e448870bb4944cc6511e4a42a4cf1432742acb713d13d4ccac97d2cc2da8f99208f952544bb25233c4e9471dc4f57315e1469b8618bb5844d84e9b60db53d2f)
(br 119
(k 8 28 0x2c25bc9e971494a395f29a25e5c9294cc27a2a543254494c525a0a614d1862549d15f564a18c527a0c32749eade999472528f856d1f4fc47d370c30b78a94a4af849a7a53cab89f24e52d6d1955046488528e2e292892afa4b52b095ade32a285612fa2e5750b909f314678a10b939c6492e16e25247cbf88f2ce2ccbb24a56ca395e1274a4558835b4598c31164fcb095928e53caeae6324488142949474acad8653021d4ac93a2049994d2fa2ae4f4aca4a186494e70ab0a13157516f4b42569295e25256c8f36c0ab504ca97125a55c8f97d172958b319e23ca6aaa15f2b4c7)
(k 7 25 0x30cb7a868f855ab267424d4327e53d1f17d544565552ea204b088f15e30c5c861a7a998750851ca6d86794f49414263d1f1522e46d95d2fa9488f99227a2c29297512629c67850d272e45788f1922a4aa93751c5b4275432ba564a38cf29e244ce8c92faa082fa929732de4fca39570ea4b4a094d4cc4a89b11e4a4b696729e4dd2f)))))))))))),
(br 119
(br 143
(br 97
(k 8 29 0x9d0ea5440b790258cab4ecab9551469e8acb3213aa68aca7e1174ec8b9762dc5a95929a55c2dd4b2e25542bcaba264fc3f8c75bc518a62debc831cad0de2dc648c51262085aa8e2849681ccbb18a2ba509714a427628d3d32a5b44894d25231c3155520a2d4b90a395abe83249d2a22e44ed3d29a998899471265f4969630bb4cc9f96d14e14c3c85c9220914ec998a728e5789d98e29622d5707b0b544c810b91562bc9f1714a411e5d8932c620c638ab1cc2e4b70ab28c7716d27a244b89332c628ca589daa25d42e50514b51c5a8a3aaa49c96a562761bc2e94b2ae31e4e94716a61c51d5527e2ce998408fe16649851d572bc1769e96e24e2ac95afa16e316a3a5a2aa31d05047af21ec3b975147764c284f8e24141c4952da13a1d4408452b45e55518aac8a58af4a4e3)
(br 103
(k 7 22 0x1662449b96e534518e65a95519231492a3626e9388d8d232e3b8999724fc96947092a365353b0b34a428cc71772764dc648b324a4a49393f2b24b44f8832aa5593d14b2a25aca695f2d265cae9472762662b4b9156664aa93d236898cb91326e4fca393d0ee20c4590e0d2224599b315a51c938b916b67458cc716726e9d84bb0e2768d8349054a41ec4894b2d6518ac8692ace3)
(br 100
(k 7 20 0x5c93b155534c597d13a11c3295f44c4ecc725e51ca5862859a665b80c5911255ed1b08995e4f49f16b2764fc9394b26651c771054ac2e83b92b15f65ca586f053ab6b993d0fe2aaa392f16e20c294664b918a20c44caf16e558488822aa54497afa25644c998851a4151554b92042ac4ec6931c172ae95546cbb)
(k 8 32 0x27c15d2945386f4ec9495111327c5bd591262dc4f5332ec2bce30e321c4f494a8e28e2529ea5615e9b8aead220a38c2ed475542bc604ce92930a544b6905224528aaa565a4538fa15b0e65b45188325a5349e92f2ec69c2951b26e4fc14e2d49b9710f69da865589d8bb44c2bce32aa05dac64fcb7276a398e1132dc9596f3164b49b94b2b650c9994d2be4bc8b93b14e27c4a463a363c846c9b88516a2aca513e554508ad16e5985594a4a4b488f3321745387f0c254457571142274545332ec43854a562ea97852a8e1712ecc716e1051944fb3a5e42568295126e4f45088122eb697d10a2d44f49591b1c62044697d5545692d29a5c891))))
(br 157
(br 146
(k 7 22 0xab49c49cb19755bc19e59d6f56449d8d06951c698bb2d230c8995f11e9e89394b38c50850a8e34cb3ac20a5ac2d9a661762de8998e0712744486da0a2859d0559c650d2b1471695bc5853318eb8895a6e1c64ac36c23cbb584315132e21a699852ade28e678718d34dc26e7188f2bc2ecad0ad31cf70c31ee4cd2d0678bb10636d6115e31c698a51220d299a360d34dd2f)
(br 158
(k 8 23 0x15b16f50c538ad28e55cb18c722e3dce4a861565994a0c756d67012e5d94a558c7192ca8938c92662bc569676cc30ce326e0a52ec950585436dc5996729a4e8528c71522bc4e97216667836d2726655c9594d19e2861b6599272c612a958cf0d259c99ade1271b6b4a5229a2cd7511331c9bb0a2526982ac719610e21885783627c252448a65bc2245b0a531c4b83c90a0f2dc8a386a2c22acad93a1c64a4b394b26e584ad95238a0ea429372ea5a42e9a12822a4528410626482e442abae4852889254c5)
(br 194
(k 8 28 0xa75cc4bca19ee58c5cd5b11b4cc46d5f0c92c6584b792710e34c4198e25e49cb995618e5689792715e2ac6d93e24e6185d91b38c2ecac98329e56cb499128655c9995d08334229eac98a2a2af96144c2ceaea5e2a44e9a12ee204b59812de254b08db24e5d9512b64cc619712fe215290ca88512a224c49af15a2d2949911425c4548b50f7324cd8c69a6252afac22de625512e61f52b16129e678a693320a60c94a961c6574314d34dc29e56cab967166b49291a630c679172c64dcba894ae238c449332966852d)
(k 8 27 0xa1ade27c2baa09ee4fc5d45cd435442eea0a56286af8cf17115d23638cd69836449599b53c5bca88c1b2a58d6914f4cc5cd470544b4aea744b8b2250446ab62562a23dc67933505c10b7b2a6b45599d22656c278cb8e30ea4cc898ab2e24fcadae61955a45a57310a56d510d262561046d5f53cd796925e2545a820cc54acce9416a45cc58450466d5f16123d515d4ca86933ac68ae8aea86655c50a398aa5828e3dd2b5d450458ca3ac2a186931a254ad92f2a24cc63a0a2e25745c4ae95b50c3159d2be46c9993f296d2850c8998b11a2a2a0aea5a4e0869342286ca94b38a24e82ab22742a25a8a18c9296634b893a4154d25215b504b79692664a4ac895b2a968a399d13a2444a8c920a4ad37))))
(br 150
(k 8 25 0x10750cbb1722dc678b494acd99529a52c50d712da5fd290b6956488ad2b24f42665ca8e5542e56318b4fc0ab29e5dca689b2ec5c852d4733c3253f15e1cd075bc0c914a20ca08d32ed3325219e9e9732ea2fcb696329e8b8a3a4a2664f42d4999bb36255cc48ad14a50c94a96325370c2a86322a09592da28651d3d27e30a6d82d4ac94d12a83aea2de55845c8f172aa925296618cd8bb2b24f49489524a52c116618a31252ecb194d2ce53c5553d1292542ed430cf1bcc3867a962e5470579869f8aca6e20e698bf38c51cb195f2b66749b8b90b95552b038c6995550d072524bcc7)
(br 171
(br 59
(k 7 24 0xf70ab186b798115b17227533093244ae94b055a2654894a3625c41ccf0f70b54ac41cab2262568d9a61a63dcc706b2961ec8d87512212e4f9370974ac4ad0511a08512c479271022dcab0ab34c2444193f26e27c5b89d156679c625697ac61d4ad94f2824f449d050a2534948a69c60e66784e9ee1c6aa88f08f2ac2947110216a5089992219257899a261c66185f8b534cdb)
(br 87
(k 7 21 0x7b82cd331ee51c6db025f49596105598adb9510bf4a42a53d0ab16e36ce312b29a2acc3094a36639724f4828b72522fc38c3e8972aa958732a256c5994f16b13356d1728222e8d89e95631d6f1330c351cad99b0db5fc30ce330a41495a4e27a45cad94d29e49494889a4e46d5d05592e12e9e8b934c2d6948c916646d37)
(br 73
(k 7 16 0x44c33c52859972998c71c6545552e24944192925e1851b14757431c8d99210a1cc8b97b17e36c9e8e330c19e7ba7e13a4cc7193d1ee324aa89110551d2b1252525049e86daba2d69b94d12b4bc4a51b0cf4ccd32824bc99a362ac9b8b318a13a898d310550c9e9291290bf36d2b0c931c97051caca4a414c90692d44a83398a22431ca516613e5c88292516a36c898a524438cad1474aca9)
(k 8 23 0x50c5a8c52a24f4948629525049b8b70559868985f49d16a9592f0c511e2ac2aca919e6d82d4c319e9f8504c511a1542f8ad14a2e4f71292568d8408b915227a6188d24a1f4529660b9314970c528e27c3e8a522425e4a4d316d30c5a882a822ac5988b925326414c296d58c36ca90d3106638a3a9a0db2fea08812c24acbe94d22eaa89495a508959431b64948991b15638c628ca8cf29a2e4a90c351c3e8618d213a52ae217d33c4493d0b54944a96d2ea4149795d14a5644e8bf17934c910810f72ac478c504e98a508929051165f43a8ab2aa684691721b64b88b94729c9b91b0ab33c488bf16631cc9))))
(br 87
(br 185
(k 8 28 0x14741ca08891362a44b95129e1925d9772d657c9e8f727e2ac9b85585d8a730c51d3d2d227aa888299218a9b8ad9ee26c214a30c336c4dc351291422c862aaa0ab3247d4ac324b90f72ccae856cc329e60cbb88d1264f49b93f38c3dcb79a72be5fca68b926e1ec5194f2ce1f4599171c65f85b95116d4a4ad94d15b2ee8395d22e2829b8839c64951b13328e2ac56ce349c2dcc710715f22e8d88ba6638cd305b9b6306176718a7a9aa39950971cc4cd5f2d608f5353d14727a8b86d8c35042a4c70a69262dcb91411a736d1b0c31761ed2715f2ac46cb79950e628eaf89d4ad13)
(k 8 30 0x18a17644cc91862d88513311e28e95abe12b57c730af98a414b909d2562e47192e1764cd290bda8e5f82dd4107536d1b2aa214b89852f21f4b496d20a1ec899a71125456b24a23cb095d2b245ca695f2365583dcc52369b855893929282958db2362fca308995238cc70294912ec2ecc518631c25c6d30e2e45a9a60e353c1425bd6131a494479072d25e4bd895aaa59d472ba1c6ad89712b2ac4ad5f0ab34c56c7b9852ba49cb0a522be51d370db2be8d86993728e8b889941564a6857d472b64aca797d0a138c4e889a9a2fa535291612e45648da4a2ea534ad91720e2d45c95924a4482dce34dc11a248b517269a66c093f))
(br 80
(br 192
(k 8 23 0x45ce360c828db29e5bc3152b26e624af98513a5847148296720e634b095f26e694ca94b30a94882aee252bc8949415a42945dafa1c62de574bb8a315a584afa86ba8af9294cc92846d3320a6e4505950b34dca784157738c38cdb1330614ac929373dc469792965f5550850d34cc50cc30c345c52cc920a2d4448c2a4e2be5056d5345042348b895a0a52d551a649cb48a524a24e5548b8b9266b08da98d5f41868998e1c61c6aea6e20a2dc9293a1075749398d25631ca18954a42c244c4a98710a50cba8b54cc4e92953547)
(k 8 26 0x82a8e17649c30d411614ac8d9376341471d44296b30ce31475a4839752da25cc48b31d46394329e46ca390530aa686396e20ace82e54724e46c9b87198e36d7904b9a68b82565b96a1765298524a4148b91205bac21d464a8e4949d0a5986614958a532a13ab795f2f24148b8a91662d4a78f711a4dc8d92a18330cb095f30a13a2e51724a28e5296931427ead8db1ee46cb590526e5844e95f24a5e48b95632244c7b96131a57ca79370db22ead97924aae8a3845c82a82ad93329a9785d94b1a64cc6554130a574a694f0bb5fc2ecc715d634534a098d41c2b53717d51d29))
(k 8 21 0x25e51d2b2fca793314316151cc90519563e87314e0c522451c558912e44a8791472fc408a396a6989b15b2364785d98e17151d130c52368b8244bb15628c5aaaa29e4bc948bb1ee598aa8bb1564a49e89798a46cbc82e5134cc4ad050bf1ee8b8569665b88391b28e718585470a1a56948610ba2ee399412ba176b79050aeaf656d1709d31c718b330c1f4398389762522eca511e554468539222742ec3495228e1768389714e6489b05398a3245a98611b53cb31431522d49f93314e34c4887d1662ac7189b3dc2741c4892fcdb)))))))
(br 123
(br 143
(br 113
(k 8 29 0x4b17116b2e6b192d26e554ab97d116558489261742c662c4b92713a4a49688715e5593b09d1649e85598a5fc0de4b4ab2ed530bb1564089e855aa218f2ad553069585d91a2cc4f52b0f62ecb397155454d7d3865ccd795d13d5b4ab95124e106a78a68ce10ec7929166414c1858c8324e1cc33a7e5b89595312b4ec5f4932d22cc5b9555dc18a6c42289d25253459893102558ea2ae2ec5b9511722d49593f2da5c49e9692aa4b4be92929a2cc9f13b0ab1a4ad0b193d176b592d2865f89e96b17e22c9b851a7650cc7)
(br 137
(k 8 29 0x1c53153d12260c659672d65fc31cc912627a544bfa8658c5a46398312257d4f2ae6640c94eccb0ea2e44a8b51aa5e4ab9834dcb697d2aa2f255420c294c915a2e423c638cb2ec32c7b4f4295970659564a852a9e0ab4dc7f137354a195b2e2a98ab97e1765544a8b52fa27ab4a9a14d4f4aa9531aa5f4acaee0a532cb497d37665c4195934e2fcc99832865ecad94f2e25dc2ad4d1765982e53b13d31d2513d156938a99552b22745c88d1aa2942b8751065dca689d98e27d3f0c7085176604598a91265f4b4971306564ab95d15a22c9394d055a7a6596b18ea98d524a5b85b86aad60f6af89f4cc15554c3988d16d23cbba7a2ea624c0993306614b18bb1522d4b88c531c6154d0c527431c9f09f50c2dcb917e56c2ac5f94d15250c5c8c51925c4b18b562c5a5592fa2d6196af9530c75cc649632e25f4ac94a1562e53313d2a61d45a89d18e58cbb97117661c5297d2b6564b30c735432c5d8c94ed17)
(br 95
(k 4 14 0x2949589d17263cbe97326e5dcac94d2b6324b18ab)
(br 79
(k 6 25 0xae8c71565d9272f24948b8b30c99431262ccbb4f4b69291a75644154d2ae61cbe92d2aa20c578b727e4dcc1933)
(br 101
(k 8 21 0x15f29a4f4554af4f4a8959316998871555bcae95650c24cd52da15a126489635e55317123c6388297613d50d290a515215a5196316a2bca98c6853ac6534c716318e2d2438af13d54c4794d2ec14357c64aa6488519c132a534c69aa20a95a762d26a4bc96d2fa244aa92d27e0b49764b4578b3294629550a69e844a6625a554ac98518e5bc9495d10e5a4599568b8968548d64188133224c538b51161cc324970af4ac45cad20a999292ba27ab788f18e2ecb7)
(k 8 27 0x558b18973262a24f4a7abe23c4e8ad93d2e458d9d1a720a245591af2de31d7316720a14e245732566a44e9aa0a75cc44a9a1635645589127a5cd2503153d2ce65ca7abe5ccac94d2d23549597154c2e255a529d9762cc9697d27e4dc2e6cd97131a32451943564205b51722f6c594f1695440c76153b15662c92971414cc8b31434a4a99765e4b6857a9a4b4be9374bc3555526618a1632f6684c49512ba5b4ab97511a294b9aa65353d2fa57c9493f18e354b7))))))
(br 101
(br 149
(br 133
(k 6 17 0x20a2a2a98a993b252a78b72664fc9289fafa2a69696f5b44a93f0923249697518a19454c7335267453d555045f44897e27e55ca895516125254ca88a74ec599562822fd3d)
(br 95
(k 3 2 0xfa2ac25d55)
(k 8 30 0x16f29e16eb78732266ccc9a8258ccf88114a2ccb495129ea9825c318a32b65a5832e62ac839b629e94894ace4945c494ac22a6ab860c94a9e4986d8ca95512a29494864d55354b3a829f82dc25c3f8d510e284db10aa09731a656c518bb15a324529692c22acab9674142252d0a784154f2c66d8d321cdf9572ce4fcd3a8627e045224af14a1eca896f25253d371530c3aa66d9a732a5f454cab05b4b892e2bd532d618a3b9615bc2a667cd792525a554498ad2c6184539569b9570629aa4dc718b710269d3f0b72de53c53cdb1aa2fac2a522a6b38de2a62c615e228ad2ae6b4ab1764a42bcb312650cb385f27e9e8558870a50a5284b39292825795104b2d2ce8b792950c294ba85290e6748115315e6bd2d025ca12942385914e0de2a6a790e54450da10831f4ce89e15653c9313d15e28c5d8830af5d41bcab102414c91851435d4d516114f354ce8be1c654c948d514a28c6288315658cdb12d4fd3b)))
(br 100
(k 8 25 0x10433c50a824cd1326e614ac95b2d22eab08db14142c9d90510529453c9ba861aa5d8a19531062ccc18bb15e5ccaa94116e36c85917574c51070a94dc428651262cc5f8bb0d2268899020c2488ad054c479170a2508e624c4385f09a1a4488ad1690bb1a42ec6132252824c850f21fc2e94319523c1295b06a1a456aaa14a314450a52c232814a9a2c22aa5084520426e2aca11053d18d0a90a94dcc529a2942aa12e6294d58420a7a0d25d8591221c85d89117f161184c898d1220ca1896307a2ecb894a0cf4dcad05220551)
(br 109
(k 5 12 0x429524092257c56ca9ac662cb5a0e4cc4f4a524a4ec62943)
(br 161
(k 6 25 0x1132c6354b0995306414a094a224bf20a614b996d2c653c4a98133a5d8912b253496852a7e29e44cad8a72de9d88f0fe2f2685710bb494245332aa38c4ed37)
(br 93
(k 6 19 0x2a6af889a822a6c0863ae65acb197d24a584b3a26284498c72c6414d7850a4a21c62a7619ece89d8cf24ab8829a5a29e12a9da522766a89e9c656c57d07)
(k 8 26 0x17d2165646987d11e2c6898e30b3494ab0b253c2c64dc479612ac82aa64a44fd3b0f245c2949284d252b88244ab21c5546387f29e408488952525fc828a528438aaa88bac22d47197d18e5449496e0a6a6625cab97331e5bc3195f226a98245552ac439370ce83840820444c974dc245072de5c4b5137494244670a956c8b855a164f42453b2c24a48299e2ce42c4dca524a5e47192d0a54f4564b1aa60a74f5170a54ec12a495131534cc838e326e21c1cc40a1612e4989f8a312a1fcab15233d8d2e204b93719e5a88510212412951225551791341795f41c655967564859170b3b1a9d892a9e38a9e9121123884d06a1522388a14a4b4be93320e2dc8b95727e54c34a5208109a21c55a6e5bc858b722e38d052b44ec2dd3331454c2ad0729a584ad88f2ce26eaf8b58ce2bea78cf21645c9d82a55944c504d496911e57496b4216a4085a8b22be1284d252314d5))))))
(br 150
(br 149
(k 7 20 0xa089d9aaa796f192695530fe4cc9b83a9a64fc34c6aab627c5b5c90439aaa3850cc916ed086a8d355c5c854c54caf15a27c4aaea5a4325572b62149fa7a2b62aca197e2a62bc9b94f13e36a9189ea8e5c44f4b916b2dc5f8390c2aa8c09ad2822ec89)
(k 8 30 0x24ca197e4ec2fd3715e1c64f45498e14a2fc439231262bc559532ec4f5412b256c2de27d3d15e032952859812464bcc72b2ba8ba8b9152654cf0ba94aa789b90a26e34c5d97528221ca788514a564b509ea866d85d8a194a5545588315e2cc4eccf27e34c2e5331334dc7188597e9284984fa86184a09172a64cc598bf24624a6d98d25234d7115313d4cc9194717e5b89b8bf0ea6a4408d3106634c88cf18e2dcb88bb1552e4d505297656cd09a929e0ea998a9195214c09712b2674b684514736c918551aa6494d09f18e1ccb394111e6d8a193e20c71895136224bb12324c2aa91ab228c57d290db55cbb1aa67c4589714631c4e96928224c949592ae53836d6953c2f26a9a615956ca50c72b40d551d232bc5c85d8d51922465297e0e351c94a7a1b613aa188953416aaa9471425fc568b91929f84fcaa8ad56ca693d2ac2ad370e315e2e5330e30a3ab2918c71725a4b692527a36cb70db33d07))
(br 157
(br 146
(k 7 14 0x172698db1c62acb192f09f0b62ac509575bc44caf1222b5712e6634294e297651c418af09f57c56cdb12f226558e331d1318a55ce094f35e674c38592c617247889ace678698528cf3145c8ab15a9b8b98d317613e53d691615bcce94325e5c52b)
(br 158
(k 7 21 0x15a5ccaf98e1465389124e25c549b3056ca513e639722ac42827c27ca515f314b08d310a8996717329c1a49b0be22631c528ad91e4a4b5a9e5d8648a30bb23caf13336c34c648ad15e55c488a735e59c42a6e1a65bc638db2b6b186484389f31454c5194a2bc699370be95847862850ad25d94d15a2a49506d98f2e65a4a385d0ea1143c98a13e6989318e2b4a79c613a13aaf9372821a4cf)
(k 8 24 0x354674c544caf92f1b629c1bc6da564f891152564ae8a32262944792f2bec28698b94dc56c2de9b95f2e624c538832b64bd5d0c523cab0a50ee23c558675132a4538db5c4574559920e317628cad959226c29472e2578ad1471765c46a8b88a10ee628a39a636c538829c60e33156305717636c9f95f15e1dd9514320c574c931c5a84f8db15714259cd08d30d5176172698a150c34cc534a2decd857b0e1762bc518d35cc53c7183154f1566a8b7ac6a0a56246ae84fab216a0d25d9a72a65bc578ad1260af3545d9c613e5183b9568986a98d2a2294674c515e61cb18c908e56c3b8898d614f50cab8a320c1dcab14e63863838d6f31e33aa0856ace6a476cdaac21925057344c6d91e17634c545411533152f050ace3155f5d40c923c9f84aad2224a0a26a689b95f3222444e8ad0ea1765a92915d2beb08b4a9a36ccf)))
(br 171
(br 183
(k 7 24 0x44c5f8af2be5ecac9294dc9597733654ca69172aca78b72e24bca08b5a8e21420a5f98b0af3549e98304fa464ac5693d2aca686aaa62465b95b18e53ce309798e858324af286564af95b28223c838ab16662c6390b0e64a4a794d25e6d8cf)
(br 201
(k 8 25 0x62952554929b610736c858a726e14e458ab31c42cad0c735428e71972172495130c50a10a129c730de51c6a89597209f2848b34c4ac1d5550c7354828ad1a6254928d209d1cc9e9130d52a44595d2dc25e638c51b62fe6996624638c9597e1661aa548bf29a2b4910931662ac6a8a50d25345f8912d453ccf1372be2b45992f2a61069190b10b0aaa265f9922161f4a51221c64bc8590e53c998cf14f0c26d85c86134c29ec08d54ac34c5f8ad1723544aca913f38c48c418db21634c7198e398ee6290722e54c949592821d4af89111e414ae94d27a2cc568558a390b4acb3943116244a78b33249788399e166928929720e69b8a88b198a244ae94d27a2b45989d38c574628c944c85)
(k 8 23 0x1b64f88314318536d2326e53c48d131132dc31d0b1231dc45cbf0c72b42fc639661722fc9115528e42ccf0a0a2641c34d791372c29e8cf1b654c42c83a8e53c4f5250c721636c354c550c51d2925e24a50c89ae25355d33642d5d15e54c8b91329e4bc9b8750e6214575711c9534679330b3244569260ae90a093574a54f49792315d10a5346793f2668388394320a3546294f25e3a8355c92a61d442a6e2444e951324b1871a561a726648c678db29e549530ea18a31c678db24a34c3aa0e1422e4bf9532b65c5430c72b44cca194d15a948578b315b31c628d31595ac679534dc314899922c24a52b05492919ea394f1552d69b8628ea31c2beba95550c4dd5d0c53245f4999432e25b49d093534554324c52521f45289d504610b5a4665c20cd325245c8598b2a64cc718db16d2aa95899a9a26e67899a4a216a18e628e16e899432a6574558c916118a958564cf4dc9486d94326ea094d21581)))
(br 87
(br 199
(k 8 25 0x5bd5b13e2e4b58d525e5645b95f29a45c9395329e4cc8918a51cd89892fe6142ed611b629c20ea9a7a18ace8b695527a29ca11530ea3e92915316eb385da5e17ea78315552a299a562de25ca38934dc5549b8a315a534a394f27a638cf24a12e9994720e26cd512327c488a30e624628e95976172468839261aa478bfa9e28e93851d2b12e5ccae8a0a0a26cb712b2fc575291415341566289f4f431525082a5651cd38a324e5349997911e494db15a16e639c617609351cd50e21e4508751472e451c5d93e28e5a84e93d18a1d4c296b324354c48bf4dc1e451c891223245c99e27aa68c38959473146496e19e998478ab19e54c5b97b09b4cc51d611c60f69592512b5acc485fa6ecf83554f2ce61cad8bf13d2aca396f0b738c928af8229569385fa6e18a1d53312745d7305314638c4d88f17e5684d93715628c4592531d13)
(br 192
(k 8 27 0x8326e71867956628678b25f4a788f1261412247188f2dc4685d94a2265692929a2cc9187187315263827c8514e4a4d509f1561bca912a0c42492744c33c750b22dc949530852b4638a50c748c54d2b41c156548312fc35433d372565046909d16113736a274a68b24284ea4610a5682c91a062008d4952042414aa8751a44cca69271614ac9196d2ba644510958ea209920e318ea38b715f33c5590549419230a5b98a45c1688d13a5f49190516631c31525252294a109196e33c6396a256504c296d2ba564948d5266554bc8b313623c5a94d19e31cdb0850458fa20d832460ba958ad0852ba6489494209e3549491a29c38d6d0648930849488d274b9)
(k 8 25 0x1765ad2b50418c5da8e0e6638a70a9a0e2b4cf96124e718a397e1c6b38a0ab6282bb85ba0a25694855a6e2cc2ce2fa5b56f2ee49ca3a822f6b88b79836542ed051662a29b8bea522824dcc718a35452975504ca913166414bc98335e59c9492715aaea4609d2dc3a89115a51c51d232e256c5392918e4f55f054d8317e31cb78aaae2574ad93744d4f04a94116e89a9a2b6574c59852f257ca794d2b2978719070ab324539372564bc598ad1229982dc63a262ad250504c944ca78ad16f51cb89332524bd1713d1335fcdd9a716e564918a31364bcaf95d29a23c638e329e494db)))
(br 103
(k 0 0 0x0)
(br 80
(br 85
(k 7 21 0xa98c72162ec478912d645d1309fa269192f1364a416e26c6f27e62c9489fac21f52b0b74cc92891a6e38c324979291224dcb912f2be698b30b316e36c58d2b2de13e5d97d1262b44dc5698e16d505690325411fcbe8a530a5d4ae927256624b7ab61922ec5691e2da4e831c568852162dc5d8db2ee45d55256b0899a5249581)
(k 8 24 0x6995f42c4982ec63a9e8983aa0e4dc4dca0ade06957d230bb16e4792b0c524a4ac9bb3a18e9f88990b56c42cb306938c57420ca916a2144b8929232da1bca997624441c7315b34c41cc516626c8593310b36651d3d18318a959b604794a6992a1752baa09291535b48293724a45c85a5e4faaaa18db31a58cd69892fa56c95891863a6e56c959890bb172be843b3a23d470a55a493871a665ac574afa16133256aa97d18e4dcb488f14a57cbcaa628e4dd0515545c54d2913a15d1292e4b78a913a2b44299d125314638c917d5d54717550c8b8951432deca8629374141fcbe9375556112915d60caf98f2a66245b95b2fa55482ada08712760c9f0be5f438d5309f1bcad86383a9c65f47f0c757c21d9d0b309f31c52a6e05d224be9750c91d4810a519521c8f047b923151716d274655290a516e2ed0550581))
(k 8 22 0x16f07736c538b705396e9583791726c2dca30a71922f844d3f31617d230d527a8586a8ab09128e6d9c616e2d4d302f90b12a2dca991353cbb0b712231c554831b642c3e8ab13d2ec2ed6f15abc8278c91132dc488a724642c4a89b1a614e6a8699c6358a7244bb1a65e44a92541c5c8a30ee2dc8589b156286a993715a48c4a52b4bc2ec6496627a26c829292862e45589ea1629c31d1714348c2ad2f0b54cc5986a8b738c36d2526e1b6176a39a62b48f0a8a52256aa97512e4946989595520e4949fa8e38c4dd1329e16f50d0b14f57442ca3ab20ab29e528b72ea494aaa7a192294a39430e24a482a8228e42d4d13d2862d4488ab2c648ca093f45cbf)))))))))
(br 113
(br 131
(br 101
(k 8 26 0x2bca08214728830a1254a896e29c2247296a4b54d14116427c6707315e6786d89f10248854a4616a618214af16e29c2549f2ba16aa082d47f52c2044a8451864b9a10c22aaa88d32ac4dc578c321c2ac6110e2bc3c8892542549309548c2dc5524a5442685493e5f46d84518633d8d039122164b48650e25744a9a125a504729515c41562246d8cf5e4a693f2826344aab215911405399e4496b4dc8f92327e12e55afa4b42244a8e550433c4d0a988a9e8c32e25685786f1262d40b4ab0a12dc618728a948ca98ce88a1e4c5040b6a13f5f48325a6149e8ab953654c68c291f534545c90c525c2155d34a948634489525a4ae87d0f2504b88488c221ca6848aa21224a899a5215225563071314408919a66a8b885ba8246c9995d2c2246949252265348f93d2c656cbb)
(br 143
(k 7 24 0x13f1aa2aa9984f95621cbd99105d986a18a696a53c4cccf13322455458d4752c5356d0b5a66a895d1594945357717749c494938cf27e628678bb9869e850d9d19e49c579331461fcb916325a2d6a198e13f5ac2ad4317651c6aa5216b22c20c9e98e21c5183f9aa5ec31ca599e08b244679270fe28c448c52ad53)
(br 150
(k 7 22 0x2b236ca79b623cbf8b72962d452ccf2ae2b4618ac95ea3861a7e286ca810a1cc5495e2dc6193d33d330aa9431424f5332ac2d46a8950e2644b48792866845e5595c415a3a8b531c60c5d8af29e5b46d88714130c2d5471412aab88ad0ad31d230d510a5c830d551b62bc67836cb194b302aa9332d46393f18d3545c8b393aa68186a199358c9193319e4dc6754734a2b529)
(br 171
(k 7 25 0xab18e18a578812fa2344495e27c4a96d27a2344097113a3a8d51060c52ac48d712d424d530d558c2e257a8e27a5c86393d29c1d448d5524427e63a9a2b418a5785bd714cc2ad430c53925b4aca7e2e46393d29a2746056324e6182f8af28e6986394f1594dc24d5329a2365ed472ce23c4cd4b15634c53c224a38c30aa27c558832961e5552f2214c2844a4a5c4b496d14124459d5129a5a86297227a5052733c65420d6307551ca68e29aa2b529)
(br 185
(k 7 19 0x314a123627eb58ad1765b8910bb0a11cca687d122354db0d50a131c7515b2a64ccb59470c62ecac92715a18e94863ae217cc3155126142c185f48c3b9691162f6a395308b4fc9398627e498891522e42ec8d1a631c8d8698d518a12a508938f228ebd8919ca2e4c39532dc395372bc17649caf2a250cb894d1b620c408579222823486297215e6985d98614294862a6e2b4ab)
(k 8 32 0x12e1272244b95654c3c8ad29a2442ba458bb15649cc316e1562a45b94d1224d8548b515a1e491ae228e48cb91711aa5b52915929a5444cd5328257466cada8e1644594f0ad49ccf0a91464fcb58b78e649c4598e13313c4b9a628e53c53c9724a59c99856ccf4dc91a361362a649c9995910a3a84914151cb89293141cc9f2fa1a4af14e534a587296e48c33c5587b12658c698970ba48ca589f2d46d869a861ca3146108b236534ae856a4e25c559860893146193a35418a5785793e20ca91b51b64082463aaaa142728832fe282b185093e564928284b74dc49c8d99e2a450d292e26382dd4713e30c28e52cb714f2526d93316f13e618628d32bc1a46195628ca10a910aac9250b3a8250cbe88129653c638db49cbb15d2521844489d31a1945a94b24a2a6be8b4a9a3945696d2e581))))))
(br 143
(br 103
(br 52
(k 7 36 0x49c5920c4989d09e1c81a8d622c328775e4b513e414b688d11e0b2568ab332489a10c21d41484129a12e20c9388b0ba1ec4388f1264143a8ab31a58c7289f18e181554af1592341bc5645b9a135a2ac4992d2d4a38b598e1147297511a41446d0b2b4890611222b4a909d17e20c448c70ea394c697536a13ab68e22969d84b56d4a4244194a94f40b25a9aa2b23c83888d2a6534aa94b11623cb88ab13a5e569)
(br 41
(k 8 35 0x25c728e6214b184b28e0e620c6f0c617c224870f60b522493116124288518872742249f11e16b4dc519472a65b49493b2d2534274af604214b309730c2247107314621c5793b1d45a49ba4e2fc21c938b315e2aa5a8bf61c2764491a2aa6297107307725c4288295e2aa23cb509730c5548298a0eab68f226e204399052aa2764dd851862fcb8aba1ca2246108124e1844f8710e624e4e9aa11211a5694d26621c4589f2164ec4ed6313f0ad4dc3394d1cc11c9d89608231c258f6194564a9ada15a51cbf2a4276579330ea2b4ab)
(k 8 26 0x8f0ea1c43c8612b22cc25c8b18e29a5492911b266579811795742d4b714d24a9d855ca909110ea5819c65a962a45c9ab11e2cd871570c352ca9b025ecb185c840ad21d45b8b324a4dca6a3629e12eac9372a62dc9da662664a4a892d2a65eccd93b133276c395e0a92e4628cb1861d44189f1662bc3788b16eae82e4ae922062598b71842708f49c4285f8ad18e354a92aa3543b8bf16e1b4534aa9515c4429722766286f05d22c2c81b8c70a922c9f09f20c5653308b18e598638893942b5270c530c3a80e4428892ee4b93709722c2f8c724e094598ad09a1d41d5a118a2a49496a1e84e94609703930c9393b2d49b84b14609125c5985f18a23c5f8a30ae122258772a427caa84b26628cc08832ba49caf16e5586185f963296394c69554fc928aca6e5745c4baa7620a5c45551b6cc9385c4b3a0a5f4c892d24e394aa9374cc276c2a9a4f473)))
(br 91
(br 149
(k 6 17 0x14b30c7f5dcc521c25ccb1762a419cbf27e2fa948aaad608754d5109ea525bc93a160cb4a45692711a2fcab12d5c451ca79a53025bc428cb17652cc288113a828e09aa15618a948c31ca51c8297227a55533)
(br 92
(k 6 18 0x20a24c2a89481ea8e6a87b13a13f26e8298e2ac4a54b11b5dca985f929394394aaa7a4cc428418d51551ca63a9a1564147295a05d3945588516627c9e87f15e2745098a04f92e2745f9ca284c3)
(k 8 25 0x25c728a915e2745198f0ce27c5685354b4b4628720729f89d15a2bcb7ad627e9385f8cb062b06518c724e0684f82a55324e315834dc2fc65af65dc2a64389e96d25a9488915541420d4d42c2242961c8d6a3826e62aaa20c9495116353492a364cc2c64489d21654c2248724e5a4a697114d4a499865a7acc8828e526e508638bf17b1122fc216549471a44a4b52a64189290b10a21c478e616a618c516616b20caf13d27425ca68af26620c25c2d4c71ac9b8bf2f64f8494a905a3145a97f2a6414438af26e6585e4cb13a314a89ca26e10294822aa62544a4bf2660d246854ae256aae1462d49389713a2bcab0aaa8e46c225332d257430951296284284ca8ab4f4bb039aea186b184487d11a184c71476dca889d1aa27a9489eb420e62b8a9a4e1b44f4c512744c49cbf0e539a44d370bb2ac13ea39375ec49c284951565185495d1c55551b03faa6112a689f4cc7b)))
(br 79
(br 133
(k 7 31 0xba5c8bf62c8296933621c5544fd9361cbf88f0f64949489e96950c5c52d276639ab2f618ab1815c9722c2fc6d15720c16a0f42986917e284c315a23cac93b14d2764e8a952c2a46283f15a1cc498a116a3385692a0b925c4188b08752cac8671fc25c6f0c31dc0f25a90a0971865699618a59822d572c618aa595616a244638c50e61225c8ab10a1fca3)
(k 8 25 0x28e2b2a58b598e414ae95129e4dc31d3d0cea8e94822cbd89510a4fc3a8a151c51d4b0e66282e5372ce53cbb8aea525bcab87310e25cd516b2bc15eaa94b3161ccb49752da544a796f2c6958b30a38ce21c579ab3261fc6391312e52cb79762d2354508b32da31c96a9a0d6998568458ad2d45c49d1560fc2987294d2da4f5292ba5bc4fd6320a096ac8a394b2ec55c9f95e296478408bba86998b185311e61cc730c156578a312266c458e52ce4145a49731e2ec6388732d2515e2cc4155d1762e42743918717446875322296618a3a522ba306c3a7a07b6bd510ad1872e4598ab1942a49116a20a28e628b93542a4468751ca684a38b51421769e8d21963144f551254575711812665bca89670ab58caeaea12652ca194f16630c5a8638a94f4a3a9a4ad3b))
(br 106
(k 7 24 0x2bc3c926275472a61272bc8d84a93a24c3f87718a50c5c98617e598a92443f8732a25bcb18b313a28ca992725a564a694321652c8709332c2bc8f09112e3d8548b925223c4b92b10e42c4ad530ea17e939562e251d3b05ca8e2a4558c898663c51d6b0f65d881)
(k 8 26 0x772bcd08a11a75acc314619c9b98304551c2e8274c32cc18cc712520451c274c72a24a4378bf1462a44496a1462eca98c72e4bb94730c544b50ce1f4518b31722b4548812b22b25f94f1124b84b46ccc73625bca187f2845bcad0fa19c2548f0796841e55910228c448ea1591422a44494f26628e0ba9e95120a2e44494f2b22564f5335ac085a126e578c73140575ac2846f2bc6388132c09d31d6b0ba5f4959470de2528d98314749c508a914653c999371ec244a38b514219c428891462a45c84b1963142e8618de1ed0b0750a92fc4789d0ab3145186d26632d8f17d11b51c638a90a142c9b90e18351c2e47b1522245181ec5d9864b8cb096174c89050de19430d2b14716a2b4548b9244858ac90e52c9ba7605d2e43286d0fa16a3a87912a22430c910e618e5783d98a5743386190a186a587295a2a4658a324c5344392525249c8d)))))
(br 133
(k 8 28 0x9696f16e2fcbd96314d44c3f8d32521cc6591b0b50c64a52d0ca56cbf1ca44cab905156234554cf14335455cc509715218e968d5106414559262264b4b709e99e2e44e88b286a7a7e28eae8146a1a5aa585b88714e56ca695725a4a48505aa5a2145b8bf196c084f4b8a5a244559130d246c4294b1969281bd8727a55c51c3d88f25cbf9410b633c8d85c9a635455a760c72965a53d22651cbf8db16e53c3f8d527e2fd270b8a5a4a4828c524e9585bc548b915a2fc9d98e2146591b1a653d730548974fc9199507ec59b70876744795b24e1b63784f8fe14736c410db2dcc730a21482895055c9f31cc50da2445fc8309f34c5589fa5653ca1)
(br 150
(k 3 4 0x2523998e2dc42959)
(br 137
(br 103
(k 8 23 0x15b1ca28e59c27d372c29d8a3a4e2cebe89d95a2d2b894d13b2e2c596315928eaa8aa91b24ea395e36c5597b2d658cbb9912b653c555791554dc9e94b2a2998628b53726ac3893d33a3542aca9276204b199329649d410d316a478aa93727a20c5f8972961acb388f29a5b53f09fa6e4ecbd96b07f0e52bd6f19558c9e8aaa6632aa08450915f42a4d509b9835f49d9ad2b415a9faa615a4dd1b0acad654c9e93b28c2ce4ba9a1515f4a68c317e3548717d2dccb)
(k 8 22 0x12e2a53f16e29a3b87b13e16a6597e0fcb588514225651d830d3604a98ab8af12332cb78d321c3a93b0a127a4fc27ea6865ae21d45f8bb36c24cc30a91dc17e5c4a7a824386d8d30a94fcaf17533a314ca99130a53427d3d1a65053b04ec732bc32c5b9632a24f4c79732ba55ca988727662a6e28e5552531c5344389b8872dcd513f0998d31fc5d96e30c6d96f29a27ca993b14625c244af2ac5341caa39372e64fc4698e194558bf24a0c355c750a104798662c72a8e4ac4484397e09d394bb061b06568a917257861861a9a1d44088d1564a82bc2d4a130c548b92144ac7289296e15eae85ba7a31c504db17e628534ae95e58c34e5fa8e0a92bcb735527))
(br 158
(k 0 0 0x0)
(br 153
(k 6 25 0x55428267a6e2aa6d98529653ca995913e30c9f98f2e65445592906ad0548c9495e0dc2585f0e65b95b29e3546d8c31062445d96332cb89752565349d943)
(k 8 35 0xaf2dc638910c72b537186654ab8cb0ea5c44fc5ac9b27c6311a5788110e1ec8d8b50c52842dc731261426985ba8e22c2bc3944f8a932cc71229b865ae21d4ad82fd3f30c5d94b48c28431d3f36c53c9faa60bf1ca55c69a6e5585ad552ba5dcc09a128e28ec79851ca2cccf02357f28e918651612144a95b1b630c574c532a3543a891ae23944196317633c4dd854a429e5cd8311e2fd7513f5342b412e9faae52c33ca1b1e9282ba91a8e584c28829251aa9b83495e17548d710a6254ad99127e2aca6a761474dc3549fa4628c6994b1760bb1a69194b15625ccb12330c4a46294736c13f4dc214af2ea56ca194b11630d23176d585496f30651cc794b1764f8a392313e34c2bd2936e684ad94b2d2c09532769584ecb989510e2145597623cbf8c531a5f46a8bf14f2dd27))))))))
(br 131
(br 109
(br 101
(k 6 21 0x10e518d50fe4a44498a204324a91162b628225ca899d0be958a91025a8bf09320c2c69591327c11227d3f31c1564a54127a53894a9a2b6ac89495b48c4a52d1222de44ccf)
(br 103
(k 3 4 0x31c9d51d1b55c89927)
(br 150
(k 7 20 0x27a53cc19792b25344f9872ae4fc2b65d9432845b8bf152102b68ada9ab18b1b524f4918a531a9489ea961aa294c924a5544f52b0c91221792d555152284518a524a4f5470b497652c4397130608f50cc317128e9189ea5655c2d46a92e1432ecb995712e5599527e2c66542ecd524625cab93f4a56f)
(k 8 21 0x1d547554c68ab2522bebe8a532a252c285e5470c560cd387318e2ad7514128ea68a0a9612b51c9f14d1bc6149d16149452d27057d9b56c51d4f15629e949b115553456d850a71f44acb6a5253c478c74fcae92f0a718e554c0ac628e5d829d2b0be53d6f12f5642ad1329a14129a94a3628e4a44bce51062449589d29aa992625629e97953047ae2a38b752c0d317e95a5232424cbb10a51c5bcafaaa5e4ba828c9311e54c559222a25295d50d7327a07729a4e9551ca224558bf252192284a687d0e6638949aa1862fcd30489aa50c929550de1e44494f17e284654c329634cb511b2a62aaa892909d48cac856c3f90ea383b8fa32a51c3e85d252428c19861c54a4428f215212e428c95c4544618509a627c5f8ab18e4a55f31557))))
(br 105
(br 93
(k 8 28 0xd21e84bc5594a26ca710e0be6589791a999472d4b9ac26742857912e24caa84512a494728b0a7a14a308509561424688714d4b4b70919965f80ba3094225a5f8810a521c228b509a1dc4697204a96e508b523c2944bcb92b248c5f89b16a21c4498a0b72f65595e0af1644588f0ee2dc4689537226c268691022485085594a51c91047961284a897d2522e4928a51432824f496abe1242bc9130c2945e4612a21244d8ab16a32c5b8565791a41a496881196d08250aa95e3a840b02134948c53542bccf)
(k 8 27 0x29e4b88b8728951843489b09a20461a8ec08750971164795125e538959562bc6385c97e2669e8c095714330c5b9512e6ae8539961cc25c51cab93d2865449694a28eb88b1aba2ba51cd50c31d52914318130a9596a29ea58b9830ca11d4978b512f4ac24c4d05092e554c08b5172578959122ba2564b95628e0e6578b6117126528b52aa1345fa962662bce51230ce25623c8b94a394b58c202291e5585f14e1fcb194729e24c2d4791dc57cbf9712aa45cae96329e1e449996147294d53142665449e9412a6575550af51c3544d8c218ab18ab9ca234cf))
(br 103
(br 71
(k 5 18 0xba24c6552cb79272be20c3d96d2825d8a3899a9a2fca095f24e618872a61ac46d572260664d8c7)
(br 137
(k 7 21 0xbc98f27a58caf95b28e18a32d1b055aaa15a56c732f246c3147f28264c4194b1469982bcaab1e5d83953d31c51d2524e14728299ace15e2ecaf9671ac5049b9672e25acaf94d2a64f9471763946a8c90ee33e5a8a393a49426d270b520c554ad29a578a09471ac1674cd552e257cac96124e494ae94729a188b78e524e52cb89631761125685928e15e6488226e5c86108920581)
(k 8 28 0x155172534aaa3e0d420cd528251c2256f0b555c2b57902d5512e49e8892aa2c8a71361562d4cb04f58416f505554dc2acb08350b22e4c9065ac23c9290a8a3e51ca693d2de4a4a79612824dc4d8ab275330d631c4cc8f94133649c4e92f2ee57ca38b09864b4948c715e5185a86586594112226c2041cd1f5f44695a354554c924e2e4458648b511a24c4589129e49c5c929156579474cc4e8c754c3543991f15b2663548b95f2822bd3724e31c4e92925e51c5c98a2fe4dc0d6658bb2ee5ac618a315554c3143a9a32e22ec6198b2bc314be87534299a822aa4dd610c553c6d54d0cb192c689d14f3024dd7915b57c54d511330c95058f2521551aa4a4a999b16a55caf1af30c5d8bf51c5054b0a9aaa2fcae86b30e5a4a595f3169280af54d5529e99a3e8d816a2a43a8af28e47c4888d54c32cd511f2ae4e85686a976968b0a522964b4b90c3315330d631d67)))
(br 163
(k 0 0 0x0)
(br 101
(br 98
(k 7 24 0x3d585552be21c1886123e194249790b22545a81ca55a6656c8909f1c4644654895443243552326645c3291b18e6b479055a66354618872be2664aaea266528504d51125448faba26e2662ac54aa65745d89f13347d2505d16e54c428451aa1c4c29331862952905d0ab3244484486213e3245d94a19261a7a15e15e2944b95d1160f42caa646c5a8e517627a4ad1f18e2ea9180b4b49612569eb5a0e62945d8970ba0b5331694a4a1)
(k 8 23 0x568568a90972451f093534654569854a40c2549aa1263382568f95618c224b68812a42245096a8f89b0811564ac4d9265b87b20c2bc4b9712be15e5594a04d2a25351f3241b32ad1f28c54cb6a7e4f46484d0ae1843583094a354ac92d47c8990e12a2d4ad16a19c3784895e53d1f2c246cad97f19221c948d545c2d425c8722e618959410934ccb895529628caf8c91229189493f1924dc9e91311f4acbf055a6628c4a9511861125788fa5644c52d231aa4f82b42dca154c1fd331922bc328bf13e504918ab26e57ce511f2466382a4c929a1fc5f88916e58c134ad18631c394ab15d5445186310e0d545d1f13e27e95891abe29a9e94e0b24cc2845292b46c504ae92d29e948a0b1647cac95f24a22ea68b5af222ebd91318123e2f29697352c5349491758448c2952931c4a4a58c74f4bb))
(k 7 25 0x29ead94314e55c558629434a44d92627c176b7a5a0ada5a5d9860a550d5f176aa8b714a27cca97d2262fa729752d2674c29792c25088d8b71ca55c4f9552a2a692514349c53cb9a5e13e2469495e252142aa89f4dc2866195916e4bca8a7e0ab1d458d292a2a98ba8a786295e2ae4f8c30c65345da262dcaf8a72529e89481d44989d049a525a986234328d5056986648c50c329430c9eaa63954315e56466d2725e53d1f))))))
(br 155
(k 5 14 0x27a5caba629812661a4314ae95e2fc5b89eada28eb9891aae2449597d)
(br 145
(k 5 17 0x55d2718aa389fa163069d96718149cc715d34c2ed1712689851cdb2bc5392d25e4a49991b)
(br 133
(br 109
(k 8 25 0x32c9e91353c639430c532c618a14f4b694f0c72d453ca716e52c419274fc33c92ae20cb31c32ccf56c31c9b09eaae2de998ee24e24eabb0216a53c44d2767415b57c5a9b929a5088320a26c3b8b72de53c9f97151c2a4bf0638afa8e184c98bb4f43989126652c428b51662dc51d5b1aa5bc94a5a1362e2658bf0ea4149489fb3e2cca79260ababe28e5bac2504a19532e2544aa8932524b52b1574bc2c22d5472ba5f4a894d28217e9e8d52525eca991b26652c3986f1662146596f29e4ad73)
(br 149
(k 6 24 0x974a49e8912e653cd28d32de6045492d2aa14634c3997310a6045095729e4bd5f1764ec34d412c254ca38b913a22c99927)
(br 103
(br 143
(k 8 23 0x5b15d2524b42dd1b2ae59d4b08da96d192f2ce53d632960d2b69571222e44596b5344b48d88b29ec18970e525a6386aaaa44c52cc30a34942b55324e152156928b92aa146c38a696931c488a693a24a5559516b32aba8558ea0d261ce50ab0c361cc50910d264a7a2c65445754b29e236928b4ab6156a9864ae227ad98d519d564a6a76152224b192d1062a665861aaa2fc174b924e146828b88abac6554549160e6638568851121b42fd5527a5583688329e6a8429050b9554c50bf15a3549e8c511a2743b91b18e2a4658b90cb394b710514646c628c73253f)
(k 8 29 0x65aa69e94d16e5acbf99d2f25b4ab9052fa58c54d550b7a262dcb59632c254c65a9e2e2af8ab8fe276458c714646c4ec9e98b20a5ac494ac98123657c6a8ab33aaa94d2a22aa61ca693d13a2ac5c9512968997d4cc52d290899661a4b694f49c23c518b5226b4a762b4bb9532e234c9495131e46c659170b352cb59052fa534aa87756c6dcc994b35256cb89690c55748289e96e5344288bb02226aa96b2fa564b699d2de27a93a8211312e55ccb33a29c25c9e98a534122c788d112274638b517230c27a6590226c419b331a534be9593566758b155226bf8b79ab59c152354cb16aa793b2969f8ac8beaae9788b8cb252354b7a5a16a494bf))
(br 147
(k 0 0 0x0)
(br 146
(k 5 19 0xcb18b21c529a750cb795731caa8c91862e28d852aa65f45c96115b17e46c8994f16a2ed4716e4cca589d)
(br 151
(k 0 0 0x0)
(br 95
(k 6 21 0x1631a658434cd51562e44e88b05489720a314b793e1845c98e1566482d53f53c52a3e564be88d1922446a85f1365844e8b915644cbb0a1a26a08a18c746c5a42a54d0da5046288d13a30c5cb0252cb9947)
(br 83
(k 7 30 0x15d0e625d1f27e174a094f29a1fc6997111a5541631a61fc94996214a786d1069e9422a45189d16a2365b86998a2c628cb08971a6244468ab2ec58d592fa2e447c828ab324192329aa1a647c6a8b913a2ec6391b30c4fc8f88515228c648d518622c8d94f282ad8af9994cc25547)
(br 173
(k 3 5 0x5686f16a2a46a8d3)
(br 150
(k 6 16 0x2ecbb14627a6389747c2049132c32c5291e5c42b432d3d2de2cc9994b2861d5550cb30c6489b13a2e46a947)
(br 73
(k 6 24 0xab62c898b518a156a1a2e4b97b2c64ec5d8a31171130a14f4a8889394b88a916d554c71aa16e8d85b93d4cc1422b46287b2664ba52286828b793f50425c27d1f2362ac6a90618e47863899adeb984f9a665947)
(k 8 27 0x2ac05584f98e50a2e5643499730a53c4f4b944d5725204fac28ba7622eb98ad13e639712aa09744c394812fe5584f8a52a459889ac62142b49d94d2a25a8529a60d65194f0a7a7a31cbb23613d27d330a098e0f212e1cc890f69e88516a2cc684872e22265194f17658c8d96f50c314830b88892e66751714620c5a8971564782f68996725220cb98d309f4cca984a53d53d1723658cb796e14a13d25cab24457c7f0a52be0c727c5494f13d55caca864fcaa863afa18e3985491e24431d5309f2cc5d4b5054d554fc728a52de5f431d9b176414b704494a244aa8b727e18e5a8832ac2ac0fa548a527ca313f1562a65ba368f827a5d95727e684294731ca12e5585591f315170fe46c519926585b91335422e4f8c516e1fc6a8b911e0b525c3f996274c3))))))))))))
(br 143
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 185
(k 6 25 0x31420d4127a6294d1765445f8772b24ec2a4af2be63849a5252cdb13d45c428b3089a7e6593314e4bca1927)
(k 8 33 0x14f286286ae8b32a632cb6969282534b79510c51771b6545331512e54732e1a6638a797d24cbd96314f5bcb689da9a678b4aa62fa9384ed4f18a51d410535470f693827d475049d9420eea589d82aaa3b026da861614cd2b1272766185f4a394233c338831aa34c6185d98e544a58932dc2bc53d3b59c276679514fc27e324a08912be58c618b31422942cc870972bc4f94316e4acdb32c27e6794b2865f8355331961843a8bf29e31c15ec598a2869da2e0c70bf51c5798a17e8b8b92be274b095329a5f43546294d49ca596f55d1315f09331ca196d2d25bca894d282538afa5e1574bd2904ecc717e18a49d570e6204598b72be5842bccf0cf34c61c93b560db4ecca95f29a7243f88523c4a8ab9562e44ed5329624e2fd3f1414cc4eccb0a50c531c4886f16e204399b52c28b82851717e31c5b8cb2a62dea79272ed1325229d3d))))))))))),
(br 132
(br 137
(br 153
(br 134
(k 7 29 0x1f4c51361dc3d98f2ae13e9597345c478991562dc5996b1b651c314a91172bc27ccb0c557c2ec628cb24c9f89d06119610213e529a62a4578b50ee264f7064aaa468698c9196534598bb28c0de1dcb99472ec5195f1c65dc5b92b16632c9f89713a11759cd330c14a69a6e18d36d2f)
(br 176
(k 8 29 0x22d5f2ca2599d30613d9317613c52abe30c5b97d3b6858a30be4e48391b1661762be4e91b13e30c3a95e2d42dc2cccb3dc32c7f0ab2be698bd97d2eaa58b98d96dc2b4e309f15e2948b94d2d6324be8b336a2d47ba4e21624e51c2a93712a27cab99d35c5a9071c65f4498f723c3368ba7613e1fc698a69c62eca59472be296858ab90b32a45d370e349c57cb28ab08545cbd94535c468bb90b28e5345d59928a60c1026b89516e38c5a8ab57cb592b2362957308590745c57a76bf8b28a2842976324d719624c9d89f36c36e8b8cd94728645c30c3da7638cbb18349c28a5d93e1fc2dcf7165224184a90892ca6d85a8c311e4987b88b9769c86da367785b828c9d28e3dc8512a24c3a8ad14a13a25cc315e2d4718429b63bd3f)
(br 200
(k 6 19 0xf722e55427c5d1571bcaf8619de2765a87797624c57c9f96e11732cdb9922d64ec65a362cc2a50b0c91869385d8c32742244f52712e6d88da5e15b13f5541456527a4aca595657cd7)
(br 206
(k 8 29 0x36c156938630c2be8c0abe1520a8a291727436d3b06d6b424cd687a09a8298a18a4c87d15a1571395546a5455f45159911e46c829ad2140695559528e5accc9ad1b25d49505baaa38c7b89313e36c599752724148d17568413a5d44c8d22146188f3422548d8910fa5a82685da0a4084a86991ac68ab845cbb1b2b195f2b65289d41d932c65ac4f8970514e45486910224cc58ca89a1463e8b335c4d8a29961565285595b34c264db0a53bc2ad271454145a827d632d62a49d97d175132d887d1020fa5290538c58c5586d10aaa94319346d65)
(k 7 19 0x13b15a2ca7b8a538c2bcd32162cc648579ae1aea184faf624c595171954dc9785f5372162ec4dd1720e3dd3715e2d4628bb0e64f93b15726e15e8b9071763dc45c9f8d35f4ab1170bb20e6c95a1b25f48382f98a4c88385a9ee51c42cd724c11e6981f9ae57cc310746c2dc41c9da8a778b58af1865f42accb1631f4e3554362b293a1765f46b91b27e50c9789d0ef514db)))))
(br 145
(br 123
(k 7 16 0xa53149f0bb2bc27ce30b74fc5184a9520b73143a973192b68314e31fc3143093264aaa3a89125623c5d89513e314719561c63243f8933022ba639b21322ed4b0bb0a51062a45b85531c4fac218e59831c5d89f2dcb50244558e311ebf8fe164468bb0771c64f8b509928c4ac4487320e38cb718f31cd3)
(k 8 29 0x55ce363c549431b249c519632d62bc6584f8631a65b98e18ecf97f13f53c49cab16629e2bc9f84fcc718a34cc78a2a9e2443794738c42c8f03a9c64f89595658c2b5274dc2dc9d07198e5542653f18a364b59532ae24c9594b2862ac6598632431e16eb188709942cc71662bc658629a64ac64891087274559b62cead8858b998e97838c4a8db18aab8d316a214549452722aa4e4a9b7226ecf89792632a458979462b6d389d0c551c4e44f8a910e51c69ac61a655869a9618e3252741c32c698639c64bcbb08387131c9b93913e5944e8c91462cc5d94b1a621c34ccb4ec31c62863a8e434a98629564dc498c916630c3786995e274ad88f24e4fd17))
(br 149
(br 123
(k 8 23 0x439de34c858a327e26c5796e0fe3e82a93e21a274b0a2e21627cb312221a204750831de4fc4f86c96e204489561a62ad730c513a49cb505598a4fd3b0af27e1f4a39ae0b745c5995313a35c1bcab29e1d42bca528e5d82ac6f2a4498a982048727e5b93714542cb185795635c9e81f4b71fc53c578be2ea4999619f0e68b8ab2d628c274931661464fcd702d21a5487d0bead628c5d90d18ab284b8bb13a2a49e90227e9b8a51451564dc868a9b425944093d32cc9)
(k 8 25 0xaf89f12e5ad0715e4bcaf89fa8e2be938bea2e29649ca3986628b29026445cd3d11707f275612a60db3151b0fa27e25eb992615610e4fcaf85d8d32ea294b9a361925785b4ab15c5f5d131456d45322204a99472c27782ecd34ec59c53cd32c616e9f96b2be4ec97824d9b2acc086b8b320e2952714b54c324c30ef1264bca38c346cd915f1562bcd599730613f41d450af46ca98db29e658a28b72c632c93a6e15528a53cd313a57c2ecbea5e49c49c6b9b62d432d53093abe4bd3709f30c5193f42c5950d0c516a36426e51c21d7f15e554c527e18a7796e2b44885794a236314778b730c2dca91811864989f9961f42dcd30c342c2bc6993e4ece3))
(br 101
(k 5 18 0x4f9526b96b18629453c9311724442cad1b641c6498d2c61fca586d9c62ec7b939)
(br 147
(br 123
(k 6 21 0x5d44d98a2dc64956156b28bea8e21c2e88d0c52644f877864976b086b8c56a4104810c92cc1f4a50a5029a2e628b0956ce85d94719b4e4489c70fa2a4b09c618a4a8a98e32d435c5da7a27a42d37)
(br 113
(k 6 19 0x2cab198a2543b8d927e30c2ecef11e25c578a98b29766382acbb18e528be8629b666d390c31d42a46c95a0a22a4ce9611761d49f95f51c2dc51c5b8579de618ce18a8587d)
(k 8 33 0x2a4b70812ac4c85b88131ca91ae2caa1840956264468a78a218e1a87736c1aeb2842ac221c3689911aca835c4c88f2a6629615d42ac4289126c20ab68aa2b4214b30b29763a85944893915ad899b30c4a8428c320a1ae62aae13e2eca50afa7a51ca30a19325344e8b714d28e5d9612d45ac5ad5f27e4bc468993024dc670b09ae3e830d652c227c488a928e18abe95312a2b5170d70d74f4b394f1322949b8b32361ae638c31362d4af05b93a30c5d8c53240db315650ce2bc8d95326e5842bcc316755c5487d41c27a1050ce5b95f19218c3aa1651c4c85592f45c2ac4c8c728e30c1fb0617657897b2e4fcd70fa1ac528b55cc20a1d44e8b286327e5595326e2c2be89b8ab15430c9517d18e628a5a0e6b8a515a6c8a98db2c24bc4f88716655cce8b99560c72ac9795312a6c8a1a36534ef)))
(k 8 26 0x15d35c5748d83f9ae27cd32c62745493f2ae9b8b1ab6574d328a2d427a6996e1ae9f84baae26e5998a6b96e2d4488ad1924fc598a342c58cab8b312e4986b9523bc2c65595f29a25c5b834cb742c4f855a0e61c9e97621641d3b16317d30e5d95712e4e8698971523245689d3228d834d5b4352f13f1472ba9b9c60b7147554a997546c598ab2b62ec7789f21635d8115b16a244699750fe18e2e6ad8b528a59c859532865d89f107152ab85d95e3bc42d3f30651c8295530238cdb18617641cae8c713f38d650bb52c28e704e282d14654ca285d314ce89d20a5349d95709b98a664e498d13a2d57d302584aa9651c69c8f7))))))
(br 149
(br 123
(br 101
(k 8 22 0x45d4f2049b89496a2bc22e4ec6f43445cc908ba1a628314731462cc3485a15e288398811d4152408b78b71cc3d8a318c102528af67c28a4a4b715e4dcd90b729e2bc53c364af45c2886302b4eca48ae0b753c2ccaf15228d050bb14f0e62cc6490d2dc931ae16e2944093f33e58c128911a628c4285196a16a4985a9661468290e0814a4869370e63145782d0ea3f852c7f1072dc6b8a712a294698948c92bc5bc18a2e2ccab08113f10e106559431269487b29e7185a825c8331e67c428af2de9486114f4142bca327a1666b89f98a25255842922324db)
(br 105
(k 8 20 0x45cef4a4215451291fc4a43f89329c14336c9f22e5988bafe28a9784094553c42d3708128c1b64f84f0c25d44f47516a4c86552954c6285a8204db2ec628a3434254aa89923451ce306049f0fa1b445902176338930851fc778c520e28cab584a38d9276554398c525a67c67cbb2da2862793906a184a98a325e918ba96128a1fcc090d14f13e968931455f42cc3faca2a62cc538be09eaca94ad60671fca98992ac4a4469de1292ed071532d4a505289990294894a8a0e6ba851073264166bb8ae2fea984f94f38c5950d086aca3e853c419021ac13c7325e094308b521caa8408d92acb7)
(br 98
(k 8 28 0x15e20c9c85b2bc1bca513a25ece9432ec2745294e5a45a8b485596e4a858d2f42c28acfa9e0ab2dc9b09b10d2bc939053064cc3992e22e5248b0974fc2ac8688326650c9f0d91fc2ac9903196e264a982d27650c548752fe3245794621643818c42c732aca18871461566494735c13a1cc8729251c828a7aa639655835a460deb9852a5e1561cc9915528631a8694529e4bd3b36c4bcb5a6e1812ac4c85d25e5aca3815336302524db12e594319452864ccaa8b73bc60c778bb27616a4c85d9561d4164d91272c652857a9e2764f8528a790e32a5796315260c55a1a414e3)
(k 8 33 0x54c6496516e50ca58a529251c5d51712a554a285bafe2762f89326e15e86864a5e0e219d290779765182c264ade4144389514a5244188b1465fd0b1651464bd231231569f820c57b0654c8b88d3724dc4398d2524154f1231fc1de1549b9924f8858a797648cc689520a4a44e8ab14a4345b96626c718b504e8af5949196925a54c7190d2ea524b69452aa2cc2953d09d154c6889252254828b50b29de634e78912921561796d25a4f41ed7528e2dc294af1ae165584b693d02a2cc17a0a2ea294a493d1542ac4693d25451ca593e14a53ca38b543460d4516f55428a3784fa0a60cbf89495e11c418a3296b384f93b15e515230414d71bc61d4f42c16d4a4632ea978205432165142949320a2dc49d2d1462cc488af0c1a4e718b2a1a4b9766d8858af16632a5b85114545c5393b12a414948a51c66c899))))
(br 119
(br 141
(k 7 26 0x358a332254cb598d26625c3797d2ec4995515e2d44cca59653362a4938975d4538991c60bbac6514839271265d92936c4385b15a15633ea58594b50d30ae538949762ac58ca52666d85186712a4a42542f16f21c4996e0a35d4af0a52e654cc195511629c578932664a4ada2e6293715b0bb0de5144095b1b21d4d389b156b299228a3652f)
(k 8 27 0x3894b0b66d87107118c52cd725e5f454d3325a5144b8192ece886190e5d42ed47127052a4e4fc439b67188394725e6985193358c29eb28a32e64ec36d5b12958436d5f17558c38d491612922ad530a494338d4b0db5142ac94a0a4bcc50a2a965d428d6336430c30ce32d45d4a2853aca414448d925e28e4a4448e31a6518c796e21c35ca915a2d4810948e328ab697d4dc1a7364952ca41424d5b15a1766286c8fe2444b86b9520399b24a9a61a6a38b28e221c2552915e2d428a9489498a9793745c1752ec9692710e8b93328a24c5393712e2bc6d96532441555))
(br 131
(k 8 30 0x16a4394b16e1bd1b0db29c4f8af2c614e6485194b0de5ac9d96313e65917292645650729b6409672a607f52c2b98d28e32cd915f28e58c48ccb2549b832c314db1262ec6a54b594128a914a1545a9553222550d050cc55949d09535c6452f17d08dade33a2bd3f2c61768689d1ae5a56512a714a39530db51497a522ce4fc6b81266d8b52c2b284fca31a65857d4a4729550db25248c950af2ec2bc5da5e51c5846ba962526c857a2e0c332d1b56c2ac5189b13a2ecb594718f1462ec4e9864dc648658fe2eaa586b049946698b7a7e998409292a622e9b94b0a721c595630b4a526289d1461295bcc316936c30d3b18b4b432cc94f42745d87f13e13a4ec559492d22345498d0aa5d450ce5055294594c527e5f4db15e54c5a91b1b24dd27)
(br 133
(k 8 28 0x3025bc548979b2176174a29a66549992a5545496515f4144d8829662b45a88b0fe8b85b98a13e64897a8e2be2ec6454f0ea5d93d0d35242e8ad17d2152f12f292828910bb1fc9689ea660952eca90bb22cc08971926b85a83f9812dc6b1812de64c5585ba5e4388293d1966184c8999633262dcb989b1222cc4b90513227c979ae324618cb10e4b45a9b6036c81584a989526e2a457c5da7a4b4be9ae2d44397f49c18635cdb1564f4bf92f0be29e2c65252f0b79b6af86b92e26c57cc32765d88b16a3249b93a14e5185b8c34fc06f34e5fc9687f49c9e8cb1b22a45196e34ce3)
(k 8 28 0x2ecb35bcbb2a650c4da0a32c2dcaf29e15e4f840873174554c92fa2b64f4b98c9166978a9a8e1053144e99115a2cc5d94b38c3146b1270fa5182dd271022b49e8b3196324b389f1464bc8705d84a85d2dd172721b2a596312f2ccb282aca721c1568b98a1ac519a61325a89b94a13a21c2e96f16e1ac828cb24e2d4bf8a315e618415371869f816e628c305b21c2f86f0c69384a95e09d3150516618a64816a9398a204498b33224c8ab1a6514aa9731964ccdb059d6d16d654952fa634c08c32c221ca599127a5949f88514a2d4519051b6948829170728c546c3a8a532a1ae4c88d8e21b6828c92762cc38c872ce28c9ba4e34c9793325227c6c93d25c86923)))))
(br 134
(br 123
(k 7 30 0xb54a4db10e57c738a912d2ac4bc7510a254489451662348b95308bac616a9794518e11758c9f31a698af1435fc9f827cb34cc54cb708b9766580eab296b33a54c2ea763428b84d25e0ea4e99214a2ecc50db51c5b432d454e44ec63cbf98e0c23885d92a2744894710e2cc628d328a4e4e30c955421537)
(br 170
(k 5 15 0x3065d976c686112a1d42eca32c634c59d3348c4cd3f12324c134ef22e2669b939)
(k 8 27 0x5a838cc313e14f5bcc18cb2ec28e7198e21c51cc939c62a4610e8b8a5a724dc6546d94927645c62a5e4b4998d30c912f0b72c2594584db292999670a7b36948a32ec4bc2ed2927c9b8978891335152d117051a524b4a29a69c8b298e2522b62553330c12a99a8e0db4ece33bc4cc4cc1ad232c6a581d4954b49b8a6a5213e4385d19b2c6518910bb634574a2894afa634b085d12a9c8b194f29a52c4c89f16e5a4a294317d2ce999491ce9789792d2364a4a48c313ee289992f146634a68e718e4b44e8628c7154c912924614661a8e0bb14b4cc2ed7f28c4b49194f2864cd6310e2965284393e10e8b873a8eb28246628b4aca4b4a2976336558cd96eb98c72964ec719492be54cb096f31a5a95712925ebf94d10e3068d89d92e12930d470bb27425e5d9462462945a92d2446584a4bb2ae514a997f09148c8d8c716e57c439a62b62766299225a5f53936d07)))
(br 131
(br 139
(k 7 24 0x5d8cb48ca3939286314b72ecc315a1765798f2fa324728618d71522bc584b395515ea28ad39c5a8a294b2725f4c799619630c9b0c32ac39d530d706b2acc509548d331334a45bd3727e1ce4a47795d4bc2049783592905d20497a6625221d5314b10e10e949a70ae29d230cb4dcd31330d709e5d93a2be34c3144ccbb28e514ce9552d22749527e4dc94a3625e5949195518350cc7)
(br 141
(k 8 21 0x2bc5554d1322ea438a3a8653caf8519de49c6384a94b38c9f9370559de2c29d8519332bc9b9432aa57c55499a7e26628d530ab31d830a989929a27495156102a498f1de49cbe95d2ca4fc9bade0fe9494d1cab28ab1322c29488712905d49d91071b06aa84798632c49c6752920c57494a763222c95316f3069f84c92951c2aa276b29c6176b78d3156a489393b1a632c9105198a24caf88118e1f45494d324db14b1634a4aa8951864fc5294928a4cd5b)
(br 145
(br 200
(k 8 27 0x2deadb962b6ca8b1b4e5d469d3b13a4a42bd611af60c3158b0711ee252438b799258c4e8e52cabf8ab93b6b45bcb0b462fe2aca31832c2d885bd5b2c65f5730f72de338a98a9aea4a85856f24c3dc59464aaa66c568e513a28d4315d286978252cf9b6554ba93b1963645689553c4ec5588712629c738c30ea2b46c8b78db2ecb08c91962b6578b992a2b6518ad96f2ca6dc378872c64bcc189f1327b8ba8f74cc5bc4a9431ee94b1e2ea50d2d15b286a5828d550a558c548ad1ca1b25b85bb061864cc5199632a4e52903f9c6bf853d6311e5d856d5d4bc21c6192d27430c658db30631c23c8732567)
(br 206
(k 7 13 0x5d9291c628e2ed8f1b214a57836cd315e49c8525e1a69986484bc772ec5a8990a52dc3249f12f49cf712f17f2c6554a38d327255cdb1ee628528184a51b2ba92a3657531a0d4ad84d2aa68422443a8a1764a92913a46a722ec3687d05a2d430c629322b41fccb0ab3244a86991a31ca3)
(k 8 23 0xb28e32c66d8a915e28c2dc638628c67b8aba8e1565d84c8ab4cc31c6558f4ec2fe7b8c218a7443159528a2acb398125413432c8901a47186d5f5991326e46493b3141697528eae8448449764684a8f713328cd90e712a364568cb17616c6484fb0658c2bc7198e28c5bcc196b4dc751392ea5f4c68c72b62ac2dc649ee2de6d86da9ea9849c9508736c9b96308751c638a39465ac6cd3b08751460cab14f56c13eb3a660db5744088f2de0b44685d0251ce9c94f0ea254de9654a4bb20cc716a24c6d85793e272b289d10e31e9389d8af324ab8bf8fe13e5b84f9b20fe3086d9460fe478d33dc2c6ae96529ea584cd751ee52c55aa6b092f)))
(br 170
(k 0 0 0x0)
(br 155
(k 5 29 0x2d2e28a916e6f529332634ec9b51222b4c59c135228ccf9833022d4be99d26650ca6949192514728f7)
(br 148
(k 8 23 0x127266146bfb2a50c9696716528d630bf93e438ad27251c6b8bfb9a2b6e084cd671b650c9f87502890a1d49caca1c436ca512d31e7b827eb0947302b1933634ccb6a36ab485292a1b62c6b3a9a5745945d8932fa2dc6382d11a0d463c4e4930fa584c095d294568d728e2c2c689c93a4b59d04a8bb59c6997d1ae53ca393351459c5945d9632de5a4bf8250a2286b08a936c1864e4db17627d7d17d5145b8ae97d2c6a389526662858d912ba5152f0584cda76ae8d329e534b79432d62bab48deb2216f50c5b9b519624eaeb322c2c6850cdb35c4ecb492a2b4a3a7a27a32a35c4f4c558553)
(k 8 26 0x1466489d0e32ac594a695f2ece30c928c584f716b1cc57d6313d14a154449022d450c9d27e6d8ad0c92bc9784b5632dc36d7d059cc5192b19612d623c9f8af2ae4bcb9ade161315330584e538d531432ca4cc3a88f35c2ca2965d94d36c4f8c915e35cb088f25ea782ca719431de4bc9d97315e23cd389f2fa2de7b9764cd490bb2662644e8952861ec439531365ac9d92f1923dc779b214a3bc438b71925f4518d70d754cb589e96f28654c4f9b613635cd913d1c64e4be956618718a90fa0deb782ac4c855ade6d8d733a0deb394950cb995301763f9b61ac4d8530c6b19732d62acb70b728c4ed2f1b20a31d420cdb30cc7)))))))
(br 119
(br 139
(k 7 26 0x8d92f58c9689f11e4a463cb18991261c44a95618a9c8e728e176998a914935c104b315e25e648a48f726c56834d752ca314871615145844a8f711e5a89796e2caaa897a6e2768282ac6b12a4a45689b15e24caa92d09b414c3)
(k 8 34 0x52447851c870bb16a6d8950fa2a43385d922718719b21765f4578b30bb36cab05d9124f8558559c69c8a98ab1866b81696125e1f46bb5230c7196f0ee5d89f1122cc9788711625c286619ae36c7b8a920a2d4810db16d2eca699b14a5fc61a520449765744788d1322954309538c4b838cbb39c578b50ee1c46c8f725e2cd731052b42ca6193613230cc749c5b82099234c0d8a865d8990e66d8b32e658c438a1a8e4bca98931362b4648af20a3645b8d327631c9fa9e56c41493a6e514aa852412a9d893a522d4db0b512a7386d9494ccbb10e06da66a194f55436ca79922b40bb595270bb50c699551265189996e24e6395b28a29251464a5e1c64cd3746c50c52cc31362b44392f15e1c6638b51293dc6b8b71926a46993f266534635492b65152d))
(br 155
(br 123
(k 7 26 0x2cc36462aaa54ca3891b76324b48c0ada57c578e707531d550ba5f4a995b28e324a293928642cafac20ee31d2f04ca8a272628d332ab9834c6295b28a5ccb09930e62a457a469994f062afe0f6aa94716a13e9d9332c657ca79c60e327d051054f45f4910c549c266558932c650ca392f2b628c579452aa34cd719532c35d49)
(k 8 27 0x1ae1968d816e4fc25d4f46c568a92a68293d2de1cc6b98e2364a88d88d96e59c9e88f15a32ca302a50531ce7082a369989e885a362444f9332d60d742cb195f2dc698e32ac16e264a289112a34ce318a578518d30cb46cb321c5b8852fe53c9f85d0d658c998a70c72bc3a8930e529432d9f12a46c559450cb39d2315518a6ecd699f2664a45589528a9c81ccab1a61dc4d89115a28c599491ca4ec9c96315e50c91a5e04aa669e8c0987196639675ec4149f15d34cc185d16125434d6929e85899a8a1964cd5b16750c27d3b1334e4b193f0e546c5142ce439a65282247309e9ae53c4d9a64ec4b8af152244569392c6978599ce48d1708714629e9784a9ce5a82e6598ab18a5245489542ca98af2c616e9986b1465f4438a52864ec5a831c918af156729c646d2712f1464cc9e93b15649c554ae8ab16645c528c546cc9))
(br 159
(k 0 0 0x0)
(br 101
(k 7 39 0x2ace730650c698f70f742ca497f16e1265d975336554b78a5366324ab8f745c3f8af28663d611c69e89e98e27aa79812da63445d692fa57442d63085a7a674b698115a324da97529a53ca498d2c62d52d2d65144a435d3314a2ec858af1ee34ca487f56c55c968c72d663cb796d28a5a4ae98129653cbe8c912630c73864b36634b195554c5187b9b610b27cb78c915e634aa95f29e674b58db2929d837a3618e91939)
(br 173
(k 7 22 0x31caa94706b97f4cc7b89798e2ca9687f2d628ca38e34f44a471a162ae48cd30948c725a58c4d8831ca34c6493325ea18d72926da2e2ec6398129a39c6494531a674aa96b29228c9c8b51b634c9dabe1863dcaf0d353c31d1b)
(br 113
(k 8 21 0x9198e46c8287f0e72ec72a4e51c5188f36c31cd91233143141bcbb29e4a4519ee16f30cb5955236998ab14a918c329a58c4994b1465244a8ab26625d2d1b942c23c3f89d98e11e628568c751c31d4f25a42c828911ca5553d087236236738d913d53c9685296a2dea4848d271fc31cf713d42ca713d16f3dcd30a939c568628de15a8589112d30c828e509a50cb5a7a2768d8d30f72d49c95557c18e918919ee4f83145dac65bc5489325a30c2ace715a4147296b2a634caa89f2dc49caf)
(br 139
(k 7 15 0x13311e42c698af25e4b450c7398e266a982ecc927451d2916f25261830cbb11e2bcd499b0de3145b9551923dcab12f0e550c2e6b08c94cc325530c54a450d5d19521c30ce7063aea968ba2ec4296f266087214b709a274578b3156395650bb55416e938c7414d7)
(k 8 30 0x2864ccb797317305d1ae4089d1664bc35cab36c3a89f2ec7b8a510e1ae6494f39c2acaf17328661857cbf96f39ca494d2ba5a4b698d2ce53c949b21864cc9b061a864786b94e938c71333142ca94a5a54c594628a596916e49c978c53dc9998d12f2cc7289115a0b749c4688f13227c6398f15a18ea182dd275cc2dcb30b724c4a52f35c2b4978b706d95749c639526c45194f1264cca1b161ee18a549921290db2ec4895d18e6b98b2864cc498a51462ccc30d70cea484bc8119250c638639ca524518931865345b933166294ab06396b15a1545b88514a949492664bc24eb29b696866cc351c3dd5342c30c17b58d271275854311e0e65795f31e52449c4a54359c48850ca49cec5893a5a1765686d9ca2ce9994f2a69d8628b31761ee9d9772a657c4d98b29e2bcb794328e69955))))))))))))
(br 137
(br 130
(br 99
(br 141
(k 5 15 0x9a87538c24e5b9061c66189d1661865d84c98a186818cb1aa2ac528718bb36c264ad)
(k 8 25 0x34e6b83e9c620e5cd454bca986a8a929a0a94bc7d55c63d4b0859aebd8e9a6e18a4f8bb26a514a515b5745995529a2749b8af4e442dbd10715e42c2753b6a42763086b9b25ec4b8ad5b429683b0213e2b671a9e29e6584f93924a24a5284f9963554707d21652ca7aca06b90752c719933a2c69b126e2bc9a84faba2a4295bd1aa6a4b6a7a3021f49f8af36c13e978979b224a55cbb27230ca595b1ae818ae89f98735cba9573024944b8a91062b44e84f9761aea28c7a9615a2ed030579aea382bd572fe40c568bb30e658b2945352644a695529e25ebfa7213e364338bb27a55ca396e8b89795715625e6293927625ca588730222c618af0c5594ef054a1653c9e82dc510db2a43e86b93a1d5631451aea393910b27e5686d8ab40c2944789f1865d89f91612f58c9f89d16e51c56a2e0a529ea3aea09b3646295e13a18a6b9aa3bd27))
(br 93
(k 8 20 0x62b369e8d91456c48395b1c61b630c4eca94cc36c49d0755c5288393b2be3388392e11e2dd0b11b05327ccb0e30b3b366c9571525ec4f94d16649c8589724a9788389f24c36d0328614740c83a2e22e1453625b95349c2bc8595655ca184794724c1fccd9b115650c0fe408ae24c9c8910c25286c5672be5345593d27256c4b93b2ae9782b64793a45cc335c38c45cc08e3154205252765944d8628ce30c578959161c619c498a922e22c57a662ccef)
(br 101
(k 7 29 0x718d927a295330c246c5989315a42d370fa1ec378614dc8589705623c398932722b46293d05a17c4d8692a442842d372c653c618610b21d49d94755c928f329622c2bc3149f30e54c6d8c314a184af94f10e4948d8578ea266b1862a962dc2585906d2b425c9310a42d072061662dc3f88d1561b25789f12642cbf9ae0af41ca3)
(br 86
(k 5 15 0x2bc8d8779c62dcc311b28c1287310a1043f88928e2944b8a9)
(k 8 31 0x4e98128e2a90713e36c6b9aa0c4939390da214b28a90615b47992513225c27a2a84e8ab1842dc5acaf29651d331272666d86b8db4944cc5791616e4b8498db2a42dc2dc4986f35d6d01896e25c498db1042ac718b71ae2bcef1326281cc6d8d70e34bcd52721b4428399524d42bc4da3655c4b89924ea284e8d71061554cc9291b2ca20c8394649c3689f1e62144b8a91f414c9c92709b96e10493b022644584ac58c730f621c9286f15e23c18cab2dc0de4dc5596e0de4082d0ea2344a93a16c459ae25c2bc5189911625c9b13d50c549b20d72dc7196311616e5587d12727c3f93342c15e19c9b98a5282745789b2662a4c512e42d172060d92164e4358971b62a527266598910e32e2554858d91663cc5b94b08f27e6b85b9461ae52c5f051a7e4989fa0613d16e798db2aa52c9c95b12638d4f0d745c38c9f1650af1225e41594b0c221449a66778aa8d946cc3)))))
(br 134
(br 123
(br 149
(k 7 27 0x8b8ab33e25c9baa6264858930cb3cc54ce30b495e2ec0900959432c7f1336542dc9f0b515e354314634af32d7f0ee2344dca30cb0cb1aa5b8a516a9f84b8b50ab1fc610c913e15e5b91222e594498a316a52c998b296e11a9f85ba1658c9b877236265731350c52dc548b524a2544293a16e53c4f9660b49024f85dae62fe5b85db3e14aa78cb05d4fcd314f27e2a64fccb2d627d3b)
(k 8 24 0x18e26c9c863a6a24c2acd515e11a6588580fa660ce4e96e1562345b9c61de112698d516a156628c250c52cbb0bb18ea785c4a78931844c98d16a2ec4fa760e3102559251121645a8831322dc598c7176518408cb27e798468498c228c798d51de53c9a8e309f2bc5496d176244b4a8e15632c224a30c2648658658a69b82ac85a4a2ecaf8af1c63cc9b89f1332cc648ee1acc50c72ac5489116a3cc184992be3bc598af052a7253c5d95534c4f8274892dc2941d0c709d5a45d8af1322144a94f196314530613545cc4c8af2ba0c7274b71251aa2bc53196468469922722ec6a965139314408c94ec166998ee8b95314719615d5acab1922442995f0ad956578bb9761763d8cb8992d656cc69692bea78b31253cc24c4ecf338c2ad3314f1925a4b7135176314bf8b32b651ca7aa615e2ec31d3b1dd1b))
(br 119
(k 8 28 0x26629455912629612a64d49d88f044a5e638972ec9f8d50d227c2d4c098f18e45c5296e112a384490e12e4884888916e6d84cc890e6534ad88734c29e594bb2cc3e8595330bb314c306a98a2668b96926a48c5195e04488b0da27cc68ce22eb294b29e5dc45d4715224c5b9692a63cc518c712f46c5cd252ec9b06487514a4ec5784cd171265dcc32ec5493f1562d45b9232361fc518a698e354698871dc28e136638af26627cb514a36c698971562dc36cbb1b516e0ea5d8c712aa686d8e216a4bcb188b28e2bca98a38c25941c46f0b66289790e31e34c52cc748c21c31caf30ce3)
(k 8 30 0x3541f41f41f41766d8962889b2beb9899146294274af089354b71394ec16e5d8ee0b738c8709f16931485a8e0e32d49115725c2bca90c221612b42cd309f5946a9550c24e4a39630ea245370a31324985946a9252b62944d8992dcb31922c22b6b98979694bd5d0c2719430aba5ea38698af1166d85591227e188979260ea42827e308ea658ad9732aa8d871a9e2744b84fa6a28ea58aaa7608336c69a4a32455ca389b2ec13e699474dc60c439522d656c6d8d311650ca58ab0e34fc5d8cb89d4ec5cc9fb1e4d4659374e442d8131c27e719860b73145d98121679830c42cb70a527c9c8c7246698b29e613f42c6f16129e24a234309330de8588930e4e45589d1331dc648f324663c639760a52ec3998f156204b489d1922cc42cb716a2a43b8871aa31d2f04acbb0750b75f45a89d0be4bd0b0c2354d332e31427c9b0de48c4c8799562a4638fe19647885a8e176234a395e18a30d5b13f24d17)))
(br 146
(br 123
(br 99
(k 8 22 0x1dea5ac6554106b18838fe21c264a393953c598ab95e0412ac2d0552ec2acd7604478b493e1352ac6ba7e19553c8b90b16a2bdd105b936136b8851d4f21c8d2e25a46284dafe554ad89f4e43bca305a4ec63c5ad7f1de5584f9ae5845985ed172bc53c658b311e2ec9f93b15e2ea8a1762ac579520de0a651c1fc9b2364185793e13e8587720e13ebb84fad615627c9309f13a9d84fd391de52c4e49f29e51c598b51d404a338598a31d49909f8ef2acd71f452d3d0b085ba9e41c4da722fe41c919452ae46cc990b1263f8a391e35c4e4b30852d42dcbb1473bc32c599472bc6549e8872d25c46b8af27ca5)
(k 8 27 0x1763f8d719c468349323cc4389b0c527c3cc2ac799392ecb712e28c45d3b02dca51e635d7d3640c2529960cb17655833a9ec087784a32a6044695e18124e1dc2cafa3bc2acd737a22c20cd313e1569c8a21562ec930ab13627c4988113232c5d9661661de5d9270ee53c499220a616e6586f14a22c4f848c732ec4c85108724c1de559ae196364b30b71b23bcdb9271ae2ec448ba0cb3648103f96e26c4581c9460d919c5d8a332c7784c9a602419c8f0971de364699551461965b8ba0b72ac510671766c44f9ae62818c2c9071665b82c9a624c1648d1ae4e88b84f98a57a8a50c5486b8658ce20c4889f02f9a63bc579662a44e9271f4274408a513e264598cb2d451c798314b757c5797f2763bc3bcbb1661dd1b))
(br 133
(k 8 18 0x18725e28a4bc36d5f28e274d309f664d585d8d305598e2dc33ae652c5f565302b18c7869abe4bc8f0f32bebf8a290727a2dca98a9b0e31c971172962be4bcd32fe58d7b052c7345cd351434d0728e61c648a90ae2047995316332d4f0c329657ca304ba0e45c57c5d8b735c13a8b96134c34c9f0db2a42dcab063d6136e2b4b397d35cbf90752c1fd531810c51123023e93e13e5289d28a4bc9e8cf92e32cc709d1b613a6389f1322d4558d322e32c5291eab8c791719b60435cab12e13acf85b89910e2acd90d93cc30ca295357c176bf8c909d25c2886b96ec391e3244b999302314585451462645a88716e27c670c711ed586d8a2afa54d4f0ab9ae9786389f5cd27)
(br 108
(br 119
(k 7 19 0x1a635c5d8ca8a51545945296e0a92ac2e87363431452afa15a52b366c4648bb2862a4c710729e6548b93f2c216ebc92626493a362b48b93f1522bc4b88b60c15e2658116c14a8d92722e22c2d85d2c2324810af94a6048f0b712618e648fa14a2dd470ab1ae0ab5e4a792b15a41c9d89311749ca507d2bc4b8a9272a985b8c90733025d8af1791f4698a38ab31d451452364ec698a310e2bc5594724452c9394f15a174b3)
(br 107
(k 7 18 0x14b28a3b85d0824ac1fc810815944884891728e9e8a29470ab15c4994a29615645c3e8994fcb59bf1964ecc70abb06296a391e095ac6af85b1164ec5797625624e9ea5e2be5146397d11ec08ca85d94a15f51c52c8f51452cc70bb4bc31d3b0bb60c22ca596b3064ac9d8af54c51cab92725e5a53d41c165294851222744c95a4fccc98e34ca296315a54c5781748f4e40fcab25627e40c9c93a2ee4f57b14509419256a8620e24c7307d4bd5b)
(k 8 26 0x8d8398fe14c408a511b2ac4fc4fc598fe5ac9d8ab31c3028b81cc3f9e63e9b115229426cc72bc2943ccb723c22ea38c32a64b8b283ea4e2362082095620445c8f12725c52b061a69e8698a394aad858d1740c65431cb189d40d2f0698c516e554ca93b176638973062a4498ab16628e2fe8b9615e49f92b19249d45029e8b98e699552562cc56893186324799960af49c9e9572c652c4591b14626c598bb2b61fc5292f152214658ad12640c3992206f56c1f8ad16e9f9750675945fcbb23622c24d63053cbb2064fc2dac646c4d96b11613c7f31c9795f30616e53ccb00f98e4b88b8a919630c9391b30625c5d95e51c0ae30c5799643856cc325e1fcaf8c525660ca396515a4e84e92224630c58d5f25e186a39b107360c31d170b727423cbb34c15e639631a649c549694f507)))
(br 62
(k 0 0 0x0)
(br 93
(k 8 23 0x9eaca66cc72e25545ed6115e25c585990ab59c658b195f1568197d14b54c06125c579631a69e97d156ab80ce9d94a584459bd22e34c5797d11e54c4ead2175186224b48412ad810f314f4ad1b0294813bc978af29627c658349a623c64852ae246c838db11b57c46cf351c36ca399516a2dce893511a6f4b08c727a548604ab0f351d3905793a3248d8ab0e627c911231ae2bca39530d745c45d0313b34c2acdb14b57c7992f56c28e838604d720634d1711725c45ccb1922064988b93e20e6d86bb062be9392f1173bd45)
(k 8 23 0x18e54cad96119263c9d9712ca55c5489f8c095e1e615e6b8c30d734cab18b32c2bc9f06915251c8f0a94f42bca512e1ae27c19d071262ae2a8af0af60436d4f0a51b64d8b18555544bc871060a936d470ab11619c6114758c3589c93b56ccc873294518af3022d4d317d274c712732a57caa854ab6e882dd2b14a554ad8831921a6638f346c4ac338cb2f214a4988313e4bcc192722e32432a5f42e8a341c56d7f24e6ba8a05595e20447947594b999518112e51cd316a1564eca298e16531c4098353cef0b715b41c4ecd716a2bc28cef1963cd5331454c91))))))
(br 156
(br 123
(br 99
(k 6 28 0x1f47535456d3510a579171a638c458c50fe1844986a992156a584d96619c1de55a7e146478348c92dc4fc6283b95e5282d88b1662c86a8c0a6a554a2aa62ed2313e5a4bf94f)
(br 139
(k 7 17 0xaf1565cc314ef266156b289b13e2642ac324af355650ea52cab88d132584aa89f1aa48cf305593b29e629b218a5549989510e26cb28a51323646a8ab22c2ec4f9261765986a83b89f2ac778778e653c9f9a619f54cb297f27e23ccb)
(k 8 30 0x16514619cab1aa67cb3a564cc4e88b12226c3256b0c935c528529a660c12b314b72aa4d46988b2ae56c6ba7e2a64782e69389b116779761b20c6628d32aea78324b727c3bc9f99f13a54c4794f4ec26a959531760c95dca99352dc4799617f11e34c9f9569b84c8c510e28c658bb51c4fc5f454d554ac3e9371223544789f0cb4d44acd71352ecf30294ab1fc7989f1062644d8ef2cc09d354274d32dcc098f15210a6489f09f2ec324910d506734c9d8fa19209f15ca18b7146274d32cd230b39963545554f26e55c54c9a9552fac79a70aa96528a1749a89d4ac0dcaa86b0ba648fa24e458798a930655ca787514a4dc6a85bb22628958d716e38c2ac7f1de9983252716e5d8b30f31922cc9f12751c2a65595721c4cc4394f0a2a56649531769d826a2555318a4dcab0ea2fa438b2ae266c3b93b11a26c518f31661445da46264af)))
(br 153
(br 200
(k 5 15 0xb50e31b22d4bd97f18aaab6a38ca695b1b65dc939572e65acc6b020892aca50e31929a847ac220e6049d)
(br 206
(k 7 20 0x6b9651de4ec2b88f1630992d4e30ab32ce48c303a84ac78559261c6c6871a6e0b72acc51650ef14a128979c623cd90ab2cc094618852fa4bc62897a8a4e85152f30223c578ef122518719c69a93a5589d314a1afa144469bd1b213a38c659551b22646b8c35143e8752ee56c364a2ac231e9d85589f07a4ec3a95b33255ca51635c4c692a12f2acd71362b46594717136d632061ae838570d32cc5a89737615e9b85c4af35e718c30db58441)
(k 8 23 0x1ae24d7d0936047197f1461c4488129922ccab0c0a2e9b8cd9de33eb087d13b36555165274584938a90d32dc658e31322cc779811b29a82448b88f5546b87d28e49c9785513a6a85d9611173649a8ef1c626a4e8d524ede82bd7d19640ce09b13726d4c08ef17d30240ca394b1b28b93b05fc778c3584d92f65746590333263c6d5816842ad3513b38c584be8ef27645cd529a1aa665650d31b2b884d4af11a2cc6493aa2836419caf5fc4f8e317f2eca5)))
(br 113
(k 8 24 0x1654dca594f17630c2dc5d8c329a5bb0615e798a91de16e594779b633254caea8e1d41aca50ab16e3ea4e2da498a78db36a51cb995d29640c9d9aa1b62dd0703a98e28c5d8f31de40c21c6d9772caa38d4aba1569f8cb1a69a829e93a6a4fcea9632765dcd698d2d655cae9712da5359109b92eaa89b93e16d60c5a4a39c529a2548195516acd98b2ae14a9d85487d2ac958639b6136294579760c71b64ac559556742acbb2d665cb4a6a176488b18c52aac88c185356d2dc9593b3552f18316e2ec49cef27e4dc658d30a531c3654f1375544f85aa0e5c49dac20b19b65dcb59ab4bc5b89792218e529071635346453530e5eca5957206584b298128aad86a86752716558465a6e18eaa8bf9a62ec15ebfa0e18e4f94b2a616e31d4712723c2bd5b0d94bc1765797b33a2dad78839a64fca5b762ee49ca39de15e49c7789b98e1de6992f21c55ca596d24e1a67793f64523)
(br 108
(k 7 24 0x13a294b3a465dcb898d2ba5b4d6863afe26e6b927294585bd06d3cc5b4ef0af0babe89bb0220e49cc504ad07294919712762acc0a8a1371a63cc7f214584b693a18e5142513704131d5559449c8f12b25433a1a6ae95b0af03f1d445d072eeb083eaaab285517d2444aa7e53c316b6a5e2ca25e52a6a16120e9189319253c4c8a2a5e136b68bb11e25e6b90324e09931cef0ad8cb30291ae218a7984d96b25e9aa8e12b55591)
(k 8 26 0x49c818db1de28ab8a8e4bca68f30c72aca98ab25e3bc938190e25342a88f1aad493714a0b89a948c1052714a35ca195b59429b526c4b897b33a2ec578b52d262c36c9b4bd6d13a16d4bc5fd731de1282952325e2d42a98115e5a4938a315223c6045d13a839531372b659c6195327652cab83fa0e26c6995513a4bc12a8a0c21b6978639ae25e4783aa4e3bc355172a622e4e8779533cc58c6da6e13a4dd0751c41c9189ba8a49c0e95525451c8b8939de2bc5288b9a641cab93b196534aaa9e0d54bd9131428a674cc86b9171863cc5594b1b641c0bab6a7e28ace8d3594514a50bb32cc514f274a99ad322958ae9552ca49d35069a4649d61)))))
(br 154
(br 108
(k 8 30 0x4bc04aa5e6b93d0fe5d877a4e558810a6216479471273cc5483795e2744593f26e25c10e598578939565549793f2862a452c8b10e6b8519452ec2bc6b0751de4b90b3244bc9920611625ce304ea4e66cad95512e40c4794b2a642cbb8d30d751c4385d29e10e7191b24650cc30799663bc4688f0de16649c518530a2558991c62a4f706112f19c5682a8de53c53dbd15d24e9e88b12727a53cc30a7a5ea182ed9b5842c61b8d348c4fc2ac6b24c5482a8a22f65749f903554c70ab0ab4cc4b92b06f4dca385790e28e6194f1e648ccb0590da0810da3389d3020dcaa93f32652c5509a0da1d82a84a0531547991b1a64fcc995d29624c8d0bb06a13421c8d156a28d19322be21c4b8991762e8736b40299d3626d4be95d2ea6545583703a0ce129bd012134c08590c70b2468c0aaa3cc0a8991263021a86d1841b46046113214c511452a4b7)
(br 123
(k 8 24 0xaf9a61b46f0fa64caa89b0824f4348b3aba1aa5a8992dc1365b8398fa2d4af06993d24e2bd6515d184aa8552cc296648b2a36638970b7069324a90c91a6488649e62be2cc5789710e6dc798932662944c9b92ba266699ae12660c27c8d955286af8f30f322cbb07d18eca8bfaaa16c4990b4cc4e8aaa8e54c598bb16731c46d432d21a638ca398f216a5864a8a1775fd970b335c18e8d99d4dc59c5d8b3b2e22c599bb13214c4d8e316a938649651a69586495318e38c54d552362d695b221e62cc5d93713238c698b518e5554f6044ccb58b72f62cc9b9430ab54c438c712e2d42bd2b14b2ba69c3d93351c5d89321616a4783aa7e1924ac8b1e653ccb)
(br 113
(k 8 27 0xce4ac6b13263cde8951565e45d91b30c1b93f0a227caa93719634c2b41893d28e2d2ae92713d30c5a458d9913e64d6519d12751d811815543554b0ab12f144bb2dc49c618510fa5546993f14a4bc6113724c6043485699626c4b87d2a425e5d8d51262a4528db19625c4f91e1865549989d2162ac2bc9f0e652cd88a31a648c9392f0c215630cbb09f36c19cad0352a4664a513f24c28e5786592327c5e4b513a49cd541c2bc19cc319627ca59e62ba1566198111218419c8d88b12a514998bc8a25d83e8ea16a30d3f2961864385a87d28c4b82ed4734cef061a8e54c518a934e186c0846d472dc858c19b62d249cad0db4bc2645694b362184a507d27c10ec18a50552bc54a8a15a1d4a597721629458c9f1995544f4a919630d950c32ec5546f53f48cc7)
(k 8 29 0x6d8649466495622c4b8a92aa41c9f95d15a4bcd71a6294c7a6640c0fa4bc5793a5989f12f2d415e4e836c3d93f26e34c3098f2dcd714a3f88190e13d1ae2be8393a56ca59531a65a418d451072ac49c8729e48cae91b0d74fc4f98632a53c839bd12e5acad961152594b494731c7785cd3328a5949388b18659ca59230b0a6658c6992f57c5a8998ea25e8d95329e0db24e46d5f0ce4bc61a8e16151c97a8623612f35cab24c574a58d712e22c2898128a46c1d52731c28eaf8b0b622caa195318e28e498af2d22acef0afaca50c36d7312f24663d9b1651de26c498d70af6c4638a223681ab616a2aca92ec0ea5d92332c0cd93a6c53d49cf30ab1864c8106ae9a618e6b9831222ec6496536e52c2dd8108f13e4bd2712730c49c870c732c52d4f09ba5e0fe938c318124e479451b627ca5864a9e1a665a0e13e264838d31961969996925e9f85fcd727e2d46592f3cd0b))))
(br 82
(br 106
(k 5 13 0x6245c9992b24e30c1c44c9c622430862807a62aba4f92b15d3dcd30f752c24e7192224649903)
(br 113
(k 5 13 0x2b46189f2562ec9195726618e7b8cb0990c22ecc509f22c69907)
(br 202
(k 7 17 0x1026282ad331615ccb29761fc31c9d8631c46582a8c73dc45d5320618e4997649cab833a6626418c8b15f2ac2ec5592f34c584f71b118e4b9530311169b85d9532ae19c819372bc0c445c6b8aa2ae638cb31430c8195726625c936640c66390313325e5d8cb0bb25c4dcf72462ea3dd2b12b54c2ec979336d457cc90bb2a6a78c22562be9992f15e1ae6394f0b218e938478c710253c4c9ee18e53c658c32664ad030af54cd9)
(k 8 24 0x66cc70a7a4e20e6c8850d72ec488af1262ad6512e3dc698cb1992ca25c5d95b29649c62c93a869b9652e6244618b315e5ec5d9632b652ca1afe2caafaba2469d8c7ac212eab845c4dd9b2e262c499c924e156b195d13763c4ddaf08b956bfaca998b095f0ab52cad9634ac15e91aa61372052f2060bb48c6b8c50ab49c4b84f95d2ae52c50d271ae36c699611964ecc712229625c4f96324e34c22cc58c91665d87315f36c8192f4cc2ac584d94ac324939332be3649589929e244f70af54d75))))
(br 66
(k 8 25 0x244244326ca8cb15a364818a94dcb29611ee32a314549aa1036545d98b152264569612bd3318e53c42c1bc9b89d1aa26e628379e66cc2e8d313345cb59470d32dc6c8aa2aae88994bc41c8b8c728e3dc5b8a92ca32c858d948c654ab98a31cbd8ca832cc84e8c261c3326288b104c88b1af25acb08bda06206b98a6b6a744de8628c31aa4a9650d53dc548d949c05f2dc4f92b2060c42e96b28e204551b2254655530b75841b2ca94f102208a92caa5969)
(br 72
(k 6 22 0x1ee659273162a46d90b1263644e81bce32ec12e30966196458ad0719762a848cab22e6185fd2b54d271b655c30873296574549372c63cc6585f1121fc6b8959273dc498618f727c40d1725e34cd5)
(br 182
(k 8 22 0x2aca91c608924e6283d15a31c4e8d32dc558c322e54c49cc70b74dc610611aa0c8585271af53cb1ad206118d2b14f2ba4b86a8c71c654ae6534354cb05532a6c8b98b98d528ebf8d90fe5c4a995f0d94ad4b07baba4dc7995f1862b46497f29e4ad3b059a4e2ac4f8ad15e5742ac4f9764dcd88a929636465a0624e2f64ac9b8db1b22bc2aae6534da8938b745c698b9a4632cdc93b0c329681857a5e1ee6a92a1b158ca794b1a629e5fd2318f2fe105871b22b565)
(br 52
(k 8 30 0x2ae3363a8f70c71bd2729622d6512e24ce6893a2e6b4b895d19640c9d80ca464bc2c63aaaa0c538d331696d431d8d0ab18a308b492f04bcc706555154634b4a6e0e3594a5861316575b10c7a4e52c58d5522e6c4b893312e1969b8b1b6a4a89989995258c9394b2ba6c46acd88c25fcb4ac213a24ecc8c32a61d438d550c70db184184e30e30c2d895d2a65d863a960c6196639560ea8183a86125c26e31c4098a104a59031561a838c81a0e29e1cc6125e4dc8b8ab0af32c4c92a12a3148b16313a31c3a87f35c12a5b89918e4dc4f8931162ac4b8d70aa2ecf715a04099662c638db1c6184c50c51024e84e91613a6b8b712e0f42687b91a07a358ad2a595)
(k 8 21 0x26e58cae95329e628f71232bc30d3b11a2b4598618d30c31ae638f312e1ae6d9531c609d0c4d50d541c22e5598a0629b92b06a9ae18a8b9370bb30ca789715ab982ecdb0ea0e44495e15d5cd23665232664ac9b92f1121fc4390b11a10363c35c932ac63cc50c738c698599ee25c798558c711a25c618b336c610b98d31ee25c3f8c72563cc611462ec3686a90236aaa8af2dc63c2aa5ba666c853d071732dc4ad9912e27c7b9230c32bc1088190236495)))))))))))
(br 107
(br 139
(br 130
(k 8 27 0xe736eb78ef2ec6388b0fe60cbc85152b56c2e8871662644f8a98a704f4ad632a61c4438a7286558831272cc176938a728a3f8910bb22cbc88f2941765295e1392ec9b09e8b19769293940c40d470c74dc6a881840d5d364ba94b0c71264586ca8a4ac398639766593f0938c72ba4e4a190728a6c92b0e6274778bb30c24e126a28ad9564e4538c527a51d2b11e354274b315e4dc418c32ba4fcb719913a2aca189313230c4f8cb31612714cc08cb20e6394f0e523c6652f06394a24d530b6a5e5bd5d097a56394b1a8a24a0f6b194340c0a66386394e2b4598b74dd0b)
(br 67
(k 8 29 0x1b216d471ec7f296858832dc2dd7b0ea0aa4488594e0e64984093e4ec1685712222c4d84f44f10a4e42056731415ccb09f14a2dc2795629618a559de698ad0d340c156459922de20474c73122978948698ab0ae22c5bca7364ad87f09292f2fa69a1621695881926354b30c52562cca90932062ac658b192934c9d892a5a252a38a726e4bd3f0979564ec7288511214a19652cd311220c3e9b21965990313a1b25682ba40d3d5b492a160499a69290b58c52c8188f51436485a5a27acc8659434e43158109490223c6489328e6183793d2a4c7)
(br 74
(k 8 29 0x5a52916e5ccca8d55b44e55f11695933067256ce82fa57a56a9867d2b51c174a287319630ca397b306ad84a52b0d3322b79732764bcad90b53c9f86ca4e1b256c979de1694acd095333a4ecc899513a5d49f90b266dc859c39a566449390220e4e45b54f2ea51d4b0364a520e6b44e9294e442c39d2b5f4ba94d5843cd7906aa56aa90304a4af0fe2666987b1e622c9f90328e9ca6e25a2748193f3064bc9394b102584be9c518aa48a792b1816544a5072064dcaa97529aa182387313a2144bcbb11e14a2e89f1aa1565793708108134cb31271bc5a4cb03795e2744f88526e9d8408d90642ec30d6915e27c658c51a45482acb31764885d84f986a38699271765b8818730fe2044992f1764a46290b1a6534b89691ca54caa93753d3d)
(k 8 25 0x10b2eca193d25a5cc2acaf1451024f5331aa4fc234064810bb29e50c9594b2721846c87d0bb2ac3d89f16e5284e4b727a428214813144a53307b2744ecaf34c2e65599227a58d2717629cc71922dc598639520b41d93f15e4ac14b3658f1ce4b4b99490ea56caa8e6204938a2a6624442c8f069a52b694312d3bc4a4f308935440c93893852a06638b704594a234738b715e244bb0911cc31da905b94a998798c3176214a998a55414e528a93545bc638911766a4aa8d525642d8716d08f2ec9990216d4b4d30bb2de948b68b697649423c4f94a5a449cd908134c53c96a5218a6aa969e89e8c54dc5d))))
(br 133
(br 149
(k 8 23 0x4a84fa0a14f3026d852a6a59c9d37a28e4d4ceb32534c581ecbb13aa98b094f0be1fccc88b515050d927c2945d9ee1ee64a4e21c1274149d2d2234498990fe27cbe8a91922ed030a9206244a3a7a056a0a2645289114e939031921663f88b13e20a4b93d09f57c3dccb4dc2e65d9351929784bcb70bb2cc619530fe204af99112a4f4d3036d5f49ca9893ade34ca38f71615153309d0a2ade6d8f713e4f52d0bb12a5a45494325a27c998968c99250a932c648991662356f3dc0e6378a917c414a69354bc458979a613e9e893abe1a64395616f16364d450994944cca914f25cc09650c321c25e7b9251964cc568c336c3dc698be22c8287b8991fc515070b71524cc3e8ad19622c618b3a9e4f95f26e4f529)
(br 153
(k 6 20 0x1ee252b187d2969385d13d3dc428a51a62526c95d2de62d7f1075149d89493d4bc1ee9e8e52442fe9e9b629296862a8632a2945d9871a63946c96f0fa244b194525e4b4a1abe18ac0955)
(br 146
(br 147
(k 7 21 0x31c5d1b60942895326e2a422c7d15619cc39810ad2ca4e8d913d2442898e54cb0855ade2c63394f15a1f4538b711e4dc598558b798636cb08ad274064970bb2a609e4e8c098ac38619228286d9bd25aa2836d831322ac8193d2a6728a489dac228eb79bd0b35149b88d1322443e8c18ab294f7)
(k 8 19 0x59cdb34cf730667c25d2f65c4ec4db1625e3dc5154b10660c61a0e18e41c41d4b322524b28a61571dca3abe25ebf830dbd4148194326e20628a7b8db1570b33069d8f352c4ed0710362ca98a5a0a5fd6112f152244ad06da8618a7b9371922dc3dd472a62ec324c68a54bc4bc294f717636cd18f32a6b4855c876dc2a4698b70fe1a67b8ad07730c648af8d32765d8b48a54bd4b0cb30e8285989b9963245da06a789dad261cb2aae2a44edb11613dc728bdb2266454d4329251c978b2a5a5ac62d712f29e86d821d5728a54c8396712d4bcc70c734c54d0515713ec089dac216151c5b9531fc2eca1a9e1766044e87315626cdb9ee27613a97ade0e61526286d9532ec648f31a629e6183f96e1025592f52c27c50cc740d63))
(br 148
(k 8 25 0x55cc896f2fa675952da24e638aba760c7414628f720a9d88b32e1fc4b98b2fe9eaba32a19518462a6eb086293b2dea78b1ab613d0c1a7a66ccc9815744eb2a30cd309b94ada8ae85bb0e274a697d1a62b4da9b20c29689e9571765346997d31a54ca792725aa48b38aea6e56cc99630f71b2938c52e21632959916d60427a939b626ea4aca1574f4664968ad2fa4bcc08d929e52a8624e53c7b87312e3144f893a6e26ecc8ccade6a43e9b5254a284784994316530c6110566436c9d12a1766289f0559eeb48638529766c849c7b976a78a785d85da9eb99632b6a285d8c31cc20c6d8fe0bb49c55d432a64bc970bb32c0be4bd271b6524ae88714a2542ec8327a56ca989f12661cb70a534c56a0e37a14f184828d20c4698a78f72944155f13e3154b16330250c3e96526e14f1964bc4787f0e222c9505a364ae87d654968f715a6f4a9)
(k 7 20 0x20a4f88298e1762accd8db0a22dc2dd3713e2ec459672feb18ab14a5cc8198e2453d0bb0a94dcf704e8ce2a4c909f1923e85b87f15a36c4b9031361b6638c91eeb78b086730c16663a5e16513c4e8f7152254728b74b44dc729612fa514a592f0a53dc6d95310640cb18bb186a78b78ab3465f4528530b720ca289711611e2e62dc612ec2ec2ac7331c2acad13d0ab16e4e8bb25a5f46d98616e3944b8c715220a558a52fa514c50db54d07)))))
(br 182
(k 0 0 0x0)
(br 153
(k 4 10 0x5252f59c6487f34654c37857a5627c7b903)
(br 131
(br 129
(k 6 25 0x28d3d2f25ac548a508f36cb786f0fe39c9c9350a34ac4f83f92a21ca59431aa34c28cc909d14a2b53f0d932c57947)
(br 147
(k 7 29 0x18a1569d8528ab176618c90af9765b84589e5e42866194f11e26c948c72ce2bd6f0558bb30c958af28c4ad5312b52c1852f057aa63249487d0ba23c9a8a51aa57c4b89b14650cbc96313227cf70fe09750c5da52628732be53ca496137a6a4a28a2a76176a582eaca49428cb1a7a1ee4c8a2922156314a505da863183d8ab1222645289f20c3e825c409252a42a4a318e294c90c7146568b19652dc18c518972a612e828ad1769585b8bb30cdb)
(k 8 20 0x13b2c654c1769db063245b88717d2a5290a94f4b28bb14a4bc2ec549ee1ee3e8498c7176c080bb31c934ed7725a2764bc568a51764b43e9811922dd6336c5144ec4b8a92726d96f2964f448847b021523f8af15a5182fa235450d254cdb14a3243e8af122a383985d89f10e3253b36452c489950e632c638af3022ac5196327e69864cb18c54eca397525a12e4993d1961cc36cbb1a65bcc30870c51ce9f89c8db2a62c2a5abe1466986f0c327c5152f27a13e7b86995e13a9689f92f15e3dcab0ab1ee2ec2b84f9864f4a98af4ec25c314a33252b)))
(k 8 29 0xa736c4b8c7126628639de54c518208c756ca388537a1f42bc558c532c274b715a196598c30b70f760430cef2ae31d291714f4594958b79ee5d82ac598c712b24ca18833dca98b71865289d1ee1f4f333262c3b92927a5845587b8c358c315770f756c1eec0a9618616879a7632a579532862a6658c72ae286528bb36432a938c0ade594295791de0fe2bc9d8fa24c538b7a8e56c53d290f35dc659ce0c349c6394b2ee2b4ab863a9e2bc30c738932d656ca994b29e4ed3d28632c275371814e49fa061ce32a9d8f34bc0bb27a81963296b78529ee4bc4f89a9e627aa98ef28e4dc91))))))
(br 147
(br 131
(br 97
(br 129
(k 6 19 0x12b4f45d94f2ce1224f97d3025a49f8d933a5e448c8f0b7a7a568569b628a9a856899a5636c638b513e2de5d84f9b2266b996727ecd83658332463d39)
(k 8 30 0x13e96a7e4e4b087d29250c6a9b62729a92528a0de2085d05b93a29c4f0ad176ba827c4b9432a66d96b0ceb382b4b71a32ed0b1560ad36c4f4d993e4e43089d28a1b6204bb0ad13eba8751566385a90b15627c3a8a705b93a9c86712e4381b69c8de518b792527a19c5d98a10e31c4ec952a62ac8d90b13e28c8f16f4cc2ec38d3d36412a1ac6393f29e2d4a989927222ce310e1ec254ab23628cb589f2bc29c4589727a28c6c8639762b42456f27218aa98d50ce29ea189d95e4cd0513d0aa3543e8a50d227c2acce86931c9c8d915e4ccc90bb20a53c50d6b12d27cbc8db24654c38d630b29b65a85da9215e4385d9461c6568c90bb14e488c724a77842cb784ea5a50c9e88315a5f44f4d50a358c359b619c4591b1561565d8514db27c579332a63652b))
(br 99
(k 8 24 0x8b27225a4c92950caf93f21625cdb12f52c4b51b143354a50db51436c979562165957312954c2166d9532364e4a18751f44e89e94614a818830af3644ecc091b2961845d8a7116534295290e526436d390a22a41c49c8fa14a2e8a31067185bd0b18a3644f8bb23653cb293d1061446a8a941438c1a45d0d64ec3e86ca96604395452a60a28289e95250c1ad1b12f28c4bcc91aa2164147f09f40c40cab13d07e2b48587f10b27c558c08e52ca628c936c9b)
(br 129
(k 5 23 0x7194a514b096f26a28c4589d11e17c4d9764cc929392562b4398990fa21c578c9)
(k 8 29 0xa502ad3d38c29e71a7246c928a73149d855952264a18a191615e9689c8ce0bb2dc439532769584a91a20c50c5593e2d413b1ecbb10654c918a916a27c579de1de6a82ece32443dc978bb28c5682ac488af0a53bc2a8958de4ccf7136364929920ab10e7b82893e3245389116f4b43dcd91162d4568a942c3dc20a9e94e1526a93f038976728398de54c2a4a324a22c4c89196a0c92445d93a163294b71535141c42c61547f2761025a8711124e49b94a21c5189909e4fc379c620a176399830a2264a98e316e8585952d2ec4c88b0a65e4b591b0bb50c3888726e42ca98779064fca50bb5fc5596913a28c54a5216a38c859361360ba604a91563544e89ca8a087604b712e54c25c59069302648728a929c2c29c9c6152164979462945bc2a88b24a5d98a122569b60af1b62946a8811122144b85d13604a4e9924144586da16494518d91c64a47d))))
(br 133
(k 8 29 0x7314f0f341430e79ace2d4a58a327e619450fa29416e4f4f327e5143f94b25e28c5593620664859c4e8b566cbf8512de2a446cc50e62244d8ad1ca324489b60a785b9369298a4cca98a30fa244558b31927b8c69631ca51ccb8892c21445489f27e23c4d8872fe5bc3e98e09e9ee394c50fa19c3a8911461fc478ab09e96e27a489e618e568949b2192818d88ad4153710230c8288d1565fc9a8de4fc968c914a27c458ad0be4f4548399762cc48830cf316a28ca70f70f741425cc312228c728bb0be12e9f93d0b74b4649b614f0be27c599ee8b8628a517630cd909708736d5f0f71fc59ca7a06958b78538b30a22dcb78db27e6394f0ce20c21cf30c32b45585b88f314458a30c52d431d2915216f21caf88f29e254979b2244e3)
(br 113
(k 7 31 0x5385796eb294712d60ca194b27e618510d623c7b8969de69c3a9230c33cc9d89b0af21c3dcd91ce2642646d98e28c2dc514af1de254518a29ee58c4ac7505796a254a589b1464897313b50cd50c31463dc6d8d516e5152917526a97822cef3143953746c9c93d)
(br 139
(k 8 24 0x629e62ed2526631e4089594a2d49c9230b32dc4a84394e2ce648494f31925249d92314a26d6f25a31c53d2f2521ce30c26c4e92915a5b94f0e748c2ec6192315e53ca509b2462ac2dca72762956f17f2cc4aca18664751ca494429e6648649222fe63a7a16e5b46192924a6043ea8e13d17646cc909591b3cc5bd533142f92f0a7a0ab185da9627aa482ec79a5616ea7a4a0929e6a791e24a4f5431251434ac6ca761e69992313d24a39cb30692d4949ee14b18a618a51122d4638ab35432418a5d9ee3725787bace16691862a524cca385792f3cc3144f12d1660bb364578b34946b0c52564e45487d1222bc950af11e828629aa1765a89b1472724a4919332860ce9586296a4145698677853cbb12518653cd90c314aa393328a354729391922d503)
(br 153
(k 1 0 0xbb)
(br 148
(k 5 20 0x1528d8bb32a354a189b28a2ccb194727227c524e71653dc3e96716a2dc6193d)
(br 106
(k 6 23 0x2d4a70e64149f85196e0f3674af1869583a98a5cc81a361ee4d96710550c244a5963136c888f0a725a779612722cc9e8c7)
(br 129
(k 6 19 0x12b414c30b339c569b2254ba8af25e36c634a7a7a24a9b93925a0bb29c30c60cbb53c31cb313d29e6c94527239479a461464bd4911b50c46c9589713e2bcc89750ba4e4a18db25a648b5)
(br 145
(k 4 14 0x15e6d92f2ea5b4728b51e62dc628c317652ca3943)
(br 155
(k 6 24 0xdb1ee5b92b0db39c779a90b21d453945414579430c527c12e9594a1ee7284ad814e49a8ad0db4f43e8911660548b33dd3529e2b47388f1362dc2e8c73245a953)
(k 8 33 0x2de30c26ca59566294f0b7b021a44d9bd2c63bcf30e750c1dec59b62c2a98c092b27a488618ab2cc2747d0314619432eaa78c91b25bc5197326a4fc9d85da0a5389128a1ac558ad13639c2a45796d51c528910be25c29d6f1432ec3787336c3b95312a2b45a8ab32252c181494b198a1f4b706d95e1f4458b534e2647985594e20a3cc7f05397f4d4c93dc4fc2866da8e18a3b9861763243cca728a294d910526c414b58628ce2549a8db0f72a42a5471051f46494339d2b25e18a1227991e0c34ac15e649052be7b9661922c61f4ab2d655cae94d2765b4a1873860cb19ee6d8a4a765b4a2aca1ee4956f3521eeb987bac24bc39c6486da92494518994d42bc929e61ce4d84d9662b44bd4f0a52d4ef46c13b3bd2516f31446ca1a9e59cc7)))))))))))
(br 97
(br 177
(br 139
(k 7 22 0xb39331e624c9f81cc952f22b44d8ab24a24c959de46cad8ada9612b34c8d8ab36429e19d0d39ca29792aa524a18c52a69995b13a46c4389f24a24c9f8d54143cc414ef5942bc7395b156354a58870b33ccbf93f2be9487992b11626c8d93f20a8582946ca0a63827c4a9b242d03)
(br 121
(k 0 0 0x0)
(br 131
(br 141
(k 7 17 0x5fc294e32bca986130e42c2ed5f4145a853cbb14f2a6638b536c4144144f2442de0f4af364bb35a5d49487d27639ccf9832563645a8af5a4e08578339b92b626d8135e66c9189110251863c8729e1ceba8459c61b23b83657529c2dc5390a252638b795b574414af1bc25503)
(k 8 26 0xdb2ce3069fa56554a2894b260c2ae8bb0a321636d3b09d1768284ed0d31c20d532ae53c27d292ec628d3146254a697d2ba56caa8e71de415430a7b021f44894518e2ec96a7218e6c89690b2f2524b09812ba2bca98c5102a39750859b62763795b2ae1b669863ace51c2ec9f0af5bc54d4f0bb18e828ef1390d3364cc89128e13e4e4a39b65a53f494286ab896a4a9e85389d93e4fd0309590321c4a97112b272948cb08739c59c99081174a282de94a9e34cdb04e9b6514ba92533e4b4698cb0be264a30733bc5149f10b1461b65da1a252274499751b22bc4c8a31de6389e9671ce36c778a72061ce5d97f4ed230ab94729c4f4c720621c6296920a4fcd504f97621a638e71de2dc5788738c274968cb0814f49596514e27c77851b0651434d0b123354255751c641533))
(k 7 24 0x28626d2928e5d49a9ce4ecb39391b24f414748ce72be8189596627c8589593538c4f4cb07741451c91aae20628d3f1a62dc998398af1462c2a394924a2dcab94318e38c5d9de143604d88910c2364c994b16e2549d9330e34fc9c93d25640d2d))))
(br 157
(k 8 25 0x4e8c74f44f54f15e524b993f2fe4e486a2e719052ba54c415172be28a639692ea21648d3d13d64c20a63a4a31e9f8948b3a465184e93f21c196518aaa0a2be5da36102176918c72a6514c69252722ea5291b40c2162ec628aa4cc9e9812362944348d90313a1545288f1aa2ec910fa6489485da4612e9293d1460d54f50312913a60d1b1294fc24c9f89f2be2949e923314db41c46c9e95f30625a9491709ca0e8695520a23645d0b2fe5ecb78cb24aa1856d031965bca78e34ac206a78c52664a4ad88f2364aca19a63cc53c6595727e514ad841c871675bc5954b09ea06518b5a0a36d2512350c29eada1a2de718b7a522ca21a718bb1072bc5685da528d89e9e622e27a839452aa57ca58e320a5246d88b9664a533094a0e4f481a56738918db2962462bd330db29c4d8ad0bb2d25245697b0ce55cc194b38c499751e64ac9488ba0a31cef)
(br 167
(k 8 30 0x799531aa25a0d33bc9590725a39c4593f12b56d170e728e919911265d420e919b22b69a841d2340c41ca396918a5549a94b4f4950c92a69289193d25a2b4b48972723cc39c57892a0625c29cd345c39c53a8624a9f8275292de51cad8d34ac364b714b3bc2ca8b93528e41c918a7434870364929651161a53d2d29698128639c39d4b28a4e49f8ef21a2749498e13f28a91957256246a59c608ba8e4ac9546c0934951714e50cbf9471964f49a8e32462ae2d49a94b1749593f42c41c8b88ba1612552c819452de46c858cb4ac4a4ef18e4f471a0a28e02892d2ed0724a9197b125514bb494a48d524632c4b56541c4b50d1455546356f0c732437871922252a6a3623648cc51474d47785695e52c29629663a4673850cc1a5221c46cad1925544894926a2bc5b94b1deab88d9294fc2468d8d32ae1769289713e2aea194726a4fd0b1232969e8a393d23681892a0a0bb28e83a724acdb)
(k 8 22 0xa58e712b46c7395725a17c4791b10e25c4e89352d1715b4143bcb315b36446cc711759cb989295b27227c578db28e2548293340c4146d92b42c494cb12b2463bc48cc738c1a6a395313f062ade92939176958c726a0b7a7e95a1a21a719032ea09336ca69651aa2bc3392d26a4acada3612b43442c739463bd3306c93925217c2bd2b116274af95b2ae4a8b3a0629c8591b12631c9fa2e13a46cb39291c65ac6d97321657c46d3f12b5bcab8c72c22169aa0a33e5d456d251de5ac5553348d07))))
(br 157
(br 77
(br 139
(k 8 28 0x1254f485a5e8383312e53cc71064dcb99530bb46c3dc6289fa1665821cf71bc4e4ad02945698e3144391b41cc913d27418e8395616a4c87ba4631e578434bb2464f4928ad13a264439370f72ac32d1b15e27a21c8d992738828869ee998638639ee6a86496613e48ca589710e604859671224dc5485d94f23652cb385e17c3788595618e5993f15e4e46a93340c4f43095327e264658971aa224204c50f731c8d9231564dc598af13a4ccd30f712f3244996f1ce56c5a87baca2b4558af20a21cef)
(br 141
(k 7 24 0x246394b188731c378cb0a34349b85495e2444a4d514532453cbb13f5bc59839d0d15e978d32063cc156438bb21a5549b8af16a21a5d46a9c677883a6627e584bf8bb25a25cb686f2de4947994f26e32d0b03a8af554a78659223cc5d8a78ef294554e53dc31c7396f10e28d43)
(br 105
(k 5 12 0x31c5a9ee1ee6287ba6e25c798d90f72ec434b314625e5793d)
(br 134
(k 7 21 0xc713e2ec458e70bb3bca689d0c736c3bcc90e321c4a5250c72ac49441d232662bcc50e32729f825a979de36cb30ef266272739e61ce36ccb0a34dc2bc5da56192554958911522ac9996f29e4dc598f329610e6589f42c38c958308e712e23c4088b2ec574db2663cc488518a52de204cb0bb3bc3149f0a318a6a8494a789914638cc7196468658c72bcf7)
(k 8 35 0x2ec41c2ec31cb542c94a0e1f4bf97110e4fcb79392569789291e5286395221632c8110b0bb514ae9392962a5a110b20e3787bad64cc13e5d8c510e9189d0cb4dc4c86c89d26656809d2310e31435905096184498a50ee2742f93f15a2443788f2564ccab16310732ce71460c7494738ab2666484149198e28c8593f26681842c9192d2c64a5252cc48cf304c9031924a49f8570d64bcc71ce5bc998b30e72ec798b5a0a5786584945495b25e4f4a688f31c4f4ad9652521842a95312e28c5292f29a6294325a12c4e862a568390315a24431cc915e3cc5996f2666d831e9193731c998971ce40c5d9c62661b67b8e31663147993927e6a8558f32564cc598db192364ef)))))
(br 82
(br 139
(br 129
(k 5 15 0x97a865bcad96712a2ac4f4e728a46c479371aa4149c933)
(k 8 31 0x1de5d9691264ac5395b0309964a825cef2464acad9332166c8d516710b434216958531124cd2d34c7282ad070b318a2bc3996f27c47a7a2ce9b877937256494b88ad2b6324ba9071aa3949e8af4bc27c578ab1222cd0508293d1768394f10e50cb789ea5e10c29cd311e48c5998e16532d390b88639929e92f1de4e4838a70c95144493f11e314829bb156196439631454ac4ad3710546c3150d39c4dc6592b11e5bcb895b1ca4e46a97515e39c7796a4acab2ca48c969332d221c398991ca214488971263645a9251aa2865a45588d0a71aa5a83398e27c9f9a60bb67cc90bb10618e699332569e85386393e2f8628c71064fc5a8d51262646b1631dc176778a71ca2d4ad8f629e19277a3607315646d9f2bc29e979232a64cc5a91b1b27388f067d2b2bc5d9452c25bc2bd0d21623cc793f14f24c42c5785a90e928a79a6256628a798e50c9991b32cf7))
(br 141
(k 7 24 0x29e488cb1655247396117f50c9b9030f7494214818e725e558659b21c659819cf725e40c5998e4cc14e638b342c38cd30d925a5686392f1ee94820cd9414ef18a2c66d96f14e064578b1a8632ca782acf7324699030ef39c6c838a5e1b69984b56316350ca29c614e41d0b0b792d184a192a24a50cc78c55d450d050ef14e5997620a31c718b315a2d4698c9266594e5)
(br 129
(k 4 8 0x1374f5234f491a0e2bc69939125414998e3)
(br 105
(k 6 21 0xb192b1764b8c51023bcae94e8688f08d27ca487ba8625e9c87ba663649e822c9c8e32862acf70f74ac5a8d94a45984949f2b62cca78ef31c57871a462169b8e5)
(k 8 29 0x6118e1227b8ef0710de22c6d9452ca2bc4bcc912f4cc4a8839965d8b19330e2584a2a72252438c503245d9b63dc3dccb10e54c2ecb50fa838ef0cb27a5785d93e4fc568911164b45a95b25e8388310e27220e5d8cb10e0ec569b619631cd90f72bc4a553156b196f286928868c94dc7283dc18e7b95e1ee7197f0ae53c4dca79b652c31c8f15a3bc58c5d9372d43dc6f0e31b64a85790e8382ecd92725bcc527e9185bc7ba1a4bc339531b21f4998e339c2c65d8af09296528a27cbb196286bd88b16a1ee9484ba7e8682bd0748c314a19ce4f47289f9b227e77a5625636c58c7b96f6049e94b1ce13e9b92f28652448a0a12f31c648cb27a36495966018d5f29cf70b394921a14c4a93d2ecc18ab0c71766595341c18e83afe1964196f09753c9b88f0c72b412e968c515a53cb495d32412f2ed454ac16531c97a4a14c4192952c4b4b09ca10618a4ad074fc4353305a8974a4e31252cd0b)))))
(br 145
(k 7 32 0x13e324629550be58c489331b232c5694f16a29c41ce31292663146a9462cc798d31ce5bc6d8a2a6e4fc1a643a2e12a5d896a5617645c9b8e718e4a4518c54344343b8949463647b8c51ca5d48b8a95749498e394b29af26662cbf96f0ae274478c50d6324568b512a32c738559c625a9596d1663cc6993f1aa36c77a721c63dc738c71e636c69a7a17634d03)
(k 8 28 0x1569291b2de4f49994d22e174468a732c5d84ad3967d2d32c8d94926614ccb19f4ac969650ee86886a0e7b88688b2be2149e9464fc4ad370ab49463992176948659631464f56b0558cb3dc9f91711e53c53a0a2d40489964e4959654349e9922549793320a2d4949aa26441c8d90526e31c5588f21a21c4c8b5252364e70d9a5e59873a060e74ac729491464946a89f1325d45a8951663649493d206414f312b1ce354559c634c0d54351b1a638c4c8b526e4ac9490524a7783dc4e846d6f2ed0d0bb6e4b58b50bb2d6718b2a6e25a46ccb11b31c9f8e709d1aa9c9691522729487787d49431d0527a40cdb))))
(br 87
(br 167
(br 139
(k 8 28 0x2cccb12b46c365532c63144e8e7096a8a554c90c5196a486596a1964d8990f318a6a85daae7b8c19254bca509a4bcc188d2e62645a87b96e22c438730552cc4d8d52ca4a50d17525660ca38f32524949c8c53bc2c61ee9ca5639cab8b311e1922a9651362b4b985da5e4b46a8648c50ce3ccd92923bd6712531c1962ecf30ef5d4d310d1831e69288d98a31cc889527e4a477ab64dc46d0715310759d2303952b32c9ca0a13951d030b686497640cf32aa31441cc720a1927b92f26e39d3d)
(k 8 26 0x12364d2f11639cb290541c629571234a4bd96927e56c9b9491de4e4598db1ee4ac798a384a4db19239c3155b28a31c36cd312325a83a5e25c36cef1234dca992b0cf9922d471842a8a1e66288d2c6272948ef2ae25ab98991574dc9286498e41cf727e868a3a061c620a5bcf74a4638772dc6290d14e2a692856ae61524589913634c1a62352b28e2b44897b0ee214638a94bc1bcb30f72ec26e97a061ee2cc5d9e61a63d8264b73bc17697a460798b33dd2b13629c6c9912464fc6397526e41c779253242ec2ec5992b1e621ca98993dc568969c651c434779922d42ec25cc90a25344c8a92525e52f12948c9f864a6e4144a49b9961de699030a931cdb46c31c81851d2329c9b8db0db39c6c8f318a4a4bd8f72d255d3d))
(br 134
(k 7 17 0x7187d25e8d8ce062b793325a13a9188392208536d650c52542ed810db3bc32c71ace2642ce95a7209559c77a2e0c95bc4acc50ef2ca56c4da2e4944c87d12f31c076629c61769680c46d8ab10a9593914a1f4968bb122659ee0c538ca9)
(k 8 25 0xbb0d53bc32d170e65ac6c8d52721965996f4ac494db14610a9b86aac6236aa8ae8bb48cf711711b2ec9511b11b3dc519674bc4947b98e16e4dcd313722e57cba89b1664fcb792d2aa49473a060f74e4968d336a324bc92326a3bcaa9034cc45c22e6c996274bc92927e4bc5990318e3bd0511711b12a4fca696712f4a46a8734ac638d326e28cc5065a6e3bcb790317634c4c8e515627c488e72ce56c598c518e4b49c9c60f714e2742c8c51b28d8d50ab1aa32d230ce26a488918a728e1747186715227499a722724a8ad9254b432c92a5240c0b58e695996b3821ca7132698ba8ab16e5d8cd8c510e19c549471aa32cb393f29a40c8292d2524f8829ce063a4a919471554e49a90525239c9994d4bc32c948d914e22c59cbb2ae4fc59d63236594bc89b26e1aa365050d94bc2ace72b640c6392345d07)))
(br 134
(k 8 25 0x1372ca39ca592f2de32c9293920e54cb892d246308830309b6a392b2662447184acc19ee55c42d530f752cad86b0610779ee53cc946cc5830a0e25ab893324619248ce70b338c3bc9790a33e2ac1758336c659762ca2ec979392dc2244cc2dcf745caf93707e1225588708531c978cb1666989507326646c3bcd31331ee8b92318e0c2b187180aa31ac66392351c14c8311724c6488b8f70604f718cb98cb1ce3099909f5a445c4bc672ac9184a84a87f1845b9650643dc8d92526642c0c88116e6d89c9265d89c8550c4c5)
(br 131
(k 8 27 0x6ca9e9c87122e096654b70db5fc4bc1f17f2a6a383152b46c45c4485a20c214a990223451d7934c1266293626a4e4409ca39c51c34ca59332469c92b0834fc1cc829ca658418e523c8182c8309ca71824cc527c16e699aa1ca32c339252065e46a8611065585745b92325a2ac8b8d925e729291234e4b38a589f2f242d2531c25e4287710b10b2467b8c20f7584e512a0c718505094a9e59c958932c257c8280ca36216298d097924659c818811122ac428d3362929992726d83086725262848c8b85e36c4088513e1748591615f29e18e9792d12d123604b712e2367792b033ae6628e72064cc718c234c37692a7220a3144a92966455058d0525e595172f222e6590318e20a8d90b1174b453d2308dac2b888292f4a44b4e3364bb17125e13e7b85d9562be6d9370ce2544788720a35491)
(br 149
(k 8 21 0x8d897b3a22e929472ce32cbb04b96e23622e65976264438b198a4bc3f8d53dc3149f27e1253dc9c8315174a44e4ab1171de5d8499964dc9f82ccd94bcd30d65b87d34cf706f32cc18610991a64b89111632467533065a2e59c2f9470de5d85ba7e2ac3652f42c3dcba93f1562ea36c7f0de53c658ef26e4bd2311b14b34c558bb38c2ec558d926636ca38e316e5949a89510e739a13dcbf98b1324cca59232ea2cca38db1c64fc7393725e4d48d9ca065ac638c7b97653c5992927e1126d8ef4142ed03)
(k 8 29 0x5fc97851d4b176448971373643dcbb1222cc55a16246ba9530d93bcbf97119236d250d32541285ba6a0cb1252ec418991ca25c6a8c91814d4ae9ee1354dc779b608936cd31372545e52f46c57c56ca3a4a738364738db2e29292d12f26e32c438951ca4fca7a1651d030438858d351c9787ba365fd2511b39cd48a38e54d4236929ded09331170919ee92a720599ee2c2858ef2669b92d5940c942c42d470c21cca993727e14e32d230a592e2ed1b0e724c132859b61813dc45d4b1b677a4a1474944f8832462ecba8ef4bc128952666285e4bb14711b2c636c1654b11e51ccb8891364fc919ee14e9788d9de9286384a2364a88dada059a163bd2527c53c65a72236d4885ab69484dd4711b3949c93311224494a0a08293931c738912061fc4a9331aa34cb392f1de27c62a6e2ace3))))))))))),
(br 92
(br 121
(k 5 10 0x16e5189d13f314d712e16335cf716642c27c7b8af2ec4d91b)
(br 123
(k 7 18 0x246ae96e69a7a10a1c8871692346b86b93e132499810d70da548910379ae5585597618e10a6994a28d3b28e554b995f22e48c4d8338a51ae27e9596b16e42cd306990b31d571522ac24c639761567289118404f34c611234ac28cb709b55421cd704f2ac578e51761764f81b4ab2a451431d3b5a4c50d314719c9d)
(k 8 25 0x63a0e5d92b0fe4fcb2891236394a396945c8d86927e22c9d89934a23c20cc734c25c19cc727e30c870c727431cc908347c1869e91f0de27c978ee1a6998819561a657847c772cc5b8628c713a15734c958fe27c458a32662ec8fa16216316958518b497634cb194725627454d3f15f40c488e534e42c4ad334f4216a2afa126176d3aaa13a2be5d8cc92627ed8ac22d22bc9f05da7a33eb2897a165f45ad3317d30227d471228383f8931632eca184598e27a4e862aaa27eb085da0e28e85981414d702948734c4b8c915627c34c83a0642c31d6512646c578b72664d851caf9ae2ec24cc5136274a9)))
(br 82
(br 28
(k 8 25 0x63855863a0e25c31c4b98a338b18671261c43987655cc711734c358630f63cc6598f2f235d9f11e2668185da3e0c71045587311e4ccb70bb19231c7712f23e35c4791b1564fcb087f16e514a38f31b610e24ccb14c34c648d711e18c4f8672442ec959660c740cad0ab23631c4793f0f221a499860530c531cd31e636c4981c49740c568b319230c48a7a1032ec9e82ed0327636ca392331c31c7f0c33bc2ed3314f3dd430559a61ee4b88313e18a298935ac47c7d)
(k 8 27 0xc703389c859aba2c6cd98e20c2188195e0f44f1631ec458cb2ec53c41d5b2761f557027976a392b0ab24408b2ed5725c45c77877a3e8685593b34c559570d632c59d3b2d626c4f88b31cc187b2562446b89e8cb34c4b86856943431d7d03b956af8498d315e5f4658d712e57caba8e7b80ea24cb797d1ae639ee51c818c91862bd3f031d3b4f4be87bae61964ed8f17351c32d570fe40c86a8a2f232c8f05593b2ec3bd5f20a3dd330b99172464ec9794510e2e632cb4a7a51c4f89b31c9584b83c98e1ae4581fd392ac1c48f13b0cb19cdc84f936644c383d21c4ac55abe27a22c6192b0f750caf87b9deb49a612e20e63af220e0ba299331ee1bc798cb1862dc1849b1064ac26c1e8c31063bc958cb1ae2dc790c722c310478a61fc438410638ce45c791165788b834ade648126778b713e1fc4b83f98e3245510d1844597662832d3b2061ec839452565e4798db2b64fca38b718618e8288f95e34d1b))
(br 202
(br 162
(k 7 21 0xf72c653cb49553425844cc4120e3243091738a6bc5a52b24655ca989785598f1262099f0bb2dc6485da9e18a4b8208fe1ae4784e96630c6dc429931e4104a909788f6848d13e8584ecd590331e684e299f2ae25c6f1de2563089f117324619330bb34d6f0b329e31c6589f0f72bc665031922be4ed170db16e324d70b71e53d17319906155c0c89d72579)
(k 8 24 0x2ed6110b29e999732aa664208f727a62c2caa784127a6944da8623e5796122e41c6b8c50af1e43bca91ca32c314d31ee2dc690f755d3f13d18a2ec2ad5513d47c20a060c91b6594498b734a279572161ec9589fac22ed531330d31534f4c58d22dcb996116f2ec4f48f9332bedb9a513d20e81ac618abe81a53b25e2eca1a1a31e36c9d8c916e55c8f90b1614ccb98afb165f45855513d1de2dc5993b15e18a47c4f25642c5daa60f25847ba1a23e584a795312e5f4b98bb21a4edb109f16e5849793358c55062ade55c3156513f4bc3e90b1a62a65d88b92f40c869632fab484f53f1a650cb597d15242c9793b2aa5a4b28aa87d2d250d5712329e7b98e2ae42c3b9cd32e41c8689d2ea5cc958b7abe2ae36c91a7641581))
(br 162
(br 46
(k 7 17 0x7b8c715e32c1a67b96e30c1a657d0b4cc6486193d2462a69d847abe4e4c097619231c5b87910e1762dd0b27e0bb31cf712b2cc610649768689f36c31caf08213e3d92b10b2dc1ae399924342bcef04f4af10e3bc9f22e6982bcb72d27b827ca90e20e25d92618e4c85b8c928c1268390315e6198a28e3dd1b)
(br 70
(k 7 23 0xef28e53c9f8871572dc3e8990b745c4f885af246c638999361041225da0e2ae2ec518ef2663f84e9ee18e8184f4bb2663dc6387d32c1612ac4d98e1bca383696e2566485b8b218c31cdb0cb22c21c910b70554f46393a10b31c6d9ca087394a91842ec6d89b20e5e4658ef1ee1ee638990fa5789e8f713a31cbc91b1de5982ec532764ccb790b03255cc083112240c4288b13210abc83f92327c5e4db0fa394d3)
(k 8 23 0x10b2e64cc8519640c578590420324c9693020b43886913a8589d0657313e24c6496f0619471264ccaf8325d8e50d210a1887ba722bcb49030c30e5145810d72642504bc691ee12b4230255c51cf7206ba842cb72e627c6d89920e26c729030aa32c578f21042e67b9810691924e46da8e0ab18463a16061274649ca09a0486488218e4c84c8e21ee1043dcab0638c2859471761c42a90a14f4e4c30f7302b48b495e10a5749c9171922bcab90319634c4788b1261c4208c30c430c348631323c98a173122699810629572dc918933dc818cb14730c30c6998e1866b8274bb1dc2ac698bb0f72dc1a4931b618a61a0e04a4c8578f216e42c410991ee24c389330c24bc30ccb1b640c6b8c76846d)))
(k 8 27 0x45cbb0ab24ca186ba1628eb18f713a18a21626c8fa8618e4ecf7316286818a7a662763dd1b09197d266a7a8e2aa2faa7ade23e3dcb7816aae4ccbe90518a45cb1956186414919171ee3146994718e2444d93a0a7afa5bd432462dcd288db1e40cb187717d51c42d3320acb86191b13a51c28e7ba66b98b789195631cb1a0e0db23e3149d1ee32c23ea38d31763dc5989d31c55ca3aca3dcc72e624c5989d2063cccd8d72d2634a7ab630e50c59d8d2ca5a4599bb62c12356c7baae51cc589f16e8387b9172ac17d1ae4ea8e998b790729e2de91a762e61b6a7a1a9cb02117276c08868ab1b6b298b09d51c818a3a36958698d74bc1565d9032c63dc64a7a276324ad95f13a3bc6984e9869f881885aba434838f3236a9961)))))⟩

theorem closed0 : ClosedState 0 238 (0x10050004040000000000000000000000000, 0xa1118100000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x100000050005000000000000000000000000000, 0x100a1118140000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x100000050084002010000000000000000000000, 0x100a1119140100000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x100000050004000001000000000000000000000, 0x100a1119140110000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x100000050004000000100000000000000000000, 0x100a1119140111000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x1000050004800000000000000000000000000, 0x1000100a1118140000000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x1001050004000000000000000000000000000, 0x1000100a1198940000000000000000000000000) := closedAll.2.2.2.2.2.2.1
theorem closed7 : ClosedState 0 238 (0x10000000050004000000100000000000000000000, 0x1010100a1118140010000000000000000000000) := closedAll.2.2.2.2.2.2.2.1
theorem closed8 : ClosedState 0 238 (0x10000000004020050004000000100000000000000000000, 0x101010100a1118140010000000000000000000000) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, true), (104, false), (136, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, true), (97, true), (115, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, true), (107, false), (132, true), (115, false)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, true), (146, true)]) closed8 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H2_R1_H4.result

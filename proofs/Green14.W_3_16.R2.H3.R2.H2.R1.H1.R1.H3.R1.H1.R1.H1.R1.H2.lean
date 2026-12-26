import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 1 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x41004000000000000000000000000000, 0xb201a000000000000000000000000000) :=
(br 106
(br 133
(br 117
(br 93
(br 131
(k 7 21 0x1295ccb18812924cca185d1624bcb38630f509547c7d04ea9255d1514930c5a9130d5a922669a896a424a49b95f0f509aa7843a3e14a204a495f29e1fc6308325a3b8b494913a6191345c23c96896a420e68f84e8c625a14e9a89e242898548951744d4b534448421c5591334423d331861fc4b92611f4d5510a72520ba25e9496a484319131434b41c4c50b52a447d1713d30cc7)
(k 8 28 0x94a3e3449094f12e51c3189318640ca985d2764cc5883f84ba6a29258d1f29e48452c54a522965b86f09a912484b145c12a9489332653cc196320654c2e93b28e484998b15644d44a52d10651c9089b09094ea795312e24c8193b1865188b91f4bc242344a694928e538b15cc12a8f94b16251c9092f48c4d51112f4544845489b0c62cc344a494718620c4d8ab21c8a8972d260c9494d1264eca992f0b74d53109489095208147c54a925389092e30c998b18ab2e252c999830a25349da6a26c2d52f0c654c81a7a22e8985245a89747c25d5111a3145285a93625248c4493522a4847d023eaea925a4770775cc47c972b217c4daea14a37855a5a30c8b84f4d11122ba45d6944c1124a45592a3145a9172fe154a48531865384a8b222e1025a8a71a2598c597316a26c5b952638b18638d12b25c55104f14e28cb512f23c628639294b4488b115210e6089692e27543))
(br 89
(k 2 2 0x162264a7)
(br 84
(k 3 3 0x6089109745cab)
(br 148
(k 2 1 0x30d07)
(br 163
(k 8 29 0x107564a487d2860aca0e4098628c98857d49276938aca3e18641a423044c826a69883524a99690b745421cc30792929091345c30c186a494e44c3f89922e4dc449222d25a8b392127a49c9894325e47c9b91312a28c3c9a226e818899213121ed1f22e56c2e88510e0fab4848c67254ab2921564448995f11a1bc3f8232246287926e2be4bc8f91125a1244286891234c608898fe2262f9210ab52424c7918a5084b4772942ac3f9160932d45287b12c1261dca11641428996f2d61fc528c522e5b8c30b525e17cac87b11a1b423e44d5d2425ccac90319c284d10f23148b8c31ac47cb992e1562d44c9312d6454458c350c4c448c909551ea22ca488f9123a8919a60b2bf96516a0750d29e917296544a291524e4c49a96729a4843f85f1ac484c329cc7)
(k 8 32 0x24e4f460881162634b99711ea4d45551729c31d3729e50c898a71a22542585d0de444525215549a9030c745c3086b13d1fc698711022344e8a518a2c4518c147c45c25a3a89916aaa94522a14e2c429483485070c716a45c908a3162314970c31e404846713a46d553445596329c5288396a14e8b855a5e44c9b89b1461468f84092e14e4a8790d32c4344992064885545a8a530c5890312a28c608c52622920839130fa1fc9329e22cacaaa2144689d0e225469072314408c10c7264588972064548b8a31d5690791811591621dd2d1a42c95116a0d29891127a5e4b708fa2228c9791318a4f43e93329e584b49071322045894522a4d416e9693545c418c109134489))))))
(br 105
(br 122
(k 8 33 0x27a41c2c96b1061d4a889d14a28c4b92a27a1d4a28712265f8ab25a4cc458910f22ec4d42cc5da0254c439370d21c43a94756447d03014e8f93241c9b94f0d2808bb106244cf08f94e22c891355242cd111071421aca99492b252c4396b26628c5f8cf2c61c4b884c53f265290b31165242c8690f240c1ac4a99e244508a52042fccb1471764a44e8a127e55456459889292808752dc13f2a659932544a694926653cd498d2fe28c5b8a12e21d4529132224f4969630a15544894720e225790a71032fc889552522ac5ba5e25661830d2b059a56b58bf28e4bc8f8508a501f9014a43a8c12b24a8254a12b2978619462fca70a4a624bc4d5590ea3e8a491f252bc897a2625628c9791f2265644a9794b45e44ad69554c7)
(br 97
(k 8 37 0xeea78d2279429094e24c458850970bc1f8710a73042e8911561ac4ad4508b4f43787f04ea42678539321e44784b94a13345d4b276176899030a72fc51889829d4f27e1fd210da52c9e8a317e2946096e20e2ec4b93509d404ab8a709093a4087716e28c6089927aac853c2850719e2dc499472aa58d3525a56c479512b220e15941d4918a45d212225e49493b27a44c5fa5e09d33c45a6228e0930ab21443897284b78650da22c408948e225e3e8750f22928b96d0de9590127e0932d625c4585d27e4d4918958f259cc09425b50713f1dc51c9193f2522348f2761462ad130a756441c949312ae4eca595b0e24049f87712f28c8987f11e1e49902643394e20e5589711628c1bd5f27644c2fa56528a39012dcc7)
(br 129
(k 4 8 0x574cda8a2cc8892b2d648447d79)
(br 89
(k 5 14 0x1010fa4ac5d98e4848887f10e23c8993717e5288996e2528b89719e2b22ec9994f19e25d3b)
(br 144
(k 7 20 0x1025b933107564968b744cbf15625c978a52762626783c98e12a308528a7a2641c8b11345c23e1645284d16e4554929c2041e5492f22ac564b114e1b439113262b4823e9f9622b25d92f11f33c508ab2ba4ec226558b731c32c8f94e29e8b8528f20a72ec1283909a1d4c68ab14231c3e90722e4545ba9234929)
(k 8 36 0x264c717e21c968810c6958cf1562dc589330a70c73143f89711e1e46793717e2dc5894b26626aa38ce2ec20c12c990c64fca710e22c3792d17e2ac58a561e4999612ae2ec4492a18e9d82fd2b53c4ac8f8bb10a2049ba2e28ebc8624952448894a4f4809552e21643687716510e55c9d89113a32c528b11762fc1d51f12b4b4224b729e4cc2dc528c745c2948f13d1e44b51144c17e488791320f25aca293527a554c722245420d2909153c2953b266ac85f91f12d16341c479592fe4dc988a318e14f14e4d52f11628c204212669584087a1063c8629222a64a49881f14633cb497f10a5f98d13b51c8894a30549))))))
(br 103
(br 122
(br 93
(k 7 27 0xc49550b4a3e4dd172a623c9992a0c2598448aa14b4d4770da352224b893a948255354f45a50307225296859ab22b21c42c5031665a48b8871642542942c8954d4ba9510c2ae8a68b6a5a5942c5452c25544395d27a23eac87d1a46189188925a5a4d10692464a53112204722450d2916e294a88592ea5ccae8c32b228c4393d262a48524b48914d511068a3e45c8884aa5228c1c88f0b22ccc7)
(k 8 29 0x148595c4bc8392fa175172c21e4449510ab5241e4cb16b4f440959020cb140d1f0aaa062044485f89916293946162528345274c42ad231552dc26aaa98626622ca49312cc2451118e13d0b34c445953276518c31962c4a69372661352652f2a25842cc9782fca325e3395705f93a5384d4b31dc1865f92e246a68264a35149b8a199622d592d20a74f45289126647c6593149c2cc5393745c25c4907931c5b8818d22862dc8f9121351e4448910d288a1e4a431226a2cd59186514539461469383e9a21a4448c72f25a45ac639990a353cbc8c34a422c4a4c745cba8538811a2a480f24c946468948a312e48c31d272d20e222c5889958c31c3d0c7254408c39665d4a511f54426431c8b16648c6588197e29d3f034a2e2a8538bf11a32c5b86396648c529512144d46893f14a584a29490a52fc910711325e4a48914c501))
(br 97
(br 128
(k 7 29 0x9949ca894d0d22ec55ab26244687d1064ec2fc4c9a226c2fca513b41ca28c718945c46ca70695a4a19790c72769489a9630d226a6894311751494848b3246c2c8ba8794f4a8a920c75253109914a5982c6ac94f0aa1e48386d2ae1dc4d94321e4897928a4c44b92916665825d2f27650c599450d24a4c5)
(k 8 33 0x11632c3f8bf27621e51915564368bb09d40c888b245c3b8c704eab2598ab13625c309891551634853131a5fca19232ae5c48787522a2fc4b89b15641d593121b45d8a48ee4b488851a0645c9114a13d524c504f4ae97122a48c8887d10a2d4ab17124253ab209794e9ea1e13a5d83892e1224d86d10312723c2c868a865543687d11a5f48893113a25d490539223b84bca49694f4838b48bb484359020d14c58918a26252896a2e31c691232622d42ec5a98f28a45c9688d14a3149e9712aaa49690c21c488af205192727668a7a26ca78870559a25f853ad65144591512d4d43b896a6225c5284096a21e6383596614a8b93211758c5d8a32924c5290234b310256c3294529e58c4586b20e23ca48912429e89e93216663863a521224d887a8645c3b88390625c79))
(br 147
(br 128
(k 7 28 0x1a217ea788f28c6884c96a1629f92f40c3d8c516e29c47cab22e23e9d8692ae214a292911f31c10e9491f06259831c8526c2069a8818b53442451718e2cc62a920558ce5ac2c8552362043c9a22cc344b50a71365148725225c6299625231d690951962cc6394b2fa45cc4903116312a493b27a14a9482c96a9088f94f08132d31)
(br 139
(k 0 0 0x0)
(br 82
(k 5 15 0x45a422c49a853156b18b726e4fc638bf06226c59903)
(br 153
(k 6 24 0x5f8a705493d555352d45f96d0f228ca69a2292cd94522a2b2c6883a426d4cf8688aa1a28783392e4889a9322aa3e91102c6b38552a643c4e996488590fa265310754dc948b3)
(k 8 29 0x1550aa9614f49d91f25e5f4b2b524b42a96d28a152c487933603c94627a5495640ccb13d2d458840d3d5ac6294f24426cc729a5148a834a4215234463a0eac8c4912242b4848a224a4069152688ac95663cbe91118a489455242b667c4094f2e6455592d2444949491352928396d05f8d116a4594909147c5b8c71a4590cb11f40c8896925231c45a1e16a16a689661591622d463a3e2cca489b0ea534a29292c25a48a8fa13b14e0b343d1f29e26cab8cb21c1a25192246c14648a5a16688848b364fca49732469b8344b51022542192d18a1f44594910e14c518592d24a44c81bc4c9225f8b706913622c5192d1635247509b16a9183a98e2cd31019667d3d16a53c9120e52c979852a6ac89e93b48463848932242b489ea922929b8b3a1e27a8a89ba2223e5987d1534a58d)))))
(br 152
(k 8 25 0x22d6722c4a91b15223e6294e1743585548b2fc978998fe2c64393715925c32c688bf43c1bc32ca928c912d22dc5a44888f90e16448d2f04ea3e5bc299510de4cd590bf2d425e4885490e8a84e8692362ce8f88b12e19c5b8b3996908344911f420c5f91f43c4dc9188b4b4bb0770e25988f93231c2cc4e8a92f25244188509d1a416cc52944bc26e5d94327e19c5f91f1666645394a21441821196165290c50d22926393517e4a42ecb71462d45986389527a22ca795d1364c85f8b232d01)
(k 8 25 0x80a2e50c5185d96631c2dcd11172a441c22d4f5644d49496318e314558750f24047d1320bb4d5551170ac9629a93f25e484518ab10a242659222422cc9f95928a53c549155f44dd110b329220e524912c632c9493f4cc45c5d96111726c418bf13b1352d4b092f24629c839631120b513222c5395b26e1e529202638aea9220e8b8ee4cc2ec43cb311e4cca90bb514c715225ccc91b13a22c9f98d2fe2fcad93721e34880a861572d5110b18a917345c5391b1dc888a353c444808548b648845d4915260c539593322044894f21446c9b94923e9683c8ac90147d0314323e2d2a784932217654933484a5)))))
(br 101
(br 122
(k 7 20 0x8d9525649f9790ac96281a1e1e49692929221c4d429d3310a2364a4aa9471f4bf0bf2ac2745f8a741c162538970c244cb707d2064081bc4992d2a45889d1591f4439292022eca99492cc2245744d92a23cbc88717e44c3898e30c2465491b25a2629589d1062563a88d8c72ec618ab0549234f4a696e13a8389390e1528989e90f27e1e48992214e2ac4e87918e564879132fcd1)
(br 97
(k 7 37 0x13a509a732a4ec3ba4e2ac2921670feac8d25acbf10e4ec2ca4e4ac8987320610c308538d64b44e9221f44088d2d224c244a3142688c516a17e4b83b8d12dc2047912b2cc4c49e83c97e2dc248c51424ac4ba1e08792268af20bf19c3b88d10a1645b96905a89e26c3790216a4ba0e16e21e4b94914e48529)
(br 137
(k 7 25 0x68aba55ca291511a4ac9396b11e1fc48c9892711e4ac4096a484204b11425e4564590b505d85d9265a8c512a20e5885aad623c692ea1625f89e89e98e4549087f20216a5d9070b268ad24b42fc5b82ecd15649d1661a22747908392a2849586893a2cd330c70b25185b93f28e1fca905d8ac8ab344bf0e628c4092b18922491)
(k 8 27 0x2dc5484a8bf0c713d4ac9185da3e348a30b191b2664e94d0c24545914712e2ec639372021c4b4af229a2fd0f043c3f10a2544692208d43c4993b1a23185129a31c4e8ab2a431d290bb2dc59a621e431c890530951f45888741c61c0e61ac4288729cd10ee16412129ca7ab2588c52d240c2ac448b1275590fe4ac3d8872221dc3187d1625a44283b8349a25a83a8b210e5397e07229c469460ab2542d4bf25c0332d447a421d4819a7142254519691124ec628872043c8398a38ea5b8b307509b0348b491243923154b52b2234598a71462542192d1011e42c8c531c1628186897e8782d42d4b121e57c3d94e2cc9d8510ae2ac14e48a0e1146888d18e2dca916b13694a4e10f1460aa43cbb0a21dc4d9221d4a6895156034922a497e5a4948b716631c6f))))
(br 152
(k 0 0 0x0)
(br 129
(br 99
(k 8 22 0x4f53d26c519891525d45649914a17d2b28095528e68c43a9293821cb35ac49c7d0ce5445252d05d4b494a8b93b514c397913b5744bc1e52730e58c8b9592f2908978a3a922d29a83cade09b24c990a2a5e8082fb125b4a582d6afa569392309943cbc95922e1fc47857d2b13545d5b12b4b4c32ae979372a2624b289ea3e5848795d2d24043053516926a404890bb21e4b5590bf5141a4611171f42844d8b311a4b48b98612d45cb4979152528c78a528a2b69a87d2d6939ea27a2a24f4c30f259ca187f11e564bc8bf1274dd11)
(k 8 30 0x59825d2b4d42561320de47a6a5f8610ea2eaa28c514259c9d96915543c6648b2d6514ab8c109d2cd592c6202b493b0912ac628a108f1d428c4687518258c55ac2484405492569ea4e1224ac91a7e27a8d8959692f258c9d9594442aa4ad274b42ce8792b3d45d84d449d3d13d26a8796913d1a45152b090a02bb83c8635242480d4a32564443c96328a24c5912b0a30ee154b18691264ad3d344bf04e97e43828d0f3d4508bb2ae9785190151c53cad8525210a78b54d4bf266515012f251d17))
(k 8 38 0x27a4bca897d23e1e44991f12e5449f85d2da50cb3a522543d46193f2ac4484aa2e20430cd118a1641734bd4526430c79051573284b68c53065d4b388923e254c116322e4d92d1691eac489f92f186898a197e12927ab18bf23e5aa565e4574514b996d2be2d4b38ab11e618d12a66047aa92097b8a6cc5aa5625e8a93d26a23d3b12d2dc24c5a89b13229c4b95214eac817eb1a5626c31915246564908591ec4f44bc9fa422945652d26a4a5270a715f12d4849e8bf4ac3f88f22c45c9492f08b16a45ca509548c2552d18916a898a191345445d2115d14a315590bf1ea2a4a70ab1521545a9231024bc8a9a21024b4538d130cbb1570539792954515f24227a9495913222e9789a81989724c93ae661849ada15749ccc8d130e5e4a695121448cbc92f3028983b92716324e5648b94330c688890c35b5490a717e156979512ba204a498914a49c688c498252cbc8590f2564899ea2c65644a4f547d01)))))))
(br 139
(br 117
(br 137
(br 143
(k 6 22 0x609451a22444e8c516a2eca39372ba4842ac5089f18a1cc8910a484d588f25a5c4a505293e4886395e1e412c990af34c1dc638bb2cc244348ea1a15746896a2fe5883f84a8b318e5d93f1a61e5114e45c4a9)
(k 8 29 0x1472c4b4a22254624205412ba48c9b97634c509452e22bca68cc8bb2e252cb197d1362aca68833065bc9f8d74841162bc818751221f441a8e10e07751c9f2ec255550ef2ac2248f1ae4b5390bb15e5a4d115d2d26095f28a11eb292f26e274a996f2ec689692422fab093910a22c514c116a5347788715e35d1904e96e4645289b15e3447904f84f9572564dca2a322d4a095d2729984e9de21c578959ae624b49660b74cc484ae8bca820c4bb25e3045a9522824e49698e14529e6b52d2fa624aa85d89b11634c638b30ea20c5597910a224b68a12aa1e565122574a389688503dae65086525653cb789b1632ec488ef1662c539119272574349472bc35cadb2a232c088c8aaa729082052d504464ad8692da574509551225c49792b332624a39412a4c512d12d30499))
(br 144
(br 122
(k 7 29 0xd635c8d88b27e26c63873072684a90fa13a3889f0691d42ec6133223c2a5790b11352ed290b12cc274c30a72525085485daaa5751f10225a8c8a49291232a5330aa9863c829ca92661a44d4c71861e48f9a20d21e48894123e5c4ae9350c22bc91)
(br 119
(k 7 20 0xb886193a41cad851d491d45244f96e29e6b89d9a648cb087313a5389f12e528274c31fc4cc950a0a5258851d4924429c5baaa29251d370a51c4b597112e2143e8b10f25352914f0a55344b87510a62549079244b08a4aaa628274d714f20c349520ee5cd1f0c31a9147244c50d24a44d8b74e41e4838ab3445845894d2b634519)
(br 131
(k 8 29 0x9bae614e29ab9a525542c4bb2661ae284c523e0af554c497d26a254428b729a3c8b4a064641a52d14726e4cc9f94b2a6214cc92d2c25f4ba91929a50440903294584528d12442aaa097d26a4fc9484a4af654999532e62fa638a0b261622f85391614a428b7137284a90b729e176398d30b717613e3e97d10e5dc558d15fc23c6995e10614f29cc325e5dcaa97d23e1cca58ee252c89692a6a493a2bc5282d372654b898912a064d08c70ea124bc8aa98a2b69b8548b70d72852915d4542042c8fa0ee8f82cad22668c88ca5a13a2a4d102c986292bc92212247cb49622d21dd350c32fe31c1ae5091f4a429ea4a5a2fa8c8488c745427553115156b48b4a6a16e2ec5291f1a21343793512906c6395322a578ca9692c45544cc9b9624a45d1a581)
(br 138
(k 6 18 0x1762526b99110627c488948a91226b4c499113e445490915c4be88fa6a1474a569149152b09292d2252698b34dc6b9332825e4418579222f23c91127627cc8971654585bd)
(k 8 36 0x81a9e4b5470538bb4dc688a393a292488ab1362c585322176ce82ba949492729bb1a162b389c92918a2dcbeaf2246478c30872cca48b31a6465372e66b4d086118a214819112822749697529a5c4478a3a72244b397d276644a509d18ab098317526ade883097976534b889d26a18a489291565042ec9b94e14ea38c356c4f86b8349632f2be8a928e684889292825749c87d26a53448a663525243495b55453c0d6b4a8e2d2465852f259cb98d4aea2149f91124e4bc9d854a82344478831362cc4653325a5f4a6b2a1892745497914a68418c5994914931c4ea52292be9732e21732a5551294d4604d105298e1664f8d71e414e2bc9114217d284c70f24d434a721665882949c8124a54a42a56b342ae8c4a5a356aa98a18a53cc49332764fc3489d14e6644f8bb1665f4ba92d1a22459509d1492943087d11a314589a11a95d4ca9714651f)))))
(br 151
(br 143
(k 8 25 0xd64b415627d6340c4195529664cb597631c2948d1629c8a78d09a9162b1a6a5fc4a5951634dc6453b1631de2a49493b12e6bd450834541066b827d392ad3319920539266194ad95722a22a418850fe6644089714215558c1896a2745f4d4a6a5d43c93b1828883d452aca8c86091123253c948c71cc2fe999112725ac55cb5106574ba94b276304958c715e1dca794552431c5487f1224649c8a50af2d48a860962182998d118a25c27ccaa06c1857812e4198a3bca515627c48911081304d3)
(k 8 35 0x11913a34c44a922ecada322145788f0e24dcb18a12f22241890312a29a5494a1ae7785d93e119534b102952d2ae4dd6565452d2b0c56f4aa82bd492442ecbaa822324c84aca7ab68889dad21627a8a0aba0994cd45048a6e1f4a29af2826646393f1a62d4619831a253c95a7214f3d458d5d1de51453ca09654b430c5a9072142d6a593325a8c81fc83937186a79390d64cca105da9eab8ae89d2ae1eaa5a220d716a30c62aba5142ed8f4ac2544444baca55c399331865747786b9ea2225a4b8a56ad86392b17663cd485a9060bb2949f0a51dc618528c55ac9389d2221824ac6189d3bc9b8449ea25669a929484e8f511a58c9c8bb0ee444b4a6a29e0bb0d2b2ac654c2a49f09ba8a54cad94f4ec1bc7d0c34d42849da5616e4d55703bd9537a94a2224515))
(br 88
(br 193
(k 7 23 0x4ed2320cb293b2822a4ad8992bc969532061cc9984cd2b2aa5989698a16e8a895895a5253caa96a4e453c77967165314419072b64ad191392442b68397f16951cae9412a65143789993e444bc84648f53c2069a9232a6548959364e456c4654f2560663ea5213527c43966152445152ec13e2649c8a90a75fc778972cd1f06909f3bc27c9c89716618d1f2aa5844d88c8ae46c3bd070611ec3bc8715e232554b712269853cf525631527)
(br 179
(k 7 20 0x5c4b296d1525749f2564b45595d302504b8a8a5344b55514151c5c4991222d447c308a94d426a41ad22ca12e629632f25bc5385389f2949193528e244438af08c9565a85991e0fd390891562a4a2a2a08f23e9695b2ba5540fe8ca8a0fea694128e03e0fe4386322454caf1525a48a8b4a6a5d83a94717626c51cef0ef2844f91513917648caf13b49c4b5111473d4b7)
(k 8 27 0x1a62ec2dcf515e5ad2931a1d45dc508c14ac8d9031294b4514948c22528a89191f4ec2ed6113b5743045d89f4d427d2709b30a6cc9f95710240c8d92d342574b09272464ed5308f14213e5ba9a29a4884b56322a4a4ae95324e6289aaaa26a5549f9194440d31de25c4793f1425983c86a2fe628539228f96916a222578b724e29aa99614e42d26088f90e1fcaa855a8e14e3d8b491e1822ac9d2722525484faa623e5a84b54741c26e598530f647c8388f156508910c120e6288389d1394643f8889824b43084d0d256c9b8f52a65d9271532722ec4f88ca222522ed4f24620e698c504d93e5987aa4e5ba9612b4645993f0f22a422541119314839372d22642cd3524e2d28a8a29373125748a93547d75)))
(br 165
(br 53
(k 8 30 0x2dc9f4cc9a9072fa4ecaa9ae18c29d672b64dc8192310658c9c82753351cba8911370a94cc9189f2ec1ae5b9662be4dd1504a4bb0b64a8a914235c4ca562661424f88a9666881dc509552ca4f8b1a0e2dead881a6e252a39752d40b321cbb040a222242ec7727c3484f91e16a654a72720ee444910c713e508528671662748d0d72642d4468b33443c89491514231ca947c29c4b45d88893a4f87b10623cba9552de61849c94b2a2769b92d27254ccf9552566289b84ca3e2444d8c334c4d4599232764b44dd3309b4a4ab8d31062929c8f509b5544dd471a20619a61c47a99315226d574ac2349484e93e58cad8a946427d070b347cef)
(br 60
(k 6 20 0x13322a27c5283f8a66b8b30ae1713bcd306093e8f84d90613ea38284a916e41c5998e25a47d550ef4e431d2b0c7344464948b730c0a65b90324615c318d318e18e4194727230cc50b71ea3a891)
(br 67
(k 8 23 0x5da6e5244d8b311a5a4a092726a4ac88824e778a15249b8bb10a142a391107b4ac305574a44e44690324e5a4a093522255c4f94959c4dd071195849588f524b684b0fe6443099511a2641a6a48b5142264b6ad216ebc877a525844d54124e2565051112b55c9da2a28e445550c70c129c4a4bb3d4106608ab0832ec1765994a1fc429151221064e899152222c183b8b32525a85d8c728a4ecb39752fa4546891a276aa896a0618e2d43f83fa7e55d39195232224839833151f)
(k 8 35 0x28ea391113a8f9612d2554a48832ec4d89914734427d190fe4dc318ab0a64cc2ed0710a5cc5a4a48d720429ca10a734c5489585249c94e8f8a90672ac818530fe27258cb59352aa5a4b09531ea40d471934649b85d9065bc27c9b20e63827c4198e1fd3f06b9022ac4f96626e13e9986ba525b86b94714e31251cab0bb2dd5b0692522ac204948712ec294b71521fc8f0cab12232b897927e5ccbe96d2aa5849c83faa662829c598b726a4ecb3937514be9632ea5b44e8991294644a5692c25541a5110ea0f69c8d11227785d9453025a4699713225b45497916e2529a9750d74fc9b9032763d48389b9572764fc548b71ae5c4b49a92da59c7a9072b64ac9aa8e132aa8912c2256a48609354cd5d))))
(br 148
(k 0 0 0x0)
(br 179
(br 97
(k 2 2 0x5949692b)
(br 74
(k 8 25 0x5789697629c4f97d0c50c25a4b09390f222c54a321224e4ab1471025ac319a625a6850723628a4b49c89931227c8d9661391d4d1133464b78612a65e4b09550e25d84f9a64ac939a11525a4918d127413e2463189b2de5d93314a46c4c8571522ac6b9121a64b4292a3b12608465332464e4c48f526e5b899825d2d5248d9472aa25a9d9a124e624b49372baad83484b53918412cb71395bc54869861152a382586a2bc47c770d5a9251caf8ef15e2655b147584469270835a5351792e2044629810d218a549272de53cb49612361d44e9892ae574aa94765416e1cc5794e47d11)
(k 7 21 0x4ec689664e4afa3e34c7a9072820a747d3711f5ec88820c62ad6a385c51f27295826a5d9472565bc830674dcbf8d358c9391b08f27649cb789b1ae55c4650740c47c15e8fa7227447d0315249c8d96a1a641d530632dc26a4185496623ec18790bb27641cb713746c3985daa626a51d2b0b334c2929b98a264cc8b1af249d15)))
(k 7 26 0xcaa8a604d498d0c51762dc528752de1a48913a4d42ec5c4c525c628b71dc5985d8c5122b79731351acc197f3222e2e484e93e16ec6a92176b084652d54c468a995f5e48d8bea4e11f18a13a9aa92284be87d0891643c9952f22a4d09610ea51491a8e2562928f8ef16e465112ba0bb524444a2a3eaa84493228e4ad69))))))))
(br 119
(br 105
(k 8 24 0x2de4f8c51352364b4af11229c2cc5788317e4d9290711022841dcb11561629d841d293144b4558bf22450d1507b1644d49151451c5391522226c751451474ec8c93335a4bcc894b12f33d390a295eaa86284c9450ae27ccb95e2ac9796f1224ccb189b27695a8a484198ab10217e52cb28d61c44b4992ee25a4452f04e8d61fc4f8bf46419ea5a9e0e2246998822322e8678ab4ec13a528c50ea1dc7909b156438a793b26a4acb49191321fcaf09a94515e34850a921e515095a96b78529430f24ac4ad2f2422ca9c8a5a462ac88a526185d4c51452525292b47c29248d1528e2cc2e8bf12a1fc448c52662c48f98228e4cc4ec579112de09659862a4623496a721569789c87726451d2b0588912f2514468a14e44c88947c6089683a88b29a2ac4d86b2464bc909628c85f9215a513)
(br 143
(k 6 21 0xb191330a61cb79572b621c628b12d62acb30b11dc1947f1a22240e6999ea0e61062cc8c95e9185aa561a248897)
(br 97
(br 87
(k 6 20 0x2c64552b2f64649c89c95648c4ad0f12d5e41e56f1395944ac93a522467a94512b21e4385091114a4d4468b50e218a918c113245845890ab653c3388313e5bc7a90f2323f82ac3152b2c64b4bf54c56d3b08b27651d13)
(k 8 30 0x222528b526a21c4cca70c54ac5952d0916244e4969320998b1a9650cba87f524979228a83b92d5e44848aad22762051909143c294792522fd492d23443892d1330e4678c50bf4a44cc879324642569a90e256c7888a4213350c558fe21e2ad4712114352caa91922253c83ace0a14449693312b156949072324584c9195d4142998f226a3d44da5e2922667a8071434442f84c9164b427c45a42528978b09072324ac284794cc438ce28e0e66f44c95b20e554a69352729998922214a6296915643c43a7625a06b35c6787b1361fcab8598f222a4f963106244968c508351d4913262487893ad221c55c4f92f10e43d2b2044e45389b1ae2fc6294721e454a78f52525b93a12952c485631212d4bf90f1392448392b48c22c5e5430ee46496843a5e56c9183a8f24ecc102944c93a2d45f8b7182999413125a513))
(k 8 27 0x16e94ae660c455631222429997720e05b8c6b1a6e5b51b14a236588f528a1825fc2d8d12764cc5a96349c9c89f08b16a9586792e0b146caf12d23253ca289f15e4444d5152524e4bf1272669188f0bf28e0c549ca1aea1629d893a4259c9794b1122924ac41a3628618a9595335c50c688c111b2d49194e12935c908bf25e55c9c9472dc274919ea2724644c8b50ae069152464b1132244688c12bc448b70e68982d52312218a4642c48c97e34497a26224539151fc4ac97058ca18e62943192346c9d9470fe25c5893923227ca29071433d44199e5590f05887aa3243d3322a0a9254609ae1332a46b12d292464274f526e50c91a5219eba8c08154d74cc9189b0fa4552109d09f106678a712a284a511906b4cc8a96a21e5146792913e5f8454909ae438a187aaaa2d49b94f22a56c9718a2ca4a48a95e0909ae99a7218a2d4588af18256c314a944cb3))))
(br 107
(br 129
(br 93
(k 8 25 0x4b2241bc8094559cc884907211b21cbf0872d4254225410ee09559c5fa5a17e9a89c8925c4a510117e12c9a9750de1ecaf0b3a7217e9aad214725499a2225a404505351c42fc10e4449d912529331493042c9912ea4b457971464a69552fa63c2e9110a5254911492d44d935342094268c51394cc3085aad20a52449d87d33612c998390b21242e89b16a4dcb4a02465210c110e59810ea3a4250c9994513750467867a6a0d6379650c5464879522fa5549996d2ca5743d8550ce5149685f52125aa4875232184609750e222446a3e2822ea534aa95d1375042757b484c882c8ba28244890a2243c405450a0a923045a88b15243c48a6a5948f88ca664081dca51210da254aa93a21c598a288f2046084cd212a41254114d2824e45f8752762a489034a42ad82253947c44452a5a30d13)
(br 128
(k 8 27 0x1dc5985f8644b597e458b311b204b511a27e2fc27e898a526a45889a7617e678b327c102598825142725f93511a5a48c95e08927c5d0b312219e27cbf13a4a85982fd392bc7904196a44c9b92728a2248d8951ec5f4a104595e4643d85d0e22725f8813142728f84fa6a59c2cd372362844a90e1064d4ad98e08b4d42944d491096314a988d17e2324d45f93a5a54b1390ba8989a94249c8d8c730c296225350f244cc106b0925e4b488511a174a489d12a2944487118e3146089a8d20ee508528f21d48c8618910ea4085284c8922544689d292314b48a1232304244810af1e57d26c5554b2453b2be584cc9791476045098d33a614b19752aa6b4a7852a9a28e24a924dc9a8a6829549144d087d2f26f49a9612aa574c486f3529c8be9895a4555951335c4388654833121643688123214a4596910e31c30ca11a521)
(br 67
(k 3 4 0x5a9062fc3a87f)
(br 103
(k 7 32 0x5f96b05acb311e4fca194528e8c8850a52fc9a89ca3ea597b0a926a4455b07920e6189993928e4fca0893a422ee9a91f2d41165f8c523e4449c8c3244aaafa6343a9a12c2574a99652e2624a386b11e27c3885929a514a09350921a4468618b3264b48893d452c5492a1432423148b2bc48427c4793a314578950b541d3b03795e8d84f88f8952722648885d0d65988d18a1161e4af11e2247b)
(k 8 28 0x16a04b17ea59352de1cc9d854936444a384c91f2d49f08b1222e8628a931c47c6314223e5784f94b2cc22c4dace24e4ec4d8244a53148f8458e616a5984d0b31842048c8ea18a63847c839273148d8690e62d45995e9085f86293a6080b64189b3149a84f26615e4e9691322a447cc10ca2cca092a14b20e5493e444258690a522427d3922c5fc5b0ea13322c8f2f60969d96f1192d4ad8c72820c66085a8e647c5983788893e5a44c8732fd1316d17e60c4884091f116254b786124e5a49084891f56c8893528e5287316613e6089c91a1064c94109d14b1665fa661823a814c9089b2b647cc52363044c88d0e6578ad86b0bba4212c9f89b0ba44493a6646cb515c2265ac3897b2b60b2b291f2bc3088911a30431d4b11f15e1e43693a5044c8b51192cc9a8951ec44c9d87729e26c51c2444f90f121204a51422fc9a93a1ec3a8c718246cc3)))))
(br 97
(br 137
(k 5 15 0x464af8bf2de2769f92f24e1dc31cbb1194442ec7f09d5044e48509d4b43155b13325a28499)
(br 95
(k 6 34 0x1412acb684510e23c3692b274288490b21849c92710a5143e86b18a26c3c89f21e0e43f94914a1ea264b322a1745b9111010d248877)
(k 8 28 0x11b1014d42e9391222ac4f92b10a4b54b10f29c29d3f10149c1e4c7011e1fd4b3049b2224e4968911565d8a519e17662848a6611b1eaa594127e49c998b314a2149c92d087085294be8bb1164fca3a321ea22c6d13e4e811e998cf2644d4812c21e4938c714b244ad975222266a492b2fe35847a0e2824e496840a324a44ec488874ac42894a2a1423c85a89b14e1e44299e1763681dc9124e214c51292664f8609ea149266a593f26a202a090f2364ac8a89f2524ea5e1422920b29c8a10921c5012520b51c51911b1e45385d8a73141a47f11921441c4ed0710e348a4a8e56c3f89b14b53c810f2292428911614545f46d0a4902aa9792824d4245391074a441c390a12cc2149f2742ec3f8a71422452d222020445afa625492d24a4388bb274f50809422d4339192721e49f91110a29c4f92d31d21)))
(br 93
(br 137
(k 6 13 0x111515192bc88a7226e44880a5e2cc1dc811824ac14a448c11392753316956c222274892e2484388c116620432a3e28a4bcaa95b1455948f95212a57a965b952244c48bf2de63c4645523e2a69c8548e23052d)
(br 141
(k 8 21 0x4dcaf0954ac1f9472662d44489692f1435249b91512d4844acb51a42bc83083a5a252579552665045252b22ab68b69022d24844a496a0e26e8a88153c2daa4aa6115252a192f12f26e50d6316f48448533106888578bf09a5982fd1126a5dca58b325a2bca9aca25e26e67a76484a3a521bc8795519e6cc9a99317e4bc8895312f0ab2bcc094908611c378bf1062cd5b0835e4525152ca4ec77022d2912921c5ba925d4aa8951414bc1c44ec814842bd4322a2869b9334044a49a8ab4849b95b0d650c579521f42e852d290a94d49b8752221a4ba95d254286255292fc20c6103493a5e49103a92a21cc104a8fe10ea79122528082fc732ca0c6458894cc065294a90721acb29110ba4049d87b0c22fc9996643cf5)
(br 153
(k 7 18 0xa48cf58c812da6f4a29791ea4e494811294867a72b1881254598b19492525944a5192563d4a90ab12a5f85f89491f17e4a98213637a22c2dc9527454a960692548f8bf18218c4091161c4bc2acbf15457c116a3a4201f99ea392a1bc72d2f2224ac8f8bf0aa2cd2d)
(k 8 22 0xc994b052a5264d492d214b47d1904692a8f8c732e5bcb4953306b18b34e43a84d549454aeac64d4be8812b65eca19832da2ccc39151635d5111491292fc8b08f92a1d452897922274ba9152bc29e4e429a2250d0f11f3d41523d4a592f4a44088722ab385491f4b40af10d4351c4842244452f0a94841f91929e319471191192acaea8612a1369094f25ea480f647c55454a5e319470a623c358cf58c5b1412569c854c45a422385ec536bc59ca1b0e25e4650f08796ea58908a9a3e0874545d5215248789a9ea22a20290ad22aa5252f0a4a02a08a492f44441d2d0c3a9223cbf89b2d250c579672c2534968ba96325a9790f4641224d50118e4bcb494f12f60ca18a4a324b53920c29e908af18e234609870678ce21d4b21e13a4a9392cd3b))))
(br 89
(k 8 23 0x22a12a2dc4c9154445588b25a454bf0794642a9210b727612c4a86f26a484cf99e09b4848c88b2044045d079132358b28a10674ec4dd112d42145aa5619e2dc8c8b52763d4a94cc52c870bf1824ac438a0a42174c8850941242444b51334dc2429492b16a5481dc7f0b559c94a2a102242548791322fccf46c33c59c9585d4a45499111a304539832324ec4f9152bc0af25a6791116a21c4a8a146c80850932304a28f5232ba8409013024ec2845295e4451315b15b0cf1cc5a8bf14b3042ad134cc9587b12b2bc9da3e12a2024651322a5fc2987b2764a4c7)
(br 85
(k 8 25 0x4a45b49505f95e8093514a1165a91108b20e5b82652925a484a694914e224f51421064cc7a95215e4b4a498a029a3e26c379bf0d64b4ad98e2224544d5292963986719746c25e6392d13a2446284488713a24462aea5389491522c31421ade49c22d472ce09922c25a5f89f255334ac52420cb724223c4f91f132624298cf296464938c72729d83144a4a92ca3d4508b746c33d272724644c8629122369d895a2a202d58b1a3e29c4acb508d98a998bf18e31a762849599d2424b4358672b62bc8f852827a32274ae961282484a90e618e5f82251f6dc504710c52dc16e3985f8b73564595d11a9987512223e4c8b52d22ba31cb2899a3e2249d84596e272224a118a808969192824849989144513)
(k 7 19 0xc516e3196510eb1a6e2869489b9214cc2dd070c552c1bc7310730ea98679332fc2fc1a52920c1745f96a276106b393715e4cc3192f45461c3152b1063b8949ea06096e4582529092a5794b14e2d42554114a16e408a5a2a1b501))))))
(br 129
(br 103
(br 122
(k 7 23 0xaa92d29e4cc2e96d12a459552442fd5b14a095504bb0d25842fc9992726aa482acbf30c2ecc70a4a6a3c8cc97929257831ca5a6aa18838995a42745789694126a5e50713e1225289995b2fc2ec71102312588579869084d5712422ed1f04c93a254c48a50fe124bc8275491e4404c718943cb48bb2cc6242c4b8ada224468a530a55cbe89f97e13a22440a925a462440a8a0bf514992ca17e17e96a9a09549cc712d52d19)
(br 97
(k 7 22 0xa79072a659c4094718a48c41d2f14f14a48c5591e1a451c5fa5a4449f93312f0bb41d452d22428c82e9074ec4848c94529e2fcb3069a9e246b18d115e2ac52d2f1762ce9d89d28e4cd3903da961ac489015b456c8c90f28e27c9c93b2362ad27)
(br 95
(k 6 16 0xb58ab26a5cc979572b646c20252d9f12d25d1f5144783c96641c9988f8b6176ad85f1452ac5150f23652911)
(k 8 27 0x8b12d59c4c98316648c9994321e56c4593b17d4049fa8a14b51535047a5aa09992d24441474b44796228ea599913a55c9f96929225a8f90121e2965953917d50c276588bb4cd191352e226a9d93f33225abc858a9e2769189da825a48890f202ba84648b0622142d89d2c617c8892d29231ca584653b2cc5491b20e3c84e4bb28241c4c8a929231ca193b0be664b48b521e4452f0690891321e497a022ad2713b0b32d2202a4939464999632f241c8fa425283d92f2865ac3885d962484259812c62551f2d256c35906264328a915622c47d732c22c2524585452ca28ab895d20212aa09692862029a8991351f50709187b53cd105917947c3887d24650c9f9774640f68f966152524a1a3612a2cc52865312264a29231434649687723612d59d072aa0f6ba92f143166195652de504c18809a69d88f84a91f1474e4b10e25349f943236162a08b3222b6846d0149caf))))
(br 105
(br 128
(k 7 22 0x28e4dc6095d27e63ca189c98e1bcb594912241c619232aa1374ec2441bcaf32a604af86926e89949286156638899862aa83a4204097659d371862469da8215e4ed1b04dcaf51cc787310248d1f04195e4eca194110e31c608bb1362cc4fc6f1024b82269c8de27eb597e2924849d94b17e22535)
(k 8 24 0x3565d87744c9192d26a4fc1ed071132ac484c32865246082953720e058a5e628a39121b49688112d6644b58909c98a4bc792d25044ca2648c9aaca26e41c970790c304e8ee4e4c186f2d650c8995e22660c9f51c6092f13652c598bf53c12a226898bf27c5f54f2443c83d9429c83d91217e4b8a596604d1622249ca8a59490a3217e4c827c5797648c8c93f10226459b121652faa29475245242c4af4d413e5f4b386324654ca186910641cbb16c17e41d9310227c9f9530bb55cbf943246c582c43d8972eca58d61352bc8c8a52ac60a3e12141ca296b29646ca492d27e4d4aa8c30a6284870598ab2942c86f12e20c398af182182a383597e28a3d889ad621c6198e23259c5c45794724259ca198a08351c9725e31d3b))
(br 88
(k 0 0 0x0)
(br 97
(k 8 26 0x4cc2448392d1822265089f8c14cc8d88d8f2242ba94b51c25aa393325e514a090220e3149b0bb5bc4e4578ab0ee21c639194442324e97e18a204b312148c484b2826c810f2898b32225043144ba7252c5f90f29425a8388c94744c4b8b317e52ca091156c4e49926a099a3251cb894127468989132284609ea232294979351eab48938ba939276684cd9870b65cca586b2662ad21272504998c51222743c94f0b657c5a94b276175471822ec5048144c27c4087908141c4b9362725252f1390b4a26a697523656c56d2714f6549989cada5944e54512f41c265412945ccb790f2ce31cbf91b2b62bcb3091048a722cc4791b282264a52fc2ac1fc9b1661f45087b27613e31c46a9629e624a5ab629e9085fac20c28389c9769a89094d2725fc839410af20e5056748d01)
(k 8 25 0x13b0a3a262264851f2825593713b1835f45319c3488d11e20c65d9358c3e8751472ac9d8b50aa8992d2ec2728fa960c22ec6296610607f294bb56c1665288f9763d89c9230964d4528e649c15c12496897a764e4c524e2b63a83f8be2849b096a8e554a285f1425f4b29430554eca092725e4d4878c13d44dc9c90f0ea51cb59211392d651cad94f21e1f49b8ce21444ca12464d41662645d8ce52855a4e1762ac5091224e2945089b29e1d44489f1e44bca294126a2a818c791391064bd4513e1d4558a10e26281324e56313e8994915624e48cbe9365a855855a3223c2c96b2b64d49c8b30711ecca84d8f20d24c8478b5a263a89c9065784d48930501)))))
(br 141
(k 7 27 0x2ac9a9732c491933186679670f221c4182c4908c348c2386f2e616e0fe28424680949254b699d1495c45248a9715d41e5912aa264af0da242409a64ed4f21e189292594b899ea793b12e2244c93522a8384d8d624241861b06292438ab2ce488a79672b629ca193725aa592f08b067a0e30caf121404c189da9621c5b8a10d619e4d8ab25e59c4194a20e5f89b9664ac7a927)
(br 147
(k 3 5 0x4e4809350f655452cc3)
(br 105
(br 137
(br 128
(k 8 30 0x17d2bc258b711627c148390912642c8655740d2d48c2155391021f4254791bd2cab08e8aea0629415f42c5654e44d88b1564ecd4991342624132c288532210ac48c52f2684450da204b0ada2ba468ab95d2c230446a9a26e1568f93b322272b09650da2054513b5c4c099509ba72b484e56d14d5145153b15e30a2c9612866544eca290230acc93730228ab293335a1b4b8a3223e4ec47d37332aa8379472465acab88b16e31c598a698a6642c8711025c45757923215e51c51d192ae4cc8fb2a19546458b029082462dca79656a42bc911366643e96d4e428eaeb2a0f2b88811395342dc890af41ca1)
(br 99
(k 6 13 0x8fa8e528c307f2dc4e4ab13696aca8ca22575392de0d44a87927c4849c87d1d44652b07d06e468a092d3044c969)
(br 143
(k 7 28 0x5794b26e1d4bf92f10a4f9230ce17c4182d88513a17cc50bf1bc27cd487f1ec0ee3d95e0f63483d8c61e4508ae8a12cd391894b44085f9321763585787d14a244a19212ac4841a4166a594a4bc4aa72272578ab2dc234448811391dca389925e5fcca9652ea50caa98133a9d8d5822442a7253c3993e304598990d62c457851d7931e5f451c8909a4dc9f93b2be3b84491a594ca86d30220545)
(k 8 45 0x1f0962fcc50c22d8b324217f3153b09f304c480b69d93e2954711a08927c4ed332f221c469470c213e59c3f9650d65e4aa8ee5d81fd47306124909a91061741fc9127e589430d626cb394b0ca5c43aa72122be97525a5542ba4faca0ee308731862cc27c664b12321ac4d8b30da0fe3b93a2341662ec4586113a9c92d242528628e2112608cc9028885e5372321acb2943102514959675a405d22c449a92321cc5297d0ea5f8c3102534a2859a761366098910e254628f228e6044d048a8e28e4e81ed114cc528d209b314528750e6234618671561fc438691222043b9692140fa588891022343b8c12d2508528314bb4650704a8bcad205d9671f4b120e3b9552865ac464c551c2548d09f30c314a10c64b4598792bc14f2969c9452824fc27d3309f4ecb12aa2ac53c164af25e5d92d1862cc3996e077142588c320e29499))))
(k 8 26 0x13651420c26caf2544382524843a95e6785950c978952862ac50c8d0b229c6289d12e1ec438b70c6524af2ec3685d90230412a8098e12a292b18891325e5331535545e44088b24453c538b1a662143045d90e5ccc5848aa62dcb69230ee2bc638ab30c18e52443947202454b094125a624b4a8a22c3b8468c72d21cc809152c2504919891864b44c9492bc30d752be9592b14a1eca18cf10e164539011822644289b2f2454969332ca224488b7186a284d98e1b4bf11f2924d54b))
(br 145
(k 7 27 0x61825a1362ac5a8a55049b84aa9e50c4e91f2ec0b12bc9d9765489933ccc854a260a2a765fcc699d18a5e48f9472c614d2c4a53065bcbb26e21458d1346447c96a6626e2a52109092d31a54ca387d30ab385da9a594f52ba12aa28c5167264514a916a31ccf0f628a0bb254f52fe19c419330ea2849b25660d290f209f4a42747918e4ccbb93528244c4892b276514c341c59939)
(br 77
(k 7 25 0x15b12a58c3c9792426794b22654c31c9794b2ae1869085da6a8084193a29c27c7f0b2879202638a93144bd2b04bd3b2ec438b1a9626515080a5e4b830d1324225c9a91516eb7850cb395713e61a521ea5949d92d26a29c949154fc3789692b0de2dc8a89715e5f814a30c8b2ba7a93b23255c2ec810b6264548550860bf30d2d0f2215330679212522e92d0c72949a86f16e25c489332ac52c77)
(k 8 32 0x9da5e14a9085989d92d1a450c9513e16c38a0e4448c929166264f512e17c6183d4c30d6514458c72924b45b8a91e430d750b49192729d8c51622a4ab92d2221fc20cf516e97813a7a906254588a90de52d2112f1863b84a8a91624799e05150750ccf2a62ccb385f2429b86793329c14a9d9210f623c9495718e8f85b88b13e2d44c9011428988f90122a4a52b12b1ea44c9492d16e14a2d44c95711e25cc30a11fc4b53313322c4e87a92913a52499a4222630cc10a54fc4ccb12ac24215b22a4dcbb4ec2ed131132b6a591f28e54c3f96f27e83a9e13325ea494f13550c8f8a70a52d4628b13325e48a9110c34843c8992724884e53b06798647ca38a926e5b4a796710122a9d88b2de2c4899192ae4b44053f0f205d0c331c9a94f12a2a5432d690a0e2ccaf05988387aa92214598892324dc2652d0de2dc2cca516a4e44ba6667899a3e17689877143444404af29e5f887))))))))))
(br 136
(br 119
(br 97
(br 103
(k 7 20 0x671065988b09c9661c93a1ac55c8193e31c9789194614620c3c92214f244a4929246204c51a62d64e4a593f28e5f85989d8b349d43050d5924e1dca79611ae296a49224a46394e26c17e488f5146464ab05593a2145a89b1a448c9d9270b311615c518c726a5a494a8624650c8109135c23c6b8c51662ac5fa060d31e44e89127ca5)
(br 90
(k 3 5 0x2744990f25e8a939)
(br 98
(k 7 25 0x13d25656da72ca0d21f497ae2545393126e4c18392964fc6995320650c408c62dcab94712f59c6b85093b16e54cab96729650c9f947102b18489391f421d2752459c511214a4c08348e2090942949796542425243697127a17eb3853a5e4895122a4b450c8113b2cc918b71464a5590af183244490690e2558256a496d21e2fc632764a4a092d22628ca5)
(br 138
(k 7 22 0xa48c11029584e93e1824685194b2c61cca708760cba92f0921e44a4934acbc8b693e5084ad954fc19c524b6a56938b68c135c34c7f03ca9e1fc9397528e2049e95943c4ad231271d64f4ac83d1ae55810e13a31a562fc9e9410fea4897ab248c91)
(k 8 37 0x49c3ac8314b29c579392ae48c3ad2727428c8517e6541648d30a4844ad5d16d26a418aea7e2724ad3b1232429685fa5e595290a158c1a55507a0f5284919632aa4e49388f2b246423c6917e26c4b12b1c45948112b35c25a0f23e8959213d52909d1544588d1824f84e8388c124e22ca585151c438632e2184349551024e46b8851fc8189a9230a717e95a1e0a74a41683f0c659ca98512a25049d96d14b5242e8bf2b21fcb08214a717e5644793b21e1fd4310212b4a5190d356c458959461c4a505285f92f28c9d8a1a462563ad2112f2422fcaca9217e87a52204aa90324c53c8786124489851c5f93f30644c9d89c8c226c48cb3102206ab83895622611e979352462ac910591a415e8996e2465393a35c4d49c94312248d0f1290e22044d8d74ad3d)))))
(br 90
(br 154
(k 7 18 0xd719e4493928659c5f9211694bc87844a362369b84e49d8af1425552b5446a49cb321d68f93d1662ac519d631c5b93725e2fc9e9770eb25e5ad2b12b23622a5194313e4dc939530a54bcd713d4ec4bd4f12b0e428ccf1a92cc35c9d93d40d49)
(br 156
(k 6 23 0x488ab25e53cac8bf2062c412648a4252ca994327624e2249791933c485230ab26c51844a261471ae4895b14654ca19232264ec67845574a88ac8fa2ccb88a1)
(k 8 26 0x27a14640ca994b19e50c112678a723e2cc3e92b1462fc49a3627a4bc5b94713e1228a94109e9229590323653c244a7a767589e8bf2bd4900927a2fd990a522453a9222c3f94113e454c493716233c0fa5197731257c5253b46c3ad991262cc8109da7ab88c2a462921462745387596e408710fe09f1667592656ca788193b2b652c4192333c29c9b28e1d65896115e8c897897a3e4f5550a98a385294619c4f93b28667a9226c598b123e46491a4e2aa8989e8328024979ae4ec910a51a4188a317e305490a52bc2459911b5a4c080ea462cc3aca09612564eca78af3225549e8b31144f48fa262c63e8b48916555d0810759020eb6149f2268c95d21e554938752062aca089111f27a10e9d95f0fe24c5f8b70eb4bd490492466785584bceb27ea492366423e2ea8c979146574a89033ad711854dd591130d740c9191b1364f521)))
(br 83
(k 8 32 0x52d1f4ac9094127a554349492524e44f9273d442891922234508950a32dc4990f14a50c5acbf29e246136b19552d22448a92919e8d8c5055a561d4518c50ce1426095921e50ca798e13948cb305f9462c82c65ac2986b282639212ac438b70fe0832dca324e2cc6789113e51c879ae1234e4608810ab35c33860ac629414348c7b4ac2ac830892c42549f09f2464aca19550fa1dc3988b14223c4288d14a20c9c88734c2528f8a124c4b83493a28e31c6b12328c5551b0c12cc53c4d8690a64d4b88ab2721ccb09191ae56c5995515528ca48872dc489d60c6314638a116634c3ac9590e2fcaf)
(br 91
(k 7 20 0x12328e56d3d1394845293525243cb107b554b159c5f9161164d8919662269d93708b43c56d1b1ae11627a899352ae4dc9791b21e35c890891666296f53c5584596225c468a52c2ac8891361125593726a4b48d9490c2a083d4254eb2924646b88d22c4e92924c35c35c8b12e4e4cf09f0eb22c9b94b21e8a91f)
(br 99
(k 6 13 0x1ea9592315e4bc818eb17e30489875a9e116a7912a08b59422cc40ada2bcac8190d32261aea092321e064a50d32262fc9692f2063498a1d653c518b31a68a91f)
(br 69
(br 160
(k 7 23 0xab35c9d93d1a610e898f51d626c5988d1821ae8a87144c4993d2064ac8d9c108a5749a8312762cc559692c25244288d14a1443895e2262bc51c872a24f449d370892aa574a88fa24c34d3b0892ac9a8449364543152b14a1127a91b1d62ccb1)
(k 8 30 0x2c4938a540c49c2bd3b12a5eca58f621c8d8810d21bc4485191b2066784493a14a4a48a92b11a43c4d89535c2cd5d17e13733cf51562762cc55a263ac0628fa5791553c338831363ac378f51562242bcd713e2fc4e9822562cc2a8bf1ea454468a51426983d4b119e49851c5f96224e8988110a23415e51c3c95129e19c4b8a31125f86b2545089b1ae29458c4855f0e25dc3495e4fc3f86f0ce59c558bf40c4ac972960492ad272b224e4eca596322487855a361569498a05944c2ac6927415695a2a4dc0c551cb295b30e898ab1823d48a8eb34c4e4b309ca4e2cc6992b27a52cae9512c619d2312715651c9b8d70c50b12462ac7aa4e5181e4d72cc4b89d9a627234cbf33d6b))
(br 34
(k 7 17 0x24651c44c34cb11663e8930bf0b134c5787110a25452a821669d89528d212c43286d0a2274248812921c42fc890d262849ca314134c5f91b33c1463e8b32724f44188522a25c4989d12a7583148a8950fe27c4189319e3e8679662bc429ae28248c758d727634c504cf18a1a461)
(k 8 22 0x2520a333d03048a4e8d8d725624c1ae1844f99e48c498bf2cc2444d89f5e453c4b8932764acf50488b112b274bf30618ab888f13648c9d8b323e898a392b24646ca891514f524949190f228e1265f8b32321e51326a1a44d95e19e40c9591308935c578b32ac5094126a5247d25247c8a9791124bc1663e9ae2844e84397e27c2fc6f0a79667a8a0a262acc1057a9e2248f9d60bf2724ec558b327a23c4da263046788911a24c9a8a52923ac7a91534c4a40da608bf26a5a4a489711f4a47d0ab24444c931134f40a54ecd333c33c608bf2aa5844993d0e2525410eb45410e60844a5e2349d90f0a656481913126244528ab35d5d))))))))
(br 117
(br 107
(k 8 30 0xa110a53c8c8832b61ac529430fe28e9594e1564b90323654c9d85d8ab4cc53d2f22621c3c85591624e44cb705094e294a308b23e29caf08c9292d647cbb29e2248a88b2ce1425392f1563e84acbb2264845ba8225a037969225474ac8c96711e1fc5b91b0a74fca792704a93322649a3e24e47c4a93e16e2cc438f209325453d3b27e2dc4f95924e4cd2913313e31d2f3042ec5387922a22c4089f09f2849109795331c4ac48a860eeac88327e59c58c9f0ab29c9991b24e23e898449462c6818509662dcb5)
(br 129
(k 6 20 0x18cb1112958952ed2f24616a4d88f0934fc3d83e8b51422249f1460b531c5089711e544ab1962cc6188b23256c99927)
(br 99
(k 8 40 0x1ac7a9532b24b49a91527a55420d1f0d21ac8a9712ea594a896d25a4bca12c25a4ac94912e24c6595551ca18bb2322042e8a38de2249d88b28221c2964d4c0844a5e25c4f84b90648c25d671028f82ba44a3eca89791e26c599431152462955909ea3e4e51913529cb50caa3e2948c92f1ea9f80d227acaa3e54ca397709b142c5843a7e53caa9432d4b385aa2a22c7a96d11a142578b302c926294c312f2924f541147306538949430f648c9c8a19864bc27d1f176505214ac2248fa2608913e284959260b5092194378d31861b4a093525a59ca1a8e0fca712b23448c7f2266089e96b1e41ea458ab02ad1f2f21ac4792124c47ca10b1aba624bc967242919192b22327a88113e2cca70a24ec8988725e4a88c853a3e1428a92318644d27)
(k 8 35 0x49c25e4cd13252524b71062445a9510af4f4a1859a3246c3d427d472869a82d4af1a62cc94a562568a860a52ac94f26a3d4b586511a5c4a488513a484a70651123e85127c938378ee13e9d8938c60a727c870a606f2ea21c3f853926579790f61964f857a424a85391e25c5281fc58831ab22745293e14c419660c12461c44a8851462744889727c9c93b15e51cab0b318429e95a5e2ba4d4b88a12922041c458858a5295955272272488cb0d2224b509da7e5244a8932be2b249c408950ea244b593b4843d8b1a462329592f4cd1f0539190da4e4998771262cc45a566184f9130ee564a493511e48c48cb594931e53c2244a44bc8923212aa48ab10e1cc7d08929c24cc11394ccac91327c24c256ae838a9e4f86112e4cc29c7748427c1f57710631a3e0eea984645a8a710650c379334acb696527a12c3f853a6a13eac9230a725427c8f0d218c8108ca76276ac92915e1bc27cc1272184589662dcbb))))
(br 129
(br 137
(k 7 29 0x1472ed3b266909192661e49c88314227c96926266599670c54fc24c6f13f30c4e45113318c5a92f29e1865f85f93a2ce55857cbb14a284a593f1562cc5f90e25e27c629a616a2942ec9514213e628690f22bc9c92f2a6274a7a6e09f2fc61996186314b188711256ca38d749c2fc18a2ad2732c5995b1264ecb105e4a1ac652855136314618c10f249cc7)
(br 140
(k 8 23 0xa39864ec3a883112254ad9431622bc49a1e04793e618872ce28e5fd3b0af50c50d2714343ccf065a6659c5587510621c9397e0c3196b697d2ca544a597927a09395115e30cbcada4f4cf0da98687a9e24c32cc516a4fd390a31822d4b78950d61d44388912648c9d947162958658c314a55c958bf2ec16293ac62a630c9b12717e9b82a87d2724b4564cf0b6946998439362b24f8b68c2112348458f22bc428308b316a1a45792d2941465a8af1334f5670a525630cbf05914a1d4579992e230cac86d1026285a8e26b8679a614b12a528c509d8c34f46796a304c7)
(br 149
(k 7 23 0x4849e9862ba9d95116612a2d42c982052508a7ac6176658a795118621c9f0bf4fc55861a4e27a99862a5ea490f061861a664f4d713d4dc2889daa21d49f94b0c349c57cbf10e2ac9192f4e427a878a795f25e5f93a26610e306a48a8a1e4e4cf9911494f45a94659ca58bf2461969389d25e2ac8914f2926549b95f3123049793b0ea51c448d71e44ecd30225690b22fc9099925a58c4d93d2925d86f16a4e4608a10f22bc9398e1124e4b1)
(k 8 32 0x9f865a465b4468c11425248d84849191b1662364399e2854f2be242ab8a7a7624c6986197629e639374f43e85f9362765285291209690ea396918a25a14aaca760894b49f33c5295d2a266c53c60ccf4ec5f96713e26e6297d2e2594a996b2ee2a6af9595244855714730e5744f94f25a9a8458f213e304bc92d26a1e4c319913d52533027d210f221c449912cea79492fa594a89352aa4ed3906293d48493019e45a5a9e8791794cd3f35c0f26b9572965744ec0f26b8bf276678a12446398116a1f4504a52d2524ac9352662ad430c313a254508832c650c2766195e4dc1dc4789533cb488914a34c3ea5e14f0b330cab89728621c5f93726a2246ba7a87827d3349c03c9966793726a26caf0fa5042c9692662cc4492714a2fcb1))))
(br 164
(k 0 0 0x0)
(br 169
(k 8 31 0x4a4c12de1ec97a1e3045192f10a1b43b88117e6194129e2444d8af16a1d46591b0a54bc94aba4dc999792d626c254930952bcb192d04aa1e6085750f55ca0894a9e0954f4b295b2f25aca093346c26cc3093244bb0c314a2bc4a98125e18e8998a1765b8ab95626e3124652b51c44c8d8c51fc14a9994116a26c658ab1223d53f09ca8e5843c93d48430c4593f27c2944cd19312554a789da524fc4cd2b1424d4448ab1223144a43c87518a1a44492b18e624658ab2544f92147cd70c328293923)
(br 147
(k 5 21 0x899ae504b795b1662d45389d16247c8a93524230c32d3b10f4cc4d52913652c8d923)
(br 167
(k 6 23 0x1662ed0f0bb31c4e95b30c4ad6b25a63c9b8952be47c2722252b27a10e6591925a4dc4f4baa6a4cc9f8b12ce9d89a89a9665b94b0bb46ca389f1364bc90923)
(br 99
(k 7 25 0x1134ac9092d3022424b4c52b2594a89152322cc294c30f2166948cb09ea5223ca394327256428d370d7464628cb2265053b1130c34ac6292d2424656313b142544658c11264ad1f0ab2b23048c9150ab32c6195e186a58b3a4626c50451c8b1412944695d34c35cf50a117648ca7)
(k 8 24 0x2964f49999e1a49b92f2d22245a435d2927a30c489392669a86789d93e2948d8b10da1a446c7d12a8c853a465b447c2dd2317646c4cd193d4255232325ac5299e50c9a8b10d64dc5195522a47c9795b10e46cb6ace07f24457a2608b2dca38aca824ec18cc30791c43685d8ee2cc27aa095e2d41a5691029084cc5b92d2d25ac9f04849c92d164b5ab21163c98313721cbf04dc9c8633125ac52ab2664ae97e4f436a822660f25b9021a447c890588fa578575212b63046296f2e2594a394110e4b4b5ace16e978a3a3208b2fc9d986698224d711651c5a46b8b527c998ada320a3314b787915e56c8a8b51121d4afa1e13d22c9716d26a56caf97727a94821eae9212ec9e845a2a2ac4f4a895b0ee59cbf96f28e2bcc325e1aea089f13a2c53b0952667a82249792a43c8c95f2522cc7a89346c2551f14e48d2b)))))))))
(br 145
(br 119
(br 135
(k 8 34 0x7d1322c48a89a95d22622c992d623c288790fe2843051f16227424cc528c31c5713e1465b83f88f10a1c43485b9165a82747b3444549c93d1a262c8309f5ec3153b2bc3442bcc13d413a31c6289f44c579521464889a8c513a344a79330f547d0307d2ba4ec5784ecaf31c15e4c94b3165387f0f549c3d4b10a731429d332cc2bc5b9030a7264a50b31312dd1b1310ae8a729e604ac9464c4358608f62e65b84995d27e4e458935264af05895d20e57aca2628d818e5189f20e578b70ee50858a7652d291750a73d42667a96522a50d4b17511623caf0a331415e8a8f240c29c9308b41c3d49c97315e594ba89325241c8aaf6296958ba9151748981ec9916a57431c931791325749aa9615d4c52b15945413a9498a9e85153d33a3046897529e50c9c8c725644d3b30c4e45287d2a22646089f1623d48d8a71224a489)
(br 149
(k 7 20 0x1190eb4554727a15654857857a2a628759120af60c9e9214a440d394646988c95e4d49096128262ca19291424e49e8a918a4b4a7057a4228a8c96109d4c49693944c3146989ea06132619132428384549c95e5142d5192d62329d9410992445289da0e344378589ea9b8908ada7247c1a28f95f29a8c93b2522528392d0a893947d031031bcc7)
(br 163
(br 129
(k 8 23 0x4b467a3e2d462af253458896a425142c55b12f2a2a78a7a6649c9d89c8d12ca284518b51122c4ae98129a514a8ada2f2224a89450cf5356115b2c2a0a4e4c96a9c8c52744a9411622b6a294f106224548f513e13230d7917b0cf30c938c52ac30d4b0af16a2a468a7619e3451f0c331c5e46286f15930c638559a247c564a6a7232a449413ac152caa429e84888b306534a78891325049989d1622d46086f1a627c57ca51ea9b824267899ab24f43b986344938a91792bc33cb112a22411e679ea15e418bc89e9866085298e47d19)
(br 137
(k 7 21 0xb72e6ac8839564643c87596e156549411325789c9a227a564c0931304294c70c534c314850c51325094b0ae9212c4f51592620c74e4b29933023049e975264ae99516757cc1a3e16232a31c4595e53c628629a69d8628c595b2bc4984ea76284639862ca24456cc594f282578558b760c2bd9b14159c3d8eb2be2424f4c78d11125b543173314a58b9a3e28515)
(k 8 30 0x1290f24f42bc591122644f4a90751d6498b38ce11e4f9370a1a7a5451f16723ec485a94d4e4909952be4fc99847a2a4a45287b1062ac4f860a966191f1522542427a99e12f12f0a514e49d851accc8590f61e4c784ea426189f07d2d4b991f12a2a4671620ab1264591f3065b89c8b390652c4a91f2622ac9398e16a2646082c4af514528a2a9e31693890a622728f88fa9651a321064bcd697d0ea5948f943132508a78a1986344c48cf18a2849125a057a42284978a526664c5a9861863d85386193260caf895142224548b516252c12d452445b96f09d20c4f8948d30f51d44f95618a3f8998cf53d071191a649c638c1132344ae89515e4a4508a9112186344ab162186489430c33143451f2723ad3b)))
(br 148
(k 5 19 0x30c9d95f2a65748a8579d61d65b93919e4cc59afe4dc6993e232a582bd154848f91b)
(br 177
(br 79
(k 8 25 0x15e5a8ce8c9952ba53c4647728222c19d3308624c548891a216515e4d47a86529659c96a7a47c6884da664ec599412dc1dd030a596693844d1f2ac232344a59211565bc3e8911064e98616e30cc50b395e34ca295f2ee24c4645796e47c2454b089a3e10cb38272ac515374541222a4c596714a26c5193149c9b99e03593a6189516227a8983569e95e2748b1122062a44d99e52c2bc4e94f142224a58c55450705b9d621449cb31a630c5090725a2a4a7)
(k 8 27 0x22cad96f24e2645a89894b15f2d4ad9451ea8f8b311f19c59c8f96e13d594c497d30a8c83d49895b28a28c8ca3e264d10d12f25148f8b2abe5382d4539d6a88628d49323d45093130c2da5145a8774f4cf28212157d331214ec2ba57d592bc688cf0c329c41cb51d60d68a8a34f4455610d115e2845194f2829685e475a7a28d3714f62440caca6a29e4fca093b14e2d45645948427abc8b546c41cbc91211e2bc508a32a44f457a7215e98849a3e16a89846c1b857a2a4e53d2262848f9564884982acb12bc8f88f8b73d4224c5145454488b398616e47c4988b44c14e464ab29e14e6193b25e18c899d6049a26758af34e2dc5184bd1f16e5588b2a230c4d93b2426384e8b51622cc8c89114a3d4a7a0616215e4e8a741c2945850333c83))
(k 8 32 0xa149c16e4e97714149c4b4c11d4448938992c4a28999152f62649a92d0ae62cbb87757c698358c329c4b54b0af0a73ad1f06b14e26cb309d16247d3b18a13d3149991f40c4f4899653122a4bc9411a62245b8b129624cae94525a232908c55341dc465272ce15e8f9872ac30c7a99e14d2c4af84598a564224a725a23e9d831e349bd2da65cc397913a2c51f2ee4dc539321d6a8844d974c49389e93627667812a8c9327a85949d0da18a4998623227a33c4993227a4a88926e15e5b85596a688628b52c226c7a8c31622cc5b92729a508b3927244276688b11ea9989e94d4849a8b9a8219e0cf3445a8b35656729654cae9af4f44498b28a1f4af9371425e4a88931d619e254558651121f4ae8eb2be628698ee28a9d86298e5dc1f4a896d18a2d44e8d316633cad94b47c2ca678a0a4e27a619ea81a7218a15e9392d28a132a082e95215e908608f2224538b72968391b))))))
(br 117
(br 141
(k 2 1 0x121484b7)
(br 129
(k 7 24 0x9b91e32c4a89f27628cce8f506f1acbb256464508991561565fc5a95e1a24995125632a4f84fa329e8345594b457d3507918e9c84eb0616a308638a91562444186b13e4c84e4338751424b4c70f24f4548a31962ec378d12242bc4c8fe27252c7d47c1164acb091923e5acaf27624c558638fa4e4c50c730c1825787f196314618894fc106264af19653c458a791e26c9f9972ee2a6b393b156272ab96217699927)
(br 137
(k 7 28 0x1a24f455c96896a7e2242bc27cbb26e9ca3e13e5b84f45894f282a3aa61323f8c52561a247d150b523c1bd2115f22c7518226c428a112a2943e9610fe1bc548a3aa6272449411413143c88b18353c2ba9ea6e159344a288b282584a7a7e27e96862a320c551c2ed4d26e908458a116a8a85da5613f24c448630de27ccd94515d58c3c92d29e5348c9532824ac9931c22c27cc727e5bca78d113224527)
(k 8 26 0x26a18e1dc3a8ab31650c628a94f44c9512a65e46897f1a94ac9b82c48931a604a397f2a65b4bc9410f2c496125229e50c9e85145f5512ae2a24c8ca96a3452b1565645656509f4f453a8a1e45892f2d65e4999432ca4f4ac8ab5fc16c558990d21f42b8af0e618c8f1894e51f0b11a62ae658a91754aca892f1862fa9ca7e256a984992b27e9b832c9f1fc2eaa28c52b259c6898d068967255512c2534b291512f4f43447912f54c24c4bd2b4dc1a24ca721a22e85d92b1122a4948a727e4ecb512f30cc746424c5385d22c26e9786393e26c989332ba1ac9a8f514e5b81426389d9529b92f2825649c93f29a9082b2908c327250c9489da7e54c62a324d527))))
(br 129
(br 103
(br 122
(br 131
(k 7 21 0x4e8891671644f8793826bcc585d94a282488908449765143695d1a21f5791262143443e95613a4c8d309525a2b651cbc95d0b14b4504d129aac94524e4bcb6961132ae94135e5d4b69452a651c4f94f1962ec489612f220c90a7a57865847a5e43c2e8bb2c24f41e52130c2ac688b129e4cc2d8bb2962451f)
(k 8 23 0x16713e2962ec5194f0bb55cb308f93a2954716328255cbb0c22b2bc85da32a78990f21fcc587329611e519621a23584056b29e938274d123228c9092f0fe2149d88b24e404a095623e099404a78b3a722ec90966698bc9412724888784ecb1166574a596353c9e94112634c55871122b082725653d2f24648f96634c49c3baae1fc41891282276a7947126ad828e9c81472acad8d64cab28f96127e4d426527242464a0849d6722c2cd4f1065788c94f1462ecc308f03c85893aa790f0d64584531611c2992727217c308b30953442eca3029e379223c87524e5640f23592a27c4689d2322ccaf09e9a2274ab1411f44e48794730ccb))
(br 97
(k 8 34 0xaf20eb395128a4d4ce92108f46449827a5787f2961b49993f2ae50455996bc88c93f27c59c8d0cb1a22ac5d8a327441c7d1191465288796629e13d49c59d4f2824bca3852a0e12425e4ec4995e2ac4794b0fe2ec468652ae34c6386d1024643e8d2ac8a0af28083c827c3b87f13a1f42083d0ae11cb990129e28c5925e4fcaf2761b4a292d0f2ac881244484a511e464558b321e6284ec59a3214d485072ba5449a93f282c480f25993a0458af0f215c3face62cbc91916627cab996808c70ee1964286916a4bc52a7220204596a47a0e464a38599a225e558a7a960fa8783ca7228c99)
(br 87
(k 8 26 0x1a251437996a897f3124fc4f92f2c25344590128a4854f0ee4d44e54114723e5a89ea321564c99d05a996c589391928e3e8bc8658a092a2944e8931563787d3124bc3585448793d282aca6a0fa59c9916a2ce4bcd114127a6749798b26a6245aa422b211659d6325a514878ab49c20caca32838e18ab08e594a694729e5845a84a9a246459c7d02823898f4049513a2a44f8771612323eb169d8a39270910aca7a46c5654524e6242c6a7a5a4592f41c3e9511064048793914f47c22d1931413227e8c88d1595ccb190f25a505271274f48d8a91965144989f1062ecbf91f17f53cb314f15647cc7)
(k 8 38 0x2a24792d26a264ae94153cb193f2ae43c9c8314909410da588672362345a85f05e194a394f13a6583b14a2542c4a31a2674299161cc4c851c4489953ccd93b13d2b25a8a32f6162659392663448f14f4652718e34c52c9309c96f0fe27a2c44aa021bc9989911627cce87328e9391918e314ab05a91e418485012ccbc91f02c654a0e4fc9798524e5749a8c727228c498b313347c47d0f294558489064f465a8a2022d48c8b323e5d88c91f27622468852a9e5e4d099511f51c49ca7ace09d464938591a2574448b52f226507196272b0856d015047d))))
(br 99
(k 7 26 0x1bcc52563449692f26a30caf53c548a52820ec2d853ca5152504468951eca584bcc30c22cc4192d12a4c93909915f2cc314cb0b360c6092d29a938658b318a47cab0938d11022cc2ac7f1863045a83f94a8088314f4ac9b05514a5d83c91f26a15e8c8d1186a2862860a4e2d4890bcaba2024f4a599d0aca0ec596d2f24645194530c14aa2a8e3149307d18a4e46894118649d3b)
(br 157
(k 6 26 0x3442bc8f4f4574c513d4645094525a504368d141c41d0f2ea61893a72624a593f25628c908951122c454937)
(br 76
(k 7 31 0x2bcb313d25e5dcab94713e4f43a9b92d646ca894d2bc5589f2562945087d1594d4c497941c3454f10746427c49c345070ae4fc4d50f28e1644795e4e86110f1074f49304f8814049b2966182bcc31fc2bca312a22458945)
(br 105
(k 7 24 0x10125e5444497914a3141951f43b95e2845892b11232d3d27e4bcc594b2b64ac448a114a4d51f28aa78c10af2cc41c9b03c95e2424647d53447cab116184464458812561e4509390fe4fc4f98618a1f45d8c325e4ac449391164fd6b060caf41d41)
(br 143
(k 4 9 0x15f4648092d26a0ea6893926e2d41f4ab)
(br 151
(k 4 6 0xbb0f24d44f4ab2828392b)
(br 162
(k 5 11 0x1623149c90f32a0953153d0b12ac27a52c9f2241a230d074645349310f2cc4f583)
(br 82
(k 4 9 0xa692b2f24cc9f9412964e45d881)
(br 97
(k 7 28 0x2bc3a951564468d11029e9330b38ea878b305a26c5085131221ebc893a5a4d4a092b08093d1a269d271ea55c4d92b4e41ac838c52ac21e808a31363f864c565072ce1a4af05123c5189b06590749c752664ac28e2beb394d102164cb2ae41c95a1e20e1a4ab27413d564af2325dca09352661fc9c9570ee26c5a8b31464986555908f2b25e43787715e344464c54f4a087f26a4ac9c8a32ec1fc32d0f4fc59d4b)
(k 8 26 0x4e4548a132a4dc96921282083a024e96a5644e53d0b5464ce89eace2a443d79256574b1080a9e1f880b2a50441d8311a24e3a893835a0268850aa211a22c54976578162ac8a941c8c8b31bc99851cbc83d9522242b24e88931223d390fa4d42c49e966152a692b43c8c84a8bb10117660c68921183504af2be1a45e48941c4f4a3a6e7a82a453d4d24e579192724cc9b0a909683e91912a5bc96a4e2ec8093f53caf2a25749598321e15e9c887a666283444786132e51d2733a2ccbc8a12ba4cca88c5256224ab)))))))))))
(br 131
(br 99
(k 8 23 0x5585a9761594a42ed2d0ea2ba2ed3d11f20c2945793e6642c8539522764c9192542ed2f2424041568093d0ab13257a4e0bb2550f0af21e47c7901e54f12a174af0ea59ca592f1026987d5642788108f43c4d96328a0cf28aac8ba4b4418b7093284a08908579329e8b5156202958ac87910126c95a5e27a50d1912129c1dc9d976618628564bb2329e8a10f22645742ad9924e50cbd98516f54c255210994f449d2f14228265a0251430c688994b49585a9632a513)
(br 149
(k 6 17 0x14e2ae61c878a72de2ac5094559d5d1ea94961242116898d12bc27d4b0af34c4a51f32c608b512929461899)
(br 105
(k 6 16 0x33c489ea10125451c7d0f522ca08a72664aab2196bc8809861ea5084f4954644b47a8a127a40a42312448504f526423d45)
(br 101
(br 135
(k 6 18 0x5347a8932445d8af29e2ce2c833d5914d404498a91e4162c58b566453cb3a522dc2bc5894213a8fa6a29e3455115930cbc913)
(br 140
(k 4 8 0x51c6b1214dca28c52664ec8f89b)
(br 97
(k 5 22 0x34a42174289510f65149d88b344628ab11a25250890a261d4af12613e5384196e46c408b5)
(k 8 28 0x5d846d350c89812f29085bd59504b093b23e5f4b29511211521e42ec954d44a55304f8694853d53cb695e52c9989a89a98b4845927a2ad590721594d59d18b12422d8907d5e44288d08b1765482552126624c6f06b29c4b4611210cf2ec69058ab24085489513a3c84f8a920228e58caf54c15257879344f509f1361a44094b2b2356242808ab2a6578951a22d43aa4e26a2ec8f95118a4f4a39795141764f895276448ac92113e26a7a92d14247c51ca094d141624688a11124ec5fd3523e5483d52127abc8b784a8b126a2343594b23e4cca90cf14158d271262249d8b21353442bd211263d4508891e42ec99a8a062952565210af49c5a845912515532440ea314484b18d12764a84f5215bc359412bc7a8b528a26a448165290da27cab96118a5dcb695913647c5a94b26623e9a93b112504a2952ae82a53d0ea2ac939572764b4a28892ce624b285b92140513))))
(k 8 32 0x8b13e578ac87a8949164853515e5d84f93d30c6282ad290c31a497899274254b687a9625b43285b316214879161863e94b0ee2dc2986f5642549311249ca989918a29c590488af5645589b27a58452af20d6484294911e4176ac94b2825849e8a71864bc5b8aba421567a87a8d213e4caba0c22421a43c986408949210d25a861a320c52bc498811222244c94b15611c3587d2da49c9da3613528623cbb24e18a8d95202c93a264c312d26a0ad8f251cb194103a24c9906b27656c911161865dab2106c48302ac9229094510112a3482ecc30a649c5593b0fa43c4a93a214af07315e43ca70bea42544a993324e8c8891272a430d1b05592a5b848a962d4d1)))))
(br 97
(k 6 24 0x32c27cc3a72658b393a22c248690a75ec5d8a593268a1e4544d887a7e54c9587713921e1ec9d92d2a64d44d92b159256285151062ec5a98e0994f4298cb13a3d4539662fe32d290c72dc5949da321429091b)
(br 141
(k 4 8 0x9aa622cc5290128e2249f929)
(br 144
(k 4 9 0x4a8ab1422944e8b128256caf915)
(br 169
(k 6 27 0x23e2dc52d350f65ac5a88b26651ca194d25e4fc6392d28211f33d1529e202938a92522ac9893725626c8c8cb)
(br 93
(k 6 27 0xa393a22ca59470f628ca08b50d147c7725215e5487f11e5dc344b711f2944d515057a6a5994f0ce31c9792b14e26c9b919)
(br 77
(k 3 3 0x116578ab404c7)
(br 122
(k 6 25 0x9512ab394629ca588d344cb1021a4449331322944cc2744ecae94b28a9e9a26141e5612f64fc529432cc13e2cd3d2c44d4932260a5842ab65985192a27c4888916220c4999e4fc3da3e304a08ab2522a48c92b)
(br 159
(k 6 18 0x52c9d92f28629c2764f50f16e4cc5a8a7286504cb1cc3e8899165cc6896b27618a658b515229cc711f16e9b88f93726a2ac8094a18e95827c4c9a655c3987726e23c5396b10622c5992b53c51452a5218e8c927)
(k 8 29 0xee44c4c8a90a3254d111a31c628754c409d344cb27c44d4f25e4dcaf099344539331822a4b18c532e5849e94f26e98ad615ebd85751326e5ec8f929262274358b526a20c588a7404a5828e4d4314c72ee57aba4dcb38c11629d87b12611331ca509d9312be1ecb594110655cc714e5849e8cb1a20264a34c431d7b0ee16a3444f8990f29e8344a34ed0f2bca79372cc15e4c49494d2969a89a95b25e9e85998e5ec345432669382545495e2cc449850821543487329656c638932f649c998a72265b8344939372ce27632cc72b6579791121a4a097b2528a89c92f4ac614959410c255c1b86b1421042585513a2c46083e8d217c528732be5ac4ad2f1662dc4788b2ac33ca392714e204458731422944191511252c5a8a9024e8093129a51ca18a71011242ca1e12a548b104f89eace2343486543c548b109e8f9412bc49c349392d4cb0f626a4997b26e3145592b2445e519)))))))))))))
(br 151
(br 117
(br 137
(br 104
(k 7 33 0xea4981a44ca62534b29592a63a92b2e22ac3f89b0a2124a18694f4a295e176818348612545653907f2043c88d09eab21d48a8791324885d91213127a534a09710f24e4ac8951225790a15e2d4a10578951062344e8ab2ecb58890be24c508b52a47a85da5a17660827cc70c1156498bb0872444e8ac96a2242eca91714551f24e1472ca8aa0e04c8ce8fa660af11220c9e9273264f94628e27c4e883232182519392664acef)
(k 8 30 0x24c4e89b11e59cab88910e5a90713d14f47cb49768186d12a2044c830a5a56c9891922a49c22a4c88aa8e2ec4494d0432d29e844a7216a8c8a091a1764a8ac8ab15409f2253929496879131304c712b08f47c589a617646431d1525a274a99ae0ab4f53f14f0a131c989412b21b41f42895f10e2ac6b92d26241c952326286392b27e2d441cc51a94645096713227a8f8284c74546095214f314b89152324c4ac8378b52046087915227427cb11ea254b71071032a44c9190a935c8a8d327247d3309996e2744cc5586933a63c9590325a6293123e1412ac7d14a3044b4639320b14f51906923e4ac4d89911535c4493911546424d331392845050313d31cb506f14611c418d353cef))
(br 131
(br 138
(k 6 13 0x27d6514335c498a92c64ac778349191524ac28545344549192826394159c95971344ae8a2b224f45b9594ec2744d47d16a2c4484c51954ac69a3e3322ca2d4b5ad2224ac929266505470791211a25793d1de4d491)
(k 8 23 0x176689290c52821c47d1025d8a90c247c3c8ac84e9521a43c8832a64ccd14842ec891295145444e86109f4cca99452569a8484c549c0fa999621632ec819432a626c4e92716215e62a9e0652eccc86f0c22bcc192b2d212694982112142498ab035a3e5889d122504a9933264574a69c937226458955152664bc9412d2256ca96a0af3043053319515e5a93f2a63bc638612524ad3d031caf2561f4c51826989992125a2660d6a0ac60ea27c588e60c2498a09a65449e95d1762665a96e13a27c9d827d214a45d87712140c638ac9a2126b89451274d42ed2b0bb5a41e4484ef314555652a22aa9e89930c27e9d861a5a5946292123e1864ccbb17118e35c5a8a9112a485b84194a2acef0c315e2c6328b529a6644e9a218e6985885297647c999291f519))
(br 129
(k 8 28 0xb54f496ab2524492c64b430867272488ca9420c2528344bb1bc0865a9321263c89e95206b24c508a90fa608689461324e8ca8911462d4549452251f0b52c4272be9950f251cb48c113d2a44c8894ac6284e4bb34e524a68c71ea5149e87f35e57c3995330655c9b88f1dea793305589947c498ac98e2247a94525a18ea79512660fa5d8ef27c2ed4106333624c9585a9512de50ca38872d2575873065aca68991a32ac608639ea1932d53d14f4dc304ef2821de99a6a2563d4999861469389b)
(br 141
(k 7 28 0x2ac5a8fa2446b94f1421fc4d8772924fca08872525789d18a28c3684191518a554a99710fe2344e85a9324a495855d1526c13c9309b53c554d10a5136489de0fa9083142c96b26a14c3b95e19c3788313a174398a5112244a787f12e35c950af23253c9092b0ab314b10a314254c4c94f14a4fcae9472422a46290212e2ad330508b13bca79a615322a77a4e0b522a4cc4a8c52426b9472dc51cc3)
(br 140
(k 8 28 0x23e24c6b8ca9522fa639573524e52b27a4b4b29a11670408b5544609574ac9c8aba9a4b4b293d3444a4f509f1572725945796a528b3af22ae454518d735eac8959a613e31cab0379531521125aa9e304558932b23d468a92051ab2a79712725345597d1a6184438930d131d210c10ab345331530a94cc68a4e0a935cb70908b19a22f8ab92a224484831a626ca98b75ac18a95a7e15e50c9f9492b25c4a78a525a59cb287f0af2ec9e939266314c3024c6396a254b58c126e53c2ac9d58c2b86b098a2a1f4c32562944acb584194a9485596256c2c5390d316a20c58a6625224cc58610a626cad87a962454b705aa661128f8872a628c47ca503796e948ab09d2a447c7d18e13a4ac5497d29a4b46393212e499ae13330c9c93710625c548c71fcef)
(k 8 29 0x13d1524194518e0d12bd1f0a923c4d8a30d11f42a4489791266b840aa215e468224b51265ac689791461fca10af18e5589d26650425621c3398e5e46889d12228c990bca8ab28549621e420ca3898ac65e5590af34c4acc511f1a24cc9b93510e2ac698c70c21f42c569252505210b51464844e98f0af27ccc9861ae938544ac96a1644ac9913e28c2d4d11692b221c3f88530c55cc50b52a447c552521e4588d33bc51c9e89e9ae4c4498c71654dc908bb15e4ecb7))))))
(br 119
(br 129
(k 8 24 0x3044994913e46ca794113649c529ea2fc46cb115223e31c5494f0ab46ccf16a2aa6182ae49c9d30ca188323e24c589471523053313918695853c95a4246cc509d1a649d3b04fa4e6293d242504c19792d225c498b5554b8855a8e52c5494f1494ec638d310654495a0e2f2344b594f2824ec4d8c31392d64eccf514256588a32b22845293b15518a5586b1554cc27a26c3393a5145285298a62c4cd3b1554acc316b156a38ac8c5162608c70ab09934d1f0bca7ab482c4bf18a4ccca9122664acaa92d14a28ca38c715630d4111f2a513)
(br 137
(k 8 23 0x1331224e4b70fa2944c93623226c24d392d42844e946266688a90b73044cd270489324ecae9410d623c8d9560e64f8b9a56256162558a10d64cd4709316a6b82dd3d2728f83085895b1361ac478a123e2ac9d0fa6984983689326c5b8a513e51c126519271ac5656912d62c959452822ac9d9860c3182464b48a9146564df8494f4b38a12765f4a088d96e9885a84c9565ec309450873449d8d30fa6385aca31a60d25584089a284988558fa53c5349e88728a51ca7a5646c31ca91392668f98a2ae1412a4609ae2c456c55d630f250cbf1452dc56cc714f4643488c95751c35c938c709351c6548513e236b88a32869e8d30691525088d84c95634cbe9652b68f863a562ae4fc958ab9ae58c4d8caa3628cbe8d34c515)
(br 141
(k 8 27 0x4f45e5310f2484b4919091524265710911f433cb51522843d4b70f51365885ba2a47c244c525215525a5f858c993d49491f1422a45a97718abf8a7867922528948934cc266554b74ec2527a91f2dc2dc890aa1823488514a5387d0a654c2928f96a0a32dd151220872dc9d9530a61a44e89114a5488f9322e62b85a8c11bc1bc970a509b4c4969570e21e44a93b0ee1a44889933c2243e86794a1b42788d12a284488990cf292a092913a16a539562e63d4519c31220de4ba660a921c5597d0d21cc408b7314d70870b8a3e20cc38c11425dcab28217ea48ab926136a783e9ea2c468a562ae3d45291f0ab314498912824dc47c678792ee5e5552762c427aaa89126a294b49195c4d3)
(br 91
(k 4 7 0x2964ec508c522a5ac4d8a3)
(br 143
(k 5 16 0x2c4538732ee5549c92b2ba698a910e3145a94511535c68943)
(k 8 30 0xbb9291750c7262484ab26e27c438914544554f31e5244545a94917e304890c33d44e85598a41d2b0fe1aeb2883ac64b44644a49f2c61eaa587d10e5dc4aa3231c499372925549587aa6253ca1a8e4f413249a2a224628256b9a2a50852cf522a608b2a8a28e489a62922452708c94a23209d46448839a0e428839264a41cd2d08527c7a85a95b272314a18bf2aa2454b03f8912d63589b2941aca587d2424546285b2b65544894534c4a4a489b0b549c9c9426183d4ad89b464a794518a2e28a87912a13a5f98225c54a6616a04e8e61d43e99531a4f435ccf30c30cab2b61329c8a4a528c8912ba25468897182224508c51524ad3b06b13912e2046b85291e1dc4195310e1ea3e97729e12d35c4186d26c4e49511234458cc72628c849a86035cc35653326250c9c92912a90826261a323d52b18a49c35c949312845488a96a11530cab28c33cb1))))))
(br 129
(br 103
(k 8 37 0x558a48554990ba2c46295e274ab15293855a6621c30ca493327cbc8524af152274bc891266398484914b4cd95d0f55c430d472a22ceb1a0e52cbf8a492612715e2645a87d2c65593550c5253910127230ca31a606b1e49d96927259c3090625a4d54505f9ea2a49d8ee20220e25a9e2b25fcb1939296296a293b0ee59c54a1e047a422bd071124e45f9452ec2ac6188112e1dc498831a253c518bb1522d420caf4f4132578a513928c58812c57959264254b10af1144e47309950c2f8aa8fa4d4be9512ac4e4d311217ea584e47d31c2ac578b387221ca485d139294408931a34d4c984e4995f4a89955142a54f052a7229e9e8a925a5d87a87911a52454a4212e28a264a54cc5aa3e24e2d647c9d87d53d1b)
(br 147
(k 7 24 0x21c226285012aca48a4a4228c3154f27613620e59c4b8af0fe52447ab2292a091311e5ec9eab22b2a29530992929a8508c14ccab0c21015ac564ab29a4d4bf92d2ca17e9e8bd94223c9d0aca0eb189ea7617e41cc529e17e8d8509350fe484285131322fd6902bd6718a8993b2929c9861865a49c98735e25c3b99b18a4cca497b29e46d470a0a264484ec9a986878b1)
(br 88
(k 5 13 0x1765049588f8fa29e9a92d0c223e9089714f41c4e48993246c5093b)
(br 141
(k 5 13 0x2021a28993712658c7aa8268a7a4841b4f52d24dc4a8bb2fc2fd1f26a4ec448a9)
(br 105
(k 7 27 0x2260f28997f57cc199547c6392d0b61ac558a11821567a86113a21c2f62ad4730c47d4b2de26c9d86193b26ab28bc96f2a22ed6b1215042262c96b336224508ab2765a4959494f43044e8c32642aca28a89325acb293d1364ec93)
(br 157
(k 6 19 0x204b494518e619752866ccb5a269e84ba722949685650714a4e48098a27a44861aa221e9985d9525244ad21)
(br 98
(k 6 18 0x31c2ec95a4222454949136594998908771268089710a5948386928a6197e52c524ab155256878618af152524a194726e9695102bcc321e1865f92b11225454a269e91f)
(br 135
(k 7 25 0x5ac959130de23c3b95f29a1763453d2862b23e96f139284ae89c96a18e52831cb4976a38958992ba2d4478a10bb4f4a3095a72a8861ac60d699817f4055529a5dcbd8970fe23cc328e2ec2653d2864dca2a6a2d6418a90bb22430d4b)
(br 150
(k 5 18 0x9eab21e4484bf2c62546094715e5042c8529321863f8a927252c4495106b1562ed1f)
(br 154
(k 5 14 0x14f18e16a8f93715141ca19492562ba30c932ca28a448a927a1564c969)
(br 68
(k 5 12 0x1412d45d834a7a41c43152066284188a9514558550f2304a8949)
(k 8 31 0x608d625c5286324223e5f8995ac1a4ab26e5a4a689b03bafaa3ab21424d98e12a4f95f32a5bcab92b2e218658d4d23e898972ea4cc8385a539352664b89752d64cc5a9532f25643d55523e4dca1a424fc2b24c9828081a49b1594e54f09b03926647cab15d2669090729e4fc7f13d2a42ae4ad2115e0932bc8712e2041021641ca424ac5093f41c0f5484b194f14257a8e4e83d4294ab1422a4ae8b510153ca19370914ac8fa42a483e85591f40413930c479492ba50c9b8bf1acaf12e23e3f8a91495d4a789c9361868393f266a28a692b1ea50ca393720e574508284f547c548c152c24c9e8ab54420e9983e863a7231c99122175450992144684a94a1b44388f0af27c30d071024ccab8310aa2745a8bf06b1649fa02484565692a252c5494950409d2c657441c69564b485794a26cc312a2fcb28255594f4a284a8914e42753311347c2d46888f0720c4a9182544bb))))))))))))
(br 143
(k 7 27 0x99826a2acb78a115e418935eca589713215e2ed2b35c539570fe094abaa29353323052b16e55c9692129e2929994b2549d93922a464bc9a61494ac77099a0e4f8a31491390578d74ad070fe4849a8899a6ae834c44c9d956ae8b5055a26b588910e4c89a9ea1292b25e54529c44d4f16e15e679010af464c70932761ac5497b30e2ecb3a621ea6891b)
(br 141
(k 5 14 0x95941122315131412ec35d352a49392d1ea24c4d8d129e52461921)
(br 131
(br 105
(k 6 21 0x7a8a12aa618bf142a48b12962bd2118e5bcbc9511474a43d52b1122649e8a39332962ac448b11321b4428af12a8c840a2a59445545)
(br 165
(k 4 9 0x2324848a8931494ac689761fc7a927)
(br 107
(k 7 19 0x5aa2a13ea08791524b49a9532924a45bca993f2c69091901acaf44c990b553c5644845a9651564ecbb4cc2d45253b09b4ac4f93f0de264810a19564b85d93326a2847a96516a8784548c8a12022ac4298e12b285211214cc485350d4a4231c9593d2822446795d26a515490c72527a86384ea429698618e156898cf29e4cc9a8af12a2a527)
(br 95
(k 5 20 0x2247d2642957944c44c852a26387911350c295592324b4489271ea4a49a9212924cc49cc3)
(br 77
(k 6 21 0x712ca4dd1529a27e8c8cf2aa2268089d92b4a4b782b8ae9762bd8f0af58ca4889a5a1322ad271133d43d455a4214a5398e4cc31d35)
(k 8 27 0x5ccab44c2ac2bd192f256501141314538cf2c613d44c27e898e62d42ed1912b43c538a09190f233c7d24c504f52a24a4c725a53ca4831c89a2a2264f50f2f64b45282acc735e5449fa323d44b9492c649d3b26a14a439212662440d6608d68a90625c4ed5b25a638aa8992ac48529090a029584845b91931d630cf0ea938a28cf524488a4a6a2b69f89d28e24299858c878852a210ca39150de27c4053b2bc3389716e4ac998a1182688294cf2de51c4889721e4fc9a92113a4cc898ab23c4843e86918e4d4a2868a1e4a48992b1821824f976050a524649092d0b54542853b07108d1326095e14a678579a21631ac8f31c2929d96e07d31c5090218e5d93324c14d58cc72b25549e98f2b64649694924e274488f527e2565eca392d12e2447a8bb4844394f266538879210f22dc408c11b4628252294a4a566388085b44caa8bb15525c9393528e3144f8911dcc3))))))
(k 8 40 0x112638448ada725947aaba2723c83e9824f45086293f08a294c30af0d74fc9d06298e24c468629362746d063a2a3b8464c12044fd010ab13e28cb502355d07d2544089d35cc38af2ec30c27d2b28ea7813a9e9a61fc27431cd30fe5589b0d618e4983394a1464084f89b1022544992b3044fd2716a4c82b69ca56184368812c418e6996e3429485d2ce594c786f12a6397d102214ac8514c35ac8a852a862ba5f88918a20c488772f22bcad8618a72ec252618a74fc4e84ad292f2244378771122bc5f95b13a20c359321425a8b743c0c34a4ada564ec7a8b72aea584ac898af112226232ba8c11222bcbb13e6b9311362ac3f8b71134fc9688993a1569381f5131024649693120249cc516253c8aaa62866780d261a869a85381229d89930caf1124e44f8b72ae1dc5a93734427c6985d99e4a48095329e26d330a085596a24c5b8791822bc9392d2a633c949ae2649a8f529e3445389b2a4a4921)))))))
(br 137
(k 0 0 0x0)
(br 154
(br 135
(br 129
(br 180
(k 4 7 0xc314a2a49b9470cf264a195d)
(br 143
(k 7 18 0xd72644f83d4990fa49c35c448ac9ea0c65fad616a5d835d594cc5787d27e2455907d5c4c59512722d4b10a8899574a50b52a4cf0ae9ae1525a947312658659335142d45f89153c0a1ad64c9ea2d460d772c65149b87aa8e49c2ed4f21c49d2b)
(k 8 31 0x14f019e6b8a55ac4399b11e2cd011deaca4e6192b3026ccd09a733663cbb8832a6266564b088722c2b96f2fc33d3d2e2146a8829a838af14a938959ea53ca19750d71466b92b14a2d49f8a129e5d441ad650d013022b29e814f564c318e938f605f9864eae229ea8b3217e3d44052b18427c57d5520e4dc5993d1fc2664f4a19372ea2b2808f5306544b893a284cb13352c28c9e8790c341ca1937346574a78ef2665d4a59712a231d3b04392b2de604ae97508f2aaa7a025849b951296c482fc6593a1fcae96b2de17e998c714a2844e54b10154c4a8831a435c9d8af2ea2545f89f27a4994715117e33c4a8f527a52c8915f2ec57c584cf26e23ca389ea76674ac9432c449c2bc274cf4f4c49472965c4a9)))
(br 119
(k 7 28 0x794aca11572fcc0a5241cb3894a7a1466085195910e538b52aa2ce4aca78a12644cc910ba5844f5430a12569c8519ea276b298627a8f81e4b746c186998aca7647d271771fc4f547021d591322fc9e9866249388b2ae15e9585f9672b25952908735c2bc9893e28e3f8b70ee47d150f52c454489)
(br 107
(br 97
(k 6 20 0x4ac454930d60d6aba7a4aca78b50d2598a32de294a593a1746389597658467a76166998948b61464ccf512212b4ec679652c2554ac9431ea25699a7214627663a4e1668d82cd2b2fc4accb)
(k 8 24 0x608a91c55653b27a60c579570a94dc459612ce2ea9889ea965d86f11f2642845748b1223045f96313216a2440a32d5311222a4a59326789d099152b582a48b19e448948fa1552a53346c2ec33d1b50c24c28c5853d4cc438610de1f4578bf4542aa9da4e16a2ea12645894a7a27a5a9762642ed330b34543791b4ac4dc9f88b0b333ca702a21a5592964553b272224b38af27a276549761fc53859a661bc4c8bf53c151151294518554ecbb2022645386f31c2bc5b8b314224c2cc22c2cc6b2dc8f82dc37a7a46c94a6619e5384593b18c2dc4a89d9334f48f86f24c46d431432365782cd3359ca909d8910fa1c46b11e2844e88927250cb50cf16e3d89ea5616a16a5987729e2bc9c92b142224a30bb31ccb))
(k 8 30 0x1290fa57c9b8a30aca4e9999e53c2c2418d12661312a44c42751f25258c47c9ea4e4dc47d5323612a5988d1262d4af0af2649999e17632cf50b153c47a7613b2c52b0b093925224e659453164c4b38a7236678a129e23c7a92b30c5542545499e47cb189313a28c5094f16a27c41d2711e29c998c31665b841c6593926253d3b17613b30c4a8a923e28c598f26382ec9499e49c2768398623c509312365282f6658b322a23cb08b54ec245311121624c93926653c266679ea18e344c3256a184040c32cc5396b5ccb3a621a230cb492927a254cb26624e8394333c50832d273d4a792b272a581592bcb59610b346d3b11f2c298816a599a32d62eca289114ea18d114652c9c92930c7a96733c9394f25643849cb594b31663d3323e4dd5933ca39a72d21a44495328660c9889916631c5294d10e4a4264348892a68d8af25653cbf))))
(br 131
(br 138
(k 8 26 0xab4aca593727e62cc095929e2dc5d97f2e260ca38578d12a64cc21c9b2569d89992117651ccd9710e65f4c18871068f996276499430358b50c606b2ec8b0de514a19522bc508c110e26622d2b0ee1564f85d97e6b89d92708b4f4c08d128253cac92131c1a94f4a5a7654c5f8872561ae938b71266051b0af2367784f8999ae32c9390128e2bc5d8770d72b29d86b93b18262c409891764a4a28994ac484d11292766385fa366189092b34c24d3d3129d9831712c45386f24229660c870b51cc1cc9992160422c630a94a42ed5f13b5643bc4f95608b13e9996e0b5604aca8615e2a4c71a62c24f4245812b2a989592130c66ca58a496151c2d4c72e2112c0879186688438b128635c4acaeb2252c638c31a2a28618b1264eb)
(br 141
(k 8 25 0x1335242d51f0cf594554ef1621853b149544688a714b27aa089e971266cc8688f219e4c861d49266504cc8fa2062aa4f54149c2929e98648435c2bc6b8bf1a4b789daa256c938a75a42dc8f93f14e2c44995f0d72bc678bf1a63bc61a5211f49c49cc34ac2d62ecd19ae27a6787d14e544a0881a924cc6892130a52c588bf1a6a38a889991f15e6b929242252c28992562fc4ad2718634ca513d09315e21ca912a15e35cc10d71ec4f4ef24234c618d114a27e5b9d62ba2b65398b2a2176b39490bb3443c89e97e49c9d95317147c2d65485094e9083bd6b2c41766b8cb1de34d290a90bf4a4b28994cc17e9e92130cf5)
(br 143
(k 8 28 0x1452767aa426b88718231ca292d2a2224b78a18f655cc48af0c24a431d2b12b344294a72ec4cd830bf54c9f85f8ac8490f22a4cf1621763d8a109931c2ed470992d42d44c8f528a2fc2d649aba2ecaf0b54ac15e67956818ac93349c29cb70d716e1fc5f9450ab2a25c4cd95f1063e86f3122ec5794702a95e13eac8579762ac5fa06266ae893a560cf35cb505fa66276579a2156538a9a520fa49996176264264a512251c5885895926653857a9e2dcd30ab1322524684fab22921a24393a292e09272ca1564cc4c91212a48493151266484ac9712be21c498d32c457ca396715f53c9da7a15f524b5129242308c395b242564bb8ab1dceb)
(br 147
(br 128
(k 7 19 0x1ae2648b2fa5dc50855a9212490986818d112a2922ac4498e1ae03316a124c787d142819862b2659672422c55f0c3081986aca76061ab22fc5888f3161fd0321c32cb70c30b127a2762acaf17e162524b519681845b560e2ba9210c33444d8c733c6fc4ec678e62769995f30626460a962662764f45387729e56c5f98648529)
(k 8 31 0x2be27a1222d45783914a1f50361c4f57525a1e45ac45ab232c4d9611822d4564ab0cf52450a062d6bb8790c31554cd3b10362413e819525a49d15510306193a2dd552ce4eccf242b9827661a06284578c71522543fb061b908199e2bc40c595644a899b0621c4856f1334ecc4969275530a915e2dc5589a1842fcc495b0f621c6382fcba99e2842acaaa7a659693064482446b99e53c5495b2be4f54b02558f32c6394e1862925a477877a7631d3d29654d2b09e8d70d64ecce87d29e3445096730c1774f4c32d654cb393b36a684c8a562dc40ccb0b71e430835d3322432ca91031fc9098909d5a463b360a993325626c448f55543e9891425a44390332cb28993362dc77962030c9f4cd3b2ee504a78998ab5ac5ad5b1332644ccb110e10e2fc58abe31c53afe13335c9d8ab10e1ae2c44ccb75546383e986266539890c35a4eb0cb14f0bf4ccd727a2c529))
(k 8 24 0x699031ae2dc2696f13a0c735c4a8b12fe2ec4f95d4a4a39a92961761a4aaab2619ab27e29c778d328e2dc0a14a4c31a22fcbfae62d49693d16299813a29c5fa66344a595f176ac8b51624f4cb08b26616a22c949962064d8ab13d1bc638d114e54857903624176a195b29632c6993f5a454d371290ae9561621a2aa99e5c4cd973133234d4858a822aa968772feac84ea96206af8b713351cc4834894986b48819594dc15ea1a7e0b7564b49a67a84ccd715634c4687d0952ec4a4c71861563389494a176176619531ae3584e9330fa2945588317631c7f07106f2a4a587d27c2a42755529c29cc88bb1861f452ae21472ecd11331e43d4610a92445ac5b8d4a66196538872822d2ac8ab2c4eb)))))
(br 91
(k 6 29 0x9d8b30a513d2920a52d42748b0b22ba949410aba925384da627787f35c24caf094ad62043495d29cb88592aa7793f06f2a4a99371962c4f517e57c2745199e2666888aa4e1aea3a3630c4ec9f1a62ec9c901)
(br 129
(br 141
(k 6 22 0x4f49d8438c317e4e8ab2be4fc778990a324e176a08b535c9d879132544264ef27e574b49431669e85194a1ae6197733c498a39272ee624af9532a248455a3e2562bcb113d1161165d85d98649cf5)
(br 150
(k 6 21 0x1662eccf53c1855128a32c998559d6196508a298e8f8a7a86266498af84907717c958890c22665d94324e4fc5094b35c484999392a2a388b27630ca083c8bf2724aca088924e77937)
(br 143
(br 103
(k 8 25 0x17e2c4ae8530c25c4598812ee58c6b8770aa5d4a28f512a1c45f42d42d4bf0cb2c53930216aa48890b3196938ab0a4b065c4a2a6614953d750cc32c448be28a1ae292baa9e4cd510a524e3d46b8b52666e4a48922e215e2ec5998f2a62f95d2a22acb99551ea9e82f82bc5f244a910113a5549e9750b5604cc98914f125211390bb06b2bc658d317c3c93f13d57453c9509d294ad8a79620f2a8863927058a4e35cb1b52198698bd8be29ea895d2641ae4f45f2b625c588494cc558bf1735141ec578b10ca294c195712e4cc558d317e31c1c4bb3d559)
(k 8 23 0xc70a51ea498eb16a4f45f8d31664c85a9526e458ceb2aa5f4509b134662ca79772de49c3e86314a2fcb552435d3308708157c248c11422c42fc609322ca2653d0758492a69e96a1462645a9522e29993e04f90e35ccb1de34c2fc9309f31c5d85f96a67d3909e9d627a4c84c9ea5442ed331335144ccbf2ac664c89b91471ea3ad710bf2ac529812ea4f42a427d332bad49892a69085a8c72864fc1226b83199631c32d011a61fc498659761662344c9d61a649c759491225595b57c0d72d64caa2694a48912c649ca795526ea985593d60d59))
(k 8 29 0x5f8cf0729996f10e4dcef28e1c54f0926443ad5917e1c41c84d11e56c6b8a153cc8985164358778c318e20c6b84d1fc559c90bf266a189992619ec48aab6a2ec2c4a90505391424e89f156134a595d18660c2c2ac99309222ce49b514218c5592728e9996f31229e564be95d24e31cd4a7613a549373d42b2a1937272504aeb4209d2445095d0694cc49cbf11a312678b529a122528b10a513b35c1fd4f10e2c49b8491a6186639430c724c1a57129a2ac16a2c98b2fe124ae9572965845894333d594042d44886908b2bc4d8bb26e3ac638ab1ea9e87793d1ae5544f4bb186b480d20721a4911565049d17128450cb516219e698a518e6853926e4f461))))
(br 128
(k 0 0 0x0)
(br 156
(k 0 0 0x0)
(br 172
(k 6 27 0x47c50d5f2962ec50d332c26a4a08519262ec1a84b11a49c6b87f0ab1bca088b1494cc778a72c27589b0ab56ca59431a6b597f27e30c67953)
(br 144
(k 5 14 0x344aea8e31c4f93d27e50caa99929e8f9271275a446cef)
(br 97
(k 6 24 0x4c813a99a92518b52522526085393255c4c53d0ba131264bf0c48d2e8851ae60d23c8458a10f25f49137a169285454acef0fe32c9d93f2362ec67967)
(br 163
(k 7 29 0x24e5594b2c255c9e8912ca47c3c8b127e4dcc09672c653c6b93f0ee2ec6394f13d2ba4f8d31676251f14a16a4c969031ca92be9e85a94653c69a5630e46c388770c75ac458992624fc539691ea558958ab3044f453ca90a359c47d1b132578525151e42c6a496731234cba8792d253cef0872546244f8992c447d2d0d727a948558cb2a693835d1b50435c77a967585797e1ae998cf)
(k 8 31 0x13e5a88b0b146c6984198216223e17e488c109920cab0b20b25994509334cb8852496a366794f0af1a64f88aa661a247c9f94f2961649693726649c698c10af4aceb11f0cf5244f5694ec5246793b1e4ef11b19e0eb5251f2aa4485795217e1568d93329e59c9f92716a1d68fa5215609219e1329e84f11e2d65189b11f2cc9996a1ec968af252284ef0ab2a433c5d0a919e4f893075a766089517e6b83bd2b0959de498bf14e5fc6798e1ae34c8f9312ce5a4ab91b454a993d2961a4a193325a4fc9b9d61323bcc724e11f4ad3b17e22a27c9f8b39292ea4f454a3e49c5f8ce5147a95514a6a42a68a94f27e4dc9389f2666a46992222a67abe22a16a6395527e25435caf0fe2c4af8a732c13d15e5c51f26e27434a9227a28c5a8a72a4cc9692662c49498329654cbb)))))))))))
(br 119
(br 156
(k 3 3 0x9e9865645b53b)
(br 135
(k 7 24 0x998a509e8b74f45793f2a6294b99c10e241c9893a2853b30c4484f4c33144b89e98e1865f861ace2c418646ca114a24cc78871121dc5791f27a4dca30933064cc538971122644395f13a13a9893b1822a44a8b10ba1bc28cd723e63d2b09998666527)
(br 141
(k 7 25 0x990cf4ec5593333e60c5096724212c27444a921ac418690e63528f92d31a539210a933c1dd410b34ec20ca78de30699837aa65b9ae1ae57828c5b89709d916b59ae0a12dca726614e678b3314698bf0af24c19e182539332dc2dc35d6d28c166539ea1ae8a83b8ba0f414e2344c86f28625ca993b35c4d896146304750691824187f0cf2ac578d31262fd710bf57c54cb1)
(br 89
(k 3 3 0x24e4ed1f0f54ccd7)
(br 157
(k 5 17 0x14941c4c86d1522244a8c71622dd1926e5746992110751c9591f)
(br 91
(k 4 11 0x1875e46298b51ceb0e625c7a89b15631d07)
(br 103
(k 4 7 0x30d071624dc4d93134c4cd27)
(k 8 31 0x4ea92619310da2a4478c12f22bc3065754714b12151cd718e5ac578a34aca095f0a3304a98b589d1d4bca921213ad812ca1464ad8f0b99866986bab28a823251a9257cab8a52ba3d490ae214e28c2e86f31e5ac578931574848303989324e52c9696530cac897152998952ce2565893d029caf1869589591652c0faa48952944ac752e24f423295a9e59cac8514c350c908f52fc34c75830cc72ce50c9e9212b222a75941524464d70eb604a58f525a594870a7a423d44a9912961465f9270ba1865285192624e21c609213ac30d592ce4f49f05fa561a74acab9431ae4b4ae9330e6594c32ce4f490a7e0c74553700ea314c29862743f8b14844c8a512a22aa98a49791ea0ea9e96d14aa183aa661d656cc98a52da514998b12324985d0ad9d6338890eb27c54a8e2324ccc11361471ea57c9f9330a695d30d8b12a25c4d8a91622acc796b2ae2fd214ac2ee9098e49d0712b15f3ad1f))))))))
(br 117
(br 156
(k 0 0 0x0)
(br 131
(k 8 23 0x2d48c8ab29228e28e9e92b14a548c51a62765b84f98628e28e9eaa62562ac6191b19c5347a9190fa3a8b598e09f83b91e5248f93e8c8c55644fd271490b72a46285b9471bcb88610fa236a08b513f4cc46d2b0389161dc3087d28e5049589524cd711918e5d84f94f32a6044593b13b564699a53364cca08b718654cb497326eae85a8196a49525e4a18a71863144c8bb2baaca2a0d2142a793d2b64ac3191f136254b111a1dccb0e225c29cd305388b0a76cca122a618a99ae1425584583c9864e8388559791424f54714a1261c8498f20f26198a0951f43097613e35cae89712634c1e5330a7524284c30d7184284690d746c255270d723c3153718e2ecb706b86ba2a5b85bad6114588c718a2ec2dca714950451d2b08b2942c4832a521)
(k 8 27 0x5193e1ae558af0a393f35cd098f14a5c4659632964388da562ec13b4acd745449850d3d0b352446d3b28e1f44c8a395f4ad1f12727629e9598e02ae8f93eb5a7e15ea389717654c8a9622d64fcbc94f106264b89472a616a2928f8a70f624ccc9712f2254a39ae575590a9a965fcb18bb2e25745892b4cc3144f4af93f23e2cc539ae2eca096b26628e6395924e908379531321fc478a52f22d4a793327e5ac4a8b127a5648fa6e063a8e8a91930c46c4849d2cc2d98316a2e29f8ab24e51c9d9ae26c35ccb15e8da7a1823394b1274ccbf95916229648515052c3ca928c93f27c6353718e2ecb7)))
(br 147
(k 6 24 0x4f53b23612cc189914a1bc3d8c311b4f44cc9f35c5890f17e13e3a89fa021aea181e43a91530c5489517e43cc72961968f8a327251c54cb3)
(br 131
(br 99
(k 7 20 0x2568f8ac8bb4f437857a322764d91509ea569085299e1ae2bc3789e14a5b8578f234d0128250c9f96525a60450d4f2da2dc34d591714ec4ed0f0793045d89922a6189d94312a2a4b895d0bb47c4eccb14e174a096b16b4ac8aa8a2be5145a8cb2fc1565a4388b715253c9b9492822ecac9854845f8cb276294f5)
(br 105
(k 5 16 0xde57875256909451060e26182748b2ec47c89132304302908892fc22c608da1425b85796225a3d559)
(k 8 27 0x13324246ca90de29c5fa921f4808832a643c7a83898605fa568d8b70a95246788d9864b4498b98ab2be61cb791512e55c9f8a7a5a28e2dc5aa661524d88d94227c14f22ca130c524f548446c5492b13e3c854a3205f956ae8992368f8318a9041a426444c956176498c328a1369f89f1dc26c9084597625559043a2a1328d91f4ec2422845a983286082558f51761562ec8346c2ad3f12605d5251928a2566191f13e56446d3b4f430d0f35c12a4844851b12e1d4468891421ecd759d73484ca93728a5e4b593f3062745087b2bc5588da820ba5a8ac89527c2bc9096210f16e25c55a364fcc18932d6154ac94513e9e8348c229c28e35ca486f12629c5d93e3e84f9862365f8176b1a8e2dc4996b21c2660f2ac953484af8a72765046187d26e7a859d1528e504998bf12621e618d723628e4a8b5a422427a91f4accb)))
(k 8 28 0x9b8638c352c80853a3227e5644c9531869e9ae09330cb593b4ac33caf05b9ae9986397e0cf27654c619ae8d82944f51f262678a9ab223c4b95b29e60c9b833d3b13a1f4a78971825d8a7060986294c716368424c678a72dc08b24c1383907e144258630fa30c3d86f35c5a89f9421accb030d4b24c9da5619e1ae6197e0cb4dc98853d594ecb992b342284c7a665986193313332c9f0a50cb33d6713b2665889d96b0b21cc9323e958bb0a13146793d0ba2c45f8770995644a88515e2a48d86f16e1ae9989599619eb394713327ca3))))))))))))
(br 103
(br 133
(br 128
(br 82
(br 148
(br 122
(k 7 17 0x4fc4fc53d272968b8951761c69789714e214558c3296408c38bb19c2e84a91611643838ca70e221c4a9272963c98e1865182925396d07930cc70c22ec589531495044ca5a07214645c790ba64428c611912d44c863a6a0f24a8bf1622ecb3)
(br 152
(k 5 17 0x2646396b5248d94e30ca78a92822facc8b696a4ec5155331a6d4ca83b9454d42154d)
(br 102
(k 7 22 0x4842769093f1c64dd570812cca180a6409272424584a9565645144f9231065a4ac93b29ebe8ac86a2cd1f0c51d22e8a32864d9212964eca297908a59c9b91f0de38c46cb520e53c5388317e2248512126e26e50c855342da514aca3e254c093729a504cc84d84296638c2e8c355cc7)
(k 8 28 0xa794909713541ca18a713f2c471a8a2fc1870b9aaeb1a8a5d8790ab4fcb58a747c2ecb313b12e4285589aa965b4b516328c29cad8b543ccc8a793f46c22ca091f14627ebc93714e96825d5716622c4bcbb146618a698526a30a4d455d69146214bc895152a78a748425ea4897a0e1668f93516a60458c61a2e21c51861a82484458a29175b4cc93f26e6396b186968bf10627c5995b29e45cb48a2aae25e43c48cab0a738c418c3594be96d0851671a44f92e2542cd1f08708f52c638c312e4585245490a5a80e49798e296524b690a254a30c70bf47d910a34d45043496223e2caa49354ec1a49f9d229253cad9352ae90a4e1172d4638254bb12e43c45d1f30a524b188f88b2da2d4c71dc5ac8f8458c726e5ec8fa2e116a78a2b0e3145256514565430d3b13234863b322d651859850cb9a8a5e43b98711e639210e22fc3e8b532a53c9d94d21559))))
(br 160
(br 139
(k 7 26 0x14352cac9992da634bd9751525bcb489b12e2ccab91b12f26a838551035145153713b09b4dd3f0b49625e4cc95910a5246c89953c08b2cc58a367487a9352fc5242fcab1165e42fcb32b24ec4c8e90ab365270cca5e3a49f85fa365b4bc8d924e66855c991d240c7a89f0aa25e6c86c91e26a3884b8a61d21890d11b2d42cc8398e21a6686697622cc3)
(br 141
(k 7 26 0x16a5489b1762b61a57b103674449532ae2dc54c771622eac68caa761035d54d0b4b2a5350d0a9a4e968ca9d213b0e65498a2625982dd4929e50c518a4a9a2fc9192d0c6b282d4a91272cc5f896a623a4850bf21a2065994320eb68a794925e43483ac613f3a4cd1491372cc9f9b229e0a7a5e4ba1a2ccc3)
(k 8 25 0xb325a6c92a244388b12b26644b47a88d2d2364a795b204564c49a92a2154189791b25a4290cca4e1c8e349c4d8852fe53c1cca30855cc4b54b0692343b893a761666c8a7aae2629795b07341c54d372a44b4589031274fc3654f17e25a978cd2764489f9d229e38c8193114e2fc5845f91230c4c90728a52cd48b19d2544ac95b0d94dc118774d45d9430b749c7a97d10ac494d2ca12a6c8c50ba94b4d4a99660b336440d894fc5d4989326a453d6d1370aa1611ad3f5e427e59ab22b23d4690d925a38cad94314e1dc9790331c49ce92a227e40c7496d10a6689f94f43431c6c853a062cc348e930d23029cc70622445487a9461563e87196a152458b31d22b221c748bf21407d4b56729e4fcd949c5d8ba8d930d49)))
(br 154
(br 108
(k 7 23 0x24e5ac8fab21944a92d27e25c548ab17612a30cc726e0f20a632a14d591325998145c50c4b4990a926c5589f1760d54b0731525848789f17643861a5e12a5149f92326247c978ee0992cca31122962548f08b18645c9f92711ea78938831ea2245494f21e1dc3a51725e23cb7)
(k 8 24 0x5fa8a53c45c810aa545171165442a8c714e2fab190f16c1e4c32c22b29089db1248c23e5254f18e0f2ca96117530d271171492a447c5650353cb0861aa248440d9514e1543113b28a30ce909d9032d46395128a43c749372462a53f01886b11e93b3229e5d44b8a591620e6196116f3a440d0d0dc9d2908c71174fc55d0f1634bc2ed5113b27ec484cb32106918ee1214ec978a717e41c5654521e28a2649082318e28c5a8e947c4ed3715949cb094361c3324ca5a17649c5988f9030a32fc638c493655c5a8bb10f5245b186b5830c4b85489928a2044588312a29d2718e23ca18bb16608d0318715240c565753025f4a285f86229ea4a3e2c69d89183b8b7136c397d48447c5d8c31665ac939233a5315643f93129e2544388311e2ac5f8b116e28c4b8b30a347c2cc8b27e26443d890c348c544bb25a17e2cc9896149cf5))
(br 90
(k 1 0 0x159)
(br 122
(k 4 12 0xf2ac8b5a922624c94f08a5b45898511249c8b965)
(br 108
(k 5 13 0x3b91f10353c4d89927e4b4a2a62132b28a6b0a204a9917)
(br 150
(k 6 31 0xc352c9f8772da47ca93420f44293f16e63c5da8a535650c323e4dccc93f1166442a8752a25b595145186314418bb27e22d6b2861f453861122bc8390d20992a589127224188619024ec4a921162346a4931)
(br 162
(k 7 26 0x9ba92c38b31c650c9b8a98b345c2648108521d6517623e3b844b2a27eab893a06102b1840a9e22e49cb11271166443496d2d25acc09612862c45d903292b988f893aae5cc551871562ec51aa24c50d12f534434c30bb18655cb68e92e638ca89614ec8797d)
(br 168
(k 3 4 0x9faea6144493b)
(br 172
(k 8 23 0x18e3ca921761e416e988988cd0725853f654c0825d4f4ecbe94b2862faa4a422923e853d754844b85511e2c44a98519a3141ac8f8f243dcd10a40831c0f253b2a4fcab9072929087d35a2cc9b90f53449c8f85235a4c8c288f92f0fa0a4c49232e64dc3b8b59274c5950b1334334c310a5245da1a1750a30c40a8a48b612ab982912f314cea62242868851732faca890b0a0f247d230c31326749b9812e638890aae2c4a6af218719a31d2114d5f44ed2715b40cbc89532243ca597317534a4ed49176276a187d1490a44c93745c534989d211666565)
(k 7 20 0x5994b26e50c4bc6f21a484b4a9a48ca5a9e29a49d7308ba9aab8909311c629e5f8ab18e2cd030918bf534b08d20e4cc98512aa78516544ec7d09d9691562fc598c75344a89d95229a8b9a9332c38a490d5e423698ad614d4bc9d9992361e4bc92722e254cd14d14f4853121a2ecaba9229a7494b20e48c879792c2242a183924e61818aa79954ec879852e65ac3c92326e30c749792c42f220654a624c91f)))))))))))
(br 98
(br 144
(k 6 23 0x215292ba0cea7e2da9d96214e6589da062540a485564b089da9a159204a69b33422448195520e5ac919860cd53ca187b40c9389533a31c5589b2964fc9d95556442a5e4b4565490e23a454931)
(k 8 27 0x1272464b4988d32045242624fc8135a4d9952a5410f2174c09522cc288bf1561f4d68b103490a6685ac918b349d952ba5242a53114914921d7d127145204bc863ada2ac3b8cb0de2da91863afa2e8a34a422e2fc5990a26c4b853d291dc868a32aab88524598831461628693617d4a4cd10a40c1624da2e9d85046992f29e4ed6531a5144b8bf30a43422c6997d21a1024b88f1965890319531caa893a9228c98ab205990253cb1833459902458552921943e8a90e29490311e32c519312d43a44b4669623a8a086b5292ba6693116b524818cb25aa683496b0ab13645c8129229231c31c8106934c418a3166be858a1a48c204ab94908126c588d31462cc4290d5642c47525a40c95054d3f22e20c6983914648c598cd0eaa0879206488488ac9621c42c52913e1d43c86f2464c49690d14632c49d030ba6184d866859a52458668e6524658ab09b1a43085894e28c2acb50973a4b7))
(br 88
(br 84
(k 7 26 0xba2549131a614228d0a8a4b4dc8e90916241f57917d5d46a46904a2d42ae48a3e27a908969414a41f45a9074ec352a098128a1a4b092d32c23ea28a3302485690a7b024f4868e905a514bc9692421a55508b45c4da4e0d2b894d)
(br 122
(k 8 21 0x13f0b54a4b989fa6a45855a52122b184596a5bc1329a92949c618baaae24e0cd50d3f2c65c4a583126d170590ea1a43c88919a9184594b2c62449193d0d255cbb04d51f1865d97d0961bc5b88106b2a69f8e313f48c9e8ee0ce2043794b2c654c3e8a72464f412958ca09233325d845a4e4fcb0a6a2d44c89125428229c61a6a1e44d5294b40990c625c24859604b08950f21162ec718cb18658cc3ab29a96943c5645d8458ba518b8846a82458a317652cce8972864ec56c25d1f45c4bd4d5644f4690504912658911f5142ce47d89224625271435844f56925a818705452da5543c84ab0a2ea2c92d2fa534aeaf209aa4e5187f09219aa08bb12a2524fcb08a72aa5749d93511e255170a192a1e4b69612aa575792ea146968c312214d4d4ae98528a5c4128450f24a44a959264b3)
(br 102
(k 7 22 0x45ab29d93f2869091714e1f42cab229c3e89b26e0894ed892f2605550895cca6890a7a05d56503092081505751954a4155484a097521a1b55911a1a844b0a2cc3c945094a2e2ba8f97d29a4f45050330a434908590aa1d445)
(k 8 27 0x4894e9a873242434564624a092214eba9690fa615031321224d8434479672b62042c8b328a1e5354b45646909125a4a92905d2544694d27a1e49093525227c2d8b305b244224348ea1767483b8691223e92d1964d84d49b26449c969461961aa760ce228d31412d628c1d52717f06a5143c8a794b2e643d592d641c14e698aca06ab84797628c27a5999609928c69a1a50c5649390f4bc514454d429e22c4189b1c641cb096728662422a6a2ccc28e948c2063a90d46c29e26a478b329a434ce96d2f25544694b097614a1ab2908908694b412e41c4c8a327a48c879272864b5352761b459a526181162658712e2acada6a1144a9852be4dc5552d1815f474979159514a596d2d24ec94a3e20609108192245ab262461c418ea2048394330c2447d14e24e65890a3e2821d43eaf25a41552910e2064a850503224b5))))
(br 102
(k 8 31 0x1ea5a87b14626cb298e46d2929a1292eca0963254b290f11625c9b89b0e2409551295348d894a4e4ed172f20a7254409d211a3a8a0a0629e45cae87716e514979370a21d45f9b212a1948194f12e4bc9e89f18e2d413e2524a951204450da534204e90d218e3e8638ea29c388bf4fc09fb0e5044d85f22e31ca69452cc4a87d106655291b240c3a8bf14e1c48504b8a71652144f84d0ca11a7aa5220c3e8c30b731c5f9030ea3c85b85d9022344d8a317e44826ca792706a1943792f0e228c6187509229c5f8b52f22254124447c14c5596628c379950fa5144d8bf0c23a43488918e2e8574a98a29ea409ad0b31743a94d1225d4aa90307a91a3c8d94c45649e89b0ee2242698109240c7485d0e2244348752aa08d22474961332604bc9890ba40cb88b52b2245954843a50d)
(br 152
(br 74
(k 7 21 0x4384da06364b34d449d290991144b8691a628c26cab1590bf4d4f51351442ea7a893a6a1ec6987d1d226c488ba13613526cd911e27c2897916a6389aafa16a5384096e10e5493b16a22c574f514e434518d3156136639321523489114f1ea4d45f89b1d24ec6cafa17d3d49d8914bc2a4b7091145410a31563a8164812ec3648d)
(br 170
(k 7 33 0x5491f10225c5d8d31464f497a6a1e47494502a29c3a8d928215442922152658938d92b23e8a0a9209949cc31410b5087265350b51142d4c30aa1e43e96914152429654afa8189398e1b24d95d0489028d84c85d26a1e4e498914e2ec5b97d18e5a4a49ea1523488da9a4b42d521)
(k 8 32 0xae8ea2dc638870fa2cc549b208a6ca1e20c4787712e2aca783aa3e5743e8cb0ca10e5d8b713616b1524fc5991f364c715143415630c4d8f527a4ca4e4853509b29c25e53c939b2a087a8c714418e434d91a4be82eca916e4685510a4a447c1229a85f8ca114948ca9365494d21a4b449cc30aa3d54512938a132ba8408ea2142649117e65427e4b894a925ac9b9231812ea102be95159c4f55316e31c538b2252b688f9415743d45513b43432ca91592ea2dc4a57d18e694244a90f5654870751f49082fd1f2424eca08a327a0baad64bd272ee31c53a06154948418a491f25e4ec90a9e4f447c670819325f9290aa438948a9242659514d4b5)))
(br 84
(k 8 27 0x2ca4d46588712e1e49f8252aa2ac4a9951a22644d8b31414d41888b1352fc3c989254c08265451142fc410bf2ac1a42696e26a16835135194505ad135244658ba96a05a87d4d48f9215d4aa99116e634c29690d2214948452042442dc349161e48d8811122543291a11e16e31d2926a1c62284896610e0821ec5191b0ce58c3c8690ca23c6b25e2ac4491a15665847d032d432c5d4b513256ca991f21a4b4de9913125a4948c728a2dc228328b761c5154f22e40aca9384d89488d2462ec8b33246cba9551222d57d0328a310e5d8b35c41954d)
(br 104
(br 144
(k 5 20 0x2cc3c91a4fc8f8b717e2ac638bb4d45a93d25a664aa8852da5a4a4869)
(br 134
(k 4 8 0x2761a4a889d986186a086191a47c968bb)
(br 143
(k 5 17 0xac8871462fc919572864ec28cb30911f45b8438b30bf3d4b89512643d54f1492d4254bb25e9a869)
(k 8 27 0x598f50ba939321949e832a5e64458d6113d48c9f88bae21140ee488b718e22c750bb1f42653b161154264892a20815243e8911764bca897113216e9d92a3025a8244c489b1022dc59887322938a491a1f45d8a332d352da10f0a329e2ccd92a229c3ba6a4dc4d52f1274ec4d8539ea2fc0ab3648194310329ca695130c6587d1d43d4b70c32ec0cb28c5394d1766195117e22c5b9030ea3d459079123264950f531c3769390a2d5590919323480a740d630991ea5d54b2ba618c710a2545f8b71662469f9370d909117e4294904a0d4658ab04296652427cbf3d43484505d4459564887d10a3a84598e1324489509918e5b8ac8d94d4b4a4e0c32446c8aa24e32c9b8b31169d858cc31233d4ba97615908711293923204c695d2f25a4b52a2a0829a7a93512226c5993f2aa4f4a19372642ce9aa92292bb8595411a4b693b1769684c88d31e5c4918b717619426c9530a2d51b))))
(br 70
(k 2 1 0x7d2dc9b)
(br 64
(k 8 32 0x11f27e20c47c8729a27caf9552c655c4b90f0e21f49792d24e7a9370ca41ca7849c658772362149191f34211b296a4b52488a49172064fcaa93d6f4c89992e25441ac9f97508610a3396322e10a9795108732c5447723eac85505397d12e27caa85d22e47d275b430c59a521322cca31032544f87f0569495d2964bc518aba0649cc49551275248791f14b25e8b85248b5f4264ac8bea4e2549b90f23e175750aca06b18948622524f4552a27a8a089a93f564c28e34344a44a4a4986b4822c1642aa6a61a425a84290f27e434a79360fa7482c67188b2ee21cae95121e30cf526e48c4d84c93d08612e4389b12a2ad2725a186908791462eca694531c14e434908951462ac9a96a44829cf521a16626c9694d0aa4a45390e4f47492112a5b869)
(br 66
(k 6 33 0xf503d53f2cca791f2761bc3a8b7264518e65a42486111225c38831236614a896510e1043e90d2d44d94929a4b4908a7)
(br 74
(k 6 38 0x21d3d48c9b9272f2624b530a16aae9ea5148f9170ea434364b3a6a4b42d49492d2ac8d93226c3e822cd9136518e91121364b4790b31442ccd312e087264c70821543497d14e2ec5b891)
(k 8 33 0x116948cb1369f89721e1669a83689147c5d8b706d16a2acaa92916e2ec4da2e13e2ac750491363c85a912544a29490bf4b4639ea29c13616a1b4538ab1660b52fc914d4990912241a8452da2069e845a92484969291961162cca48a08da7a9450d29385fa9a1172b634cbf40c3c90f11629ca18b313514f40cf510348c49d3d1235444d54d2364a49696d18e0ea2d50d264208558d25240da0e4a48690f24b4949ea22863a8a09c3792130c13c438aa12f0c30f52b234cb311e28c97845d4527e2449f16e16430e3393f2ea58c3c8450b22dc7aa4e16a638598599863ba6a0bf6d4a78911b45650d2361ea56c4795920e5e4c096d26e46c488b7534a8858c2c9170b63991b18e949321a4a489aa5a2249089b1742d4a48ab08a5149689b176534349290f52cc7d))))))))))))
(br 135
(br 136
(br 173
(k 4 6 0xaea7e8f92924e46c9796b)
(br 129
(k 6 25 0x58c2d453ace2caa197516325462833a7e4bc6395f2f658d59296315231596042cd6d1969e9350c3544939891b25a444893a92294bb93b)
(k 8 30 0xb91962ca6145a8a530c0cb5653d22a5f93759c9d83d53d30a58c30ccb28627ac88a1ac20952867a937525350f512727d9d13d1623349baf226a1865f9492fe4dca188b2361ea93aaa1951721dcf519a49ce30c33140b73d45a53b24e244c48d91765c45ca6a13ea49792b232d1f13714d23e565672862e46591f0ee23e438a72ae9e891ac2624b485caaa3644cd4926e30a94a7e1eabb9812da1026644e8c32ea9385ba7629247cca8ac99a544a6866a524ecc088faee554b6aba2928d8b487122a46c5d8cd3124a4a59612922e45953316a2529e845a6e3653515d38cb30ac8718b3102264ba98129619cb6ace9e96b14a4dc8f8a326a26a9d95d1124a44a8c5029c719321bc5d8b31022e45a8c34f49d89fa6e23e50d353342d44d89789b2e44a8cd0de19a2e4a722a534f50a326a5bcaf96325e1165a8f527630d270c31361bcbb8b72da58c5188b26a2cc9b97925245462927524c7)))
(br 148
(br 101
(k 5 20 0x12a11a5745d8951529e966514718971121f4d59631525e4b595b26e2552716e13e5f8619623a48f8b5)
(k 8 29 0xd916a0c726a4f451a6e27a4d93f4ecb593310658c4dca70b194514e669c645c5f8564b18d90338594fd65236668a90f620c5188b1374ec8504ed3731c9a8a722e938a685995b294bf9672ca2ec2545fa6e24e5491510e4d49e97916a5ac7183ea8aa48564aba7e5749a94930c4cc4185d2c63a49195b28a31456c9b85996d38a4fc999a514e58c4fab23a4a517f59c58d2f12f1365d8599462ba56c9ba761665144c93549c5a84d53b18e668bc90e2fe26ab39860871a44c8c326a49c4cc7719a5f93d17916b2945a9a51664d4ae9c69885b8c51522e6514b31621165f85f96a2ba448598f614a518b997616a49cae845a8a2c44a9c64f45b4ae8e927a9d84b822c771c66393d1a431d790ce55c588c524661caf95314a20c2b8972964dc439272764f86103396a638b704a8b1574b309546c1124a8de0ce538ab9766697104fd450ee38c598b524e529355251f))
(br 154
(br 122
(br 139
(k 8 21 0x15514314a2cc9912a97acaa18cd12a1dc4d967564488274b309d33262cb195950d7108b1242cc4f87517e2545503d93a22c2e8713642c489052b3259c7916e2962fc5b88d0ee14a2e85c91259d4903c8a196225466868b0e598c716e1dcb188912e3382cab894b0f265c6c8b2ab22254313e2dcc88774fc13ab38b70792cca70b307917eac8b70e2344b489505f962162ac8470e259c4f87716e5fcd907929d610ac84d97e584a487b27660d4316e1dd37)
(br 143
(k 7 24 0x6c8b7322514b28830fa59c9e8a320c5b92727a1dc4b87b28655c5993a116a883a92a0f24684e97617652855cb312e1e481099244364c709f1666685d91217657455ca193f2c66455904faba6689113a2045443eb121842545d8de1325985f8b3206564d903d916244792c41a2468819324f458868a86514b90992c6344ae88127613a5b85995129428ccd0d931c9e848976515310cd0b120cb58b39464dc124d116e31c2248b0992e4a7)
(k 8 34 0x274c3112238d94bc3f89712a31c18e2244728c58c732ae54ca5823a7eb3853a6e40c4bc61ae62d24587717620c5449989bab2244388d1106159274da891116544a497e2ec448fa1032e659c3ea5e5249b88b12f31c4dc493025c43509f12728ca488111a224488b911620c5b8bb16452ca28bf29a55c9e96617e5c4488b916e2ec419330d11721043085509225ca718e254468a5116224c08b31375459d040ace658c3933362654b589b94a1a26cac204c8c755429d3d09f5c4d1a5e5243b8aea060d64a8971162cce30a50d12e458a8609929c0b993a40cc319a664718590a718d2f0f61fc4894b2fe4dc27cb390328c20c5192a5f8770972044689b8e331c31cb70d122ca18a596632c5156902fc488a31e4248d928a97a922ed3106c4a71229e8598439162942cc95146a18c38a366421cbb0ee49c5b83c8d92862c4cb13d1667183ab1222523)))
(br 143
(k 8 35 0x8d8bf0b2155591226696a32c638b70ba2ec549270cd5d42fe5d4cd33ab285fad219ab582064196a3a8668f21842d44593a132468488cd1f42d45ac93a0658813a988cb1762c56b0824ed890cd2624ec38c458b650cc294a2c644828c59957206938772ba27a9f9430bf0991468199a0ee448ab9965385988b286614658b71762949d9b21c62c4598bb146614448b55445641164c9372ce2ec52b0e2062fc8d9374c42d57724e55429cb127616b2865a4991121bc468b11521ec5d8ba2dcb90a70f62d4588b75c41672e624591574989851725c4a8a8a27a5a4564ab95d17e58ca18a71961ec4c8a30810ea1eb0e1764a83a8891f4565511595c4d11271274f48d96920655c4f5710fa224b295128a29549)
(br 152
(k 8 27 0x13b1dcb3574978972d60ca5f87d0ba524408e31961d4244598469525d86894618e2d85f96e1a22cc9789716e3649d16b1022dc43a4e1960912e6979892924f4d788b59c2b8970d128c6393b1766185985647917e1f44b9865389d8d92e41d4b58c733412e30c4f9b2166638b724e2ba9b8918ee1bc3e8e317e29c30d492944ec4c95909a4bc3a9492d41635cc7d0fe2444387b12a25c20d4312f2045ac43a9628ca889798e2ee9f85497622c38c8d0e368cbf93b1872d66585aa462cd03)
(k 8 29 0x45d3b0d904d9594f458a760e64a8ee4bc418cb14648cb182a4d12921f4b18c722e4cc5a88717229445a4e1962944dd4929c5643652730633a519172464ccb18831962d85647733426e938b316246c8b8a51725f84ec9b172a1827a668ee7182e2b19874bcc59691521bc6395d26628ca9ab22ec45961099ab259a7a32ca89232921f45296b2ee45c9da060bf1734bd0309e9152aaac9961f42c493ace2946c9861964ec2cd172a24bc9193320630d45))))
(br 190
(k 6 26 0x2e42fc538b3312654794bcc30ba27e5b8a32925b448ab22b25a96b14d4cc1a4710815a4534b91d25284e8b2988989332065ac638b523e5495313f5544c5451a245cb2971)
(br 139
(k 4 11 0x132a18b90c3176979611b255c4888d24e52559)
(br 141
(k 2 1 0xa929531)
(br 138
(k 6 22 0x4f416e91932364c797712e5acaa8b70f532cab92f2769f8b398e5943a827e978a92964cc9927632c9f0c749d593124dc68949)
(br 162
(k 6 23 0x18e0ba588b91032a60da2e48513e3d4990f26c4b0ab22542e49f98e27e74ae205d5648118a4c53d2ca2a49396b31252440d4d)
(br 158
(br 164
(k 1 0 0x159)
(br 88
(k 7 26 0x2f22cca189b2a6614628cd48c4a8cb12e5dc999695c440c7913225c3f9231462745d84b9160a76a4458bb14617ca1ace58421c3daa625e9997726e7a8cb12f30c254910cb26c25527564748b708f92f2643d4a718a4cc9397216a5493b)
(k 8 29 0x5e440d5916531ca98cc9711ea2c69f9511724dca99572762fcb48518b92622752f09f17222ca19a217e8f8973d4378810a309412328cf52cc40d4d0a70c32ee5f95327655c750bf18609a28cb48721672ee26cb2a5e3a88b2765eca986f1022ca59aaa13b3345c91f31c2ca4e8ca2aa5495104b97e47c3388711654cad93b28628c5986f0b348c334c71525a8978b51164ec598a90bf47c9509f98e3453702e5671032fc4d8cd2ba9798129a6dc549532764c49b9774cc166b9832ace21c4a89b1722d4ab93723e93ab24c861840d230b9098a3e3328188b276204998c3164368d11361862fca30b548c26cc70f50bf1469793718e4ec8f87938a5e4650852a42d45992a16a93ab2246ba81a96648f9ea49c3689b5644dcd108a13f2a6ac90a25e9d971594990b51d4628ba2661a228c6695712e49c4e8b51524c8cb2dc14e31ccf8972ee33493a3e5e450d5d0b94dcc389b18655ca89330b364d8f)))
(k 8 33 0x18e25e31c4691f0f51a4a884cb421ea6693b1223a4254a92921322dc5f8b31a547c1a4a70e22442cda11d21661143913f2a45a8612955d36a274628ae84a9832f227c9b9431c630c47ca18911d22f21d44a9232f64c8b55743654912f535590952a22fc5a8a72f2664488e918ad0897aceba84e94912a2922ba2cc26442aa2ac8690c24cc4a94a6d43d434b422a4628d120452431d4d62427e2ce4dc71a5e2dcb593329aacaaa32c13e5f98627491a5e17e5187b28629241840b1222c998d110a17e4a8a19762a45c810e4c8b93122a44b94b14e4fd2f29212e4e96a0c329d832b62ce5985f8a932a2543baee32c18ea58bba7e21cc494934a32c3da3e1a2c782ba9f86c94a0c317e52aa22ec549492665355919750c2958936a32d6b15d3141f4518c712e53454aaa4ed0306393f292528b511f694aa94319653462ada14929416a204c08b916e30c4f9971b226c9ba9a47c992da2b29989529634527))))))))))
(br 93
(br 131
(br 101
(k 4 8 0x1ea5553521a2a49091f0b153c5c523)
(br 122
(k 7 31 0x5d25a52cb095529a4eca09990b70b24487109522e9a85898616e5a84698e2520d26194a2444d4b909548c554635675cc1746392d08b29e544cc983072334558d314613e488c32829aae220c9b8a52868b99929e554a896529a16422e52b0a3345f88711a1c44894116e26c518891721b4919b22863124d5175240bf35a5d4cc9652c22ac368750e252c9d8ba555170724dc258871464f4a48911728a84691f3442d2294cc9714d55d)
(br 102
(k 7 19 0x9d91b24258c4ed1718e242a5894ae62529b94325e48c50c9e894894a869088b89daaa9aa3e2365a45451f2c686825e34d1747c9d8912aa4f49aa8a29e0aa26c4893d2425897213e0911dd1721a16c908a324631d710b116a26c26c890d22684cc55d6326e20c698ee22cb996525e50c91a9a11708d1f5290ea554d9)
(br 97
(k 7 21 0xa293b0b94344f8ee16ca087489f2942946711724294886ae61294ed6508322e4587495122a4f4a09290ea23c48481122a482e9230ce2ac9498e1226883493a14a4ec6892f13a388a301ca525644e8910b62e52d09196227c2c4979231222e44d85d12928ca508d344d90b90ab20431d2916228cb5)
(k 8 37 0xb916e162364548954342c52309b2448f8c72ba4a4252154d69653328b8c296b58c919733024ccb29412c252cc4959514cc82995212aae8aeaf208ea18ce22e5b87114116c2a44e8390921c4cc91f2f2544a69590a92c50d0ae98e2a46c91b12a20ca309b2fc4ec8f9d226645cb90b92824a58d29448c4b4a52364382a559047a2ea09372ca574639294549e89997f0b953c4091b2d24a49e9432ba55445c3a45294b22e22aaca662e2ae9434ec08d5c4162a293b28631c7d2365ca3e5053508b897b36544af9651466244bd5d16e26686852936a291b2fa21c4897126a4f414aae91b2ca0ee8b8912ea4f49aa761293645f8872fe2448d90d27a4d48f83f09a5c56b11f1294d48b8519b2244aca9e22e4b4bf97d2e26347497523621c4893d2763489da9a252a095505d454434750b92360d24d9412d645c9693aa488da420a4a1a2e42953522a31c4789527a9d96a242594d1)))))
(br 143
(br 122
(k 8 29 0x27a53c8bab21c44f93b2624dc3644918e344be86caa63d9570de588a329e5541c8b22b2248511571842c4a889512e22c25d9927a28c968d90a2449310ab1c428c449a219417159cd9244224d30b111a1ec698913124e821c892953508d14ab281748b95713e4dc3086f2fa6245293b0fa588910e2554638d12ca234988891a44f4b508f1672ae9a850d5745c2c4b31174b413555d4f2a652c63ae29489a88b9591121bcc29a91225f46a5352c49e86d18e574989555145c423411658a2e22e4886113d344968bf4d445c7116a294b913d0894d511)
(br 102
(k 8 21 0x22c4845644a8e922cda881294ba87d30a4f48683e8b722c3896918e55d631b20de748ab8835ac53c911572cc8ba6a2c62c6a793127a31c868b351440c10e2363b95d2941293d12e1948916628c48aca22e22e5297e2ca0a54a4d90e2484748910fa5d4c290d27ac6845c3e95928a58838922aa89d92108b4d463a222222aa5897213512e448ab0948ee1a4329792542e8a313e26a3e82dc5589f1dd6504aa525983284089e9889a97e0ba488b4a222e4b5)
(br 178
(k 6 16 0x5a8a50ca14ab18a7a762764688114f4a4ca897af214a81859aba45c96829a2e5d4ac94b2e64b4a50a522c978912e228c9ea8a1d4544d1)
(br 170
(k 5 15 0x88a6aa79352c44b86f2422d5592625c8b8a8a28cae8d112a2a452481)
(br 92
(k 7 27 0x25e5a88885296a9a85a8ca52c9086f0c214a4582aa7ab99032be5acbc9592fa5b4a996928646ca593b3364844b93d03ba9e459620698fab89792a666cb49491524f437a8a2766392d12f2864dc9d94b14a55cb697d10d5a4a48892422d5171a22c626aa794327646cc6868aa2166b59791515244f5750b112e3e844afa07745c514b1434a588d90e059a6a5889722c4ed2123418e888d22ea0f623c5a8914d531)
(k 8 28 0x770a92240ee638891f459832ad65245f957206252225211594349694a0bf2944488d27421d3d2226141872453553c5d420c3b94312e4dcb49914d4599620a914929e989572864dcc38c7111434a525a4f4c2b3612914f25e5fc5a91b312206baa623a44dd4914f2babe9430c75cca521a4449693d30ac68a79292d6624b68b52a24b4be9b532a4f5791972968b89aa6ad494b2ea4bca19972e631c1090d1355444d56908b4c450c6f1353125d4968712a250cabab22ae818549591a42525497328640c8692d5e5631175f44a43a53525a40cbf1222cca527aa28c393727a68971))))))
(br 139
(k 8 28 0x969ea1669d9351a69b9631061034d46989d96646d4f0a513623caa82c65fd353226c8892f25891b206a184b44ed372c50d04e8b194f2c45a8a52f254c999373d425896aaa5244d84922a46c448a921a5f825a58a6e14f26e588184f5554296cb9552ae0ac6396522aac9034d426e2fd3525a869490e25c847821a4ecd92f25a48b10246d4330c4dc6cc773264cc698910d240c40cbf25a50d2f1411362e4a18a589b2c62aa9ba6a1b25f9030d26686694513a23c4189b2ae1663384591e12ac49413321dc4f899a6e274f514a16c968b7236574b10f51061eaa796311e644a49b212d05d58c3789b0da5888f1a646cb289d292224bf04b9ea17e5a91b1a62cc7108f30c5488125e94921)
(br 155
(br 198
(k 6 23 0x26234d652ae544c29752aa6c87525e2828689886c9669189485316c524910774f42691513b236588a69722b29684cd291d25d4978d32464b48d8b117e3345c8d22462c4cb1ea1662e6869290d25ac66a2208d4c4d1)
(k 8 27 0x46c668a48b2a825353b2662342d9694345052318e5745452912959c5253d13b21a8a8cd9a2222505351964b414a548cda9a29a4a45c8cd296599231a231c96840a6a988435232922769493326234c969351a2ac8a68a525a4d5450b5222334488b9162274699332464d4f513122264cb797b2ae27c9795929a296948c71ea14a3d44a4a92d428d8517522a688409a22c4748a9454b78a311527461c61cd92222c51b157236ce88d94a0fa94898a5e0d94c56b131564a08949ea9a89a91134c3444548da6a3a4a69652b255c6393d25e64c698b157426a26aaba522628d99a1ea968889291a29989a865aea4549997948c276a088d941444a496926659cae94d2b22369892f08d4544ed2d19686afe07aa522526394b1515dca7afe0b34a5330d15d44a4d31724342d694a5a48d53))
(br 167
(br 122
(k 7 24 0xb12c4b13645c9b715932cb19554d43495128a12a9e969179222448bf06322226ab3889336634aa9692ea544b1a860d321d531632ce9993b2ee28a0ab96227c51945764529914d450c890e22d4cd98d0d294894a921662c51510325c4a4b7)
(br 101
(k 4 9 0x8188d1494d5311522629484d9d244458945)
(br 91
(k 5 13 0x762944499a2948b29228c28c9d08a13654c3b8a61842944e91b21a48c94a623445a8a9)
(br 116
(k 7 17 0xa909533455c21cb329455c294d91122e83b87e0de50cb111b0ee238b29354f4a52424c494858a6a28c298632a62d8528ce25c2e49d8952624a49091e27618648c988a53644893d03548455c5b13a3a85989a14a2529d8c311b36446cb952426ca48d22363645994522a2c4bf)
(k 8 24 0x90877294be97328a292599630a9364818d11634d40ee9a8d324254c9996732e8a955163296a089d8671634a58717f18740ccd96311e9185c8971535dcaa8d146c1a247830aab91e9a88b08e28c344acaee254c384d8439225994511b0b3484cd05caae1fcc394516654843a621864c4970a4a42338598950d2594ac8a91a254d430b92fc9185c9312ce2c45185305899a378aba6611a444971a22ae618618ce81a7a08f5645f888936097334478d13643445a8ae52454866aae11210323c8d11b444908b52e44d49d282344328550ea2049889b10e478b508211e548950f620c454bf0b53347707728a22c4a8811462244390307250c22ca92942d46685b13e294334bf0cd364a48d11523385489a9212e4999451874c421c6711b52428ccd2cd0d)))))
(k 6 16 0x94a425f8818d2444968b9a7619a1b2988ee262478909222364c53d0a52e42fc4d53d4cc4449e9971b26184a4bf27a0fa9a9d218626cb997b13e31c5c877344ab8b7))))))
(br 79
(br 184
(br 122
(k 8 29 0xb392f11640c5f9730a7932538a7a2213a69853859166b68d493f5043343dac213f29e919171a42e65f51730e6c9532d25449d89fa5a0564bf4fc719674d4af9531034b46c9452a2aa82c49f93b25e554a2951282364b49791a2a79731562d55729213d0b25046895122e5549d94917e9fa2a22a4fc9692e22a1666994626a1a612e7187d11e1c65888304b96aab89b0ab8fe59a7e12e9784594e27ea9822cbf16659c53a2e26a51a520b14fc819961a238c518b931c09a93a819692ae29c4893b1665894510a11729e5895325e5149d8b310a254d92ca2061068b9632a61ec5a89a9c659c59d230722ac5384d49755c408969664ec990ac972468459532c69484b96716a51848d3f12e55d1117913a6985c98e18e2e4d147c08d2048f8751365345192d26a638b912334507)
(br 159
(k 7 29 0x2ce514a488f8a991f13623c63a7a2464cc9a9551b25848a9212ae4b48face292a2ab229247c5fccd38cca8b1252644b48972fa574dc96d3566748b97528a4d4c7ab240c5fd1f282484b09551b2c585f90332c1293353d059a4629d112065049093526622221c4b9492e46c858a3e27a8a84b996206ab88fa2ea78a78c58c726626c6c8bf1c653ca0ace40c47d1711f55c65ac61a238d3b)
(br 136
(k 7 21 0xb9a0610330c29c8b32e0e6598cb0c328c45a7a23c3d88316632c5190e0b359c7f1334ec2069e92e0b340ca58c312e71845936a78b39a61862ce574992962d4c72c21594f54914f5bc5949aa3e2a247caa94d12238ca492925a31c9d94b18634d57)
(br 72
(k 7 26 0x23e41c8191f33a2fcb0a9e9a95522e6242657927648423caa93b22e1f48f8ea2a42e49b18a27aa28d90d927a2ccb092123e96812d4f4c348c9093b5041464f4c345422c3f95717e3648f843a0627a5986712e34c5191519658881858a3e344519c627a34c519d226a45c978e320647c968a693634d49)
(k 8 39 0x9e88ba8a27a4eca2a6a0e325c6391524248c428670fe34c51ace0b147c8a9215542ce9aa66266a68751d22044d89a99a2ca21aaa91f2a252c26c9693d29a1b2618a951438ca290221a47d3b11f3a52f09ea5e515412c232c4f4ab9722ccbc9652ba4bc6887f1a61d43c9332648694d1d22146c86928a26a8b85aa8228c4d8950b91d21d4348e317e668cb18a2a49d82a48148411e5c8cd1d236438c971361868b87195228c6589523434c99a2a23e3648b87d2de206ab86729a2046986ca461fcb0840847a4614e8fa1a26c55c4ba66172748a328245465962a789d89099a948a69210c513215131c8b99a235290204b530d410a71e49a81c9a22a448cb90b92c419a458bf1860bf264918b1152344a33641e44d8cd25e3b8cb0cd18e3f83e8c516220c8723e0c74d448d2d0b9484645151465054b41c32c61834d290b50fa9aa9e1334a56d2be55c4352f0e95342752d12951422cb905d47d49)))))
(br 191
(br 122
(br 129
(k 7 24 0xb18b922e32c71985564b798f34e13aab95f06d684a99612aa544c497d266524638ac91f1592c465c5855748c998604a74f49795311217ea48559175a448d310a7544564e318e28c65a6a161262224b494953c968a31352fca88e318ea693b)
(k 8 28 0xba9a9362665c8951b223c45d4f09b29441c830e238c5388513f1c64e8258718aa8a64590710e4bcb50a74c421d490e32ae26c538872be11c669861621869f8e319c1351f5072ac2ac6192f12a6884cc618d11f4cb09aa0e4dca309f91758d1f13b33e62c4389b27e14eb195f0b622441d531372e4554c311e2ce238a331c1354cc5d27e4c41754f30a5741384c896254af8998e319662d370725244fd111a22949796f2fc07348d3f1a2544969550ee11c4c97314e2aca493b22e06753c8b93d15652423a664c45f95f23e59814e4e8a50ee334a68524bf2d269ccb963276555114fc3385f54f4d4af95713b47c4fd3711223e4c4c711f22aa992d0b32acd3))
(br 102
(k 8 31 0x22e6b4c295114f1294cc5588324219d5725e26e7488687741c4dc94a764c46b49a92113b2524d499a2e4589493720ea588b94b5cc484ab93334c1669d94627a11286a4629e4dcb985b27658c5593310d2fc9787312926c518c712941caa9b218e26e2b26994e2fc48d4f33a38c22c9aa1a52c4dd33302704b693b0e3132c88868ba27a9086297226eb0a220b302c8ea264468b92da27a34a9e2625295129caa85d14657c6391740c38c31d0302653540ca72462cc8b831c8b8831d2aca7e19d59264518ab2a69a9891d2224615510ca2144a88d2ca314d30b5294bc8ae8894842d490afa10a2648b95f14648c9795d434132ab8b50d326a2e49194e8885190e053a7e57d591a6224b491715d604a99513b640c8b13527a554b98a34dc5944f51121a174be8a52aa2aa90ada25ea58558a72a622c4198b12f28c9b8b34a40c711633a7a14c9b88714e1dc1dca54c458cc394b27e3a4448d34ed1f)
(br 97
(k 7 24 0xb39170f22447493116657c918e314e4bc4bd070434bf26a52499ac63144782328c3b841d6332c22d1109d10221a5286c9d227a4c88bae625e518ab34c4348a93f1a69d89691122eb78b38772664bcb994f22e22caf8a31a63f82352f1674a48b99b10a23c9a8d32624fc2d4ab2225cc7198e17e53c888c71c62cd4b0a791727e538c516a31c3b8a529228caf93b0bf4350313d10731c1cd3310e57ca58d320648d57)
(k 8 28 0x9b2626388316a2c44388a9c62fc558b30ce34c4b50d0d948c4ec69a3e1662d47f0909234c4b292d0a547c839570fe4884192112247c5a93345d1f29e4f48a92f1314a49a899152534315670b326e4bca692259499852a2e23e5588f9620fe6c95713131c4a4968a52fc34ce32469f85999611a0b325a0f28f8770e2988b5116364548891c6528991625948ba0626e34c8191f18e8889b848cbe9511c6a7a0629e29c24645a6e2cc719034fc838b19030e24849b94b20e8f82fd034bc45c4c8d11525bcab88ba069684395710752d3b04c93b23e14e39a7e17e81874a469881c69b8b54fc8f88ba5a29e9d83fa622062d89b08d3445d086a062ac4ed0713d29cb18a791659c5253713213c9889b97e9982e91716a25e26c9914a29c47839a0611cc72e416c2153713b2d44c8d91562525f86899641c1f4b118e40ca3))))
(br 177
(br 131
(k 8 20 0x908cb17e3145c86596247c4852d12f13b2c430d414342e490915234196518b11593354508713628c5c952132a583a5414f42742d4a592d1522fd415242d4564a09491a44843108e2ae3b8bf29647c718a31b23d4a504595719a9091f276515290b906190661d330ce11d1717296a5a5052718a2464695d2a625a4594f0a747ca58b50991468a893aae4f411a2d54148428a869215346dcaba2e25e948b60b505b30c5045aa46b3891854a5ab0896aaa2a2af823a920c34a53d12f34448d5d13d54c4bd170b52aa54c518cd29290848d7347c49c5c93d52c314524c311628c5489b11f2e407d7338cc7)
(br 143
(br 101
(k 4 5 0x1274d4a786897e2b258929)
(br 136
(k 6 14 0xaaa4e9a8c71721566748b0a338c2d54b0c712720d210ee18eab89384598e5385596b4fc3344c8f534c20422d6b13b624c5)
(br 154
(k 8 23 0x3a8f516a28a61cb9ace48c28ccd0a4a4e418818e61066bc448e91b25285a94e24e2d4ab0991123a46c89128a48c5497306e1ec55a5e1dc62cd3081a5e8b849d0355c46893820c990392fc4f45d0aaa2e55921292295032e4b9a2e2544c8b511e5acaa93d30e1ec558538ab334358b90cd20c938238938ce518870ab1dc5742d6c399711e2d53d17254c8b8c397353d032c41a62ac6710e55ce306c8cd1161c4ab13208129ca529221c5492717238cc7)
(k 8 25 0x1570d312131c4c5870ee146938a72aa5444fd450f64f4364b99510fa52493aae14e468ab96a1b4392aa52ca993b1b26c4ae99d312254869320a94f45898928a544a587d11a4eca492114a2e845a2e24e68ab20b38f52ae6981c863aba174b393b1522345ca7aac898aa230ea58869463448b92129e97897b2615d1629e9211792948b96d13d554a894f21a524bead627a14e295032ae52c6898929e4fcbea461514f4b39890b15144c57d15748427eac93149c1c6614aa9651b255c9e9270f628c548ab28aac98e1628b94f1a2234810d3116544c99872ae31c5185c891264688ab1c61a631cf51172042e4988893152d0d908f34c4f4cd2d618e51890a5e1dc31cf50a32a429e5283999a8b8b98c714e2647a8b555c3348b88917e4b45889d1525449094b27e22c334a32764c4c792329223cab0ab49d29))))
(br 113
(k 7 19 0x908c30a914529d2d2aa4d43b848a6227e254505212a6a489e97211659cf519628c5ccb395526a20c558cb35e4f4699574ec484ab9531964ec8721a2c44689929e5349a9031ea9f9931314a43d96b19628d9710d25a3d4659571a622ca595361c0a52c4cd1ea2444d87a9724b4658c524222c619492968884c47a91628d15)
(br 167
(k 8 30 0x4d4a51294c440c24681957103524cd92110e0252758530c3d83e916538619b2186518529292a423c458c31465a8918c5252344cb0419321523392f12a614b0a06525270f663c3b9331a612f295212a259c524a322a24e2649498f2661f45c9b21b2be89a9965f823cb5146888988b2a4e4bc2388722232c6193624e8b8bc94115228ca995d28a4a4889620c32ca1329a9412fc8a84ea465cc398b52924441b26a5272e650449ca532e47841ace1dc49d170a755c116938f64cc22cab897a4e4d8d395725e45cd308314a51a1a0339a729c22c7b40c22c9390a26c20d3126634e3984c45c99d0f626cc097e438538ee59c0ce4fc9994eab8908992f24cc989a62ca948869d228c09b49d313648b99a24e13149c9e916444cf91525257c5ad2325e22e6195108b59c33445a661163d84f4b397d11a2048892349c418852a230ccb0bf11c132224408cb2922545aa4e30ca31171dc4a49f92334cf5)
(br 101
(k 6 18 0x5199d1124881d4a33d4429292425590310e12240c2e8851465f84098a44429c28d552c4234a906718674a4e1674d4a08792be55cc58b11528689b)
(br 77
(k 5 21 0x754f4c717e05c3188306a3a5674bc4bd1729cb69612625242e8712d623c3d853)
(br 139
(k 5 17 0x21a69927186364948aba920ce479a30a73a43595327652c45ace40c6396b)
(br 175
(k 3 4 0x9ea0634c99949)
(k 8 28 0xc30b1564cd965264db855b4e5f5030f63a4bd9330e9435272a251449d4b14a14aa494d25267cc78d30318bf22c69830c8f22a4346681618e9193309e98e2fc30d5516a14e998d10c323c5c8698733d46c86b0d928c7484d4f54c52f27625a12d4bc630d913d2de7a9292fa2949f97e21a428968e621a889210a554ca593b09e946a483192f31c2942fa6c9292b22d4628ce22cc794b08f5249692318e39e3993308f68d310d93a40691ccab10a4849998b21a2a4638e955d2759c2d41321a4a28e959c4f4d313f11266847b4611e988f529c29853a061ecb58a308e41817ca708f0a74d4b48a2a6209c0d8375cc20d0d08321c54853a42344748d92761eca58530d640c5198b6bc2e614a5189a93d69c4aa4e33aa986cb0e07d28c0b0d120c30c4710e14c59d930f663c6996b0ab89a99318693ace44422d0d2622aed387b2d614c8194e0c349cc7276cb84549997e2663986b0f661c77)))))))))
(br 136
(k 7 23 0x2ac718b312728c5a4812f21352e50d2b24846989aa06172a48c704ca4e47c9a9b20892449509ba4e6282e8f526a5653d13721ab682c5351b25d4524b318e40c8693d242264aca821ea4d53b15757414d2649693b2743d4b922a38ca58910ba13a9e8c530c30c4ed0315631c40ca71463d4264b31274d49b96a1224dc538c318e38c9b)
(br 88
(k 8 24 0x9384d49fab215628d272da24e9ba3e62c28d6111f4ec9989a8951a64ccab9611353350d086a6aa6822d3541c1a68faa226aa084cc6725a434cb0950774d4434d91025a4be89aa8232ca892126c1b2939d21270b65649da3e1a49989b29a504598cb0991dc96a7a10d5646297d5145193d27e939331224bcae89991224e8f8690f2096b08d91025e40bf4cc4b9932de364b48a34d4a0ab224e4f4b488116a5e4ac95d63c49d7d0a0a4ea994509fab2969513d41b2ac97d25e52c49cac85d4cc908b92a234d15)
(br 150
(k 7 28 0x18929a2acd086949cca96d2764e9651b20f519647c4294d10e15445ca497e4e8bf13240d270ee38ca293127a214910d226c47cd90d9434264950a731c264ab564448439172e43442e49d2662fc9e8450d2525810852a4bc820e9e8d329a0e5592922e951079584908c5)
(br 76
(k 8 25 0x9f9361465985144fd3d262225272141fc7709519a8183a93a114258d94d45cd671595145a89890a29a348449d21469b825aca454c78772fc10a5b47496722a4ed2713b4dc478819661dcab8ba2767188a9412ae5349a87741c1662de57ca09370a359c9f97e6148a89e90263c5a8b4aea5e52728a564b596f49cb998330a5d4a29570e65344089b1c65e4ac8c31729795d3d43329e89a9a24ec4c4f52f22e48a8bca9a55c1ea53c2fd312769385190213b49c7929a55c9b93a41cae804a1a2b29fa6617e6989994b0bf27eac8c714f49c9b8b31152141eaacad634c19aa0a06514bca2e0962743a8b5a7a1315acb98bdace574595811275a4838d332617e97a6a2ba6389f9722d2869452965e4aba3e1724bcb799329666cc19952be684b298b2762149996d28a26d51)
(k 8 29 0x1034f5270aa254c498322e34cba93f1d20b527aaca5e2769b96d28a2064fc97a6209b2a47490d1a64fd4d05522a2a5210a91f4a8830ca716a2ac4889b1d4668669121a26c8b287904a6d4d0849c914f43687d02c9860f2504138a590217c45851276186558b549c49cb32741024885925422c9b0530b5204cd2a219a13a4fc6c95118e26c815a4334409120c32044d9570f29084a9d21c654a6a2621d4274790d22fca893d2f25a42fc429b22b28f88919a534f50d11861312745491716a408f518a514450548755643b9570aa1f4188391ea254a48891d234ca884499a2e8b9))))))))
(br 170
(br 58
(br 88
(k 8 27 0x3344b89d11e2c8894851f04493649d3b1964f432c95066a424446909f8691024587731255c9395d1220a6448ab3d422c8892d5e419a25c5187312249c1a6488cd23622e8f92d09645a6a5443d493a2a5e49e91126432ce903d474a0e5744e9430f51642d8408f24845aa2e1a47192727a1bcb597d1966184d9b24b43e9b219c9786c8ee45c3a43396b16e2649d0d91fc888ac91128c5a8459a64dc624890f20d22c84b55918c6595724247c14cc58a690e3a4ab84aa2a4852702dd272a25048b8270ba47c8b0b412e25a61ab232a6c86193270449d910c35e4449350a70d24384d45316e5048887712a47c438e31560fc3385d3821644488214e698564590f22647191f112518da1b230c308d32ae45c5395d2e253c5a8455271645642928209b11623ca18a726e535592ae32ca09d25449082c8f2408b088f8d314eac89da824845657909b364484693350d)
(br 136
(k 5 13 0x28d0d1e4872d4bc89910d364a48c520650463a4e50c9e8f5)
(br 98
(k 2 1 0x52521)
(br 108
(k 7 25 0x98817e558f51d247d270bf53c2b94312e204448772ae21c2fd1b4d45c481b1e26a9689526630ca190d2a255c3086f3064b48d9912ea558e910e1f44b88511265840a2a18626a4a8871964556b04b4952acc709d89dab28695d2923447a9151a621cb7)
(br 116
(k 5 17 0x14e2744188f26e8b9512362fc9e91510e52490931099254488cb)
(k 8 30 0x538d111e5c4ae9530fa34c4b89b21a46c638ab1223348b8b510d0fa1dc49d31093a626688696e2824a88b93619aab84d98e939672ae2445a87726241c9b93f25e6cca68692d654cae9712764545b89b4f44f4a193b1a65e44e86d2965c43e8c747c45c5f93d3d41862b2102558c740c7aa4e544b884aa2a2dc8b91b07d434d10aca069693248430c6593118e2ac4d89112a3447aa9232a08baca6688f186434a889d1964c4b50892dc4a8d125a3d43089b0a316e3d40e4972ae34c26855116334790518c32e22549694e1dc9d8f52424c45a92216a1c4988c32b226c5198e2ac30c3329e88fa2e17cbf2ae1563e86d13b4341b4618910e62ac9895729c9688b88b8ee224409ea1063d422e3b9124f4a892d13a4c4b70bf2364d8ab81797e5649508f84f33426d170f22dc3b8d325a30cc70f524e4ec8f895344990c30c3127344ab91f1a63d48b8512e222c9d8b71e45a87aaa231c448ab52535))))))
(br 72
(br 136
(k 6 15 0x5930cc527a26c558791ea2d421cb90c3174ae9352e4a19372ba1c69393b1ea534409592c44f4690b92b24c82649793b3822d4ae89526a55d3d40c26cd9)
(br 52
(k 6 14 0xa925a4c445d8f1c640ca916445d890a95745acd10d129a408618b1364448ac9d25242b28f9314844548192117e224b29171d247d7d)
(br 88
(k 8 29 0x976551f26e5c8671d2624ab84d112534408b51965f44b459a4e3344cca913d4ec6c8409ea5747b1ea5849e8698fa4ec4389718629ca193713b2a445c470771cc338a316a02cd892e6458a308b58c5a87747cb08a925e4dc47c9ba5aac89d91216a47c599320ee74849c8fab23a4969611123d48d893b122363b9960992cc5851b3653513d2664dc9797315255c9d84b49eab23a54d2fa62893832ca726645c90877564b892a1724f47a9272faa280869a8c332cae8971a64fcb991b29a5f44585525e2648b9431173d4668951b25149da8205d3a515)
(k 8 33 0x5484e8c30be26a598cb0c21347189e95226c8397d1652152715919929234430a6a9889793d314274f519a5142a5150cb26ac4849c9d2361863d42a8953447907a9373445492f20e514559b222a47d710819662ac5a91f28a31466a2e3a42cc6341c94d1032753100a55c0a840c670f222c3322d4458b324eac94b2ae8f84093a206a98e94f46c82fc5a8a093d1721745a966939ea1ea3688faf21ea55d710a95741522cc135312f25a8d946c2e43d5713123a42d50745c2b21b52726a24e4e8c323645cd105d5142a45056545499036ab22a46192f0b310a9392f0fe2a44d87d322604d4979344559172e24ec11705d49d592149d86f2e46188b0c23644e85ca6a4c8428a246c4dc45cf55242a5450aa25462a5a58426aac98d27a2ac628a1a922a521))))
(br 136
(k 7 23 0x27630c5653d23e2cca095d16225e9a9572da0bf40c8fa9e12e34c8725e30d3517e4fc2ccb12ea5e4ac94b1354b4434850a722c30d49282938a48b93d48a88198a18325c47c9d08b4f48195d28234c3c97912731447d490c350c2e4ab48425a3d4a494118a22c4ca4e518448991ea1024e93d26c16a5252723e1e49505ca3e4b4ae94122a254d9)
(br 88
(k 7 24 0x5c89708b3d42fa2e4bca093d24e3645188f83f89a87745cf52744546909722403915629cf52cc518fa146438c502c9ea5a89aaba11630c59a4209d45c9b11f3341173d45919647cc484511226a6c9450d94b43d53d1362426684498a1b27490209722a34d3b05ca4e4e8990aca6a454d90812d44eccd0b90c22042c8d30ba26412869302114ae97d47c448a2af217e5c5511355045e5210c34b50d13b19647c4c87f0fa34c5a82652736495)
(k 8 23 0x1964bc4f0d65a8a70d234c5b8a3090a824385d19a4b43349505a4cd1ea5a94514e174968c522e448669561124d84e8cd3a430c2a8e910e26c5b8cd1e42ccd90f27a8f549cb50b32fc4d4d92a24cc5652d0f54bcae8438f53441664c4f51f4364c302fd35274538251a62d5170b525a594b6959434a280ba5c89729a2ca8b8d930aac8c328a24e2290d2143d49e8d916a1eaac90d50416745ca99275644390d1a23641c87d2621bc2ea2a12e29a25c869272145a96e24e45c8a9362060a721a52cb68d91a6aca3e66855d1f27a5c4a091525a40c689171662d42e88725499)))))
(br 155
(k 0 0 0x0)
(br 177
(br 99
(k 0 0 0x0)
(br 65
(br 129
(k 8 20 0xb95e42f28f96a32c19c448d957419da306722c4b44c9a223ea19565aca788704396a3644c85a93a16a5c8d1045a4e5584e8b9314314d323d3d29a54cb582fa5e5446293b14a2a65c94b28623eab95b1a653c43b0e1793d41dcd90912ce56ca493b0f25c8b524234c93a2e12a2ac4e85293d2444c96515933426a8ba8619a3a89ea9a17349c6c95b27e45d4111f1dc282588990721a4be86f2b2294338cb16a1729e9ea0a53d5491352c250c4d4870d9534ae9492a24b4698968ee50447d454341e419c992fa5342c88b1a2364504689532964fc3797f28632cae95626a5c9214c4bf08509916223c458692e4318588ce1455749889090a10e5f94a3443784890214d21a5291724649c3793d0ea628a18d3444294478b12ac164438f51622e4b50a50c51a4bc87908a1d44693117e2645a88897221ccd0671eca7)
(br 105
(k 7 23 0x28c4488508b2e4a28d9276524ab9310b92348b89d0b12fc9489d90e21a6184591e21a274810c303f47c990448d223c25a8683c92d242349871294ec8b14913b22cd910d2e43153112921a428538a30ce4ec4389e0a7435111c62fca50b722e2148687d13a3141dcbf2544d44a94d0c35242f95b29e5044793d0c320e9097d1c628c9d84589517e2e44c94110a6689a8c54c447d112442dcf5)
(br 81
(k 8 33 0x34e09e874a6a8f8408b63384b0e609ca09332de21a6c87d08e2146592d59cbd95313629e38c748812b216a2794d2825c4c595b266242a192308e66ace5eca989b10a32c96b0e29a29e8f94b0e34ec999411214f47488f9214c46c8139969385890d1022ac5f9431b416e5048116a43816a2794359c5594f2624f45f8b74bc0753348b1272044c94e1363644a95d121334484b516e838204a508b3141029390d2d46c8590daa480d4b119611c4689910e29c628812440f25f9ea09526c41c9129232c5a89392f20e7a8ab09b234d1)
(br 69
(k 8 24 0x4448f931484a98565211864ec4ecb541c41c950e93640ce29d4f4d43a40f52ac2ea52296de9a71121386b4d44a5450f51b453a864b4a9825aaca66534365290995045aa0e26aa78588b54342e45f8a620e908ac94f16a484a1a3e20e434bf91f4ed170c31072e4d100fb0e19cb714b0b508d1644a9351123a521107434cd13d27610d13d484a794559d1f2d619ad398f14326c2d5492ca12a968d105aa4229c234b91a22fc4c9222924344e93b30c7a86192323e2e44a9b22b216e2c4a592d4d46284aa1a2d4a69492824540a552d4328a6245597918a26d2905b97e748514a497e9988fa4216e9da2e9f8468a78bf23c23ca517229c2d51f0955ac5ad871362b661c4892141c2d4588bf1723485f85891e1a27a8589362048b8a62420ce5f9672764442990d10a29c8f89d2ac484b70b599d4848896511169c7a90733527)
(k 8 22 0x135254ca8591c61f47a88f0b1274c788d0da364484869561e425a6194e2141565a88914e30ccd47c988689ea12a2c90713a156368cd10e1b25f879112314162409863a44686894e14e4c9221561ea248d11121e42c4d906641c2aca719a2fc630a745c4845a94a1a226a5884083e9865a8851ea16238c9513136432d5322e1623d48393122e3449b0909022d4a508116a29442891091254c51210b24446c8b114a2d4b90991a25b814a488b52048684093d0b541c988a72744bcf50cb21a3684d8c31226283b89d2e41dc528b521429c8399a19a5b88f10d29250c9885327a2146c8f51122dc668991642ac5a86193a484d113b1ea127136b390732c468c519a294954cc73)))))
(br 129
(k 8 25 0xcc9312fa1962652318953cda96d2c246c2a57111a2b2b28408205272d4668c30b559cb095b11a4fc52a824ec2b262a422b24854928a05487514a5f84794e9395304c959316938891b2c38870f62ac24e9e9832fe65843ade24e9fa6a075314a0945292294a69354b419949c99127364449491727a85cc29d5b5349d9451355249faee0cc9492f25cd2731e4d4aca7a294564b38b90fa3146992334a5c490a5e4fca2aae2424c45292f132a184d57724e59cc39951a2264bc86283399a132588539721725a89ea4e21c2fd6b0b132c214d156414e7a87a91e21c4d4671965257147c14eb28c50ba1c43e8890f622c4782894353c4a8b527632ca48a524e8884085894b352524549832b29a9791a65845a8c518648517)
(br 104
(k 7 22 0xab23e23e1964c49e91f49c2fca74d497822c9953c1d4690ee21c839170694ec468ee28c3e94327e4bc9d92d10a24eb286922e2ea8388b0aa132558a497e26a1d4d90691b28a98624e0d64f48f9020baac8b29125a8469152a44d4264f50c31947185516a454b9)
(br 81
(k 6 22 0xca4c92d29209c9d88f9620b6528f507927431a6a57c888cd18a08b2c4888bf12732c9693b48447c538cb12a4089a88e0c5484b893111232c1390e25a564c30c51868384a8a927a3d52f)
(br 67
(k 5 12 0x8f2d4cb0f64a84f0cb29ca28990bf22c29ccd17216261953)
(br 139
(k 6 17 0xf24c97e20e5892f24e31466a6656c41ca48bf1860e49d92f52c0b93d53355c3d54f1354fc8d89a89aa86748839494842e4a49a627e2963989a92d34c2e5650a55245a94312f2fd1f)
(k 8 27 0x4c49e9114843687d0734d45c89f97e17e4c89a8bf25e4cc4f0671bcb58479863d43da4e23e2942f93313d49cc996b11f53c364f5115242a191611e0659569394329e2945f92a23815626a13c67246b392d0f60dd2755c26a3994f18611e5cd331ea4bc3d9571963b8908cb17e55d1b06192722d07041ca522c5f8b11322acd30589354f4a784a9d2116a187710a24e838909c60ab4d4718694c42a48d0cd26a888589a626a3a45f8e320e52852a8a2e44c4c31ea264a7071a6248426a5484d53d50488a4e5144f49aa9e19616a47cab22250d570b51dc7a8ad85a8d2618294b541c314d30a92e4294bf5240f532d270ab46c69aa618a18a908909624442b69393f2629d89099a50c29cf51861862c5070b1222184538850f61744c9492e49b))))))))
(br 122
(k 8 28 0x8ba9e52c43a6a27e9e80ea9696257421a3ea18270d626c3b93b14341c50c8f0bf5f4bc92309921c4d40fd3f28623cbd9752964ec83a3e0ee28617447a069e88196a29c8b1231a22343d87329a20c2ce26a03a919164ecb310633447ce326452cab14e0ab29659d3545c838cb16a338a191f1b297852c52d432a61bc50d0325e26d1710e41c5a85ca7a3f8a1855a3e4b859858a3e3648389528c48c53d032be5e44d97712e41c9d92f5bc12a5984fd232c440da907d29c718cb2f22865594d20e2d55702e4bf25a9a9410992cc6c9a612325acc8d91a42fd4909a9668883454f22241cab91729225d15)
(k 8 38 0x6288d14650c46d3d0852ca2d48b84594517c3796714e21cb289912e4f440d9d1031754f13f2d45153b1b25bc56d2d2964ccb088b88f3a5351355344b4d10969322c46985d2a64f5071352a46284f53508191f53c5f53b2f25896d0ca2d52113d2ca5351b2e441c690d91d23a84d53d2e638cad93f166344a190229e26a83a2a1a20b92b23454f0cb4d45653b2ee41d3d0771d24fca597945c564d90594995348512131445cb288527e968629655b41334b5075142cc68a2a5f44ec45897115264e330c41c9e8839434ed4111b1b22545486c9721a46285ca5e47c26c6193a34c9f94d2da4b4a2a922ca097aca65cbda062ce9f9951365d4ac8810d25b43c91518a4d43a95d0b94ec2cd494f4ab84f49947c4a8d944448448c48c9aab25d4c094b2365b49d977046ab2598972429e95720e26a8b81dd353a4265451b2504cd)))))))))
(br 139
(br 129
(br 136
(k 7 17 0x17f0b14fcad93b12a43c14ab2a722b2ae8ada929c902ac89527e5dcc097f29e5c46b95d17652c9da862de2f25bd2733414aac8ac9ae2ca524b527e0f66284f8cd2545744a9622b2968b39572fe32aada769984b4c094e2caa19570cd4cc3355d0a748c9f8b3a7211e9d8538ee19a2d4d715952d47)
(br 88
(br 46
(br 184
(br 87
(k 7 15 0x13b0d64187f24a50c4b8ab1ea08347c27d0721e8c83597220e56ca188b2644e441947232584a185321e4683c8a7a423d48d92f0ae264178b92442344588c83b93e3e84185e14a1d91b0971ac1e45c922122464228a53d4630bb1072aca9)
(br 97
(k 6 16 0x358a394b41c7348ca592247818d0723653cbf0994043d89c9192c65589a972232598488cd14a204a2a4a26a334f509da328780e4ab12222c808592ec34c22ca53140f246c4597323c97)
(k 8 26 0x49429a548cd5b49a92141ccc84f8a6296c18ab09e4582a48f0f26288c8f65842acb90821563b897083a8a5f85f9a6041c8b5149689126a074ad94a1649091932613eac87547c2fc294908a947ca395b2b24ec23e5c89c8fa382bb83731663c2e5351471642e52141c2944888399abc8c389721e1ac49563584bb1211073350106c9190f22642291f18a25c2454522c5c84595658420c4b88b1b4244bf09120454a86272484276b28cd0aa46ca29792869293325a65cb9881052a32ac853d254d42a5010915845f96621e2cc0b2b193b27e59cb09452865b4dc9790d24894d1024044fd1916a246ac85d54325e4d492a4216d3624bc3a94d28a584928812b64893b2de5652d1631164ec4c8a508648c48d6512e1143398729a5b4ba95925e6c896925242624bc8b19221d450cd92ecf5)))
(br 178
(k 7 21 0x14f166528d34642a5250b22ec2324b5272fc3b88317224e9c8c320e29656ca394517250c9c892a0e644aca6a0b94d4d692547c50c8f8c52bc2b69a89aac25a43494d1352e4968969471728cb3224a14f46458d0718a494879862a43991f11240883973334173286b494b20e53cb08aca1e0d64884c959404a3a6a5b4bc94d125464f5)
(k 8 27 0x5845994b2ea60c152b0a0251c51d4321e9a9b91b25b4382a39ad31650c5990146497883a6605928e2a444ad28f89a880a8641cb689a95229a598b925a1127a91f4844d4b09334e45cca2a023d483b2259ca78c50b2202ca88124223ed289c96f2664854d15e6342bd750f551c10150c9ca42b68838a28af47ca3a5a18f2422d547202314a69753625151913923287887a5e28e43cba8b52424d42c96110f49ca904ca5a4d56356414746412a57a5aac8ac8e628e1f45998628e5356133612a4857f12d58c5c969052a9a115451593345350f272bc8b1921392166b49af23e2eea193929643d25)))
(br 51
(br 131
(k 8 30 0x832765d95e65c3487905614c69a460cc5486f13b2ac3994b0af46c4ec5904194a358378f61564c82b92306b34c8b08e0af28647c6ca8a538132b1a8a4ec3d8ab24424a558289164f8549011452444e91b23c11e5298a03648b2948d87b0fe2ac578791322444fae224660c9994b25e11e9a8791142953b1352764e8a795916409c538ab1b46289a97113b2945152518a34c3907b2b29097214e0c52bc47a763a8ac8bb1775148c96d27608a695650a51ccbc8b8ac6404cd0910834ec9093529e50c3f82722c3b97603c2ec9f0bb286b584586e1061c84188f18c3c8a794e0cd58d732ee12227c7309f0fe238a395e0ac9161ac539572d21e46691e0e43fa962963d84e84a95e246348272ac23c318d90aa3786c889204f508b08d0992ac910ab12222cd302726a0e47a86d2e4204c51731e45cc58cd32bc2ac3688e2b2156919762e62ac9d0b908129c57863294c3)
(br 143
(k 8 22 0x2e627d631064e56919129ea28578f5404dd8b4a5e05230eaea429a82accd29e4fc7a9235d43349093328aca96d2f252cb391914f1ea96829e9c972202a282bd454642ec752e615648c97963334334484b18791322743d9432d65c8af4d42026696b176298918cd06e202a794325e2ac99897a9659c58c96a8a7aab213958c5489128a4852509c9161a420c234f5494a5822ca587b53cb18231253d4b92022d23d5210f54b414a0e67a85ca9e45ab213e364549571a61b85c8322459729a8c50112949115d2664fc96a3229e4bcb588c9565783491925a1e49c8d31d571)
(br 83
(k 8 26 0x22414a458c34644654b08b1cc30c7909f121464cd06195929a4cca3ab66c83b14d2ce4e4b189529e1b4a09652e24d54503c92e30cb913502da8a8c9a60c5244b195914a0f2698cd12a1bcb30b2a4a24ab89792b24cc4650f28e28e1c86f066a182e5391195c4a389526a58cab1661f44a8812443589f27e4bc93967266116a3893a321228783b06b1e41e4458e611e4b84b98624a559ea19a116529350913d45996925e2642cab5a3250c3c85d5192c214c2948b1ac244c313934c29497404234a914f18a25c9688b0ea2a47b15b2bc2829289514a1d4a19472da2e51b)
(br 87
(k 2 1 0x4511567)
(br 89
(k 8 21 0x6457113e4d409d652e46c8a9494335590b2ae24b51917130c93892a1e2e214a92a8a06ca7e49d190995654d0771353d452a8221e52ccd97f1765045598d2f246c4d52550c494ad84894a12a5d94129a20d211190b9a32b2a720a21b43e91b0f62c29a8d31762324a8450f52ac4f8991610f254a0212a1e42ec878a52027a8de03ca9e27ca0935092334a521e58c2c8528ee5cc494d4887a32404f51652e643c7aa4e0f2404c320452c9d9612fe56ccc93f29a514a08b8a5a4d533)
(k 8 30 0x4091907a92250cb989d92e66c2749d94a2e49984b9b22da559161224790f0927a86914a2e43d4178c6104298890f227650c464ab3641140e43b25c4ec5b20c244a38ab33448c459860274619225b48f11a2543e84f28245811e458951868c8b90f21044494a1471224d4c385322ccd14f11c878f556c0e46cad60911014643c9391124785599a30c8794752c4043649146c5cc20c971563588c8da2762ac2d86b13a2343992d24a5482d88d0f211c318cd1b22744b8ee2c62647b07312a69811252852846a18812de4cc295010ea1b41d4550a394a29e7a86b1123e89186e27623c9183756cbb8459861863b84599a2a4bb091b162ec48d4b08e1e49f))))))
(br 61
(br 166
(k 5 12 0x5e40ac6f1522747aa6a5049c92d58c3c87a86f2cc1ea37a4e202978b6901232314811af23261875)
(br 58
(k 5 12 0x11e7a91630c9296924e2747d19a104b0893a721b44e495)
(br 154
(k 8 24 0xb2a868f94b10630c9393b16a2e217658cf553c18958cb92d29288f8a78a58d94949133a255a91871ea20c5311208f2e2a7b6e29c22c054ad97683847c7a90712a0a93e16b47ca18a71062d44a8891632bc93a7208b41d331891255c56f0b98393d4838cd0f249c6194b51c64c50c8f95e23c4a8579125d40da24b521e4549271a952c45a0204ab6258ca19ea1e43e9270bb3346f0a1ab22b2a791f24e2ecc49472d2494448a92043d4598c30ee1bd0f)
(k 7 21 0x17613481152484a29390721b42a8950e61f45c8af0aca32494a2941092acaa184f92a4e4b316515e23c66a8e11918f152b287923cac92f2d62cc4652d01528e9093953c2c69294f2d613eb49612024bc2e296ab24cca184ea324e4314378cd4844aa0e12e186409ad2721bc5481c95e22ca70ad96628a494811255cc24ab89212722ba80892ae61c848939202b287aa8e0bb464b89212721ea8094720ea18952345649989295e5945c9011654e51f))))
(br 71
(br 97
(k 6 16 0x1dc3f9394d48091611c4b8a790220e405233362b6bd81dc3589d0ec45a7610148c3652546c22c3f89d92ea384595612d25e3b88b13a1fc298b18d611cbb079081184494591ea598468ab0ab25ca7)
(br 57
(k 6 21 0x2462451f1ea5cca195b2669f8a091f272515011276dc5f82c92e4585b08b27cab82952320c24e5987219a48c6f2f609a88322c971271165987720e1ac99a761162e4938a09234051b)
(br 82
(k 7 22 0x971522743f9064ec4b93911aa786f0aa1844487717e00c8f9832460dc5989c8892b211627c53cb292d5c49c86329a8c8bf044ac68f89725e4882869d94b22cab89c94e47c668bf12e3a861c8b07f48d0713b14114f5b4918511232447a89da0e12e53831a3e45866966808548d924e2e51b)
(k 8 25 0x19a2d4549455c4a191f13923e22483a6a204b181b8de0cd1643aa8e27c2746689528a2a44086f14c06e668d625c30e4891b25a1662388d0772745489505525aa298b12e2fcbb12507f53c8c8b607241858ccd18c20e9d8b323e2545487f12e204ab123079534a087d26a2cc9c8531632e44f8bf236938a084892111957497965112504464b3334335452722545489ca6a26a418971212ed010918ee16f27e9194b0590772e444a6a11680896b1e246a3a9e16f48d9b14b1e42453f16a55ca0a4616aac9470351fc22c6912e184a18570dc41853c8308e0763b85712e1642708314d2444b90206ebd83485b2ac2acb789f10206e4593f0f23584189f9630fe458452f61ac1c8c61572ac6f04f96658c3590106e1024b85da0e2ac2ed4305d8fa418839892ca2045850128e50c91045b12565414ec504a792f31a4849692528e29e9a94d49cf5))))
(k 8 19 0x878392ac4b55b24e1645146d296a389f08b0ea2bc4fad62a4224b524a1063992520e5594b0ab50c5480cc09c913d4a08cd22c47d4f0af56c29e5fb062b6938ad8878fa61a6a2c63d4950ad9ea1525587d1272bc3684599a16c298559a61e46f08315e16c6989710722c4fa7609d11f2e41f4a592d3221e4911861ea50d014d48c86f12a598bc9011122e44a92d28e8d85a85a83caae0e64e8a70a67a85599a2d65783f89116a2bca588b30c9d91b03589f1f41b4c31452545c83b12220c2ae3596f0f2254578a929e5391b41d23)))))
(br 82
(br 154
(k 8 25 0x2b6549212965244493b3165bd250a917249c448d643c4953906b1565bc93ae64cc3c8a48d72b64ed4314f4bc35cad9210ba1c4b7971322ac8a493925424418c9d12e2044f93b08922cbf8ab18e1125d97118b16550cb93d427cd09252465044c88f30653c548710611742a4bf09d4cc9c8952cc17111e7a93929ea58890a631c3c93314919c5d92f2ea264d90c3282525471572b650c9084cab224e5a863a9613253852cb525e4784c9861ae2ac5d9b220e4ec1f4c31e43643387aa9623c4a8a92726d4c08ad965264b305f0864fc23d4f2fd010a488931e928711321b26b92128e4cc3c9712b21d4cd08911a2b62ca7a8d65dc17ed69770bf484b297617e6985c8d316a594578bb22c0a2448d92b21e4a39213342ee1ac572645144591e2424e4a39632b22ea4686c99a5585ad4318558c4e97305d53c3a925163334244f54bd1f)
(br 178
(br 102
(k 6 20 0x12524a1dd41364628bf0d96143885393224a448a4aba0a09666c8891324bd770b35b44bd4d12332e9d858c8147c6655920e51499879)
(k 8 26 0x4645c4c741c5a8b32d6cf8a3b0a03ee59b506b3645c4a9ae646c4ed2529e034a92359ea24a34c4647930c1e4a2aae132a08a1945266504b4aba0c31762bc5ca0e1ea2bd430a1ace628a192531c5249f0a2ac68f94f4bc2d65ecbba8623c4f87720e2eca791b6642ba58d2f2b659c4f8b330251ca791f29a5143c91911935c5342652d1b253ca2ae240448c97947504810524aeac647c9396723235d25062292bf99917651ca6819c5d8af23656c5993f23e35c6b404a7891ae21e44bd2d14125a50cbca8aba83c91f27e5249994324a4bc8094124e54813e6290f282094a902da5e1e5491493d413280b322ec4bc3130a0f2ae85da72ac89c9190f22744294109f09f2743c8a08c6a483592e2824647706b0ea50c9f94124a53cd325a07547c8c93325e495710772ac1142e9760b930c494b346c11e5992d17625c53d012a4bf))
(br 172
(br 108
(k 5 17 0x14924e5b4999a93225e4ad91f172534a785d30a57451c8094925454879)
(br 128
(k 6 21 0x50c9d8b69874ed9525e58cad91f29225ebc8bca861560d297aea28e2cd2348450cb50b514d2053f093b0aa284a8fa23e148b690a0d24c8409995045b539)
(br 156
(k 4 11 0x29e6294b176264d697111a0c51f1724845b49d)
(br 135
(k 2 1 0x54867)
(br 160
(k 4 7 0xd48e24bcf532a50c54945)
(k 8 29 0x2964ed6d25e14e1043e8310522fc2a82ec5d2ea3d44e82e8f21c88b07910622c5d8b32444a83c9020f21288388391e628548b90f242a5a29623e35c9d93a1242758d24ebe8618812642ec9789f0f51c447d8514f62c47819d1f314275a11a42969793357425eb18d72d251d4312f25a2924e81749da42ba86ba860ba488bcaba2f25d99d132644c2aa62864bc32abca5aa685242e8311e4d48533323d5a5286274328ab1765d45d54f17e3143ba422f2c687d16a2faca87ab3a0a71e4290852044cd5d11f0d24784888213b52440a9a2e24c8711d447cca91a1161163c822d33334b784fa7625c52c9305b2fc4a84fa8e23e3988f9a623e5e49196f5fc12e51c9156c5ac5e51f27650c938b32b634c6b15b13b51c9697f2f62fca585f9ae49cc3061a8e5584849f14e524408b317222c5595b18a244830d728647c9197636246a322a625e8f8712b60d30628395d1aebc88c92a2325f8bb04a50d45))))))
(br 143
(k 0 0 0x0)
(br 153
(k 5 16 0x1795253913b4b4468ab18660cb38d48d92ba5f44c9ea1b24a89da5e2e42554527e49c8c8cd)
(k 8 34 0x8c9471769086b0f2664c09a12ba634c886baa61665596b2c646c29d231322de968b194f614bc8d928a4fc2da3429ca32514b49751a658c8d93f25a4bd4b16f49c5b4a7ae623249c80ab610729e11e8c89dab628e9392f484b897952451c484b49813221e4ad9491b21ae939632ea574408991a65153b27e5ccc69792362929799a25a1769c97e2e2204a392327625aa59ea2922426b82ed211ae4ed672e628ea787d0b518e478929491493d4bc94f52c29ccd1254bc19a249662fc53c548890a924a838a7a921eaa393b054a0e4a8cd06b48d5b092ac624a6b9321865245d9b220e9c8918a5ab653c48ccd1ae0b319aa492f49c41d4513f2365f9394054103d5471765cc538b331a2fc54a8253c4c8792fe33451c839ae2e46c9191474ec878a48d9296b892f0ab1693d4a98b533236417d49d41296a496d1ae55c5d9711413343d53b11a1e46291934a8093f07aa824655d28a4e543))))))
(br 154
(br 58
(k 8 31 0xb19ae0809865a93a8396a53c8f8530c650c3e9161eabd861ab613a398494c31fcbf05f96a4991b0f634c5ac3d9431061acba92e20e0e22866c84128e1444096112e124a49ea5587a9392ec41d3b05f8912d45588149c2d4c710723e5784c91a14f2b650c8f8f517631cd087311a2ac20caf122ac9892d29085791213a3c81ae5d87308249ca48b219c3d8811222ac2acd925411e46c9387710622c5793a2345587d2862545f91f202224358c710235ca705faca2927a87a93272423e49923296ad8aa9495cc3d94309109f2ec5a89941c41cd314913e2fcc314908f8f5594a69231c4ab0c70bf05fa92559ea6c8a4a9e0f552435030c9915541ca597125eb4881176624468d924e244a79216d4cd)
(br 76
(k 8 28 0x30214f2665f86b1865c86bb422d2939070451f49d8b1a8a5d4928d741cd498514e2fca291f2e649c495630d7184ad87d266534a799a047ccd1865c46b90f122b2a4a41cd09396d4332b29b533a5154104d2a41ae534999812fc2fd072764e86688b20eac89c8a91e4224950cd1a9494d90b90ab0b919a5342694b2b64597e13e4b85c8c251c2e44194b1b21f43c89519c27d9106b43c2d65f9ae09d1e44596613a6443087d35a1743c8d90ab1c49109d0970912e4bf19a254590b90b93346b95e2d252c893d441c7a8aa85a94f22c8f95727e56cbf12a2ae52db50619ae248970f5186978598ce0c3124790d931c698ac95e1f501)
(k 8 33 0xac96a6b87733230c591ea0a5a92164489470ee56c8f9ea41cba97125e2547919a2ac033a925fcd09662742cd5923e19ab89ea51c328bb2026c823e4e9662ec268ab34212448a421b2b481ecbb11e49c4b8f515629c890389b2224c714b14f2cc3c893176548a79125d4bb0f646c4b88b15656c5386b09a184388a49410e26c8478f230c5986694752c27ca5a0e5842a5710a95644193908393e22c3e8d328619a1043887d1161b27a95625c5484f8b21343c8a712f4e48783e9061126b8208cd0e2644449616d4494a48f552c23e654d90e45c4328f508a52cb32e43d48f8510c2282109592722cc2e87125409f364f50c241c2a96124a488a2a021ea2e448a420b33d42bc910790e22422797209eba85ca962364792717630c6b93a468bf)))
(br 144
(k 6 27 0xaf19a0b32aa1ae5a86b204d09b505a93a448d11ae29caa93b28660c478b315e49c4f8d1525250955a43d4cd0921ae2cc999522fc9ca825e48c90123e3145c85d)
(br 74
(k 6 24 0x80829c5984ca0e8096d2c22faa48bf2aa2446b8aa92311a5e45fa3620e3d4a4a5e0b33d4488d72762ecb091b27253d0136a554bc8a92b6bea8615e3347513a4cd4125a1743d519)
(br 46
(k 6 19 0x464668a2aca1e4559a11272fc1c88390a4e4244578c31a6534a297955449c38943172978ba8b51d46c89ca02ac8a68af28a364f51713349913952462925)
(br 76
(k 8 25 0x1a29291921e554a79331075c4125594a78379662d454927127364d093313ea087aa325f91f09128253caa8a097e808b591923e50c928928d129ea5a7231c57820492892a8631c5492d15ea08792d253c8f9b31554e4b5a5e2e45995e43c4b8c72025f4469390ea34c2d859a4e079232164c59012725387713e2ccc30af50415e2795625e6c88b12d29a5f4458ab0d65146c93b21e244839430c31d4a093952c2324e4809661d4278af0b2204a294135c3d44e4268d65c893843caf1663c9520f52463596a0f50b612c9d1ae13a488d32ba165464b51522b6378d907929a4649fa021524042ad3949c4b480a8a0f54b4838ca5fab208b53422cbf0fa34c498a39562325382c8aea6624cb491b25e3b81d08a29aa28c70da664429552ca2e2a085a9022e4cd)
(k 7 20 0xd9335410c32ac63841ccd2ec334b310a13e928a91722742862aaac91b524b512e53c689767aa92292928a1aaa53c4bd070d248852d2556c3348913b2a429c9d14351d412045947a8f24cc4048c92513a9c86889d4b48f8bf)))))))))
(br 119
(br 105
(br 102
(k 8 30 0x133504949212325545554d10d2ca5554526a13e62822c5d94a17694a8620e225230852e427cb31352c41769483aa86bb89c8b69351dc94a9612630c538499762e4598b124659caa907093434a5ab2139162254138b314e22cb58810360d4348a552c27d230b651ca9a9e1661a429cc517e54c24c298bf0bf30c4d94a17e1a4468811d4294bb172a484884a8772ec5993510a8d84d45d1021542c4c326ca68b611c2c84d09e194a38c514a13314c4d91614a4983e92e1361365d8c51861d4a391b126244772820b62ec529430de1cc3148b12e3389c9352e2484b48791d2524999192822343289318626c7b0bb28e4a84b9471c41dc3e9320bb2c48c89b2e44282049b0ca14c238730b12324f86f12a294b34ec1624d44d53b2fa4a44a56d2243888513b2643595904f9763e8b992a10a5389a8892e458caa9532962084a9291945ccb30a54651f)
(br 97
(k 8 23 0x278a589b2522743f86907628e45897893116102909765285d9565542c83c9221dc53c9293325e50c1dc58525246504a592f28a28e8c90d10d4cc90841a8628e88a7658813a4d9572861cc3f8912944597e0772c44d5110278e2528588915bc2ec6509112c2943d03f94a24c6709d1642449908d2142c5152e42143389917229e58833a464a451442a8e538888b155c888531dc398278f219c388174b11a4228631110ce4cc3897922c1dca703c8ee08316497a764c8b29352225549d1115242e52d16513a4983a90a28a94a7212926c26c850fa434468591225544c85b11619c5d8ab27c12620ca51d21c4aa8530f61625f9390da2ac53c3b85b1564f88890a1e41ac428559d22c42985b1265384f859274c5)
(br 76
(k 5 18 0x29a3a4ac972222228a71b21ac3c89d9625d48a92515627c3a89514129424483)
(br 148
(k 4 9 0x16663d710d92c44497929a1c45589b)
(br 58
(k 6 21 0x27cbb1060fa4b89b2943d95505d624a49390773a44683d93a09b24a47c8c96248845a8e14a4987487b2ac25c7498a08cab23a4a694a444468e214a39885)
(br 92
(k 7 27 0x2ac9b8ee3648886d16f554b283b91a1b2a7962156b182c88a4543287106722442823491274a38559260ab2c4a794e10a19c690b10934454d0ab0f42c48893629e1aca50b102347c3587312652c174bf2422423289ca9e2cc2c49d1360ca3483591f1c4484ac8339628c834a5a2764d490a222224d45f89313617438aaa29e4d5152ec0fa224a516629c3685d92e14aa388b0f6554a78e90f22144bc538ce2444b)
(k 8 28 0x27448c77254a495524a5f42c56516f534498650e20810fc7485d84bac2464bb0831e439a7612e3087f13624ccc89da923a44e8d228213a8c8e21165e427d0d23662822c5da764888c8b8a4a484a396353c13b534b10b1594ac9413642246c8629225252d29414512a2e9621ccaa8590fa2247491525a5243a4a4a3e134498770f62753508f88fa421628c94a3149c87b2aa8883a4aa94723e9d8951b21ec3b8c52ac42846474a6a174a69591354dc8d8a2a8629a229532925042552d24a6c8710792149089b294aa93909a1d227c5b18a444b30a79622144b8790e614c4497b1362aca70852664b4bf)))))))
(br 141
(br 107
(k 8 37 0x12a50c9093729e4ec3c8e930614c9997719a0ce0b69a93b594a195d1565244d87d152134aa8b290a2d41988d13a4ccad9161b239854a1a26a4a9150a594a9687914b53450521079444b3049d412ac998d20b71cd2f12554c16653457033504c99430962caa99830c64cc9088d0ea1a44c88f1fc2746691509b504888f625e2642654b14a4ccc18469d2334b90748969bb2a64554f35a6445489b09a598a7a4a2ac9092f11223434877222948a198a12a1375043b94b24a1ec4ea422ee949650634b452d5326626e364cd1114bc4cd3b12519a4848892d12a4bd970952c6a785295522a5942686b0c64d4ba8b325a1dc888ab1bcbb)
(k 8 26 0x8893b28624c26cb718a2d455426ca49668a85d0921563a96111a2c5272ba48c5952d141494525352425fc2ca598c52865545ca760b15bc3d8d131a60c3784f0d24444c89712d2e45a8bf5c45c47495b3065e44b87917e484978c5162528338b924c26d330b309b4d43b8691b266922132a692910d1525a4b69612b64cc5f95525e5345c8b193b4843652922a25e484948cd03994a23cb7122a48a089a0ee2669d8ab12e4a535052a6a282929612aa1569096d102454949260d6254d796f0448b758c1494b092134b899a55424c8112e282b692916353c588a98d24d8594a51729685895b2ca4545f929444bb))
(br 97
(br 93
(k 8 24 0x14b1749d274b10925eca585512626c9686b0fe25a4890634435c9d8e22ae5c858c5d2ac464494b1a961a4cc8b18ab22c968a69a256c948930f52748f08f13e24c528670b120c5309d116c38338710ba2b259d872ea5dcad85c95653c70ca5ac64452f04da966684cd6325a2ac4e92954c1ae56c4793a4bc358592521745c85891613a6889330e3347b02c45c9ea4e8908d2174584ab1112443f8650f5156478458d62225245c93561c4452f0ab344484932ea33543)
(br 147
(k 8 20 0x3c8b0922435472326ac13a2daca9d9850912fc6889b1190b143451cb194d0b64344d94b4455b09d2963f84649d4cc52d4f13514a22c4793a9d94a1d450ca72824889d8a62961743a98a53c1ecbf13628622cab08f136468d15242442cd3b54c51c4e4b092253ca2935147664ba87321a222b1a4608128e48c4d93a0ce5c9410732941c4418990ca23c8b1a24289d810456ca58ce8891627c5988f12f1941632ea41a761f455cb32f656c4594f16c524bf0bf25e428909351021f4b989f13223c979565a8a593b17e46452d491362923f8a5aae5d4cd02ac9d4ed2d)
(k 8 28 0xa2848a86464a484ea421329697913545494811cb1116b28bf2742c46904887522c9909964422d0d0b91742e57b0f50f52e4730ee12296816c9929c5345c90a9984e94b27c2661f4468e920e3d45c85f0ca1dc498851321e48b2942b63faa61391ea1dc434b12222768c916045a2a408b92724445055b17e4d4a78b1a0e9082c54349452d2f2ea5a899850d4b294292a588b2ea104b517e29c4d511252258339432223d46b0b909da66588a526c4ec2d4f52322fcab0a695b2964543597508549496835b0e296b18ac9d220e4f9a708ca66bd9161161ea8c8f22322667aa42434a794348c58c258f50f65b4948b114a61c4f85290656430e4b5712aa13a9d95b52c56547136ab80ee45a964a43888d0f614a4283313214a4d84f89b2521c44288d3d4238588b624c116588fa55c24422cb52fc22c244932cc5399a17256c488a51212d56f)))
(br 93
(br 157
(br 177
(k 8 23 0x65ca59932ce5fca185287341c4985892227c2942251f152274499552dc478d111f1714946c95928a4cca695525a4d4f514b1360ce4e8a90cc66ca5a5e11f5a4ac890a924e46c8a935cad88689692211a2c49d16a1624f8a91264bc5b15523e5c816d6f00e1cc5299f11607c2784707319ccd09792647c41ccd0d748413c3729659ca389792d594358479662c4a99434dc4dc5054323e4949a87a9590ee2245484f19b2945c937122588594a18b32c4c19970d65659f11f3444dc3399a3784f886aae54cb282a8432c42952f32e11a6888f96e162a0856c4f1535b4d71355bcab)
(k 8 19 0x2861361ed43485110934d45bd4d282242ad8968ba93aab8ab92d1ac4856713523e669650adaae50d2f1372ae2aebd9472c42543797519a11c6b92f1163384b84a88ca5e968ac96217466a6609f36660c16d6f08b3649985891923c4654d2ae504b30a54b48894752c2423062756f23e0ee4b424a6624c524911211a41ac71294162ba92d23e4ccf517526c26cd111f2aea190625e5648698d28635cbf95527247c274b10e21624a8cd2b62924e53309550553))
(k 8 21 0x3a97e20ca999b1575349bac617eb284856319c2942fc294b958c3a86e0a5135595636f44856d0458bf335410d94a43349b04594a2dc908754b44859904d4d9504485490711a2ac95322a4644d4b92ca5345f89092d4a45a9ea044a529092f29a0751c4a516e2049d1491ea47cb292f3322d49685049521a464a985510d4b4a48244834bc22ccd2942c69793a6b83642e4370d9334aa99b0b6b191f04593561c3399b23e4dca58413220d290833972224bc9292327a84a96e06f3d4c99670722943688112220c3a93a1ecb1))
(k 8 24 0x27424e4790d34e06910a93a86458730d65fc838a50a6314968939722dc244e92de14b276b591f244d39161fc4f90d16e14c8c9370b292526e58c8b2e69c96f2a656cbf84c85047330e594a69193d45f9291622320bcaaa589ea9382d99a0d94ec9394a2761fcd704893235c52a5a0d75242995b26e12a4dca0ac20573a43889911e488b2a3e282aa8489371b228a8f9622b23d4a292725228a6ba321191ea488f633e49cbf22d3307b1210b9a82234652aa4e4588cd0a62fc8b0530ca2fc5895b49c22d110489631ae48422ccd08b2d435c7f4ccb89ea17eab93b29ea189c85c8d926a4b4a084d1eaa5925244ad85326e69c8b2de54c4987f2fe27c6b0465272e247c4f96f2fe488b72acb30998b6a5a46458ab10a24c4f8130420bc2447308f12c4e85316b35c3d966152ab84597e2dc278751064d897)))))
(br 107
(br 79
(k 6 24 0x2f64b57337e54c5997735e59cc982b2fe4fc3c88f0762760e913b52c8f3648a91120217e9485aa4e2344ccc50bf2744995322c3f83f30c19a998a61562656b0cd26c3d8af)
(br 141
(br 97
(k 7 21 0x4b49089d2943a9071724a45d9712ca49c9a88d52453d2f0854340ea9a8da17e2e4d912125a5989293521a41c6ca7622a3c8a78558c288d1222524d4999531dcb09010772aca528e23cd920e1b25f92d14f29c4d9d20a52fd11)
(br 89
(k 8 26 0x1110cd294d9152152364bf0b22e4594968f212d2fc99099102c88a08ab0c5a4a0e47b2c25e436852a5a5c4bba962825942fd3550c14a5497d2e20cc2e87926a9085c8bf132484bba66066a4aa08791491b25f94b54c4d42693329e1e43089d21a2548d14b14a2649aa9a2968a8a097519a5dc8687716122a6444ca764850109b19a29c4c92d0ca49cb689d12a53c908bf15e948aa89d0850814948ab1e6cc435a115e5ac235350f2264104a9133594c286512a1022b9b2292429270e22ca5488695e654ba9691774dc505611295744a5211611b5434a49a51325d4aea762522766c9372960e4ae9491492fd250d90995949da6a5284ed6508d454c097920254c908851352926c92208d4ec5284e90a364579724b4e9)
(br 93
(k 8 25 0x24229a762549b9293266ec198a1b3e14a14aa189b172244af14315e3186691a2524853312124a968ba943364235910999651b2a08af21e51d831431555dd351211ac294bf02956d4845593b2ea1dd110a0adaa589da5e10d0d2282408de364c888d2224ec4a92f26e52d4f09aa6e11ca791120251c5285489b8692945a90118c4dc4d99a4eca6857a5219a4dc6f0669564dd250ab1975fd5320e0af2769b8ab0952a42bcd90cea18c7852477202398d952c0ee2ac5c937136668668d264441d292224b5870a914a0664787b2fd63)
(br 77
(k 7 16 0x4c91611a09e979291d24845fa6617e17e999111fc4d49114329c5c4ab15e081274458b2932254484a90952fc888911cc528851324bc748730de4ec9a95225222caf11a25e4091114c29c5b85f8ba3344689110a2649d9111b44d454857a2216e528731d223463)
(k 8 23 0x19a234baae665cd19854344cc532860ee80883a52224b084aa96149302838b910a5849da421ac2669493524e5f82348b1222a42186912a16c5f88110a4544e92125a1d4225293a41dc49d65494129234631322fc1325f45d0de15e748a64bca59211212045b8b0a66a98a990704315e90831ae60a6504892664344849493519a18c2bd0d24a29c4793310210ce904c95e2a45a89111a10c908d61522bc6c89126a4a8319250d641c2990d16c58c448534bca58bf2944ccaa8af2c2266b68bf24e4ed110af4348aa6a604b69290ba95e838852a652c9092d0af1bc9983b9020ee58c869722da2d5110579328088096e2c65f897901296504a191149c2b63b92d27e58449d5349473)))))
(br 97
(br 161
(k 8 25 0x2143d433a9658c338b3294468b908e14a5593b24e6c880929111244b5091166a595b0e618c298590e249cd908e214408fe03f8b922ce91f42948f0748b30f63d49f92952ca388f1065ec9d9211024984c83995697822d1922a4e4929350f62e45aa1e0d919ca705c88f2221c5212ec4d8948a5314135244b318a368b9849a421e483845a762ec1e4929470fe136908930b223c5c8d91323488384f1b41283c86608320420d212f2584a49710a61ec338591261b40a43c966094198bb11e7a93a09a9b22b24d4f504e1f48b28e15426a1a49910a51c9d11e244a48731261e45c8554f54443189b18a294bf)
(k 8 32 0x1194fca78f525a184a5222264b99bb10a2d4484332ce27e27847ade37605287162c991732ac22d7b2920d61585297253cb793f11a47a961632ad2f08e11652c5c9930f60e52708b1d22c84192612f2950f10f1e414b2648888d14add87727e4841f8533265984581064894a4b46c8594bc1f9071211ec498b624e22cc50b3172368174bb26c25e5294125a4e48a85da421064c89317221e5994726a22c4793a041ca5232454939b251c9685290a7489697611e9086c87726456cb504f176364f508b1d2484978711323c88398a102265551872e616caa8c524c3d46d13629c1c420c5a8c52762ec2f87d13620e458851264083307e23c9d0a516a2744d8e943413abd8230ee364628391720e68895b0b652c4983f25e49c318a51365f82944d8bb204538bf0da8788797f2322345c8b537626cc990d17e59a662921e42745aa322fc7489b1764347f))
(br 93
(br 153
(k 8 24 0x10d16a093254468b323214c668598e241c1c48111e458668932b25b8c393612a20e6c95219a5c92f33e19d2111e1744693b2ce4bc4a89789b4346a419c52a3e2cc488a913623c2e8cd1dc59d6104a5c333652a0e107255471472b228e558b33d4234cd84492a61c3f023a0e434a988f1ea4dc07ccd3364bcd915d1165c89d90723e244aa96111e2765a88a9722cc4d8f51556301a4a53d46693723ea58444951222d45c8a52fc1c45b85588930e1bc9b89b2ca16a2541d20413d0f11651c2548c91f2725349a9212c29d8294713d40b2ac8ea25219815d9f0ea5f85c8f52322a89a91f0664688f27414a2fc9a8570ea2e9410ce2dc29433a5e25e5c92116626c4e894b6a4452d)
(k 8 27 0x26a16c378ab0ba23c2482823b90643cb51591944d94d166409470a090626c4989d6243348d0cd4e48c84bcb511a334891193642345995e0820da4bc8d2a40ce598951ac5949a9724b4033902279062a4458ae92613a334b304f1242023392a4b44bcd915917419abba6a2da1744bd6347c1dc20c8125a22c59aca2caa38b184196643ca987126e12c5486f1561dc4d8d61021ac194772a6364b72941dc3596f0772a408a279414845048b07b43c4783312614a2e86d26a0f6599871011021263b86d13611a5990f334530978485632de464b520c19c930f561c224529721066c8a09194b453c1c4f54545bd0f14111f4bc530572cd11))
(k 8 24 0x9519a2940e6409d2286939290f52640a24597e4b43d48884c8e902e83a6c8830a61d25585515226cb09411431062643cae6458bf8ee16c5948ca4e0748ce45a760a53642a95b276a983f15c10216c5c8ba1c4318e91fc504b28e91454a4869390de6c86c9352e4364a924e254a09161ea2741f8e61b214a464e93065f4295670aa5047a83f54c2545289d23e2143b8f5204264b5094916464938b93343347f11527626eb28830ce8885ac2a4e923e5291119a3d45a8b605aa862a48b15d16cbf11412c4e48b29a4a4ad9352222550f0770ba26ce9296124b387116c669270762aca182ac27e2d9370fe1dcb72867491628a398409150fe4289b90d2322a91f0993d422c910930a66d4a18412ce334388990ba274428f50ac2762d87719a1fc3f0a92548d)))))
(br 135
(br 97
(br 161
(br 95
(k 6 23 0x1590754d45d0d21c46688516a5242924e87b19a6044ba224542649b1351d426c4e87118ccd86d3d44456d0995144353911149c9789aa4a10a5285c9692f2444a4a362b23d4d1)
(k 8 36 0x58852a0224e4cc9fa3224c298a726c338bb2f21c431c9910a2026c85293a1b42c4b915e2d413a8c98a09b4d4d110114e9c813ca513229c174b10d62d45d8af434174358bb162344c187d1724e4a297928e928134911bf2460f4f50e209d8b29a444bd96d2664e4939450d94ec2966ca0205e664388a39ea8c82794522a5657f04c85d2c4972ce4584589624c2644ba5e0f22647b0a616208b2c49726c0f68c9392c255ca486509614c9d89b0e20790c44b89b14a9789310a4e86c97b29c3d4af1611ea524329190aa274978590c614c5c87b2ec4046d027441364594932922bc42a1a0d62d4c714b1724bcd120c10a528a7065136638b515e464cd14d0d9464538b513a13446852d0124c9990d09349469d6710a26a1fc4d49988b274428c728a45431d2516a7a8464792222149993614a1628094d2224d42945526666880a3605f404929111ea29ca998322a344179672bcb3))
(k 6 21 0x3d89da325141eccd08e64c9dae6232d39012de54c8a94527e7a89b17e598316435330fcac8530cd2029d92908b4657f12355c4652f1675ec29646459a66434ba8af0d6404ab85329c5d886a362e658d25))
(br 93
(k 7 22 0x13512a7a916334388668772bc3d4869252ea0ee9988359c9b8bf0a514c174b91652743d57725e21a8d88d9232dc0e612d332525d43588315e3d84d9162cc888d12d22e5432924cc50c9d2321c42224e87b4bca58cd0cd15b1362c48894722a26a2eb2e344af04a93a2389193313a14c3d84da323b89996e1a28d859854d0d2944594b16251c50d1523619a2c42bcbaa861cc5ba6a16626d1104a8b119abab46296335834dd3b)
(br 153
(k 7 31 0xcd26a44459416ccd03c91a2145a8954ec17e52a2232648893a862768a95513b264232b2a8a29a444b926a09da9a334a517e868791fc3b8a73325e46c8451724645a93f0792962e88b12a14b5257714a2fc534990a5aca3389aa8a2928a84caaa59c2fd7f14d54cf514b1352449d95b272464296ac9b22dc19d0d25213a535111454dcb11592ce232a593e0cd4349491146cb3052ac246d23)
(k 8 36 0x1722ca9d814ca55cccd2c22543e8d12b22444d8528b199a244ac98716350c4a91a44452c4a9ea1712c23991112a5884685b49c2c4ab87aa965fc8311b1bc11b4353b1363b8a596329a44494959202b3846a6e1364ecc723224e44452cf52ee4dc7f12509499a8d9672225782c44048d5ccb38b09ea54c5791122a1629291b2324a49b9161ea564889432e4b31292921712b274979332644bb9012da54c489832d2574b39111ea52c9b8cd12a4fcaa949046a9255cb38b12b24fd292cc8cab61261264689a9111d24e49492548c8c8f529c2869d95b1d22b86913b27c56c9da5e15207326cb30cd2bc2bc7713b2e4c18949d22769788694e22c7b0b312a5f85c4ada1a49545))))
(br 105
(br 102
(k 7 17 0x1631655644094914b4d49489aa363b82ac7310a2245f8a594e2bc94a3e26a23e5c89497e23e2c4a717626c2e5490fe4589c9350b12ed0d0214a70349125b91646c55844aae1168687117e2bc4d94a15e558bb16e1ac6928e48c1a5890691143b826c5da521dca58752341148514708d28e57a6a46c2ec7b0912ea5148095554c951390ea27229ca52ea314aa8a3962102ac8aba8a2968c88da6a2bd4d)
(br 97
(k 7 25 0xc51065ca8643462ce9242529530b9264264bf0e23144d916116a48294339d21ac868c525e2fc4890a1623d8529261625385649690255859022cb128e99879252234ab9431023645395309b314499491b41211324089b29d1b15e2822c6588928752922149b0913144985889929e458564672ac136588ab2ec770408f61c4458bf27426c5593512f294c7)
(k 8 32 0x5142ac488830ce25e50c50cbb25a47cb994718f2ac951432a63a84da42588358f60b72544f0991640919761c4809471260ec2597d2824a87b514d914f31c20c1cc48c3649192a4946c96206e4a84b28207e91833a5a1f48b083434239760fe4c83111f1e41fc9118f2ac3885acb795728e2449a96212c4c9431565389693616c22c9310a1632ec9b85da7251cb395e12622c558532a61744d98a2921768f97ea28a598e1d4a50bb0f62c49d09105f84b20c20ca71452441a49329e28a3391626e5784c89122a18a50c1e90d06a1a48a9624d81454e48d0e22bc6713251c4292f2ac07222c2ac5d2c43892f17e5d89c84191a63823e5943cab23a44c9164949a9372ae1d12c43ca8e1062eca393553c428459261628689c8bb2421e5230bb26c2dd531564bca52e414a5b4378331721ec4d8912ee174ae953376282404b11755c45d955132454295371715949295e3165b90d0da6444854d2962051b)))
(br 97
(br 141
(k 6 19 0xbb2424b462a525e49a8751224ec4d591172364baa4614a2463e8b62520814ed4913a2c4bc96917255840b0612922c2c491129214a08489472bce91211014a44a54916328e99858a765548a9351e416a458b12fc234d1)
(br 153
(k 8 23 0x588488b1906408b910a23c29cd117e2aa3c809e2d922554770499025a85ed7327c26a588771ea2140bf074389b22765c9324a4258811260b12f64ec258990ca51c3c8913166c89f2942c4c508117e51c9c88512627c9185f8d25249d91927413c294830be24c4e86716c11e5f848906558948a52922049d9352d4162418a49224e44f8ab4848b09909d2c44285b096204528e926c58c55c5287d2c60ce1dd872ac909630da0cc8d12260cb10b11ec4e8930a512d2ac0ce408b92741a41f1b20cd2f09091e2445290d126918908b60ab11e244b111c484d103b27c2c44652313e24c4e85b08e2949b07a9432aa5956328a4646c9871c4bb09b11e11623d870f61362d8c505f06e5582e8a52fc1ea45a6a29ccd)
(br 95
(k 0 0 0x0)
(br 145
(k 7 19 0x6c8c713224c9684ec7d2945a8830ee344628b913a1221eaa19352722152112d2b623c5c92129c4045655b24226a4589d10d2ac5d81d442869564d118a578ac85d93e22c63a8219a3648c94114e27496850cbb4848108b58c4592222c8f1414ec59d350da1eaa184f1292044ed190773641dd0d10d0ce57976023c8b174911642981c93229cb1065135334e9)
(k 8 25 0xf504294a17c8a94521a1748c89313a3145393519a5cc978992bc16a5583c93622c538831a22c65c98e0ab20c33135083234334992ce3a44d8a555c04590623c2989b5ecbb25e0cc239572e65885d8b126a1cc7a8a708f1ea5587910a5cc8117b2c617b20c978ee5584f01607c4d84888e24c1025893a1064bca50665d89f18713256cb199a2c66885582ad654bcc70af0af4bcb694913231d1511525a176b19162b612f1a2b195eb98978c712f58cab97318a2d86394722a4d4c386bc83162ab8cd1163144789b17211c7915705289f122579063149688f1362e458c8b2321b4409d29d96f)))))
(br 93
(br 145
(br 102
(k 7 25 0x8f27c348d6494ae93926a11e48a764a4259a3172156a18630760d60d64f8ab1123984f94a1fc2b2d194353c23c6c92a1631ac4a96e06b0764f8951222384d4ac8953d45288d1722049b2361362541142c8b921a2e8672bc12aac91924243471)
(br 92
(k 5 17 0x23c559450fe11a448692865b44884e88f1f422cb18492941cc630671b44f83088b26cb108d19427c71)
(br 71
(k 5 22 0x9d12a4853b28e50ca79895644d9621849a8589221b41f95d3d49c8932321c4408589523444a4b5)
(br 122
(k 8 25 0x50c2e87509214a388d930a5c4b099130613e485590d90b2ba95d24a5142253529a13aa5856c4a9125d4b594f24a4dc9d9712c2574a291f29a4d4ac96e62422d6512215b224234d90420ac2489113a20226a4493b1b24a8358ab11c2e26caf20731ad2106712a348948692b2364288471641cc114ab68c11c27d4f0ec12a252b6a3e1b23b8610b22444e84ab3a4181f5290b21a82543188326e1fcb799928a359791b211c2547713a5b8a086106a4cc3e957276534a293526c4a4338d950cb101cd414a4a69432d4364d1)
(k 8 26 0x1f41750d09f058480a8218c8f8ce4a84f91250c19d6507323653c3f90d0ba5b89d12a2b9069d9410ea184408130fe13e1186313a2dc2a48908b112b284a892588968a18d24d8a09265288f979126204a19220d614a58a6a09d93519cbc90d23253c4edab3320ceba819cb14941b2a093529a2484a96e2764d86caca5291b1a22744891a1872c658a5211f2a420c8d13604914534a53ca092a5ec5488b3062de5b91b114489372b226c5040e6b38d61292824a9060ba4d8a2af22ce60d591392456306726e53c3b93e0a52dc41b625884189b1124e8d12bc47c5045492913e22c952ca20c6c84d93a3445a8e212a50d21)))))
(br 167
(k 5 10 0x2825c4a69432964aa5a4bd8329a46c669374ec9485b)
(br 141
(k 5 14 0x73ccd22a2929aa864a43b84ecab4cc4dc33067d631cd4b11524a5c855a421563183497e4b41ec93)
(br 157
(k 8 30 0x2ea28a5c89d23412a2749c96512263d6318e55c99a8211a4d8b508688f5048114315e2d43b88916e60c4d93706616c4f94b2c666852d1f08e56cc590d15e66c0ce3648104509e448448ba2445c9060e655937046a6a4bca0a8612558ca199a0ae1cc1dc3390627c20c9b1c4174504952b2364969472ae52c930831391c49d294364a59b50866243588109ca3e564a085325e4b499ac651c1ccb71331b260c298572942947d0725548694326a338464448d92944f0954543d4910528ce5c8488691ec2746d08926c61cb70f523c8305314a0e65b54b25e3343701f891282274950ee50c3387b2bc1644a8af2820544f8a58e626c4cd3515214c330a5a6664ca183715ecd8282e792d1416dc6dd2f58c9aa6e04d8af10d1dc3648170c2e4571ea4198b13550d5702e91f11e27440a860d27a9190722a4a58b92acb1)
(k 7 17 0x86a8a4594b3345b8a912a45429458d592964d51f15608b0cec38966642ee4592117e2c666947282a48b18bf55c0a54bc5f8812b22ac5ba8a498459360ab20427cd911e0cc3d8b712226cda9550ea968968a515914a19d2905d33422d211152ac0aa2e93625a258acaaa17f15535165096a38b1aba7a82c4a387514a7a88f0f512cda92f16e2049d)))))
(k 8 26 0x2e23340913d4b12b21333d419c8f3344b52114e09d25a54d333a48b13625aab85b2de09aa8a4f95b28651ca086315222c5147a95b2541ad21099664132a39452eab6847cb12de56c4896518a5c82f8388ce6695e1ea4849a9410f52945496f40413e4a9012964844d87512620cba92d1654ecc70af0f22bc5b88f2c50125a2145f8b51b216c404990b13342644b2920a1956669414a4292668ce0b126c8d1654d42bc9306720248ca994125210c2da8e04d839aaa9d9433325e4339623446287b11e29c6c94919a2fc498b524454c8692526a234101594399569d97712253c5f8b1294096ae2459222a4529721651b02c4b931a3a44ccf517e4bc6699b2fe1169c86acaf27c2bd01066246498579060f567d4311b13e4d88d89f1cc1f4a188325a5047498e5597729e5547f))))))))
(br 136
(br 119
(br 129
(br 107
(k 7 15 0x14356c9393d13e2d52124e50c485411272cd3b2ca1323d890927106264b289f2321eca70470f64f427d3b30c4d4acad624e6c8358a19161865a89f2ba1ec3c93d2f66aca892d28c286448d917212a5a9510f65949e8c32325d8c4828c4b976a085d88e1462d87317216a4fd651732cc4f4570991ec146b287b3151b)
(br 97
(k 8 22 0xc510e1549a8532764e8c727a9189d1464d43d96b2ae5242952117e27a4ed2f0a3916124cd86b0a6194be93b2c29389d9663385390226a2722746709648c529620a527e4ec2aa8e8c8ab16a1472424596d2ba5f4485550ee52ca08a4a762ca59d2f0b916a9e8b089e9721e4b885d26a4852d1350c54f4b158c4e8851464bc5594f1624eca08b51954849385d0f25f5230991622d4490b124e8c83154f2c6464a52442a2979272762e69e8b30a612255cc39511ac2445f8a310a5a4aa935282b089796b0b6a481dc6b16622c4e8bf0a6908a793b4b429c5f95627a296b2a322ae49c359192949f0ab12f294588472420fa5a85718e464bb)
(k 8 26 0x29222d6b32e5044e443a8e22cb51c64b4a085a9672c2b28b6ab628eba88526a5545544292f16a4d44f90d2fc16a2ac9152411660cb51cc594ad8b12cc1949a96128e464254b13642d4c70bf2d6484c50b516256c2ac1a45596a27cb593b51c2d5191c62cc6c89718e2fca549c5aca097613e08b51cad9630a5624b385a9669391b0972ec2cd710b528e978b195b122b28519475544e49797e31c2c45293b2e255458d652ee4bc3d8b52961f4c553c65c2d54929eae93d02a8a518a434aa88509126429d394bc2c48b0c516a1f4428b114a9189ca6a2729685aa362462469e92d236b684fa322b65e48d98312151c9792327612e51d6b14927c22cb50a4922294ab04fa1ad18b3a329384ed2125e46c50c7d18e5b496976116272ad94b2762b6bb8ad97e13eb8859a3213ea38a194738c5d848a362ee2461ecb10ba2152105d8fa10a4884ba6a194628b524651d2f53cb9)))
(br 141
(br 107
(k 8 27 0x2ac6b12a2656323221c4bc8f9465a93b3025b4a18318892422ed3713716e198199560ca388870612542dcd92520454dc5587f0e24c8791225182112e06325e5d8d22424785d8ee29ca50359212764dcbb94f122265630f221c4f5432e4084909772521e48c99127a2e4b305a9322944a5210ab4bc570bb0b728c2e88110a6bcc88211374bc9086f0f21a45385b15625c3993d1224d85b84a9752cc7b025e60c0c5212d65285112e16ca30e6448a496a0f6408a712216429d290d22e4c5)
(k 7 27 0x1350a2594b189322a1944d9721364eca18d31b224c5d0b123c428ab14f2cc53c470599622b85d92a3144ecb504a8b309e1dd3b2ca1d42ec8b10a23ca505a9632e44a89d9664c8b78a550413b2ec3b92f1c6264919631265c84c9a6176a08a18ea0bec39a71163382c49d8c52824885c9661f44d8b521c5185d94114a5b84d94e14614e294554b1244525830979225f8588752324a44a93208925e1fc4b8bf244b51352e527))
(br 107
(k 6 26 0x2ac58ca8a5e418b725a214448870f22e46c87b09750c6289f24e9d8a712f2642ac7304c95651855d3b1464fc930bb26c27e9d9660feb7937)
(br 145
(br 163
(k 8 20 0x2c628c6382c54f14e2ac4ca824bcac89513e4e43496a1627a858a32053a864588538c534c714f21c31cb929693886a7e24c12252c258ce2724e8a315622a5887518a27ca09a621a27c5894f4ec314652ce1fc538e32b62ce6998b244b78558b558c4f864d3d16d5654b08f1a69d83b8b12967a82d88b20ca7893a1a1066389d8a19a62d44f92712756c4ed3d25e126518574a50855954b14b45434c0d6478d322cb09a72b650c3e89329e27cf514b1ea59ca719cc3)
(k 8 24 0x4a8938f52d46c8890ee24c4d822cc314f16510eb29722543c8d94f57115b4ec58d891632b6979270d950419c22d5b1a623cb106947c4f497a324887aa6e2dc30cc70d31d434c5c8b718e49cab13d0c30c353d4b14b49c1a63392721a47ca89930ee53d3b1514dc9f18718a03eaf2488a5a4e534a892d2b2364162a797d23e364ac92d56c564c308915b294c558c47cb715624e53c8c8a510e4344a8b726c61c538b10ea698c728c29a56c852962243e95907d2c4265370c32d450c950e347c3a91909526c5b55d1745984593a2d44892f069ab29f84716d2de2b837ab627c5e5631362ac27ca72ba23e3b84fd1949c2d5370ea1465b9ea16a3153b0f51431eace97950539))
(br 147
(br 79
(k 1 0 0x149)
(k 8 29 0x2e46293a1f44285d02328c3d84915629c4c83121a5342289cb265f8a515b58c116c2999252a78558a608322c650b495b584a782e56b2f64b45584f14e28c5297e5cc97a8e272b3852cb121c5b2644a8810de69c3a94316223c9d50c5c94925a58c164c3112286488570bf29c9b91613514e5887b20c26458af609d30c3587b1062544590a08f29c7307326c30cab0c32941325c94f1fc2c4a38554b128e3a95b13526c2425886522a4b44a8852445594605928c244b117262828c5598a0ce132254a389b912459620b122cbf0fea0851947165053a92484c297e23c4d8aa9864d462ab629e5e4bbaf6186558244b15053938c4a48a8c787309122cc68a597258c2543d14f28c198ab09671848861b1e29c5589d3142ac3fad60ab274830c32942fc9c96a04d505832cc09aae64e94b252504c31212d42b661aaa5244a8ab0a39869c89b0ea9d8d904c9862e42c8a531c2445e47528253cc186710629497))
(br 151
(k 8 25 0x1221ec4dc538492447a8d631c2c6179464c352c58d6751c296ac87610ebb8b1a7209c9ea5c85f1ec24c9d1592ac3a85593e6987ab160fe5a85b0639865d89715d2e64f45a93716e2821121265c8912d45dcc32861866385aa322824a97614a4849c95734a3149695525c2945a9322e69f85c8c33d53b03e9a62ec1f49b94a3d4244b90fe274264a726c29628659c62af64a53b27251c3f9872c621c488f513229cada9e14314a618b3a8e25c638ab29e16c5d8b716a26ca30991622425185c9561724e8368e62143085ca762b229c7a88529e52c9b12a2dc528a593b0d6184478a312a3d44d88328263821ca18a314a6989d13e2aca797e0ad9a65c8fe3141323394330ce3)
(k 7 19 0x13d12e56c949510ea2545b8a526e12e5a8a585b8c996252cb38e31669d8aaa862d55d17728eb584f49b8bb26a27c629a65ac34ca555c0f54e4a49210d34f49a89f2e42e4ab18a2ec5ab0e17252c5593b10631452a7e0732ca528c516a6382e43dab2438b193718e2ec5a95b28c594294429772e4a7)))))))
(br 113
(br 129
(br 134
(k 7 21 0xb153c668ea214c289914f4d4504a518a19a418a09565742ad2f26629eb58cb18ea38ac98918a66c999712ee2cca092f4ec9986f12621c2a8610a21c44c90625e3a9770c5266274438671a4ac82bc836142bc5912f1f43d9414e410e938b328222d550a7a5e1166689923232c9f)
(k 8 27 0x4886d1565c93223c518cb18e20c599410ea4844bcb112a31437834d1b2f65246595b1164844195e52c9a85ca7625e99897a7215e24e4b49992f1022543a8579960ea9a83a96b31463a8e17b28e4b4b6a4e53d390993369d866866a6aa0851c950f2564224c50972e42d2a3a6a2da9d9620bf334274a38c51626149989905f98a9ca4e2725c8bc9392669e8314b125e9683154755c314aaa362aa46c6292d5c4314a4a7648a8624e4e49d99d25a2fc628938aba924eca08991024893517252832cad98b296574a893d26a57cc7a862b2b5a1e2ca2862869c883053adaa39b13466549684ca9a5d5271474ec51d6b2ba8c84bc35a7a23c2653b33a09d4ccc51665543e82452f32e5dc909492bc29ca519643c9f))
(br 135
(k 8 29 0x52d1912e27c5189aa3e5dc4c8f214a4e5590994541b4852521723352304bd430a548c8f88b31d7123656c132ae827c669729a84bd432941ea529661863495b58c1acaa88b1664a8669020a731c890891f42e533135286938599352d64a4ae86199a5548f84285d08a294ad91b19a25cb918749c10a5caf212a2e53315512a4cc7a8a323e2cc6593e2ca29c6185d0ce1ec658892054906114a48852cc30793d4a387713e5644588712728cca9792461a4b592f274334ba8c315113a5989a91656c8d8691122e4bf021cbb8a52be28cb3524c518912a4e48d92918649cb1)
(br 141
(k 7 23 0x51c52527095334628c32ba1621411d460c4d5752c4334bf0bca4ed68770b14ec60cb70b130c48c93a5ea384c9362cd0d2764d49b91f292694c28c52cac19ad25e5d4b894b17e2dca783d16630ca50c32e409153caf19a2045b8b90512cc1162b625cb92fe3354f2ae5a4978811354a49d8b321a588598b95c521)
(br 72
(k 6 25 0x22c27447ca3a3e9394d25a4f4ab88f9661b49b8771025884e5334ec5554911f1626685894e1ea53d4105791f3d49f48415b07a174b10de5dc3886522a215212e449cc30d324e50d2f08b2943e899)
(br 164
(k 5 13 0xa78672ba32c59ac64584f97f4cc979431770b353c3595d1965aca5a7219a308de86f4ec49d55)
(br 143
(k 8 19 0x4dca393d1331a66689d2ae1564ec3149da722769a83eaaa8689caf232ca787b1631a61dc4e95526e2cc8b13b15e32c8c82653b0b6294458bf0ae4bd350f648c8714f0c4ac69a95922a464948b31635e49da4e52c2642544c8a52bcc712f1565943d8b107b2cc4cc3d8af1322d62ac4988b58cac92327c27a99b5266cc684f89d5543eac65e4cd97527634c3098716e1bc918bf24ea384cae252cf507113a2ac5884e966a592f28649caa93b22a4d45747b1622ac5f86b14a4c84f8fa13e9986f2e54b26a334698b710228c3a84e53314b0f6a788316e2ccf50a5ad6a385c8cd57452c2c5332542da589690f64bcb897513a224aa86f3141462cc3d97712e4590e0a6ab85c98e14f2862c48b2bc14722cc19626b4c497707b1bc55a4e32253c4f9372d224c438c715e50ca59474ed21)
(k 7 23 0x4f450c50cc72b618e8c8c75648c90d29e56c558b11964585793aa3843463a8eab8730fe09b31d2f04eca788b2bd475fc23cf504e9724a4ac9194cc19c578b9132116a788689e30c9797b12131ca18f5252505271792b20f52b29e8a5276a392f2d656c8c9334e42e46393b34c1645fc9f2cc4cc638acae651c1d55b0af32d37)))))))
(br 129
(br 134
(br 107
(k 8 23 0xbb186a7a76564a89752d632caa9632b64fc4ec61a3608b4cc5f99b19616a9face4d4ab8a78cd594544bc8992d21325c9192e6644ac9391ec3344853b27c4cc53ca893f26a1953b2aeaf8669650b962416a4597e2b64785c9b23265785f9460d6bd8518bf46c4846689513e28cb28f61352944a8b52724ecb31962ca2641c88d97b2fcc349c27c5a9391271a45f9330bf5944985198614a5c95114719a8c8a7314067292448ab97e165212725649f9651324d54115b15918a9d9411661acc896b23626aba8cb1864fc4385297e0a528c950a32ed2d)
(br 147
(k 8 30 0x5ed8714315e46c5392e12e16ac3946286d79232be2d6cd8978d628628666a32a38194ac88f12e1643e8a322c6694e0e43d8539210fa3697728655d4756c29c57b2e2c29d8adb1604594351c835cc5ac589662b6b383a84107a364e686732e55cc19bf36262c479952f259cab14d4cc15e1d54732c2c6a793e0ea2d650c3e93b3364189f166364ad855ae632d5507513e5f823c8d845ab614c55a8e196358adb1a6fcc99552fa4ecb38bf1666185c82949718a4d43e89d2c420caf0a728c10a5398617c28e538d612abb8b995b2cc254d91474bc156999552ae50ca797b12a5acbf0a510650cd495517e3a81acbf27c2d4a695f2da294359592aa2cc5f9673164ec870bf32d39)
(k 8 30 0x9f1555cca198529a2bca88b327256cb19470b9ab23b8668ca4d4b088923218556d230a70ee8d86c91b2ca4d4ad8b32ee2ed8b1235b4999810b0a8e20cc189f32a544b58c32666a43b93f4ec5dc5d94a534a89850b34cc4c87b16a588a32e227cba8bb98937e2ee969694842424f99a25ab29411394fc295350a3a762ecb087318e2cc348a32e2594a69412ce62cb593f48c50c919472b64d4a716716b48d6305d8a350ca497f13e4e43b84b89913e29c5192323c398a527660cc58d94bc1ec5991926a5949795f2b629c9189f0a71dcaf1212ca14e334a50bb5d49f85da5e0d225caf46c0b92ed2f27e59c9d9511462546c8a6966aa85c91b0c614e3348b16628cbf04e97611e3d8d191658c9f96b06d14e14e4088b08f1dc9fa362722d89797b5cc21c5aaaa30e2f851c528ce22cb39750ee2d42c96b18a9185d85327c27cbf119246c589c9872ccc353c48ccb)))
(br 158
(br 107
(k 7 24 0x8d8a893b14614662986276a1896a322763a85721c5f8790ba5541a8451462142f8755942d5671472caaf85a92a0b94849f1492761a541029d49484cd14727662cc888317e5ccaf96f29e27d35051a766c95912d4e42d432c8b2764d44a92d2829981a44b8af08a57c4fa5a204c584596a3646686299646c4a9354fc5650f)
(br 102
(k 8 26 0x66d672f25ac8dac652d4729262c4ca46978b9364588c529230ebc8752b22d65047b53c6555114757c1652449794759cad91b4fc164b09c12823654d14f55c2ccbb05ca9e66cae8c32822ec4aada2ea8c8599472c69d85a82ad632bab289518a2ec3788b29a2cc8ca8627e998918b31324cc4589194b29c3593e15d56cb689f2f230cbd8bb17b50ca48772324ec99a1e25e2aea797e15b1725849fac61d4a49a914353c6397f0ee6044f823d2f62c50c8317e4cc87a6a0b553d21)
(br 97
(k 8 31 0x2b654418a918629652d629c558b14fcae95b48c2eab25eca58a359c4f84e4c532c29d812661652b6918919962b6a3862a3228e5887b09f2ce99862a72a785c8b388518a51caea9e4e56d06293eba8524c54842444654f0d25244fd3908e25c6385f2665a8a7aaa2465d8acaae4d405f08f22d4f51c5993f26a55ca8a36176554489932c662cb586b1a627cb98c1956978978a793e13e4e51924246cbf0b3ac660cc98a326625cab9472aa1ec9a85a9964650f051c8f38a11eaa97f0872ec96a9e4d453d5721e1ad3b)
(k 8 26 0xc5090a5a57c919624ec5d9712925554f0b28c52aaa793a4d418d2f13b12332c9a92a29e63858b5a66c61c9f1320a7244b348cc5943296244ae820d4f15c8c8bb14f27ca48b288a46c29cc51652d4ab92126a2862fc4785a95654462853a9e2ec8da5e25e16a22d4f4ec53c9194326a4ed5b0c5019cc529c8b2c414e4f9392da1ec53d571564ec22cbb4cc4bd0f0a710e2c43d8bb18e55c8793514f4ecb32e429ca19652b6574af8b31324d4265992b24bd41))))
(br 147
(k 8 26 0x91314b680a44494a2e44189113eb28c716614a4380ce315674e4a38b917e27c638751142fc3105196560c9f8c513a59c8108f29cb68b91862648d89d16a228cb17e244b08752b24eca7962053b0a2646587513a2fc452b235ca7a5a0caa9a2bcb398a3323a959132524b68b213214e5894f2da35c6d0a39623643d89f2be274b494f32a2d4628752c25649508b0b11644a8a7a921b4cd0349222923a845132584a688132a1549f95b12abe82cc9d0a319a27c5a8c310e538bf1ae13a35ccb13930a51c528b5254274c28aa18a292b28c30a3294439470b12548b0388812925289532a2743a8f22923345889513257a1e1ae20575)
(k 8 22 0x87ab2528b531a3144a8b90c32baa39574cc62c87afa5fcba8a3a9a27e578bb23614a4eca19654b45453910f27623cba8b115e46c918cd25a32d6d04f8bb1334eca507d2d44e8af18a4fc32c9d96b2b65bc578bb2babe8204b68b10a5544cc986918a8aca1595945987d0ea2546297d15e4fc438cd52428e9ca9a28e4e46296b27e4ecbe8cb29a2bd4313b2a28d89f93b286674e29b52c2534ac89d98a5952d15130656c9d87b236624b29495d54f02eca553c2945d94d19a55d0f14e1165c899a761549f8af18527e9685193925a55c9f86905d2fc4098a0c5aca4585b10e51c4cc9fad6154a697b2ae5bc5793b2d44e46b0af1126587b13b3068d8c492d5d4d7))))
(br 99
(k 6 24 0x24e264aa93b09b3d4578bb0f5294a49811194e44ed352daa189da522ce9385999a619370ee2c68f84ecb52241765a92a071294379371122cca30919864a44a8b311647c4495516a5249b92726a538c5)
(br 145
(k 5 20 0x53432c0b132cc32ccbd89d28661973112314498cb0ae29ca391619a5b8954f44d9572d64ec9791b)
(br 161
(k 7 37 0x14aae8f51672ca21c4f49996d46c4eccb07b49c584ae9852aac794d2329e9b32e6634b49332f2544be8a52ca69c5f94b336524b695927259c539271193d4c31272764548c93929a264b39351969b8ac93b11926a61b065985711f5ac3492f)
(br 89
(k 8 28 0x27630c5b822d331ec35ccb15e16a274f51672e4455791372ce4a47aa7e13f276bbac22764c8bb2ea5a45c4949632ce4f5511295344ed5f11929c4649d8f52ce6255b1492ca2c5392ae5541221ea408cd4cc618b90cb29cafa4e1462ec6595b0d6624ba9692e61594cd510a75c4bc83313360c49d67252554ab95f0f68f8b38b3a322927a91f2f6066a924ed3356caf8bb0cd1ec4a5392aa55d5d0c31274cc1274ccac95f524d197f2ce5c4f532a574aa899a3e2ae5d899959176334b39832c69b8619622654b0ae8f65b4525332aa26ec483babe2668c8a7132276bb8b146c13e9d83399a306b29292ce2643e8bf14e276a59891962c42ecf509b4541029994b306534ab89949c2d49e8bf2ce454c192725252c4c8b12ca9b85f85c9ae59c9391530d35)
(k 6 21 0x3d426e9392a4e4c49493d45b8d908b2bc47ca71272d4528990af334127244cb5949783e91f46c5c85dd3310624c939572c61ecb58a52ce5542951f26e29cd74d429d190a313f59c439570d65549394b2526195b))))))))
(br 145
(br 119
(br 156
(br 143
(k 4 12 0xb19621724c9450b921cb6ab2818752524ec66931)
(br 131
(k 8 26 0x10e33429c669864696d0960b93342787913a28c438a31f43886b0713349e8870ee23c164b930c9293211e29d4b10607530c9b0b927c106518a72dc2e53b09f0751064e95626a7484e92a0b91463349d8559ea225352f2254928692440d93d44389526a27c558d32649389150419a0ce30c559433d49389112a1229a89d2645c87d2d42dcc5030c750c2a4e5a8830ad9869a83492a818b907516a2543b85f35663c9b97f28e5ecb1a661a60ce61a8a156274cc93512a1a4dd99b0275592a6819452c638d8b2f6b988710352c58c5c49a9869d8a293b33440c9e8a326a52c6ca4a26cb1)
(k 7 34 0xb69271a640c9f932544cc92f1d2274589451271ea6ca9a1b44a8288ccace2c97f35aac86708a2ac6b46d2965c4564f514d364b7862b0a05d16aac9791d25c89392a24ea289b19a9e8850aca06334a29264b430cb393f3825f4a28d312a9d83d499136674c587d2765b4488b712a5145a9a22ce335250b3986a08244b525a334264d11b2214d098935a5f46292528a9885a8b14dc27a58a424d4a1929)))
(br 163
(br 85
(k 7 23 0x27cc35753d10a2349116726236496a5e24ead88c8d925a2942d5313d4928e904f92f2d50d0a650c24a6194625e43440d311523a4ba92124a5fcad98b1b250d410b547c29d29052cac9167aa2a0fe30c9492d106186b789f41c13a5388f1122549d9a61864548198a2c64fcb705a921244a69720ea1dc6294b242204748a923e4f468915112464949451434ecc7)
(br 69
(br 129
(k 7 24 0x6e13c62a0e29c9388708f52c1582944882b13a61afe2a430c9314f0d21f89390764c29c2c52714a17c43946162298478995e55923cb990d29e47c2983b0c31dc3e96269c688529462ba4ec8909eab649ca71b22a4498ce1ea30ca294f13a2a4938770b1434428712622646891a09928a214538ce2fe5287910e27aba8b397f2341623390711ed3847ac264cb9033a7629c8313b10e0ce4cc52cc318a2d45387910649c5191e5cc9f)
(k 8 32 0x1652525ec1f5190cd1865d4a694330e4ccc19671622e50d16753c464a28c71a62a4a09431726c93f0c31dc41d4b10d18696861a422522b24a5452e24fc5ca3e16530d1511f21a988b2a4e16216a4c8d313a4dc3c91e2444f945464a78b927a5ecbc93112a484d38932b621c29813cd316a52d0728629c8f92716e7a80619ea9f89d31e604ba89f282bfb1664c1f9332b634cbd8c714e14c429432424b452c8709341c988c5a9e1933d496a4e7184642c5072f61c43c84f1a2484a59861dc438434c31a22542798129e4f4ba97b24221c83afe27ec998315920e58ca293d262254908f52ba2246c9224b40ce6190d2e4629270c331c4983f0a624ea191f1522dd3b))
(br 157
(k 6 23 0x25a186106b397268ca892d0fa3446b2b653c498338479623644ca1a64c1948d14f1229898309313c54a0650c6284194308340cc70619620a6529a618e948b7)
(k 8 33 0x6b28c49c34c5047a94519c869073350309649cc310247c2348529c28cd911908540cb290d36662c2592723e28ca50a31c413140cc31dc29d2d05b224244d112a29a2c49d0932d42c4a904894a2c48f98a14d34c86827a6193249c52a065c82626191924e14c3189513a2a45a8668910fa5189318a2625285885618625a060c319c96a1a41c8f84b46b2822d4b2ace2ced98b2b164783392707612cb39b30ea62cc382b15253c519071fc2e41d4a292123e4645c99a638b716311930c749892fa544909590d10a512a2a45ca325853114d2e25946285f2a2294119193262dc770a5214186988a950440c3b24a03598a2dc5a8b958d0731609f172259b22b262d1f22a14a19a214a08d11122e44a92513a13a2d8ce244b1847a7a47c8a8b52b60ec3190716e7a833881083ac62749f96231c5b8c52661fc4bd8b1861333d51520c93a9606b19a47d4b20e49ca797325a24d2909d21a34c9691f20e24ce3))))
(br 79
(br 184
(k 8 30 0x8f0d923e2cc9092d0d6264a700ceb5ade47d87316464b9843ada51461d4f2f6818818b61cc34c7f08b28c1b26689b59c55819d631a62749694f11f22cf50671a63b8458f518a2d45c96b23253c8b10e1acaf9632a6494a08d918559419c7314f1fc22c9a94128c11e58906116cd92f1792969e8a5af6818519034b40ce1fd8b24c52c3b085296718618a316c3d407cc32ac2149b41c4cc0671f419c8f18a20d0341c544e312626c598459561262185b08e162698a590721c4f57b08f5bc40d9323e1dc1ba7618634d15)
(k 8 24 0x9d8b393b4cc9697b10624cb786b11f52c29c9d9362cc5585356f40c29c4c48691927653d6f0fecb85bca70ce3b88c8d328c1621163fa0661c3593b13325a7183f9561164d853986266a08ac9ea5ed070a59c640cb99532de2cc398539361dc558a32761b8528cd1ea2823d4b0a4e26e62d330a33161a43994b0b629c5490d18a2d45ca0e4c428d210ee17b28d2d051916498b7a761164d89d8cd14e4c47a89916730c22c67296698c389687aa822d45c89eab224d0713d47c20e3588e06b61c2990e0f2294a72da23c588ce4946c8893260ac5a8a95bc22c3716f18b1661cc41a9621c9794d23e2d827aa096f2a61f46298f29a4356b29e66cb987349c07d7b0f510d32e9382f2ac5fc838ee282264d78772ba4949895f2a29da06b189691518629d29))
(br 148
(k 0 0 0x0)
(br 177
(br 65
(k 8 29 0x4543e8b0a4a22a9395118a16e2829396628a6194d0f524a66835a6a2940ce458b14343a4690ee1674347a87732e364a88b72de9d845861a0e638aca4227652c488b74b4364434c727a08c3b86c9d22dc9b10724c2d48a89394a3d45b9561b29882250d2ce2dd1f06762c5399b2a653d2723e24ab387908e2d6bf99325e14e56497a9614c0465891e14e5a86c8b121c21c930965ec27ab3a761b2558c488f132348539121563b845866ab2294a881b056274448d909616c49a0e0a7334c709131503)
(br 131
(k 6 18 0xd6588cd11a28c40d2115b62450565141494748749b22744ec9904c9165489093b1525a8538cd16c28c908b546c4848d8d926c514b9)
(k 8 27 0xb119c19cf522c08c5c8d617c258a08e60b169cb792d0e69393b0de54c349930a72ac1629389919a3145c83c9661cc6991e27e34c93a5e1560ce9386925e8a8930b326c3d4c48a924a47ca28e924224cac8ab28c4948188a9652f24bcbd9852ea2e4c497d2b6938a0a5a54c498a0a764851b14f0671b28191f1322d4ac8472942cc2069e8979b29a92d27647c2c29aab254c3a869141315310a7a362764288f16a22c979451723d4365311264846995923e9b8818b923e34c628b511e454770d909940c9097d0ba1d45298911a0d623453ade51449893a2a236968468b10b32a45a88914f2e4748c559424d531034bc4791f096966518818d24389a826a818bca4e66c6b0d2664908b94f452d4f02d86b0eeb79a725e4fc99b1609eade23c6b56c56d7312f59c5189b10a2ce19d3b14f2944d452a4a3a4c3)))
(k 8 27 0x9e853d97126538a52da0a740ca9a6615656ccba5e214a092502c53d1614d45589b61cba997135484f507aa7a29eac94126a4953b1594b453d4508b2825ec2064d55b10e9e9530d34bc55892a8a26c96b4e50c2b218a9e93513551492a0626c24c1729a87d2f654c993d426645ae621452d410935d43d4d90459869d8ac8a528a3d52d41d352965bcb98819b22323594532e5ec4d8ab25e232928a591e5b420665cb125e5eccd87312634ca989b3d4b2892a7626aa08e91652144952d24250d3f0cd0cd4646893d15223c5589b3024d43b9a712614ab692d1728d88194b25a18aac94328a54d1f0439210d29f94110a3443b8b51c626c499331522ac8d9352b231515))))))
(br 113
(br 128
(br 102
(k 6 17 0xb28a7a524c45951b23254c618f511b08131d4d0d32b2184c09390d229c5794d4842545aaba2bd592c21f43c88929a4e4b29072365d45285746724e55c368a5464b10c3049a425aa7643456541)
(br 105
(k 2 1 0x4ecaf)
(br 90
(k 7 19 0x21a4c48d88c94a0d6938ac90a13f2656d0af4a4236ab92752c3449aa7621a21a2d96210a2c54f0d132c1964646387f0489964099d2764549889332aac8890af1122cd3510a2a5210ac87d1226542295e1dc952422c53f2c2254a08492fa132578912a61323f8a0a4e27eb29312721328789f94a224f5)
(k 8 31 0x9e89795e29c9e8690b25c4ae85386b13e5d4a99324355930cc096d159204468cb1562dc5988907d2a429e578b313646c87086a9e1dca994b16646cb103b9352c4328911356542a8b31591624649c8812945bd3d2969d8968b2a764e49493f2a64281366388d2bca083891620459859d3b55ca591b1594fc4fcac8d1214a982729793d41d2d09132c2a42bd352c41329a84295286a4e0a7252578d1484504a79612ba1529d84c9864f4a89213025b4ac9194544ec1d44c8670ab9629d87f1121e42645595216220858a362ba1f5290909524d4ac8ab1661c43c93b2342c49d8aa2444348d8a09325281e49922caf10a4a84649096225443c908a70cb19c4c8b32bca091510a7a856caf15949ca8854a1e2ac9d8cb25a4e4a593d236244a995d2423d531))))
(br 135
(br 154
(k 7 19 0x6897297a624c95e3d44488125208727ca512f2d4574604f52c419cb30b520e3d54b0af196938b08aeab25d4b883f0ee5444994b13a4a46592a1a25ad4518b15d2bc948a2a6252c5649d24e5484f8262b3ad65786d1024f4268a712649c49cb318152c2d90d23e6684a55719a8d8a28389670ee47c8394d0b64f55925e262938cd0ce52cc7)
(k 8 24 0x9e85744dae6584c78a506195e94856d5959c59c9ca4e6394b18b2d69f89918649cd587513e4bcaf2f6674c794b2c28a8454af4940ceb3850d5931d1f0cd24a604b092729a41cad843a86ab829cc70c730c9385153d20e21d790c7314358265432cc5e51514b47c92aca0aba7ea296214329aae84590e214a5a6246c4bc0b894a2c420a8a2755950c3b85894d584565672da3348a92508719a1575652f4c4286a2a3e46d0d04944f9624a49ea8a1d44089d16a30c989962ca12256d3d1434348f8b9262688b589e9664945ac97962162a58528b129aa18cb2b64c4f5))
(br 156
(k 8 26 0x4ec4ecc75c4cc9452ba4bc132ae99a494c71165b4bc9410ac8618f26394a2ba6289d92926a1ac3b9412d42bcb12662664e8d3122838264c72522746d15d19a274b69872d608b5749f94b10e5acc72825e44892a19a5982d53b2b22ae9aa4217325e30cb29790d28385a98e5ecc38a52764dc4293d25a2cc9fa4e24e5044f93d24a5ac4e8ab1962c4565351274cca58ac97234c27c8ca8a24449cb333e4fc96aa62b230c5644885788a2144593f26e2768f89b2649284ca962d49e9213442e46689d3d426531)
(br 163
(br 134
(k 8 27 0x25e0ea5895e18c368870ab1861b44f05395e4593113b23649ca512d4841d45a90215e29479065858af6579062762546593f1a224e8d86d102ab820caf0b52944789313a0fca788524e0672c48b2422045b033a4e0ce57833a36668579410af2c4a9051497a7e55caf3364ec9f0a519a9983480b63399324c990f227c9785a906484c7152114328690e22244992f2bc3188729e3444086d0b12542ac9f0f22142bc8b11929a5152711920c4953126631c224a52342b2236a79622044b52709d53427c4591b12629c549272d4255950af4c4998c70b113b564a088b12a4c84c88b33459)
(k 8 31 0xf26892f2a6204b393116e34c264b518a1d455895196335192422a432c9129e4cc968b11ea16516c18e8c9324a4a999309d962558cb11634caf05aa9a9385788119a2545492f132594b692746c46c459872f64cca58d313e31c988f519a49d4115329427a52ca98c313e5c58f17b56424d7319a31c929210aca427a857ace2b253499863986344a29212ea3d4aea764b4b29414fc26e11a55d3f5642bd2905b15e438a596232c31d3b1ea18e9892d24a53d1f))
(br 147
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 102
(k 6 23 0x11927e7aaceb297f4349e94f23e634cd8b32425796f09912119cd309b23c4fc8b11f52c41d3309f91f29e5045995e9b8a714b14e498468b32142ae575071261d49a8c521a50452887242204c727c4851b)
(br 184
(k 8 30 0x2769994f10e1ad6712630c6588511e29e5494b1332e4a989d25e3155713b4f44596f020521232654baa0e504b2895276488d305c9622651b05d294484b318316732e5fc699753064ec56561197544caaae29cb99292ca5049693516e4f4a7a7e25e17546c8392292826d4f12a4843594125e24c968cb0fe22cb791918686863d07282534868872424bc2949e94126a4a54b1214fc9298e1a22b29f89da6a27e12c9a95731c5646b0af43440a3e0c34fc2a42649b236594929212964d465a9e6244d51f17921a8c848ada2ce9484145447c8a822a4849294f116578a70fe4f53f27c5b9353d44343129a94118a4b4618f52864943f857972ab858979282494978830fe50ca78ce21ab789a95252c4593327a4fc5049aa2a27a9482c49f34d45)
(k 7 31 0x4646ac9d9412ce2ae618b5a5e232998b927a9f92532e0af5653710e29cac91925259cc08a915666ca697b2ba514bc9372a62b26896d06b196438911362e55725e4f5070a72b221c8b13b23ea584ecaf48413f14a25a1a4cc4ed212965bd4f0528992c49a92f10e53c598a734c59c4896f2be47c979452ae2bc29d291964ecb28d31567a89481e557232244948b525e2e4439322347a89b916204bd94b1414cc55cc314e34d15)))))))))
(br 131
(br 154
(br 128
(br 105
(k 2 1 0x484c3)
(br 122
(k 7 20 0x224b10b128ca590327a0aacc8689861e440ca515747c4794315d48432c1e452a0622cae94b156ac8589021321325887927655ca588f25411a6896e29e574a08c3199564bb1590b12ec5188116e24c6192d0f2224e093d3722c85783897625529)
(k 8 21 0xc594315d102548a713229e528a30992ac90835a0614ace939032d030fa27cae881aae2ed590a54a4a198616230c15ece8fa2c89c8b394f27c909c133a254a196a0a0ab2604ab93d24229cc31362a4c701d4b58cb0a2255592bc132578b72f69d8b517652c549a2242186102ac93d2a229cae844a9e8187f16e31c4a8d10a52a4a586392616c8f0c31520ee589d21652ae2ae54845aa6c48a58cb53c61859d414e4122b09571864b55b06189695661d672b6484409756742c8548f2302294990af4dc6053d08f14f56cb992d2ae6749bb3214a9482bd8714a4a46389095e688c72b653c4a88e164408b12ae29c4d9990cb33a21c2d8fa5d481ab216274a4e0cb2ae5792f2b22acdd98f12628c639530b143d1f)))
(br 135
(k 8 20 0x2a25144c92910d0faac8591990b2986ac96f50c2ec771590d60a730d451755cc408a51322ec2c94b40c9295130cc58c727a65c9489b152254c196f2663356713b0bb1c44ed4515954c538a2b1614c4ca3e1592ec8f96e1592c4344791122a44a84f4af4ec8f94b32c32ca28bfa761622746593d2be8f8b525e52c5149ca8628a52ca71a249430d6728c0cb585592be2cea994d3164ecab8a294d2a65ed6f30615e948aca7a52d27054d393065c49e94d17252d6716b2761765195347c52dbd356272cc89e8c350c54d2509c8fa59c689433122dc5c895584f5)
(br 156
(br 122
(k 7 23 0x157334538c31165793b29632c5b83ca422ec254490b2134308910a529a448998c323eb284f8992e42ba4aa8614630c9d95714e24430ccb2962425d91f08913a4a84c96e1565c84ea5a688998699869489d89f28292847c5c96110eac94b2424bd03)
(k 8 28 0x2aca531652c3f8d32b61865188f9164b4294519322445889d19633a6448f96129a1a6a2a062b2ae88190e31632c3b9361d2a181545c96130c4e8a5362504499893065fcb795d2869084399a19a2825d87516240ca889d25a32c950b108216762ca18992e25bc4a9832ca5748fab2322448aca8228a4856117b27429c45972578b515b09d2ec9688d1722ac5b8cb18e28cc289523e2b2a29a249430e63caba662ca928a5b563065c4b38c71a2126ae8ceaaead859c31caf55d290910af55d430d14b4a889984eb3a494d785198e54465a3e26674a760af30627c13e658592765342bc8d16216226922c383eb560fa538c5a062b6206ac94d2de59c8f2ae14e4cc5648f664344ada5a2ce564b79ab5044844fa523a527))
(br 147
(k 0 0 0x0)
(br 184
(br 58
(k 6 16 0x2a22423a4b12ca264265911590e4208264c33444f595159164818912de61881156254978b12862dc5d99a504264489ea352c08b5)
(k 8 27 0xb518e1e4589721724584c8520c72e57b0c752c4f56126616a2c8a31961324a88101a84f91e368da2a88723eac91b282589250ca2645a819cb90b5264a191b14632d3d0b96e429e5c87d13632c519216243084848d3d42065c8cb23630c5a84d0c21e45d0990f2408952441652905c86192f1a62a2cc965312c5a0659c0fa8188b2b65bc4d9331864185ca422ae5789508f31c28a4ca1a1622d4810594a4a199a1222ca5784c9161645b91b1962d4d1024cc727ce909b1223345a8ab15e13e418412c20f22e4b12822dc4c8e90c25281c8a512208a9e82c90228c5b822ca5252748610812546589284f94b2065654f0592545454d0452ca9981547714a749210772ae28c968af1d2618b52c43349287d1227a8a7a82344bb0b129e2042d5d11a22762c89911a2e44f5413424a4a9))
(k 7 18 0xbb23e4cc4a55d0b129c27d2512f53c2eca78a93a45bcb5a1a102264d116a13e4a421c688b124a56d572364cc5a986296c5ab659cae97516f564b28e912d30c2ec911324f4c591b266a084f89d91f55c9994b28a1e448881b1653c27ce921a668ad8e90529d2a28b798628a9987927a2068d95d1912b2a78aeb163d5610b784f9865749eab226c748ac9a613ea289e9522064c8a7a9613e998ac9a246cb909f18b3d521))))))
(br 129
(br 88
(br 184
(br 122
(k 6 14 0x624bc9410aa51ca58d92b21a4a68418b911e27c348b52f21464882d47714122c3f8af2653d13d48407f22c994b4364cb0d8ab20a481)
(br 102
(k 5 17 0x13d2d49e9252de29ca394f464495893320eaac89e9254cc4f5211023642b29d9214345ac92a8a0962ad2f)
(k 8 27 0x832d6172464a29391f428c870b211c27ca087910221c298ee146308a08de2ac53c979412725784eca294a2a428d851569985c8d305d2bd651332725044385314a2a84388d07d46429483102106c48d49525e52503a233a8a4944086d0ea21c8b0af1ac8d94e0fa6589c96a0af4ec1f54515634c5c98a1520ce3682e8a32bc659221525142e5252ea5942a4c510e2d43a9390b21e4404a323c2ac1b52521e2444588f1065643a9321722d4a0a4233212527a4ec3e8d6514912ae134910d2544c490130258ca28a52f24e48f28234c0acaf08e11e558478a629e5382c8a53642b2359451561a46c86294e368459191651d42052511e468299720b22442388f16a1f49908f0a288a564a6941242558a50992d43c81c85d314298cb0cb21c264488d929c1ccaf17b4bc770c51a62ac5183682596a6748d86714a29c9105aa32408875b4c3)))
(br 178
(k 7 26 0x6c8c491e2725444489958c4b48793916a9384088ca02a7846599272704a892d5b41063a8a711a0945799929e2944c9195641b4b92c64f4968790fe2eca88ab13e6586714a21c4e88308e2641148f11a2e459d256146645a92514a2051f13327a204cd1415141d452832d5912f29c4c95e0b25d8c4a4a2a25c8bc959314294d30a7364564cd0c3266614b7a3249d0d029d015642648315947cc894d112624bc8b928a584f5)
(br 166
(k 7 19 0x4cc9392f28258c8092d27a59c9c85798a33456466a42119334b507d1125e45e4c5119334ac901242b685a862a7216aa7899302cc843c2295e548a889d88f28e8c93316a4e449d210a29595ac6b17928aa08d30c2a02234c308f13924e4594e11623c4f8a709f28cc52944b44e5330cd2941169c91b1569385aa76514614939332a4a0862a5e43c69475244704bc985202584f5)
(k 8 21 0x2340ce5295231ea29391321892f25d9394944e4809471062ac5d89923c276578b228a4884849108b2eccc84135227c205011794f43e85924a5144697d2c27a89c92130c4f43b240a4a6c85484bd4f5d451d1913310d19d8513b52c615511334e430ccb27a05d5e4e28912724f4be91f26614a54a8a163156a385909132c29ca394f27c485011634e4332968fa2429998a2ea485411452656b2664044195711e51cce94b25e4ecb6ace62c378a7106204d69612f228c808d9504ba83c8a30b22052d12d47c504990591f4c29453d559))))
(br 82
(br 178
(k 7 17 0x891ac5155d18a08a478a598e5d4408a5a4a0c34bc4f0890451ea5155d2da1122ec8106215e30cb8932364a31710454e5410c511e1ea52cb91b22445d1630811327a96d0a31e46c919172cc8458b911b2d42046b06b2bc870791191763148125a614bc887564236578b910231c494bb13b22451d1912f232a290f24e2b22ecc3434494cd)
(br 92
(k 5 11 0x34d3b434548439162ac21cbb10d1044851921e4e46c8c5)
(br 166
(k 7 23 0x11956434845ace2444c97515220410e3588313e1a4bb10d0b3a76359270f25148908728a49c3b08b152204c8939112298ac8bb1dc2bc449011220ec3b927266c585593b0ee6383c94e146478a2a9613e52c188a725a628b79332729080e23e9462420c44789f314998770711a4a089089223653896a9e5d4504990a324e4cca09755e428cd930c5745e5592422a4b192728a4352f0692324eccd)
(k 8 27 0x488968f20ea4c8f511f2a25b4e69b124e5bcd195b2964ccb594f1c45489693a18e4bc5d95d29ebc8cd8aea8e2eab889546456cd909da32808618d8a7228e9793321a28e8ca420f528c339122bc4f8392b22a43e8691514946b21a057946ad8b510e40499a7628e1ea5d87153c2042ec6b1524349d8760e222c5a9591523b84ec8d87724a22caf2424bc5316721a276a79590fa2448314e116242548810b5434850928f50ab2a4af0d41465d939276638494ad8a32d48f0565011f4478c72669381c53930c4049c8a913a12a448912f223c638b51064949902ea5dace5e454a0231ca294f06b10e9295d36541))))
(k 8 28 0x3d4d1080946494b897525e4f42754703d447ab21f49d092364ba9452ec244ac9564354107d11a4f87914546423ccd04eace5787a8d910a5143a8cd2242ec9523e5e415e5143591911e15e8691a5c45185d25a494a903e9525a84f48c9652724698e2e40b930c4993306b1e43a9415646383164799a5e4a2822cb947c278790b9174228750872753d05c8a899a504cd8655642787910e58c4e94f4bc2ad25139344938a723e4348cab2214489452a221c9e87a99a4944588311251895049cab12266d672765144595b0c30ca1d44a8bc9261fc6988d13e1462543f91f22c34ccd14eac92510d274af02e9722f243a9646c54c4395b2964bc4a95d29e2bc3d4578fe1065190d2d427412f24e579ea24c4e880a82214d12964f44185e4c329c8c82c96a14b2d48f0d131c5649692f15653d4508c91e20c3e99a28a4bc5aa1aa685592721e0ec2d94f16a22c809524c8c5)))
(br 134
(br 88
(k 8 27 0xa38d90d21dc9092d29a504334bc8d922ca28b558c5287f0925bc4c86713a2a44a95e1cc2da4591b14a116518b18ea5041b4e917518aac8a391b5bcc315355c0990f253c998a91d2b19463649f09d2e41722545a9432a624aa286d19aab8811862768d97b2ac196335631862545586b2ae46c3f8af26c6982e8e914d2a4a28b71020fa2c83d0da15e29461919102164a08e90672744504494a248b891e28a6c836545254062529852ea5ad5912514a3086c99a08a5188c8b9242584ac9411344ec2ca74986224d48a5055d595d5192421654ed410af2545d4cd1d41dcb516d15e65976266595270af0d923e5d91b14618a658ac92a1325a92f1454950f)
(k 8 23 0x6c98651c27d3b21e228ca6c94110a5ec4d95e2dc548752362ac990994945d8a68a08410871a49390f302b292510f2dc20c9b0f23a4234bb2749084ec9d1861f4a89715d4504950992d4628578428b513a43c4d8af2648d8d30f22ec929720c3214a795730a66a662a43c87f2de21c56caf18e2544d9451d255c15b2248ca764943f83ea8a28a9784e88931a2d4a90a312a4b5712ec13a544b89d2574ab8b518e2bc4a98d02d9765195605497674a360bb18631d3b2ce50c3a54543c53c978e90f25c8748a1aa266861889172335210254af28c58cc71452f6614ca8af0b95740e4a92421029697613a235570c311631cab0b2a868783c98aac8b193310f5952708b34ca5))
(br 104
(k 8 40 0x47ca30a311caf861a8e5ad6726e50c879571394eca787aa4e1ea4488711e20c2bc6510a18653828c42ace5b84592611621cacaa61b2a58b2aa21866393246c244cb0f52ec92849cab9512c66a56736a634478c714e2dca68890494af10eb388536a24c8d9321f449c1864cd67196114288750e624e578a74e45d9812fa4b43495710e7a8578c70fa1a43a8870ab49cab93323632c4e8bb60c2659510117625aac92520429a5196d54c1ea4885193250c9795918ea5a822a423425aca89c9ea20ca591b10e4c92a2d42e249499282a282a249c5395e2548d9324e45484fa8a4945a94b4642b614650d4129e2668c87a8ea2b2978aca8a1651ea6195130653ca72641464c96e32c43c8d2361025d94b1522d492aba10e28a1e44289926652c6386915e46d4d25a2d4264ab24a5c82f2be8a929ea09612ba49d21)
(br 144
(br 148
(k 8 25 0xc2a4e139164b532cac99d102156ab8659393142bc7305895e5184194a31c32d330c54b43151b09534c50cbb12610231c2947109b2ec49927079274314cb0cb2c420c479432f22bc9c9010ee1264f8c72d42c59d30c234224b10c21a45d8ab1865644f8e90b5204cd16311eb6a826d4808bca8e57c4b55b0ba6b44698b26e6942b65d8692de16e4088d15f49c69a7a11a2c59d16d6345b45e547564c28a3a82b78d6204c397b24e30c558a30a34cc4d84759caf8a714762c5048f19b5b4c69015f449c698459412ec22cc350c176624619532b228ca398b102294b11a667434d430b14b4209912f2b885b8409622d44499a31250cb798d2ae57ca995933a614b88cd4e4f5)
(k 8 24 0xb52049e8e92f2a08b910a61451c08c30c6b5645c85da8e49c5389122c20c8117227cf504a8a71ad6f0405812bca0a9a0235058f0af0f24dc8d8ee0d326ca084a95628c8f15712a9987a8c3266184a688e0ea5044bc9c98624c5c8f55c4534e929415753c4f94a3349e96d09a2145c98a102ce82dca794a11c478590d23144a8c72663a4b8852ab22a45c83c9411d261a5a0a913aa08a09863142e97932c30c49ca1a9a564c09570da1752fa315592544088ca6626e4cc7711e29630c5f53325e29cf51714f430d2d14f1862342444693732cb894316a4f49c9570da49d7902aebe95b12d2ae32c46af25b4538b226c4898d2720b2ba92714aaca820939962ec1345d8b50672bc36957196234b7af2a084728633a629612324e489047ab21646294d0da2d49e93923266850ca513e314b912711a1145182d2662d4558a52a4b1))
(br 105
(k 5 15 0x452ca565392d62aca59450da4a42c88912a3144094f)
(br 92
(k 5 12 0x9913e4ec2955d16a286a2852a5a43c5d84130c928cd)
(br 179
(k 8 19 0xb1831e94a765d92f1632bc378a7a5a5e453c9da4a13b2649288b2da5c45749da5252c24a9d9765e53904188914a6696a146528d9306314b29252965349ea7632aac9791062d541040a525044ca020954040d9404a514f27ca311e1466689b14113640a4e24a264bc96b1522d445a1e29a09b28c2f8770ba0fa3c8cd2942c9010672324f4a09650ca4049903e92f19ab19574941764da1e29a264429061021c49792d1d21343c91e27a15e949412d4c3)
(k 8 25 0x164c304f986668b8a4a2a45a94f1190e2364448d94a43b8933065d8a918a05195919d39186528a893618a2c8675591d42645a89c89b2f2949062529288caea24aa584a4cd4f447c544ada7253d2f0669863c84a53b156334618bdb3a14ac58bca9a26c1364991e24aa589b91f2f2ab9410a33149f5749392d0cd23e1864f8c516a2a447c294a309d8b2ab68fa5226c4a4c557430c28c9b1292eca0927296584adab22721469ea9a4b5630cd12608b30cd915347c5d8af25a808668c30c326c428b715b49426d6b112254628a91295ec5a85191652c50cbb15d5350f)))))))))
(br 155
(k 0 0 0x0)
(br 135
(br 101
(k 8 29 0xa913b2525649897528a3d54d1a21221861864c4d1276ac8689362864cc489ea1244c4598af3641e4770b3a1a9381b23c88d2444d8932865c43a91f276ac88b24a4e9a90929e827ca34a428c938ba2240a32449f89d0ce27cab82c8f2469522ce5d82626c939286688a71292a45992a9a822ca91662047a96e15228a948751a44d4b28a91ea52cb51d215e6282d42a4369220d657a7a224a8893a7217c3651525224e2d42bca7112624a89292722dcab9af33a9a8591273144a47d040ca728e1664d5672ba5e42cc5789d28e314a2a7e45434a7a4a4c316509ca7aac8690ee224c495b13d2a4bc9294045647a85715e224a399f24ea181a458c6f16a5141dca918a224bca7a4e4a897d2525ac950a19014d4929361354f4a595129a4a4ab9712ba4949f8772ce27a2549394513d1e4449ea4f8a1893a7a4a4a395b4ec748938c32c225455c938774d426d451522d45e45155d186579254345149e90347cb1)
(br 143
(br 129
(k 7 21 0x3d56712617258ca714665cab8c728e5145989c95952cad89ca7256c5489127e52ccb947564639932c655c62d3521a162929515944d4cd0c395d4e56d052ca52b655d593364f44c9891575ac68a6210e4d49e8771620fcbb)
(k 8 29 0x5ec3b4ec34ebf8b132e459632ce19c2c54b1972ceb28bf8b61eaa98344b912a5b49896332e1627a87aab60e649565125334335292dc434a9aae27c2942cca5312db91619cd398713e16e15863b160ec2946b32e2b22d5470a55ac224870c752c4d4912ce29c0af56c5b1734ec4d50d33427666a7a1662e66394b2b621d310cd15e5884f8b33d42cc6395b262234a58b716a2a4d128c27e5889f15b2545485715b434a3850cbfa6a9d8a28ee2b6ab85988312a6385794712a2a4639a20d12cd31063946628a594326a5c86289f0a331c930c51d43489611a2fe1a25b8ac93155c3450d07e2e88103f16e5289ea862740a521d352764cc9296d29610e5754527a4c44e95b07e3885cd31276225291d228c2c5470d216627c548a324a344b292931cbb))
(br 89
(br 79
(k 5 18 0xbb55cbb4d49393f2f61f461817266b386708e4f4868a707e14cc593b)
(br 88
(k 7 23 0x40cbc95d14e9e8b2a66534a295315b2dcf515b49c9489e9594d43649f89126c564519292721743c9331364fc5b99a3a422aaea022ec136a294b2b6ab8ada1a2ba2feb093f4ec26ac593b14a49453953136434c30a72b68d8338439b20c48d92714654449d7914e3169f8e909b43543)
(br 70
(k 8 18 0x40c579163d42d84caba3345744e94a1222649b0a1a6a928ad857a7a948538f52dc55c154872ec31d3b086a4e2ec5ba6610349c2bcc72fe4a45383f30c2744c49a94328c548bb07e31c3b8b721a4944d4b2aae2b6819a22868d83c8991725fc34454a020d14d4910fe18e3b96715d1a2494c196712a3355708b16e28c7489929c4d46693b46c27a132988c30bc388a94a416eb1845a4e2ba9d87d0ceb5a2153120226a689251253d431cc316450c5385198e29449c6b16e59cbf83f0ee55c8311b2ed73)
(k 8 27 0x10d27a50c688a2a6a26a9287aaba58c66893a5207a9792769e91b26452880ac25448a92924a5141e427a948f50b21e48133454c938772025e4e9125272515890990929d252a1a272544b91142e4528f52ae5848692727e52c94ab24c40d69a8f514a214188792024c8c516a334238af0a52744dace27a539610ab8ce59453a4a296639271315ec86848849c8b35655c7a89389b21c991723143987f14e27449ca51711264fc4fcf552c49caf0813354306c8f23d4c59290fe5fc4e92714c49c4f47a84f5592625bca8a6a594b1b0e65c8090327e43450dbb2c20fcab94b2529d89d8cd46cc3))))
(br 141
(k 4 7 0x26a2a453a5e4f4548694c4948d1)
(br 148
(k 3 4 0x13b13d2bc589462a4a7)
(br 83
(k 8 26 0x1572b258c4388540c5294d0d14c4cd861a6a358770f527c5485298e26a49d0d12a16215e2a25749c8af102588a928c5355714aad84c4ad90d27a5347496359c5894b4bc132518a62aea18344c31ea56c578771622586180d6b39864c93d0a656c589731d2bd80ce5893524e4042f8b521a21d0318e24e578850a6162a19310d23a44f83394a458294abab611a578c311627c9f94b24c5b8224c70c221c3789110227419a868a29a255c7a8a509892526a1e52f27c1e49a85290d13c530f528c3449110d274c3172314588e916e2a49b)
(k 7 25 0x5d9a23645786d08b16a638639260ba28c9508b0b92148694a2444e9570cd254628e914614657a86074b0eb596e21abc89aa4a16e9984e9573441b22145ca86286868cd12a2442196315e18616e7a8b90ea4948a9a255c439324d84486913228c3a49285b15e4d8f527a5889f0c72862bca909b16255c43a7e09521a1063449f8af21c20ca332e18633a862c4a68a916e0bb50c51916bf8588ac94a3b903)))))))
(br 143
(br 154
(k 8 23 0x1330372a253c53c5f61c53d0116a13c9f84195e202518274af32c2d63d4549753024fc3d44190153c5c4cb1634c43d58561c870e8b4e28c115016dc4fc1ad632024b49995b112bf95f26264cb186b1320fcc58530ce4cc9f97315656d872fe3b8a7a8a09988725ec38bb3d4a28b524a57ca89974e4a9858cc487153c4489314e2649c8ab1011632ecf52f65d458d310bb5fc27258ab61725a945196ab8294a2ae653c598833166149e852ab62bcc70a72b609918e1e45c8bb58c4398911253c13d29c4498958c6b2b65d49993f61cd38b194f13229c4896b27e34c498ab55ccd)
(br 102
(k 6 25 0x10eae94e2cccd88d4f55961ca98c727e55c52ac60674fd011196244657d097aba4c4ab93f10e66d4729e2622fe53d5d2a258c9797d52c595452b625e4c4308890fa5d8aca1a4cc58d25)
(br 101
(k 4 10 0x9129c2c89e92a1ac3e88920243492939)
(br 88
(k 7 19 0x12f24a4fd7127a5e42485d91e51c8c95918a5c8574a54e44c86b15614e4945c54f13962c294871594645c53304526451d3d0ada8e53c4595ea28a791922465c4795714c4b492b0e2b6b3953176204acae214c22c5393e55c9994517114b4f4aba8e2f25157d12d62451c559651768c8aea027a8a78bb0d610e29c5d9ea404a3)
(k 8 21 0x558f51725595e194a8855a62254ba8d9152122a28579452a22e55b0a753c5a84a87914627c5785722c2ca59c518b1966b58a70b623c9794521c4e43d4ab2a651c57531266434a799b28aab84e56517929e274b914f5f44a8d92a22a54b13129e56c5189531c3d44588f13e28c6c87d2ae34c4185b2964b4ba89129e2d47513113925e1b298aba2d4575512660694c4ada9eac92f31656c639532664fc439515944e4451654b44b50d0aca8e27c5d95711265ca79755142542d4f52baa58a395913325a869721ea4349c899a8a1455654b15e1eab38a2946232a78d9122b88b5898a9e2b299833ae22d4448b3a025487a87aa5e9294a23213e4643d53d1a2234548aba7e4cc8692d28a28a5d8a28d2ac8575312321d4c724a31481)))))
(br 101
(br 88
(br 134
(k 4 9 0x9f96a618eaa394512727c548d90af20c5d957)
(br 122
(k 6 15 0x5c45389f0d951c4b49a8b205953cbb0d92f2ab89eab628e53c690911b2c483ca4e0f22449a92d4041895048f27e2542c9121872ae51cad9af534598c5ab24845d8aca668c89a8ac94f4047d0ab88958d25)
(br 146
(k 4 10 0x6c965106b1861a9e2a44498713e2ec4e567)
(k 8 32 0x49c258533144a8b513a22429c6910653c514228951525795111a28a49d4714e0e4a28630da2ac5488912a1225784f3066295135e8c8245474cca081ac408f250454a5a1273144f4b528a6bc464754e4ce93501815349f96d3369394529d3d1795645c54f62c2baac9270914845656325a0dec88450c6186a28952f25049a8059521164484090647858d272ce1144e895336634bf9710ee272be9512cc266a397512a242938b33164e45904894f0a751d271661dc9f08c98649c208951121670ee57d3d2824d4a8a7229ea384a8b2438a397625a4d4a088b0479672443a9192f207959d590912cc102ac92d242628628d2938ac8c51bc23c5188d09cab61e49389ca3229e2d4a69854f49108f4d44d581166618b394b0aa5342248ca721b490822a5a4f4baada8084d5390771e4628579522247d0504c3266488670fe1f44688726a2cc5597527e27cc09511522746c89528a2ed57))))
(k 8 29 0x2453d2625d4a29250939221543f93f2a222c928c30fa468890a72d42448729e2ec12293aca2aca3a822ec869191124c4534f528a144ba86196a1149695128c505210f21522e89893e31a224929652bc234950d92324942e94f0fa21c4488311e22c5a89f1762bc3c8ea09114f3d4a69712c2435412ca13c9f92d27a2543c821c8d1666c97913d4e45483aa3210e9293a098ac65c5590fa15e808539461ac5588721a494a28f510d1525445597324a9f8950592d4244890c310e4c4558753644c4bb1014e413e30c6ca4e1d4438ba9a8c5))
(br 89
(br 156
(k 7 26 0x9394a25456c991a23d4468ab27e1dcae91617ca597f1590b50c52c42b68c94a9383e82cab25748d33629a5643b97f2ba2b2594f5266c58acac61591a257c1f9573165756531258cb9296b383d41eaac93255cb696514ab3ae2116a2861aa224e9d8a2afa2cab085893b4943d5310ab27c494c59452b6a08b58939565ec49d8b1725149d921266544a58772fe9a8bb)
(br 147
(k 7 19 0x55ac24f5675ac8d880aae1614053b13d5341594f53516a5e55b0a0ac63658d14a2d64058526616a6889e967141264809ea2025043456116b4d4ab98d1724cc5294d594a285ac9111a30cc49ab0a646cb08d92ae26233490ab659d4f1011612c49894529e8685897d2ae48519055d735ac9f)
(br 128
(k 4 11 0x8d4f4245192b27a96227cab92d2824d48691b)
(br 175
(k 5 18 0xf559c670ee65ca59ab2764b4a891b13b2ce16b59cbb266a794d28a27a9a89a98e434ad97f)
(br 99
(k 3 3 0x409b22e4bb)
(br 167
(k 8 22 0x55c0fcab9212ca2d89510e5ac2454b09661c19c5383c906458a094b3125bcbc92d59c2ae9a96530e21c9f16f4ec2ae2dab214e7a962538cd0a72365c9792b213f4f54d0cba6aad87d266488a589614e14e8d8ee27a29648ace2364d43e95b2b24cd3b0624bc9670fa534a29ea46c9155c2e5210b7962594ae97926652c9ea3243413b5bcbc95155ca694528221c5193327a0ac3e851b0e5649f5c410e2e4b11672940ceb38ba282388c391a0875449092d12246c1b93328a4c4469461462c44a88e2ce3b82593e4d4bf83783eab226aa88b52423445946c8cd4944d5451023129885287d2b2a085c9651c5572ec29c4392508ca665042c56327a2e2b383f90e2bc5c48b045a36c384f54b2b62585393e4880ce4385b1ea43492ae21ccb38af4ecc3)
(k 6 15 0x5e56723229a629629e9252ca2d6a0ace55c4f9451714ec910668b39724d4a2a7a2a452852a325582b2618a525a5f49a94115e4949105649a9229e933282594ab951296b593b61c8691b)))))))
(br 83
(br 154
(k 6 26 0xb161c4187912a4c44388d13a458810b93644349908b0ec5fc7514621a8085195214a3345c96a2bc52cc7098a9661a9e5ec23c6b18746c9c8ab)
(br 167
(k 8 25 0x14616a23420cab9622e54b0b165c9121a368ce64c0f9b314a14c9795727e31c19d010be21c3798614718d4d12f27c264ab92f1463986189131668c528731069389889127a23c4e95718a2c4d314b0aa27c9394d1b25cc34cc35ac294438af05532e2e44384781e2345481716318cad87ab6e364a38af18b14c4f4a093327e514968550926ac0cd6349c4056b1a6588504af11a2a45a8c5214162cb94711a21c9f16b2024b4909330cd20c3355b0b151c2089994124e10480b164f449c9502928c2c8a9262339160a3224bc8a50529326193d1220b13348f179364548a58a32d41625953d4641d45a8a92322145054b16b4bc488fa1625c8478979462e4c516113a21cc8a4a0a5132808c54c51b)
(br 79
(k 0 0 0x0)
(br 191
(k 7 25 0x2c6ac9ab28a5ec8094b1462044985f16718a5b45592f2c6514548b519a358830e62969f9862d4c09752da5f4ae9611064846990d24a4ccb28a32b6c5839b66186578c582d93f2322d44a92524228cc09311acad94b2c6b582143b939366b38af12a5284c5875cc52c58aae07315e5942f96b2b64c451ace4591b)
(br 179
(k 8 31 0x989592c668c7a8ce4343b86188f08c2796f2e60ce4197b3260fc4f44196349c2f90116f21cab87327e4bc26458a72604ae96f2ea5cc409013665197134e64ca892f0b1051aca4bc588f524a619b3152338a889ca4ec58a096b5ec30c8f127294438338af58c30c245631eaa583384286d0ee6197b25e314dd9930be1cc57839ad662cd3061a62ab855d6b16319cdd90d20249d3f0b10da18c18ccd20c6b0809623144293911a2e4579930a6a6266c869752c268cc997310d62cbe9330b55052706731656c5198d2a2364aeaca19a2e5710589191cd4b15b2042829e91921a4c4cd9b329a564b299351c4391612227ab18f513f4649295116b4c449d0114a12a1dc688c72425c49e92550410d7b0989862e4628b511215930c998b524e16aa69ea1624088307729458d251014352f097ac64fd5704292231d4703346730c6383f0be20c3353f52cab)
(k 7 20 0x1169ea9a594534529594e4be90d28a18628ca58a592229a9e8529951265e4a0a6263c18e6199a0d61722c45297d23cbc811a1a49d630ea668911461a44989394a63c4697906769c9891614a1624595e21a122938b92ca8da8e1a62e4589273d4352a38cd2fa504b88732c6435570478a549c5a8af0a52142b85318e5ac2943b0b128c39852932504b898b20cb7925))))))
(br 93
(k 6 25 0x9aab66ac8d93b0660ee618690ce59c4383b95908c13a5cae6514b11061164086d08d28c2e82354134428ccd0589ab5cc9f0dd93e20c968d12f2464c70419623346892a26228ca9)
(br 105
(k 4 11 0x14717211c2d89d0ee31c4487912a13e488c5)
(br 97
(k 7 23 0x93a4a8d9624bc9f94525a4c49115950459d8b11952c9a84584c8c51024646691b3163d4299628086d1a21224e88d18e121159204a092d25e4d49892228e11666a0249c464c7294504a391b2f22349a845a4e1b4528d118e5184c88b31631c6896d13a1a443ac6077132488531a22946388d2e455c9f)
(k 8 25 0x991ea519470f21ea4049113a1543f877033b164ec8b091146938b6afe5cc34e938811524349294758c22c7312728e8d9450b293522cb92c44045294d2b25e49994523211a5745ca8e1163e8808e615c4ec7724a6fc9894156c51c9e92533a2e4df8c5a820ce9d92f0ae52c19c5192f28eb383e90e2b2464468b21412c44492530a234b78250fa14c4383b14a4c8418e61b44a99a095404b797f2f21fcad9992ea5444289d1a249cb1aae1474ec668831460ac962458a39461b43e89549c9892f2960aeab89d1726282424593b4045054705756c20d4b11b1cc2449d91b1dc29646d011144053111b3343d57f179236b18b90d12c6ab82bb7e051a82485012622542c5192e204e4194b09d55c2ba8c90e1221cca92fe18b2ce52c8b58c5cb121069796a0b602db666bc1594120cdda7668c16c4e90e6ac1b89115262c518118ce18c2c4730ee0588c519a80aca9397327c2da4195b08352cc7)))))))))))))
(br 148
(br 119
(br 131
(k 8 34 0x7a9410a38669ea21458a42314a8858a72618a90a508a89b3d49a94d0f523cb1126176518bf125594a08668e61769789904094a5949a92508d53c2947710a1e47a8b592f2c45f89930c538b718a18a2e292a722a5330830fa558b124a30c2ed79286998749a61ac2d87117e56c478b714e254628a929a21c4d8589ea136b79391335c455957514294e3061906a981749087910254cb585b0f52c44d892a6e2644185d89b0e65f8a716b2a47184e98a998ab27c2942ce528529252744689b9623349a8f5061aaed59412ecae9392a650c27ce34ec0a94653b31c1869da4e0e91565049295d11e6b4c893d13a9d8a315226d1b)
(br 156
(k 0 0 0x0)
(br 113
(k 5 19 0x116518a711f34d471335fc598731564c4618b70cd31c3f89709f2a44da324846291b)
(br 144
(k 5 25 0x699ae5b53314624c53cb12824d4438b746c9e8c510a1ae558b326e2ba8f8a728e5644189f1ea30c50d27)
(br 141
(br 98
(k 2 2 0x424092f)
(br 95
(k 4 6 0x4c4a553c3d91526a2c557)
(br 67
(k 5 14 0x12d2ee53c61c472cc4fce908b3349789d0f6234d90b61dc34897)
(br 157
(k 8 32 0x2cc9b03c9662dc9e92d2de55c3584c8f622ce92de55cc78531521e45b87125a5288911e2ac1025994b334525432ba4bcd71734d4176494d747c22c748792664bc6689a13a0fa5487b25e1a4478890f22d82ed5731a254b885929e71ccb879132a9826cbf9432e62b8671cc52c66962166498499a621411cae93d2962dc6b8a905e4cc668991532c414c498420cd63c3d13312c35c590ce16c1c4d31dc27435c4cc9d1a44bc710e624c268850b62ac4c8a925c4d527)
(k 8 31 0xa50952cc4bc770a52dc8f86c9460ee4b8a49572745492d0a314b0a31369287d0b61bcab8772743585d0b3594364cd0f22249684e8a30b726cab88f14e4b4b30fe49c339570862d64d87911e29c2586b2a66f54b0e22242cd1f2949791503e899364364a52822243b85b91a4b49792a0c093d3642d86f11a47c9896d2cc3c8950a596616d9522a1dca91331a44b85287f2961cc598a30a6851966528468a5184d92f223c988a58ee14a4b88f8e22862969e8a308d1bc979332a42662243d89b11663cb588f12a4b4599d24d4468a3274bb35c23e529a60971521b27484949d1525d8a325e6b9272ac4c44d92629e58885)))))
(k 8 25 0x1a442835c52c7b30c5284545298728634c589571b29984cca524a31cbb93d28a619761ea50c5b93d15235853c9694929a4f4bb9763d49b07a9a666851cd34c419a3d4d30cd2ec988d727c2749f8832ac2fe99ab623293a5e09d09d2ec6bae221c5c4d32942945b879524494ab0bb23434c991253342743d9521764a9274bc34cf527e22c6394528e9d89d8bb47c2324ec969765bc628c733656c5193f24e50c99a6e09d2a64eca78932b6494a19ae34cb3))))))
(br 131
(br 99
(k 8 25 0x1765045a957061b0eb38ab866a3e565630bb3a44645248a9212ec8f88950c30d2d1191e42c69293214a0f26695e24a9b855d2516aa984789b1328084690113212c9a88149c9d92a4493e116808b58de19c2025797912c318358b62765643393d2424986691e0f2334c304f9864089095b29c1e44c89f1ec13b2643c99a1265790614e4d8668b195e50c8d056ca522a29c4189b2bc469460d2294b738c14a578ad94e2d45ad1f2762ec74a1e2764949389b16e4dcae91508347c878a736413e5796f2f655cad89523247c4652d11f1e438d0f0ada029389da7a24e2d5432422aca90a534c23e204e321e56c1652709f2a411c879362dc5384f94624ea19212022acc5)
(br 144
(br 113
(k 6 18 0x1dc5592d1262dc348ca95e614ac93908d0b549cbc935081404368a0a5a16a3b96227c2acc30951c412a588a71864d834a2a1e41bc668b714624c4d87109330c9398a1362bca9)
(br 84
(k 6 24 0x2be2ac3d28207aca82116a0e2659572fa18a40852ae24d51b25e49cd708d94f2d214aa091535cb896b2da20896ab22662c88d8a540435c9f0a321c5888d14e196294af)
(br 141
(k 7 19 0x2553328e1a69eb2a11f35da506b96a3d97b0f219a1a452aa627a53c35c5f2fa4e85d91a0cd2ecb11261472d4a49860b69025a89313a2346505a896aee1dcd716d30cb595f2f6c282ec7708b2bc8f8cb12634ca98b116950c29435cc34b50113316a156658a32d62d6458a50954b42e89315e6283354f0c514a8090a27a47d35)
(k 8 26 0x4584792d29e3347a9352ae5d854c8b25a0712ec618379472f228c3c93a204668b396e47cf50f5454254c50c329cd3058d672f654d432d24e4ae91f14e978a38ee1162953715735cb7842a4e27c658b78b18bb32c4995934a66cbc87f28621459c8b061ada2fcab8adac6a08ad9472ad7d14320cc69850895e4a98ada722daac9ea1e4a78588a318a2244a8749ae9684093529a2dc628bf15617632cd76442042ec448c33d46287716e2c4d31671761fc3d89316732c4d861b364f85d845b2266869845a72534bf97108135cab87f12ac38454f54dc2944e89b0cb35c32ca319a938254104f50bb26c9685d1d223c538c294a156518b730e4dc30cd32042dc528f228ed28658bb27c13a5d8d72c6674a78d2a5a534ae91210266a9299834ca514e2c4af))))
(k 8 25 0xa30b611c58d5f21e5d86b96a4dc4e89b10e13a9784318714a5595725a21e3c85da7a2c624caf24e15e2c6a793b16e2d4e308727a35c52857a1e4bd530559ae4eca092750c35cbf13d24e24aa99913126945291511a8d843cc32745482a4d733a5d8b12ba1ad591c62d435c8f28e32d271ae574a396f2a21ae8788a97621e61887b0e4b4274f559c162998f51c69281323ea1e9b8494998a726e4f8e32de35c38c4fa1e6683d89da4e24eab893ad629d1f0b124e264bf11f15259c67d2556c404d305da3e272404d318659d430a19493345fa362d624e8d94f15319638c61861a4e1526ba7623e699431ea9e88f869a8624c969571ae5bc5ad1b13629e5184aaba4cc938c33a535)))
(br 144
(k 6 22 0x28c4589515e4fc9d94f2f25a95b30a1a4ce9434041625aada1869a8b69668d8a91365647a93726620c4f927)
(br 105
(k 2 1 0xc71ec9f)
(br 138
(k 7 23 0x49ce32762926592f17e2667489da6e152438998acaba6586b1d24697715e30c4392f17e314d70d70b31863c8c516a38c4fd4b25e266b38599461c6438bf13f26d310579962664d8938b538c950548458af2545195116aa48bf1865d89393b2c438c578659ae674cf98517364438d6717e276589532669a86183395263a1e3d4a7943)
(br 153
(k 7 29 0xd701ecb3364a2aa66042cd1b0e94ec214a30b34c45fcc30339b2b389b9c61d229c3394a38c4f9372625149287498a0ceb385cd3b28c5ec2e8771ecb325e1a414b16ca52fc2ccb50811521a43d8b725e0b322c4089f28a544952ec26c4ecb330c35c97a36a4859854ab22d49d8e929630c4f9271472fc5899613b1375249889f24a59c5183c93f16e11a8d874aa638c81045314a58c30a291a3d83f96a2c4b3176668b18e317e9aa1e53ca18f5)
(br 161
(k 4 13 0x548a528e4d4a08c32d6494ac9372ce4bca98c7)
(br 97
(k 7 23 0x2149b116294c70a616a3385a966166ab833a6a26224c7109a8c75ac4c8a7166578214b314a628b98f627e29d1b38c4e8d91ae0a7166a595d28a4944d86b12e2bc718a316a6588c9620989ae3c8c706732c364870c7334978a313d2c432cc50cb27d3b43ca795b)
(br 99
(k 7 27 0x1451494c4b28811492a4439272a61362645295e47c1ec6b43c5b8a298a4ec16b2bc539c649c4c9160731ac4797710f4c42792f2b627e2ed3b2963d4ab8a70af49c4396a25e2d4a99650d62a48fac64e429d452ee4f4ab93b38c7488794622c43d5110f21c56caf2ce3d52508f93b14e2bc9f83da4e19a9294b0ce2dd0f0ae5ac41966504a78ab)
(br 135
(br 102
(k 7 23 0x13e0d629c59a9654c3d85b0b326cad88f99924e56cb138c13e0965a85b38dab0e327e1fd8714b28c1571364f85b0ca7196d1ae1ecad8b30c61a4a48a71465782148114625c28cb325e1349f9026b85996e26c2e85994a1467485298a2bc5f8d90d21e4494b113115e4c8a4858a6a5396b08d5e51b)
(br 147
(k 4 9 0xc2ad638cb69792324c4ad89f14b09b61d49)
(br 113
(k 7 20 0x22c14a4fad65e49293d15b126a996d2f621c9a95e22c9e94b14b2cc5ac5f96d296ac84594e54859a36152494cb0f60af4fc3591b2a65245288b2d6254a58cb0af314438a726c12a5288f9525185646587b26a4949b95221c8f91b1462fc970a98b311656c278674fcb10b317e14e2bc9f1961ecb5)
(k 8 23 0x23e30ea885495127aae96b0bf854cb54f4469660548599ae9eaba9a89aad62a613d35cbb9669284c53d56c294989d21329788f9620fa296529311533643d87328e24c978b10d25f94a51aba25c9f96d16a4f4628af25e2fc6c8890d25e4b582cc6533225eab87b2da1369e8b595e51ca95251b1312be17e9794e2922e6aea8a59c5746c89716e1843785494e2145f8af1625142d6a587313626e3e8bf1620fa8da6a0a935d67054a965655b0a313f4f43d8e91122fc589454940a95753b1572624ec3ea9618a448a29352543da9212a102598b12740b352c8d5e426a4a8a311251c9f95b2362144b88b095296548932d4cb09b08b2a64f44e92f19659cbb2f22d45f8a713228c9f))))
(k 7 27 0x24e4c4388bf1322c50114a67c4b95910654c2d4aba7e61c3d45995e4f8bf16e13e528870e6524c691b24e29cada3252c25d6711b28c5056325e14914916a2cc9da0214a9887d1015751b2b259ca284ed3f54ca90a919a9a85dd7f4dc92939)))))))))))
(br 129
(br 154
(br 141
(k 5 13 0x4f4544579323a9212d23655515d2ec334b916f2a24f47191f5244c4c30e351c5cd71)
(br 85
(k 8 36 0x1721c4ce87d09f4945d989099204545772aa1623aa3e254208a5322224489392665c48094129a274908a885f83194a31d391022c42fe8f85ca72c4819ca72724ccd90d9404574a8a7a09f544c49a53225f4b987d2429284ca86242a09ea52429caa8bb15e504a4a5a2d45485149e8a32a21c4cbb5264427c5753d12e614575395fc61ca89531226459d15d23c4f4e316b15223d071510754f49c88f33a334b7ae21725d84caaa23e9687a95527a99853a02242a194906e2d4a0ab22920bf41c408a919a4fcab9631b231c5c9011deaa97b16b4f4a3a4e03e8e32bc308bb0992d441a3e29ca4848972177264bf05f9322e45a8a9316aa85f8e3404a19272829884e40e55541c2f8492a2334d187717662cb89471b2514b18f5107494bf93130c0bf58c528bb1522248097125a4e499a3e514a484cd5549c5786c98650417249d632665052512513330c9d29a24e98a1a2b2494989732925154b)
(br 93
(k 8 21 0xa52fd0f28e24a908af14753c15f5454f41c2de86a8205893a574408d91229290f28e99841d4f21a4c4809472d24f4bf883ae61511f50f2c64e4358d930c59434d2110d30cef14f1210fa5ca5a12e43c61a8a14f19a588a529254ca192d2aa5a4548b8a4a12553c589892d2b99252e25cd4f2725743d8910b119a364611a651c1dcaf2ee5656305c8fa4049e8d94c4274668d91d428c5292d12e24a5889d1524084e5630aa13a5c96a1512b220c669726145c5071224b42f9552fe9985cc4b97d53c968a51a65741f4b15151f)
(br 165
(k 7 20 0x5ca6214e809332d24e4a3840939554565434843e89915717f38c55c3baee31c43892931202c58988c750c564aa94919a83850d071ed0f12534c5652d5bcb295130a4042eab98d611c3e8652fe1ecb198718e1dc478b1a9e51c9698615d4c545)
(br 61
(k 8 23 0x25a2ca29cb49a329a5bca095728e9395912d58c7a8d7a422029886b10f2b253c58d012de514868a9172292968d950c3d49313134ca8820cb18a199729d0f4f42d43e8990d90b52bcb10a931c698638a79322a42c44c94e57c264d316a5c87a94f4cc1465aa021ea40a3e12e31ca49552625dc27cb93d45890d10216cd18972c6538468be24220d4f0f5272564ef28a4b418e77a4e1721c62750f5cc25ca90ef244242a39b72ee71c5489924e68ccb95e1213bcc327a1122bc554cd286254488c70af524698931522d4274589472ca4f49397216280a0e0419ea589630ea2548385f0e64c4bb8d912631c244b515207920c29cb12ee58c448931322a46395e1ea40851abe08720ce347d6b)
(k 7 17 0xb193915e51c809731ea38c8394928617e988a4a8a544929312bc5487a962106489450a530c5a89710730e5f898ac610eab82655549c2e45288d16250c9293109958c4394e8793d0419ea60c538418ce2446384b89513298853925132498989523643d4589461222c4518a72d51f))))))
(br 88
(br 172
(k 8 26 0x2ea534c89412f24b4a896516a15e80a9e16a4cc3e97620e6982ed4f16ccd8a7a762029e82bc2a86713e594a887512a16cb9a9e4f4a712121a5f880896a1a7185d93b62c1ecf51272421045f90119a2e4778f52ac49c2d4af0d6244c28a517e16a7a93b0fa264a685a97614e5c965322544a293d50c5ec4ec3ea0e2ecb593905a976b3a1e15653d4b0529392ca2449e9722baa285795614e6689c94514c18a5c8f619a4c83596a0aeaf666cc594f4f4408aeae24845190116a19ac29333d51f)
(br 184
(k 8 25 0x2d6099a1ab589690d5ac52a4a315070bb1dc47939514bd8a729624a9d853a421864e4869de036976929332964b4bd90d47c2965054551c2ce86a0224a4ec86a8608323e2a4539475ad3d077a4a2662bc43420d1f2e40c22e8ee28c478b52ec15e5153927aa394b0ea38c2ecc329a272504a68e34844853b202a7821a51cc314e4847185395e5445ca9e8d815d27ca7ad62ac778770994352514e5048d88f29a236a39012fa484cd055c2651f27c6c8ef12d29d6b09d5f45290129a504909ea24221e2942c99123e485691b23d481)
(k 8 24 0xb3892a7657a426199d2725f4999912ba14a28ea68d92ea868909de14ad49511634954f0bc94aa1841cd48c315620c58d4313e484a6a823bc86925272938be92d1b264462896a0230c9c9852ba488bc8578a5434a8a8a43c50453cae9913163149d94521e544b59256553d12127a204485252a230ab497f1694045a50f0f25f46c99a2e42ea9085d102514be93d1992646c9852ba544878b93d48f89e8968962045494514a50cce9852ce2d2665070b38cd5050d0a909f5a52511b1e45a59110d36449c83b121252fe2a480ad22043d9452665dc8687913a46ca589125a8f870569174504f51722ba664a697d31a514a090728e43d5111f4e565)))
(br 82
(br 178
(k 8 26 0x5e417152cf52d62d44f92d4e4a894919a5754f3562c6b59671225c4998d91325e49f88f1ea20ea586b4941769cab216b3d4b195943c2a258c83a3e29c3594529a364cc95928e43ca4a8609cac628cab9532865a45d95928a8f9710f5524a7a0224a9d88793949c494b8a82172264a912d0c3089404ab0ab5244f90f16349430cbb29a4cc49454a8219a52480959186a785d90f10e23ca18992ae58c808a4a829d82ad6324a5242c6e28d34eca78af0f2b8a1a06191e17e868a315267469a9e25a8f8bb1493bd1b)
(br 160
(k 7 20 0x29e2ecbc8cd33a5cc808a3a9229e52527028c5f8c32d680a9e2ec77a360479c6ba90d12e5f8c315e29c4e8ef2ba8d94917698883959152525430bc889435451470892925f44195713e53d27296534989ea13e17655d6f13b484a795108924420c992929286b52536a654bb85f882122669451ea15290ae22965448d95d15650ca28cd3643d539)
(k 8 28 0x28e2625d9631526141525aa425cc5e5430a7334838a39324fcf52e4d907d634365912fe62c7187aa0e2d44e95133261486a7228614e50cbe98520ea890d43c4c434c7a9970b61e4c596b18a25caf8bf2d29093930c38d2727615d4e5330999764ec48483a8e0e326693a72364b985f93b43ca88a3af23d54d0c32fa41c538d923e4e4c289086c89910a5395624430ca193b5345da0204e97230c628910f24e52127e334a69491214ed7105590f1521e457ab230c309271b2224be93b10d29a524b5a724cca8a8a05788f9ea30ca495621a5d96f1c623e99ab21569390127650d2d10d02a51f0e2364519432ec7195118a404a699916a2442ed21266ac89914e49d4f13905f5474c4c89711ea5bc4850117941c6298511f2fea48e311f50c58d5112153c5c5331862c62446194f4b4a688fa72173404aea1eac84cd1f5144853b52c1c624c55985404a395d1122d45c4718bf4345d92d1de8d925)))
(br 144
(k 6 20 0x85334aa95908d494da830c81274554a48409867a84a9a2a091f2025e4535390f212a548a7a621a92357117e3145c85d)
(br 76
(br 160
(k 7 17 0x16b27a5cc778913351b13d2029d8aaace50c58c46c8149c4949dae221a28683a5a2d641c668af0d2a789290d5142ca5552727a2541569390224cbd97519a2d5590b3a4e9c861861a3634c4188699a41ca18c751c1c68d83a97e0914f4ef13e51c92967286514ac8834c41892ad2727630ccc95d272564a39713d45c54b)
(br 146
(k 0 0 0x0)
(br 150
(k 6 19 0x1dc4185ca0e5d4778689ea2d6578811861724e50d16713a3294f0419722ad4b17b34c4aab210a534a91553065bc99893202544b8a7650c53d1b)
(br 141
(k 5 15 0x4c45f90d2ca364bcaaa34c5597113130ca8842a025cc328ef)
(br 165
(k 5 20 0x4c443d1f2de5f9332aa5dc5494d5647785598e2aaa79510b5404839850b951447d6511f5c49d8c3)
(k 8 27 0x1392e223e30a1723351f0ca19a5a85c8d610a618b4b1643c41d3b4f477ab2172c48ac91f5f407b5649da9a5ac4aa1a1630d14e49f943316535592ba32a879d50ca21ed29b52769882bd2729e0a1a62614b3a8e2546caf65fcaa95d2764f429cb5a1e2e4b8aea58c4f93933a6344e4752ae1e42acd913a0d14e5550ab34c9997516b43cc28634ab2342d57d29aac92716b30c5653b3d41475d43586521e53461ab25555105796b0b958c61ab220e9388f92607b18755c488d314eac90f1262b26383596a23eb18c34e443c8f94318b554bb963152bc887b56434a7893a765c4a8aca0d123e53cbaab24c44c4b50ab4fc47c8695e11f4e45aaca272a893b10f4f4b88a940423e20e434618d12ad5910d5ac22824d1f0ba30cf510f2042bc878f52a24e454a021793564051f27243c618e32aa53d471655f4286879892ca5f4b3a764c545))))))
(k 7 17 0x1a24c44e8cd46c7194318ea08618a594e878405072ac49c9d30a5148d19a31caa92d43425443caf2a45f8c505253d46cca889061a368089e99a59ca18f521a564b514d21e9c8524c318e3d4bc8d917e2bc668a94945c91f))))))
(br 119
(br 141
(k 8 30 0x9e89da625949691f2325242c54f13149c2c4d31413143647190d22a4f42d5310e634cbea6a525570d2574748b12661228f97325a5e45456524253cb483aae22a42c53b18a06cac653cb297e2c44c53b13549c205491d21562a4c504799a5ba82aa8308b5162528938b12e42824d45c83e9b232e8fa62234be92d2e22829d85aaca1351f4b10588c25b8a489da9e99828cb52660c24689b8fa282988b189b162575350d91123a4a513347ccd09b0b5504d12ec2d44e8144b54d4668a50ce09b3645dd1f0a56149689128c1d8398a513247c9d9650a36a44895216a5c89a8a5051b36a08a927625c3386323428c5c9412763e8a78a32c699828c4e96e3d84084694b1dc5c89d146364a987d23e4b42e8a6853c972322dca89414cc519632624dca591f2942d4ab873292364ae9334d4bb0a3314d7)
(br 113
(k 8 30 0x69a8255d4b1562a443937172464a292524e214a492d23e33447d4716b13327ca50b91524d8aba4228e49cb115950c19d5b0968f552c3d8ab29254c4da9a1269a869a761863149a8932861ec538bf1a62c45b85a98e2863f8969461062c4548a313e34c998ce25aad8cd8a30d6a38618a32ad0d1191263d44294927647c4cca51a61a658869a8e4b490852a4e4885889d93146448858a4e4d496a7213216a2ad410830ee528b8a9225a9a84189b0b51fc9f0994e4334d328e2c65546992628c0e6618c72aa2e4b493d22a4849c90a2c507)
(br 105
(k 8 25 0xd22e4448e933a334b99532a2529491323649e93928a11e3a428e1acc30ab2744d82c922126524ad93d12266ab228e988b297613718652a7631c6c8564bb1221b4b90b2a76564b12728c8908f50b65a46c89928a4f49c91a242525410f50cd52ca19732a62245893d2a2514b29494d4294850670f5274638bb18a26a5c8b1454b8a9e614a49a330e574bc8ae8b954c988f50409eaa386c94e292a193318a214aa88d26a504a29635342e45d93b1628f8525651635642ecc314e2929981d53b12a31451496834a32528cd14e16292ae216225a494a49632429d8b5a6a5dcac9316a422a58b362662d2524acaca0ba5c9316344ed551452765653909b28a4c4bc8224a54b48aa8213b484b189f5350d)
(br 97
(k 8 25 0x31c19c2d8c70a549458893086b28bd92d2ec494939634f456c92abe2ca9f8abaa222a35c56cb11762b258ca8a6a4e48688529226a968aaa82058ae69da4e21a56d4d17130a276928c3a9256c9a96329a514a085da5a2147a8a30a326c5384717e49ca54cc565712ed3b2b653c6895d29228c53a325dca29412c621c639392625349f89da4e2149aa9613321a494aa9752ec5f98724e14aa58b10b52ba5d492aae14a2eca08fe28c4ccf517d45456d3518e9082749314a56c5d886a5a24e41d4914928e58d2113d21a9d87496922a4d468891494a58518c73d43d4b108535d43)
(k 8 36 0x14a2ea8c8c72d6624bd9412d25244654b09d1c43594a2545a8d4ac63444b47d2ba5549c93d10d2821f4b10b15453b11924413353cb18e91225dc499495c4b299a04ed65295192e4524c388d0b259c478cd0fa4f4ae89506ba6626ea889ba965249c93d11a5753b2aa58c68ab22a24b54d0589594ccbb8a32822762fd631a233483a4214b2d43382a29d973594c298d2ae574c397912a484cc92d2724f4669554cc92977153112b18d147c58c8f92d2b24853509d11a1726b9790a95051512d1154d42429da1a3454308f88694a9993728253c5052519a344d59752a210ca6a8a11960d31)))))
(br 131
(br 113
(k 8 26 0x6895e8a95b23228ca68d321e0af28229c5a885344be86d10f2a42786349c2bc9329610f2a4688b7296468344ac8952825aca194515b2a4af0d62046294b31c968ae88d0af2649b127049c651a68c9323148a92d24a5c8b28aca8224e92a922320a315e6393312231455ab2494cd10d0c72e51f0b294d282868a2a3e21a92863a321368788794d14e5049989d25a34c4355b52429c5793721e4cc95035a765bc4c94f24e16c9989d2b613e4d95208356d4709388ca1e63a0214e54c5a85513a34d4b10d2ac4894a1492352105b8a0a76b391f1462664f8a92a618327c6198538a664ad9432a618c5496b12251c9b96f14e34caf29643cb14b4518a52fe5c4af92108695e5588728626c31d4b1722deb58d321e51c0a743c869272bd4514727cbb88a8879495149692624e2ac4f99a2b2998d58ee04da1e70c6694f1565792524e4858b16b47d35)
(br 105
(k 7 21 0x28a4351f2a24f4b385ca5a594aa962574bc95527224c47d351454346c84a9ea292b28b94cc3d4a285554f4d5530af1722051514953450c25a3d56710a5a4448d922a2548116751457a822422c43349546424c3d49a92aa59251392640995547508f9ea2e54b13520cc7)
(br 97
(k 8 27 0x4c818c63ab23d4a68a6a4e3d8a30af2ec435491354b418ea6a324842ec35a8218e2eca52b62f61a2939211ae1467a9562f617b1328788d19a1d44798e59c318d712225a5d8bf1564d82ac99033a4e264499712c68695d0da21aa2965564529c53926fc629b535624cd09832324e4c68bb4b426477048ab28084caa24f456453423ca559449d5b0a52042952d165544132879191ecc713907718a96a821275052504c8b916a868489a28aa760630812750d08d0fc3c89116a1b25193515e1363b8f52c44ec1064da5a4e4348a713226a5249d0a524c429271b2334a683385d9554b4499351ea90827aa62fc27461d190b2518a087aa6a5349692110658c4d93e0ce2ca4ea1e13e3c87aaa22722825194d2b24645c855a4e26a878878ab54c2ac7734533)
(k 8 28 0x1dca916725414c9f2769989a99a19ab289a82953347c3a95d2323e8af02948315614a1f42956559c3a5711b226a5c8a093527d3319a2bc5044d533494aca1a29247cb296a16a14aac98e25aa689293529a484ac9195bc27659caa8692725a4a88632f25ac9d05c9514cc9f19a514ae97518e2bc294b543c4cca6863a82a189d935099853434831462d4488b199a2a4b794321e364348b195e484b1099949232484a194a5cc772ca86a762e4b495f28e5e4a79831335ac4d44d0a528e589632862423493a21a6c886aea21a2a95d086544404af0b531d7b09d84e93b29e5ec7721e2345f8d92ba2c5331332e4c18acae61674cd433561331dc9091f2ceb197519a5444b4c715ead84d4952b20fa5493b1335144854316a29249587356334ba9512ba58c63a960a2a66154439632e4d1))))
(br 105
(k 5 19 0x1352368f8b399a8693710e51c434c72a6534a089b1222b2908b914e2648a93f)
(br 161
(k 8 32 0x1d4043a6a5785189b24a2045a85ca6a086528b286929a2046b0b552c6898e18e629c620cbd852a760ce3649917229a428f527621c2e98e0c75eca693b2bc26ca309614e4d46c90218e5a85788d2ec2ec20cd109c176468992a252c4884c9a231429c9d0c72d45189e0c39361c4518af2964ec26c6b0ce6394a14a2a6b59c61a20d6638bb06b2bcb18359c6b384d80ec9b31c132359a221a5a86395e9f9860c71761aca38670e61fc3d8b530c4184d95e0d930ca70af2443d4a318a3181b29a9452924cc4e94e224234b924e20cad93b18a2ec6d0d126a1327a94d14a364bf13f1ea31426caf1a2214a49272623649d92a0da09930cd91ea588718c70991ac928a99452c6b28b514e1c65c85391a10a5189a9622fc6c93b2a50f24235ca08ab)
(br 147
(k 7 27 0x8788543c5793d2c659c9cab6454a08594a92e69f88d8b290aa586d1622824a887887a1aab8f50a995e9a89aa5a2029d9c626a31c5391b2f65ac9993b16a23c2d54129a1365f9a231657a1e20c6288d97e52c5a92526a2c44d4f52d64ec998d925a23c3197b28230ca313b27c65cac9ae53c908ab)
(br 138
(k 7 31 0x5789a87321e4c8264b95fccd98d2e214b4d4c313f5542bd3b28246c1328da027184d4e32365185a9020b5a7e1e48c98528a2e44a95338c9a9672422ac8f922157564a994b30a574ce9652e21b44a8c32762dce32646889d10209d43cb894b1862e4639011229a8970e34cc4d4a31b22fc5593618ea78879ea35c588bb)
(br 144
(k 5 13 0x26630c9c8cd2c446c4ed41136868b929a4c49a8a6a024fc3f8c7)
(br 99
(k 7 20 0x4c84ca969a99a62c6888718a2a44d4b900f98b52cada620c3534549491722048515b1366686b1724d4b28b5a8a29a34ae65241c8c32bc2e44a8b509b10a2045a9867a9c62ed0f2ce5349a80e5734dc628b2a1a0629289c88637e2a8b385b2bc30c5395b5250f14921a16a30c539534c42252510f13c75056c792ca8794d0864fc57a322b230ca8a7655ca529e4b455941)
(br 104
(k 7 29 0x26cf562ccf9772ae6544894506b1ea13686ab21ec9b95b23653426a4d90d18651ca58812b65250f2722dce329a2d44b8a32a62fd3113f24c18646d0f4049682eaac9652651910d47c464ab0b550446d4f098a9a4cc9294511e27c439651ea2e4ac8c31062acb38b512e9d8bb)
(br 85
(k 5 14 0x1c56343415eaea8a274408a924a2e49894b27652448933)
(k 8 28 0x40426254a7e13b5944eca9172a489d85aa9248848aba2aa5756328e21a51d3546c4353924a21a4189dace15715e869372964f8135264af0891f44d4a71252fc6288138c5a8bb15335c35c749252369984c94606b8af2a68d8999c69a89aafa1a44292a12a2ecd91352c42749a88518a534588b524a58c9faca3167a8ab824c578f54d46b0a88b92024f5352963149b07aa6aa48a48c59ea9985889d16a2e47b3362ec266a5a9a10e2bc4b9670b6214628bf28c9f1252624d416cf515e55c2bc6b2a621c4b98611b16aa49452724f4418991869d829d1b2a620cb282bca494a2644c4a70c328c28d792d66b8a9a6a4945351b2326f4668a7172254bc8b532a614519ae494aa93926a514b1a6623658835d1b2fc4f83349b0cd494ad8ada92162618ab95b4c44c431a3671856d5709b62cb99490995ac5a8b917e364294d72f62ed6704da622b614a5aa764d45396328a28d374350f)))))))))))))))))
(br 133
(br 97
(br 131
(br 117
(br 134
(k 8 23 0xa12e47494953c46ca3052a92b78a48408bb28e22ce924c53d7f0e9172af87493e15512227ce94fc4fc589432ce57c499811ac4fca189aa824387499a2fc4ec2ca999d227c5f90a1413a44cc5f96f29a5897528a624669432a21d2a4ae628211e468528b14d42455513e2ed610a4a6650474a4228a4545f8b12425257909aa2a26a8dad222a29290965564584aa89da6a454a298d2429382f25f8ab0ac8ea4d43e96224c5e46110a2dc3b871264628589022845285297228e24c508b114a2044787713e519610b9484554a0a922ed2d)
(br 104
(k 7 27 0x12f5249392d14219ab481723294f5647a89393a15aa08a128625eb49510bf46c2829793b0f249d152642929789aaaa1ac3d54d0b24cca88930cd56421c9d0f250cbc8bf0bf46c428ad1423a8b391b2b249c8d0bf1d45189918e5b46696129e939571822ec5384c95a27459c5f8b662ca184caaa5e449c8d2d23d44994d40428521)
(br 99
(k 7 26 0x9393f0fa24e29aaf88b2b24f5290ce29c608ab0baa49571292d50110133459c8d13f2b2234b699d3165bcb99672c255cadae22529d83353f2b21f4b996d2b648452ac650c23423d432765d850a2a22a5c80f2a488d22a5049f25e8b89793216a285551012862b2908592aa2844693d22a334ad)
(br 95
(k 6 26 0x2522b21a49d0a524455a925942957f19a5c4244b515a1c45c8969325844b44caaa4f83a8ba56c295471621622695d13f3167a8c8a8626a8d915)
(br 139
(k 8 25 0x147454ae9452b2334429211424cc4992d0db91eb18ad30e16251c568a114a3349092d126234670d610658c2d83330e17c5594711a9f890b3e5fc11e96abe4a452432a96ab22d4b48e92765c4b28485472e65c5351354545240f45394526a52852ab224c5d9692425b52907d26a6681aaaa22a142948ac94e2743596d12d59c5c9324f811a4f8bb14e9a91508b4b4a49290a64385249f12f244524bb28e13ab38a795a46c13e9aa762ce29230a660c2968948499493a49a92d2b2908978a7a524d453c851215244d5675a42945252f07d4a44a4e91623348d89790e4ec29d335fc810ad0e92d4488d310607525e9a92d0f24849704596a4383a4a529c534a10a508f1769a97213228e9a91a24221c3c98a12f4d44855533429e4f8bb25e2646295b4a477)
(k 8 28 0x19a3045c87d3166fcb589335e5c4aeafe5c42e8810ab62c4887d1722c67493b2da4cc4ca7e294a8810a29c7a98b0ee9f8bb07923c4e9274a42ea9e2529794107487d5fcb893d2b22449a9691755cc5949aa82174aa8ad172a48ab861ce92f24bc4e8972be5ccc690117694a9a16e5c45593325e54456829d2953c9a897176534a0973126555451270b74f4b58a1276174b69551325d4b9a5a0a54d56107728c3a4ac8b927e53c14a9aa9257ca68851425fd6704596a4bc4ea2a172a385292714327a9488714f23cce8772b24d4c795f27e2b24a49e85697251c2525293e2b2aaa5a2b24a44a4a12145543152d50450d6f1552b297824e27d4d11e24e3081e52910a5e4afb0a11eac9c11464fc56d632941d5411412b423c94a2a1765c95552429c4289f23521))))))
(br 113
(br 99
(k 7 22 0x2645048f1bcb72da1e48a9452e625c3e8994a49184c94e4f9271451491d53509e93eac85092323428660cb68cd25a09f2148a9020ea38866932948948b644caa9412b44b4c109924249c969432c65c83989d897ac649c3a9611323c8aca263349a90d2942c69689e92d282938a6aae50c25eaf96f2ae24c4f95529a50d491235744a4cd15948501)
(k 8 23 0xd925c46c165594849d89e90e44c4fd1508b1e4918b9123264979812764b4c28b528a5889913b4545556527a5045690149c21aa08da236ae8aa92f1162ac812ee5f4b695930a1dc2acb510a1e4508b94854909712d49ca788d13246ca293b1275245c9474d41632aa11aa094e48c244a117222a5688096e93866a366882ad411812b2654bc9710b55a42d4b10f20fc5ca421a22d2aaa6a264afaae0c54842e48d090ab25149d9154d49792327c4bc4b9010f255c8991b29424c4f97f2be264529432762b46689089d99a264ad94911e294438b1336634a191b24e4b84f49f14a5fc9197329256ca18b124e9a92f1b230529))
(br 105
(br 104
(k 7 23 0x15629c12c992d22b4508b90851424684cab611ab08509572024cd4f12d5b410eb38bb3d44d4a7aea25ea48ac88f1ea2e4808f225a28e9a9492aa2b4a315525a4d52b05b9325f89aa361694d4ac99a05d9eaa0a26046ab29aa4206929c8d9330e622cba8bf1462eca489d15a1e45c8a125648515)
(br 99
(k 7 29 0x16b126304bc97711e29c11a7a8ea949811b21a42844989e2568b855a9a1743e90d03a85508222c9595a968b2a4615ab6859c91a5e25252496a5652813c5188f4a4990ad44c1bc47a021412655512b12b3d5350ad12d4a52113f27a1748a8478b722a979132824843b92312e5349a8990d24343e8931b20faaaab209929cb9)
(br 134
(k 7 21 0x1dc36422d2b2c42c4a70a28ee1bd350772dc5282948b23c504ac9452fc978508509494d42849d2ca1c4608cd1352e46292d10a3646d13326a46c908cd27e2b296945282214b2949554919b22e2508a72ca4b42a8cd2d223c6086518a1429a88513528aa48514bb2e23a4328852342eca509711e348b888f2aa3345d893244364c092d4ac81)
(br 139
(k 8 26 0x53c5683587e61c53d5915625cbf95f176684c79551221624552115f1325bc9997324c162908ba14953d1b0990992c52d12919a2e4af8ab12e24c2b55913f4857d14f0be4cca496f126162ac8b91762ad3513f13229e9aa8e4ac08e588969b22148a8ad12d2c29f9491612341dd2109957c4fd291562ec5084b8be14217cb189110a2b489a9e0be3383997b21c15a2c4bf19a44cb382ca8e4d52b22c17ca525e02321c4bca112622c4849711a1763b866a362949985d96e2928089fa8e2fe29e5b841ace4cc4b8acaaa28a2dd0117c55c96a261452822fa562ce55410e14a749424fc97a9e244958cd4d481)
(k 7 20 0x2529f8832fe1ac25c968ba48c23827e4b9622dc52425a6296d4a4aa9131572925a5592043148f1291024685c86338214246896b2a28c4994a9088a91327a28c5682e9294b4ae94911e2147a97e0932fc24ce912e19c4092314a5043a4772645343ca9eb988713f11eab83f0de2acb492f0814b4bf96f17e2647a9452929a965)))))
(br 99
(br 148
(br 128
(k 7 18 0x4d44f4f5282574b68b507aa5a978509671562ec129910a21145b9570d6a2847ab208125655c5b9ea2d4ad0daac69083c92113c4994933229d2f22e2ce2284111630a91890a562b29a94328212e23c9595930224c4589f2ca3d44c9465285a84f9ea48c9789b1762945389716e1d4cd)
(br 93
(k 6 15 0x2983b14a6693e1423b94307e19a2f80a6529154bc669462425b84b92326c27c28c8d13625ca712f2c6b789795a1151025088b2ae2b49195926a4848f)
(br 149
(k 7 25 0x167276508d906b1bcb987712e1643e9b32d69788b1354f414a9793d26a5ac990348d66084bc6b2d427c0a2358de524ab9731325689796328a4f4a709f48c12e29cb59154bd5f14509f58cd592326a604b99492ae22daf1452de2c69f95726a48d430a50469ea6844c8a314a0d6a290214a5392306b1469a99a0a50992d48a9350a33d4a113650cb692324c2925cd6316350d21)
(k 8 24 0x3c89e942246538710a1164294538fa2e65a83c8ae09b294b19731326c8668a6046a8a5fc9696508a9e8f50810d25a8cd0f52ac59c7d071564234ca88f2945c57315945c16abf93533a3345fcc149c6b0cd0cd0f2b3ada16a5249e92726a9083347d167294a308f282285672be5ccae8c195d4ec5ad4922e6045252707a95b2ca1c9732beb18d651428d1516755c5643a98116a184a2a7a2b290827c3a86159cad92f116668ab83c83c91e1c8a32421c41553d22a3344f5451165041d4c15e491823c2c8f21dc4094e09f11e22c6699d0b20fc204771ac8b8abaf248c60ada0a159c992b44b45196f28a2d4b18b194e48d43))))
(br 86
(k 5 17 0x594792949d93d13e264aa81bc7711c2145909923c525150610fc44c9091a0ea268959ea14a5c8a1)
(k 8 25 0x5654d12f4b49d89e82ed675345a86b1592942956d2c20acafe93a924f84bd2d45c0a149d4d33411e5297144c5244fd7948413e409272f250cae92321a27a46860932484294b51a2a08ab9732763d4185890b9364a087a8ea4fc4bdb30a129440852852a823052d13f27a3c896a9225ab797d0b9149295214ac29a4fca0827a5a514990851e4a48bb242aa81463a932364508b92422eca484096a4ad151671464ac8b84b56712e22cab94d2466c9024aca52ba2262f8592d214a3c8408de256a485246948425ea094924244caa897a8a3449f052a9a5093d19a2425a8c14040ab5148b91a49cc48b293d5245a89e8ea16949d551492941d49e93214122e24c919874bd0112712740486840ae245ca18992aaac8cc96917224c2ed5916727c3783c8d62aa7a897ae6478278b7a565542f89f17623ca30a10934052102849f2345a95114a264cd01d46927c3c8b90de5244783a93d49c4fd154ed35)))
(k 8 32 0x24e9a92d2924cc4292b28e2345584a4974fc5684b8de13325cc50832dc48c93ace554b496b2e65ecab9470d24fd3512209193319cc791528e9a95613a284970a30d2ae851a421424984cd352dc4ccd594e1465684044b902284c509493a1e419a94ace284538c54ac14e28d410a34a5631413649f09f92e12eaf8e610e0de5196216a3149a880a528d856c6684393e2045556f08d57ca28b189e939210be1bcb894112151c9692314626a95860a6613f524b38cd26a2c51b0b15e42345189713e6ca1a12e093a6a1c49d1ea56c899631b23a947236174564b119a2d4bf04094e1e426a1e45593e5182d8e620c28427cab21c1e45f0de2826c8538751563b8ad0692fc4d51b0cd2dcd1)))))
(br 117
(br 139
(k 7 20 0x1e42cd352827a97f11a12e588a394912e2443d55753c525450b145493a9a74a6a52446c8d31a5fca2874a822941661fd5514e4cc9f96214f16253ac62cea382e54b2c2524c597f2e696a1a0b50693045593e25c7aa522ec2c4948b31421428692715a6685d89d12e978629292829089394726a25cb793b25e3a49090e28e554c7)
(br 93
(k 5 15 0x11e444909731d268cbd863206434948771061bc4f94f)
(br 99
(k 8 28 0x2825689093514348c8a94e2420ce808ad1ea4ec9794a13f07927c4c8770c2b389695a88891aae286948608a0afe554888ab93221a2983fa8e4a52712f27a4f88f28a22c9693f2be454939010f54c4ad1261dc4b96919a1f42b4a70933441ea569820f225aa49212464c4a109e9232424549f2e42e428aaa20251c9888093149c3f85f27e4c8404a513d27e1dc9188d2ae65c4bd312e6214ad9270f221c8a9212844c87d18225c2345295b2ae538a4a86949c602d481404ab88f13229c2797327e435272e2554b3)
(br 161
(k 5 13 0x11b292444ac98d22a4c490963088a7ea783aa8e29494897)
(br 75
(k 7 21 0x26a528b1484bf142594ab89927646c8a92953c328f527a20cad8558532b629e1dc56cd392f076554af8872fd030a711eb982c4bf4f41dc810bf20c282818b521a21c429492524448b14f14cc795f29c418bd89e21c5593b2de4bc3188b0bf5cd4706d10d102a78670a62e4b702996e5bc1dcbf11657c9e95738c101265551421bc4685096e59a4e1492422940eaa49214045990d2525f893a223d4178931462849d9570ae1fc7193e24240d71)
(br 95
(br 152
(k 6 23 0x14e1e46894716e27cb38e32e62ac9f89a82aaac93a3a85d1352d45b9472645fccd1725141748549c6291b1ea58c8a82929f9ea948ad)
(br 147
(k 8 33 0x4f93a1164897315628c2985b872184538774442e8cd18a13e264a506714651c630991d42f23a8da4f4ad851c9938c264b32821c43c810d5546d29e165592d2588435554849481e4750b213a588b3106146318a490e69c244ab09a8d2a08ac8e22d45052d092097aaa9a94514f5045a96d2ca2063b9325a4525294041328092d12d434d102654709d27c3a96122a868a694a1229088b0da524598711a24a43c941214294ad09129213ea6899080ab6524b096f1661dcba9b92964bc4f840d012c21f45c915162a788315b534b393f23621ca3a6a4a4e9)
(k 7 28 0xdc82944c8b917f40ca685c89144429a1a0a526a969612925aca38b758c2459711153cb88ad0e21e497a7e5cc484e32b61dd3f16e28c60c8711e644a095d0fe5449a9210ba1b4458c51664b4af9694f40912824d4b896d1724c8792c238c9795b4fc8189fa7a2b4a78b52c40d61c47194b2de4ccaf95d2424b4a497327d290a4a52294869d218b51c4392f2aa2b4368b126a6047a9632524b51b036ace2524fa024540854b49aa7e1d4d1)))
(br 163
(k 7 24 0x4ca9e48c5b98131e6b45083798f15b1dcb08a125a8694b0a093553d3d14f524344ab13e08514c509972fe1acb08ad10663cb995713e7480ee81b2a3444194940426686abe26210a869c608140c3b91127e27d2129c3193b10e2429788b)
(k 8 31 0x9a90d2222b54f1624848f5244e93d11a204948b1242134c38a1222242558868a613e48477121214a28b390d26a668869462ca142809821a22644e9c61a256860c4047315a0ecd798753caa84e8de28c2983f29a2ac35a062be2dc56ab615552c5fc688f2252668b1111484555031d29f94e0908d124460899162334968a30a614f06727d730a6534478ab40c2646b12d206ad8909c653866a2222c7f01ac5389927c268ab5fc27c770ab4fc588831c6206479110a156c40c42851554274ad2cc01e4e3292479114d49f894afe4f8c54bc24252c9f58c2fe0bf8814b4a70ee2cc468a316a2c4428a159c9d921222132344888b32b44590349c8704f48f1ea4849f93e4a45895b26631571))))))))
(br 113
(br 135
(br 104
(k 5 21 0xc72865848d85919c3988b22a544a78b30f25089d06952421cd94d44889190a1325c8ad)
(br 99
(k 8 25 0xb28265652626054d24e2567a8791b2524264c12022b43644c9492944f54522a29617224cb48d90652564ca5e21c0d295b022e68a8b0a8613224c6c81a9432e56b1b922ab289797f11e93834a929a829c3799d16b4bca112f29460d812b225e4985cd356bc3044112f45452487049a02b28a592f33421cb3a462ba2956d14b24e58c850c394e5b4cb97f306284b599d22a9f8284c3945534a899d27e1e44c52f4ac4c4b58a125e6ca520a19729e96b1325948728e1242896f2fa5d42e5352d25745295514e9789594d3342b46313d5b421ca68ad52438aa4a9613d4ad290992b29187aa2a49d11)
(br 89
(k 7 19 0x1264c46c8f52c25548085f95753ca185d16917236494961292454a18a1a9e9a89497718a2e2aa95f1225648096211e21c9495d1722352307f07f3652713d13219a94943122564b692744449c9494f2225248a93109eaae2aea78cd16a3049899711649ca48934d425c25d111720e6ab94950d2b13d55d2b1261bcb997b2465149897f32646ca188d16221d8708f29430442888a521822c48108d2642c491067524334a5099274a7)
(k 8 29 0xb58bf32e4a46c8a78ba89d2d2b38932ee57c9f96334e1ea889622442c4c116a52409769c674f43f8ad0ae2eebf98714a196a697d0f2614ba92f1961b25fa5625eb88f5202584aa9491234f4438b911a52c48c988b90f23d4a70931ea2e44289130a5249ea8a29eb28292594852aa157264319ea9e94f0f54c4274cb1263642d49736e29429d975644a51507119a10e25c670670f22fc991424a440825c66aae5285f91614e478d892f2922fccb96a14e25c9312917e65a6a0b5a629a96d10a244ae8b49791675653d2c2086a48b929e25c45a8e0f54d49e8b9116454bc9491492446c85712b4a44b812e45452a6aab8cb11e3d4cb89136e69cc3a9e51ca59232b28893e16919d27))))
(br 99
(br 151
(br 128
(k 6 19 0x13d16e2949895b4a45cc990a716c64d5f09948c3d5591a252c4984ca1a14d55d2b052a826c84a52d16e24ca689f21a3445a8c1256545491634841b2939572e22c6a095129628a9694925648535)
(br 86
(k 7 24 0x1432924b4ad871226454959ea2849e9310873342294504a48123cab8d15641bc8887e25230e3a8fe1a21ea94a820432ae9494124230a959490e644c4397308148ca593e0f54a4509232ca2143d4919151a221595159444ad8bf8822e2898acade50c10c2dd295248d0a113b3348893213e23c469411822646894e22228e4697203525aa492324e514988aeac64fc2e51308a2bec294709f4aca5)
(k 8 24 0x24c2e87714a2149184310e0ea5345284090a4454714d28221ca4853a5248cac853a963644287319c2465389490a6689497324e44c9d8f52ca17451ca510a5e42c9412b21c4b508714e5c807552d350de21c42ad2364c39792be564a08b95541f453867102344608b72e223c7f0a126c2464aca7086554479131821424ac790b507c1749b05d0791d4b70c38ea5282e92b09b2d47f0a121c5c9323588f0ce1fc4d85d2920e66c88526a0fe2143391a52c2d45285d07c2d452ae6282295230b70fa4f41363aa6a3c837a260362951103a8ba3649910e0ba1424c88711a4446c8790a1214cd0b19426884ac498f228e1882791e2962346713d4b4a703191a5cc9d8872be0fe52873296264538b52e49f)))
(br 136
(k 5 16 0x9390d2865fcb19552761b24f52d14755ca4827c854847a9150674d428e37a562963f929)
(br 147
(k 8 18 0x2aa0b714d2044282b11a3a93b07f2656f25229c5044d52911a0ea5289f9325349d85547f5246757303fa0286afe15aa384c96a8994a264608aca468088d11369c55d4d14748456d3f27626a9482dc7529a1bc2654128a215550a290a2625095a4788f20251cd7afe4fc378b91662b440498a5221c1bc5bc8f226252d197908f264a108e21a4d49ea4610e4b8a608f2942848728e29c4c8528ba56c5147917f33440452aca2028694d101282aa852aaeaf85fd5f0de5052b)
(k 8 31 0x47a26246b38b5a56574565572922b29d96313d4b423521045a562c690a6a29a1b2c792d2be554a19492764d5650b894b59caba524ec6b0d225c59ccd0cd48cb095b2d23645c85d242226a690d08d51c1aca5171242a18ac89ea529880752b53d1666d4608a54a4319512c22e2a193b2621f49089728e44c791231474f53508155413eaf97116748caa9321ea262aaa2a0b50973d5291491ea614a195528e9e8948ea2429d9131292949694122a19a6ca569f84f44a54b0ba44c959554fc4fc3326a4540cd1872b4b195114a949611b2052a193531e69c2e89928251ca5a7e454aa90121a25a89b5e256cd822d2b57c4ac872ae5cd7f))))
(br 91
(k 7 24 0x4b898a764a52110a2b42b293a8e5c428290901524811722646c95d17e27a2464844c5131962849d94b27cb18d92369f8a383389b14e2741a4aa85396216a3b8ea177364990770fc1dc8f49c2647f14912e2646c9410875a428477404202274d91625f8d4ae227e4fa1a101204b1a42a79870da5acbc9952da514528b91323d4ae8771b252c8daae04ca022742b47349cb307f1590fe2349691328e5252716627c5c9a20a6ac69f90d2024a4c1)
(k 8 21 0xb39210f22b44884ca562e44b45b0fe24cbb8270ae12b2650d12b2cc25a9590d23632c7a9621414ac9695913e4d49091b1133d46594912b4a49709493e2cca514d12b4442ac6c8b94d4b1859a022b443495a5a4f42cd4109929a4d45c8b52824f56503f9b24f43c89d15a164a09732ca3a81b24e9450fa3345ca6a36848a922929488890d11123d2103b9626585992b295270589212448091125206f17e9387f3347a9712ba11a4445092d252295490b31a29a83a86890260943068922292608a5132334a39294ac20468a3619a0cd2149aaca1226588d96212e4984c9424b42fd4914516260a1a1a20ea2148122a079564969494d45f8991722945993a27ca712d0da2344c8ce1fc8a92d24628e25a8d8499324450d077574b8886a022b4a72521151dcd9111304524688930ee29e508a50f22c42222fd0d2645c893915365350a48a12222fc9693f0f22e49494e9089f16a4ad2f))))
(br 129
(br 135
(br 136
(k 7 17 0xb94acbb93317e5b45e45ca9e62452852ad2167534ce8652c22fcd90b529e31cb29832a258cab93b5642d29594b266594c5058d2b2ee9794f29651d5512b32c4bc65d4f2e655cb1979266594a394b2b259d490d92769389913e334284b112e624ce8d90b12cc364cb0aa93e9789397e1722d24c8fa0a353ca6a929589e94f16664cb596119652431ae623d35)
(br 152
(br 157
(k 4 9 0x525772929a92f31e0b94ad7d29651c47959)
(br 211
(k 6 15 0x9953c5994b27a5ccb696b2c229e5f8590bf19a514939330d24f44f56707e33259c5f97d13e97a5625e2fcd914914a2ba6c91a2babc8cb)
(br 196
(k 7 27 0x95847a9e6e46693f296704bc96b2d26545f945264654a753c60c5caa22aab184cb16132a28a79364fc6694b29a24ebf84c98e51c132a791e1272d65454f316ac891ac22de53ca294719a52d730518b928ea894d19a585b912725659825e50973545694d4654d11590a325e1e49f947296544c18c52aa344b596d2d240ace17e6584d54f1465e460a9212b53d7d)
(k 8 26 0xa78a724e28ca592f04096b14659c3e8972ee4c8b34ace48aeaf258414aaeae61b24689792752465859c93932294668a32d61ac6392f0a393252c9f9cb37227c4694f1222e4368590c652493868aaa60ca7196ac865c9916b574b092729c3787f28a32d2b17236448d592925bc27a16a2e559146939870c65ac2b2919961721f866a56a78d799539e29e5199336e5ac458978d671c870b59465644f88731e4bc970872cc53d4b2ee4fc53d470cd0994bc4f4b90b9364a495929651c4798e9a8164529752a24ccaa94b29e21c5c85d2da60d5912614a958d902e4a295549c9f0ae5dc5a89592e30e49d2f17f1b2294b097316aa686c8b92d22e8202b593219c3c8d921c09727c9782754f11658d6b155364658c8a9a9398b10e5dca8ab252c9fa6a0b2be84d5275240cb53c438b9ac660427d6129a22c4bcba9611969597712e514a593f4d422d670c512f2d55d0a55f4665690a552469155344bf))))
(br 154
(br 149
(k 7 20 0x13d17229c4f54d0c65545185a53d2e213e404bfa9a202a28c5aa24c8c58f51723c97709925c5159d06698e6c829d552fc29a53a9e29a2646c90149c2d25c4bb9272aa3d43a9326748089d1f4364cb03a8c75c4ce8a5142a48b48ba8cd31ca494f12e2c53b0f51721729d94531213e6c9772de31ca49331962fcb3)
(k 8 30 0x2aa52c5d52707d48c9e87925e809450b993b4f42fc8082d52708b06927501264538cd13d2049f8d95542443ab3a29e3e843a46ac8ac92f2e42fca79af382674aa8ac9b23343e8a158427a5dd232aaa885fad222e52c9797f14629ea689994b29e5993b5242ae2c44393b2cc9f8b094d45d5935e554509911173166bc508f23062fca29552e4595b7159524cf9511af17e21cbf8a752c33a8b97f3226bc2b8a72ae52d972ee61d4f0c1afe998a4b2617e3588b8bf26c64c5f99a5ac29ca30a74f4117275732a22c4668974bca39ea0b199d1d47a97727e55ca48c111a5c45898b166ac969306658c7))
(k 7 27 0xac829c2ccf548cc389730a55c9d9691231a45647a8590ba2b45c93b4bc938b194f24e204c516a588c712727c0ceac92b2d25f9650688c599a2740e5671465f8c728a2d42fc654bcaf8b2aae1a2598b3aba26ca682fd6712c14e5145a94d59c8128e0caa7ab24ec075565673522b45c8b52f2544a289f9a31721b46895d2a2a7a461662b42ccf52764cc18d2f2c448d2b08128a31c9326428549))))
(br 139
(br 99
(k 3 2 0xada6a80921)
(br 128
(k 8 26 0x25e39e4bd352c22c4a582aa409594bc608ad17e5e4504e91423144bcb129a5fcbf2d49d13e17c3e87498214e5094d1215dcd78bb12f2ba4b8538c192eab8b28bf34c2fcd94d42fc4b8a12ca5bca08b4a960c6b185bd7d2b274cb689d2ca9389a9165e46294a14a1d25548146d4f0a51734d4b302b49d19a22cb315725c2c4afa5e23c60a6610e0972052f2b26b4bb98532a2b25558912f2c4468484ac9552f29796f534505a11551592824cd495f44cd4b2c224eb2ace24c242a7847a4ea3811e8da825b4b095534265c4c93324e2c4499472de5fc2c5354ec49c11e2faba8c128222c9712758c23d9b08d2b23f87d2e611ebf8a78ee61ca586b3269a8ad0bf2cc25d5f2365bd5b1352ae0a54d4698cd18a2b5752aa4cd45)
(k 7 36 0x5f93e2922654953c4987f27622c2e86b10e25c594cd3d4a08bfb561dc9385f9722d45082654f1666c81acf52943d5690f526c9f14956c29653a8e17eb0a6a2aab389a82fcd953ca0a9a17258c6454f142488aaa8a13e1823d54f2345d8ad16318a908b1)))
(br 99
(br 89
(k 3 5 0x5052b2465cc55899)
(br 71
(k 5 15 0x24649c02d5b0751ac9094e2021f8ad2222ec2893b10e27cb795f)
(br 154
(k 7 26 0x558558b89315344b84903b94a4c94214a3e95558cb494728a5f451d510aa104a706b136608529ea09b264b54bc1dc5397d0d61d48897127a3043e8f227a19c5d9511ea5143f85f0f24385cc1d45389b10e5584da462d52f0be1accd1470fa294609812b65dc7a9462a25154912f2d61ac6c9729592d276564a592109b0a32fe9596b31e4bd27)
(k 8 30 0x21a4c8ad2ee5547a9454bca484ca5a52cab8a090149ccf97f0ad4445c94e14615d30e1c41d48d1a234c538cd5a4568469829795106685094a989892e2434d90611b2525110a6ad221cbb95f12e28c568888d9524b3ad6149142528f203a94d28a98885182202a893d16a5c429c4f0ee918a52d21f4234d303e18948c471b2b1a5e0ea4343f2b61634c57725a0a6cf93b1412768883eabe25eb585f26429a24c3f95f0fa17c992c2136284d92fa132b895b29214696afe07aa8eb494955c294445491324f4a286ca8293829d2f2e52b04352f2965044f94e3d5650868f50c14043396b1461fcbf94b2aa5399f2ae5bc5a8b92be2ed59))))
(br 95
(br 147
(br 136
(k 6 16 0x122a68aaa6a334c19212ee6349696715509d18aa689f9b2172969412fa48424462a929584cc9f5944fc532b213e9784b41f56c524ad)
(br 86
(k 2 1 0x588a5)
(br 82
(k 6 14 0x2928084e93e5cca28d5a422c63a880a8212e4048684a242ad8bea6a08d9328080f93e56ca714929a2ca31aee2825245594d2cc0723a4535496952b)
(br 164
(k 5 14 0x1e4ac96360cb096525a5a49f33a1842c8d1aaa2ac3e8e9)
(br 88
(k 6 20 0x43460c974044e87d1725846c8749225a4598ab27e2c24ad4d4d45352d1014845645593f29a2025ab0a202a28274458ab4d43c92d2364fc3a5632be4846d13d256404c5)
(k 8 28 0x3893a3645187e4acbb85194e1dc4585a8b21227482369e90d282488d9262624518610b21c4ba96515666847ad21f42626693d13a21a4c42e84c58904e8d90fc054a75644f56513d6049d0fe4b43c88b0b25946054f404554b9aee2eead96909f1562ea6a0c6258ea0b99770b26441995b4d45382a12cbc85d2d2694598ca0b294e56cbb8871164349694d146ac8b3165174d10e921a1958514d2aa28c9984ea7a344d090d30a4b48093f075504d395f4ac2020e4b987f12e5dcad8ea0ea95825aaa124b38519553343449a8baba89aa8a13a6145150d1a24289f93d13509583e8685312c428458ee21c1c8bcaca13e1885d0912028d8b9a825a93216a29c5584899a6249587d07d3a46f04f849564a29552ce0e41ac852e433427c9d2ca4349594d2b629cc48ab2d2be8c5))))))
(br 141
(k 5 19 0x52880a9a52ace25c2c8872fe15a888f54bc4d88b0da2cc0ee2952f1ea588b3a5a26258d351961314d55b)
(br 154
(k 7 22 0x4cc751625249e97f0d30a314a29c2c64393a2ac25c7d0975a458b0e0eeb787f16a0dc92ec39725242c5454ac1622952165d2f03a875484e912e65c4e945075162ac83ab263648685552b5f45c8330b25248893f4bc5988b2442aaac9492564052d)
(k 8 26 0xa5534484969492da514589772ce28a2944f94d163484b083452f554b6888a9e364910b112d2950112f12f53d33434568809d23d4266565331565acb993e2c51112613e2e94d28269c809812da3d4a29630ea57ca592d4f41d2565012d234c5c84fa7e24c4395515a4cca0a6256c69c07929c518910fe528b12e24f52f14114eb583a46cace5246f09134258c378850a529c1f8cb2e227c458ee0a6aee979260b118a1e4909312aa2d451ace5345388e14a2b84bc9914e59cb48cb16b174a48b921c2faa89912821b2aa9492ba0c6909334444f4a6ada0b24c49e97314d16aae86d2d62624bca49691315ad3f02952f18ca70889621f89792618a29cc489f2922e449a8a60427e48449945222a692d5dc0f2c386d28c5a56d1964b83a5212d610eb19552c25449993d3025b45c94925aafa561714bc09f4449ea5ea799b31a5fc21cab3025dc3a95f1262947496d1ea514b18a5a024c597))))
(br 202
(k 8 26 0x658978a6ac65141d48086f554cface0bda0260dd31621829996b2e64f43788f236594b592e1643690d29a344294ba9652d6918b319c12e8085e2aac68c487958c2c4a0ad24454f15556c0ea30a1643e92118c1f5af03b4040ee4c8b6132918265590fa614509111b418cd153c48c8708f32c2c49ea7e2ad4701caaa26a434518ab246304a38b3162ac89aaea2aa428aaaf229a628ac92d5942445994a12288afe14f1d46283c94a2343345091126460843ad24f8a295a13229abf8b4a9e25d2b12f2aa56c4d8a389e959244a295519625e4d84891ea78450a79224683f1213144387f10a14f18a514a08ce404429553341962146716621c6293e00a5596653521a164428452641e4a313546c26a3a9822b4e9)
(br 67
(k 6 16 0xbea02a695516261d673363765582d8d625ecf8aca8e2cc594ad2220e64f8b199613e9584c8b19221569592328e60d3f)
(br 159
(k 6 20 0x1322c46897d564bc89931252488945244264c10748c5564c49791635a452945222669410ab4c46e4ad12e1d2a385694f60c27a55a560de5655b)
(k 8 25 0xce264d7a022b48d91126a534505630ad13e514aa99b68c535bf155079404b1b2e1af4bc5c9352924e99f16b4ac4d42cc4fa9a13eac8a6aaa2b488afe13e60819cab16666c8f28e06b1335fc668d21643c8e930e6581bc7f56c2faa38a68de0b61654bd83222535af03792f61c0b37e09d1bd6718518219c589420de5984889f15a6149582da0246c338b333419a9e03fab2bf94f2f22cc509212ce1470d18ea4f8b3142344bca9a5cc5584c90a29ea096718a515310b30a6a8eac8cb2ce8684f4a789a93a294be8a16e4908cd1d2314b0a021565c8a795a09153d8f48c48cb3829e3a8c533e5155b2ce4b54d30615b6bc9192d2369a8a095a2b6888cb2565184c4298beab6a798f15629e405a90b5a9ec2830450a9e9e8a7b2e29e4056703b156368a693614f0a64c96b0e60bca495b11e555730912cc658a6a5625e4acb288f29a66c2c87f60c97))))))))
(br 101
(br 135
(br 158
(k 8 29 0x5156448cb70c625c0412cc790c55e427ca10e22c4608b54a46883c8da13eb49152629f859cab98127658cae93eb998b2ce55c1d4a70bf24449c3c9a21a2aa8b393127e53cc19571b49d9431661223346309f4555928e5a427ca309f2f610c4895528646ca384699a23c8108307f2cc479431464b84684f8d2608688ba1668885352922a1b42e8911a22cca10b8a52029d6127d95306252599712aa24e9d84f92928ca191556450872252588b54d40852743a8c14a47a860a8a2525f8c511b2445353322a2d45181a5710d151cb39272ae236a68b54d54912928a2146288d0fe29a5986295f2a25143f87226a314a2ace13e2e8a6a62554a18a497e2c52b)
(k 8 28 0x1829a818a24e98a52598bc94e1823a8ad16a14e5cc5a96e584a395533429c6911e053a6a669ea252a4895866a5223c7a95918a2b4a394609d19a49cb28b50d65252916e5d4bc86d0c10f5274304a32ba2d456ab23644d4694043d4594cd2f2364a38b711e1acaca2226a4acb10d92b2a186c9491235645b9a2056a623c851c9f28d15034895a4e454538692664fd352564883aa8e4f8948a20ce29c4785b18c1d49707a04fa56b39770d6564a39015c429c9b10624c444b728613a3f8348da28c2e8851313345694516a2c4bf))
(br 81
(k 5 13 0x8116263c2054104e4ac888971561440f29a93e1744693b)
(br 147
(br 95
(k 7 25 0x558cba1a4c5590b12b26c8711d29a896a9a13ea496528213e4b8558ba69c27d110f204b8ea4f8510fe514cd07557c5fd290b148426658c2189d29a6048d9222366c9413225a43e8593440b1274a4911434ad9452c620c668d12dc4444b96a156428ad)
(k 8 28 0x3f8ab27616c2752914226c4187507e16e2c6948ab15a144262948712764e95507f1d43142ce9e8710fa4e8d21331fcc10cd3642cc5b82dd731fc9d8835243645d27c2aa59962025253a7a4fa6a334bd89aa4213e194a08d91363356f0691b42d477121144318a2abe4ed0113116613148ca721c29c3385593e47819c9191a9a9012aa284328852922cc2388327c478c51822d43146090214e589d20a688691a260b34042cca729a2443687727e44ca385554f27c3a92e1215252b07f29e2b51b05596208512e539022b49587507e39833840a56525110ab10627c27c468ee104162334a726c44c6503f94e43865c91202204468e65cc958d394d25c9d85b89723c27458abe8685340fe9a89a93f2f64ccc695b2c651d31135434b28469561944d45590d2428088529c9dab2284568a698206729c418b321a26c4f8a12f24848f05b8d2c484909a94d29c6093b25648549101364d1))
(k 5 13 0x1292565147492d22a44c7526a27c9891b19a5250d24221444cb52c62b446cd1))))
(br 139
(br 137
(k 7 19 0x43413b4349f234968c52aa12e25a8696225a2eca50bb53c2e4c728e2b22e41dc96a8215a2823b962142468c718a9083a54d28251c4fa5614a364bf2fcb78a6afe57c9f9d71420ea9d8850c24bc9594714a7045c88d2d253c99)
(k 8 35 0x35e5dcb49852ea5546288522aa796d28e14b4d4948772da51c4d51510146c3a52152414a1d29a97b2ae4a490955157252594488c54044a479132252588a4a36a78a7ac229ea38411a25b4a109121a9f8afa6624c0912c45694924c2983c94a1626c91b10a10a948992fc10a5f9731b2968508932ae6685f808d53cc998b32a948ad21a504b09692b2539331b224d0125a4fc2fc588d90d66152f16151c43555116a293b0a713b29e2f619ca38970a4a52ab93303e5390212913251cbf9622b4771573a455c5399a29e688ab8a7a5eaf92d1163022856736a5bcb988516953cb698d18a1f4c285d55caa8992c2524ba89a92f3a4a38a4a825fc9d89d06299a3a50115d4342c6419b24cc4ed1525a4f827d5712e3a49797f1fc4d453c979712d22148a94914abf9452ce51cb697e958bf88692929cc7))
(br 99
(br 148
(k 6 18 0x10e19ca109e22cab87f0de294810b21a44c8a113d05927c7914928c9a89305284982795b19ca1182978889461fc4fa564842b54b13d48ca712b10e2f93b0cda563b901)
(k 8 30 0x304988f50825244ac348990824095727e28c4447912b484a71b2132688889152141ac8d2aa1c43d44f52f2845c8959210634445095a13d484438be15948c8a86928a294a4aca1414ad0d27606713e3649594a11e6085f099344aa83a9420d65c823ca899128a4f52f1165549192125a4c49d85f15627c308a12b5131312424441e44c94a1c4aa83c8529325083c8be25a3585095909a1e41e8d1182204888990c24c469086a46484b49110a755c55d4914713e48d9f17721abf8a5a2621ab785f19c2423e9130491ac5b8a31671e42f89593e258d90a713259c2f88b2e54d0a10ea1bc98829d5726258cb994b2ce594ac94112c5b8d111e0d62e4248990f256823d2319c7709893213295a02075284519772223d46885330a27c4b8c10931424ca5e1943788b09794e3e8870fe95829d2b5249f9210c15641acb915517c3b86ca024ed35))
(br 173
(k 6 20 0x4d5152fc558a32764b44bd132b20bf2dc3b9592764b48f18f19c51c8d16748c44cad09924422d210bf3a44b897a561a286901)
(br 69
(k 5 15 0x111132484b71a43f94507a1326684b0fa4a4488159622e41a24c89720c1325b8ee1263d4a286b2624acad)
(br 95
(k 8 26 0xb38693d4748a4afe244aa92d23644c98a7e57c4d52b0ad3345185d0ee13e5ba7e4b45386b2c63a4a283449f454455310b74a411e948912aa11c3e86b1d24c56707a93e4b4aaa6a1ea8d83652f4ac0d66894640429c2c95a4c894a4213a0b72563a8cd1d29aa1a0d21269582d2ba14d27d0d2ee51c30859d111443e9211461144b85d0f26289f9132c659c2e92b0f21b45194f0d25245692112e5c89592d05a53cb48712ca44c7a895a521228894a13127ab58c53261d48989d09f0855249e85387623c3451308f07cc3a5e04447a8464b49e94926aa393e16c5382e1b23146684330e29d8b07e25e2985bc9f28cb982153f53c3f842a1a19a2b4538a51463389f92b07e14c888889b24843384c9461342b86110e3143f90111e29c5c92e2523b829c4b8c510a2e49092922229456a5e1dd7718c1d21f4a59510ce58c809451b44894129a444628a514e24cb1)
(k 7 19 0x6889e1fcab8833448a90d0ed232224b420d7f1d224ca70ac9a29884f8e90ea9f87a92314cb982c48302193a1e4344831d2294c293e1a25086744c29c88a922265c8478e91a256866a5214a4c49a8b1172131524e912634496a421a24846b)))))))))))
(br 91
(br 117
(br 128
(br 99
(k 7 20 0x750c508904b91e5a89498a28a54a822541125aa6a40844a5a12a608948f20a95054d55c438f50624b45494929a1523489518a564598791594a44b4ab8b51ea1e44fb0e5e4a508714a3044a96722651cae9552a24349894211e11e4992d2ce2245485222cb2897102528ad10a5542c89396611e3c8ae92a25ac08a089b5cc4b5310a52844bc4a8a125a9493225a51d21)
(br 131
(k 7 26 0x5247a8e915234d3513224c9d88511a5c4508b52ba12a15934c8f0d32849d8f513525ac58b50a95e42fcb993e94852521142a6859d352044d4770caa428d8264a92944fd650a95043d4498a92d653cb98772ce5744688114214269a261794b4c50c52ec484cd)
(br 147
(k 7 27 0x1353d42ca525149e9312c251caa8a72ce152a097d0478693d43d4b34d44d4752fc10e7a94f1825545a92a56453d5726614a30454c518ab2a45a8e32f221c9f8b35242c44c93116a292ac9332fa55d0d11a20414e214b30c23a4608b512a0fc2d869314304599422fa22450a4218a9d8918850ab2524f4b3262484cd)
(k 8 29 0x135059a52166ab9653369f9632ce26a21a50499102524558c12e255ca689ba529682fcb35bc10d24c7aa6e52450aba2525a8ac8b88e94349494916a4d4b7a66137262554559412920a41f88115a4353f14259cab9332a42529f9331020b1254509a6a78305292de9d85350d2824b4498a12764f4a98752ae5f4b88950b34a44dcd311a2051b14129a62c549732fd0d26a58c434a31423a49e93b2b2234498811a64c4a78b2a26a38a484c9c659c9aa5e102614b89613025ccae9552ce2c4a29132623d49d90d3345245945b4a293113114a898a71c6968cd07e3d53f126284b993b2ae4f85950d14a25e9a9312e613f3065d4bc97d1565c4b191b14a51c669572524a9ea27c96a460f54d4bb040859a5a0d28d97329e2fc91a6e26e4a92f31426a654528b331e56c899312b2334498a14fca79812765cd21))))
(br 93
(k 7 21 0x9327655c539552c68b854a922c619a29c3b9634cd3514626689837a7a26a988a124645408f5fd172f24f4378a12624352d12d2521dcaa93d15253cab93b26222ea4a5e29214223c24a1a4f49889ba5262911047a0e27c9a88d1622a43493b222908478a0a2616a2549b1110fc204ad0ad1fc468a505305aa6e949112842f844ca127c1fc4b89f22e2344792929268c6f12f2a4c7)
(br 86
(k 8 26 0x99044d3128aac8850c26384ecc745445c638930fe2c4b329e2829e88b9d21262149f0b122c8a93d2664dcb316a25c3f87b1562143c8752fcbe85154108a4fc2c8e927a205650a0a7e66858a422b2484a5053284102a092129e5548a93d11a25a3d449932284504e919a5f44a912044879156899161794fd331422429789094e3065a84b4c719a2fc8a9328884bca50408f55043c9a64444bc9994515646c8baca16643852a6e2e25f9311423a54912d18e44456488a421325f97218e454a9)
(br 79
(br 99
(k 8 27 0x22a49cb50b544d4b12e2241b9312521131cc4b93222c0e6d79492c270c2c9310ca12c2d87b336254478de449632de55cdd9a307617c9d9290ae54c4c98b0f607c4d89308e1184b493a264bc9d9291321d444d3d21a524988573161ec4989b0be218c595561c5fc5089b0865bc47ae61364bd230230e63f8479a614b12e564869132465043287b26a5a8a91365548888d28e254448259322e4e305a846932918971722544d5551121fc2d46b0bca2688890b1a262bf891a4e2a62d8459a651d67)
(br 105
(k 6 21 0x1021a496a2e1cc45c651425544c9311ea0ea4793d2c605f059ae237a7e5f8588a138c485471121ea44cc597327a16c428a12624343b8f6242518931a3226154c78b10da45c8b)
(k 8 29 0x8ba963d49e93122225a304bf08e4842fc9895722e53c4d8de05fafe5544d8869388508397e1fc7b0c296b16a5941f9152fc9494f13f524a39731112aa9384d90a4ec3f8869991722c4b89689393a2944a8c1262284a595716a2a4b387f2ba5c43582244289d2da60ca2941132116968a50ee4c4bf2ae9f8970e62968ba262222c27a90d48c4cca491313f26a4a4bf1132e4908974bc17c2fc950ee62c304548732d65744a94125248c979311ea4c85f96a4eca308b10752c4d91106e4c4919260bf22e7a83c90a2843f87712e1ac4996614b45c9f9572224f4b38f524e11c918bf1234c424d470932ccb18b9242554a7094a2e52cb088bafe0e68383a97e224a389eac626a518e908513549d0d088a7e3d48b8a0a1a4bd131070b345d3b11321a584b992926a53d230f52469885f91348426ab99266682d53f13f264e3)))
(br 84
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 148
(k 0 0 0x0)
(br 58
(k 8 27 0x12d266544bf434a691529e17e888d30950892fcc088b52445cf50f522e6085a85f9113343692d11a222588e91823d491af219a9e82753f06934ca787722e3a4498cd2761624548b8772824d4b58e927a4ed274844cc4ca5e19a126449813824f411252a9212a7a88ba2638c45cc12044d46090d4c42ca4094216a27a9f8b99320fc2647f0be1c6b784aa924c4c709945c9b9512b226cb791b12622e4ec9389350497913334224791355345cd3127a4544e8bf0954b44b42a638c5193d4b5592c431cf510d16a34c8d8e32e2574a093b1ea4f4978c744405fa6a4ea1a225490868f2224988850ee3a4a48c74844449889529212a58942aa8908e6a1a6a4b199510a24c3b8c729206b1e45194a126668224a485f25e38c499412aaa388f1a42c53d1d24c4c5)
(k 7 30 0x628bf484608932462fc9925a55ca48970775345288d10214a448430f656c264cd14629a718a10b13144fc872e24ec9b8930cd48d0d0265332e2534439b32fcb996324644ca788117322d6707191327e4a8c14bc484d304392a08912a3f95709e4c4b992d2642f93b0de126558c531c24eb29972ce6048a93b25a5249b8f52e653c484969a627e498a7a6a266b183f98e1bd17)))))))))
(br 113
(br 122
(k 8 31 0x951323648a95d14a1dc268550ce2145686d0ea29c698952824197e14e498538e630424e58cbf0ea2344a8d31ac17e5496226d3f044a3e30413e1cc529a649c9904f87f254a715d05f4fc498328e62c6b582714654c3d84f1b227ca916314e3b893899246a085f8b12d6504ab92d152aaa6a13e5c84684053f23e4c8c114e5245c96609727ccb0b4a821a6a795d05d11a2844e8a72922c4408c12cc2fd5517232c6105353d4fc4fc52a5228c8a94115a284448812ba54c6096a0b50219010fe19cb52049394b1469492d10e2520de224428a11528093b129184a52f2089294ab91527a1b4229710b23a84baaa4444681cc3787f2961d45d4870d944cac8b5504ad11314149d471111b25e4509692922a55d01d4a549d3512947cc7)
(br 92
(k 6 18 0x990a331c30a7649cac83526e26a8f84fa6244c9186993151c8a9a214f27ca50c72625692d0834844d5110c52cc364b1)
(br 137
(k 8 26 0x5048890d14a2144f84b8e623d0115a1e42f8692e2234888112808e62b44ba8216a10a4c93e15a0a1404889712fe23c1749f09f1e4569324b49b28e0a52d4568a11acc7079099202639460e64e84fc3684c95a27e468970d22049688094a126a38a398a47c5098e20c589b20414fc264ad12a1ac1bc8708761c9686713e1e47f04b9322b42f8690d6202a692d2a42945a8a30ce5f831c204b521a2fc5484d8dea089f32c1264549893b25a2842789711e1fc5f94f21c3a93f0e618e809820ea1524283492a1264ec3a8d914247c47c852624c84fa2a1b2264ad1272d4d113b03455929a638850d22841d93f29e20d2f052a624f4b884ca2a51c8888927c21c9511527e2845889514a838bf1074843445894b2ae184aa91126e9681d511162184b39470821542f8692623449092d1562551f02946f27caa887434d3)
(br 82
(k 7 21 0xae88891f2b42849f11127658d4113b15a8389da5a638a0a1a0ea51d4f098ac621c8890d2fe4184c95d1dc51c8d895252132b197e13f21a534558870fe4dc9697e5fca9063a4e5983c8d32a255c3b91123649c4a4950d352431cb313153cc292d0992fc418a96344c416d63364c70d92a52714928c1552321aa08a12d62ae5246ca8a5442526389716228c4f9512ca5a89d0639122c454a5a1328d8a4a9e4ed010a49a64345a94e2c651cc5)
(k 8 23 0x774345089d2c64d4254c10292a41066094e14e6583054131c31c4c95a2820b29a851aea30431c750c72b43054d0ad4b4d106129e34412ca728e1a2568688ee4dcbdb0e0972fc688c114e53cb30950693044e8a90a62b40ec5686b1025e4688a3264628cb28e338688224b549c468ad08d4c4409a2444262348b5264254264b5564c716224e31cc51290d149c790d11bc4c4a711b132a784f8b50aa2b4539112142362022b527252454991591bc2789f099504628b1364264508c51621bd4508312a2845a8c5166518224a727432c6284796a4b82390110d254639113049b)))))
(br 105
(br 92
(k 6 20 0xf52c65549a9321e45f8871464545592323e22a9093716225a1d29a855058a5a29458d3508d53447d491493a48b0b1a0e2b49d9554549782155926a688ac8a54dd1705f91f1150d09aa3e5989098e18e43511)
(br 122
(br 104
(k 8 32 0x890ce28e34ad2684c09012e28f8bf0c24f4409512961828d8ac8b210651860a5e9a885040982a68a0b3244c599152aa09aaba48ccd14633a5f8b2b120dac089aae241ca089ea5e053d59334b8a3e1b44293b55c51d4b09f53459834a020754d51b13d44c4ec8310121c09697a2a4c820239932968564339672e256ca588320e44c4bd4d2644488388713e969152d2bc847d010ea1cc4188514144c8a89f3644bc9193d10e20c5d89514644c0d24ca5a454a10a6932564bd95d2a64ec8d85f8cd2465345393e12a5da6208d46d49)
(br 99
(k 5 11 0x11e4c49692908914a4aa825693509547c1d4690a0a8e28cc108b11e4f8a1)
(br 136
(k 6 18 0x2e258ca393e224aa8a10d621ca591322a46c918ad2924bc2cc5388989e32c505370825241a4bf0669325545090622447c6b10e9f8bb)
(k 8 27 0x8f1425a44e85f44c5392915a20c25c9519a30a4a46e57947c53ccb09f0c1262669325a453c5f1568f88f8d2112aa88f91e32c40507147234254a108094294847c51865a524a88d25e264aa9472744dd2d13f46c4bcd94d41122645d84a9164a535226528a088f93230828c41c26434a3e46c954d441c9f95561c8a92d1075ac25e4caf223e4fd651235341324fa8236427c8b5c459c4a45649d17f2c62742e9472c25549892319623c9693e46d352f218414f26e9493b0ba9a8732f2224438a3226594a10cd2b42648b0995346c8ee04caba18b47d8110e3649f9294d4c3907099124a686b2364549696b2f2504308cb15aa9851ccd13a2261328f85d0752266687b12a4544993e534428ad03493a2b42c9b2154438a52fc15a4a92f2362fd491710568cd1421acd4a3e9488fa6a19cb597f29a132aa9410d923e8085294e524b3))))
(br 102
(br 139
(k 7 24 0x1629095921a5149ba824f8899561624854d1374d44b86b10d29c4ec4d25e21ab28538ad0d64988994a1264c8bf10a059aca8097d30258cb88a526a5b4a2a520ad10294a0e14a0be4fca797f3222cc5d8359d267d3531654ca58645634a44bcaaa8a12a264b29551a22ccbf8bb5e44a455d455b4594a297f33651caa8992b45553715d095514b38ad26e214bf98d2da66cbe97330a5d4a39554048982ed354ec1629a8a54351f)
(br 131
(k 5 15 0x8fa9e53d1f5553526e46c4d53d2da23ea29132522424a56315a404a6885)
(k 8 28 0x13e32d1315746c468a52a62469a84dd0d2aa4989a97e2269883452f1324f4ac9354ec14f2629f97e27e9ba5226e0bf162294a087729a5849f10d4dc949772c64ed3f2a626e9a8812b62266586b4442c4a093524614a9493b1062e28896617e32d2112906756328eaeab25a480931094abaa282fc691474d45655530a908ae8a7858d35564898ea514448852524c8554808892faa7a1a28abc8ba96d27a4d45fd0d4442fe4a480a7e294a895515d2fe126b19113222ecaa9294d56510d2ac29c55812cb48554a715a1dcce9755647531a21458c1ac55a7aa393b22626a9893214e5d89d8d25f48092121a194d1169564a7a6a44c1d5631910c44299d2da2b25d8c8b122943489aa422acbe853d353a457497a521d2c68ad0691352655513f40458c9a8ab2aa66c80a8a1a2176ae89f15a514ba92114a405310a5434242949132ee4bcd09851162ac689753125f4aa90d5e49509da5226aa78a72cd1f)))
(br 148
(k 6 22 0x3795d12a2a640a3e8b88f9165a4518aca6a23e988a2ae623cad85197e4ed6313126adb8b18d48bf30e23cada6a7488f8ea1451ac2f98e10731d37163484254b3)
(br 82
(k 8 29 0x14958ca7a3e41ca38ab1d223c4a9312a2a2a6a25aa085f90e29ea684ca4631c8d81851744c2f28b8bb2a648ca7841a6a5257f13123e21ca093548444c8f9650d945c4cb1a121284a08ea16d045d733a4c88a12fe9a93108326417cc747c9b933045c4793e51c691324ccac92f23e3644296528a8984493513251cada5a9d86c9662621e4839172ca1d496831cb29b2898b2a8a3a4448b114256851c9d8a12365355d2da584ad88fa4213e9b89ba662fc5d95326a52453a2205b45c45844c44c96a2ebf83491e4cca28b317e4f8850451163c844c8929e2fcad86b11e2cc839451bc284a71494c50d)
(k 8 23 0x3c9171d220231cad5042c88b3644e823d3718e5986711720c45d4f21a202a688697615a13a3b93e1651a42085521a2ac9898522a6883490122a60819442aca27aa293147c4552114528443447c751412b44e8aaa7a2aa968d9196184184a109e8a68ee2292f1421bc99121454b11410638ea4c8ae95a2ec4bd0d11f4851108913b10d0ee8b88ba5a1fcb117e23c658850b14442ecd91664c4608c712d29a5084a9a210622a214d126426ea096528a1075052d27618e988989172fc2554f1552b290a0243933))))))
(br 92
(k 4 5 0x24c9f22c6287b14615a28ca5)
(br 101
(br 122
(k 7 23 0x9494e13cae8731762cc328750ba2142a4ad22621ca08c70a72542cc970c718449c48c599071bc878a714144c8d99a13e2a42c4b32742042623488f2a4b5042a3613e2ac4794949c8787316631c254a69522d45f84052744c9691534425c59859a6a49c2b4c71272d511)
(br 102
(br 104
(k 7 29 0x1350b251cceab26645a459c53a4654ca38931061043991a9aa7a5e43286d13d214aa82c96644cc483c9021248d88f9b206b10e468852764484693604d49f60c1c941234559554c48689aa4212315651c4393b06949d3526643c418564791ac1a5212e246c899312f24a8ad)
(br 90
(k 6 26 0x1124a85911221c554690d61cc254c712640a6a222a08390c71941a4450891dc444611292142e8898ea12625cab0892b4868b114e26cbc8e9)
(k 8 27 0x9494118e214438734fc93862a421069a87723613e5986ca221663c82049f2b418e3654110f27c9b0852ac2b49305992e20c2d8bb0e626c5f82cca29552469f93514c899272c61845583f8bb2f2445212369981e50f0ac8e94d54f0d64082192e234898de26a9389ea4246c1d56917613e1b9791630c51e449081184a08c71411074cc7491323e31c4291208643c2a86729e564888bb1415d48d8791a426a9e91f222164c69792362292a0e91bd0d01d5331bc2d86723e43426cbb0b343c1fc8911f20c8d9270c221c4cc9311a5884681fc8091a12a338bf4a4255712220e42243c8951a4499652aa13432827d350ca4843488a314568850da21c8684fc7493148caa8278878bf0a64f95528e9a8c515a2464286110f09e4cc2c91246c224bb0931dc751561cca7)))
(k 8 29 0x5088315a25c23e409591a24448315613d630ee54c808808e631c4784495a0aa4b8445212740c520c9526e6343a84f0ee25c8093105531d2912346c7496a17e404a48d111a8685044a4b52222c53f12621a999232ae0e92621d43c88513a4a85321a17e9988f0bf344344a092105e4342592d0d1404b998e938308c71a2278aa856a4e4a491a6e26e23cbb13b246378638b52524cc8089f97e2c47494d43c9b083a661832549d863a4e2fcd127c18a176588ad10a53c9b18ea28b315227e2ba3a85d84488151d4129e404598a91a218e21c1ccd11364685a85da428f8345310b51b2888791525684a97e2b247c969450e950428e5a8bb266908b30f2364274a92c4141234d12664fa260b183a92a4394d0ce9390f13e0cc5d821cb5344499451662a4a7)))
(br 122
(k 6 19 0x22c175131762549e88b92d24c2b48d17328a8f846a2a09f5cd3513727a4d48aaa61761acab0d128c2998b2e22ed4126a28cbc859126574668d1152112608949424f42948f8932d50109b1174d555)
(k 8 23 0x50497a0211e27e4d856ac61362b5231231363d94d1a293826c97a4ecd81bc9f5fc4bcbb1271411bc4c946093a5a544a527e5584f86f14247cb98ab17615a4c8b51523442951709f66c2ec6907310d3b11724c2f29695912d27c5295915a968d913624cc7868a7607359c2c93254c9e89eabaa089e896ace5ec5097629a12c498612a6574b494525e2e64b5591428b854840a825e4b498124649c5195327a24d211652345944c93b4551305484fc3aa022b49912a154628bb1652342851544c8694909f4a425a4d8a32de2f8a0a4247d7114527e6048991713d1272ac468651468f8bb25e5cc4a49195d176515372961295653b1291b24ed4d0b9a529090d3342648b826d2f2c61023652744ca88a10f21369684d8aa334a484da1a4848faaa08faa68097f10125e6a4bb99b276b9850a462ec4fccd2e224d35)))))))
(br 85
(br 99
(br 117
(br 128
(k 8 25 0x2d51f25e9494929a1a425e83844a2617c598cd17ea08448bf29c30e9487b0de51c52907292174b892725e4a8214a50e24f4908a712a335951412b40ea29c890a72d4c10574cd29249c449471025394214129460af22822829f92910a28460952948692862cc4a45f13616a124530ae1fc12a4094e0e23043915d1eca68a08b54d42684a8ba1b450453921214525271296542d4539411d4bc8ad564292408408c1224549a21232963049f9832ca34d1f1664b423eb197e50ca985292d2622b2574b8a3e30469a2614b4d46109512f2fc4d9272fe818a112d11348d4d0cea3e4bc255434a499)
(br 89
(k 1 0 0x81)
(br 93
(k 8 18 0x948a3a8241c968949413141551314766444d171311232843988929c2942225291222e6694d5d44b447d2914ea8850d2917e1423e83a96725e5c43695109219c6688d5057905294e27c3f92f0de44c5fab20a72ba19c9794a41c222ae94214e8ba921074bc29462d2f2ce1128983f1dc5386f019c952049303f0de4389f0865a84992309529c8a86f13e3482a9129a84305317c898538cd504968a117e688448bf0a72543888d107624ac835226284689312b42fca9)
(br 84
(k 3 5 0x9f8c110a2d45f899)
(br 86
(k 7 23 0x28644c9192724204698826579574428b54449383909216aba92d1115c48b9452fa25ab28d147c9e88888894a4b4ac92f22e2d4608d126221d4908927e5148a907226664a491725a4f46884502a4c4249590feaa8b286a226204669420395648d)
(br 79
(k 7 22 0x6719a264750e25249085d10e8f8688ae142448c122614e1f8668171425cc8b94926c3046897e11314e25c318730fd930688a126c8b8c14bc2fcbf8f54a41a618ca992f136688f623e44c7f09b22628417ccd12a29d0704d8cd29cb5)
(k 8 22 0x6891f1a245c97932565352f2594a694122627a5a97d22209547c8991213242868a922846284689514a0a11a24547712a17c8183ba462ae1d89786f1024c42f87d11629868a864c817c89932254bf08d30421a528c1102a484c9151262549e8c12922842f91114a45ca18570762e8255111325a81c46921a628988a192d18a3048a95324e5f85fa7a55cb793f1434bc1f4f515d098932688a12462342851110d2945644c96a1b54d49688945c224ac84c94abc8889a61a92954947c29c22c4489711a2ae3ba3e1fc29d730a720429d9313d34c1355316a28221ab62224f422244a422fc4088f9321329884c9315341dcd312f455131d547047ca1b6a564992a25e4a49211124f44294d28244c968c514283929)))))))
(br 129
(br 122
(k 7 17 0x12a285630ea594a52a234d0129628ca89120ea29c5f9825145048d11736424e989a219f5a4938b317e9e84ac9e98d2a2a48d14b40694d49ead23651f0895e461d3547cb69672a2584a693b27a5e4aa9491a25055908fa6a2cc5f8c12f24ac9893d2a44f4b5)
(br 139
(k 3 5 0x9947d3525a5849d927)
(br 147
(k 6 12 0x5045f91f097a8228e9891f1465288f9952d4364628ad1421bc8f97f16a4f8658bf23e29c5a99a11f25632ca68ea2b4969a2404870fa51cbf8a31a247c54979132314c1)
(k 8 38 0x9b2462b4a389f2be55c1315749b03eaea2d4b486f1542d5bd15d6643984d9a22622626caa228253852aee14a5f8339514d457d474ac2a22aaa18bf4bc21d5f2ae4ed5914926248c57c775b414128e67cbb9492764f52f1514d52b51419c569a6019ca70ea2ec42b3219a21861276262c486f2d21543493532a959113525942e84f2aa2b44f90d27a14e25611d3115a4c8710cd1bd4110e2823e921141224548528cd5642e6989435e42644496a13e14a5486715a5e4ae8a7112364a395909f4446b03b99a484d109b09b3346c9652b22a4bc8891a21524397e15d1315a453989246959a32a26449a9852aa246b99432ca5649e9795140bcd34bc2fac60d2484988d116a6585a98229251d2d1662ba0fa2ba27c5741d21a08cc4843264cd1822fc4384f8992d42d453aca4b458c66a8a5245488904c8730394f490949182ac8895e42b23494915221d7d1473443656d15a5c51f))))
(br 105
(k 8 26 0x15a224888c512a204d92925e4ab889a8e2268b888a3e292ac8898d215a4c8988ad29c5950721a52856ae225644ca493b2de1fd4d0898379125948394a234ac93d14726468877196524538ea34247c91a0228e14a0ceb4a565c4538d122a214608a128a0fe28c9923e3e836456a8245d550730be32c9f046823475224888989b2295130695643b8b32924385a4671b245c4393b11f2cc9f95921a22483a6a16614529c8ba5628c9088711223e9d8a0a0e9483649f28e52c8a9132221bc2546c9962cc47ca712b1b227cb888d27a4c4338539a29788984693ebc8658689b2ac88a897a56a48be83a92f4d5071130d93455502f8b314e41c9510e4f496844982504a293129644d0111328e47c254a72b42b44bc9a88b58c598cb146404505072ee54c9d8874a4f5)
(br 131
(br 122
(k 7 25 0x2ae338fa5293522e24c458bf15347cc69711412ec22d5d08127caa8958ad2262863396a12d4a45a9171265d44a48b316554ae8e25a4295790809026684d48912d4a4a111730e24c9e8459424689386b29c5444d48a88b1d4ba9712ca534668b525a5e4ac9a222a4f419d292ea54827c8129645c5a91527a44cb89992d25e4ac8ad1522fcc1)
(k 8 26 0x96a4624c5f8c38949411412ec8b8b54ec57c97a0216a5e4ac9011cc61c4ad4564c4ed5714523ea58a095d22eb789b091a5a93819d2f1fc2825195d10124cbf18d484256a28932769f94a14a2a69593527a4fc8092112b28cb791f0fe2fd7f2e22ea2fc9f92327c1352429faa6aa88b84fa9a27e9092b0a55745a8d10a90cb484a892325e5941f41523ea025c4459512ca50c8ba5a3446085295a2023a8b294312a24c5a93b2aa54c309572642a44049196d2a61d4b294a344608cb5e41824ca7a2024fca595724250c5d8755a42948d5041a249c56971242a0a2a89822d3b23e949892de26cb08552960f6ac98361cab89595d5444a4b51871290e68f8cb276534a5ada13217cd108b2565450d0691248992714326a2a62a69aa3e2a66892f15349c86894a569f81f43785d2645090d2fa295791350a12ae202ac9951965e453a5290821447c9189b2d52921a4d461ca72f2344658a1226cc89a93d5d4cd))
(k 8 24 0x13106713ea29150ea13e4a89198a2b53f504b2a262820aa9e9313341b266a6a1414c5290752fc4fd1108912911309fa22669b2544a487118222480a823446110112b07d4a53129a135365471011bc3357922244cabade1a219a3264451307524c598898d92b53f4ec14c899113d41a29f92d202314a487d10a2b45f8c11122047a94e31e2f6a3834a4256486868a460813351125aaf8bc9292261741e9552562b4408a386093e2ccaa8c50d11ea568cd0812a42a456a52a085246c869204548c132a1f4bc8a14044043349f1422a494a6a0ea5f8334a7445270959471d4224a492924e3d48113515222555054a2626c1c4cd0f444c3f8971365683a89594919c868a39ea8884f2d412e5a89f25a14c2d42d420461c1192124e4a9b12762d4d113d2a2aea6a2fc308850fa17e2d5292022b4bc99a33289851a922a51f)))))
(br 117
(br 131
(br 104
(k 7 23 0x2025a94914e284aa89519a3045f860a5a46c8f8b4a1a2345c8a4834a4e4548f90e29c404952d47a84093303e92a24c3496ad483488210e49cc11272fc1f4a30c1274684cd0b494725a5f9412a21dc9911a58419a469512e42ec4c8a3122184264b908152447cbf2022928a92d5c53512d080a3e5545da6a45c2e50d15a1544a9135642645d9521722fd21)
(br 95
(k 7 19 0x1122e427c3aa3e0d2b2820d2d2644d55d1334a42665392a282435332025349791524e4c92915a26aae8b610d2824c90a10d1d49a94610d1a4a51352a44b5132a613a1d2948a51525e42948523e2e45689eaba28d491272aa4a44d4a91760ea8f87f2f229cf5)
(br 102
(k 7 20 0x34d171715ccad9432c249c8d85751f4842d4b8902142bf89097624252816a9fa3e50d290aaa6aa888f95524ea28ad0c52ca4ecaa95116a515010b50d345c9391b31a5fcb89214344d45a8568ea28e9088d4f4484488a12a622c4a51721a4fc3789496a2644688094a2b495)
(k 8 29 0xbb17f11759c9f88b9d249c468a31324083b27a4a4a990107305d0692d47a88d20c4785b14244c5193e11e1bc51d0118c504ad30427cb909f29d4131a5c43f8b910e34c2250110a1a627c750a4a3e2e55914206927c50a5210234c8d0b92642d48f1492b44895522ca68a51130bb434aa98a28e2ec9705394122e11e5d88f9d2202588b9314869551062449a94913e23456a422e218245cbb1262844f4f509f4cc305a931a5fc8a8850e918a505011012945cc971012d4aa899172244a90ad90123e44c978a3204a48b906f11e8b88b090a025487f2aa20c5689f26a2344c8ee22e2941a690a52524548831222b44689f1324d495))))
(br 95
(br 143
(k 8 22 0x88861d0d206539592921631115c4ac8bb2be51c2794e594318a9166a188891e28c5dd2f08b11b29d59176244388b4a7a3487719a26a748c507d2a45990d2921634fc53947286544569321030ce4c8a927a4852f0991750e4378872be5f4aaa62ae84d50d10a2745485754710e4bc831222b4c6853a0213a9684c9665284b4568a727e69c4a969112bc9312fa46c9e9492224849a8a949c24450c4f86682a275350a24041a85506f2545d97d04e6884f84f8a7575290910991d45d)
(k 8 28 0x94a92236968a4a1a0ba588bfa7e564c9977294ad95314638ca18a494e22cae93d28a44c8a93151c28296a6a6044d45393308b4f45985391327d110266a39672869f89515a2952d2524545c5112ba0ee549353024c97302e5114d4f51590e3222439772e621a5393140c5e428e538264a75549992113340cb98a68a55150d2b614a485010854544fd311034f44f5291293d42229988f0f64bc5191b2624f47195b2aaa48b2889a22568a392f14e9a814e81a6a2ca4042e9324b4569472fe13aa48272520ea3785494a2928889fa262aa90a82938405272861490f52024ca4e9a8c7a2657c4d53f2fa09cd1))
(br 139
(k 8 27 0xb918213e668d1089484529350d325a1666682f982162908a528a8f8668b316a3444c95a31444c688b92ec1664fa921133045484897225a68961292294f50ad12251d5b11f1a22e45988511648483135162534a089b0fe2d45d896a26314498a52b6478335630b14b47497311e2cca38c11062ceb8aae6ecae95f2965e417296ab21225b4529792b29f844a8a14a5697f1355251f068a6ac985a4c11ec504435354cc314689712665052112d26a8d89f9335341623053514a4ccb09412927a886a4e5389a8b110d3a51502251f1ea18d633264cca989b1a62cd29)
(br 75
(k 5 17 0x21a588b516616a23650d554d44c8a195a14ea4a3e23c27cbb2de4bca9893a064cca08a9)
(br 163
(k 7 29 0x339c6206608334a740c4889d1d29a858a1a21419a9a96a4b427cbb0e92542b4771355f42c5210b52e41324c5595e4a488686927a2ec5c9491ea254429552428885c8e913226a7a8531c61f4a4ae214e2e4d315d2a42e413e5c8774d429cb51766fcbc9493442d4a547c0773349189aa064343d91b222524448a903d93e6089a9a228652a3e242ad88f8be3164392f2263f803e3ba3e2069e95d314a0933)
(br 98
(k 5 21 0x9f9432b21cc939a72465f45aa3e55cb283b8b12cc5c869067434af9552c226ca6941)
(br 143
(k 8 35 0x3d4671161fc4092d2620bc992521c65a87115a3a44194915227421c568b39ea608890de2ec27c40c609622d48088111a2cc428910a61626987a93225486859a422065d82044288d4f4909d2182a487495a08d9822ed3513f4a4429552422548929c4849a8b51c620c5d88892126a2d4868e33345497208127c81853a6a2a4869212924452703a84097615c9f31a22450853a4213234d0d116176aa85d8fe5c48089d08199a569490a72cc438a91dc2c429c890ba1541d4b50d2234428a112a2b454829c67264aa8910a72e42b4bb2ee1dc8f55ca495f11256c8d93f1261b46988b1422745488d0824ec3f92717228ca194b22614e2a4870bb4349689a8a713528ca592709f4048998213e90817c9fa6a49c808a10bb286404a7334254438b52442d4a49791522e5550992cc1d4ad3444841dcbb1662e4a5)
(k 6 13 0x9e886932ac89919a8095504c98268858ae614a5992917f2625c84a4cd296504409496342cc9510115a52488a42099222aa9292923055b))))))))
(br 113
(br 131
(k 7 23 0x96921172898c51622d4a18a722a4bc8f9451320b1484ae89533429c90a52226519491454344a45c8b54d43046291e28e4d48f90d10e344a5949135454978b94ec2a4a509a8fe29c5a92913f26c8691f25e1bc4c8a511613529c8099a14e608b911e31527)
(br 95
(k 8 27 0x6727e664ba8c128e22c7a9012a250c9912f47c9883653f25ea685350314e5289f8b92e28a92d292484264435271725143f827a9393251c4590125a485790a74c47a8aca3e21a8983f94ac3889893a0622c5c9621472225448a91f434b394327a5189fa524d41f48189f897a5647c908b2a261323899a2262949122223e588bb9473d55d0951164d4b795f10651c5989f08647c338a921c0fe274a515225e1822452726449d4b28e12f12a4c94312751c4f90d28c1a4a28a921c2a432c912c44d52122a25a1fc51a2610e24e6691322c4fc295274a4524448a314a5748990d1323645995913e50c9ea221b225e4c9872ce5c4ae94b2922b44898f1265645292d13e4449495b28657ca39133d541)
(k 8 31 0x671a42da0610c4e88b06689111a2944089516a214a708616ca19574fc4bc8929214e588c11262043585d12a444528b90868188513a2d4459322a429c15a5399a2e49d91334447c6092e13511f2d44599a44c448b914a274548ee26a3448191112e5184c9b205f2ae6692920625c2a9491122a448913574264d306694e3044b9660a5111264948892924349689d1824044084f1665389392e3642e86b14634c898fe14721a254aa9352424acbf94e0ea274d11222143885d0a61ec2185b28619c51858aba2a4698971b24381829789914a254a723c09111ea088708f2d43f89091a28e21d8708d57c505111495e5270871273344d8f527644cc393f55cae9291a6364518a932c2d4c5)))
(br 101
(br 131
(k 8 26 0x344a284a8b515a30428a0fa4fa2624c4a89b16a5484f82f0ea1ac5388712a628899a24354108d16a34418aa088516a4543f8751f4538911424482461bc3f92b0ea454899a2a09ea20254afe54c608449ea51c2a8918d26bc24e688fe46ca2880a7e31e4b95d09707d27c9b0688feb783d4871bc49cb509f29d350689332de4fd3533427c93a3e0732b243444a4e16a434538a91fc27ca309a8a72425bc4a90d27e44c5aa4ec3890af20a90bf9523e93e4fc50890af24344a91b0e65bd3307f34c8f89999a5884898f28e564a288513e24e27c449790ba114198532a43193f1260fe898cd1465f8998cd27e4ac8f851aba18421c4b8a925427ca70a48a91f45389992a46c699713d42a57915d2b29087a9272d424e9089f2b529)
(br 75
(k 5 15 0x2044694518a2746093b1120a747ccd1b24a457cf529a21c54913)
(br 137
(k 4 11 0xfe33a222666c8a323e59c398d32ae2345a8d1)
(k 8 27 0x565270d654c21ca32a21fcd11d22c4a4945112444949790de2b429205a91b13e31563504811011225882c5031fc19d4d07aa0619c3f89b3044fcc789f34427cc3a6616a4284cd870871ea22468a8247c9d0688d22248d0b52cc202ac9311ea4348897948c4044fa520d15dc8691b2443592b28e3047aac609e4389f30e0fa224224b5292285030890ea1021d4911a25249d09f9671423045a8d215cbb9452ae56cc7a46182599332529aa4e34c574033a463043b91f5652711f2222c50309534cae84fa52348555592624ac599695043053323624ebc99a19a7494e2663d49595d2860d2988cd21a24c6882a4224d109f28e12229a66938932860fe6686f25213349ca707f5753502753315a4a5272b22246086f2ba29d110910b388949c9d19a3644457915217f2229385d08a4b4a995f286ac89aaba19a3794510a26a7a8d140c22240c499222c4428a947c1352226ca4e5197e07d28d3b))))
(br 131
(k 8 20 0x5897223e5d9011221125287505f19c42b3e296bb9161452ec48ca1122224a089918a2c49512f1222ec5c90e0732ee668489723781cccd12d21c8107325cac8bb2662144c99a51c9f8235452b427e2f8ea05f3356f0cd0bc2c46f1dc29c25c2ec731228b83aa1a17652866935484334812823f89a8b93443446291e06686910e305352ec4095312225623d4914a2ee4c84c97219a4b88f95a7a8a08668ee12eac89690a23c45c992ba162508f504ca5ab291512d34513)
(br 139
(k 8 24 0x256b49591324b4909012920b95651f0ac9729a83ba5208f9b2898b92cc2e44f0bea262cda70cd12a34444ca113a1426088998a2d2448beaf2214568668c53a42ec911663642c49909793527e8f9012e664d292924f85c8bb0be5283989706710a2e4438b30d6295131fc0bb2951f21a48418294a523044889932225452a6a2343042310a132568d11725043050d334294b30cd172438568b33a414a5ca922fe8094e0bb0cd2c4628c10c21cc488589721ac47c8d09f21c5285f44c5991526a4a4a487f1ec29d1b)
(k 8 25 0x3344c86715a4048684c94a2b2969210528e67494915925e2ce339494c416639af22628d86691a2562cc90a5227e58ca394911262c9790d4442ec3f0990732ec599220ee1f4aa89a9322444690d2c42244c8c514a4784589a8bb16226a68ac64442c50d1664acb90532564f4448b31d23d44e87a9824fc444ad11a0d25c866a023441a4748ea21a588be0488bb17c2449918a5388f166166398570bc99a888669161228993b1630b12644a8a31d25246c88913523c2b9471474ec2ae5da2612a56856a620ce3d4910a72cc62aba18233444845932244a49133442ae2142b93b146668b32f29493e1032ae4ac868c108f2cc4f8339a24fc1f898a365384791651c2b8fe0a519a3146094e2f24c8b10b34ec17cb922622c97)))))))
(br 117
(br 95
(br 129
(k 8 35 0x969f83914a52ca183d51f0722948728210e97890a9e2d4504a72fa10e1728fa6a29ea6858d711125ccad95329e122b392f34e23c2e8bb31a5fc8094d15a5053d090a5e4fc5689925a54c2e94f65c2a28f94511629ca694125c2b45da2224225d330aca3e9b874854d3508a4fce935a72c368792be5144a8992822ccdc8b9a3e3155916122426aacb022c2504a91595a4564a094a5e45846a559159604c29b92ce5e4c69692bec496d0b095b4d57d0a9ae64dcbe96d2be868af93d4845052d4045843d53d534265111412b527)
(br 122
(k 7 27 0x14125227c4f41ad1f24e2fe8889112a10eae91b1724a454a7e25c555452964fc978992a2a78598ce5c460c4ba0e1ec22c550a6294404950975744386110715d1224f94f0ce3e88092d504404948b94cc5d9634d43043049f0ce2b42a84714a14c4a94e0ea264dc92d2f25f44395f29a564888a6ae650c89933169504254a797154c8aa8e28e12254a6e0d22a449d4126e5443e854a5246cb5)
(br 136
(k 8 30 0x13e2269f8a72ee38d27226304ba96d2e656c6998f2f61ac664909751c61544a95b22d4713f59ca8850513306544a68971c656d2d1472668d95d12754c8a8a996129a9a89a8691221694d40f69095951c7530644cafa3e27ea180b64a8b523e8984d2ce4d4c18d31272827189fa86116264698830b24549a9224384189f4bc9481224589a93e4ccae8ea4a4c082d2da1a4a98b94f445452966027c3a95357d2131260c308b35549789912a454ad0908b947c8697611313e2cc5aa4e59c949152ba4f58d)
(br 89
(k 5 14 0x4c979122082aa8912029a8ad0aa8f89690d3145644704d18a4a45d89d1361543113e4544a8a5)
(br 143
(br 134
(k 6 15 0x4b44b5aca18e9152704be851d954d429cb90a1a8a544af9ab53cae8b50ac84d4b4a895d14a2d4a797d296bc860d591c664c89a4e2b250d37093ab20ce9f8892ba2e521)
(k 8 22 0x4f83a8719529e90125a0cc0ce38c6918c27d13286544698b884190e1ec20c132418515c46912a13e33822c9f12a144338b625c5a9c64b41f8419163a4b18a3aa22c6c98c610e4884f97628a05aace418916544497d1d22a4c9a022aa22418c71ab20d25384a9323a4488ea1060271a4630cc13cae89133253c2453d14e3a45ca8632638ce087510118c1bd910916a41f8791d25445315d171132ca85393e25c3182d9c62741f81f27a0b6308b934c2ec515013525444f807ca70821f4b1a9e49c71a529a822c0e4e34d48985d18a2ec8089a14f38c202ac87d2f211e08f655591595744b08f2e4564c516b5f44fcb19014a4449161060ce6994e029c7513a458b90da14c62ab21f49482a26a23c3904e91623c5d8870fa3788994a0870ea2c9290fa14e0b24a44788722c4e8a51761843e8d22b25692a0538f69a8a52a42d20a75644b152458611721523e845a522241c86f13521))
(k 7 20 0xc19062a2555810fa5144543499a6a21ab89b9086ae25d57913f15462816ccc9324a89fa9a28241d2107d2942f29090d1e40de2c97912c4789d0ba50452a1a10712d2110d09ac889392a4bc655352a61329b93327aac84f8692e425420d4327a4dd29))))))
(br 131
(k 7 23 0x2ae4fc9317259ca98a312e1822e50d2aa17245c2e49f9471828686694a14e408a10609a649890a52254b5a3e1825a8b91124a4be9590a121c5194134c4a9530d311649853a7e55c348448e312e6245c9451428698a19a4d84ba760aba2e11c2690e2842985f29e12e5a9332425d88f840a2e3148f0a71352eca90bb11f142238830de4b4498a727c5a4258a311a2e4a693d2264544b8b50c24a4f5)
(k 8 34 0x1350509c6242538b328657c9d859a520a74850133429c9a96320426a4843493e2044995f2b6515470538aab889507527c3997f23650c3d85309f20c26a44943404af94e14e7a8ad14638cc10598814d4568a511650c968950d31bc971352a42cc27c38d3516666a1a13238d030b314e22c870a723c4d49085850117327cb30719821d4288632be4848a92953c89857d11166454a68a1276868608fe25d2713b16634cb90d31012cd3708f27e4854113d4cc434819412525343d89331453c9b13f2065a8224672eca988693714a2b49a81bca70a794e8f88f88927c25cad0992842cc8f88b2e4d316a21a12e2cd1f22651c5699a1825d825c60a2629c9b13745434c5da5207927c27c409410d222c4689b1121d4a39133348d8911322b43d95b1722d49b9153d40b49ea4f89b1124dcc112e2b42e8a511a2d45c95523d17026a51ce31066691712e2d48193710e2ec53c8f1528f8b918a56ca193f24e26d2f)))
(br 113
(br 131
(k 7 22 0x19a5189494e0a753d0d1275142d49f08134d2924657c3b8b513649c514a714f4fc4894122c29ca51274b432c950cb2a4498d910d19a60827ca79464fd3b0939963044c92f44c27cb912729e4a49a83f0d244c5095727e3648f)
(br 135
(br 136
(k 6 21 0x2ea40d3525eb498910213644821d352e45989aa7a12b3d5870f554452895aaa12e40d5d252166bc85f9b21123649492732c12ea788199a23cc51790d24f49492a12a3d559)
(k 8 32 0x29c9a9ea5ac4a881a86224ad9552ee26a40d4523e2ae5988b12f23c53c2652f2ba5343996127a234a90564c49870be2243995b3d4a72ba29e4f9792a69184d54f2ae5849193a1ea4b84491f14254c598a7116518182b896166414529ccd5a453d8917e9585f93f14e1f44496a26e15d4d45094f16a28c409710ee6689726c16a54816a549ea9597913f5644f51f1362fccb023e2ca6a2d5595440ea4c86596a16aac9450aa254910a71824dc4b8870e628c658669365dc5a98708b5f4bc865a9a244a894f46c0b556503054a024f4d49550ee47cac8a114f32c978cd4d44d47aad21eabc89aa8a938938b30a71ab2cc659511362a460935514c284f96a2544588f17e9484a8b31524fc49c7d0ba5442fd010de2b4458a329429e3344795d2a2584ac92313646c979292ae9a89aa4e1f4529b21962cc4a9031821e4458a912225c5f92731446c08a4e97e2b42e8b3122154518a51b2314b9))
(br 95
(k 8 22 0x141097a2227e8f8a0a5a89895a7a15a4fcb912d2a434c5aa6a2cc2e458c569325345152d0994443a8b540c0fa9f94114e4bc8184fd13245212522d21032446f1792b24592912b30421c909032525689a8952522cc8993f2642829589591f4844ad352523e821c5649d2e6364a2a9e868a087e5e4448d91224389aa8e23e8997d0ba314969521322544493511626a4454f11e17497086921244b505490d26a4ac6706716a1d48309e1ec94996182122818970f60963394e0a791e8185aa1a2cc4e94a29e29cb949c404a390d2d64b43d886955444a894323e4a4505351265c4ae92146cb58a70fab0a4e9a95128a0954052908b61c29c80a061dc4a5791032d458c4d54716a4055d1712ba488459662b42a49a9592c2544a687b1664044052915aa98438a71964dc93a5a13a26a6c8cb18251c4897125a2d4ac95d5044dc4392f1661dca389714e17c9f12d44c25c5998d444f5)
(br 71
(k 6 22 0xa340c4a9821d48727e00c0e95511a2b44ba4e2d440c9191b2e25043086f146489211665749d89b14a44c6c8c5)
(k 8 30 0x1cd5f2064849a83f28e659291322b29a9412564449089f1160ea9f851c7534d951422ce4d4ac91160c26488b4e13e4455f2e2206a686994514e9489a9b209f224a08b50e61dc3d8831364fccb0948ce22ca3902668a392f25a898398c1065a6a5049484707d22c308990ee2d44b0f60f666853a0612a2a52f0a7182378aa936574a98d93d429c3b94a29622669a760818fa12a869825542185b13a2024589103994e3d85395a0a7982518ad2524bd2b05f1464c9530a74843384f8a325a5048d86713a6596b0cd5746c8c51a6438628cb0e63d4930cd24e2a4a08992aa4045693b1a6598378cd13652c8d89913a0de6083d91617c334a309f256438d90a35744989a96634c9d8a518a1a6a99131354bd3703d95727e6694116a1a44888d93f18c34d370f53049d89310e1a65289b2264b895828c9f40c96853a5e19a4b8a518a364b9)))))
(br 101
(br 95
(k 8 20 0x222aaa5623ca18654d92b28684fd2b454a984883fa7e5345aa421b22a490a9e21a28e9092d47c4ac5343a96324446c8704e90e174a98a90ea898a68870ea868438da0d9254948c22561fd3349c24493834d131525445d8fa12a378a6a8a45414d831075c419c4525211319c8727c21d6b5048f90d26e5145ad4d0b55f4808438b18b51d5350b50e42d5111355dc4ac9f15a14d1d53340c4ac26aa6a060fa5494743c0ce8184392257c3f8a906712ca713d2ba454b88932224b48789992925a46c8195d4d44d481a8213e2544389329c3641f53524426a8d97625a308948692d4f5)
(br 137
(k 6 26 0x5518a4aca88530f24ec9e9372f62f29993e5bc448a918214c6689d29e49caf8fe5f46c83730e63d3f1212d413e51aa626e398d306f47c1bd11089574478a796612a3090d)
(br 131
(k 8 28 0x9f095890a6a4fc9f33421d410e602ec7d4d494ac657cb093729e62cab9595049e8949892d25ecabaa64544a53f1351ac9f1335543991b3d42664fcf519a1acac8a104353c8f9b219abc84f923236266534409354ac9097906e4884a8c21463349094e2422662ce312ca92914269cb4a6a4f93b12318226a9495314e43840ade13aaf84e8a726695862af209129c518e626a8f84f8a74fc2546112b36527053a4e2743793b08926c499790b23d44896a0419364f86f02f8fa1460fa938bb0a24f89516a7a8378e65489a858c3794e2a44e88d29a3144989b2e651c8a8951065c5590c24ec5d8d909f26a5c4a0a662d50d)
(br 160
(k 6 18 0x13f27eb18731d4518b329a2b44dc812462a494895a5a1d2a389ba3620680806d40c756542c8731461dc408a912a2cc95b1e1664ac948a957c2be338592b221d21)
(br 135
(k 8 30 0x13b4d49185752b2765393f3325dcab8549124ec4a8b326e14eb48d92225653528e27648d152865e454427d354cc27d033d426a0f4a2a9e57cca9330ee6a4b48d92a24ecaa9372f24780a72761dc9b95261cf51b29a8e92028d844895952364cf9752761ea8a85a4f5514b089fab640c13e9599a5e427d4f2b226a1d49da6e22aa18e912b40429d1b26c28e4ad352068f8ac8a68f5222356539334d4a38a7a8a1448f90122a266af880a765e52714d22a308919792362a46696923e4ac1234d5592364544d95f1634ac614b8af223ea288112a0f251831952538b495929e6a4508aca022244cc8f3025e5270a73a41bd3b4f440c3d4a726a4ec29c95112544888cd2d44dc0538fe9a8a308a5e43e8c52026745d8c127c308b53342d49f91e1cd29)
(k 8 24 0x7510e57c3c9291f49382f04b24e4492d0374f44a8ad26e2562b2518afa022b45989513e29a5e48884d51f2f2448259d240457c819231d24840f891a1a0c548d3718740456ab20f2154318c522a599224a425447c9f15a4dc8692b30456488ae623e24e244ac89329a49c9f122584958aca7a81a6a50c2257916328a948b195924eaa8938a33145850d11f2d42064f93f1dc12212c1f87b5643787f1425a43e88d2524ac49966668b49291662d48182453524651c8197d12a2044d5012a4f529c2aa1d4bc8ad1d2245271845849a921159444749294ccb88a78d34ec0962d9372fe00c8d81f2e64cc2f856a460cc1fc7b0a6a4626a99867c752444088190e2a4252b390d12a2d93e1cc9b))))))
(br 131
(k 8 25 0x5d92e4b425c08a268c625c2887f5c48a8a507b5644c94d07b284b904dd6b2b228c91a5a89853cb906345c1ed0d0ce12e508258e61743f87e1722446f0b90a144c8722c5c4869210554d46285394a21c9303da3e285570949424b9512825c4a98510fea28bf0fa1d4b483f10e274488898a7142968c11324a889856a8a26444c952a653c25d2922a28cd904521a4b41174d474a8a9586713a4045697527a0a14d5150b948421c7d1352441a9551590f66287512a4a4a08ee045d4f2523ba3e44c5282f82954f28e8f83f0ee4584a51f2660e669c53d0d18c9784922e0fc9f8349821225689929c29d5709905ca3e46cb894d2664bc5183f0e64b8a527a44c6f0a125e3d83490e668528872b21a44880961ec8b266434ac92e668450874b4a086110d3643784b86f23e2744a9411b24b47706692e1843588b0ee3f87d15a28c5388998224c81)
(br 95
(k 8 31 0x2952d43447cac8a667cb789734e0eab585ca5e47d2d11f19d13113574ad85caa651c2d6a287723e19c52a562baa881645c96128a969532f62245692b28e9b88fa9e4040ee89a7a0b90ce96a4214a0f69095d20253c9e90d5345157d0b92822b4909852ea3144889592a5fc3a9011714f5031374541ec34a522a21328193f1161ec14e5c91747c5992122a4a447c9f12925450445a5a1d40ba5c8c10ce4049e92917c47c9d4d445c45cb915a3044c88724c5042a2ae941242aa8992524cc539031665d48a93511321a4ac3093525247c5394a8891b)
(br 139
(br 75
(k 7 27 0x112a288fae2264450aa51c489611713a490841ab29a88f8f65c89a93a404ba8ad12a12a155410ea3042065c98a045434b482aa022566292f2262b418a89a420d63a89d95947ccd02e91f2e44c8d94b44b49089a9422e4868ad2944ad1506320214a4f87b2821429b8528e60ee3a89315a63441847ccd2ec06aa293531a4dc4d0a121c514691b24b529)
(k 8 21 0x378ea1b4244e91354a490915102254264b3202434a292623444849aaa2949787f01e0a43a94f16617733463093244b094725a3384bccd0f24fc30887172628a3901304434458de3b8448b62aea382a9422ccbb2e606a6285f44c242ac8ac8ee8f8abaa64542cd290d90f22843e85f25e1eca39631129a89305982e44c2c92f0d221c448e90ee14c4c90625a1a4c103529c4ec3796b2b224c8195315512955c97a3e5e44d4a115a12b504569852ea808c50aca3e2b49aa422a652814ab4a42625130a28ee5cc14e1e47725e44cb8b124ac50a1a26a256948792024ec8990d2825985283794e4ec4885d0592cc47c791412b44d49da5644c353349f))
(k 8 29 0x2b49f4a422cbb2f25fc9090d25a4449b9471290ea60c598338de28a29e9a96d0369932244988b58c518948f22562ccc1a4632abf8911234044a5790a2a52af8295292b4a70674ec0ea4f53551c4ac27a185655632764a433a6a4f88b0d628c4993228a29d3733460c909112e42cc8694f1069aa7a3a86b28e4449090d2021324883ab722344084b11613251890a522ec5989313d1474bc630a73164a49babe0ea4a45995a668a7a7625415714d7328a24c378a314f2b4a38e90822e4a556448427d3517240c53d4514f4ac9692910d40429ca512a2ec308c99164b8ae8aca7a5f4555510a35149792d44c08a24c419462345685525a2ba4bc9e92d12e27a4c93e4a571))))))))))
(br 97
(br 139
(br 119
(br 138
(br 136
(k 8 23 0x15952cbb28e4bca49814bc43991142485632f254c2523b93e10e329591ea162a092715a7589b175242918909355845256d05da5e25e7a89b2f656c6095321e2bc4594724e205550aca522f65a4c096d0ba284be9634842c6be9412aa0a156cbd9ad2b422d9b106938b1a6a2525ed4f0d34bc24c26ac58fe53cc18a75cc4a4bd94126a3285d890aae7a8aca1e2c62fab096516152422d4129e2425d8f50bb4a45652314943c9aa96a1861d492424bcbe95d09f34c5f5570ba5c49a82ea1e26cbf0695694a4a19272c62644d4a39431326455d1ea2d2d48264b155452d6d1223222c4b913558452c275352fc6657503e8a118a21c3594352cb18438f55d453ca18ce13ebf9a75252b)
(br 148
(k 8 26 0x3d419d2f1074849d19c8b2ca1424792721e5883387213a628b717e0c25684589d1143d451050a86564838ea3324d4b285b9764bc4f89390e2fc8795753c54ca78a39d64ac9a8a121e49c9912b0bb22c771d21591ea4e8f2147274850a995b256a796524621c748a3ade2424f8a195a2fc93895a1e5785792313a3ac97a4a0d713e51ca792b156594c08bf274564ad1d2315490bb0bb2465bca598724e55c6ba4226a29648495a925a4b684daca0f658858b8216e24ca48a715654c871472149d06b94297899169246564a487911a514ad08b644749021591d255d3309d49c588af15743c5b874a462ec979821772843b95328e2fc588990bb2f654c5f89b2b2a79792da6844857d14328e498a790a3ac52d2514f2bc4952309d0e921d2b1454bcd3)
(br 88
(k 8 26 0x28e2649794b0eeb89771022e44ad4f2861e420e998ab1d643c8694b5645552714348c56c8789b16321a5fd6125648c3b8ad8e92561425c943166a7850d635a453d4b12b2ae938b09594853512b2d22862422e5554cc5792329e2dc409ea0672e45a5650758d324c7aab23043d47912224643c7a94f2ca54c488a125657a8a2d2484b092f49456d331a62449915e1329a82fa5e52ca98090f5064b492124e49452cd496124a2ac2089b05da4a4986d12234857b122043d5c10af1364d423cbb0ee148390811244ccaaaae1eaea84c9572dd41)
(k 8 27 0x1ae748a594555c1273a4a153c438a2a860eb51c931732ae53cb0ab29a84d88b55425e2d4992d25846088b24649ca794b504265250e960418a938a182dc6b13a4acab9751660d6508c1172326698958c28d2a1a9624c0608fa3ab7a1fcac849d7f2d42448111e64c5b9570a150c598b90810fa4985a9d674a6a31e92a920a990e15aa1927564af0c08af264a490a09f14e3441f445926644a785c8a71dc598488c1284578509329a89aa461a69795524a5e4790e907715e5b4a7849a564c8aaaa652c274d318a2aa5689a97225e5045124a214a297e11a286a487509328e56c57850a9e50535056a92aa89a9592ae2754b1355c453d234843aca594f28e604bd96f2ea5fd552ae575591412fc4cc7912f5c4b49612924945252128a2345790f1764acf5))))
(br 148
(br 117
(k 8 22 0xa58ee2742a655d2515d48c4e9212b2a38531493d424d6d16256c3eb26ad8e926a5c5470e9574b49453065ec51d532ae2cca592f53c54c1e54b46422c1dca710e24c5893530a514b692513e19c47a0e2a609d5c42084f2fe33460a92484748b318a2c4ada661423d4484205491ac668509821028c8ab1191c41ad530c110652c8c897a9e2346689e266b688c87f182588a795e25e335252ec564b68932466153904e94e25e3f9ab0a593a3e98309f04e8d6979230bec38c11490bb3d49a84518a6684f91615d13e53ca594a7486090e1164e4b994b06755c19d870da1f44cc9d07514c4d4991763a4609620ea3a4285392ba48c6084998a106c189d2bd2b)
(br 105
(k 8 31 0x6916262d5730641cbc96d033a566696724a3048c895953524284af17e26a588ab92b51c0952d2caa299b0ea2642929587b15626c5d92d29628465466a9a25e389210ea52859458a8a4843895a2ca5a4ca8770b621d8d02ae588cd4d5454e4888a18a196d2ce4849991918a6693948c4e828a56af6534919952e6272629792ce27cd483d8bca86a38b48bb2a629d071574cc4d8ab1194b44454b0ee13e304628ad17e1e44d8e90c1595491672869aab205294e958979572ec6ad3520e64c5ed431432bc296b8aca2ca568a4ab216c0ee5d8f651c514a3aa62869c85d94b3562b52d1432b214252ae615e918a58a48fe4585097d14e5e4b39072b229691936a78408a494a59c9294127229e19c1a57324a59d2f28e69c56497a660ce2d87726a3164992b15344414ca28651212b4a791150cd7)
(br 153
(k 8 32 0x4096509d52c5349a92328e5892f12f4b43c9ea4e94b2466acaf97b2e62ccbc96d1ae2fc748b11492ba2051908156c2045dae232a3c8a4a6a4e41764e97317e13a45a860fe4cab20d61ea58a8a13e29231aa996d32a41cbf93917e4e9451cc61c2ec3b89f14e7a87929248450d6d1d2508b69072b2628274af96d3d44f8712e61e44c8c51ae3a45fa562562924d43f89f2e254cb38239764e4ab96512b31587136116b999b08b57c1984597e14227ca99471322dcac89b2ae66cb983314e839230a49168c83d8b61cccd04f93a4ac264388a11d252c2ccc522c850668935649594543c232b2859cb998728655d4b524cc84e95a56c5883b9429389a94914222c5243a976274c1)
(br 150
(k 2 1 0x5794b)
(br 145
(k 7 20 0x2e6938ae89d53ca089391152c2c453a8a24252ca790a2b667c5bd2b15b274559670ab27c49c8b2bc5795b49c458c13162acb893513e574a28ada0e15aa589b23243d5909395e4949594b1d23b8558ada8e4d4cc8732fe27c959ea0af5ec93)
(k 8 27 0x15728e5bc229ad0a660c839625cca48ab90a69cbf86715a29a132534af1421425d88785e674b996f17f21c4599a2ae2ae668ad222214498a51021e4439833d43885f93a09d1163da9609d284514b1304274a2a5e29621cd71d20d714f2841164e9eaa58bf0a52bc35cc506761c26a5da8a5fc2ed2b02d8af2eca717951c3c83d4bb2fe51c9a99a2149c89d2ec508cd0bb2c4a085714a3a44c95b17e4ac2ec9a94529c2746d0592142bcc51870da2fc7487914ad58a38909762b4d58e914e558334a49766085390211ea58b355c0964583148b30a5351119a102a484e9ae2ae3c84eada296a288528e116608fe08314722d7b0e61855ecad0ce1fcad8c128a52c2acd749c2ecc3857a72504b497314219c4e8f50af484af8d724d43))))))
(br 153
(br 88
(br 122
(k 6 22 0x27535664aaa86504469072ca2f6b685699a574a994521eac8b51593045645aa266e4274ca88d5e4958b194721e2ecbf9d538261cd09610b52a62ed85242274959994642b26094e13a5f94d)
(k 8 31 0x4d45949596d2aa9c8458ba1ecd329a584478a50eb19c4d83396a55c434b72b63265d8ad21e1164882095933417262af21162fcb318713922d1303b8b522c898bb4849311311e2dc87852aca122ad8bb10f4ac2dceb1394342957927450c22c5fa26604759592422b45b24e12b12b58c2d49318a48d3914a11e434458c521e5c8534773a42ed811132dc5e49c9d60f253845932508698529211d62429c9264acad94b0ea2cc86a3221a0a12944094321e1b466935594315390f2244a0959256a288c854d3921e52c5a843483a72d59735c4c0883ac256c4095d10d5042c68cb2a0d322d59041ac631e9ca9a20e3c8b0a4216134d1309caca4848693a102534b8aaa0ee1d25b8b897260483a6a9d84d53b077564c1))
(br 154
(k 8 22 0x4e4908a7182504b08cd1d29c96ab190d11630490849a8635c750754b4684bb16110d1d2294754ec2d4868bf1d6cc84e55749c14e14e508b3172534ae9273a44d03a8bb3ac7f28a60450c1a59556422c669ea2c650ca284ed073aca5927143564c08f505ab32564bf0771a226c508f50e941ccd0ac93b3a5610669764ecc394b1169caca090a86b09670b251c9d8a1965234a59551021d64ec839322845ccb294b17e35d390bf25e8687aafe49c2fc9ca564e849c9d1ea3aca28c38a12745b8751a219c2e92b0ee4b4e48bb52c6b1d217322c13c9d24c3a4cd0e910629c878bb58c27429467296534ab92f1632ec4f9a60d23a4334750fa2d4c10672b259cb89612b626cb193b1592dcc182291e3c8528b72fd49)
(br 82
(br 134
(k 7 17 0xa688b0c229c4e94525a29aa48992322b652c4ea323589789b35ea48a2a0e2925c44c99957429235a9a1491ad410499762e88c91628eb085ca261a62443f9d2172274bf08b21e2926999ab281a6348b9524a58413322fcc5)
(br 98
(k 5 14 0x172a6a42b0ab20d2898a4942968208ba11691891aba3a4ca94121e4acbe965)
(k 8 25 0x3480ea48aca02923c4d87d1a4468715649d07720490a3225e0912742f2498bb1494ed2116a122b2834902acafa4643c87f16a22cbc8bf0961dcae8908eaac8933d4464490a988a1a6ae9272640f234a9a0f2428264594931161d51909d41c5e54d1224ac564258390ee1fc5d979524093245596542748104f9022ecf54b4264a100925a5e4274450e2534959431426d47a9612ba124ca87918457c61c292a69654b4469432c626cbb10a48c3c80d64f8ce2ec4c8b70622140944694335c9d1a543cae92b069136214499a621e5f97203296521e2b5490ee3d5591654b46685d8cd51c5f84889d09d119594691a6264498a110a3584e8bb1ec41d7b29a09d524669362924643d42447a87521e4e9952caac85b97e575610b8877176ac94d2c657c918cd56c53543256538b285f8935245955d19aa28564a4a5aa08a08594b512222c40885464e9)))
(k 8 28 0x25a10711614e8caca08525a538b7166135550cd3d460846495aa64e8aeab21342c87d2ce6d4d28bf04a1747492b2863d4652e44ad270b2a7230a4e849ae2504938c11025a8a689116a3043a89d19a1b4408f525a308979411823344ea1a272214a1264b085aa922c622656c4883aab2334335495943c9951ea4646091a2ca0cd182b28f55045a92d2ec0a7504ac91923545053a5a628428c52762d49c9190d26d468879172684bc89d0b9614ae92d1ea28521))))
(br 163
(br 98
(k 8 29 0x45aca4e4ab85b29e2d43f95b2963ac6986d0fa24a0ba53441a7219ab29422041a4ab0acb2e2ca9c9221a629ce907717b54c93087116244b9256588852922ec9689d0a4a4252c899712466ac49c53d2d2a61a45f91330a594a58a492d43429c3a96517291ab215929a90962276ae8615592ea55cbe98129e584a6a8a246a08a18af3a495874858aba2042054928a275252944950f057886a72939212c224eaa890927272a0812a5a55c50cbb07f29c4ec4854334c50c4ed275245252b14343d11)
(br 88
(br 136
(k 7 23 0x50c9a9a6c2a862eca58bf26aa68812942c8569c126aaa89ab52276c49750c128629e9a9ea0d22e56509d9ea4c89a94b4ac868284409210ee664528f521a634879591226a4690692fc6088f3825a85650d10d4ed190d302294b49d213065a44c90d232bc86a4f52c25a458543382242bc90d5042d2d496d2f250d39)
(br 122
(k 6 25 0x13b2aa4c90713ab4a6a5b4928b4b0a2d450caf1216e4a99130994ac17545143104b08a59872861fc8992b3725c9231255e451519113246a68958f21795049dab221e5649094126a3ac81)
(br 87
(k 8 26 0x2d22348982e83a91e14223c6710621c53819c5b2643f85d916276ad889a82176a98338f20f258c9a9223b8509d643c21e34a862ae95820c671d222c2fc7b0d629ca992b21e50d27123127282585213025545c43ca4a2724c8e9074a869a8b08e927286891a322ba4e4575591593a45d89cad224a4e52108d0a5485194ec4d4aa925282514c18874ac4f2843b8433561fc1587b3165bca08419d622cc388f14e57c5f9532260f63ac5386b2a66987583a8ba34cab08d10614a938772442844e88b1225d89c92743c5152b18c5d4634bc9bd2ea515712da282c0886b32272a78a7aba43c5e521125276554ba96d1e44854d1356543a5690755642ca9d96916d3a4a69130b5564ca8a728a43d1905b0f629a9d9250774d4a99432820451748b49c0ea3d97e24e534515194ac59)
(k 8 21 0x28a929712425344e55955cb68a592158c2d4ab24653cad834d2322c50492b0216350d350c79a62ecb69354ac2ae899812a653cb68b511e434ad9352c648d731390b74d4ac85b21a758c08b0aca4d40882b08a2b43c9452322ae66891182564a08bf14e9381ac49824cbb2a64ac9a87b34d572865cc4e92311621a7594f24e3f85694f1765648ca1e17f4e452ca78ad5c458d691d202dae22056546458d4d16930452c8c96129e918879395645a48c9a64ac2c24d49d19a5d46097325625636a4e11334cb1828539334ba95b2b2116938c1302584555690c12c634cb4a321a624ce91dc2dc838b93ac5d4a689ca4a2c29a8eb4853b))))
(br 83
(k 8 25 0x15b2bd2121a282a4886b362ca8c8f5159514ae8a2a7224e928ada5a62c2944793924a2dc1584311116d630cd2ba5152b26a256156699021215ec9a93913e28a69aae246088a46594abab650c7498349c1595f10634c670ab256b7895888a460ce8684f0b62dc7a95524aa588892d2b6444ae8b753cb0a421ac3283aaca14d4b4f52aa43456c48a6a21a2754b1632964852507b24a2828397f16e438438810f210e9a95d24e56cc10b9ab62ba92923135484cd0cd2b2a283a43f8af5943092d2c24345694f2922848894d1725b49395928a9c8ab8cd4aceb0b71420b2a59432722969285b9435248c92b09a92b0ea469410fa2444784d16e2b46099a5d83d8992964d50f)
(k 7 21 0x2ae89a9a1ea16a9aa425042e92b2422b51131a5d4b39412b2d08cd28a19ab2890a9226a3a90d0752b252c8696d36a594a48b299a9c9790a5a763d47597b0b28c113a9aac611abf9952a6514959132f29289aa5a24244425688a268c83884893a4d41d48121a0d2a48b7092242568a1113061484b91415e45242d4b91744b565069334a5))))
(br 76
(k 0 0 0x0)
(br 135
(k 3 5 0xb092329e2fcbd93b)
(br 98
(k 8 28 0xa529c91204b09072761441228694a5e5650691242044517e968888b225a4bc13b5c4cd88b2c6a5aca2fcab82ca88a4e34c5097550d490bf1a644c96aaa2224bc204a4a5aa685242e5134b4aa843a8241c2e8592f23ac66ade092ae812286834a9252a8a1222764b4bb2829084ecb1ab241c578acab650cb8a460811a52504886684119c692f26245a8851d42e4b18ac9451425355b24a588a4889a5a4bd2b05fa225243285d1424ec3a8772c241c9295d1d62ed390931ae50c458a110a3345798932a55cae94529a554958f202453b2822fc5588b0ba4e5250ca1643087110224aa589ca462e45a848ab2214aa94d5949692b24e484e9)
(k 8 20 0x29625e2746694512f14b335350a115e5284bd65242a0897af2a489796244d2f3422bc328f514b4ac3a96530e51461c66a9226c95a962bc0e64ea4253c524a18a1156244cc8af66c1f4508a71362da6a13541c52d2b25e53c1994d0b626cb12a624289823cab29a5bca794919a4bc9594508e9d8d250d6915e5bc52521326256c397529a604a99892f65e42bca2a8244d5f1492765750d12f1493ac888d11424ad2d12b2be51475850c8d3321743089330e26d351112c44d47f135256558959161169d8888a58ba6091312f434256459452923ac19875a6a4ed2d2e426c578458911dc2c88f12644466852a762d44bcb48af222594a59592c43ad0d14b574a98909ea0d6a4889a8a4ad19))))))))
(br 117
(br 131
(br 148
(k 8 32 0x41962294334116959632c4528c128455892a7e09992e588c60fc20caf05f4e4236a79392ca2bcc50ab0a125c6d06b09e5d82be8d9330f61acb18c11265bc4193f2924954713a21c398bb2565383145d89e17c7488b0960fc5796e336102b195f0c62bc9f93915b5cc2398d236478b9a9e5093f26a5b4398d30bb334608991162ac5a8470a1314359392ae25c33487041ac697897926147315590794cc56c4b91e13f25e2dd632724d45a91512e314479d233e494b694922a24c5a8a49d211c29e4fca11822ac2389916a418b711e8d83a9591d2a9843a563b890858d2f2ec29297a5629ca79352b21269f895a72256a985db5e454c709f8850d661c2b99a4cc4ac9912b1d45b8ab0cd464498711063045248f09313f4cd2f07d1064bcb295911e4b4b691914e7485d85b53c49460aa61d2594a09452fa4cc9a8a72b2235150792b254c9587d2744545b5634849f)
(br 138
(k 7 26 0x322ac8d12fe5e456cb19323145c86b0f255cb9847a66282a994714f51450887048ab63145098d2f25fc569632a67481155930a53c589450ba284be8d12ba51c90aaa14f4d50d0e929e8d82bcb113548450ac21d2b68af8e92aa9582645a8810992dd2f4941f45c8a115a48549)
(br 153
(k 8 27 0x16e4e8d31822d4c78ad1322ac668468b193f3344089fa4213e52890942434a713f50419c9a89910216c558771069784e92f2b655c668a725c1722b4a095727c5a90d15622c5092b59c2949c8812e65b49588d21a584b39195fc27cc392b19a25e6088313a1ac5397607734c4889a8da504558c116a25c3188b3a429c4348125e4e445962149162564b892f1569f8d12421624b92b15a4e4ab903176b784bc7716e2d4b794110a2742f8539024344598a1bb58c58a321625c9792c224ca494111a1b4688a2a1a242b793520c4658b1672ba5845056f29255ccdb1a2de59c234b12b61023a44689d66c4592e11a14e4ba721761025896f14a334cd91b14e22cc695608b162419352722ad731416bc2722c4ca8eaaa85d93e0c22c44648d1ac08b25cb108b2ac3589ca5e3d44987713e4c85c8910e6304a48851652d44f83594e61c6689d3060eaaa8c54fc8f)
(br 163
(br 87
(k 6 21 0x35629c469534847494a5142b48721a2d460853a6a09720cb10a72641dcab0bb14e31435862ae62b50308d34c2c49313a27c2ecd1)
(k 8 31 0x1428193e5645c8ad0eea78c110a0fa198cd27225a868a52066bccd840c6b18226a1e4cd27c066b994f01e294d78ee34c5044fa4a0461dd1b0568b611aaf90e5384f88e0c12043e93b16a2e45686b08e2ecb10672e62e4528771a618c5a8470d617824458ac621453d1b15b4d4b3848a4a4ec5a8bb20c3d88b0813144fcab05da0662c4f95d21a314b495735634c92953236053a92a7a8212d53c9a94935634c5d95f4e453d3b1535bc971491829585cc5b1022ec6283710e22c5881f2be14f58c929352a66993b08e18a2c43c92e5b8304a702452113c5b858982314458b54fc4c84712e4988193a0c51d2334a711b4d43452b12626a5c88b08e2845a82045088b182514acabe55ca993b1ea1823196214529cad1560f22144e93e2b22d85382363497316e16295abed984728a5c48185b15627d4d09720c5f))
(k 7 26 0x2ae554116af8d308f4bd632de40ca2962174558a116e1269c8af2561dcbe82341d535102314bc8aa93b5a486840d2d2da31453a32162a288caae25e92ab6102a4858a564e44397604f19a1728ca9e969452ae4bab61ccbb27e122478e90f222c23c57079122358668e929c4e45d92627212e818930fa2845d96217525cc70af2b40ce979064aca515b1a22044593a17c4f899)))))
(br 149
(br 83
(k 8 26 0x52c8aaae51cbd9392eacf8bb25243450963082314ad98f2820814a445455d290d314d4b17651d4f0a113a25c7b16f0a619c6b0c522a51d7f11108d8fe58b0613e46c8708ca6628e588a129e315670b122a52c2c52d28231ea79391295244a43f23260c5d85545f2365f452a6613a3d8c52b60f52c4a48fe29a25a9a94925224c7957c0508ce5299d13253c5987f4a45045296728e4343f94f1d47a860976163265690b32c453d190ce90d53d5b03f8974a4284690ea304488ad2aaa485298a668af)
(br 88
(k 5 22 0x749294bc488750ba4ec5d8c525a51c9c89907e2e4868279164cc5555f05d1063f8af25c358ad)
(k 8 32 0x19d2f08aa524bd630ba244a3949132a58ad2664b424cb310a34c4b8c111614d05e25ca11161fcb79331664642e885122264688ad3349f0cd14c24c46cb3116166608991722b45f05a93e2845690e25ead8978bf91532e33947166126698c125a22c4b8990be63866a9e22a08b4545d98e25c3054f12f14a2e90d16651c999060ee2cc27d5f09e25caa8990a14bc4391529e17c454b915a3c8668a1122304a096f15a1e451d491322cd7513914727d6708a83392d2222324a45f10a25ecba960bc4394f21a172b38bb0875fcba93e46c3d8532b64e82be8a8418d312657d2918e979472462ccaf11b25e2bcca85081c49f1022cc2d45f11b1fc4392625e4c83595e0b527cc129e948499722b445494a6674822ca5126142232142948850812d42e8a68f23b90d10e4b8b89722743695f0af2cc4bc6b24652cc5)))
(br 89
(k 8 22 0x7713e0b74cc9d84a4cd2b62453f15951427d4d4640a113a4449693eb1a9e14a276acace14e9085284895e1fc5b94112e6283349f5fc12908e242a7ac631c5b94a1d229eac94524e4849f1212ca4942c91b28a49c9d9353345651105bae216e9f97f4cc4cc5d5241267484f99a86887052963464b114903c93e9994f30659c3f97f2ea2326692529621c589ea083564b19712b65fc7494514a2c4ad01749f8b7122999623a45794f2924955516309f3d45050d0e94d4564ad2aa0f256d110e95fc43844449aaa4d4b18b715a58a2a2524d44fcb125a2bca48b28913145c8a10e21449a89f3a454d2929e09430921162529412b231e888992aa43539)
(br 83
(br 67
(k 4 9 0x106a385690240c689272ae27c47919)
(br 167
(k 8 33 0x1060a294d26a67d9128e6bcada5213ebc94b1222921429497646c938aba72344cd1254544a44557917224aa498d0b25349ca42252ac95512124a5644852359c122204a08ee484c50a12aa264485792de59cb291127252d0317112958c48927272344908ad2ce2ed1908190258825c194cd0eea39752d231c689191022824fc9a97156458d4b22a4e44f8af176868a38a10ee8d92131e64ca583f0be1ec8a8b70fe23caca922fe9f8a5a6a2824685912955c9683b95e1428184f972142608408b925a6289f93524427eb18c512e2e44887f2f240d3914125a4d49f94b2728685096228eaa8ad0c5464e9)
(k 8 22 0x9384655911952c2ce3ca2251c4657f26a9989aa8214a28e74a225249c923334335410e958451c668ca2fe298a5a3225aaca1a14122214d0d1a21155509f0d113f5cd4115b4d45cc752c21414fc5949f52c57a4a0773a48ca9a125149464c7a964fcba8af2fe4e8408bc94951d2101fc672722bc1583f0ca14c868b70f623c24503294aa98a28e4649087312e2746695f0fe948ad84fa6614b295252aa4d43350d10d444949762923a494a2a22211e4fc3595f4cc668a111a0f24c8b389f15e9284e88f15e304bb0cd5fc1ac4793f14927d19133454334485634a4f50245334642053f1ea5049a8af22a4a4a39392aa584b1)))
(k 7 26 0x1624449a9492962844f827a5240d2f246162669761622b96f05da4a908588fe15b2ec5d15a4e4aa80fe27a5e8a85d84b9225544f93943418a588f215e27c56955272162949d21422ec568819621e42944b8ae59c669ea0af4549d)))))
(br 107
(br 136
(br 137
(k 7 32 0x4ec244c510e13c2f88f18e2ac5b8614ca9594fcbd87b2a650ca38ab4fc3592f2da54cbc8710f22344389132a24c5999b2d25843da324ec295750a55040454b49392f2825298a4acd9142081294ba8a10ee584bb0bb2b43155518215a4bc9f8b318e2944c9272561fcb50558489166293e02ccd922c62a665545a89f14a2ac9592f24e40cbf)
(k 8 26 0x2e45690a10222cc50c51fcae8a12521b23c8c71822ec4a454cb28672364fc59543282979612b6528114c52d43685f8d94d451c4ad2912b2ec6c90e26a5944caea1274bcac94e0c515a8c96507959c314bf12b2d42d462972284608979765bcad9752f24d54909b2564d49f895a523046392f2b61fc4aca71765bd4f0978a756d55062a361ac9d92b2b651c998b318a5586529e2dcae9412925643987f0fa26c5997e05598a978b313e2fcb918e2ec264b29334d4aa88d83fa665a85d9820673145f8bb16651c5a8c711652a1a10e2cc3492945490849853d2111e5d8569822642b52f09f29c4a52b2ce2fcf5))
(br 82
(br 148
(k 8 29 0x11b2425d84f2843b95f08e5cc9f8278d33641785f0118ce538ab0d61fc2ec69ab23d48103b94f14e2793f0a134c9390f0be1ac3f9060813647a9321764993911e1631362724985b27e594559011ea4b52f0d914224c8794f27e64c9c9430790a43644f25a51c5590152c4b4bb09fa869088f31c1429992b2b22648d87f1ea5a8418f52e62ac1a49b06b1a65b87a932236388b52740f24e819c3593a16c9992114249c1fcc72022dd4b07950c364a187725a53c4dab22d4b30978568f24d4b487724e4842d8b5202a592b20e23c9f02745d87713c4ca9e3144995f0f52326c852cd91262f8339331ac1e52b15b5fc4f89091e23246d0f22c28429e3f8a691618cc89631271dc998a79651669f85987e0314cc8f0a74bc4cc5588f4e4d903c9a629c4d85b24e4f8b50a1404e903f93a27cbf)
(br 178
(br 108
(br 150
(k 6 20 0x1a62c2a5a969f96f0ceb885320e4641154517131c47849a828988c93e282ba833a7646c44c5da5e4d4a7959)
(br 128
(k 4 6 0x8b50d4b0e958c3c8a18794bc1dc97879232ba91b)
(k 8 27 0x46452420635a72a594728641cad93b29e5d40ce6394306b2052f27e139114979692b6584c094927643d3f29627cb796117643caf95b2d25249798110358c6b0ba53d2509288130a8989f2c62cca794d12531c4e86225e9a840d250c251ca793f18e2ec5094329a18e339ea2f244c44d2f5040774941ca725c4b0881a9214483822a320fe34cc088f20e2848990323240822a9a1434954108c92299852420563139115252c241c8525e7489f89f85f3025a41f8533a487848a5e1165087487f2dc2049c94f29a4bc8504946b43c819993024e844d8558431674933226574b0a8226a3a45d10427e7492f21e53ca298156413b2baa58e92265ecbc9a513e29669a32584dc8b08d2264b890312f4cca29591e41fc1dc5325e27c999031561563395934a5049aa4e053902664c09792d250ca0935176929070b1a965e4bb927176694999812e261c4529a3d51b)))
(k 8 27 0x2061a69989b21e1ec7a886a36538b508156c3b82515d44c34c5d24a2843591909e969630b61844888108651ca78d32364e48190f2ec16e5d91610213b23c4d87f09140c4992d08a3591b1422e40ce459a61192442288208113c310930339224088b1e41163c87117422c9f314126a59132cc40c3c91331c4cc0d6266afa324fc9391b2b64d4149204c5494a7a96296a183120e0452861c4358b720e9990d0a64ec47a261331a4cc87b2d234c4c9354bc44c3f099a9622c2984591e4f8a590f1161ec299072ea494a388f26a4bc9314908d4d4539713d42b28c84a0ca20c3387125a3d44983f1725d93a079077245330f62ac8d94714b27c6997e14e133206539a646cad8b53a4206604b396128a43c489394d43a5430a1a5e8c89798e26a5f8204c71e44e5130a5a9240c5f91313b4e45093549c1d2a4a360a7244a38bb2824d4bc9992d25143f89343501))
(br 154
(k 8 23 0xb75a4364b489116a4b52f0d950413aa1a022d2a39912c229649499a7218e1ac8393b1a640d5913b20611e41c5b92f23650c308d2494b492d07113a7a849142103274b94844cc56c809332722e47a89f25a34c9391b4bca3a922661b297897a021b29396913951c1acb92642068094f524a192525653c2d8833065bc62c22d4b1fcd908b0fe9392f1434fc27e3f94e08629c2b87f46c2666c9a60fe4fc69a8e272404a787209122c9f04a13e2923b8a12d4e90808ee0725994723634cbf)
(br 172
(k 8 31 0x13311634c81819cbc9321764cc9f8ce40cd90d2634978625351315b5d45a8911135744bd850d907444d4712f53ca192729208f3144894f13e4ec9392f10a2cc638b53428c88194e1b27a94109992229e818932722664f84da860ce5c8850bb29c5985d98e1767a8b548419c11a4fa322cc978a4a865049c8f514e5d408a4594931444cd91135bc53cbb2740f2286909130ea29cae88f4cc44c5a94f0fe5bd2713b5d43d5c90878995f52f14956c465a1093a3231c5a9911eaa6863b1a133464bb195504a28d9204364e915b4342041744f94f16a2ecb79631ea614a69032eaa48cbae266427440897a92174b88b51d26646c831282535330a1a4e27ca793b25e4e40e4b514f2ec50c204f527245893aea9089c8bb43501)
(br 160
(k 7 23 0x1fc2061a4a78b54954921a05d3153911351cb48978a29b24c8364911044355d0b9a1a31c7a969206388978d904116a4fca18d32064ec4f88f29e46c93a9614ed49c90e2264999020bb524b693b24e654408f501c5252265dad24cc62a420a7204494d32da534ae90d0e20d34cd952b62d4e90c527218a3497e0ab292a58d2514b39731ea2d44fa5e29293818b5a6e4d4893b32292bc81886c9021fc5aa664343887a9272645f8459d24e501)
(k 8 26 0x236d598728e40ca4a76272a5a021494e49791b3148685253b272664698491721e56f14b4fc4652714741c9580d280a922e68694b0c51d4bf890b32264a19032569981fd3316a34ce91192564cc9789ca025bc8d9b20791692a66546918e9099917234ca187528e3a49392b12b364a5b1a0e94e4979432361ad790a4a02ba89792725621a99a8a20225624d331a62d4bf13b14b13e2fd3927e2044fd0d1215bc5a8c72864bc958bb24e898979ea202664818751851d25e495975133405491ea364a2ab6332274228a70ea36452451256684a58992720d952d1911929252d7902e5b3342284c8891176265331713148c93944d2d))))))
(br 98
(k 8 28 0x5b452cd911b5946c85090e52421d912041a547069082358208ca20e968364811c42845b92625ea286c8fa948c087d29a49ca296d22aba84e84794e4885592913e1dc204b51443644514d142276caa4214d27453943256574969392da5143e9210a234c458f22420772d5491b2434968932f24643c8ea24a5248501c49d22c499450a21eca18d31362ac3b97e44c09f274a192108a1f4a68d91262d4839021d44053b25a21486893a26ac841cb51745c903)
(br 148
(br 64
(k 8 27 0xa70c124c808959664643b8c71495141a4351072324acbb2a612629c750ca14e928ab07d0ee5a84e87d11a1944d87111e16a6094f166515431432564044792f24a54c998b71812eca29650b721c1f45d96a26650cb692b3022428a92f24a5949d0550ea3c94205b93a438c122a4bc9088d16a8d8509320ee4ac296a285a484928e916a104ad13524a1e49387720e464c89a90d25944d48d09d2964396d0ca22a9789908d51441cbb2b26c846a9620ccd84e8f254cc394726a26cb688b1425351b28a23c4fd4332210e50cc713e2641fcb514b5641165b49d48452c6b04bc8a96d26a5fc5fd491cc9d2361fc4854312f23c4bca125614e2cc4f92b28a5342488f116284794ccf5)
(br 52
(k 7 28 0x28e2ac4d86525a46c27cd903f41c4e9a643c0ee404c10d61fc538ab13a9985ba323d411e509761760ea2ec4ea925a84f95f17e29c4e92f21e9594309d20e5b88c9563a450d2b0b724c3f91b07a0fe369010921ecbf0ab1dc4187911a5243e89b14245443cbb1210e22fc358770fe2ecb5080936176454a11011e496982458302a1a6a10e4992f2ca4b4a986b0f23d43f8bb2b21155244196a364c7)
(k 8 23 0x24c46cb73047a87126a2ac6c859c5b8f50f5564559b21663e8538fe4044bc2667aa9622cb684590e4e83e9824c824c2087d132469951b25b4e908d03e9d24049798e25e5149f89f21e498f52ce11a4584113a2ec3c9421ea1ac3f96a1ea34c8d87725625641c749b21ea2792704e9ea3f87a93e06424d0f0329b2929010772365a87d2fc908a49a64bc4994d10e3645d9670bb4842ac9f284b287f2b20664e85f91624a3c89a9320e95648d94316e2643c82d24a31cad050a6a49c6395315a96824d330fe1e43691b09a0e44d8a714218c5d92b12f15a6389a9331dc1dcb73d418121c279422b45589d13222cb29592d475)))
(br 154
(br 76
(k 8 24 0x5cca19164ac365031361ecbf0b73a42cc4ea3611e338748e608b2866c9010fa49c358730f51dcab04e96e698398ab0ee2445fa5e166638b391b28631c8389b25634c870b72663f89787d30424c6c9332840e940c911825d45b94307722c2cc9d20e5a48d92f2561fcb509118227640c9d1421fcb910d2565a48d95920650c498d30a5a6634d0114231c14ce91032e421cc113653a963d45a57f286554a793b2de624b38a5b0231c6088d25e2d42c9911221f45c8e92825c525)
(br 95
(k 5 21 0x27c4883f25e49c3695b0c25a49591b0fa454a18531361743d8ab0c620274877)
(br 58
(k 8 20 0x508a1a2a1b42566c8f520297836a8e4cc292509761ac3f88b13618213e3489b0f52045587108729e27c348650e21ac479b24e87aa420b7274498390821a4274a71561dc4dab207aa5e6c8ba0d92065089b1021dc9092231cde853a9e1b45b87727e23ca12ca256d481b4a127c2acd91360ee4887f11611aac9d21d229c491151361424f845850a361a4278ee29255874ad21c4284bb10213e2c8438fe08b1a49d08f29251cad87f0d25a48d92520e2ed0313b142206b4881484b5)
(br 90
(k 4 8 0x1dc8394f2562424e9691421fc5952f)
(br 144
(k 4 13 0x12ca788f0ba49c1a85528e31c248539d224430925)
(br 70
(k 8 27 0x21cb28538ab4bc3654709a2cc3282513656c3684519502440a1a2cc8193a0a74349d89d18e40c4d88116e24cbb0a592f2ec49897b5a928328c2095a965ca2a12b21d4312f64434c9288b26624c4e9420550e24e859c9d245010871031022cc0bc8d94329a9793a1f4249455d42ec4acd323631c8189341c292438d314f29c8193312f405590b90ee40c5253314231c8088209d0c21dc6927e5a44f8ad9154bc818b30fe4cc499820d91821f44898910240c9381c86a404a11431a65391b0c12dc4553b08b1ac266498c714e404b30b726c2e4489561824545b8c27484988392b2ec2ed330d34043a4c10ca0c12841a93609226818e509d221c558d94542ec50916182454610329724886c8d62b6928b31331b23f8ba0a121c4085089f0ee514a089327e2dc43a5e174f5)
(k 7 31 0x1f4809b227c558a70da0240c839082134a49270b2292348aa5a4929650c229216e3645986d286749694545254108a1fc455810d616e13c2e653d2f654b29030554ec9386b1490b23e826c87604156a49071662dc452741760e5490b2a28274358875249f94128e40c3f88f11627c5099118e7a81a411ca716e1c4418b320e1ea4d93a174454e9564454650a729e26c3f89f1762cc91)))))))
(br 80
(k 2 1 0x8536499)
(br 160
(k 8 27 0x853820f52368a8358ab122349472ce11511ea593a22a90a922663884291524c2924348112133a6a48da2a1023482d5331c45651324e4ac0692049d15a40c4f8d3494484455250d21749116428e455492e64cc81825e4e92b15aa49ea149204aca1a5392d0998348b513631c8da5e5948190213a898390b51c5010ac8b2bc84945921a9c8bf1253a42d45947a899903205010624fc9397514e4ac4292d1552ca8687aaba34c6383294311a5d4aa95b0ea5694524a16a609323d48992b0ee654349d925e584bc8e9494d697128a174128204f51223a8538ca1324288d17e5749693922a2ecd9)
(k 8 35 0x6542743587f14e30a6384f8a725644d450c756c2746510d2ccb9206304809750ea3d44e44b42ad1325a1ccbca6613ec290f28ab286caba534535550d94bd590d904f21e4bcb92148d8998fe53cba8999713d47482c8754ac3d4ac94e0ca5750113309990716e5d43294f0feb88b2a4e4044cd3925646cd92aa2565384398e10a5c8499828684e49d2d420e3d5596044bca295b256b4851c8194e4ec5a812664c8b0ee57c8792f13e296818beae20725387a95626c9da660ab5944d94b49c96ab217486a324c829cb92ec434594b952456c28a4c8c10ca2323aa9a2d427e999ea10aaa88ca922b45d90249490915))))))))
(br 129
(br 128
(br 154
(br 131
(k 7 25 0x1452b62b62fcaf9452ae27c56c9d14aac8acaaa5d4a48aaa5e5745a8a128e14e2c4ba92f2925154f18b195139584ce87708f55559382908b7945266484b0b5e294588c12fe5dcb0af624ca099330e1aca497517b55c558c3a7666c459231575cc5ed6f15d276ad8b792f17e998578a5484e9)
(br 151
(k 6 20 0x13617660d7355c60a965399511e1ec3f8af18b57c26cbf53c4986b24e1af60cb9af632e3b9a126614e5596f)
(br 167
(k 8 28 0x21e26c4b91ebd81ec4baf627cdf84d8c2ab84d84794ea581648d59426c4da962c4398671d248c5795f29a4789731627dab10f64c10e3d8579d2178938ae08626c4b08d24e3f826c26c8d12e15caaaae1d23d8b61650f65384b15e23c770748b124e4783b0ce534179232e617c3b8573264581fd9524e5f823ce91822c44e8d318ea38ca8528811825744c8a115e748479621823094b0bf1dc295210b115e46ab604323c468531421624d8a508f2041784daf66d4d587d32e68c69858a1e1fcb784d98e2de2f89193e51c62ca70eebf8122878e91b2478a116a1843b83b95e35e5549715956ca38d34ec2344e5211622843b97f246364bb)
(k 7 21 0xabab258c9397b3262bc589452be0e92b2bf95f08f55452a4e55c58d712fc304c7149284235212de16257ab605992e5ccb7ab643c578ce2ac4ccbb16f2fe9182fc8f2726aca2a962c62c423cabab22aea28af074ab6504aa89f49c2fcab0ab36456cc108d2ed610970c723c7b060ae626c3d94e51c26d3b))))
(br 164
(k 7 20 0x9c8812665c4a51ea0e49385f52f1ea4ecaa82ad2759c8395b15b14e998408b2a08a093924c2723c97e24ea284e54d2964cd192825994f2ca51c9d899a0e0ab5052f12f13a1e49091e1332954d2aa2d42d44908d164234d117e24ea28e9182ac819c2448f1413a48c8c526651458d392942ca749212661f47a9452aa314cd0564a719c5795b20e234438590d6554478bf274244d11392765089d8ab2e666c9984cd3b41c8da8e30469)
(br 170
(k 6 27 0x3445a8688912ac5aa5e0d15652704593b5051329651c1d4690a71f42fd1b3024c84530a574b8856499534564791d2484a28cd18a30450969)
(br 176
(k 6 20 0x514535214cca591b24675cbf88d2d23a4b28b2a722baa08ae9411b44648da4e2baba899a8a588a294d3443d57d)
(br 140
(k 7 26 0x27ca7a4258c93a762d4638b1a0e5943158516629c5f89912152ca694b2ae43c5f8d315e54cd496316ac29bd1226243a9c10629c8b293918a3d45910714d53ca58a7204ba8579392da53c9d963514165990a71661d45589ca962fc5d97d06a5c42a92115a274d114519309f41ca594a5ccab8c989096255d6d2725fccc8c14cc2f2a6891302334ca97d0ca5d45a9731ea5b4ad94f296484b88810c15655d)
(br 82
(k 8 29 0xa7a825d4d89c932260446d690c2284488899021143c889b0a0daa72a79811563568994b1ea2729d97f166342b689ca6646d4d13922611b16a235651421e4488972ea484e96a4272b39322262269cb320c744cab9632a65344f8cd2962766654f35a6143c86b18a284599b21ea176535852d24857917123648c639271325a55b0c589f0f251c538b32c62bc62857a7629a9c8b6a9e908b3a5e0a46c8e913215e90a762ec9797d2b65fcec9cd322194c294b0a627227283b1612141c6b1215cc59ca70978ee1a4a589f14e7144095b32a6283e9ea11e5f97916622889aca25ea08a3aeaac89782bd712eaa78b32b64cd45)
(k 8 24 0x3454516a22c4d95d5642589d2c62ccbc96d1261ea83a72b294515e52c5face2beae89b16615aad8931595b42bc2bc992c65a859d135d54110713ea3815e2c4b697313e839750fe2cc63a82918b2a36282282b39a531a6549196d102156ba8b308a6145a91b276938a702052f504e69af28e5d48d87d0acb527347aa462e23445f92f08a1995045d0f25a4d298d32abc8589d26442c56d1715145095d30aa784ed6717629c9c82757153c498b3aba56cc89852da46ca39332b2a682ca1c9235643a8930ba628bc89d9751665bc4e4af25e1ea348bf13941c25ec2a9a235591d25f521)))))))
(br 108
(k 8 27 0x3b9272cc2951329a5147a8c5594919712ac163595251253025c53529a48ca2a9660c2ad7b2364ec16692ac22825d84d48f524be95918a48d4b28a2ec3d86294e5342ed6f0bb5ec1667a9573524944fa7649c58d1b2264e54f2da2ca4e489ace24a1ea125295130a5505652da24aa28bf2360ba9395929a5257913f2ba25e53c5293f5944f892a9225e494a48812ea4fc5fa8a25ea6848ade5650714105d97325d2f2a652ca6961166524264bf26a20ea296f2be25e4f87933243c9f8a71593d53313520e5ec8d9271eaa384ec9294b2ee565351ea2ec83814ea08bf2f231cb4a4a4ecc392324e564a694958ca291356c2ec504bf2b64ecb09754442f2748479621625d8ab1ea1e427ca7a76276938589454ccba887a9616228ea78850d6584ba8791ea49d73074a4ead849d5b28a6682c49f87f4e48395f44c4e44f95d2a656c8394f49418a9c9250ea514bf0cd52519)
(br 153
(br 131
(k 8 22 0x17cbd93913e1e425d3b2b614a3049b0a72045a88b0ea27c5f132164a389107d1ac568a113929c4bc56a424e87492f23414e4d53f2725ec5a93b1161981324e9562e46095b15a1dc470ac89727c9309b25c6097729a9788d14e584aa9352ae4644bd210c1334a395b2ec59ca296d1425844c8a726a464ad86b0f622ca38ad156588594bb162514cd971121204aa89c9712e6584a4a6a1822745d94e2b229a58a7e176d78a095a31463cb39d328212c459730d60670ccab93f27259cab51c1145595d0971624593529256c4086b14e3345694a2263149f15b24c8f0ab05c91e336c397626411e9aaaa0622d8a50bb24c504ad2fe0a49564793551d6f1210b9564b39390b14645bc5f08b3a462851d5929c23ccd2fe67d2312d0754d4484b107528a44d3909f294294c50b12b4bf)
(k 8 31 0x13a13f23d592f62ac514ad167314c995715d2ce2d4bd8a5ada54d712762ca05fab2524d395d2ca55c8f2fe4ec338975c55b056ab63da32534a08bfa6a0ad464a694126a748514a99574649da72232a3823cf52ae5fcb69272765142e93928e59d550b997f2fc5289118a2c45690f28a5c4889392f649c9da5e15521e4e4a09112fcac8e924c26a5397626ca38d14e427d1927e12eac9672b652cb795f0bf93e3f8528ea2cab089caba1a72fe4f94b4b4568af8812ec3b85d8a510a6547a95d18246955097176a28a3955272a08c593b0d6504b797b13623c23d4b15555cad87f24c13b4649691e08a5d9390fe16c598409365882b0bb05db0a0da4da7257c274d11ea5344f89315a5552f09f28e2b2a099f15a5549c98f48463c4fd7f1112440581b0b604f5fdcf32657c16d570b5162b08bd87617231452ab611e558ab8abafe2942b03f96622cad0ab4bc2b5552fc5049794733e24c3382f1ed13))
(br 95
(k 6 18 0x1d487831892a962ac8d92d08a484979390f2b291b24e4b4229211563b94a1f45a89d08f4444447111921427d07)
(br 163
(br 131
(k 7 21 0x2825ec3d452a822d4aaa425d8c516346cb68790810791425545ca423a52d040a5a3d44f9612aa5256503c98a59459d593025b4558b510e8c89ca8a2b29f83a4c54ec34c9185913e46c9c8a12642e29d99a1d25244e9af3829a85d94d2324ec9f89944c242b88306b891e2329089dab2102748a714f2e4bf8af4b429eb888c8452d4a284598a14a51463119484484a74e44851b0e90b09ea5094f4d44844ed351b4b1)
(k 8 26 0x2ac25a5d8ab4642ac66a222eaa08594a71420b6ad9ea09e2583055b22c14c55a4e15e12115b0a51d4a70c52ec66a323d4a2853a82a788791666c558f625aa584b4f555409723cbf94e2f88c8a4ab652c6b1554fc25c96a7614a93a326288a65c3c8a115a20446499068a32cd8b8a761764f89c8bb2b68885d89f2b65d49d0e928a5c4cc8d11566ecae967356ac84b926554a08b3869aba73c4eda70a55f4ba858a825542c5274844845f29631d1302c57f44c9f9af2823d4aa9491bb67cb79272be43d5712115929e514a596728229a9694e4e5231210f529d1b0588a73d535))
(k 8 30 0x3183b8f21d2a494b10a22c3685286b29a1b42885284b9d223c2e9022d42947110a4f8499622224948c8b228a4ec97a1e56d65027c25caf594a51656041c84b0a517449871097204669592de4b43e8b5242214508ea16523224d2504ec9f3a425c6648f2ba29c9fa322b2b79025845c89faf214a1ed3908ca72c28928b894e27c97939164236838e91394944789f1b45649da422725149d92f43c494979450b34e44991b25a48427d591655344da924889caaa25a2321192c45a8c523c25c96a4211a484f52ba5e4a08b19750feb491b14f2e4aa87aa92232a284ecb95c4b29b73521aca28c714f484a098713a8389db3658c565550fe5253502e52d26a9091929c15e8992326a524a7a22ad8ad8a0a9e2b6af8b4ade31c538ada925e4969454942265293e0ba9c90f0b3a724952f10e5d899))))))
(br 135
(k 0 0 0x0)
(br 79
(k 8 29 0x10d29488a662663f8a115e0a54cc6912d0228a12422bc9f8e217e4294f4e42887505317e488194712044e58903394a21428af215e27519314808888ee1791011f4bb10a27486911234136b98ad29e5842b4390ea624a286294214d4e50d10255495818a348875652d24a14abc8cb8ee27280ade14a1d4b79552cab48888f215e5fc559013a416e3b88d0b24bc429691d2284969252224c82653b256b192f2325b49f95929e674a9a521b2749552ea14a4a58312350428a53caca524bd01163484294a0a2634c14a808bb1b21ad792de51c3f94b2226384a52313b4ad3515913b4d4bc8a72528a8b3)
(br 89
(k 0 0 0x0)
(br 131
(br 99
(k 8 24 0x485632b65fc5c85d2f625cbb27212158c9a97515e334bb2322944c8b948c2bd391164782ed291ac2f8b1a5e26aaa95315545425eb18f52da6044595725a5d4579154ac454b198b29a174aaa7e0a729297923156594ba894ab26982348aa864b4a98932824d4aa85aa56748ab91929a17c9f8af0bb564749392c69d84bc8d12e22c4a5391d220c335230e954c5ecd312f29a1ec4b9152b64b4458af2464ecc18832ea3a45ca5613b286978d1504d90514a4a564b49c8e94a4b682bd2b0ea6698326a53c568969ea19abc82b42e88b50c9292d3565fca98933164d5652ea15a5fd592424ecaa8f22b609b2ec908851a61e4458979265288325614a5685f1562bc9f8959325551314f24625254d4314344c4e5c11135044859514f2b650d350a996350c9096f4bc27289afe1635148a95d2ae95848c4b2bc3343a9215a501)
(br 104
(k 6 15 0x4ac13c80976468af17e24a4b41d4929673649909797617c811012acbf176126a08a110a17c9a8564bb2a65dcb1ade66cc58772569993f0a2a6a8a91b)
(br 64
(k 8 25 0x94a8616cb98772da5049a92326646429d49133292aa8ad10a24c16c594999769788aa5628a5041d5292922ac9686510a0ea194ad12923416280a9a29e9a85696327429ca519a28a6289f9454cc5f0a2a562ec4a57b1495bcab87725a48ca993323620c4893f36412e999732c616c4287715a15a2f8872a65fc9182fa021ec1a4ab5644049992f232264428a51222b45d8d944c2b49f8930ee20c538a797625a364a989326a59c9988346cb71212ea8d9152ca4b45684851b5c4c1a9e2cea98832e62362354311b2464b46096716e5b4b78932e6af8a199a464b188b26a514999130d64ad47)
(br 82
(k 4 11 0x17615c999631222b4958930ce0fcaf86b)
(k 8 33 0x292292a29591b228a1825b83c83724c654ad0ea274d599b2f651c07d2d1064fc1e4b707b0ba3644f2fc2b85685d17c3384e92e2664d8ab133284b113f04f2dc8d14548c5d91616248c9a95708b524cd0b712b2fd130451062446688d12d1d44b86510a07526a4549296710ac599b2be0ea6c88319a44c9196e1c44b4ad0ae26c508671564c820c8b0ce55cd589127e2b44d8509765bc318a722646c9789953c5784ac899562de0b1136a998f15a55cb1af66ac9aa9e24c358919762e617c8981f30e5b84c83e8990ea2dc3d9412ca4a45085f2c42c45dac60fa22650922256bb822ada12d44d590bb53c3289292926a12c3d8b72c60aabe9592ca6681d4b1242564a78ab54c4283a95a45421458c9131451c51ccd29caf05b93514ea38932c65bd3f0cd93526cc588b18b2dd330b384c9d25d49089113623431425cb122a265411653344545d53c95890a7e4cc4993546c77)))))
(k 8 33 0x20c4fc3b87e17c9593910a57c5046888b0ee4fc4c8572be2449585b36429e2ecd92aa2b49f85e15f4ac929191a22ec345391222b42994f2742969f8ad1ac25c95a8e29e16e9f92f1364acaa94d21c4ac4ad4f4043493f2e650d7f25e5bc2c8650f665ca78459b22442b49d0e21062395706b52c558409361f4504d10b71b22f85b056b16444ab9ab3364ac2dd7929e00c2b96f0b62445589b1112ec770d92144384da023f84e84e8ad444ab94d28a4bc929210da4b43e90d0b61b2494ab9112c495858a0226c688a52fc4fc3f94129a2fc4084b89a16c3488507f1562ec45a2262851468a461b23297528628e9592f2425542652d05b9628680b224450a8e2ec958ad1dcb490d2fa9291110a2944e8c52bc164608a51722845695529a26cc7)))))))))
(br 145
(br 119
(br 88
(br 135
(br 148
(k 6 21 0x2919a51c6294622c5293b284479a51665e49283493a5643f91127a27660824a53c7b06b4ac9d8b2274b38a7a2a578b597b2ee51cc29792e656493)
(br 64
(k 4 7 0x5149e9652e61ec13ca7a7610e88985)
(br 76
(k 7 25 0x4ad3d664ae9c13222b4a887d2fa2c8b399915e5447192b4d4274b3135114c487a8cc90d164b905ed593829e87d15a4cca798b51c13652ce0a7a62495857a6a49c5699d45451c7a915166508cc87b5c53d15a2cc718a715e114c095114250cbe9272661f4489a55e41d4bca722e24f41d539027ae22bc5387a9062b4599b91426057929a26a869152a2b28ac83fa6a3683d55d1224aca598129e434668690da2849a939494564274a39ea2d511)
(k 8 20 0x13b29a4ac9a87a93b15e534b28b54f4c089ca221ea534a58c5a8a4ec21cb52d6295590a3ab28685c8584b74ed3316116a5f45c4c2a7238c5796514a2e27a886b127045108197521ca296509e1ec2a89d93d2725d48896516aac89d94a18a1e42d5442064396549424a4e4b28b52b21147aae249c2bc3f8c115a2745a94b13657c368f51711e4ac90e1115645a9455343150d5e411a1b4b9869564928a10ba4d4169654546748994b23c9d883b160d2ae8a715a1f44ed0d13d4e4b3886aca2ce29a86a0629e59499b3a1b55924a70427aacaf228475))))
(br 149
(k 8 21 0x1292ee2524a58121c8895118a484b084d4872e51508744c4850308990e9c841894862c9321c339032763ea322e626aa89d218a4444c9034f43ace3074a7e3ac698a12062b8465712c2514a094d22210e3d45dd114a44650314d4845153911138c9e89c98a18b1f4488c52e4a71111421d22851525214a9085fc9d92f34e63cb997b62c518d315a29ca7a321d28189d98a05a2766294522a1167a93d1d25ca8e0b9454444992ea54429d3f1615dc4a5451294eca59391d2a18a88538e929a21c3aa7a2b6a08a6b1251c528f5132272928a88e94d415e4ed812e6484498f54a507)
(br 86
(k 8 30 0x464154b69a13a4d68cd4f459a06274488993122845c8b7a724a41d4949392766b45c5194942a281925294154929652da334d68a5252a08818da50c295591650790daa297514a284a19592824a55d0a1a8e2844ecd344c4e4508a5252c289d9034841051505b2521dc508a51321b4d29132321149d93944446471851a661168a85727e44c1721848b2425d4c28a325e0cead850a2a2b2a18b2a262e2928eb2741363ad1924a514ae9412dc3b8a707b2da4a4539652862844094133428e4849294113299a0e28a1912051928241cc498228e819ea1451843d4509132864587590e494528478962b63ac7f16633428abc8811664883344ea724a4909111b44942286d1223ac3d57d26493)
(br 148
(k 6 17 0xa791511e495715c57309d204519273325751911550c444c51d22849c93516f18a2828a8a519a4d4b8a422b210622d4724e3142429c8ea2b2ce8b999a3047aa0e14f4548893534c18aac96d28a49565)
(br 156
(k 8 28 0x28e2dc59d6f24e6b4af0ac9252eeb882ca8a56c93a0604895eb890335a6a45c8eb2da534a29274642bc929032ce1d4998b3ac63ac1f45cccd2b659c5c98529a3aca2a3228aac85650329a6296d0af5055d565595941d49135a2e6be9b50ba534b68b919a2343e8b312609444c5530a465990b386716e674b7899166b88b39c626ca8933147464ad9274ec3ac40d5d2be75471973103514c28819266644e8cd1b4226928c50da614a1057a7aa186689b1564ec40c9d8e324e34ca196f27a24a3d89b156594ada8a1d4245ad0999035946d13a2e2a699909105790e1423a93b122b886d0962ac479853150704c93b1d2504518b21d45082bc593344384529a13b28627a48913083264591425756d0673ac938af8ab10e6744c89d1365c4a1961564c296a0593151114118a2263a93d31223444d7d1721724ed4d1a5464315850c5284314a6a2290856c8196124e4ec4892541c2852116650d35)
(br 163
(br 58
(k 8 23 0x1032f21a4591221714f499175694e09b508f44c209612a229419c40c9f933564a598b2761223ea321192bc539060b640c8995127a3c8bc9194942f25386089d08f2fe458af4642bc8324a44ca184ea0e14e409ea0b2b525649924a20c574f50da204439210825854104785940c21c4794611e488488fa1b4928833a45045c5592424949e857a8621c62d7b11952c2b2578478521245386d1025587a8f21432bd5f1d28a89088684593d40c898e9564c797d103594c495124a504c5074a4a534a1)
(br 51
(k 8 23 0x1220fe2764189114640c578a213b53c6690e2222747d05156ca0820c4f0a3514294b91192042d45927a1067aa9a1262e4bc8af05128c4947d1dc2e48c94e09113a288af1264449d8810763348f0eb0934ec14d4ec5920c29d7920e122165112062da40c8a9169f93d06a53f5c42690352c22d850f629c148a0a6609ead8b195e50c759113d45343ad1124a3e88a89d2e42e4928da4c85284996a34c928c122a748748b29322429d90328a21aa695b0aa294a1)
(k 8 31 0x17134a594468591022d51925e4f49288ca2a24c248288f24445289d12212caf0fe4cc9f91125e24c2985b0f652c378eb0ee4184e98228c1a45782b97922c928f50da1dc2495602c88a8f228ab26281ecaf2dca080908f0b253c8709114f21c5295b1a62dcaf8a329c2e24193d29a50ca092715e4444655d2a240ccc90d0ee11e0ae3f85f22241c5190315e08b20c7710e5a87a91a2761144690315e1ec3c9591ea0883b85229c3d47d0831ea50c0891115e43414a2a1b49918520630a2a84d2e45344c94214a5143f88d22a24c9286d146304a894d282284e9)))
(k 8 27 0x1214d45289e98a57cc28b524a818512da2ac23c34a7651443447aee0b34f440d2525e5843b9792420aa499412865148690e2424f46997b1564eca994310e50492843a8a276b297541c41d1313b38c8a8ac8c524a4d4a088b0a70ee4849da7e594c482c92120e584ad9530fa4ec86965464465152bc0b540c1ad0324e5d4913a45c94534e5e4164af2ce56d3d0b348486820d3d0b5595110afa7a464ad99729e8a88a942232122539262320a72bd152062cc3e96705d24d7715b11e0da5c94f0753a43c98a22a7a81228c90329eb894121a4d440d672a29285c8c50489d24d951040ccd4f44f54524256c518af1423d4a88d6535070464691723a44991634c758838ee29c5194d1324bc22ca122a3d4afa66b185793322241cb7)))))))
(br 113
(br 136
(k 8 28 0x50c2b49d90e09102e14c4d87b10651c8753d5b136484b092925a50c9d94129e52c8a82acca95b2764889d226568792ea295270af11e2ac770158a64f8488a78ada4eb29292b24ec4e4f50aa24e2e494a2a338a789094b2765d452a4e3984554b0ad49cc10286a5b0e4ecbb99737669cb58732f61ec874ac27a8a95d10a5d45e4a1a963145084f5712a6614ba95d2eea78a513d4a4488ae93609d3d44ca722965652713d4ad0f0579324a4438a512726c9589115653855856a969784296e087972116568b72649684395e24c538429421422788aa424bc3c8b2a2621e4f44f5711265345098521a44ca0ad613d454551475d41165694a22652c949190f614297a5615a53c9b17110a285390a54ecc709794b2948684290e4548c8a69414ac1728aa7a1594552104c90e284c492b1562e43c93b2b429a428a14e416f2b4872761844e890a7a4ac948a512152c8c92f3d415a7a92b304eb)
(br 148
(k 7 18 0x9294708728e66856afe1ac931424c4cc8a70f60ce2bcbd99a10e60a1e2ac1072649a8a13347aa720cd43c9f0ad48410a8798a142958608c5454594539152b23ac6287927650c3b92125a3d54b0f52760eab8a320b33348794d29621eb28a125a3d4a5)
(br 154
(k 6 17 0x654e56724a53d071d64fc989430cd12619a565652de19a50a1e19aad87a95926250c9d9390ee56ca092d52c13257a2a0f543d3d10d4bc2a2878af4ac41d21)
(br 138
(k 6 19 0x10e31c992be4fc2652f28649c9994b1ea43849a5e4fcad9432be2ac3a93324e13cad0f25149089fa322145092b)
(br 144
(k 2 2 0x614508c5)
(br 150
(k 3 4 0x1471750d15a4aca5)
(br 80
(k 5 19 0x52a265b4b09853123128684d10e2342da4caf2132838d11022754d0592ba27436972314a2879)
(br 60
(k 4 10 0x14aa397115a43c9c93d28a164688c5)
(br 82
(k 6 22 0x9284fd59464a888ca9a3d4578638ea4954718a5e4b08392da1eca894510628a4649125e1fd130869323d5410a1932958a39274c4568c49711315650f04e93e4c4b9)
(k 8 35 0x272b3a761a49e9951263343a97315e29c3d98106923ca099d16d5e45987d28653c4e53103ea8286898aea16a92811331d4d4e4669712661f49292f41c4ec758af27c44d2b2644ac9d851caea32b29812e6256a29070cd5048d02bd132964c93b0cd434998b328a314910992265684596531263cb99791022e4629452568783324ad4d10e16e8988ca8e09ac297913d2e43682569e8a710e44d4d1412bc0acc11653ac92ae24c8a091a2b44e9ea1670af0aeaf2899074f43e94b25e21e6689390e2ca4090d09f4642bd712646548691a1a24e44e54115a2bad28a8a7a9d827d195d42a821ebd8af4f4b58b714e57c3d8ab266584a793b2b63aca5899a322b4d69ea2ba6545b8c7296544609270ee1a4a98b912251c899ad1a2435310f50f533252cae88d2ea2ba98887b0249cca8d121a4bc2bccd17529c4387b20e4ca9a09129649c4193216a868d113e2ca3d4a59272045690726643d8528a31559))))))))))
(br 98
(k 8 29 0x41c6989d06944c4593e2aca50b22d45788710a2840cd146bf93e51cb896f1a6948408af14d40c898948d2164308a116a3a8ac86917221c9116308b1221f4228810ee145471294ac4784093a4944385927a2145c8f21591d25288727a418071244558d220ccc8a13225c4989613123349995124228cbc94a86840a2a14f2da948af1226e4669892ea66452d6724a44ca189ea56252a890d22a63c989792c240d0f03a521294b290d13e2e44293d22a164878b51745c421c1ac9d1224ec5b8d30f65c8a70512bc244b51160a24ec2094a1842ca16aa094d5646653d3123483885920c2d449156051165290912524282e94206927c3b8a714a0b2488d3092104c892921e4083b82c90e22ca39291991a49784fa26172c489128295a2209e8d2439270ee1241897d1564ec148712e4909790c20b41c8a68fa8884ad11284c287917d2442224e8a31560f4258830c21c49088a3323a8b52ba50539)
(br 138
(br 136
(k 7 26 0x13f29c9b2ee53c65c63ad63ac348b88f29e99d3162c64787d17729e519471420ad15933629d3d2d6d3a8613f13d655791721a4409890daa585c8bc9a70bc248912c69784f4ac90eb085c9512ac50c6555156c1a7234b910266cc693f2e22b228a4215693858d992c2574265b90fa5c42e4793126752b15118b2864844986b13eac83ea56948a1979060b324c98938258541)
(k 8 25 0xb186895e3d4c2a321f41654124a704868d10d150d471190ea29c3e93e27a4644786a559122594ca82d166ae9251a25687a9720d12bcb6aa21434f50f2643d499abe15a3c8e90ac97b21e03956d6327e0f6639272642b2bc88f2662b2a19190932e4599251d2514afaca18e4d8eb163344b097551c3088113a484a293f25e2cca18ad0922e4748a72ad730344504af13a2e48ca8e0da4899d08f27c182a0a1a4c8810b53a4879452c24846925628421cac8af8938b2a9e3a93d2867483a8912bc1d4498f2142274810936244ac8794b1226245c5810934f443d59173434a194110d3ac4acc715949c990509322e4749569a8598688d650c3e90d21428e464ad8a12f24e88531a674b28a19d212114f3d423c812863a5590a324c5095a232608a2a4a1d2958ce85528a51ca197f18227c2852b24ea585087943d29))
(br 83
(br 148
(k 8 24 0x13d27413a8c97d24a2b65793d0b2a392b2722ca2bd0f0ee31c514408f505b59ca18ab1364acad12510260856d5921e4c4930f50a5946a794208526a34ca882933214d43c7512b2625293250c5cca2965296508b31ea304cd1a914210aa78a54b45347a84ad4d29453d5d27a90831c933a45bc9e94318e5fc398670ee3d4749511264b539142204398c10e95fca3ab613641863ad615aaf8ab0669452bd2b0ada8e4649292b16f2845689e9d250cc99330b2142514ae8e92a24cd6b0338ad2669caca2ee4d9a628612d2b4e953c2b450935087514a798d49c4f8a793d43d07)
(br 153
(k 8 30 0x15915b07924a2fa595190ee26ca51d43d8cd16e28c464850791242c89795929a4c49e9210ee34c5192d57c688ad182284275391592065349f8d30a326a6a4cd14a5e48c8ad102468b914d26a4e43f88314d334af88c90a2b45c8c125a7482c69a9d234cbc89f21e4b46089d17286841d592724d41d4cd50419a8390f21e15cf50ee4d4a695127e51c3987f147464c594f13556cb898507a49d5915912228e8c9260f541ca10aca1e5354b13f3ac9282856543434c8387b1362846690f166528ad834c6b1d65293d19a3a4be90a04a334988f50f54f54106726a26a9c8852fe296a68b3aca294a084f5595c4244eb0a5272978e910f33453ca58aca32a38ad09b2624649295d20e2624e49388528262c6697315a4bc759195ac9f40c99)
(br 163
(br 149
(k 4 10 0x13153496911242514534b927a50c83925)
(br 136
(k 7 20 0xadaa22ad03296b38b721e2bc50860a1a358529591e44bd8b1031ec90855a8621a938cab72156758ada9e0fa2742ce8c94f2865293917264c2c9211420ce5b84e8d32424f833a1ea682e4244852b24c9461d61d63d53d099434ca8812b22b2ba8aca3253c87)
(k 8 31 0xb192f3321948397130a4649f94b272544a792713f6bc7494311915907d2ca3d5192644f88312f41c3d466aba2322c8b19272b29c94f14220e968e917b50d4d09e932ba80e44684299a63ce08a11061fc4e9ea9885ca8a2f24b497b16046a624f54d3ac1329893f2b23d42c8ad18e28c990ca2dc2587b4f4a892d20e62ca194f1d6284438e90aa214a290210725e6247493221c264cd0fa0ea9688312225a5683d4aea06262ba8ad5644f4551032144b5450ad4e4a1a8229a29a505651422142a8c11725150d10d4940f513a359025740928192224c508e909d0c42044e88a21a7587b1193343ac9f12d1323b8af08ca5e3ac3d841102638359721d60d6a683137257cb89451d2284b992d29e50c928f20d64b43da0e5281d40f24659534aac8e91422e4a094a6141e4f548452c529393564344c49c87a94b564b99072642958b29e4950f)))
(k 8 23 0x274878b3ab2222bc85c90a20ce08b2a8615615e40d351a257c910cd504444ad25619a0ea2c8b910f5642288a59c518cd25a1b4ae9ea21e5aca889f29a68842b0a33623d0710f2069a85650f50c1d4ad2564c852d0f20e444958ad2041562448d18217b43cd489aaa22445b93248466966222023cf5564990369ea594ae9b9156888b295ab38b72be54459d0f19a24ee08b2a8629a83a72093acab394f2f2244568b8aea5651914b24e1565644894f2f2b19671351ea1ea4ac9b12652d0f1994e449c559724b45349c90a4848ca621414b48c8228aca96569364f9411463ac639a71d43d8ab10226a6096710a634c2855172819393a45047491929e92945))))
(br 160
(k 6 24 0x338912b29793d13323ca1a0e4343493b2ee28e4e44186d13e1c49a9d25d47593f15e266344aca42334598568cd1d64fcb718e21c89911)
(br 78
(br 148
(k 8 22 0x11113d4ed0f59443ca309990a8c8551651944f5a52b614aa19310b88999028c9ea0a159c7a87b2623ac5b96f49450cf52b48793129e1ea9285514a7141eab88ea30a1ec830ad1944fa9627a644ad94315153c8792711961443c888b31042c9311191a54442c95b2624f456887564102b2b5a228b29591ea368518870d624d3508c95a26c518a134c2da11aac93b444be8450aa2843495b29a4cc3e87526a49493a722b60592bc558fa2944d4691160f2418c10a395e2947107520443c9b0ad927664a10990ea568a393934d071114ac51c51c4fa0e4e4b68a78d22844f57126a4ad21)
(br 173
(k 6 23 0x4c9ea34c4788524e9c84cb0a9e8868f52222c9793120eaca90715a5f4564664228889434e4559590676145347527613236a7a1ea6890d59406d2645a9214f4911470eaba8444ad312408b19394d44ec56aa220e5292b)
(br 158
(k 8 23 0x6648c82768ca9a23c5adb90da5e4b909926a688688cca6a4b47aa6224e5589a9060b920e468831462ac5a9132324e4a3825a4388f3d4a392708a2d65a8b2b0a20c59d3b26a10655932ac85e4cc8f5664b58eb276332ba8d313f272b28910850c56702d154194452e4578b89062ac2e4b50bc9393d49d8ab12211442a428884c48c9064083c89a9723448391910253c204912565e4418ab26c2d46bc5585aace1b5112ea4942a9210f241c1687510a568938ac93e4645684ca1e1ec235211561044784f28669cbb835a2244cb305d5670f2889072261ecc29790ea1b41794e44f89310e28c339164c84c8a3a966b4c293b43cc12ea08cc28552de23c8c87b0f22142293313e15c929661325692116d20498822c4ca1e9a8349212325e4598ad26cb7)
(k 7 20 0x206ac8f514d41c429321e4a89612420d60ce4fab23c87b0fe1c42e48f10d1d44c89b11920e41828d592445b94a0f25690f0994e4102528879ea3448c8b721a988cc84fa32928938b71592724b4bf8a12768392f21a48535))))
(k 8 25 0x8caca5ccce8d32c65ad59171584b790f27e1e45353925a1727a858d4d434ad9251252e65ac4d95b21a978a6a7a4d4116b084eca5464cf9252a64bc9e96f15927a2ca9a8316a6a727a945276ad89a8b526c1bc5a8675ac4f50f41c1e4464668e929456838b022dc27631ca541c1c5650da16411a66902102438528ae99a50c9e93124a21eb29350a341c99056a0e7a83a4ad4b415452942948b194725229aac94325631c668eb2624ec8c93f21a9091309f21e4f46386995a4ac294eb0a526511))))))))
(br 131
(br 129
(br 88
(br 87
(k 8 20 0xb19472a2614488b51dc4982298a9e88c9964bc9588ca8a4b4c494107728e4ac9692f2829083588f13b51c1d42feadb0e674d88872762b6a08ee2b6a28479762ce92a720f6234a7059242508ad8c58875653501d547564464bb18a2844e8930360b45590f25686811c164510f22448f04728c1f4a71a6314398a51422725141447925a24c3e83aab2504939160ba2943912124a5142e8a5142248485192ac4650d13abc82c8251af2f2434e08252322854713a0f42b23b9352320ee869252563a89121e26a0ee3a89d4042720e96a24c99)
(br 83
(k 7 19 0x14f13669c558299964ac3b8ea26ca68ad0c5494494ab2443d83a8ad2324ac4d982074ade3794d11a0f8488929564786f1224bc628ad27223c7517251495843a4a5b41e4f524e51843848a9e6c8438ab33413d53c7525e4ac4ad451ea564b589b0f62ac9915927221c4c8cd1b21324ac929825350f)
(br 135
(k 6 18 0x9a87b5c4488a118223c5688698b5648701a90e5c86ca9a21a4c89a83a316188265af09615c528932d60ec5c8ad2ae4ac450ad0da3782448f142664d79572563641b4b918a2b4590b3ab2408cb)
(br 191
(k 0 0 0x0)
(br 71
(br 183
(k 6 17 0xa512229e3a8591827485d9724847a86090e0ea468488591561a4308a524a234810810b23c85599a1824c8a395724a5349a94f1560d4b69211ea5a8a08790b2484408cd1325689d)
(br 151
(k 6 12 0x244559024d45a976558bb2be58c6705e56329e9eb5633e30e55ae60ea2c855a4e1224c8a795119a2747b09b24c26525)
(k 8 20 0x4586eccf88151c61d5b1725d89904e28e2051b02726c46c5db7e266c58a39714ec5143a855a6a4e45cd6331628ab691b09d4ec1a4a50ab1f4bb0b22b43c8c116a11a5083393215a4849d92204b14ab88b526a434ad8911d4264518bb24c7714f27658cc888d28a3d49a9252055f045ab60398cead8f51d41d43735e2b6998a7a8e2ac4988d1bc15f404bc89c98aad99b156514a093332e58d2703b86095649c2b85db5628d9f07716468c531a32be49dcf08126ca898b0ce1764999721c2be544773821e45c87318a1bc4992732e4cca38cd13aab84f4ab15f0470e91d55b06762c6449b2e658c3d54722c1cc9e9454e422c8c8252f2644488732722781543794730a28ed587d0ae458672e60e4590cb87643822c3a9d20e4398f517621ca31710ce484b92ae0ce46899a4e24d8f)))
(k 7 24 0x16f06f04351da31595ac92855af21222c99723615c498bb0bb0f6a784c9b21461320ee3e93b0ae24c6c8751b44ac499021d83ba1a03b4bd8b09d14624c530930de2446b08d102164569421762a21bc928814bcb290d1b215c3587526c68d1b25a5149c8432a6279633365acd59973162842b89336e19c3592725645819c6f0ae658b9))))))
(br 82
(k 8 27 0x2045592f2ce5e49c92d15e2da4d496922478408fa2b41d44845791b1d24ec912444096f0a64bca89452ca4943899a08a5189b25643cc50ad2ec2bc4d4a79752e2334bc92d404a10ad0ad22c7917226a4c81464792f2b24e4bc81d405410558773a4699412f215b2045dab22e49c90f15e15e0f697932334a70a324c4645c93a2824e43c92536426a27680a56594bc92d03e9763149689d0f2a788cada13b4aca3093564594cd03f48446474a1a29e3648ca662b2276749452663344cd2125e0f2968d92564e43645b4bb266a08a22664e49aa4a1d207e4d94e175464908712be5fc508d90e9534968a692d5e49593914f2029a89da4a3a93e14229e59c5092b232808b903ea02bc88c91e2021a828c29e409272c6115011f4a28552764643c9253646690d08f594c7)
(br 98
(k 0 0 0x0)
(br 76
(k 8 23 0x9a851d5953c4ad2509d5e44794721e5384f96a4ac238ad1424ccc08712a249c239c115a285791d49c853a3213511e284a753430a534ad94729e4944094e504239c13653d14f2b649495b3a12b29c5c8ab15a1d45a96526a164c70a7ab24ad0d085282194228ab04f94e5c8ad16a7484588f15a172a38a10ea4cc558b559c0d629a5088c9a25ac4694e31c8d89f2ce24c9d84b15622caf08f27622c388d90579ea4bcd113625e29c9d89b2e65585394604a56859cf5284534acaf22b25045597313e56c9e89b15a1649115919d4d45349aa5e3e8979352b610eb39632ae54448a5626a7484d44bc59504b5048ab28ca020fa14e4287111e0b23443887d1d4ce96721a464509251822bc4d4f515a2d4cd)
(k 8 37 0x9a8b231c4099b2fe5944f8ab29a13e909410a149cb08285014ac21d594d4564653a440453d9d2da6443896721a4e83a8922b2276d4a7261453c9595b0c12729e8bb3826bca69673d428456c811d21f479055ce935253cd288693329a654ec9cd0fa59c23d3d564b18ea614910b29755654724a514514d1029c911d45597f21e4ac2ec9f332624348c72a2284cd0a68f5274d90d92141043a95a0608710d2204750e927c405892ca2724898119a9a9992c646ca389d2d45448695e5e48c8b90cd0855644f4f533a2828090d10d119534b389b0ee31c478409ea1243c8af19ab284895a2b22b54518227a508538ad3a4928b90ac9766249589121a31250901049ca1404e915925e9c81fab615e3c8558e9272494ada6615628c2849d1261243c95b15e142538c710d2ec750559d25445d9450f232a22d5953456c27ce9335350cd14227c8c95933a3a42850d18e1943a8ac96718e1dc4daca2e45349d3648d)))))
(br 113
(br 134
(k 6 16 0x29cb12fea6ab26644cca2a5e28ac48978755e40ea6ca5a494264a50af2668c8ad8cd29a63892858933534968a546c2deaca822de2ec9d8c716f2f62ed652b65049691b2669a8a994113e4cc63a4229a4d527)
(br 104
(k 7 28 0x2aeb395e50ca995f29e23cad8ab25e2d6b78a9a4e1ec49c8b0794cc8791b2645c46391b11b57446475234272a299a1555b2ae53cc596f2d631c9990f1160964f87b1965845d84c9562342ac9d14e21ea183797224c15e4ca5e2848da6a2721e465a424b41ad25)
(br 141
(k 4 8 0x4b5293025dca087726a4648b)
(k 8 28 0x1e48b08b56456caf31e46453c3caae2e49c8948578992662ea668b902b0e63c8438ca0f287899a5e19a9289d96a2424589d9514f443ca74d4c38910695b4898b0a8a2524d54127c4ccc39390f22e40e24843c8b753c645592c22e45292f2b6514a1a6a3055d0aca6a9dafe3145c99555cbb9792324949e88b30e4f9470de63ca295b28631eb69130c795e9395f21ebd82bd0f0f632cad97b2da57ca285b2262dc4052754cb781e44eccd1532da5e48c9432765c54d09b0fa1d4328591744f4810af2b417541079404929322ec55c978790968fa29a45897a860ea578b2a761328cace10222ca192729e5084591e08aa284099a1364ec458610ea2045d8552823355d08f494a50bb0994f4a092721e1d49291a15a3692110f2ae1ec56c5296556426ccd25a2e49d89793d2ec2baaca722e290a6a157116a79bf32649c6ec4fb5e5ec5155f0ad4ec4f49d92d2a25d8ac93d4e4334bc8bb0a14f50f4a4c7))))
(br 105
(br 104
(k 7 25 0x28aa687729e468ad1562827a8a115e4b48c851822a02574a991b30a2ca3286c9011f4468731161e4f510e31c4bca74e45655f0a3a5aa7832aa216e2b2a3a8a12d29c850a1ab28c89788096e9983c92f23c991414344bc8c8af10e43432976202564cd24229e20229ca1890ac224c5955b25aac92f19a284156ac92f4cc2b25da8a2729584c8872e5350b922636525)
(k 8 27 0x2843d48f15609ebd89b4a4284528a73a4959192a608f4a43a8bb22c2845908d0811367a9751dc4ac9309a9022948c9391ea2e58f08114a628335291163145c94111a43a424bc6c9652fe5bc1364692b1162be2f9352822ac4ad291021646090108b53c2848f0508ee5698e02d94e4689311e5781bc8b13514a4655718a494a29651b25fcb792f15e588285351621624386caa22145c4a88ab11e274348b94b44595f0d94ac1626c95e0bb3a541159232364c512d29463a1a2520620b659caf364bf95f2021dc368b2a9e1425b880902226478808932b44389d0ae1ac489472662c499))
(br 99
(br 108
(k 8 25 0x2bc4293228a13221ea191a3a4a70e219c672bc2c9590de27ca7a8a1322e868aca1dc809460f24d86687d20426c868ea13d29c5194215d3344090d25a2bc688750d4284a28aa2525d9411411393342e8948ea5e52513d1d25c8344749612f2ac8592324b45390d2be614419012564945d8cd194172a6aea19a129334812f21042e83e84d95b204a30a32e422d5d1430990ae3e88a2ce4ac7909b1012321e4248530ce2148113e2643d8b94bc4b4a08092765745755925226c5092611925a49cac9794bc9494e0bb2024d9391722b2228a7074a5)
(br 128
(k 8 29 0x154b38e9322614be92d53ca692b37a5440ea4bcae87915e6645392b284608aa50cb093d0996049ca6a2ae1ec4d8ab1026545daca252a084115a132328a6ada142534ab92d1a24849309915e2843e86944c1161ec991362b4558bb0aaac8cd0790994bc5d8b899a24c9596322625e1153905788b2c65089331e14d53d2d1594bd2114f0e2205410ada42252b892f1325057909ca428c94a03eab22847515a574b192b0a21d2a092f27a5342bd192f216575)
(k 8 18 0x2425044d55955c4f90f2be1d4a796508f14e43c9b17b2860acaf0a725658c878e92f23d8408959d25a8afa5a9482391627a294938c12ac1d2af9594ec15f58c57d2b21e4eca79674a46105792118226d292563a4ad08d19a27627ca5126113594a29422a22c8295192042ce5092b21a6244f9212f234456a5a07529e508ad3a41d2a78909632846953ca12a250caf98d2725c4bda5a26a59d3b14d256a284f8310da1555914d27650c5a9350b61d4d292133487a522ca6045692d08d0b526a1d4a696f33458d2116328a4992d21e948a2ab225abc9194f41044945353521a2e9211462569e8e92e4bb)))
(k 8 24 0x13e162182949472b6b18870a21142e88330e27c5688522c468ab2565784f94e146c9893aae16129e9393d316544ad8934d42ba59c29ca11b22bc568578fa24c9f18a5e4a38b143c59c93ade0ab4a5394d4b89450ee5186907d29c6693e2b45a8a1232364bc8c51625bd33058a662bcaf90f1425e44ccc50ee5bcb70939792a228a9692116a504928c516e5889f08d4cc24e58a321252c50f26a868458870d257ca395708b5041bc7711a1625789123229c8690f0da1d424e589b24d51b0538b191a494b7946146af8928ba1a4608a115a2ac5047508d55c29d3508d0a22ac929190d21d4508a71822b4b7a662dc2dd1b045ab2578808a743cd1)))))
(br 135
(br 91
(k 0 0 0x0)
(br 129
(br 101
(k 7 22 0xf523cba9652a255ca2ab25889f4cc9e9392c626c508b5166624a29653225d4668b12ae9a813d19a4f8a14d4959252ea3a8b329c23c7a82d15ebc84c4792ee69c2493f2e257c5990d2da51cb388d2ca51434902272514c506693e6c89c8591b229d11)
(br 149
(k 7 31 0x10115a2e4cb89309b2ec264c71661574bc3356f27a5fc264472966c89c95e18eb387a85353d6644d981264364a69ea5aca7827c99334608a34d458c870a69510f29a93f6242645353d21a1ac439671a4c28c584c94221c3c98533a1f4b38364992ea20468a624345691a2142652514d294b696116d4e4a28bb0992e41329a93921a294378cd10a494a2afa14a8894e14e6284c84c9b23d45d8c52025dcaf93927622cb1)
(k 8 29 0xb385da8e9e93f26618e51d0114714c23c5f1671fc2650d28a162529350b155c938c505716f2a268c3788e52d3d2f255c3e93f14a4349984ca9e3149b16b1363d87a97653853c992768886895e0a71ec4d88b27643462927126598b293124e3d4a29352762bd3909b116332a789318a162528c7176928588992ae51c9785d22211e5d8c51262ce26ca72e42045c85d98e346d5899162102a38478a65acc587f01f4b121a4c4809362ec2c94709b1ecd18b2a2214ca70bb4e4688a79662bc4988b21c1323d89b27e51c3d46292514a2e45899b0e60acb5ace2cc31c9e9573165fc9c93327e51c97a9629e2883f0651d4af93b12622cd902ec628a726c9997928e444334990661cc64c538b649c339ab0bb12c29c7913120223d4b0bb28c49c8b0535ac21cb353c9793e14d0a5965564a38a514b136809712645896d2c22968890d28a494a726a1ec5d93b11627c6b)))
(br 99
(k 8 22 0x1825985b13e29c6887915a07924ca51722ce9483ca6a0995344f53525229ca1069115136949132b22e487033aca1264d8928f22969a8c393f3561a5293344a4bb15129657cb894d176978668498f24bcc58871722ec7b0a6ae252c5c9352a258429d7916514ac08b28f22ec2e47b63c4f45b48f22a234568a5252578b38a195e2d6d387b2269581664c8931e44588313e234438bb0694f42625286727e21d2f04b1165784395945452c4d94d14a29626449531272564578693345d84129c2842e8a50824e4929721325c5130af49cd916f14b087565152723043c8364a8a9eb285799a2ceca8a7aea2942a2a7a5627a9492f14d49d11)
(br 136
(k 5 15 0x25213e9e95d14a454a8a56564b3aba544ac87b19669c8d9752662c4a591651c9388f)
(br 79
(k 8 28 0x7a9572bc5a93d28a6dccba6a334428a68a12e4274790f526a514c3a7213211a544929154ac9e94b10a6c88994b0af21c9eab22ae0ed7b015a56bb8272b58c526ab39162d64941d95f29a12c6290d11e2d459aca07652c3703896a2445693609b4d4468ea0965646c97b2d622ca989b15a4089a8af2ec0964c825a7a13c4884fc991663448a92521a0ea3445c95f1262843fa6a21c8d15a23c5d94e0f232a4cccd22621c56847a7a2ec5c8ae132a38594a89472622e44588f0964345714e528988535311575149c933326668bb20223c5454b0a29674ad3f0cd0bb2bc42ab20cd19d3d28e9489a853929106214d90ba15c2788b0e21ac408a683f2844e8c515a44ccb)
(k 8 25 0xa102bd5949c2848110e2b2538439b21842bc508c114a29c8d4349e87927255c2642b24783648716265c994d452d3f24e1bc3f90d07b1352c44693328a53cb393f29612c21ca5a3619a8694e16723c958a21325296649c9593f19a594499352cea196b10610c2582b0a664c978bb14a55ca3aa627215e15929cab9270fa4c88d176142478564a732c15e4c49924e52c4d93d13a32cc14d42654530a1328a8ad1451449285390a0eabc8539026884397212b59c19ca709e294668b10b35149399f2b252c1c49a9730f622c9393123c2ccabaa651d291650992cc24c5990e1742cc810871fc4289115a0fca98bb1a2252458b90a21d46d))))))
(br 141
(k 7 27 0x3164c96f18a81848a3238d0d22a29a9e8d908c8a392f5350315657ca72861034349e902206368a69664c429c80a8228e5b871a7e93853d03102b8840c40a4e568a3aa624e22c831473ac15e16e53a9a494d10ada4e9a8578d148416e6c9762b669929)
(br 99
(br 113
(br 147
(k 7 16 0xaf23c8b10e4444bc4bd8552c2b48c9d615a4647b089a024d93b1112322d5211291b4272a69412766888c84ca729f83053123248496911434147264949062cc5686d136294a0a8a2524f49f90d2768a8285151b24349888111a2e45292d29a4ed35)
(br 154
(k 5 13 0x27ca593f10156427c8097b6a44b4bb2ae66c9d8b92521e49c921)
(br 138
(k 5 14 0xb514e2cc90925302b88265712b42a643499404cd8a12322e495929)
(br 144
(k 5 15 0x4f4899572fa5749693151c9d94127e4343a9191574042d575)
(br 151
(k 7 22 0x9e95114750ca595b04ca22959252622625d93914755cdb8bb1062d99f3962b66c9ab09f2b650559256256888a8b2621c54d8b021936b593f44c56c4c89e9762d62ed112964fc958a724a5c95f0a521a4e4a092b1d652d0109e9673ac9c82da265cc5d92b09594a888529b229627a7592b2145653f15957c5d45aa6249519)
(k 8 24 0x113335390d21d4ba96128a0fa959410b749444c811390fa528c99595bc208538f214a508478c11164ad2d0b291e5ac95a7a2f2948959661b2a18ad21a27630422c8893b1114e40b2429114f49909da22508a2a522ec27ca19722ca568759454ac26488a8213219a959191021f4a510d2ae1042787d1424a45296a28a988265452864c45a8ad27e2e49694114a1e49eaea252928750cd2528084645c91a0ce55cad93b2642151114a256298cdb26056a589d96e89a8e22625a889311d64a44ec958b52824c49489b2d656c758bb27aa882650d25a6443c93d514ab94b31a4054f))))))
(br 117
(k 7 25 0xb7ae61bca713e454d3a4e50c5a8af15622c4389090628450d4d404464b7ae258c4d4a19762062949e89f1424848ca5622a4f51114304ca868a8a51310e9434b895d2ce25aa189f2ae4ac335112422ac8a94e22a1d295853a82242a1a02a38404a7121454a58c1322564669251114f4989194a4454529112524344f8af2be11c5392629e5acb387d12b50c56853a8e4942e8e910e143464eb88f33e1744396555c868b70ea4bd3f)
(br 148
(k 0 0 0x0)
(br 138
(k 4 9 0x5e49920223c9093b1824ac5c8a1)
(br 161
(k 2 1 0x14726501)
(br 73
(k 7 30 0x3a45c94b13d4e42e4d928e9789e99a4b4ad8af4ac4bd0d24214e8c9253025dc24a5387f16a2ec5799d2aea09612f20265911dcc589f2d61015349e8a688a28cb592129cb095b4ac5798f4c4479652225b49d9972b2818b3)
(br 129
(br 147
(k 5 15 0x3d939202ad96715a2cc26caf2de4d428d0119aad8b30a52b4990a7ab2d388714757c202b39564449d89f)
(br 89
(k 0 0 0x0)
(br 171
(k 6 23 0x9c92128a53a5659d2f2a62e44288d24a2ac25e2a2528e90e22ad2b33e63c5c9b221c4c44bc9f29e484bc8ad16a494748b92ca564a097665c4ad6f0a144453c8f27656caf919)
(k 8 30 0x1470ad294dd985176272b28b1a4a978a30811bc8899b0995aca58a08d585caba2d4868e92faa097113d0a56154d151674295910a694a334688ad16a5d50158c9085aa222dea58545012de4f563055ace228b929cb99ab07752c3892110ec58a68fe27ab58535a75143657717351d2f4ac27a4056329a27cc098b2d659d9f19317c14e4f4559112ca54cb59325e4439592bc14653ab611a56c8f1115b49d89593d0bb29c2043645391a17647850a2207b29c9912f14c29aad8b52229ea8e1715cc9f1352564384bcacb762d84acd91d23045a8ad1722649097926c30e4f8ad2422bcac85110e6ac47b1613ea589589594e11ead96132626c9e8a594654c5d8b183fa8e2b29095d26aa683f90e8084c93d5ac9da9e13511ea796d2ee4e4cb945276564b385f09956c3649c98b1d24342385f2355f))))
(k 5 17 0xd124a214458b725a4fc4f8b915a15ab284ac9b2945093b29a4442f88f))))))))
(br 105
(k 6 21 0x6c8ad2a61fc499332563148c9151d64845291114e15b2bc5392b1d2314529211d64454126a2564f8b10da16e8689b)
(br 159
(k 8 34 0x1ea564b597327a57c9c94b25a494a291327c368ad11e718759a2484434b110d5944d94310e2728187a94e27214e04c95e3ad392de5d4a295f32a5853d1361b4cb88140c5b88193e5cc5654f14729417b38ca596b36ea6979161594969210e365c528719d666c4d8b32e659ca7a1a50c4e5131652b5271592265eca589b1b2484438a71d649c748f52da2cc4e4cb2c253d4105653d2ee55c4393b2ce3d49294316250457afe9a8bf9192264bd112660b2445290758f528e3449e9731b28c94525a494a088714e5945884e52b1d6819432224d49089b5c42bc5c4868b35649aa2a02c48891928e658e911626cd799728266c9da4e13932ca79195ccc5849d3d23265ca094f28eb395740c5b8932524cc8a8f524a4ad63)
(br 137
(k 7 27 0x5e4a288b3469393d2a22dcaf2ce4eca08ee2b49c9712ba13e9585350d2eccf832c8a87b27a4e4a89411365c4ae8ee22d930bb55c22d7b0404af49c9d97110e51c2f92b12f5bcaf83593e5ec8a84f0de0ee5d92534449c688b92ba5c43d89b2764acb78bb53c4bc6d07f25e4094b)
(br 163
(br 148
(k 2 1 0x8093d)
(br 138
(k 2 1 0x8892f)
(br 79
(k 7 33 0x242658c516a2b4b0a823d4929192fe434288a311657d9517652c4193b2e22941754c48c8b9182294a72964ec5d8c51564f4d799711e4847a9011065c4b9a9a21a7197b3162222946c95e1712dd5317f574465672561ea4643a50326449cd1)
(k 8 33 0x2eaa6962504a298519a196688b7b1e4bc53ca52228194b0ab22290881af653a4e69ca984c5590f64347491133e4bd272c652cd390112620c5598f56c51953264af823d0321cb895d27622c294a697608c8869192723349e99629cb140c40ca50755044e4ac97932a21c718a514e55ca0a4221a8888687b2ae28c2d932206444459562fe5ccdd88314e4358f0994ec02645288a3ba1a719415ec2c471aa614e6886dc7712140d2f15b24257ca697b2e25745d9572dcaf1452ca4447a9250c516e869712ba54c9d8bb11636814e8197656d670288871fca98d125e2e66ecb693d1963345898f28a53961282344979111c69395334e144af93b53c418206a794e38d212e216ebd88b2ba59c929d61a70eb5ed2714655cb895f2762ed431452ae53c7a8eb2423652b))))
(br 167
(br 157
(k 0 0 0x0)
(br 89
(k 5 15 0x1693e5140d97914a4ccc689940c5795b15a26c9494b)
(br 136
(k 4 8 0x1154ac23d3d28622c6594d2521324ad0d)
(k 8 35 0xa5664eb40d0130a1ec6594b18a32a9095b1b2938870eb2c4404658c528a5444f8d12bca69710af2ec2c4e307195eae890a2a16e38ca189f54c4f5290484658819d21ec4189b18262cadb2a2d45d97109f2bc4bce30a70ee4f4438b51624cc5098b29656c99077454a6a021966c8b91af4a4534d12869a84d5032ce32ca98b125224e40d211b44545391966c1c650ca0a424543b8e91724647586f07611c4c89b08191956ccd9292ce65c998c513a3ac8f10618a4f94d22c31e3a96b10a5146c898a9a4bc5293309f2bcb28c52b669c5895f2325e468a0638c418ad2865044391516e93929176bf83ac5649899b14227ca5915136364438a59c622c90a0256cd389095e939712825342dcbb434080a6a594528d918a2c44c96b15b0ec4787b25e818978e659cae8ada1a52cd39712be28c5d94e22c56c9a893a1a5c4af8872ae20c4f8b7176364af22a4cc94ac61033ad2b))))
(br 147
(k 8 33 0xb0853965434a693d0772761662745188b2821d4558a756c264ab37222c4093b16ab39454f459c9eabe2b62ac578852ea2d4a28a523c2b29e94d5e4166ac95b28a55ca988b16a57ca68fe0a72ce2d53d2c459c98a6608f534c516b27c29a9c9672b669cca80fd3d1e44f55f13d4ccbc8c51311646884f902658b397209927c4086525e314528b128a6c880897a725144f9360cd166114c28b9162214998c54f44c9452721bc9795b3a4272a08b12b425e5384f98a86815eb18ad4f4988b52a64349d95f21d0310d50c29a68827d392622ae598d10af5149d93315b1664c8ad1214050316e2fe4d868a8654c2c50d46419690a5213324254c9792d2822b5034442fe65a2a08692111627a5a8b15649794b2ae634c293125a5b4be8a5aea2eaa1853a722b2529792ca2b28c89aa525050104052129626c5796e11c368d112265ca188b54c484ad0b3444e3)
(k 8 29 0x98a023145c8e92f2a6895a822064f92d0a889932e20c7488f2fe59d014d4a294b1b2594ad84c481881ace484a295e28ca5a1a4cc2ce38cbb8e92a652c96957404629332ca20c479593ac4d8759032f25ccad9594442b240460a1a14eb187b1565dc3f91114623c748f52ae52c9989b2c4206132b388d29c4e8ad1c62ec62a56206ac8d916e57853b4e0f6589972ee3aca293313656d3d0a0ace3ac989352ae26cada4a0eb4ac7a9652e623c4d94b0eb4949993d22248451a2a15138c42925146314b997922a52cad88f14a434b293d26629c4d82bce3564908b14643ac6d04f93d15a26c6890d564668f528a58c519020993ad43))))))))))))
(br 119
(br 129
(br 98
(k 8 22 0x534a3a725c41a52b2aa5e4b78ab14a2449d8a32f29096d2b259c3290f27e52c5fa9213b1a53d149272b28538bf1461dcab9692422b2559911620d2388a49422b2bc9274bca882e92b10a5244bd951595f4228214811620fc489951a4565650812764bc5195949c59071242159164478478d243c93922544428a22722da528850a228cc89612f22852d10f12b44c4f5571514bc4ec4bc6321a4b4b6963149564b0895831a5e35896a7a2aa5457727243d4706310a2444582d484356a395615622c3286959c1ec4289113a28ca705110d292614ac8934bc388b5272214228388bab28458958ee1fc5596249cb9)
(k 8 26 0x23c97aca292bc94d32a4ec2055526a43c2e47593b4ac598b390f4644f56353d554bc3d89b12b35c32977336256ad8a5316604b68eb14f49c0aa9e99b2e61e55913d52c142a79671d65644e52728c28c95a9a1594bc569352565f89f92746460ca589b43ca705ca261e4469672f20ab2942ce20450a8eaa9752f253853a6a1729da422ea594d394b2824bc1651307e0cea68ab1194ec5e50f0b92722722296d05d29448a5625e9e8434ac9390b259cb093d51cbc8ac96a4ad2115a5884e4a485456309d53d352762d458a5e6445e45e5554f45556f0b156c4e54d09c95127a604488ab4d4a30b996a16acd8ab1a69081dcaaa5eac8ae8b52f231cb79512e2484ac97544c13521a1152f154a69211462052d0518c6534559690ab1842f2308a35244e94a2c65449e95b5944f50f10f16a56c5388f2f25949e939464bb))
(br 137
(br 113
(k 8 28 0x27661c1065bb562ac4ed9937aa389b2a25d42a9871724644848d0a0a8ea98aba9e2a2bb89c96e5949785794a1722052d2ec10c87041aae4b4b794b0c61e44389964c2845d88d10e63c3c8652a65ec4d9932962e44c97710a4bc2ed1916c2ec5dc6288f2ce2b86710e3f84857d11a5948c8a525e4b49104856b52c3b94725645860c8b1474ac3d89b03f5dcd599b0af1fc5583386552c968abaa62b6978c2881295270368852e4204ad11a4644c8af0ca2942e45554b4ac2ec5688d23224c4c85520c5553d31c296959472f65e4b793d2b22566393b24e4b4c1)
(br 76
(k 5 12 0x7a85911a2b44890d0da34c2ae35c4993f4bc9595d4f42152d12b49c638a5)
(br 98
(k 7 16 0x1762dc5593a144ab94b2caa78bf12724228c5596229449c43539155534b88d22720d238881242c28348592ae9e8979421421429ca560a5594ad89d0722dc42851146644bc8451429681c5395441764f52f29e25eab94d12f4fcb794b1a325e9d84ec5b88b5cc9ea4214f5352713d2ac0ab6a57130a664174b1142276908a54acb9)
(br 66
(k 4 7 0xa290a7255c4094d1561028c92b)
(k 8 28 0x2d4a092b4846988d05a28c32a60d21079554408c14f45653b1396243d422c698ad166304488b516e24c519851ae31d3d2e4204aaaa213f10e5597b0f534c9d89318e9788689094d5552707a893881554bc96d51c24228d554ac5684911a1b49799930ab484ac5a8a3a9aa89612b24e49389795a2449e88d4643d46505096a2444fca59d5382114a69270ca5548693ab28bcaea0b551ca1893890a7652c5b8c606c1f8a3a7e0c686816aca2b2489410634bca512f2564e4b29952ea2cc40959232b88908874b5392fa204b697927a1b4a18450520e455849282694a98552a261451c8c9852f661c51cd730633aad85cade4e49e94129e95834ae22a24e48ca5e25625e8caea1729682a22a8ad13a2c4b9312504249572ba5a49c82aa562041554d242aa85586908a5c49caca1022c8ab92111e0b52e48ca8e2ba9c9b10ab61c4ed4f2f2272ac943151504b28235214f44e4b73d4bb)))))
(br 135
(br 149
(k 8 27 0xb15a4585154d40d75c45399709261caea2aa48539760872964fcca9993068a8a213a13521d152866e4b68d731a314a48bb27e5c8614b12aaa691927222a172c189f162174cb9951321629a93f2960f2a6843ac610e28cc72ae4e55115d0e26944c97760cbe9733225a4a695319d604d795718227d3527e162528850d6314a496d4a45453b14304e90e2c428d55199276a189daba5c8a9a9228653862a524e53d1772d649ca893f13f61c275571291c4a686b0a8a9e4554331e24e28ca5aa64f4bf)
(k 7 39 0x26a5aca89c135a664bd9a531a5a44d55d2fa5348c86b30a26aa38852b2454b697909a95d232a58c534a614a693d5245dc9aaca32aba89aace2d44885886b2925945a9594e42e8bf04657132a60ca68b52ea3045893d52cf51ae29651cb291517e5ac9aa4e24e26aa79792b25c4ae89327ab189aa7e5842c4b28a3ad61e48a86318352cc593f2765c45d95127aa185ad2728c50c5656b28e4ecca9832ba5c45d95127e4f555))
(br 149
(br 107
(k 8 25 0x568c54f43c89e94e2de8a8629691324386295117655d47155272272a88792325249e8544bb27a9d8f528e2652f1192ed2f15a214608a72ee1eca18671321e44384cade28d830c509345439b361460f26993d4a4a784f49c94667cc895713d5d42f8174a111a5d86f092c385381cca718a1ac559633164ecd34fc4f453cc522c5bcb584caee60c2485f2fa1bca78fe306455270174339020ba498a30b25d8870a513621c8a94e22a568538d6292428948e2176489a10a114a244c508518a102948722d410a21cc507d454b919b27e1a6539151e42524593f2de17cbe8bb2ae3f85a8c54e42b45c8c54f521)
(br 98
(k 8 19 0x871722eaa238c5f55b05d10e3b8439560af58d5706306953cab8a35a4172a794a171545950aba9ea682e8b11025253d09d29a6a4535494a42a2a796f27a624a092960414b1065054f60c4096b14f2ec3b894aae34ca9ada2522c43495529a4b45c92f0af28d4707b27e2fc4993d1a651c5295b1561243b91635a624949711215a457890a920ee978aba7227a43a760ab29aa4860c24a9a909550458e32fa58c1f9772a6c386969c28d6b1836545253b17e5049681755b4e527)
(br 161
(k 8 28 0x1993d40de7a9c6194b082e90a0f52e25858727e55cd2a9e27ac894b25a5045f438d912969a8265352741bc2753d2962c4b50b11c69395518109931c545470ab29ce49770eb584c895709d4d49394b2aa8a8304f52ae49c4fcb79325049a8b6aa228ede852a5e58cb08dca9e1bd51c5d97d1462ac568bf3021c4a59512d4c8ad20b4a2a9096d51cae8eb2fa644a693f2ae5c4a8935176c389314652c2745dad618e978a716b58c51d415242427a95526a4f4a497332218e97a760b10eb38d6f2a231c5d87aa7e55c9393b26a52d3914d26a5ccce8bdb224e4b895731a2421ea15d4b29255c5f99125e29d7d0b14ec6053d0a327a54ca6939292484b98a72d62fca78bd98eb685f4f52924f4a693514e6443d5392ad29)
(br 170
(k 8 33 0x4bd212de3ac939572761c6c098d0b59a1484c69ea5b45183eaa20d21ed2f24e69cb193f2764b4ab95b2a22ac9d0349725c4c68a12a23e84587d17455c9a8c20d29e83e94617238838892304488588b929e27a7a9a725a5049909a9624fc9d8a336a69cb898d0bb4f4a096a12127a27a349722d4850a71763049d8a316240b521e42d6a88a885d2c49f897ad20c2b88850a2204c692d282c482e4692ae5ac488ab1025c452c991424fca893d0f28a8115892422968a96f27e5057d0584c18d25b5475340a2a88ad93a1d6a689a9022b6d88abac61c6938b8a2a2a24556b27616aa0a921c62ac5d8ada766344c94b1854f46149fa9a49d39)
(br 158
(k 0 0 0x0)
(br 80
(br 197
(k 7 20 0xa582bd4f13e5dc458c74d49f8a69d626a5d8871822449f8eb13a634baac6978a793551c52d6d1474ec4a4b68c2ad25d46392f17290897852a42428c397714b51cab89f34e14eb58a8aea2ba90890a72272979ea15125e7a96d2c24b4ae94929a51ca3058aa231cb5055a922fa14ea788d4a44bcf517260c58c9917717729ca392f12f2ac8708731d15)
(k 8 23 0x174cc97d1515d4428a53125dc52c75a9a6445754913f584968518b10b94bc9fac616d4a5390b12d430ec29912ba584ba9494d425e638979329d8be8a5858a529a8a78ad2e29097516a26a4547711524429ca51492ac5a4f514b2d24c92d0b54e44a42ec94aeea98b496125a9f858ca594e22cb7853b061025d8a7a7e14e3b8979d654d511395b45cd3b0ab2424d45191516a2644398ece84d49d16a184525151325a52724251c71991574b195127e2c62c697a961e44557d10e14b4549d16353496845a6a16b525750bb26a2143d85d2e41e4a30eb2641f45d94d24c274a4a4e2a22ee8a9910b9484529612ea49ca682e9294d4264408a32a2584b52c5af))
(k 8 24 0x15e13a30ea4a8e2c68a89cb4e4fc2d48507765ceb2d61473aca88bf2524389b0c8a2a538ba921306b682c54714755cb79210b928c2f88b0f65ac4852f2942a23b8a39624a4b496307e5bc21d6b12129c5bd8315726c4f8a5a5e25e519ea1369d855c524492d229eb59396a4ae95312f58c51d472967a9412e617e63c9f94b53cb48a4aa61a653d6b14755c2ae4a4eb146978da8a9b0ac08978870b919c71119176264c68d325a2bca6ac630a30a21d354555105f10e0925daee1622ae578588a752c3acbf24215eb189110a2528a8388b1172c285787f21ce313512f132ca94906a4fc1547aa522ba544164c8a6a304a4a2a26a468911771244d48a8ca10e5a8338bb25252b3a09321c146758ab0719d6b899f0a352c698a3afe252b483f2e628e9f89fad6c595b2c615c8b08a92d32256ceb2ba55ca093915752c52d630a54856d0ab19b1a6ce9474ec7d0b90c14547198e1814d527)))))))
(br 147
(br 107
(k 4 10 0x7956ca750c244ab2ea14e9790d0d654c4d919)
(br 79
(k 4 12 0x14ea79191164ec53ca3a2a54cbe8a12ce434b18c5)
(br 113
(k 8 24 0xbf56ca597311e1e42e8a49471561ec968caa76292bc92920ca082bd4746458c4383ad4b20d4f0a715e2cc5f8b114a26c2d8961834ec758e6047865274bd879056464528ab0a13054715e64c3d91609d51c4d53b1563ac45a722b6a698318a63c979ab25221c672825ec9d8c12962ac8a8a550c22c57aee0ab20c4eaa61062ac7f023ca111a29c83172638578508690fe274459562c4a78990af194628d1a7628e5258314f14f555950854644bc55963119264a52442ac4a459d4929e43843a8217b1644294f25e274b197d484215390558a2aa85ed15264122a492108a4b4bf0b0a2a264328f22c42bc4c9a529456d951494ecad)
(k 8 25 0xa106705384c88a869a131a758792da594bc83aca790656d4d13b22c5856315b4b4a0897a7229aa48ad2a6455470adac2628538b122a6bcce88f2ca59c6294b15a9485ac9794b314ad8a10ab29cdc89929a554b993b2c2294c189095911614a1794913a14eaa83496a1645ecad98a007c4519c8b2fc2e4c98ca2aa48862a82326968435594e4315650670b13ad2f0acac29da8e0a2234528b5282194aa95a1492b5472c21ac3e8588522d45788322cb18490d22aa5e49906523c264ab08b3145385b4b0a9e104a10ad13252cbf8b32c60fe4386b18a29c5597218d05951caa8af0f21a48b142156b18588ba0da4c9221212f248afa8aa8621a4a4c287f27259519))))
(br 117
(br 93
(k 6 14 0x5649c9c6a38ee31c6311e06f18e31a8629e2444787e29e50cada7655c294b715113a1c4968c111e948bb95718e4a45ba7a0fa8c8aa88f232558318a31621acad9972ee23cab8a78ee2dd35)
(k 8 26 0xfe21c5a8418b92fa56cb394911e46421c2fc512e25693a1725088a9564ec1324eaee2a652c5f96e29421c558471025248c8a52fa1249d89924417e4eaae4e45f93262cd993f11e67c654c193f28624cc3ad654c59c9108708ab4e2949fa8653c5c89eaa2ac8164875dc50d4b13d2ceb185f94756cab8ad9552dc11cab2720f521c52a3210e2dc9ca765884b5470a3454429771392dcb288f182948a483593b4f4a783592662c1b8358fe11511c8327c27a2ad151dc2a25694f0c22dc608b50d6284a48a531c21caa84395a10e594470ba24420c43b4e2963984390a1564f94f14b2e42c46f06f09d10e1948306527c488b290a29e2795b2ae52d4709a9620b2568730a584319cd39530ba4f87b25213e5595b2fc0b643aee087132234ad1fc1e4a508c922294770a794b0b24e94109d4f4529492324a452d3b2b65b81c5590c11e4349291322948c98e1ea17e2ac854e4e3))
(br 105
(k 8 27 0x176a193928275458d510c559c5dac615a8a97518a4d49c86732e5ccabab6173454ad97525a644a09391ec1948a97e6cc23417559141454b28558664d4d995b4f445421c9d23229cf50d726c50cba96352c35cb18870fa3144884927227cea8bb0a73d49e9730ad17c58d67136bb814d4315a3d57d0a5284594c18f50f52a69493528e4f49c8a12a2a48be95b25ad48174525a72e2115593666a43d4a19a75f49a9570f527ab1983554554ab9490f24645884dace3d44e88718e9d8ad93d1622ec4f55518a6649098522a4d59516715b35d0d)
(br 95
(k 4 8 0xb25fd3f156ac87b2f653d43)
(br 159
(k 4 9 0x31c2595a244bb97b2e658c6b93b)
(k 8 28 0x18e5d89910e4843c8b113a244629552b635c14a5cc630fa59c1f4489565a472c690ab26443ac60de58d4f09119429c5d8d71ec2ec7f0bb18345494935083294a48c50a7244ada9619556ca494f0c54f453d4b0f23044f55515b2742752910e194429674ec126a187f3d42a25d863a8659c3f9872b6454b1aa6296a78690f623c6c4509ea50cc707b214142234672ee614b703d98e2863c95b2765a48c9821f41064e4a396552cb387d5644e421c4654b20c31d7330e45563060ca152c7314f0b924261c9c87b31ca706310e3f82967a93928e4b49e9670ca4ec4295a9489d98a14e498478610fe1a43d8ad0ba2e4428792942dcb111510a2b45c94314a1ec295872764c809e53ae24ec554528a24e858d432924ec9e91914a5588a86f27c04d2b4a7244e304c93b31a6547a89d1225c4e328e35c629af0e359c38d550996142e6b8ab62769e8b3a921552ec6f0aa8c50da5d94926a274908f52ad57))))))))))
(br 129
(br 134
(br 107
(k 7 17 0xbf82d9464d408f294711362d4a5144a30721644f91324414a9090224e3498a146214d909f14d364598b52fc4ecbf92605f92227cac97525a2e434d833153f0d495132a5d4b2935364a387f0d25645c8b526417e8d90e0a331425c991a6538519331352ecc1)
(k 8 28 0x4cc96935282524439551265bc55a5e3aca88504a69712fcba8b526a21d2b09c9492424b4a88cd1565f98a2ec13229cc186f0cea792b51cc08a38bb2a2ac96d14758c9d829e5393b0d6a3850976296bc8b1aca2d4295131362ccc72b625e534628cd24259c5f94e56c608b5654535550c54e4459b907a12c4f83193a69c29ca395614e1f85109a9650964e92b13e0a7534b09652b63395309922d3309a9322fe0852653926a124554b92fcb189a99a1b4d90bf27227c4ad4721c14a272a68d92b2538ad87e54c274558c1116998c893228e4389a87a12c5a96212114d2c5472a660c358872ce1fc4e89f15628e959131662fcaf0a3a566383152b4ed27))
(br 137
(k 8 30 0x13e1a427527196bb96b2de296ab8b515a9982caa615a3093d13f3649784e86224c27c8d8ae1b24bc770c52ac4ac2ccd921c5946c97529e61caaaba165256504ca85519a564aaa5e63897a8e05093a1f456ae26644984397e1429387718e574af05918a06b294c72ec2bc1a4bf4844ac598ad24e368598b52044642945194d276999530930c618aa693b0c54fd3903f8bf4cc990ada7eac862aea50427262a420bf3151b1334b44fc51c99972236ab8ad276534ba8c14f43144843f10a50431a4e1660da4e4c51822b4ae9215541424096a0811fc484511822d44b82895a28cbb0b5132439ae18760c9389397e2b4598bb1564ec3688110e484b1)
(br 140
(k 8 28 0xc50e2a7aa78cd2962d44fd47147654c08eb13d58cac84b893294a78bb14f314d705a32c18c6297e06343c9f89719623c18d5d0fc35cb310f26435cb505d8c535c770bf0c52da5745aae2ab86595951c0a227aa7852ada51c5d8eb296b893e2ad330a50813145b4ac9632922745457d2f22cc4293d1395350f12b5dc14a9f87e21c5594e266364628b110e534be95727e59c4e52b4ec5dc4f50f2bc28e5293d30a63854d4f56c5449d8d710f314b18872ee2fd75062a762ecae9792b624c4e8af16229d1b0878bb94f18c4e8930f65ecb58c2ab213a4c957196998ac9622b2a395b13352c8d8eb2c621c5594d15e31d6509c98a51c4cc652762ac51c990a32045244e4a70b91026294a13f28e2954d2d24cc188812765b44689d2c22e4559b218a5a852835853a8ea696115e2649d96228e4397549c3142e5712ea1ae2fca503353c5d85398e2bd2d)
(br 158
(k 8 28 0x4aca4869a3656cb99672a628e3f846d492ae3781fafe2645f82d51b53c53c34a7e29ebc85b5574e4d719a3ac578b2ab22560bb4ec698c10f2334b38992c6a398f15e54cbc95927252c598a731c04395ec386f18c2bc2bd2b59cda85b14f2fc2fceb12b1392fc5689594e1b4408b932258829cc726c18c14eb1ace6984891b1d614e5d97f1564ac4ac9b25c31c5089d18a2c45d85f8cd14231829cc72ac48ae613212b5c46315e21c5593e2aa364aca769786b92f0bf272a78eb16a4d45d94d3024acb693b4cc4bcb189598e26a5784fa9a2a24b862ada2e4a68b32ce5b52b0b918a6b87f30a60d5711e2a2574aa95713e604cd94e256b98ae95532c5c4a69354fc58d4b0628974ecaea9225e9986c97e5e4315392ca54ca394f1675650f029e518ba6b8bb19621c3f89b1562cc4f8cd26a06935c6296a1443884515a2044685c94e2fc3c89d1622bd21)
(k 8 27 0x14160c18a2aaa894d292a784ead655d0f1333ac558c190e162b195b28e17ebb9674cca096b16b18cb78b93125a49f8a7a8e17e4fa420e4319352825ac589692de2ccb38bf0f25785f8a269c2cd0f32a3224e49904f94243a4e2c64989a97613921e628bb0f22645c9510be53cab9671369d85c54705c90f5c54f1216544996324e55c9f86297e0ce14a908bb146a68a3887a9e4fd3b04854f21e2346329c184990a30bb18aa78b32d24eca496327e55d510a71e42425d90e6b853cb109743c2ec9c8ab2ee27cc193b2bc58ca384d0c25dc53cc52762e4498ee97821c2ed8d51c9c87910a29a4c86516a6388792716b1624fca59632ea59c9a9555342fd510b12ac544c70a751c27c2e4bf16658ca088d35c6749a9554bc4cc4f90f2de4bcd499d2ea1c4990c713e43c668b14ecd9)))))
(br 105
(k 8 34 0x2e2638ce35c4294b28252a261b22c896a861b45ad850c751c3b8c5017d2b15a574a1a5e23caf12b13a4086c96e18a9085797656c498b114e0c54acbf0a71574fd292a625e4f4aaa921364ac9f8b717e5d4a994913a56c9e8a71622ec62a3213f11e4851317e31451c9f0d92dc44cb11262eca492922c31c53a2a1d622a638a72a64ec3e94311623c4d95b17635c5f9ea2de2269084f8d70d74acb1a7e256368428ee5947a8a7292454a9a6646c1ae4ccad86b10e2dd1313b25e6c85f8ee554588931762bc638a743431d35)
(br 117
(br 87
(k 6 26 0x13e3d52f09f2944bcad61c488c138c5193f33615c4bc9335e2ec4b89917e25259a5616646d4309f98e5382aa2452f1322fd2b1668a89f916434588b7)
(br 147
(k 8 29 0x2c49584ac8b2d53314a1dcd383e0142995710e56c2b4594992aa1a42a8b10990694ad351721dc4349594a718a3ad62665f8cd1626549ca1a0fc9a92110e60c569432d62aca711b5bc2aa4c8ab1c6524b28da26a2de1dc5687951c5990217e5949aa7e15a1669c93f1164792f09c94943427451a8e182bc9a70bf2aca992f27c4acac81dc4597e594ac98f25e71a3225617e90859a6a1b4a48a1156204caa2a0e32f2a19530614ac22d1513e2ac8c96b27e6388aa7610d17e21c51ce32764bc6702750d4cc9f0a14fc4e4b318e2b48a96e13e4e529)
(k 8 32 0xad12655c833365cc338b510a5085f04ed2f5449f13b0fca685d90e14a4c86697e132538b3034a7a9f829d3f0fa574328334c887b30a5b49098e5284996a17d31d4f14b38c2ed2f1824d5292b610a9984f85a8bb15a18d2f29e2145387d16658c3c891454518528294aaa7e454a788a0c41f8470e20e29a8830ae29c27a7195b10629c9994d2a627ea3aae2d22e5210428550de2d42384d14a20ca88ce6ec6328632c5193a1552d4508a50ae1dc2383f0f628c8a89f92653c8b04f98e172a38ad0b9264608719262444587d1332cc8a89d19628c7f0a72324e45a8a32b64cc50c9d29e86822c2a88714e9f96205550d27ac5a7e2aa9092908b2865bca79352a6959571ea604b68e322a8d84bc4f95b16a4841e5290fe4cc8a86723622c5187d13a2c4868cb14e2ccb3a564b88f022d474fc7193d2c62ccb7)))
(br 107
(br 141
(k 6 25 0x1532645c8ab28e314519b255c58c8b27a2fca795b2de1dc5595728e6285293295886a4e256a093b10d4b4ae85fa6a0fea48598a34a414a869492ae53cbb14e4bc90915)
(br 83
(k 5 17 0x252978a50fa244c08c522a18cb69272b22ec31d192663d4438cb)
(br 147
(k 6 20 0x44cab4fcaa85918a26c6588113f5342fc8b0ab31ca09210b32b626ca38a11164cd4327653c4fc4f8899b251d2b2525249a915)
(k 8 26 0x97881294479550b24b436aa22568684e50d2ca9989590a29a434349692b25943395304acb925c164814fc5d98a2661594fcc54844bcaa9672ae594a389c98aad89989098a5d431cb91820c72ecb50f22653d0b5093484958ad13227e3f8c114616e314bf0b2926968bb18e4585296608b21425e23cb69410a62ac9589931c4ac7734a55c9994a2442948107f2dc22c5b2a61acab8ab1969f9410b220456d8f133574ba8c72d64ec8689fa561bcb304c90aaa8a885b26620caa97608722cc5364286464bb1ea364b5826c65a664ec7a9752aa2d49a96631417645862a5259c6083497229a1445da661165286297e2663d49908b1ea3c894a5e136264d90671b232c508ad2522d4528bf2ea59a56060aee315332b25e4b79650c14a47a8d91763fa1e1162e4bba925bc6e58331e584aa95732a664a793f0fe50c28a7a18cc497913f4bcb489e98a1666c8598814a44acbf0c756515))))
(br 91
(k 7 21 0x6383650d46c43442921434418b10fe4086395a4a49d96349c31d3d08546419575056a26528434a52ec0ee18d0d12e5ecb3893a722bcb89532c65549e98a2964ec9f22a169654d488f3361fc57933282604b89214d40434ed2f0c65ec4e87f12e2ec8d8b129a264949353d4598bf)
(br 144
(k 6 32 0xc705c89b31c5f90a27421cb11135d42bca587b26625ca12565a4228cd0d22ed4709a1f4288ab15a2c44e8bf2b27a86d1662045bc9f04ba4e6294914e4a48a935)
(br 89
(k 8 31 0x14b16315e29c4a4c71322e49c9594f4aa8182a998736693a8614f4f5151393d42f2a1b1e15e2ae7aa3687861c9e91b12924e55d4f0ce879952e23d4ad02bd272da53c3391b10223cb194b14e5dd432e25749e9221364f94108c87b26a46ccd98f28629d0f4cc9695b03f94f18e4a4dfa9e24c3789c94927a4b8f519c6cc0fea78ce439bb14f29a62cdb981232a185fd83296cb8a797754c19a638a786721d8714319d5fcc3ac618553ca489ab2a9382bc870bb82b10e639875fccd86f14c1432bc8b12ec782594e28608750ccb97760ccd9290460fcc7863b2a3d857a368787a94f30e2644e88727c10ec384a58725a50ca59555b47a9152b629cae94f18eab846d6729e4b4cd8570a9a1e4b87728655d3328295895a1a2ac9d96b)
(br 134
(k 6 21 0x1392362c5272762844c93b1b28d971272554ac8b129e11b49c8b13a544af0da29a5383b8588da2bc669412d65c53508f29e53429a21ca89492ba504772bd631274cc2c4810c72ec4b49f)
(br 137
(k 7 25 0x8624c4399311e27c3d89b2b6272b992d4bc558bf0b625c458544968ad13e5bca698ea997b0a38c513a26450a565643b9752ca2ac528810c550497a4e2322b45454712218e4f8bf3265342ca63a7216c6297b5c41ea4ec61c4788626c2d98e5945f8971165ed5d09f24ea585344397131c9697b296314bb056a8e8d933)
(br 157
(k 0 0 0x0)
(br 59
(k 2 1 0xa38b9)
(br 64
(k 6 16 0x23c508428a14bd290962842949929cc713a25c438359763142ec5d0c73344bc4a52b1ea18e8a894a9249c8d9330cd264ad43c588ab)
(br 54
(k 7 21 0x994a43e8c50a25549c8144a498e9791b0a25c89798e18c5d98318224c508274872341ea4f8791422148a93216722c97043a5e53a5607629e6392f0fa2449991b50c5dc6396b0c51ea554ae949132439472365956d0b398e9386c86ca562ecb289122a32c318c5149284478931740c67a94f0a226a9489724e54c3289118a46c6082895a66a1e26a588ab)
(br 49
(k 6 25 0x11625d4f182c18ad16b4a5670af3349e96f36e10ec39530bf50c2989e9961ec21d2f13549c53a5651c4795907aae25746653917b1ec458a1a2a2ec13697a7a4d4524bba9e27a94859d435acc706693e50d3307d46d0f)
(br 85
(k 0 0 0x0)
(br 148
(k 7 26 0x10e4f4a491b2669a94b182654b68ad14a2ce1acbc97e19a1e4a485118e2ec568b214f31d6516351c0e2578a53142ce9ea5e18a0e252a3226a5884b8c74550f13d14aac89e9912a65448c89b28e5948a95b16252c979792665655714949c7a943)
(br 184
(k 7 25 0x5f8af0674f45288a8bbace54c9e93e22a9784f49f12f59d6309f09f3d44f0670cb2bc5d99a0cecb8544a794b292b185329a2946596d17653a564387b2d6132979732da29cb28a52c2256a494716b53cbc95511e1ea288b193612f58c7a98b30253d4312f0a53d4538994644ad1531c29ebba36232294b5ab28792d)
(k 8 29 0x5690e53cd387f18a58cad8a5142454a099b31e5dc2ce9e8544f55a4a89152c22ec3f84395e1152649f14a65c9ea6a1442a2a78b16142ee12ea79163329ea9a32221d2f19a18713d4bc9f0b96242bcd92de29a27897b4e60d630a513d2e56d16718a294b19152965552713503b21ca74acac8b594d2960b90725a4348a73d4668850c23652b1355544d40ba959552ca564594f419a9594a13d4d4a79272644f4614f524e8a98e177534a59270a6a5663979153454529652ce564a3824a5e72c9aa9213d25c4aca693e4bc93a661ea25ca78c193d5dd1b0f514b31c938a48591762944f9472964597932a2c697842a7a4cc4c9594650f097863a566446049e94b19a3d4c8932256b0947135624bc96909955431c439474e452c6d4f55342724cada0f531cb2a320924655904ca569989aa360874ad4943d5d)))))))))))))))))))))
(br 152
(k 0 0 0x0)
(br 136
(br 88
(br 117
(br 95
(br 151
(k 8 23 0x5dc5ac55513071a56155572ce54c7a95908740c5692a2261328192e27a53d791552ac26ab492927e2ac7a9392b25e54710349c12a2749a85912e1ac2294f40d3308f8e32064e49592a9089f947182a78bb0d64fcb795f4ac2648727a2525a82c92e2ba8c881ad62ae9984ace3266564bd94b2265751f24e2fe51cf5094a562ac439791062b4818970bb2664a4a588312e21d1f1a69093e0d323656c90a7e5b8575551ea15a8c8a8aca49c5d84a8aeaa25954b15d2cea3895a6a0faa184dab616a8a8a189a90e9e895a524841bcab82655519c19c15c81aae4e4752421061ec90b0e26a555270591155549092225651d290352d40fa4daee1c6b38472bea7819d3d2424e4ad843aa24a49706b1c61ec5696e09d1f4ab3bc0e353cef179664b7943143594ad84e4bb15e25c4e96912251d350ef1844d4b522a2ba4d4f52660f5665131034f43d49a89d10541)
(br 91
(k 7 19 0x15a2e49a8b529a9385048b44c568d32cea38938b52aa595390c138c0d25647194b2ce46d4712a7a889ab624e96886aa245494886a3210d2324e5272cc27d3d03da8e594529511c660ca58a7182264a99152322d49a92911325cef)
(br 89
(k 5 12 0x12a4a4254aa8ad2325588702caaa4cc9f8bb2fe54cf54ac8f88b2aa50c4393d28246cc1a2a07e52897)
(br 85
(k 7 25 0x554a39161fc1f822d1f57451c8315551c1a83d0821848c92a2642e87d07e13491182274155225212662a81d4a993f5553911f5d41168f89104aad69c9611722aa4f93d29654c50d332829a8999761554844e8392ca14c8c8990c256823d21122464608ad1322322e51f0994a4f515924e2a24d53940c2e49c85d2ce54c9a89914e4fc94815a45a8e54c51d7513a4d460a4e77823e9aa8e3bd15050d472268f8ef04aa8e939331212b51b)
(br 141
(k 4 7 0xfa9396a54c2a88b1c64a8d3)
(br 79
(k 8 26 0x1275ac8314110e1e4aea2654c47ce317226a4c84844ca26a6893b7223e5d829d1f4f438d511c94e449d151394649684a81d4a68f619cbf91553c624a9aba28e61c871132d451c93a8210e65a5612b2e65e4a995929649d472326752909911321aa69392b24a4ce93d2329989ea0612144c8f8830e653c4ad3325259c538a9a4e28eb59034fc478f64ac9c9ab14e5449495d0c661ca79a33264648a9352de09943434886a9e3d40e56710d44c5bc971966bcce93d11699830499873252939735ac5d8e3039a721574cd2b2520f67184c90e272a3871a962664787199644d1f032c8b0e61ec4b89947cb59a624e25c458871765bca893d40c4acb39152a238c5d97f54c0ae29c5548b1761c6359034acb390d3bd5f)
(k 7 16 0x242bc9412be6549a8939290ef2644a5894aca58485435ac4ad3f1a63d44e4ae92b44c0d295a7a59c053a42459951c60d24a98949c9e92b2ba2564c84c9122869aaaa15a143574c496b2262245a92a1ac9f82384a96a1e486a5629d1f)))))))
(br 105
(br 91
(k 5 16 0x4faca0d65288b94214a5ca265449493d16654c8a95b19638c9a90d)
(br 87
(k 5 15 0x22a4ec4c9650959de45d352524b49f9431631d48c93d21a294a092f)
(br 101
(k 5 14 0x3f22c56444a566147195927aae92313b45457c9dad25e44d5292324f8b3)
(br 119
(k 8 25 0x53845ca392f2e4ae93b21a5444f9892d2aa89190e4a45983e8a72564bc4189f12b45c439692521d42d2449173224349e9990b2554c14d43e85d13a234a688121a56cb49650f261c9e83f30446cb908b554978a3a2eba8b49992b22449c9132322cc9912127227c4394d2ba27a45c24879112534a19292aa3aaf209194325e2568b957136338b32e49d92910e1d44888313e5288b9352365ac3d837a5e5a4ac94327a22e559290ea20c4389f4542ba0aa4d5171565e4539722844aca510627c3a92e14e4d42a91722a25cb68910825845296927244d41)
(k 8 26 0x17913f2be5bcbf8690d614c5386f1261ec448b929459d352ea5540ac94e5548b45c57c4ec9fa2e15a668a10fa4847193e0ea38d0d0a713e5289c8a51c6464b315114a4e49e8b948d1f0aaa2e8a813e5388b45c27cb30a899a4b86f15525a5bc9c94d2e45753b0c8ad25543e96d2ce18cc115554c918575512424b4a995b29a4f57504f9668a8b345cb496137664cb993d2b65bc298972fe1465fca6abe1bca99152360ce499431fc29d3f2829584f8669172562565284faaa1ec4b9150c61565ca3e1ac47c5304d4c113a8f915204ad94311f2f24d49e96b2824ec9991b24614d212c213e898e351c252454a712e4648990e12b22e5fca09472f2554449532462849f88fa264f887242454ad9431724f52f)))))
(br 138
(k 5 14 0xf62247d2b24f92715929c9193347c598f527a54c948b7)
(br 101
(k 8 23 0xf52dc2729991f2d65050d10d574378c796332a2747a95529a59d2b13954c0a74342be90ace8f88f84aa425cc5194d2666154708b2dc465652822527a849d5f2324b49c9411ea24e91a2607548c939471c628e3793d2664a4a094d1ea958a7aa64f89d84a9131c65345188327c3089d8de2d461c13e909392322eabbaba2769e94d4ac435650a715e47857827ca71062284faf21d4b08ae8a75544a4b509f44cb288f92b435470b52dc27cf5121504a990e06d15a234b294e4ec22c9993b2549309c8a70a707ec291220c4a87d14e4f8a3a52276c8a3e5cc4d96111f4cc21d1b11e04396b0ce4f9272668f9c63d49e82ca1a2dca9a6a11f29c27cb72cc27d03)
(br 96
(br 119
(k 8 27 0x27eb18b72e6204c697d2da54cb294f2b66141d5b525e2dc3d53b51c4791913616a4f8b315a46c53851cf54fd510ac8a72da2dc4789b48cb1a9a15e4ec615472ae4bc4f8a39ea26d2b0751511f4bb02e82c8ea664c2ab22345691b0a7232234368bc92a4ecd492f15a4486109f2d45d92b4f412aa8aaa09b1667a8f227a6a4690af0e312b2bd4713e26c27cab15a29aaa8a79762a8a6a2e0f516a27c95a9a2b527097aba204a696529e4f4bc8575592f25d4449171024ecce91b256624228ea2345a86d21a555411650892a256c9d90324e46cec9172ba0e36452b136b48b3185704a090d1916646259d11f28e6744f92f2b60eaa788f0a359c10859382132cc8b30c2ad2a19ea05d5a41f5915546247927a9a85793b22e28c4d92f2462ac5b83e91e2cc1a4918a31664f8bcab263529)
(br 139
(k 8 31 0xaf27ca38792fe5542084d2964ac4988147c8308e2344e95b05592329e4ac2ad1947ca70af0a747c8703f9552562644985d47c4e8450aa44c530931023e85792b18c4d420d2908a18c2c91e13551cb713616a464969652b62b28f94725699827d1f1024646d0a094e5680ce4f8ea20cbb11340c4ac8f9290a7464b31552f24650d0302b491922447cf52bc149a92262dc4d88f1661f4bc8c09a92f24b52911f2266a4bcaaa12d465591471062cc991854cc95)
(k 7 28 0x13f2bc4d93e1f4ad82a94e23e4a8e3048c4c86312661499a7e0aa5a96d1364f9654647a85aa8646c9785789f0a61cca193b5a4a785791613ecc9730892ac998479461b440a3e4f449cb71994353509f54c55c8687d2824b44cd2f1ea2551311327a56c9193321a4642acb526a81831b1a13212327621c3487d2da57a3e14ed48ae8b54644bd3f25a4f4a6812a5444fa3e6a4af2da9484fa821129389b2669585393516e5988c95a13e1f4bb)))
(br 129
(k 2 2 0x28e8b8e3)
(br 93
(k 6 16 0x479ea5aa563381f06211e3d49e96b48c9989a9720ce599211364f95328210c8983f87a90d23c408a12da2e447d4f0a656c27c9b09325c568528f52cd17)
(k 8 28 0x13313505a8f527c2ea8ca1a272909568f8bf93929e9d89b23644cc69530ea4e4a58912acb693b0da4843d5352a6534a089aa9e15927c9a84529e86853b1a27e61c8f85329e89859ab68b8b58b59ea2729384516a53c9d89720c21c4d5392465fc4b98d2a67189a838c670f246c17833916174358591421048ba3e2d4b09430a74f49f94f0f6a385984f95656845c539665289089fa2e4f52f02c82cc3e8e30f2154a7a3e2952927c2846915a1048109a8ab2724343186d0ea2d43f89715a2cc8da3e48ca994627222e22e51ca7a72999752365049d89fa5e2669a852a42204294b32a21725649d91926a23c599ea14e4643695d2425b45286b4a49e96e15d1164cc21a5a5352ea8b9412cc45d8513b4fc45ca52a62b4a385525e2643a9230f62d52b))))))))
(br 119
(br 105
(br 138
(k 5 14 0x1232ba9e8772a6614a889d0da6b4aa95a2aaa599510e16150d17)
(br 83
(k 4 7 0x2b563294628a310e2ac81899)
(k 8 25 0x22e14345c9b94a11f28e272aa91945c1161562ba8fa2e26e81a6a5c80cd1727c19c1f49a8419512524591f2ec8c90d294154ad11721c25c614ec5742eca517345c948ad2ca5989cada554409852ea535171c656cb293d04f916449512d24a43098a13745c5cd5d5e445cbf1463042d250ca50ee5642c8752c24e4aa8ad21a2cc6093d50422c365411571d4558af2ca4a4bc92322e4d8aa90d15527a60c9c8b32b690886a364648f8534a891909f51c5a4aca824fc9eb2a3055d1410a0a5e3a91f272bc8978a693927a4fb0a2b22e4a0956242295a50ae957296544aa94d2ec5c91b17e4649caca14a2e42a8598fa9184f8a1ace2562b2b695514127ab5a8e2823084fa765bc2ad3f15555c8d91f0674bc2e4973142ec918c4a565bcaa82a82251f3153907523eb289ca5e2ca8c8529b23051744c2ba5caaa4f48d92313e2ac9794d372364b492933a464b69591825044889b2ea9d85e55d44c99)))
(br 95
(br 137
(k 7 22 0x2e46155527e36555151574bd85a92e12e2383ea069782caca0faa58c28ab332628abab22f22ec2555530a11c8184aa569e869d5508b1653912f2728b88193f50c38c4fd3928e8689585953459838d551ea2d45296518a11497871a9a2562c87f12e18a59855a0626c4fa4e2565745e52f27e4f45693916a8c89791b2dc2bc4b8bb14757c51c5d93e0e351d6b04dab68b88d8ad11211c5993f13a314ab0672d521)
(k 8 31 0x2ac0ab244d929e5d4a58790f60952ac8694d46c608c52521062ace31729382750327c40c9716a24e45897953099232564dc94313e3392916a4fc4b87f1367a88194a1c6bb87a92611653cbb05d8fa3d49594116a22d5f0b5941256484ae9672ae5592927a15cc79371765dcaf94f1352525049f9373d4af0f520649d0f038c8b2565392115a2449c90e4346c82d93a464ac890af20ab265531735ac20c33a9627d2726e24e50d0f14a1fc2acbb0b5a4ead893a5e1ea498b527ea388d90312659850c50c7a95e2e4ad9765cc49cb31212ac4987ab1a27c53d5511543c6293912f2562aa939191564dc9caa651caca2e21e504bb89f28e4e4ac84e8b54bcb7))
(br 108
(k 8 34 0x578451f44ec6b2ea2b2b28ab12e204268528671bc868910b25542446d07b1d40a519c408ab0aa5553b0fa15e4f87f1224a8a184d4a1a5629e8692f23e5cd3b0fe2e47193d0de5945d0c21634ac47c9ca2e22e9b89da96276ac89da5e2768188ba361554ed4114c2e446d171dc2868b8b92ba38c8192f2ca5548f0752b4bb0832dc918294b923e46c918ab122554a087528c5540de3a93b14145c4bd3905792a5597648c5b82952f172b289d44c38ca708da6a4382ba0ecb79595545c9766146556529a1ec4984ad3b4d4578a314e1725289da52254439231564d8554948ad14e9589b236565150e32aa938a191f27e44c418ad1225949e852a6e4a49c95522a46c9388b94f252454539272069a89da8259899)
(br 96
(br 122
(k 8 25 0x4dca095316e53cad85a4cc8950b2958fa29a16a8ca764fcb38a89474bc2ba449752d21248796d30a5948db1228e544ad9672264fc9b92f50c38d7904d97646d1716629a2bc9789f332938ae94324e4dc4589922e51c7912f226ac82bce305591626d4b21e1fc8d8b327e58c4f8a348c5649f9652be264ba8a8a5e4dc9192b16a45d1f097aa2504d48812d2565551591128a8a096b29e2d45394b087264ad891a3612a56ca595528ed48cca6e4ec46d2f0aa21e4d8ab0ab22447cbb2562053d03ea5651c2ed3b26e6745b9852aa4f4a79c107d29c1c89905d0a42c84cb321c628d2f16345c51cad91f27a53c97a8613259a6a13523e5544e93d2ecac92314e08a7182c932614a69c10f220469)
(k 8 23 0x8b51c9793b1562d44b9170fe19c4f84ec5d92a5544f95914e176819232ca4545a8ab1152b49b12950c2244c92914e40d2b12b2b24dc8c91f2522644d91b0c62aca196b13e48c8a8b528c264c295d2a22ec49d1b25647c555350ba2ac4d83aaf24c89514738c4184117627c2a88d6641324aa7614d38cada7627cb1ad25949f8c52da48cdc9153525e59116d1e40ab13e45c9b9129a99d18a28286965185544615a912a554bc96d62412a6557534a614b29172ba8c8a199926a9e8c190f24646c5d9174a449c3d843ca696516a575993165ecd686b276918d6a3227c4d9171372ec5595530aac95e04c9c626caf15a2ec2ed170f60824492313e28c5582289915d4645b96a1e45349e8d21460fa4488f12e5544f8b522e6284d91f2cd13))
(k 8 30 0x49c1ec818fa4fca191b0af0a32e4e325228e9d8298ce13e0622c92127c890f4af296518550962462d93b1f438d0d0da20427c9506728415e519222068da9e1162449d9662424a52f02454f38c3f8c204392f2a6294e325256ca32463784592e23c40c48cb329c0b928d4f15e38cb701fc2d943276899772b21a49f91f12a48c878a726e2267191b1135e4af0de1225992916e4983a87d12a0e4378610d22e41890d0da204478b32ac16544ca695b2b24544890f2aa4dcaf29e46c948598ce29cb98772561572bc8d96e8b8a7812622c870ab49cc18752be434a69464dcab8b30624ece327e1469185516e2945387f2361a424c958a3a2e5948a9750fa664aa93d2b24dc2ad2719953c224a303191322c3b871a7625c438b70f60ba559570e315551d2704a2268b89da36908a72bd411390d2112898b70ce29ca788112228cb5)))))
(br 113
(br 135
(k 7 19 0x95aa60cb1393149f53c599792661b229ea993328e1dc8d95b2325c87aa460f526a4cc9ba562cca18671b351c4b88f0c26689a99a23c4b8a310250cad89557c578bf18246c9194e28e9384f8669692a25545d8bf4ad2f12f25628c598bb1965445f8c512a22c9c93324e8185f88199a29c5794725e49d59)
(br 143
(br 91
(k 6 11 0x13315e2fc6594b2ae15e4c89aa4e29e4ccaf9952ca63d1308694a184aa8551eabc826a37a9e314978f54842ccb9)
(br 89
(k 5 13 0x772949f2462ec9f3d45583353325c5c8930918fa439370c22649388b)
(br 95
(k 6 17 0xab2a646c51c4a44893922643857a5e2ac44a422262ad0d07d2944d49c8ee15a4d4b913917253ca59321ea59cac8ad2a64853302e456a9e52d472669383149515a5f4b795732252c4893921d4f1720c6978a51262ad2b)
(br 75
(k 6 16 0x14f27c8b14a50cac84fa6a49c7a8559592e42e47b0c52544cc3d4bb24e2e4c187b48434c27d352646084589f21c49861)
(k 8 26 0x28e9584984ecb691932c248691122444992f18a3d42ecb192f11a24451d210923645088916f3154f1324392a176116a39561ea53d231a60672b245833a960ce0761564d56322ca5a8e4ecb7828c338669962ad630e6151334908a525e5d84bd4f52c32d794d42295919a44c488669131d48c89a9ea52c3d8a5172ae8ae9b23e865a660c3a42a58ae1b2256998ee0b195e2953b252274a997911614a4d4cd34c3d4169335630d31b257a6a4c93e13512b2c65648995e19a5d89d27c3d89a9b2314a784fa4624c6085d8d91823143d90e46c30aae1631964f94b2362746c9832da4ec488c50f618489827d2122c4c8c12462948f11926a4e4aa95112a1e44e8a78cd0cd4d44eccb2bc28c5dad61169984194a15127cac98a1354cc5289334c53cbc98286844d212b24ec7a9334dc29e4ac9aa8e4ed27)))))
(br 89
(k 2 2 0x2365b8bf)
(br 147
(k 8 23 0x418ab22624629cba95526e908a097e113254c2a5e17e24631497a8e5546c8770953041d4cb0cd2ad0d10d11b2fc278a32f625e819372525047b1031b414e919412aa21a4a8bf25e272b38819562b47a93757c0ea869020fa4345688691610e8187b0da205530af043a424348717e448a51ea66421cc519a1e440cb951c254d92324e451d532b6958538b91ea314668cb2a628c9494d2469984348d94320618c871b22e4668770da2044d8a326629c971034ec48c5f91b0de3645c8af0c5304b7165103464ba9410ab2329594d1ea4ec918b72522e49904bd4f40caa8b71564cd35)
(br 83
(k 5 25 0x8198226c6c88d126334a58a515a28c40d631a69796d1964cc3d8b711625e7a9230da2044f8ab)
(br 154
(k 4 9 0x1031f53727259c8695528e204458f5)
(br 145
(k 4 11 0x18a4c87d25653c4351b4bc3688129618445933)
(k 8 29 0x25610e27d034bc2063e8c65ecb794d2ae4a42541f4bb18a086a5e0de9592a5342aa378ea5945288198a5fa261754bc3195e609594bc5694b0d620c3d8ab09227c9526409517e3ea2647832a81899254a38c213e20655a6612a46cb701bc6990344c564c14bc1032bd2f2944883791e4a43093358c03ea0618a95953272694aa95715d34c5b881a36578610c12652f2666b4a3a762ba32c4894726627c30414a81895a1a534c294b08693913e544b495b27a97a8e21ab2840cbb4cc5b97e34c40ccb44c4ccc51dc368ac90204f94b266a3a2657c8b0206af8b72fc22d5344c3795925259c368812762649708990318297957232154b592912e1845288b2664d89785fa065c862886aca1149b98514a6684c9ea12f2fc14f2828d97e5dc22c9711354cc190e4ec51812d2f07d46cc510325e5d889a66534558349364a440cb91295741165f8b72065744d9a633521))))))))
(br 122
(k 0 0 0x0)
(br 83
(k 7 27 0x2d45512a4e5190cd4ccba895a6a1cd271b254448d3d087a464f4af048a4e09399a1bc3e99618ca8921272a393d2866289393612a598245271669b89314a2e4978991472328ba0610e2069195527a4ac598992524843d8a52d657c498b925e45d1b0d32fc8f8b7)
(br 89
(k 6 33 0x2dc45a262b43389c98a57c5087716e1643596944c614d913b21c2dd8345c45d752b65542268b92e4f4d32521a68d84f9762e49a88ba3e23c4c94f22a49c87895)
(br 101
(k 7 23 0xaca8e56c5a9411470a395e9192743d0317e15ea994315621e9a92104589f49c3da1a21e4d89990f4dc9494728628e8c9652725743795e6349b8ad2c63645d89b2464f48705fa068d85f8a08bf21a4f49ba8e13e9981565fa061b44095559440c9b8de24e3d84f98a48d1310d18a8f8aaa7624c4ccb7)
(br 138
(k 0 0 0x0)
(br 154
(k 1 0 0x13b)
(br 95
(k 7 20 0x17d3325e45d5d24245d5527c27d0d0338ea3b93f09f1745784587725e614ad93325c27ca38912b44bc9b1472740f226d1713a4bc2449f59426c3e93213e45d030418338fa1bc2293f0171748c8ad27ca509f07b1d452839ab64bc56c6f266264b744c5951b)
(br 134
(k 6 27 0xcd09b0c43c89126e6248911f5643592f13928447cb92b640c2dc810bb58c3087d2941425baaa09b117272448a127c5195b2a22e4c510e155224af05ca2e959611391dc1f4d944c47d1b)
(br 141
(k 2 1 0x4c917)
(br 149
(k 5 16 0xbb22eae86d26e14d45d850bb15e545191172e46c95b27a4851327e47c4c975)
(k 8 37 0x6698a2e47713219a23e1742d94a2ac608910fa112574bd95f0de5049693715a2044699d2c20debc89d0ae9124f84f9764ec47c5692f59cb729410247ca525c204a10311f422c591411b4558770aea3eaaa2e0aa0f60418a68f96e5ac47d3b24628c558770be4587d034883272272c296b14c569410de564b389d8fa1e445d5533a1dc5593e26651c8111f4f5210a517927d0306694a1544c8c11721dc9b1572be534969190bfa2e9985711951c45d6714740c4182668b9162e93f1821cc5cc4591913e1ac9b89b25c1970fa1b4668810d22849f19726cab85f0d68b8fe29a4b4909561061ac4d93b28e979510693325645ccaa99314c3d95f25ea08a327a6282ca8b96e18217c9f2063644d87d2a24f44c90e0c28c294a4fc5c8ab224b0a2e5ac8192d13f4bc5951913636427c8f92d26e1ac979652a226cc527a264af44c4cd5b0204568628da264aa88ba7e4ba2648d43))))))))))))))
(br 119
(br 117
(k 8 30 0x484719550bb28e0638f2a78811591d4a48bc9126745286b11e9785da324d438c4fa464e46f0c74a4224ad0a79c65549a838caa9822144b8c714a2e42e53912956c56a5e2828692d2324c8a3a7e132498304aa8c71422f252893272979231325a85c9132b65045a9160d21e45c8a3a462651508b0a15544ca362924a4aa9652365bc4f9352e62cc918870f226aa3a2e03f4f4b18a112638ca0821d2327a2e449a8e28c428b52ae4fca495b2aa46c5288d2424d49c8ad22a2eca70ab12f1391845a9212ad130b65bcc386729e5d8b91821cc5788b91524c2be2ad1329a61c57aae25e42879016a529769794626a4589ea36126538b31775cc4c89789eae69485d85759f29e9794126a46d530bb126264a788515e22c1d9bb3461acb98b328e46d3b0a74fcd7)
(br 137
(br 139
(k 7 23 0x3a95e9c88d0ce1ccae8919b26ec8c92117e3042bc6ca822caa699b29e2cc2ad4b0c51ae47d5b0c52969d86293b28e0894b49d94b2a6ad87311a14a614ba95d27251c469b22768c8a09823d4bb0972f256caa86285d9b2a0862a9e9789b)
(br 150
(k 6 23 0x529762ea2a9891026649e852ab22b45d97906922c439992aa564274811462ccc515a2fc8c9390f218a50866cbb2c64e55b1853054f0a53125849f8ad2726b8629262f24c835caa89d0ca204992da18a2954f15a2e4d9)
(k 8 24 0x1d5390b915e7a86911a4fcc10c1254428a50579266b9320ab58c56a820aa22c34976246c384c92f53c1766386ba82378a3a9a0cd9ea608b90f22244f58511f19c9f89346c4f49d93915a2cc498d729e8c84ec5684ca5ea888d0854f49c9550568a5544aa8550d21ec468612323a8aa979166665411192828d8ac92f2f25d9b225e15a3049c9b153c9d037897912a88691162b2a58d713d55ca6834a722bc8d8abb0a28422cb912647cc50bb11b2944f83927e4f415656c9f8a30ae25c3d8a115e4e489314635590a11a4314b90f247c18a1d49e9790a21848d88d0f2459261164ea4227a0aa484a69650d22cab49393147a8a394a28c25e4493924228c4fa3e5648c899097b366149f93d0ea0a228cc523228447c978ce176ac93913227cd711f18a6089e9365a81464c86f46c4f94b11b4844594709b2d4bf)))
(br 95
(k 4 11 0x833d47aa3656939166504ac88b22e27ca390f)
(br 113
(k 7 18 0x1068d8de1721ac99099564364850c127410631d2f2b62346c94617246ca528e27218e5c94713a9189f0378f521aa09212ec504970c714c3646095e13531c7a9570f220c4a8af2362946c86913e8f82ec6f3143d43985d946294a7)
(br 141
(k 8 29 0x8b26a518a70f52ecc292925a45ca085e53d53cb3820c9b4bc11526d4915e2a85d88325a5044689b146559822e426a8795d25a45c948572824544696629415ea789da2e2d45398a06917258cc395b25e43c538b53146709b0ab12f15631912464a4ac64ec3d8b99061369e9762e647852aa614a6c835ace234284850732645c81122ec9b3361ec208830bb284628b511a2e52f30416447d212bc4a48f8c527a1cc4a5770f6304468b91324583988321c25e47c365412945c84d2aa1b43648511a4546082eca5104292a098a2847a82d94e2824f48a8c52d4a31551b221a528f21ea6a4408451422941a42291615e22c750b51241d4c10b221a47c578f50f623e4192127a11a295790831145048b0b21126085a94622e5397637629c9909b1e49505c88d29ca092108b294b335c0e60f51cca989e45454c952323645c9ae276a58870f248c598832b431493)
(k 8 24 0x11f22a17251848ca5166274d905998e308459ea1152e427cad94727e7a94d25a4a49d98222a2bd41051a3e5a85c94e15e2468791f31422cd71410f60f6a389d13e47c469394848c85dab225a6090f06b52c4c8d92ce1e443a762e40d22e43c89d14ead92926d1706248b2a623e8b89b10d50421cc10c9a2e2bca89832ae6b8b31329d8a317255819c26ea0ac62c647caa93d1b24a5951414b42d5590b554c26c9311f45d3b1461e44c8870932e4538419ea4fd2f))))))
(br 117
(br 138
(k 5 12 0x24e32c6b9266b9422d4a589d17254d170f2264998718a724e91935)
(br 137
(k 8 27 0x176132869552ce4648d92f0c114a449592324fc4f879132214608b54cc1329c9670b25a48c8a512a4846099a8b84854154c25c4597234c334cb11753c58c9798e25e1554bc8c8f5296534af8cd18235c99976a88a392f48c5f9270bf5e5472362548c92d2a21b4bd9632e234c4086b14225a5348c9271362bca788f2422e51724613e9784f92159ca98cb2b65549d09c82e55d167504c59632a62ec2387507514a2546f4bc8694b16549c49d4d1274848c893a5a638cb1392fcaf860a667182d4bb1a63345c8c113a254c595f26622c5f82544093a51d3f090a7e6ba7a08c99a22c5689518e498992ea3d4529392aa54cb3)
(br 158
(k 5 24 0xb91823345189b15a62c9f8b553c35a464eca095b2aa59ca486ba6a12a5389d12f2fc48d3313355c4fcb3)
(br 93
(k 6 23 0x23d3329e5d4b095b35c9a9392825544cd0d066a2ea595110d51c434a707321c508a3044a2e4d49492d13a4cc97a4222e4f9731c632c45cc7)
(k 8 27 0xb317f2920e62b2336594cd4cca093545c908a3062d17304282b3a6619a949632429194e24210d2429394929cae94129e5c4b19961ae53c4e8cb29a21caf9272465392111e5cc4d8b34351b051c13ea6afe5ccb387b2a656490a66505271665f835d1756c093912458af2b24ec8d8d31962d46691917e1464f923296949ea28e6383d4528a117233469a2e4d4908c72ce1fca38bf4bc0519ae86a362cc638f554424217e29e3aa1a9397124634c5c814286a8e638b32c6464e305048b1a6484a99474cc948c715e4fcb19592764bc2be999731c64a46394b2c64fc9d92f53c28cf52a227e91a7206b98226a30a8c99a56cba9472c28b8a116a1427a89d2a231c658e30e348c9306ba2e56c658bf28251c45d21142544a789996631cad046ca5a1a4b49087b2c654c9a9412765744f92f272718b522e24d55)))))
(br 113
(br 83
(k 5 11 0xae89f21a32d4727258c568a326e3d45c8a516693935)
(br 122
(k 5 22 0x18e20453d871464f4a895f13a34c8fa2618e9796f2b649c6f1723048d8990c12fc2ed2308fa7259949)
(br 154
(k 5 15 0x13e5c85298e254559210c22fc4cd271962ed1f1364bc9b941)
(k 8 32 0x28e909390c11a444c2845ec28ec398e28e9395b44c4e8d34846f0909391bd3d12313a3b82529ba9e4f95f037a2655450aba24e4dca51135c4276a38d31368689389b9369988697e087434ad95709f14c9096314f4f4b9886aaa10d2b68996359c48d3713d2bca585592324293a5e46418a13e544a522a59456a6658c438c112a196578c747c2f6639721424ea422768f94d2723048a9292de4cd4f0a398e9188311328c32c9d89616c358168f634c558b92b6378485130c24b48aa822264d8bf04ecc717e62cada9e47c57a5e13610ea093324629e578b949d5308f96724e296a7893a1a61c49d410a7936bd8af0a52aa4649489b26e6b4939154ec4bc205152260765289d8ea26d5d31c1465292a1acad9331562965f93217217227aa7a3e19c3988faf2172ae92113623e3095521a504b313b26652c9385997231d4916d1410bb15a37a2612a57927069264264a51662e51b))))
(br 79
(k 8 36 0x2f29989e845a663645987f0de454949ae1422668b97628c14a4546c9a628c5dab213345c5f9752aa5449e93f52c22c5f99a1769185799619a19a3a8a51b23143f83304494a614458ad11e1dc792aa0f2398af19a1a4509a60ea608c544c0d7225132a65f8950af1ac3046b8af28c334cb11727a275230a52ec94a3e0448a10fe55c93146899720bb44c2ed413d43d44a5171173346c85b0d643459895172454991331969389da6a14a6394f14e2d48789b)
(br 154
(k 7 29 0x8945c9e8d92729d8c4a4255c17647c8b933254538b7a2a2fc908d946c5c88788b8bf14627a3f8574cc9b96614e0bb4dc8f8b345cf511b19aa08ae9332aa47cbba5e4cca98f53124dc9c8991723649fa7655ca092d2ce2fc9092f2c656c53a9e22a4845f92f27e504aa9562764cd0d0a3a3693822c9517626c5786b1b23d45399617347c9486b2ca504978bf266434d335ca58c7)
(br 101
(k 6 25 0x8f93d2ba19c8921a534a893313d4fc558a12ee24cb288d35c34cb30a11d42cc9d0d73642350f29253c638a7)
(br 107
(br 81
(k 6 24 0x4348b27a24c6292d26e49c17e66d0d2b62049d91f4cc1fc4c8c15043656712d24ea98968c563c24e114d92cc5044c93319a308969272bc434b513723e5d829899a5a34d2f21e266a792915b5248a8a7)
(br 139
(br 137
(k 8 25 0x34c3a9612a656cac92d29a504204cd1191472722f2979370379124588723e528508b2564669761263285d98217b4e4afabeb895d5943d866a320ea2c91f22c5b4ac90a1728699512d5d44fd5b2762c2a08a09026c81b29f9475949c9211b42724ed1f28eaa822458d692325d95915a18c6089915e5a84dc8f88fa721b4969124cc408cd1821e447c992b24a819b2044195b294478932ec51c62d330594dc47dab2ce4fcad88f22c3695510a254608a11872d4a989f95e3f856c4cc9311a458ab1424ec4a8c12aa1ec1fd1f2cc0a694a24d7b28e5d85292f58c428c116a14a3384b0fe15e8c9730ca1569f8bf13312f5e44997327e2ac409592545098a1b254ca08b305e10c2ac730f651c509832f61fd27)
(br 141
(k 7 28 0x2d43988b18259c294952c2335371565c49692727620ca68a78af1823354758cb985da662ca3049f9472aa56cb492708717e4194f4343c8991722cc25e5f9413644bc26d2d24e4cc3f8b3242a989996d34c4bc6695328e4fcb48a11322cd29)
(k 8 32 0x23c10d212ec6693925251d1f0be57c97ac65ec5f87912f6644cd8709e4b4aa82ec9da668c82aa9796158c9689794d09e59533232232438979b259c428cd0f261c2f97319c23e4585f9b29f8b79334345644591f1fc1fc4c8a73041b42fc4dcbf23e5bd65564c485f8f65045399509314e668b28a711258443b062baba845ac6c58908139532943b97626e4fc97855a3eb9822c26645a3e2843f92d14e1ed8b2144b59b11f266534b39611b2bd8528a7434224484bb132304668b914224c368774ec29c9d9660f24845990d10e2fd5515d2da564948872c25545fa2a6984bc4a8b54ec6090d2ce5645c8d92522649f9190f2334af08b11a232524bb43c1b2b7a9e0459769990f2e62fc9f8ab26c9385096323e584aa94d232564f5)))
(k 8 35 0x25e5da8225e9c84495e534969270b20bb22c62851d4127218cb08bf25a49c9f8aea3e2824388f2942248548447cad1821e446851d4124c2d53d1211b4508990cd1a62ec938b918a4dc409b209695d59427e8d8832c24643d86f24e1fc4fd5d294d911a554908a118259a261b221a2b66cabe27ea092121e2846085598a49c5a85b15f2ec8d84fc892946c95911a2cc428b529a4599b0a546c6090f2ce0d26293d0d93345f929089a7e4c8a10b610d44c4c85518228462926bb8234ab25251ca89632b249c8c93d23e2b450899126978528930fe3055322a998608a553c05791f624b494711a3045c91224c9f847c998b5434309562d2508ac95a4644c93d16614a6ca261b41765aaaa3d446d4f22a49d3b02ae448aea3e285210b54cc59a263d49e889ab21132ec5a9534e45052d0c51bca7847d0d2649781fc23e449764bd1325a53c7a93d0de2651b0b349c8a9292541fc8aa921b24d8a7)))
(k 8 29 0x1171b247c296b28810f64eca0835a665d45d81ad5f2b22c8ac99947c908b294123223e9faba13f2965d45195f47cbf29a242aa88f91e23ead9160a58852322bc40aca4dc274baa7e15aca845b0a485172be53447cbb2ee4ecad9551ea13a56d411dca885e53323e1e4ac8c1172284b08bf13f5748b8850ee23e555511951d4ba852aca22e4ccd94349c8ea4e8c10f62b4a6921312504cd8971022ac5793b45c508274b92142a8569760ad45ccd0a11b22ca8f94a2ca368a09ea24247d5525ea38ae8574a54e4aa95113213952cbd9630ea5547a88bab2b2855a5e11f294a38990ee5d4578a590606b2944786f25a5c852a76554294358b92f6979b26383048b0ea33450941176274998854f447c47c5289927a4ed3910608313718e568bf5948f87b21a204d92825d45055511f3d4b3)))))))))
(br 117
(br 148
(br 107
(br 122
(k 7 27 0x20ea091929251c9f94f0d22249d3225644f92f141242a984f1812541ac4f8891324fc469166d42494d0c610224c1ac9d07329c1ac9912a15b274b58ab29a54c8d09d21c2541a52122c5cd1b13e5485d0a12425781ec598610fe19c5311e174508af30629c4a89f1162c622c578b318ca515925e58cb509908b12a1fc254b52248d8a488b16a538b19762cccd)
(br 164
(k 8 22 0xee19a2d5410668b52052f0771e45284b0931ec0cc5a89f0fc7514a1546287b03f94aa283716a25ea694124a46c90aa62b22243a89b14e2d44d0a50424544a85a93e5484bc7713e18a8c94f0771ec1a8b61022948a96518b4bc2954b081514a10950420fc2d8b328203c5a86988f26625454d2f0f23a4398931662743f8211dc6107712f294a08ab1151d5270cd0ee8393723214a6bd7f594a09851334bc665530ef46c5fd271650ee54cc0a9629654d250a126e294ac92f34c21c7054b14b4949ba6a2fa4a82183b88b27e1fca524e29c4789526a1744f8b28e618c498cd3a4296604e945414ac28732a6908d218f12f284a50f25b4a288b35a18aac85d8ba504609351d2968ad89f0ee14a46c90aa62d4af)
(k 8 32 0x30a3bcc097f28e2cca7a4a50a9ec09471525a44d9850d64fc9c87905a1326694d2f29b92709993f594b994d0933145a93565424c928c554c0e94dd6518a274a5a821d22a9450cd5b4284c4a4224a1949f024d814dcbe9152da1944d94513e4a83182f1a94dc6991b29a3bc5a87799a49c99a5e14216a3a42851512a12a9093926a348a78aa494c89792da514438cd41c4dc4dd7316554c4fab212a1160a6748d22a63b88d0e934ca289ba5e27c3a43ba4a07554cef2bc4bc6995d1764fc5784984130404f926ac99511229d652a42656d159514668b54641fc2983a45589913a4bc3b95b12a495532bca584e9a611a8c83193e4cc5994a09bb0a315652f21191e5590795c429591137284908ac91930a5349c9793a458c552822822c69794f1a68384c8e93044654507b5b52d)))
(br 89
(k 5 17 0x12523212a529412fe3bc2e86b10e4841264f99a45453cb10b13d419d370b13146395b)
(br 93
(k 7 20 0xa61bc24c4a91e484358a50c54cc304cd15e9b854cc529e1252844dcc50de55d630ee1026684392f11e6089f15e4d89784bd3758c359a306b4ccc1947053484304cd13753c4f8b541c41c9b88f3d42242d93a3b8f515627c224932f226c53ca1306234308731520ba23cc115e778b28cd1822544694e26e3d5230c11263d4b1)
(br 173
(k 5 10 0x628e924252c668992924994f1522844e8c13bc2969f8b120e538c7)
(k 8 27 0x15e126334ef24614269814c448d34dca70629de2c648d372b2a7831589296c28779371422c834d892f2314a0a0e22aa983bc932ae31457a4a1421d42c93512e2d43188b18a41c5789328a2a4ab9620fe668b514a2845794f29656490a6e694c294501a48b4dc5087712d294a296d15649c54c533149a80ea96857aba6293528a5b46692a0694dca096d0d32c4284e90d34b4a71370575376d4a7ae641c57a4a1deaba723122d42d54f1426b48398511a4d455d2528a54c2ae77a960ea6687496260853cc50931532b262a6e4d813266a6e55c508af16a6449a98524e5b4a292523c1d4f503a5732b251c35a72272594c28a10ce6acce8b2ab2654c7a6e4b4c095714f5c4b69151ea524c723211e19a2b229266ae62c53308926c10c7797f3a4266838d61121ad53066aa64cca58a751c1ea2c4cd25a12a508af0d6918a491523263858d070c129c9294b06e4983b92534c53cab9654e49f)))))
(br 138
(k 7 25 0x14118e0b531d5907495a29cad8ef1364985897252418b4dcd34d4a48ee24c698290f61845644eca91a41c84917211a748a0a5e1524a89295a2b24bcb50952bc3a4448af12a2b4750f26b8274412aa5b4c08b512a1a43c9491724286389d166264a997d2e2254918a9172564f516313312f2748111a2b47a8af24654c5897628e41ca11592aa2cd57069162284c5)
(br 153
(br 107
(k 8 26 0x9d8d49991d22b43a8b90ad90a2b454ae24bcac9192753b5643f87910a34c4d8c11724bc4e4cd0e913a2a497a9a4c84e89322424cbb049a1a40aca1325a8a289d172564c0aaa2542547488691e67caf89f1de334979671769a89aa4204f84ea5eac9411de2244a9350e94349914e54c9b9212c24645da5a049c9d14e9a94d0bb334811353a49087912a2b49b98d2f24fcbf8b92a62154916531459489845aa64642244c86910257c9b8b291608a3f854d2129696835a260d24d8ab2745848d0a0a264288993e13e4343f8ab26e44c9695f1de5988988534ca29390892322963344d93f2b6435651562329086691a2547494e2420ef1a43ba929a8ad919016534a2935292574c893916a978298630d25bc4089d26e26c5387f2be234bb29429a9c8a713e24cad95513a4b4a1)
(br 105
(k 7 21 0x950a15c4b108a5688d2a615a3b97d29225a5154129a4d4b78a0a1a07724c5094907f255390ad13a4eca48a72cc13a2cd1327c29c4fd2d20e1344284f93a15a4989f8ee1622745996f4dc2c5134644e44483a94e4ec6f04a96227d2f0285372921165243ba5a4d47f13515a9f890a2627d47)
(k 8 31 0x26a282838e928e2b2204c111a838bb34a584bc98d2c651cbf8ef24c4c88c9622325991310a284a693702253552441c20e9a8ee585592f22cc56474a262844c9530b14dc305194b4058aca2849d895305450d20d2cc8e926a182a48410ea4650d0b1292285210b1176b684792f242534ac8e90f2254588a491644c5994a0c5434a488526a2342749f2e41fc3a85c91655c9388f1634ec5283aa922923b92f1762153915a09f07c4e45e53758c5989aa0e1322c9570a3a1a9f987075304524498fe0ea9d85395a48441cb109fa82484588a544c5645294546426e5288131420e434c115a294909192ec3bc868b946ccd)))
(br 163
(br 88
(k 7 21 0x3154129a18a9f957276584554f513b14c315231075149392d08906d4b44b49520e1d4c117313e41cb1a6a142246498a512a4d49d95725a29c514508a712a4496113e9c8909412b585554752c219ca2857b02534c79650da16c4b44a94e50441c8b17225a568aa92655c9d89f34c3bc608a98a644cbb)
(br 137
(k 6 16 0x141044a4a63cbb13924ab9a7224c868a94949b9765644e4ad0d71dc5049d1a6b2850a7e11a29450955484484f517249c42899)
(k 8 23 0x3049f84a8b59325245289b9411d213cacace24cab8a134c5cd5b27c9f86f1de13c3f93911a294a7834d6b2b61eca08534dc34d2523649cd719308735cbb2760774d4630cd14124283895179126778530af4dc2244989529e26e538c127e34c9c8791322e4d71422be2d44a8b093e4dca78a53a45849b85d926acac6121126234439ae254608a099aa981dc408409d2284ab8950e927cd321a56c35d531261767793a19a5642f8532c224c3347aa821dc60846a1a1a64dc869212745082b5412ae2345d8f52da53c2085f0f22545092114a3348118e91826e9083199a4485b08b1fcb88b2ab21764e83190e29c748a10ce25c6389515907709329c838a59452ae4fd59504938929ae25a5252116528220e49ae24098a12d14b4e4d32924843a4b292727656c9d0a73d47789689d284525632464346283147494a48c4c8d318d4d)))
(br 76
(k 0 0 0x0)
(br 79
(k 0 0 0x0)
(br 105
(k 0 0 0x0)
(br 83
(k 3 5 0x40a72588b310a35cc5)
(br 99
(k 6 21 0xc511306310a1e4459365da26ad96326e5cc7a8af14c4e47b12d1cc54c8988e434478ad2942a48d0a548c142469260a50aa234869392ed6f0a94d4aa8b3)
(k 8 29 0x44c226b28628ada82524b48a912e254bb022c7917662ab20a13147f1492762845da721165c89d82323189558c4593712e1fcab85b314cd2943342d49b4d428457ae60c506d2b628513594b10b12342043b84848d18a4d44a840a5a2bc589763a43c8a90592e49309308722624cc526a2c49d0af25a25c28a25e4b4790fc891365143d8b914222cae9aeb286b9c5534464102b29452922e4d71d2b8889a4206922c21c22c8935c4ba722545894a1de2c8408a49aea098a0811422543b89b096628750c535c930d7235531131422c435d531cc25a12646c978a11714b49a8f55944e8951521ccb155409360ccc8a11ae18aa69551351d413658aa61764eab61768997304ea6a4948688b0c524a514668b51072ac3a8671625cc7a8e90b226a4e902a09821192ec1d48b1395c4b0889a9e3bd23163226102498b12b4294b3))))))))))
(br 119
(br 137
(br 93
(k 7 24 0x10d1ea0ce96852a760a92944b9574cc224a69821ea11c5092f28a594d11571ea554ae9213322745093b49443454a3e25e133594a5182495190a5314225252a440a5a1ec1183515a282238c534a20eb88b194234a4b95d2765288d05d63c494f50695648f90d3644ec688d923e27450a721213345a9552ca266868624cd2e29288693320c154c112a2844e8495212327a87a8a10d21bc9b16915257c9793314a4846ca3e564b1)
(k 8 29 0xd92c4a086c9661395948c88d1944293251c5699b17e2d46087b0c22c46684292d3643344e4d912a3445f8b1182a08569361622749f08b0e641824ccd1ae3046c87b10647c4e91208699aa094d1a21ccaa93b1422d4968bf13a3048f8a08f62c4754cc0cd2c4931b2214348998ce2749684f10621cc505885995a35c3a88903e5346289f22c2794752c12d10a6b94119a4949191f29e5348b1062246287517e13c4f94712e5281d4d91ae20c608d125a3142c51f0969269d8a52bc12d52c9294a15ea0868aae5545649d0d925a554a993b0d655c4f14114a3986892614aa692f12e30e344278bf2b4ab))
(br 141
(br 93
(k 7 19 0x136594a13653b12a5b4a51494845784d9621b2a797112f242184b493719aa689091a2924dd5b09994a25e0d66b9b2624a489b15e96829c558a1364b089d2d252c4a8af0a5a921ac9789556c418b118364d351492da26a97a2a14f334a592120e60d2913511a2c44a9550b2314b48a92524981aca511a13a24c1cc6b4d4bc849a5209aa96524d9182554830b12542c452a42454f5)
(k 8 30 0xa693519a16c668792c22144a89921a58c3d4a7a4a14a9696606b2ac730b318c4d5210d94dc1cd2f2a660cd70928bf3649b96d2c256c868971822550f0b98d92ae399230ba2944a88712e3045f91226e5884b4b30c6264909532464bc5697214a99822c33933364b38ad0ad3343a88912a4bcc19214ec19a4a4b31a22e4931212bc0e64549d19a4b4b68a516a25e4a5332ae25c121524968a51325349b9ae304f510f2bc4ccb11262429d87a97e2e46893611535c524cd2d221c5594f15e2e47a89993b2c5550529564a4c5))
(br 92
(k 5 22 0x732966b8b111a458588ba598cd18254caa92d25e55c4f84f12e1664d8ad28e1a44c8af)
(br 122
(k 6 20 0x47c126b791f2962966c8528ca5b56313a162162419821b25655329a2a63652d13724a594aa8c1504bb21e2cd3b22a4a4978bf)
(br 157
(k 8 27 0x364a584689c9625d44a8ba8b14849292d1334d44d4a292d3269b8669b207c55c1b2235634dcaf03aab62c65892617b24c9092d6bc1aeb189d25a55ca993311c344274d73266acba8b126e58c4cccd52c2349a95629a0ea5892d0b13048307b1625b51f0cb93e628a59ae4d4b090758cb895734a63c36559163534a090d24226c484a294121aad82829795915a22cd91069686b88f90758c8694919a9983b95327454c9089525a1246c98a529761651262745946b12a4849c87b2a627c588c5157335332cc54c9991f1262b454d390bb19c9687913a19a6288f8b329e5cc24c6922c266609210f22b49c8a11a220cbd8a510a2bc9b1532ac3988725c4d41825d8e916224c6c8731a2335330cd48c438c52c62a657a1e10f10618960d350832944f849b164cc2bd9b0830f66b866aca09ea6835c8352c306588a50a5254531371563348788311a3597621d4711f13a2c499)
(k 8 30 0x8c88d26a5646889aa3e19c54845a9612a969990a6a92608a110715a16c498a90ce4b44a8a14a461c4d5634bc2541ccd919a25aa081cca54a468852d872c654c5092f2826b84a89f305450a986660c5089314b2929793a2c6564ca8932be4d43d89f11a2849b86ba3e9084a5592ce4b4294a09b221490867c8b14e1e428252b0e6684693a2841145386716b2754b0a511a504730528e6a983993e1163d85298a3045f9660499766685d92f0b6a5aa595930e3044a8e91633343c824cbb46442874a1e22cd726c334182669390ce9989b48c17647cd587b3342d8830862a45f84643c339233323144e8c14cca58a106e5889c94d2aa254a994111a26c990bb09c97659cb99a52b626cc694158c909192da4355704d8c123e6687325c3644b8be28aa784590e2bc294ab))))))
(br 107
(br 105
(br 148
(br 141
(k 5 14 0x12a53c9994d2ca2cea98a52822926693524a29e598a797e2cea592f)
(br 153
(k 6 18 0x4fc335ac690ee2a68c834b566441748d34e458a12725bc62cab16f1bc2d6a49674bc1fcbb2be2924f88a91928a284a694125e57d4b)
(br 165
(k 8 26 0x4649baca504a397d29a644bc96725a23e9286ca6a4544b48fa921021f84496922a3049509f919274c08bf16627c770a52b414a8f89f26e06c4947314e254b394226e1a947d9f28257cc79812de1ec2559134662cb384f2ec0812843b8bf11225e4a8832ce348caa4a0ee8c8c697d32a5c4b29932d22558115a03d8fe0fe2589d23e6c8bf08b224594a707e2545d94a5054f1a912a6244f8771372a651d8125e0b42248d0a52ac53ca129a5049907f1122a63597931e284538a992a07b15a8f9631564545d8a52a6224b38d9234264bf12521c2052f29a0ba969415145245f88111223ea792126a29e748871494dc53d6716626ab994d1494642644d334224568358568761781b845a4a5f8a989aa4a5149f85f13e50477045b020dd4907f20c2751929a4985255308112f20c464419162325f8b325a25a3b8d93024e56514f1496049505693947d7d12f1242f28fa8a25aa68a4a6a45559)
(k 8 18 0xb588b1761763b8bf1065cc3a52d16b4e447cb31ab4844f84dcbb0ad4845594115e5bc9c81ba8a0c2c38559324a8748bf2b268c4197315e2e62cc3706161c61d210b35147b16f4fc8b22ce929a644a4945045ab28084a95614d334bb13f41c29447c7919a2745994925a8c853d59302284a48af0f62cd831932c64b5670ae99a59c610d915a928458bb09e4389689529229aa28a52fd8b06b0d92943a8bf13e0fe4a8b5a021169281da9e06e1fcb30d920c6f))))
(br 154
(k 8 31 0x524167275012b20b0aba8093f304454811723353b16f1fc1fd4507f2b24ec499852c2284584b93644546b10113b4dc92ac66fc0d24e857a025d84f915163524b78bb25a5549294e0d656422ce93365286d54f1592aac48cd47c0c14044848f8ea1345c8469b2524a5a76116308448da1cc4849d0c19b2b28bf14f334b585f8d66fcd587f0e929d730d4a2a495412e2584b49492ca5d4aa94b14a3653b0de132294e90da2e44586b27e2fc9287f19a0d65d94520e29c53d1f282a382e6b2845afe4ed1f13b4344549514922447d550a52fca084c8ab1b28085c8cd41c4354d16521a5ac9d9072743348397612a2cd4b24223e484868cd27d3314514547ca492526e26e6c88aa9e2bd2f13f1152bd1b)
(br 160
(k 7 16 0xa71024cc992144349315e5144ecbb09f1021132657932a6c94f0cd52426e44d47132ba84ec9d2ba52466a0201f8d2265332f22e6a39452ca1322b4cd15e4e5550a49b2928569014540a62ca8a9131321d4ac8cd204b49824dc9525e4cca68bca8a1649c8e9115364528294691661242c87528a4e44989543436499115292609751154948d)
(br 138
(k 0 0 0x0)
(br 141
(k 3 4 0x14d2664844c881)
(br 82
(k 8 31 0x45a924dc1a8410ca10c238670be1bc8683b08b2143589929e494a725e09d0a62246903666c558434cd0824843c86b29c97a3e0a747c29d3315a514449212041fc22c891ec25e29266d1f594428c606b2b28c89f29e5345f8ad2cc1668f83594e18c4f87e08923e494968251664ea760b2a32458bf2761ec4ed2124a4b45b07f102508ae87f2bc534a489687f29e515711654dc8f88fa661a44b55914b03c8d28caba07915d224509490ea7485d25a4f8b2933332684b8892b0a654a694525a1889994d2044fc3d88926e28e514a59330de9c85f2322bc8fa2630a53c838872b247c8d08c93e41c8f9132b25149c92515e979b21130ba4b4890d614f2be4593b0c65bc9991f3644cd2f0894841f847d652b4469250b62bc5090d2ec2ec95)
(k 7 24 0x14b22c42a66b28af2766446c9710b29130af5153917e584a79075342145149913a285010999163643654d4b447c6c93b25e5c4348da204a4853c8f90a1654dd451122ca808af0452ac275130b2ab29693925e2ca9da32202ca8969195d41594e4855545751f082334368968d22cacc88532a2e2aa87914e36440901292435591423a89524a1ec5d921)))))))
(br 137
(br 63
(k 7 25 0x2324b4128952662744688a1bc1f84489babe5d86ca821b23d89f17e5289b89a202938358a906b504852e62843a89f92d53457899045899a824fd6512a29a5046088315a3a8c50bb4044355b0c54943d8a124229a96899a3e08b5356b0b92bc93)
(br 82
(k 8 25 0x8091f012a5e5041a4891b220d650aa4ec508b2a3e4855d2ec156ae8ce13b23eae9ab4cc47d4b08123e1f8224bb644464a693320247c4392103bac622d531029f89793724a4cc2bc5da3e156358612342244e84584590158caf11a112548578d924a4b4b891f11f0892bc9290d2b24642752f152b28870af1164945491a37aa588f8af1523386283f28e4ec40a9a5d88a17628e2765da821e45092d25433457c8f98f364978b50c895e808c623e1dc224b4925232124468e92ac6cac64ec3c95e4342393717e0d923e57906176ac94b12a18c7b16513a598314a088d08b404339562fc1f82f15b10c51c4f142534c1897a669389f)
(k 8 32 0x86a6621a5d9752c2352b1aca5ec9f8bf3025cc4fd3b03ba02579752aa11a428550813344f842895274404998ea10a5a8ad0894e467d4b5045082554149c234508ad2cc2ed250af4642ed2125a47c19423c4509fa669687525e27c4690d12a3045a822c1bd5b11a99a8246417e4fd331124bca38cd16aa69250d949c5088088b2bc22c4990613c4b40eaac9b22a45c8cd27212624e4cc569b26045092d51424c59501534505470851d28c88092a15e5a8b18ba9d25151f073494ab13313a21c9b86f13e23e5794d1669d93212a24cc5)))
(br 73
(k 7 20 0x26a28a3028a9391720ee6693523443c99046a1a4e4b5abe11aa982348b21e2144a89b4042345f0cd4646b44ca3e4845f89f14b1410af2244cca92d24a8770c514c4ec41050902b295323225e4d45148d53425490a5215b2820ec5792a4585682993666820c8f0ee26a8f95311643c504630fe308a98ad11643976096a6623433a821029985e2bcbb17254cb68611162668f85f27e2645f8e90e629cab)
(br 141
(br 89
(k 6 19 0x594a51024d44aa961bc879533222349989a99a19a8084ca9a1b254c9989559c90821d490d9334908951325b496a52266504bf1532521ec54cb89490ba5b4a6a965d44a8c119a292808669012349095508d454f5)
(br 93
(k 7 20 0x14a1972b64b56f24a51c534419eaa998f13b23c9a8b7a9615e3989d93543c524c894d33643ca090d24a59446a9e14a2ac8799a14f54cada5e4dc2ad0114a1ec0dc9520c9a9251492042796511a1cc1bccd30e0928de4b46cade41c870a52de9b84a9410f52343b96519a4dc8f16f20e4dca783352c2942bd2929a5549a92d4bd6306f1291fc878731974bd33)
(k 8 24 0x254449125b4b51991d5292964ec2950d0a11ec33461094a924ecd925a252628ad8bf11252cba92125a364569275042356114955417e1cd2911a92880894897a9aad8bf2741a41a52945424e58d492aa51c9288322a9a84d490a9221c6692d282254a396124a4349f94e0e61b24ed2f25a584908ad2ce14a5f9354cc16c1cc9d1292bc4a4f50ea2349a93b18a455071370ca93558c5f8af454bc95318a4043c89912f15e41c8a92d043a927a82655310117e3491515343c3326a52c19a808b1a5ea78c5a820e6335254a44a44a8731ec524334998e646829c8b0ea31436845902418274668bf4cc508950f62344194a4d87f)))
(br 185
(k 7 26 0x52c9d14e174b18bf1192a44523e59c558b95945089b058ca53a48d07f5544a8b2a6a48452c9c92d1393649d8ab136204a69212aa4d44a8a0a0211a5cab214e2ca9d85fa0257c114d91429383f83f8f24f8508992824ecc108791a1fccd06687709a4682943b93a4e4524cd1142752d09d2142ca8793213543cd917e4585390115650529)
(br 93
(k 8 19 0x18241c8115a2a4a698711611406e2c6b79023049686734647c8316f53c578a7aa62c64859309543c4e8484890ae8d2408870692a48681f91f0d22bc4e8b785325e47cb08ad54c3088a1020815648325463cb28418de5fc8b041ade26e57a9e25e4dd0f26a29605b2042f11643c418af0de27454c951eca54d42a8ad04630437937026104b286090e152a684f13a0aa358cd05326a4584e48312f4549ba82468949410ce4d409d14ca52b22a4468a12522045045d52c22420ecc9021741186310636450a5e0452a6a5a8a25a0d2a092a23e23e1b247d074bc23d4914157c23d372ca464464a091f4844bd5358c2de4088b2321cc47c7733e41ccd04192a14c8784599a57d870952761bcaf94d13b4bc2858126e2c68f8a70ea2748c92d30533)
(k 8 29 0x20430995294558a69522642e9450a547c50822d3729247c1b2528f2204468bf92d1dca50b656c5951f0a525a6c8ad1026543993a5544e50112d29a614ca91f202584c195528a868ac8595192a42a8612aa2e45d114235350e945452c8ca521012924b4568993a5411350de404b2896ab21942347927626c11aafa32b38358358fe4f84689d2aa4dca091925a47c4c89f3042745292a13e22d210428fe304514d913e5f89a91915626c4a94d16d0c25144a98340494840a822e46099a020959594b19450b65548a9ad1524b46b027ca50de56c8a93921a3356529a18c468f2284584e912a4843a535252504a7)))))))
(br 135
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 122
(k 4 11 0x20254c928cd296284aa93524247c8a929)
(br 92
(k 8 42 0x11f1d2418530ee588589125ac5790d1421064c8ab0af15a06b0774941787926e569992424590d14f2cc5f9624bc5787b0ad25c264a11391351f08b11a3285888612d3649790d12f4e44ca661790569622fd8b26e304d599b1714ed1f15e3a4b58a123231d47041aca4282948f8af2c422cd90f64484688f92d0a62248687710e1b4578a112e589891321b29783bb363f8529568980d631d652424344847f2944b0899b203595a20c5094a2fc58cb30ee34436aca43490afa0e9564930359624e8a79590e9264a709f82ca4e88a6b45c4a2a0e5648693332a4b48b0f61743683b84a29e598869065883511f27654c652fa14e47c852922c89c85c408a37a765ad2526e4bc9995902a48486892a720d4b155414a434908650d65548313a31c59a9a1852c4909250968a84e5334d4d323626c4f8c5)
(br 73
(k 5 26 0x22662cad96b27628491a0e809212962825d85f13a51c8f857a6a454438c52522c45393316646c5f8cd)
(br 67
(k 7 28 0x5142ae4b4929555045d8c71164342c8771a2284d9594295471475346083647f0468772ecaf25a58c3788b2f64fcb1050ad64b4ab88327e2bc51d3b2f64c92f44c4e52904a95e2ad530d92fc2fc4a99a05996220c3385dabe13c2fa264d4978cd252a580b25790d0fea7a362021ac8d94e2368a9a62b48f89b)
(br 131
(br 105
(br 102
(k 7 17 0x2ac978a50ea46494a3e272529495642556329e1022524a84c95a2948b0f6179246949492424484a88fa525d89c94b29e9a8225532bc5942354926a8d8a48bb102224aa8af202a68fe2045d88924217c9188d15e1a4538972665ac3d91b2c425513)
(k 8 33 0x33a5894f20ca488517e28452c7f2945384b2fa6248a88905892f2945f9394a5450ea0b1514949390ee1a5230b2554162529151162544e9550ea20c7b156404246a7857ab2554b69212ec1761bd2946c5ac139574a5081252b88408be1192955914b2c2a486d0ee34486859202a28e917e46c4eaca0a5a5a18e948bf08b20c52d250834e422c632421768694a1643a91513a5548d9011cc23e0a5564948d65a43b91514e554558bf11a2c480a8a4c85793309617c398bca961d4808592e6524a991b2aa28aac8e95040bb52d45246524908bf1d2434aa91b0ee2741dd011a24cd4d0a58592d61ec319b215a0f65889c8d61b24c93f25e578568da17c264c71161b240933022caf84b5946b0f617c2394f0d951c978c729a102225332422844e8bf15e25a4a94a89857857a9e52d35))
(k 6 20 0x2943989712a5282a91a33414ab291614abc9762463f8528f61765582552347c3356f05d99a9485089b20c4a4af11f264294294ab1424849491f2928084b4bb2b25a42597f2aa27c579012529a915))
(br 82
(k 8 23 0x16327e568d620c63820c8b1121ec2c422c8911423444a6e8f858c831124088fa420891066451f27c1d40d6b29b255c2f94118ebc83591f254494364349061d49297d0ca3651f1650fe448794e42c49f09551c409213a41d21ac8c93f1b25892516911ab28aca424b4a08992bc0fc3481a5710ea5a5394343644947913227c5044b15617c4a87b11a5984e4d913e224869612824289d8bb1324bc96a9a0d247c14caf1b21d49d05888947c4e8992fc574908810f231c868950c22cc6c8b2932104a1)
(k 8 29 0x598ad2da12e2ea6e464608690da2721d44043595e3a45986d09f4341d49da9a28aa385686a2744e4a12dab289bb0a282ba851c7555451c45a4228a2460ee579624345526e125872ae1769096327e1d22a87f0be1ac568791a2284bd89d2465ac264ab2542252f0b10ea2822a90229e22408d514b112a1451cc4496d2b42bc690820ee0f8bf0c212c2f8b30b127415aa28955f4508b29a29c83b86a0455144486913a1d42c8951540e6aca4224240a3e0ea344a088f8398ee27cb106c8892c4bb06a5344aa5a0b292d2025355923220447c8b28e254308892646502fc692644089525a2b45090a4cc30627299a7648440430477254bc84d10d2bc1d49910a0ee63cc097911a55459a3e464cd04e48b13e52c4656531e5ac1323a45793928eb89654ec5f89d25a2848682851f5e4514b32c425ca09b25f525))))))))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, false), (109, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2.result

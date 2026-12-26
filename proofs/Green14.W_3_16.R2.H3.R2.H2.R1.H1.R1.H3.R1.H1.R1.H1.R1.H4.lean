import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 7 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4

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
    ClosedState 0 238 (0x51004000000000000000000000000000, 0xa0018000000000000000000000000000) ∧
    ClosedState 0 238 (0x43004400000000000000000000000000, 0xb0018000000000000000000000000000) ∧
    ClosedState 0 238 (0x10043004000000000000000000000000000, 0xb0018400000000000000000000000000) ∧
    ClosedState 0 238 (0x10000043004000000000000000000000000000, 0x100b0018400000000000000000000000000) ∧
    ClosedState 0 238 (0x10000040106000000000000000000000000000, 0x4b1098000000000000000000000000000) ∧
    ClosedState 0 238 (0x400000040106000000000000000000000000000, 0x100004b1098010010000000000000000000000) ∧
    ClosedState 0 238 (0x10000000000000050004000000100000000000000000000, 0x101010300a1118140010000000000000000000000) :=
  ⟨(br 92
(br 107
(br 103
(br 121
(k 8 28 0xce274a7a3e2d6564bb94f2f6458c34f45d53b47c468a91321f4a496130a274a68c349c485370cca7a4dca39514cc27466ab60d42769a89aa2249ca69371542d63592129a5249d93712eaa86698a0d64852528a0651274953d26e4ccbd9590fa3144e9511528c825d1f24a5149b96321c4453d1acbb84caf6554b696129e534a49430c2514929872664ec6195f2ce48422d374fc13e8197e26649d4b04fcb995329e49c54a6a23eada06154cd94b2865649995510a13a62890a4a57ca688ca764dd310cd0d656c9d8c529a59ca293124a8681f51924a29c9a92117356d2f)
(br 151
(k 5 13 0xa924c7786d0c220c444ab1225444ec9d11e25c32887)
(br 129
(br 136
(k 5 17 0x2aa2cd2d4f49983590a1146293514e2764d4af17e18a668bb29245c9387d)
(br 46
(k 7 20 0x10c911663346b0da2428b8328fe0d427c550932141ac335172bc4485b0914cc59424c35a7a4c4a384d0934cc448290fa548418af20e49c8b92117e23c4f82b0e622431a9e0d627cad89e9664843e85510a6188b8b30833349297515e30c4b12d08a25c244af2ec1142bc8d28e0a4268712b252c308c30da21c4788913e1f4668f61172a4a584f0b21b44f8610f61864b8830fa334c5)
(k 8 27 0x618a390e13b21d2109c08315e1391616c9099a2423d8908992cc5ac61a1e04e30cbb29623e485250670f620c3188d112214ae8412b62b6538539665ac578a91252ec275330a710a6687209908ab599b2964649092509d21cbd95b09f16c27c6317651427c550d25f89084ea324945fa2e11f4d49691646434892a2e554a297e51c4953b08f1ec3f827a42104264cd045a6a5657d0c62145984c95e15e3346b117085484c309d12521cbb08b0da194a912c22424a428d624a4393b2ba30c51d3306b45c21d070fa2ca13a9a8912fc2fc22c9115e25c9911723e23e359452b24c4aa9331444f4989072b256c9d93328a2150f0ae8aea4a32933262514479590fa5f5190caa42628b588513243ca28a8a6645c8c99a1314645453524a41c4e88923493)))
(k 7 19 0x908ba27c22cbf1171f4484852221044f46b21a2221225fa1e6191f09308d45ccd04599a5389e8bf1de1acab05d2a42749715e22e434a28998cd41c3588b95e25c4e90f10f30c5f97621e2324b4a787f27e25c8898627c5392126e3bc87))))
(br 98
(br 97
(br 78
(k 7 23 0x24a4341f9632965a4ab93f2e613e9884f13127643899a1e584a78929e609da7a49828aa26041694f2fa4cc44d5714251c928ab9e613e81a561de4ec5090349c27a9888993149c8194f10eac8878a352449c92a2e27e21c4f97d29a4c42894329e4ac879072ce10a23c3387b2564cc40c451651851307211651828aa28c83082282d0e5210898d222e3f87b1061f4a5)
(k 8 25 0x11721a4648892524e1643986d10624c3f8690478a392e9087f0ce444a290d24e22c710478d6ac8478971563e84ed071e60fa459631113bc9587f28c28c3ea1e04328c938ef21e19c458972145cc22c428ab4ac4851909741c22c6988c8a624c8f0d306922c77822a8e1fc5290312654d9914d43d13147131089a8e2e942276b28590a11a44c4650a349c3f8529de1467990f0a2ba83f88991e1cc2e8508a50fe43c9712124c22c6b14e2dcb5a7e2ca4c4368b70fa1cc8787f14e28c5d88b21c13b40cb588310e4acb19250de3cc5d5131752c6879423bcac93f0850ee3cc7788329a1a4229561fc214930a12dc02a428692325388b4f44cc9f8871871161fc348510623bc8b86b29658d4727a4f82629d92b29e6344795713e24c868550e25240fa89a22528838d31444286d10e4f551))
(br 91
(k 7 23 0x1951328c4fad611c978772ae22e44d332924e88307724a5784288716c2bc7b0933bc28d0707b1e650892847d3f25e1ec9294b38a8b9330a255879827c35a4e514909164cc6f045c8b0a10e4109312ae8992557411266a9e1122748994a14622c7f08729c4bd0f)
(br 85
(k 8 25 0x24c45d1315e0932243d93f2b21551f14e32a9289d8fa2664eca193f24e1b48f93d56ca48ae92527a1b5192625f45250d089594308464890a6a664789f0d324c256998e211624d4b13323e09e8b94222e34c871131f434ca708b11707d11e458a72143684508e1dc4f88707e5748687133421455ca914213c98a4a3492f0ee9995b09da424484853341cb586128a20e939612865247987992746444489a7a1594fd311213bc13c4f8a322e9588c8ae95e5649f8439e64c48993d0c28f8a191713e2ec7994e24221c518a109e064198550ee27c9fa4a1c84cd1f1a621c4cc83a261f424d1910d4ac1c4890459a6478f313b23e2244bd21262464a49111de5194a0451f41143d14e5544293154408a8b86f0aa1f46243e93d4941f889a620fa1b5110c23bc51)
(br 79
(k 8 24 0xaf0fa929270da5743f87314b1ec8fa26444a7879912266778798c745c47c47916044a664f4f328e1fc778974ac1750714514724c9989faca57c464f32624f42a48b092a964ac6685d5f45551108b0a41f45953305222cae95f32a4484988b1e61ba0612e2064187b1165088713315d12e3585d29253c24281a4a1fc1524585518c4ecc71214441bc4f04594b40c27a2e4bc4394a1e61e68f9490b640cba83e9164f40f41881d0520941c93d2244946d092a264342187714422d110ba13a5794606d4cc3e8388492942943d07d22c0fc2d2aa2662caa20f63cca7)
(k 8 26 0xef24a5d87f21e434a494507b49c9893711328c3e89d8de4fc5d49293730a584b5892a0e51487845d1f0fa8c90d0349164342e9614c4931250de12647d1321e2843e90e2422d69da560c62321f53b54460c8b9492a21544e84791f1524ac938770be45c77a76146af86f12b113494a89760a322c8751c45c4ed0353c06522e3394706752c959530aa4fc4e8818d613b28e8989722c932ae998a79252322b228d3313b514a493f1314ac4fd471335443ea5e21a40ca7025d3b18cac9512624cc8c89d2ae2764584791740c45ca721a25e37897a9228e514ef14622e1463188713a21a77926698a483286f544b09210fa4ccb29170a35b445c8744406b4648f93b0f65192b16344c368978e614e8884e90a3341265187720613cd317314b2be4ac3b87b24a4345094a44c9e8ae90e1a4668d322c29d5704592637850a7e2262a41048b2ae29c4e95e0ee9383b8a525629c93a2e53cf3)))))
(br 143
(br 121
(br 83
(k 6 24 0x1523587d2624842253524c1c92b0a31ec92832aea12e34833a5e12e3785193a2665b84ca4e1164f84c8a313c13540d3d232434bd94f1121ecad91a12e494ab12129440c9b90e12e2641988306a234af)
(br 78
(k 7 22 0x2f22ca2bc9da7a28c4ed332a22940c5310a340c5449f1192fc2952f21a1315449597d0e2224b28872d22dc3d9270de4ec97a6a1f44f5192ae4fd6b16b40c9897d0a3294ca97b2ea4bcad84f17e1ec4390d5642dc8c8bf53c20692a4212559517)
(k 8 23 0x50c5b8ab1521f42651319a4bc0ca4c8ce0ceca8bf08b2bc51c668bf226c384baea0fa3d84c8cd53c2ac5522e22e908999132565b49d92f117266908a394627a32892a062668c8aaa6215521422d3d5645b49e87d0f64ad510550b2a4a3295932a1bd75042932ab89d84fc81933195252a2334aa85515e1a4548a10fa6555d088a6640c5f92b25e5644f48b2621164ec4899a9a9262d60f64d48931a5449e9952ea0deb28ab06522c1f42d0b29123489906a4f89d98b1061bc8b96f2c62fc5b8ab08b28cab87b0ce4aca789f21c27a9a8ad12f224c697923245c4391313d4948d0b18c25e4a39430aa2149f85749a946a88484a32b28186f13320692830aae2a48b94f0a349ca5)))
(br 129
(k 8 25 0x27d1710e694519b54b42693314e1844c8a5852ca51432d651c99146968ac94e55c57d3324eb284c94754429495ad214abe851cac94aae89988b0fa2be5e5a552451c5f94f26629ca9854c6524c66a6a15917e52cc69792da232ca9132944511313e2a84f9172662ec958ca93310a969691914d52103f8aa22c538452b22ec2d62a8bf292594ac95326a1149355444c28ebc95752c4d58b0ba2a613e215631135545984bb1657d6b2560ba93853ada13ea79592661545da7a2a25d44291a1320a9a7a4c9a329253c43a6a28eac9332aa154294850a56545da6206b0e4ba91327a22e13aa58a327a57c9a9312642964983921c45c8d11317e25c1ec8714613c1fd832ee57c27c8b2ae4d4a50b62e22428b97629d25)
(br 83
(k 3 3 0x4ac889de16550d17)
(br 137
(k 8 33 0x22cb28a596b24c2b86308b1ec4897715717152c338448452ac8536a4c84cabe2d6379510855645553b0b76942dc9da662a255d2f0329262243390e13328e28c3d93b24d5d08b16e1a4b48a11221745508b13b264978ab27c2cc2248b1fc46a7a0930732b4854c42f222cdc89f2765742657116b276c384c8de06f195112a26553d11a4bcac8351564c57503095115a989692b252822ca528e114bb0fa14a4cc24cca8651549f93b10a5d44ea42156152428af33a274aca2e2aa868b28770c64cc438b2b724ec52cb488d2a69e82969fb3e21c999b91fc52c9f2be2ac9884caaa1562a69e9872aa52c50d172664ecc4981262b584f49316e4bc6709f2cc14a3399f2ec24c12e52c9da7e1146386f2ae49c9987f594af947093554c49211462ec529312b525)
(k 7 28 0x14f2ec119222554b4a76654908af2ec3f89910a4dc9f85fa5a8b88b92b2a2214b287d30e4d49e96b0ba334439793bc5b82ed210fed796b21a4b4499991322448893116eca8cd2ae194295a527a10a19a8b907222b28aaa561569aa662222ec4397928e1fc4e86516e2cca304c9554aca7aea13b4cc5b8bb43c0b287141c908a915e2345685193a9d9761ac9e8bf16e2643fa4a1661fc9f)))))
(br 93
(br 170
(k 5 14 0x1268988b9865aca39312b25349a88992f0c34f4a78454442ad2113511224c22a1a0aa878a88ad21c44ccd)
(br 97
(k 7 20 0x1685129a13a8b89da0e28c0309168989d0d6529de13a4385194b2225453508f08f4950310726a5943791125649486850a2e52c77a9e2a22945451343c0d622ca521a4d49686d08f28c439255144d489841c6949444cef0ba055494318a3284a290f2229e92d2664aca286545c3688b09a4d4a893d12e29c5195f29a18c438fe055494879172b2444498770c6184a293d0a3174458568ca48491)
(br 83
(k 5 21 0xa192f5244e8af2da194a7a2e51c56d032b2544a688f26a1acb290f19a28c9e945)
(br 67
(k 6 18 0x1c4a8a8e5142e8892924b48192b11753c9894a23c9793508b0ce23c3f88b87f11255c338a311e2446112e206aea0e08a9e90f)
(br 55
(k 7 32 0x29e4bca52d651ca6899a764b5211662a4578551421b451c9d256242898ad12223d1706b56453c3312f43c2883f8ba2264bd750770e4268105210aa5d4ab90f1222b4ac83909a27493119222468998ab54458c8997e052a668baca27628aad8ad11e244579651171474ec978ab0e61b44888f15a174c08af44c4683949425e77a6a3344953d)
(k 8 21 0x20e25e9989a8cd15a1174bca52d6444ab07b53c45c45cd351ca8822d172a22bc5084d1224f49aa5609da2e4acb995715e1ac888cd4bca395127a46814290a2e4cc8892b2a228c2fa0624a45c4e86520624a9d9650fe22c478af06e898a88cd2ca908bf1a644cab8450698721743487b4bc9892b27622e44951116528274a54d4165294a8a0e4f42894d17c234af07723c93022d170fe256498a325e2845594a226ba824c55a2eb2818c9d8a12ae5284d2864ac3297529a3348891a4d49e9de26222d0f07789092f45c9288ba9e1562f90321e0934847f113126b2845c930ce43c2752b2fc24c5592e0f6a894a28e4cc368ef10643ca311e12e2264586d21e1fc9a8732ca20c4789d1465093d0a224461))))))
(br 153
(br 146
(k 7 14 0x40c4e89d48428d074eca989ea7e20e8681bd3b13b27d1309d20e9789d94924241c24d1324e40c598c225ea7851c9d11352c4f8b324218c9a94f1fc4bca713b0a540c898b293b1424b469a8e276978410baaf84ac9316344c2795f13e49cab)
(br 73
(br 82
(k 7 18 0x3bc9782e8be5644790f22e40c3f8a708993a6184588528a698a29115945148929609d25c538c311e2241b83d0fe45c4593e26e2de58d470f361ccf8c31a654c1dc991162a6978319de0ca878979565188796612d2421c9352320a64492b2c643c1948b0de274a9)
(k 8 30 0xc34fcb58ab0aa3bd1309da26b7809d45c399031a63cca5aca27a44c44cef5bc2448d1942a8ab05d4fc244cd46440d3111327e8680c46b19a4b5110ef4d43cd2109712127c548b715634c4ea0e145650e61f44c93114254ca493b12e19c2f92d206444538d32422329593520e1163f8ab21a5185196f27e1fcab92d0e62748f09aa0e2e6899174bc2342e8d088929a4d4650aa4c46691125e28ac2861a2e8780ba4888b2a218c5584499a23c5516e12e7988b9a60fa518699322a55502e97713b28d0f13a2dc6994b30a51cb2840ca31fc3788b91e27a4341c88d2ae094a493125a54c5985d28a778265134bc0de45c9911616e7785f20623cac8b315a3189da4222e2085b86f0fe55c9788f24243c538ad1666683353f2421a64792f3cc43c979132a423c4fcbd9531e645d2f2ac85))
(k 8 28 0x5bca295d29e57ca689f117594a88c32aa4c45092d0a33bc2152126a2069e88ca5e25622ca78ab0de27c93855a4210a978b2942554445173cc33430d0316e8785ba7a29c4b8b32142a94929a4d49892d0fe4fc2324c94610a77896a2e0b745d210a341c40c41d211594648b93e02927c9a8b72b645c1697d29a4ac2a90d0cc41c969792e2544ac9372623bc288992ca2428bb2a16e46851a1e0d63cc2d93b13e9793a037a7a42842a7627a4f97d0c3654978a12624842aa261741591bd6a56521a206968992c2146a4896a622b69089390d2429a93a12d2a24c49a93a23c3389720e0b4a48f314655c888a134c242458771662a44b8a311752c2d8fe22e208888c613a44d2f1712c25152b0ba2aca5)))
(br 85
(k 2 1 0x9792b)
(br 91
(k 6 36 0x8714b27e5ecac96b49c4187b2b659c5996f1a62a4aeaca5d42d689aae2244652129e242a98265134dc509311254bc7788994b11618c598f32424c4932aa5149a84954b0b65acac94d25e5449092741ca492d22243d3d)
(br 135
(k 5 20 0x5ec4298617ec38731326188a554599b122244c2e8892f253c8c8552ba234a292f)
(br 168
(k 5 11 0x4dc7992f4452b28a53853a6254ca593b20e1328990d)
(br 173
(k 7 28 0x1954acef11688a7a4fc308b4a260941697d0ba4ec989272ea186445350c359440c899472428384c8a71fc2224c9120d453c8399515444c399531954bca79210c6226799ad2fa175250f31a622c98907234a289094a1e68b90d)
(br 188
(k 6 19 0x147484aca065347792f0b5a068890d09088196b25c3d90310366d132ce4dd2525a534ac9311131e640c1ec8388d29a1ca4e15e594ef4f452881a2e4349d)
(k 8 34 0x4f826a44c9f28653c699714eca9a4a24a2c26651351ca695914e4349d01bd1310749cb99354845f95528a4fcc596924a8184589627eb88b2a9628e358a58fe1742265a52529a554a292628ea49592622ca9680d224426987274a58613061ac49aca13f22c8506f1fc2a85d32a515194f48691130c44cef2ba14624a4ec5c5471134dc494bf08b24a498aca5a19a539311035144945513f444aa93509941d3d5ac13e2753d22444d2f0cd45c52813a9094727e5744494f25e9e84ed3d13b5ac30d2119a52c8985d49c23c4f88d10e44ca484e9262249f94f15e4591121a45c529e60c30f351cbd8c1a8a242528888e6116a785293e23266888a5e538b4a2626a83851d071264bcc695309d5c4be9452aa4b4c498113b5242064ea4213a308899e6174a78a52329290d08745d2b))))))))))))
(br 105
(br 121
(k 8 32 0x2dc958a553cb69712ee54cafa0630d0b17913a3353f2ae58cac8b10bf484b293315b48c5088514723657899a4a10b40c919494f42fc99a2229e0d653840d4f2c498a3215617e4997612b2aea39031422145594918616b494869832366b4c88ab29c6689b2b24bc52c5892315e555110a54845d81dc348a14344dc550c220c5d89113a26e429612561950b45c0852dcd594b2d64c4668a1085264518934dc4fc6b12e17c9586f1062ec4d91628a4fc9594f2de27ea888f25e27e9e9232b6a188c85895910b4bc888cd2968b95112556c9e93127e4dc4798a09a95710e8d8c321a634bc90b2ce4f4a194711626a909334c4a78350d2444274c511959453c851552c458ca7a4a23214e4d51b2224cc66a922661268d91126c53caf28a67851d1921a5549a9112ca29e9995723612623d3708f42c518a52464ad3b)
(br 93
(br 103
(k 7 18 0x49441c8ba8625c2ac9a89151441d1b09d1c45f8818c319a1bc9994523c4942c49d2cc4d50b0bf11e40c484cd5549a9de5542f8830b2234858b306a41c438690e223c5d10729e578a284b45541c1c4351664d813c9d1262cc65)
(br 50
(k 5 20 0x1269092d45cab949186778bf0c540c3d8350671ac2d94a344368910b22cc53877)
(k 8 26 0x8691a13b2564bc22855a661c4274c307b2951314e8b8689c614a4993503d96223450cab077434154a10a107b15444835174234930ab09d45caf1472461cc4589b0d224c5598a29c23429ca10c322c4485b12648ca58ab0c521c25d132950703d8ab05d5644cc9d31a8381a49d142a39110de24c9d91e14f1bc9e9350a3926588931363348989d166164368910ee8ba66276262498530b21b43b89d122308a78a29624648694b0d64c49e8cd22645845896a2e4f40d652886a7699877147514578f622e558d111729c0da2a9355541bc45c7f0a50de458ab0a51c4688a70d413c8f08b04b8c227488869294478a73142c4514910692425283893a13a228a709d23c4ad311214d4c33bc21aa28a785089322e594a492d25c21c5591e34507055554598a7262858978448a509d3bd171361b42c83b917244688a711623cbf)))
(br 149
(br 119
(k 7 26 0x444ab9530fe5a53d10a1fcb688926a9e99154455ce303351ca48bf25e52c56c9da422466692d12d5142c5190e34c41466287720e5144b88515e284ab92f44c41cd10b12aaa78899074cc25e98a36133465170c313225e4c4a722e344ab)
(k 8 34 0x2650b22215521d13206434a195302d62c95e18c9ea2624c9091921a5cc2650b09346c44d112929782586725e52862819a589ad55c4e96d2c25a48d94b2924b4498a751d1710322e54c9a92312658cb58b5a1650c5186730c21c8b95614e10e2fc978910b265cc496f3025a481a4a45d452c44e94d15727a618a3a5a2c24b50b3222064b551292186908495452a2484a494a1512922bcbe95329a48d455b44b54310b24666842cb111250cb3a6a18a2ae4b55115e3449a84ead2494c6a1a2c25145ad4d0bf30caf8cd1a2ada0e08189323642c8caa26343089a93a524528c54bd3110b29e27a4dc8194727e24c8c92d242434889352bc91a762ae1bc41ca8a5a5cc6694922220e4991b2be38c9894f10758d33))
(br 65
(br 177
(k 8 21 0x2224bca194928a464628888a118a2745787744c8b8628a10c52bc5f92d2c40a7485034d42643191918a50cb29352a64cc5382fd1345c67a4a19e2648591922e2dc5185b90344c628af21c1325f88b29444c2dd2f22e6388b98617e44d0d125125284495670cf1f48b9492a242cac94d092a8a27451981216524a894d1455652d28625e136b385506a8c9210bf27a266909861262745195110e23492a1a52d7914e45cce95929a5449991921a4f4b38c313650c4590b2c429c4594a838678872862cd3b)
(k 8 27 0x2148d9354bc8892d2644bc932a640c3d93b5542a844c9f8af0c2264b714e1f48193b28646492a2e12225e88885a2e4d44d99e0aa265070b71c61a87191124a24463897a2641c8b90e24a222b288b92632844492aaa2668b897a2619e83b1a19e46853c8b92244c3e883942236a89861252fc5791727414f4650723648430c42a2660444d1719a56428a858e329c05d41c4c9862144991e16541c71ada4c446825c46c990a21b48ba1625e25ce3096932458459465b849a0627e9d85b8c31264ec8b8a331c1ac8d95e1034845951914b4949991733d470cf10b29c5791331422e33cc52162dc9688b88998a50c96aaa0d42dc579032b64f48c8cf21a4cc8da4a0a10fa24c3688b08a2252541c4f429c5b89304a50d252224684fc97a4a4ec8b96d2b24e88b90b23644c8890313a5f881922588318bf22e17e588458e329c6298b1262424d498a1613a43858a7628ca5))
(br 72
(br 177
(k 8 21 0x8188b90b4447790d2320728b8d129c51867a0e0de2e9130e309b29c4981b21644c4b5171a227ad09321de21c8592f11733c2f89a4285191219e5f8b2a6a19e4e842c2e9461c4598a710a1de0ba4390b11133c359131652fc42d1726a4c86791a25a41c8c85f22e4bc668bf24244c33c9b0e32cc33c4e91a4c44d112328134cf13d29c558630fa144088391124d44e95e2462bc9a93b09a4448596216207226c4994911aa28610b11c6aa8650b14d43888510724240c9a91125e24c9899e162598a11352742c4ab0bf42c55)
(k 8 30 0xab0858b3174518cd1562b2be855a262fd5514e1714f4d08cd264342174390d433c2d0ca29ad6851042d2d0b34f48720e5245189eab25543588b97e3344cd110859554f4a6a2614b30d0d05190a1aaca21644c42d171173bcae9620bca2213b29e19cb113630c5088515640c2086b1546697d554b289e9322ca8c85121a41d9502e8ef2fa29c859591a253cca90a9884445f9591949789d93123267aea156468b88930ca4dcad87d28655c468af09938cd09590aa9198930233d07232224464b1292162aa85894710e2fcaa8992161943e8d122e30d131790d43bc8ca62083a16b885d4354509da423bc195310ef46c8693320e48d350a98af11eb88892aa2265f90d0ab0d444d192924848d98126a4ec2248191b33c485370b317e44d170e31030ba6783507244c9a98111226641c8193d26a594b10e35254f1034c5250a384c94641c8b93b15e33ca482d16223c3d8395944ed351651c433c932b24c49d))
(k 8 20 0xec2bc6b0ee8b85399e14e97889a9622e4bd1b13b48c30c13267ab625c5788726a4bc92845a9629e8d86191b0b68982d88729623d2315b19e3da0e2b65ac8d96e15744c6797e16e23c678a710746c9893b4ccb1246234b2885132544a29351114bc30d332924c49691919e13b4842983b2ae1aca287f25a33ca5a2e26a578838af2de18cab93322e539de19e16e2264bd1b264264a705d24c2dd230a756412633c992362fd4b05ba26284a314f19e19eb591624a246498cf0f60ec8d92112e4cc51a7608e15e8d86d0d61ec1a96b15522ca184994252c4ec22946588578cf314e3))))))
(br 119
(br 93
(br 103
(k 7 19 0x11723247c4b91b262444908478510c60ce3496a09f6a5350651524d8b31560aa2ac3d8591b40de2e89f16a1dc4789d95622c1547b2442765a9790554cc9e8908d25441284528a4355508d8aa0d4b113502d53b27a41c328ce9091b26253cb288f17e1ec9d05aa426188d93127a4843491713147c8d)
(br 97
(k 7 18 0x13a23c4aca11225649aa421fc8b94512d2763485b29a50c9a93d14253c9da6631d4b10728c51c4ad3d43c14a8c9214c445c96a1a14a5681ec3b87124c4787183ba625084795a276a2898a1a2768883387b4ac41c8b88f26c4447f09d11648a260930aa3086d1634d4a891908a274b1)
(k 8 28 0x1112fc51d33514909771362bc398b329e1948c92d45c2282446534434535086a6658c45c9983d8c65cc518a71a24d45258327c96a5e27a22ea293117e4d46886124c43453d1726a44496a8611645cb11330c525a8b95115e3455312f28a14a8c83198a484a98b138c21a979190a2344aa9352628d89088b0448522e8a908b274ae857458d1725e90850a960caac8690974c4b29452944cc8f0653449a84f1629d82a9130ca50c95921236464988d4a6a5542c43508a1c45699a11308f9a29a8a527c4d4b10b11ec2689d2342fc528d11422b4308890a528c6696a03593a28c2e92d13b5945893e57427d4509d2d422ca12a618a2769995b45c539350c21144d43299a2626884d4b11a246a9a0f60af2926291b45c9693109a0de4786d2aa1a44c4a10d1514488a716228c2945397e1135544493b2b49a823cc52d44648d2ac43c7191313b22cc7)))
(br 135
(k 8 26 0x2889d8b12cc3d93510a19a438b50651f40e22355d166244ad93d16e1ec5395e19a1665a95b27a184378b70fc29c58a9e1462d49909913b44cc713b2264d4a793329423e9893d11a534a48a715e27c588638b74442cd330a22648c93522c24651a5618a8b84cc4c8b518e6693611b4d4aa9452ae2348b93b3445f85889e8d22ae5cca49190514cc930fe2761a89d93551c514a712b554154a103fa6a8882e8451324289989316252888a5652c5186b24e2dc0b5232743e84ead65f42629e95f27612c1e9270e22289193b51c10716e23d3d0ca1ac69166458b98854cc10c3e8ba27652899971284525451622768698a276284b38850fe26262899a9255c51d1126a2fcb51432665251709931cc3)
(br 149
(k 8 34 0xc52762b44e88d29651c8b246194428a5132458de519692e254c399492764c49a89327e5545595f24624651d5128a24e24e51a0e0e6111314a89464c4a29351624b54b09fa264d4aa9452624b4589431fc1fc89aae2aa29c9130c2a2146a38ad1228893110e6c4a4889963262c3888b2a4bc56d0714a2644493517e5a89f81da8ea7861a3216a68862a361a213e5794925a49c909550b5314a79351470ab3144ca2229e5088894e4bc226939532424ecaf8a72d655c49d1930c24c9d89725a524b58ab4fc5149691127e9189b8a746c30c8d86198a2d4b58d150ce30a594311267cc89231322949798312e29c8d96f25a888ab2328b8578ab2464ec8891747c4f49b0ab89f0ee6195128a24ca492d2a616a8c8619a226c9a91712e47c8da662464bc9d94727a1628994f22e4cccd)
(br 79
(k 8 31 0x22c2e98614b31487096244274b325e4ec9e9130fa54496933071464c31222dc5087711324c978d6266296629491662649690725e5182cc9d1ec548970b31231f44595e09330cd105998a18a5791947c2a25991928a4d4b288b0d24f4a588d2662dc368ad1326689d86893328c8911f2ca4f4368ad1322349a8d12ac224918a526616c4b8ab15a53caa8a113a264489352c44cc6194e14e2c49b133021d3b30d2733c1864ec4d97f28e5543d8ab1dc33c629131fc45833963116348a10c524c28d111331424b853d2128a48c3f8892924dc275191364f4469111162444c92d2bc445350c3294e312d0e34f4bf)
(br 86
(k 7 27 0x1430ee1fc12d59d27444c315e2dc448932a231c872b24ec4996314a2ac2a831d1111a4284ed3d44c57a464dc28d2f12f34406538d112265f8226c290a9087192155430d1911323c5a9170c714a484a492d22e8f8899172aa50c2752125a6543f91f11229c468a525e9985f8a546c264cd08b9222745196519a464b1)
(br 72
(k 8 22 0x13b275271261268393108543452d1724255406f24c42a6652c4383524e8982e9626191f4651144c989570aa116939212aa4bc2151f12732a838b892e28ce31950612ca1bc539ad156654c28988722248516249d1b15e24e44c194e305d2c45597e132276899592625d4be91b32a0d41c82d0aa2aca29a20cf5148d098a366687188b10e444578bf071aaa5649394723230c4599e15533c9893b292694c295d11699830b2a232b289094e0870e45f93a156868618a2224b513b186564919334d421438c9913124ca293509899e4d84295610749d3d02651b09321ccf27a59818c4988733c9f9471122845d0a748c4bc9ea3e0de16630ccf0731ac45a6644c29c30c169132365142e91f1c6224651564d4a304c90a4d4a28a316a2ac899a212138c9a8b32342924851b22666819ccf05530c4981513249c5f8a32c40d6428b12bd63)
(k 8 26 0x9ea7699851a9658c4f4ab93b49ca294926a4b40951909d2c4c311226a68851a3e246668a9113162578a78850c3a4e52c528b72be6295d26a4dc8fa224bc27656ca5a2653c6198e1464fc998c519a4bc498af29c266618a1946334a5a0e1350fe2c4c32fc49c4bc98a2631411624c9d292514b593126a6193316a0fa8c868a3e1168384594b2c422661a762a448c9d95e7184c51f02c90d30d2720e09d2ca2c44789949c8695526a47c97a861fc2c53333c49c4ed3314e5145496b23e33c438b119a2bd17)))))))
(br 121
(br 103
(br 136
(k 7 18 0x46c6290f4dcac887853d3d55cae8a4a3650d1f17604ca6e8da960b547cbf13729253c419770fa30c4d94d2769f8b295b13a46c6194b14f5445fa6a40d4d15e30c4f8b313611653ce327e19a25d370c31acb58a71322ea52d3549c46c9b88d93d47ca58a713a9985a937093ac24f5352ba174b6861aea9084389917e2d4a894d11f4d46194b1374855502bc7d314b1)
(br 140
(k 8 23 0x26e2d29e98726e5bca3a766accc837916116a484395e2dd2715d5444eca3a360b349c49d3b2c424cbf053d3d59456449d654ec5f89dad627ada9952b646c5885547c11b494a8962998a19530ee23cbe95b12655c8f95d29a24aa39594842e65a97b2ce0cea48bda3e26cbb9331472ae26d4f0b52bc8d8a3a4e1dcbea5e1270c65793320643c1dd1b08a2cc47c8d94b22c208a590f0671129797d2d649421c9d0de4ccb395215246c6b14b2a25244493321e0f4359031b42a5450892c4c5029c872ba5acc50c21945d8970e22644689127a4cc908bf1b554531)
(br 134
(k 7 15 0x26219a9a94f11b49461a922d49a9252ce4fd3b0cd23e51ca79872e2a888d897a62a682ed4f26229ea690f186cc892897aae25ea794e2620fa8fada09a5449d91f2d44d8710ee4e98d2ca16a5944e90a31498ab22924bc9893b4cc4949d9622662ed45)
(br 135
(k 7 22 0xd120c29c6b2ce28e59d270ba5bc2751f0822249998a4d4ba9a929a184209270a6514a1985166224b099a2c42b2aa93518a14ca292f0d12ba59ccd8b126642d43097122538af1351a24cc9b9162866184e84ea065988f97652d3d0939514f42cd4915e4d825e629454c44bc8556c13d1953113a5145d825d351122dc349453444d832a9230cbf04ca3e5a84d4bf25e5dcb696312213a5d898a922bcad88518a4cc4cccd18654c458b316a2c51b)
(br 133
(k 8 23 0x4ec8192e244c389ea8aac87d2969389ea6628a588a92a224e4f44b8e32be4dc66a6256caa825c8727a2dcb59335245f89e91b1c6264258bf2b65549d97d26e978b51352761bc7717610a9084b9592a24bca487d1522d45645a897b0e2b2669211032fc9d95b4d42748512726abe897a36081ab246cc09b519a4bc5495509d544a493d4d425c854c40d232949097214909351a25b8438970de234588a91665d85393d3151f12114e0ae16a4b8a70d2ac890a5e59c7196f2965446194d2624eca493728a4cd43)
(k 8 30 0x2fd352f62ec25c931164843d88728e2c42ed2f16649cc2889186344b082153118ab3813a9896747c978b32be5bc619651629294b1271c61269b9211862fc494322126a593a54c60481aa20aaae85d17623421caf137334a49c50af08aaa84e9222a5351552144bcc54c51b11f4cc23698ada46c7b20c4f86f16e49cb5a3e2363989889f5246189a9761042ba81a4a2369f9331032c42dc8b12559c5989a89f1621eccd15326c71937296a78a48b2973564b69272a252c98a8629e1269792715e2245a93f28e2c4b292153448448537137334989732a2236a793f15d31a224589712ca4888fada29eab94d11f26e27c719255242cc8fa4e27e979592ce50cada7613509a84e24d6b0725d41945d1356545ac5502753caa84b0f6162bd93308b3451f15966c5f89a9761329784598a56c9d9252969e945))))))
(br 95
(br 143
(br 137
(k 6 16 0x23625d3f13f2365a5471474f48591110b4dc4fd0d3569e94309a2d44489113a1749b9574bc16f4bc9baba4fc8d94a1574fd590ab23628c5d87b25e4dd511372362ec6893d2aa9890f)
(br 88
(k 4 7 0x24a4fcaa8972225449e921)
(br 102
(k 6 20 0x12e3e89f0ce20c4384ca165a87109f4449893d0da2ac4484386a2b45b80e4931172243093d0e22a8224bb53c1f465)
(k 8 30 0x9884992e4fc27c9d09d13d09927495ad661c3d90b10e4fd514c442c879a21461a8a53529a8ae9521321ec9110359421c5685d0e25ac4988f27a114b29761a22a84fd6545c21e0ba8184ba169a97909faf29084fa22165135192d45749890d0b55d49e92b132bb8b28b5a6228cb709d09714a4dc2e8b71760f443aa25e4c6a360a493e595592a24f45d8b715a265550ae94a27caf91b0e640ca98a885d93a1bcba9495645651913f2d45250d22227eb2885a564f56d0988b22ec9593d132578a992f15e51c4fa4a22443c988610bb29c8b9252ba56c3e821cbb26a56c9e8b514e8189887d14e8584e94722e4789289f22e9f85295a1762d49295d27a4fc2a96b256488488528872865d8f613e21c6f09a95b2ea5949293a4c8e305d9472ca2a4a524a8d84c48894928e8d96e045224af53c152b189297638cb291714e224ab))))
(k 8 25 0x12b2161cc4ac8689928a4c4ab95d1a25cc9aa7e59427e9a90b2a62d4a39652c6444688891520e6538cd46c42d4f0a528a5885aca997d2e25dc5a9652be50d0b137444339632ae5648c92140c27e4990329e594a489aa224653d15d29e2265a95e21aa3a7e5945cd5d38a0fcc097724252c9894f14e28caf9430e626e9a919206928bb0af08c94e53c24ce3294a4898aaa2629a8a494f2264ad0b1192c49e89f849ae69283e9352ee5bcac8b124a4f490a060c62ec9f89b26e25c8587314652cac8d114e4d4a49035145242ae5894516a24a5390b292a3a1a978c09432ca25cac94d2425cc8891b0af4ac51c4baae4fc9b85253f176858ada068b85393d1325ac5150d2b650c6684f53528a5ac5b8bca16988c329e0d41769794a1762751305daae4dc9e86d1520d458a3212644cb50a71625788589e94e2d45d94f1a230cb5a0626a8888891b45d0f))
(br 97
(k 8 26 0x8581192dc5093a898b394e29a4651113e1dca485392222ea1a4e29e45c4f51129217462a660a749c989352668d93b053a9e8184590b22e2448d93b2cca895744c315192a65645390b09d40c8b898a3614286955266174589452922162c4910a71671ad3514b10e5549a8974450f02850f15940c2d92526a4443b93b59c4f94624a42c9996a22e276899031134f44c45b26a29e889211434943b9760de1dc9f911286524359190f62aca585b8888de5fc4b90e4ec5a88b38c23d5b09f206524a5913146514c388b23638cad9472765445893f16a53d2b)
(br 104
(k 8 26 0x29c5d8892ca2744991706a2d49288bab622e999472749d2ec498450aa2241e95b11a2625592522613427c4489311a5393d0a7976aa91747c4c49a9712aa224a983d2b68f89b2865d88f9322ae4984ea6e49c4591b16c47c879172149f84647716a42ca288529616c8d89338c27a224bb21e4dc4289924e34833844d1f08549c4386728c4189f29e23c46d3f0aa28a468929121469a899a1a0de8585655523252cba86528a4d43495711a1748987743c4cc5191609e90a4cc4691b42c868551120e4b686528a6688591b262464ad09745cb708684f87112e1f44786726646c4495d29e9a92547ca290f24e2144ca5e17653cac94721e175030bb13206510c2b2a893a1149885d8aa44c9ea3e23e9785aaaa2a2a284f9164948d94727e2153b)
(br 98
(br 91
(k 7 19 0x2bc5088514657460c34a6624e2bc4504f2662985791606f28c458ca19a19a8b9590c2574988a35b423692893a2e0291946b0de23c2d88a4348d9512624948b15e0c25189e91322287827e9e8251469b90f07245ca791f4cc9d04595e18413d252c45642e8610d24c4929451420caa496d1065289986f15eab835845a1e28c8f9510ce09328d1b1590b48b8a528a2c4a7)
(k 8 23 0x4ec8722e494ab94507192697859a1e57866a56166a194b04995e51892ace4cd5d256524508892222665245753b1128f88f90e5148688fa4a11938c5312f45c2ec8b27c1c61f49293e1668b94a14a27ca705393e2668795d4f44ac3988b21e2ce5d9330ee2944d85da2e1665385791714e4cc3e88510652d2f236a787193329a5149e8a111e18438d2522e22c8796214e28c5892522e24a5248b8a72bc9989995693847ca192649423e46c9324e284a791138c53a8e0a6a261269295e9f813e8f8fa18443c930822c42d45d27a2566683e8e22a41748513338c978599364fd37))
(k 7 20 0x2168b88f27a53c3087742ca69492464844486511351442c8892745c47c47c854cc24c8f11109924c9b0932cc266aba6a23eae89991b26aa796e12f2aa43c9f14545c558ad0c25d84dc5523e5443094f21a264c2965256244469750ab9335144494d2ea594888914f4b10bb2865349a94f0d24fca392f24e1844c88921e21e27c998691324fc97927242184448ab42cb5))))))
(br 113
(br 103
(br 79
(k 8 22 0x24c31d3b27a30c9a9472925543589727e53c96853a222bc2d49995525e122909352220ba6289093522d1f062a3e58d3123e24c96a764d43f92118626c4593f12e2acbc8b32aa1ac98a4a2165f898847d314d44c53b2b229c4593f13f4640fa9aa8e0f61ac9f8ab0d2594a493127a4ec298995541f43593f15647c4598a0bf53d0b0aaa7a3151113b18a22c9f8caa6242c9a9192ca5aa0602ca6a8195911215657848aaa2aa2e8a71320aa4b90b13329e629620fa0ba9d89b15622c16283a32162ca883aca534aa97d26a4c545)
(br 65
(k 8 24 0x81a9e8f8a715626cad94d1032bc0fa818ab1a256ca5a6a5243f83791614747d0709b4cc24c8396a2c69f88f88faca4b51912130c2bc5593313a29c274559471a229c3da5e46440d3b25a9883b91112e23eab8b720e858858485030aa8f90725e20ec2883aea10a9891908187241cb52444cd4505d26621436a9092d2ca8391931a0ba21c4d86f3142142e87b42c47d110972dca2a4e15e52c458ab2fe5c44d95b18620e9d93307d49c4b86f13b20e5546187f083a76b889714e49c4ec6f11648893a7e5145b8a5a8e46525)
(br 72
(k 8 27 0x28e4844c4a489da4a8d92d16210ebe95921611b1264c4818aa5f8c327e4cca796713f4bc3795911242c9096a20619c4ed1b262caaaa07d494490b8a36468989594f447c2d52127a838ac90b23693892a8a25e484ac85110e2345893d26249ca2a320ce13a928ca0de30c3ea2209e8ca2e86f1565545887b09d2d56516528e206928e21074f428eb2a3229a98883a8a2e28588daaa232888b12645e45245ac9794724aaa9a52ce2f2ac90728a49c5d14f2b2514439316542b24c5215f446c4dc2eaaa88829c392163448d04d5944948192f08d49c889650ba3453d1490b54c43e86f2ce4b448559061694888aaa7a1264b4a7861262ca8889125951f021a7a236598770fa19c4f4af26485)
(k 7 21 0x29e14f31d3b16a30ca284b91916a988a7a6620e9285394b49c3782a4b512e53c4586f29258c4c8908b530c53847d252aa1f46294b2c42426295e4bd1b53c3d8b710e574d186b27a29cab94b18618cb393f0ee5649796b262514bf))))
(br 99
(br 79
(k 8 23 0x4ec818535472160f69d95f4c4b282dd4748c508234aaa269e94913718a888539194b41525745098a9089d82bd2144d4f1234d444c9094d26a524859122062bd2542c9895511a4d4578a50d2144af89929a514a893d13d24a28c4486f0c527a494379511ac5ccbb17e42d1312d48ca485793b4642944ca2297857d31242494438a8a762ec688294b542c5448b15159422d3d10b116284188af25e1fcaa91914b494991511324ec4ed314d40e4688894b422c89a228f89e85931a59492891af21324945aa3e2f22968fa06306578b294227a4d90b1230594951324225e564a694527a6288b11925a2b44c96514a2d49aaa2838a592313d44c5c5212a229e44cc508b35e928898c1a7622c449074642bcad1370d624a4d835a1609b53521089a9a4588997e55d7f06b2ca2249e92d26a2fc92aaa29d3f)
(k 8 28 0xad8aba961ec9092d051132838b1a765649a84d4994445388398618c459230c30af0a59322d96b2c63392111a28c5489196e25c0d238a9da264bc8c8b515253c578971a28f847d3b2b63d88f9195ec28c548a10fa2d4379372864ec4b87b2f64446b04c8ce28c8b14ea381ec8327656c4d87f15e8190b14a9e9432c6564819270d64fc9793115e14a3d92d2920da4f4b711223422c850aa28e1ac9883da069282649290e14a37a76039494448a216e15481aaa2465a885888a26618228c3484ad05aa3e232919670b541c9e8a317e4841c48f8a911a14c838a344ca68512ec2ec2d44ca3e4c42ed2515127a4693727e1762349b93f29a4d44b95311652c9e92341c17e4ca1630caa8818b22dd5f))
(br 95
(br 143
(k 8 36 0xa38bb0f69e86926a63565256524ca87f23248496857a5e1325f48d95d15e2a4af8bb292988b2b4a14640c4b87b0ee174992926c4c397905a0f44895d0721fc5d8a91943186115a6557515f1545881a8af1462a42647d15a12258aaa1322562b4c38552ba988b124c28ca796e2ba26a318ad152524308bb29429e4c8a391925a57c194ad59448a4e07f4fc518bb152544968a55c411649cafa622445689f16e224b291121644cab0bc9472962a69f96544c9b94312f53c4c54910349c21c34a362264bc818ab5c440c559274d451ca593127d250a529e22c318932a619c2a852a8e1165d8451222c42a55507d2ac5bab204f92e4d49783e93a1fc4489157c338ad1261032361b867226226a389895e236929691474643793226a93849ae2484b5)
(k 8 34 0x46c1dd2f16e25d3126e5c4589812da50ca382747713e51d132b24f4a28a9156ab88b146444b288da9e26e9689892d1622ac9aa4e16a4d54904193728613cb88ad46c4f9112944dc9393548446c538489860ca4e8a509f1dc4c94f093a6e46d110a72a4594aa93528c2645182d93a978b994924e5aa160ee5d89a84ca262265a8ab2bc2a61fc438b71562ecb591155c1dca514e22c6193d0c349c1a92d1672bca49650d650d1904189115a57c9589f14622c5d89889fb1e578aba965aca7a260d41f5812ca4649e9490d650c1a52d1274d49ba4a262464a793525a5ac8882d56b42c4d51b2422164aca793549c4d489a4a2d661c9b9692e2484b995f0aa574888af25a2c43592517616a49513121222494ab135222ac88992b5144d485a4e0b54d4529672d62a4939492be2c4555112424b51b4bd03))
(br 82
(k 5 24 0x694648588724a4f94928a1764589d90646c8892b0872cc9f84f98621413e6296e2ac9a89924e4b4538ad)
(br 104
(k 8 25 0x276a89252ca50c4994f27e24aa393710a644bc9432ceb2a3e5842bcb191b1769a857aaa10e49a6ab394b41c9f86b2ae4ac819792aa42c4296d236a488c9432aa4ac92a8a29e5149a8ad25640c9295510a46c85a5a0a326a9d9661794bca70af28e48c8f84ca6a41ca58ad25a5e446a4e26e41c5d8af1562d4a28072b28552751922663416a4d4395445686911f23444c9703949c268450ab29c42ab229644ca885a95e494aa8264af13a81897a361853109d89f29622c44d2b04525c4d932232598831761543d809947c93a4a5795a2ac215550da2348589394e4d53d03388544c9187f0a393221c838ab2bc5351b10724a448419074d427d0b0af554b70b393327e9689f24a4d4aa87f25646ca586b09142cc3)
(br 70
(k 0 0 0x0)
(br 76
(k 4 7 0x9f25c9388b10e2d44887f)
(br 72
(k 5 19 0x21c5d0de1dc899330838724b90a2ec4585513e0b4aa8b50ca0b6134512961ac5887f)
(br 86
(k 4 9 0x1648541c3585f0871fc3888b13e2d416cbb)
(br 170
(k 6 20 0x92a364ec5b9591428f85ba9e16e99898a9a52453c99a8a28e9e84f9161532dc9708b2564bd1104f95728e24c92a3e4dca993b23644442a0608b16a11430a3e5d83e93723622d0b186628a7)
(br 149
(k 6 21 0x10e5a8af2c65a4b898510e4452f26649c6188f962484b0853caf216a6861a7a4b4a2897a6e07d11227442a2692935)
(br 85
(k 5 16 0x13e518670fe30c2787b04598a27c871071252bc49aae15e9f86196a4d419c3d8a91621a49716e214938a7)
(k 8 24 0x29616e25c2dc871113069d88929e444af16e1fc81840c9e94f0aa1a51f14255c7b0b748c48c3b8870f62983e93b16aa590b27c10e4f91616e4d8a69866283142bca32dc4e88b0fe0b547c47caf29e22c9f09d93eab82d44593e25c968a94fc8303e93124a48c5786329a26c4398a5981212245088b47ca691b314bb07d17114b51d2507d57428c772365344287f09f25c438b718622c9302d15909f1472ec972d69d89b11642c9180ec4ec671764b8a78bb0c63d8410a12c4a4963136618ae8c324c12e618a925e2243e8930de1f82782e93e1425d86f0ee2c48309d12626c548b527e4b49a8831162885d85d1fc13e4e82f98a12c2e84e8fa1bc4195d0ee13e5090323e4bc3f8a912628c8704393a2d44d83f2144f4458ab92306e2d42299913622c378a309e4bca9a4a214af09d15e2a4428872dd070bb24e25ca7)))))))))))))
(br 103
(br 129
(br 135
(k 8 23 0x930bf52c3b9670a1a7a49c5f98b2a24184bd3142c42c9393d186a2883a76162ad8839164c4bf24e51cbd8890ba1ecb3862d352a63453d09910e24c3d94715d4f4b38b12664188599a5b4ad94b47c4c4bd8892ce154264bf28a27aa595b27630d5508b1314d461976035564cd98b2ce2ec4d5432b652442842afa24ca5971276514b314323e62822caca3e584a18bf26a2ba9789893a314449071864ec9996a0b35144e8871064fc5157526247c334439592d4564bf464515170979594f511)
(br 93
(k 8 20 0x2d52129e1049ea421ac22cb11a28f8aaa6216a8c85a9661164685a84b11a2c4a492d2ca8b866d195144d44d51f49447c1142f8890ca908cd24c26a4e8550772fc358932621626686911a232a285a94f4948f13509d2fc4385106d51435821d35234114550a95546689a922388194930da152a38a391a3345f8b2ab229e2c45495d0da22446851c27014274390b224c47d331869a89e855554670a2a2e25a23c5f89713e2864988b9665f425cb11221845ad1b262928579a2236618838b295220cb51742aa58cb28b34f511)
(br 79
(k 8 25 0x13f22e42c42d271212d62669a84ba162fc4653f25e49c49c4c56b58c4bd7d12545d4f08b24d635fc8b29e42cb288f0ba66c9989aa5e32a0723342ea6a564be96527aaa892a2e0fa4bcc516b0dc06a9a94e2aa4f4489250e245c579663161ac9291924c4c8b584b8ba2c65993314e22c3d8ca11a0fa2e82fd2f2668bb1a2aa4849e88d2cab884d4990f65e46284ea425aa3e24e08316a2651f22e08c7b0d3a3e4595f16b0ca45d9b0ee1175ec5311f5fc14d3b1862c6a5a8e08f916b286698a30c908b511a232be9270bf49423c930a588920c4c93b18648430d8b1746753541c4f4be935147484bc9612da2ac358abae658c85862a7e554a491725e49d11)
(br 72
(k 8 27 0x2ba144525352326348892d111232b28671654945d08229c459432924b4928ab1264d453d6506710e24cbf1a224a449115544953d17129e1565f90714e6181745515e4d5450d11662a43b88b15623c3689d092bf82a5651120b45f8598ba3282e8b31c429cc69452342bc4985489095e25c308ba23c9e84998629c054ab13f23430d11214514a38a288883390a51457ae249d3d2aa2fc5a83699a27a988598222babe8a389324e4bc9893a2629a93224a20e2d6928aa2648896208524c1689d08506b3021261591111f335652aa4c9210c64c424d7d1250d4214ab14f1122a84291a16527a33911242154d08894d44d490959112154889651c4154b1092a2ea284e9352221329296a27a23653c3b9470e451c9321623e8b8a389612630d072223d85984191f2b64846890b0f65bd3d0b346c5a85509341c2cc4f483236578aa868a7a2d4264c30c62a4b2b1a184448369621062c4bf17563)
(k 8 32 0x224224a19262bc3344993530e1164b88d072538358b130c988b28af09653c6688927623c5888e15e25c1d86d26618ca787d11a1ec588a911e2e8908af0a218c2fa8e1c85d2223344487109609895e8f9260fa5881cca726412e4c89387329c5a93f50c4b45790e13229c5acaf162cd847d7b14e56c9d15b1af2bd070af1125148394313a264a7afe0d6c5851c3d926a589e97127e4bc998b115e45c92a7615e4585388742c59c5395614e2c44e89331652c41c5a8a72644590b1564784b84496a5f88f83916a14e5791724a23e41c1f4991564985591720e2585391608d0e52708d13229cb108396b1ec2588388724c4593a14e8584d44b1260d43e8630aa564274710725f850c930d11ec5f8ba25e554358af18e88ac641821d1f11e0f64689916209e4e90b222464b3)))))
(br 133
(br 135
(k 6 18 0x9e8b58d152447d3514b08b2fcb093d286988938a69e8992aa534a496b12e4fcb1aae2968d89899a2224d84384f9a226c4ca762929985b9312aa2fcab93526e97899a8a45c55cc3)
(k 8 21 0x22c4cc9399a23c6183988b9324e92d08b52c2ad570b51fc51447c3dac626aaa82a8ee2624c830c991940de8d90a17430c22c7724e8889a9552ca5148b88dae21162a91126c2aa2aca2a7a4d4174b54cc30c3b9071fc26c4ed1b27a26299a6e488a28429224d84da421628687b2a24c426d1b15647c54aaa2744592725c63883822d2d1a490849d4f444186b188b4ec53d5512e12e41c9a92f0b649cbf1334dc0e631c8b08b20c4c85d12e8f86187f12e3b93e0fe13c8b95927a4b555116194a292212ca884f99a27446c9e90d5c429e9990631c9396619a17447d3512d1634cc2451f4bc4cd070355941dc4d51f25a3284898621a8b81045f84e8b22a432a3e1fc3b85489722450c532d423eaa85d2622a4468d2135435452ec49c58c55a3e45c869072e22ccb7))
(br 147
(k 6 17 0xba1bcbe842ade53a7a2fc215472226195b0c547c445351430fc58c619451162d842aae8792d27e46c558af)
(br 151
(k 6 24 0x143544ae96723e7144d92d2d623e929212de2146295511f4f450d1129e55c9ba764d4a384eca299929a51c28e92a5a544525351355645a88f99a464aa91b2ec25a5da2e2dc4b91124255c53a6609b46d31)
(k 8 35 0x11b1862143788b28a0ccb388f0a8a7625a8d95926a14ca990e29c4c84395f07730cb102d9764d899836a765643e8650aa2145a8690825c42e94516e2645382c4c310a4d9061363f847c83126564319730de54caf0c331c9b845c51d252364d4bb242214638b7132a58a197e13526c5889910a66826ccd2aa57ca18a912e21c4e8a74c4b896b21a26e889072a647cba9511162c24644e89b2a24cd3b28e60d1b08d8a5a3e56c838530e245d3b2662344d90d2ecb385489d9769e824d312366189e91f2c42bc2993126e6745886b2ce52c3fa6a18616299a8a1161354c48c9865fa1e0b10c321c5790f2e616a6691710624c2ec96a42839110d62fc539370911862bc4695726a59c4e9664f8a289a99a4b43e86f16a314428b72a624c5f85d986484ab)))))
(br 129
(br 87
(k 5 16 0x1132251f0962a45088f0fe0ec5989b10a2344393d15a15a5395b)
(br 97
(br 131
(k 8 24 0x5852125a4d4a893d25cac86513213e488ad13d214484b50a10c527ca30a513244c5185f10ab384f825a5193e4fd332de3e859c5a93511c4989b21c4944f895a42276518279762842ec87023aca564628a510ab3843a7e26c9d0c510f10e4fc4c94213621d6715a1f4b12b61232ec568990bb1744b93513d15d28c90a8e17648451922176558898938a287831899135244559251762b4b109e9471422149d13e1745a90e4783e88796211e438ad13227a42831946538528508994f4c713d24a4ac8b87d26a29cbf)
(k 8 27 0x1351351225f95922248c559532be51429ec1a8e2c49da4e28a51c5293313e24ca888b16a8c8972e25541325689f126638bb0c744c9284653328a21c9396323648c9694914e162ad9252162fd1709f216598053b06584a49b94c42e9572428588734e4442ad3328e57d2727648c5da5605d92144c2c96d2b629d172aa51444d25162544a48a32624f49598a55d352fa5145a97714a29e588a30a75ac2ec85ab228ab889d98a54c4f54712326a9982953159c4c4ba8b52fa294589712a6898b398e12b2745385111e294ac9712fc132a79470aa59c21cb51755145145114a4cc9d9132a6315270c1a6a12e4cca78b32c642c63a7654d5513b14721d490899354f48589a9232ccb193f2a231ca48a52aa26a95abe0874ac4584b96252c519271272fc6388f2b24cca3a220a507e4785f1272cc4ed3113613b3152b14521c28ca712b59c2ecc717e2d51914545d0f))
(k 8 29 0x338918850c48987f14a18c9aaa244410853c7b19c20c51c6712c48c4316609320c8726405b20c9954c3589b04c94e0e42595a0654874949894747ca895b14e14ec197621e24a3387f15a2885d8aa06729447d6326e4f46692728aaf8af98a15a51c87a760a3a3e4bc8985f0fa2644287326e23c3f8a712e528ad2964ec0fe3398a5542c8b1a1e15b2ec9b11f20d1702a84b2d45188f16629c9b95115a1646892d22e858264a709616429c830aa1123587f11f24c2684ca164684f52528e44c8f94b21626e42c44c9287b29e8f94745c14c53d2557c0f64996a23e494539072262d43d8fa14a2249295f15a284468715d42b43eaa20371368b90e12f314449311174942988d26a4f45383daca21c2d89b171544831071069d8368968fe19c9912d0673142990b28c9f)))
(k 8 32 0x27a628d124a9d96f2be49c9b92f2b6524a192d28c9a84f17e4844189b0879465394d22e234c697f15a1fc28c28ca795124630c30c9f27a55c41a761444589d99a13b3348d1515342954322e2fc14a91a425d9530a504faca62892a7622c8793d09f1bc1dc8d08b30c418ad2422651305198a43c3f8ad2dc34461893027ca50a54bd6311e50c9ba2e14abf886a76134294612a221a545711451142ecc50a116429c61a7a2a25a885091986568bf8c34d44dc9093d0c556427d7d08a4d442a9a17f4d49e88b14a2b48d0a91a2214a887f27a1843793511630cb701549f2ae3342c8a3152115450ca4d4510b526a28c4990d2650b))))))))
(br 152
(br 133
(br 103
(br 97
(k 8 35 0x5190f0f3236338a31aa4e95d2a2514668c713e264a712757c28d4b1672ac40cb526662c3cc6c94518e3145a95f56c3648314f28a264ae95126652caf88b0fe434ad91e14f29a93879ace50449d6b2be4cca28cd2b63545a99b31a31cb30f338c53d7f10f50c3b93b1271e63653f09d1354ec5a8d910f28a5f93d081335290d132c26ab19274844fc56cb58a746c878c7146aa85646a95524246cbf9331964ecaf94318e5ad631275152d04ea9e484bb)
(br 102
(k 8 32 0x5a92f0fe2ecad86128624410a1765057d2049988b1351c43d8751564a8439460a0a06799631564cd270811764b84298e17347d370a79664dd610aa92a6c8364951e42ac519323b92726e1f44b86310e2524f8d92da0e43d8f31a65cc5d8b31561543286e5352542548694f1761f44385d16a2ac610715642544d4518ea2cc5a86524440c518b55f427c488f20e26297e1761dc558c71663142ec598770ba4886290a4d81465a87730e4bc3f8970f634c5d9062143c8c52824dc214f326626c8796e0ee1661f51f28216c998990b73642ecc70b350c27d37095194878852340ce9384cac65d48198121a55487a8a0ea0e46388d11b43c5984188a1944294518a2d4a7)
(br 77
(k 7 21 0x6f4ecbb19620c4f89106f48432c59ca92b236c9aa1e09532cbf0bb3442b2524772cc2143089d1a25b8868a2a6e9686a935252314644a79351524ea4e13e28c254b32644aa6a5f94d24e5142689f0fa554ca932344434850aa26a1945498d12a2449d11a32c5d8938ea6c8b19272fe102978b72ac2a4968879b23443a8d5176524c7)
(br 98
(k 2 1 0x5a94f)
(br 99
(k 1 0 0xd1)
(br 162
(k 4 7 0x206b09b2939492a2434b18bb)
(br 72
(br 90
(k 7 16 0x11e818478ea17e4e89f1554fc4ed630bf236d085fa1e29cc083551b52452471a6e206634da9a51aa23d27075292484269755e436caa93524243cd093f32c13a3b88f14e3426584c91613a328c697e03e21c5d9660a78c2aa93f2d64d4c59a540c07c939c6276275b504a9211bc4faf2099634bc95d1351f)
(k 8 28 0xd12361a214e3a89507b504072939032365584f9b20362ac6109f0ea458b18659a23784e8a736c116518870d225c3646f17422c4d5031a61fc3d897236a7828cd91aa1a227c6505940c3489a8ee36c1752d26443c4a9525f8993641c9a514e1b26897d0f61322e83f0ee2ac469330fa5e49099512127447c9f09f21e2a89bb3632c9684eb1a5989788d9b24ec6a92d0ab1d49a9965f428c5d0ae1ec4b8d50c654c9b8870ee5cc458d910626471a3e29e2a5210aa134364b3554146688d511e32ca18b30cb46c378ab0952a43449791b196138a595d21e50c558a311c57d2d06f25a2b845a425ac2553312e504bb026952236688751b21bc85))
(k 5 12 0x51a925a8b31161ec5191f40c4785b8a9206798b0a6e17e2ccd90bf38c38d2d))))))))
(br 99
(br 84
(k 7 22 0x9f8e32be2acb090f0f224c5f89b27a32c9f58c1944fafe49c26419d0f40c13e3392909f1e4938d529c2d4ad0b515a29489aea4b419cbb0cb1bc1324d49e87923e4fc5693e14aae90d16a25e5d97f21e438898a08a538c3793b19629d47)
(br 113
(k 7 17 0x3a96a6293e29c9692324e234518b314a2b24b463497aea1b28986510a24ed293f11355444d3b2b46345453f30c58d5f061a5a14557c6d89949c48c9f09f8ea8985aa765ac9084fa9a11e27c9a8a733e534671134bd471132aa14e9393518a32c908b52fc2942ba5283916e5693d08b3143085baaa13e5a8d10a549c2953547c1a94bc9f0a3314d285fa7e654a193724e4d529)
(k 8 28 0x14e4f8cb27e514348d90c2344aa91310e1965f8a116a16a1466885aa260d133438861234a28a125a49c29ca52ac2b45a85394a8788796611a4ec899551a22cc5a8899565042c9260aa95a2949f2762d54708d1a214a3389b2525049691328e57cbb10f11f29c659470de44c6688728249c32cb527e6288b08984997e4f8ab34c0ad554cb0a12ec4f8691364bc4a50f24e2944596e17651c878a514e6a82940a71269795b09e514529368784f95623e26c5197e49c26d2d10e12343c9396623e5a8d340c9f8938d351c869292264c828e91a066443990d2762ec2ce91a1e4a45a93f28627c8998620627c34d37081a8e2b49494e13230c930b3a065d848ca190d0ee49d4726e968509215544dcb3a7e16a1632d4ba92314622c9f8ad26d0f09b8ad4a4505271414b4a1a9215a0fe5a99614e14a4c9472f21c43f92d0de14aa088b0932d4aa9130993545d8cb2fcdb)))
(br 135
(br 121
(k 8 35 0x2dca512a5d45187d2ce0a31874a55d13a544b312e1666a8a71525642dc599591aa9e9610b7344488ad14aac97d2da604da9a510e57ca388529228451cc5149344564b70b352c40ca314b4dc0b3274b588d40c48aea16e5651f0b7254294ad0b329a2b2534a396e52c4299a2e64dca38ad25c548688c33552728609f16e4cc61885334a89962a224ca38d518a254a58c326650c459760a893a25c54a3e334bc8d11965842453d09114f3346a8bb2fe25c5186b18a5ac49aba4dc5ecad9632ee14a3f94707725c5b8529523143088f8d69f94d136252a49430a552c6197e2c653c295492a21264d84daee28447ca48a12cc29d5f0cd534284c30cd21452c294b712a6c84ba768d84985b9353345394712e2b43655917635454aaa13d2c6668a32a2354548bb28e57d450a913a2ec6681b0ba1cc9b88d07d2ce4f86f1aa214688a11b24ed2f)
(br 157
(k 3 4 0x668b50cd30ca3887)
(br 109
(k 8 22 0x1a45a89496e2a491832cc31ac292619830721ecad8fe1425d825d790bf6d42b89d27a2644f89b2b665c9109714210e3f9491492742d8bb4ac2845a8d51765244c8ee2522448d93f33e5644797f10e58ca595b1364984d8bf4dc2525b92b32e4dc8d9770c328a6049713221ccd0cb51c1265f95b0fe23c9b89b19a978508bf033a56564a888d1462fc9707524cc185ba6e51c30cb195f2ce56c4d8b329e28c3f8b72642ec8719a5284b89595f5244a4bf19a9384fcb529e5449913a29e52852b2a29e30ca893e24cbf14225e568872b651c518bb09b3346885da4632d03)
(br 129
(k 8 34 0x2b429a9385f8518c658cb994f29c5aad61464b842ab2256298c990e1462fcac93614f49cb3037ab269c8f14f2b29e81b44c8ca90e6e4a716a918959512c6564cb053ad616aaca664fc59c59d4f51ca59860ad28e48cc33442945385f8ce32c2652318a10c5a93f1262544087b0de20c598870ee154cd12b2ec8f88d29ab59b70be6bc2598f32e5244d9332ba554a898b2b216a1a719c5699716a34e238572fcdb84b30ea789592e64c518cb11a0c69184d4b597e574a895528a284538851962a45a8c514614e918956542de564b9a9a5987714f34e43853a7e34e8f86197610ea394b26e4f92f)
(k 8 35 0x7d1d42bb0e4a4d384510a1c4bb8d90d6564418b30853144a48f0a119ace89b2b61663f83a95a2ec15a6197e1425a89515217e1bc3e8852b2364628951762a469028c48a7a564c30912cc668bb16a0ea568619262a44a9021ec02453d1d44995917e514c310a314568a92a22eca725224615a6693509b2542fcd91422ec18c918b328a364548bb245670488ce2a4a89464f8244b18489364f87b11e24cbb85497e2d4771290bf3553709f28a2466aa8e1361e45691a05cd452da6f49f99a56c8d9514a4349551aa2d4b08ad1a25d45f8d92b22a4b7)))))
(br 95
(br 143
(k 8 30 0x1a20dc3c9370ce1fc4188f0f625c0a99a255a0646c3e89721c14758cd126e25c9f0e21566c84f8961a2a78489661a2898bb9472f64fc329130d253c4389f14e25c5982588a4c8498a72b421ca909129e4e8254cd2dc1760fa519a253c4b88d93214e9f8712525445b8b313a6a88d8bb8b194619851b0e2a4cf96b13f51c4393711b29e338970995ec1dca713e0d25d89a848b2a2a4b692d2c66acb59970915dc21d3f12e1f4e083e9464dc53d491951ac5ed5334a819212945648d8a328e5249e955226628b515504893e5a97d09953c558c526a1e658c8d9490ae53c40c870992b4b592d26e5289fa8e0fe46ca78672aa5b9c62c657c3f8ab15f44c43a9616a27c3d8a32363143147d12e4d48b0a52564b49a94927a1324388b1222ad27)
(br 147
(br 108
(k 5 20 0x1dc3c96111e644bc97d0fe20c3e96d31a5150328e2a46889a90e2dc56895)
(k 8 30 0x990ba9b62c6ac94a3446a8b5b2a514bf80b66d83b96aba8d126a354a2a9213218d2826043d92f2be5acbcaea6d8ab32a354a2b56292b983b8e31525f4b98b52b40ea969451064f82752d26a2a42364e8d528a5e45a9b61882922b48994f1362dcc09b6ba8b51a2264b98ab26a354549451461f8194d286d06a0e49f8ab27cc314626c3188308a294438ad2741f4c68a51630db4d45a98d2446686daea46c9788f10621c55897146132568ea2d63f8c684393a7183a92a1b6244610b501f19a25cb7967072244b694915a21c9f8b52826196b4aca2a0604887111e4f95b16628c5585d40c7194716e1226a8a919a0ea21c5594a2d4a2b6a14706128e959b62d49a94b26e28e14a959350b520ce30e35ccbfb42013ec38834d4b693a1c65492d40c668913562b426a618bd9b66ac1d58d6546a8b728e25aa29b9012e4fa066194716e2a44a8d55cd3d03c88b1522545aa0662929))
(br 158
(k 6 29 0x3cd2d2da2ac629452a24bc5495510e5852b0ba4d4aca7e25e669972ee2dca98baa8e1a609f244d119a2dcae8a932c2b51308b52c5194f2522ec38d73)
(br 144
(k 6 18 0x53b2aa794b29a8193f09730c2955f1aa554354a792a1564583a95a2065a8aa96126a534a78b551c5489798a16a65981)
(br 151
(k 8 22 0xc59672b224c20c49ac68185396f0c428ccd28e0a53cd4917925c62d371872c653c4b8bb2e6bb8b704f8a540c519a616334ca4a5220624c972ce514a593f2a21fc259321269486714d4dca38b70935dcaf9b616a58ca38bb15213234c2c68d9c6488558720d42442ed2b2aa2be699291846288d9752c64a4aa9e62363e8d20ba294295492b2574688d51322dc13a488cd33a4992916a43829c54897091524b19e627c5d8a316a1e6948b72964d8499634348988994729646c6993512a314668ad16e5749489b1a22ecd9)
(k 8 31 0x9a9e657c5a8870a74b43ccd52f636c2d4ad15553c2b4cb46c4fa6e1dc668a913621cbe9612ba59cad94f19614a26c338cd13269445afe544818a095a2d46a9450d358c3ccb582b28657cd28d516a0b5544cb0775245f5450755dd2b04ad5f2fe2dc549776d4a4aaa1b540ca8a6a0d5274a8aa69f879827d032b2504a9a7e628a584b8cb15a2d4458991a69f8a94a415a9f8b516e344528991523144e98111634d1309aaaa4dc5489d16e4b48694f2562564f865a5213e569b213f34c0ee9fabe2564c8dcad61a63386991625a6d84c84ea5a2a4539e6534b194f146a38bb))))))
(br 91
(k 8 31 0x31e51c9787f11e5bc12e509b62a4968d549c314a50a55fc51cd31474dc6686d8938db20c8711b226aa84f9961968f812e658e34fcb79210a24b4b19330db46c938a51864a4ad0a50cb2b433469aaa5584f4beaea6949095126a5543143932a574294a70c38b30fe0e69b8e3226514b9a4e22c27e66a3e2c6948ad3645651f2c2a793d2e6254429292b6534a098114e574909456c41fc89866a4e688a792952c294aa89b29623c3f92718a30c5388b27e2744a92146c4fc4f8669a226c628a724c1864e93f1a25084989f08b47c4a92e1b246cac9214cc28a9397f0fe544ba88d15a47c6889312aa4866847ccd4dc4f52718a29c6189b28c3652d061a264d4a28c52f658ca79962fe564d3152798a4854ca547ca292326652c6a89328e36cb78539962a4a688f0f31168992d18626cbb)
(br 105
(k 0 0 0x0)
(br 76
(k 6 22 0x6194d2da574a895f09e9869694510a1865094306d9866a825cc31b647ca288512a35450a9e5393727624c6c9551524bc5a8e3)
(br 75
(k 5 23 0x4847184e9e626c2e8a316a23454a4e3544a8db10e554898d919a5bc53ccb236196568294f32de5d92f)
(k 8 29 0x15d314524968b357c418489466d87b10a5cc29a6548d8e316621d4f40c9485f23e24c10330c4a86310e64c8f9291169393e068a066e44694723e38d272be4a45295a1b697817510e6188d49d0333438cab15207e6294e24e31466a6e17f28e2cc548d526e4bc5a94e479551760bb2ac4987f106294548c517b1bc459030489aa1ac1887d2aa1e44e88513e40ca882ce30ea7a0626a508359aa5244284b49d21cc328a4bc4aa4e28a9988b09f16647c5298a2065146290d12a2345995b1064bca31262a4a70ba9863345d95a23e9b88d89d1522aca393725e28c6288738ca59e60338b529e25660d031561cc478cd23e938e328646c548c529c9793b1b24dcaa8f34fc254214559461f44787f27e5dc3982f29f9232a269cb396b2b653c3e8b317651c518a925a53a063146a85d96a13e2b866a364dc2ec930d144ccb)))))))))
(br 129
(br 135
(br 103
(k 8 25 0x2ea6884396a62c2d5350934fc638db0b532c544bb09394e51ca907b3344d4991750bf564365511764e4245491493342bcb69965856b0cd17ea194504eaea17e5aa9a0d94d55d0b316a51cc311f27a51d3316128647cc58bf196628578544af286ba8a692230c9e8a693d654548a698a18a2ecd70a918aa286194516a314cd1454cd1911f1862d44894710a5149aa960cd1525f887176514638d127a51c24ca72a231457a5e15e36c3d87d31a4fc458b315932cbd95b12f364a595107151c23e6890e1762ceb599a33e9982653d17e6b89798a5346196155420c598c32665743b8852aa4d53b)
(br 121
(k 7 26 0x1eccda4e4fcb59864ec998a315a2b248cbb15216655c4b96b1524d44389519a5285d91a2324c853a8e2b268859c6888d27a514a595729a59ab6176498669b61a2a1859a6e18a978544c51351b69e97e0fa61c6696726e25ca38c329a2fc30d5932c2fc538669763145787b0b322c334cb0a551c6889947c574a78d11364eca68c326636d55)
(br 151
(k 6 25 0xa71263149b0f65ac6d98e5349394730609b0a7364b38db276638c527e66862a261324386f0fe28c4884c9520f6578b51432ec9589d8d93442ec9d)
(br 95
(k 6 24 0x1591265549b8cb18e4f84510e154a28af16629c534cd0bb8a8ad69593f1b628cae87d4d4688a912a56c568b514a10e5d91f)
(br 109
(k 6 20 0x8f089aea4e92a48cbb95728e2946543457528e28eaa8a944c51d451465ac31854a9a5d93517526a9385d89f2d40aa2d4bb33423cc713326c9b8cb)
(br 97
(k 8 28 0x8991649976a395d0d61266b862b2226c658b314711eb38b798e14a51d572c64fc35c51a9628ebc8478d1564a788999a28e53844d4721c2753513b29e4ad2304eaae18a6b93f0c551ca796724629e43895aaa29a51ca70ca98a8c8c701c5572724e9230ca53c43976102668ba9a20abb42ba94710a5695912b26a488c1a8a9e848ca29671362ce29d2b4f48984b10a5acaa8b514a28c990cd29e5648988528a2b45a8a51461fc9196b2ce26d271592d64fca79670d623ca58bb0a11266b889a8e13a4c8ac94e226565550a68f26685554d4f45545455d29e9d8b38a748d3313d18e0ea898d70a549c2465298a51c3154d04ad834f45287d2b2538a693d2b24286b90e0b3226429350ea51d550a12ecd9)
(k 7 21 0x4eca394f294898910ad18a2945d99a18e1f8538c20fa2889da9a28e4586389328e234538bb13a578a6a662465985ac999166b861c931661952309326c9d97910a514aa91331ca685393e2543f89d2664c81524ecbc98e554a6856a8e154d91764fc3f89d15e29c4590e1262ec6296a1b251cd1)))))))
(br 143
(br 103
(br 151
(k 7 15 0x2bd672ac5d8a7043a724b84aa4216a2655d0b523c2ec498ab0ce29c4baae13a27a1e4af20c28e6898e13d16a558bb29e668538b509a99ab18d10675dc3cc8712e2a44e94f0b524a5d97e1062ac4098a0cd126ab8aba8e31c54a9603d9565791b18a2fca595710e2ed51)
(br 154
(k 8 26 0xaa92227cb524a49c539472d64fc6b99139253c2fd491951845744eafa13a53c5faea1ae53c928992aa5747109d1e47183196b2ba124658954f414e9e84eae612ea797d2aa254244b512638caf0668ab0c2674bf99761cca8e32fa6845189528e4f4c89276d42744686b12256ca39b508a554c487934228c578953025f4928b50fa24a4395215517b2a44b89f2a6334d70d728c5391b11a1ec4945395627a5ccf315321cbf94714f091156549762aa6586698e6c8538950e230254cc889732a4c85d8bf274db97d0bb53c439470cd55551)
(br 169
(k 7 21 0x24a28ca587d0f33143149517e0f6244a919a69d5917e33453d3d34a654519790ee5744fd332325cc5549935c19654902152ab85d8d12f229e554af51c5f4b6a4e176638418aa9225e49992524e31c5d9561632ba4fc9134a5b4554cd34231c9389d28e314b5)
(k 8 32 0x1c56b2c6484b39750c2628d90c5274638bb0ee52c3e8cd0cd2d42d4e30b5176488aa97534432c59cb521c152ba92118e3149e8b50fa4b4dca9e13d29c5a8592ee214dc97d5e42ec8d17d0a92fab595b2c638d55296334c50a972429da11634f4ab845b5a02048b53c909572c61529e96d0a929cc514b5d5c505a1164384a955364a887149e9aee682a49518a0689f8ab1764b4a89632ae51c9394b27415735cc54cc312555871526746c8872ead28164755e42a41692d13a3647d0aa99a10a628592f21349c86915e5a8274a883aaaa2cc3e8850b25785796a6881542ac5a8ea332b598919a16a548d93225b4ce97d554d398b2f255c910bf0bb1a252c6b84e9024a848aaa2aa6c82cc9d21499849c752d4484c798aca8ba91aac8ba9a132a35c9e8d92a23ccc897d18aae925))))
(br 121
(k 8 30 0xc535c2cc5acc522c5d83d8f24b44986b10a528a30e61649793529c1265d9422b22eca90cd23c35c8d2f219a48824cbb21c2ec908d712221c294cd2a63089189f4cc0ee6289125654c578cd2ac2bc538fa1464bd250b32b421c9709ea9e22c6b9252ce13d2425649115e538a917654ca399613529e1843893a54cae9252ea5546293712e174548d70690de1e4122a792a0fa318b313e0bb29c6b0a707c53cc493712e1ac4b079704518a913f29e928b393712a21c6b95713a5b4a8aa6528a78a533425c57891176554a89791ae4f4568cd13a4997e2ea10e53c9b8b327a1ec4589713e2ac28ca74d45693913555435c9792a4cc5f57910a27e9289caee13a2bc4b91b1161ed531422a4a39231b24c84884a8912fcd1)
(k 8 23 0x5391929e20c4ac4b49f10621c29d592b652c27ca908753cae93324a6b827c9193325e6695a259ae3592f0e620cdc97723622c958a92b253c5389f2fc6e4b515722613244c9b93e15e31d4713d2442aa4caa628eac8298de2aa6c858caa9390de6e4bb9352565ecbf2b222c870a31ece3063aaa68848c28c7d2ba18e4d4548c529cbcb064943793317e65827c92b0669c498a52cc5d8528274bf12e10e5d88d0bf1222ecad04c97e574a50bb5fc53a5e0bf264d704394a9184396634431ccb65415a15a6898e1a22a45549526a2944e97e0ee2bcbb0af18e2749e92d2da5f4a593f24a9c92b0af1254e44893d48c31cb515702895a60c3355525a638912464e4958b315e2545a93215a38c6892e22c998b391e26607d38c398974bc9a9230de2bc3b8871763345a88b27c25eaa89ea721dc4b4a495a1229f848a5614a5d88729c31c5256349cab)))
(br 137
(br 107
(k 7 22 0x4cd47274973143489128a284ca9865740ea618c51165d85da8226630c62ace0c3315270c51765f89d93313b2eca509d13b2953f04fca529a4f44f8bf33e6288d1b649c6305293a438aba4a0d21661fd331a617ea688715231ca993218a9b82fe61a8e67c4ed3f11a2ccb58528ad19a11e4c8c7166498c78ad5f42cd270a55642a452a824dc30c9f97e6c851c8b2822ecaf)
(k 8 36 0x554db38c0ab94a28a9295538ca895d1252b44b86d9a25f8b528e1c62ac9e9513142eccd4bc6186289c9b67193f286514b68a32e6584628c31361fcb78ab13e2824f4ad2fe4ac5056b0c5564bf062986a384e9660c328e2d49d34466a4e1b654c2ed7912f5044bc870e363460d4d16349cbf8a32864aca585a92717634492ade1c6b58c35dc5646d8318b512a2a4418912c6554569512a61dc4c89312738cbf28234c5dab614630ca9838d2528a5652712a34cd90b54ec2d4ad8d128e26461ace0db1325044e87f2de28c2c6719794bca589b2fc9d8d119a2cca38d31b29b8558c316a5aca689f32c51c2d4c38154a50af0aa27cb538c689251d451c4c8c21b626820c671766c8aa9472723443f85796a9b8aa94726e3c81b64c9c6938a39a624a2d4a398a2aa36ca29471a22cc5d8c54f45bcaa9392ac28e6dab60e65ec9c84c9a236c3e8a2a6e27c628bb54414a5d98663933))
(br 141
(k 8 31 0x21d9549cbf1466bccf97f29e63c6887b10224c4d93516634c6693f2d6234bb8d9014a4c8a795e5e45d9832fc294871a628c629c626c2ecd119a5fc5252707d3cc2fcd90bb2342ec974bca99230db4ec49cab12512b4d45a95512625c578c530c4fccb16317648c628f356c29cb185d0e632a122aa8c52a612279a9e50c658798bb12628c658ab2c650d7717516a5545d9860db29caf17960c15e25e539222a4e30f30554a9ade3cd4f5dc9d98326a50c8714f17669ca69531e6a881d5771e629d3f14f25c5bc5355b2da584d299527e66ca188f1c65d46295349ccf)
(br 146
(k 6 27 0x5d4ad8a712259c508a51362b4c692d2fa5e4a595335caa92f26e2aa2a65793b29e2742bd3538c31c9dac22b650cbe97949c30693a7224e4ec5988d12623c538f31562944f9371965acaea6648c136979b226ea093f)
(br 140
(br 107
(k 8 24 0x9393d3cc29ca51a632d450be9e662891063334b098d11a2b257862a7a5b54715a1e62a4578ad132a98a38c52745d8a290e152564b096d2ba30ca885532a2344e8b317618a6699e1a5294b098d36a274679471d4314ab8cf11a244668c715a2cc4c9893025b45b4bb4ec2fe5bc9faa236c5486199e27ab39732c65f4ae81d55122c33ca728627ebc8b5a4e4aca2aea2763cca28db29624c9594726e574d299518624227a33ca919a52c5d8a30f21d42ec678bf30ca88578425e4ae98a2454d)
(k 8 21 0xa928a5394d16a314c30a727c5594326e54c59832c6d95b2962a4578c315aa388731c13a618952a625c6892228e9f86297e1a554ca6863a8e5d451c831272acca9c609331429c5989915a294a99864cc659513cc3153b0578c510219a61943122a38b3156634ac8a91276542553b13a1d44fc49cf35d429a52c5795951cab9992a6674ca97527e584ae9332d4cf14714a5b44e97532a2d46893319634cb788715624c9193b2a238d2b033d4513a5d46292313ea796319655c718a717e4ac29cc31362bcbb))
(br 159
(k 0 0 0x0)
(br 145
(k 8 27 0x4f8c19672d634ead8ad94a314a72966542b6c1976638978bb09e9612faa795d195544a29352726385643e95724e34c9c96f2fe53ab634426cb51834dc19a19c458a912234c5d94e4f9b60ad29c9c9a71264dc5a90e0bb2bc9d09b27ca70ee20cdd9ab33651cb58b7ab61aca599512222c548bb2fe6c8a894532a4f42889d26a053aea939352ba4e4a88ea2d4498bb18a6189393d2cc4dd3b1994cc4bc6c8a31521f44385525a22c5a89d2fe23c6189126624c5d8d313e2bcab0bb0b3176539e61a29586c9470b536ccb)
(br 103
(k 7 25 0x6b8998bc853aeaa786190e51cb08850b31e429cc5274638a795533429c6194613b3146598a4b42f88d0f636c4ea9e1a43147306f21c9a85b2d62ec6394b2a471822cd71265f8ab0b314f35caf0bf0a195933638c5f9812d6a69792ea2a428e9e9ae628872da2345d49516f2c6234b588728e62c798e334a2ac66a6a26abe89114f6552714719a1b51d4a5a9e574aa97509130c548af17e584b50af15532e49cc196a634bc95d18a3352f)
(k 8 28 0x31caf1225ac9e8d338cbb8872f24acab8a724e0a138c5692f1225e4db15554c5989a99633416a9b95556c31c2d4e327a49c66825e3354f36c9394ea38579761767989e9160c711ea786393e4e4ac8870752145184e97e69cca8f315b1734ac5988719629a9c8a7b4e574315591e62fc489952bc29ccd15a2d4a993b17652caa89330c5d4969352da2ecca8bf2ba5281e4c54cc09f4ed4726a52cad9270c3895a9ec185390e65451ccda6a52c59853cc525a2453b15a2fcc30c354c30cf30a736c68c4ec628952e62b25295553cbb0c51b6a182de9d9864989395b5e426a5d9732fa564aa94b14a3cd5d062aaa274969792da654a993b10e575370a311e1866297f0c324c534629761b64e85115d4ec554529522b45989533e1b6668cb1e6999ae09e98a5dcbe89115a564a99862d4574698cb27a4cce314a31cab))))))))))
(br 135
(br 119
(br 109
(k 7 29 0x2bcbc9265f8b32964e9861dcb58528fa1bcaa94509d35c53d4913d57449c8b09d25c4a8ad9133444684e94628455cb730228e275330af18666845827493142618b3266514aa8950a12bc46ccd17e13a13a9a93b344bb12929e142998bf2a45349993b28e464938af2d44ed23)
(br 97
(k 7 27 0x27a126bb8bb4d45a8b714a5795d31659cbc96f2d61764f5470c5604ac93f29e28ea188994218a2be9e8cd2ce564b796b48c2da9596b4a42854b095a52ce89495f52424c1ae5094652c3f8bb19a1e49f95113a4f4ac8a4a529984ad4926c3549a867133294a789b13e27a5785d9a22845a81851951c4d47918a0bb4f52b0c521c1a5230af4a44cccd0b531d3b)
(k 8 27 0x23c53c9d93d0775644ed194ccbb89b8b746c2362d55f2ee24c549590fa4f49d9195344f4af09f344638bf13b13b4cc519360bf46c6895727a2d48f9320b71ae599aa19a314af8a712220cb398315e2fc5190e51c93814a9d9764f4a68a330e5e4318d50ab9765b857abe1323d85b93a2fc2d4a3945276274d1099b063f89e90e23eb582cd33093264d90c715e1d431c9929a2fc9b0bf26662a260bf1765842dc9b46c93a6a28e5ac6b95d26629c5994f24e3454311326629c688991aa46c2ec934ac26c6c8a72cea79270a763c408931462444697930226c998499322d4b31971dc2b651a7a14e4f89e9812362d46296e18a4e82ccaf14a2d466a3e16a9586c95d0ea57ca396128a4ac5189d18a898638b734523)))
(br 121
(br 97
(k 8 23 0x1429e95e2cc1e8a314761c4ec314af1968c8578fe19651ca713b5644eca38cb292688ab99a3554731a714ae82d1421d4be85d16e6549915a15e214ac94929450c44c4653d4eca48a729e5d84f527196678315475542ec5b8b314e26ca79951222949d8c3a9a6c8a39572922ec32d13514534555594cc60cb3a3627a26ca88bf2862ed3513f05dace438354872745b87d0b72ce2ed4b085514b584d8990ca25c5d99a1365284e8992fc2bc509462b529)
(br 104
(k 8 31 0x5b22652c9f88f306ba8a32c64dc9993e1349108f97e25c47c144bf1396742fc9511e4dca893e0ee1884d2664e83f93220c0644394326e4cc679632d61348d94e26e17e5399626a3e83aa9205527cd90bf19648c998db0a727c9b09f28427a4899d04a2646a83d2f24643e95b08a5989aa4e0fe0cb26c952dc5448505fa7a16ea3933136524a8a8a1b62dcad09f12a2dc9b8a309a96e8f9430fa2442ecad17e0aa5986528a4cc4299a1762dc308a114e22ca887d1663544391b1b633d55)
(br 95
(k 8 24 0x5ecad94f264d898732a5741d51b1965241d4950d5564bc83a95a8f8c51874bc51ca90ad0a72453d0a753428c27c6d85d0aa26c34959166254a4922534658a933c53c19d4b23621c6d857a5e6743489b19e27249987274354529760ad94f47cc394a4bca493d03da6a4bca396b18a36caf136534678cb176a885149904b8ee28c3f8cd13a1b646cc697d53cc38bb2949e94d0a726c0c252ca513a4f45d88729a3489aa925e45749a8992f629c2593d17b1ec265bd02ca36498bb07526c53cb593d36c0dcad093254af0cd32d29)
(br 93
(k 7 15 0x6aa362365288f8872ae53c9d11b36ca185396606d90e3796b11e26c9783a92a5784d99e15e2a4cb2264f54f13d5748989308faba9d84aa364a4535330b728ea584a99e296b58a391336c8b056a261024e8388a72944ed335445542944894353ccd)
(k 8 26 0x2865e46294f057a9e9e8a90c559c5081325799e46cd504e88727a53ca7564236bc9224ec2454b0299192543286b2c24dca194b09b2dcb3ad614e6a87b0ba1446795e2a43e83a8cf1b223c4f96b0ba185671021222a5591261290a74f48c885152578931026284f0a795730633caf09e25cb70d652ccb0a395e978068d51328989e8579aa3649784522623e2a8750cf1261f43a8b71026282dccb10ea7aba05b2b64ec4986b2965aca398a16e4ecb58af22c8993525e264ac94a093932574cf36c16e4c84ca6a58436d7529e12a658a505b8b353c184a538a50c288650e225c499a513233caa87510a5e4d908516e294a18a312633cc51226682ce6594d30652cc509f14a3645189b2861f4a49af1b6264cd0f63544893b4cc2ae4dc5395532c254b710e196a3866a662444c86c94a36c97929146274ad)))))
(br 109
(br 103
(k 7 17 0x1552bcb59322762f257952274b32cd1913a5ac9f9471524bc2cc932d42cc4bd3734416622c932fc24d8313b16a9985185fa9651cb188b2662049d8d7166a485a85495e2fc5b9832c659c999570fa5546b9960cb5dc4b8b710e2662d4348a925e5ad372525443444a97929a1fc3488d1222a49f96b23257a3629234527)
(br 93
(k 8 26 0x1661260b32fc5b94956cb514b226a39290e24f4524ac92928e59caf8b74cc11e4986b086334518b50d72b4c30afa2618cb59350e628ca79232564cc61983236688a91592924d4948b728e21caf94f246458a38d70952925ac9a92f274498a50c72d44593315213a94847a36508295131422a44a861a3229294894946252b58baaba2cc55cd125e2265a8294d74cc2baa886929e4cc97aee11623c998d116aad8ab93d0970c335c43aa22a4ada562ee25ea8a36116275474ed6d2fa22caa9752f235c5f99526a1a25994512646c3543aaba116a384e98606ab585682747512a3894517ea894d0ad4a41265699a28a5484594a116468378a90f62943a8c3284af)
(br 164
(k 6 26 0x4d4a52d62fca793a4fcd39865749997712b57c4a44e94f19a31d3b15f49cac92f2b62b6a388d15a26a4a89a94b25ea2979122344ba955)
(k 8 29 0x1421865a8998bb96a5e4b59592a24d4cb0d721c4cd4713607c4585094625435ca50771663549f09923c2da4d91931c26c5097728e32c6686d0f22443f95711628c47ab61422cd3d0c716a54830d952ea554a395a0a516a22ca383e4f4568a92bc29455cb515e173264c711627c3e93d12a16a5683bb0232cbf0b32344a43543e8871522b46e41895e194268693465ac990d389aa52958b722649ca78b34ac9a91334649cb194f2d657c5b89595e2b5572b22e6918b991324634855c7f51c4a4652366188b13d4cc55c9505456d34a949352c2564ba94a1a50af645293921a52656d10226c9c8692c25d4978612b22544896a1aa2a29486ba664dca395b25e254548ad4ec34a3225e4c32669496329e624469950c31d4be86531a2545a96121a4e4ac9b52eace861850877354318652b60ee4a8ad10e6745a93b3449d))))
(br 145
(k 0 0 0x0)
(br 151
(k 6 19 0x17e4ec6392910a4d46294b19e6b82994e554c39675cc378d126a31ca193620c33c5394651429cd514a27c5a92b)
(br 99
(k 6 21 0xac9861763a92930c3d8851aa2a43e89ea9e554688b50a52528ca7649c49ca716b3142ecb5a3e09930d470a132c4f8b7)
(br 103
(br 147
(k 4 8 0xb516647c6c94526a5acab8af)
(br 141
(k 7 20 0x9b8b51dc578a317e50c575372cc52d5f1962aa4d83654330c15b24c8f95134257cb3196ab8c79a229219a4994e0912d4950a714b26caf8c35ac2cc29c9b2dc2442d4cd29630ea19371962a461cb70fa21c344c38d923e5f8458cb60c4dc658772ba12a6895e26e26c3997713260c4996b1463f85f95117626cb595f27628ca597715e61a6a1762765995f32a3544a91f19630d3304ec234772cc5189b2324fccd10e32c5acb197e30d29)
(k 8 26 0x8f88f9aa59ca694525229a48a6623e6887d2921765a8c510e2522d46287f2ccaeb0e28c5396b33252cba93f1326685989f9266185389d966a1899851a3ea38548d513a2d44c87926e29c628d225230cc19552ce244ac87732e344b08599364fca396b2864284cd1f2fe5ac5b9b213b30d571571865783d97e0852cc3786895e204ae89311a2dc538d708ca6652ca913326c3554328a534534c51332ce94851c912fc2cc578fa23e17e3a8c52a228c948a92d428c6898665823e5787716a6596f2ae2644d8cd18658427661a9650d35)))
(br 97
(k 8 27 0x16d2c2ca957196554ae8d93326cc628bb828c4393a32a538bf1766fc58cb7aeec79a14ad3d2fa2dca792705197312b44c6c93b136a694f0934f4ae9492ce998b595a4fc2269eab2195364868c52ba5d49594a1752745397d16e5ac528cb2b28c842a8a2ea12627a5695505b2944c8b310a18a9994f4eca28c1afa1af4ed770a36045389d8a516629c5faae276af8aa8c53642740dca5564a48a68b732d5114d13f55c4cca11b25246594515abc895951033aae142b094d0d9544b19b12fe50c29ccb2b2574a7a7a2949fa6a1422965753b18314b29250a5625c349571493065f89a8c53642fc5da9e25652c5face13b4aca2a7a14e0f2629962b529)
(k 7 22 0x534574a69962844653b0c24d49385ad3b4a44eca529e1b215d4fc65b069d9265f43655f2aa274b71b2334628611442785992229ca28cc951356a69270a2851334a5a529981949489114e9989dad659c9a8de116266298ea0b322c5384e8d944c7b11350c32ca7a5613b1b2899322861328991f25629c87)))))))))
(br 137
(br 113
(br 119
(br 108
(k 6 16 0x3f10e5d8a11a2558850c61763a8c72760ea2dc990b209931c6716b266958a39751565f8558a31525145d92214a49c699a93363446390d10e48c5bb2a0af1146285510a5644885f8af18a214a39591d42acbb0b71cd55)
(br 143
(k 5 12 0x2b24e454d550c54ec9792308b51c51ca50a508f2dc5597623421cc70b516e4c891)
(br 157
(k 6 18 0x15c3b8bb12226c3a86705729455cdb11a0ba6884f8771a226c7b0c524c4c820caf8ab976579bd2962de5acae955296a88a9a7e5ec545330f65dcc305321c4fc528bb069264a391931c2a463a5e0bb36d1b)
(k 8 34 0x5d4c310e26c4b8b718e1542595314634c468bf13e654329550aa8bf1272d4af2b25749795314615e6385790a234558ea1c951c91a4a28e2b658c9091b2bc4293f2a6694caaf216f15ea6865122494999592822a6a392f2ec554390c224e9e89295227aa28bc947294a885b8670a11764cc3f87914a51cc325e31e12c9f12316cc5051b022acac94133e5dcae8c32f625c8d95325e4fc4fcb798e4984fcaf2a63024992325ed58c083aa8248cbb92f27ece85783b9762844285b92634c2d49293e29a998558d315e4c85b89913e6885b98e151534c30a695b2d45091927e34c6053328a4bc6894b30e2952b07515630caf995122ac8344af0991dcc39330bb34c20d270c54342646989f2c652ca99832d62dcbf0bf3066383a926a3aae14d314aa94724a52d39))))
(br 99
(k 8 23 0x508db1d4b535a282be85091a14460cd1075314505770b52fc4383aaa630c2d55914a48c60c60c4c96a294618979271020e4a593f2c6a0858c7549419c5f88b08b48cd92b456cbc95d2a252c6186da4ea682d5550992bc468a30b527c688a515130c698c54ec382b58d2aba30c294d923e3144bca30ad4f44f452a8a49c1d4d10d324692a7216a1425b897136294c3852aa222c619760ba98615e4c8ea1f45b88509924e2bca989f2d460c4ca3e29aa285691a29a1d5b914131421c21c75176264a503aaea3145aa762762824c93913e34e979454944e42bcb513e32c5d94d1b25fa8e27a4ec1f54724a6345689e94d2dc21ca516a28e554c514d2eca9)
(br 95
(k 8 26 0x274568a392f4944f8ab1b69293d0af4949d1b23a89f0af3cc2e85d8ad13eca89296e52c24e3aab215ea68ce0baa282746716e5644595217d264a393d2725b4b095d1251e4a689115adc8b7818c992825789f29427eab9555443645b85b9866284c93f11627c4955328e8f8a38db0a52ac5b89f1b2cf87992b2ae25c8d8db15630ca094d5ac2a45683b94a47ca689d18a1464fa6e0ea2442dcd932c46cab89725654ca394b33e5ac4bcac9531b29b88daaa5341b4c51162562ae4f4db33e5ac5591b1164dcaf099604658ab88f1e62dc3989713e5641fc7b25e32c8da3e4983a877194db12730d5702b5cc5688f14607755c83264264510930fc17928e4caae28c4b176075244618f627e4bd510de2ae1863a955242574a58a31765458111b47c0f66d8a324e30c8b12f1b624c630751464f8618db2dc534cb152314b5)
(k 8 29 0x5a8a90a910e1ccc507d25c9194704c9223b86591a1965683e94a1a22d49c8751414acc31364bc62a4e0c5132939e618ab18ad06d879877116314bc91b2de6192f49d970939a22a45f0ab8ee4f893046cc31b222c548ad2e6938872a25281862848b0b621c8d8a50e64bc54a4e26c6d89323c2724ac314f325e58d2712f13e6895128eb389ea765543cc939952aa51c9e85915a2444c89f0ee8f8a38244d115a23d2f1162946197628e14a979461b614662a6e13e22c4e4a39a2658298cb234af06f24a6982d4c517625e28ca113917627cd10aa96aa88a28c54f424a688b52aa20c4789b2645e46892530252c6590e08d57d3309914634c438bb51c4bcac9b931e4cc9f94a30c0b52142bcad3441422d59b57c2bca511b23c3cc579393145046c8974fc36462ab20db19c5288f15930d5749c1b2345250853142bc8d89d1762acb514a14a9989947c14c2bccb2a4b7))))
(br 119
(br 108
(k 8 21 0x10e2cc508255411dc2ec9b13a2344e4aa9322c25782356f2a25649c8ca2be2ecb591f12645863855a72918a08954f42952b12b13d504c50b314a3e852a6624a688a587b2762ed4705595f0631942bd5325e6b9472720ee494aa9320af494d10d126c60c9e88b164156929472ec1a4c52dc5549d88528a2ec24c5d92b294998910b0941122529661f4688c533424c49c4d8af11655850455aaa514a588b18a638938ce25e3d868ab2156be86397609955d5f09325c1ec871392dc554549251765acaf9b921aa382dca316624a499590f62ec62945174bf)
(br 143
(k 7 16 0x2766386a8afaea6881dc52aba668999ae14b28e4ec998eec68308935b42d4668c714a58c2da3baba215510b51a24e89d8950cd0752ec518ab152ba89d0cd214379334f4d116a60c5295d1323346381104a16a2685b9aabe84bcaf849a76aea4a2ea5984289519aaa8ae8ab13b4ccc5)
(br 206
(k 7 25 0x6babe1a2b69a72aa21cbb8a8a5e9d93f24e504978a51525d8992de694dc9ad38a49cb584ecbb2de5acaf90d1324fcaab2a5b4ac95355c694ba91a176a28254565332b6ab8fe2764bc918574bb57ca124a302be89d9aa27630c85)
(br 98
(k 7 23 0xa3855d5b214348930aab2a5793f0c69e8598a12462bcacb5628c2bca53626189d97524e4fca289ea8ea085586194163d8714118658c30af205e55c9d8fa093504438b713a19c55cc30c25f845941194156618aaaae61c5b97914d2fc4aaa22a24ed5d061aae574478a32f22dc2ed512d455d250b58d716e5744baae4fcb39ab24e28c5a8a91425f4529474cc51c2fc998c327c559511aa2dd81)
(k 8 21 0x2762cd2714a57c30d3b19a46c4b86a9a61aa24d5913b504116618ea0832d48c93d11626c698a69663fa6628e518999521a65585a8b734413b23cd508520cb187713635cd28950d72ccaf0af0bd95e1bd2b13652c518b71164e4bf18e28a6049c84f92b2f64e4d594332a9091b0b352c5755909f30e59c68a664bc0a24a8a693331a5a88c9861945788d15f514928a50db2ea254578a517e50c71ca1939126126a695551c2d55914d5dc2fd2f2a628254cac9b909d534caa7a3a88d8b5142494ac95f15e55aae2ae2d46684d0de194644c399b2fa2ac932aa6d4a28a51954cc4595d5445049991925e27cde93d15d09d4f5751332545a89c8b551c0eaab95e1a62c2a3a4a2ae4f45a95629a29a56c7b18e654d114d2aa8d8688c30c31362bc6d8d1274528b32aa575514ecbb)))))
(br 90
(k 5 18 0x7718e2dd4d0d2126559a73066043188713257c9d92726e4fc658af)
(br 121
(br 79
(k 6 29 0x1571769e97b27621c568af9962cc5b97d47c328850fe5144595127e52c9b9a223e6288f93f35c25eaba822822ea8fa4e0b7274c30bf1f4284568a512e59c5b89d23e2443c92f0fa2a4af09d17e4c925)
(br 107
(k 8 35 0x8b13d24a6293f1225445684e9323545ac4951f2fc63d871592cc314cd09318aae941151604a588f9472565083153f4ec51c9f9861412fc4295d1421cc548b30c32dc628cd296ab88f9411b621c468b31564946189132c4ec4e92e6593f09621c4b89523e2645588335666c2786b0f656c5285b15b1b158ccd08b30c504670e616e3f866946146b39430ab19754ca3a4e27e9585643996e2ac564a352c4fc57a7614132d3715328222ca893b15358c579660fe19a578930c252c50461a7e47d5717315659c4a8732c62bc5485323e5045196b26e49c4f46f2ae494c50ad0f6314a394312e5645492b4bcd9)
(k 8 39 0x2ec0ee5d93927e514aa8a914a2826289b146344928195e4be9213125d44b96d2c2554ac8ab2ba2945687d13256ccf92646cb59512fc5459d1254ec428a130224a6c96716e2cc34428c5b8ad0a3264488a5152314929472fc9d8ae8929592aa9c93b236544bb15923c0a52d6ab85d126564c38bb2fc5b8d92bc0935543f932314cd47ca586c43f96e47cac8a5a8e50c5487d1b63552712513f176689512965042dcd932c49c06547d631525b93b0bb25c4789923618a9f94111f3442dccb13a52c6a8db22c12b2bc5f4a28a510a4ac4d94b365270d615e458a313d25cb39512b611e4fc5694351c868cb2762ecc304796e4fc8d94d12e2b4aa89d24e6549785f8c52464fc3d93b1968f84c9aa36d37)))
(br 147
(k 8 25 0xc316e48c418771164cc6889996656c3299d2fa2949285297912a35468454d793122ccaf98151430d612ea1863a8b58994f410a31557534534535812e623d330c61d4a693d0d231c408ad1a5214c315f25430cd51a558c9f8a32eaac82acc518e28c3b93f27c4949ea5e2f6494ab963296534a28d525604eb2a2dcd94f42754709d27c9f97550414a334ab16e3144f97b0fe0992dca328e4acaf0534c52848b15317b31e54d6b24a8f82dc2dcd555cdb35c63c9b)
(br 109
(k 7 24 0x3c80d52bd5724258c9c97e2dc61850a664e8cd11634c63851cd12764cca899d0c730c9286192510e31ca89332dc0d7504d51791d4a28a50d7554919470d768c5055d09315551d250c314aa883548f4cd3324a21c4a8a91221743986117e1a4a092328e27c68abeab858c55d75157544af9ae254688af6044ec5b9165d91b02fc4ccd7354a8868aea1a4a08a524a5f45093a9f84b93f32c27537)
(br 107
(br 108
(br 97
(k 6 17 0x31c8f286a38a09762ac5183f16611e4e92b1472be378a395f1fc51cafad60772645aca12e628c4e94354c0ba654854f44fca896f2562444b9550ea28c5597e28eac85d8a30ca55c5589594a2fcc5)
(br 91
(k 7 16 0x7f52cd323e55c3786595e11a5d86705f0de23d3306324a3d85485da8e08a9f9160cb4fdb108707f22c518bb11a4cc930cdaa62829f95618a2645192514215656a5e18a294468a0aea1163c8aa95a2eabc862abaac8698289163345689d09d154ac8c525e1ecbf)
(k 8 26 0x27a504505a70735146996f2a24fc9c8aea1a5597b15b4ac6585d8ba61ca582bc639412642bd9b2f60e6ad87f18a28c958bb19522c65850493175530cb2baac897a6e1512642ae49a7a7142e95908722cb79374ec15e4c85098e06393b1bc31c93264ac85592b54d5718a2b6418cb0bf28c24d370992344587f5ac0de294be95908e69c398bb072558cb47c57457c9591f2b2ab90d2fa0ae9f93728a99822cbf1762bc9d9552662b4698cb34a315470ab0aa9565f8b5a962949c9450ab58499867cbf4fc2fc5d0ab10eaf828c9951c4bcd304b32c2644bcc71764cc8f8d31b951c658671dc12cc54942fca58af0bf34c294bb0ba564458b590d51c23e5298a32c7b)))
(br 98
(k 8 28 0x8113d276ab8ab8ab1465cca59212a4b393f09e9162955d26e5bca883886547c4ac13d1f14a50854a32af89d2a2604cb8d33826acbf97d14224c55d3f11f1214f4c0a762d68c8b9a9a11651852a564dc27e54851a56a38b58c22f65da660ab9029ea5e0ab4cc508cd0ca2bc5196e1a655cc186510e5444f8528ab2744ec8513f46423c9316e13e5187f0a332cc306196e0c3116b994a2742bc511a61269b92b13b0fc30c7b0de63c43895996186ab8a925e3c855d4118647cc08a92fc47c21d470f22a525)
(br 155
(k 5 20 0x2b55528659c308652e613ab69792de464b08a9aa26d45552f13351c555410bf276464d521a13aa6945)
(br 151
(k 6 16 0x2bcad9aa5da7a68cae9a555c509552d65bc505250c719a57cbca7ab59ab336564ad93b1768f8aaa725149f88f8c719a2bd51)
(k 8 30 0x1326a828d3330c30c6a8bf0d52dc438ab15727eba9262e6a984c8ab2bc275510499560cd95524ca385d2a2a984990e27c9919657c5b84e8cb4cc22c5547c4cc4cccd1aa2ea6188f9662a4578d318e9d85f8d52a631c5995711a25c6987f19a2dc568ca13a266274da99527e18452d532f2284d284f9963551f10e2669d84ea820b74cc8f8bf55c9513311f26408724c9916e1fc3785d38a69cb19a554c24ca113355c618ae8a323e31c6a8d34ec27541294a282aa49a8e296b086189d18e9d85faf2514a0a4a0874949d94d2a255430c5495f0fe16e6595d354284259b33321ecc18912f2565912aa1fc3088d2a650492849af6434a3aae32c668ea2fc284af12547c31e4cd57157494668a9916564a090d28a2a4504d52ac504499532a2564285472544cc9292b2ce514be88731e60c5f861abe22c515530ba51c51d0d1252bc43541294bb)))))
(k 7 19 0x27a5793e428bf24a554b713d354668b330232c9d89caa21f42e64f4ae8ab09a5442bcd9096284308814bcc515d1b29b85d91614b0a127ca527a2cc294b71412ac19c8d0b73442c98e1472dc9d89b1562449584ad2f10e354a687b14a4fcbf16627c669320d912b51c62a7e61933))))))))
(br 141
(br 119
(br 93
(k 7 18 0x26a4893312a13a459550cf3641bca10ab1b64bc4b87734411a2a4519252456730e12e3449b0af19c2aca70af09315e6896e19e2dc519511565a8ab825ccf1dc204b70cf47cb38d907529c948af33424c5b98a0a3274275331572763883895e13aad84953b25e4b5210c547c276a7a520b536cb30b33641cc6d92614e0ee5b93b25224cb796730e5dcb08972ac126998ca89da666d95b0a760c58cab16e2bca88b3434a5)
(k 8 29 0x26c14e6c9232ba5249d82d5350b55042d56d2ba6c9252ee574ab93b10a38cd133cbe83291a28433ca91491522845a8851a221cab24436ca50d92dc2923649112a4ec4687710a2dc5299a2f2d28244b54cc4d55105f9b22946695b2bc0ee678b336a2dca68872a26a8718b71a215659a3e1560b355c5053325a4ecda84bccf17e7192254441859a3e2dc2fcaf06695e29c598b710a6c86a9422a55506699e36c6a95134c2ac58c5292725e47c71906106a784199a34c6798a4a4252528c397e2ae5786992253c8f85596a0bf3649b05a94a314e32661632a6345571a625ad399712f2d4998ab36c364628e349d2b))
(br 121
(br 103
(k 7 20 0x28c59853a3e1223b93f2aa136548a490e25a938488d214d52c851491366282fc9b34c26c5192e15213636c908bf2b624cb993a344b70b34ec2442cd27364354518a916e2cc1b668aee25cbb11f0a70e34d52f14d49c909251272e65994f0e312553ca884eb0613aba8550ea1042f877232554489b65782fd4f30c5049b95d08d1764dccda9e25c4c8a78771662144bcc52bc998579862aa1362bcc51352346c96e1864884a8992fccd)
(br 153
(k 3 4 0xa68c513653cb7)
(br 95
(k 8 25 0x1670db14e2546a8a512626d2f33e2f2b586884e9aa1aab58b599a2951f05da5e0674bc771b6494aa96b53c2ce2751f0bb5249f8c313661d530ab5342825f45295d24a9f89b18658ca589face29c29d4f019ca527e524bd86f1266e456aba27466a5e5352918b0ee4c8b32ae27eb585d21a5784eac61cc4d45912f2a61ccad09913a604870be94a57cb996b53c5d828c933342ae25c2793f2d638c5d8d31b626ab994a354aa8c226ca483a986345510548398ee34ca48c32944a8a729a504aa8d119a26c254932dc302ae96d2926345389b11f6f4bc90d29e504a6a6e07711f494a509524c6a89b1532dc9b94d2823346198a29e2bd2d)
(k 7 23 0x9da3e464c38ab2cc3085789524e48ca70c538d672821c62ed830a74dc49c9b0af2444c8970bb34465c718a71aa294ba96b2821fcaf92b30c21d3f1a613518a22cba9b25449589717608f344958ad27621c4b83997661c6957929e1d462a3e1f4698c33344ec5da4236c21c4e8a12ae4b4b99971a62a4498bb2a256c4dccd52c17634ca88d929c518ad10624c558499364ac668611324dc29d1f12e3452f))))
(br 113
(br 93
(k 5 14 0x2424a4b729a2a4508a696a1b229caf0b526c2dd1f1a297815e5b8bf4bc8f12e14a9d8c3)
(k 8 29 0x1b6a68ea57cbe9412449a86da7e284548a311f21ca88d9554698c513649c2bcc32462525b891ace31a9085344ca6e4fc5b9792a247c93929152314bf093a824a4548a30fa26c5798f3125ac6293529a4ec8302fc9115a264075264db11e3425349326a5f4268832bc5baaa2849485b9b2274468871a62a4629274bc0ea344cf2fa36c2bd5510a05d1b61265986f12f2bc2981bcbf2649114626cb50af2342ea97af221c2d4a11521b65695125216a2bc4d90617e6c828caf23e24cb392915a21c5089b32c2fc5a8831669a8978af2dc31e2826da4e694428b72521b641935276554c30c325e33cc558c1065f91f26e17e36c438851425246ca5e48c9d88f27e34c4b8504750c625c9193b1b234c9129455c5b4a196112d534428b52ee264c793f2ae53cada4e2aa6c861a9647c9083d829cbf24c6d88529221ca08a11b25dd2f04d4c32bcd10af28c6988d0c332d2b))
(k 7 22 0x16629c5242c6ae86aa9a694daa52344694cd2765543e8cf4bc4385f9532864ec2bca51422dc65a7e14a4ac5d8a11965548312b292494c304d4772924b4a715e9384a8cd1969b867a661d4b54dc9389523223c6699e2aa978c30932fc2665a97525e4b4619571845d5790968af33cbb15228426e5d56f2ce49c9d1aa29433d3f15a4ac91))))
(br 170
(k 0 0 0x0)
(br 134
(br 107
(k 6 18 0x1864cca589715e24c5493a5cc4b95712a2ac9f8af3cc5f8c71a632c49ccd2a24ac14f4ccf325e1a6a4855d2b2bc4ac9b2e625665822d2b26629c8ca7e25661892a6e5bc9398a2666c8bb)
(k 8 33 0xa714518a31cc32d652c5b8b31362ad230ab1466c9492ae14b1b64b46198e54c1d52d2925cc6c89917e52d4709955c48c8f1a20ce5b89b49c558970ab28ce305789b48c48ccd12e5cc688bf14b31c9f05292338c5589f29225c514af4bc364668db2b655ca492d18e2fca8afe0bf524a295d2c2264ab8931b257c55951071a4e28d2329625d430918b72f62fca58db18e58c289432922ac8c8934bca697605b9c69191934c16a4946889519a275471a6176628c1a5e2cc4597f14625d3b063a8e292618972d6574ad8cd0ee24cab8d3176544bf8d9276678a99470d34bd3f06cac62446d95725a46493a6e1472462dc498629b24b4a0861a9a4ecef15625c6793f09b4dc5da66276658678a297e52cab85cc2295e4dc4593b3144b89f93311652c9b93e2b6494a70bf34c508d12a22dc658b30b70a72ed230c53344fd2d186798938cf2c25346c9b528a5b4ac93b2ba12d36d372a29c814e979573cd2b))
(br 119
(k 8 29 0x12729d2316aa394d13e54c948a397e2dc5989714734c2da969294aca528a28c5996713e57cca89312e5745a96b1a648c5b9c61064a4ae89f1225659d0e331c38c95a7e14738d4b15128a51c909832be2acba9592f2574a7895a9628e9e8a3a7e31c5b8b355c5153304ea7a186718cd4ec18695895a5a6b8a292d4dc5449e93b1ae5f45b95d1aa9787193b33c1dc2ea9d8529c62a2a69530d74a4d286da8a1a2b78a309551d2b13b2d4276ab91e4cc5b97612b3449194710a16a6686553316a2465994a2a44c8599aa1aa35c5796e1466385d99533c29648ca98c724e4acd128e33c438a538d1f)
(br 103
(k 7 29 0x8b13a314af0c395e574a28732d61ac4b87d55c5b8ab90e50c47d372761aea5828cc525a2649da6624425cd111f2fc14b4bd750ce21c5b9470d16546a976b58992da484a998317e2dcb087730250c498cb30e574ad9292a227aa29372663149d936122698968ac8af3549d877196314c33cc668b5)
(br 99
(k 4 11 0xa28a92ea634ae8bb35a534ca89b18a17648ca5)
(br 105
(k 6 14 0x266176978651962cc688cd4ec4089f2fa2a2b99811962acc51330d753d4512b2542bcd50af36c48c688cd1b62fc6a89525e5b93f)
(k 8 26 0x18a344574a5276264a385f8b728e634ba93b29a344b50b510e1cc6299614a9982fcbb15158c5d4a32fa51c9e8b70fa2141f4c529a4fd2f14e25651d271361a52746a946baa7a534bc95d29e23c4f8950a321c4cd4b13629a9b98a1f4388ba9321964b84d9a21964880725b95d3146d8629aa4ec47d2b0e2264ca87d2bc49c40857aba9785296b099354574ba88f82e94f4f46b95d0fa51caf55cca85498a2a251ca311f3449b9432965f8234af0e22b25442fc5744a94710e538a3242528b3aa64ec9ea3e344195574751c64f4a686528e4883296e50c2953315d26ca597679829c52c518a54cc4a89127a48c15e62a4e3442fce33cc6693f176a284d86a92d12d29490a4e21c55d2b0a71dc458bd92b1565785796e1334b54b04e9ae518bf2464fc53d3b15a32c5a8db1262ecc3))))))))))))
(br 107
(br 137
(br 108
(br 146
(br 64
(k 6 25 0x2947719630c49a82282594c511e624154a12ba0872eab482f2c651c228508b2a28558e22d23e8b305518a5045d07d0b2d68959076445045052b6044ad851a92829e8209221e414ab293a10a4c8d48a094a24465)
(br 160
(k 7 30 0x2b6358ab2d61ecdd88b11e4c8a92ee5ec2a41743496e30d6103f15431c194a91042658115e1863e83b8a324414a8b8971862ac2d93b10e2bc9788f2ec2accb0850fa5981f9652fc0d2ba8599224e81cd7917e628b48a3ac29584fc229b55e4ce8752ea51c3097d0aa3144e8692ca4acb084a14a56cad0ad93a1d44786518e32c5d883af21f45985b95a2c84c8590fa295430ca93a2a4e28ad2f26f42b4de8aa5acb49471862653d)
(br 188
(k 8 25 0x61d5b28e2ecc8a0e32c3a83b92260c655332ee52c4cc9fabe16eaa8f30552ac1ac2ead650c22c3d8871862ec558b70aa5f85085b94a3cc5598a28ec289d0a9891174275954f42ea22c57a8e2f656d3f306604a185da7a28e5f8ab32ab28a39333025144cc9eabe2ad6105b8b28ee31ce98930ca62c2adbd21a2fc2ac910aa9f87b2f62ecb584354707b20e16e5f84cafa294d48ba1a651c798b314b24c55ad60bab0995514514bdb0a17e2a455a862a641cae9912be4fc4e95b4bd17)
(br 78
(k 6 26 0x2bc9316e714c687b1a660cd09572de47c3796b27a2ee2fd47147604c89432661469d8329272662bc8f97d15a2fcc094327a598c50a504a9c8619391f44892f)
(k 8 25 0xbba7e54c56c56a7652c1956706561456d6b0b295aa18b78ad1525f8b295b1bc45cb793b4ac14aaea5e09fb3eca9a1276276b282d2d650ca2aaa2b6514a996e2aa614c099547c5953d0cb8b321c3bade52852ab660c5153d0c34cc296529451fc45c5bcc316e4985292e28c2ca528b751c22c690a52c6194af8871865f45b8b18ea4cc9e9760692dc8f0a398654ccb03c86928e4fca52bc5f89e9472aa3cc9980f53f28ecc94b0b30da9d85d8bf2962ad170ab14a9584295d5143e9520f20a3996508ea2dc5495a0ba3cc3e85595238ac224413228c438a390a0b43287d2763cc9ea8a24455850aca0712645b8250aa585ad0a210a228578ab1a40ee54cbb13231c156018872842445b11e1f4798ab87b1a620ca9b1e4ec08ac782d9a661899a562ca574d498a25654c488af2cca509914a2dcd48af2b539)))))
(br 78
(k 7 26 0x45c618d312e674958532da1c43b8af1a45f84cca088959428c49cc31332ac4cc8b12e9e859c99aca8b85b8c32ce114b49531463ccc88a11412241cafa628348699334e4618931a44189715a2cc519bd10e16c3daca32808a2c96d6544394136a5f4328952caa888f92b28e2557511a1650ee23c998971861ec1699911a24c558af2fa5c4ba94132a3493260430c9103291215435a5848b1a41c8912946150d062a723e875)
(br 136
(br 156
(k 7 24 0xb6943224b6a2e2cc6688f852a2e2b299b5210a4382ac891b4c88510b211256871122234362114a3b0a714951270af5bc9f9e62562fa9398630a3e81490a50d172564ec979532d25c4a893333a4349e97d1661f44a89116d1c49914318ada8b291f55414ae082ad6526644a8205da3e449650e25555d)
(k 8 25 0x1332ac9f93710e5e43e9751e63349526634c3487510e4dcaa8c716e4c95912b0ef2ad411555742b46509545c48809e558d34cc8187f12e28c3d95919631c5d8bf15e55443aca091099334af10e5645686698e574998b717669432a5e0ce5acbd8bf0af1ec3f9472569385598508a1743a97916b3cc8b9270c25d44087d15425c4586f15e5bc3f8bb28e4dc5189592647c1562044b82d4f4b28712a2224288752ee51c5d93b4cc28655a2e1f4c50629562cc5b98614113245ccd1262b4938651a631c264b70fa4684dd6113309b8d2b08890b32ecad893b1a314a8844a564ed4111a5744dd1f0b2ac2ac9a50a8a56ba85048918a4dc5693334a5652f352644a5))
(br 62
(k 7 32 0x11747c999412a641c9392f2561dcce8c893320e674c49852d24acb89536944ac5055d584a513228447cb312756413c8d12215486a722546687510a272aa9950315171e69b95f2a656c9f92f24e2b2ae88d32a5e44accd2825449989c92b30d4519605987126466a8a5f8a9)
(br 58
(k 0 0 0x0)
(br 134
(k 6 26 0x1333144c95d1865f87b1024fc214ab10e1329b92f099224175390890ca4689132a1542642e8650ee4a849cab60451d2b2760994bc95ae20caae85593912a6283b92b30d4509799a19aa2aaa18a45d591335845f551)
(br 158
(k 8 29 0x1323345f8cb5accc9392d25843345f8bb5e41c88118a132d98ca824d951154109921c2342d19511ad68b18993cc2665589da564582d15a9995711a664c295d34a4fcc794b27247c7984293221c9b8b324e0bf514452da22cb709911a116bc94135aa38a08992762e8505272f64fcae93b2e24dc4393928ab285b45144aaf22449933218aae8cb30e1749d9370994e4b09412caa98175452825b42a85b98a0f29388730c49c32c2ac298a311a5b93b2a234d3314110249cbc92a1e46a49998a3cc21cc30c324559)
(k 8 29 0xc39862dc5796334625658c58d9d504bb8ceaa62b2d2861b2219154cb685528652c309712ee58d851532d6458872aa57456cb59914bc9b862aa20f64bd4709d95915a2fc468951321448b10a276aa8cb36a4bd1f0ab0b71a6529872a22c2b294515930c2dc8b28218a564668c3142aa8668a228a504990c36143142dc99186a3a662de5285298e5643989110a29666a3e24ca28ef2ca23c9593712b4bc2ec7f06749c2ed0311f1764ac669661564c8568952fc49cf30cd2b25b4628a114a1ec558bb0c547ca992f09e1fc9396e2d22a6b7855927106314ac8b71222fd4525e51c1dc46a3e578939861162bc398832864ec3b8950f62ec318ab0de4cc778a2a5e2fc619a62ba51c2dc318f314a34c9daca644248c34fd17))))))))
(br 98
(br 97
(k 8 22 0x1c45d869a1e47a8e4ac4ac1d2425d818d07294a10a517623c9e85e14a41c7d09d0312045591119620c498d60a50f64e8ab46413c45897142174798cb27c2844e96e142438388fe10e0e2959191061640e25590f1ac65c7d0ba17c4990a28e28e22d070ce544b584285e2dc41ca509f444ac81d27a464a305da4224a529592a214a9c899a224344458508b1f42046b27a2dc8c8820ce24a2ac5b8a32b24e87f10a4fc4f4a39a628e8b8518509769584e8b74643e838aa212e27c1ac9d07e43c2e8ef1191f43187508f1fc5184b92610f274498d2528a610f14223c1c96d24e3bc3f8450ea1eca3097097284938b70d620c5189d2942da5199616d28c32c7d07f34c3d86f0aa1d4590a52047907d0f322e4ec4989985b1e4a50a52229384d09d1a42043697632c4293d09d2dc650a893e2dc27ca50f62acbf)
(br 139
(br 143
(k 7 22 0x895b42798d0ca29461d5d30a1ec51c5d85daaa4ecb595929611221c3e88513ed58794e427e498bb1fc2ec4e4894cc1ec31d3940c17622dab2a66549d04ec894e44e5592bc5ec9faea13a929562fcaf95b2765bcbf8630c75cccd933206624c89712ba194a598132a54d6515d28e274ac88515e2fc5b8792ea604b895f2b654c408a92665950d)
(br 178
(k 8 26 0xbf9672b6529951022150711224aa18cd0ca5cc0935cd3327686850d9d4dc4e5271471475aca58811522ecd095f2b654c8393b2e2b69893223a89d0f622ca084d0c259c288590da1949b96d266214448a15e412ca99072f25c54d0d4a66494b8941152aa8b39072b650c2bd375143349997160417e9c90724e5055904994a58c40d7f10634cad8bb15e2ac50ca6a4e15e429950bb184aa9892e2644c0979102c284cca926e57ca589d9762fc4e87b1aa3cc274b714749c6549290a10a4ecab07f2bca6a322662fc5b8af2ce50c9b86506b0a516e9b8ab0da4495b0855645d8aca3255511)
(k 8 26 0x2148b284a2919126334ab1aa1e4a38224932dc478a917e1263f89c849a665d888849911176998224d3176565811521268c888a5e51492af214d444c094b10e23c498a91112ed6f02a48f2acb687b1aa60c838339761565b56f2569d83f9111aa4fc928bf296638a08b6a222844cd5512131c9291928a2fc5b4d518416e49aa616e2ec8c96b28a5749292b27e57895a4e0f64945492b17e798998b593e49ca98af2de28ea293f2f652c5553b0a54dc5f92540c444535331422bca582ac895cc2696b30a354574ba9710f65552f24e2969592512512524d0710756460486a8a14a614c094d1aa214889451944845292528a8189292b3cd5b)))
(br 146
(k 8 29 0x9d84992b56ca19264ac519671de52caf95312b66c2887d05e14c56d792862ca2ca4096b1de2bcbc943196a0883ade20e2595614a5b8214ab1952853d13b039ab6434ab38a174b29520a94f4bc9890fa294be893a825bcaaa5e25e7989d835a7a14a4095d0aa604bc9450fa8c82948ca76998284285716551f0b594a1f4af92b0e22e29d93d1272ba5049e8713cc4082a4932142ca529421a64ec9095b2aa5049e87d256ab89da720d6868cb23e256c0a8e1261525592b12e1ec1e4870da22c2ac9d2062dcc097e2763362dc519195941528c92751c4ed2b17e47c2dc4289d4f441ca397f15d4f48c8bf1549f)
(br 153
(k 8 22 0xa52ed7f10a5bcb193f382274a68a918703eb994b29a27d7f2b655cb395506a9d89dabe06a4eccb15f28a24d3d04ec6f2ec3986306a9784f9a61169386104f95955ccd95b2ce57c658632ca28409f34c508530c22a43194d2148f8675ac5ac8b0a12944bc4b8a530e41c9f8aca422ec8fa7612f4fc931574acab14715f2945580fc4f8ca9d8af8862769785287d2740fe528671e42acd30ab2ec24ca128c1263994721e1fc168558c633222ca308b2ec12aaca3e0a26596e2764bc1123086984f53f2ca19c8514c4596b2ce2ae4fcb79834ac509192ac5d82ec6994aa38559aa19a5b830851d0d276644890da254be981242464a693d10a334a31391f511)
(br 160
(k 8 21 0x57c1de889772ac7989d28e3549e94b0ab1112f24f4892a6938a397624d9513e4443e9d538a6d41f41a43e89f22427ccd5542ed47061674654d52b25152f0958d61125d9272ca3cc3f8930b251c9b8d520428c116b295749c2ecaf2dc56c1845456d286889651165284484ed3f4acd49792ae256a38b72ca8689e89fa5654c5187d29649cb295228e4dc3d96310e2ec498d532c2da4081859531a334e2885224da9812b251c55c16e104a19160b4890852a4704510c2aa99d15f16e5642ac6f5e42a49e8613542245915332a388a98bca8e334e099d13a534b69951f4112b694729521)
(k 8 25 0x8f8d52f25c4ca9732a627d2128e242c288733a5e4a5052a3e1341086928427652caba4255844a7e14254ca38d54f422d592fa152b289c9475446454d013c8b2f64f4ca9532de34cab8614dd190a907d4e4f31212dc08545051a76868322529594e4574448811525eca5855a7641c27d371aa24e2ac9da3227a958a684fa8e47cb295b29650c9d9532228188894a12b29a4f95b286284a98ab276a282ad270631e6a38559de30ebd9032ee156ac93729654c19481a761e61ec794e447d0f1831e6112938a39532968f8812dc49c4ecaf95326e2751f0ce32c798b72b22a4a2a1a25669916b585649b8d32b6544b895519a535392765152f))))))
(br 93
(br 97
(k 8 21 0x90a7a1a43885d22e44486855296ba84f4de9421bc51da916e2ac4084e95a13d55d9549451c4f4ad4644ec1c420c9d03a90d29a2049d106488a1179495650aa9984cd4b0de3f89d8504ef48434c7f2de2ea9283085551c34d3913a5282765645353d2742aa665d50f09d8832944785947113a5693927aa882aa7651ca990d29a21c458ea444a09390691c44f43a9222dc65445146544b69595540711dca52a21442c8ba9222042693d0daa2823d2109d244d5)
(br 139
(k 8 25 0x13a4e40b72549d17e4642294d1a4a285b91228a494a908d1042844eaca0a14945d1210aa47c7509d16eb681d48f8bf2ba444ab272ac847ca91941569c8a08ea5948c86524a5688884492a594328b33342724ec9794747c870951b71260b9392b248859d6533e0fe9985f87f484458bd95b57c6158f0b2a66614929de2b69584ea5eb281d2de484b889c95d6d49d85484951c52d752be56c50d5302f5642fd7909da725650d1434bccd93347c4ec19cb1aca8c84594127210c2a95b11f5b49d96f2ea3bc9792b17e4651113913b2325f4a2888aca9992b24a2fcd312f13b1d4699a933a5b4b092b1124449988b0308ea908952f22b6595452840ea929212564e414895116272514b2912464af29412a295212962749d91f0894e42fa99aca1434452f13953413a44ada22295945121464d5)
(br 146
(k 8 22 0x14254c45947143604691521529e82a4508d2409bd0af104284b7054a76a289e8db26650c9c9450a13bc654b720e14251434a5e13a4f5412ac11422cdb2f2274168d30ca1d43085521c4bc2ac7528e594a088708a124114a90a91941c82d13a0ea389392b41669d8a38308ce438309562ca3483791f28e0a4228b725e21c9d1472ca4648109da8e57c9d0fe1142d88110e3888d082124584690722a82ac9d8c2508599a620e24c3f91f22c51c978a3ac24ec15433a8211f28e57c408e26749793a106348d31163a84e9470ba2dca295b0fe22c0fc6f2bc55c8fa0652810c4ea5e51c9d89d8cb0f617457859102498371a62764593d15a2a491)
(br 140
(k 5 13 0x51d6509d4ec2a828afa16ea28d3038aae558a3a22999530d34bc4394d)
(br 153
(k 8 23 0x28e21e22c339b61594f4b721a0d5275212220b361c3549d20436c36c5f23eb185b8930652754d0b19262dd2f05b916235510b09874ec779410fe664b195922213a9782916e57c5752129436c972252f35e284b79831225944796134622c6130e2b44bd0708b47ccc92b2ac22c9d97b25e4ac598ef34c16e458449aa28436c8d2aa5442dd450b743436c1f94a0ad14a3b8cca3e354274ab9b64acab0a113a354ac947093294468ea1aa4ec504a548436c6a84ed5f29497a2213a1dc9d9a62983a8a915f2ee51cd514229455cab0a513a9785949d2c29d83a95f32a36ca693d15aa884ed2f34c1b656aaa28e4bc55a8a32a4f440d4509d244888d51546f)
(k 8 26 0x15a3a9162426a8a0b622dc4698503aa422ac9504aa42ca86aa5e15525e668c20692b29e817a5e4e8a11212942823a92f256a69a955c5f8cb1422bc779072ce40cb095925606aa4258c97a824ed4721e53583045a42d1987088a5e274659a32da584c895530e615512de27a244909591961944697547cb294504ed1f1de36c8794516e4592f4e42aa13a25e9e8cb2b6224d516e444654cd0611542ce2dc6daea5c4558a92f652cb694a544b2a82284a2af209d1849591f2a25950d))))))
(br 143
(br 68
(k 8 26 0x14758c5193f30e6944384f8492bd3909954c24d111554ec4b84c98e1ec08b614d292f27a5542a8972669c9560aa1d4a11850ca3e8911111392665699630a2acb19554342ac9d052ca5264228818de6942548b1795d4ca866aaa28e3a97e09f1e6568af0a32944384598e1112b4659562225f93916d59422c9d1394344cc7d5445ad8115328e57c9d97932a1392942b53b0ea2dd5d27a16d45ca110a2544e88ba6622eba8329969084e5472be54c9d9113024cc5b9aa0914f4a9)
(br 86
(k 7 16 0x2bc3d8791461551d5212b25d42ad651334f41bccb13a13245c658a50f65b8c709084130e4995d18e1fc10208254a7a154b70912642751714a1024846689918e2947522c6c41493b2ba26415945c931220fe4c89d19606524d3b18e14a5baca132aaa7213a32ca11390752941fd3d0a52dc2446b0914842c8c70c760525)
(br 168
(k 6 17 0x1ecbf16e8893356cb68f32be664a394b2761e4279870ca12a2da5f8655accd099274444c29331f42645949c85916e499333224f4aa99957455ccb)
(k 8 21 0x13b2ac22cb712f31cb58790aa4cc32a72b985293b2cc1dc750752bc4a8910518af07952c4884fa2e272888ab8f61468190f2944b9551165f814a9ca2e15eaa8993341392943912222c574755644e45493b2e6444999992ea254ac95519a2dd0d0a932c2f24a9ad0856a42e88111a5742a8668bf24431ca10c70992fc75063942928b58af18eac85b9aa1322ca7a30216e9c82fc8b146a392f1521f428c5bab20aa4285187d2425642d89726617e5594a12a5782055905faca92ab60d22549288514a1546b12514b4e49e9661423d8b882dd254e50d099156564d52764e854ccd06510a6042a8cd197294308548d2284b703ba4e4f4f313d2642665b9aa0308cac293d31c29424d17122444aa93d11754caf86f1572dc548b308b21c798528f625cbf13924e274af86b13e45c9b93d16e0e42847b33624a254cb2bc7f))))
(br 99
(k 0 0 0x0)
(br 74
(k 6 26 0x558cb0fe1e49b89f28e564a992f1e61a4508a51aa2fc549262bc69828c5489d06f55c8687f08b32d3315e5b85986d93a9584cd5716643481a4e13a1d481a2e16e146bea220cd32c7d05096e2a499)
(br 168
(k 7 28 0x25cc336a614ca95911e534978ab1652dc5291e308a331a4acc32be2ac1d5d50b76d497852afa504a685514d1f4c0995274294810b290a116499120b3334618d34f44ec558b7444214cb2aa13928e444cd30a1644088d2e257c4bcab0752645987f2b2222264c33021268c84c96e1e4ad4cc578bf)
(br 78
(k 8 26 0x2324295f0f2b297d1b60ee2148ba725b85105a2443e8a0b0265416e20c4594130228c85484302b2a9a21a484a903e8a52143b956081282618891224645508b0fa818958ea0a54e4908531224ac3e9aa1034e4ab95921a1172dc773022068c9662724ac69942041932b29612062cc3a8ab4940830a528d651562ccc698612c469950a61dca0861a1a484a68d51122a53b061ab2654ad022c5f90f1a4489260b43d85b9251266d8890b61d44b9031252b409124c4597e5186a8b710625c550348994942d8a31125643a8912ac5b4d327604b28c4949092709a4acbf0289225685b05a154558811066181aa99815654698750ab22c548970326a4488ad28405936d2513e0d4ac895869354b68d3276154af024d6511612c3c9590de2a45187b08a23465102284ca8618a1067204548993541426a96e1225793715934cb306194240ca08af132204b4844aca28c3c8a915a744699592153d)
(k 8 27 0x7f09f22c338611061a42ac2ca4589e95913d5145108b18c55952444ab8612dc61c214b728c2ac9106711222c5693214b2dc3a93b4943e86547130c2a4d50519862dca101d49f16e30cad15415ac39251de27c9c9450d22a4a68991864bc418a325c4596b2964848896e354309af30627c388890762842d85b99636c9d87d2562442a87512e3c84fc504750db25c9d82d9164841fd1730c318892c6354558a929445c878db0de25c6a89910f4ec55843d770ee5bc2b8b70be1bc5fd1730c21ec393b3bc4f822d0f58cb3)))))))))
(br 129
(br 143
(br 139
(br 153
(k 5 12 0x2324e46c855356574668669212aa27c4c9164fc5692d0cd5243346b)
(k 8 29 0x9ca964fc254a58a11aa27cc515a21c27e5dca5122264532be2b43b8a5a0e9c8a5af23cc33e598ad50cb48678772d23cd590ad2a452d3709155415a9fa322d6294af2fc296b594330e6382a4568a50de4595f2a629c578c72da51c9bb3619561c579372c6bd8564a52aa224489251322845684c8a713e554468af1162445089d1aa598951ec2442fc2c657cbf11617ec894a285392de54c8c97611619cbe88115a2cc4994b2fe176a195328e2b24e8a91391766382756d33cca867aaa3cc52ca79aa66d21013cbf0ca564b68a74fc908bb12a51d751790af4dca488512a264b28f32aa5ec5d99a0bf4fc538bb12a334a397712150cacab60a5254bb89332228e3c93f2e2594488c727214a13a3cab24dc2eca11531aaa58f30b315e4f8489321aa484a590e0aa5684c86384f95a498499e65cc59845a722b69b854c930ee654448cf1aa21d4b14b5ec4fc199061aa294bb2fd2d))
(br 121
(k 7 23 0x14a4e465ab21169e8952f6628658d513e28c5296618aa985989133c4f8a713a578629521aa468a553c25a354950caad86285785098a29423a9e54c4b88b15966c7b049ab256c2789728e294518b601e5594e49e95b3155d0cb21c14e65a422ba3581cd4f13e5f867813a2da6a5f8a30ee62cc08c52ee53d250b32641ac3369a916166659213342cc75cbf1525c449977232484628994ac27aac9394cc24cad)
(br 103
(br 154
(k 7 23 0x2442a86c96613c8b10624c0ba598834cc3584e8fa1242ec9083a97e3881c4bb25c2cc2a53328c2fca799a1122742783910255c468953565ec9f16b1222741c95e091274ca97527a155250915741ac6694e17e5445493227a484cb0950fa484518af082574658f607d15214cc1ab20fa488450f62fc358890c2264d5)
(k 8 26 0x1a4a71764fc658af09d4843594b0912fc22c5f8b30e227a5d95b1334845cd2d0ee52c2146b040aca5f4a72a427429c7912e5e435a9236428ccd195234598de1ec2894b04a104a48592a21d44e8cd079314908931021c49509509f92132ca895b24e628d9122152bc89d10e27a66849cc528c12a4589d2eca5a8e1842b2968fa1164c8578c517e2cd5d05791625cca8710ee5249082bc9708b196d78992bea787b13a18a41887121334a586287730656c418872964846692613d22c4c97e2962fca309099aae85d8c22424f49f92d19a998628faa986a83e98a574a584e895564b286114e4cc598d91329c85d8af13d2a525))
(k 8 24 0x334b6916494a792b0b625c5381f852ad64592114e6285129e264126578d6a384ca962a41941b24f8a30762bcbd95b14a9a94b1631ac2d97e13e4682fc5199a4385b47d29e264258a724e6384c8e603e85498a4587712a1b2358932ae1bc9f10e2346383148b10e2fc968c729ea985b2b629d590930893144092729e3649a88d12a2445089915a3d8b88a72ba4e45f8a32d62e29293332a5d85c49315d27c9299518e2645f90614624c4c92b0c22a42d8449761592ed333540250a2284488539523554708d1f40fe578514d46c84f4a9066544a48cd14e284518752964dc9f98a15eca84a90e4f93324a2eca99961964d41bc5313a264b3))))
(br 140
(br 103
(k 8 28 0x11645c3294f2e64586b13a3543c92d1465cc4995217e4949724e02d3541bc650f60f430845082514439660c48b31a5e43497312e23c8b84d1124b425c6f1741452cc478db2a45187b1aa4c84ca7e16d3549f0b79aa3e84589d2d61ac274a31225748ba8e2b214d2747d2ea5943588b0c24fc4b84d0821a4328bb28a2ca489862665141a49d2344b49092512e27c9f9961592cca703793a28c458969521043e88d28a224538912bc2cc5f8aa14f2ec244bf0ce4fc244790d620c168410aa2044684e95e1f44499514e32c750af099514cd1270ca9474f48b87d29a29c0b699ab259c565211832fc1e4a32a42a8cd186112578498f62762f6538af1461f49d314594628a313233551)
(br 98
(k 8 25 0x2bc5ad1708b19620c4d95317e668a79174ec7989da9620433451a6630c4dd5924a08baba49c9da8e54cb495913a30cca97524a908a726625c698c30c628c595370a31acba84d97e136668799120eea5853d651ec266a993b49495921294a68f219a45cbb14b14614f0815955925652c169171652fc0d89f112484a53541a4a684f9129e8a58116999172925291228a9594d2ea0baac844a422429285913a0ea6188b97e1129e89d9761862888114e49818c4b9470c324c4d8551e4378690793cc3ccaf13a224668a387d27c18c6112119a8b94b2141b442889099916484a515910408c510bf266348a388b15c294295333cc13e32a6e13314c9307994a2288b86529a24c514a5042408b293d28a534371c51bc535990a31f44f525049a4a0b4a28bb29e534a38f355c4cd2b09f29ca9)
(br 95
(k 5 16 0x24a9fa5a484879372863cc6d8710fa26466917256514548a5)
(k 8 28 0x275330a394e958db1161c49d8a593b2ba5349f8d50fe478274a526c53499121654a2827ca524c5645389b27e53cca9454f44ec770969326388d16306d0fe1cc51a6e19cbb865242668a38db22413e58d4712616cbb88d2421ac8b8672a41331021f4488a7274388990ba4ac4394530c498c722e2a4b30529866983347514a6d96b25625c418d351cca9650e2244598a906a57ca98f327627c2a8d52bc146998670c32743787b12d13a29ca914721c4cd072ae1aa1aa4e95728612d2749132a5153d09d23430d171334ac3543552d29a4f521099a56669769e9172be5a44593b2c2574a493f25654463852ada21c448af13b25a5d94b099274274b30ea2a2668a3a422662a95a0909769e8cd5d41bc9e96b0bb36c36ca909d23c30cb30fe27c4998f26e4fcb78af1a631c8ba4a0ad1525145d94e55c8390f2964fca192d2424ccaf95324a354cb))))
(br 131
(br 168
(k 2 2 0x27661935)
(br 135
(k 5 22 0x2924d4a2a566197d14a2769c9590fa2344c85f9b25dc4cd530de21cad8cf2f25aca795d)
(br 139
(k 7 37 0x149155294d7a9e60d212865a44096f30e5d95d28a26ca993b0f21bc6bc931734e49f8ada4a2845f94b16f27e6286293e0c510251c9d15eb288d0a997e4c8499211324fcbb9394cc204629a61474846793317e4ecc30a52664ec4686f15e1e4b289f29656862939282638315250f64ecac95b18e51cb996d28634ca796719e234a48c329a2845d8ad12a6c89693b24a2645f93f14227c4d849a96438cd)
(k 8 34 0x3588b02cab59165f8619461bccf0a33644d52b0a31526286293618a1f43784fad62653b12a23430ca11060fa3d94f0d527a20c5f95e18a5284f85498333d3304aa6a668b595a18a63a6a33cb39570a95acc794515a20c4d87b0fe34c468cb18e2bc5086caa62943c86798a13eb18a0a7e21c4f46792618aa594f1455dc30d3314f2ec4f46298f14231c6184c8c315e2e87926628a33c2087d28c5ac4c95a0c359ca513352d3b494a3829a4e89f1763345497f4cca587b2c621c958a7869ac61fc2ec8f17f4cc3785d95a2a453c9f0c332c4acaf19aa3861ada18a535270489762a4578cb17e27c628ad2da54c66a7a10e4ccb692732a56c4e9532241961522748b0c25ed471466549984e8af2da299871333142a52508b49c22c9f2ba334618ad97e1524954b33d21))))
(br 172
(k 7 32 0x48445d331663646593b29a14aa38872824b44849994e43ca893d4dc484db11a18a6a896a9233c6189d8cf1665ac8ba1e56ca9aca17e6a88d2fa19ea694f0a75242cccd27e2bca197528a31c4f94718a504968a52429385287116626e538792a214a638909a63546586c97e2346d92d18633d110c314e9a8bb)
(br 136
(k 8 22 0x28e334db2be54c8b8a50a527aa3a422642952d21e2cc334d91174fc3152712d30ca8849d4d27a4b461a662664d4439630d51423348796b266a19472ec17615a6193513e2bcb390f1664dd3d2661f44c8a51b245c93a761653149394752409e93e628bb0a343c8b1a632c9086284a89b15a4f8bb0f2a78504a787d2946113b2cc295330cd29c334992ce1574f49394709927c2ce87a661466c93f29e61848466a8e59c9f8cb18627c4c8a10bb19a56853a7a4386197e13d3145786c99a264998971a630c43899a422a22ae9e9661262a2529122fcf34ac1469695d0aa55c538cd21e30c9a9330af314cf)
(br 168
(k 4 10 0x16d274449811b22943e861a7253c53933)
(br 158
(k 8 35 0xa92d25c43a95529a1e5210823545088911a254568912da364628916549298b1262ec2445da76364aa8d4a925a4b69391555c428cc50912145689aaca09d2454130c06f21e618d2234499651b62aa504929225c4a714124a554b29492e256c4596737a5b5530db33443d4b09a98549ca693b122314b89552eaa38879475e450492848a8e4ac6a88d50c4d49299508a4e4c29552ca52c6c89f11a354b68c557426a9393b26427c6d8c72da494af89297e314a996529a24a9d88d1aa3644ca6e2829682042052149c484db1963145d9530f224c9292d4cc9f86d8459471025744f8a715e30c5355514d49c929222762ec4887f11229ca08456a42753704e9aa998cc8911534cc9b95d28e33c208a69524ed350af1662845515a19e2b44f8d333487849d211aab68d9067a4e18c5f8811524dc4f9651e61a4999253144689953ca296b)
(br 135
(k 4 12 0xd098aa48bf4acae94d14e21cad9791b633ca28bb)
(br 153
(k 6 26 0x9f4aca38a527624aa792d1024d44a97915a224584cf2825745495528632c555370a73344b44959928e5da42524a293f)
(br 164
(k 5 21 0x1b24dc5ac3ca4a2fcd92b621c57d43366504448ad11aa58a725a51c6a92717633c4a8cd)
(br 144
(k 8 24 0x36d3717e37aa198b16630c5695705392d10e50448a8e33c4dca91662b4574d50b099e4e8c360422ead9761223aa4a3142a99d1aa2145089b286254569910fa224dea7609aa4aada4e155282a399a0a698a2ec6a92751c29da12fa6c44985d89315a5bc548af17ed18a39221aa3153b147504669251e69589d8c565456ca194f2ba3344486297132a53d5525abc89291726e143494c532a26e9d9751254b457d3509293956c9b8c527493991294050aba584aa9713155b18629ca094d14f2ed6d)
(k 7 32 0x16526e16b58c5953f2b65ecc598113f49c0992fcd95142f65fb22555790a956cbc97e2ec6393712634c3d89b15a2bc4288d142b489f8c50aa58409eada8a1ecaaaea2b69682eccf28a2a4ba88d15e27c3d8a5136a08812765bc2745482cc6b30a34c27c5997e0d6679b210e63835ab626c26c8116128456a962b659ca296f5c453a4a13e5c4b78cf28a29ca18f253416b294bf13221c52ca19662b4aa8bb0bf33c9d92d24e29d3928e2724a8cd))))))))))))
(br 121
(br 134
(br 98
(k 8 22 0x12f16f1911bd392ba544af14614a308870a32fc22e57a7e23e5b8810a330c28c99838a964ac9f92510e4589f88b88fa722dca29792825748b08b2ba3984594615e978a09491855145152b2a21563993b25e998448b1a663799a29c564578cb2a24ec2569f93347c9791909b97347c9792b28cca94d0a30934ad450a5057a8a51a4a0e628c5790a14a4088c8ae95e678f222e2769292b29628c29c9da662b26591f2a419a99853caf19a95835a5e25ebc96b27615eae93f2960e63094155d5d29e274b994d2721563592525632cab8792765448c89794622e8889292f2bc2ac871452a25f851986564d3)
(k 8 25 0xb32ae4b45284c97e4d499a3e0af3355b1592a433d251331168c8ac8f636c4d94b04b4db4cc518999265b4a295919a23e19ab98bf0b65048889b2b64944394b4fc56caf2dc272669330ea244b38871362fc59a2e0cd2bd3b2fc9285d12a12cab8610de2044c86b0f651c2bcdb12229445ccd2964cd2f0890af2dc9a94d11756415e4ea5e0a32fc7528222ca294b12e2ccab06d95e1165b94e0872fc4e8a328245c9294511652c99a5613a69847ca911f4ac5399629629cc3))
(br 136
(br 143
(k 8 25 0x13d364bc95d0e25798113f2a249d750c51f428d5914e2049c91645ca795714e4fc28d4926a3069995d10a5286c8f21126585291a16e254ad06c91645c5456d196358458629464385b8cf2cc18a4a8a32842662853d2441229e96d0fa55c938a51462cc9704187d53c9989aaba5944d4a512b54413c9593214a594a889912eb689e92b0fa19c4b8af55c48814a4c93329ea88952b43644f4b72ba26eb287d2b22ca4895b1961c452af226a27299a4e0c52ac214ad2ba5942b4a50a314a4887d15e33d4905293b2ca20446a9e1fc4391716e2ac498972cccd0ad14a224c38aaa2e1344cca10ea33d2115727e20cae85b0e614a3e8ab8f631456d1715628cbf)
(k 8 27 0x2b65449996529a29a5b9431422248c83e8a50e25193d3143c8485332564f49a89524e53ca711a16e4c89599609f1372dc9d8cb2a24649687914257ca78c34cc938892b40c34f42688926e2646da6649c3a8a319a4fc910ac99628c4c8a11a65b49d92723230c970930e2544c48cb1b61e44888d14a45c4b95d15a5949a92125a2645b9192bcc527a55c938910f22344c8a893927a534cd2862ac214712ca1969a8629a630cbc9632b225649c4f4cd4dc1d452a5a19a49c9e8a32f632c5596e21cd90cd27a5985289b89f27e4497e19a314ab8912d65ec9e8a72b632c9d8c312e2fc5792d33c53c34ca711628cc08ad28654434d3b2ba15e2ac56a7e4d4909632b233d55))
(br 140
(br 98
(k 8 39 0x1330fe23ca528c6789b24e0fa4f875065214b38390de146928c316e2ac2ac4f0a329c47c590c229659ca690209327659ca91ac49c7b11f66415293aea23e29d5112753c29d1708f95295858ca324a154a49514bc24d570a318325628ea591f4ccab94f25e1bc8b91208226644a7a0ab49c958a329623c4d8399651ac28c9327622c28c7d0aa22428cab97d24ac093a15215d47c9d9451865190e1120f225e5590a25e24cb387f29414a449462a62254f13332c3b8a7892a5e9d9a608b13662c4bd512521f4a2a9e32c559870795ac53d3b1514ac5183ca4a252ae85147945caf0a511223c4f89d24a52c3089294630cbf)
(k 8 28 0x6a92f2c622c9584ecab9522fcb188f996214488552ba22427cad2bc49d4b22e1221261549092e9988f8a72ac47c958910c22b49288b14e4cc9394603299e04d29658d6513e24e564db2ce485331330d424ca30a283f8829990a45c4cc908a347c45c5192d2ae47d2915e5496e4cc5794329e21cac92125e8f87b0af36c4d97b0b752c2247507b55c1b65792617e5588f96622e4884590a15e6a8a712e4eca509310227c978a734c21c4aca52c622c698bf296618538591664a4518ab1524dc3b89323e0b2ab29e85646b1592c25a52727aa58ac9362cac094d13d5b45583b8a7112518a585a25a4f5252dc4f49694d23e9097509f10216c598a73544949398f1669d8354b312d2dc3b8930932761f46a91f4cc2a89733c2762cc8b8a749caf09905a494ad1474ac51d2f05196e438a194b25630c34d4f14b45c928cf2fc9d))
(br 147
(k 5 24 0x3159715aa594f0f616c95a4a26c558bc8e619cb38af14b2cca69392de50c294cd2b24a49992f)
(br 105
(k 7 21 0xb593e948d952cb70a52729587710a2965089ba8217ea18529862acaa9750a58bf3143b8990fa234488850c336410e6c96e12655a4a0d64dcb9929136554a392b14b2fd2d06cace58ca70a48bf4a455a5e17e1534a4928ab1266295e0d214a27c931292bc97885156554cd12b2962ac334b74cc4e45bab20932fd21)
(k 8 38 0x2ac2546c9391120fe4ccb6a4253423d450952ac6284aa92504b708b4a45ec872ce4bc48840a5258cd90c227e44846af62b43a84b1261942d9750e61ac27d3708b1fc9784dc8b27e9984c8c55544cd5b29a2664fca394d25290945122504cd1291ec4fc6687f26c2bc47cc5156b782e6578b49562a443ade5d45692d13922d2b0ad029862a7e53c949164ccb70f64ac4a4a928248448a9603b8ad1365fcb291653cb714b0fe1cc3e8ab0d626c979454fc27d7723e244b3a4a06115a555332fe4ac929690962344394e10a25e579aa1ab4e429d2950c25a47c254ab2922453f2be4bc26d4f28e1ec0528eeb195e12c3091215615e498b70f63984da6e25a3585599a152a1854a964acbf12916e484a193714e2568f96614a2521ac9f9430da484439165ecb78ad2b626c55894a5659c5f9332b229cc3))))))
(br 119
(br 135
(br 99
(k 1 0 0xc3)
(br 143
(k 3 3 0x3296e2b24593b)
(br 108
(k 3 4 0x24ca785399a4f4bb)
(br 109
(k 7 31 0x4ac693022cc869592aa5148c88c94f21a514a513322cba9761e4468910914f44a47d13b2542749912926c14f4a4bb2ca2643e93714a5084e9aa1862845697710e57c4c88b2961dc3f88926e2cca314d13a4284ad3b2a42cc9493f334292949830d64dc428c1a665dcac9632dc334958b32c61f4af05b84495e55c358752761fd291261165d84c96658c4ad330fa56486ab60d54ec508690ee25cad8a915e93911)
(k 8 33 0x28c5b879146544a6a324e4538992aa53c9f89998a5d49a8518b714e9e9571190f29d85d8a54a40791a49d0e21042a98128a1f4498911342dc519572ea2d84ca222de252c196d2ae53c9f9632224ecba9426182ec5094b4cc948b727e26c5d12e2a42945088d1324ec5b929222568af04cd3d2b2618a12224dc9a824cc34a4ad8a496e29c519660ad14a284af94928a4cc9d851a6a5649c91730d430a30afa66a58bb11a264ab91115e1bc9eace2562ce8b92a18a59c4a88d1425646a93712e464548a52ca2dc9d90e0a52eccd)))))
(br 139
(br 67
(k 6 24 0x53c449b2274a514e07b5bcab27613c338a9afe4bca392b11a264d30e626c478d508512251c569862a48f8b7)
(br 105
(k 8 29 0x792522962844a97b30e58c284224d912658492af21dcbb0a12224680fea78a1364b302794a1fcc392114c2548512919c2d61252952952c9597f2ceb78529474ec4a49092b2bc2944993616615e4a92f27c13e214c197b2c6a28b3286484a593b3344a45594e12d12b24ca48a11662566c885294575434cc296184b3264a529e1948c9412725149687d2b22443f9492221424995325614c4d96f1111e4558a713e5fc4289930c12911a3494a2ac52cd914b2cc5089512627c24c598f229c484af12f2649d1291b2214629251454ccb183334e5fc278992864ec434930c527c54caf14e28565)
(k 8 31 0x458594655cc1cd192c226c3642b89b2b42a4a10cf24433c7f13e264594d50b7275330cf4ec978c504eca519cc996f2be2acbd88f9794bc3986693b54c47873525252664d595f25e52d430908ce4982752f2eacf87f16e2c6529062742948fb2a5644887f11614558c468d96145154b12d2c63a88f04f2b447c909020cc58cc512621a50c4896111652c628ba5544b56511f2864a85488692a6792b04f334485994cc58c299912f657c23e4aa660a6a589d2b24e4524b7156495872ec27643429966938a186b1362ea2663c9212522849294f13b50c9d0a11044983c99e09d94a5d9333142943c95a0a12945d06b2644cc4ccbf8a12a614c3d94f272494ad93a266a18ab19e3544c8ad244959861763344d92926e5cc3c92711e2ccaf)))
(br 91
(k 6 32 0x11917628cb993d13260d1f1b652ca394f2aa4944f5992720bb25e8c8a74b4a29871164d4a094d4cc43899a52232558678d912626d371334845085da224fc578c3)
(br 134
(k 7 32 0x25a52c8c94f2e61dd3319e618252ea10433d5911a1743c8951b23343351f12e224498c515212a55c378c511a1ec9c947152274a592d14e5d4bb15621c4b415d2eca49351529995f2946c89999e15b29260cbb222a086daea1f436ca70bb3344386d95627c3c89924e9781a12cd274cd3727e2664445392529e2148c88713e3346c9a62bc34cc7)
(br 89
(k 5 24 0x8f99e2ec1f89f12e31c888af4ec508cd09924c4a8a32aa1369b95b0fe53ca18871b629c6c8d3)
(br 99
(k 5 16 0x315110fa334508af15a2a43f88b24a52c5389e97656c9b91f)
(br 155
(k 2 1 0x958ad)
(br 84
(k 5 23 0x1b64b4a528e978af0a2534678ab2ec9e88b23e5945388f0ba1f44c93f24e2146a8ad)
(br 143
(k 6 28 0x9d95327a51c67975464ad9352861743d95512a284958c50a50cd4cca18a118a1743cad652c9f9270ab2bc4c87d1aa27c4392513319e2bca3)
(k 8 37 0x4cd3b53cbb0fa49d2f27e504a528a4d44a9550bb494a688713e264a588b0fe5bc29c9da8e1752ec9e93a13b4656509297630c51a5213d2ba9993512a55494a42176ad85da8614e6a8a11b225e628286888930fa4944c89510e27ca528a52cd30554bb1422549aa7628c4e88b24236c50ca72a652c4c92924a5589495e052aa229c5089d1111bc4689eaae4e4bb1aa21c2ec8b0fa2644f89e8629461e44c88511651ccd8d313a57cc316f4a430d3f24a1469986d96d52c2ec4a45d9b6668a389f24a314af16302ed2d444abaea21c4e8a1a5e4fc18a4f44e89558c5457534c2ea4f4aba229d9810fa27a4589788727ac18db13252c2952915e5dc9295614a19a4eca394d2ec438d551430c14662a2293851c4298a1422c21d4a094a618950892b4ca93d0a7354314971412bc4e94f24a4cc669294852b0c50a74cccf))))))))))
(br 131
(br 105
(br 139
(k 8 23 0x5b8a79762fc509250bb2924bcb488d12f4cc54cb71162da55877242948a39211652dc438bf4b41ab102529690ee5d93f29e5cd4b0a131c1fca598f2562541a8611361b41b58110e1561423f9160ab24c9d07f2ca21c5f9761263b82f8bf1766198a142594b392d2964c83f92f2be53c6390a0529762444d885524cd0b09495143229492b08959c5092f54c4e8a49765649092d2bc28e92a960babc8892de16c3d88109d4a45796e254488bb12d12b2545797f0fa494a50bb23421c9788d0fa2649f85b25222c4a8af2565085798e2b26184a8bf50c4bd3312f11614a958672862044bd2914b654bf88929a5649989d0ee1c4428bf314d9)
(k 8 26 0x5297627457cab1750a12ec5187730c5dc930c328ec78afa560fea9861953126142528aea8e1bc5198a2662dcaa98f2563145dc932a61bd2f0c325e6389489494a2ecbf05d9862fca38a30952dd3d06f32c32c3e95e17e13a5b85f8c52ae4b4af8c316e27418cbb294468518a14ac53d8115f18aa585f88d2441f4629569289f89d0b74cc9e93209d16e9989b29628a5f85584494a5d95709b31c31caf0631161643094f3144a4629022662247719618a2949694d25e4284bca298a9e8528990ee21465889245190cb1332ec6299a095a5e524478810ee2bca69592a225e3597615e3787b19631c5f8c310e15eb289996e18a668b2abe8689585f9331420ee2fc4c8a152c508715143a88513a498528bf28c3e89713616e5785798e32c294bb12216e2fcc30c315b4bca594f17e62899b020c328c578a394a95a4a254b69772b250cd9))
(br 76
(k 6 24 0x3e9562fcd92fa20427c7728c274930bf2944d8559aa21e4382fc932b45098652c9788915e2548f8cd11a2a45b87f)
(br 101
(br 153
(k 7 25 0x6f1466781948b28e4ac9f27e2a619d2125a5488d058c9086f33ca925443ca10bb2a61bc4f09f1ac3a89696f19e5349593f13f254909531425585644088d2a61cc339631bc4888b2b4d528a4ec3294d0ba5942286124a254428890932842882d0aa1d46c87d1222347906f3342e22ec511b23349a90d24a43c19abba52252a284589309e54c908d93066784596327e665471562b2a096e10f18a518959b233cc3)
(k 8 31 0x9f4ec314a693f52c9a92d2a4949990f6284638af22c514ab04948f9524596e18ab385589126a284948af1163e89d8c214227c6f0578ab4952b0a121c4acd503152b43cc30910b76046195a25a08b3145194d4ec5593910e2b4959832ce30d6d0968af31e4fc27d2b10e928c32522245689296e4d46aa8219e14651cc516347c504d51424d461a420c51aa2b48b28a55c8798310e28ca3953272232524468d528aae9212824d55914116e0a947c958ad15621d4b12b28e565212544ecb18791862424a95353c4ecae8ab0a352ccd))
(br 97
(br 103
(k 6 15 0x438b6314af94609a93a51a6624c6a86322e1332749f09d54c24e4e9192f618cb38d943c3487702d93a558bf)
(k 8 26 0x276569592d2909631634944946b13d5fc5297624c3789f21a12d252484c194757c4f9462ae4b44849361c2ed6b0bb29e434b1ab60de14a28c9d0661041e44f0ba6bccf828d3b364d592129e9389394f54c274a395308f57cb284e8de5246c8935bc22c58c6c9465f850c9d12149c488d912e9f8459211212ed1713925224e31cb393927e53cbd9571b224e568b71769ea1e24a59c62887a7a2ac569470974fc3145197e1762c65194a18a4282950f15a4f55106949c25a5fab61494f46a85da6a2949104f946147274bf22e6ca5610f28c244518b7564ab92d1293644f45f10f59c56462a9e45c28c9f16727abf89e9aa096ab2518912b40a31e4a51222046a8ba2b24f44d92e1462744b9292ae4b4a38a522e364a117f2ac59c5fd3d29e5d80ee5d85b28e3154f25624c2f89f0bb25c518ab0ca93a24c6f07354c2ed1748431427a358b70f24e89ea1e5149d8d94fd33))
(br 153
(k 8 26 0x2ee0ee33e31a5e0c6b78ad2acab94f13b58c3f84f3062ee2c6d189d19929a2ac485411dcb3824c63494b7090999306494ab19c18c55855ace6a8cc9631b247c3b12121e47c8b11f0835ec5583b0b70e4298cd0fe504ab96f5ac0c65ed730b752c4189708f22c9da8e0ba254095274a0b6e3b87509492a4989e9221166a9a30952ae9084e956152519671670d51a4128331461746c9451846699e4ac3324849d963096ca8a591a066478a5b8211ec19671875fc354968c39525746c96533267819c5685293a328b72aa76c558559bd2865545fc835046d44eb5e122478aab0630650896a9223ecc8a59b2978a5963335172ec4f88f8fa05b19a2dc6c8c51422c65446c94a13a58c9308b19c232a493b354364364b74b42426a93514224c912565d89704ea5e1fc9f94f24e43c519252b43e89f26c5446f)
(k 8 37 0x13a25e34e928a1314bd92d2862b449c8b13d52c2bd0d2a20ae8f862a2e55c45c5f95115616f524a8a5e24aaf8af23e22c6a94308bad6bd88b85f92d10e2046c9af24249447d4b2be0c2518a59160cca527a545632ae43c4bc0f64ac4894614cb397f1064bcc98d189725251c9315e4f4c183b99e9295911f09352c8b11f50c18d4f08b3549525e47c5698b25626c359a332666c478130460a43083308628e47cd514b6bc66c3714b61c23ee19af18c20cc712f14ca18ab45c4945789299eab84aa1e9d84ac9c92a4a45f9210cf0a525e57c6c94915e5ac9da56a09792ba4657316b22e1fc5790f12655c2e8e65d8578c791712155cc523e3782869d97616ca692124e5e44d94f10e09594a9c90d11e26ccc9750f21fc579732324849fa2e52c22d530fa1bc5188333426ab988119a4f8b7))))))
(br 139
(br 105
(br 108
(k 8 32 0x3565bc2f9732f65fcaf93f2c616e4f84f98e29c5789496f4ac4ad412a604e8ca5b92b0a61ec579431765f894b2226e978b297928e1e4a08a5a5260cbf99125e1dc5f87b2a6a4895a7608716622cb70ae17cb095332e1f49f94a5e42dcc313e51c49845ac60f6628ab05f1ac488bb52c97861a5628a2dc2a86d0ea4aca789f32a2ec2647d15e5f851c528bf0258d212a964ac9798127458451d4b4ed250bf30a59c958671495ac52d8312b604b89611451e4bf9692da50cbb9650bf4fc50d5d1434ec5bd2f11a5345ac955d44e4b094f2925bcbc9412d24eca9ab226e2564aa662c21e4264bf2ba5d51108718a31c314931760b4a28a70bb4cc2087d186296254958b314b2dc6b05798a9d85d0b71e44b4a693928a2ec598af0fa224bf11a2450d)
(br 148
(k 8 25 0x3154b0a52fd3728e504232c2979126644c684952ca552452d672fa534464a495e14a29218a2cc5f94aa594725e2bd2508b14225ea4a8609f0a153d4b2ee464b996b28617752cbf15ec08a9a4216e2bc5954911a2accd0a59533569289911251c409815142922bd25119314668ee0c217ea79470aa504c88cea924bc525771535143b9214b417ea492a0f6232b5890a861dc484a10bf2eccd854cc529e5949c8a716627c3b99b176668ab0a55156d0cd1262ec4a92f28a285331432be2fc2bd6b25e28ab19413225b454ca294b4e41744c8650eaa68b9a6625e928770ab14b2343ba9230d2b)
(k 8 29 0x50d3312b09d52c308791025fca99432662be14f46438a6e2ca4ed3913a2323f861031aca46549282116888531330ba958a594226e2724654713a20c508952bc26e3da425288514e628bf89593e5992f1332422fcae94b28259424252a5a2544685d2724bc12f1c533434aa852a92284bb0a5a1a52d672e65fca194d2ca554af92b1165645992112228424d370be9988729e31c578cd19c0a712a224852ba5349c9612aa9992b10e4b4908a511a2fe59897a86166488c71190ee57ca192b2ec508af0f65581e43154f24215e9d9672944884daf21864e857a8a234b78b293e214598a713b2ac97a4a0349122a64e87b1765288d0ee2bc498550b294e21c9690a14aa58952ea112a285dada554a78a124a5b89b853a324ac99)))
(br 99
(k 6 27 0x66d6f23e52c8788f10630c224ab47c498d91aa17c878cd2c253c3688510623c4d8f61760c6224a994a1b44783310a2a44d95a2844bd8315e0672ec4992d0be1bc579669d8528f22425389f1322fc9b929)
(br 97
(k 7 23 0xb727428e22ca512b43c568598ab2de4b48714f4ec4f84e91e0fe57c58d291ac2eccf16ea582b5252565f822d2525a4446789f15a29c358b728e9f81a496a4e2455905bca1a76276ada4a9081e54313b12d6ad1919e54c939952faa59212822329493929a4e8909761762e8a12b6554bf8d94cc1562949d087266444559762dc21c9587f0ba2ecd914b2661fca38a527e4c8cf14e2fd0d)
(br 159
(k 0 0 0x0)
(br 93
(br 146
(k 6 13 0x52c9788f8b31614849495b30ead96b2ca1ac4194706747d4b29452cb197e23c2566c95b2ca2728fa86242678b7)
(br 149
(k 8 26 0x58c28a559692ea26cada5e3345985d10d20447c870d52344649483f142364c08bf0fe4b54b0a29872ce52d6f097a8ab198d1165d4968a4859a968f89790e0f65f89694b2c65848889b2ce50497ab65289793b0a6534a09455ec4e4948b1ade2ac4e85590e2525f8a5ab66241dc811190c65685fa5a4980d94bcab102174a79752b6116af92d29659c56da712f1ac4bc871661bd6319c52ca51aa23539232284979673025844bd450d56aca68c52aa4eca09530cd444465972eaa1852cc08d94a486919222c186685fa965ecafa8e0a4aa61ccb093b2bc4097521a50c8894d10e0d64595543c2c66684a90f51533)
(k 8 29 0xa4a662fc4cd4b0673345d5692da242464930c5155492b256cb592f15a5fcb398313643c968b19590e25f4575214cc6d5692945249997d2be5a4ae9aa15947ca492d306a78355192222769695d152678a485fa1a33cd933c668932ee62cc384f0de2bc8797f2b659cae88f12d4cca788717eb2899ac22ca364ad9335344b42553316748458d492b654ca7a8e29218a0ad4ec15aa49475fca50cd2964495f47c4d8cf1aa2fc4ed2129a106a7899aa658496a722b26644d965306584b394729a52c2951919a5b8869390ba204548b718a35419d210cf444a694f55430e04694ab19654cc4a9551aa8f88c93a242af94b11e1fcb694f17e1654eccf11f6ac555991195d48794d50c0d6968af18a2a4b29631165d44395919a1634cc4097515e8c8bf2aa284a794351428a2cecb89337651ccf98316e584a49552ca30ea5a6653c438bf50458d29)))
(k 8 31 0x4a44989911a6444289f1225d40ee254af0cd4bcd913a1cc5551f12f2fc968a7286116a5837a6620452c998999b25686294326652cd50a521c49c4996f1632728f87119e2aa569192521569591619c254af9410b62343996f13ea59673324b42dc9914219e2541ad5914a4aca905295290a662660ca33cd913e21c3c9551421322683910a242cc92d0aa4884cccd4ec47d750d92fc252528992bc0fe49d3321a484a79630e633c198950f65d4595432762bc9d1272869284e8cf14e21cd52cc1228c8564cf30e4ec574d947c8309ba52594ac88b0a5a325b9112b629a4ad0d2ea2fc33d3b10d5fc4383644ea523d85f9aa8781743f89f132274194b7242156528489aa19a5686711e4bd3315e2fc928751422526288914e4d947))))))
(br 151
(k 7 25 0x15b4f4a293244493959122184a893517e28a294b5a524cc5d899a32132a5856a9215e27a9494d2724649f9754ec1a94ec4c87d356674b38ad10a524528a14cc9d1b22a26282ec9a94d2aa514d5a664fcb188518e2fc5495715e36433c99434544a713350c2652b)
(br 109
(br 148
(k 8 24 0xaf27456c4c96e1545b4c311628a9d830c550d22a4930bf16ec08638ea1121165785f9262cca594a1423061265f95e2cc7d0579124ca6e52c5699132a2cabc9451021e41f54f0c22cccd04596e116568af0ea184598c332c0b355c32932132638c31961123eace2f215425c6528a27a6699e2964f49d89d16b5b4a2a922922bc508cb1fc2b44e48b14624ca58cd1865d86a8cf18332ca48954cc1262fcc09450e6126519861bc24cbb11229e5484495a2ae186c38a32cc2e6b194f4cc5145d99a18665a5618e0ca4c88927e134294af05d912548b292727e30cbf16e14a2dccd0a51dc15e44a9e0af294ad0931fc53cae8a316e4cc598c306a1543a87f17628a66a920ba2b4578551861d4669961762645b8af33d19)
(k 8 25 0xb189128495895b2a1a420c8b4f43b8a515e2645f8114a514d1669593f16d0d24e88b17e2a45fccd15e31c931635545248c8cd43412e1328ca66a885451968c594890b753c0a514261a560ae2dcaf89daa2274aaa662568684595e5d832c888cd27e254a294f142434aa94d29299af223232c5ba6e133274aa97527e4ec5795106f2ec2ed4521a32c638bf1165e55b09a90d0ce57d2b0c3464658891523e82cd651164fcba9570cd1264c86695e5442bd352922fc888bb2aa6783495315e4455d))
(br 97
(br 95
(k 5 16 0x2c6364ab94918a958ad2ca5642d92716e294315110d22326790d)
(br 140
(k 7 25 0x13a14aac8a5a5257d331592b424cbb0a5444a69572965acd0851ab25b493851a7a605650a52b43e89114b2642758d059acaca94d4ec21a52a5614667895aea09328caf92727e5d4b394f14ea2871529165166264328974cc295452ea59c9f859a7a252ab859a5613a5b89594e1265d9113542945d0429462ec5b82d94a444c50959462565d89121c4eccb)
(k 8 28 0x28c2d65241469ea6a9d9450a12dc2dcc50c52944ec7914e4a52713b2b4a783490e5449f9432aa0aa2444b8bb2fa29419d331494d4ca9a127a5093b10a1743f85097628a628ad09328ab6856afa26a529461294eca585f0de1fca489114e5d5a329e0a14a49995f0e62449385d2ee2156b05b4a160c4d87f0aa2cc528ad176244ba95160415a9e94f0fa2746296b1344a4538d21761ac4287d30251429c971221745293934653cb5aae2524d4c786b0fe5345d9510a14f56709d4342ec4d46b14a53cb590d2526ca5609da7a4a44a59912952cba85527e26c4587f1661426c9514ac5b86b21a2b4cb062a7a18a5193f0d61e4a889915a294bc8d92ca33d11056a761d45195319e1fc538d52225d4a296b29629559)))
(br 76
(k 5 16 0x14699a664d4bca7a1ac23e5194a29c2954f0b718c4cc6f2ea136b38951aa1ec438bf)
(k 8 38 0xcf05940cad5a52a589521a18c378b0a7a4d4314a311f53ca915e252568a132c8b14a54c0b32be65a325555911e434b3859a965349a8952a41e49b1350e4a887513d364448970a30324e8a105493b13a59a522324a4c50b30de23c5199a06f4a45655f2325684987f0ee1e4a29390aa2b4910949664ec4b8a30d21bca289b0ca19a8c8c518416e668c511225c488ad4442748f891276528525530b34ec358910ba12a244a795527654447c4f1aa5148b21a15328d830931841ac678de534465112ce4a4669769988c9112d62546a86b19a26c628af89e9965b8bb29a19e9487514a5383349a8951362bc23e65a526794f18e2fc528fa14e17699a560cf16b294bb16e3d83d92b14f1bc6396319a2fcbc8a314e33c5b90e0b70fe19c3799e4446687715a284a788faa619e10a5b9572924443b8af14231d5f07b18cbc8429b219ea1862ccf29e1bc509bf36650ca715f4a42525b94a63d27)))))))))))
(br 137
(br 144
(br 113
(br 98
(br 156
(k 6 14 0x2225645645506316a5c47d30cb58850e21f4a9947534555331561126a4750755741f45a8751164cc2c8d4ab230c3888a352a0925)
(k 8 22 0x2564953b0b4aa8bf2c654c5649996e05a5582ac2d1764d89302d1422c42c8790a1554c688530c2c457a8e142b88378a118e2c48f88b2564f49b8b706f51c4995d24a438b117e2dc558a32ba0e65aada2a4579471862742c88f12a2143c80a07228e43820442b2e24cc308a184389590f224a5487313620820877a6633a9f92b2764dc10499a3e0825f844a4a1864d8c727a3a843841aa613f41cc313648c505590af222c09330af49c9b88c9252ba4fca093327aa38494998c327cae8ab1365653b08593e39851d2711114224c3a8ab27648cef26e17e39a562a827d3310e48cb691f1554dc778c711f28e9d8a397e29a9389f8b8aba928a3851c8920e578932a64fc9b8bf24e18441a8213e5342285d26657427d8524a6f43a8e214d51c5593b2165c491a5611620451c7113e5c4c305d1e47d))
(br 90
(k 8 29 0x5f8af5341465f9e62141e65f92724660c169071f417e588c207d534c70410fa31ca90a0855cb75344a91248ca99472b2144548af1a460c9f0a113e2fca092511e2b4518589e63a85b8f315a4cc938ef13e272a693616224c5b90b2821a42c54d27432c2fc4b9624dc56885246174318ef30641c9109f09f55c8193324e5348389d1ec31c3a89f1621625b90214713e47cc74ec2dc6391f20e5d83e8af2ac22c3a83a939534ca8392c49186f15b2741f8a38a6578ad9361fc4acc092e13a1d46910727c3d8ad14d0911dc810812f21f4ac90a0ea46c578b124c274588a6a722b4b71951225f83a84e92260c3d8a6a4e1845b88117627c428ad0d226c510ef0852bcab05909597b2bd2713e59cf313f1e6658338a395e9d829a50a8e554d093931cc3)
(br 86
(k 6 13 0x32c4131c5b89ea3e16231c5508b08b2556d0b126c31c8f0b1244494554752bc4598b0e62a8ab12223ed69752fc254baace0e6998104850aa24a3c8929621149e96d30c554a1)
(br 80
(k 6 21 0x18e2dc1f4db1462c4558bb2faaa9a50cb4fca3aaa4eca58f30ef2ec428ab1552dc9c85da5610abe8c0a4e61865a666c430c5892612254851d5534c0af53c488bb1522accb1624cc4e8750fa24c95)
(k 8 27 0x1951226b4be94d24629e47c3ba7e41c9393b05f8e2a083c9a62044d8890ba32c5baea1f44695d0518a928e4e8a99791e613aa389116160442883b1627c2e95e11e5b90327634c468338a917e5d9550bf16e6584697d0d26551f494069152ca97e22c9995534a1744685b9964a8ab8bf15d47c32d072d21229c8b4b0212222c9b8339de25c2e8fa654c089b0da204489790914f4a591b30c654ac857a6e4944505597e0ea57a3e20e9983e95228c0c31d4912ed55083a4a276779a61121f41a65f8aa40c554731361a65782ca0e17e4e93e2ba13ea78c31a6b68299592da5b89985f99553c4b8bb1476d42acef06f2dc950af17e939620551612743e95951c0de5b88b1e64a893a1636c2bc851392ac2fc5b8791064e44882d1e628cbe95d17634d110d30fa918579252aa10a9e98606195e42a9ac28928439120b42096d0d25d4498b727a2ecc7)))))
(br 133
(br 131
(k 8 27 0x63c4fc9f2b45a96129a5ac5899620c5d863a46282a386389130c30c7915f28c32cd318f5bc28c6987f1769586bc7f0bea7e2dc5d95d25cc096f2e69986992323c0de4f89b1061d49194115a21c468470fa1a46a8c314a23d4f13314f34cc395318e06931c3e8911a69f86994a48ca10b72e6a59270ab8d31bc9f8bb09f4cc2458f1aa23c4fcc318e9e851ccb0974ac9e8c31a61d4528c511e49ca597e16e3149d157157555430a12664fc5b8bf10a5048b)
(br 153
(k 5 17 0x2dd7314ab09910b72255732e314328aea76354c29a61a6c788f2de4f4a78db)
(k 8 32 0x5049ea4e2acb396f2be32c2b4444b508a31c9e99513a17e3a8d507f254528852ae5f8ad32e51cc19692e257ca696d2b6254529570eaa0844ace3142dc4f94134c93a7e155505811475ccae855a2e22216e5fa9618e09713e24cb755c558b315227e5a8670c32b4518cb29622cb9981122574a106186398a4f8cb1aa2d45193d16151d3b065ca145c3f9112be2fc4992327a32cb79632ec10e29e568c70b11d4b1883142294c79672ae9f9812ba5045194b27645d4307d17627ea18ab2762d42d4c72d68f85f8b52ce5542dd571276044fc850d61ec2fc9b0bf2ac49ca1061a4eb9852cbf50c0feaa8b112619cb097b2866588b9160b5564bb9712be22ea388d1172acb588b0bf1f45289f30a8f95d16630a47d3d055d172dc7313f58c334a31763549d9e60aa94d1fc196aa92e274af8c54fcbd9631a6604c583f0f65ac5d8a31162cd2b)))
(br 143
(k 8 25 0x1472243289112a9c85da7622c4e8b111745c44a7640c2ed4b18550cbb89dabe2b24ed4710e62831d3949c296638911dc2aaa3a7e0ef194b31032b42bc8b8a52be2b4b709ca8e444ca8ab27e2729d95f3349b89c95932c4dcb58cb2e256c459272ee5f892aa618e1766693b1562fca99111aa9e85f88d8af5ac6597524a2aa9f82fd475dc25d4316d11750cbb08ba7e4e57102a53f2fc468a531a2744fccd54c28e8d97b2b65c4b49871765d45589d15eaf8b4a4e2aa1532dd254f42bc5da7605586596a5fa7e28c5d8588754e49d88b24e2dd5913f0a14e49393b27a5ccd53cc296638af93ea78a594324a5c4aa83a95a4fcb987727653c9e9112ee2ad33)
(br 153
(br 119
(k 8 24 0x17635449424ea68b8a8e618730c31f41a68ba72294a108b98329e49c9c99527a504ac86930c24cb76ac0d2534ca95b14a0968b87f2844489d12a3b85095516a61c4d92716e354db17130e23ccd05b92616e6287f1122446d90a0bb504519611b649cb796727e34ca194f6742b4b30db176162af8d522e244355470db1f429a4e9872c25749e94119a4fcaf986117334508b318a354a09a61175f44e9c532a5ac62869aba528a58db2baacaae18a22c8b95b13e51cb094a1f44891733a56c3b8b8962314bf93934c46ccd10a254584b52825643154d15d354de84ba7a4fd3b)
(k 8 26 0x30c4fcb70ab14718aa68c327c2847f2ec9f2aa41c284b70551dc334950a13542958d11114ac28528951bc2557d0bb63c14a50a7e8b8cb34cb78bb86bccb5354f11713e4e80eec79a6479270b991718f59cad89329611eab883a8e61865ad60cb15645d071bc22e619551062244988b9562ec888a31173566bc4494f12228c5d92717c5dc6f24a4f59914d5fc3b84fade1763f95f40c0d31424f8b715a8b88511e24cb793d29e32cb30a51965553715709d4dcdb0ae8bb34d3b))
(br 163
(br 98
(k 8 25 0x22e45ca14946a9592d2194c294d2aa50c9f91912528227c268a311e4fc5792e334d30a315e9b83e8d324a3345a893176658b725615e534698792b21842c4810e22145a8bb14d3544e8a914a0af34c5b9420fa49895aa623d0706f2be5c49d89712a4fc498d34f42e22821c4ac8a12bc5d89f19a56d0714a2aa819870fe24a8c869a7a2dcc30c31aa1c44f8a518e28c268b51522dc4997e0c356c9585f1062952709583899a5c49329e45c24cbb2b2064604411a60e2274578b10f26184089e9125645485a14b44430d2b27a31c5b90e25649c3089513a2042088511229ac287115231c7d27614624c9f94b1a64ec9c93d18e2ec5ba4a2aa1049595d27a4ec2a8a30f26a82ec24a1faf255caea82184c49712d2694589590f22049d9852945545549d97337a4e525284ef)
(br 101
(k 6 22 0x4dc2ec9f93eaa8931864e4c29412ba5d4604512fa2dc284690a93544e4c0a9a12aac82d4b13350705f96a534db2760be94d24a5897e798c7)
(br 93
(k 8 29 0x8b97d34c5b8692ba24c548b519a2b419cc708736c36cbf0d320e928af8d32e2b98ab9e62aa5d51150441ca11755a48c9852c20a188f3163cd8545c9297318e36c6aa725342bc126838cd0de1fc4f8db16e444b98f315e61a7a24627d2b0c70c740c57a7624a2aeaf94f22e15a27a4198625436d630c33341ac8b12b0c31d4a107531c4ac9c93d28233423cc3095144d3157256c98aa8a152c55452a221bd494295191695d44594b12a3353b08b161274b19852fa5a8334b5534ef)
(k 8 27 0x1252441b64992720e2560a3554b09862dc30d392ba106839372bc3bc29a779c1352204b531a1d44fa22079a7e45ca588b29e46ca1aaa5748397e0af534b9979286634bea321111d53d2fc3e85a91e53cb395d2866045751116e4acaa93d26e41ca5b0a0750f2aa9a607d14a619072f245cda8aa8b74fca192326e4e4ae89f27a5085f97127a49c584604db29e5544f5070d329e28ca1ae23cc8b8779266189396e15eae85090713e50c9e95d12649c778bf4e52517d22241c938a51424f47794f2545c46251927a18692a762765f49e9371b541d032c41862447529a2dc79aea09123c2dca12f24ec5494335419a2d44995e21c929171e6254554ae95729a4e49e8ad13e2545b8cd14a1b64f48f28628cbf0a5284348850b54ec14a698a31de24c9394f444a0975206448c7))))
(br 139
(k 6 15 0x2064ecac97315657c5b9071de0f32bc819b50c531d4106f15624cb9ade20ec385da4618a554b990352c9f927)
(br 121
(k 4 10 0x494b749c2fd371166046695914a1f4ae8b5)
(br 147
(k 6 21 0x5dc29a57a7a7784396657c5356b4e49294114a5f4b0937286224bb9792de5fcac96340ca98b70bf186224638cd2f2494a08aba566d8ad)
(br 129
(k 5 17 0x5d8934f4b7891534284bb1622a6d08932725f45289cab246cc30c531d071535dc9d8db)
(br 188
(k 7 25 0x29e57d3d2969e89316e2d45496d19a2946193f1221dcce8498619de5da8260458d43107284588155155412d630cb8969142584ae8b53021f4529de88867cae97318657c5ba46444cb04889f2ae33492a7ab78a094356431c2c4839965cc4995d4dc5cd530299711564949d0555542fd53152504508cd17631cdb)
(k 8 28 0x3bc4e4a115713d41caf28627a428970579de4f87790e0ab94f34d0716a2cca5943302918ada7e27a2ec50d5724c4fc1869e95eb78a793f56427ab589e89e976838d30ab976534ac96b53c4389f27e6385647514aa982c45da7a6d814a618db2be14a5d8b113d5ac55c973bcae85d96a1762b6628b153cb39534442ce34ca58af0b797624a95aae21c5bcc72364fcef4ec534534a795f13f30cc524a122a997322236c9d9960af32d370b5ab613d5048912a27c5796b19a30cae85796a604c514a564348a914f27e30c5a8a52c42eca13bc5345d92332c0aa9e8d514a4e4ac8b116a4e8a09a61de92863aa61a64453704ea7e2d45291b2b254c3f99d1664dcdb2dc50436d3f2862865d99d3021b62d616e629713bc558ab99729e5bc3eabe88888b1a0af2deb595f17683857ab254c5053702bc9f98a5591116a354438d31b6294c70db32cbf)))))))))))
(br 136
(br 119
(br 140
(k 5 14 0xb127a2ec5686191e18638d2729a13f30d3b0b50d69585f8bb67449d6713b2cc2ccb70bb31c48cd5)
(br 156
(k 7 21 0x61c45b0a2842451f2acc88a3a1a1569e85a8fa554156a0a5e21a9d94f0b55740915656512351c8f9551768b8b793b2a24f52b0bf18e2748f8b5093aca2145a9224c8aeb722cab885f8af1768b95b27a4ac284c312b53c13e8f95b05a31c558b313a9d98a2b40ba9daaa6b428444873166114b5aca0d95946505baca30c3e895166244aaa8257430c6995517e4cada11f282b694f1865745b53d0fa2cc3c8b52b213a489aa16d56caa96522e51d4d)
(br 160
(k 8 32 0x550f622e5d88f06b1c659ca388f2da21c4593f2ca2bc919270afa8e21c34d2b22e1029398a2c6598c198e4eca50a522e4bc4b8bb2365345f96e48c9793b156529c53926c4de9992d2604ac8930a52fc2c97933a5744194d1f425e51c438918fa45cc51662ca9393d27c4bc959175542946c95a36c126529572c216436861296194aa93d1a631c5d98602a98a4186922e56c4a8c30bb98a9598124e51c2949eaca2b4850d3176468b28b2976488938c717e254979951662148d85bac64ac2c9a913e5549909797636c6199d13258493965256176a396a2962969e96523649cd5)
(k 8 30 0xa386154732a6649e9912c25a44b98733a53cb7a562b64ad272ca4fc5689ea8612b16e629472c256471ac62566c91b0bb24631c8d95915a9d830d232444f5571766acba9872de6845aa56584de9a91225c4c496929e58c9f9592f25946c9435546544ca5e1328f8ac96d25e5d4508d516aae8a50418a194a448ad1b22dc46c568af1661f54f1235842c83e8e21e42dcb113b12331c8b12f36c2ac6289b4fc69818ebc94a1f4990588fa26c5b8ab132294bf13f2e26182ed2f29a28c3c8990bb2fc6993e28e34cba88514a3642da518811761cc4a8ab14a224c50c32c2b58529321dc28eaa96a112cb86196329a55d8533a2aa30a22cc525d2b03991621c274c32ba5548f8994f551))))
(br 121
(br 139
(k 7 31 0x17e57aae534a986b32e51c4d847d63224a78bf0c225d572ba1d45a84ba86534a989b2ec47d830af59cb9867cc549d392ea2e65ad550c55e455493a7e272a58a597b30cb08578669b213e618359761d4b08811222542bca7a8e2b44c8b512e5545fa8205797658c9f9872e626d3928e48ca58975bc55cb7a560daa46a094b0fe264528b118650d5b12b18a8c8a59392de46537)
(br 174
(k 6 26 0x19513908b4f4750ca6445b866939264468d92446694714658c358b30c22c4bc8d91162ec5b95f24650c8d93b2944ec2096a2851f186534a0919)
(k 8 30 0x544a68c513a27e528b315616a5b8a682965f96a9b95b156254b10cd22c2dc5a9462a2b18244b12bc334d90b5061a820fe4497912a215412dcc898a2449516a2444c8713125e4468b13226685a92e29ea39610af61451d6f1411f4528db49c14226c5796e1f4528a099a2ca58997127584499552de5449f1371512fc7197d2ea56d1902d4c51625bca39652324dcb58d91b693ab20b330c38c6c8ab3144588f13e30a254b716a316a3955296544554b2a7e56d39018a6c4a38675048c8db2c25ba4e9194327611916e9ba7a2aa25c578cd2ca2846288b2c6162918d92766589f84596b4f44789f2aa50c9d95918a32c55c6587715a2dc4592307321621caa8772ce1f49ca7e17e8d8c3a76272a3843a86a78aa96b25c5aca313905f96225c559962dc4089f1392cc9d96a16693a3e10e55c5a85a93d28e22c1196e25ca997923650cbb)))
(br 113
(br 97
(k 6 24 0x2642fd654e4628ad2c231c3154d12229a504b7a56282ba852a969395d1594644ad9509595e559511234f44f9712764cc5d955)
(br 99
(k 6 17 0xea939675d4c69850d25f52f34a69c45a82574a59712a2655651392145953706913925e4ecba8b72f2184a51768f8348554f45949e8932842842085555424e0ea52a8222c49897a6e282aa843a3e4f44298a18aa6919)
(k 8 23 0x4b86f24e25c63cbb28e47cc529a4dc4f8308a08de5289995534c364a7aba5b89311611a4ccae87114223c9596b16225c459272ac554ad1471f44886986293e2665d83e95665845a5e9d99615c5b90323648d4f2562369b9570bb2462be4dd1f2ae4ed472325345bd2713b2ac28e27cc52a25748191b11655caa88d15a2445da822144dc930a38b713623cab93710a28458a5e6995e2ca2ecdb0a526421c654938a38bb25616575504d285295d61429551116272b294b1475342aa3a9594f427c458b13142b41f4b107d2441a8a309927c5358516e1944e84f8b59574acc524e0fa52a6e15e1164386112224e3e84e96e2641d5470c517425ea8927132588a88bb2c252c9c93729495061cab9325653d1472ec22d3715e2ac264b725e46c93a3e0994bc4dc8b464bf)))
(br 143
(k 3 4 0x25c7d2acb52d631d51)
(br 129
(k 7 28 0x5eca598a36c5096b10e23c5595134c4c82fcd34645954f2822d6958a31172ccad8559b224c3151b05f9174bc1bcdb2565d8b526613e4e4ac8ad09f5045896f2d654c9d96729e364439552a246c9593d28e618594a68b9a662442fcd94e48c9412c21d4418ad2560c511e504af51c51d750c5354b188949c364ba8b31425546a84396a2bc5449e98a14ab78db2965941e4a3a4e24ea6827d371568c8c331c4accb)
(br 147
(k 5 16 0x16e4f88913a1125f89726618e568950ea56c959391aa2ac8c8af)
(br 109
(k 7 30 0x2be5a97e244b8a7e5bc2bc7d2d650ca09391865d4429652f65744596319a13a9993b09d48c2fcd507523248cd305a92b2c51b16331cad8bb10b0bf0de5d8ad937216488c70b708e50c508c72d427c9b0479769982dc8516a1d4cd1550ea5780eaa795d2324e45590b2fc6996209baa2274bf1f52f)
(br 167
(k 3 4 0x9faaa51cb1923)
(br 93
(k 6 21 0x584ad94a3143a84709c8b345c9f2e62cd331b242cad8b114a32d2b0be1b23b88f04fa5e5f91b01d517564b2a32256a8862a7a25eaa9a6254638b5)
(br 97
(k 5 22 0xa54cca387f0f22849f0d61dc51caf2ba2666c8b717e5551711e42c658a318e2b44991b)
(br 73
(k 2 2 0x4cc518c7)
(br 89
(k 5 21 0x18aa68b14cc918c7306574aa8af1412c26c93d11e544859a62565f89523246cad8ad)
(br 85
(k 6 26 0x2953911e1f48c91b2562c4668951aa2749993929a4fc1294318e3648595f34c42d2f2da554ad863aa24f44cd1923615e9588f314488b71062b45a8bf)
(br 108
(k 6 23 0x15e9c8af45c3887d2c21dc658bf0a52dcd31362664188513a1642952b0995542fc910b72349e89504c8ea588ad)
(k 8 33 0xb12ba58c918c705549c8ea4c83fa8210b575850ca594ba88514216e8b8a09651422bc3293a26c5b45889b4f45044299a32c2825298e27a6a8504aa86b5944188f19657c95895aae4ec565190a542cad93d2a22824ad3f23622e31cad8d52e258c8d91927251c9e8a11629798a0a50a0a1a1acbe94d14214a4d87d31446a2e2443b8851aa2644e93d19623c3350b4ccd30b1216244668c708117e2dcc515a2d4999171cc1392fc2fca39430592bc4dc971064ecb89552366288f25e17ea889caba56c9e8cb0a10b256c429552dc2dd0b34c45c9915a2d47b09b9232563342fd5513351c9f94330e57cb12aa15c27c7f0d660c9d81f92e2c64392310a2743888f3142fd3d0c5544ad891a1617e659a613e50851d172e24ecb49532b2584a88972aa5349e9191065746688d1326391b16a2b45791615d14a978811422444bd3911a2826a88b24625e5b94d0d352c8c857a3614a998b115a2d4a3)))))))))))))))
(br 134
(br 146
(br 119
(k 8 42 0x2762bc5196727e2dcb8844b1e23c43aca2345089913a6243287730a26c6d8552ea136ae9611662d4224bf09b12654ca594327e21c5f8af2c44cd7916351427d6f0c5282604a28b130c30d550bb4e43e89105d8ba15215e5d94a2144692714b28c5c4911322765a86196e15e24cbf0bf5ac5145d9b618a28c514c31529989c8594a52725893a0b530c578d22f22fc4687535a6345a9a133266cae98b29663c9d9392822247d51c276a398e2c627d6916928e2aab885ba7224459a3e15736c5189715634c52cc716e0fa9c8549362761ccbb0b128e4886390e27649cba8439266189c858a8e4ec51c4f82994a22cc50db2d45b82798631c4fd2313f282488919a628e9395e18a2d43157147ce315528a5849793b2722725b821cb751cc08d30451025d8b28a124417ebc83528a17e4bca38fa604b08b72c4d9)
(br 121
(k 7 31 0xaf13f38c4986b13e66cc59812c65c51f112624b49752f248cb095511f4bca09453025d96b13627e60471aca214574a111f4ec2ed5b15b2f64ac4d8ab1022fc9d8971c6618a29392cc1868b94522c2b6579b60bb2fc8b9a215e0b123e4897e284629962aa584a295f2f6504b294717e604b70bf25e518458b117628d4b051cc38e32fcb09414fd1b)
(k 8 27 0x13b2f25dc4fd232e25044f84ec5d9712d636caa8b12866045f9a6b295312610e4ecba87f11ea3815e588aeab66d89b1464fcb791710e2444b8589b227d2f16549c34c6196e1869986c99647c4bcab8abaaa4aca598d2b653c4b96124e57c4ca8a5f46885798627c5d95514b18a9f8910bf575470528b718a2446895e2757115f4cc14a364aba4e1b24389f2e29c96b0bf097aae51c4b9b1152578c350456c504b49634fc9997117627d651571b230c22c8da8e2dc689261a2514514c512655cb289f2aa5c46990a25666c4c8ab1b627cc59773325acaf95b29e274c894127e918aba7612f1d458c871394ec9184edb90a936469cc551c5749daca372938264a55c46885296a6382fc58a7e658aa8aeae21329c93317114a9d8a593b48c4fd7516e17e17e52aca0a5574551716544e46912f5a51f13b604e3)))
(br 156
(br 119
(k 7 22 0x19a4bc16e66ab62ec21d4111630c55893a2e314aa962234499ad2821a65d97d1461665a84fac62dcc388b93b55c4e8a28b73642e2ab9551b25158508b26434d4d4cc5549daa209daba45cc52aa17658c5799a5ac5989d98e23418e499710f62cc5593b2651f)
(br 139
(k 6 23 0x18a698a10509a64ec9713263c2ecb72b224c9f8d128a21ca388f96a296479271472bcc28b52aa584bf9691a260cbb2d6314a993f2964dc4d88b2565149397e2666c84ed3328e618c7)
(br 135
(k 6 15 0x8b4cc978a38cb266668ac9a24ac3cd5106896a2dcb593a16232c4589d29a4acbf0a30af22ca998a1b64cc5da8a2fe998b736c4cc4b27e5a4518af2b254c6298649c6c8c7)
(k 8 31 0xb596336a6945c4349870933144a8d92b6a38db0af54c47c6d94753c31d5528a2769994d38c598cd0a3a3e61ca994d2ba344bf1274aca0aba51ca787d0e6504c197b27e26c638ab14663c55ca798715e5d96b10a0c7294a116b47c14a71a7628a15938cb5344514b59b20992c4cd13b2822d4c50db13a9982d49d98d1565ec308c75cc974bc08b514c29c65f4c695d2e2534b594128e24cc795514652c5d951266618ae94716e514468c32a6504a693332c28215e5596f1b62c44ba5e2fc5b9332b222c6195134c54c2fd4710e49c638c523e365370bf16916a2c44987d1a2234554a32d62649da3e36c2ec5a8cd0fa284628831a228c4b88f2de5ad471432cc51c8b08f97e9f85fa6e2a2958b495328e234cb0bb1664fc4cab630c5649f96e52cf3))))
(br 143
(k 0 0 0x0)
(br 162
(br 145
(k 7 18 0x16e4ec9f865a6e176a08991a230c13e4dc50877146b295134c2ecc709fa8e4dd0b10f2169786992b36466c294578bb27670ca588b51caf97f256256698911e6718338db19a244ca8b315645cc08c521e9386189f28e18e9d8ab0bc598c35b4ad8b2a9e12415ea38a314724c5b8952c44685890f2a4509810af0b731ce31b21623649111734cef)
(br 101
(k 4 8 0x30c558859b62bc71899a763cc5d8c7)
(br 147
(k 5 19 0xe311e2fc4f96914652c5098633422cd118e31e629172d655d470a14cc38cd90b4a8e9585b8db17e27d0b)
(br 99
(k 6 18 0x152a3952344e35e4d08791164fc36d3b15e314c084c9b234c11734d571162aca593b3022ec9f2b654487965)
(k 8 33 0x544bb27c4b88530e2346c8b12962943195f10e2ac2eca31652cc254498e310e2a4528a12ae5b8abaea2a245d3b0ef4fc51caf1321b6688528e31463146d8bb1b225cc30bb42c1428b84ecb297638c284b10ef314b189d8c55cc4bd4f0ef4fc28d792a299845cbb0b72acd916f22e344af34c2c4a89632e628ca3862a6624cab8d91a29b852d173cc529b620c438d12d21a25d8b726e26cb597b14645c36d5912f60c6185d9de25e4b824ce35042bcc52861569f86ca1622ca583652f34cb09812a213eb297e0a951c60cc52ae3349b96315e1325f9591a25d49f95b43c186a394d12226c548a3116264e288d1662ac4f9372a6344d09811423649d8812d624c8583350b18a2eca09971a263c498bf0af51cc18c345c4bcdb13b43cad84fa6627e50434cd93024ec5088b2964cc688bb38d2b)))))
(br 166
(k 8 28 0xa0aba7191b0ac94f4bd5706955d9934a5d4d89913125c4b094b14251cb695956c4bd1728612655cb898328243c8ba560b496365460d412b62aeaca5e51ca58719694fc8b96d5cc4fd510b12ae344638d34dc5d41b6555571a63cc48a5e4ad0b0db16f3bc5c52f16f5649593721631c8ba760c5544b097f31249cbc8a12d258c489712aab285f8caa56658cc8e4aae584509a5362594b89514cc564da96534a5446290a22e18a2844e81a9621f42d48511a2043155710f2453315e3cc4cc6d89125643d371520bb4ccd104b9b61fc698bb2166586992b2aa3bcbf0db49c6389989716e266aa899a823cc488bf256564498c738d81)
(k 8 31 0x2b20ef0d116cbb4ec548998fe0ce5b9472e64ccb88a312e21c4c8a91662dc6193b2ca2c6a385da2e779261a6a58224b554413324d5746c3453f03b9a64e89795e0af655231472fc9585b8aba1628c4591b16630ca893f2764acf30a517e32a07558c932f661c31caf27625c5196a52c31cc31165444ec4ec3b94f2d4a39612da56ca889746cc089faca1869985f9a617e4e86552f3444fd2b38c2dc8b8b312f1228585ba362a44e86da464ac798af21431ccb10b25e4ac9d842a2e3cc57a6e25e2748b8c090a4ac2bcf313b46c2cd330b74dc2bca50a52fc3cd0b09d92f16e21cef13642c5f9170b73ccb488ba564dc6044586f0b24eca59461129988b92331ca992625e2668b91b29e4ac858579c64dc638bf2a44fc718af1e66184cc9796327c4bcbb17f31c8d9372562fcb89a632cc5))))))
(br 140
(br 113
(br 98
(k 7 20 0x2bc278a909fa7613e2bd4714731c69302164a98b713ab8a4a1142bca395918e1cc4484f96e5a83e8f216e3083e863aba29a5a87b2364189d9232ce544ac94d2a646c2952f2ec2eca69632a62c49b863a8e2945791625e29aa3a4e0732d45792f3cc27c126a3a4a0f6978bb1e65f8978a888b2ba5649f93e20c939372be13665a6616e09e57883926162b889f17632cc314d1454fca896b2664dd2b)
(br 71
(k 7 22 0x4bc57a4e3bca598617e6d89b15628c2fc9315741c6384993e0a551c5490a18e2366189b2ca2ac4fd4b2d481830d0716a1864fa7634c27c5296e23624e428db25e40c9da6610730c4a8b116e4bc5a8bf1b61862fcaf116514639032ec5ec8d8bf3cc2a4cb)
(br 62
(k 7 24 0x4992510e2ad572e236c5189385754730c5589fae25ac55d512bcac92312759c515070bf27c8182452529a4ad3b13b4cc51d371792ba3029298f58c35a9284f94a4dc4ed2b11ace8aca5e0692bc1a8512ba15432855a0e174228578ea21c4a88d132514d10605792fcd30a524a134224b50b520c27ca90c2638534a88d12965157911b4dcf3)
(k 8 28 0x46d3b2464ac9f93725e2c46d89b0bb34c2bcb704896a428ab9121a68184c97131c2dc3294d3064cc9d99d3162dc275711e61ec959066185a93b1cc4aca30771864ecbb0d134c34c4c91210a1064c98e26e29aab8b724e30c2889908a21c9e86d1591d4bf04897e31d030acaf254463848a8a388a28b51a45914516a2ec91925186214328d118e3cc3899616a2d626499af24a8a9051d232bc9d87713b2b248c9f92527a6892b0d58b53364cc519af0d26748d92b1326893b4bc27eb393b26c2ec89152276594b991b1622a44b8b99766d8a68f30c351c9593d49c4bc619261768185d93b0bb494c70c316e1261dc5b92f2b22aebc93327a15e1265ba7e16e288614ef246b28438b55bc3bc24d0710a28c9f8e20af2dd273442dcd30bb2242bd0312f31c16a63952c585784516221c3a8971a218e5a8952362465b8f332c116658c74dc6b))))
(br 98
(br 97
(k 7 17 0x5649e93b27e5f95e4b8b549c8b8812c422d3b51ca88611262ec4f4a38a6aa246d0f09ea064f9231511a655c9293d2b2998478d310e24c928f32b64f45f84795e3485d27c3286b336634478bf15e5c43c95b103276564a693d24aa3842a4621d0712715e5b88788116623c4cd032464accb)
(k 8 29 0x13b51c4195b2a610a13e818b31472d228c9e8691665788f05295e48c2588b12e26c598ab12f28e4949193e638f656ca591b0961844584d16616c4089d146214348c716427c2054726e28cad8ab2a24f4478ea15e4bcbf34c0af34c9f32c45c152a194540c8d8cb2ec31cb524e2dc4fc21d470652462465d9532762945591609f27628ccb11e26c5b8ab1bc51c92ae20af1562eca999623c5b8a50f2ae86588a28e8189b8a3a4a6989285d9a64ec58a2e0932ec5489513a2c43788529e18e81ab6276136658c214a2ba638b11f425e8b97e13e5aa0e0b719651c5ad3b14a1845f8b34dc3e9272e22ec9795f10e8785452f0af45c4988b16a49c87a560af22eab96530222ca594528643c28c2a5810f69b854d174945351b0af4ac2d457a4e0792bc8789f2cc24c3e9021472365b893a2e43c9787b2561f4abae62e24bd3b0b732cf313b21e2cc3e8a52be49c9784fa2e40d33))
(br 93
(k 8 24 0x4f46893b51c276ab9a653c5f8db13b31ca1a4a1b6ac94d13d5447990f05d4d116a354b49950cd5457913d4ec52852a8627a929174bc14f55d2f6749ea4a5b895152354ac94d2a6674378b51e623ca19511ac8799629a27650d5146c2a29792518e41c7794559c49503028cef30e46c3d95110e63d8b2e653c5452f06b43c5f89319640d2b0c722e598b99510cd24a41d570c34f4ac94b13d48c3bd4512511ca18c594325e638a1a1e047ae6979b624a598a195f40c29a3bd2f46c4bd2b56c5e44ecd32be23c1d428eb2ab211e9d94f1595444a8afafa13b55d3d07729424cb313b514ef0bf9170c2574a892f34d6715d2e22549e9671a6494a2869a2e276398cd0772946a8a296e4bc55a0e50c41c274c7a76254c297d24a5745286b28a13a276a8a8e276af8ab22e50c5999940c126a393b32d33)
(br 99
(k 0 0 0x0)
(br 88
(br 153
(k 7 26 0x3b89313222c9d87788a618a90a527441d3b30c3d9430d624c448ad2ae3bc9592e58c9b881a4e0a54ecb30910cd5144ea2e20e5589f02da7669851c8f32c294b708791724e21e8193716e2ac4f96320eb296a3724a841c3ea76574ca9452562dcb18ab2be32c8189f24e9292f)
(br 163
(k 8 23 0x24e4ecb390712650c878970773cc568890fa494a28550b51dc4c87930c23d7d11a224af17321e46c6992f24e6d89f09392525634c5f42bc8f5145b9861573bc6990f1b63585a8a31e643c46ace2245689f2861882b52740c494750b51451461fc4f8af36a779031b51d4b39430aa2dc6999a0d30d31de36db910e3cc95a8a59c5a9431b9494ac94a1de4bc63cdb14a41c9b8d32b21869293d0af1a64f49b889045335450af3cd850c30af49c8d98b08f4ec6d8ad20659ca188926eb285792a0ef494978958f625c9b8b2a4e43c4ad1b0d341c458939b605b13725e6daf26bc23d3d2c64fc52c8313f12c4591b2560d3514a696921e5649e8f330d8f2865f82b21ac5656d2d42554508f2c634ca898d33254cda95953c24ccd0cd50d371a506b514568f32ba58447a4a4accb)
(k 7 22 0x9e90360d3754caf8f32762cccb1321f4528c3079a768d858d0749430cef12b34c1869586d96a26e7985aab23bca78915344f55b12527650c4ecef2563cc9ba462b250c9289528a938aba5e45c2d4658af24634c528c32b646c9392f2dc55ca18b727e30c658ad26e4bc4892722e43ccd)))
(k 8 28 0x2141d42fcd50d33441aa5798615e8382890a17e34a7a11e52883b3a6049d93a2d46689d8d10ad334528a90b32ac3f875049afe19a878a315a16c5984993327651466a7a1463b89195e15e9392b30c2b21fcc32ba2a4b08d119a5a89797e778a393b2b2b381264794a4f4ab8b324e344568974cc4cd2515612e8b8871272bc49cbf2364acc315213a5a8cd40c21e9e90350c4ec4f9961aa0cb24c69a66448688cd1866d81de5288b96a2549795713a494931562a4448cd1aa34c7d))))))
(br 146
(br 160
(br 113
(br 119
(k 7 19 0x12e22cb592b13621c6d89f07730c31d3b29628c9389da36126568bb1573445acd30b70b72a43e8549b634c638c31323442d46892211e4684795a18f4aca389f17636c488ad11a23ca50c54f4af51c5d86294626c4eca90c71763589911e53c1f55514719c9c844a561462c85dac24f42949115a344d9)
(br 131
(k 8 24 0x2e8a52b651c1b88308a234639522dc5a8549563449c86895a3625145909f2442a4528c5054af24f93d2b65849c8ad29e1d8658c518e2ac69aaa18e34c9919b24e4fcc305295e1865a8b7075314ca87f2e228a548b18a598e28c8193e0ea978a29a2186568519222ac63ccb24c34434862912234548b1a8a5c4ce8a29321042345a922122568498a918627d5519c1964f9bd33a1042c88109f2d4b49612b62ac9c8831220911d46298614a6c88d1a631c31c558a926427cb1b2a2747d)
(k 8 28 0x9b08d95e52c5591e618a312e40c8f16a584bc86d95252c5d8a31561566c87b10e11e9384895a17968ca50d92dcbf09797e698d108904f0c622caa90e2ec3a83495e1c4364a90fa2d42bca5314244619961575ac688c32ca0bc4b8a39764accd97b296152658ab90e4f93b05b8af1461b64b92b0ee52cbf0bf21c4fc8d8b711a60451a8e32c689262f22f251c79a4e4e4b294f16e272478ab9764ec658ad1a234c15e4e897196344518931642bc1a4b72f22949d8933142bd550db11e4ec628b727c364bda96c680d25f897a8e9f99b0fa294365452064ecbb98156c2dc49c8f04ea4e628414f42945b95f0af3cc9c87511a2642bc9f1222b44b8db27640c3b8d319630c5db1617151c0fa93b2a2e29f8b889f186a2881ab63445a85e43ea7e2aaa392720636cb288b26431e9fa764f4c7)))
(br 109
(k 5 17 0x17630ca799d2ce5546389e8d250c4bd5b276594598cb3021f49f8ef)
(br 108
(k 8 28 0x1551a63cd451de0b434d650aa10a208798ea4ac9c85904b9765aca288f2acef0ab2141125b9e6204a787d18616e8392b2726285d8f32562642a8591a6de8104558f3224409d137a34c2c8b338230d8d0bf5841f49598317634d031a20d130c0932fc99246164a29de1a2799222c63cc4ad952742dc7991729e5549f98f13a26c5f88f166704b09031325681561fc63891224c79de0fe04f0492a4308772ec488c713226cef10a12f2ecd35e431458c6b4e458c77882136a188391e1f434cb314f40c2ecc31032b49594a302654c19570c72945d85dabe17e6285da9e2a440d1715a18e9789795616e7983ccc302534c9d0a52cd5b0bb15a4ec3e8d31e6344cb09d13220e28c2c85f12e6046198a1764788b9e60b24884c8fa2b4549770f350c34c518bb2fc2bc619571764985499614a3bc8b98ea3815eb298d15a2cc2c9796542a5612d651c2062eba25a53d)
(k 8 34 0x34c24c449a6744bc8a31c46387d12e51449d4709f27460c3f8ab0b64e4ad8d30498ce57c3a87b10e25c5589f1c44e94a13f51c9398312e24d2b0ef2d424cb703e95b29425a9e2ca3084988daca4d87790209f55cd898d2ca51cb89694f413e4f4ef2a44f4b3057a4e27cbc9451464f4ad87d1524bc9d9e611212b294ef13e0d2798b711734c5a8a90c25f8698af28e50cbc8411365145187d07128e52841caf56cc089716e2fc2bc9316a6198a20e488770b340c568d10771471a27799d2a65cc51ca58d330ccd9431561a69d8519521262753d0ab8af51ca997e56c24c9e95b16621ca794731c1a6aba5e1de8d88393d40c15eb29e65d859424c4f9122a42a53d1865e4c51223445688f16650c5f8629a640c3e9961863cc99))))
(br 156
(br 82
(k 8 27 0x4ed472d648cbb8b53062cc4989d16e2c45d91f143364c898e60c318b189e4fc1066c9477045d90315728e4f88f0d32fc2aebfa3e2bc264166699421c45a88313623c498c316e274588bf5a434c8d0ee8b86993f56c31d5317f35651c5d8af14610e918a7b1e2343b86393e18a5c55b09f27445cb70c72fc1948195b54c28e31b062b63653b41c45d2715311f1dc9596b31256c5182fcbb27ea385fa960c64b88b1432de9388ba4618a3588511727c9d9e61a6998448ab12360ca59a70bf3cca2810ebf92b104ad89d5c4a79272d204598a838bf08731c798bb16ea98958ad98e1dc5a88398634c5da7627634c618bb584e30c711e34ca79330e32fcdb)
(br 109
(k 4 8 0x15728aa28d317632ca18bf51c918c7)
(br 162
(k 7 24 0xbe8ef20e49cb89531121644fade05d3645f4b112627c79a8e16245cbf14732c174588e32ec63cd2834c579ab11755c49cf351c558e32562ce45cab893196285835f4aa93b0d95a4c51710c327677a6630620eb4ab62e25853d0c327a17e589221475bcce96712245c9d8bb1de8389711e40cb11662769989f2b624c1ccc713249c7991a06c9324288d344196584798449de45cb118e1a61c4638cb1761bc558ef0aa344329b221445)
(br 42
(k 6 19 0x4547caab12d492717e174a987d16e107312664698b75558330a396be8aa869a8e8b8134b1142274628d924e4ec5b94b2a61f4aa9e62ba4edb91a958423eaeb5a3229e971)
(br 72
(k 8 24 0x47c83851cd116632258881a3e2b57106ca46d684c8b16842e277afae884f9e611e2c4ab96b23e274568b52fcc28685d126655cb58d31de47d550932965aca19552fa14b41d2323e276a38a99e6b292706c8d131a2b46199134ade95d16a274574b10af6145bcc2b5a3a2be869206234b8a2e1565f96232d1f20e1644785f93227c61aba6145688f96a7543489d10a13b09d45c818f324ec593f0af1968f88b9a62e61c4bf59445cb30ef1e632c8d16522e3cc9d86930e2e87798729e5f469d576744ec5d8cb0ba5bc5f97d555a9)
(k 7 24 0x930f22248f86f02510a5dcdc84127a1743c95d2fa2d4c506c91f594bf04b13a56c9988f34c6588d16f26647c7d0c52dc47c9d88d2d61f49e95b2fa798c48b79c6a985a8b29322144e8a30f352cb98d115a2844685aac23165883488f1421fcc19a52fa574799672866185a87d1045753d079b0e56c9d94b2e6e898951c5798a4f4798c317632c3c82bc9eb52428b31a2234508ad1620895fcb53226246a58513a28c34d6118e91971))))))
(br 188
(br 162
(br 139
(k 7 24 0x58d5312e1eccd8c720e1769196117e30c4c88b55c772c4dc98f24e4fc458a910a1a662861b762aa5f8b792618317e5d92731e578bfb3631d470d32a6bd8a59475ac2ecb31532ac2fc4bcbb2c27989b0c7b5e234459631221dc4289314255d5b069ac656d03)
(k 8 26 0x51c7d0ca2cc69877136234c78c310a2842f6619a726455ca590e26628ed39221de2c6b5b0618a5585f8c340c10e27d072662a6718a9b065ac5b99628e206d38a3ae223438ca508390619c931de2acc708715669c509832b615e5f9331a659cdb1572eaca8a38af2e259c8397618a798a595b2d636c2bcab2f631c4f97f336245271730c605aca8aa88a2343144397615638843afa1765285c4e35bc2e6b88abb4ea383185d947314a105f8a51565799b3165ec4d9070e340c5089318e4c8628bb4cc15d294bb3642fc6c85d94a4886286d97e79a5e05ba0e30d7134e52c598a914731cad8a39b231427cab12f6544f4a38559534bcad9bf33e5d86c871aae69cad9812c651c478b35fc41c63871a8e418628b760c1c666cbf8c32c24f8911069f8214c71a656c508b136c51c4984f98a31cef0bb3cd23))
(br 62
(k 7 29 0xd31965ec6d9032d23cc57ca996958c8d89f063c97aba58cb4ba26542bc4e8b53726b4b88ae922498ca9b69f82ad3f2be3cd4b14b5ac2443aa4632ab082c51f23463a7e7789b2f62ac8b9073364bcb1973574c2850b62146a9871b221c68f9950db63447c6d94713a22c428a11b22cc619e627e818c3a361e651c3d95730a6354b37a5a4e494a147554719711741c6a39831e693855477a8e52d33)
(br 202
(k 6 19 0x4d8b9a7ab19551e6978a515455d6b0f349cb891b2c22c6b28978a548c4fc7795524ea58a992f2ec4bd5b13d17659cb589f2b657c4c9692ca49c55d2f47c59418a9f9e63bcaaa2e2aa99981)
(br 153
(k 5 23 0xa50ee214b589931e778d32aa6046c8b7196048ae2779864bd471561cc4d94b24e50c8f93d)
(br 72
(k 7 22 0x51cd30e314314a5d834d2f56c558f31662acf330257ccd96f2ae1ec4b8bb2868f96b2fc2fc9fa060e34fc2ec77a8e61834cbf46c1863cd1728e1e6a9a9628e4f8588d315330c8b9231462345da0e28e38c38c9f2d627e918d313f3cc5d8a12966589194b0bf47c778b314720e6189f9e60cb7448faa617e9788fad6176818c3965386694a58b334e2ad574f417d1fd472a659c5994325e6344295b20e2848191f16558d27)
(k 8 24 0x8951c329ad1365a5432462147189d1b2584a596b0ab28e0db51c20d5360c20d1717d19b51c718b715e41cd49772465d97308fa8e3655f0e318e2ad6106749c47c9393e0c751ca1a9614757d8d091834c754fca1aba6c44e8450ca1064c8a9163644c298d39217442ae2286b48631521ad5d16227c6d8851b22dc508b31161ec2c4c31462ec2fd432d252c939e61de1e650d470509b2799862a44396316255c26c338972ae628d30833bd3f0c528eb883f97622e296a3a3e13252c8b8d331c18e5da061a61c65f8bb36c28e57d3f41c1de8b9692064f86c89f11751c7195b23e28c838bb2ae91aca5293d))))))
(br 184
(br 162
(k 8 28 0x10a16f2ba54967266134a18250a94f4410721621b49e8220b4be8658419524685287d18417e588c318e2dc4282a46588b276798588ce4f43e98a0fa4989f106234790658bf2c6e09d910a48838c796844c830cef033a8e27ca18a909f45c4d8ab16e654c508b13e658658c227a498db1222be6049d8ef37622cbb16320e0b697a660b6818ab8d331ca105891e1b4328850b12aa2fc412862281551e661c5d86b17446a8e1963e83dabe16e509633161de919952c428e588bb14a4f4469032c632c429c61964ed330b117e5ac54a2e31d610a10cb5f50722e3bc3e98511e6d49e8114c31745d8650b39964685790aa3883a06106314979d90d22ec429c622e7986193d2fa488628c21de6d86288f1962ec36ca111a5b82d8d30bb58cc09031969989e98e0252c4991641322853d3444f4b3)
(br 82
(k 8 23 0x398bb15751c3e86394718a8f96f13b4ccbd8b314725e4fc798a116cab91b47ccd88f92e1f41785091e11456cb311f16699a9e12325e2d862a3e1425d9332be2cc4bd7b13f54d7f0a116618e8f9a1146314c58a3aa6ec89f93b2ae2b447c7994219447c9115226591071b3a19c818499424386394f2663cc5fa8626631c5f871a3e07527c5d8690c2628b1ab625ca382228647cbd9752de28c578a10b797e30cbd86d94234c5b3824ec47d0318f5a4314a393b1b6ab82da360ce5d84fd0716e2b48d8bf1433cc5d8db09b38cc288fa06438639472be1e69195358c2848f96611f57c2d96320e99aca1862ec998b32b60fa718c717eb08244ef3161f45d85da2e2cca18c523e4bc9d)
(br 192
(k 7 23 0x30c5d9de36c51883aca2be658d595e2345b8bf22e31d4714756c4cce314347c34a9995d2b64ac518cb31a286b28ad0772bc2ecc716e1e68f8b21b646d8f20e5f4578cb18ea388723e56cdd98d16666cb59637041de2dc578b357cbe9a21e6b489993a1a655ca396f2d228eb289d30e28e5ac4e8b346c61d1f1e60c351c698b32d66586998e28e1de34d5511b5a4c395b36d3b0c713b47c5b90725658d23)
(k 8 31 0x27a0d618b1ac19d3d1264884897e6889b08fb52061b529fa7a45c518bb3a24784e8bf2cc32c5d88259c1865786d3140c51a42acbf04a27c4c88d1b6d488f166274c895211a30c4297d176568b1862a7e4cc0ea5d9221223f86294721c1b4b70b28d24e8b32843143529d8bb5942a53d256b489ea865a4c52364eca19333a2574be85107204414861322704314a12ea142d28190690b43145d8bf1d44cda116626456aaa2661c62fcef22eb0830c3b8ef2463a88d0ba2b44e88f13e2cc2c9073827241658d13d6c4104d32c46380ad9429f91b15a53d551764cc5996311a162d89751030f33146992f176234b08959624cc5993b4f44f4d1654a19472ba12647c5f4bf0ba27c6188f9a2214d088f244284488c528e47cb4917274550c88411d4229a11b651c2e861aba16438d692c22747d))))
(br 72
(k 0 0 0x0)
(br 176
(k 8 29 0x3cc9987184ed8f2c64acbe8b728a83aaa13b2462b4a129e27c798e35bc9395f0555170b141d2b2ba23c638d2a7e50aaa8b89310a2a44488718e38cc18f31a2364dca8a59421ca50a527e3489f9451c436d271554ccb18b293aa389f8b704e9762dc9f99925646d4716a1de6884f8b132c4ed332c628ac38b28ef2ac2d69da0626655c579b62967989d94731c93ace0d94ac9f8ab31e40cab8bb2762ceb286c86194252aa61173bc798db19627c5b8bf18e54cb296613b41ca994f2be2b493859a0636c998bf1c63cd5b09d92327e5947995f28e508ef4f403f45d472762d65586193b27e2acd32ca20e8183f9b628e57ca99572c62de55b062cc4eccb052a7e6388b96e0b70ef2ec65a8e1deb7871b2a11a14a6c99545c51cd098ea284fd0715f45d5b1450a351d270588a92d2a2847b2a54c31d3f2ca28e4192715a2cd3d18332a32c3f8b31563669f97d2c6998618b73cd8b)
(br 139
(k 7 19 0x17681ab65bc24cf316a52c5b8bf13b34c24d6324e0d33652f13e1e62ae52d6347c3652b0c32ca554838b516e31c69a7e1e647c9d08fa861543e92b28a2d49392f13e5545f9de28a195594691362bc818d30aa634468ad0c2274d1)
(k 8 35 0x3aa0e1ec8d8b7b66ca8bb554cb9b92fa684bb8db2ce3bc4e8a516f2fa2dc6d86396f28a7189d14a5752f13e4f45555717f5ac55d4f15b27aa18a18819b95145989d31e56c8d95727eaf9270d91c646cbb8a9a4e2dcb594319656cf30f30e32956505f8970f6344659e616eaa96725e31c7792735255cbf89f27a8f86295d2367142098915a554be96537a2958d04f4508c531a136a78d12a6dc9552b62952f2ae59460c4fcb72d6514cb9772ca294af8db24e2ec4e98d65447d7d286b1820eaaa7ea586d8cb13e09f9c69794f554c694b1533bcb5862a7a57d2b3021b213a71877af64fcb38aab1e56c2d4418a11625143e8af2de818719a62ca528c095a2cc3bc839a21a23151f11f27e24ccb0d31de40c5d92f20e47cc70bb25e6d8ab96f4ac514718bb3422344c943162284c39bd166344658349b647c568d318e9e832caf3cd3b))))))))
(br 158
(br 153
(br 119
(k 7 22 0xb5926838618fe34d2f29a2643989d2b2ab84e8d2514688aba8616642830cb365c4bd270b1136176839271a26c86693b47c25ca30733545484b8c320e28c668b124e364c504e9b20af9766ca5e36c61965087926a686c8931a42ec548ad0b4598ad92f19aab84a9320654bcc188b2ca18cb589947cb7)
(k 8 29 0x2853b13a284c397712a5546a850a9a1dc9b8a90b132c5b88943c6c8c50d216e186bb9762ac27cb88ab2be2ece31275041bc2dcdb2ae2646889712640d2f13b25e6684c8cb12f176aba161554dcd30ab2161b222cb720613e284498818c512658885146306568992160d2658b730c30cd50c31b26989d8810289965b99a10f27e5b8e627630d4516f2a24eca08a92c62b4a290b09f5656b0b71561fc6989f15a24c4b8d519a97a0e02c5030de5dcc3196838930fe0bb41c9730a21430d6b16657c2ec669a732e30cdb0b2a1e335271a22d669865a162aa9783445513b594af8b31b66149ca8a0cb41c9506189941cd50d34dc910e30379c62886316660c3a8ab1aa5949d8991263351f))
(br 145
(br 104
(k 7 24 0x2bc2762a942a289538c4595d2a252cb18cd11224c9d89f27e35849cb7186334db13a142878b295919a3a86393732c2ecd50db2cc364878c599a224498751aa2449789d0b32ecf30871a632d0b06b1aa778254af14b2ec878990f31c65b8d51de2b2638b299a8f84a94517647d43)
(br 97
(k 8 23 0x15a2e231c5ecac8cd2965149f8d32a25c5af2161787708f62c276179661666c82bc4513a2444d8ad2a2364c287731634c2a9625e4a89593bc9c9710f223c4189b1562cc4f8691765cc5b8af8b138c2bd2710f364bc98a21e2c46389118a5082568393f2bca58bb16516524c5da1e3642dca110f5cc36da718b1dc20e77a760872ecc70c742c31c56cbb2723143f9512967182bca09324ac5d94b2b6354b095920e4ec62a8e2ea296b295b27250cc78a398529e63db949d9b0750af41ccb)
(br 69
(k 8 23 0x18e19f31e50c63a96a08b3272584ac8a10a12ec6d8bf95e34c2a45696e0c67786c962b889f95635413e63b062a22a4468992b65845689fb1623d9516613e1424ca6e1c64dd7313f3cd5d0db13e3bd3b0b319628441d792b24eca896157c0aa588d510e31c3ccc5166162778799593644ea1e0c5505270cb16e18a798589762446c87799a13263863a1625442a3e24e334638a5a3e354af89d25624e79851a6e15e71871a1618e3bcd35ac47c3150f24e16677865a0e20ea185993215a264c711f18a3888f91217152d4121623e5ac2bcc50c72ece30911762c4a113f28a42c509aa16e50cdb0af12a1326c88531e49c778c70a910e6298511a1d45b4799aa1422bd730b30db2ec698c712a3994115d2ca2a55917547c51c838d326e49c779221b2196838af15238c638ef1b621d955e54f)
(k 7 21 0xa25d42dd650c52546a89d0af29e63c18aa09de18a718b11362ec314838c716623cd308531435ae21a453c750db21c5588f15a2cce999607550455961162364cd058d6553c97866a4e5acae98f3cc49dc10db18ea18639072c224c5597b28a9d8de0d931c1accd11e1b2718b115a2842bc750b72544e8d5264334b689d1423642a9792b22c4598bb12a19a658d518a1322cc5196f2f64fc5596b2ee4dcf347c0af4bc838de4e4938b31de26491))))
(br 143
(br 104
(k 8 28 0x15e1763cc912ec5f8970cb17e5585d1022b4a38d924e28c46ab22ca8798508a11a428410799225a4a895314652cc288524c2140f64a92f156439751122841c8bf05a594b71322cc2ec488ad24e2cc428ab16e85813e5d99516e5f9372ae60c188b31322843c8850fe122519870cb4fca59270822bcd50af1220ea3555913277821ccb40c2b4ac96531c0ab5e55710f05d9e62644990f15e2fd572541c851d5f1de27824e858ef5d49110b6449d851c7516e2bd651830970952dc5f88b276798b315e34277ad216e9c87798e1568199a1c60875644f8af2ea08a6687b0ba15e4892a17e2bd650952143ccd50bf2644486a94228e8184c8a131c69)
(k 8 27 0xcd4ecef0abb2a5445192a4e49788f18e6694b15a2844389d2ba5b8a916204f42c8797e1eca78b30b89765ec42d571062cc498ab27e1572ecbf0a39933cc7f0af5ac9b96f0cd28e938a314f2b229e6aa1e3bc6f14714f42c548b19764ec2655d2ae52cb58a318e24c5589f8c517624cab8ab29631c548d2718718658bb3421ec518b315624c7790ec385b453d5912a79857ad60cb5649f0c51963f9950c50e67783f8953343bd870872fc5fcb58cd15250ca589354c5649395619a4c84f84fad663877877a1e9d86383296e254c38a91562643d8b317e8591607527c0e322c518811d4b112a2722e88d10a3542ba2b4b58d52fc28cf342c5580ba42d472fc428d529ea5885aae28e93853ccb43c6c87987991666832c6f1e64b8b30bb3bc91018ccb02a54b21e4dccb24e4593e13e6a85accb176518bf2a61844983498e2cc31cab0c74bd03))
(br 147
(br 129
(k 7 25 0x13a2844d9612f22866d88315228c598ab0c357c1b620459ab262c468951522845893e2d29584e54d344b18ad132224205411593642c46299a08f1e44b8db1022344c89110e4ac4f8cd12a504568831122a4a18d11b2a38a18b14bc638478ad98e314e3)
(br 108
(k 6 16 0x16ea5a8e2bc958b32d631c7789512b51487991272282b0895a0e18a204318d10f353ca085b95a2a4468951de2c5591650ad96e3cc58ab2514468ef20e2ad85)
(k 8 26 0x14528e24438cb7102514ac8a313e6294118e13e4e5071aa1aa6d83c941334334ef18b1dc21445952063a8a30c478455e4329912da50454943272274990bc87528a27499344488669592b428a62966b28bf07798a08b38c14c9f17e0e23f89121e18a7786b0ee2b2478b704e9426d8ad30c2749909962c2dc284ad0db2745f87f1aa254d10429862fc6289111a264b30618e26683bcad8a130c97a0e1324e45697313e2acb598e1de3cc892bc2bc798ef057a8a2ac5693925642ca69850970452bcc530c3bccd31650c598669b60b296d25e5ac48985142a389ca9a579321324a9620792c68585998e0d64e8971861aa509430c723c10b214558c72dc4f98a1c6838910b30c52dc4888f19a2a483a1e13a5f86289d3bc0eeb28c528a588a2830c559a26d8950db2fc5987794735430ccd0cd2243bcc50c33cc12e6d8ad19a314a38de1862652b0db31c5ad072bd57)))
(br 178
(k 0 0 0x0)
(br 151
(br 104
(k 7 19 0x2ac4f869126508429c61d45681427195e4a89d0bb42c1765789d35e2b42bc850ea6d84c99a50c12a5d8a310e264429431b28785d9aa1b67985b9de0ab95e6a93f1b21dea293908e284429220b20af13e55c518ab136bc9aa42c348d912a514bf)
(k 8 28 0x20655877aae51c838c796e28cae82ecaf2f626c5486999510e3549d95911e2a44aaaa137554db12e28a18ca997b2b642c9d83f2b2204438b1314334690ee214d79070549b66382fc71aaa21c4d8c73bc1b6ab8d30c657cb71452aa18e478c53641526285baa22344a8ad13a42c8384a9b609f314498691222a44e9072bc214629aa1a72ec63a061b21224e9c6a08838c71b6a189d82a976314a68912842fc21eae976314f31bc23c2c88f2063cc5595511231c4999a2a408a2e97e08a34c15045365450d919a348250d91522ac5788d214d68bca9a17e16866a86042c673361a4cd1465055528640c428931c62fcba8ad1d40e64e5451944e8568af13a3649104793a3bca18c735420c6b0d528499))
(k 8 26 0x588878b496b55cef356aa97b1123cc6d86f3225856f3621deca830d570ee6c4ca97112e5cc6b1962768185fb1652cb18628ef16b534d990b54455c18ab48abad6514c88c396b554b78a889d54c24d6130c6990b0abad6a3a0e16d68c428d53621862d67789954c79a721075443154b19aa08364ab97e354504cb35e43c4e4c54dc55c36d4d2d642ca096609da1e5985990e6885d84ec5dad2534caa0654ca596312220e9c8b30cb36c2cc4394729658d710b5a76584a58ab17658c5987f28ec390b1e638c30cd30db3449b94230618a3354d1563ccca95116136c0d6d19325c43158736242d3f)))))))
(br 143
(br 119
(k 7 25 0x2765bb76579633343788d10e1ec5b4ab0aa5644887d13e18e598579625c416259a2e2742c44f8951221c45089d0ea2343d9592e22acbb1592ba254d90a88b73343e9711329982656b266254e31592762acb888d0ac92a6d442afa15461491075264565910fa68858849d6b0f64592f13b2d48b8870ca4cc2ec2593b334c509915d2d48b96b266564688559222ccd5)
(br 121
(k 8 26 0x6f12e38cad8992765ac6586aa7e3448781ec5a8a11b24ecaf06c85f8e2285172e65d85d8d93342c6b99162ba878a385a97e9f8b28bf32c53c25c598d929445c932762aeb58ab16a378a793b16a4dca39572d67182fcaf106284718b32da4fca386b27643c45932142132c29a2b4812a1222c97e544bb0b73143e8990ab4fc6ad0f0bf5ac2ecb30bf16e2acae8b12d2658e313b53c2d4d11842c417ea394a162aa8b19aa23c5b8a145cb29230d5344245732ec3450f15d56c2ac9915715e3f843cbf1a21ac7d08b9764b8918d129e4582c6ac9472fd3f0d14ec7718714756c1dd232762ec58cd10991a2488688b5091594aa8b110a365590b722ca31a90d509516666b0a4685acb713e61c6a8e318734527)
(k 8 27 0x14627c4c92f0f612c379125642d46515d1dc2acd926622c4b94f16d2b424c4c9662740ce5297615a5889108b1762d4b295534e5eca597716516a9d83eab216a9186f1621ec16a3e84fae260c2d2459550b50e49795724e5798a1273145a9560ab314b70b7156365331222da2b2ae96516a2e25b8a3a9e659c630630665a1e07501d4ab56442aca2dce3112284564950851545f59111a2643e90f34432c32caf0c72ac598639764fc4e9aa0245472e2b58b504ca8e4f87510e196a79910992dce333a5542b2558951aa66c9b98b2f62d4ada5e2d28b8d121e5f8cd)))
(br 153
(br 119
(k 7 19 0x5546d81f4a8a9a34d5715726455cc316b2aab285a95529aa085c52f3645cd6114d28591352364a68d12b210a69858a861b2959610915cc24c9b0c52842dd4509b1f46a8458b99262ae5d8d329a49cac9868b8668718459266bc69847861a865d8a18d63643e8db2cec294f1452854715116633a64453cb9aaa698d117f1b6284a3976165544ad1aa2b65443b96a2aaa68688bb23404ab29592753b)
(br 131
(k 7 21 0x30a534cb1d4a689362ca19550b70ea5041e58533a6281f5472ce3b89d14a18c5592f0ab23c4bca688f2844c834cc316e2b45d8511266c84faae2a29d89d97d13b51c5289d91e13e534aa93b63c3145a8bb14a235830be89721e614bf97730d8709f2ac6887f25e515030670fa244a38a792f61432d4d13b64428c4f8775644bd6f0d9276aa8658fe7185289116a2ecac98f11623c2949f0b76ac4693b12616e6c8d12c633517)
(k 8 27 0x5d8cd2fe51c8b96e49d571b226e628d516622e618a29172849d85152f0c51862c4508b794a6bcb982c4774ec628bb33a504ab8abafa1bc334850ee51d7f27c059ad6bf93ee084887d14a3084b91a13e2eca588b2dc2158f45c14a4b89113630c3b8b331e5549b9b21b25194f11e6989317f29a6f4a39452b21763f98f40c34ccb0cb16536c938b319a3145d9c12fe28e13a6d8c52ca515711030b332cb28c52aaa686d93216136cad9912aa65d3b1592dc5645b98f2d6264b3847a8ec38588bb4bd0f)))
(br 145
(br 113
(k 8 23 0x9782de50861ace5785f25e938938c30e64ad3f0fe2c43e88b09395e4dc508852d651c6188b3144bcd30c5a4e544a38d32b636c4f91e4ec6594b1412ec0ee50468835096b285a94214aa297d2d64bcae850aa66442944795d6144ec5a98a27cc7027d570fa1869393728e2fea095e1fca584f98e15b2bc6f0af23c344628b114a22cd30659472bce88c529634c528c70fe4dd6f1611a2694c39830c74ec3a9372d45fca39530875bcc18adace4dc4793b57456c5d8ab4bd074fc9597b1b624c4f93b28e1224ed6f29626c314a589d2c4698950c35042c49913b2b4b58d909931c31cb705598615e9d8d12d45b45b4af69cef)
(br 108
(k 7 26 0x2b6264c185d19a2b4a3985594be8930c71164ec9586b1765289511731456c49b222cc9b8ab2bc2ae6199618a5b84d8bf88d0ee1f44d95d18e3344189d146838b711722c49826cd32642dccb0b72ac618fe15e7980c531d9d3225f48b9a69f84d85b9e693841d9d19d2952f0799535746196b43c594614cd071564a296125619d335411516444887d0752c4ef)
(br 200
(k 5 14 0x2b6a88931861f4a509a30abe8771aa18a508851963444c917)
(br 98
(k 8 22 0x2dc779575b4e09172d649c9b9570f32856d28ab985db765045984d9a61de6386745930c112b9aba1a66581744e89f156b696514a5042ed170a334c574618b1514164ae9423b23aa0e16a22c6a93f0af3cc0febfa2e4bc28cc705893b10ab295b3bc514a3a4e06d0f2ceab2d4841cd319621c498b32d630c878a89de388b28308c717f32c2bcef15749d6d2ba20e52d670f30ef594a313f15949c9b083adaa18b8aa6be8839454ac3bc2ec22d0f0f345c45cef08534cb8aca1f414b3bd6530c3cc5d8d513e2c4cd87b2ae3bc618d3296a38618f332c41cb28b556d85)
(k 7 18 0xc38b293b12a34cef0ef514584c2aba0d330d170ef12aa186595b29628d070cb21e5646992f1de76443ca512aa88c289dacace8658b73cc50d6b0af0af41c51c8b0876144a8a1a822caa885093b2d42745795620e2bd170b3a0e2d4879960b543c689e616a9797627cf315a50c508c320e30a2ec4c96b43cce86507799aad8750b531c428978f32944e8d124c4bc2ccaf11723cd5)))))
(br 149
(k 7 21 0x1769d9772de779710ef514a0861d512ee56d2f1512aa9f853d575344bca88a51553646196d59c3bc8716f4dc36d27025e69a82ad95141c30aab9075f4c1827687aa21865f93724e4bd030af29e34c9b8db1762a25f9962a24bcad9e638a694a298326e15ea98aba5e25ec28a8a9a2d6b381d4db6741265fa063062825f94a2a636d270aba5ebe82c9967185987712630c24cef31a55ca990729627517)
(br 101
(k 0 0 0x0)
(br 176
(k 6 25 0x27c6dacec19b2a09a70fa0cd364f30db2c4c78b29661661f56b0e362ca18a10e32061e66da8e2b266455ab6306594a18b32b6344a087d54c30c6386c9de8ba4e067364d316f574498bb276354aa951)
(br 147
(k 8 23 0x1de0ef0ca1733bc5a8a528661aca2e65098f1471de44879a9e186ab8429661565f8534558b1594a78a140c40c8b98e62862ab62ca8385987995e45c26cb70af1de2dcc19562ca5f95b18e18e30d071671562846395729e58c9794540c1ed473642b2b694d645590fa2dc9b59cd79cd0a5704da847b526446156d18a21c2a63455917e2dcb195655c53d4d0a9b0ebb8564c368c15960cc33521865b94d1652aebba822a6c58a08aba8a5bd2f0c518615e559e62b6a39c60a992f1e62ac2bcab9a2b38c3ab62a69b8c3b0a1413458b32253c31d0317e7198f16650cdb)
(br 108
(k 7 28 0x1662de45c5050726e2b4aa94f16f264588b70c72822355d34c3b98d09941c4a8ad1622ec4e95929ead8cd16f3452f05b8b22b56d0a19a6c2847a062b63341c89d126314ac8d116245c2e8c1b222dcb2869ada614bf0cd14aa88d2a1e2a2264be9de0bf16e59cd488f33628c5795b2762ecd351c16e8b8a321e798c3)
(k 8 27 0xb99550a509f2d45b8ad1560c75ccbf0b52ec087294c75bc514d105fa9a6a49b9872065049d38c1a25d9a330e38247a8e1a215e3454716a4ecb78a5142c781425a9762d653c81a8e588c295529a335510294a098e514d489710e4dc5b959574a889d0e32b6a78a88892145cca281155d56c564871aa5344ea761261c65349b9552fe54c7995e3556f0f32d6a383d9421de41c719032d4c50a396b2b21a4b799d2aa1ecc515e2fcd310a2d45685796e27e7985796615331c934dc5d8ab3224ec618ef45c14a0c518e68cc394f2c6528bb2e2504689c6282668d529a2baa38b99832ce5c48b8d129ea28cea6e9780eeaaac67048795b2821f4a99d51c634443937322535510ce95134a354d4a5e51d5917d28e5449d2da59557)))))))))))))))
(br 102
(br 119
(br 141
(br 134
(k 7 30 0x974d4714cc458912a2464770752fc58cb526e122598d315e48c3488514e05da669d8b53066d95f0bb282b889d8db2ee5b4bc95f2464fc9b8bf18a8788714f2dc176a495147c2d4a78b715e21cad91f5546c824c26c751025d8a733c33c991350b0a6ab19620b12a22bcbc95d13267454d412b6b184997620c5b9232e24bc8791928c5e527)
(br 140
(k 6 15 0x1635453b2ecb52564dc5989da3e25ec28a88b1544b513229cbe95d0d2529271632ba998ad8a6aba9082ed3b26647cbe92a0934cd230b72145b49d9490ca5e43a88529a49d29)
(br 147
(k 5 19 0xa30ee364da8bf2b623cad1362cc5a9852ea584a68c52c62448f8cf)
(k 8 29 0x1b64ed2916d26a5896316a4bc9b9162d45395122e5f422d6d2b64bca78b290a21e2ccc55244688794f2664d49b96e2924dd85137286b0850d6d23e5dcb196118a4bc4a5514ac15e5daf2052acaa796d2a2b885b83ba9e2942886d9621e4ad14317e2cc204bb2661126297116e5e4b08d111a2d4b1871069256584b6b2a4dd410db292ba82b52912929e448bb25e1f44a4569621a4b89411a21c45a9635742c636d4924416eb18871632c46caaa26e2dcb188525618aa79412e2a68488bb11e25c4a85197e2924d88f8b16a42c69a8a314ec58b70b52cc2d48b8a70ba2cc5baee66cc696d29e1a4b88c510a67855d5525e4fca094d2e623eb690726e19e314aaa9e14f1dd710b510a26c518bf14e254be98d2de19e4989dada2868f8aa8b14d49114f2bc1952954f4a436d2b48429c4d9352865545196317e34c4994113526e53cd913547c244cf16d53499))))
(br 131
(br 108
(k 5 20 0x2144d8b12aa2b4b72d643c58d172862945f8cf27e5b4a793b05ba461e4aa93f14a9789913322e95927)
(k 8 32 0x18746461d174ccc196f05555c4cd3d08619cb28a32ec638bf13908b29caf27e27a9b85390a1334ec8796527a48d4b0af54c2bd2726a0a548c939572761343493f0f254c42a520fa314999472aa49c5f95727645d2b11750c26495ab628c5296b29e4d421d2913e2b46886910a24624ead96b29c9f8712ae57891a8645c59462a661225ac3889913e22c4093516a2d857a1a2461ed1909114d2149487d5242949b0912ec45c9589b0de16caf9291dc2bc62aa625245c5f919176272a48b126a67849cb12324cc2e88105d2649589f10d2ec3484899e45c15e4789f48c24e4c8b61c424e4190f2464d83b8a52ce50c9485b2b42d4854ecc31492ae21c15e5389494a33c4e4b145c9a8628515395941acb1302244b594b48c45c9c87d26a55d2b25e6982565889194627c8b86b0fe6044a8699122dc9f99d2ae5789b0c22042d86912f2ec4888ba6633ca189990a52d21))
(br 135
(k 8 33 0x959472c21ec9e90d2ae5548c94929a4dc4386f24e514bc8d129e1548b93b0bb27c0e22a9175d42dc4c89b21a464aa95729253ca68a513e45ca70bb52c2ed4317e4cc3c850d6313d1631354a43e917364a293904db0e1c48521a9195723e14a9d829d3d23eba83ea961b229caf1765993f0af1712c45a8a53165aca28b5a6a2668c9570fe554a48c18af4aca58ab891a5652cc09792d6554a489f0fa1622dc8116a6288c83ca668b8938b5a464eca589ea7e26695a7215e5d857891a7a1329d96d29211e568a50499365997907928a8c94b1769498616a27699857a462769386910a55c25d4914f09a932294af0fa14aa284992a0892bcad135162b38a796e27659a522462cc868a52b224caa945256ba84a4af2ecdb)
(br 148
(k 8 35 0x4acc52f259c4193d26e5798b13e60c41a8a4dca895d2464e4c897911e2daa193d12b5ccd30a31a6ad86993622c50d6514f232a585298e2f29f8a191949c50d2104f8d315e8b96614a2964f95b19e26c3988115a2dc418a312630cb388f1661bc539431165449097327a5d8295231a6534b58831764fca592b36c2ba8ca661764cc618b714e10e2863152b2f2634a794a28c5984ad452343a88328e5449f9370c349c6d8ad52428a698831365cc269c53165dccc95127a6d42d9951464844289324e978958af24653cd90c329e2ccc687519e1664a8bb25e4cd3b1231768f935)
(br 134
(k 8 35 0xa5a2e5145989529e554ae8488894e44c89399e1164b8a5aa229c5f8b718e1734e4cd8bf0fe5144b92657c2ed3511f54c49c9b33261cab8a38cf16624c539552de59ca98732be07722c678c31265cc2d9270bb4ec6ac732328b85daae1665b8938fe25ca789daa29982148b23e2ec3394614b12e9da5e0a308551c9989f2ca55c5985549ca89b623e23e459511123143a94717e4bc3387f18e3c88c93523e574af89b2ae53c6d9512bc2d6a3a7e0b358c9d94f17e2dca9899aae50ccc8af50449c2c68ba669b8b28a488c88c962214930bb25c27cc30a2a324dc59b2e18ac395f13b59c478a30c329c29c6916314e3b89d91955cb094f4cc9f94315e4d4a8858ab669845c4c9952d636cad94b1654cc9d8672e2a08579472c4488d914f1a929451cc50b11645b8d90b32542c571119244448c71651626da8a07528d1f0a713b20c58caf16324c5451f2b65053512715e13e6c9361374cca888534d23)
(br 154
(k 0 0 0x0)
(br 140
(k 8 22 0x15917d1269994908f1b634c5183e9269789daea2769e8ac94f16a52cb69612ea544950db4fca28618cf11e674348bf14e14aa48c714693849c8b94e42869a6e22e2c45697927a544b306da4e2ec4a8b315a544538832bc539b622c56d271361349f8b393f3166199d04f95e9d94b16e31c1f4539a628e3589e8d233a428b33022762dd3348c14a2ae5d8a30fa2ae2ecb526628e90835a9221421d7525ec5a5615e2ec2bd3d2762a24f56d2d231cab9750a3a7631c43a962769083a90a2a22c4309752d22149e8712cc9f851a560894ec488a327a2143ca9249d1f)
(k 8 30 0x5f0ad14e1dd8b1864592f10e5dcb693b29e54c2ed2b2de55c29ca0a7255c22d432e64dc3593b4ccad859aa613ea586729e4ac4c88717e29261813c30c5bb0e9986b10e4ec9b92f2a6186398bf0f249ac6266524bb94f1b25bc3c8852b654cab8fe1332de55c3ca724b860ca99632eca29371865789991f08b52c95a460c350cc3949256938aa94d286246365276642861574ad392ca4996f19e52ca28a5a922569d8b304f98a4289095e26ebc94f34c5bc4dc524d318629295a6653cbc8af2b64d975))))))))
(br 121
(br 134
(br 143
(k 8 25 0x32e2eaa78ab0b52fc2d5370ada7e8b855a862369787d05bb4a998a395933250cb187d26e48cda9851854cc958d11112fd5105894a0b4d095d0fa1142698d0a554432c8525e2a2da9492d20790e24ac348bf13e5289788b2664488516a628388890f22e82bae298a3a8b68991122453b4e43896b022094ea9a12d26b4a48510ea9c91b122204999790bf07553d751976943e8998c22649532a16a156a48b10ba26453d3b256544ca9652daaa8ab9892ea58cca985302644cc84cb6a132254308b527688858d552cad09691a21a214ab2ab230e3444b87f1164ccac833cbb53d511334ad35)
(k 8 26 0x5244c897a6a05196e9187712e9988795e26ea092f0d21dc4c99e59c9f89b8a496aa38a51562bc5055b24619e595351354cc4cc970a499e26e6293315e43cbb96e8d8a094f276858b09332c44d49193b0c553cb88cb28651c999871561fcac89f1762c4a2aa2628b116a694be9852ea294b8867a92584558a7aba59cad89ba6648c5ccbb1654d4ac89f15e50d1115b4e427e859511324ecad9331629585b8a484586293e21e5985992e5a446c99594315331492d5371762829195525e25e57857962166ab8a0a56137504958912662c5111334e517))
(br 143
(br 136
(k 8 26 0x1163649c966134a197927e1d44686153c9984f95625c28e5d859a9e4fc9ba2e0a52ccb507d22e0825aae613e2bccb04d09f5948b95a176314599622ee166a7865a669e89915714f2643599512623c1c865a661942ec2ed49254364aca2e0a5524b4852a726b4b299531412ac28a51b2594ad0a489a9b2a795d2ca45c410812d4314b109511649cae8a50cabc858a425b813e568c50ca2cc518ab2dc6589711e2bc3e88b27614ab68711355745e4611571e42149954426a5994328e4849e93b13228c9f86ca4e9584c91714f4fc53cbb13e2b24b8a321e1f4254b50990874fd0b14f3145251b2fc4ec5453308523c5989a8fa1946284c8b10825a89d86549c2eccc85d95e49c4585a8ca1228da9e2ae49c2a87d0954e4909512ba594588655b427e5a94f2fccf)
(br 144
(k 7 22 0xbf32a6d4c892b102634b588901ca16b697955d174fc5195f28e40c9583aa6e684b593905d1f422e9fb2aaa8bc94a1029485cc57841272564b53229a833d430b54e49b93557440cb6a7a1124fc9598726a33c9393d4cc4d454ccf0ad51cab87d2564a45788f12e4fd1b09f26a4f53b)
(br 141
(k 7 33 0x164b52f22549a96a53cc395112e5dc5897f19e28cc58bb2c62a29d85ba4e2441bd492be51c9baca19ece83b9952f26d58d00bf5453f2d465462a9e948b6a8e714d79830b749c4889aa5657ca996325ebe89ab022924d4b31351f44d467d6d2a22ac5795f26e13c9597922c332b1b0a2c6ba8b195134425ed48daaf2694a99812fa4ec695492a2244388d130a57cc89375742a2ab88b38a61cc09af3225749598355454533)
(br 148
(k 8 29 0x4fc2656536a61c5996a14aae84c9872f61b4abb2a16a2a85d99eb687d0f213717e50c958b30f23f815649a7e4ba2e0fe3a92f2c627e578d2a8e33a9c81dd3905fb521055d0fa544c50971565cc45d372864e4a395130e2bc9585b89f58c8b09f4ec518b68659792ee6d4579a532a126aea7e27ec398113f58c5d8a7a76157594bc88130254cb1b222ae58ccaafa2baa384cad22da3ea1e22e5b427653ca888b224b552409943c568ab166b28791164e4b495112e2bc8516916a5aca39d918a5f4a48892761e42164caf24a82a221eabb22a792b4d44fc3e93927650ca394916553d2713516b2a651ca795d0ea4ac5693231a3c8b134a3142548b14f21e4ec46947724978bc9565253d)
(br 154
(k 7 29 0x12a858d917e10b564bb35212ac48b3302244c883909a1761cc8787912e4ec938ea6884f85b9a2a4868aca1a22ec8910b18452855d27264163524c393f55c4998332e4dca39272d228c55a061f4998338ac94910b3456514953c5d4890810c42a96a1122445d916116112658ab2765786c8910fa6044cb3216a1a24693f2b223c5187d10326413caf12e22c9993b54466413d3b17610e9fa7217e2bd2b)
(br 147
(k 5 22 0x678852649518a57c9ca7a5b88f14715a518629622d6578ab30e12a6894914a4ac9d87d2fa54c998b5)
(k 8 28 0x2729f917055a2e4bcaf9531ccaa8b332a62c216216878734fcd14f4528c516222e598cf0fa2d25aab22caba85640e69fa9e858379664bc588ac9565bd7914352433cac8d140c5555b26628c32ca789761c2fc688559464dc6281cd0f2dc5982fc5b95311251c9c8871569e9965242dc91a9e08e9987d16a45cadac60fa12a8b89914f56cbc8b52bc15a4a8ab27223ca194915e4cc5995509e61c65867a064598101576555542c615592464cc32a7aa884987930e5d44593f266544819814ac1f4568a51322d4459752c6604a49332565453b0d1195254488d58771632542254f1a22c414c91048b56bd96511e2353915940c53c52a1e05545cc3a8615630853d3928e5e43f98711e5cca994320633c8b10354445c628a38b731e5dd3d2b62c6a19512b24bd49037a1e9d8ac93948c2aab1a662d4bb)))))))
(br 149
(k 7 33 0x2249c88114525c514932be5cc9b9912866144a5490ad51c46d412ea186888b111652c0ee59d292922c4b499112e50c3598d30a5d48896f0fa69a2e18a9f8a3a4e222a88a8888a7e22c599272ae8589c89f48c314b39472e63643e92331a5d4a69854bcaa8499274d44a5210cb2229e84dc9a93d25e46cbf32e49cab97728e48c908d916281893a7610b30d33)
(br 164
(k 7 29 0x4fd4b3065658728a51c6d8a32ba18a888a29a250411eb296a1174448da665e4445511630b743c6d8cf1171e42cc8b2a29485b9a605908b22451a525686ca0615a2c69496b2ba314a88d328222c49a7a24e4195b09bac66588ba5e14d314489862ac19e46c37912564a29352ba32c3e8a315630ca08d115a40c888912fc30cae8bf28222c978ad2bc43cbb)
(br 170
(k 5 15 0x5a8bf28e23c4b8bc8d116a2ed0f10a4846293329e45c2825b9594e445d6d13d51443caf)
(br 156
(k 8 31 0x4a4b1912b29d94dc5d8cf09b49c4dd110fa20c478af047a2e104518b115630c5d9b227cb7294a099d1462d4b58bf19e27e675292ba4f46da6e515730b532c45c5acd913621e948cb18ad487104447924e9b8bb15e2d4b310f1a616a53c528c3156938cb176a195108b96632c5a8931121c45d94521e50d2309916a534a28712b25046194f2c6ad8879a24ec07731eb295d31a4f4519271b69b95f15956ca386da1e33c43d432a24a49d94f4cc43ca2a5e24632cad8bf252c88c3ac226e90935)
(br 136
(k 8 29 0x2e65345056d2c216e298a50cf2c4a385aaa216a585350b54ec33c6c88d96252c529510e640d4f1412b430e93a1e1662dc87ab216e11aa6a2e13e2d4879b634c9ea6e14127a5b95d0b343c6d8ab17691867a8609527a314b719e28c558c3176136698c3a1e26eb395115156c49d43236294be95d26a9984dd33162908588b512a2b46989315630c4f8b322e2ec9702ccc50ad96e428cf13216ea08ca92a29449d3515a4849ea6e26e33c971862ac5d8ee1b216a6287527642c5593512e50c588bb32c43c9f9060c542c9097e0c548caf)
(br 139
(k 5 12 0x1a48553c5a89759595484bf29a2d44f91b296b68a594d12a504b330a564a2903)
(br 144
(k 3 3 0x236818af0b32d4cf)
(br 141
(k 2 1 0x163584d9)
(br 160
(k 6 26 0x33c9f9511965b449953316604819332ba4eca39591a6858bf4dc3e9430812d442d7525e51455c8194317e32c4987d4d4478af)
(br 168
(k 4 13 0x5950b17e3145797528e3443893530a644bc961)
(k 8 29 0x19e18a3b8a52bab28b12ae5149a8d320624d3716a30c558bb06ca5229eab9750a340c5d95b126598a7a761a6658658cf2be264970cb2fca3a1617e978af05b82c63596e949354dc53c858cc9a22c44996627ab385b8b330c2ccb0a4616e418bb01129ea52a795929651c1ac931222ec588bc9862d4cb03589b99654c41a521a25993356c26c1bc4f96629e6189ba7620ca38db17643829e9ea52244588b52ba4ec99a9a2b24dc4f4b74fc5942652716a4d4cf0cf4bc27cbc96117651c4997116e48d751371376649713525229ab696129e2cc6197e0b732c598b112630c264bf25e5789189926e30c358ba8cf1465e45889714a244b32b224cb589ba662fc4dd2f30e3454543c26a32d0f1b24ecce89530a40cb095928a48c7d04a49906730c6589ea8a6145a95917e26a3e8930b748c6889ea5e4cc4cd87176878d311633c8f0b113d18633c5f8bb30e878a516a2ad43)))))))))))))
(br 109
(br 129
(k 8 31 0x13f1162c487a162ac579712760594f44d93b16a5043596509f5351110b56c49d4516712a594bf9592e29e8870d655ca71221fca290f13e9187d1374d44bc8f0b393f21e5349d86b26a1dd3d24ea389309e98e49d211474cc29c4f86b22243c9097624e222a799e242ce829e9094e2545a8ab2a24fc31d2f2e22b4ba96528aa184f499a42aa893a9214e8d81a509550d4722248c5596749ca71264dc26e57a1e26ec582c53723c33c1e5372ea28a9e98e0994dc67aa221e286679768c85389ba465049094915646ccb)
(br 144
(k 5 16 0xab91917613733d3b2664a41f52b2e656c658c70cf4f433c9ba2226eb695907d49c2bd23)
(br 133
(k 8 29 0x24e1465e43f98b5952729ebf893ac6514b889e99e06190ab29064d414e5646394f12249c5aace978979295cc52c5fd4f2be574a998d2e225ea094543431c93a8e1275fc7d17616230cb88bb24622248c9b96e51c4f42a87d17f434a3a4eab827d371161868684694731c3e8972e233c4889b96a2ec690a710614e56a8627a33c1cc538971a69b966094b1a9b99606593e25c638bb16e56cb99290672cc49c6b13526499a7a2eaab8889291e43e92f43caa88789aa1a53c58d512528d89792924c48ca988898628c5689a9662d26598f2e25b449d3d33a50c86865a525cc2cc9330255443c598b151427c49d572de57ca995519624cb8887a7e56ca299d21a50d632822c6978bb1a65452b)
(br 161
(k 5 19 0xcf26a594bc9512221ac5593f2e22945892915a4ec5d85396620c6592b)
(br 149
(k 6 21 0x167166589625345353514a21c264ad18624c599334a42d4bb2ea5543084b89913e184c3a7a27668a1e29c29d5115b4342bd47)
(br 101
(k 6 25 0x588b52ce1f43f9652ca5353716627cca8c30fe23c9e94f1372c4a2a52266c28589635642c50d119444ba95511b4d44f53904796253d2343ca88a7)
(k 8 25 0xb51612bd372f24cca7853ccf46423d112822aa5b96d097a6e3393f12f5cc1dc9a92219e9389b93315e598a4a520934bc9b95a23214e9390623256c6388912e33a2ccaf059caf4f499a9e55426ca7a9216a25e46c938b72ce5892343433c830679362cc8508911e3f833d19246c086904dab62a64b8c724c252a7923236ab85885a93d33ca79354442cc4d89329a4449c8c323629e9a955129524328a519e3445aaca21a4f54713b0b18e66787926a23c5696b29e5941460732bd5311e3b87926a0fa9d94b2d60e6a7a522c6998948b14fc27a8c96d26a888518930a619e578670d64fc5f15b2964ed27254b69552b2514a796f2ca4442c45aab64ec9986391913c328589222944ccad1332522d4b710d0fa56c555994bc9b0cf1634cd1b0b294526a67867a3223c4b8408794a4338af29e4f4b31a29b85991b2324e49492f2ed0f)))))))
(br 129
(br 103
(br 131
(k 8 28 0x4d4588af484b697751c4855d2a614c29ca32aa9a9630ca214629470f6534a5ab21844849a8bb4cc3e8478bf2da58cc308f899a7aac956179565510aa922a4848840aca31527127186878539211552ac5da5e17e2bca78a72921029a9272542c622d1f08b49c9908fa9e5c42586b17652c4092f2ea27c4bd6315628ca48992da43cb513345c24e9e9634ec43c4f5275145544c99b30a2fc8b8b514e6746296f2e65e48f95b2e25b4a79632868d8ac8d5a665f43797114545ca990f29a23eb68b8a7646c2bcb52ea16a5149d93349d19)
(br 140
(k 7 28 0x15947cb89534f4a495b22e4fc2c5433025dc4c8ab1225f4b68bb843a7e264b528a2eca68534518ab2a24fca291e9d845d4516a5b58511f2e25989d96d43c5657513f2fc4ec5995118a5d4c297d2e656cae8bf14e8d8418bd94e23c5154f12a2fc514b312234a116ad96f3165ccba96717e2cc9f91f2665a88f93e2ad27)
(br 139
(k 3 4 0xbb15627c57947)
(br 162
(k 2 1 0x15b49d0b)
(br 141
(k 4 11 0x489562bc518b116a644b98bb4d4b693f)
(br 93
(k 5 21 0x51ca796b0a6184639672ae1ec5a8a8a665245189a93d23c4f52f14f53422d6d2762428889a986242a090f)
(br 170
(k 7 22 0x29c4c97e15920d4f0a722c5ad5b1352b29f89a98e29e578b5aa628c484b547c2654b07b296a383ca661bd0ab27c99a3e2d46983992622447d4f0ba23ca59473161ed2f29a29ea08a8a9205aac630c99a16524ad87b43c9d96d)
(k 8 29 0x53c2a2c29270c894eb99a916a4fca79474d4a58908b48629624bd6b32a59cc58aea1628e4bd7f14f2fca58ab2ae53ab2b59790b164429d9b09954cb38aeae62b2af94d1272f6a38538f615318a9098b2a2a78a3a2223e4d44a85310e51c579272ce314a7a5e23ea582c4c52ca25423e2344a94b19c55a6a1c429c7b10a31d0b0a708518a85a1eb1828d0b2d2484ba8991264d4c593f2a21dca991111e51cc34f42c643cae8c3048af2329512d2444445214f56d10f2e6b08484a79650f65dca6ac62169388f1465acaf95304d4a74f547222ad85588b10f27ca39672e62fca187d186116ad8b50ab23c8894b25e1ed490ab16618693a7612715e2cd6326a2ba9088531a595410c50c54457102c49d94b2fe9e8ab29e24e858c32ae48488b0e6ac5a94128e4fd33))))))))
(br 105
(k 7 30 0xbb18a59ca388f1226044d5590fa294cea468397916620caa94329a0ab14a18ab695925e83a4227a499490a75042bd3f17e0954f4628bb2862ac9f88325624d1912327c2fc628bb4449d842947112294a899d2c63149b97916624ca68832aa27ca494327650488aca06b27641d47286554a08bf25e8b89a897a42444ab93b23648c468ab16251d0b)
(br 101
(br 99
(k 5 19 0x12311a5e4a493e4dca085929a5381bcc54844dd110a74642294305591a50c7d0c23445a887)
(br 97
(k 6 22 0x53a464445f8a315a4ccac9452ee55ca48b52aa8785552b4d43151911621c90848c8512221c5884394e5e4a4862a325543e8c5a6a2329f84897e1625aa0e26a8d941)
(br 136
(k 5 18 0x8794726648c5890b61cae97929e51cb595f0de464a088b4f450d3510e54c8d921)
(br 160
(k 1 0 0x137)
(br 88
(k 8 27 0x4f418a91a7a58c9f8450ee4586f1195c47530a6548d9210752ac3e9330ab5345a943058d3d47c9595135a1f4b697d32a6142291b2865349090e08748c51c9593357c4694d1222b5371910a1a8e654c594b3065b4999912468f94d594156b184f9075645a89bad251c27a8fa4250cb091b4d41768ca8a0b1a7a318b326657c48cb09951074d41b9712965149993e50c4f5370c21ec4cd2b16a5350f0838ad28643aa62e219c5992b04492b2f22b4a797528e5b4a747c4ad330ee2d48da162b22328788724246cb694329a2ac8f)
(k 8 34 0x21642ca72420ea6894b26612c3b87f29a51458d1910b4ac4795622c42d4f1362169b88591221643848853a325c490a461ec27c8109f2be22c289660a72cd0f09e9165d95311f51c13d5e4b0885aa24dc599330b25249584aa323649f08b21ca195309f2fcad08b09f29cbc95d28615643d3305393e4793731441cb50ab0bb12329c998ab47ca18998ab28e958850ab5148795314715653499a1620e9f9372344fd1b02c857c8fa9e4489506f2b45593e2eca98b514e344af))))))
(br 97
(br 139
(k 6 28 0x314a38992f22acaf8ad21e27c3f9112e652cae893a7e59c4989f94521e1ec5595d2ce5394923620e484a495f21e1fc8894d2ce998999662fcb78d9216594a0955)
(br 160
(k 5 17 0x295272ca31ca491b0fa2d4a288f2a256cb88932aa4cc5d947)
(br 131
(k 7 23 0x14708515624e29c4f8ea25627cc528e2fc1d49595a1162b5330ad2ec20469475484214994f43e8a515b18b24e47a6a26628e95aaa2453d2c656cac989302674b496705fa7a959750fa2945d9552f24cd4514518aa8827cc587329e9e9450fa23cb88ad2aa54c9d95128e4cd3f1275244ed1b05d9622446889910a2a25689994f2b25392113d1629385d88e2fc2c47d1272d410f23cb131519)
(k 8 33 0x21612329d6731621c5195f18a27c4794b17e5b4a993b4f44ad352ee27a27a29c5695f1321f4a596742cc19712ba564b288f17eab848d3d5145349aaaa5e50f10b1dc27a8794f2b6555490a554453d4723246c1625389133a2ac6c90b1664ecb389e853a164ed0f0baa324c858c912fc51cb5a562ce40862848a7aa486294a28e5a842d2b0c551d110b127a264a3a6a14742c5f92b2fa54c5a8a516148c8895a9382a9192ec0ea938a310e2acac89f2965444093b1761f4a491126a554498b314a2d46c98e0c394e8788f2b62cca885514655c3b88b4cc13e29d4721652c5f93523624c5d9332aa20521))))
(k 8 26 0xa38464bb0bb47c47d352a20ce2ed47132529411274f41266291f2bc264a307516424c1e47520c5d45294923e2768c9212b426a4eca0a5eaa8539551f425e294a686b07e1d4bb9492b25044f51124e2b45794e2cc2a92118a4282950f10641c81055216232485632d429c47cbb29a2a28c8851265042954527a164418751462bc8d068a3e234439214f437ac62945a94d29226ca0841a2227a5696d2ee2428394511f45c8c859a760aa9384695e558328aa97911a1ac2c64ca3e0f29387d0894848b8ea27aa2853a3222e6286289b1322825590a22e4443787b2f25148c94110a23c47d511465286285d9122ac3c8ad15423e4dc812d426ca08992bc9f)))))
(br 131
(br 105
(k 8 24 0x8d82e85894e2724289f88f10a559230b6ab8428d222c4a82c4a70fe1ec3888912a2ec4788b33c5b85584096e4a49a85da1a58c464c30bb4ad490a288a0c34a49c9232149791b1454642056d11e2549904292b2462ac3f85b0c233c3488f55c3889594729e4a88917622cc509a8ee3149b0ab2922324888d16233ca305b8bb524a50a71225f8a98950b12a68b8ab1764ac1f44298604b9866287f2c61a438861946234ad85399e2549788f1642ecb70c348c0dc468a70de528951624d4a89452c656c518b1986b995d0fe12a5388d129524479233022ec6300ea44a525349f8c332a19c6b09559c3888f12911e538cf2364d48c9792aa4c8678c30fa236539060752ec8c9a25785595d2d613d2524d47512b114128c51232525149595d2c643869091344164890ca2144ac9510d4e451caf29c244588ae98aa98868831625b85b8af14e244bb1392fccb)
(br 103
(br 133
(k 8 27 0x4089f08128c4bd7d2ae2acb29b533a6a4bc9952ba4f446a5228c4d976634aa96104aa7a29c4d93726649c9795718645c8dad627aa68b184488108528c53d2f47c8d98129a4cd2113b23e544ab91756424e8f96e25228c93a8a11b4ec4a8909764bc538aaa9e49c4f89da529a84d59130a5b43d8710721a426a4f8ba6345396b16e2142ed79129534b09590ea51431d555cc0de4c8b15c4116a58bb22e4cc9b97110a5cca293b24e488a892722e26a5da1a2d65645b96524e194c29750aa53442875122554d9)
(k 8 28 0x564458911594e53b2de31cb88bb30caa94722e13b43d1918747d6521e3148697d2f2614ae94f28e45c4a84aa3e554a295316eb1840a9609147ca28398f6214b79ab2521369385b2ae29c2c50f09f1e461d191632dc3fa664dc2445387913654ca294b21a15e93a6a2662d4a58674bc49cb191f2964bd751396645aa3e1d49b92f18a364388bf2de1e43f8c715e1f42ed19112156a188d14e2764d89493254ca588554408b0ce9393530c559ab3325d4ae9471272bca8857a324dca592f13347ca31334841462bc4d94718621451cc54a4b287521a60cba94b06721e15e28cbb1175ac4da762329b8a492223e2bd210c3276aa85d8a318650d35075047902234518af1225d94d23218c9095649d1b))
(br 95
(k 6 18 0xb742c950e6244a984e49130c9a88593d2b654c5bab21fc18cbb0a710e244b532c46cab09f49c628990a329457943)
(br 101
(br 97
(k 7 20 0x4f0b129a4d51b086a164d49f29e12b2461ec9494e2b50f16b15f21c7309b2dc0ea588a313e4584f8d925c1d51908714655c8793312e5a8f21a4c28670ea4ac9e83487929cb693b1565643e82c946236869190a310e22cb10a31c4c512314f46c998b712e14e4f8690e2908438591a21a48786b0e225c958830a72464848513e2b4af)
(br 91
(k 7 23 0x2e25b52314e57c5595521e53ca281bc458a7876919831569e87329a52486843a6e2469a853a162468d8318834fc48c8da5224246453d1b25222c5389723e4fca28ab4cc2bc638bb29a21c468770a64fc46c48ca718c12a56aa62ac4cc975bc2965d8a71b224262845962116ad891ae618e3788309ca46b888fa320b14653308742c4854d0d12ad59)
(br 88
(k 7 21 0x5693921e2ec8f94753c3b9331462c6b28f6629474cc4cc9d91613347da31332e24eca6b0e65448d5f12142c314999854644a485af224618ab689193b53c85ad616d5ad2b0890fa5b4ab8830f2a293e179147224208772323a921236488418c21142bc488812465a8a29592da55818a3c8ad21a47c488892421143e88d1394d45d54548ca68bc90e2465a83387923618c4f93f0668583f9560ce2449b92921e4e49596b1cca7)
(k 8 32 0x42c2a29592927648425cc52721c5331065587b29628c5d84cc9f0c42ed7513f176338558a721c28a6892b296204428830fab186293b53c3c89aa360bb58c8b04311626c62824427ac64a4a70a62143e8ab01f1541b8538fe0aaab8558de0bb22c8716329d1f0d60fc2787f2ca5148688327617c1b8450a626c388610de2144887d19cb7862a1e1e48da4610a0bb4d49092909f4649f86f21e20c3d8732a64698e1675948587b32a2044390f27e5d4a4955029c390a253c45a725a4ca90b2a62042a2918a328e4ccb782549f5644394b06e54d3d47c2669ea5614e2291b0b28ab47cbc93308a5bd29155484ad1291a24d4b50568948b6a8e5f49c9350c663d4f15660c58c45ad65349f0ad1ec2ac872f22466884a97648426a68a5608b47cbc87b1764ac8d14e2d4ad91b2a61c4af))))
(k 8 29 0x13529cb28790e21f41d4af139114569170de2045b8550d12152309f26c22e448a348c358850a643c2287715a1e49087147cb38990de5e44794a13e264832aa08f89b2ecab9ab24e205232c64f42c90f066214569551061bd4312727e2ca58d2922e2c6ca9a5123614a6851aa25e409950ca71161ac5da7a14a8c856aea434aa89da6a484c313b11229c8f96a13b47c529291325244287727e2bcab0ad23e1ac5a94d29245c8c92126a55430d2954c0892425d90f0e22d52327e54c578409561dc3787d14e1e44298a0b18a34f45a93f2868f89b08b1654a53b09f1a42dc4c8ee2342c6949612865289bb021564dcbfae6276a68aaa6a27a4ec4f521146344a69352ec49d0d02995615a4fc7355c5545a8aa842a52569231766182d529246b884f93b24e264aaa8a1762ca568c32c2534ac9553650b)))))
(br 167
(br 99
(k 0 0 0x0)
(br 140
(k 0 0 0x0)
(br 87
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 82
(k 2 1 0x4dc85)
(br 133
(br 149
(k 6 23 0x10f2fc3d95521a5a44094124254430c5f90d4fc08143caa951106484439965886598a21e4444d95521a2b4a09212a22fcb30cb2345a8344cb2ec26a65a6e51c9789da2e26445927)
(k 8 31 0x8d94b27e54c699652ae4a45f99e5545a8b31b22529b92328e2b4878598c530a5d43994116a4448d8751065144897117658cb38314a695712e2fc689474f50f2aa4ec3e894a6a6586993b2ae8b85f93b28e1a659a4249c27e5b84ba521668787d0c624458c568bf17669c419692424449f0ca93d2225a45f8b18c64f8732a62d44b8ea46ca384babe12e9d82543292f2f20972d4890c24f4468910e25d99e45c4d44495b0d25a42b88512a2345ba1e484a8818c672ec2dc3f06751c2c47310e6588797e25cb992f24e20c8d94e2651f11f16a21c4f4bb24e23e5884b96608347c938bb29c2529eae223e4449991b24e364869221a6222538b724e4f92312145c5553728e2b48b012a5d87111a55d1f2ce08b29d631352668699e2644f57105999e444c093b29a514a090d2e22ec8d9222b49192f07545ca3888a1ea184fd3d2225fcb19331762b46992314343c2b4b713251c5a91723649cc3))
(k 0 0 0x0)))))))
(br 145
(k 7 44 0x5658f2e669cbf96b1462ec4395115109f344c9a3e24c5882b98614ebb9471655d43456d4f414e8f96e2a22c8b296d4a44d4b30b73144ac7d09f8c54f54510f1514acb50c32d6574558b310e5441d4c72562d4b79530fa2ed1102d962a18a88b7434909410a72ce9984fca718e51c99a6e34d0b116658af25e21a8d88f2324ec93917)
(br 133
(br 105
(k 6 25 0x4a54519e574a58912a25c4bf9612b65544dd3312b13328a9b895ac6585411372dc4185ba7e2569785b9374f44a4cb17f564a389fa6a2c65644bd0d444222b68cf46c58d21)
(br 172
(k 8 27 0x27c3f8a315557c5d8b1a1e21e37a3e56c344b72e2151344ba95b2ae25d3b05594e8884096a5842ca9aa1a13ea38244a72225c54309f4dc47cb129a51413e9e8bc9a90952f22045e56508b0a53d2962d6aa82447748449c484b514e1a4bf0ae91638a3e2aa9b89a93d27e254388b51768785cc5f828d354f4b198d2f216ab299d2b68f88d0715443289b18a254888d929ac8853921584cf09fa424bd170cf22e24e9ba8208899e50d3d4cc52817eb1a4e45cc3)
(br 101
(k 8 28 0xc52aa25461a3eb296b2c25350f10e5445d85190f344a994758cc0818a2ccaea52878b71222eca3a8a1864b8b68951f4058a1e53a7a5bc4b87d2a22ed110a727e90808927d3d29a514a1ac65b49498e16231c4b95f2aa21c959472225a84a4a297ea082ae3a947286b189b10e50427cc311f2dc58d7725225c4f53f4d42be8fa1a2524d4b094329a50461a36286252a69652ba5542a97930262c2b9472ee2dc8da660a896a244868c528e554a295f5b4c087d2224d4958d12669b82cc5891126e878bb0ee21c638b52824848d9334ec26a688970d14ec8685396a2365b94d18609729d2128217e9585fa8a4ccab)
(br 184
(k 5 16 0x6a448a2210ab28b317e364a69412da644b09552ae46c90917)
(k 8 31 0x2964d40834fca194b18e2f2574a5aaa8f89fa7626d63050ca329656ca984347c4f5772d6154a693f276878aa935276ab8ba946614d4a6a3144294b16e50c8799d29a55cb987727e26c9da5e21e4ed3711f0ab4ed1b09f11b29c4b93b163444aba422ae6189ea6617e1469d96d26e2148896f055a3e20d3f16350c47d570fe25c2252f26646c4ec44a1e534b505fa422cc8888516a1fcab888a1e46cc48c309eac6445352660bf47d812445549987f12e2dc3d8c315626ca6a2e2b62965aca995b25e27a9a91718653430d5758cb0933136122599371b2445270a1a7a2445a8bf166364c091b24e45c9da8205990a4dc999554f44f92751415d50c2e9532962dc4f8cba762442dca316d444bc858a7a1c44ec5886f27a1c4469662868ba3e09a8912526a451ac65cc8893d47d2f1864cc4d945282584bb0bf99528630c9989fab646cd4a6a2d2aa95f25e1354bcaaa8225e8b8aaa6e112b68a19375150d)))))
(k 8 31 0xd958c58c892b65dc9384a8f2595491328696729624e8888da9a12ab685888d16a2a92f1634a4338b6a3226eac894a8a276ba82aa722764185cc7b0b64643f8a312224c8894b1274ed3d16d4fc10aa18691634348c98b29616a2a9752224fc464bf13b4d4bf8a193546c2fd2930c14e4d44a5472d6264869192aa50c9989726e16621d3b46c9e9272725644193f47c0b747c59a364bcac88d26645c9c93d28a5d88d95b23e28ca991916a2649c95924e514418c32ce4f4af)))))))))
(br 97
(br 147
(br 121
(br 81
(k 6 20 0x4aca69492fe43c26c95a3246cb194729c2d94b1561361fc970a75cc1ac8f0b3a365e447a4a2ca2bc508ee2dc5289f)
(br 149
(k 6 20 0x20d1b242718771565142c5031361fc5986b2322726c8ce94f4cc5bd4313312d51d170b790e51cc50a724285842d672323146c91727c13e8587f166154b68d526a4fca192528a9e94b)
(br 113
(k 7 20 0x1432162145ec5150b29c4645b0ee2ae59452d192dc5592113d16e4fca12ea8588530e2949691927e3142e94b16ea48bda4a2322cc3494926a3144290b4ec6c84ec62a322945388f0962b41568c962284a795e588cf2224d49294f2161a4429210ee524688ab14a2b450916296296a392927e1a43f8b726a53ca094933a2844ed6746c4ec9090b16e4fca79492865a84b4cf2925fcb793f15a2949e9252422845589d17f42c6b)
(k 8 34 0x3cace5e4599222065085329c1a5590d67042d94114225d0310e27c968832750b10b22c9d94b10314e6c89d90b26c0ee858fe14ea18968d95142cc5150b2c409f42c8188329210c3d8d21043f8552864fca288b1626284ecb38b12ea1d50f2b45cc358b30a620c4d9451621dc26ca1292364b7043ace5582aeb994e50d210b994f0c62c4d599b13e1fca2a1e579254f42c45954b28e4851714714e5bc4ba364442b44f45ed6711e25c2591129c21cab13d2648d88b14a4ec2e82445294e444b115945c5ac9d93e13a46cb70b12d42cc8d8ab2bc53cb39252ea2b2ab95f0ba4ecb09490fa54c2954512916aa1ae612916e4e89105b91e99a96166594a696723652c4c81bc5b4ec4b853a86166a49331432d412c40a52292be85aa226784289e93a2acbc8750fa4cc458692962d41e452a86174308b13142ce50d3d4842945a8135432c4e085298a5fc5b86295e6bc2d91b0d64843b94b51d19))))
(br 119
(br 135
(k 7 24 0x1190b116c2c5294ecb38528d215e5aca716728413a9e90a2923f85896a2fc21ab594328c5949a84ea76244c09572ea51450a960bf2d4428b69462bcab93b0a3266a298a14251c9c9693065acaba5252c53533274a29c135e1ac525612f20ad2bd3d2762665244185310e2fc57a1a15e8c9b627252429d3d4ac2925354344426cc7)
(br 131
(k 7 20 0x29c57a462849a94d1634ec28d5317750c1d45385d14a2d4e30a75ac0d65399e13a48c56453a662849f0ad17f4f5290b51466289995b2ae90820caf146284b116b2fc2b42b53b2862bcab0ad9451429194d242246be8a099e1629d8ccaa631e5b59113513a13a969330ee51456ab22fd3915b27650cce97d14a4d44d4a70b5a9a4f4b994128a55d332de54d2b)
(br 136
(k 8 28 0x13b13623c4c8852ce21ca78a32b220c489490cf50c9694114a4d4bc92312b2923545a9612b26145350d2e64e4a092d26a18aba890a4616258462a76a385895b54c51c51d6d2f2434a4943276a583154729259ca78a317e48c9f0a128e286b19491565844f87729e52c4daca14e33d191b610e484a58bf10617e628579621ec4acab12323c4d84b19529a6044196d2824c89a8f22562fca509d46418a33a8613a0e2628fe1652749c9232f251c5284b282458264a516219c9109114a328c738c5f41946389d087214518b5594ad)
(br 149
(k 3 4 0xbf282464ad8e3)
(br 99
(k 4 7 0x28e4f4ac879252484568b5)
(br 134
(k 7 22 0x9d16248ac6584a694514d1394ec1621ecc29221c49a9655649189938c5284398a6db069d9932f64cc918c52a650c2b96b14e1cc3d88f0fe41843a962ca29e4ecdb27c3064897e13e4e4a313b162678528e315928a28a8c89113229abc9392c42d4850b133c9685794e2ea5189da922923f8a597e4cc56ca19232a6272588589165ac48ca12965344f8509461c65a857a762462853336d47)
(k 8 25 0x14d10e4a4588bf2b226ca587708553c968345434ec4b4ab8458a729a4794925233c21cbc93a27c1ac5b08f674398bc946276214a28a3a5a3e829c5a9535e4a7969162524b094d1574f5630a509f674691230a72fe4e86a8a529a654c293f25a948db28a2d42d4e316233d6709d0d54f4948cf16238cb3464b3b4eac835a5a584ab93f292514a69171674a43d8968fa11751ca69572ce478ab1674ec51c9f0ac9c6ce8bc94754c4f4b346453ca1272314af17f27e53c51d49119584b49450b59229e8a395e28451cc5057a32315530af36c4cca30c550458d432724d525)))))))
(br 113
(br 156
(k 7 25 0x15e1a25592529e1ec5388b21c9e987594628770fa2ce9a94518e3640ea68922ac89e9320b21ec4396e2b215e9e89b1745a84d83395615e458c1942364a19622988b0d60f4a28610d2704488712c631c508772522645594a2ae2ee55d5b24690a0e26aa487f17e36c95911)
(br 149
(k 8 22 0x16127e524a18b336aa685fa8217ea38889494d49d97b1422957f2ae858a3a322be14146cbf2d41662d4bf14a308a3a9628e2bc2bcb522c17e5798a0bf4d437875102214508a51566c82324e85519c62853942294af850916244b68baa5a54ca193b2c4ca9a346c4291918a2943794f2964fc92862a820de3d9a72864ec998e62362445888d94a364a48790992cc5a8c51424ec4d49f949166314a095e21c60d1911b286b38ab2664b862a7a17e90945)
(br 163
(k 8 25 0x16326a56c9697e0992fd192be1bc4a48f46c5a88d90a16267836d2d22cb993b24248c236ba82c5754949486b12d24a16148d0d36c5d4832e6096ac9212bc4cc579421b61e4ad90b0d6204429811a2294ac836d1b5e450a9214a17eac85396256c585351191643c9210bf524509332828885d461ca295b36cbda1a4d4859110ce56494983242a782bc8f2b44646284c92e3645f93b15e9e8859b328a49490911106464c70264478d26cc6f51919e63d1b14256c5a8d90d622c4291127a5649095327631d43)
(k 8 25 0x1671225b98e36d0b1425b53d2522bc21c2842850b10b5e53d1756743e8b358c29c5f8af4341162c642a0e908568bf2fa4c83e83e9225882f286ac68d8a08bf24236c3e95321a9288393b0b717e2b55928252c999532521fca508d9652f24f4af15929c558b317e2dc63a32094a0e9e9212a652cb096d14a46ca086548c4ec17e4ea169a86c98a122276928ad2321fc478c72422c64ecaf9572662dc6794131a23ca493541c9196a0cf19b29c948c758ca58ab2463644787f2322fd430868cf2445f88d9062ac8c9234444b945))))
(br 129
(br 131
(k 8 31 0x53a7a518bf16a2b2689a30a61dc3589b12e0d653867962264be92314a31ea78a79422ceaf8af27e24628aaca7a9c85fb5e282bc85193d0c191e27a6bd3b2c448ca717e0fa67858ad6136b3a1e27243c2849b1392fc4f56f13956c6399d0fabf84f5572e626cbe8a527e53ca489dab62d4a995a02ac9d1aca297f29a53c50a6609d2b235a7a26c9f14d1612ce484d79391325a4b694510228a588ad26627ca0a7a2fcb787d1356752b06910a2645085d0fa1d42a96b1624944f89c9412fc9589c94a24a3c91b28a6c82ac5958330a27cafa722669d9570a3364ca97f15b534509752fa5ac56d4f2562668794507b1162844b98f15626c9582749f0f2b58a696d2c4564478b10de9d891a1e9e8909025bc1569e8a15e42bc4fa4a2c243c9294554c27c48481464c5)
(br 140
(k 7 20 0xa3a8e6daca2c5791565396709d4cc53c7d33a2d44b836d4f28e8781ec9da1e5984e93e15a5f85595b28e21cbf8ac97e2d4b3ac64ac276878bf14e1dc69ca39334ac1e49d087902564c08b20b14acb50811a44f98a14a638315472f62644b88714622ccd89f27646c5599d17e59ccf)
(br 103
(k 6 18 0x56c56c59a162c5672424d53d08d9661669ca9e0912b69eb5e2725a89cb3a14643d491393144f821eaca7a514ad93f2a653ca497d1464d488ae61f447947)
(k 8 27 0x5f816b4d54d29259cbf0a655c2cd4142c525452be2da9088727626aa385b451d4d484a493525a46cc896728a504af0b5a162165896d2762766294515e57d0f16d1b24fd390a6a422945350f116524a2a662dab187512b3544f9a110a2841bcc542c42d8f0ba23c5a4811212925a4a08a112222c478d20c55acaf18f4ec31458ab216342c4ca6a51409f19ca70f622cb088f15a26c9d99b14656d230d7a16524b095734e57c3d88b27628c3595b09d1225a43f89f2165cc518ad1625e462a42a384f9473642d662853a469c8bc8538875644d94908f57ca2859a4628a3d84f9592c64589595e03c93a8592353c42c59d652fc5fc59d4f36c55c354b7ac29d8bda8e87a7a27a504bc95311e5fca29392ca4cd250a72728b88788595a0d24c947091a7a2b54f0991fc4f87d14a2d4c7))))
(br 139
(k 5 22 0xa19490d9534a29412522149689f2ce55c578ab14e2324d8a4ac64e48d88f24256ca7925)
(br 141
(k 6 26 0x14d5249a94d17f594ab97e42c9da8e1bc9f99d1420af94e5245a90b10d535470434a72323a95e52c9f94153c29d2936c29d670a724a5688ca5621a5b86d96626c6c95b14341c478c5)
(br 163
(k 5 18 0x4291114ea193b14a2b4a58a12165fc91886ab60fe638c52424ac9288f)
(br 145
(k 6 28 0x27253a8254ca593b28a1f4268d90c220cc70d62d457c9d1224cc8790d27e13615a8394511ea787f16221e598122ca9892de2cd6530269c4c90f252514a093915ebf887a864448c8c5)
(br 149
(k 6 26 0x16342ca494128a85859afe1cc3b97e2b4524a529629e4b45691155c444b11492d421e4f89728a9993b05aa16508d594b14c92859a422222fc96a1a2be29d5b1452bc4447b10f28ca1919)
(br 136
(k 6 26 0x14329a1e4ba92125a504cf26a3543b8bf142294628b711e4fc4cd7f15e31cb78d92722b4ad842d7f15e484969411b254c5693918e50d4f)
(br 144
(k 4 12 0x838791222bc3b8569425cc8c8b124a52c6d93b)
(k 8 29 0x27c8394313a5bc19c911594e45987f02dc9d21a5cca994353c6ca1e1425888f10f2b650cbf15e21643d3b24a31409d11655c8543ca092926a4b4a996b0a34ec28a3646893328c6388313b2642747b1160f2b5848a1625a58a0e2fa1b2214968c72922ca58d3d2f210a86ab2ad829d6353c1b2838878c50fa4d46c8711361fc4194542c9f0b110a47842859d0b4f4868d926655843d3b09da7a2c5432cc1794b458a1643cab89c90d364be9352a6314bf021d3b41cb500e2aca0ec3995346504b192931e5acb784fa7a5789996313956d2514317ea599e2ca2145393b28620e1422142a90f13623c59a166387f2662945a8b124a5689985792914a59c59a762fc2bcb12d62aca58851b61dc9695b0db58d19042ca1132638a516a24407a56a1621cc728a2945a89159c41d0d2e653c4b8af0fe52c2f29e97e27a4e8509624cc2fcb307d4e4142598af27636453a1e23ca19252323157f))))))))))))
(br 167
(br 119
(br 131
(k 7 18 0x1794f4a18a516a1232bc4594327655cb10a18f2284a7079116718cf03ca4646443cb14cc2b45a90f15eb38538e331c2849e8af25a38cbb1230d25d9472e2116d5a6621c4a4af18e55c8b93f0309162ed4309f9c62ed6b08315a5b53d042a86b485089d1c64d85888533d21)
(br 99
(k 4 10 0x27a21caa8b52724d48c93b4445d921)
(br 135
(k 7 24 0x14b08722e1b4ab88112948c3f96226a4c8ad08727c58ca727a26c4f4a28db2d614caa83f0d2214509572924e4959224644ad332ca6d9352ea1e4a69612b25442bd3d13d1aa888b6a924e46753b0570feab8c3a8615e5f8a194e4344cd1913b1d355c53a5645c21c3c98a4e82bd291294ec9992b22e29cbb)
(k 8 32 0x58a568892131a60c445710459b650d632a65545094928a57c2b5592ae534a0862a724d49689587b1b656d470a39972b652d234ec4f5250a5a569489e87d2862cc5083ea565543a8a5ace1ccab9222961215bcb3a462b69d8bf2fe50c398b2aae26d1708ca8e524968850de1424e89b13e2fc45c9c9212c65ecbf9570fe5acaf0bf50c538948a12de958b3aa24f4ad93f34c26a5792329a4b43188727659ca394338c4ecab8d34cc09151c4f96308b4cc39a4618a698bf27e4e4aaa1a1572865f4d314e67820c56d17484b295119e1fcac8a39172a2aa925252464bc96711750c45c9f09d18a50ca715b36c868b727a4ccbb))))
(br 131
(br 88
(br 129
(k 7 25 0x13d4cc9098508f4945795114a5149693f26a24a9c891942272464a88fa2468b84bafe2f66ace99af2d62ea9d87d2b64d54713925a4fc4dac624a48c5295a1474cc4d5252422ec3b99e2725e4a713d1394cc9198a1874844f5232be4fc8c8ad18a65851c8f12533c9fa36246514b19770fa5fcca9692a660cbd96b27e5349c89aa7625d0f)
(br 113
(k 7 25 0x4784ed47139132458bb2c661caf28607d22c9e9952853927e4ec5b9812b24d41f5290620fc2bc2307250c5390d0f62c823ca112e29c48a66236ab8b093d5144a50b1572a614245a4628a1f4488cf10e1425d8da12d0fa5083a93a2d44890214222c5a96d2b25149286d2662045689b0b5aaa534ac95f246594a293d25a6449132c4941d43e9591762996707a22c1d58712e12913ca51395c49e896899514d9)
(k 8 30 0x59d330ee50c478d925a5fc29d6306751c2444309121c245570772d42453908e25a5d96f33c2453f0659222ec9b026a5a4e92308b2842450f13228a5b88d85388b0ee5143c96d2b26585e4592aa2745a90d244238b713223c5d95e2944b83a89688592926651ca10792bc8c92e2169f85785558c5149907521c378508fa1066784d50b08a2945b94e1322843a93a17614a3d90b2442041e45288151cab95b3141dc5d8af4e418a184970f233c3a89d1322445b8590fa4585083a90233c3b9652724d89984b95e2444c88b06a26c36850a7a27a49523097114858b6a520fa4e8a194a272539b2698ad)))
(br 144
(k 8 28 0x12e2ee50a6651ca195b3565d83a93e14a51cb70a122c2ecaf10e1a63c8d51030d3294a68b72d64fcb695928250cb784a4a156cc50a516ea9881ad22c64e4b504094e42828e579393144199628e28e3543c94e32ca99221765682453316d1e41425d8910c511ea393334c54d690bb2dc4948513e2b49d0a394d2d61744588726a4fc3785516e294a18912844f8b510a2b50b0505232d222ca19766389c94712e5a44089f2c61ec459330c231c4d8b4976142ab8b7050af254cab8509813144d8cb26a5b41d440a522f22896a1952847109f935284a98810ba55c658850b54a4690d5b069689689121c4a47913310a48ca395315310e246ca879284ad93a2b6569c61224945d5032ae65499881a466142bc81a6a13a6984508f1426a82290211642869a160ea6384899613a5b85789d196354b8903154745430af314b68ad4f440c6583310a1a45a85a8ba104cf)
(k 8 34 0x15e6290b12d36420d232be6449a94d1365b4a89594f4a19190fa142478b727227ab39550cb27c5fc6294a0c513a54caa94329a25d3d23287896a2e46c34c94a163c87189d34417411e818a11a4489551aa4c8699032ec6a4628464c5272434aa90f5644f4d91763444109124a294245032b42324f4a29632163c9331322ec9499e2d4364538bb09d28e5149c91724a22cce95109d5e43e8d92aa32c364d140ca19291322dc4d49e9c62464a50b15921a4946c99e27a2528c9aa27628e919392ea50c878bb3145941028191e2848799d286554ad2362d412946c4c95e4ecab8d313a50ca289b2164fc4f4ad16a3068185a49d46427ca399e24a51c4f41c93a20c9490b28638c564cf16e4d4a285d1b2354628b52ec48d0f59c870b1853a1e9e83c9c61f4aa93919e4349291716a294c7)))
(br 135
(br 139
(k 5 17 0x4a5472ca52cd597527e444ac96f1b231c8591b2464eca192b)
(br 99
(k 3 6 0x14e364a19392529e90d)
(br 134
(k 4 7 0x2324cc9192b2d24e4a48d9)
(br 161
(k 5 18 0x4ac9a88529655cb68a52765644794523222c4e8bb27221c91947)
(k 8 29 0xa99962c4244bf14a1a4948af176364162aba060fa59ca74d462888ae25a4584ce97d4fc3156d02591142cd39712be184628589b2634999535542ae32ca69b69d8509330db42c88a92142314579035142ed4b0bf92929c3d9352f664cc194b27606d8ea4446292948c48ccb3064ec4a53528a14e5449d90b2e22b5590a75fc8f29a2de36457aae54c21653a662ae4ec9717e9e8256ab9b63146c9492b214e99a7225634e32cab92328a564a593b42c5d95127225699895a52bb84e9e611e2ec5e5032225ecb18d79e629ca496929a54c5d50b2722fc9a95551c2524ea361662ce266a393d28a478af10e55c36c2c4629532bcab89f4a4524bf058a8e25c819962665a48893f27a564a713b2665b4a994529a4a52b46428465c9d1b61e6368348ca25221c538bb35436d451a2444514990ba2fc5695912926a564b10db4cc3cc5649d4642c51b0b12d4314a5272554b7)))))
(br 109
(k 5 19 0x16a50c8d94915e46442cb72c64d44292d206252929391424ed3f0e348c9990d)
(br 99
(k 5 20 0x23229c419111a6604ac8d514a1f45a93926a524928bca2e0b340ccf2864349f929)
(br 91
(k 5 19 0x92916274b38bf2ae51c868af17624a69896ab28b90b26a4844453d09938c99923)
(br 103
(br 139
(k 5 21 0xbb15e2d4628b32965c417b23d194ec9f95323658caa97d22220c4d9412724a4a190d)
(k 8 31 0x8d8cb08e5143b9622644188518a08891e8c96a55c5384e966504464bf29227c9c93515e314969622d4aa89e9665f4a09450b34949a9390812b24d4348850e23144cd392aa909630d913a2f85993b27c2c4cb1212665f4b191b28a5049c9352aaa384ec9113a25ca38b12bc4648da920fa2cc4108c962538ab97e818a59472ce4d49e97d4a42449e85891b2961594653b0825b56515e614889632722066a95528a4d44f52910a2fc790538bf1b249446d03116799390b12bc5d84ea9220c9a88534c464464a093d494968a7125554b19391064d4949211369f84889993a2bc9d97b2a627c9f96712e3443c9c612d2c4a59572da30e6586910a36425d3b0dea365a9532ce4fc9c9352524645d9591a65149ea861111225146a9352aa2ec999792b29e855d3d2d640cbe9592c2444b11b21165a8b5a923444c91b42c494889392321e6969351674cd0d))
(k 8 43 0x40c14e1b246d67296798314595032945895515a22c488d92fd172a220621ca685f96288862a1a24a40c256444a68a13cc528b12ca6ac9494946c4ac8b23228ac1894aba24a4789f51c4a4588792b6284a4919222294ab96f11e214488b31361744093f11660d1713e644494d9206799672a2968969032965d85f96524a4b84590d38c2062fc6998316622c4d894a566acbfa2e63c3796b222544ad8e34e446ccb1254ec9a8ba96748c13b51d031b238ca8935272ac856d1748405d94e8b9e6a1886813288a9a22240c428b3504a18a50f2284a49452be4a4408b3ad620632c408a110a539214acac94b1764ec9a95728e48c4a51b42c4e49a8e32523ccab8b124a9e933))))))))
(br 177
(br 119
(br 131
(br 144
(k 7 24 0x13929c51d410ada2e58413d472b2998e0a9a4fcab851ca718a45d4310e57c34c4188ca8e5c4bb08360c6056b1ab246246e0a562465b53d29ac395d10e45cac9772de2944895f2ce314bc852a825c48c9b733a4fd9515b5a451c1d4830a2674ad95932a1069f97330e4cc439c61c62eccf08b9414cc9592316233c9b)
(k 8 31 0xa38c52725145e53d2ce28e5086306b57c6794d17f4eca48e32a650c2c469a2e16250c9e90e1624f5751592ea1329e8538c54344359d2d21623148b89654c7195e5ac4f4589693025cca994d322554a18a12924cc9ca56139434bb13360cab8c727e0c52bc930de5b44089912226ca18ad14e959572d251c9f9792de4ccce9812e62dab28a12ce524aca1e25654cbf04ea7a2ec5889992322ebc858b161623e90d04995b28a919462662c4518af16e1dd5310e2fd190b1091132314af2de27a4e93312329cc585b13d26c4f4a3ace266678c71472ea274aa96729260c679812a65184b4b9a765d8b889da8a958589531732bc4f53b38c2c47d062a7a34851cc195f25a6994114e33c459172fd25))
(br 93
(k 6 24 0x2768c93b55c8b87114a594a99352724b4ac9470d64651121a14545c6789f29229cb392d24a4853309f64cb58485110be5149a92d21a36d4311752c444a318e1625b93d)
(br 99
(k 2 1 0x26523)
(br 135
(k 7 24 0xbc93abd96b13627a298692761f4c58a133a2762c5451a75542fd5709ea46538b89112d660cce87d14255c9d9554fc4456706916a5cc5f8db2a65ac9d9770fa604a2a9a27aa4859d11142554a4a9650c4ad331454348b8b983ca925d4b38db2762fc438852222bca693d29655d19)
(k 8 25 0x34d112c45f9774ac9080ceb385fd6729d230d355d3d2ca11155c9e8bf38c4ad5f13d52448d2519e09d8ce8c8832f657cc58a118aa3851cb143434c48d1928e99824d192dc5fd4b033a8e1dca493b0b75dc5799318a38c679169998abf8a3a4a2dcab95529a5244e9112725049689194e13b51c9989b59c4647312533c33d2117e18aa58ada568b88886989129c91965036d1155ce30b654c459332b22fcaf92519e52c5b90d5ac2224ecc599d0fa27a62a4660cb28a12aa52451d0d1231a69985392b5acab95b1c633d3f19d28e56c4ad331c64d4a892d27a5bc9fa86087444a492d1424949095b18a4f424a4cc4e92d51c569391654645cc88a7a28a6744649d142bb89298a2224f52b11948455a462325b835a8633ca3)))))
(br 131
(br 103
(k 8 27 0x18a1c64cd2104c906314538af136364b10f21c64383153324a9e8a98d616a6a862a06242968c38cb33a514a49730d28584896715f28ce287910e68457d471aa9d85885cd3b51ca695f2a65acd08791f42641aa96a42a19475bd333166cca98e318e2ec43ace534af84eb220de6986b216306d08c8ad650c2d5752fa8689d93d242102628a38d321c81890a861e493125096a869097e2664b4ba9732a250cb294928a3449e93b564276578810d326c8189f2fa24c328c50a61c46a89083c94e4e89090a2062c4b508b2642166997e31c51c5a98713e242ac9768b82864893a1a249499125484504c51212d4588518aa962998c38379629d9291768d8b68b6a361f44895930659d0f)
(br 113
(k 8 28 0x2fe51c9d8484831572d4488a514e5cd3f13366c4858706f5bc438bb23613f20c3b9510f2524a293908e66cb993d129106614b28a528a24296939129096928c7b06a384197132a60cad9a131e5f44991b2ee294b3aae26421c1d4aa8c52de1bc9c9292825dc3899b484528b610e4a492a7614a5fc4f59556416ad78cd92235e508aaab22944c93954c59c8da1a61caf09fa7a4ec4f51928646c2eabe03c91b1741447730e4b453929142578cb2449490b08a0ec9f83f2d61e4398ea2b429c9914a1ec4d829caf122438578be0d646c9d0af2dc36881041a7e46cad8ad13261cb987b22c46d5f28627e998418912ecb1)
(br 105
(br 93
(k 4 12 0x4f49114e294408b709d21ca18b111620c4d933)
(br 95
(k 7 27 0x458d925224c929532ca28e1a83a89e132229621642d86503aa8654c9f83f2be21c9483aa564e82746d1b25384ac9928e54c6314714e42cd112528e594ad94327216c6891955c264691aa0fa1ec6c98a2a6485030930ba29c3d9590e23546897d13a8b8434a30faa4821a4e8d14ac4881da8e45cad95e1325b856c85903274a5)
(k 8 23 0x57c5bd2b0f626ca31061225b4244b12465d45184289d1bc1bc428204753155909d0de4d8af89e90e6a86a848cd52852129c28c244498832c41d4a119c42cc7024d2129c589671465281621e50b2a614a45a7e51c9189d2be5b89e9210671ac94a8e29cc79572aa3444f458a5631d6b146322868c7ace242bb895ab62b6ac81ad0310ec18122164abb3e63d5b0936740d97f32a0d63388705612ca98b88a7282604969212c21f4ab8caaa20b2ad8428ee958c748c51494a2e2b24f43198329a55c9495518a2724e852a5a43451d1924221c4191727e2d848c9118f4e4ca94929a55c968a895b4ac4ad2904b20c4accbb5e60c48d5307b45c9f8c75ecaf)))
(br 129
(k 8 24 0x242594911bccf97f2aa2645295118a5cc539393141649310e34416422c751425885088e18a3385893227a4889e95a27a564cd88709646c3d89594e34458973274af09189314a18c2386f0fa22c4c93f2bc5f051d212c45689b0be524a08991025a89187110e2c4bb037a7e46cd90bc8a12aa132c58794f4438b51232ec4f4d9306316cd91727c3146c8a384e98a1acaa88b2769e9670be2d45d97316c4e42b2b89412b69e95529215ea6891a7655ca9890a2e60cb391b61c0912b4ac9451aa9e86f33a314aa87d10a45c4c85d1252c48d8b50ad16a314ac9172a62c52114aaf83648b97b14a9295b14e4b4908af9254ac8d9512fc48c9098e14e2a29d98310255cbb9650d524429cd92be5f4b589da8e15ea98b29552b421d5918e2945a8bf27e5250f)
(br 78
(k 0 0 0x0)
(br 135
(k 6 19 0x5891b2924fc958a51365bc99996514b686923255c9f89128e2bc4c8a529c2b4518c727c32cb71490f231cd90752464ed5912b2fca1887)
(br 93
(k 3 2 0x9f22d3d27ca1)
(br 99
(k 6 21 0xa714a5388b2321d44d95a494918930931210ad4f486a1659c5195127c2b5390918de534c19172fe5cc4dab654c2b694a760f2284d90a72bc48c8313f2864ec528833542b4d11672862dc5390b22e2b4529320a142cb5)
(k 8 32 0x16214e674258654f581284a295b2524ecb39530ee1c43086b1a22da6c9870ca378bf06f26ca3028c814acb59590ee56ca99671cc28c5f93b1021dc9310603c9a21743e9210aa28414e8d8ea54c3d88312656c6a89b0e62fc654ad0bf4f46f1474ec2c43f2440775bc2790e5a8364bf2464f4508771362d43591627c10e27c22c1e43390eaf9532365185b16a2043998a2569f80ea589462146a8d90a731428ca10a311c8d88316a9989991b2dc48429d5f2ce20cbf88528a5649e89f55c0c51f44585d07d1544a5730960378c6534910a71dc750632fcb11060ea18a19c3a90e2142c48327a508918c51464ac3e93e11629cd515917e5143e9192a2214d109110e4fc508bf0d2214b51552b4af)))))))))
(br 113
(k 6 23 0x5f94b25221a9f890a7a27a88863ade4e422d2508e55c438a391b29ca98a39e64ec31c7310d28e4e49a93d24aaf86396e162578aca664645d92b)
(br 135
(k 8 28 0x8c8db1291222bc6c94917e2d4a593332c4f55706594e15e6d87d5cc465110674ec36d351232765985989a9e643851d232ce81857a3655413a438af0f65ac19d571160db252ab92628c658ab9b23141266d8bf0b532c6c86f1165250b1965550b28a1f4b596f1aa2942c55110a0c61d4a30cb31429a9a8852926c84c97e15e4395f252538948aa94d29d3312913d21d7714b1b68ca56266232a391b4340a2a7a9589316a55ccb26a22c8693b23651d43173126564889572c25548591b27e48c9d92b2868b8658bf14e584a19592aa2d450c53a6a23699917122444cf0b319645ca994526a48c518932365546c9112dc48cc7)
(k 8 30 0x4a4bf2be5fc9f8538364932521ecbf13e27290a4a24a9193b0bf34c4942fd0326c34d551250bf51d0d1472064383cca72ec27d3313f42c34d4345c5fa2e2fd1724c5597315e2c45d8d314621c3795f2525ac9a93b26650ca390d0a342c4d99e22e4186799616646c8595f15e48cb712531c42cdb12313f083252ad93513e28e7989b11652c5d96b14632c29d33088a7ea1863a8a564b997f2468593b10b2aa4ecbf93357c2fcb724a46459a7a1620d3a5a4953f2d654c9c93521a4a41f87b28655c908d31465448d93d2fd2b)))))
(br 157
(br 119
(br 131
(k 7 21 0x4a519048849aae58a4a28a958731454f48b9234f4488c513e3445089b14a50ca48ad13d2745a90d2724642c55943c5342c49d27a2153319e1191172bc0f8472ea144af9431565888baf623287899ab216c3892d2ec38cc7)
(k 8 31 0x162724d895916687a7a4d4ce95b033aae5d85d90f464445390bb4b423cbfb5e4acb589b43c51d8b08b2cc55ca10bb3144f52309d5bc2754b2e64b4ada520932ec51c4388f25257a420d619c908733561f4629b110e504af92911648ca395d1dc2ae9598b2e65844896f2aa2aaa395b2ca9f88792350c4f4ac94b24257c464aa9832b252c9e9435aca0965362574949a62ba1dd491692c25949e8bb49402ba221764186755cb78874aca194b38c2b68cace33c2c4499211664f44650f4cc23c52c9a89b33e5ccc895928227c6d8730b5314a1a46654a99112b64b4b3814cb12ce4b48c95e15e2baa39bb2d650c3d997296718d319e2ed0d062a8a60ca695529255c0651dd4714b654a99694942c426c8b2f634ccf12548433c8c8f2306958b697f2e65548692b10e1e52d0c543c2c25893929a5244b4792429985589195e60cacab68b8529292b61ac5595515a2ecc7))
(br 89
(k 6 22 0x1192fe6da564e44588ca66162869592963cc96887a3648c55d030ae0971e636d0f21c9095b0ee49433cacace27a638e3)
(br 131
(br 88
(k 8 21 0x18f314a89332364649e8a104c84548cbb8bfa2e4d4b5a8e26c244ad11915a2469a8a516a2729293a10e2445189b0ee24c9e93332c21c8305508f274438630ee5b4368b515a26cbf8a52ec21c3baaa0974cc32d612e650caa91b252878a3862a324b4b994322e56c9995521e4f54d13524a21a96824c8f4644b425d191261368d87b2fe2443c8ee14a9488c84987d27a929871474a4cd8bb2b24b4af0af08f1dc368ad48c25c3648f03e8721bc5595e439c613507723d1b42c09aa7247a061dc274bb07720c4c80bc91174494a308124a1bc4b47d3644b43b936146658ab92517657881a1e09a3648187721e32c2ac7d2d68d89283ea360da9694521e4643b87228e0725798a67881867544b4a7a54ca194d28a4e496865a4636440d4709d56c2f8bb1254fc9490d22e42d2b)
(br 159
(k 4 9 0x9691b42c928d921ca88e315946495929)
(br 153
(k 6 21 0x2ec6c8833365548590f0ba1e43ea46ac837a4a4e86b13621433cc515543c21e4ea7a1042ed4506f2e64f4629232b26c84f8c532c33cb509d2b4244a114929427c970c51dca30a517f2ece3)
(br 81
(k 7 17 0x2852d24a63c9128e306878aface8d8ad25621659d2917548c3154516d4f4464949672f649496939274ac84897615a3644d94a21e5ec5d8b513a2445091b23c4f5231422929297521e4e847aa2554a28990fa2d45289292b27a464ac98a24a27cb29b22a23651b1232ce4d457d1951d03)
(k 8 27 0x4f4919572825144c9532bc2d93d09d0b395a438c50ee284a19761024b96b09f24c5fc6f38cc988b15f08f15e514438ad1352ae508991352ae48a7a1226c85092e8189e89eaae314555511964348b89aa36c785d93d10257cba8cb12d0fa5ac6a88197645ca12162e8b5023c9d16a5cd672d624ca888b18a4348b89b15646c4c99e1232320438ee71ace5784eabe42c46ccf1163c85793528a2acaa8bb61c4a43c98e29421c5686889d1aa8c8d92aa5d448cc526a61c38c40d232aa57ca989b1b23c881a2e2321e49714a0f26390b09d4355913d13d1425c4ce9492865a4949763645746598a2eac18cf16a2948693923246d0f)))))
(k 7 28 0xb10f311e58a8ea38cb2a6bf858a96554498718f222ca4a365cc558bb1464f42f69e865ac22b48881c4cb0cb63c528ad17616ca689d1b68ca1e16243c9b0f327c15e32c558a11062b46da364fc4d90e1060d6cb8b12de1424b89b21a61c518cb2ee95857a46051a5687a1610d11e50cae87b2fe4d49496b24a28cc19492aaa393d13643cc71231254fd671a617655c33d3f56c43d1709727a46503))))
(br 141
(k 0 0 0x0)
(br 172
(br 140
(br 145
(k 5 11 0x51c779712ae1a68b94b099a0e5450327e27e4389f98e50c4fcdb)
(k 8 32 0x66c23d7951c33d4b14731c33d6b2a254cab8ad4b456cf31173bc598db21e0fa0d6b38c196723ca58ab1a61dc418839361fcd795722e56c21e589474fc5b95f0a715723c3e90f2924f424c2c5652744f5672be292a29de31629c559572b63bcb30a721e41c5b8a33442b628c9d14e2acaf8b72140ea589960caaca7795a176126779b62ce28c9e9770ee65c5b95329651c3f9572be56cf302b0be2c46594512634427c688911e4275851661f41d5952fa484cf0f309d40c21e4e95314e1f46897132a839aa9984450f2ba56c6988b24252cf31562ccab8bb4cca28b114624c838498d12e2678799964fc43c678cb27e6a8871b65fcba8bf18ea18a3816c229621f4428688f257c5989d4cc6d8872ea484a18bf18e52ce303592150c7787710a31c6d9031962fcad96d1c62bc8697529a5a85945c50315626c59a6629ca286915e20cad84f9e62dc5f8bb27a5fcc5))
(br 135
(k 6 25 0x689962bc7794715f41c4994516521cb8a7a196a191748c6c84e89e94e42832d6522e55cad0d929440d110932d4868f319e534aa949)
(br 129
(k 7 28 0x10eb39a2ba8ea1f45298b1b24cc62857a7227a53899a2e27a43a4619614ead8cf2ea2726296d48428a9189ca42b0856d3927a9a8ab93328245c9a92d33a1e42752114a4fa0e24629c3f9211b65dcb98cb2a621c7989f26c2429993525aaa8aaa7e2fc6390b0bf2aa55d1129252c598b5)
(br 109
(k 5 15 0x51d232964e45d9572aa48448d4312331c3198329a4d4a4933)
(br 164
(k 5 14 0x17e77a662964ea2e32c719851aa5945a8c51e650c9e935)
(br 158
(k 5 19 0x1a64ccb79431965c46c87f1666acb993f0b118a5551109f4d4c194d2be55c798cf)
(br 153
(k 7 24 0xcf25a55cef10a3640b133d0759c2c5551172dc598e312e1566544b4b12aa2dcd591e1fc4f8b3a1632ca095f27e4d4a5824cad88112259c5e52d12d272aa8a39aa2ae554c504896265851a860ee568628ad54d0748479911)
(k 8 29 0x5945288f34c38d0b14686856d4748c4f93915a96891ae628e4e5412d28389fad620e5bc4d8ad1761fc4b95554c38c792222cca194b06996227c56857ade654af92d0b550456ca19c62229f9551767789189c8a0a5a8388122245caa98e085a965444b8a328e3450d0e22bc9c8ad2a656cbf1231aa584bd8c522242c5a94b2866588590733ca6809142c41cd32466ac639511465cd2d2a656cb095f28686857ca8a469c94d19e9a85385b44b9734b45b99714e51c5d95b42c56879146584b39393cc2f658454d3548ca19ab3165e4a694112342cb58b39964fca596917e3cc6791155c32c2bc5552d15a1765ed5b15731c2bd5319e14a4f8a3ac24d445ca1a7227e25ccb15b216b7a0e11734cef0ab2ae50c9a95f1574b4d593f22e655231172468894b13f3cd21))))))))
(br 88
(br 54
(k 7 18 0xb718a20e45c9ea4a164bf22e2dc4b55f0de1fc5d1074a422e42cd329c4a48b92b0b6778b090e06720650c499a91964e5075f441d230f359428e85a6a0fa32c25d6111432c9690333c18a50891a062ec2d95522e50c1150d12b32d0f)
(br 34
(k 8 25 0x434bc90b1b224c5288b0cb23c0af51c538f359c8194619ea5834d173bc2fcdb2460a715e95a1e3e89727a25a24abcace4f4b293529a838a52be60ca58db27219e799031de17e56c9c9431de4ad1711748c12e95a1e1394ac9e89ea4a36c4ace311733c45cef2ca43c9a857a46d48799022e84c9071b62dc4588115629441ca31de26687821e3e94649820c4d25c1062e8c215465a320191dc3c8958d92aa0e47186f13529c6d8811f45992310e1e647829d4728c25c478ab07329c4d0f32941f4cb09993528c8b92b43c77823c7d12b2645288b14733c778db12b43c56d2d2064f49195e07d3cc550a4464bb)
(br 76
(k 4 7 0x1750345c4b8a319e21c598db)
(br 72
(k 6 20 0x36c838bb2868b90729a38c3b8db1e60918baa38bb46445d955e41752b0ef29a2c9651892941175e4999472fa57d256048585e51943c0ba5794b2663648590f29a594968934349c935)
(br 154
(k 5 11 0x1072062aa9a21d0f28e48c59a5628e2050d10f4fc6792d)
(br 82
(k 5 12 0x1234fc69a2e4ac2f10742c3c885a1e4e445c5b0af12e798318ef21e4ac858970ee5f8b3)
(k 8 23 0x1742966295716c91a324e4aa8a3a5a0f29e83e83e98a9582bc1698a438879662568790319662894b8a0fa96817ebd94b4644b0ef20c464205173cc3cc87a8622e9983eac25c49ca9a09a0d91e4968aa5e50b13d1460aa578ab21629c465950c54cc9486a1531743bc81a2e1f443ca3a1620e968dba4620ebe89e9065085188123286828c24c3c8189463e88b94241c5d2aa4ac248971022cc2bc8738a1e6ca82e8a136415e34c2d8ba2cc4383eb2a1645549440c7993914648c57aca1392bc6992305d1e4aa995156142878a707d15e0a83c92928c2acf305a0f2b28831021e84645d14238c9488712e0188ba25c1c92628429a3c89a19e4d83e8c60f252c858cb1de45c86939302438269660f22bc3505a628494af14626c7995510e4b44baf21241f4d90a10f4184858590b743c338cb1b21429c86c9e62a9650942049c85b0fe494bb)))))))
(br 82
(k 7 17 0x29c5fa5a4a50b11943c9189ca0621a499750c528c464c705198a24cab92326692831855885102518c741c252498a110a22c5783152928cef0a10a326c538af2ec3bc3bc2450b2fc839c6142252a493325a57cb29232864644ace312b3bc184b324a5e42fd0336c27c6389593930652c7989128cd9)
(br 98
(k 7 25 0x10727e578ab2d62cc5b9330fe2ed671c648c2ec918af3bc818cf21e1236542e90f2e652448d6510742c214a70d3204598838e32dc10a878ab40c798878630ba2dc998b33bc2cccf4f42bc558fa20e1690f2d652cc18ab0fe27c3882e9de95883abe13e858512820f2285230ca24a3e81dd2b0e20b44d95b24a50ca38cb10b27a26c5d89f0ce22ca8a0e195291232dc798cf0325187991720e8c8bf)
(k 8 24 0x2469e8d20b46c86d1460e48ca7a2fc558b316e1b415e5f85fa068b93326a0ab3550b0cf4349185998e28e33c639432663cc41d23232354a30f3216a58949332464ad0f10718e719320c232a9e8aa1b2282464999251b248cd110a4088b8d910716645cbaa4638c2c9612922a28c90b08b85294868a6a1b2928b88ba0d43448b9192166a8ef0aa3c89f82ccd543c779b610720624c2c95123242c6393311752c51c6394b25242c2c9432323cca30114d945cd12462964ad0f1234d42fcdb2641c8611023e88585b883a4a9e82a92629c998e33062168b90d252654a68958fa59440c21c95a161b29188121440c9e92b52c22e2a92910a18e439de12b214638ef20624c5d94624642cdb0930db42c534bb22e3bc86a1e12b1675250f16741c8190d1b29a824d0710713d42c53a1e2568b8ef354a1))))))))))
(br 147
(br 87
(br 113
(br 104
(k 7 20 0x8b20d3b0ea25c2652f41c9b8ef13651c2929ca3e14628e5b92f1668d97f14736c4e52312525a56826a839252924dd3b25e2dc818db21c9e82e87516e2d44aa3203aa0e9c9230a3232ac848afe13cc68db1de21c9e83392f2fe2644798f40c509561b62d52b)
(br 103
(k 8 26 0x312ad825a3ea3653c5e49125e20cc395328a56490a8e2a6b993d27611936cad89125e4ec9a91123653c558b311b47d0306da8e2d240cc693d2c45949128a4bd2532a2065f4ac8db26e444a3a8223e0a7564be85aa7262c62a0e20655d3518b51c5b8db11f44422251c5b98f26ac1833827922ba8929b62ccb992f46d63033a8e1224951b20e514a914d4ec4e8b3116264a3949152315192ae26c252a395332260cba9632ce5244daf20ea9688528a4fc54ca28c094551d2527228e9a83ea8227651d2117553c53d110c54f4f3)
(k 8 33 0x14a2064d51b2a62acad9872ca0fabc8a52062f2929452524849e845a326d86da1a2a640d3911e24a8f8439065f84584a88b09946446c6da4a23c5197e252a994522220cb9846d4f4ac36c4595927a23ca29212a6a0843b0e17e3185711b1163788d2b640d4709fa1a4944d8ab27a9784455325e6c93b0a38a38950e61bc3f9673566751b1224bc819492724ec428a315a4a45092136c8f8ab2d42950707510726e5693948c46cb192b2424f4818d911a2229d91f2cc26c2c8db2dc79846c9d88b494294ab25224a4ecf32b210e88883a5e28e4454114f48c1569c92328e3ccb50a6a8e4e4254f32dc2dc3e88b2b621c348958de25c4e88da5e24a9d941164c5)))
(br 121
(k 8 34 0xd909f2763557321e444c48970c546c568a91424844689113228a59c9e92f27e4ec2ce53c8da324b49793b2064fd7316a4e4a08b591b4942cea29030b2534b086f27e5049cafa36446d4712e4d44ec9ea1e28e8882069ea8e2b29a8c59120711b225d591629c8b5146224b284b25a2557b2d660cd59062d62d92913d2ea27a45a3227aab85647b252a9841b362528d8ac96b1734d53b27e14f4e51113d59c92a3e08b40c59c97a329084485a94659ca088cab24bc9e8628f236446a926783154f23c51c9f94d0ee5842992d14a4e49a9452b24846c9411324f49288b2dc2cc928d55fc494ab02d5192bea790315625c9e89d28e48c879212222b4508772fe6d8478b345c1b2629171624f52b)
(br 149
(k 5 21 0x23e244ab10e53c9a8990862fc6d8d90c629caf9171a2236a393d21e20c818b3)
(br 109
(k 7 21 0x874dd291a228c2642ccd116a67a1e29c2b51b14212e2fd4711915a90848a221533445f97f2ce868a3a4a0b127a434888a72365f8b33bc4f843cd11364f4a09252ce4e48197f15a51c778b14ec4dc8d93d20626c909112326a8868ef2529184e9291625b95b43cc189eac64b49a8753465ac9c92127648ca089f24a1fc6791121a51cc7)
(k 8 32 0x638ab2fe83887a9e18a8890d13d14e8189d09947c29cb108b1653bcb51632769788690f45c2551b09c9565f82acef3444f4910294c728c6a8bf236a385944c90f31c31d3d1a23644e8911662fc8d8b126c07b10664cb58f6a384b0548871ac539160f63384e49eae626a4495343c0e4458873451f28245c27a22e1065a8f61f45ac539166bd472a66751913927a29d8b11f4942e62753927a598b585190f29d9b19311f116b59a717b2d68783f22eb18418af8d6484449492a65584f56b2fa54c9f94528253c929192c6b388ca764bc116a3a361534e4bb93d2f25bca798f13562c4d56b25e5045ac2aa762e622c56db508e1acc590f58c43c9e8a327c62c9e95646d072228190d1364dccf09f14a3bcad051a46314b7)))))
(br 77
(br 103
(k 8 31 0xac93d2962a53318a2144cdab25e5144cc6910b54c8c88893510a6d86da1a3569da1e53c83829c5485498a41d0f0ea1666c8bf0b32444f8879624644bb0e216ba93f07d1b25248389116e4dc0f69988b1332dcb324210d2c511083a166393958c9284ccb317e778166428b14cc3493b1b2a185891114e5245987f2321a4638b738c1228589d0fe464a18971c6558858ef18e8b892859a92292bca3610718e2ac8b97313f29ca689e90756c9d8d529e54c9b925272b18e32323bc1f51b28623c38c548b121a45c859662dd2d0851322dcb393d0d95042c49e935276215331aa10b07f4f4b3344162889c612a5389989d31425a598c52a40fe1624aa223154f11118a2dd610588c5514bd95327628cb98b310f674b19912ea59c9789e9c62d82dc9d1a41160faa79332c4538d51113144a8d10c52a4348b746421e29cd118aa48a1a4223226e588c52824a49aa36058922485532921626c885494f3)
(br 88
(k 6 34 0x11127a4e4b59650f652c4195321a3149597e50cb988f10e28c9991b0b638c5b92322e3cc5086d9564a43cc770bf2cc42d2d2761666c8ad)
(k 8 27 0x7190b21a48c409731422b49d92d2524f45488f1b213e36cb313246c38c28cac86296a29e9e88f13e2e64dd0f0c527a514d912e36cf32421e64dc56a362169688d9414948696e18a8192b12b2522844793927a27c8d903166314d50d53bc60c9693d13712d1ac631035e4a98731661aa43d1110b4849291908b434778349630e62ac909731462cd290879b69c88f28646c6288d92f364bf12b24a4a48187521a29c6aa2e17e2ad074f4b09491564dcbf9452de23c3f95b29e50c929112320d91424f90b40c5985b9c620629e6d92f20e14a4b4990aa344264b517f50c40d2523256821683ac64643f85d33621c3587d17e23c8882ceb1a164fa7e20629e2d4a096b2a652ca19292b621c5b8a316638c41d0b58cc510b4340d958d233bc4bca78bf10e484504ef1664443650313d4941c6819b62064f8d12d69c862a2e1632324349d9b64f432885a0631453ca71663447791743cc7)))
(br 82
(br 99
(k 7 22 0x36d0f29250c9691f0db0f22d58d0a31b647ca1ac616315a85a824e442d4729e49451c5050b40c36c7f10b31441d3f10b28e2b4d905645195a838bf087276888b70ad52c4ed3f12322c6d84b4116a092d14ebf95a858a7a1a20e40cb5232718409031294e42b4d927e36cab0504ad4448687d0d64848c8a918a43c504ab2d64945a8a723e7785693923e2d4b59252f21846292d12529e5ac628a340c908a72cc42d17)
(br 131
(k 1 0 0xe3)
(br 95
(k 8 24 0x20d2d077132a197929e96a8e57c4b4630834a4ad8c192915a7783b9666d8b18e62ac1dcc523e40c5184c847ca34945a8a72ae21d25265472c265427853d474a4af84c84b28c51d2f46c36c730fe51447c495491224652b0a70ab4d50311f2b41d45b2061cc9a95921c5387f1464bc3189295a2ac5147d25208715651495a4a4a4a9a3242d2d0a3a4a1d40f62ad2d2864941f8db132959291634dc81846d2d2b421cef504e31031de4f82d8ef09742c2ad030ce1c656873166216518a09034bc5251f16e5ac5a89f444256719474e42b6a49571de32a3588f272444869432563148f8a314e87917)
(k 7 30 0xb309d9e68f95b21646c5592b0d21c43c9471120fe55c4fa965ac22d1f25e1ec38cab0b723c3e9433cca088d9de4ec8b8a70d924a50ca29332824ec3090f116252779660ab38d2b0f315645c9595928a434539411668592131438c8d85b1b24848b90b1e628a8788516a4d49695222e38c5650f25e48486a7221e29c5b96211651c7512228e14294844a166d8778c527243c588211b2264799170ea28c9705190f22e0fc978752422ac4b98a818ad))))
(br 72
(br 86
(k 7 27 0x12a5f4a3a1643c9c9592225248c9530fe2243d8ab162b29172fc1c90726647c12a0db265031562065897e2425385887241ce31e628415638cac8992fc81832aca48c8593d21e41c799b2132272718ef1e64ccb50b32044288d)
(br 95
(br 131
(k 6 26 0x22c8b175030b655c6c9493561c44789c9465d49699e57cc682b22c4cf2b629ca49160d651ac62066a851a5e106a582c68191f28a4fc379164e4a593e21c514ab0f646cbf92b)
(br 139
(k 4 13 0x5149686f1de364a497f25624abe9392b2354a390b)
(br 109
(k 7 20 0xef4b4e307b52455a1a4dcad97f25625a25a71a3219ea28859474d44ac558ef5042ca968950ea1cca19571a29e88593e1569c8274588ee879210b6a5613a598752864e44d4ef1c646d1113d3542f2bf93917943c908b52362ca46c5aa3250c5944e4b528a25ce30b535503)
(k 8 31 0x16b13514913558d0315b5ac9094529a292859a116b2169e82da9e2ac5393d2ea5e4a4a3e64ca09572a6644b18d51466342ac599a225c9087147cbc99d2a6b594b1deac8a5a6e0b2ab25b56b2ea55cc09452924b49298313d504a9a86678858f609aa3650d630b64dcab88f2961ec418ef156438ac8ef4bc2ad0d16b5fc8c92b22251c24aa393d28a29c8186f11f05886b16a1654746c9099e0babf8a38b542c4944391926462d3902c4cf594ca9850aa42c598d944450492858a224e4a4a562720eaa08992ace3055c1ac559251734d56b47c47c8f25e28c3d88fa9252cb39371de678770de4348c9112fe51c9593e28a42c40d4d08f94933d5316620643881afa1ec2168f93929a1a44ca6a1dc33d1110b3640964f4ab8d90721eccf2224e55b16352c4f57510335440d2f28e4ad0f))))
(br 131
(k 6 29 0x1164e4929790fc378478aa26a3596b102588d11520ea51a061a42d8d931a5d41624584fa06b18850b12727199e3bc8d8d512e48cbf92b)
(br 113
(k 7 23 0x5388c86a40d251654ec32851d652a412e494a48b65a8538d228e484a094930a15426a220d24a881855514cf12512a28c3492d14e524338d12ac232688b528a4448511948c4b45653d1628588592328e1a57f05a9250ea534a496528a4f4cf10a9c90d06d94e2ad2b02922d9e68c92d27a4e49285321a25458c8d88b40c2d4851391a416a264968854643490354c1a2ac97f1e64ac9d90d10e558b197d25a859110fe8f81fcb31dc508d9)
(br 103
(br 89
(k 7 22 0x558854f44b4d91192c44e82e92a0e4be89e8d14d4f310b206a48a4a722069988c9b603448147d3512a2b2428428aa30e4ccd90d14e4be88c9b62641b69eaf287896a8210a4d52111909d195110429e640c5e4550db274b516527a296a48d910a5e4a09332724852504aa068b85b4689492824942d8b14dc55858a3247cad94322e40d1b099a9e4f4589af2ae2229b8830b55cc9d8a79b224a4cd8d13d4848f8ab13e464ef)
(k 8 24 0x28e29e29c8b14727ca5881a661346c8aca6a0a740d632762729291110b46c0aa272929162642547d1031163641a94e07529c9285529e22c4114f286a285948f14e419e609709522c3f8a32426142a9e65142d8d924a4e49aa6e24a8b8116538470fe1ec3093926a3a90b28a20c3e89922e8784c9190aa42cab1032ca46c8888931614ea193b29e4d4db08b09540cc591e59ca7845b0e11c22c83027a3e50c39af67990f041a764b89da7e12ab188194e0f3564b693929a504b7853aca2fa99881a4a14ea787b25eb589c8e59b12fa43cb1a3ead84656524255ca093524a4ec3494721ea584dc9293528252c979e68d84ba2e0d62224399b2821eca796d29a2b2538b12b64bc29d632426350b11f29252c97917099494ab053a326d96a0baa924d49c93725a494ac9212e610c5486527a2365194f22eb193328e464ef))
(k 7 36 0x858a38ef2f2514a089d25a2649e87336c2d49711a4ec5093924a1668685aa362246a9211334442cd030f616a354ab14616a2162749f47c28cd90ab23c365170358db274508890d6664c086514e4bc3786911a2149c9793cc4b9432561e68c8cc8e622c4184f9461b64c875206254869451aa3bcd143c588a9))))))
(br 99
(k 6 19 0x2249a88509940c94842a160fe2a8ab12d5145047510b27c26468a1e2066a859868a1e38c6d99e19e6286d90b0ad2cc9193921a5a8b183e8b738ca29532964652510f0694448c9de4fc50d17)
(br 103
(br 121
(k 8 22 0x47c598478a738c4648f96e5489693511f166928b7116518928ea5b4514650d92544f420925214215590aa0fa29c9d11f1a44f4928549c6525411aa286494a09492225e4c50b710624a8f92e17b2ce318478a90e22547328611c2dc532a617c1bd191432cc4f8598fe28227c8b11b11653885a06125364831b6a7825cb70d928ca189d34426a6e23eb68418b6534b084b89b916a194109752447d6708b53c1188191e23e33847a9613a6d828d1f10619c478d142c134b311f1a21f48516d0d22143387f0fa58cb09431b64ec459034fc52c58d3b49408c1f48f1662644286946cb5)
(k 8 21 0x3d8a30a72761061549d96a22c4e58b40c4454b0831a45b85b8971465045389916a8d847ce32061a43595725a1c44a90714e2dca90a323e38c268b72361ad0b0a714655c9688ca0642c548e336c40c8c94622c3396121a4a49c96a2dc889672964dc5e45b1b68782dcc591606743cdb25e23c40d070db1ec36d430b138c36cb194b3bc4b441c9e92540ca28951de50c7195216a2c41de6d93aa3854943292444539531622d51b2fc2a45a8992cc29c4a90d27a23ca38b713d2a4a18539b625c2d4ef0aa2748383a9c646c850b114652c9d838c5b4944ec831664645a8a721643c22c6920e27cc513b2224fc5f887a1646cd9))
(br 131
(k 4 11 0x15a4ec5891b21e40c4f8d516a2fc5192b)
(br 113
(k 8 26 0xc5504bf862a3e798830d9264b70f623c9d87d0b72ac12a5b9112361f4a10ea40c445392562c418a5b95f1e64b86c83c96214f0e6254ac88f2322dcb12f2224349412724e8ab0fe5f851d4f24a4b49c8690ee5248185d0962044296328248c798a11a211f25a1dcb2903156589412be54c349231423cc6893a4587991a14646c818751164e4db04ea565641a88128a48ca38950f622c5588f11a3cc5086c96e4843a8b10b7214a709290b2221cc3c8712fc818f30bca4a6d838a822843f8d91592cc364a7097194468990b297e134508412dc428a32b42fcab8aba5648c979651de2ac20c2e8ab4b42785591618a3f88d91e2364b85f96609689aa3e3e86d8d228eac895aee20697945156314bf16623c918ce4ec5080ce4ca8e6c8a314514e5b8ad10a3cca9)
(k 8 31 0x2253743ca391923611646c969112925e46c93d1a22849e9b22d41cc9d13218a8c89528e146418418d6216bd8a909d22cb70b72344a4689b67984c95a0b543c8c8db0f628c4e8a91163549f14726e928464b32ce42d1714743436c2ccd14ac28e5a88d28a4f4518c550c4ac970b524a27c50962166355030b31b22dc868b12ac2cc589de02d52b20c4f96325222c1d52d0992a44354710f4f44f5570e621644456a36153274ef1391fc2a4a712911b5243195928a4849e90d50c55ca187d16a46d0336c1fcb31b22c42a44e88f21a2cc5890b2ac6297e16e21627e6896a15a6c88d0fa2a44b8879aa1352d4ab30e1ec29e5ba3616ebc85a9392c4a1858a761a24c9251de2fca5879a5640d1f)))))))))
(br 87
(br 157
(br 119
(k 8 24 0x13722c43c7d48c9a92d2524948c855a2e13c2b4878f618a38d2112312a5a891a0e1562645aaae15620cb28790f64a44c8ad1668d8910d526c56c4f8a7a8e23455893117594a889b1c646438d1b1324a451cc727a698719a205298a5592123243c4d8d113234d2b08d9c64a4db09190d24219c20d1b11b34c88871a560f628e69a2e6288b12243c4c89b1b6364b10710c51392b25348f9b2514a491945cae895a421263649489d1661acaf92d15247c558c54942c48f15a22e24a6c95b21e4ac8f88b041314358f60d945c2ad512ca4a492a822321568890f4f4236929671524848c911122284879b628e56c8f84ea325949a9250f62b48793d344bb)
(br 113
(br 131
(k 8 27 0xab91b4944d48689358c8d86f13751c1655349446c978ee1324bc952522ea8c88ca7a5644d494ace09e27292a3e67833ca91465655d0b98b54948da8213e4953f04495263859d1b48c32cae8a31522aca292f1325086395a27248c5655d28e13eb5951123504ba94d26e23e97894a365549e91904394755c5195509f6445589fa5e4e52531448c1f42c52518e5649692312a4f88d06e1144c832cab88727ca495912aa0896a366c86389509b98e464919570ee2744389712a2844294f27c55c3708a2b41bcb116a20c4889929421c978c52ec27c5d8b391f2324a88f0951f44284a99e07133c9d15924c4b4a115a40c9785698e19e464b514721a4648194613e33ca2a4a18e47c990cf46cd1)
(k 8 30 0x25a4945a94d0d65049a9492fe4a4519631234f49f91925e09f1a6504c72b66bcc588f2ce2ac91a422cc40c928a52b49c897aaa46c488919a21a25d8464c53cc27e4951926a4dd832ae1ad4757c699512d266cb992d2da50455d4f1831e6c885a925524908909222da518798a39228c843a5e28eb184889aaaa9ba362de2828193e232419390f34a44653d1470b12ba5ad1b167484a491910a3151133c464af892a06958438a38a3935434cf13728e928ad0cf24446cd91631964f80e50d5bc9796b1661221bcbb0912ac10e558b530246cb89692a22b49b9492d62549793d3449186893f0cb33c5ad1b1764f519139232958519592322329f8952da4acc396f1524f4568b124c52821a5a87d242b68bb26e544aa9252564649e98a2724a49a8d924a4f4990a516a4944c91931c04f4d4428fa254529531b25bc598bb18a4ac21c18a4f92e46c314a50c516c46d4713a33c59a9e1dc9b8c74451f))
(br 121
(k 8 26 0x11b2724d451a1e11b43c43966564515232d64fc909670a799629e46c8cace29ea38a311a5cc4989959c498b335e564ae87711b53c4348d89e0be51844a422368c99e2325cca78f62b416d22c9099e2b23d8992362ccb792e0a12d46284f1966a827c49973236458d52d625c25c952ee19cb39212ed1f04595d53cad96722255c4c88f99e544a296f2c64b4b59214f41af1dd1b23261cad88327e48c9e8d91969288d9292425ac8c9872f624cb196f09e2d49293f26c33c9293d40c435411671b6244ab89916a9782ce65a3e56ca69351b2514969212524f4a3899282494ab859a329584189b12e1dc4c94717632cd3)
(br 105
(k 6 21 0x136274aa891142254b594127e8192f2562649e8d92522062748b9291123649f94725e2c44d99e26eb989bab6344868cb)
(br 139
(k 6 24 0x60cb18a911a1c43b96524a2cea386b4b4c59752ba2ccc1a0616c4b97321e4dccf0cf26c47847a424bc4bd1f2365bc4392b)
(br 109
(k 7 20 0x146658b330e59c4dd471262749f89b11e4a4ad93d25648c10d3447d23254cb299e8d93d0cf4bc9182847d4a4294a916d2aa3448d92f2aeb5868a56162a784595912e23cbb0cf24d0f01ad2b28e46c9492f232234528a92825d8b51966a83b94f19648cc7)
(br 89
(k 5 20 0x53c9096f1322b4b986b13a59c4b8d91264348f88fa6e4a4ab8aba3629495923)
(br 144
(k 1 0 0x9b)
(br 131
(br 82
(k 4 11 0x11925e494b28b515a22c558c1a5255c8f959)
(br 151
(k 4 10 0x19e81939252434ad91923e244c786f)
(br 76
(k 5 13 0x68a3643c8c91f2ae5b426cb128a3549e9291031b29192b)
(br 101
(k 8 24 0x4a8d1152292ba8a38870b3a4a9181f84b5acca9531292acc38918772d458d5b2c415658aa2928870f22845494f1252c42597516a54cb5873116644c50a39632c55917f1a2162ca894ad657427ca309650451ca2969494ad8732a66c8a389ba4a24a4f9872ba344a798f282162ac82549b93e4943995323653ca09b256c2d4a396b2825749a94f0e243c9b86b32a46c4dc9f18e918de0b513e1dcb11160a1282344ad89b58c4289115a314630b148c2c55318e3d8928b191f27c9a90f18f55ca98ab28253cc1a7a08d93f12310c8fa4a544a695911f53c494872c43649f1462144a8ad2ba5048d058a4660c2295d15a21a469412ae46c879670953444b8832ec27a6291b30654cb38751a221c468ab16a47cd516321e316ac90d28a4d4a79412ae16713e3ea4a66c9b8ab2e6162968aca3221e5485656354c4d4a394f26e5cc5d94146ccf)
(k 6 15 0x928932ec43d030852d446c589469a94f28264449a1a2da4a4a093d27262828c87a363e8819062aa58c9c8bb59c47ca7ab217628c9b33c13e51a4612a2ea8d867a3e2d447cab21a126928439b227c918a115a6892b)))))
(k 6 24 0x354338730ee65822ca34dcab88f97624c4188d9361629499e23e4c96729e5049688fa5e48c5288f0cf4945592b))))))))))
(br 162
(br 135
(k 8 27 0x36d2336d5b2eca986d92620c1ec9b13d32c53c3935e1deab8a9a92196379674a46893521a1a297937032d2953c498d527a22d2b0db2cc574c512b29c9195d29228c9f9572ca9e93715b31c53d9f0fa5aca98d126a5344c91917e59cac92f41c2a4cf094a568b828e6595f18e9e93f1661446894910e4dca68bf16d464679352d645c95a061963149e858a461bc59d490a791e6d83b8fa1b64f55308f4fc112528a914e26c990992dcaa92f04c9628689e8d517e598a392f33c354a7a724d4f3)
(br 139
(br 99
(k 3 3 0x34d534bc5f887)
(br 121
(k 7 31 0x60567315473761fcbc8bc8f65d45589b12558c4989296756c81851d252ec51d550bb5bc2ec8f1754fc3144795317651d3909517e234488992065d4b32462824acb89294b411e629b20d94ad2f17525e2566ca92092a8e2949c8931665f88b13e5246c89511a34c6ab0619f4acad8b325e59d0d059a525a41a8452c2214ba9832824fc919392b6b2820cb12dc46559)
(k 8 29 0x12d48c819191322aca493f0f22463652511e26cb2826492a0e2ac869412ae4fccf1474e440d370bb28e17677a5628e6a84a9a218a1dc418d11253bc9b855ace1628188b11e43854cac87b34c9c9652f24fc8188b1362acbf08194f34c52a5e03da56cf88d0ce5bc4f8a128e64c18ab38a71b22ec428b118f4bcb4a5626446919153284a487729e5e4d313e838cf0fa23c91a521764aca48174bf364b28a9a1a55cac8d12ce23c9c92f19e4dd830679472ea3bcb393727e3144589b13e8396e1762fcb395511a24c595032cc20e8192526e2cc4c8a51aa2dc5592917e4ad5b)))
(br 148
(k 7 28 0x34c5398a23525106354ae94f1162643e89f16e5e4658c719e07d0b9a4aa388358cad99d1427188f41c9c8a712656cb797758c378ab35e264bd88f28e61c31ce32563bc2846389f34cc58aea7216f13e5ed0710734c5d8991c62e2638d9494af863a7e918b302945f4ab4ac978c719e9295d16629d670ef36c79983)
(br 134
(k 7 34 0x2446c80bb21d71494ac8ac8e322d07092a4655855a7e60ca695f16607b48cac93926a464968d33bc2c4698fa0469622ed2329c4fc95ab628e4bc8394d1564e4b198e25e5f8639321963bcdb06d9b64ad4711a534c49621c4448a92825a4ac94912d2ae9f89595622c4d8b38b118a5d8a0b424e44ad3512548c698cb2a2464599652b62dcf30db18b25e4d4c1883aa64e49f9c667838d07142688628d38cf41d37)
(br 121
(k 2 1 0x49523)
(br 154
(k 3 5 0x272838db16659441d5b)
(br 103
(k 5 16 0xb3a0e28c5d9772ca57cab99d19654c4f84bc4bd6320612269a0e4fc5d98349454d3912f4dc6d8b3)
(br 156
(k 6 28 0x51c4dd2f27a29cb099d2e65b43e95748c2e89514a53c6894126e4bc294992ce56c0cb4f5714acb2a0e25eaf89292f2d659cad95f256718a3b062fc6d94d)
(k 8 33 0x4bc9b89189f3649688712567cae87d11e5e4ab96529e344a08b717e59c9f82c45fa7a97ae256c34c990911412464f9c62e221d5517b045ae229c68a462fcb3891a56594ab95b2ec08d32c628628a9106504498a54ac32c8b0452ec2e2958b759c4acef11236468a4a40c5c432d6327e55c9596b35e54cda90330a25cd299b2aa1234b4499532d64acc295d11a584d299b2aa698d54f4a896926e1123bcbf2b6a384952314e5044a8a9a5e59c518c520654448c2f291976314ca9492d25545f93f25e9e937132594ad8c713ed389e971565070ad93d14a2ec4a9512ca1f4a095941c458919de2645b8c715b554b18bf2ac4dd832be36ca68ca85b93228e4f8ef1232ac28e4398a2062fca98b313e6d89b891a06af836c5fa06a68ac857d0351c5989f2a63bc5ba5a34e196919761b63444c95b166314919754ad19)))))))))
(br 121
(br 143
(br 95
(k 8 32 0x3e9250de1a4772f2244c997b15d2d2548544c8a56889352b260c10e8d82a5471ed5311b5cc2785487711e1f43489122e564a3b760ea23c4a8b22061623d8c607b2a64944aa365a459d4927e4e49aac60a746d6b07b15728e3b82c47b45c254a70588b6488479394449593556c23c888750b20ac92858ad2254a986315a4e85288712a494488528c64b4aa9592d614e5686f26a12221c3c8591ed9503b86f20c9287b1c454c1524394a494e30ab85d0e613ca48671522c4a525e4d49283f8a66645381dc378b10712748894a21c568330b24884883b8b145cb98a71ec4797607d2da0ee52822a224d47b1225ac4a93f2640ee2744790f20659cbd899294438a90ae2569a8488952ec58ce323659820c6f17624445d490914e49a8488fa23c164a70f62d41ec9935440c888994f410f51c952224d43d88c8b6574478790d21c4378a924a2b4cb)
(br 103
(k 7 23 0x56c8da8e60cbd8b194e564d796b1c632c29c658de2eccd93f0232362ec1c96e26a1bc5cc331c627c5daae2b658d870450e62745d8630234a757c3791616c3883e0b658c8191b2cc12a8d88e06f28eb19832a65ccb595f59c1963390313e29c459060de32c2d44f90622c9f8b70b666c4fd0d31655cc18d922246c87)
(k 8 22 0x16721e2369f9112561654a49292b206658b3058996196a38b3a521768b829d6313a2cd830b1234234794e41969faea4644a42ea5b89594a2b4c888d122364315850fa4a96524aa4ae62c43145d0ee56c869512ea594ca87910e48ca3953292ac88188b88b9626ca5a09f3645b8b54d42aa3148c97629c8188315a16e60c5889516355c574a710f24654c8c9655b418a53a066583f966274122588f64953d0872062145088309f13d43ccb2321ec294790818de2064a8fe1768b8628fa1068d89d16a6a86a848cd529cad9250f608f1ec5d0f214a46cd90e321c1ecb11064ac5a87d0b697899)))
(br 139
(k 8 31 0x25e34d252724655b28e564448fa15c1f47b0e62b64d8629aa2324b4592fc4ac529592824b49c88529c4955512b28454d830bf2a6bc81ec595a44582948192d494919411365546a97624a46c5390f23c2ae95a221764956f1190a514e214bc8bb5244896628e4fd650529252c226cac9692ba43cab9492825f93927e34c97a1a12a2ecb493e25634cd914714734c8c93f25e1cc4d90d22222c6c93212921a4acb111627c6a96a24a46831e47a4a5648c95725a34cb7)
(br 145
(k 6 15 0x4f4978cb11e1aa53896a4a21c62a5e3649488b1062cca50c525e5bc8d95725a4a4b112f1f4494e313218a5b89ea7e1a6958b5)
(k 8 36 0x17749408b29cdb0663142d9290dea39490294c530ec788cafa5cc6a86a9b633cba98529229a29aa3a1a21aa095514d2aa968d903e94a33c6c95725a614a095554421a8d862aae2ec4f9532a24a4e315b282465254bc12abaad60a68fa4b448a5e5546c8e324a5bcb29812da54d910a4a8ec188c9510ee232b9ab22328d99d147574c89a94a4718cb3026d46c9752c2236a894930a5b45250d2d6564aa983282494b296f59c0fa14e38c1f4d324a4b4a88852944f88d0a526425a3151b3545a8cf1b2978699b65645988b1964385652f4d44b4a3a7219e818a0a2229a5049296512b4a4a985fa06354969352b232d3f16727e3546298b28e4945095516632cb593926a22cb6a7a13d26a26ab282a4bb3545349e98a2c45aa525650f06f1966549f99b2de2a4718a52b2444a092d24a4d4b7))))
(br 129
(br 103
(br 136
(k 3 3 0x2324bc7191b)
(k 8 31 0x11b0909968c92a1f454899316274b38a090e584c894d2d25ccb28b38f229a594b12ba5449297d2720f65452f18a2f218aaaa7a2fe2ecb98b512a54cc596746434c470bb61d0712527a32c9fa6a12f45c8d8db26aa48b309716618a0975acb13261169e8952ce12c8309738c25c6897621c22e5db7607d22e29c8306611c3995f2e656cdd8e30bb51c59af61171ecc39772ce2549e8afad625c438a71bc21c21c689763389089aa7292829b162e65acca9652e21069a9912ba59c928b397b45ca493d2ee54cc58d78de61cc18419c68389c8588f645c92953292464ad9755f45ad3f0910fa2249e85313e4d44583e9622342ccc524212e5489aa4a27251c9a9191665a83c85992210e5aaba0f25382a8aaaba67c2445d92e29cad9630b597b4f49687d14e20cd783ea6a56c5ada72a6a3851cdd9932d69c979232be8de658a4a360a63442c45d8a91322d4688f662c1e45f09729c2387323657c719834bd1f))
(br 139
(k 5 13 0x16511b51c8f89b4b49c86f2de48c4d8b313e494bb27e22c978bf)
(br 109
(k 6 34 0x97aa64bcd197b2e656ca393924a69c1f58338cb294d4dc3f8992465646989514a52451d19122274588569212fc38cb51aa3449f891a1e12f4f45f8e32ee60cb796510e464ad9472ec4dc4394d2e251c3f96f2322ed1b)
(k 8 28 0x32d2103792a1f48c96547c20cb526e1af32cd515f5542ecd10e323e5449e88d10e3445da5e18a47ca50a5494888991660b111e12b2c463111264e329a14ac188898a12b47d211aa4f49289b2fc4bcc71d70aa8fa7a5848c9952425fcb888f91a4449287d25623e9a89ea821969b85896a294978d10d531c56899166918ae96d1aa314be9652a66544a935232544ac8ad4fc2ec51cb12d61628892b13a2ccaa94d2924dc9c9192a6264528bf43c5648b28e1f4b487b34e2f225cb1883246b59770960deca91925a2462b2b897730634e9a94917d4e5071a74dccb090a8e4b43b9394ac2c456a7e50488827a91a3e928c096d3865e49b92d53451d2f09b34c48427a2e92f2b26287910e0a68f84b14a638990b11aa5a8b303787117626cc5a7a60c9c8b327e5349593710e2745a89943c9f))))
(br 113
(br 131
(k 8 24 0x52858c2c45b98114e5654732c33d5b18e2c65ac439592e662d2f26a90852b2609751d6f13515b485392a20d9b36a38912a613cc389747c1369791f434678cb316644ba8b121c4f8a535664c2596b33e61cad90d26a5648b2ae056a4227c5496e4e43e89114a4b445a7e0b725eb18929a229c3197612528e5b92d26e0ce654a69490ea67cb297d16e4a4cf0b72944c867b224fd1b0872ce2d4379530c627a4d4968b7951236a38bb32c21c9093d16e544c51a211a63863932336ab822c909962ec32d7f27d23)
(k 8 28 0x88836d2f55c25e6d98e26cbf9211574dd231de07d0de2cc65a222648f8d11114bd2b08b57c2ecd312b4fc47c4f8b75ec2be4445b8994bcab9412d629c6388b06592f16e8f8992d6a389b1b64fc9bac62461b697ab628ea69290c516e4849685fa6e264b5995322534a0828e4a8a72ae4dcbf16b6acbf852a221a44d8a909e2345b8379762642dcd118a97897a46494344ef1234fc15a9b94124a4a455c39a5e23c5049797631e9f8d116e0534dccb13751c2ec8d36d1b0a3a421a4a492267c51d2d25e24a338b346c5949b147242b8848ae62e24355b1554fcc8883306534b393527a4e4ac95313e4a4cf))
(br 143
(k 6 33 0x27a94ac61f4ca981195544c489eaee564a997d2d25bcab97b0e656ca493f2aa27e9098313d494b58bf1951aa3443e9250ea484bd93f2925543995b19e96843a6a444af939256658b3)
(br 119
(k 7 29 0x628b329221c54d7b2c656ca696b26e43caa8699aa16cac9390d318a91834cb195b0fa48d174ac5a8d111b2824d43a93927e58c418632562c48b10f5442ec5991a16a2fc990489669e807b5ed1734c91a8e1664d86896e1765548890d20e43cb38792424f44583d9664f8a895d2de4fc9c957282554b192d24a484868d11620a74a4459371a217639a3651c918a396a1765985da2224656caa8d14f4db)
(br 89
(k 5 23 0x9c93727a63cb592313d4d44a4972b25044f5110ce15c969210cf4348c86794e49443ccb1b231463917)
(br 131
(k 8 30 0x4d84183b92d16e091284628de2d40b23ba6e1769a86aa823445c4439351f5230635ac18d7b08913d2c55316355426e3199e19e3999615a9f84da2e2944c841890ad254cb686f13229c3e95534662c338cf282a3867a6e2a2baa362364d84c88d8eaad83dac614a5653904c8b21628d88511b254b39220d5314258992d626d2301aa3152945c91a3633c59d4108ba8e4b4478a11225e4d8a42564c19732a25ecb195b2724d49e8a72ec2c4b681f49518a4d5232f64e41d84f017962a98a395327a244a116e4fccb1a26983182c8cf1ecaa96b2924b4a88d117697843d3d08d1f4ac83fb2a2c6908588c62523649eae221c178bb1a24f82421f4484d51634b52319e554cb30e2468784b5236446457708327a5543e94929a51d6b065ac65ad7b11b19ea98678e61368b93527e294ac91609f21e5643f8d914a26497a462aa8b88b14e33cc7)
(k 8 29 0x12912b54c8795526e232b9894a4a4844dc9788b11e2dc5690f51d472fc9124a2d45b8cb21e54c4f94115a4d49c95b256d189792914e564ab9552824d49693924ac9890887a8e4e49a92924a2244d84314756ca98d327eb189c9534f411e94865ac6c185890f11e284978d513a60d1136c23226d5331c33c9792b11e34cac98327e31d0d13d13a604ac8a51221f45a9351a229ca092d222484929192564bd231b20bf08b48d3d2364649585f886294318d328233cb18a71364946597631441917))))))))))
(br 82
(br 162
(br 99
(k 7 24 0x25a2fcb3a1651c4e44bd4740cbf88589d8ce6284f89ca0e9284949f5c44954308b9510e21e44393e8c84bc9f272948ab1660a72522a50b36c21aa094f24a29e918a59160f6538869b62fc48c8726e26e8c8ae92540ce306b38c9195312f4ecad94f49441d4316656441cbf0de24686896923107365171235444644311621c4349d91751c48cdb1632ce50c5986f10e22c6d94742cbb1190b329c5d8a79b642d0f0bca5220e718bf1a62ccef)
(br 105
(br 131
(k 8 23 0xa145c4c86f25a524a894b266364588a718c5f9951de24cd586f0791b24389489e23c5449b0e35fc18ca720c1265f89916e2c47310a10623c8b1290c524cae95f10a518ac949206214968a3232408999560a3a4a45c1fc438bf4acc508a22c3480911707c1a83487914242ca710326413624c8c8960240f8a325a364b12462ac284810a320c428ce1024685581149792e12e46a2e17c1e8508d929c102d48d52ce26c3d8ab0e22c42a82110b0f43511752c12a12a968859025951714e124204d92dc2869192925642c8c85b04b3148687112643845d952fe5f8498b185f8ce3187149429cbc9a52c629e858ab25221c8b2ec14cca96f26622c408931560e43188d2a628c478990de29c91)
(k 8 29 0x25e4dc858539e624c6287797e86897a761dea189928e4a41e65244993b1229b8ef464252859491164cc92877a32364428a12e24ec558b324695939085a6e8188918a51c9c8d5a522044593313650c5084494e258b10629e6a98ab12b2ec525692762726c85dafe2921766ca4a24a468959662142cc53d2540c2fc40c49899849a8ebf9531227981acf34b426d3b2d22cc42a322964a44cc948912c495833aea51c2786b0b11bc364870a109f4943e90d3144b449156354166508f60aa3885986209136479052cbb254690d95643642f263c96ae23652905526c488b12762ad2f0bb1125d42ecb108a2ac8c89b14e498388a39264dc4d8b32c627c4b89114e5f86c90a7780f25390b59c5246c87b25e5eca5a6e2ec508b32dd17))
(br 131
(k 6 22 0x13eb18e31252566c8a712521cac9230c5256ba8928c524c364a31235444ecad95f1c64ac949232869697608b38c9c95612d07e4cc948a911e59cac89927245cd92dc8c84997e4fc4cd0f0bb40c858d5)
(k 8 28 0x2ea8c9252eca88790b728c38c8b2864ac918539430e62dc9287955ca388f3144b89314204351758c439293149590f2a2564ba8792462c49a849966464ef055cf3314879231425049aa164b421e5d92527248c7989b11e29c859432566d88690f11648885094895a5a4ecb09790f224a7990b45c2dc870ef48c584b126a4e4ac8a31c66c877a7e14e13b2cd0f2162166c92d1b624537099a2e49443892a5e2aca093527e4b4958b11b681853d0d2f25945d9292ba25638c9fa164e452ca190326a4bca39391761e68590d2568785192f3bc14e38ca8a1a2867792929628c81a5a28e21695a821790bb5c4a4a5a55c8c90312e56c9ba4a10b16556425a85b3e28eab9752ce7994b28643c6284b4a49e625d252824e49792b0878969764bcf31560c48593f2724952945cbf))))
(br 121
(k 5 17 0xc543c9f0bb4ccab8911aa2b443c9728e1765a86a9b626425d4324a4ac9f8d3)
(br 99
(k 8 29 0x4f8af90348c97911058d37314b097324656d1716a24a5593f12f53c3150d083a068788b92d2cc28d191832b21748594b47c19ca08cea5e464c896b29e2d4359251169485650f3bc2da85a8e08623ea88568f24fcac85aa7213e8685aa6a5d442d2d09f27e52c9695b2ae21c9ca4a16aa384f93740c4a5191073bc51c1e4ad48ce310b48440c48ce3132216979171de2ccd3071a6e6d86b1c628c778ad14255ca389b0a5a5e49ac614b2d55113e4b4ac88c8de25e8890329e20e1125a90363c5989790e29e47d2308743c1ac81a2e11741c8f84716617d0b10722c23277a4236cbb)
(br 86
(k 4 7 0x16331e464a58b325e484ef)
(br 109
(k 6 21 0x868671251c49094258c908e34cc2488d8a627c4cd0f2b651c43d2b10e48cbb0fa26c3547786128226496943242494ad8e323659cb311e4fc9b903)
(br 90
(k 1 0 0x121)
(k 8 34 0x7192e50cb392125e1143092524623c9f88515226ca088b2ae19c6a8ab23621c8b88b9214aca4896a861b2928b32ca4d4bb1c64a43147312f4344353312f18a8d93724621c9f80f6508379262828894b1172544cc8b09717ca397621c22e629491b2594a88e32524f8a3a6e14722d2313f2b6544968954ac18a379560ab3645d9212a24a4ad9371c61768d96669845cc52ca4a49a90d12246c9183d9564dc4393f2568f89791728e1f443a3222e12e4a4a394b1665d89f43c4a45991b1524acd50d91065dc958a4a2e18c499511c621c3d9371522ac6a90f26c5c4a390f23c27c853bc24a4dc59a2e81813e58c530871848b9032ec2748b1252c425c830fa1bc4d88d2a6214478d541c244990434b325669a1608d8ada2222e8f9512522b271877aca1de45c51d212469298a59c278872ec4d90f2061e44c885216244478b31623b809f4cd1f21648c8191b09f2ec3c98a1845986712e43c5588b132354a3)))))))
(br 119
(k 8 36 0x11b2c4598752ca2743d92145c3388f1125449492f2b624cd327a0b10cf1c51712e4d488819e594b11064cc3386945c4b93514f444598ba1624982cc9526a4e97616625ce310a02ccd34cc9f13a1bc8895b1264a4429422366c88b90e2de38c9e95125219c6c8a1236464cd8d14dc1d4339321112c49ca4616609533c929761ec4989910a38c46d3710e20c4b9232a445d2b04095217658a0e1660972ccd32ac1228da7e1626d86d96a22e878b38b32b46a8598ad16a43c948979a62ecc7)
(br 103
(br 93
(k 6 16 0x1e62168da9e21d1b22e25c6592910d2c50f187354488a19a225ea4845d0f4644bc85ace30e4cc1985890628c4e8c1a6a24c0ca1b88b2a423d9b1332aa8786a8432a21545b41c25a838a922e25d2507734c134c7)
(k 8 29 0x9b90f2364bc22c9724a38cb395221e8391726a2346c87512226446c41d1921a59c244a328627a6ca1e46c9790d24259c3b90b2a613d370915741bc9727e08e27c4b88b60c41c8da4a09f60c871251254bca793f09760c8389f38c46c46d4f2de5149f82aabab688385324a4444ba2e588559aa34443c9f94b1464946896726625c718751190f64891720e4e83cc48a3659c439631464444f88b22e69897848a1e53cb38e31a221cdb125122444879174e443c438e312123236c36d0f4dc43d3910b45cb38d32cc0932b24648b90f2a49f1b635446953286184699390c51d4458d11462ccc704a4b121a5644985b41c4c8e325e484a191123243c4b8d51a236c53cf30cb4fc6284b9a61228b88b93e31c83))
(k 8 31 0x9191708b0508b527c4b49292924653c478fa638970cb0e22745493511a22c8192a13e2d48c9aa19658832cbb21c42c5da2e838658ab24258cb79031aa8d88b9a22521292325345690d2ba22c638d127ccb43c22c4b8ab24253d2b038c5a93e48c1e49693d1b25442d4ad40c87890996234c71224ac8da6e45c9491921a5ac4a52527a184c712a2345688396b12e2b4ab1174444e8839b21bc45cd110343c999af1622449591b4bc4bc87946123139494c729e20e6c96d26e5548691121643c4291712a22c568b51aa4cc8d92b1224c8879171762c44f9661334f4ac8c3a3227a9b91b25e28c4c9e62064cc244b1256354598d11292663446a8b127e5a89d36c36cd3)))))))))))),
(br 107
(br 139
(br 98
(k 7 26 0xbaa8e47cab0ee12c8d855a5e25e4e8274af23eb58630fe2442bc7b0d630410e4594e40c21c174af27c3c85794110e2ea3d8890ba0a947c949010fa5583b91e27c951671560a763d2f26c25e549130f61224f9030e42acc308d92b2964a4439190fe3b8c12d61b44d84892a2244f97e15e1164a83494227481827a96232478a71862fc0ca44ca927c3089c88fae2254ae8610a2488575291c440c5588193a284458bf224a513314140481)
(br 137
(k 5 12 0x514af23e4dc9582acaf1b64ad391d652c2bc8b1424b4608a9)
(br 96
(k 6 19 0x1011a46da9e26c3f95f2840fe3487752c6193f0a14bc5d51f17e27c1dc8aa8a0d223e4cc54aba5148d9272c25559511f46425e1326da0229c8c95e07d17e9aa06256a084bd1f11f4a45f96b2661944652b1b65052d)
(k 8 31 0x51d1f2522449f95b2d25746153510352ca69412c2122a495511953c12a2746d97ea1847cbf4ac8d937102036ca51321ec51d812bc5756d11247c3689f0e623224430889132558529392c25549b96929a4649489f1121d5652fc17c3a84d0d658c294891562354940423e2648d9672742e8db10e2344a96623e8a84e90149c7583891f07140c428910ea52c2c9331291322724893e13a9786928e36c8a84d8db22430c810631221569489f23e202408af166a496a11254849c8d88d8673ac4194b11e29e9789589a1523f8ab11aa489f2ea2428f88f93a2642048f8992cc5789512b4b4a707594e2a44e91526a49c2e9030db4cc36caf0b54843c91f25a254559422be204378711324fc2d89f26a30c948a10ba1192c253c5396a214448db4042d4ab09f2a440cb322a4ac3b83b8f22425792d12a4585f840cbf4e4a092d2864dc959192522cc5791514e2a545))))
(br 137
(br 84
(k 5 19 0x958c527645898a8e28c8d8892f22d4509190cb5acab859a424bd152a62649691f)
(k 8 34 0x13b15e6c5592e261cb592b2c21a4658ab2ca4c4a289116623432c3051915e4fc36c6907d17e594978e24e88caa613ec488a9195e422a23ca388b122618bf30e2bc790b59152f2554a292d22c890af1212d4518b33122ac4692b0925c460a820c15049304f96a46c988ab1464ac48aba15e057ad2909432ca4bc9fa2a508a50614590f25e4b586f352aca3e16a1b62d45992b28251c4ec8b06930c134814f43695d1264c84492a17e51c9793b26e6242cc52a3628c8f8ac8de49c3e85996a584c285aa2a2824085aad216a6589e8f22ae16a4ca3213e13a5791927a24c5594d14a124348794844845193b25e5746085991646cc30c12ba54c5584114a5a44289d1221e4908a30992cc3e88b25444a0209f164284b5242166618310da186ae85792a2d630c518772ba254274b34f436c8912147c95a7216b28e4644483793e9586d2f2564c5))
(br 138
(br 109
(k 7 29 0x27a0ab1a4658af8eaa487d0e656cb29631061fca189b1525649aa7e27c9784a4712bcb50ee266498958491125f8a4a8225e808998bf4c42bc8d0cb0712d4b3028d475248d89d1124bc810751212ba978af27e25e4e8a911e21c5989f9165044693120224d3b0f225e2c64cca493f15222d3b0fe2fc4d8b313d46c93861cb526257c468932ca52c6907d16a5784587d1dcc1)
(br 144
(k 7 20 0x11f1942bd2b4bd3b2bc4e93333a4aca19574644653d093b0ea496a1dc3c822cb52664ac4987732c1c4ae9491261e4509610c21bc9e85526223e5396616a1a44289b142142538491561b4524959221e4564a49661dcc31474a425e4f97e2624649e8b3116bc941)
(k 8 37 0x13509d4042669a946684c797d0de5acb0a4e56c16a9da3e27652c8708717347d5d0a12762143b86118a1d44495128a46cb394b08522c619792d246446c8712750449d290a94cc378a4a02a78a58a48c528d470c2a969f89da8624e2c69989f2365e43e8c327e2844e899a02166ae8911e42cc315492fc4d4305310ee2ac5f9292f2314808c34bc28ca394f16624cb995f09a93ea58ab18347c378548b54bc2d4af14f13e52c29d2f0c210e3798a4cc51c1bd352764bcc308b26651ccb09d0de30cbf4ac4ed5910623c4d8bf15630c5387f2a225c9899911632c498af3522d64895b11a52ca192b4d49991b18a28422cac9272da5142a8750f2234204a118a4cd490d24649797927e51d3d)))
(br 140
(br 129
(br 169
(k 8 22 0x9d2d4448bf1330d6b597d0bf36c224a69332ca36c5f94a23603f4cc6b20c2764cc9f11b2fc6dade0f636c758de16a36c408a31fc26460973292a8827c909431321bca693927a5a8970d25448b017c812d445a8e29e3b89d933236544a593d09751c5f9861862d41886d13316a6089926c47caf0a693d2d48f99623e54846ca314b22c3594512e16a439390e232c4f5212a24b428c790992bc2bc770992a446cbf33c294548cb10a3043d87508a1f44489f09f52c4ccbf07d1825186109d30cc5)
(k 8 23 0x2ce2a299840a7a1b4a489ea42594166678f22b228c4e94f2ae2aeb88aba428085a8ea1594847109d3045c4af13316a548519122c616c4e92b18662849ccf2425446284315e53c54b1e157405371b624c4cc67a025e4b686b10e274b596529e52890827481564b296a2424cca912147c274c115928a1d49089d1823e84b8c1152204890af24c17728c8b0a324c658af0de1269e8c10c21f4c50c11b414a809b6a38bf13d0a332a19eac8ac98a2944f56549c33c871b62fca58a493d48452c4ea5a29ea283154716a4f4b9a72276a88a793928a2fc448c140453d7914550c2bd2b09598a4053706524d4d))
(br 109
(k 7 21 0x4ec1f4930de6088b11a0de5486925a214214af0c11fc938ab03d89917e3496a14f11e27c57a5224ccb16649ca399623c9486d09a1f416d4a54922457cab25e0692256513213d46d731d6082518af25a24c4694e0a7524a5)
(k 8 26 0x16624c166a78932fc93895a760894acb512b20447c4ac9f1264dcb190e256a58a5a8e23e32d331574bc29ea386b0fe5bcb292f1321bcb58cf23e24c4b5332a447c5a9715652b3065d4408932a232cb295923e4046789725e25e578ab0a59164ec3e92f4cc5f8b687f2d416a8092918229e4685ab1a59422c8f9524ac49966a484585fa6632c3f9010cb33cac8c108da0252c449472662a4b514b4bd95147116043a5a5d4be96d1125494514a27c46a920d2b28ab1322926084f9262cc2a495a3e132578a59965388f8a5a62bc81fd530d2214518a728e31428d3325e1663b84ac81524c302364096aa992714e4a4bc82c9321323c8934f461c28ec393a46c9c92b26e4bc295490ee27c2ea5ab2a16a8f853a6624c22cab09d5e4308599524b4274af0af16a5f8618a52ea1349c9490d232c5487d2de24c8f8af1e414e534518932622cc814f521)))
(br 172
(k 8 30 0x3c899a8e2fc57943404248950fa29d2127a13e988c12a226449cb328a4fc53cb59321643485f1221026085a9d617e558cb14e20290a3e2549f94b2869a8908ae9332428194f4dc55d4d1351212cc629470d23044aa5228e202998911462ac5f8852ba1dc27d2912a24c378a7262c981dc329964dcad8eb136b383c92919e24cb595d0a495b27e5d4a193723e908b52d62bc4995d29416a8fae62544fc990773042bd4f18a4f53b05a8c31461dc29c679022bd2118a304a7a5e13727c598a30f24c4558c319e2943b83493a29c9493f22c4045f9b6242549410d494f47d2d)
(br 156
(k 7 27 0x10313560cab8b54042954329a16a5988b27e4dcaa9bd4844849da5e0bf405452da26655880881a665ad271334c427c5995127e5ac9493b25ea785a94e26a40c8910307719e9d96f17e5ccbc92914e4bca193f30c19e8192729e224cb1714f451d2d1832a24f449a5620662941)
(br 180
(k 8 23 0x5244dc9789da52264a893510125219e598ab0992fc9b8c309a98250854a9215133caea769889b93b51d1b28620232ca48cf2d659430d3529e584a6a4e14a818931352242ca5c49792910a2745186d96a26233c5a92f4d433c3492a2ac1a49897e24e40cc31354fc4c5790c295d4a56d0a14851b4f42525498a53d6d16d294ba97d0a9534c5991352584aa894a62524a88b5a7a2524485fa6a27a938cb27624d2b04d4b893a1d4b295127e27a67889206112809952424dc5f48546ca18579034ac4a4c5126a0945)
(br 141
(br 148
(k 7 19 0xa529e17e30eb39910a552c1c86f15d4bd2b09894a5982fd3117433c99a762922a45fa6a30e5ac9887733655cb993b27e544a789a97e8f84acb548429d2d0a9594b31420e43b8452921d44a9350951a49f85d18a51c908ca8f22253d0b516b14a2965f91f2425988929e8085b5492e66043f9352ca4bc4ac57a9e166b18a48af14e6a4c094712a1053d0c132a4ad4b14b49c264b9a62152405410af266524a399130e26a448b31522953b0694b4db)
(k 8 26 0x1b64eca7a624c8a128e2bc265032ca4bd0115d0db166cca7a27aa6852a5a13a9989b9314d44b46d94e3129583045fa621649990116a5e4a38a8a068f89893323e2245a9521b640c548d20a94b48f90127a40ca898a13d1222d45088114a4ec3493a6249a8bc93d29e678a7a560a94aca70cf30c8094d5c433c5e53d1e419e548bf29a4ec34a4214e31229ca097d23e27a999653144f4b30a72d42cc2251f2964bca089126222d3509a92a5f8598fa2066189b857a7a1166293317e1225a87d1866783793514a4bc4bd2715e6d85a8a1034a7a608be9222246a5470f231452a0229a51c9d98d0ea4dc9593d2822a4508b994e1fc8f8eb48549))
(k 8 28 0x4849784fa66266819452a253c4489095b2650312e17e5786909217e948a49d6292a394305f2fa524949a9254979672969a8a789992140cb69452044bd4d0992662bc6196728652ca792f4c428e809160bf404db09520616a4c5211869f89990316a55cba96d2aa594a889d11f4d4b59452623046294f1122653b0c492147c4ca5a1862d4ca93b2d653ca2813298aea9a8890a34a417330d211e4a59671754bca696125a36d271212a426a4c9451525b493961276534628a8a929585ac4dd350d216aa38bcaba29e968a7a4e8186111630c539a11325149d92b2624bca69294f433d41)))))))))
(br 103
(br 97
(k 8 27 0x8a865a6a5f95310e59cb30da0d632c8b2ba5844ccb52aa4bc3487712f34449d030b50cb29e1ac3488d28a2444b89e94e28cc4a4e45494a1656c42c8aa864b44a40d2988bf2749ca4217e3442fc992068d8598af14e2064f98a08594e9e8bb2ca28c9a9032a24fc5791513e4e42c88d98a2cca19295240e29094a2364848a92914aa389d90315b2ccb0965127534a18770964e411e818de0bf2745387715e2d54708f4b425c5789d4c42743791a1272cca50a70a732c598bf2b662c8da4210e948a18d11434b52f0b5242a48204d1185295450458812cc4189b0ee29c4392f31519081a3216a50d211a229c8d88197e24e2d48c9960d14e43c96d15e1f45285910227ca79450b546446c908594f4245412524d4294b35241a44fa620bf27d1510331501)
(br 147
(br 87
(k 7 20 0x4f48b45422d014843e88aa6a16c3d82c5212a65a85aa3e2d627a9a955286b9853a1e202a084d51f46c2ce8a9212369f85389b28246d490458b529247c46d352cc2382aa82314a389740c4fc54c4a5192cc9a901059b168a8c4ab251c4d56b046d3d2625993548ccd88d94ea782cc0a4994ec2554f26222a4589727c11a458b108753ca091513e47c5984049aa063e8a71190b129ca913d43ccb)
(br 98
(k 6 19 0x2ce46428c6925a26eb29472a48b08a654ab93b1961963e84593e232818989194cc40c48a3e16630832ca95044fc8193323e14ca0a7a10a27c3e8a5136204a7)
(k 8 27 0x20626c29e345372621543e88d28253c98898a2a484a913a48c8d855214a184a9494f413242a020de818a788fa065291913115287966136398236689211194a49890122a1469e88ca9643c8f9032cc3d87316c47c9110314a1f840c8a9163484792e20647d3302644d12d2148713e1169a8550a31f4b995707e19c39897136244a702429e9372aa2ccb11524649890f22c228818fa1223084894e2146894926a25ccb08f0339226584885b0a932c4295509721c8b05291e5188f86208b23c9d0a51372324593506219ca70a314e8d823e47a0653c4854326e2065492f4fc54c19c45a16404819190fe1c421c4b91e0c44053f25e28c5a48c93a46cd108f25e28c4591525229c7d09b8b622c8193e12229c4487d1ec08c40c5ad192724fc4394f2948a84d0a510416c9d27a0b62a8cb2ccb5)))
(br 152
(k 8 23 0x3b8a90fa4888d9492cc2cc8798a0e653c698974fc4f96124610b3452111f4cc2eccb0a5404a082a4bb45413a68a7a11f314978a329c0a742c9121e1a28d88d8fa18c4f94f2824549f8712d24a45997e0e253d190d10baa365495922a27c4fd2109f4049c899a322ce4852304e85da36688a92024a48a8a518a9788c8d11165393614a46c5f89113e404a392322a43c99059a520ee4c84d09924c27d690992042ec8b282484264d10d15242746888fa2a5485f8d129c4048a90f32d351350a78fa4541c4771661bc348a914e8f88b054a5e2cd1b2c210e26a3284a94e10497a1e2362e86591b54c21c53c43d1f0524a85d18a1a53d1470672ccb0939136524a311b23e9085388fa9e28c6990f464af)
(br 83
(k 4 7 0x1014d46889115246c9088b)
(br 87
(k 8 24 0x1234fc2641323b93e2cc9e8acaa6614265790771bd1f25e4b42023e89916622c968a2a468189d9521668d8b593b46446d41206ac89928a624b48691524a48c95327265c968659014fca989aa06438818e62a44c83e9a65cc51861c872ecad87b47c40d771772322a54309f2322ec9daae17697859a3619610e20c808d347c5192f2361ec23e9d91b25e20c918ee504458b52524554753c4fc4f51b2024d88c91f11b0348a951c4053b06f46d1f136a784d51f45453d411354bc5aa9228647d21)
(k 8 29 0x16a276878772f248c54d5d22a4b440c8d8b54d4aa859a0222ca08d127a59c8f9292ba1bca993510a26c5f94a50447d432960bb47c6990342c2944726615c13b55d0348c5249694d33e644949552825748092346c9e88d92334424659a2aa7899a4215713d46c4f51910b59c9689f04da369089092e236629410b32425a8a8a3e176698cb09b2c447d534ec26a9d96143c99a6e2060a52868c90129e574aa94915247c4c85496a40d3b17e48c2668f9371525753527a20662a5e13b29e1dc8f2965e4b58992ba54c9a92915d48c176819211628f89aa1e23e8d8bf51c26a26458a8a5348787d11627c5152f1a246c53d2d09b484a08a4a7a4549108788fa6a40c8d89b2949792d2824848a95526e4f53f))))))
(br 95
(br 137
(br 135
(k 6 24 0x2ae20c4495d5e4aaa5e1f45a9872ee2cc4393736c51d1f13d2142cd3118a16a4c4a394b0f647c5194f45436c2cd1527c25e46498aaea686898628e454ad8770f652cb58bb12a3145991f24c47ccb)
(br 190
(k 7 30 0xfe579761d447d012b21e4429694e4b795b162314af82cd1f4c42d50b29a53c1a2262a38294bb47d3910b4fcb48578f297898a5625e29a36ca992b55c4991246c51c2e2aba024854130211f18a5a5395945149889b25630ca78bb10e2629091f1128a857898a5e4ac8da32067344a30db23e658b99152caa580ee4548ca5e4c4bb24223e8b8990f22146592b2964fc9f)
(br 201
(k 7 25 0x51cca8529472b65da2e484aa915216504ac93d2620b26d86d8fa20c4d95518a18caf23e1b4399312ee11c43a5e22e9b96f14146c45d4b1312e632c21d2d26e4f48591f0a516a45d4711226e8d89c91716a9089f4fc1474bca79651865791f1d73128b88ba6e2d4a5857a3627c6585da42ae853cdb1662d4b591b25a2b68b94119642c9b94b4ac23e36c9f11256c8594712a30c4189b0d225e5587913223e5a8b32d62148d9a20ea484a3)
(k 8 29 0xb113912227c3793745c6885d959304528c51124b44296f16a28e9584a893156df9a25544dcdb25650c36caf0a52cc1b6a388e2ae3386fcbb21c2659d1476044bc5c4a989d2ae3444fb7eb289baee0fe58d1718a1b68a89ba5a42c658be12b22e22e47caf6a47312b2ca1214dd2d15e5188d82248fb524842bc8f89f45c27cc512451af64fc1f42443e91551cbb88726e1845d86d15d1bc9094d23e0db0db12aa393f4e41bd2d45c1b45d18622ea0853cbd8c32bc8b9414ac2649302695609d2ec771361e42acc10db32c429a213d36c4e47d3525a82b84f2a618c369411a21bc338655572ee9f91f1cc6a4a088da8eb583452f5644bc6d91722a4f8909463a89b87527e27c2ac931465654b))))
(br 97
(k 8 28 0x53c7745c3a89d1464a4a894d464a095520232c9a8af0bca024894e15e9090b04ca2e56c4292123222e528752d61bc8d92d2a28193d1475642069e8ab29e4e4a084ea321b44f87d12d4849a92922e132a283594a2069583b95e9786592d50c21e68a6221646c4b53115e50c8ba7e13213e2bc7745451c9493d27e43c45d192864c4c510109918c3492b1962bc8d94328e4a48a96a057a369f86b2422568b895a0621c1e4aca2a22e85852a0218a3b88ca5a59840cc50b211740c45d3318a42c8d8bea561a29883c9461644ad3d24427d151662d549)
(br 144
(k 5 21 0x17947c3b8cb1a24fc4f8850fa0e457ab22f28d8488a2294404710c25a429d3909aa029b838a321229e915)
(br 152
(br 148
(k 7 20 0x13247c2c87712aa7a6a4c84c8a79b68d9431474bc25d532821b68c81d459454af09918436c9b94e2149988f92f29e5049994d4ac14e6d84d92a504a58528b3a6a4ac4d85794ea78699260c51b6304af22a16649af61b63587326eae8978da21e2649f07d32c12549)
(k 8 26 0x12f16616946c4bc4ea2a1242751f10a11f2564c94113a4a8bb0991b603136d5d12e51c43d6b03aa3e5642892a1661557929a236a0885092304710db23e5e44e91529c6295e2b28586651b312314265152662146592d2164ac59d1f2442821a4a69792668d93513642c519151660e4a8a92055a3e21e3b91b23e4c9a125a534a09471596249984729c24c3f0ab32c428d08d2488250c25a427e5651f29655c608bb12e5a46587310e26a87a7a236959513440a343c808db14e1bc6988f90f2ec9111f4dc47d3305193d2452b18a24c6096925a4f86d8d12569c81bc4c8c1254998969a28c82029a95d26446cdb10a4b4a489f099464a5))
(br 104
(k 0 0 0x0)
(br 162
(br 158
(k 3 3 0x1624548192b)
(br 82
(k 8 30 0x4d53929212e9490b0a64b51f12b17c248948fa1e44b965079404538b10c2244a59612660c254c25ca58ee26c3e88f19f2253959c9f8448be0ee4296916752417c63012d3947c4289250c4e4b3a6e4b5172a209f47c9c91743c55c0af45d4707934c9b85392e27c4995925427c550d65241258914726e1995109543c1c44a87f21e5d4a88a32ca2bca483a8c824c4487f2024a89726443c25d1f139464545331174b445d49099624b8813e5da724cc9faba25e4d52b10123e85a0615e1769b92f26624c56ca196155cb894929e624b9857aba26a4889a8af51ca893f1354b415e8ca1e6d85790f0c22149b86b23212a5d871202264b3)
(k 7 20 0x7d07b53cb09512d24a4539792d62566d94125a23e26a36c5d8aba521e51f2eaa387f14156c2ec9719f12b4e5890851742fa8fa063b96b07907f264254910aa1ecca896256b483f93954d170973120ba60a9222e47c4a89950c1769aa1e1b640c62845d471674a42f9430f224c8795925459845c334b429c5529225d19)))
(k 8 24 0x97894a562564a53908351ca681e5014d4a08a99631292563b896b3e15d2ed9313211f28e958992e614eb59a60a54a4ae92d1328dafa4acb295b3225d49785d8de294a49555a446c8f96609d47c8ca062564a53545c2ae2591f206a184aa7a11b4aca993528245d3f08b9292564f446d3f2549a8b326c28251c9aa2e26d1509a93947c5a8831462649f93d43c4d4a391521e6582ea264771221665290f0c633e4557d45c9a9832b24f4518f62ae1474644652f25a8b84894e9c94112a5f4ba983206594ad92d6bcce94925654446c7d17155446c472ba2cc9f88c89d43c5454308b9572de674ad9492064bc9695175cac87d2864fca997f4d4db)))))))
(br 135
(br 139
(k 5 14 0x25e12a538db0bb4dc4bd570c349c41a8a2bc939391024fc9190b2ccae95522a2449a8a1)
(br 109
(k 7 27 0x5748a8a90de27c598792bc4288912628c5085793a1844b8598971462ec408a91121ac4f96a15e6085a9325ac29e4796b0f22a44c92224e9b88305a966528479a214211653c4e8a525e46c5a976344284c115d2324c45a99629e4f4b895b1153044f43e9972b6ae8b30b52744988a92f2ec2d51b16b4c4af44c2bc2bcb506095e9884f8b54dc418d154424533)
(br 97
(k 7 19 0x4bd5927e1324fd312ba1329a8488f20972cc5b0b314e4eca38bb25e28caf07913e314248b532c3453911b176898538cb23644c5d8d213e27a59aa610a28c2d88b22654c4544e96714e598bb4640d24e93b49ca38872662d435a7a244978a12163045281664ed272664bd3d25c62ca30872ed03)
(br 101
(k 6 18 0x4e4b110323e8198aa393529a2ec2549d0772c54f1521168c95e18a1f4b3098aba4e49ea2618424e578832a242c5d89322a4a49d9351665a84592e27a4d53309529c2961129e8951524897127e5449a8b30f2464d1)
(k 8 29 0x22624c8d90b2465645393126a2ae27d3b03888f9220af29ca91121129d853a869a84e9393440b64e8892ca5448f09da9e458578579169e84e8892d22cc9e9392a24a4a991b4dc498458488fa5ac978d140c15e8186f25e4c46896b46455d532e246c58a7a4c4a69672462946295b22a2242b88f1521a44994744cbb14f10b3452713214a99852933103244508b10f22244c8a924e4b81f4c511624cac8b113225d3f022d3511940c3c92f1461d45895e24c3588326e1660bd90e4dca590b2ca58414966a789d13e2044494e14eb59131134fc27a5d93124656c859472a24fc819353444b8692666089385195e4fc89857aa615e508890b32a46888193527a4e45784ea4e2645488b27e4f80fa59a6a538690e6244b5)))))
(br 139
(br 87
(br 137
(k 7 22 0x11e5da8e8c89598a272979950954b4624a90a7a72194348a93565cccaa3e2b6a082825da8e50c9695b1421e49fa422642ed690bb272469270b12d491aae53ca19692d65549786f14251cca85da824ac4c92727e2cc3c85996a24e60830d2731501)
(br 128
(k 7 26 0x2723b97628acf83889e234d69750872066183932a5a434c59cbb4a429e6194214e4bc61982072c88a494546421c699321861bc81ada2563c85d89f11e1e461b0614e45853d472c429e478a194e34c3a85f14226cdb1651862545092313e5982ad6749c47cad9434842ccb5)
(k 8 29 0x18214c3e8ea304a72ec2fa3e2843d88b09192a4785d8ba34c4e4478a72c4b097311f20c1f49b2561e4091ace698698a74bc4d96f4e4ad8698871628c8adaf228aca88b15250429429e529192d66988f3220ee4f858a4622d290912ba0ee9c92311e5d42e92d2a646ca089b2ecc512314908c8b12ec2f9550f220c609952a656d672528f87b116149252629572ba5a4549354ad47095a5e5a44acb12ce14c479631a6c188c8d32b61e45885f10660cbaa862ba236949352d2234312575292824fc969392364384d072274b3051c97a56524eb23e5a8968a51823ac9793925610a14e588711221f43f96a234699b61822cd2712b25251c489812c2234b19651325a4938b526a52436cc112f2ec9f9414540c29762c51f32a48ca694127e54cb09733ad2109aa5e484538b32865945d82651951cc3)))
(br 83
(k 8 34 0x264a78fe93945087305010c25a48d8971769a9792b6274264264a1135525151634e421d29232292a398613a4288b152186454bc92918256ca188b152464c516a13e30cb31472b6969371690ee0ee4ac9b89688b23223c4ba8a3589f2520944483e90a2cc5088716a528292809864b45091b11634c5a8a926e9081ad6713220c3d95b2562ac9685f10a25c59a3e0d308111a5d969514bc875252224458ab0b246c4e8a910a264688a11824a8599621365943f94f25e4a49688084f0de17c9692b1523444da8a2845888f36c15f19c54a9210c5089d23622c958b192913a10a339152ae2945988b2ea2ec558872d452c6d9194b46989c869a321bc5598a26e4644398216a2322cc488a92ae4acc52c40ee5da422564f83144e9552464a84aa6a484959391322841a4448992722442a89d2ca6898308c92a608549622325249c91511a1ac9089f34c25c90a521762acb547c20421d2b30ceb)
(br 105
(k 5 13 0x4da6e1ac4388513a264558c11424043b88f8a14ac28a6086b18a4dceb)
(k 8 30 0xa4a566d9752425cca38b12b650c6195f26e23c9790b049cdb26c8a88f1862cc3b90b0fe758959a24fc49c4791b27e2543588310a2c4818909670ee5b4588db2ccad9374042cd1f04794d11226c465571652cca0859a721125a5553ac8a85993914a5048d8c1122be861c9b0969a28f84316646c60a9230c2950128622cbb023e91aae314aa94b2822429b88984e56325254c6883bb0e4651f5144789c8661223e89b1824b447c752ec12a554bb1563b97308944c4c87927e26a609290bb4841aca91952c51f11f20c204488b12d2234528a90be4789b3ac5251502d89d25a5da660ee0fc608831664b88b08f83b9d64649998725a274bb1162aca58c12025cd030eb4ac1624545296622662a4e03547c8a92b1365a83442e89b10e5949491528a598b52141fc588609d64dc52933122314449422020ea5089d25a2326288997625e8193330c9f))))
(br 143
(br 87
(k 8 31 0x3f98226a2cc404c52722b2699852260ee5d8cb1130ee32919058a8a234bf95323261cb5995292818fa4f493859843a0659c958255031661663b84713e21cc509f4041ec6593a4d40de3387711e2743d93d11a2845193534c4ac659622b2146759822064d44e8530d2304589132ec1bc32d3528e4a4b9a4e1664ca9e2ae61cb995f04e12c2997710a15c9392b2cc628eb25e1ec39a9e1e41532464bc3987b28e37a9ebc8629061d65088f09532c4993b1625481f424c950e61ec268550d25e43a98212aac8464a92ec4d4b7a5e34c254cb0952c4a717f2761661c48a8a12ae1fd3d12b53c284a72a649c0ba5993916240c4c9460872cccb13d272899472d424e32cb50ea24cbc93112a1dc14c3b976166538959521e42c51913b28e2a49ea262761c43c86f34d21)
(br 83
(k 8 29 0x484d104dcd1244295211125d855cbb1fc0914c4bb27c32c9718a304588275272cc1828589528c4c5330a5122264449211a22c51b07f182274338970ca2d4398691962240e8b12a4295190a492128e465272669589092b1620a39769894913222458922698908548b349d151211525440d2b38a925a544249a216a8a821cd1264558890a14a55927a4c43e86d2a22048a9210ee2941c8890b328c484a90d153c4852952421c524a328e224909291528d81a46892908e2a43791b126858c110a4a85498a27a4f894a5611b4d49997922a698599962c49c89ea321194f4bc97b26e1fc549472ba314588d348ceb)
(k 8 31 0xfe574a49571062ac448a91264bc9187309e8aea722a42989da428988930e5aca49760d144c9692b53c32c1cd274fc9486895d4d40792cc54a2649c65a2a0bb244970cb46421c9909d2a24f4b694559c9c9711222243e96b1664ec439764ac5892105da46ae8ae9320ee9f85da2a16a9a84ecd132c2d52725275849844cd12442442d53524228ceb24e4fc9585d9561e43ac8512a16a5088a95212e1f49487927e2545599624e628731493046f048ceb2ec9a8a11521cc6088318a4042b84bd192ac939531464dd3304d49d55c448771761d6938284b51824b9950a62323e8419621526597707748cb685da8a1cc629372a6818a78eb34c1bc29e1dc4e9765747d10a25c9382065d89710a1fcb2921464948b112620c9c8912d440ca110334c2cd130f22a4a5)))
(br 147
(br 83
(br 133
(k 6 23 0x33a92594d11665a4c314a27453c99048986559290529665a880949304628b114f4ac2cd2d0eb254448254439a216225c3f9871292d5212562cccb08f12d2927591609632ca909a8a5284b388f10a4b4658c51624ad37)
(k 8 28 0x45415932d0124430c26a90966509450cb29a4a4a78d216a918618cb2ac2749925a116264af1121665189595713e5242cc811121a4c104f498a6a534919664a51b1214bc13d32c4094114a5543b8b3484b111b26a4a86191531451c2d490a6a2245892d29a5949493313e4bc9195211a2cc348750de2548d93129e4bc484a3861266194469692721344e88526228c4c92d1426196534423680a6e3454910a6645496533a63cc096125e564a089928a4a491837a6e16a5993324250c3b84e8a932c9c93125a6d821436d49202b39810b551c2d45933a2923e89513e4dc4785aa425ccab8919430a92f6a39960d1214a787d196618770528a91d69088b1b64544ca620eb2144a8990fa30c578a922a598a3a5a08d8d25a8a30ee274528c31622bd290b39a26084555f13132d2b0b325648c978c331519))
(k 8 26 0x4e9b6244252599421524ecc50862863148c96527a40c9589712a234c10c51dc1f49496213e1ec468430f2808a99130850e21543c98a26c9089716a16a5891608a96a8989551c48489845a8e6b4b3903236114cc8952623a85a91e2825b44894311e5144850151c96891a060d26553d2c43c8972620b15649ca9e22628e0d29ea424e8ac8a0a7a6288995205944c9a93d5945ad292921214c42c94316518a284504b116a51454d8544cb38a3a562629a93d0a91e4b78970792743a854a92246a78a3a528a82cc629160a951c958b353c2a98926229e38897079404b789d464cb02ca2a2cc5a9032524d45485720223c990a489f276594268ee07927ccb13b2741751dd472a64eca287d27259ca09832de5944392f13a485031214d44848f1214a42854308091315c2d91910a1ec3f88d08612c2e88711b294274c5079264a48c12ccc3))
(k 7 26 0x2b87f1824649b30a50ca385a83a17c4b94913a6d8451292024a88314f3142d45309f34c4782323ea265d85a8c529c1768a87912a4e4a4a6a23240450a4218a046a62074a295529cbb1264ec589522464846292d28a2729ea0625622a156404a786f0c61cc4989b44c8c9772ce50c4b87111e6d89d14e34c8193213e23cc3)))))))),
(br 107
(br 143
(br 79
(br 144
(k 6 11 0x5ba2e5993327a2fc558890b729c1643c8a722a0f23a8a52b427e668b72d44dc5297215d4f43b95727e2fccf)
(br 83
(k 5 14 0xc11722b4418ab3aca49591634ccbc93708b16e8b90d0b734c55c87)
(br 137
(k 4 9 0x2729f95d2a6272ab89f93257c4fcaea7a27e9d927)
(br 186
(k 8 24 0x10e3048b1632ac58c55b1e24c4187f1962dc5fa7e26a4ec4987b1964ad0d0de15f454c595e12e1fd5705aa7e53c3796d12e5644fd3b17e28c5b0cd13d2e46593b2b20b69f8871562fc5a85ca2a7589a8d934c4d4449872324552714f2ba61cb498b2aa604b686f24e6248c95f0fa544acaf224e1169fa6e2562d49393727658c9f915172244358668d91f4678932cc564a78bf2ba554a991945c284578b70fa27abc8b31353645f8891725648c85a8ca55499)
(k 8 29 0x9f916435372ae4cc19456a7e1165cd5105e21a2d99a2e64353b22a554335490b508b2b48705248b1a61e4c88832e69faf61161d80453341e59122d3f31643443a9e1a63b83992a0d6598214772662e43788b15a264aa8b50d64544a8b32ac2ac5988b29e2b4a313319e26e86a322244fc4b8b52ee53c608d32fc06991686ab25ec3653b22e3d822ab589515a55c5ad631a616c488bf26e2ba2d48a8ab12a1fcaa8d62ccb98ae9375dd3f3025b45ad4f0de28c2bc7b27662d3d0328a5334272669662bc5c89fa7a1f44388910a554518bf16a454eb06087d0f215a27a579911424548b4fc244872aa1bc4a90d32c0d245849a525241fcb519e3641669e94f1962443b8ab27634c5a99a1b26652715d1f4525170eb2fd350cd1334f49a8eb10e2ccdd8999a526a166c098b10e26438aba14a34e9ea761422aa408a3132304c08711724cc8c93926a5443593b2d42da66a2e19a3654f13549d2b)))))
(br 134
(k 8 23 0x5782293706297e65d4914e1d460891594559210a8a662d44dc3ba9245ca7aa62fc6294f102624bb8872ea564ab9475244cd5146454ca7a762b217e33453959594cf09f8ae54c3a8ab5544fc758b715e28c5395d13f14f5945395d46c4dd5b15619a9993b12a4c81146091208a4c96912229ea9991276255350b693b29ea9a5626a14ea79730ab2fc61d211894ec4fd5d2562ca998998aea42a98991594646905196a1464c8b697954433d5917944c4ec52a4224c8b89d92157445cab15d34c7b14907b53c518971562565396b266574634b51325542657d0da2cc34a5a8b90d22b8529171322e9b50894d5391133062e48d)
(br 89
(k 8 24 0x22c9ba7e0b55248b8f64d42655324e19126a4649b9393646794a294cf27e44c9e8c115a2445085a8a514e4c85295e45c659535942ee518b60ae75854c8b22e3ac95851a3632c6095716a1f45387b1fc0f2244cd12a2ee408b90d91024ac3593232c8b8c11422e854c8b2ac20515085165334578a11821d64a93522a19a408668b92942ba5793f10224455ac64981fc4544a926758911962b444cc109e1723349f94f2bc3355724e24e5b91b0a728c29c4a9562648d0669261268a9552ee0b922d651422b44a8d916a1b24c92e11b4a42e2ada7e4f4a193912e4d45191525616a3d97b1563acbf)
(br 103
(k 6 19 0x8d825cb516e4599714615e25cac8930ee3d9892365a86b10628cab9270f224cac8cb13d2e4a717e908c52d653c4c965)
(br 139
(k 8 28 0x33415e3cb0a4fc5693726a244cd9293348b0c54544fc55ab62b6b785688d4cc4fc571122b222c7f2561727583f8d616951cb98b52aa50c9ba261d644c398672865bc4486f10653c9b92b0fe4384dd8929c2bd2115f09cabe578cd26ebb889851d132bc7b0a50b7312244558ad172315590304772ee1ac428d22643a87f14a1265b8a495a2042b8568ca6684991a4ac3acaf08d1ec4fd9b34c594bb8bba661ecbf0af1a622c909551325749591912936553)
(k 8 25 0x19a1ac6c87f0ea19a9997510234a6094f0f654c2e48703d9725284089331428ccd97511a5385296a2ea5ac4693f27a654348a763c49cc49560e2658a78469565744c9352c64dc4384596e5e45253312e29c4ac5799619a568a98c8a525243e89118a4e4b50b4a6a624285292663148a8a72f21e4a49821561d6499791323d92a1262644b86f10629e3d97926e21c5a9890993ac558b72fc8995905f94a2ac1565a90216a6587b0da1532dca109a8974cc771353345c83a844aa625c61caf19a32c8b05f94a172668b715632c3792614a2dca704596e26a66b1290965))))))
(br 137
(k 8 29 0x142938ab0da8b92d594aa8c316a5048688126e4ec24d2b2ae27ea889594621a8d886ab62ae4a8b489f21a5f84b5172820c34fd5b2e646449d472aa27e95859aa2166408a3a7622e9b8a315b2568d861aae6c85052b2ca2564984582dc55a4e4643f95b3149593714221c5f8eb45c4fc9911a0c5504811171dc22ca093e21a2d44f88d132a891227e32c399652c628d5d0c513e1b45a8ac9025448c88d12d24c4c95d5bc1324ac8c9632de28cd92a627c3a94711224cae9414f46d921)
(br 134
(br 70
(k 1 0 0xb9)
(br 103
(k 7 30 0x348db1a4998c30925e48c8b92a22fd1b2062669c88f1661441eca32d42d4991212925e4449512942de56ca8a76294af13312a28c818ae09d9328d95f2065843c9692726681a4b51324e4a896319a4ed3f13b2c62329b94f2ea5549f03e96929256ccb8cd3025a9612ce26c5f8b1a061552d53b27226ea796d5045dc8d89999a504aa8af594294458af10e3343898a1462826d8cd1652e45f93f4d4ac8518af2364dc2b87b1865052d)
(k 8 24 0x4ac4faae304484a694e59cb082ba8e5253312b6244aca3aa21334dd652b21594654f0ab2661ed1b0b71494cc32a8228e53c6d8932c69a866a7e4ec224908cb16e2b253a5a04f8db29d331d46097e4e49a96925a5bcb195b11236caa8b523653c2664aace5d44395915e4fd172a66691b2ae21c9594123256ca395112b2bc2bca70b78c227ca085914e5184389fa3628c5796e2564653b1392820e44491914e4985197710e45c4f851a322bc5a88b96e5f85cb2226e2dc5453b5d446c2fd2b1262728b88da6664453d832c61469d8815342c68b8bf08f0da2051b16355c9f956117594b196d12a56c9d9512824e4c88b291629c38a5a05f8954b4a69491724e51723228d593141a54927256ca888b08a628810514ac9d87f0c52e4ac92d0ba5549a87d11b1a62049f94a25c4c851982484c3)))
(br 140
(br 109
(k 6 23 0x32c4fa6649c9c91b31259427a999272cac08910fa174388992760814f49c95914d49cb286913b1c4ae8408a72442cc9913b24e5799e4ac1fca497e45cb511a24c256499821334f4488992144f553)
(k 8 33 0x12918a0a51026985f98a19c4795f29e51cb785f8fe2dc5c8999d60ea314c124e2bd1712928c31449aa222e6c98313313e2645589724e3ac698cb18224c3787f15e08729c448d945c8b0c510e5a8519590d657c498bf07f54cb313b1b257440aea2ca21ccf1374f427a12e2bc5194e1b44685d06a23c2a97510e5c8b51021d4594ac85ca6627649cb527a27a8d893aea4b4cf0a30b929c5990a30ca508e1c4c797f2de57c3f8831372cc3785293e0c4478590da22430c9712626c5384091a14a488550ea6c828c618b55945295a0a72b4d313d32c0ca1d4a72ea6088b92b2fc0b25182e48b294609170de26c5389f0911a45a85c9832ce26c5390a29e3e828c890c427c9b89b0c65f86d08913d244368d91d44cc8131503))
(br 149
(br 108
(k 7 25 0x2ea52aea46c3d8852e43158332222a3c86f2ae4fcae8ad28232c07d3149f12e1e45c95e2ea8b8810c513e4fc4899115a5d4a68b92ac598d311a09d966528af12e2ac9c862a6614a488b90c521408a2054d1f44682c8b95d42ba9c92a184166b0a822c24cd353341bc22c5393e1fcc7856a7e2bc5acb3137276a0a7a14f0ca57871282214aa93714e2245693213e2649f87122e49c5287f18353cc3)
(br 138
(k 7 19 0x6d95e539b6448a30892344d8a49220b25685fa42126598cd8e212a28c698bf0f63c8b794218232ca388d14e2b4508c514634c4586f21c34c6289e91614949ca72662928b93e16d5249f834b125584589e93e27e51d2116a6242ccab07b28c5f857a2e5c86d8b513e45c69ad213e0d29f92722e2fcc30c313317e9494910e60d4f)
(br 98
(k 8 21 0x8b8a727259ca786b16a12aa48b9022c8954c5c90328c24c2953316a15c2e5170b26683790e12a24c659531362bcb38ee15ea08b885aa069d86d0a52041a6b686b15e0d65185d16717d4e434d4d1029984cd6d6b45453b0ab9534a495282266a48e4aaa4b4142a48815d49f0a712210a174a330c2d44fa66545373524b4aa95f27630c5c89490e2242bc9fa72352c084fb6251d9f27e50c949712f65d4c095115e4ecaa97328e266ca91b25a459414f427c60947186938698890e22545a91b10e28ca38bf1272de27cab95e4fcab)
(k 8 23 0x1f44b42a29494d604d49413222529e98230ab68910b36545c8a48539729985c8c133424c6696d2ea5f82888d132334ad094a66624a994127e56c9d86f53c5f87f1024dc9d8912be5dc9993f13227ca09b649ca396a06da4e5395604c8b315e15a5f92653ca887b2d2624a98b56143a90a15e13f22e949832b61844c94707b1264a87f2065f88d0cd2cc544b916a4b4539752945dcc48af0fe66c6d89f2722d465aaa16721c9489714a49c8b8b7a4228cc3))))
(br 155
(br 139
(k 7 28 0x62929294608b915a584448a7133254b492d2ea1729083149f21c40cbf13323422d4716f11a58c53ab612629c5f93253c2fc13e528bf314568b51129f83f96608722c9f96e11659c6684f8b325a9492166c242204d31663d85392116e30466a3630a4e4b199d2d260cb388915a584b68b58da2c2998b3a3650421d2d2ea09f334590cd4d42b4953642fc4ccc129e46cdb)
(br 129
(k 6 23 0x2955930a1e465849a7296856932524668b916646c4f4a79b218a5a8a489320429c6ca821b29a82651b2ce564d588f2be4cc658b551c4f45c8d921c2fc4d8cb16a2cd2108d9724688da7615a49cdb)
(k 8 34 0xa709b2d29a8a795932ca69752aa266a1899aca0b927c9302fd2927c252668cb33d6b0a4a523d84899e4cc438a313e26a3889f92a30a4092113f554125751825a88d0cf2524c81166594e5685a8a716e5085a9293344a4bf0a4a52264932e66d81829f8cb4cc9a8a33121ecba89119e9680dab2a52a884fc469672cabc8992b22e4a4a7a51c19a9f8b73642642dc8b2822e6a78b595a2b25384f93619e3d9211b6234b30932524845c8d90fe23452ab616e484d31412529d85bcb7122097132348513025b49687d1221e436c8f0b52cc4d866946136528459726788d1a60a55942cd41364334ad1821b62d4bf46c36c608a50fe334ac894a7e2fc5c8b32822d4aa95b2a25d4909470d94b49eaa60cb49c5c8d3112254aa93d25a2fcc5)))
(k 8 37 0xc89811226bd4f594a89ad12955cad89f36c4a9532ea2e4498d918a564191022ace88eb33e53cd09a72d656cbf98b37e22c1684132a604b698312a8a93b19114e22cb194f13e9a9030c508127c9498606da2a99aee15a55cc588b2a256ca98a710314ea79291b24ed2d13320636419e8da6a5dcae95318aa08b19532b62e6a7ace2364ec8a95955453c66d0330a594968ab13b36ca987f1d627cbb9672b24fc499661631334b4ada7e53c6c8b92ba2c69a98f29253459abe20619e9693f51c4fcac867a06a1899a722662822b46693955c5c9472525cc66d031d62beb69531332eea181265c8af25a505574ed21)))))))
(br 135
(br 140
(br 129
(k 7 24 0x45aba6a4de9692c2634d5899afa13a4ed3d30229eb699513d544275591594dc2fc61b0a2b23c8629822ce53d6509b25414d33cac9492665398b28e4ec4f88f17b53c9b8b29663040b3564b132c33cdb49c2ca618c527ab182c5472a22fcad93d2bc3049e9172d65e4ae96519633c578c313b31575)
(k 8 23 0x53c2bc62a52a498316252c2ca61a7a34a595390aca925a9b532a14d2c44a54b2b215930c4fa661162ccbb16715d2c4b8a7204fa52a797e4dd170a38bb2d632cc09692a255c8d96d2726188b96b1535ec4da4e22e5f8a327ac28608c50fa264678a7972368c516632cda97d2da615292365bcad9511594cc5653d0ba2864ccde9892de56cc697d2a24f43a89f16a588a4a3e4dc5190215753cda9950cf30d3b0c518522e938b527a4ecca88d2544ec5c9712c652c2cd4f2de59c2fd3d32a5e4a896b186575751790b69361ad370b224e598bc96e2666588f09b15ea784895a19e38c871262765d89497e214db))
(br 97
(k 8 29 0x2961c614e55c5f96632e5b94f3344293b2ae19a1622c6acaca5985ab0a166a582d18a29c1422357115459d814a45c49a9160a74d44b8b72ee31419d3f46ca18aca7206099a599352864ecab96f17646d530bf18a2ec719573662e4488b30f418b564a996f27c45826d4f26a274c18af162264478ce26a5389112e50c8d8fe25262cb38628cd0d62dd9b31e69c53d531725dcb09592764e4aa8d20852ca94ada27e999474f433c5786b14a2c4a7a4e28c81917)
(br 143
(k 8 32 0xa784ecb742c4e8d90e65acb39330fa24467833d3b1631262dc4b85b2665dcb689aa761fc6094f09f96e3b88598a2b42dcb689126e6599a27625c4c8b514f59caf09f9064393e1ec4ec5c89d99e5b48b0cf157334b59692aa9389e88b08b2dc5a9622e23223f84f8873048d95b2f23155306092a518678cb13e4dc4089738c2942d44d45b87353cab93e1ac8d95b0c212cbb96d15e5f81f49e8bf27c9988b16e5d843825c60a7a5c87d09c96a6689da9216ac284993b132568ac9c613b574668ee14961c2d57949c334575535b4174bf2a6db9290a632c5d86132e19cab85d2ca2343d8a993e0deb383795e2444d4948fa06727cb513226a5f85c96248c9c843a8626a2dc8a8912da54d3b057a7e1728d8cb24656c9daee2ce5d4589592729385b8a50f618a6591b17e2ae294bb116a4a9e5988586b1164dc408cf28658c8d9651462bc6589a87b2cc49959162234a7)
(br 82
(k 7 29 0x46cbb11658c519670922cc85a925844e8b114e38c678a4ab23644489914912e4fc628d91c62fc538bb13a22cc2a5254461d390a4a2e4ec5197210b2cc948a71b25bc719332d693a6e5c449c49cb916a2eca88bf2522529d88ba3664499a6a26a5795d)
(br 147
(k 7 21 0xbca16a793624456859972274b58770b50cf244cb0b326a66833d2919a2b44ea662524ccb110b2724a44598a26a6c85953312a7189a8d923c4d4658c11b23145c8991625384f8cd18a3645689717229a12ac2962265034dc8b8af)
(br 145
(k 6 17 0x6d8bb36cdb53c719431392cc27cd93342dc610b722c2ec7714f40c53d4705993e40cb91031b69985c94e1364ccbba769e917)
(br 87
(k 6 24 0x629492a622c4ed5d17e38cb116a4ec4e8cb11e5dc274b30cd3641fc8b1763154f28e9494314945453cb94f4539872d61f481917)
(k 8 33 0x9484d8948db53d3d12251cc396b2ba2ba6ca761366783e99626e5d4b293912245d5b2ce525172fa22ea697130a0d923d1b20613e27a6d94d206b196b2c229eae84f90628cb386284f53716a534a4a9e2345d88b92629eae8b12cc15d2c4db2642ae4dd294ec4dc5a96b2ee51ccb0a7a9a32c4c89493e3e82ce24c59d5d4a53d30e5ac6587d22e614c89614d42dc2cd491174a4b093d13232c264db2d6252aeada2525b49704aa526789e8b530e9c99a15d0d4a7a1762c8a7a925e44f4b28f22f26099a27a45a522e43e89130a54416a4a49e9a512a9ba725d559046cc504f932948b3a6a668b11b65f8304299728a853c9a8b517633d370bf454a711719e40c0bf45cb68b11424f5370b536cb08a33165fc818b697659cb895d0bb53c4a49506da52678830b132c9c99a4d44553b4cc4f44d4b9554272ac963276a1861c9f12e2ec5f8b912231426e949665dc53d592aa29c4589aa2a50ce3))))))))
(br 103
(br 147
(br 140
(k 7 28 0x4e4ac91b0aa1e4438970ea5246185896a8183e9b620436c9f2da1852c44d87d1862052d0b2ace5ed750752645e49d1591622049697926e26ca594a2541026d9c61966c86da7604c96a6da522768f8a79432d64ed4709118a254ab94b0f21f45296d2922925c8b71864a533)
(k 8 23 0x2aa2c4555850692e49989919a5945054918a29409f21c8f0f228c27ccd16e5ac1e42d54926a14a4886692a1024e8529b22927184f97204922c992cc0f253c28d412cc4c86926c089254b51226585b85329c42c254b32ca2d4b792912e588588408a527e1fc28cb513eb788b16d4a4294b319a2e5210cb0972c53309d2de0d64d83992238c998538b22ca2c4a692d10a2754313f46c2d47d08716c5185a87a2362d45319a0b546c589832ccdb0b50b31362545b8a525209e1164f99a5553f25a1843785888916ea089d1464cc5398a9b856529292859c32ca4e46589aabe2aacd86953c5253714f46ca39432762ae26a5554f272b582e53516a4485a89c857aaa4fc4894909f4d421cb72246684597216a59852ab2908a796518a25c5952928e2c4bc9372765b4af9432b22e4aaae625212a9a92138c4842dce32ae99a3e09113a5989916261903))
(br 102
(br 143
(k 8 22 0x42c4f4858bf3229a8c3aca4ed3510b3644887108b5a461d3917251d4f0b1a164ec19871172ac853c8b13d29e8591b2762e434c4593b0d34d5910d36045704aa6a6cd8908588b53d790af2765cc4ec48a9e2524a9636744ec2cd4f56c22c8595919d4ed7715917217238a420b917e2945793b1764f9751a44f4c2ada0a6484718772da53c4855d0fa56c22cb32c4162574baac65b4ac93f1a64cc8d8a7a7642c29ec28b907514c719891625d4204c514f4d41dcd354438d210ca2162ec8d97e14f4fc9a96d28e4dc999790d2b2a1a06293e4cc69893146408c3a6a2148d95b30a26a2c827ca56243082eaca16615c4788113e3c84f93b2b62ec9a92213e2ee869352542fc3093d48549)
(k 8 27 0x1470b327636cb597b59ca58c51c626c5d91b27e2ca5b8771674eca488daaea79771862fc38d330db4e49a89fa4209f26a4852942d3d05942c8710d2a782555938c2e5892c24cd231515e45652114113b53d490992fc4fd691474d49ca1a2725e43649eab25a4a88b6a524ecc494f18a5d45994d1231332c22549b2d2624bc8972b65dc9094b4fc21a919391760b34e56b2f22d4a5aca1723d8b2838932314ba94d2f2a083c94f42c27a909651b6a482fc7910d2e42e4b51321b6a082c50d1a4ad8a492a1329e8a0a423651b1411322fc524b50fe27c9494f4d537))
(br 109
(k 6 20 0x2d49925a2de9da46574bd97130a5549485c529276564afa7a2824f4cb9772aa57c9da06524a193927e57935266a7937)
(br 97
(k 7 27 0x40d1925a4ecc88bf0cb52c23d3f0da4f44ed6708f22cb984e906a7897136232434b311b55c0bb16aa78870fa46c4ba065d4c29632ae4fcaaa921034cc8693e0a74cca491b484464909c609993d2e61b4439572826649fa9e8194721a4e4c28e32924855913d2ee52c5f9872ae29c7189fa0611659a1628e8a85653f12e29c528e328e948a792920646c52a6a21a4b4bc8b329e3649c9492da4ec94890a8e46543)
(br 157
(k 8 26 0x5288f434659371221969094322a5549e9490ba922116b685d91b252554b11596bc4fd1527a3522fa4f4b548469a3e24253d3508914a16a908de08d95ea79352645450d5d43689519650cc88e32ce634ad92922a4f44594926a4849b13d0c8a9e5245a8990a55dc4893d24238d1f26a50d5d0b10a550cab99b2ee2ee2b93d40c2422751f16a52c818f60b6a3e4d54f0949352948daba176a193d0b54848191525a8582551f2b21672951929648465a662922921a45da9e46c5a93317529a1b4aa91214ca589fae65844d890a862422e234a7a29271821c9f09f4f447d894d4ad91917127a81851c8b0c553ca895d05b4a547c5b5472de1642e95b16655c3e9512aa1b4b10de42c3d8990aa5d4464a89732d49aa1a5c856d0d2ce5a49c8d916a52cba94312242c8194913727a2d52122a4cd41)
(k 8 31 0x1162d68c9732c238c8d92d176644b3a461ec478cb1594dc5197b2ba5c45f94353c4890b2960b748cad9772164b53d22a16694842cb95249c93502ccb5a7ea79570b156c6590b0d613f2c6a793e08b2bc5994a4dc4f48c92e2ae5f84592a0aaa724dcb1869564bb0aca7e948b393d4d422ca31a62be55c8698710e2fca3a368f881139020d3d50c2d8a331257cb98a513e60cac94b27e59c14eb28b10a72bc9694117627cc38a39962952312d5dc85a9e25cab8bf2924d5031472462dc4b91504529c8690b1035dc2ed1b11b47c52d3514f58c719374cc29c4dc8b11538cad89f9664348590348409f4f52314a15913a254b694314a918a7a6e25d0d272524859152524cc4dd211024d49b))))))
(br 139
(br 137
(br 143
(k 7 25 0x4f2b20bb6155716e3b8c516a1944585d91217b2bc4199353c48c30eb18b52ecdd87b30653cb4a8e2b2aa866ace13e5dcacade0bf2ec7f2e60bb5ec970bf2caa185799b4fc53cb30b35ad3914f15a51c5d9d6176364c38972ea9b8c1)
(k 8 27 0x186938909552ec2bc890cd24ca78aea7e25c608a79d61824e5232d628217548416ea5a5a246b294d33229430461a322825a95d2d22e4bb27ead85f9554ac09d52c609410de57ca79769b89589b976b789f0b72a646427293b16458591392cca796b2f652c27e9194f5c44fd3714b29e0fcbb1374356516d2544094305d965224aca821375944aaaa16b0fc5d98906b26c528c48bb434b982ec6b2ac245714b44fc9397b1362865d88130c27c9f92d2fc958a58bf1022cc91ab60bb1725c4a3aca0da9c9732324ac938812b6b798a07702c9162dab895e26e9f83aafa25d390c50a58d61f4d18ab11e5294f0ea0594e4b095e9689fb320a54649faba4ac4fc5789728e50c95ab60bc98a2c9611611b54105d92d2ba5ac4598319a2649592727e51caf25405e53c9195eb785b541204d9))
(br 117
(k 8 24 0x14b0b130c12a969828c9232424d44d54113e4fc9c96714b182564a693529222c5d85d2422545fc479b64fd33061a325c88c9491724d49c9531364b89999a5543045a82a93e1b6578910ea5b44285794a644d28972ce57c30ccd1725d4aaa561292b24845893529c2c4cd1721bc578b72ea4fcaa9a64a96725256c4a48312930c3598727252c558b912e0fe698bb2921bc9f9212b2335470b711909d27cc311226c4357f15636c1fcd32ce2e4af88f27eb99664a42c4c11124e45c86094e484ca94705c9a65acad89d25c2a89faea14a55890aaa29e51c4c8610ea34c5c967112274aa90a29e34c448a713a9a85896a1393345390e04992b2b658c568912ae2acd09666692a13e478948a79822c48c8531122b4cf95b13a5d49095528e25cbb07f12a4aca78ad14a2c48c89d17225c5d93924257a3e2aa4f97f2ea1bcaf91f126204598b512e60c6da562bcb389b11e2dc4a94124256515)
(br 147
(k 6 19 0x59d391494a44e4d914f162a192b4645649595e292614958f22525f4951295bc9a861943256999552ea25629c47895296a38ba95515f5251514726666921099a2a1824d4af1062dc9f8910d629cdb)
(br 102
(br 134
(k 7 26 0x9f8d32ae5a4d08972f21d4a591b11f59447c47cc52fd392e65ec6187b1b652c8d89baca1344c89711b2fc4e4931dc47d6f11f574a189ca8226cad8a783a9769a9230d34ac18527c4d98a24c5c8791321343a89716e594ae8b2a82654c09354cc186a48c20f21142647516a5d4b1)
(br 143
(k 8 20 0x1732662a659c6955715657cb495b52455c40857abaa18b292351c18222d334dc30aac94917b1161dc9997359469857aee66cada7e18d615210ac99912234cb99854fc9b977266ca8b995d604565750bf0bb56d3513f2ba50c2ed4916b4ccbe85ad650ea29eb9a7213912aae9b21022dc50caf17653cc698a31a90894b2a30aba85d4364af126c2841132134308c196e4a53558c6145d8b6a797317325c4084aaba56ca992114f50c54d4914f48c5684e4a394358d3715329234d3308b1722444385b12e24cbd95b1942ccbf2eab68b695d05a96634d3926a2352b)
(k 8 32 0x29e252524459412ea184589a6b68971292cca58751b63649a86988f27e2556d4cc9b2ce3043a84daca25c22c6b0a55ccb48b7a7e1225c8b50a6936588ac91e2826c9210ca2b4a7853c7729aa593e1629582f23381363fab258ca0a7e1e46089727cc192b2b622c8d9660b35244a88d1822c4ad94729aba89902547746c4e54b0935244b8d30590b523c5697627e52cb30b111a53c5d93612a6155b2420fe3765d95b24234c9f8b2a962d5292dc2cc2449f93e1c4a3845165504568b70f22e4b49392b62664a9211654a44c97e252296a7a6a15a4acbf89b27e57c2dd331266da6e25253c1dd471b24d4af16d17e29a4ac4692617ea385d9b253c4a4af2c64d543)))
(br 109
(k 3 2 0x949829590d)
(br 97
(k 7 22 0x40ca79632922523c88c9a616628e81a9609f464bb2aa252a18b29475042fcbda56256b791529a4a44c97913a51c588a3aaa22ca09650b623c5b92d53c5da360579625c54f10e50c4b9412b26c8958bf2c69a82729698a9f8ad94325252c8a9392825349a94937e5fcb793f25699921)
(br 149
(k 6 22 0x29c0b12bc7b67d1b18947c132a3aea12a8a8438fe26c318b32b6129312ab915644bf1022344f94b11660cb78d9)
(k 8 27 0x1162cca085891e29c6c93520627c3d853cb70874dc6093322c3592326a51cb79572b653852d592b63991b12e26e4fc869a62325591513929e5acad8c112e4dc328ad1595244482dd594649aa3e1395649191b2bcb917b2360b6ad92a15547c4547748415b2ce9989722a10eb58af26a40cb902746b15e5c8751625346292d2528c8b30fe2544fc9a92d27251c438632a643455c7716c40cab08346cbf14f0bf124458b12b61161aca50c15f45084b452847cbf4e453847a9aa789f26a162a085fa92578811392ac4984e51f2dc1825c8bf0a7a724a55925a5040e90d2fa284b30a50ea4b4ad91b246584a493515a52c5a8d322a5049993711925a5049994b26e628a124453d7f0b5484bb04a98a2ec9c9352664dcb98ab12e1ac5289c90e21a5244f97e4846991526c2ec29422cbb11534c53d4b11a2845656711e13a908294a793f11eac897176454df8a12c4565032e412aa797d1324dc498ab2fd43))))))))
(br 143
(br 79
(br 117
(br 105
(k 6 14 0x525335545fa722329e87727628c2b4cd1320ea608ac85f8ad1dc658a51169f899860aba9a85f8de14e558af)
(br 87
(k 4 13 0x284b588929e2b4418b314a2e4ab8bb0ee2642e4b5)
(br 101
(k 6 23 0x1124549395f1064a4aa92121a4644649d0a73049a8539672fc2fcac92122a4fc6511a2923049508b22a2544894201113a1948c8951822a95a2562545f93533429c61d352ec334970328fa5986086919a2ec6f)
(k 8 29 0x15a2cc2a82449d1514649c889058a724d4948fa26a8a88aa9226a26a26551252524450bc9629e81c4b511c264568971823b83992b0ee3043c88513a4381acc596d59ca7a165f8930fe2fc892d2284bc91935a214305491221fc4d53d1734a44a50b0996444ccb12c65649193929c2ba9f8c12c64f4afa260fa2d4a305f8552743489310a57417eae96a1fc50848956204898a312e3780ce3e8a72924e4488539822b44b89a932574bf0690fa23c3d85d2d4194b9963246174ba9552724ec518975642fd0b15616a5749ca262c44d5151265c85d49e91516a5a4af95d2fc4b8871461a48c83ea522c42cd5927244c9193b2ec2ae5d8948fa05e5a865162176a7859ace0ee4383fa562b41fc991510de4fcbf334334a493b2564cc2ac66a6a938a48cd27a284948b12724ec9f92715a58d2108907f3348b))))
(br 137
(k 7 17 0x15713b434434aba9e48c4585b8b3a165b87d25c4e432c8b53c53c609665cc5753b0b32ac42cbf2aa9f89f9933361ecaa9392c632c5da6e1592e257c5787d25c6588b2765b43d8a3176ca855d0d15eb581d4588a115a5a9790921643c88919627a4ed5d48448527)
(br 102
(k 8 30 0x12b0ce658c51425e4b689122c858658b605c9164ac27a9e16cb598720c478658d624c106458e626a4ac198ad34a15c949792be54c9e9490de7187726e27e2dc9b92e16e4c835aae13538cab1572fc16e2acaf28c53c5ad351355749e97926e5d8458574994fc629372924ac4e53534c196a78972be1dcb993b0fa5d495895a92272b689914655c55a4e09a9761069592317b42c9d87727a24eb38b70af28cb1a9e5989a8a548434c4fc8b1b2604ab8ab31653c5d9392a230a9089e8d94d43656d08b2144d469a7619634d2b0831212c4568bf2942042ad3d31a6043e96d1724e4959b52ca62895a4e99849c1fc812cc399630a224c3a8a30aa2c49988b0d229225c05358c2787d204918ce22ca89392f227a53ca1276244bb13d1663284095a0bb1f4489721665783397e264b5)
(k 8 26 0x9585d82da5b81548321c19cb132c314b308b5dc1bcbb0d91dc48d57189162608154cb2b4af53c3153308b18a146958bb21a0fa59825657a9e1169d8871621b4558999761169f9b25c862967162254358ad12e5a92112b0d626a5d8a32422acbf12b167284b695921a2cc5282a982484519572662fc29e5f85f895946528a11221b45b8ad15e2342a8651565942b4c12e42dc8587d1562445d96aae82dc2dc9d1622bc2fc579465c87f15a2046c932176644ac94e14e5795f1662ac3387f2320fa4a9ad3220814fd590d61165689f9b24cc5645649d15e9085792e6585998214e5c89f8532dc2e49a8de26a4c8488b12422e4b5029cb3314a549c28c578c526e32cd3))))
(br 91
(k 8 24 0x2e49f8bf1b23055d0a516666866a4e06f2e428c408cd2465943c94a24e20cab93b2362fc870b915c6148d1152c450a9e2bc4d49984d4410aa1a4999165e4908bf0ae8810ee2b45d8930d2948a79351764e53d24227a999a10813141d5793349514f1764cc254af17e2720de598391a614a314652421165899a2663991314c4842a6a4939334568490af11644890a2a1125f8a118a304529652325a8454b926e49c9c88526a254468810a544c3f869059334398af16a4cc698d92654f2b25c4af9c535e60c3496d28e4ecae84689f91630a99a7208516a1b4458952766693217eaa89da3215e32c4eccd266484335392aaa48458992aa5e4588bf19a5744697219a2ba9d9a62ba594a79572669182e499af25b49d9652729b8ac95d6542ecab8a795e9aa1a21a29e9a9331622d46c9211a62eca7)
(br 95
(k 8 25 0xa50f624c58a662caa784294f44c5389fab214a2a95d5443046538a69430a528ac9629c89f92b1821e42a8891222e57532a14e62844d4726eaa8614a5162565210a89d62ac9c95926ea485cd4f0f65a49599510e256c495326e42cba991097334558934d430a94855b2a252528a5644a710e3044e97d3ac42ca39329a89aaa62d2216529532ba86858aaa1d68a89589c9d68c866af24cc3ac9aa7a4dc0de51ca518a6f44389736662cbb83c94e1ec569371821f5490538ad27a0a74a4b12664e4525750f21bc4e8cd3ac9f9534842722742c879484a7ab21293ac9c93519a1f4ac9492425a8bc95924c4fc5745aa724f51325429e59cbb89126a4f49c93a5743f8a790e4dc2949e887272898c51532ec244cd1650fac48c10450841fc668a4ace25c5da162262ec7b04caa22d4c987b1c64983355d2ac2724a9212564a49e87726e25c628a52c4b3)
(br 105
(k 6 30 0x454869628a94915a42c468aa9562444e8a315e538810b94cc1d56510a13d29d350de08d4843194926a3f836aae0b910a5390d2521d4b29351464b85c91e0ca609d62ec6284e42e5592522bc6293529ca527e2649d8cd)
(br 93
(k 5 18 0x3645dc952ca21a6593514a2b48c8b91823655d15d2cc1192950d0cd4d49ea9e29caf2662d436881)
(br 92
(k 6 25 0x10d166538932926243485d0f24ec66a6a234c10c622424ce30cd21a53c3492b24e44c8584d0d63ac4489d22c24e59aa60c12cd3f0af3141b4b10c523c52849d2b36490933)
(br 82
(k 5 17 0x10e5992b1bc58c1e4b322c238670fa1ec589391e4628991125e43d8692321f50d14e5789716a4cc908eb)
(br 108
(k 5 17 0x26a4c97729e194208592f2668b113a204ac93f26644c568c5)
(br 75
(k 5 16 0x992acc12bc9a92112a5bc2cd2716a2442d453996242759330c61b4408a3)
(br 71
(k 6 18 0x4351929c4488d27e194368cd26a6594f0ee2cc4ec992922b45189e9732324cc408890da2b4599132ac38cc5)
(br 59
(k 5 19 0x2ae66875a561c4ac93f11253c5989d15a5e4af13549c4991324224462933)
(k 8 34 0xb515e4ecae845845a722aa5391932a2349495d04e9470834e4ba95f2bd4f2a2958b49024f4369592665248686f0951592564f48c9292722d494969574c396b2f25648c889066274af12130e40853a9e4fc1f45b1214cc4e4aca1a65886b3615a358434cb30e0b122c608b527656c3889d4acab97b0c616c9f87f24cb9816a9588b2c45390615e379d60952bd35143021ca72ca564a9996465272ac10e9594629e4a4a893d2925649a9210de46cab9271267185449093d2c455a2608b162a38370950e24f4918832de1949f91b21c32c630ce55c2c8ad334454252718afa7a1c4868612f22248a9192722c4aa9132b24a86d2e62b49f8b50d620c4888126408713553c9395e2acc11622145a85dc32cb129c4c9d644c144cd26e598aa82721f49f891254899652a258cac89394e5893d2bca48cd2e655c8d8a31260ba5986d1024ccc5))))))))))))
(br 64
(k 8 28 0xb6a16a095525a4ec8a9292664d4a48db10b14f1cc53c38c58a2649cdb089aa242d0d13d0a153d3510d18ab68b488d93d44cb199924e24ea489eace54c38d351b2a082548f16a5546288b2263084a46c99a05a6296619a4f5210cd2822cc0c9320a4a52a78a498a464968a1132254b3935242528ba9a630a19a9085a9b6435334dc2b29f9552924ecb79152664d4c31133ac27d751554ac3c94b2b225c718990e32cc6d8910b51828c86f0db0cb4aceb14a2aa59c8184e93e6187191e1964ad5f12b2662c48c92931425242c5a9964d5210c112b30d1510309513e224598a34acd903f8c126629485a6e314b749c8694e13708da6e478a510638c998a72dc509671b2554628d32861f48c843a562446184a90d1965548c8ab2864ac3e89118634c6f1511215549e94144c29ceb0909963150327ea395d)
(br 147
(br 91
(k 8 26 0xa08c50c130c9b8ac8a52cc4ca16132a08894fc30d39027cc54dcb112d096a6e9f859a7253444c773641662643a8690e64eca59671652915755442c314b35243042cccd1969a851ade14133442cc12265546292a13230c608b12d41492ce2949a9663653738c4dcc194927657cd5a320d25543b88b1664fc668b50bc8b51464b5372c2554a78a126c758af0fe44c4a4cb36ca38858898c32c43c9352722e4598db2de52494a424542cc588a31d6304628c31b6538136b289d14e2b46c94f1421fc8598b14a23c628cb4dd33)
(br 144
(k 7 27 0xa485a9155a422cc315a1e44e9394acac8750b52bccb312524ac86531a214c19350a19b68a87529c19653af21bcaf86189523c63cafa6629238cac9662664f8b4a1618694894a6e216528159555470f26344f96260cb788d2ea2745686510a1d4528db1668989493533427cb9)
(br 87
(k 8 27 0x2f610618a22c618b138ca096b14732c3393914736430cb316b26a4f816722d8538d8d0a726c719961e44497d11a454a39351825d4a489f0de264528a3186b7a562ca26d590608fa4544ac9d1622b43b89594e22a458b312b29e4c8a0aca4a4b59b62aa28d0304eaca2c49c9952765d42cca50e33145254716727c51d2b0c33651906d87d29a5d45889d0452cec49912324e4599831473152b2525a8a78b32e42ccb294126a23c4d8b527e1dc4a8618599c65044a96f2f2564b298a0de6c86193e2929490333412a36c5287917230ce32324b4ac9392864fcb28b30591b64e816495966264668b91c651cd913f27d13)
(k 7 29 0x629392c4a687918221caa94915a2844e84528613eb38eb3222344b95f29609f4dcdb1666586d93538c3ac990c52e45284dccb26a6c83153328e5d4a18a325252c718a12aa5bc36986266534a58a7a161751868592d272524628430e66449989aa9622c5a8a49d64f8a4b1a0a3524aaa2a29640d4710b13328e2ccaa996264a4832ceb3055f04c9463784d4b310e22c4a8b798ac184889d1666245688736d2b))))
(br 95
(br 155
(k 8 29 0x9e8718c51729594117627440c930ee275511225e4b49492d65dc9c89328225462a1a13e5a840d2b18a4d827ccd4fc46cb306299a24c4487316a5b84aa522668c92d1334844cc9094f0f6554a08c51664a48592d56418553c7d132588db06da1a4f44ad8512a2824354709552c1329ea5a043a825945b96b2de2d47f42c46ca09c610b4ac4a8cb0a638c9f12b2825186d94113e5649c8b52ec61c9faa616a1bc9c96f2964fc3c8a527a2e52115725651d1944c46c176528b112e23681a1a50cb392129c4a535)
(k 8 30 0x242132484958958b2a1a42d3310b2cceb0eb12159cb2a862b2a48a192e27a5795b2a23142ccad9492f265c5b96f2ca13e9e9732ba42d4f1592c4248731569089f14a30c51c4a8ee4f46d8b309f1e4a795d169264b28a788510d30c3a8890c16245e4a54b451c3eaa215127cb90c325662a2612b4f44f8a52ca2f29087d17251c698eb13d5453916907f166859592662e44f5393344ac216959772662e46da9e2a21694ad0b2ba254b293932e334a495721cac89740c51c998899210f2294951134f4598cd29242d1b05d52125618a5a89f187544314730b746c4853d15136c1645c939575132064cc9326a0eb2fa959590eb26a484cd0eb4cd2913d25225515))
(k 8 25 0x30a2e42951b2968d9672d21a44fd5911b2650d16a5549c84cd0d504e089fb5a116b1842a4223627a90a7619646c9502cd4f43471963266504908a727e1fc4f959524062a1a8d92353d190a790b0822cc9d96d334a4a520b342d530123434752c4328b310a484cd36c96832d3f0de0fe6c8610c1264435870892ec1168696a63cb389f92e27eb193911b2542ec66a4227ea98908c524651890a962421169f93e13f53ccc8e32166b46c85daa64852d2328983050b1a64b4908b914e50535))))))))),
(br 139
(br 140
(br 117
(k 8 23 0x1162ec5488332260c958b30790b7aca499ae29660835d495fc524a58d3166968c30a9a5a34cb106b8d2cf860c7554b4b4b895d53c27c5254f1a61371aebf8c316653d5919f21c770a58599822c54f55c2745286b12a1f4458ab1662d45490a053959514c10ea214d68b526e2745d8a511e6442c4c511a35ccfa3e0b311e515590b22a4ae89535a1f41dd1f1ae6eccf92b11a5a4af0ae95e29e608b10af34c35cb50d727c2acbb26e30d2f0c31664b85d8af14e22c5a8970a50f62bcd71a6214db)
(br 107
(k 8 19 0x938d62cd4b2562d45585792b4bc2dcdb1863325f8a58db2923985487530a31436ca50ce2d493a662fe5bc2dc7f24c2ad1f027d4b15a9392b1262bcd90db24e3645354b20417e3149f0961042949b0bf1265685698214a2e84094e13e5785f96e2962946b052a5e559a60c552c6d983166274618b514b1ac498a79a64cc29e27cb718a5a4a386d1262ac4e8b33648f9160619b2a58c11661d49291a0ab186594d32b218a9688d1322b4548db18224c5f8b316a47c87)
(br 97
(k 7 17 0xaf162304358bb16a2746288f13650c2dcb30568f22cc4c90a15e574a591614a114468850a527c2c49d0b20b2438a7a5e6844bd7d3642cc114bf29e2dd2d1368092725a1ac5588b10e1b25394b1a61a45d86c98a3045aa9229e29618a654d3059274a71822c45a8a796e24e5985d91e25e2b6ab92e25a31455c850d650c5ab3e10a87816d4f14e50c3d84f9562ec2ed5b14b4ac2cc9736481)
(br 90
(k 4 7 0x18aa191f0db2fc5994b53c498bb)
(br 147
(k 4 8 0x10f2cc4e8972861821a4a715e15e6d96d)
(br 89
(k 5 18 0x5d9b22fc8792d11e1e45788500a1644c8ad1522dd4512e234264c1)
(br 96
(k 5 14 0xc517e51557116194a492a234c296514e4ac9785514536c51543)
(k 8 27 0xd351c9592f1521766d8b4852a5e5f85d21e0d254d492860973525748788787a5f84492a5f8bea3e29ca487110a1123140dcb112e5489310f5a4c496f0772dc4f95e25aa58524294af12e24c628b12fc5b83491e0d22c49b0a529c2243687d6f427c550b14b4bb09f16e40848cb11262dc6d82ecbf1956a4a592b28624c538db03da3e24c579625296934c2ec1e45798a2a41a66289726c2ecdb0c523c3157f25645a8a11f0a759c389372ec4786991f0ca2a4a993712e21cb7126162558b3aee4bc429b209511e29c3c89b574a992b1162244296f13e4b434cb721e13ea49431d455c294a5a8a468514bb13e1642bd1f10e4ac9b88f0bb26c13e4b4289591261d44293725e528611625c4368591525f83591a5682fcd304484a8a90ea8f8591265f89b1b625e479432bc9b869a962044f9330db10227c5892e22c4693218a4945955321e2549d))))))))
(br 128
(br 107
(br 143
(k 6 15 0x19b2bc2fca5102669561565655b10e2da9081956b2b62b82ad632d6a9822d6b10e29c5f8fe2d62bd9308d156b782ac4499a484a287712a5bc5785b17e4f8b58698b5334a298b156358b795b1ec1552f)
(k 8 24 0x294cd1fca51022549983b8db2424bda528a1ec2dc9330a505491321265386da962d662c4993323656c3349b31432e6144aa9218a3b95b0c21cc3889913e558524c1156314d301dccd2943e86d0e21546096728658cb789912a22cb30c130c4e8b50c50a694b53c690ab3341a42d0d3654998608c549c60c9b12122416b53c691862a4468891364bcbe8991662dc6daca0feb687d07514f19a4096a0fe3144a86926a234538c3294a10a513327c3d8db16646c558349522644e8b52fc1ec55828e4494a274bf1421b62accd05389666ca38db2d2b585296a2cc608a79412da49c3c945127294ac9212dc2acd31491364f83d947156a18b48c5ab649860893a9e51ca09451662d46993216e24cc293928a23627c6f28e61c29d6710634c2dcab15b4d4a18b3234af))
(br 102
(k 8 23 0x1125d852447d652c65b4a19a6568c507926c4dc204c51361f4b111f2942ce3b9861366d85691f21431460927126254558a797636cb194229e52cad93f23650c428931b64784096a27e25ca19732962969388b23623c608b511a51419155c974acb19660bb234b284d1821622247d1422b42a88509b2863043e92b1d45cc9598a2d450c5d94a29e618314a5256598b5a4e5789b9492145788d26cae9210c52545245314f2e626d9708f1644dc6930211e4989b98218aab9670ab09f0952ec478ee25c35a3e13626e529650b21843489b96523c5a8ca11e2928f83589b5949b9120850eea493728a47cb31950a528a484a4a3e11f294328891661d55719d3725249b96d16c2683a90a2bcb295a5b91b2943d89f2ce23c308c317614a26cb711f2245c45d15623e568851495340fe25ca29713043caca2d29084a8b215a18a608da23659890ada2d4bf)
(k 8 25 0x24e29c5a98a2fc3c99927e46c42893182284136608851522fc499372b647c5d96e2743e8d30bf08f36c304b71350ca5d96d0bf1824c85f51f1765294305b8be97e6447730662a5626c558c50aa51c1dcb11820a553c5689b12655c9797623e5b88b13f36c4f82a4db1a612c2a84f98a2c8b4ad60bb5a54351429e6d8fa356524ad8398752b4a389f2462deb98ad91f655590c117656c978a29364ac5388f14a468b50a51325985589b49caf011cbf0d623e9f933136a28bb0fa34ca19372e62845a8b325c0ee438b28508c11e49f25e51c4e8b50b3a564b84b9620772c4b709725e2564395e1ac25c8f2422922bc4d8b513a2944b97e2924d426ca512e23c4e8b556451c959161422bcb30b98972c49092f0a78ee26c4e97e52c36ab612f284578b350cc3)))
(br 147
(k 0 0 0x0)
(br 143
(br 117
(k 8 27 0x2ae56caf0628ee65c2644e89317651cc156431583056cc54bca396d4ac5649c93526eb984bc773345a94f3344c9631624acab84fa8a5249689d30e20c5a88717656c5593718a5985d8b11ac0de668449762545899f106264358a916a4bc6295b6441dc5894728a60c9c9c12d22ec5a8651121ac4694e1769085ccb3132564c29450a50de4b4cf87b2b658c41875132a794709f2a451caf0934bc4e8b50ab2242cd2b14e14a29c334ab32260c4e8af2b26992135c5cc2ed4f25e4849f93723c4ac448bb0f234c97)
(br 107
(k 7 24 0x18533a524cb9a937627cbb8d262c34c3f8b18614654fc34c7713f1ac9091653cb78b1ab6ac99b11a4ac5ccab4fc6994711a0ad4fc930e61fc51d3713f2241a6ae9591ac29e9f8ad50c2bc4588929253d530d329ea28cb97326ecd85b0ab5bc2a6644d34ac908598498ab25657ab66685583352b34c418a7ab62d42586b4bc4bc5a8950af3047b0335630925587b0c620c3685796615e3986b10e0d25b8d325627cbf)
(br 102
(k 8 23 0x4583147711a484a28ad0772ac458458ca23ca496515a0a9592a60ad2ac348929f8599625b85892326e5acad9570fe18c890771cc166b685b2b22bc971a92ee53c9f1b309191651c3bb3e65cb798711e2acc0963316358498b32c60af264b18952ac4f97e13e28a61c9182a95ab18971a93041a327d63182a783795b0ad54cd788b0662acb5943246578a78af30e4dcb304a935304578b51662acbf2ec16f1e4b30d615ec397b0c11cc45a562421023043587f1321023b99126a8588d18b1650ad51417d4f42cd28a9a4a29e9a94727252422d3710b27eb99232dc2b414a56b2a35a929a52ca2ca3a96215a2c59b14f12a24c329230772b4508d492e50c529761321822649f16e50c0dc859262f23c84c8d61ccbf0b495a5b446852962284a393534a3052b04b95a0812543492326a4949c96e2c4ab0c10772043c8a103e2942ac3516222c2598a0772c45d8b19121e45f8992bcd3)
(br 144
(k 0 0 0x0)
(br 89
(k 6 24 0x1672bcbb2164ac4993f15a2bd4526a1743588327e15e5486d0c24b44289d12627cbf142176408b515d264468ab16e25c264c1)
(br 87
(k 8 25 0x1dc494c496962d6302156c2c9352922c66bd850b10cc2945892a24ca197e17664cc10952dc13f6144c8932fcad0b118a6c86091a05f94a3643b92a3142c86310a2dc4c85f85f14e50cb10f61e4419a6077314608b116e20c9f0608bf2ae29cb6ac62b6c88b73062b291b520491621ec50c929732a4bf3265bc9f85d8a734c34c830379764f9230c897e5655b11a1671620cca187b25e5d88711e6c83d98215255c588d32645a86c8bb2dd4f15b0992fd6b0978d253c3d84993217e5895313e304468b52de9586284a8b112e48cbb27e1342f87910660cb58b530e4ac8b)
(k 7 24 0x29e3b95912617c4186b0ca2b438899306224428791161165b8792c44c86b0e26a4398851262ec254892b21ec558970950b72c44f87b1562644487110a24cad34c0f6628b121c19c0d65d8832162c4d34bc31442c6285f2b21dcb14fc9588f0dcaae1a4499690a72ce398699766a43b9250c209734d870791fc9693f16e214bf0cf9572c65f4b397e1cc2ecd925625ca9)))))))
(br 146
(br 117
(k 7 21 0x6696e29449a92224c289d1764dc3b99a2a4c196f0c553c418a11362cc5daca19a4f866a5618a538c58c50d660c958831362acd30d314f23c958831362a66299b0fa2ac548a75cc53c334b3256618274c513e34c61a5e25e5cc970c531e12e5495e09d2eccb93f10a1ae4dc4b8bb13a1765096e0b629c598972464fc978b52bc959730af34cdb)
(br 107
(k 7 19 0x870d626c5b84e8810cd07919aa496926a2824e9b219a5a82b4872565dc5589b2a51b28ac793f13f3341e4c514e26c334ab11a2645a86694213a514528a130c4fc9f22c2ee22d3f24c31451c538771562b449a961ac27ccd09f0eec084f87118aa29a614a14a628992bc16a528cd4bc29c0f25b95e6d81a4a908f1a620c3d87f29e604af039ac649857a8a454bf)
(br 167
(k 8 23 0x1b21dcc795b28e5a49a95d1766684793219a568b513a2a421c57411e8d94b5243d89b25650ccd13a5284f8cd2c421c669a61a62963228d8529a62ecc314b5cc4494e19a0ae2eca395b13a2dd0f0b31fc9581764d96b15a2dca592b1061fc9f34c2c47d03c962539420c334c5a8cd11e63d2f05b99a214db0334a518652c3aa925f86188913a6287d17656c6189b089264b593515350cbf04b106458a99690b22846f13e306364628cd2cc2ec334872343352308f18611e6696e2465f49a94710e2ce538bf16e50c529a62861a64495d0e2164508b715d2ca50ca092b26a6685758121e46c6997614a5994936c58ca28bb4bcaf)
(k 8 23 0x4fc978ab2bc3062ce56d992825b92f034a1e5f8a10891665799a15e538b293a1362bca989d17e3985396a13743c538d90f65acbf8ab27c548578b128e46cdb0b317e4dcc28a71b2284bb0b315e2eca38ab14e11eb39162e60472fccd34c24c5f9812fe29d432fcaf2a4368c519a624d497911267459ca1b0252ca98591675744d88d18f5c4364c30ae8d925e6998f2b62cca5a5614ebf8c290225614a5f8d908b34c2949b0ba0bf294294c32fe4286191a4fc52ca9a5e2c64acc49792e22b4cd15b31259cdb0bf0bf2eca952545))))
(br 155
(br 117
(k 8 20 0x1662ec5b442d4f12d0f2b29ad524448a131442d6f06927e1acbcb12504b716f2ca2a45d91a14a2cc5d86918a5884d89510e6548f0bb11e4b42f8b127e304db0b2a9266842ccd1622cc29cc513f34c5d92b0de36c930bb19a9083c86f25a2746992e25a9783049b0408d22a6a488d1425b4a089a99a5b84d94136c296669661422a4608c52b25a44694e15229c4597708a15c3d9412da1f42655924216e6691e1429785085094e5b4328b32d44d4979734acd7)
(br 107
(k 8 29 0x4398a458892d22346c9a112a4f89909f334c293509f14f1fc63c3653f14b53c27c9311a459412b61654b4db2dc27cb50b6a662549587f0498fea58672841cc5a4bf8b51424589313223463c6725e5bc22cc529c26a27d3f2ca264b309f16e2d46288715236c958b30f6264bf15909d1a42dca119526a6686093613e26cbf0c789f2dca70bf15a958359b225a24cc534c314668d922c568951534b49088737e284b708b5dccd84508b4ac314932b619a4d88d13527434ca599b2ee4844994e13e31a5b95227e53c670cd36c3644ac8b2cc52c2d92b2b64846d86f11e2cc538f614e978348932fc19a3487b2d4a5)
(k 8 25 0xbb36452d79564a988d302104a79670b27046d88913f2141046d0db12650c5988d16b58d495945254d069035a922b42294329490895166204589c55b40595b56504facabc89528eda85d85f94a2925b89b10a0ba5984f9a60ee5898a0e62b4594850b73642b5b510e5344d8b312a4ac97044926292b296a12616924c9095d2f2b6b2a02b49b5b4b192f2922ec2c86d12a6984e4d3314378c116a2963b88f13f36c878b58971763044594b16a1ec95966508a586d94b58d35)))
(br 117
(k 6 15 0x13a4f8c115222425cb106d8a13045895e04d942588c134c30e52c931422942cd912da2748a8d335cb12ba55c408932fe604b996d1162cca58c319a628ab98f30624ca48d716a1421dcc10de2966297f15e36ca7)
(br 185
(k 5 15 0x52d15296a994b574b390b28e6986994e1a64b8a59865ec2fd572fe2ae5249cade29645935)
(k 8 27 0x12a05098627ca51262ad5709f14a24cc534c27c4996212f34cdb1522d4598589820ea2da294951626998a60cc882ca8636c2fc34d4730656c230db2d44f8a2aa6304315490db1f454d6f14223459c5292f13a5bca198618a2fcb32bc1e4c385996252c4e96d1522b49a8950832961ac5998a6c86c9161861b6ca94d1695b4d4861a92364c88b30d910ea58a4a8229a3ea3630e29661a6618a0a51024f9353222b461826c9f2c4d314525c1e41b49a949224bf0a29a6858578bf24c12a5f8c5102284858b11f428a1f4af36c12a699490b24d4858630da234588a118625c408db50c36c8d8d31ac25c24caf17e5982465995e6c99a05b236132609872bc3984f92f52c53c6c86b19f334379911fc46ca498614b19a5bcc51472ac31493057a5e53853b22292568132c2942609a62ee5bca4a6604995e6987f0b56445988b29260c3351b186b68274c136c5a49a869b0e30c8a89f2724cca58932fcd7)))))))))
(br 135
(br 109
(br 102
(k 8 22 0x9f0752bc9919e2f2588bb1822244a94255c2985f06a5bcac9470eea785a9962dc2143b8a11643087193e5a99d14609f265790a13045284f96221c254b71332ec58c4d99e1422ed350429361623bb169b84d94f23632c8315d29ea28de84ca76284429491961bc498bb23c19e24c27ca11962bcb52f24d4b287916259832cb50ee53cce97910a23c24cb30ea2c45d8fa1322b4608bb35a15c978b71454cd310cb132284284b117624c2b458873146664b38890fe1f45d8b713247821c7b2bc0ba408451944b84c83d962a286b4ad4c42c451c932622045094f29525)
(br 87
(k 8 24 0x6251902e97e5ac438950f698927264a48b513e4c4e315228c5287d31226ca488513e2d44486054724e4c51953c2323e89727a2c4bb0e30c14645887b22c2ec2ec3b14a2a4a12760b9a624c8851624eca491e13e1dc379652a661c9d88524e2d43d8719124f44e8b133c13e988a2a7a28421d4f1822ecb308f2dc11e9e93107738c284890752743e89899e65851d3129e58c5999d0e624ca483b976153524870529c66784393e22ac0832aca26c50833d4732c28e479530b269c3f8671660ee6585726224c6789b1ec32c5d89897e6048d8b313e4b8b50cb05d8caa796e1c653c6054765d25)
(k 7 26 0x5b92503b97e9893b1f4588e31662745688f0691769284596e2ce4c94a1622685484497626258c8c8872ca5f9265e426226cbca924dd3313b1264ccc105984e97e264458e313623ca5182a7856a7a1821363b8b30b65e4b5a4e16624a5f90a1261f44b93b10a4f45b8a313a2a4b1899a4e23c4c8b12842b4b284f8d22c4479252ae1f42dcbf32c0a49369ba4e5ccad94f15a28c3987d1064642c8b317624c428cb17e494b5)))
(br 89
(br 154
(k 8 29 0x1fc24a53c7923625c6589b0d61ec9f11e13e3e815204308b705b30c5799a1c62048f98215e126669761c6518a7ab224a3045103f8cb1364ec5da9e4a86191612a2dc4b88f13652c5d851116564499b20672844994e24a1863e99e0b211b3042190b0871ac4d8619c61444984a99e1642ea622b230c7d181514929912642bc9888d14f49ca90b28a789f27a2847930c1fc7d1763044a93923e1542893724a28c9d09d87e28445897186274388bb152304268cb14e26c5796a1865f855d3114f2bc33cbb1422626c89d96e2ba468b50d491f15e4ec5da9e13e5099a0775cd3914529ca985642623393b5ccb39652e2615a92725145f98649ca5)
(br 83
(k 4 7 0x5098649c2bcc51762d4548c1)
(br 169
(k 7 20 0x102c7925334a513a14a9391916719a579790c20664588d3422b25a89909fa8a52cad93b052a4e9b85899a5242e25289b99a9299e0de608408c125c464a49860b51862c44b99a27255d5926e29e9d8b7aee9e8294a594f216a28b523626c4b93719a30cbf14508129e364529593344b89d16224a4c88f982454ab8a10cf18a9d8529522fc5949295913b464a58bf30cb7)
(k 8 24 0xaf2624dc9315a2544b8cf16e564528a1102668629161625f8c10cd2966ac5b8bf13a25cbd8af18a3049f0c7a4a2bcbe86f16e22c6799614a11a1f4cd19e14a5f866a7a25d0b0af09d33c858d92962c49909f11a296529451322c53b08b26e4c42949f15a2842849b1962fcd693d19a14a2ce629591c62fe6c84695e1842dd3d17ea78528d784db1e22c5d94b14a5f45691a2fc628d915214ab285295e455255240c390247c4997127c92851236184b299a26c4c89717e3046589e95e5a85f8a5a4a304ac852a9e15e5a83b99e3d88585a93e33d2704e94f4c49e8ac9310c53341e4a510e1b2508c12dc514ac93230642c8d8a10d6c384089e90e71852ca52b24f44e8c111ab38be9592764b85b852ab2938568529b20fe60a3210b08a464a52fc2b265962684c3))))
(br 84
(br 88
(k 4 7 0x19629557116645c13225e4b29694945a937)
(br 101
(k 5 15 0x27c5b8bf14ea491918a5e4928952bc499833221aca5881)
(k 8 32 0xae827c20d0b2fcad88d2a68f9650f622c4b97108b13f25e27e6795928a535310bf2b6a789f0bf1ecaf08b29c2bc9313f304a58a315a28403d2bca285718229cbf12633cbb0930c54fc1c63149188b12e9898114e534998bb2a66796526c27e5f9330b25e4498a31422ec5388f11a304b70a78a54d4398591422dc628ad4dc13653caf16e6c8b50a12ce1cc3e8e31362d46c8af49c11f33d592969d9190ac8bf2624d93502991f28ca38fa5f93f15e11241892a5e0fa4d857ab219e52c8da6625c26d7103da8a6149297125e25d5b15b4ec2fd37014caf2fcbb04398a4594a15e2ec4792529e4bc518de2964cc9307723405333d312ce53c9b8870988af59c9798a13e8a94b2ae1ec33c931367182b2679672bc5d94e0cf2948115a29e08f2bcbb2962b4539b215e53c5189f2f22b446a4e14e38cb513717e5e4a587d1c66089984cca533c6092511a182a58d92dd49)))
(br 79
(br 140
(k 0 0 0x0)
(br 159
(k 8 22 0x6784c53d2a61dc4d83e847d671165645b89d32d4f24a29e5895e4dc358a525e1365f85f90e1b2a58b396a0af32d3b0b58b138c858ad26e23c8f89a92560cdd90b102339232d66acbd89732c5b5330b1284216b196a1364383594a11f1bcc111f1962164d86b2e658c14d252dc09b13c991825f83e8b1a4a5dcb38cf132a58564b726633c439574eccd052ab230432c4784b9c63c92515952c6286b14211e1ad850cd1f438c2853d2965dc4097d13a61c2795916a2dc478ce18a4392f10b29232c25d352fcc3)
(k 8 23 0x1c65156714e339c64f4af13a23c334b553c38d6914624c58c770e354c998aba7616a938cf12e2623341dccf4dc126668792662d4578a133a19aa589514e28cb704f458d672bc9d89d09d0fe6189b0ee5454f12e1429388b0cd1f49984ea96131274a70cd4dccb05194a25cb28532a632c9e9252662d46183499a5f842ccd15e19a478e319e29c5f93218609d4c44a87729c9b8618de0fe2e86184e9963589305d9866686595e264518b514919a60cc294b1862bcb98a32dcb893317e6082d44e92510249ca504c8b542cc384f3345d86695e2d69d8a10bb3642dc5d8de05b9573344ea9e1f45d86527625c9b8bf06a5a49395132c26455ccb13a5cc358930f64ec4b98526e49cc388717e2d4c105b9822948b0cf29d1f)))
(k 7 21 0x17ea9a3e5b87b1262ae9d99a1a4a48970fa29c294bb116274508459b214e6583d93b0cd53cc10a99826b44f4cd19e66cb387d1c6939330690cf16e2ecb88cb12613d2dc6788942c4799a5f4c296a13b53c47d5d11e26c988cb35a2844e8b522a29caf)))))
(br 133
(br 149
(k 6 17 0x29410e4b93e294bf1622ac909a60852fca709f1c6ab8a911f12e5988b13516a9d85f8a728c4c49b2824cc61937)
(br 144
(k 7 20 0x19e202ab94949caea7a2c6ad92f13f266a18a497e3ac524618bb1a61f4ad8bf14a53850c9a8ad3345253b2a4528b31c65648d8ad2e6574c39c64f4439950594d4b18ad1960955b4891426696a19e5d8b68fa34c5f8eb14929d1f0c3ab25344fd4925e2ec6995d2b63ac4fcbf0fa17e9988fa86c2915)
(br 151
(k 5 17 0x14a2fcb38539362845692713b24e29cac96a4dc5888f98217e47ce32a469871986334499a1)
(br 89
(br 143
(k 8 28 0x1451264599a17c4e93b15232c6095716a1f49696f13f27c2dc52a3619e12a284cd09e27c29ec18cb1824ec458ce1025a86094655d2707f3acb882cec3a9e5ec8d88d96a1d63e8a357416d3348b5cc4dcbb15d23c2d4ab13716a46cae8c127a59c258a3176334bf03648749c608ab2ba2ec0bb53c8109e2944988b1824ec5b99a24e334a318746c21c8f03f3ac5fa6a0b527c759270992dc9712718232ca709fafa2d4c19371d628c6089706bd4f21c528a349c46c4997e2d69684096b4f549)
(k 8 26 0x5b97e5245389f0bf294eb0fe1169885f9461029d89baba14a9a89716a0fc498a10498bf25a5b9822ec6c8cb09e8cb10a514609491b22d46ac97149144364a549c9d8b3a025bcae9860c11465143e8a50f22a44789749c428cb23426a214ab93b12a32c4996e25c808514815043e8b5142304cd096a6ea184a8d927618aa987d14e514a18bb12e27c8a96212708b25aa9a6e2fc3b9510b5334b795d2f65c48d8c328a19cad93d2860669169b84da622fcad93d1314ed3f1312965145c4a098528a534b6a7e5bc718388cd5948d89f93b4f422d4353c53cbb13729e29e5d94314f49d570b38a2a9698852a021164b498a6e1525f93d0a5315490c332ccf))
(br 84
(k 8 21 0x11f1764dd3110a4544e94325a52cbf2822d44b9330bf12e50cab89b14309547cbb1c614f4c4c528214926652a6e2925a99e17e5382d41a4d585396e58ca094525a4cc46a92678d915a2ad270b723e4ec4f8ab2665745d87d17e608629351652fc559d62c44c4809311325f9d659c5147313116e93833c6528220c759161d6608a11261312fc588b513e55807a5f96747ca58b110a24c968b52ae71875a8620247d3b12e2b42ba9892d2765c41085fa022ac498a115a2d4608eb2864d8679b29f85886712e2ac4993510229ccb)
(br 79
(k 8 27 0xcd15725447ca10fe1cc4181fcd3264358870cd1f42eccf0cd22c2fc8f14b38c4f4b51562d624c9d8a13040b747ccd10e9385b8668fa6583052726258c53d3b1c632c5593617e26c5b8cb30c53c698bf1867589e8bf1324b4a28e32fe22cb388f96e13a3b8a129616e938cb19e29e6194e1969994f26e6a4c88c8937674b708333c224b10679166288f92616734ccf86728224c62933276ab8419b207913224c5894533e314b72e2bc86993b33a49c6c94126633d3114213d16255c2dccd10a24c5685096a1fd372764d88f29624e67cb194912a1b24d9570ee11f34c428672661dc4d8699312f22145099a4054f04e8972c4cf2962d4a50831161024c89b1121dc988a115a304871d61323ac988b50eb1dc3ac8713616aa486712633e4b97e0629068f9370e626c6c8a11263ac7d0bf25a55ca492730c16a30ceb2ac30c34d1f26e58c588cf13619e9399613625c9d8c32c6364508ad15626e5f8b738d3f)
(k 8 32 0x20c3987b47c47c9b9a665c4994b1c661c3e89bace21ca18bb0aea3e5385392e2745089b14f29650c8a8c11365257311f4b46c8cb1370eb1461cca489747cb511f14e558c886b2ba25cd492d13a364c497d2e26748094914250c3e8c155c14f2945394919626c9697e29e6696b1b252d450528eb34d3b09914e4f4718870e628c558d91962ec5a87d23c1421fd4f0ac96e404be96a524458a330e1cc7587d14a364478ab49c14a3b8a70771965d8b51b267933)))))))
(br 141
(br 109
(br 107
(br 52
(k 7 26 0x484a517e52c3787b4049994116a16e9e8529421524a8970329950ea5b87b14a4cc9d0a916a608558a1574595350b397e5ccab9490894d52b0af28e9285a8c114a4acaea5e13d2dca0a4e13a4d5310b518252c9998724a2ac5092b187294cd1314542944c8b512a2fc5b49724217e5b53f16555c5752f24e12a2ca4483b0a64b4928a58ee9e83b83d95e2fc9d0af17e9889d8a90fe2243992f12e484a491e678a58830de2ae4b92f1564aca7)
(k 8 32 0x12a6790128e5945a8678fa4ac4492f2bc9f9bb25e6bcab89d0e2494af0b316c9084730e2a6a58a48af2fc54cb50b34ac2bc3f8f65285789a15c2a5410a521c2bcab1152b4112494b795e2b4558b30fa4049599a0a51165245a8a954c1f84d0b64ec2bd412dc2bc448cd304294a70b293229c8094229e0b72545292512e54d3b0fe16a2cccf0cf1ec294a114e408464b28b713a2843d94a4d52d05a89917e448448fa154529331494649293109712a8085a8fe1824e8594bf2ac594b707d28440490a5a29c75))
(k 8 29 0x958e31312ce9f9631c64048c93d296534c293316a979470770b555d4f15721c92834862d854bcb1a922ce25d65095aae12ea4b0e1d6968579265f89896e604282262348b12bd27054d311d69f9250a520c6092d0ee6045094731669808e2ec3c8b114623c93a5e2845a95e604b68b316e21c7594e2824bd3b1652de2245cd2f0d61324792b106494cd0404a51626149687d53c4997f12e2ec5a8a795e19a2bc809660b213259a4e14f4ec66ae614f2cc5d8972924549a89d33a1a4448a555c49c2cc9399a23ca99631ac0f62c455d231a6a794e27e53c928a50ee2dc2bca711e2ed310b52320b625caf4bc2dca49352fccf))
(br 89
(br 143
(k 7 18 0x1192dc5dace2a22cab3953376578cf0cf1422a4538b51b2c88eb0a7314234d724c629570fa126678b524e21c4c92b14a3ac5390219a33cb154c468cd176364628408cd33c234870d7464335650cd2bc9689a97724a2d4b293211a758539629e85295d2ce2625794909f9322ec9693d53c758cd1262c4bf04f49935c588a50992bc7b09526a0f615cd714e3ad21)
(k 8 26 0x4fc52cc306288d2ee55ccf334264af2ce17e19e55cb3a9e5288092518a1fca493d3ac4b85794e4ac2dca715211a8a89293a276a98a12ca14e8c95712aa589716a2626084554f0d62ac2e98f16a9592d0cf11a518af0d90cf294cd0af2ca504a487f25a5f85a967404494a0853866a4aa78c30ca2d4b29a14f4d707f04996e494b88b52ce3ac6c8c117e9f9a914a38ca492b0f627e619634d414f26ccf1d629c668a52c427a6196d29e5e42e8b3aa62622948a9852f2a48af2ca14e2caa78678a713a6195322a2948d0a4a2a655410cd2d44fc30cb3941182a48a740452c3e96d2ca27aa79572644f4a985394f59d190a529e58a4e0a513d2d4d730a4d4c096308138c35d2b11a3ad21))
(br 84
(br 107
(k 8 31 0x2d62025f83489d112023aba3e85311e24a59c4b4452761e98a23c3e91f10621cc513a1c44a92f2ba558be8928fe378beae20fe4b8518bf4043648f92d2762a64d91611217ea78952bca516b50426c2ad2f2042ca928af2ce2549906945415c6296a29c5683486c8a4916a590112a2925f82107347c518a72dc2fc29a5baa64ccae8a72ca2d5351350a52dd210928a518a56cab86514e1cd4b0b548454d352322a65f89b0a52bccf029ccf1022944946b28e60c509161144485315a11c378a59064644b84c94647c5587d2564bc8d05ba6a6148c8c5292454c1)
(k 8 29 0x18a2629896d24a2629f965266b38eb053d2f2920deb3880a62494a55f44944c56726c494b12fc5088b12b1d653853aee24a24a2bcbf28e24c539c62ceb18759460a72fcb39471022344985f9c626d3511f0994c45688111a5dc498ab25c1d617e3ad310365044088d162534bba7e29ca38a31165b94b11f0b138c628eb13625c8c88f14a2ad2713f23e3145194b24a9d827e4d4a48692fd1f0c622ca994b2ce284498ab0fa49c5b96a0b55b44995b26252423ca528e0b55249995332a2c44c95b4bc518a70929c626cbe87b28229cbf1274d4cf0cf13f4bc5b9b205fa6252c4593b19ea488f9c623cbb88112623e5b8b51362c45397611f4ed21))
(br 167
(k 7 30 0x1952ba314719810d222c952da4fc47c314af24ab389b05797e35cb394e2744294a644a58a594225eb888116a12a608cd16936452d5129a50414a5f845906544c88d328252c5194d1b23344096225e2febe96b1a65b49294d16a54d490c292a468c3)
(br 144
(k 8 27 0x33414e6796a2744d4a51421f45b48313b5242252f08956c558d315a6145cd950e25a97d29a61c968a666cb394b29a4bcc092d6142d4af13d2ac5cd492f21f4999410bb95347c5e53d3124bca091215e504998ee1534f53515a6b84ec29d3d26a6b93604a88b4f4cd0821f45294925e404569852ec224589352025f84d4a493b2d4b387d11a2ec538b70b12bc568a130a718528408d73352b05f8a715ea38d325e5dca693b11a24c508b71024fca09d60ee14733d3d15a2dc958af17e4fcc3)
(k 8 26 0x62a3e4cc3b96705a89d15a2647588d1826b9314fc3786b10626c5386b92e52c4985a9c61d658875afe0a557419a2629aa7a58cad97d25a27a9d98747c588a5a5e27a0d34d4678d71d6404d4aba4bcc29712da2d6bb8b14fc1026b8bf1762dc6788fac64eca5866a5e4048c96a0bbaae9592f162538a593d49c16b29c528cd1165751f0b549c5f52f16d4fc5b51552417e95a665e46544bcc5504c49493ac3ad530af5dc4aca72022ec588bba5e2dc678c2a4e2d6b18c0a7a256998b5a964b42926ba8219a7193b2f246491a8e4a8c3))))))
(br 144
(br 154
(k 5 15 0x9d8eb32e5b86b99e2247189b0d750c3e8bf1014cc9e847d59336234a98a12d25345293349c618cd)
(br 90
(k 8 28 0x1ae47c658bb0ad30c1c4bf17d50c4d86b83d99e2fc6d8952242048a9c60bf13e52a724ac33c6928215e58c6791f5742fa574812464cca18cf25e4ac4d8bf15e224cd0cf17415d1ec5793f0811d447c9f1694bd0117d2245486b8fa14ac295b2821a5b50cd4dc3353d0a524e4fd6d17658c3d87119e32cc294747c5f89b15e2ba3a97d2664bc61861a564541966b92b25e36c5d8c3284548b68d252ca0b2a16e2026588f99e2024a9a90cb26cae95b13e2ae9b9851954f4348a91b61026192b17e5894d)
(k 8 36 0x13612730c8fae66c429c75ac652ca9897a7617e329670eb56c4293f0d72fca9896afe5298114222cb89632da0a52fd3f0b74ec4bcb113a34c5d8cd14e2b4a1852a4e59c65a6617e61461953296e288f9856d45a59540413b47c3e8cd2b6a38c329655c5292f574918654eb09d98651ca49671522c4b68eb1161ae5f8b34549c94d27e9586048d0ea28c5d8b717e2c46691f32a7185746b93f2b25e59513a2b43e8cd24e34a52a6e2ba9e830a8f865a7a36c9b94d49c5d8a699533430a8099526eac89997e23eae92b12b14a9d87d186b5941)))
(br 140
(br 97
(k 6 23 0x81294b5a961d4348bb53c579850d667ccc9712ba15e97897946146998599621029e97f12725e25656497a9e56c538b71764cd67042a9232c968af0962dc5894319e5f81b2274cf49c5b93325e9d947)
(br 109
(br 147
(k 7 17 0x2d628c4a8a48d26b96a12a6083b8c115332c969025ec598bd96215e718cb2d4518af12e2144a97b1662c4a709513635c429321ae9785793b12a3e82d8c13ac16a29c7195e438a487729453cc39492964dc9d85396e20c1aeb58b125c254a30b61625943e91514abc8b30af16265858a660cb1375248b2f650c164af16615ebc857ad24f45b45529a1664a85790e29e5245b2d4cf)
(k 8 31 0x52414933c691122ac598a30ea3043b87b2ce454a289935c568b886926e25c2a8670f6544d72862b45192d5246986ba8a2ec59892ace528594bf21435d8916216d25a99a8e5cc33c4789f1d6624b18b317616a60a7617e4986990e4c42fc7595e15d2fc968bca9e4cc4dcb5182276b3857ac606f2bc33cb522a28c4085945a94f1123a8a925a1f4c10cf494d714912a34c3f881156224418a310a4544b94b1264cd470bf2c62d4b78a30ee2ec8a89726652c4994e14f22a57a62978b682a69b85a9025bcb89ae51ca288f1562fd3314b4ec588872f66582bc538cb0ee22c9893733c5743b9a626e9996314f52c3d8eb18221523))
(br 149
(k 8 29 0x25c0d3314af30a25c3ea5e3acab89d47c42867d7d2a45748a82955d2da162a2a3e5794d15614aa4951029cd347c63ceb29267c4b93e24cbf0af5ac5752514538c495ad0a51c65a85290222c2bcb31450a8843a8a2d45697ea796b136534929151164ec6cb2228a658538a79432fccb97314f3044e94d2a6454a8b061d6a5852a6e4cc47c9985297e4ec9789708b2bc5689918225e498b51a60532945486084594a2e8ab15a2bc4c86296a1e40d23796918a3045a9251321745197e47c0b555ca56449f15714e4dc22d4b3065988f8a5a9e4689b9713662d45bc9332cd70514abb3e274438c12546b85494f4bcc194b1024cc53c8f9162d49b8a79964ed47)
(br 145
(k 0 0 0x0)
(br 157
(k 5 16 0x1331ae4c44e96910e4b54f2a4a393d1624dc9788f92f1824cc658b115e264ca96b49c69957)
(k 8 29 0x8b27c3141e4999ae2f68f85a9466786ba5e25c4bcab0f656c29ceb0d73045684cc3c9ae6588f91a11f49ce316311a5d86b8eb2fc5942da9b89baba63c60d630d759d330999ae5a8694d724eab89991a14aa385da3e53449c872dc1aeab8ac8eb4dc564cf12a234a59152ce51ca79455ac1f422c418cb16e35d4f2d60fa938ae97e23eb288f95d2d6a291528624e5395e0a358c579454940cb53d1f2e60cf08b18a578b59ae2acc18851b232d2754cad8658ad8f65349b8ab5bc2acadaae2a22bcb512714a538c18a708147c5788d1627587582bccf49d430cf15335c564af5742b45a92735a534b29534f42bc56d531ae2ac7597e0eb5645393d08d162b38b52ec11a2054910a2c46589952c2a2a496327a2ca96ae2494b30ce4bc5392d10e15c8a89f15624c4b8ad166304658bf1a66b89527a5145787511a2c44c8b702f659a5aac9670d21666c97910a2d65792f26615e538b127a32d270d94c49b))))))
(br 138
(br 145
(k 5 19 0x38ca78b39662dd3f2f649cab8c126634c53c9529629c5d8a32b63ac95935)
(br 89
(k 6 22 0x718b72e66797b2b623c1bd6315627ccd8579495642b229d2750c524265594fd310fe2ae7586c8514a4a629389313156453cb70cf2654b17614f2d62ec4b8a72ba66cc49414c4a308136c28d250994ec588bf)
(br 149
(k 7 25 0x494558a797e2d440a5e2ee52c65475a5e9d92f1b2524ab8eb12e1f4998af0f22549f0ea1845686094613e5f89d8a117e4bcb513324a29c4ecb536c4bc3e88b234d706095e2845a9812962046c88b13e4c8c794f05a825caf2fd8f2ba5cc9d881182978a130226c6c962092a7e53c5a9ae1ae5783a9b61b6b68c9a763aca98b132c50c9795736651c9f89792e29cb58991622fcc3)
(k 8 30 0x2dc2d6939ae116678b516210e2aca096b1264bc35d8d4cd4b10e515491c62ac3e8cf1492bc266a494128a5a4b680a19ebd8acaa612e9d8c50ad26c35d5d25e26432c594c4204a314b0cf1ae978cb4942bcb1176548265312fc2c62fd313ac5042dc09b27c7511e568930fa0ea5793b15215e6786587b13e4ece3060a4e4ca625ccad8d317e2ec16316955c4e94724e34cc889f1769885f94e5796510235c99a5e13b2bcb517b24e758b1028a5497e65ccf9a91a62745695b04c95e988e3316978718a933c2bd3b1ae21c1f4b513f2dc33d491966052536c15d2b4578cb2fe5cd311275ac2ae525592dcc309f16e29e578a30a493e364c48ab2ba34cb2ace24c49c53c9f2ca54c618eb55c2bca12de196284c49512e2574ab96530a5cd3f28e36c38c558eb1ae1b62c9522ec5f93b16a56d35))))
(br 89
(k 6 17 0x60ab2132bb95317628ca48aea5615eb388104fa6a5387b1672343acb10a726a1ae3ba4e0a60b1314a28c126e2845cc62916594378bf574cd0992b413e12b3345320415e4c97e2b4b5)
(br 102
(k 6 22 0x22c33c678a515a4f94915634ca38559ae2248b12a14a2245686f12a514af26e2dc5f84586f1dd3f31a1a6be96d33c6b8a11261d4518cb1762b45b8af31a294a497d2ca4bc448bf2d430963)
(k 8 25 0x2a44396a1625494a6795713a1fc568c10b729cad87b15612e6595d04fc658fa2649f04b92327c8b28e50cad8ab2c60de254ad8ab10e58c6796e0328ee294628cb2d614a41a7e5485296a29caf09514a518578952ec14e9a9a62ce15e4c5353521d4ac86d13e2d4bf057a9e1a43e8c12c628a9a89a93b2d6565871a66b427634d874fc2dc5fa5a2faaea920a714534c9c94326a5b43794911a1a6a787b27632c5a87d13e5788111628d2b0af062a5627d830ee25c55812a959912cabe8c193e5e42ca9aad61842a4b52fc12b51cb133e658bb03a946a484fda91a9304458cb18a162579772faac82c55911a2645190275825c1dc4f9321325785d15659427ca54d4678cb18a2843acb19270c228c27cc12922844496a16a314254b720416e9a8d22ba3c8b5af213e5383291a17e22cae88108a4b4ab9910d22bc9f93b2a4d712d0ab9310c295e5395b2a65f8814ad2f)))))))))),
(br 117
(br 87
(br 81
(k 4 11 0x449ae4848d8c14ac649151de30c378ab)
(br 96
(k 6 18 0x4d48b82796227c2ca648d746446d450ab2365a8278721e45090d09b04489e8b86ba3627c3c8a128a3488d91922e928588b51441424d44aaba8087f176236395210b11424848d9170c62cc3f9331162545d)
(k 8 31 0x53d4717e4fc53cab99245431d7f3161a6b985f96614126a5f55d14a2fe202b989e62ca18b514e2cc4a89d35c5fa924649293d0e24c44a8a129e62c478b516234ca185718624c538809664b814c2b93d13a6484e9262844a8a090a50c318b32be0f6338d310e1fc8a87714e77a363944f9391764349b861d5317355c3387f18721c324c712f2dc32433a8e13a2dc34c8912c2dc5752f2ec13226c5313e254318971664944e8930966b93915d16131c778bb14730c64864a4a186998999ae8a85056522a5244a85896a2c24e8a14dc54c8aa4213a9f846d4f2824cc9ba020c90e21a5192ae31c4d852a662d44c9252622c44e9ca0bf18ca386baa624cab8b31422d4a185a98e0772dcd3186868379254f52b1812ae5645a8d329e11e1a4458c34f42ae959363bc9084c94e14e258a08ee1625b8b314131c282958210ce5943b8b516e2c46493a192274a10892421441587127a24c538b318e6b8ac87745517)))
(br 150
(br 131
(k 8 22 0x404ca94717e17eb284298a1fc4ec8f0e6464274ef1ae4e425cd298109335c2d5390612725889c8c13142c4c945c45c705394fc15f404a1a3658c9787313e35c9f8a1a92a28a39011829a8a789516a362589760fa2fcb52c42fd512921a4b0834b0a5646553534a2142fc5d0a78a72ed650a113a1fc3485512e2ac698b728e2548106931c51c309322c6254a39820ea6ba1a18a1012156d13e1a4ca8b71825445093548429ead89925e33630a9c935132618b0b1a5044e49f0a0a729d91b0c32763143a935192b594515b35d27)
(k 8 27 0x3bcc0a8e2ec26418a7290228457cd0a8e166a0a4e2c29c9630a985d46c3a93b282594af8e51de27c9a90d35c1ae5fa661ae2dc27d274bc2143b8ef16626c4f8a132430d39286a796128a5b46493d25e4649a88693e2ecb18a1a8e0a74355b14223c999732c4434305792da684b08d32e658ca39332ca54450a6e1629f82e9952966945b8c127e4dc6b8751763949aa420c53bc5a92609e98a2d4508c132a3a941042b021c45a94105505f4dc25c8f2c4254b09211563b862895304e508cab64dd3f073266266a589335c23c31cd74bc35c394504c72e625c35c8f1a65390609335cb3030ce51811ca699912c249cb118e1e44294114235c91a7227a2ac4d87724221ca484b932274608d7142648498a5b124bcb08b328235c9c860aca4d4ef45c35c314314c753c459413262ec9c94b2661aea194d2ca5849d93513e56c5b90d26e4fd01))
(br 157
(br 131
(k 8 27 0xab16a16a4f90109f2c4454550f25b4528a11161864796b12b274608a709d2d62ec5aa920c357d610833bc5fcc3a7e32aa082c51527230463d512bea184d55f4f4a7831c574ab57c5a8a30ee15c5393f1ae14ea79430c329e13cb194332a1dd4727a08677a362be49c978c94dc28c5293522a06924c4c96a116588ab0a72dc3c85b9ae2ae4e8c783e8c329e2845644327cbb0bb3bc51c47a6e1021a45756526a6089c8d749d0d1631921922a2588810925d8790c2724638c136e46cd28294bb22a2058105d8ee4bcc184d28657cacaf615f46c8511b35c9e88697b49c30caf941514594bda9e0a52ecef1634fd19)
(k 8 30 0x595372be22c608c32d65041dc8a8a749c5285396218677895a9e232478bea7e03c9ca9395729e58ca39710e234c4792b1192826390a2564dc27d271413bc49cc312b5744784093f53c4c54716c49c478b593e4c45893a1ae29e35cc724c1ae9594f494508af9890b548c454c304ea4e31ca72c6594a98a312b2dcb99415bc5d9591625745392714a22c5594929654cb194712757d370c156c2a2294459473462c4a995d4dc77939296a789b966256698a788718e20c558a70b714e31c9f35c35c3792623d0d06994a49c34cef22a24e728c126a315210869de35d330594aea565a95b1262046093329e232599412964dc27cef0b52944782ecb716a5888aa4a2ac2dcd31712624e83090a4e4908a14bc0ee5189d10a156638a13241bc6093f0c31066392f2c657c478931621ae77a36246484a38a51625744788510624c6988b14e2ac598c51925ac4c8c326627c9f92f0b346d01))
(br 164
(br 52
(br 144
(k 7 24 0x5b87d266c694a50cad96b2fa20c498ab34a13a5d8a122e1ca2ecc313d58cd699d0af8791ca6185097607a3e8bf05a2babe8428ca6b5850529ca69849c779071ae45d3d2822ac5d82d0ba5846987d33a6b5d10e531c8a8c1)
(br 133
(k 8 31 0xcb96e13e15d4fc833262fa8d8bb26a454a1a0e4cca58a1ae61761a65b93322a9b84d4b291520e9baa617f14e4f88332662cd78b712e52c5f89b18a5044e95b26e4cd270b50310751848093a6641d4c086b0aa608a9a4e18240853a36202284990b1a4a5753111b11625c5d8a54d452c950b7454d7302a99591321e4c591b2ba22c4d8852b63145a8c115949c4395f2c618c4189312e34c9f86b93e514978c32867282dc7513a16eac93513224c4289514a25c538d318631517)
(k 8 25 0x11b0c7604a58b74ac6b89503098e6084cd812741a64e9332dc304350b714f35c4b1813146153d181282a3a2e2ca9f89a8bea569b862a5e21a30a3158149c0776f47d24e5f4ab94f12a5750708108116a8bab20c61d49787310624c869072361426984598624a5f8b5032144a5095a36a2849d0d27c114629611061d4288c31322d51517d26e18a2dd2b4c4055a824e84996a3051b18a728939432e224cb595329658c999312e653ca08e524a24a9597628a37a13aa298e504989590bf29430d2f039a366b93318252c4f8bb16e4dd01)))
(br 59
(br 100
(k 6 16 0x1212950b0f22cc728c51164942ac59a2e1768a86194625e6385285113222cab9471de4ac4297e082ac8c1075182284ab94718e22c485074042fc9388514261cbf8c71de4ad45)
(br 90
(k 6 15 0x35c6393218e8d90d22e4544389706b91b2646097e29c5d842c9927c2740b51b0e61e44f8a509243429455284285610988c2604428a71763942a87d09230541)
(br 76
(k 7 24 0x18a408850b21d49b9410826c42a646c9d6044588daa21a6b18528a2404868978950fe26cc894106228ca897118645c4dcb342c9385187f156505070bf27c314978d33942fc6289b9566387787926e2cc4f8b71a65083a89b16e30c610395412e623d0b12a1748685111b4044f8a320e45c408730bf0e6558a112631cd7)
(k 8 28 0x14f21a18230d1714e4042ed1512b2cc8582950b085aae5d94720e22c558c1133182574459471568b8ef35c09660a3610293840885a2e9782ad1b22a6396d0c475101594938c72a2484ae8821011d46126a13a185451ca14a2282044134c2484d0ca1762e8b6982052b02304815642949508123698afa10b25e5d89514a3948aa6e10b2c64544788b9de2c68d84798e2168088b9824098a1822165d93718e404404c50a51948385290a164908490ba22c4944294249c5956d262395410a31de51c8b93724e2cc2948b10a34c638bb11b14a2143c8ef3149a8529ca454988a20a894a208c5116604ac9452624542e885202184bf))))
(br 152
(k 3 2 0x23651c2cd0b)
(br 172
(k 6 21 0x49a662188b13230c5a97b18a50d0b0a2a0e4cc5aa5e1249f8c728e2dc5f8c08c145c41d0d020b024cc629de14a938c08c122a14561)
(br 147
(k 6 13 0x12130d0b2643a8bb2848a93518a14a284c904e94213e618509764dc105151923148110b394395410a128a268c1)
(br 73
(k 8 19 0xbb1321161868094a18aa085289960492862aa21de13283a8a0bb2748107d18e0fa1e4c90be1ac4d8a710424222c9d05a29480a7a10a326a98a30a51d49283caa245c2747d0d72545153d2822a8e50bb23621a779170f213a5988b12a174538c213e1326396a52c5d87d2c68593710e394809471462e653d1b2564848683ea2e2d44f98216a14a929372562565d9011ae3244088d9012961828b8bb11b41c5290d2bab285d92a06ba163bc4a8ea54c8398526e204648a560420452965514a1)
(br 96
(k 5 23 0x2ac7516e2ec638b52748384e90e1743c81d2424348085113622c4789f0aa6144a945)
(k 8 28 0x17d1322045d828992528c70791f41f46116a2542ec58d0b2663bc779762d4c39532c6a786ba2e62c9e93f2361ae4b88b0a534c2544098e1ae51c10cbb25e3bc8d8529662083a8bb25e1ae2ed0b15441cc90c926c9585b861176544838839451f4a08490aa45c9090d274a103c8311a628a8d8c709217690897b164f44d859a565084293a1ca574bf21a8091505fa8a628b99633365846195f27e1668b91b0aea365849098e50c5f885992236778a3a1a28a17e528bb2e22545aa0e10b53d511652a29b84c98a2428a87785d9ae31c51d1717141c105150c232462902142a0ada17605ba166b89f2564042950715622c4a94214a5981285a20ea2854cc746c1de5091711627c3e91b0fe31c9590108a1944a9862a65f8a28a532420464a2a10b2949589d22a164b518a3958104101887d1d49590129a0a3214958d71662dc3aaca0b45a9423142a82ac7d3244d))))))))
(br 171
(br 59
(k 8 31 0x6985b98a2ac509511821866488b9661caa08a591e4045f8b994135c34d6318e2e630d4711b49c50453a620bf2826b89318e4bc9394754c52d3314f48c5d89f26e13a0c53bc9790245c458d713e081314a988b4941a4b51591c4604c712f18e4c8459862621e49b9611125f84591b1444c44bcd7184604c927225616a1b525262585514542664ea6e5b91528a4d4a584f27a16e5288704c96e5a9631364bc498379661761bc62a4a21424c9710625e4f8c494e1ca35d2718634c6484f54f25e58441a2e8584c9010bf0ab304b596e2cc53d0b12620c4d89593335c2fd4b0bf4e41a497059976538609a62b249cc70a7a4658c698931062cc9989b2c252cc5a821025046093e17e49d470c114a31c598bb23c1a5171393bd0d04fa5651c8d90b366176478609de2ac39845aa61269b85d90b13546c619470ef4ac51c9f5cc404b194734d07)
(br 152
(k 2 1 0x6391b)
(br 73
(k 7 21 0x9ea169790d099a5e1bc638531368b84ad1746c2de9590e1764782051716258c9991b29c31c9a8a516a4bc6488f22a314558b11a629d3708f21a4542b88b09e46d534344e94114a15c438851a6264628c316213c458a723625d0108b27c35d470b18c322e478b511731c26a4790625c5385da0229ea289b88f4e45bc9ba5635c4f8bea8e838324ab2364ac4d8c313a2a25d88b94e51c4f85da1a35cef)
(br 38
(k 6 22 0x3e88329c3488916e4e45992b1ae24a6083a86a08b434698c31ae1744c81d2d42d49d2842150107d324204b1081202514c509f3945c41d46a46d0b2434b1881654648e518a2a8b090116a2fd590c52c28a935)
(br 96
(k 5 15 0x2dc8681d0722ac2896d0fa0d2d69652025341885d1710fa3a895)
(br 80
(k 7 21 0x24e11b30c4a89b10e2aca399541c778a393d16227444a2e25620cb50ef14f30c6492b2664dd2512b2b63bc9294726e4052f13e11b0845a86935c31d23092ae26b88f27e574b713e2c49388511650c4190714327a2ccb99610824944297f27e49c5a9863242951710758d0b1712e652cd59472b6224b09370c24f4bd9232a64ac9395d2ec14e594808bb31c4e899156204588b724a294599531a63bd0d)
(k 8 25 0x6992b077902394c318a9392f11e4f430d0718e394bb117644028838aa0812a6c08c31661544592a14a3e84e8320a529c628f218a9c82ad712c2648b08bb184314bf0ab12a27c1c96514e114c890b1632949385d2d44485993221630c9c8a525620c1c4bb25e1bc42c539663024c84e87125e2ecc70c52fc448821872ec8a88b2162244c8c9144434b88c720e4bc2748922e2ba4349910d2d4184c916642c1021a41894e618be9651ca4953904c881604a393f11e2745f99511220c648710ef2acae93725e48c5a8510339168398a24e1ca85976a085990713664c9b8bb13e27497869a1643501)))))))
(br 152
(k 2 1 0x8a8c7)
(br 178
(br 96
(k 6 25 0x3b8931f49283d0220e4b68290f21844483e8ab2040c89294b2da1757116e508bf16621c4d8610f2224a288208ac284098a1945a844a6a0fa7285990722eac872a1a13a2844f8bb28635c998bf16e3bc9f8d208a27cb1)
(br 73
(k 7 17 0x9b89931c59a5626c4acef18718e394bb11e2362cc959920ef18458aa21926b85893e26e3946b94e08231d0d05d9ae859010c311b1e4408c70852ac2f8bb0ea584a88529621765a85aa2a22e9c8a885a9622042725a88b102ae94521a29c6141c42c1d51720e0f28d98507d2dab88a52725741f44e96a514a1)
(br 154
(k 0 0 0x0)
(br 88
(k 5 15 0xb716a12c4e88b28a46c47937091a6e5d85d92e29c9c89f10740441cc9)
(br 90
(k 4 11 0x46cae8990c40c8d48d25b44f4450b258472959)
(br 100
(k 5 18 0x2acbf46c9b8a513e085295071de5441084114510a1895924a35c7291903a94240915)
(br 48
(k 5 16 0x6921a838c7282644698b32da6141a9452849c8d7202584408b7)
(br 78
(k 6 29 0x3a96e3bc8393f23645c248790a12145984091b09a6b9610b2504448991a62fc204c50ca27c1f4e50538822fc4516156420545032117204a50e51072ec958a517e35c5b8771a41a515)
(k 8 25 0x4f8af9768091b106434958ef0c4c8820ea29152964cc81236b885d83111e2c89598e2169f8b8a5e2cc604bf0c71e41647d22e09f30c9993712e29427cd309ea0e858b309f2dc9581e48121a12e528ab2ba2dd0110d11e48c999450d2574428812eca104f9a622c8d8ab18e14a8084a0fa264978d70d21e40f4a508b2048a8650b21145f8c52240628ba7218a26429517394236838320e50b22043e8a30ee0b44cb021148688387788127e28c3f9864bc6b8bf1162dc6294a0840c72648390a10a528ef16618a5f8d716e085294779192461949c8c52ec3110b20e5b43e81925e2cc618d716e0948d8994040fa52aa2a083c8430ce46c9f9170ea1064acd30a14e4458bf0bb31c4acc508139446c204a728221c4f8b31862dc8688940449)))))))))
(br 151
(k 0 0 0x0)
(br 185
(k 8 25 0xa753c45cef2b61ac4784088f3944949b0ef20c132538ea304808bb2a23257d15f544c29350fe29c4188ba7230cc98b18b58fea386196b45428c8b28a2ba8da0e0c93bc8d88b16a4e4728bb29626c92aa610611e5d90110716a8d9531368588b9374cc22e649661762fa4dc9e99320e26445a1629cd70a7a0e54cb68ef28a4f48c88b24a31c9f15319551c3794b15d5bc998c097f45c41d450d74dc514629150c334c4e917236778b8a4a22eb185a98e95880846c408991922954f35c6389f24a4e49093f10a24a6146489b28646c9088314a5144fa4627e958649de16a4ccc2a8e1863bc14e3f94f1de1ec8d9a60a730cc70c32826088d93f2d442c528c71924e4d745c45c5054f2862743052b28e16a9f87510d54434a698bb48416a5285a0caac6ae9512724fc550bf8b58ee5295314610a3e8a9b02302a18a3b2a2a285b0a2fa8d8a387f2864dc9f8ef0a5154378350ea50441080a36a2a0e508bf)
(k 8 30 0x18e35c4f9412e24e485886aa221a1290120e46c9e81d30a5144595d07d2641d48689a0d70a41287527a348ca89d0fe1c4ae87d11635c654c71120f426831166104168bb124494c1057d2b24e29a3a858ada86886ae251c5b44194707d3041889d45c1d4d7132074b517104a92353c8594b2864dc8b90d36a4e41a5412a2be96127a28a5849e925654b684c8fa1334949cb5a12ac28da1172545151b06d4948682d07d1d4608411741d44f88f13a3bc264b316a429211892822c45983a98627c5d84aa1a42c45d251a64841688b204514c9061841a2e698a3a362d44590b1de27c9383a9924046b82190724649c4297624ca5))))))))))
(br 107
(br 119
(br 96
(k 7 30 0x9d05b176928a79463b8653024544a95743c1ed271494bc28c972820b72749b2861760a310e4e93512a4ec7711e5051b10f4b44cca0834902568568a215a6185193e1021a47f0ba25a5980b3274448ea2dd4f1161b49999530a0e42e85525e254a08c313e144939452ba4d4a102d93a6488a96d4842051907522a2ca9688945c11226ca18971a43c91516618c5189515a27caf)
(br 97
(k 3 2 0x12f2ec2ed15)
(br 93
(k 8 26 0x53c9992d27a6142556117d24a12ab09513128785c54f13b1a49288153c2fa1e6a41a561181614a11511541d48d9651744953107749c594308ca13a4482284921ea288d8538ea5682cc30902978254a15041546f48124e4b457a1a12a1d4510754d45949598925e494ae8a70ba1d44489515e1c498a2a133455210694640e2a89311712624e8a113322c43ca8b12102a09210d394f1162b8a32661461f83e88b2242242715333c0624eaca8d88d849a66978c38a12662cc5794e0924bc3d95d10f49453941434a5)
(k 8 30 0x3888108a1d49a8ab0a994a6b4459355b44083526a0f4ac94514e295652dc9891911750454c8c88b4949085b9531321c49695126a254559414344f84599e21a9784ccaf49c11e4cc9a93d1161ac8b9252bc5384312a8d8528fe06128252d1b50c15a2bc9d25c1b4630569652824d4928a523250c4f8a72424bcc922e498830810ea33c8d96607b2749a92d24a4343f84512629c4f8ab2422b49391b28c2dc878a71565449f9272361c4228510ba1fc458970d22bd15))))
(br 131
(br 52
(br 90
(k 7 18 0x14222c9d93950c879272c62fc22cb715f26a5044a93b1425d854c5da86485491431821985d8532ba49d0b1571fc0c2484bb2ae1761c53b0c72844f893a162fc608ab92d2869a9062e650c879192fa574979a926a1443893932a1829da2a2a62ec4b8ab12108931cab93f182b991b15b2922ecbf153236938a49952cac19191cc4bc968c10f221c4595718e2762f89f1432564ec97a2a1bc5f91b1214fcc3)
(k 8 27 0xa794324e2829d91610c3384a93a1cc9c8498a15945f93f0f226c3789f07d13a1144d94117e2042a98213a8a85d8439162743996e14f304ad0ad13516e11443881095274569761bc4d85d9562366785ba2a2fc6111526a46c5284f0e614a458afaae1425b8b295725c378bf13627c9387927e61858c4e965242ca98509515f4d49394215a8a8bf31c18e304a145c16518558ca52ae4d48797630abe86127e1e43a86f22e1424d4c111718e26c5590f4542dc5f8bb30255c9388ba42404508be92a1bc9d0ab50549050b2a5246093515a4842554113f45d2d09393a2b499))
(br 59
(k 8 28 0x2d0730bb0652942f89f28c318930c11443f8791f414627ca7ac642c9391b30c2955725a18645a4e5da164ec5290f2360b49e92d2fa594369350fe3043088b2841425d8ba13a54cab05290f2ec4e8891825686f22e21624c9908114213a43cbb1161ec3788d9561ac3f96522a4d45698e0e22842ed3b0422a6288430c21cc968c318e304b501f45743c4796304249c4b8330b71ec54d2f13e1ac4587f0a34ac25e5da161163783e8c612f53c569261562b4498b526424d1512f2761bc2390d13e4d49e94f12131cab9471161769395308f46c49c8da3221a9698645c7509d236114379170da1c42885d0f254c3f88b21e1765299e22a0822656524e2943e90113a33c3f94121645cc9)
(br 90
(k 6 17 0x908ea1843f8c32a65042885d03f96e1eca08c311627c4a85d28427942146528450a221e458bf15a2dc4a8509121cc558872ec1f5150a50ae21caf86f13e46c4a83aa4e85899)
(br 76
(k 5 13 0xc717e5749a89507a1b43c8a509e49c2745f95a18e618b7)
(br 150
(k 6 15 0xc2254a191b0a21742082eca1236594459174d43c82095a1651d4ac85a0c494249c4aa6a2a850b0a194a0945)
(br 139
(k 3 4 0x2863e89526a508a5)
(br 164
(k 7 14 0x75126254529450931425d8458ba1164ea7630c294a10932546783c88a32430c6f0933048103a9261264089526a3085089d1164fc939352b25157905094a13437915242304308c9574294204930a50a51563049a88e1744f9421062849d0f2186648294a105bb0a4ec811731843c85512f0baa28609924d44da9e3e941)
(k 8 23 0x418478a88fa27a8d85313a13a3090f284184ad2ec3c83e83e9426083049a94237a9e93abe23c4b90f0de26c5593f13e1143a8b7182458092408c12845589b07d2943f8ba1822684e99e2fc32a594a13243044a8a5186a982b8408752845045f2be1fc5289f21e33c19e30d3b21e53caf9632a62acad87f22ca30c125e20c188950aa1e44589f30c810ba26a50860a1e26c1c4a503a94515a54d4f2745586197e33c28c528bf1564d43f90f13a648878de0c15144e85114222c2e9510a32949c9215049314f07d304558559421426484f8ab0f6378bf08b14256828c9311b2ec809862761424a893082a08a08c1174c7))))))))
(br 133
(br 101
(br 100
(k 5 24 0x9726646d4f2c626c3d85f21e504be88f3025b42288113e6085d2b21942cc9a8650f2224a2aca454538a5)
(br 57
(k 7 27 0x16a0f21024e9331a40b5452a260c598892dd0f0b71365443e8891fca099b0892a60dc358712629b89390617c1a48f1211bc8d8870751024b8950b3053204b185f11e49cc105b8c126c5988f10646c7288714412e3785aa1e1fc478ba2664983049506f2842f91711e2dcc3)
(k 8 26 0x8ba1e1fc4789f2d653c4b87d2a61a42d96303e8972745383390212e4985f0de23c4da660fe21e1fc9b23621c2949712a5a84b87d1021d44dade6044b8cf35e544ab9432824dc478a70de54d3307b26613a5b8872d42dd632362784b87f21e1c42e8812c2404a98932240f65a85b0d20832d43d93513621c9b96e17c3789f11e1265395d236294a29420e525c5b9270d6254538930be27c4088f22e6184e83f926254448691362843d8870b632610293afa2662885993317455d8f03a8a116a20cc30f663c43ade0feb1859825493afa1ac4198f25cb9a3645c1bd3712717c1d40deb79592049388322e1423d96311226c5aa1e0d24785092727cc1)))
(br 100
(k 6 26 0x8a9410ca5644f9270309652b43a8411024547722e1f45156f2854f0da9a88b3526044e88f08a5b41d5150755642e8790ad2241168797e14226830c972cc2b48113527c585270ca608508bf32a265250278ee528a7)
(br 73
(k 8 25 0xce1bc4f4a09332742047d11607e389212a20ea29e92935242514a10a108b1a4890811352b42f87f39421c4352f0ae43c4e94a1164043e88312a504b79630a226a1d4a112519c908c09ca13a52852aa24354906111614c9a8570de61c4b9452422e6154a51742842663a8a64342e8e512a1bc569665d87910f13a23ca785b16c751bc23c5124a1c44189505f32a619761e42ec7f05f22c2042f8ad0d24b8a7a1a1f425c3791217623c075655351a349430c8f53cd496d12a03ca29420e62e2a793512a2049589aa7a0ea654929355942cd0d1cae48ab8a7a6a0ea999a92960eaac9850bb45429e4096615945581089254988e55841429a88126c30c4093e0814cc3e88b12e27c55c9994245c5d30406125c4f83a9161fca293a13a2ca294308e22cc304ad21a5d8568a217422c892fc10d274879352922b43d86726e4b8310da64cae96302093a458812ae23c508730fe4c8a7)
(br 96
(k 8 28 0x13cb70860ea929350fe2d4938832dc4394316d25c9985d89713520c1383124a144c307310e1ec4b8c616a495812843284b8bb2242dcb996d30a43c4e98f3023682ec4e8d214c2886b26220c3288916e45821c9d2fc20c5851b2662ec4e9661862843d89703d92e318b31ca1b44595a15a4d4450b7204106142458d215a2743592e2242288127c0731d4418610b50fa4b88b07b2eca09426a4c09332622045d06184e95349c284409163484b9122928086b0690d611444a661424045105a86107d4948a9273024c42a85135a2cca6a921150f0815842845d26c4a945)
(br 80
(k 8 22 0x1a49e8c313c254a512e5bd4f08f2a252c5a92555c53c1255161c378b6a1e2a2a283da6e28a4cc5395721e4f42547511e2248096f274bb13e0bb1243d89d49c2746189aac6568790551742665a81a5852ecb289a9171d45b45288b8ea14a288795241cc5d8ba0b526aa493730e938524b5256ab80ec5514a062298831861741b4791f4a28cc9812ae4f49391721e1e44f9210a24089a8a5404b709526416a55c9284945a8e6a78b98c60de998a09865d86187b2b453c3fa4e0bb28223c3da9297825c9ea9e5391704494a174b28754044f4c785f10645cbfa8607b31e1bc3092f2ec3c89d135484288952cc4389946c01e49450ca691b2ca4d4a28571ec2e69987b2c620c58d432ae1dca50811cc619762744945a8de06930c8f15a45c4d88713e2648b)
(br 59
(br 171
(k 7 25 0x7314a1ac6f0aa2549291514a52c358670e61323290f0b621eb193a1764384e9061163884e88126c4cc204bb10e5989f0b30ea4b85d85d92b0ce264a886b294c304e8472969989913625c6186113e3f854c3f8832665b8c31123c852c5f5494842255115a254504991661c49295912e27c242a495130c58c99a560ce29e63cae8b32a62dd414f4b5)
(k 8 33 0x762dc7f0f64c8871661249083593627c1fc53c3f8938991cd010d25942047d0aa4944a87507311c2483fb0245493951242184a0a665b887a3606116626ca892130259cb589521a50456a661ec6f0610ce5a89987324a2543d94154c4383791e57c4189f1011271271ac3e9321a4909530b6454bf2742d43c8cf202294478630e62047292e1d320225c4190258c7287f12a0c25a88707b0a5204ad09d23c2d4512a25d8264b72822ec4195f16354c3025c4af94d28a18a1e1768082caa20d23084912a0d26785a92e16a398af8b53943c8ad22c0de26c478bf13e25c691312821f4808812642d47912145cc3))
(k 8 27 0x952748a9352f21d49295d2662b42948b14e30cbb10621c29e5d8fe0c630c4187325c4344e88b0d620c430f226c4f8504419312ba5292b13113a5d8a98c20523989f13329c105711652b42750f18626a4a8728bb404b709893a1e44b8751861ec439711162dc809852424d44f8ad0ba5f84045293a16e569430c620c4d84e99e6146189526a29c2e9320ae1ec8d89909227c4a84389a96e0866185d1322546102e93627a4e84913246c4a86243cac82dda515d4ac0a47510613a26cbf075454144ad11b4d46945d4c446c4e8bb21a0d44b8732b24f4729573926c5712d408b0f48684713e2b43c94a5f4418c30ba4548104eaa618c4195d07a144a08295330615b56515a2546055908b30c2743aa2a4d561)))))))
(br 79
(k 0 0 0x0)
(br 135
(br 151
(k 8 24 0x112053224a12a6434ac9272d4b193d2741a4730bb18c8a85299e0e517eae92616a176454a28495cc5695d4c40a52ed9512668c679660b52bc224bb144524498a493a1325087d19e308ae8a13242745d902106654c11710d2a9250915192514aeaf21261264b84099e2c6a58a996368c24ccb99113233c478c715ec98a294228a304bb0af4c5250a28e52bd01059aca254c58b2a96564728a516a46c6648d93f5241014fd5b2bcae9390c10e65752b24e13a96a2e1012a658d0d32e5749f94b24e59cac9450c1165199434608732744a85295e49c2dce5322a4825d652b28c872a5a126568a496a2922ed510b28a516a49c598215244494229220458d852ba684ce95149533)
(br 178
(br 52
(k 8 31 0x2054f16e55cb095d16a1898b1122b41e8228b622c9697632c638bf0560f453c4f0ce1fc5a8de91526c24da915e15e4b98b3043042788f18e64c1994b58c2d4568bb12e31824cc120c0c47305d8b88b5454c115e294388735b42dc608f23324c830492a92204528b528412e2d4b88ad10216e5d98233c4c858c3d29450b022769c84549f92d27225c6398327a55cadada654c09851022665a85d8b510e434c110658c3f8ae8e52246787292603a5089918425c294bb0e530501)
(k 8 22 0x6043e8bb29e514728498bb19e494ac93f2721748b16e17616e5194a4ec3955d16115a9685b8c12d45783e83e9535b5491964b49eade2dac482847d102c0879272142a283a8ba10214c458a11322d4a50a51ca808b785693a648a88a5ac24055909312b2bc5692d16a32c6b03a89d0f22b4aca9232a4098121a4b4a28e53047b0608ea1744c94517e3945a8a50c12ec57a6619220422405a499024945241f4811664e982116678608e23024c85d15e2942cc60a020621c4204c10c24b4579760e25a88a0bb0625287522a39411e4b4509761025b8cb0a51e49c93a102448930b52fc4e4498a32bc648a895a2de2b25d8e50aca924649b90d0ba8a8811266082de649251764b49d8e50b71d49d0c9224524b50ba0ea508c211229e5085194a394bc95d40457))
(br 169
(br 52
(k 7 20 0x13a284ac89910223c4b82ecb718e434950532bc25450897062264579591023984e8820c22882849d5c42ec5a90d1124b47109d2fc09e4e9822c6928e503293a39415c5094a498388811ca6789992d30222ca58932da574678971822ed01)
(k 8 22 0x1822fc528b324c1d52d27625a9986092a0ea6384c96e1269282944b8ee2fc6795b1ca3042cc5188f0e64983596f132404678bf1ca3d8a78ad31d490330710ea3049d0ba56cb50a53124ec4e8cf151144af02f24a3245a94209514a3d81dc509372965447d0b522cbca921bc998aca4a24aab852a760f65785aa5a5d95e3b9762fc294a118e0e24e86f0ba324b086118214a8085d8af1824a84e8c90c214a3a8af19ea484d0608653249313f0b718e4e95d0a628c458650ea408654754b4204e50c1176928ae02ed3311640982192a88a497e1662e8408ca1c42ed011512bcb085f84e8812ec544af29420460b4a1d4574aca4a28a614808bb4b42944c9ca0bb2946096a102404928e513445))
(k 8 23 0x678b18e639453c9308157426c8313240450819c3c9160f23e8b52941312756316a2852511505d96324c1ccb514aa483085132c394498992cc144af05112c166302a59962bc9b84e91715e1a4a5ab62de80857976ca8a589333c64cb18d60cb52c7704396615e39a3615a2bd271731321f4528bb2ba4945a94632a2044c8c9093294929421464e8f2404ae88912e31c5f9810a32b45d8a10a104ca621f4529810a2a496a0692d4c107d32a494458892624dcc096d4541dc528e50a52851b0ada624045d9152ba4acaf040a9232cae8af081294294a15144943085132a284ae89919e19e8d84c95ea8b1210d26e24caf9272c645d9b0bb2365aa5a3d933))))
(br 141
(br 52
(br 97
(k 7 31 0x8f1421d48c92b0ee15c4387f31c7288b12e52c4852f2ba60422c2b26654d4f1574c4b193b23212a58c538ad4b452cb6b3e12e23ca596361c0ed6702b25ebf94709750c25d270a112a4182046f1cc2943108e0972947f2ec12e22cbb12553c3c8651021fc5a98229625c3f8c145429ccb07514e9f8bf)
(br 65
(k 5 21 0x12e5292129254d2f2624043991524a45c728ab11621c17d3f12a23c294bf05598e658508bb30418499)
(br 57
(k 7 26 0x2848725a464a597311623c5bc7b04e15c3f83db262542ac4495717e9789708f12e15c3589525e578809022de6583d8a119620455a2e157242204a493a1e43f85695e2244b8cb33c4c45596f2cec1855a7e09d5cc6092d075224678ab94f1123045784a942454bb18159c4fd830a496abe901232b682d48aa92282989010ea4948ca6617e33c58c8149c49499)
(k 8 21 0x16529e5d8568710f6264bf1432942ec5d0bb2243f8528ee156121524504af1414bca98c0a3213a96a6631c3d97d2961982e64e94f23239411a66658a18bb2c622c2f92d2324bc3f89919e2865694e17e2ba12a5d8ab10c57850c4332ca592713345431ca7063a5a3d96a25a18e2eca593f25e2194219eb986f11e2842d86725650c22c479961769687f13208c539874cca58c704c17610e224938650ee4e8379421ac6592f10cc1030ada2fc224bb28e5048c92d1310c25a854c895745743083a92d286464be8af24a066528a70892ae2397618e2da9e1251ca4d43a8b525e1494ccab2ec9f8990b621c609474ec22e18eae89e6584fd4352c50422d531964d433caf49c28646565454530ad16a29c1acaf1760e553c9709512e938578c711c31d2f05094728617c458cb58c479564fc53c458890fe50ca091925a51c8b93f11e2653307d1165949687b11e2044388933c63))))
(br 100
(k 8 24 0x1452a6654479562562a89729e1fc61489097304284c30ca2769a8929322ca284449352b40ea509af34225ac294909a28a9db020b6678c09171821d43293532c16cbf16616513f32c8114e59c15c872de2a69a9270f626453d2d0a730c6047534251822897a7630d150b3186112a087b25e1fca50a326618c598228e614a4043d3221654043e844a563289593d28e584a9921292a089e92b0e6584b3917654a185292e27a938a0a4a19e66436971464594a9a6a25e8a8809414b4af)
(br 82
(k 8 23 0x451f4928bb2ac4587f29e29e2b84ec4048b0aea823e9192243197d24a5780e2ae95e8b8658af29c0ee5d96616615ea988710628c790bb15e9385792e0812ec3a88f12e56857828a7e1e43f96a1332ac4a8972825f4a59170bb18c598b510623d2f0ae95e25c9904c87d24a54c4b9332742e88712f1d428857a022ec2b8579120aea197e0fe20c20c458ae0ee9785b10e1764cc9711e5082ae4b83f9463b8a79420fe5a91919629cc30c30492e64bc4b83b0ea2de2b8830b623c3c9422fc7b)
(br 46
(k 6 25 0x2da5d9420811d4c7166654c29452822854127e1bc2d92f0f2404968cb0f62a8450ca4d4988e507b2d43051504b9024a8538fe2fc4c8514a1224578cf)
(br 80
(k 6 23 0xa7a5ea58625f40e9531d440aca4f4da92d2421b4ae840a4a0c1594408ab15a1b4909472ba5f4bf8af2e64b4a9b025044945124e6141b54517d2542ed35)
(k 8 33 0x31c379af2e622c4181fa7e29e5983b8a217c1dc951491fc0ee59a5e0771124091e1664b85bc4197628c4592522e2cc3993f2ac1463e9172021642891511e29e568f612117655c438e50ca51c4b8891dc4a99e29c2552d04bccf0e61944396f1064d4479470d61d4518891161f48087f1dc4a93205d93a224458b314e28c31cab1323a94102aa5a1f4988fe1449f96a131514928a726a2545a9012bc28a2d41bcaf0fa1d44188f18e2ac3f9350a48712749faca131274ad047404990af13a448570b60ee608578a21323d97e10e0f22ac453025b4a193d22e51c9394f182104458c750419e2288b29ea98651651d41ac330c115c274550754040c12cc53a823f85f11e4083e8a093a4549a8952242acb508118c1d46f075144579960731650bb28cc12ae25c5a8831663b83e9960ea3c87113229c1d52d17e404c3))))))
(br 99
(k 7 25 0x2549299906a1325794d0811549089fb7a51c4043ab021ec6054913ab18ae8ab14e2bc930a78d29c857ab245496858c8349c14e508b50b6618284a70ce5ac8a8890c393926a509261ec419272b226c29cb50b514e4e8bf0bf2e64b4ab12d29256a9629e23c958a112629c9399622a2ba508af21a4b4939015b42ca30ca10a14845f8cb1492e69f834a2a17e2849302da4e5785049a8d2564284c34e543)
(br 87
(k 8 24 0x12a24c658952024644787f17e0be2988b4cc4994a1bc32c7b12704f2925cca50a2a181e49a933484b295a17e0c650ca52d424e2fca512f33c5d13f2665084a8932cc2e62da998e526a29429895272564254631a44cd270891748a96e13a24aa08931662fc5a9430b31c42892715a112509320e653c24c9996b22a5fa5613d2823949a8cb0a65948925650cc1099a5e24ca192716f182ca87322a4d4c91152022244e8a12de30212c9e8770ba24cb69150a22c6ca92d1cc3947d24e2cd89)
(k 8 32 0x275494cc44aca624a09272dc1a4bf1322ca5285ba5a13a3d88712720c0e65b99e25a53896956049ca527256c9b93a9989504093a5096622a494c903a91524e99996069274c10220c4338570b21847f1961c4318450a22b41d44547b26c4a83f9272242e8b313221c558a50ad2324f4449732ca32ca72d4594504c124c0fe8a893142264528a730c17e30c3d8c91fc678619264bc17e4544188715a29c67a92278ab196a184e8cb09d182939ca16e061594454b51ca2246912628452ca1847a6617ccb0b72b4266a48b99964b43d99e24a6485a81a49693a2249f96e2b4c10ad182ac88a89330c8b0a0ade2fd2b)))))))))
(br 97
(br 119
(k 8 31 0x455270bea4e868abae6564998a313e20caf96b0ea52c43453d1730492858a32142a988aa0e0a741c8aa7e2ae4989f9331425c49c89315ea28439154ac43483a7605692a106529352b6939412e62dc49d4713b544b294514551cb399329a5e4a096b33e53cae89308e61d07464464508a52824ed5307757cab88395f2769089a8de0b149d1514f4ac2768c92b4cc292938a728e1829d92d14257c5b92126623d4b24a5d88a8a313b4b4b28a522e628959572769884ec3052d0fe524a8842aca3243497610a33865127294305251264c4a28c5085484ab84293124e24d1522e4fc3ca5e2ca23222c9c93f22a1fcb118a29498a460bf41c8b827cc529c514bb2924542b44c9390a51c5590bb3044e4b11591174e462d2b2da1bc4789f14e2eca2aae14a578578bb4342bc5389f1062eca114725e9d88b883a6a908ca9154c4d3)
(br 131
(br 157
(br 90
(k 5 13 0x132638a30d649c5b8c51761c448c9c90d09f49c1d51514131437837a3634860b4a1632eca509f4fc60cb1)
(k 8 31 0x51c17d5d24656ca329e4ac80abe20c2d828cc926a514348831bc58cb108f4e4d7853afe1824f811e27d5f37e65cbf85b0de51a2a0be5b88d91655c39819d392ae6fcd785b10e51c5fd5115a2c417cc113929c9688309aa8a2c2a88a2a725aca092b2e255d5f09592d2b659d632dca495d09f18a2be518a71628a8bf9234345ed4f0c91c321cb188346cbb062a32454529391064b428c5b1629f8a11161cc3793e67c569390f23244296737665c255a30bb2dc4c8a307650c4d9832b610a53851a7e20cd78539620ea29c4f49c4b41f49f067214a88a511523c13e0cc254a5145284569762145389c98a0762190158ccb847ab62644d82d9260e69f8470de1e52f05b1421463025088a95a1e449c7d3241a45092a09529d6302d95a3248515f34a918509391c45b81c4b18c957c2852f1632dc2549f2ecc7))
(br 150
(br 141
(k 7 21 0x12e5249e9a52c228ea2a9e5ac3784aa8660ca08a10a287553c2d05bd672c255ccf94128a40aca162314c189329222c654588a129253b5e20c594a08b3a8a2543a84a8851626296f106af856a4e0bb0ea594338830de264588be524b50b12fc51535)
(br 128
(k 5 16 0x95352a78a7aca4f44f58513e29eaf8bf2da4844b93930252497945)
(k 8 27 0x4f8909760e6176435951d4d286047559412a869212042424995a264434c905aa42628b1aae16a9c8a0a7e1068b84bcad976635270990bb28e49c750f25b4229391852423484098a324a70868d215b2ec7d0954fc2084a8aa24e629172c42eca394118245c648b508524c9c88bacad482ed2722e4e4609492a22fd5915932a22c698b512a27c4c9170d251c5ccbb4d424ecd94751428c1352854f0aca6a5692a4e49e9432f655c4198e57cc289cada15a4285096a19b4d45a9625d8b299215f1852f6b797655d470bb1920c2284952422c42549ca6a538588588ea2049098a0b9a9e1dc9e89aab21aca19764f8628a116226c4c8ad1a628c9c86b22c66c9aa8a062a8e3a8ad1063244fb3e21a67cad96f1623045a8a7a6a514a0a4e11e15a538c51bc4e46494528e5fa4616f17c5f8a1a5e27c3988b30e0bb50cc726a55c4853f18d2c2534af86f17e5046493549c324b198a163465452b21dd6b)))
(br 164
(br 160
(k 3 4 0x538bb2e62b6b195d)
(br 172
(k 5 14 0x12660afe4f45188b0b25688514a0ad304528d31461548090218ea984299222e3b899)
(br 200
(k 5 13 0x4fa1628ca514e4846389722a2ec16a3c89228a49c2a9150a51d4850ad184594c9)
(br 175
(k 8 20 0x85b1a5c4959632a649ca50ad31c518176529424a8b0921184514699320fa6085092713224e538610ca6c43e89512614a49c50a8a2e2d096120420449c6910d24c429612a22651508b17e4d44c8750fa25c508a540449c5d93f22a58c5b56532427d2725650ca897613430852a0229a4c84f8d60d2608d6a2a29e18e4f8ea14a498bf17d2ba264a392b29a58c8a8621021d45f87d146284154a5132238a89633241d50d60421a176639425c4608ada8e4ac58cbf15a254604450931442dc550610c758c86ada264b5)
(k 7 29 0x1021246925e2fc4f89330e4543a9352ca5c41288b2b4204605452c627c8509f49c9f9511151e42e64094614a4c85e57d184202a291526a5443a98e14a25cc905d8d26bcc39ad30a6949a9150f2404b18750826085296a17628a6093f0ea264648bf1f44bc4bc5c51b53c42d4324e18264915117634a389fac654d6d12f30245c9f9451174d449c5a84f9763024089911e4bc9f8a71921d4514d314621649c415f4a1)))))
(br 171
(k 8 30 0x13927d672b64aca186f2d645c9a9532364f41e56f09f13523c5f4970f24e422d2722e46c2846f05da464e4bf8c92d646c8b8b531c4853d53ca38a19271611bd5f04296a25c8aa7e0c924e10eb188f2844d0c724e24e58ca709f2ec5b08f13e11e8094710e1bc339510f2176568c51625bc4c93f2a657c9ea8a1470ae509732be51429d3f16a07e378b134c2ec3896b56453c5d8b527a57c4d83a91e31c808a2aca2549f9820d25143097e0b8853afaa78a796f1929a94d6545857f356574ad84fa56256b598309745ca38a791e15b58cbf2a657c2ec85ab229e45d3d24d733221bcc398d2f65e4428314695f4c09632fe2941bd2712e5745945a89714a5ecae92710659d1b22a17148c80963132294418c7514a6847a722a20d26099f15a454378830f22144b84b96a62c4997327c2c6515232b25849095d5b427d6b14f45ca3885a7a23624c3584f14a2d4b094713ea989191b1a6af84b9234ac77)
(br 147
(k 3 4 0x30a4f86f08b1ac27ca7)
(br 178
(k 8 29 0x8110e428972ec5b89b1466349589913e31c5a88582168da8a50cbb0b524c5185a932644a10872ba3882851b3244f4752c217614310a23c97976508a2926184a997f256a882b4a74fc9c8176a2951214418610f22645fc34c9796f514c68c70ea5444c97916a568c927e4e486ada1920ea294a1404215150c094a2d4648528ca92622c438c727e2647105394a1ac9e8a2a464e450d170c214a498c91712725447521a5084fc8515a124538791812043b86121a348408c90d28a8215812a216e1a45a8d31025284328a4e44c8568c2176638429920931dc6527e0b220434c3394a324a75042b4228a54056305f90a1764084108a5446489914a404c50a10a5514171544a294246c45ac61bc1d48f08a4546296d16a16a5f93f2c44541143ea8a4acc295121a28a28a49a6a28a9e94127e194c10a7a8651434d2f2464fd59)
(k 8 22 0x2faae93d30a1769093936a69448caea8a0d23244c8751b458d7f1b52865155f10e12a608918bb2565147309f2fa4589093936a694a298e22e484958c12a24b85d8918ea264808c92fa104959462463783b829ca14bc528498a72ec2a64bc3ca9e4b84b8c702f29c950a52ec538c721a61c3c85389e509530ce1424b9062fe12e0ea53a5e584a890a22c16a49863a8a1e44589727c34c538c756410221450c931822dc3c88b53cad92b22a51856cd30568aa1d460834d5b2463496114a5085082a8ea3244f87d2da51849aa61421a4c08c11921f4b695322a6395922e47822cd31421dc40880a462c46490b2565ec6f14728a0d22c45a945132ca88b2fd7313d2fa5042ed4546c45d3f)))))))
(br 133
(k 8 32 0x284a48bb0fe4fca715a1e44a8510c2434388c908526c2049916207f4845d8b12d458d310429ca4f829d4f2de13c3988721a2b44f8792b632cb194293853aca10a5983f8aba92958544a123ca18b184fa4e4bc1e4612662648d8ad3022c4bf15b0bf1ca27d2722c14e5d9491421e4429315cc4bc5d89514a22c3389718a16c438a70e22045889e94225e204af86710eb189790a604d309724c18414a404c395f106ab8498a730e5bd8112a5c42044798a10a648ab9624cc971664acb68b704b8b7236a79a61a61a64997e2ca57ca09594fc214afa4e29e2fc959590c20c2484b51163254903496a564808c90a788f25c998670be14ca097325612e5b8bf294398952da2c4cb02dd4f34c458c911e50a2e09345c0658ea4b88b1ca1fc59a2e2d54f0a127cb693128a254938a79922c45698214e324a3)
(br 79
(k 0 0 0x0)
(br 139
(br 147
(k 7 19 0x12a588b3242484a710228e588610fe4e4970751cc3947915a082a4853942196bf85884c8792fc529432ae284578ad292484b50729622549c8ad21a4ccab87f14250c5794922c48429c3f834a82728b312a1443087111612e5a8c91424284b97f21a3244c8b145429c50949132564c08b70ad2d4c70b70b125c568c714250cc1)
(br 177
(br 96
(k 5 13 0x5691ead94306126c9f88116a454589590b11fc598af)
(k 8 28 0x2aead96e604a48af19250c2d8670e652c99a024943f8a50991420c23a96a2cc8d93f0850c24d4a490d3024049088088328428663a36142929330fe294a70610f212c9f8c90e2404bf043a0212a2952b11e4945a8851021d4770af22c2d44ca2a0e26282bc3988b15a5f8a711e2dcb103fb2a584438b116e32a5794d28e0932b4a38b715e4ac9ca9e256af853ace136d58568990e22dc4d8499625f8428a192b4e4a6aae0af04929c5bae620455033a1a9694914310d2c55907f29e0fe579150b11325f8ab94e0fe26457a86c081dca710a2d43298a09620424ca12925293f34c0ad4ac5f9572421f4649932bc4087512b15b28623cb387d0ee55c248b52fca512b5bc4189b1732b65385f8b11841cd4b1394fc24d1b05a9266383286990223c9590d10e25424caf11631c928c921410a208692564fc3e8b53140e6588bf18a26c5396e1922fc5a8ad4b4e5))
(br 172
(k 7 24 0x24c528c53945693f19210e578c0932272574b788159c50c4b16616238825ca796f3322cd732ce3b94905fa9e17e7293f2f659dab1331ca1c4a599614d4cc9f94928e4542fca7a961c55b15b13f4b44e4abae65753d0af14e4282c44c8fe324568830e62ccad97310e23c658a78d322d231015fc32c25cbf14a1fc8a94910a24c0ee5895e1624c8871662b4b50810ad404c703896a1cc8a8cb0b12dc578649662b4c1)
(br 128
(k 7 18 0x1a4d32862ae13c97142242504af08b15e2855b057aba29dbb09594334c350fa2965cc4d8b130415ead9412be5b834d5748c2e629ca49812ca508e515e638a68c29bd1a5390ad1652c4608c715e644af87d246654a0a360d2304538ca8e52c464b1a2ae0ee154b98af0a2484e50fe57c50ca585528e284a495f2828d8579162dc9194a0aa5bc8d9410c21d4ae92318e5956d)
(k 8 34 0x498a59ca2d4a385fa7229646c729570faa189510248c2cc1c4a094929a2ccae9392fc2c4af4ac43834c772842c48b27e05f1c4ad8530aa55caf8792e61942794a144928750c24b45892621c508811662549f8af32c4b4658b32dc0cb394278d324cc103952d1a655c658932865894724621c24cbf26c2c42dc4f52d126464e52da12e9c8728fa48c8f0b108546c5795a16a2846098e0811432c4e510a2b4394af0d315e9c8264e50af2c4c90a495a1f44948131c1a642a4612e2bcd48b748446c648950ee214579420a53945892306592e64afe5383f824cb125c23c7117e1e4104990a711e34872a7e2422c4b71215b425c4793f1966489c966294c5)))))
(br 99
(k 7 28 0x1422ceaf87712a538479021d45041e9760ea594a10851ec2ec870fa25c0a640946282a18571161c54f14714e49850ca75fc26a50a4e14e5783e8ad324296394a198112e49c394c90ea4c49a92515e53885264262978e50ea4049296509e17c2b895126419150a71fc2bcd48e50fa51cb393b0c928498a7e0ea14ca19821850e22b498a9e58c57a561314bcb193f24e4ecb5)
(k 8 28 0x292324a73243087f32a2c4458c116a31449ca08c527a9787512746472a9e1ca2bc498752da2ec3f85f2ca23c9714f4042be3b8934ac92829caf1669883c8a31422cc578b518225c870bb10a1fc648a116657c29caf60448430aa7abe19c25d2b62c1e45185995eb18a094917b60ca39a716a48ca9a8624e2cd3f0bb20c14a728c916254c419960a52143f91512e4ac25c579620b1394b6945116294524d33140fa588ad2421843a8c532416f4ac9724c1c44fd411622c2544a0a565b56502bca5092324328c52624ba021275249097b51c15e9388b58c2644bb021414bca490128e092a19354b449c15e9394e6597e0af10e28c7294714732d2720262ca788b11e24d3b)))))))
(br 87
(br 119
(br 100
(k 8 27 0x1330e61c44c87b294a48790fa0a10a61e4a894a264abaa61b41625750f16746c4b88b07d594508a70b14f54508f10e2ac4e8330c62ae398a71dc2648d8ca13754c53ca10a15149e838a325843f89d21425c438572cc5cc9692b4d454c162a2a1e9381f5250da4d48cb5a2ca154544b8842aca584c29491425f4a527a266458a726acd82c4a892d54c458c12722b4508b3132274b78a9a4e4f86144f8991268784295154cd696527a29c58ada2ba30e9593d26e6b4929392da525410b124e16252896899284b694143424a5150f0938fa588b312621e2ae928aa1621889d2c2304a486d1271941c50d26a26453ab214949ca292b28e4e4b695926e4cd4310d282908a184ea4e1949a98525624d17)
(br 76
(k 5 14 0x236aea1e43434d470bf454398a0a4e25453c8506914e3c8b315a2849d89f)
(k 8 31 0x2841947d26213e4a8989a61443f8892c2114a08a89250fa54cbf53ca292704baa69888731221e3c82292a23c1c48915a0bf43c999a62a64f898ac22624581c422aae49d410cd9272a6879425284cd5748443cb89611164d43389f12a4e4a89252b22a24e8d328286898a2a0bb46c5090d04343c3187915a6085d8909411261e4a394a538a082c8e24fc8d9272620a22a8a98f228c6992515a29c108311828c85385d92715a2989f2cc232348a1182454908a32dc5045049594a6242e8b312a284ac8449828b89588788f2ca2a649c7d12711e8c93b2be5c4ab83e8c14ad33099976c988aae624ea088a8ab50c0abaa65d8a616c5090f46c12a5d91517e2ac5947f14223c630276ab8fa14c55d3d2ec29e5d9154dc9312e05721e24c8d9932ec9e8ab09ba4ea18bf22c43c2545f9169c824c938490fe284bb0ce22aa189727c4542752b11554cb710f28c1768d90f14625c3d9a60b753d1714729cb1)))
(br 135
(br 100
(k 8 28 0x2a62842ca95a0207d61c145513424e55d0508fa388a393728c5749bada2d6ac8a89012cc404388a123c405791012fc54525182060a4a2745093b0daa28a326e588ae99618e21c3b88a9651265cd3717e45825cb3aa6274d09471968d85454517e40458859b02584515590bb28e228cbb7e66cd694d0a159425eb3ac669c2e6b38cf2fe19cb19a51ca5945151561c5955b14532c9ba6613e428a50775ccc98bb3761243693313e808808fa2b64b85188210a6ec711016b41c5390a554c2561f4bb15d224518b3042434a11512021bc550791452849d0bb3041dc1f5450da274b10b10659624dc4dd652a625ca50b11f44c94914227460a4a1822ca27d01194594a9839962274c989718272a9e0459ca274a29620a6a38ad10a0fa5089949c53c4996d1194cd17)
(br 52
(br 101
(k 8 24 0xc62664c4432d5150920f445879063304255732022245082b11e0588c62543c901112275632942d48aa720c6428970b39372c48084524a4542d49d0fe16e67880a8a1624953113b49c12a5aa5624e3d8588a783e4fc9c8790e223ccb858a6e5c4b3897072284808854cc7314f45c136398a11bc5cca38b50a25b44b885312266b5899a7637e9387933624a095605334c433c4a8c629e1629986324ed989993b18e25c8091728e18d1b1821988098922a1ec3787d24e304508950c62989f)
(br 95
(k 7 17 0x923b98245c4b89d0e61e4328ad0a64e44280a6528ad1622754f2668083c8b12642e2c495d1a61443c93915a214b510d27a52496a4e09d27ab887b2ba4949311222c0dc9c87d2c54f1011240925888a21c49c99093304978e20a622c5a87d26613a2943e8bb2c42b45289d0f60f4e513349d31)
(k 8 27 0x18e5a89922e55c2ca284c70fe2ec23c7116a25c98a9e132678a50398729a625c3e91522ead8bb2c41ec5f039aa63b85da361361364998218728e1143b96507a65c9c89914a3943988516a11e69a9e45d3314f04797f53d332ae4b42953b09560c4949312e4fc4953910a0ee6389da2a182b183996a13a7284c4770b54ec8b8930d66983c8d322a1f4b195326667a6e0ae25c8b87d0de21c2187713e10a5a86313133c5284d9824dd6724a5d85d85e5742d88726e1c42583b96a17625cae85b10e1c4b09376541dd9707d1369897f27e4f41766985326e55d530d30a645c448be1a69d84d98222ead98308913a16c528871621ec3e885086b186992612645c568d314215c2f98331c3042d4c732a61c9c8929764cc4b93707314a9d85b93245c6b4ac3044c4608c0a6665c2758b2765fc9b1152ec56d7d1672c631c7314a60d27)))
(br 88
(br 101
(k 7 21 0x1644793b28a174868fa27c27c3d07322c4944d05925428cc109d12412a5b8a224e55c47aba0fa50847895045274528a327a2a899a720322742e87d14a2624a84ed274344ed651c406707aae8a2604b291528a6244f80da760a51cc478451463040089f0ba255632245751b)
(k 8 23 0x8c8605274342f92529e22a9b8bb304ae82552b1362b28a9a62564b81f47734e5644d9970be58cb389722e49c1dd4f1cc1dd1b07d24c609570361241e8b753c728a10c625c8b89914a28c4d91e1364ac58cb71a62653109993112653cbb13645c4c89724e1249d08b26624a34c9d89b92a29434d2b53c3691724e9c8248a287a4dc5d8a50712744b88b22e2a60f4b50a2aa608a99ab22a621a99a4e1125143b89913a698608a28da0e24e9260a5051224b52ca4ac3691528a45d391b9034c1b1c45d87b14a2663e9272c651c49b761b492a620da1311cc169631c48b8a9a4e0dc45d87394bf05b9272ae51c518d326c26c9922a29434cb98a32669d9170be46ccf))
(k 8 27 0x11655ca38975cccb176276998930710774dd5308923c698a38728fa224bf08928a1ed890cb27c5984f8bf0a25844996a0fa6242d49f4c44cc678d3272404598b54bc176b295316e6246792f28a26222479196928112cd97e8b84041e89b28a25cd290d11e4ad2f098a5e5f96510113a42828a2a1152743107321a3944a94f2ba604698211c44dcb70a50e253d5315309d4ec9f1012626044f98e09326c448b31152fc4b88514a5a9320e22b64ca4e01c4bf24c33d311760e24494a454108ba0e603ea9e9b92f214a29760ee4a8550f221c4b83b91258c9e859a4e22c4c9172944789b16a2666589d18e508c1))))
(br 79
(k 0 0 0x0)
(br 172
(k 4 10 0x4bc69ae661c3b88f0ce4dc9696258c46533)
(br 138
(k 6 18 0xa192b15a4bca496104ad734bd3118217e5d85a8ad49c8ba362e245d9130e24a4649a96121a524a8893a624ac59d3b12b2ccadabe27e4ccb18caa4a2369396513a434ad92b25e5b4c91434849c937)
(br 155
(k 5 15 0x10a12c10cbf1cc498530be29c4b8cb0cb5bc6787716616e69939)
(br 141
(br 147
(k 6 16 0x14e3243585119e312b08b10ee31c5a82ed312fc9e858a32176388c109e935324cb04915d604a78c117652541)
(br 93
(k 5 19 0x2946994e4ac648732a624c4cc8f07719e588a7ac65049d8a796650c4382fd4f25650c9da8e4d445925)
(k 8 23 0x3b4bc4fc5713d19cbf12f2d40ae5f98205a92e97935266b78a302997e3b8870b389aa625f85d0f61fc608c924a21cb313332c27464b26266a18978569a653898ac61a69d80ca4c8952cc12e649532665bccb10e4c4569630ee6784f4852024ecb197f14624ca185d19e32cc70bf13b5746585199e5bc5a94351c59c196a0a8ac091708097e2b41a42fca70c628c4aaba12a3f853ade2844b85299612507f45ca52de254508991cc2ba5690122e4984842fc9d4ac2b49314e5a8498ad2cc4045698216631c158772621e44e9471010f46587103495a2643892e494a999e1262e867839a5e2cc3182b9262c6438a30bf25ea9816d2f0972fd470a51252865e4b099327e1f496a828b85984f1ec21457460a8a6399212f2fc54d2b11e22e658d312f30422429c8b89713a5293b3245c4c0947494d689793f2d4404952c54f)))
(k 8 27 0x4f55b1212c255c6485f86b021afa30557242a08a6a5e2cd4317d52458d2d15b57c2daa188526ccf182a18a197314c909d72e6635412924d4d296d4f4979892baab8abad62ba3192d0b14fc0ae8ad1a4bf32629c589ca14a9c96d0b6b185f89319e4f5ab19317d4e52b14319e598378d59632fa258679ca4649693d15d4fc2d89092e4e419265b262e6604909612324b49c97b5ac23c9e8cb31c2ba58d5b2aec18b31cc1267293514a594c19630b6b789e8ab89c83490aa19ca5b43c92114215a63895a5e0f22fc50932326d58a19662dc3d9a60c15f4968a1b0a4d4395192be27259a4e1a62c48c947166304c09411dc5bca092d0971c456828239ab618c639632da6484ba8e27a5844295d2ca505011735ac10aa098915a938b3034a822c43c8b334c5752b242ca850480a7e31cc18a197e141394638791820ec8c8a710e1ec2f88f58cb787295d24ca39210e54b4938288b657c958771f54f))))))))
(br 82
(br 147
(br 101
(k 7 26 0x21622e2465ad0f0e621e99845a862665993a2c621a574b08a143c2f94739221c2985f9ca29c9f9431665a87286946c434505612622859d05f93a2d41991b1922046299d0e642c9709d1232fc5baa6859171ca4fca993326e50c9885bb9221c4fca70ca1e42991b08b25c4084299e6746287a29e46c9e9431624e450a8a22e4a8408b119e8c819d0b2c62548c9431164f858d0b2823242993d28e4343a93927e4644388793e46c3b8b32422d4a3)
(br 139
(k 5 13 0x878e52c625c9190d2861ec32a4ea8221a588a496a2848c8ef)
(br 157
(k 7 22 0xc19232c62cc4c93314e15d41c5993314e67845aa646cb39431de4fc13e28ac493d2ec99afe4bc2c6ca8c913a3bca494550450d471411615743896b1664cd390c396b3124f4d88b52ec5194125e4fc648b14643c85393739427521)
(k 8 27 0x7711b2ce1d4b0a925f9231121c49093913e4348c858cbf42c1dc4e93323248cb710226213a55c7743c214ad1812c428e5f9de10b2fc5991921e46c28871324394428ef15a4584c946262204908970e22c48c98a28414eb18918a0a928382d57d14c262abb3217c6783b9de102c38599ca10a16aa48cf1921c458a36163286214a98988bec08c90a2102d887116266452521146434918fa1ca604b19874cc41c61cb19071dcb7041a36254a70d61c44287515a4d4551664dc3b82d58116e18885a1a1cc3e85a92e2827785326627c9094218d070a61445698526a2143bca0a924842c50d2be21c5b84299e21ac482993e2c68587310b4cc42c772a613e20e50a46458838ef1660ee2754943c55ca795b3a25ac42862a824bcae9351ca54c99a72464bb))))
(br 139
(k 0 0 0x0)
(br 157
(br 119
(k 8 29 0x1163251b26e51c958a893a4cca385f07d27cc097623c438671362cc64a1e0fa0d2458670f49f84e8921162042ed3321422cd30b8a3641ca885d8b727a4c4598c909246d0f1334fd5d10f3624c8698b71e41768d8871661e44f9072ba24c9f9471925445894e13e10a698c948c14e8d9712ae2dc3c8c927e4dca392b0c948d2508da5e51c9589f48419254d1b32e2868393710e2dc3b86926627c918ad27e4ad410d320e6ac29d1b0761544d8931621c4478871662649f8b70f25082368390f34e2dc9592528e4dc4dc459a65d85d95a10a5993f1621e519)
(br 144
(k 3 3 0xb353c65933)
(br 146
(k 1 0 0x147)
(br 131
(k 8 27 0x21e14f1dd41092144189392a259446cb10a78ee918588be458a8a5e1c40ee9187327c16e9b87130e46ca109f24c24c5b2ec13e3b85898a24ca3020c7d0e2c08ab0a6154a98732722b45b8a10a115c870ae98a3c814c9d0ce6483144513a4c848c8c90d30a15c1f41c55d5941dc8310e5d92f1321e44d8a11022b407d33cbb1462b51b2a642858c9c8932c427ca11061c4339572365a8314a323c46c09f2842315753c29a46246558330f22865a8c92ba20c9788f12633c5894e21e1a53f)
(k 8 28 0xf43146580fa659621a4249570f21465b8ad1922843d0c796e998b343c5383143d34c53c9d0b143443c1262cccf196ae86493a07d43d2310f4641965ba6650422ca713c16e87a5e20221ca887119251c978b31629c85ba5613632c4c49b8e51064349c93a2842dd3f1562cc2dd0104521c274ad90d4cc4cc8d84927220c648ab1369785ba3201e91e20c9989b16614c5693919215c43a1e5184593e1329585b8cf1a627d2328259c730398d31121a42b89d13e1c4a18a328e59c4599e1f4658a125642826e65ac628c228b313a4c49f87925e54c2d8930624e41a49f1322844387110a504b50b509d4acd191b0aa6cc3199324651c67a1e256b585a8e536664c439260fa8c96305a92f43d7315322c9c8ee59cad83896620ca194126629cbb)))))
(br 144
(k 0 0 0x0)
(br 140
(k 6 20 0x1311961965891b14e4bc5f8b71de21483941372112c08490ef33243d650d324650c4b8cb214b192b0ee28c678e55949788916e2c462902196388b5)
(br 134
(k 0 0 0x0)
(br 162
(br 135
(k 8 28 0x1012c5990314c4a88452164fc4498519260424895022477126629161922888516633c0851f44989d30a192a483ea6212459a9e4e4bb0b134c074a89991310c4c085f90a254b293210a08b17e1624e8b30caa79762024c93919e11669b0e17e2cc699ca1a62c4264e50d324d5d08518a26433c628ee4085d8d319e16e809971260eea89313362a2978b128e9981a4498bf28e2c53108a614a88971762a24c4590cf18a40849081215250b89572ce2c41e46645b8622047d092162a888b0b14e49d0b3214a38248e526654497151202b284b89c9625189987d574cb08d9761de458a3a662b4b18871362cc6488f196264a1)
(k 8 28 0x499491ca1ccbf4bc394ad0772cc99a6221459c428a23244acb110219e4f833d5712a24c43897106204598a72ec5f44bd0b2824cc9ca02176918a1141143042a9e1cc53d231a656d810a74bc46c85859544504511265d8a09322025c4408d3314274a0a564e4202064a70924e4a88510e61e45095a12658a0e0bb0a148c4188f14933c48c511412ac124b115a14342c9720214e9c8310f28388d9232925c49d2663247291615725e204cf49414952c1a64c8bb2962a23e8e54bd0b2be1a6919392dc324629732462dc1e47728c5245f50b2822843e8a3116494648b11ca2dd3f0559ca3244f9010972dc4592327228c509960cb1624f4cf14141c5b93151c20e1025043c8b15fc6985dae25e42ed4908b14e568c516617c43a3627c504c90c92a621c4f8ad0f22dc9194251cef))
(br 145
(k 5 15 0x16a9995713e494a3981274518d30ad2ec9a95328229c7790b)
(br 133
(k 7 24 0x6913a398a6494c093d43c1580736949d5bc569014dc1e88712516a2fd6703c9964b865aba4d459d1b03b8b543ca309925424ab38fe18a458a591b18a50d2f0a48a310e879532562b4b189526a22c6292609b8622fd490925d84fd4926622cc08970974dcca8cf1624f4658ad29c20c4dcbb2562b49a887926544d3)
(k 8 28 0x2a233c9e8ad26a5f458867b2e21caea5e5a97124c438a8ace6fc2d44c9a5524a781e4932ae4f81e4511025c4a7b122c50f0c51241f49b9673121265ab0217b24d470772c65b84b95715a21d532860d33153f05d96e0ee524a68b130216a7295129e29ab588798a4d55727e51d2b19707d1a55250f3bc1dea78cf27e2d4a709d04d9620c4b51562cca195327e28c628cf10e2ba5b8a793e51c5399621e53d010e523656c5189309d16a20c4988712e1e43489f1ca658bb14e236779432a64582ed8150405fb36b9a1e5c4958b710f32c8096714e55c9f8ef10f5b4a0a660972ba28c58a1e2dc5389f09b17e58c544b709d4fca193314e1269b8d326a51d4b10f1460f43c89710f1464d41e93716ac489f28254ccb059a36778a48ac849ab61250f2864ccb19352ed25))))))))))
(br 77
(br 157
(br 144
(k 0 0 0x0)
(br 128
(k 5 12 0x33c5189f09d314e52dc508cb0e512a284649820c12dc65a662142dcb343c53941)
(k 8 29 0x15609e4192314e08ea7839a5e638939621161bc56c832324b4a78ad30453c7708324c2045686393a6794708f13e4bcae8650aa4fca988528231458992132324508b10de4aca394617322c2b6b1a66454b5973272196398810f24e96e29e638ad8c754c53c8713d324698a38b715b4cca30b70de958349232a683869a5e15b146588d35742c46990726433c6993e15d26428e4ea9e2469995a0c153c9310a18e2ba264b718250831c8387308b27cc51a663c2c55b0ae4cc44863926162a785b93a0ee1f4378e20e24383890a09931c4281d4c72c6b084b0e21bc34c891623082246913e2c4a10c519416e2c44994b744508b790e1944e82dcb10f24ac4488712c1a427c8712a228a7a66608188c48961943886f32cb503096e34c5a92715b33cb343c24a648938d308b43ca284aa3212aa0844aba21a9287325a608990c91d441c9314e33c558b30c9214ef)))
(br 178
(k 0 0 0x0)
(br 135
(br 152
(k 8 21 0x27cd34acb1818eb18e50732fa4e8419820ea568398a63483b8e519e69a9228a49c9589596e918378a5a4a598a30ad13a1d45f8cf1ec56c5a8990ce58c2f8abb2e18258d4b15753c55ca48adac6a385891e33c2c4ad0a5aae63c4794719e3b8ef16621c930a79269980f45b96a2545689713e6549e9272462cc678a30c516e49ca88ad1dc58a1628e588752e251cb70e255cb386f0729011a4858c5246115891261621e4938fe13a408998b525c0a2204a796e4a8a48e50ba144378450e259cae8931024785888f3040815ac9d18a1bc4995d33c2549f14f13e6382c48128ccb)
(k 8 25 0xee12d4f4c8933191524146a98b30fe25cbe99529a5acc553c998732ae20c9192d153312454be98e34850a1a2244c8508ea182588a30fe2cd5b0b52142cc9987d142648458a129231c314b527c30462a320918d296860a9213a50885192838508c9162778c08c520e2dc264b133c29229e608e53626046924609d1a4438750855843c94d0ba968a48a21c4448c9166264bf05aa1a2245095d0b11fc4099318a254a28e510a16e638a493e0b12048695d2924e4a28732d64585aa66162678970b128ccb))
(br 185
(k 0 0 0x0)
(br 73
(k 0 0 0x0)
(br 145
(k 7 25 0x4a9065149c98526a1925886b31209aa5a1dd0727a614ad24232c2b6c49ca3123950d2a617e15a64a16192514589392165082d45398d31c648c12421dc868e51964f88ba2a1ca8c93149c50c5092d19623ca989f28a28d470c91827784f4cb2329f8d3)
(k 8 27 0x1a4538b30ee85a924cc728ad28e46442ccf2ae28c27a42ca4aae0b342c7716227a5245f8b518253c998b31628b98717d434e881a5492725056d05f5493049c93d30e6c48395356416a6c4728c7342348b1982624c88b31462925b54114f1dca9a5a0ad3044e8a325a2142a8810ea2cc588c928458c998c910b394a399313e4b4a98a332c41d4504f941524678ad1664cc4b8a30ee9884e8c113e324839de21a52432cb1a162b4c394320e8a851c988992ba27c5696a2c63b8e54652707534a634838615249093914d55c575950b52b450ca487734a4e458afa32432a4197d29a2cce516329650ca393912a4b44f87f32c13e62a622b25b4a490b2ba534be8cb2663250d034ace66c45d4929a5744b50d26654c85b0e16216b41d2d614216a4a8a18e3043a86f192216a294210232d1918517e514ef065afa8aa4ec082fd0b2ae958d3)))))))
(br 90
(k 8 28 0x4ec20ccb1d44184524618c5b883a761543f87d0a3aa617eb18632464344193a0e425ccb1666089d9460d25388ba7213e2e8950638ee4c4598bf12e22e658e21962d82292121409d27c2485504220c6588a394a08851664d45185d12a2ec539394b43043a8890fe1344294925a1c4791320a390f1a47292128242c1a4bb12e236a183ea0e4e85d10a17632c9510f07531c830cb28c59815c4a8852ec278b31461e4a70712646114321622c5187f23614683863a1e1062e8b313e29ca10839822fc4c88b0692ecad94311218c1d4a325a1325b85fa6231c8d82992a28446ccb0cb45c2fcb30a117451)
(k 8 25 0x4e8ad10b18a06f2ec6290a32c6389f0ef196459020638ee409320bb15a16c812242745385395a4853b02ec8115ac0a5a24213e484ad196289171211ec18a28c4a949204598838920c25b91708131c5f8cb03218a2fc638a31762b4658821322e8510e5484779395041d4518e213e508409410f60ea5695d20e1fc5d8b316e42c5f8970ba27c1dd1709d284c10bb04288119652453b021024e98a1d4c885d8b3236b08ad14151441cc121a4d42651524221e5084e9de18a8b99217656a921d44f8510bc95d2ed5718a181315410e20cf28654cbb13e1e48b9022c6448274c515a5b9350c50cf28627c6293a4a8428ad12a6385f89f20c1492fc6388a13a4f92121a2a6858890ea4549a95d22e20cc10b1a3654c608b721643ce503a86322aa188325c3048795d04fa0e50cbb0bb46c418e518e4853b0ad1827784b8275172dccb10b1811caa093209d1544a8a728469)))))))),
(br 82
(br 128
(k 8 35 0x8391e13241c549332ae2eca388b3ac30cd710b2dc5086195e24255949061a0e51c4c8af2669d8458b71ae98945055cbb42cb19334ac4dc17e9ba468685fa7e1ae5988594533c30ccb01149c95e5bc3a9534bcb18ab1d62a4459070e64dc28a2a4b293929a9790310e4ec458e514541c544a693b24235c45a6e1aea99760af30c990a94fca099530a50ca69592bea28831365f48688f2a6544a793715a2ec2a8e51221dcb79312d648c9c9212766786196612e5048197d2a64349892b29e48c5987318665a2620e27c5f8670fe25c988d728e2cc9993f0f24bc6788f186394658af28a53832c8996e2cc8685649d98b046b98730fe16557c3f92f19e5ec3d867a82898a71260b9a262726794335c568a7256b18b9a420cb44c4987914e50ca492b5f4a789c8154cf16d0d0cf2cc44c6792e12133d372bc4ccbf13355c22d4b16315644d030af8a19134e43993b24255caf10648ca588687525c8187930d17)
(br 133
(k 8 32 0x8b9d644c9895326e1492d4538891260f4ae9373225849892135ca288f09892b24245cab96a48c2d53715a5144488f2442d4730c3126524e508d96a394398b72cc30ca127e2643a8c3266494a391729646c44d3704f21c30d4f12222c5388996a50830d1724c4f828a394a12dca588f27a2881a44f88b14e4f4b72b4122514932fc54d211514c42dc97966698524772f22849892149c186499462a413e9b95715112b434aba9a226398630b721c49c4f94941c4dc6baca2ae434d09410d25952f14924e5f85cc838c314ea692f15249cac99d17e1a4b294926250435d835141fc9792729224d1b2ec2a28d92724627c4348d9270d21e49f97f062236388919225f85aa5e1512c65f9451462a49f94724e98893a9a2a2c886b9422ae90812e5fa36485170e61312a48f13716a17e619a68184ad270b196a5f9170c343445c5091e22e4989890d29c23cd713e28ccb03e9522dc9883897611e458ad1a628ccf)
(br 103
(br 152
(k 5 17 0x9f932494cb0fa4945da360fa4f89ea423425395b12551ca48519de2269794115249c9194f)
(k 8 26 0x9ea764e43c97945c4484fc358830e24ed170fe494ab94b21a28c4b8bb35c2cc9083b95e23cc489f052264912a622e485230cb1d44ed510a31774ec9994324a21c1f87735c245612f21d42d89b925545651612e249441d416740a446a922a21f44c9710a4adea08bf0ee57c4ed1758c2821e81fc389ae548990f2276568e50892443a8a214124a4f48393f1a625d512eec485d89db72908468519964984ec4fc4b95e6b96317e57c83aa61632bd2f46c07746ca495920e1f4a79767783b89b857a8254c1c89ba8e4cc2ed0d2868d8cb514196a087524659ca795b2666449c92120e45d2707d0cb02cae65783387f0530921cc86843a362b42ad171a90f44fd3710d56c24c5524e57912a08990f21611332828d95e15453d2f24611292814cbb24c4e4415442a41f47125c17654c711125848d9ca141144d309913e0795447122e2a53b02a8e23a854ca08a69083a8af24513))
(br 93
(br 141
(k 8 24 0x44c296bf9130b524225ca2abe8389b95e54c2243aaae5242bd6303e95e9d85fcaf912458bfa4a15654c899452ce4ec3aa662a62764ac35c89aee59ca48299664dcb189d88aa88a48d22ee44d411410f619cca8930aa4ccaea8a2c651489af2778908a127657ca898615e2566b8912665045153714e2d2bc8afa065cc5a50d13752490a5e28a1a44b8930d74ccbf01ec772d491a62112505271062bc358b30e61ec22c770e2778a8a9228c508539494bc55c7f2062624983192e2de2eeb094115e9385a4d726e5fc9da8e2622628194924e594578a72fc49c1dcd721c49c7792317e8387792f4cc14e3f92f30d3d)
(k 8 25 0x14f1ae2b4b188913715e329452b259409f2854513b40c3294317e1d49789328e35d0728e4eca88952ae6744889094e9b8932c2594a28733ac545311454ac4843f8af028255a56a8a5e10e8188b13e53c1f4a883e94225e6b93115f22c284b701f489544728551521c4988912bd3718729e14d5b0594545371f44b8d72842a8a91224c49da8a8982829589329e59454cb527624490a261569888b29629cab9de0328d2ad87349c1ccc305784e4499710eab9a5e40c77a264ecab92729e4ac5994b14e48c5fa6652444c778b717e1ae2fd3724e24e399334941c45949314e22c24891a764cc5b85ba260af44d2f05fa0e35d031412ca7784bc7511226677a4a52425e4dc698c344c9592327622c539572921deb28a889f41c56d032840e4508488ea19d274342065450740c9299528e29c40c572de284a69ab2e64ec5b87f1de585211034bc579711232ac959331864c53d))
(k 8 31 0x121122494ac94f28a6193b14508d97e34c913bc1868b8e617e5984ba961de509031170890971864889ba4249d1b2460ee27249cc89d62bd0d0d356c28e4bc4b94f28a48cac93924451d415441228d96620e07515c4dd3b25e49c24e209735051b0929e8a392728a4cd030eb27e4bc3f9450ee25c3ad032ac2bc41c3491b2448f0772765b824461a2e3944f9392061dc8389724e1a6a79425385104ca3623661a622de46c598619de388394b89310bfa4e17e9ba8e1314f53f2b6276478ac91b4cc4dd511475145450d13d48c9c8ab29c5b88313e4ac8999628c5484f5212b25dd0327249c11e8d91758c46d5112620c2d53315a2ac4c9451665389713e4bc958ef1461fc8684889291b4ccc31d615e5f8a922641cd7)))))
(br 58
(br 96
(br 133
(k 7 23 0x1aeab8a4a7a404b493f29eb091313e20c988eb048a424548b88b41c9195311522e5f88b9664943e8a323c494bca4e1272442d85a85086912a15aac8e617c4589397e4bc2d52b1766b850a0e1423e8eb14624a49825d2523c35d170cb44d3716f11623ca39711ca2ca5ccca90325e4dc9288b2624fd770a12ecb188392a1034c4ad12628c75a360618939ae41cb18d2a26ca9492844a8a32ca16cac8652623acb7)
(br 128
(k 8 27 0x2461cc9189f2fa2544594930c9d92d1460d24887d27e3ac8f25652c44d152d6838479072fc2fd331330a78a32c620c309311165845fb2a1f44689523c7596b2b22dc59861a2a6b840c2faa78ad2c632c39a26ca8952b252c30811330c8f654ac8cb29621d230ad4542852b27e2069883e91215a7588b14f2fc11e27c499a73065fca5a0e4ac9893f28e5198e0eb142908a7a264bca5850a0e2cc959154dc31c839232ac12231caca064bcde897ac61ec9982c656595226638652561fcb09862ae44cb70c752431d650ab32c30d3b0c32cc5f84dc8f0de4bc3f91527e4cc5b93b17e22cb095935d17)
(k 8 30 0x1ae12213e2b422d5941c658ca8912b26394725e30c468891964fa0625420e639461864dca988b12f44c3e87f2be4fd3113158c44cb709714695856557292938b30912625f9230488ee7793315915b0a340cd72c64c4a98cb16e2fc55cef16616689834afa48c9b91e18e6545b88f2f21bc9196317e3bc459568a94f24a24e08f40c63869a92484458972b4509131565a517035c619275acb28cb0b568cbc81f4972444696327622c1866b94623c44d070c32b4498a49de1265f835c7788f2f222c690912cd871951ae8b831d131de5586ba668a8a146c23c29e839134dc53c6f0734545dc5f92312254c9387b4cc4cd1b08a9de51c4395727a40ca78970fa28ca494325615a2851b0ef49c9189191b226564778ad2fe4bc25c3491b19528477ade4ac8a97d24e8385096e618508d72062fc5ba4a1424ccb59565d85d93722629e838c722e46ceb)))
(br 90
(br 133
(k 7 23 0x10314f2ec938e624c35c9f0fe4bc1cd0713226e699710cb20e8d8978498de6188d89120e6449087f27e34c4989b072538b186f24e44ca79911a68b8c31321145988315a1644587d0f28d8891711a44f89b1262363285111b1c424e9889f2ee26c7594f2a681881a425f84dccb5641227592f24e32c8b91316e0de17e4c94f25e27cab86114e6b8758279266e4309b114649da91b16542c8a48f20ee8184b89f186388acad21223485b9422250d)
(br 93
(k 8 28 0x2dc8d840c44c4b50723658ca122a6198e1429b8619de106398638732b41ec890972ac1f48b16612e51838ab20fa2a241c8687716e3bcaca261cc9e8b327c538bf12b2263bc9b8bf16613e818ad14629c44a4e12f30c124c30d26394f22a594a493114f40c970ae0fa8688d95a1cc9b8512b22cc518891de2dc46ca70a313b1c4ab06909e44caf90717e1fc569166b844c8692e2fc4f8b315a144449652765245383113112e499d612741c27cbf27a1243b8a3106594a486b9662b44849314e12629c379650a2448144539990e62ac2487f1a4a882893eb084b89314e3090e2e220ea89611154c42fd1b09744c5087311b0e6434d711b0fa2844f9860fe35c379562261125593109f24c1a4d710d30c27d273bc91)
(k 8 25 0x1170b7a2e778ab27646c0912acd323649c51c4f8410922ac691964bc0d25fa6248458498a6e12d2455116e10e5084c51b1566b8908771964b49d88912627c929231d64e42c28b8f2434a88a131ca70a39d68384f4a726e31d5906144c1dc5189305a6e44f865a2624234835c695c4565650bf1ae818990f252415712634ac2308c72a650c9191b27e45ca48a4ac6b09693225c4518cb0b23ac4c9512b26183492149c21a6592f13227c2b8731611a42366192f24c46d03093206a9849a0e1969b8ab0c344c2fd21244264349212662446591714e2b25b8959a69d83495703b8bf654518d70d732d1b12f24cd886ba921e432a6ba062a24bd99097aa2a38b78c368c5b86bac64fc30cef4c515)))
(br 76
(k 7 35 0x13109895a51d0321a35ccc93f404a891b10344c26e98a2a49c0c298a7a4b444853926524c7055b52698a4ad217d5e4250a895a188858fe1f45186391b21649c6987a16e46c6550b3943ac8591621629234b7a146388cf166062ac891)
(br 172
(k 5 14 0x1512462ecb89492264c44053b10e35c6c4c324e164b292d)
(br 40
(k 7 25 0xb097616135ca9a6627c544c72d646c2668991b3bcbb12128c43863a021ae4d85ba2e508654b717623c7793d22a4cc498a30de6982a9d60e52665d91549c45ccb09116e1e4478cb0a627cb31012fc988819152e64ecb891725a21c4d9270c217e9891632a928cf)
(br 93
(k 8 25 0x11e0c3584638bf156308d4a9e24248c9c88320e539272920c323d3106125c242184109656a49c8432a6654eb1123482366b93125a5549c94922a224690e44c44a89705a6449984916423d710a721c2a86f2a20b715313e57c5591b1224dc53cef1f41cc4f96523623c778ab5e4b493944c24c5b8c76a421a3e9031bc2e62b51310d10744d2d27a0ad2668993d2863bca49394bc27a28cc74ac133585790b64f49792b29234847a5ab98432461bc5192f2a64f4a89432e2908918e610d4b5272c620e85857cc746cc30b89954343f96324220c598ab26e3bc8d9335ac49c2a240d9530c558731124f43491b26e92824aa792721658cb9841ac24844786916346cc30f62ac5453d26e224a710b05198e2ac7d0ab2441a44cd134b44bc9e83b2864dc9387f0ab29c25eb792d2862b4c346c30c9291b0fa77844ca898646d070545135bc9e9490479868d93729e2e2929530ef49c1f4b70d22a9ae5088b)
(br 103
(k 1 0 0x79)
(br 81
(k 7 29 0x2862a98620ea38b72722b54f2be4fc65925236202484698cb15a4948da762ac3f8b326e58c958868b749ca10a12241712848d9ae998919271124f44d8d716e778284839434849287f1a62549591b13e58c7793715632c930594c32850b22a3ac49d31)
(br 69
(k 1 0 0x131)
(br 72
(k 4 11 0x10121a3bc4b9371121fc3989b22635c42cb3)
(br 74
(k 6 24 0x4049893f2924b48391b10e568732a244c0c89331c41c97917292434a9844c8ba0249c8d93f22a21c404a1126638972a261819cad0e62ac8b96907a164499512162dcd70de12e9987f0b70b731c7d1121c4598cb)
(br 60
(k 7 30 0x9b931142d495110e0a791e53c2a9862f29f89f13129c968eb6a4378bf29263937137234b093b2a66f486a020b734d0b0ad0898af97353cc72464b42a289a5e4341a5374048d8349d618685869a6625e9885b91a49c7784397eca86996632c1a4e50ca94e4986389b1fc30ca49512628a889)
(k 8 36 0xca9672964b49792520e53ca49512421f49c98e61821cc70ca8aa2dc692561dc4ba9e0d28990d30c5c46f12627c208188fa29e21a4b84129c34cab0ab32c598bf0479424688ba76808590ad22446c96a4e2360c25689321a41c898bf1566b82dcc739446d3104fc2ceb18d728e478430e615cc7262104448bf1a4898972a221c9389319c23418e699232ae52c9293d24e5b89b1262cc558fe0c320e6991726e24c538b31ae46c1cd6329240c4d92717e4c465a160c32853309f98e17f19ca995f2de3bca193f4844c5012a259430d6307749ca489310e44c378591662fc99a2a0a7a6206706940c2988329c61a426385913125a25c732164cc49824c692f2ca8b32a275871)))))))))))))
(br 93
(k 0 0 0x0)
(br 76
(br 134
(k 7 29 0xeb4bc8b8499de6193b22649c524a8b222ce544d711526c5243d24424c7312a5a4388a8a82284b51561425b9650bf224564a30fa514539010515472548391711a654d084d2f25944496923625c209152b249c928450ca638cf)
(br 90
(k 6 18 0x14946c9288b13627c6855342c505330f20eb2fc0f4c3244b485783f89346c4f89b2263bcab8d710b30c9da620bf1ae85915186ac81fc732dc30c8d95716e5944f927276be830869aa24484995603192646d310ca2b4c7)
(br 86
(br 80
(k 3 4 0x63889404498b7)
(br 114
(k 6 28 0xac86144d4f34251cb88d72965749992b2ae3acb49792825249e8691862ae5b889a0e1ae41c932060d25a431c610af245170b719e9385155122423ca714118e30d1b)
(br 168
(k 7 24 0xa28c9ace67831ad6678615145388967426893093664a496725a8093d1034cc2ce678c30b235230a2a0324c499ab20b74c4448ef1ae4f4998bf22c1442fc638b711a33d311160a86a4c76d41cc0f53115e564268930f21686387912646c410af1564882dc7711635c6791342c24497)
(br 128
(k 8 20 0x8d149184be8af28a25c0c28194915e33cc72b2224969b53328a8d312b42c8385f13e1a49d8a90e626c2a45f9032bc2bc930459226184dc9145c34cab12327e22c438692b245c898af25a638ca18e48c8b8d312e4b4ac8af12233c2446189713645c8989f17931c578cf2764b46536a0cf2449691503231c538890becc8da25e41c4bcc312b42c43889a6e27ebc8c725a48c8b8f20b744c8190711331c1ccc329e4b48588924645c41c8991722a1b435893112194578d256495)
(k 8 30 0x17f42d9110e4dca391507a44c4d92708a0c44f8950d3504778a095e5a43c8a496e2ac2bca712e15e6b82fc650d7226229520c24488d9152de3aca480751b51c9692b2b245c839130f2144c898e27a5246995528e24e31c44a2653c9191716e0ca4f48a93124eb38ef0d741c44d330b71de4b898a166784547587315635c899234c4e496516e22a638a926622a2464899e5f4da979061922c88950544c4578439265045b93b13644c194d70b71cc44c4c4af2464eccf0488af1948a9691d629cc32fa12255825ccf31d71)))))
(br 89
(k 5 22 0xbf0e644c9311e1e43d94925a504418ca2544f92b1ca5448090b12e28c778eb0d72dc618d3)
(br 85
(k 7 32 0x19e5b8612968b8bf2364acd72a248c3f9032623bc0452dc4a96f24a4cc2e8511251c4af22a46d7330a2444789310626c83952544309031168986791b22e40c8a8930e24b8839d628c0cf05b404a911a40c45a26494505171314ec1fceb0ee1152a4931ae4f4ac9510d2394c70b734c448a7)
(k 8 31 0x5398e05d40418a2a11540cbf10141c4051709f5642888082298e38925276035a2680a5a0bf4042fd312764948b8c24f448c8ba6615e30ea286b1ccb72766a4a9a02454998510c21c40b6a783795e6398520e8992727a29c44c9b17e6782e28b92531c9305f89ba0235c65244a91a630c41c2dc49a2649c19d1519e0a298e4c45ba264cc5383faa234c938c31de57854a2e1ae34c690d7564950670cf17e6b841a2a4f4aa85f92214e758639464ac19c930e6544348d31868d81ae4946b22e1fc9799306b49c1685f2fc3488d94e4544a9570e61dc6989314633c254c342c4482dcd70ca33ca88a28c72d2565131d640c8591b18634ce5))))))
(br 96
(br 128
(k 8 30 0x83827c44a060e441c696549f86137a1aeac854d1530c23d3309ba26578899632ca5249f9572665b844d374c416e4dd134344dd0b1071074ec8993f1d691883a5621a2ac9092b0fe594919570c242c6b90729297840d2115e1fca38ab0c25646b90d0a92669192b20e5f81cc49a6e15cc995726616c4b849abe47835116578a119634c124b72962cc5482bc6919422627804c89196398a92fe57c9786711641c5f857a7e52c698972ac4ec40d1310c2dcaa85524652c6b8d31164d824caf276be8898ab24461858c6b8b31a68a8b717e25ca794b2ae5bd0d099a262b26b94f24252c9f88992255c7f18911326c5f8d72f20841c90d18517)
(br 85
(k 5 23 0x2268989325e4ec9b85325651c5684da2e224359334543084500a226aa84ad3b4f444ce52824947589f)
(br 155
(k 6 12 0x22515455271f42fc499163bc42c49a2e206898a488b57c5753b086922544d08391de49c4f95e2b4498b335c548b71464ac4f9315041aeca93149440ceb)
(k 8 33 0x1a50fe1c45984595e6193b1a640ca58a91362cc4f8b75249195127a4bdbd58c46c6b15a126899792ba161226498ef25e48ca588baae4ed9515749c4482aa42276a9835d7115a4ec2c289815e8b9ae40d0d2424949591b24ca981ae8b8e640ca991b22a978a909325c45cbf11353c918549d622e5b93f24e12358cef09132a23c508d699821a54c8aa6646c9e88320e084931844541fc5c464cad106394aa92654ca78eb099b4254d1323c248b71162a6a8847a4649493ab224e27a2844f89115228d0308f1aeac86b8b60d249d4904f9423f8b891524246c1f450a2e498818a112646c4f54d30c25c50a2606f29a4943194f22e6b89f1464fc5f9968588a88a9ae0e43095f282494ab94f07f49c7793b28e2169ea621261792bc839ae46c22d1309621c4b8b70d61841fca91592244d92324e1864f8b89062b4c7))))
(br 86
(k 8 24 0x14948ca71ca2069986f28253c4b86315224c29caf22e14e9397e4ec49c3aca72dc4d830a2616e5082fca92a23945993b146284579ae048b2a122249132621069394146c3288b0911cc23ca13525648086b11b20e48c9391315ea998613d46c8390b26645c1bc8d8652464881bcaf21c418378a71dc1dc244af1e42445109112e34c519074044d85486f28226eac8452623982cc931842a48f1566783481bc3d94e308210d61e4bc96510320ea8853ab2144458a131c17e35c1a4c712633c6110e2bc144490c728c202184a59512064548d88724e3946bb2a28c531521172bc5f91324e31c7285ba76ac8308de1e489)
(br 84
(br 152
(k 6 17 0x2695d454a70fa5042881fd1340446c610cb24c32d2b2463ac35d0313d256184c71155244848a97e216a7925)
(k 8 32 0x7d45d6113e2541299e45424429c912a6535612f224caf1132b21bcb324a6b86ba5e19ec28678a74f42448991724a52499a4e12295829d592242269ba9e48c14e5797e41c2cc5188b0fa44c1fc7310e16d0b0a712726e1ccbf26644c5589340c0d71f40fa559961bc2989533c8184894e0fe5f92324a41ca790b5c433c4dc85a4e9085788d8b32b2494a792306b44c2885312a6790320e2253b0bf24e4ec611150ab0f621c4587f45cab94b26628ca99210d62549e94f2064ac4988314e48c858b31372fc83a0210124446c559ae24ca10ab03e82895e1bd3f2ae52ccf27a2022d8b314620c439530e549444d2725645491880a4241c308a10fe2b22029ba1629c5f96e054c99a02008fa55ca493d1662fc9292f05142c4992120e21c5192307d0c28191b1424782166b92b2429b8ab16624c8d859a0275851c504d713e538cf1264f450939256144c7))
(k 7 24 0x8985798628c9f8619de4bca988f0614dc5582a9ae49472830ca72cc4f48090b0fe4ec8990d2962cc558b70561cc519960d71548d8af31c1166391b2a61cc9b8891372bc598e510b2dc99a4e15e30c6b90140c398d3186434938190da20c4d89345c5585796615e5b880a562029182dd0124e838579de26e2bc658c7166898618a31ca49c6b8cb116858868c324595)))))))),
(br 107
(br 139
(br 130
(k 8 25 0x40ca589591659cad852ca18d522d530bb6d56d2c26649289d2de43c43ca5aee604ba9630325bd29e58c929992fa3552b18a5eca58a511e31ca39034e44f4cc96b16e5f4a38d511e2e4b098129253c4e90f2de4acb1a1624a97863aaa23e58d4d07f2c613e5989ea9642cb288307f25e62cb697f13e23c932aa29caf94f18650c06142c21cc31ce294294bb4acc089e9965aca7a1e29ea38c71de40cbca8a0bb0c732c4789115643c9ca7a514e509d13d1b252d0327231c5b94728a4bd3f)
(br 158
(br 67
(k 7 19 0xc327d0b1aa24430c4993a2ac598559033642ac732cc612e43d8470b622c538910e62e8858de196494c916e25a7983ccd918642c5ba5228625a85a1e21e978858a59169586c89318a53c4e8b496e5541cd2d1553cc5750b09316e3069fa9628a31caf98331e4bca9ade0b924c638c318a2757704f16f43d3b0a531e4285b8c313632c6394f51c24d0334c21e858c70c740ca9)
(br 46
(k 8 23 0x1842bcb908523c1b25b8b91cc4d86c8a72666186ca3e0c9364910a71d43645992612f5aca39330b94a50b10a529061ec398349262bcb902f4a41548f00262434cb70529a624c96975116624478b70e630894a722441cc479b251c23c4ac550ae5dc4896d14a2cc9d8b61b22449ca9a5d8488730a52ecb991f28e3650314734c4686d0e620c45869a1627c3496d27e4e4a70a730c4d81bca50da49840c9f94e5542a8ea2de21434c9920624cc50a511a13cbb14b53442cc931c16cbc8a712222c598c3192184859aa28a2da1e4d510a494d48b91662545b8d916d2eca9)
(br 100
(k 1 0 0xab)
(br 60
(k 8 20 0x638798b4a86949032a62066a90b13943c4e4d31694949794a6399639445850d2934c5b8598a554c57839a562bab08579aa16e5486288f9aa8181a4b72756d05ac5bb625ecccada43c52d2b1a6584b78415342cc699224cc5746c89d21e13e9690b25e4ac5bd032a658430d33093244274d34ec13c6a84d89921624c4f86a8326385290a2a43554d0c523c48830c931cc4eaee14e1664bc9492d2a6252a58949aa4ac72933294398a916e23c3549505b90a2686d16518a2bc4d87b27545)
(k 7 25 0x1764e4b7b1e2e628a6996e1a6a782ed8f4ec9f86c91e11cbb25e43c9f8af13e1fc3647313b4b452d2905534c2ee52ad2252584289bd2661b43988d2a69c8d50479762dc99830a7634c598d92741a62ed770e62dca394d0322088506911a548558558ce1443f90b13e0e41047b0c52640c88f0e51bc4a54716e2145489d0a935422cc351430c5586f24427e1495154b4a4979471455bc9da9e4a89d92b2b41bcc7)))))
(br 151
(k 8 25 0x15683883a525d85283996e69a8aa2afa56cbd894a96214ba95529a1d52b1e625a2eca695d15a5b44894342c1769492d152554858b31e63951f12d0734a47911f0af2c69489910a4ccaa98a26604992a9588d1e61d5290b734c34d2d2742ec558f323c4acd513314a25a184bb18a3944e97205d2bcc912d17634c9c8ab31c9f8a28c49764ecda9431de2b4a79552ba5ec629531ce244528af2b647c9f8f349434c4b5291b22b4628e727656c7993f1523248f90e3324e50f)
(br 146
(k 4 7 0x12918a0ae8587525a594ad8a9)
(br 167
(k 7 25 0x2a45150f16532c29c4588f2ec57887ada665291ca10e638a59e62968590713a4385d0ea394628932f2594c190721e294a38b918e6997b061a729f843a0637a58cb794718e2bc729033625eccc93f28ab095d276554a6975)
(br 193
(k 6 21 0x21e256b196b2ee5b4a18c914a4fca384ea3e2da6388f185594a394958c5bd4518e34cad8af2da5fca188f27e47d290a2a96778b2a76574aa975)
(k 8 31 0x959a651c569552b62446c885a5a0fe838e51522ce1321aa9982955313a6744f8b759ca6a5626661895abe11ea38b3afe2a64e56d2f216e354948c356c51d731773bc5d43a90b2daaa8d084e9768f8a2ac24a8c727e40c67c41cd95144ad651923545c8c513631d4911e18a7784ac7959c5686c8365494a46390e2568f883a166d4a38948948a292a0ba6c97529a126968b90d321c64a5651c2ad070b942c6383da3e3958511f11f12a959072bab9858d2921e31c31d0756c11f21c6ca5a3bc9996b18a5757904e96325251d392fa31ca98b932a394ba95d21656ca69af584515550791552b45b88fa5634c4ac658d351c4790f12a5144d9612f223e7795b5b45343f93325a5e4aa89599642c6996d2c25d88fa7ea582ce6c955254a591f18e9d89485686aa564a4bb8bb2c242cad97952c9989c893192a289991f2fa2b45c8c728aa489c8b92d24fc4a56d6444d8afa0e574aa94d2765d543)))))))
(br 135
(br 150
(k 8 27 0x2d621614a9ea7636428d6527256ca492927e132838ef23e534bb84c8bb54c4ec8716e27a50d7916b36c15b2a65d43aa7a6496b1322942069e97234c6c8af1761b61b69596e0bb4acef2861762dd1f25241d330a28b92da63c3d89942c5d8d914a5ac4396329a4fc948ef20eb382564e9b621c948a520e47c6c93b1263e8b796513b1762cc5bcc9b0e2646d88b2c6a98dda5629d3314a2ce69812c699892565a5451321d50b14540c4cca9aaa13b2ec3c98e2669f9394f4d18858755ac2ecb58752aa2954913d153294d91631aa5154d1435e457cb2a0e17624c5b9a32f25ac85957266525290db1367785c95f1912749c8c72865b45d8cb20642c94a3e618c98c90db1660aa5b9291322e53331213a6c86853334cd187d2d64e52f)
(br 148
(br 131
(k 6 12 0x18612a698a992b4f42956705b41434d2f0e29995b1364ec178bb39c31c32d331bc4cc308a95e44ac8712b63c53c604a91464ac4c8549ee1f4db)
(br 119
(k 7 27 0x1b665d2b0f229ca49811722941725152b2a666cc33324e88b14e1e4529812da8286dace1764b93b2ba136548d90db2bc22c538b93dc638439a628a4fc4b8a92f22ecae8a72964cca30db14b2dc53d3b1a65982ec9ca5652d1f)
(br 143
(k 6 20 0x6a94b15e55cad93f27228c5d8a509eb0a19c6596b4ec24ce70659665b8a7a924fcb4939624414528bb2eeb298127621c4a8a33425b4ab99331e20ab5a5616e296858991dc4ecf7)
(k 8 24 0xc3054aca4142b981061a0a3989936c3153314e0ae1bd4145da9e5b4269810a329c998a925e5b8548c08a7a0a3988220ad0882b1e0c35249c92f27616e2e89911a2923a9332d2b58628c09390c228cb68b0b462ecc989cb0e6644e58d25e55c9fa0a654b493315454c9794b2160d2548af16618652c24d4f1524cc5792f2dcd50610615b45497220a146524c32ca4e4a5852d49176a78a5b0a65461533061ad6b38f725e1052dc6a42b9332d655c8586d0e624c9f9863dc5784e97663cdb0b31aa4ca8a1760794bcd30bb25c6a86995e5299642c6c89d1362cca989d9521a6278730cb25cd38aeb26312bc84c95d276978ada724fc32d4b25613a53c6996e29e5d8a59ce10e10e458a515e2cc658b714664cb18c2b061269f92f256264db051a564ec30a519b6364538c708f2942944a9a60ce8583d8a31b2574699764fc366b190b28a5e424da167c1d4698d91722681790b36a32cb730d3d))))
(br 119
(k 5 18 0x36cada565dca796114e50c8285d9ee57c2ed3b2ba364598d311e31d39)
(br 71
(k 5 9 0x53a162dc34d330db32436c9b0db28c1ee6d8de2665d905)
(br 99
(k 6 20 0x30c49a76bca862149f94e61ca789d94a20cad8a30a52ec30c8b13627665a7a5ac1ee4f51f4e44f50310b136698db)
(br 170
(k 5 16 0x354a2a564cda12a657ca592b1b230c4598f47c1866a9612a69d83553336d3d3025b4b5949)
(br 174
(k 5 18 0x13b266598d91262ec30ccb14b67c6986596e1aa8587b93b5149c8b98d536c35451a062ea4da7a534ce961)
(br 143
(k 7 20 0x29c5289d2963243385c9460ce458994f4bc93320626612b2762cd5314a61895a0a1728189e99229c9305b52b146a99052b65b89993914d52cbd95b2763dc728a915e294571962965a50b2d60c7a7a519332ea1bc4ccb715342c57c53a0a27632429d0b20ab286a4c312a414b584f4a5a72b69810fa42ca98995345285995e3dcd5030d8b14639c61d3b0b74cc818cb4f453c8193319642cc914a5ad49)
(k 8 27 0xaf89dab65a4a59612ca13324c4d9031a62ed530fe25662861b0e3644ec3545b897ae6364738c34cc81852cc35949d10363c5a48713322c1cc348af25e4c82063254529252c9da668585a4af8d52c259c5b8c9a161cc9f95b4aca706aa565cc6c93b2d2a684ec14ab794d30c6c92f4ac2948b296b184fc54b0e52d6d0b7a560c1acab09bd13d50ca996d292174658b59ee57c4ad4b1611f5451034fc685811495dc27e9ea9a28a8395b41422c5db462be54c9f94d1aa36cab96b29656d790a4ade5946596d29a604a5a9e9e96d2c262c9f94b37a5dc819432761a41b6b295f25e54cc59bd2ee40c9d9aa06f4f49114d18aa48710a98c31532da9ea56276bb90329630ea48ae56c4c89e92f1cc5354f1533645947d12f2945158120e28a25629a4f4bb895274d19b51aa40cc88d914a674bf9612b6604a790754ca193b4cd39)))))))))
(br 133
(br 166
(k 5 24 0x9929d6316e8f97f0fa524839772ce55cc093b3465e46d88f29e4bcb097d2de57499945)
(br 146
(k 8 24 0xcf972a396332a6643c9532524cca79610a1a9ebe82a66daaeb48959571337255507d2d253d910799ee2ac910db60c8f85a4b395b29ebb955183266525572c6978b3a0604597651d6319950d0504e87baca9688b1762ac6196336a25e999292a640cc1a761770bb52464d472c640c51d534b457d4f0c74144cd612529e8a39432fe5f4a79332de584a99910f21f49e92f1b6ae83793312e2ec6998312f2dcc392d2be5ac4985b8f230c31c9694f08d2ec8187912e6d8628d309a4a4129320f22066d8874f41bc498bb1b627663855996176969ee27a2acbe8db1522ec629830f2458548b32064b44e9831762ba558c31c436c1f9471967149693d32a4ec559920c525c4c8c78db12f29c438f731c24c7103f15c488a388f0a727c4989134c31cc904f952148598c91544f4c313d2dc22c0fc570c62e44896f0e24ecbb17545)
(br 153
(k 5 19 0x14f28aa492f33255cbf98732260cb09651928395f12d54cae95528e4f4a593b)
(br 148
(k 8 26 0xb94bca786134d2b15231cbc95b2a62ec28a4bd2b13254cb09ee15a1524fa9629e478638bb30cbf8a595712b5acbe9812f2af824c618311a6a28a58f264cd298d30220a5cd5712f68c51462afa296bc94352428a6dade0aa2a4bf95b2a61d46196530e5dc29d634b415297aba25e53cab9b34ec5b4b296f25a574254990c727a52c930b92a45da3e12652c2e4c715636c548fa03156f55c9ea5647c314a29050db22c4697627a4ac2de9596b2765749e986d586c86d9763546295d2d2c08b4b321863546d8621663147908b14e30c4388d0fa27c4c8cb0fe2b45c8951aa1e5630f728a1b65d95212f574c713d176968de18631c438619b64bc4c87d06d2b42ecd90f229e3dca912f34d0718514e30c6c8990fa354549050fe52cb7)
(k 7 31 0x2a631cad24c648b7156244a9a3e0ba5383c8fe53c54830d1f1bc40c2e8d522d3d0a9a96aa96f16341cc0977029d5d13e58496a7a60d3b0ad55c4ac950639992fa54c4e8ab47c468a733e40cb787f2ae574c188b2ec5bd6705da5a6d8b79a61567b8ae94b16b30c4f97f1ca59c8397729e3dd0515314f3dcc996327a40c628a916e2ac4b47b88d30e5f4d3176a289689d98e1f4629552de5f4a59051ee34c332b5a8a9788f)))))
(br 157
(k 7 25 0xdb5ecb189723e5188f2ae6190315e17658d3d1734cc3c8952963169686d9ee11f28c1c4f732c314244c312532c968389762b81b649a4a30c8194b25a28cc712936439c6d9390de1f44c95319231c3da5e0ab4fc9c9730f74a4a19532c655c8192d1b29587b92b3550714e274798ef)
(br 150
(k 6 28 0x1252744389930c56aa62dc55a3e4cccc9571a62069580f651d0347d752ca28ebb855a9a1252ed2f1992542ed452ce3dc6d8f314e364948ef)
(br 166
(k 6 20 0x2de32c5d8ab0b752c9c882b22316959550394a318a2d68295540c52ce7132b68a1aee296c08a596b68c4fd790b4a065e4aa95b28654cbea9255c16e9e8952c6998b68fa4bcae8ef)
(br 153
(k 6 32 0x4bc948a5352614ce9611b2524aa8a292234cab92b3021564bcf712564449587192163495391295dc39d3d1aa838b312a3cc4e9732be52c6d8ef)
(br 151
(k 6 21 0xae87b9a636c4899531660d070ea274538bb16650cab91f1e69288fa9e08fa4a39c7789914e2dc6396b1362cc5d8db574b494558ca5939)
(k 8 26 0x2ad3d09d11f1f447cc31169f85792e62c4f4d914f524539e66049c8db28a13f24c6d94519239457836d530de414b9836d250deb18519862aaad85ca9e628d941c28a56d072ec514c71631471254a52b3bc2569f8c72aa5244b8bb5b432e8f9732aa5d428e928db132654b596d4ac414e712b53ca285152b59c638d355c4a42ba828b68f32ba39cc098627a5d93947c5994711f32c654db18e59c6994550c4ac57ca98ad9724a45692b292604f32d22ec3cca98c9166ab8c0a722526549f95d2d2554478c72be56cdb1325144ad471a67b817695894996828ab13251cb68d52aa31c7b8ef272a584fcc72e5530ce32c538a994357430c7306f27430c598f2352b484e9e61722a53f1632be32c2d92b316b785489918e30cd547c73a7a6044ad772ce0a9354a597730256c6c9670e662cb09532569c88f947256838186b690514e604a188d2aa324928b69e62651f15e4ac7394613a6d89f91e51503)))))))))
(br 157
(br 97
(br 109
(br 135
(k 7 26 0x1634ac3e82f2e65ac4b8c706a51cba8a7aba1392c65a8bb41c574bf9755a42745d8c50ba5a4baa9228e2ed452aa5340de41c699634aca794b2ba64c8194d0c29e84e8bb3029185d9294b44ac9b0e74cc21a4ad7f2cc12d2ed0746c17695923236346a385d85a0ec6a87d2de2bc7393313a31ca3129129314cb)
(k 8 24 0x1070d3494868bb24a1c69695b27a4a507125246818791162366991e21a52cb190323629ce714f18341ca69452e652c738e327a48c69afe1c62be154648ad24a6388b2062ec6f0c2a7a29e48c51a1a4a4968b31aa4e853823cbb18e8386b08740c53c931162d4a59af2da39c698be24624a39d1b2bc236c396b32a53c569692b64b451d031a64e4abade05da7a5fc29c96a4a07c86a0e18e3c88b29625c698af27c58c868aba465b46998a0a2926324a69672aa56cc38510c26c44892d41c719232062724b48192351d3f01dd0d2ec949572de274a58c51a64fcef0a7a4a3bd3313f10d12629c59a522bca78d32de4f46a89d1c63bd2b))
(br 158
(k 8 25 0xa793359d03256244a29432a62ce14e294e72f626ca58b314b24aa789f2e64aca190b1a664d17147354658f3574cdaf64ad6f17f53ce79530c918ca694b2662a68f85d88f29647c5989f13a5c8cdb261664b8d528e2569690b19614e51cb692d3cc14e18ca6a861ac2089729660cbf8bb1661b28f8d52166387398722e63c9689326681a1e0ca8ea514625651e6878d51b2294d088594764c5157f18e50c9296b4a451414e2ed4530610f5152b30e14e5594f29a54d031634a48f8d5053aba5a42e97b0de5142952520648ca698e14540c49965132354948a730664cad9634b421e5850330653ca98d52c63253314516b4a46a8e724661c559960c758c488971164ccc3a16838918bb15e4cc7989d25652ce3)
(br 165
(k 6 23 0x324ef246246a791f10d61c59d6315a12ab983593312a718918e32ca574b0aea123434948b351438c8b8ba2528d845cef4b49f88fa1608739ccb2ae21e7987794734c3bc698f221a51903)
(br 82
(k 5 14 0x59d2d10d4e48fa0e3cc5cd491164fcc19691a645c7390f)
(br 179
(k 7 20 0x4344899650ca289d14e5186c92318726613a9291f46c629ce0e758c9f96f4ac46c919c611b41c639571c6c7828d0d1765bc6b13924a3c84cca325231d0b0e725648d6b11b2c62aaba96928a4acb795727e48c1d485a524a8d310715b48c6a94d29e364a391b40c2ca7192921a1b2658c924a1968595f2864fc9596f13a29c699034b421c5d899a0e778324af1a646c8f8bb26617634cb4a8e4b421d0b0d640d17)
(k 8 23 0x25a14f43c2ed071841a8a48ee4fc434ef2a6354b496132a13341d450b7a8e7388f86596117247c29ce718a24aa2a0e50c5152b10731c39cf329a23e9c8d311b43c6c90b07d14746cc907547ca288b0d91444c9ce4cc9692b0613cc5d49d18e314122ba92634c85a1a5184b4ef23e39c9fa2e24a39cb286131a274628d92c218a495452ae146698a29de126718a2b8a0e74948198d13a3146c8e32c2d68518a2a0643cab9171de53c7191f2baca8518f29182e50718e3549590b24a5ad29))))))
(br 87
(br 134
(k 8 26 0x21e364b794925a4e52f56c5191f10a4a42ecc5117254998991561e4254629c613e5a8629aa06ca6628c45c8741cb7871a3612a878bb32c18a4a8b51233cc5989b3bc4bc838d511626c648ab21e39c28d2324a32c7791731c4bc918b50d945c2950f34c32d3925a354aa88f996654a29925742c265a661e6c787994e26ca38659c62aa468a3a5230a928990cb2d45c845cc539c41c0e66491a6c84d8379c6324c70b09924ac7387b28cf71471c626c4c83b0fa3542ec538e31323553316a1e46989695529249473a5e17694873871a3663897a72176958cb0c712d2ed0f0659492364e4d513328c4e4c929e2744c8a798e2ec1dc6495528a2ed5d1854945bc8d3dcdb)
(br 146
(k 7 20 0x18a17345c4f9ee274518990c539c2ae48cf731c31cb90b798a39c969733164a4a993323632cbb05da0e47c63a5e2cc3246385d10e2748da060ef45cd30c923e79aae31c3e9471562cc3dc771923025d9612a64fc7394513656cca92b25e4f4db)
(k 8 38 0x19231d0718a2742acbb10743c4d8baa46196b49831165cce896d2b651caa98b17226c45d6b2c212360d454ac3144e8cb43c4c85da5246c6395d1172d454d4f05391732d1f095a2e5545a95321ea488fa6623641ca33dc45cb312b4bc25245c5c97623c5591b16a554639ce2b63bc8d92d34c10f47d292aa5349588725a79883847d1b3dc4a92f2ea236c892d1475b448d5529a5144a5492567183161f4aa94d28a958d343c968cb1c631cdb0e340c39c25a5d99234c6a8ab06a8b3574a38973cc43d7f06aa0e2667999613a6d96f13340c4cd6710f28a9587bad60b9a465bc6a94e5acc70ae9ee1769689992b4bcc19470e748c324b306f41c63891a060aa5742957334d1704a4c686f2a6ae903624b594d22e5d43252f13a4cc40d6f53c31c549c60d52668789d17220e4f86595654c48d171462cc4c8a998e2c67196f47d3d)))
(br 77
(br 134
(k 8 22 0x7948d4b24a22c6985d8d310e2e45592546c378719461b23146992d25287851cef4cc9581925d8d352c62a2e2662d696869a1e41c31cbb1331bca789990749439cc525620e12e23d3318a8ba5e14738d0b0b697639cf30c715643c6c8bb32c0993150f20e1c42794d07396a958f31223bc998ab13a2cc649b61845a94a3cc7393912b22e2d4c523642c36cab0559b64e8858c5256a386d8b51724b89109311e39c4584598a5d86993e14a31c2e8db1724685c9292722ac629aa14f2ec6f1b2176234558d908f2d44599612f36c4c8b928cf7)
(br 146
(k 6 21 0x1a66993e29e639ee18e9492d27e27a31c698bb24627ccb0f618e818439ce206488b316f206649330f71924e88b9de3cc21c63a3624640c31c9928c3dc63a161ee30625c638e7314db)
(k 8 25 0x838f716a4b44b8d515d32c599331a629e1a679a7a1ed2929a5149c845ad6176838a30a6a9e6d89599227a22cb30fa1391765d45ca5634cb50a29ee9684b9074cc1925d8cb25a1e4438db2722d48f43c41c4c84396a39c42cb31563552f02945d8cb1b6918b31ce2a483aba20e81869a5e524a687d16a4b4b593927e638698db1b24b45d9de1a618a20e39d832163dc5b52d10b192d7865ade1ec4883dd5d1765cc3b96f2ce4b4d30aea46a78b78648d32ec62a5618a3dcc790f13a5cd4b4f450d4d0f715a11e5d8c918e9c8859074cc42c7396628a41c738ab1261a6a39de8b841c5a94560cb187b266524b793f1de5b4978a31a625c7390338c31c968990a798e778b32ea244698f31294bcaa8ab29a20ea18a31ce3251b)))
(br 82
(br 134
(k 8 25 0x2661072ec9488d9c631499863b0e18a184950c722e96a9629e45c870e723647c58c9311b38c4a92b25ac18a712322e514968c727214c9590f34c34d25052c83a72638970d343c798969de31a4cd490ef4942ecb19ce29238d1b1335152f29c4b9252ca57ca58ab1e648c2c65d92f3bc21e6998a5bc648cb13223c306878bb29e50cb788d25e34cc712514c34d2b0bb39c2c663883a5a7185146146c34cb195b1aa2ccbb98311e3245393930e2ac658968972d53312d26648c878792561632ecb50c735431ccb51cdb06f0e6192458c71631720631dcc7196428538cb23412e28a6588798e47c47ce3314498879721a64acab073a565749785b29e46c7792914563cb18e320e29c9297606f2ec658d34b46110f06119525c6988f9c60acc51061a6a98932364a44f92d1e405720ed0895916634bb0bb594a7925266354910698a719627c638771329482edab494184b92d4f7)
(br 146
(k 7 22 0x2d4cb46cb19391223cc1bcbb13e2cc1ee5d9de1ee6982acf747c1785327a4ac97ae639c5a54f0a61dc5689125a56c5a94723e54c4787ba3648c31cbb0c51768186996617677a2e18e2ec27c6722e06d98eb99752464983d8e259c31d3d0629761ecc188326654d2f0c72e4478658bb25c2ed0311f176558910f721c73a0e0e745c9688b1964e4ab93f1b61768d8f320621cc9)
(br 141
(k 6 16 0x22e838d31aa674c68b315a5ac8721d0710758c932c61ed1f0f7364388951072ac6154b15d4bc47cb31e618331c389de1c623e25e7198e5c8879a6948c9)
(br 113
(k 4 11 0x24683a7a4e4998a725a206439491de34c5992b)
(br 139
(k 8 24 0xa29ce2da7b84b4478c73dca49455bc32cd52ba20eb095b29e23ea187ba1e1ee314d30e72cc39d0321e1bca392d19654c3889f20e6394b26614e32c499661b273820e63a8a628638cb10e478b79532d24bc9592d2661d4498ab2b4514658f71a61dc4f8e72a65d8a29530bb39c599920b334c54ccb18a4ac4bae611618a6393323e324558b33540c734c5bcb343c9986f12b39c5587391e5ac7290758429c458c923e1923b89f20623c838649ce0d65983790e5ca7a0d33dcef)
(br 164
(k 5 16 0x3cc9492f1b64e4b99072c25143e8b5039a525149ca56252b594343c818ef)
(br 162
(k 6 17 0x5749792b0ee5396b0fa19614e6392b1328384ad0f39c57cab097aba598b59b62d6365390878d32d69193f584246b592f40c2cc91a6625277967)
(k 8 31 0x1765952912a2529e8710bb47c36dbb48c22c5d8cb62c6486f16152c4389711e40d072662ae95831cbb2ae5a4439332564b4b92de4fc978b31a63cc16350c32cc5aba23c9f89529cd287110e3cc6d82ed3d0e221c4c88f1b683867c838698ce52d293165bc4a51f0c2252129030c750cc516d0f729d3913d4ac4ac6d8d35ac22c799921f40c61bcc72cc4a53316312f4acb50c713d4a52d12912925a27c8f93312e1bc3dcf306141c728639664ac4cc95a069e841d29604b943c20e5d8d918e22c5a863ac24ac3e9ce17212d43d8f23e3cc0c8b315a58c5a8c925e7784f4438c911e838cb2c25bc6c8d31ce3bcab05da3e2cc43d2f16a3bc9692b2722ad5302d469aba14ea782e5292cab785cb4a60453c972ea30e96863ad62524a94b2661a69786392b3bc2e4629e618a819430f747c25cc912b1de59834cc54e448a1e2acd5))))))))
(br 158
(k 7 25 0x9190b085ad2574999761ecc510e214929922344c82ecc927c2ec1912613341ce336235439d030e72cc1ee878e70c50c539c9290329c958e33cc45c95853c9913a14e5192b0f62ed0f2d610b20c5d96729e4cc43ca74bc598ab1c669842c3d9a651c4792324a21c5589d1761bc4f8e320e47c45cc92441767b8e32a429c42c5da0e2cc5a45da0623e41c728a31662ec81a1e0de0da7286b1762741908532448ce712338c27c5505d2a4c7)
(k 8 28 0x838639c634c879171de23624d0b20c8f90f0d33bc46ce3152554488551ca1a6628390e30834946f3dc2ac87aea1ee29e28d0f11e40ca491720e47cd50d614e5acb30f72465d83dc1898a2524948594721e20c3591729e638b32062449f0e309498e8393329e46c8f95d29255445cd08a92ba14c3b93310b41c8f84f976928ef29a9789d10f11b3bc7b9e625e3dc779920c749481907156534879ce21e5748ba960c531ca789f1223bc8594b0a70a498a7b8419ce18a3d8a291a27c488a7aaa214bb0992d439c8590e18e5983dd4f21e6981552d23e4acb288722e27c0c955292534a38c512241c649aa029cf7324598f30fa39c5589316a309ad2ba1349689d07798aa685990a0f329a5d8b325a27431c5a9461a43d85d94e21c5581922e976214559de27d8f0c92346a92909318e3bc799a60c9274194bd0d))))))
(br 167
(br 97
(br 130
(br 133
(k 4 9 0x999292750f3cc8b89f2aa534aea3e494838ad)
(br 108
(k 6 17 0x5296f4f51f13d48c48c550aea465ac910998e71e69e90f52cb0845a8a14b1e69499d6045155507718e50c8793f2962451b14923e9589e8c740c27473a2e23ea689486150f4ad39)
(br 156
(k 5 17 0x356c2b7a948cb1b652cb193f12e26683892a06244a194529a45cad8e3)
(k 8 28 0x2665fc258f25e4c095528640c2753d19615e6289b0ef1d50f07b3ccad82147316f274478b927a56c8194312e9284acef1060a743d330a626c4b98f2ea3cc629032b66046129a27a1de92a2e2561cc6a90f25219655c879b730e4fcad9033cc32d4d47c26665a0e23e4ccbd87b27e56c4d8672863bc3bd2b296534308e738c2467189d2a623e9290325645d1b12927a21e7788312e256c091b1b638c6a8c915a1a49309e92b2748d85f49d28632c839550ea584ab95d2365bd252b638c38d1f06447c7388f13636ca18850c25544b8d52ba38ca594d2361b68789e8e35148389ea2e206499221813bc252c08b90c252c739c636c648930ba2cc5287913d1aa4ccab92b12619ca19552962e43098a13a2e52522c28a5249196f41c5689b0320c4ad95536252c36c5ac4f94514e5fc839c69e83ca4a0e34a453b0227447ce71293bc8b856a06534c7))))
(br 109
(k 8 26 0x81862a1e294578b3196918a70d341c20628e2897b2964cc8f2ec41c912d29e87d286266868d51260c74951b1335242ca87a5620e7189992528e3547196912656cab94b1764fca492b3bc4ad390418ad13e17946cb497625c3897341c55d5d27a39c9f82c649a0e54c918c5286928b313a2bc9c8ef2961814e50d10d4cc958354a2a0e27c264c70e22146597927a2cc16ab28d518e4e88f0612965a4db87920e5b4ae939302294b70b73bc4e4af12b20e23c9c9812ed0f4a41452ec9e8791494ac999430fa2d24ccb54a4538e32aa4345fc9ea4a2de9f883a8e52c81a161654ad4d)
(br 158
(k 8 23 0x2964a8c71e6614b69651a9252628d24e40955b47935442879863a4622e8f89717623ca58639ce40ca50f29495b20e48c8184998e18a6a85105a29a3a894976274551230d325491039c9d48c699830823ccc78c92be29533040ccb11e3c8ad1922dc43c4889d11612681a4617b43c4d9a610f1e4f306c8f239c4b86ca0632420a2e37645d391392ed5311723e2dcae96927251c949070a531d2506988398e40c40d3311e0f231ce72946489d10f3541ccbb5143cc9193324a32c81a162e4494b790f0c65344b94909191e9997319647c2de8b8b7b9234cb19e62c617632d2311f45cb482ed2351454d3911f0b91c452a66196598b6a9a81847d1752c10f48cd342c3cc999aa2e86389d12e21e699250b940c1eca714b3cc364cb1034e4206a58cb20e8f843cd329a32c8f92542c8704a95d48c9f8c714a4a4b69451ce4e46a89d1e652ce3)
(k 8 27 0x27e40d1f33a514698c731a43cb58ef20e9c90b0c5494ad97914b594ae892aaa16e12a21cf32be47c658af45d672d62d6838a5a7e2966545c96924ac88838de21641ce312631c18e2ed7d16e494869ce0d345cef10d2da574c896513621c49824d4b1a621d2b21641d0f10b0a58936ac8695d172878798b927e34c73a2e41c255532fa495834a452cbe95f2c2574a28c92aa20e9288ba5612b4a50f0ba10ea990346c28a4fca1839d4b302574a2a1e42c8da522ca2e92520e55481a462564949f9032ba38ca5aea12910b514778c712950c495491ce5cc34c7195f18e5ad390bb2925150f59c4a5232ba40d4705da8a4e54d12b05d85b8bb59d0712338c798ef2964ac48d1f1ce4a8b920649533))))
(br 87
(br 146
(k 7 21 0xc54cd1718e45ca541c29cb32be264649334f40bb3252f18e738698a721c264438fe13940d1f1174ac16e8b8d31761322ecb90c539c5847f3cc4bc4ac87274246739071332b669a1a23e8d8c08a5166252658c723655c46d071228284e9673bc1d430299863a528d899a064f431d0511b32cdb052a2e57cb991f26628e2fe9491746c5a89d145314978e7117252868911721b64bcc720e264f7)
(br 134
(k 8 24 0x6da5226cb099508b0f736cb517239c6c843d392ec35421e5da568b871aca176a685d94d2cc47d492aa0c917238d2b2ca0ce629a72e6a286d9de31c2d49591734c3dd070bb1ee274b797d20e3645352b0b5254c691f29231d1b16f11f2aa999172d2524c695f2baba8272629762fa6a8c719f34c6c9952a65d43cc648d529a47d5d09c9e64d82ece341c1aa9c869aba6d8a992e0f34a53313352445d4514529a8d8ae8a2a72af8718d30f74cc6d8d51365243cd17236515732aa978a283e9b631c5c95510e4bd23)
(br 148
(k 8 29 0x30a5a44395b1665bcb28b9aba604ab9630624f34f43cd3943c274db30e1173dd4513f46c36d5f0f75f429cc70698f343cb791b48c1e69e84f4f33dd0512318e738b79171ce6dc63a920554acb986f0db2dc628e72b621e7989f14548cbb05d9b6294c79471e65f53309196b2b6798c725634c3cd1b1b61b62dc4f97618a34cd388745cef05b2f22ccb194913e2d43e8e71aa1e65d8d327e4e46393d38c5f48d8bb4bc4147b95327a0a53cc5c9764fcaf94708799625caf88f17220ca98d52dc3cd1b0c54bcad82ed492724fcab9c627e9189908d8b538cc747c19946ca489b38c878a3a462366a95b2722644e53310522c4cd5714e1963d8719de2ec48c879634f421c9e9a613f32d171ce4bd07)
(k 8 25 0xf721e0ad85299629c5da0e2745985da2e3cc31c79865a0e87887ae621e45d3f07398a2d6294c712281a4608193e324c540c8294d0ae324b499b0731aa7996b2466584591e33657cb987f16641cb48bb45c32ca713a18a2dc8297220663a3e15d45c4d98f28e5fc638d51965aca29071c67b829ce31b24ca7a2de32d7d4bc790ba4fc538b51924acada061668796112f5144c84f5170f62643e89b25e5b85d8cb54c43c3c9ce1968388fa660b745d0512f31d39063a1e31a8389b0f60eca69490d94bc998bb1722746a8e334c2566493916634c6a8cb14e4bc638e336c534919de2565951b))))
(br 86
(k 0 0 0x0)
(br 92
(br 130
(k 6 25 0x2a46388d8fa48c5285f0ee50c479070f720e5391721e27c2a89d0c726c598959de236649250c714e495030a598e738324b71aa79831d2339439c91)
(br 166
(k 5 13 0x9991734c8f9552662d47791b1ca2a52f18e38c47d3f)
(br 84
(k 5 10 0x4f48b91b09596e6a95521e49431d030b742c494f30429ce3ccb3)
(br 123
(k 8 32 0x3187993a2ec5a88b28641c7792918e21694a8a57cb99632de13caa95327a56ca195d15d3cc54c95a7e23c97835529286294af92f18a5ac5a95552c4acef26628e8387990b2ec2164ad292ba2ec799432aa8782529992f3cc5a52b09352487895a8a1e65d955434d30c747c25ce712b12b42ca188b0a52d49e92f2ba2564b85ba6628ab589d1ca2ec2b8f31ce47c4996638c0e313c5a8874a4aa863a1a176538971ca3024e93325642c79a361aa1aa9e92215d21e7998112e52c458ef18e1e65991b26641c9f82cc95a1a43c9f90742cc9)
(k 8 31 0x8d2662524d88b8f627c7195b1664ac858b729646c4cc85a1a18e45ca29de176176a395b23e9e87d0de55c9f96731c5987b10338ca58a3a2e0a534c970c54ac1a681a1e10f34cb70bb46c4f49294717610cb79632065248f90f2361550b0d34345d45e4a3a8a778a496a2e8699752aa4942ec4fa7a38c599e622e28e819ce11723e31c8d93d2169799260443c4f48688b1e63bc9794e20e4b94b13a13a6389ea3e18e40ce7041d252924a4639a63bc418c91ce1e68794513e47c5b98a1672566994b14b4bc5f50313e47d0b12f08318e42c6291f4a4819c643869864976488598b294722e42c48843a56554a48a192b434d314540cd5)))))
(br 93
(k 7 17 0x3148392328e324998458878e66d85b92f22e8d8d90839234a41ccb713e6589788d9ee51ca987f12936cc70cb1654ac6f12527a34c6d9791b248c3b091a2e4ace703094b1b21bd290458f74a4388e72ea58ca396518a8b90f3bc0aa0fe27a7a394458d31ce4ac99a060639071de94b0a244d896f272718185332ca25e45c4890f3dd0d)
(k 8 28 0x36c21e949730de15c5b86126662925029d2934c34d2541c20e628cb24a63865af21a6978878b2a0e5acb9a7a5e443cdb31c4a9811064ac998b725e9180aa879a631ca492f0f745c3152b24a26c7f0878928878a748cc74f46a8872564cd031231b622e7b9ce0f71cc4f48198e39cd909590f1ee26d2918e778e30928d92dc9594b0b743c0c8712068d85b8ef2a64bca590f26646c9586392e50c81a0a12f2566294b12b48c8b91b0c738d0d063a7a43c9993939440c364c532448834d3d05748c4ac34d233644a4ef1b61b28d87ba0a27a4947786120a48839a66266868869c621e45cd513d394b3))))))
(br 162
(br 97
(br 131
(br 109
(k 7 23 0x48d230e65d9492aa59ca389121a5ac4984799f0625a4b7891132434a38479468589492e534a9877a562de37823d3d40c50c4f90d0af8965d97f206534a998e2164ac2e95528e5bc8294d14a244a99034fc58c929571224fcc797929a54c11e5da8e554bf86f2568d8ab95f12e252a38918e6534b1894a7e29a8d8910bb41424cc721a8788589128e1bc7797f2de4f4ae9030c25348289f18a54c879aa19f48c3c93f2363bce3)
(br 130
(k 6 22 0x57a461846c97f27a8b88f2e65bcbb0de25d330e332c4e5572be1174f52b1462569493f16525255caf9632a648d0f21613d48caa9d12a645cb398e256176b396b29a54caf93f2ba62c2ed431c6266aa90b2465851b)
(k 8 25 0x1171172bc6a813e4ad3d48cab98a20649891a521465d8999292c64a94308b1235ac4d8a31b224a4e491a5611e4989e97669845d3d2cab488192d13d4acb589e97611ea18dda7205da469e8c52529996943ca68a694743464c51a16146594929de14e2ac4f4d921655c5d98e13d0512bc949431765cd2338c50db7193081ad22ba859532869e92312227a6c9b71de38ca697d21c28c10e6285a0f243caf88b2944a90d2fa534e745c5290d2ae594b595329a51c4f46f2e62de5192d15325626c4aca32d66c88f09f42caf85bd2b4fc4ad430a511e21caf8bb29a51d0f09525a5e4a695727e26ca996b0f221c929de2866388ba0627a71ace25242c23d3310d51c4b5552c210691843a5612a8793f24a5e51b)))
(br 119
(k 7 31 0x9d4cc5948b9ce12c6996f2d228c43a9220a9484cd491aa6d8bab52252bb8baad6252ab894b0622e968a5a9a4fd2b36a266bc8525655b445c9594318aaa85d52b48c15547091a56b088bace2960ee9189d10f4b50d12b15e71925)
(br 113
(k 4 7 0x4294327a24499873a0a26695939)
(br 101
(k 6 24 0x81881a1e4a46d8878c529a594a99292bc8d95714d28c9c88b12a4f4ba8a50a34148ba1e2cc8692323655ca589f15621ca3a5639c928b7)
(k 8 32 0x4f436c13a18abf8af0e66d91b094ad25d9831325b8b5ace15e8b86da1619c4e45d92612920c0eca314a2bc4c96f25c1064a49712255c4390b2cc2ec5f4ac34c9f095a7a81a1e20a5ac9189f16f20629a594b796127e21c5bace60cd313346c206878a657c34d5710f2cc6d94e2562cc771034946c8b398e22e47816b12a8794e699492a625cb98c72364b4ab92525242c6c90550c1e4ba89520a6c4b582e59759cbb2744c8c930658d0f2f240cb784282d2ce5989514a1430b49c8a5314ae96b27e9e94d04e4415654ac489552a62cab3a1e2ac5196f2529989489520a5345196f1662988791e16f48c9488f2ce5345594e57c0ce4a44289917248c478a543c2988295e4fc63a2e1032de26c9f8b345c51a4a087a529585d9af2ce5b4b089b2fe8295f2f223c5294d24628d1b12b1dc2be8b8950de26ca68872524142bd1b1465ccd9165256869ce14e31c4acaf0d614cb993924640c4790f13652d47)))))
(br 87
(br 131
(k 8 31 0x468ab5acb396525e5d95710e54c829630de4fd1724651c4f8658a997325e5acaba4628c9f8d338c818ef03991a7385d91e43c51c998a31c639c5295d4340fa1fd5d11b45c5598e0fe31cf707b99623c8683f98e928295051254f48688f13f31c2ec3da5e28c7b94d29c3dcb90d312b29c6c8e70d64c86391b2ce1ec4d95321e2dc43cf715640cd50658c71c62ca559694f4a6891a1a24a45c638e54bc518144ab3dc1ee558928ab34c518e321c2469e8cb1ee27a7190d2ae5349789527c13e998b743c32c868bb06934c5c94d14653854ccb354c5)
(br 134
(k 6 27 0x25630a9589d2c64e45c93314a31459a2e57c4789b0ee4bc4aca73dcb98998c53bcae89918e48c59cb29a611b4cc778a7132718718bb0d329c638c90aa14eca88b132574db13325e3dd25)
(k 8 29 0x27a48c4bce32de4fca69472a655c48ce712358c36d670db4b469843d2332c14e39c6da0ab584f4e70b33244795728e2dc9f97b18e2ac1bccb13f48d170b71f41927ba3613d05d95313d4150f2c2554cf93f1655344d96f28e6da661f4978ef1651ce21c9494e0b35ad230c53644a48790532c29c4bd1b34c294e71921cc6a8b759c63c5319732ca38b4ade272979831160c939daf0c913a2e45b8be1dc39ca70bb1ce2a6658832c25551b07b8aa51c37a460b70bb46cf718a18a4a923306554ef0cb1ce5987d16723614c5b9572ca2acb79471b21f427d2f34d1705b8e712f29d1b19671a561731b6538e31ce31c6c93218a4ac438c729236c4f432d1713a4cca69611ce36ca71c646d0313308ba5236c9988b89d1362449684d2ecbc9ee48c7786d99218e51848cf73143dd3d1a622e8184f5034bd25)))
(br 82
(br 139
(br 123
(k 7 19 0x1334b44c88728e69831cb354c4789b12911e31d4316b13691869b1e1767384da1a58c97832d3d2469286584da4a8d8ef0ee12d1662de9e93921a698214c90be21c9989b184324e707f25c2ed1b0d335434c99069aae9281bcbb32d2b)
(k 8 26 0x25a2cabc9a61bc4f93f2068388f1aa3246386592b41441cc52da50c59863818a69a4623d0f17215f31c4c89714e69c3794311e4fd0714308734d2f103069976838ab52c34c5dace19631c9796e15613e4fd074cc35452cd32cc0fe83a563253d0629a68684acd91924bc958ce1fc8785f10e26c5390318a61c9f8791169e89713d2e4478cb2362866390d39c18a31c3c92d14329c4389310623c2eccc8b715620ca98e74bc9f85d922324a392b4f432c6389125a4fca38c246d250c723617225e25cc510a0e65d8a713950c4d8c716327cd316660ca5a5211b2521c450c8d86f3065d53312b414629472ce434b089b2ec26d6510d21c2ecb71ce21a91894966494ef))
(br 135
(k 7 25 0x1a69e8d34aca493d0aa1bd290c214e828b31ce52c818db16b27a63845aa61430a1a46658e70699290f6324478d52eecd8db4bd3d236ae84f4bb2443dcb095d25c2ce949de13286858467d8b574b58ef51c1669e9ca2c61431967b99720e3bc8d8db57461d4759426446c6da5e40c73891176166af896a4632c41d470c596e36d290bb41448ce54cc4ac7d)
(br 141
(k 7 17 0x58c838e512248c6495d2c220e8285d853aca86877a5625673864a7e0f757cb18872ea23c7393f192928869250b734c7383f97624a63a8e0ef29c29d0d0ef4ccda95d4bcb31562dc648bb04a3bc495530e54fc4a5491b2122978e714952cb086ca0a25579)
(k 8 30 0x54c9798a1f4da95f0f74cd072d250c64a4a18f12f4acc19431925a52568454d4b064a1a968b30c50f7494cb15d12e48848a7e0babc84ac6138c29d651b21b64a4928868969b25944d92930632cd3092a0e32c418b9122438c91661725d4a58f71664ace327e91827caf8712c618a9284fa5212cc196d28e2cc9f8871de3252331c0c729c2dc5710e52c398f71229188f15624a978b19b61bca98e30d950c9f848c634cc24a918bb4aca4965058d250c71fc398911569184f83238cb39532861c49992f10e23c4b93f6dd3d0d928e4ace70cb13d16b27e5398e1f4ab87ba86324959811de8286381fd2b12519cb993f11e6986990626c3dd4312338c6c8b32645e4658db13d614b78b71324cc4ccd30f75b49f95725e39ce504f89298e25cb494b28e32c12b48c73ac651ca72a620ebf8871669e85994b5cc9990527e5b4a496728638d03))))
(br 105
(k 7 22 0x12f4ac959aa2cc4acf716e10b4ad6910727eb388f25231c22ca4a1e20e71887ae615681a7a156a1883a362f23e805d6c45b8f70da4b4310f42f25952d10b206256518ae969314b99290b743d3d2144f4e5094906719320554b4ef0ef08d0aa1a4f710e51cb68a329a5942e8d5122394aa97513ac08458c987f4ac58d471361ec214870b724c4f5031032ac5d8e512b6044f49105d46c25e8593a928628b293a2ed0d)
(k 8 27 0x314a30ce574a59ee21a8787ba362ac7389f1ca24448d431162a41ce648434c95943152512523439d7d29a1922e8a191e1ce8d8ef0f74b42a5290488ba2142590b4141de5744689f18a50c9293d21648cc91ee4d9760a31528d90b0fe23c4d9aa08598a27cf71563bc4589141c1de4bd2b27a2368395d24627c558bb1ce274729c610a2ec778991ce4349288d09a1f4549291c63944e9660c91c651cbe90539d0309b1549f2ae4fcba94b2ba50c4c88b12f394a98a30ce43c57c4595329614e2652327e214ae8a30a743c42d1721a7b88310b2cc41c41ce51068d84f90e286649470c93bc1f48d90d39c4f48792320e3250313d28e20a9192d38cc7)))))
(br 158
(k 8 23 0x28eadaba6395330639cb492d09195d1ccaf292246a38d541c39cad8a72069f94b16650c50c5b883a461aaa395b2962ac4e8911a64ad0b29a1b265857a663cc0d68187910e3644a89f2864cc6a85d903414a585da162469485594610732c5d90b2dc216839232a652c5b89d1072163588715622cc71072ba256a597519651c6392327273a3e2ee13a4ac585295bc48d931234fc968d7b7e27ecb98309b27e60d5d035a56b989594e42c4b54712b29611679a3e20a2f6a3a861aa4ac6c8e712250c969230d542ca39962a64acc99612dea689592329a59c4f8459ce99a1e20a5ac4acb39432a65d89d12642cb48b3a9615e948870ce29c16e214a198747c8395f14e5bcba8a51ce2ecc70f351c2953913f1765d45396f2a63cc9992b4b4e3)
(br 156
(k 7 21 0x538e71de2561e68f90514b20a7390318e8b88bad21171f50710728c1f4b684d9e6868b6a965745b86f47cb48d52ca5bcaf8f32a64fc9593320a718919b649419639d0d1e6594ab8d311f45c45cef2d651c28d2510736c41d230d92968188b90757c39c998a4a4a82847d0d12b4a4e36041b6928d928651c8688389545c558d52d23cc81827d0320e8f88f8db38ca5)
(br 150
(k 8 21 0xb996d1aa434b788524657cab9912564949fa3e69a0e23e7790f0c213a8b871ad66846c95f2522ea2164e8d53422ce9496d1765a89490b61481a922daca8b390d29459c59d0710f3bcc88f32bea18adaca0c738c1b28fa362cc4d9232b64fc31c8da1a3bc518cb0ef3cc59d4352c38c1228697928e2ae8d886976495070bb4ac5792312324a4fc959de5b4a98a9a1e21e99863a9640cdb10329236c7786da1e23e8b8c6ace1720c22543493aba843c81a5626c3b97321641c1f5651d447c958770c252c838b9149634d507d3654d)
(k 8 29 0x14311b23e2744d8ad1762dc2dcaf9e6998c724621a85882a0629a718e712536ca581cea5a9a60c6d9672c22d67190b24657cab905107524b790327e958b284ad532d638cb692b10a8d93341464d57105644c690d24aa497d24645c2da8297d24a48c8ba7e107415991492fab38828e750c24ab3a8e0718aba0e43c738f330e1ce99a0a6354928e292c190d22e48cbe94360459c9fad213e17c5794725656c42cb787d2da9f86393f2de8792314743425673a666d82a66da0e2cc7190b2361654149191b09a2d456a3e2dac08a39b245d5d16512b056a3eb2995286739672d25ac39d61246246a393f10d45c46caf88716e5cc9f9052de48d7d0569c6858bc961574798d352d2913f1575943c96d2c2184ae94312551c434538db2864ad0721e56c71895296534ef))))))))⟩

theorem closed0 : ClosedState 0 238 (0x51004000000000000000000000000000, 0xa0018000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x43004400000000000000000000000000, 0xb0018000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x10043004000000000000000000000000000, 0xb0018400000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x10000043004000000000000000000000000000, 0x100b0018400000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x10000040106000000000000000000000000000, 0x4b1098000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x400000040106000000000000000000000000000, 0x100004b1098010010000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x10000000000000050004000000100000000000000000000, 0x101010300a1118140010000000000000000000000) := closedAll.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, false), (136, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, true), (124, false), (121, true), (106, false), (136, false), (148, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, true), (100, false), (88, false)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, true), (137, false)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4.result

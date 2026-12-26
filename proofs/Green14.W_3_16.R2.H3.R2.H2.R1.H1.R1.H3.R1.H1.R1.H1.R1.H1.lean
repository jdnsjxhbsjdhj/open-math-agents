import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 groups of fixed cells with cells 110 red, 112, 125, 127 blue and 126 opposite to 111.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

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
    ClosedState 0 238 (0x400000040106010000000000000000000000000, 0x100004b1098000000000000000000000000000) ∧
    ClosedState 0 238 (0x40106000000000000000000000000000, 0x4100004b1098000000000000000000000000000) ∧
    ClosedState 0 238 (0x40104000000000000000000000000000, 0x4b109a000000000000000000000000000) :=
  ⟨(br 82
(br 114
(k 7 23 0x30caf33d372c5170f252c1869792e15ea988ba56226938a310e1fc91867a1619e4f9490b141c4ccbf04cd135445892b18650c75949282a285893340c44c8393315642c4597615623ca70cf16245c525270e21275154113b224958818bb41c4cceb2268d8da889a6649cb594118653c4cd511074f521)
(br 117
(k 7 22 0xef266558b2a6e124ce92b0fe5789f1032fc3993d03ea428392727655ca486b8bf42c40d230732c422485a2e1652765884924211c9187929228c3984992e42d1b02c4912d248c3a8710af1253d146494244772424049c88ba2624c8f)
(br 133
(k 5 21 0x5dca760cab8b149c49d472de194399450a244c4793f25e27c678d722e26665899)
(br 131
(k 5 13 0xfa30c5da768d8d70fe49c0925da7a13e30c3119e17644d011324fc3c917)
(br 60
(k 6 23 0x8da2653d5124228a4ec9394e40c9592512128a19e89a6614e77848a1a48c48517514b28970d24fc99887196524ab87f15121a1fcbe94915a8193b24222e4583e93e242538a797e30ca994b24680875)
(k 8 28 0x9b8ae99e518732de44c3fa361a45095725e1f40a6899de07a4f92b12e2646189da4e2fc28e5d8a0a664e50d149142538508920bf2ec90a0645c8081562a95928a4fcbca062441e96519e4f45892b14949c25ca88a092512f4ccbb1456945147795325650c99aba26eb789ba7a40c2c4bf15317e32c81a8e14e6189b86194e33d270a71161ec9394316628c4887f2066ba362664bc93b0e2429c9011390bb0ab1dd4707d25c1f447a022343181e9ae4fc9b88b10e26e938a393232c1dc4393f26e2c53b0a89122c44848d13e25c808990b10a64056524e244cf08b24a2c44b8c326e2cc489268985886b93b46c28e58a6e26639886b0e08b66490a0214e9c8248fe242328908892760625889fa026789c95d0a144c439470fe1a49d95621a244154890724841296911b4f4931010a104a0c4b10892444991e8b95e1272ec4789f2023bc8b851a7644d23))))))
(br 162
(br 86
(k 7 22 0xa74cc588cf24e4040ae57c55a5e1849d8ef1ae2de679391161de5892744cc72564bc44c9919e15e998a7082132b886924628c8d8d724e146588491828a8808cf18e48c5f8979d63bc8d8891e42fc678c142c22c3785799e1265f88d94e3bc6b8a0a4e1d6858899821125889925c31c4491b2162c4a1)
(br 54
(k 8 20 0x14e12246c95a2a53c46c9b9612824ad0d10d4b4132578931ca8985f83198e5d863a46101122578cb2ae104918bb22a2fccf0d742c23640c9125693831d010ca2447911b0ca7785085097642c5f92710e0e43c98227615e8a9470fa1de4eca712f2a699897a0225e4c83e89914e5f8778a718c5042a90e14e858579130a61144c8612026791232ccf14215e5395718228c9587f0cf25c4f893a060ae5f9230938c661889a760a712e578cf25607c939232ae7790b10d2762488d8733acb1)
(k 8 29 0x24c5d89f22a1154bcab9372922069391b28e33c44d61244226608d248c4cceb12b113565010c711b33c79045a26b88b8a162cc17e35c6790b276808b31ca1d644c1c8512a62248d95e5a493932040d13184ab0612ec2489f1662bc6086921632d410bf20231c404d730c33c2ed333bc4dcafa5e3bc9d9491424cc4b88713229c258612868d93f2b626c4cc3bd4749c2ec9ba460893043089b246328d708931c15e448992b653c9192733c7288d8933ac2c49389919e858638d740451c278578c131c59cef10e1624f8809ae2664b8cb0bb18e818cf054501082564b495e3aca0932202328509ca0c233cb29220b126e57a4e15e4045d8930bb19660872aa20e658865893162508c3a764490b44c7d)))
(br 172
(br 134
(k 6 15 0x7d0648a8325899e42c288da194469790aa26442c64496a0e4bc5f8ef2262262c4af09945c911152ae808588af25a26c5986510123449089915404d893b25a49c4698e50450569)
(br 99
(k 7 14 0x5501d4ad45c0c42098660836932082155410fa5855d2bd03113454a094b11327c2b4c30af12451881a4680822e6ba02538808189325249d88b25a4949391711a7588a94f2ba5842b5170991f49692524e1c4510870553acbb)
(br 85
(k 7 21 0x7794125a48c3f84ca0222c2a8898ea55ca584c92540cae897a6629c9e87290105730415e898974cc3f85793215ea093d14e8b88b88995e8a8a3089937244808a72ae52c969252a225c3a8ef20e124d715a22eb89512ba54c4b8ad454a18c120222eb093f26e2c44f89997e22e9689ba463bc4ccbb0bb494eb)
(k 8 22 0x1073048f10749c304d725a2a68987f1071f441cbb13217e458a999e1ae33cb312326633cef0bf0bf54c4c93b24e7282c4bf40c12e6087f16244c6592d12639467a2e29c2924b441d1554ca312f073454808bb12e394aa9392a6162455132a253d6f0b14b45f91e226939032865784b844d2d1de53c538a319e25c7282c48095e48c395132763aca089d8931d615e25c5f93b1de998e51664b4c10cf4e51723c8189da4eb08899270a342c9d8ef4941769696109948c2452718222c818b08cf28255c652962f2b595d1271969e88592621692840d134044f47582bd5d27e264a5a028b8b794b24e41c358911d642c818bb2464944914e22e33c5789f0b7a2642ca591e29c929621032bc8594b22621616283a4e504b295727a54444d2f24a21644d2311321645ceb15d37))))
(br 72
(br 138
(k 7 19 0x2ee4bc958afb6237a9c8992bc3a835d172f26086bb2a26e4b923216276838bb2e222cab0d72bc958b31762fc9189f25e5f4469372a67584ad712c45c5130618d72d65196325e4dc524bf0553042fcb315629c41cbb22633c226368bf1d64f4958c315657aa226e43527)
(br 134
(k 7 23 0x22e58ac24dc979b510e6c4558650d4b29490fe15b49ca48ab25e4dc56d072ec2ec890bb1542eca31ae14d0d40925796252c2bd912922f22a9372ca48c51d070ef25e6c444a3615e2c43a949146b18449ae5383bd6529e50829c0f4b10fa14e4b81aa0655c3787f06d2ec2a95e2263a90714614e6bae20bf12e93a16133584c1)
(br 141
(k 7 16 0xb886799e184d7206575610cf2ec58c1d5132ea575210ef1464cc8b8891825753b04fca70e61fcd715e2ecaea7a36a2a82cc5f9828584ed331562645184b9627582ed1310730c5f8990a394e42c9989995e4ac899ae0972c4eb0d72763ad5d54458c8391339428c6786790312e578c10eb0af1d69d9622ec41ce565432a28e9e94925a2bd61035704584cf12b45c584539c92d64b4bc975352c495d0aa2163289911364527)
(br 42
(k 5 10 0x5794e9093317642c618678a8a6e89927133226a9949)
(br 222
(k 7 18 0x3a8ab17628c45857a062c27288ba0e26444cb114f14652cb193b1765247790721653833c8b93d5845d92f17e29ca4a6616229d231861872ec7294f19e1d4bb1d64fca58a11568388b2fa2fc6b82c4e52965f4908a115e1b432a2e14228c7594b42c22d371321ae3bc8b94e5248f)
(k 8 21 0x484c353c2c46f2ec8f2d63bc99ba226445a2609744cab15742c42cd70bb1132669695727675855a5649c4bc518c327a2c4ca889a5648c745271135f45f8ef0bf2ec21644d514dc730a715614e588589ca35c9990b40c2a28992727a0a75450b1622a26088b03ac571aea8a066449c8ab0ab4cc619710d4a482ac4f533484be9792721cc609471862349b847a162c51714f32a55c7594d276484a893d1131951622fc579030bf2ec678ef16651d4f4dc32a85aba11655833cab4cc42c839492864ccb193b1363bc5794e20e6181ae3ad332ac2accf21649c61a2e29e1863948b8cf075176588b313e8986513625a5188b95e35c7594923d61))))))
(br 62
(br 202
(k 8 29 0xbb2aceb1ae26c9d9271011769983394e1362ec7b0bb202348209692c23a90b08083524e578ab089a9e5d88994f0f654c4d8d728e29c93a0e11328e45d4f2764dc5d8ab0fe494938af30444ce51de15699825c53a6e858b88c1434a11010492ec8593e1124788b13612629d0d206284a5a2e184a98c71331d429ce51474944052b0a746c29c808e55449190712149c304ef0a71825f861a162667586390b27c8d15108d404b48750c22ac5f8bb25a6784cc678ef44c40ceb0c1404928a7aa21d68390b0fe1de40c2066095e49d0d09314e2fc3f8eb2d249d1b0c11d45848b8592ba2bcda933296494868ef0024785d92710d3bc538cf184b10da95e2a28084115622499)
(br 222
(k 8 19 0x42c8d9822264bc8d4dc1042994f33caf176618a70bb46c24d1325e2bc6798e17633c8093e1942bc9b06389e394990c114e47844c305332064b5012826146790b2d22645da1a22e48442cc32fc3045d9330fe29c4b8cf2ac202498bb156758678bb49c14e2790320e236a590b2de4dcba86521a22635c4dca720e0c267867a4e236758608bb42d6112f332304838a8a16b282a9332ca58426c650bb42c6790d504226594bb0c142c9d8cf372b48b98328af5848590d276594155414048901ccc33045d8cf15641c1dc4785d88b2ce53ca88ef2bc9f87319e27d1329633215e8d9693ac4945a439a2e404538cf13e9d88689f49cb1)
(k 7 29 0x47a2e809572662ac1a9692ca54496820a4a2022021245f8ab484b292d31c6188b94143414e6b8c21964cd2b1473bc9191b14f41c1212ad013ac40471045c4f2bc3099312e678679ca42c3ac109761122425789f25a4344c85daf29382482a29b90d29c14c890fe5791b2563bc838ab12620e49c778ab2ec7290b28427653c9395e27649d3721a184b1)))
(br 76
(k 0 0 0x0)
(br 80
(k 8 25 0xa78b08ea22c2694110e26c968c215448cad15e22ecc8b121618eb883a91a09f8c23a94115e27a808a091218e568ab08f4cc8595d484504e5093089ae2664bc9612663a88195e22458830c968ea5d90d0bb4947288ba2e4b453cad14e234c75749695736a5a4a8ab622e29d5f24a52c45d232762ec24620cc313621d0706b9472ae2ec4592b276808a0a26a985d8fe1174050d1de22e5884050d4cc2ec538af1ae558aa2c248429c750b15a44105848f0929ae44cb888f1ccc121a29cb187f13e1865d8a342c41c9b83aa164b4a3883a7a11a8b90d49d95)
(br 164
(k 0 0 0x0)
(br 68
(br 178
(k 1 0 0x199)
(br 212
(k 8 27 0x538a32b4234c7504552ea614c494d2fa2ec611ca6c43c9990611b4658750ca03488d2bc5514123c4d835c759131caca98e27c1b4bb1892b45cca08c724ebe85195615a3085788d32c39465065085210545770822ec478ab23627d950ca5f53b1511561941283d0de1043c8611c41dea893b22a45c378a708a3941283d29e49c2088f136404be9620af5447288f04a31c3c8613725cc3297d24e6c5790cf03126c8d91303157c3f85895e06277ad22825a50d0750454848587b0420044683095a19561)
(k 8 31 0xda30849815eb088a568c71ae49c4b89f304182a0862040c4524e608cb02229ca097516200428ac2bc8e524a2428a85689a18e2822c435d0129c5d86ba664ec4dc638e654c1cc610ab9ae55925141162544808498a6184eb0268ab1849702b4af17e1332b4ab176188518ad31c8b0af434550758c11a49592724a454728710f2644d8969226dc8305412f20cf21648c5051724e9b875a0e4ac3ad011541a53b2fa4342bc80ac213714ea892b24e8a81156105a454bc9033225443c80a1d67292567429c29cad21c17e909691412b4349611620a7484b495e0d21d5011040c4518659624d8518973ac9387922655c6395a4543a98924223c658af21a664bc9692c21b415e4045059d1de044638aa6082a80a0641a4e513e2c4388484551ca5344d8b11824ecb4961069674413721bc8d)))
(br 56
(k 5 20 0x55b2a3a8cb10626c8688f11a5889698221c6b82d13e11a578c71464e43c865)
(br 50
(k 3 2 0x2021d41048d)
(br 85
(k 4 10 0x2b4a88a72661266b8a885a1049c860a021aeb0921)
(br 134
(k 5 14 0xb8b32bc8a729649cdc8750c2534ba84048a8c133242c3a91a504691462ec9c969)
(br 176
(k 6 19 0x908924e43c86a539010e623c308a388095e2ca8d8ef26615e8981a9d608a4995a14e4f87f2161443acb10af17327649c8195d2b424d1b19631cc10a718e128234af07531c8d90b1d6de8bb)
(br 156
(k 0 0 0x0)
(br 222
(k 6 20 0x1412021240e6588cb2e6484208c129e404691665cc6589f18e454e08c12ea9b80d4bf4f4c2828c544c7166124611821045450108a3959d1015f4dcb2a5948d08d5a43048f)
(br 180
(k 4 10 0x454732c43c9711d4a08c137232c46921)
(br 86
(k 8 23 0x2820f669c6907521c9393d10133c4f83491a1445e51324e3ac3493d1175e49182b90e27c8ab2a18e53a6e276478b894148444ca88b11d64849992711ecc807945cc740475846a1624c2bccf063aa28993324e0e658831d014541d48f5bc2264849d95d282808b12cabe86388095e45848cc71624ccb192d2160da938eb28c5e430c6b9131d64ecd388f11622a638af246ca96546c5448d97d2aa4ccb293d19e2a229c4f883136589910468c714e62451979154b289b25aa083495e0da479211141d45f4468790ea124cc8d24b4b28822ae2026191b24e53ca08cf2e62a231d2d15e10553)
(k 7 22 0x5792153c939131ae57ccc85398e21c9d8e51765c48d83c95e2c49d90724e20c3bd5310e44c6b8519d60bf0a49b08d08d29c4d8830ee1b46592e16220e5386b08d3ac234770af4842bcbf1060524d8958fe061234e55bc1cd711542348f17604d86a28c598b10921fc47875234c10a8a2a5e4b88cf2826385789ba7a4044189b16628c7287519954c8d94d069504411514b595))))))))))))))))))),
(br 133
(br 100
(br 117
(k 8 25 0x9ea9e6093aa495326e838a496622e2754707f50c5051317d4fc5253315508f41d2f24615a41d1511559430c8d8a093d2364dc8f2ca54ca391328648c5dae613d0854844d88b0eea49590855c4a997326e48c26d1534e26eca97e23c9e8731021dcb59432a651d2126e48c939950fa4ccb888b14422c5245127c17e5948bb0229450951264525450c1a9245d2509993d25e4949726e27d57049549195484bf2c2514808a327e1cc40a060ea60c25d5f0931bc57c8f09d2fc57ca508a1f425c484bf22c23c9ba2e0aa922a488931e40cab88f22a5145687d24a2882745fa4a194c10511824f850525264d7)
(br 107
(k 7 22 0x204209752b46796b04cd2113e568811a57d09243cb48192a2284850cf5142b59510f564117484850c2514b2a821652b48b0ad2e2564a284511a5f4caa2a4043e8b289ba2a22e3488f5848d9271666188a9161144d88aa8a28a6582893e1f4a086514260849a1a07f2cc3988f2362a65088b186514678854942844b95510a4342b260a2a4888d8428fe22e8190f2a212145d0110324c4b94a21e46c9591324e4944888126416ca7)
(br 97
(k 7 29 0x157196434435491572c4819510a74945d8b3092728ad14225e838409270ce518979172062f853c9992525e5c4a71bc0c68388312644c29d170a22b457028d3d29c83a7e0bb4348b91b5bc2844f51b51420e8d90a1663988b0408ea494ac9651ca514c10ca24229c5096315708548507116242518992665148f0b095f2824bc3c93f12e26460a0e4f8bf)
(br 96
(k 5 15 0x45c912fcb9892a9261472865a8a13a3e8658fe41c2d88b97d2845148f2e222a49965)
(k 8 27 0x4899e20655cb108f28c4f8518a227a7286792e2844cd0125621a284808a326433c9194e13612157cac89b1dc2d8488c633a51827a4e86329c5992b1334348785397e162c48bea421594f54f32c4cc7309994ec18a290d2fa928658a35042b44e90a14e508869491490ea5bcaa8a10a227c6292126c56a060b35642fcc890d524389252d22b450903264a0a9290a4a1e45982994627c429570a31442ec7130243cb08e512e2448383a8a48ad246318b312e0ea818b129c4949084894e4ac86a6624a2fc990a7284a549c0a2996679491321d4878510921c4728851425285d94e13a308792a241c8085387310227c628e548433d650b12447d01f49d1334949399e2844c88b44c2ec58ae217d141089a42bea4e24ac49710aa4e85117d4043882b49d2045087d0e52c40e61f48790725624cac93a2c56f22a17e5050d09d46c5249993d12e2144997111e2849126e2cd17)))))
(br 88
(br 129
(k 8 28 0x564c18a29372fe938912fc49d2528e2043988698646cd3853d252964bc998912864dd1709390d22e5f85da4a46c4088d986af81d5274c4b09512964ccc397727e1344bd0d26e5f84f902394a3897072ac28b89b91723c3ad0113724c399435343ad150972b21221a66197e2467588daae24a398b3ade54c4f90d28eb8825c92ab254c2fd450bf4dc4c4ae8a9a4a478658e61961969b93e22e8085bca29952ba4dd3153c29e584da9a714f51493a624fc2752f13119cc39770e624cab847a6e25e4b899a0245ca9a9a8789b84d8a514d314659570bb5141697916a5a42fd410a21ccafa4e52c57c294750e69291514d5c4a1886a8e17e61830d154fc5c51b14d09b53cb495d14f23ca89451021cc7595f10f494808c328643430ca74bd7d)
(br 117
(k 5 16 0x2849ba2e4fc919270b74bc2857d107404ac89f01f96e49cbb08f30445cc51374545f931)
(br 101
(k 7 20 0x1252828788311e2447d22a4ac28c2a50f0ea60c9b07505b152a68832dc2dc9589b14c2741dccf256574a08b75c42dc338de13124a408a52a25382662b292a6249d0f0a6504378a72fc5141366792b2824e84e95215214c3097e1bc4f8a709b4345b8fe2be29a9387521a28cb896a1522751709989143c27d2710254c9b95721a1cc8b98219e27ca08939522629597128e27e8083f92211e2d8c144c28cc30539152a65049295728eb892726e45d1b)
(k 8 30 0x12b133023686a464f437a0e45cc32845148ba4a20e8a892ab218648823cc32fc46d31098907132534934dc41c9b11724a045c7f34c3096e5bd732a256458d072624551327e04bd312e20ee9591b1062cc4dae653c9292611c2946703b97e62cbf92b30e59c9bb1e45c5ba1e33c14ac28a72fa45d2710d10d07e868c32565c4af85b0d25a4bb0b70f4a893f2de18454a264f421a89a2e46c2944bcc325c3146994e33c45cb491b2a629c679374943146193629a48861a2a24a4acb795129a5f4a990d26e5149789b24c878af85da820e66290d13d534608cf49d57))))
(br 82
(br 178
(br 146
(k 7 25 0x50c9d14e5dcb395746c9987911619e32a5446786353c998caa8e5d8cb1412d44355f11e54c5450f35c46ca109ea1e17629c5b95328e40a122743597734222d1b1962cc3988f0bf1c43a95d2ae25c9590f1a607746c8188b14225c8118a6451704f9ae54c5f9d62c62822eca8a36618a086ba2e2852f08797651c348650d740ccb92b2e61ac8b88913e23c4347597e34c628cb16e1023b88688128537)
(br 134
(k 8 27 0x6b88b61cb19071f44c8eb534a589b14623c8b8298bb34c4295f11712f4ac478b7202244c312f46c8185d883986a485b96616e29e619031765384dcd732c2565b94920e4f89790748c41c3ac809030f2244a69ae34c918a5a2e30cbf14130254410465a364044585b92e34c918a32ae67845d4129622c918cb14640c75ab21032fc518a716623c4f8d72be33c658791231a4103302584c993a5f8bb3726243c8692ce22c538cb46c274838392046986b9860bf33d01067976898a79072664bca496e0e513229c4ac872dc8086911e2144591b2be32c6186328545)
(br 132
(k 8 22 0x1ca8b897a8e1664bd0f12f4fc16ea4851485404ab8a710153c525510b716c23645d492262249192254c48d3f069314a699e23623620297a1e53d3d11b29244cd09912a2284a095d10621c4f89720265897ab62c6a184b859d451766047313a57c998cb02854943c318992b655ca2901204a1865a7e51ca894118613a97a56879510f2124a194d27e1d68084e91e292c281e4910842ec6922e60413a8b8873126b43187d0f2224c294d2a2b084509e9a62d45d86222e6588baba504505232fc2a65a53d2b65f44056f2ba674bc959322282959132a253471)
(k 8 26 0x23613f504a19073325744888392b524c4895b0257c284a4a1e4cd4534264446c46d3318652c9f9a72be2dd610cf15243c72a4624614e9e9d62c23a8b089b9454054d1492649b94f19643ca18c311630299a7a2de818978ea2aec18932a64ac11ec18871161e4a13220cf17e9e95329e30c95ac213a50480abe256a687135c18627e4bc619732d2405454f55917e32c4192b0e651c8190112e2b47288b16e2d4ab8a127e0fe698c508da665649f94f0eb4bcc30e29e9632de8b8204bb44c4ad51))))
(br 160
(br 129
(k 7 19 0x4dc4197626e49c27890ade2748d89913e6b9231272b44d85399617697861a2e4fc30c8f2a49b94311e24a49cd732a544ae86ba1a53421c9e8692ba98853cd7236908a29634bc274449332a248c9790d2364c82a49940448d3f0a79911262d4d711259c9793327a4dcae93f12e30d1708f2b4bf0b1a8a30cd3)
(br 101
(k 6 17 0x24e33d4d30617c4793314e1447291711b33c671860872748b91b2d457c8d9ae14e508b988313f4dc730a697e2b63949b834a021ca9589545c4f8cf1ae4b8938c51012a4a3)
(br 67
(k 6 26 0x35cb72ed5712a5444d8a71126789398a0bc49c9f0be23c3f88b1d610a3884f48389b11eab95228c4b84295a14e2ec9327e1761c4b514220e2dcab89f15733c6293134c214bf)
(br 49
(k 7 25 0xbb24e1c44492b2022643391727e3ac4d84998a1cc30c4f4a12565448092e2746788d85dac233c929450ca434478eb35c2ec2f95a1ae33c4e96628c5482a44ea92284838d312e292284a890124a274bb0c323c448b9b2a24ea290a0ae1ae8d87313a4fc525272d40695d447a926d43892324a2a49094509d1768697e034a925f90d15a17e7595105535c8d9070970f43985991e117524c308917c1a4cf07f29223c679ca0a135c8b90a28c77)
(br 171
(k 7 22 0x5d8919211ca4fc5688f41c928898c32dc62872a2e2cc49c5d90916644c9f87f2745346196a2a441c5392602096e27c772021c4549210b60fe5d8278a24dc5084e91e1a4435832366b84c91716a4044e8892142cc992cc772862244d8a926e23c4f9ae0ee5b8b1a9e48c1ae20c59976574bc94b27e49d451234048b853ce54241a4a70832864b83b98a2b4cf1252260fe2dd1727e25c9b8b317627c628930b333cd3)
(k 8 25 0x21a8b82dc284d71d653d4d23629d33296404b196115a2a49089d0ee46d171171ae4288ba124c41c4509860b734c8f5cc2dc284c326424235cbb5d445cc517d26634c4dd5122e5f8cf072a7a264be83481a5752648493a0644997910940433c3949914423ca1127212584b78d31265745d85119e4fd4d098a4e34cbc88516630c2c82d256284a68920a2424b797d062754e29312d415322c8499e5f4168bea9a2d4498a128e9084ca1a06934c4849d0ba2d49b841202434428a145c2127295f18a54a920a115234ca78c52462a28d824d0d41c539830d32dc84ae64c49f92719ea28c088d8eb24e8b85911b22649d21075a2e478a4a9e5445cd2f10d33c1ae8693e21a9583497609935c58cbf99e5455328a3029b8a48bf2a525))))))
(br 166
(br 129
(k 8 31 0x2fe58d212a65ac35d432d22643897e242a78931366549d2964cc4a95d4c42c6a799625c518908832a435d450c551c398811ca22c10d4bcbf1210a70e25f9852662244588149c35d432ec434a11375444846ba020c54dcb187f28e4bc398459d69e8919a60ea4848098629e4cca295d11625cab94714e4785fa7e0bf28a35c6997d3322d64c88f26e24e4593d4c4ae98727e2922fcac9472be644479734cc448a12025a4a89531d514261d2f43c524b78c32b240517)
(br 101
(k 7 28 0x8b82a545142424ab83d24204e86895ab65252711e12e678a28cf1cc2445f95f16a56c9e827a9e102544cf2022985fc6719eb18ab8a2a129f88490d25433c55c9735c49ca31376ccad9632122d4729852d25ad492e655cc093d1424fcc89512ba48c2a29894f246b0824cd72de8b88b92713e2fc918712a2284a789116ac3895040a62be88f12b5150f)
(br 98
(k 5 16 0x4bd6f2ce41ca190125654c8992312f12662424d0719e90849afa0ee4a93f1274dcc3945)
(br 73
(k 7 16 0x17ea4a5623c438a12ae4347582ec98a562847588f2966b88b20e1668b8a71012a24f49898618613a12e6187d0f227ca99ae29c5088f038853274bf0e61a68ba4216627ca90c325e53c508991162cc5a9171524243993726223d13)
(br 24
(k 7 19 0x54cd312142449d3d0c340454cb30bb4dc22448a1a5444f5810b72646e44c96a5145449893a55c544a121e27c425810b22ae388ac9125d89911e21e67855c391571172744bd4911e4088b16a545211575145846b9512962844c88f2a64c53d0911ca55c458b530c2dc4e8b320e2d44c9463b8a9)
(k 8 31 0xa496e29cb393d1d614b21e2996e998910f221c3188313627c4b8909510f25a88b1322ea989ae10d2ecab8a715c49c4bcd741c4051709d19426620c759612748b92127a54c2b95d1766142897e16e4ac7311e2424c48b99e16e1766ba2603ca928093d2a24c43898612a4f47597530e9b82649d14e2d4518b72e6604448710e616e408cf0b545c49d3d30e2546195324644d0910d202a285b886883a7a404ab98654c9b8b99212025444593f20e898a4a4e1850f2909ae0a643422c538d726e57438976244e512726e30cc69793426044c91727e4f42ed531ae5a850ca711e84845d3713735c619662e64249f92b1665e46b9815144f45d94543ca1))))))
(br 129
(k 6 27 0xbf09d0b524a1a5252643113632c4395127423c912da6859908a6b4ae8950992a449cc5186988878c324e35d3d048865a4e9eb021cc1ae5d88f25e34c658c52043141c48f57c4dc2452743427e0b29ba4680917)
(k 8 26 0x28a1d527152264d085132243cb994310f4bc9f93318a21a918a490f404435511812be1ae9b9451964cd6136e51c20445a1e1ca8496302cda526eb08b52752715721ecd822e12e9990250ca79632ae65b0e5a4275010b548c65a2e574458b52b650c698c329e3aca38bb2d258cabae6186c58a4a5e25ea89534f4202aba2616355c575832a257cca8429326b4275850c52a45157b0a96c4275490cf1a449c65b421452759122e149204658692f24bc4c947434a9a4a27a27a4dc548732263ac6195d2de4351724a4984dc33c4390a6446590112554c868c355c434931c426e26e60c5a94b2fe51cb495f5d4b3859afa58c6196b49c49d3f2a24f4ae88f0b48cb2c650c99871274a39a12a22652516d1965a49f97354c0a949ccb65425eb9a2648d31)))))
(br 160
(br 76
(br 129
(k 6 22 0x54a36224398813165bca88ad21a12e978a727e054a365445a93335c8093f26257453a6e55ca3846c9d10e1ac5149f11b29c4d87326e51c40a4e28424e5a44795d27a2d4d726e30cac96f45c4a8869ca16a698a3)
(k 8 29 0x8097e4ac519370e62124f45199e18a408b393748c5a8274538b312e544bf0e628c9589f4944ac9b16654d272c651c49cb70fa4fc9796f2864cc91901123424405170b346c1cc49c7735d5707289511e5748b91b55c4944296a348838eb04ea1233c4090a50c478691092fc958a316c18417e429ae48c958a3136869310b70d70bf18a9393d20e4049b93a2542fc65059a4e9783150945c5384e91e09d12764cc09011661f4bf12a3951b09d204394cf12728c5489388496629c8389f0bf35c3153716d18a8089b2a617e9590a3022a4604c50fa565251371ae5650d5244dc849072464ac989a612f24a5b9072a649c548c50b333d130b51ca1fc4088394e4ac4f8d716e1ac41d4521a6189b92b24e5641a63b8b522e46c458a9082ab9312b41869793311e1cc3e8871464c44e96f1174349589b22654c2d5371ae4985144dceb12f30cd31011a68383f93e2b44d9270b735ca1))
(br 90
(k 0 0 0x0)
(br 64
(br 103
(k 7 22 0x9388d08d2cc4b89b202314cb1062ec32c9f0aa1764a89291b22e21c4488d24632c1cc9b26e23c4f8972263b85994e0e52eca295a13a458d31462922fa0e98d196404a291335a2125993a2b435d3d27e40452c9b10e29c4f8d312e28c40443a46b28569ca4944a88b18a15485)
(br 139
(k 7 15 0x1d65386996614e618599821a650834d092dc4f493b6a2aa254698c12ca39462ade2de27a3495a14935c6591318680850ce521249c628c15f408d424b2ac25f4568c52029581cc6590312e2344486295228447afa30c2ccc14944f44f4c518253cb793f0fa27e80a6e18224a554b711216e508c31ca29d0d)
(br 131
(k 6 17 0x7593a5095518a44ca9a4218a3e9490c34acb295928a1932ba8991b404515371212b254c318c129646c9ea461765242ec61aae3052714514235d0d)
(br 96
(k 6 16 0x32ca284ea4a12e1a89282a24a4989514512b59490816a4a598a295a1212b4e50bb0ba1949e8891ca2a8b735c40caf92124e2b4a693712aa485b8ad1a49f8c5)
(k 8 30 0x9ea4e62ca385f1121743f91b04111608935c9d08b14e48c988eb40c872de10e478a31260ba10ab294220632810e6b889274972ec20cc527e24e2ec628a92dc1669393e0fa4c4818c50d7072a6e939650874ac9f86ba264e862a9211e4989388728453c93a120d718ab786b9372565254f11e176af8931ca4fc555341450ca524b790d5349b9252366b89b16e978429450e51743683e82a8ba214a11463145105123409d0fc3785f11e4bc6b96e1fc3995f1262145991b20628c274439031265385b8870a228ca125415f21d2725e23c21457d3d24e5643942d28a6b850a2626c9f88d13e5685d89b85088549c90842a4a27a2a87f11b5f4309452024346585d9126b88d12a1764e9131364fc478c518c2842854524a5d41548f1ca5944d8b305f11e2dc9713e25e4a88d0fe4fc518eb095314c30c08eb284d3)))))
(k 8 35 0x25627cbf2b21ccae91b1d633d272ca1a4e51d657ca68870c624c818651965749e8450b227c809510a246c449ae1f41d610345c4396929608cd711e62ca989f0a255c39a4a16c168cf20212535ca1126548a30a12b42a42069288225c4d8731ca28c8509b92f3944dd5714624cd312109d4946b89319e21454a261652b2548d32ea494728698aa2fc4d96603497e5849e89f2561dc8094d22626c499751664e8654c446c6b92713a26c9589713e23c3b85484ac439ae52c9e88906a4e96514625c1ccd308a5b81a44499529a4e88f12e3ac288d32fc499754242dc2b4d719e4a8b78214d32b4519860a12cc758d30ca17cba8870d21f45193108a21a9288b12a30c711490a116657c2a4d6ab24c4518598c61ae4b92b15924e9ba4a534568478d7136434618a315a7280da4392115228449a4a534ca8451ca2243793e24283841d951425d495095424c1))))
(br 146
(k 5 14 0x548c51ca28c5a95719e2754914f5c4a8957146262548c554c428931a65146190d)
(br 134
(k 7 27 0x99ae24e9592a25743089920e226678b52c629c5f88395130c2754b146484226999211ae524839432b2758bb1070c13ad230c12aa3943a8ba0aa33c658a11822ec8109ba4681a9a25e8a8534d75140bf07f32c9d0fa3acbc8a312a30c2f2a493229260830979112819b55346791528a2ec4298949c52469)
(br 141
(k 0 0 0x0)
(br 76
(k 8 38 0x8784e9330b553c5bd8b2e624c49c9728e54469a9a4fc8a94340c568a312329c5985a9ae30c5b8cf4c44ad0912b2864055708f22a22a29a9793a21c4d8eb1866242122cc979472be22cd385b10656cc19032fcd69892745698b2ba9891510a16e408a713641c6796929630d272a24ad49035d492e64fca79692a257d312465c44794310a34ca290f2ae33c49d0920241c89893a56a985ac2fc599330e657c759531ae29c1dcb71462b46796b49c69848a46455310978d710e3ac548a314e22d3124c4c55122e4ac8091310a55d3714322e5082d4204c55644992b28e454918a116e54c2968ba0254449d452e234c54d3121230d3d060499a7aac8a10a113ab78479d619e8992b0e25449195315145565)
(k 7 26 0x398eb10224e4bca14849593d19625cac87d1165b9752620e632c5089727a54c91126109554bf0aaa629b8a48e53042442fcc140c32c0526549d2b24dc565752cc9895d10201ae408aa1e555274b707540c3509087534a4e8a727a4dc3e93132a24c5f88a0b7304c304ea42394b0b0a122242728ca060a1239549226b28498e52aa284a906ba62544448cf0ee28495)))))))))
(br 139
(br 100
(br 117
(br 138
(k 6 24 0xb9a7a908af32258c4cd5f2ae5b4235692aa59cac8c320e316978c4a3649c589231494ac4f483a72272be855869494484be88b13a57ca38ae95e554bc890a7215ea489915a2c537)
(k 8 25 0x2aa2947293a0a092b29a26c4e926645332bc26c274af1124b841c9d08a122778ea15b08a4e8fe0ab15e4ea8e13a46c4087509d25c8d04e91b4ccab8af13658c8990326e97824c6b93a608c3097142598958a511e48c5989e9414b4898a384595e9b87298325646c598754cc55446ce51544ec5791b2c2504408a13bc2bc1153d464b1040962618450fa1a56126e5049d86508126644cab11226425ca514f22c2149d02c4915845589713a29a214619334b4ef1072563bd1b0ab2264dc4c89151c56c598a526cc50ab2462b45798e0ef31446c63ae22bd250568ab075494aa92f16218e304e510730d3d08b24624c8187912230cc50b12cc1869e89e96651c4c83a95a1625088914925a2e8a3a062349713d2bd8910318951d7d))
(br 114
(br 103
(k 7 26 0x9e86f23226d210e21ac319330e64dc4b4999962663b95e48ca58434af22c2c50f12e46c15e5387326e6389ea0e10a1cc8311e31426657a5e27615e2ac529363147d0b795e25ca78850b14b416cc518e32d270af12216d29a9c96216256d2d0af654c092524212ebe84b4af6242ac4b96327ea3825caf49c15e3488d31c62a2621a46cbf)
(br 190
(k 5 20 0x9b92117e538af2962846391b21a41c9b8a7a76122c492b24a305471564bc34913)
(k 8 31 0xa19190ca43c958bf282b088f26e3024849292e1dc9188753c9c8890772943990f17e236458c10c756431d610972bc428a114129625c5f91b1622726393a25a28497846d2d30c658c715e48d27057a769ba7a12d40d630b995e5599511a10d18e4e49b8b1a36a794b2562c6282939730d632c9b89314f40c8da862e643c9f90729649c5287910a32c8d8c71829d89398a18e9184b4434af1734ec8194e1943889b0a71ac29c7705f32c14e4897e27a5292b10a30429c5051b12640c9d8c112258986286161434c32465bc629031824e49b8c7048a1a4697109e94e27483a42a6857956a384dc4e50d51cb487311621c8c92118e4b51306589d94e2aa534ac8992328984e90a5794b0869625f90309d8570ca5645395e4589c857a1a9383f90d11e40843434a7658c9f9592fe22caf92f23250ccc88f2561fc5f95621a87890a6e46d33)))
(br 99
(br 62
(k 5 17 0x28575232484818930574043489d18219497861a821145f8a087118240c6195e21433d85)
(br 138
(k 7 18 0x53a0624cd713249c604349732465f4a713650d211275653b08b1cc5c4870972145c4510819ae8082a90117d2744c92b2b25787107f15924e448c30aca76524ad10225cc10469825b48085793a25c3a8871322b4bf13b0499ae1c49c8d21aeb8897ab21264c857a061366085690e48cab)
(k 8 27 0x2e244c33caf242584608ad1951a448496ada694b7855b02284564d72020ae202a09792b22268692b25a4e440453ccf5bc504505016249288992d56c5bd690b99ae44d2f0a12829d857829caf51c8d554484578919562b4870af1550acb0a9d82b5852b248ca0949404608351a41b4a11210b413a6b88210a928928ca3021a4a74f429c2844954127a4ed4315964cb798324640c2b47315521c2bd131829382a8584aa855484368810a38eaa495d2b2156868d22bc928908484a715a5ed4721a4691903123a9360ea6b8caa02348af24a9e815525505750ad5c49092f2fa5342a9592025243987925626c4390d1161fc4983091a4e4750ca1424bcc10a72bcc28aca4a214c3)))
(br 96
(k 8 38 0x9d8750455249992323620c4791a1a4329ad0e21d4d0879052caaa664fc95a92b892f352224245211492041d4ab12e236938ae95a8a88a949274266aab2a242b4848955584043501654558aaaa92f0caa68618fa08d5244492717e48c83943156ac889a5a24e35d4112d097404a687d28258893a32127504b497d115564a4a4a26615e1ae9ba7615a8d97929222a939192d21aeb085c49d8eaaa85889d6141a4250af1945554d195122a786656108aa664ec8792f2464dd6f25a2bcaeab25041a5250af2ad3d)
(br 78
(br 107
(br 70
(k 6 26 0x5c539115564ca96927a5344488f21e124ba961091294af05553328640caf27aa48578b22642bc3c88a14a4287524a21a494d697527e52c938852065254114222c30881)
(k 8 24 0x4e429292a6e5bd394e4ab33d2121aa08ad8e604219903171454c48c485f4caa8240cd29151322088a15651ca49690aa33c850a71261f493867a8243c818c22e20a5485412364b4868612b299804222d4128e1041984548410589099a1a5a4a69032f20ccbe92d2b2ca9856041a4229490690b43e88aab21942a8a52fa5342950d1755050109d90321e159454af1155249691b5dc9102fc8b236bb90f24e40c751710ab23610a57aee6942ad890dab08c49151255048112528428646cab26614915492a821fc9390304781890a349591124341a4410f21b48a893132578910a11d410880a9a096a364fc7314e296a18caa0628293883226082998bba9a204575541d4ca8b8861236194408b8b5219ebe939282349592b45553d2aa2643e943292214404a52fa44caf2720ab4cca188312652c399220a52bccf08a91b14c3e87529620ca716d2b43083990249c29480a1e49424eb694224296856d255052f))
(br 137
(k 7 20 0x3024e4b482a99e86840a5aa68ad0d256c228408552e2654c297712743480ab229a3288516919ec09390fa22c9f88f2c2214e09ad0ca4b456a66a084b450901282bb8a511aba84098a0ea294504ab14131423434a02908a0856a024e57d0ba8ab504d690d1de162a6858a722b54702c4af51c9399914240d25)
(br 147
(k 7 26 0x2fc752861dc779624549992527aac98b2d25246245349c9622aa408450cab082998a25a97826d6f504081584a721c428589152b44ec5f88d25e5052116f40c31240c9294e2c452a3614328e908733061b4a792b1024ecbc8ad272272b79031214557d05528414750d7d2de286a086d159454282a4a36624584c0a1a28250d2f0a524a6b4b1090a665047313340caf)
(br 67
(k 6 15 0x40c478ef2b62b624280a9e9091527251ca0959086a188092611e32c9c8a14f4af1152b43088106926c26cc5)
(k 8 34 0x2949b4bc408678d22c4a3ae661cab86f032d41294565154cc46d4307348c1024d9260ee2d855a960ee818a110617d25e579411021f43098929648c41852840a2a8194e27226e5891613619e65a7e093294408a11162924da1e1214bc588ea1152724cc5894115b4bc4e4a50b62c6959430a151c32d1b2bc2bc931161ac4187523429243443d010b65794b0af4e43e88a9225044dccf0451d4308a71424781cc818cb2864ac4bd2127248ca589b11615e6794a1214046794b21a4e44793d5554f0a541c5349995b28e4b49c90f0b794a579de13240c4992e2aa48450d3d2fc0cf1d4959071de20c539590aa2c42288b2822ad3b2b42bc8a88a84d85549993715a57b2a2246920e2da978bf0af505012fa0d23084694213b2bd590ad2043e90a1392bca4857a8246cc682bca5a366653d2f2276524a0a8e27651c7d0af284308814942144584bd03294499072361bc2d83491e3bcc5)))))
(br 138
(k 7 26 0x59d812ba4f40c9395c46787f4cc292234435394cc9128629255845133224564a3afa1390f2b8a564942b22249107733c510891864c880a6e1974ed81136614a48ab10a6a495aaa4fc2353d019564d09911695c42887924a1758915a16926e4353b272494235592c44f59514325e0894eca385d2ae5a49fb122662b8a1aaa5242147908f234568c348410d5248d27a654b49212fa4cd27)
(br 146
(k 6 15 0xa38a3a1a0894851b1544dc651594f427a528650fa46c6548d3222485891e2e242a424e43f8932f246c9e9492ba40c50885092558214cf5f446c79)
(br 186
(k 6 17 0x11e2c4878d72d24dd0111225c959215044dd1914d44c2026787f13d5c4ab2b25f42fa90ac2554525270da29a8692d)
(k 8 24 0x2aa0851590c4910b2524a692d0720942281a4893125349ea42464cf11e2841550f2ca849155154555592143e8ab25627a9782d2fa535011010410625f44d87f11e2ad212c2124ac8711422654114f02ea428d92d29a5649394e11211a535011225649693931a101234cf435010fe49c3887915a2449688524211ac68808e61ac9595b2fa5848c93927a23cc309099e19e2829ea6e51c4687f07929c4f54f12112e4780c45f971484b19492fa8d84ed334348992b14d4bc4352717d4e42ba5858513d284399130626d49393728232a86af2142245a513d30c2762425bd712d29e8792564dcbe897a1a0e65bd4d22630c11a4bd4d27e46cb79491544ccaba8230a81a02528508bf14e266479470fe27a8d8ae90d1124884f5850f42a9550591f4368aca5a2acb103c8ab40433c913126d42952129e2346192709e94a14a90a362024793926e50465)))))))))
(br 88
(br 172
(br 134
(k 7 23 0xc313907332d2712353449d0f2f224eb789712539430c9312559430d2f1394044954f08aa762cc7289114a534a795734c32c929632ca56c69a261a69b880a822768c849cc34b46143a9472c689943276aa83aab628e52965165124ae95707a2bc4c86f0f61fcab923136b79470af49cb28b78af4b4479ca1f40fa6990624e5e44e4af22c574a0a0225a3944e92f3624649293943c202286698b326c3fa2a0d344ca19152ae49c9733c4b4eb)
(br 155
(k 8 32 0x11a9796724650c9f9632aa67872a8e9c91937e196878750b522c4e53d0cf25c569071de29c0ce8e689a724f4b716652c1a6878b32865543955d2c6202a09032269d8658af24c2d43953d0ea608548d313a604cc8cb1223e89d8aa94f116634658c135a20e25c459ca2a48187d2728989da8e4f44ccb54b419e89853a0614a4598a27a34c4f429ce540c40c351070c529c4a926116379952d22b44e49e96e16e608699de1125789ca8215a8c88d3ac34c34c72a7692812647a064bcbf)
(br 146
(k 3 3 0x226ad9ca578a7)
(br 183
(k 8 32 0x4b93a4ec878a928e968e511932c5a8c12ae40c498a70a93142a54122a13326c2d8a504da76554a90691dc3f90314e39449cc50a734c5a8c112e24d3d0d313d25cc30cf22697829d3d1824bcaa89322625ceb0e52e24544b96316e2544f4672bc44c7294f2e25048a89396a9c829d332264bc60a0209f986b0a0e4e4cf3165c4d295b139534af9190fe5d433d552fe55c4e53f0cb2d48194b1d650460872a7a226a389da2a15e44c3f955196808ab8cb48c6288303f9d653867a0e55827469a7624c8a96315e5d4aa891a2641c33c6087f12e2d49e8af464ae9de13b51ca7865a4658c5b94125a2b42750f0955544f4e511341c4f50113b0ef44d390878ad2724bd3d28e52c9f8ef2c255483a2a18215e25d3d1d61d6839231333bc4b51330c0fe9687728e4e4538cb1063bc839012824544b94f29655c2451933c8f)
(k 8 31 0x11311307594d41c5996328e1c45487d4b48c8830ee33cc51134ec578919de2fc44ccb11950c28e4e832c9d0a54ecb29711ca17e818c112e34c3f8af9d62be49881a7e0cb13a4d8bf35a3ad2d2721ca3acab0ef13a5a8274e52bc2949c87523c3bc698970321a41a47315e234368779824e45a9869e87289fa7a4e45f8cf41c1d4cf4b4549712ae2dc6589516a3bca188d24e51cc2899aaa65433d4d14a14aa097f2be25a91899986305130c52b6a78ad844ccf0ee3044687516a115332c65fc3ad2712753443d2d465611412ca2727289c8e52ac4897529a0ab394b296927e4bc9ca7a304ae94f4040b32ae63c54a7ab096529650c4e92f15b4ec838a188149d15)))))
(br 184
(br 117
(k 7 19 0x48d0d14d664d8995236504c08a927e4bcb488d85088d92e584cc9a62444791507798623c930c32bc54a7a2350d1ca41c899410e64fca79692464bca3a7220e3bcab14127a8c861aae1262322769e91e0ea5598b25611e7298a0a09de314549474ec5798213d48cb495b28e454a088114d4cc399131824bc3949713a2bd03)
(br 158
(k 7 28 0x2ded8ac2b0922528c50e5504a695514e14a54a66266c098713334c4ccab15e1caae8aea5611e618918a740c5bcc09672aa5b4549954553b0ab5a4244314ab4bc9293f34e11e29e1a625d810625844898632c2021789116a164618d31de4ac5f95e0af4eca90619222fc418ad13a608698cb1825997946c2ad191012decc939)
(k 8 26 0xb74ac6c4b498129a5046087534a9999930253c918a12d255c8180c47290d5043a8c14056327e6181331733950d20e53c9587529a5a4ab9032cab19869c8a0aaa2026288d93a33c28e57a4a2968a8ab1190cb09111a23c99875254b2a72394ad901182574264ae8b50aa2a49589125e5a55532a1ca32d410a70d315e32c2bc8b26c408a911e10d29a4d915274cf0912d22a49591512b2bc505011f44cca092f2ba16e26634cae84f33ca1a1a3bc838a0a02196ad92b09d51c274552944e44349fb16928698af0ea2d4838ad1ca51c4895522a8d88a8a69472aa29c699410a74048aa1a5a42bd1b24a6182a51922a4949c8ef05523cc54ec14a8695728eb986f15669c9f9b53024acc5a7216150455aca0a51ca9ca9a0cb4e52309c94a4bcad9952022ad990aa1d4af96914d266b784e4cf19532c818c346436286aaa2026082ad3927e92832d1931513)))
(br 160
(br 82
(k 8 22 0x9d4ec5a8c528e2fc6582d53d17e31527125276618658cf2de39475952236b188f13d18632c6795b18a4dc9f96353c41c929474e432c1dc6744c2bc9b9752564f4bc8552ba2724dc671a62b51911b14f16620c9f95b272679330fe4ac4ed3718625c8989d17e315012bd0133c6292b0fe2fc618ad12e49c284e51d6276698b5127116404568eb1a62d43987733a2885aa721ca49c418770622849e8ba1272049d15d1a41529ba32b084ac6294f2a4404e52ea49c30d1b1a6124950bf19655c4994d12b1ca998999475945cca104d9333945a97f05e22495a76196256a3ab62969289c90603130d0116510656ca58cb1864945a9396050d)
(br 182
(k 7 17 0x26662833846cc324e5a8869d65944b4c529ea383144193b44ca796533c51d7510d15233c2a8952b651d5515d35a5684189b98a9e846cc54044dca7132628a112a2a45a9430a74344e8730d226e5782bd4f14e67862a0e14f30c5697e2066549997f2ce2849682d49ce5)
(br 192
(k 7 19 0x9b853c4952751c4953907a25a5a833aaa578b79362564084d90615e4ac9c9860fa7589b8c524e26d5d113033a669c83d2b66d41794f2ca20d0d08f4b4759752be574aa95713a50c508b4a4a8d8ab0a74ec5789c8c54dc30c60a4e2965bcb192733c4b48d923434e5)
(k 8 22 0x75a7a29e608d220cb49610e54343953913927a928cb11a535a907d152395270e521a4b4b49752c64949ca7628e1f4aaa260bca4a554af38a5a4ba88d06926ca68a933c272aa9272b64649694d2ea4a84ccab18623cb09390694ec8998a0c3594ad04ece55944e96927a554baa0214744c4951b18623c9b95d07d53c30c7327a24e9d8619ca554cf23625c4e82aa262fc2093d0e5554658ab2ca31454a0227a4dcaa95a20c15a39495a764049288112d53c6192726c16a2a8ad28e284819651523944192d3ac404628b524eb083392b2021cc9696519e868b18830e52669d92713a09221a7295e0ce2665a89d24a49c9696544c1125a8833ac12a9695a15a9e8ba8b214f3944357927a594b08cb40449c4b8868ad575550950c20c24598a0814344352507d12e9988f18a2ba4483f93a2b4c11a595))))
(br 147
(k 7 22 0x15b2dc678af2ba30c4e4ef2561debc8bf12e265330bf55c37a1a2c29e82aab0a1a4f44ca8e5a481867a5a314ad8951ca6792d25e1bc3b8b096e55c818628fe53c95896a2628429cc30e53ac608869de25c8113b0b54348187325a4f519)
(br 134
(k 7 26 0x5cc8984bc2747726e26c8799e30c608914ec59c89aae25c26ca10c15e4ad89c9611222fc6099609da02658d31822fca18404e55744dc5299e2723f8295391ca97887860a261583d0a525c4c95e0cb44cb0a8e2bd330953bc4e55f29655c5595b14e25c878cb18234a9183ba5e2fc9b9891325a8ae8528ef1422bc61a66624bc9372b641c4c9d64654d080aba1d45a9572464e4978bf1863ac8d94b362a789b96145413a55c898ea96925)
(br 141
(k 7 22 0x13b2cd4f29c878ef0b32a45587598218a348cb2da2fd3d0fa276998af0af33c6044085794b3125844b8e533c608d3404c885a4e55e44ed252c63028a82ccc594a53c3ead230c608ef3129d93322a4acc89791d63143499512258d5d)
(br 166
(br 128
(k 6 17 0xa52bd3713a2fcba9551a63043a8628c114224c488bf32a294e504ea262445592a44caf196614ad9430af43c9192b13655d4f075584ae833ca52044ed6308f2726187d)
(br 167
(k 5 23 0x9d98a4fc3a8b50e62dd2d246574579555844b52b2de55c8784893a5a4a182852d51c9789b8cf4e44e53d)
(br 177
(k 6 13 0xb792d44c3051925e50c95887907119584958ef31439830289a5a4bcc58ef33255ccf17e17f464958ef15e1ccb798626451d69)
(k 8 24 0x1811131424cd130c51545cd8529626e9e8bf0eb41c4dd2b6053914b14ab085796130c272c087748c0cb2953725656cc28ab1814ccba819ec5b029c8b0986574c4a7627211e4dc4a8752966d4bcade978999130e533c508552f22d2a3a5a15e62c75b2a27a40c6190713f246759332fe4bc4cc97a56614a18b0a2614abcb820ba9524e4268ab18644c968616851912b25a43c2c9331f40be8982bc47b6e5d4c493f2ba9d95708f40c2bc931392740be4a8e52322fcab03ac8985d3945aac234aaa97915548cab98b32a4ac5953913951d2d0618fe4ed2f089a724dc8c92b1862fcb3132488758ef25a2fc4b8b092d2bca18a3a261d69982056130cc102ac5cd3714a4f5391962fc2fc9ea0e15e4cc728832aa2443bc2b32e2fc9d102c091918656ca19c127e0e50fe664bf8b31064fd3d246b092f5b423244d612564e591))))
(br 155
(k 7 20 0x294a596117f4ccaf84f4914b451d390b98c15a49caba28e394b08d214b3ad950eb58c6c53f13d28e3629c95f2f2464ad8bf196b69430998e512e9c87299e2cc6292f1394fc4095f0e64ed131130c13ac348bf13933cca96d0912b44684e4eb314408658eaaa8604196819832465e45694a9e8c52da24440d6153c4fcb194f2462045989321e40c608bf1a6808184eb1f45a4959472f24e44ec7d4944e515)
(k 8 29 0x728a394e33c3487d30a4fc77881a0e50c33d130b61ca5789994a464ceac2256c88714ec4b59916f58c58501161454ae8a5a4a10f2d427457952074188ad11a1d41812bd1320e4049e92b14e3145f86291e2dce50c50c521e4056112e2b4979632964649e95f2865288992215e2945909d0cf2ac16d33c6598116aaa8a916624452a262262c8679b114224cc0903116244598b71524fc5ab320cf44d630ab1963589717e3982c8e530c1a52509715646480aba9c81f5250ea1ca52af22de27a34c56913152b09230813bc5bd2f15e56c5b8aea321ca60873047a7a6189ea5625aa389e93a2768a9d622640c9f8e529656ca195d25e23c4f4a512b3ac8a9191814941f59918658d6908f0e521e2a44b52b1de25a898af2864056116a2949795d24a5a54f)))))))))
(br 82
(br 178
(br 128
(k 8 35 0x2929d8712ae58c3d8650fa2244195f28e21c4d94d29e56c4dc1cd3b14e24c4fd5b1ae55c4dd632bc4ed4b2721ae4e54309b95e8189da463062bcb19231664784f51b22c33cad09b2066285a4b795727250caf25c0a69c90915a5644899911640c9198544c4bc1526b92f4fcb78b1a1e25cab8bf18a5b85991b0fe314810b4a364244894328244cab98117e868a096f30c14f524a087715a122599432ee30c86a364dc9c8ab2261d45093b20e2dc40a560d728655c9f82f12620c4d94729e2dc579850b222443a762843495b0af0e64250f0f2102958102664bc90a20c1e87711e284538bf10e16c3ca3615e4597729ea485492e10248891a9a40c2bd3918644c8695932c276658478d72bc5687f12e27e46c5f9614244dd4d0a916e408b08af30c3c8a581c4af5341cc314341965591b10927259cbf332264408ad2144dc9588b20655c61a260971869cab224432ca788784b9862bd2b11e1ae9b9234f4e5)
(br 103
(br 64
(k 7 29 0x11a978692ce214771364dc92a1e26e4598132246426d410851fc22c9b91920e58c9f87f3943948f10613aa384594e11620c3f87722410a48c9988da126595913b22c2a4b32c61fc4195611b2cd4f04e9664885b92e1968983489e90a504d309d09e3944b8851963a89d95a28e5044187f25e1a43b897113274c5)
(br 200
(k 3 6 0x4ec3a83127e494a4941)
(br 56
(k 7 24 0x1411374e4af23215e9287302115e4950f28e166418a792e2444e487a7a08514c890591d425c8d98a15e09d4e5711a443457a1a48ca194b2b24dca790727a3bc4d88f12e2445593a20c4491a0a94e44517122653c8c8ab0ea51ca19371de41c3486b0fa20c4d897126114629a626e26e6b9ca0cb46cbf1412721d424d4719627a8d8830af43c214bf0a931420c579a625c4f49ca1210a2750d0cb39581)
(k 8 24 0x13a4cc8c9371dc5c47f29220c2487d27e0570fe1a4ac88f26e15e45a721ae06e598992b23148ca964885791b2de2cc3d05795632c248578ae1225f88f0f2428b8aba166398488a086b11e4587f21e07f5044790f0e68d8990af122978498911360c44e8425485789d90a8684e5411391362b43990716e3153b58c4f441947272928b882828d9574f43c875104868a09ca5848c93f53c1dc970458731069d91934c4ec23cc51522243b8851334f4578a496132c4bd4f24641c46a121410fa1e4b196f212549850e634c2c88f141274928e52ba43513))))
(br 98
(k 6 16 0x1652b302644b892f29e5048c902093196a09520923a89e9a62263882a53d27234d0f03892e618a0a120622729d84251b21e17e29c9d26ea480ad7116429ccb2ba40c23d190974bc23d910bf2a491)
(br 200
(k 4 11 0x750eb5247514e32c5795d30286848a321c42b541)
(br 153
(k 8 30 0x11e2cc8d8570e622c559224bc778b78b0a7e4bc7788f0b330c5251b0579961ec47a6e1962854108a29234d0d15a538e54f43b95d302434328ad2064e4548731162ac9b8b522626c4492b21e35c209410c44f4158d31de3888488918643c6b9030ee1047f01243993a1d4912ae564659630be26c8c8af11210446cc330240ca097e0bf4f46b8578e52b25349e9862a4206504bf2742fc8f08f4e42fc3f8a912e1c45a8ad11655887a6e06a2fc434c334c23c6994249809e5789b2925741e8a90fe1946593f0921ec4788b0e625c848bf186a08d32dc2265b94715635c4f4a71221fc524c30a734cae90323226e274698ef0e625c95a8229a4f44eb021db212658712824bc3f8ef136604a90e52841964e9122b481)
(k 8 24 0x1372448da5e52c9189d0c32cc9c8ab2564dc186204a734c448a9046cb335c29c274af09d48d3b1375649c840a5625c6199627601d244cb1612242c8971323ac3f8b715230cb54f448c5992f13a8484bc578c3244930578b51de2453b141424710979ae48c95963139246504549714246197e1d640c6997117e424b085fa4630c97a322c2504759092e24acbe8c323248d5b01068d9ae4accb21e4e4188bf0e234c898a098692824a48c4094146d4711b35c4b9631ca4bca6835d3d4dc48c492b623c9c8699561025b9422464950d))))))
(br 160
(br 128
(k 8 30 0x8913b0af2ea2fc4d88108935c3fa66524499524342a81cd0928eb794d2eaca9132b2204499492361fce493a16e4585f89d952428434bf0bf2a445aae4dc2dd630b76dc2a4c50690084a94cc4686932c2a96d2b22145097b26e53c9713b3629f85d53f05f18a32cab9230cb15e1cc4293f2929da3625c2a99e0d715e4bc398972922851b36e22c5b93d2b244c2750926e4fd690548cf4249588552c25e4dd4f2768182a4974e45d43893b2c26182763996e62cbe93729e33c1614cc9c96e254ab8a729e58c1ac8528633c1cd3725624c17cbf139154af2960af424970bf27658cab84088517d1b0af14f4e44394d26e2882128d96d27e23c5797e3889993740c2bcad0930d64ec8191b14e15e4598621230c990b7284e5)
(br 98
(k 6 16 0x1d6b0a4e53c3fa8e1544cc9cade1d69b841a3626627563075a8ea4849ca90f419c69055292698928cb4ac2669ca762724848b)
(br 103
(k 8 27 0x15e0c0849ade5594f2c65788127e15e2149d13352c2dd2735c49cb311e0d72bc7f16f43443448c6711692a86214be98120e224a485989995eae9470b22faa7859a4e55cb18b7a1a1669290924624d1b13d1265f87308919622c8314734c1ae9e93f226464a489929649c242578e656850caf2ae9c8578ad15232c9c92e06946c3e9432ce13327a4e9372dc698550a22149f89092e24c3f835ca78ee5786588127a1444189323615e6b8b227a23c3e89315e548658e221a24c4f4cb2fc2369e8b749c24e2bc715e425c578812b4e5)
(k 8 27 0x49ca192329646cb08ab21265831112264409710fe1648392f04849d9231424953d30c4584096e4345585593a24e9c89c9122724f451c89276434b50509862756329c52d2b06b16a0af09d29c16c8940c2394b0be9e8b70a226438881152434559630fe44c2d4831866b8618af2b435c9587f2cc29e4951b14e4e45687311e5646188d9ae232be8990ad1044dd5b0a72acb090d0a25f829d3d1122b4478ab0a21c4958b319622c728a91ae1864246b8712fc9316728644c3d8971161ae46c9b94d2262cc398811162845a9ae5fc5591b0fa51c3d8771364249394e25c9c99627a6192b15a09e95e6b94927226c758732ae0af4f53b12e4248c8539a62848992b15a30cb71de1ca16a3953d32a4ac1051929a4256106b96e30c7f0e50ab4dcbf09793a2243884e9a64ac2bc7f132144ae8bf29230c50a1a1ca27a8d84589732c698728672d48689d24d33))))
(br 80
(k 5 15 0xea5849392b16a61880a1a4dc5b8b30fe1cc558868b311e4985b9ae15e0729b880a1a1445589391a204cb)
(br 166
(br 97
(k 6 16 0x15e44c8c9232764e425c810af0e28689c91615e3982d9d640c25c1d4912324849309c91e628658f221a698b5)
(br 151
(k 7 19 0x59d6f2b652ca199e122538ad9334849d0915e4448a4a7a1060620fa5593f36a678810398ee5989d2962924acbf4e4909792b269cab8930e661caf94b4cc212a492e8089096a2922fa7598a2425f4b7a061955a4a5a6e1635bca593720615e999a610d0c49997918a46591)
(k 8 25 0xf25c44794b0aa55d0133c404913422642888112324e22c27225dad10f4ac4094f13d49c8c8892343a89d94e6588ca060e24984f44ad0123466d090a25f82766789117e124be88b2b61f49d0b891a1e4be891404275a111214433c810ea2e2538939ae9082064882897107943481a022129e8658e229c244cf101224918dc85ba1249c7588b66c44cb0ab22929b84ec80937245810d72048d4cc13333caf27a51c1f8310a224c424bf16e2644084534c244389331a65a847890a9234cc51011014cc314204cb2ae1275844093918a55d592d2102a4832d6118a34c498af0a22289c85587f35c1ccbf12e80a7a24e4c8b096f5c44ad91139226b99372b25a4ae9796e4c094312e3ac2bcd31330cb4043104e9a64ed2b16a1ae3d89ca4e5250d1012e2584a1818a7a2c2a485990217e69855a72848b093d464405030b9ac2266578750b51de2bd3b1022de8197d48577)))
(k 8 36 0x809492ae5a4429273224fc548eb2c640c898d34bc6956f1962d4a19b11cabe9333022dab09231774dca38c28e51125cc5682512a2dcc68b7a5e202a49792b62145491a0c52455d32a05e4d71cab0a6640c7593b0bf4bc424b712f5a427217e32c809431a6998e5694758b72ae5a58116f152585951011c4584b5181314ae86292f3165a57113b48c585271816153d17918a12e585012ba61810f695771a530d3d38a67433d8b18b6145bd5d32a224a3861a0228e6289da4618a9b8ad8d35f4819025d40c0a7a559752da2dd6f2fa314938879794dc2456128e1221d4c346426e6853905161433d1943426ebb93d1864bd25)))))
(br 160
(br 70
(br 103
(br 74
(k 5 14 0x5baba5797921a554a4975102114a68713022cc65819)
(br 42
(k 5 14 0x2721084e88215e6b88317e2cc554c70ca102429790a2184808e5)
(br 84
(k 7 21 0xe646cb195727e51c9287f24e2fc4b86718e0d724a20a7206f065594d705a084ba8b29ca24a448672bc9089eaaa44c2c90729e4bc8524248c108890c24ec9c8e516e31c3ea1215e1654dc9d9ae4e49191310a4f4aa94b0d72cc5fa0213d104ad)
(k 8 26 0x48440856c9b266728b329a4e80ee578d72748693308153435c8313b16420d131041a5092f20e52bc349ae236928bf434a49390851646388f13929c598831392b5650e54042884945581520234c868a71a4598250e2308394710a21841a5952122057502509d0e2204908a192e46c939ca15e8985f02bc410e24e92124a3988d90927656c9993f2920b413a72a721660c9ae0578e24e4d70ce49c204b30bf4845388f1062b42c89a0691c4a4af213a9e8512ba40555159067424350848d727217c289010b218457882228869123020cb1c50d071484229490b71646388f10619c5686d0c222413a9082d0daba88d9661448088119410a31c9d1092bc1066ba4a302ba812e929232664f49d21aaa95d09d49c13a9da261095944497931a48c9b9332324949e9812ea575590da17c4d8512024c87d))))
(br 128
(k 7 35 0x4e45095d2364dc424435332b64acb09372fa5a441ae663c5386111625cb7206264ae8550ab34c9d8ad394654c30569864a84506bb52328618fa0e54cc329490e52fca90af0fa65835cb744c2bc0fe2bc459ca44c4dcd72dc4b8ad17e30caaaca072a724e9c12c2644c49c5112654ce98d0e230c9e9492ba204b48952caac84c84e91b4248685f1025745089b27644c6985515a42816e399422a434c8d90a2ca898973522b41689318632cb3)
(br 62
(k 4 7 0xaf5e46987297e152658c329c44865)
(br 153
(k 7 20 0xbf15e548811215549d11939412e5f8b28ca2049d96f4242dc7f0cb284395750bf15435c578552de4989c9a61665688d8a730c11b1549daaa0e64e923196184b09192ca21232982102304ab8cb2761449c87114213a728898d759435d95212714618cb17e584b899136aaa9c92caa6872aba2124c8c09bd272574654341391ae5845493a5b8930d72fc6591207330424ca90d228495)
(k 8 32 0xb793a4ec89a42574b48a912546c638c326e0b47788917e6acb786b8aa34d3d2b61ae30c57ac61ae30c9b926c0824a6b98e2cc5f8cb22634c618eb2de25c578a95d420c1a4a719c2042745b9ae34c8990d06919c658c31641474845490d555bd031d25274509320bf2a491a722965d52b0370a3a422a98201d6429529e863a321529c8a3aba0b4898c321a3058159449c4342753d55451ca90d758c2a539054a8eb2893a5610660b521662a441975194274659191362fc498a920630ce51752b4204a49230ce4ec9790712644c418cb02bcad88908617c4956329cd598727e6388b0ce394a911e27a558b71660d25f89e9a630c5549c8b70422242a95a5e4389750a230486ab20852a4448729421ca6b8b71664ec618d308a27a2a4931823023297542428495)))))
(br 64
(br 86
(k 6 22 0x10e6386f1de1cc508cf2fa134998b72022244987284fd012965bc8c8b2a7a1ca6198e21c3952706393a6b8729d6564690b68d2908908ca8d2aa872916226564909520b7a76404c70b42b2808cf19427480895186598c1)
(br 97
(k 5 18 0x49c9592e214928672663ac6b8ef0e658425ce50fe22c6090d0972cc18499)
(br 98
(k 7 21 0x143106939ca1bccb0610de3487f10a4d89311e25a898d305f16e33849d6f1544ad3723620e19641896a5652c214e526622c8d9560de49c6993328e19c3494e22625c590264a705514e5648527a30424c9b3948984e9060e54eca91473bc41c9b9212e64f4b792722655c538972925b826eb293d25a46c919ca52489a662464b52b3ac4f4899191234acb313b1a62143489b26646c5394b12e56501)
(br 74
(k 5 12 0x35d492ba84903276809331120c226c6b96e27624cc109d32c2dc638b333c53499)
(br 50
(k 6 21 0x424c716e15c2686b8cb33cac98124e494968770c724c4047f084a0218e3048187f2acc08b724e4486390a10a4c8b310e3ac2a869)
(br 96
(k 4 11 0x1212661a49f82d2b21f45497d2ca51c9d)
(br 89
(k 6 17 0x678e646c551a63bc4789725a29c438cb2ca264548152554d7424450f6679270aa34c198a111e4944b92b10e428eb)
(br 42
(k 6 22 0x24a1d635d0324e18c699232b217c4d94e4253d2ba1849590129206b94d05e1643393a25cae88b5546393b25a20cb70fa24c10a9d99e097266aa885174654e5)
(k 8 47 0x1ae10608da66399212ae4fc31871152679370d656c808a70f622ca19231064e9192be1bc2f88f2566594725a19629ca107324c19e5b93653c4b8209571fc819ca2644ed2509193a49527040cd72021427297508b2763e80fa508993949185a1a4a70e60de4bc8189713217c398a90fe5586b872a024243e9262025b85b90933cc705392710602d33ccb3064acb195b25e4fc999010424b726e4ac249812ee49ce530616eb194f12748c32c4988a16c4191b5bc4945592e14e8193a0a115626ce51de23c418a70d72026386d24a0b42145f2a4404348851755504b8a10fa264c705b903404cb0ae49c498a721c1ae6790121226449c7d2ea28513029cd705b1147298e1342e87d0a14cc31c4e932156499d60c70ab0ee1cc4193a728670854042e9a615226489)))))))))
(br 134
(k 6 20 0x52cbf13625c9593b1d62cc5b88318e16e2d416e4ed651f49688313652ce514d404184a72ba2540da29ca692316a2149b92d1d64ece5284618424808cf0d24dc97ade2fc4baaa0a389726eb292d2745395556418525)
(br 141
(k 8 23 0x29c478d710a22c56818cd70ca22c411a61cc106628d20d25087592e10e5a8b69472ac314b30c527a1a4bf14724c4f45f87f0972d45698612529caf061a7a9982744f410525594288612ea0b4ae8578d26b8ad2da3946389518a6781a4d710e3ac448a11662d4958c318a5a4bc8e55f40c2b68c515e15e3ea020d72cc0d71064e90a5f8999163ac2a4c70ba5d44ccb50c73942cd3b12a34c34c29ca918e0d25f9332862d4338ef13b20c9584286622c292958bf0bf2564ed4312b4f4759560be5998a18e508838af2e23945089530d09)
(br 155
(k 5 20 0x9e8bf2aa998870fa31c728a7147314394eb14240c4a9490af4fca7881a0220633d3b0a75a431525)
(br 183
(k 8 23 0x13629c808af07d2465546299e2cc9381066289320e1fc389014245783953d11241ca48312aa1c4809ae4e86d1491ca56833caf25441cb314e3bc4d88920e53c72901246184938c533c2885f2148184193315a49c598999d64b85592320e55c4289b16624c4b8ef2062bc44862a324b4b51420c5424418b315a1cc5a8870b5166578ef29e6985484ece513b20c2d94710e628ad12b2bc8184d90a18a394eb10349c52ca492b2b62b4819ae292aa89e9420ae8970c233ce514e31509404194da97d19e5649506924640c3991910a284578932d4c70ad0e531cc3)
(br 153
(k 0 0 0x0)
(br 190
(k 7 21 0xa74fce52ac4ad2f11e7592731429c9b06121c1ca75a32067274af17e2b433c939ae5e450862a0240c4945785799e4ac4250112560c1a5790cf4bcd309f9ae464568a12063ac9584a9a649c5a8e630c424424a11092a44ad5512b464ba96927e6049390324618a428808d72545a83150910e2243689516a29c3990310a284148af18649c6b8ad4ec60435d4724e40c9f9752d230c44979494c7)
(k 8 22 0xb55b472ada51c55d2d1143697129240c0b55d31a18aa68a10ad1528085390a25449cbf9492c656cab92f142aa872884a9aba8538ad27627452cc52065fc9e96915555c41c95a5a5242855d594029c41275472a4389ad09d33c958b5085314a48892e21b4288a149419c498c315e29c7293b2ea5e4388bf0be5346b8a115d256809691f44ac49c4298a18a9d8b711240c968af0a72845d12d1653940823e93b4ac41872a9a40cbc83b87593640c4989d226308ad0614f42124e8e62565786789fa5e6b830872a5a48c4a94e1d64249e93b18155c27662a5a19e9f86792605a48d710e55e4524a70e240cae8951a4292535c535a2148195d1522884ac58d2f181494c529a2cc969790a94f45f845226224578d71744bca112b0c525e22c56aca5549d92308929a9f862ab215eba903404ab)))))))))
(br 76
(br 80
(k 5 14 0x18e29d2f1d431cc30a74b4395810fa0c325a6392e073404729792543d88b0c32bc598b5)
(k 8 29 0x1ec4243a933206244a489eae240897a322da244209a93144a86289eae2388628a207b314b6b22322464b50e524e464b48b70a231c40a1a02398a0f4428b31a615231c598f635c5b8bf15e07b27a0f64245b94e2cc8117e1c49d6042bd7121a2e25a89113a4f4878d717e49cc493b2fa425813222dc558c721a29c92b5a09d2e25f88f14e14e2fc93883156394c50822dc6390d24a34835c349375dc510cf035d6f4f45bcc51551c44f5255c4869374bd5909b27a22c4e90f2961f4438af28e4fca194921a48c3d9892ee49d1505799e1cc3f8a71712fc3684510a3944a85fa2a23c8d86ba1a302928ac98e464c88511122dc8d0c707b524b499121a30810a6392b2461cd3d1554349d8274e518e1844b95d2925b87d12226cba85faca149424cf12a34c4bcc50af45489a0226e4ec8a9131d627a8c92d24e568aa94d16e4f43098114e31c4090115923c244499692b4c3))
(br 96
(k 7 26 0x12106143405793365448a5e868650ea5241098110d242b88559816146052b14b4dd0110d5d40958aac49094348918d2044cc6050d27424c7d039a6651c438971863ac169b90fa1243088919457839292244aa8a110224d0d594ac8909712560245796104a4043a9491529e919)
(k 8 33 0x154181404819331ca22c552725093d2120949993d2b651c7593925e2bd55322584358509966b81ae9e9426387292106045518eaa8932324091221a395590412fc29cc309c9ca288578b2266404610728849ae408c717e159205611261849c9490b22bccf0849025c4c489312e22c758c72064e42893717e2ac578292f26442c8c30d448472aea1714249593717e30cc8901594274b89011660a12265b93334c274d71862fc458970b233cac8ea072ae2849591c45941dce51e418e212b2a1a6a45b84927a114a48590c2584909752b23287d0ab89395e40cbf2ca194308970e60bf2bcab0ea14216490873156434808eb2ba25cb310214415e90899a1a4e48c88112e658c32440d72cc5b8ca44c938871d62bc4188f2062fc6389d0fa18ea499114e65428959142484aa9392a42c2205092b222467880a1a46495)))))))
(br 145
(br 100
(br 117
(k 8 25 0x1562b45189b1dcbc9374543e94d2761a44585b28253c9f9210a0aca4549d8c516228d1b080a369685d8bf49c4644e9de04c95a28e5bcab0be21cc098e57cb988d1162829b8394c727c9f92d1223045884298a49c52a261252425f8c5125264c3856a9e464504b10bf27c4dd1510120c5184898649c2ad4740c256618e528a23c899390fa4948189914621c938a513e2c4a10bf93d26e494bf1574bca389b8ee2ae4d93912f4545d881a4226e4bcc38c115a2c4b993f46440d2727628533)
(br 137
(k 8 29 0x49ccf11a2842ec2029b947085314a9919085595071074ec4684e8b12442eca11561e44d8fa2b4598a2a4a19e4c93f1161220912ec9d0ce28e4949393e21c294c520e33c598990c539456a1e29e2ec1f50722a6089281f5411a44085728619c838ab13e0aa4193a0742385f0e25d833d6326c154731452b42b4348ab22c46856925116234269272ae1d44e88729e4c81f4e50aa5149c925156508565254546098e0ea4bc9d883976584af88d1321ac4f8790a1244598489622942946528a43431d271164fc728c530c22a8799618a43cef)
(br 97
(k 8 44 0x18e18e8189b0e61e54f2a21949297f2e614ead89f14a20c4294316632c6292b0d629e908a12e21dc869410a25649d8b18a10ee5182508a478650fa16c3c8731060ea4286720612d29c3c87304ecc528c8f1421943395721c23d2f05d98a4f862a4e20646953030a7a154c70c726c24462932176528818c72b5070a18ea053a9e28656a0e52ca38538ad40c3e881ab2638b317627c9d88d18a2950105d8a10d25048f18a494a29620a12b21712844187d2ec2296521a195070c24645989b0d627ca092716253492945304458434a727a21c4d9010ca314958cb11e2cc52885116304488a31fc465330c74fc22cef22a39446cbf)
(k 8 26 0x2c54f166394838ab19e27641c3e9192724fc508bb26e50446c429670ee132838a0a1a0fa43d5727221a9999e1423f8434a29391469d93d27c22d212944f97653c4086d14632c3c93f2424b43093922a1fc4593329c4ccc114111229c9590d28a464609212de4fca391531c97855d0f14e5f97908ca8a1e429c8718a51c4c8a320222c908838ab26c3f93f25e14e63a0635aac89ea9e304a993f286968a114a2c2a68cb2762768c945041d2d5bcaa94518e26c6095327ea083050d27aa393913d4845048b053d5530e27c5288530230496939162504a28e551c628a7a0e4dc484bf40c2650f10314d29c508ad2822cc9ea662368aa4e087b620a2a89393321e4428a10e252a4a14527a5dc9b94318a484598ab14e9d9070a546c3f9870c5182bc85b0c128429d390c52144c925282464ef))))
(br 88
(br 160
(k 8 33 0x17e6183e89540c3386d1a66f49287f27e2d47288d14a618a22742853714529c5152d14d32cc1840d3d49cac83942fd2720e3050318a404630a28bf5c493a3620649c9905d90d09f30411e5182a9763143b86f1322d4bf98627493a0e1769b96f27e34c659334ec1321caa697e51c9d9714c42d44ccc12362a4869de14a13e4dcad8ef4ec9987f1a6264585271071349f85b262404ab8cb2dc4ecab0bb23614a2ec4e87f2a64c42486d0c21f47724e4fc5485b1462024c4cb0694b4778d309a67855c9528a2ae4b4a9aa251c4c8b324a21a0bb4b54f2e254caa90726e51ccf0b616e4944789d0fe22ca10b71362b49c85512a308b89531325ecc312d314434b512f28e41cc113b19e9f825626a5a548699de2026584ca4e8989390d26e3944f8bb2ae1fca392f17e1a65082592f0fe2b4a78a6b0658cb88991864fc4f93b28e8189b92f30651c9c95914a46c3e8d31422649d8a7186315010bb44ceb)
(br 184
(br 119
(k 5 15 0xa38b7232758a7a1e4fc678d328629e8da764949c89c94b41c2757315219e89915)
(br 117
(k 4 11 0xa740ca29132364348a85b3024ecab931)
(br 137
(k 5 19 0x24a5147729e5350f2c2464989432de3029d93f1521969c85315616e4c86587f1a653ccf07730c4e507)
(br 97
(k 7 32 0x14f2b683919053d3d41d51272264d191b2624942a24e4ad92f236838bb2ee4944aaf2454a58e52664789c9452dc30e5e4a194f18a404378a7ab683997266c78b38b52363f82fd3d2e650c989332724549d94e0e641d5714d2c65ec8f1421b44c8b541c6991b10656c9594326252c8a9330a329c5f93930e49408f40c5d8b72e68390d17ebc9570fea382fd3d24a4349d87f1c429e8da7e2cc2d8cb)
(k 8 28 0x9943c8f22a4e46996716a4944f8b994708788b13e3b86f2962065845d9332aa5155753c1dc6597e2aca997d05d21e8d8530952640cb2fc9d2d4291161f4a68cf13e62cbe887a8e26453cb515654c8d95b2024ed671034948c8a3a5e9888d94e0ee40d072f217622c2fc9893d2762ae548e50bf2ec27cd308b33c2fcb543c13c5309ea064345150f4bc4f4494bf09d33c43d4d2a216a9c91908e27c86ace14f22d0713119e5394a29a25618a51c549451765449ea9e41c418bf24a1340824095108a916234548630b633c295252743f996182379531662650f25e5e4b7052a0e2d4274cb28424a55c9c9032953f)))))
(br 178
(k 8 34 0x2ae294276478d325e868611821142c8a88ee3a8a518a30a9c8478d21bcc341c29e83a322764f826d3b12d3145d8cf2728791513b2d426ccb24a060a1a554a8a7653c549852a630cb397913b5648a93924a464aba661423f84ed0f4fc4353704ed5128e4048391953c2be87a4a2ac2dc9904d31425a54d0f4fc16f4b4a29a658c8c9152725ec9f8a2a1e4dccf0c296a4948699629a41c658670b64544c8b51a661a26053d6f28cc32664948a96727e2d4a70a514d1614eca990d2c668ca284886b1461ec33847a8a1dc448832ec6989d1828389d8c61a64c853a721fc53d2f10d25e4045495930627d792664fc9b8ab16a49465a06083a9a618538c632cac98324a46c4c8a919e43c5597e0374dc0ad40cab80dd3722c4d87b16e5f85f4cc3f89b94e51c8d88130e16c59d3b0a72846189f0bf29e979d6102494204a7a322a22a2508b7a8a5e44891943443599152454ef)
(br 166
(k 8 31 0x2597914e2c6808a30a1434c31322d50727e4dc8786190349c404619552c24b4a192b3ac7045b8c121e1425a85aa1a17641c93901116304a292d27c62a2630e49d190bf26e61c4098f18129cb095310358c41d012e62dc878ab4f44dc938b60bb41c2d85aa063ac9f88f2269d8878c3a1a24e5393732c4045399e1969888396328627c53927226167405612fa202a98bf10143440d2f15b4dc9f8c099155c44c81996176a2840c4c84f51ccd847ab630cc7887a7a4bc2a4a71453acd693b25654c9b8b74c427e25ac095b44ccf14717e4fcb990719e4ed1914707d0aa8093d2854f14a314af9990fe5e4a89592aa4c421a6595518234c398ee2ecc797b1312fc97a1e56c9e9532ae16e6793f081ac22852712730c9b84dd0325e49c2d93b3ac40d390b72cc4e4a74cc2c2618eb0c310f13e608cf20e44c62a7629e98883a7a1868c8a92f2294ef)
(k 8 21 0x9944d0d41d2710d5545a8939ca2750718a52c9eb8a54c9f84354f44c4354515321a92a5a1390cf43d1316c33cab14f04eade30c559534b531113294778618b1ace5ec5a92716f24e7791514f43c28ca70cf4949fa7610d2f28792514e4dc2fd271866585a955272514132989364947792f2024549389899654c618ab26e55d330bfa32454998a30fe27c609792ae26c558bb2024bc898bf3ac12223c869ca4055f1762a457c7d0ae1cc41852a6214f49c9b2fc27a4792d13622ca59372720b43f9451751d50708f2644c49394e14f23c9390f4ec0e641c3e89949c528d314f3148097319643ca29250bf1329891527c57c57d2725e20c9d89913e454a39d61734cc9f89f28a4344091512a51c6587d30e2d49293b2ad03)))))
(br 82
(br 178
(br 128
(k 7 28 0x2dcbb11b4ecbb18a51c4c816ea0a765189b15a6788f13e1e44892f27e2a4868b3020e9c9512144097655c568c5132898ab9d6086a1246c8526e534bf107212434a113940c51c519962369e81e8911ca6184250709130c629390f251c9f8a7a6e434478cb19e538a98244bb18a40c95a9a4fc8d93d0fa2a50f)
(br 103
(k 8 27 0x4091b145424b387127a839412c629cad9432de214548b34ec998cb1414dc5152f13d4fc4ed0f2ae122584a98e516656cb68ab2c60b2ac820a8a50c548cb27a4dc99a722ae54c9d9392fa5646593711b29e29ca194b26e644a091920525022846c2da763e83711650c999252ec1c4b31321e4348b70b70b7514b392543c46cbf4342dc13b515091095449c979071494bb0812dea785d9ca166212409a614c504990854fc5689b98a21e1fcbc8ab1762b49b92232d1309f226244ef)
(k 8 30 0x30c5c4852964e49b8ab21a22c4e8770fe225070eb03f95129c40d452448390f05450d23251c9153c92853a1230c5497e2cc5089e96e1c489869a7610f0a144c434812125b8911664cc9e91928640c1227593d21a424bf05fa5e40c9b8e228255d1b0869372fc8494e2b25654f4f4bc8e516a534e888cb824ac869130a2a76849b125e4e41429e9395c4c883a8a11121f4228a31ca6241caa22e230227aa790920455a8213b29c879830ea116b88a11062ac6913b20643d5b091089204848831423f85394f1421a661840a1228c5a84093a5b84ec7d087424424a1186388a09712c24dc868312ae1d4a693d2f22d4bf41cbb0a09a61c45a8698bf0e29e8b714228c549de16629c5a8b724a424388c314244ccb09ca7643cbc93329e4fc5489c99640c978aca7a1394ed1926e13a5b92513b50428a8191b1074f4c8961232424bf0eb3bcc5)))
(br 119
(k 4 12 0x13b19ccf1861cc3f89d18a4ac87862a9a2fc518a9)
(br 160
(br 131
(k 7 22 0x408b50d21c4418a114e156849762b45b92f1324f45852711e08249cbf09e9032ecc311316e2fd01029a50aa25d957272212728ad28e18c2ecb712f2ac424aba02264478ee0b892b5444e89ba024e453d0324e21a8d89eafe5d8ab1632965b95b28a23d3b0bc9ca4f44489d95223c2ec9d14616c4c89396e4dc8994505453b2ecc69794345385fa4234ca98ad33c2b69d8a928e46c69953256484c5)
(k 8 26 0x13d1374847590927e2cc4c81cc5d94b15249d1b1a61764292f26623c23c1f19646c5689f1a69b94f1014c41f52114e10e2652740c4c453ab629e49d3f0aba36a397e30c8984dc7592755c5394b26628c6995b1524fc9e96e19662834ceb2ce394ad8a313749d3b15724a1fc55d012f22026595b27a2ae99865a8e59c46d2708da0251c4d8830d24c82122ec8546cd309d29c45816cb312732ca30992b44ecb70809524e44198a6788090d12a39455c7f3020bb44d092b64cc4388511623c6593d23640ca1))
(br 141
(k 0 0 0x0)
(br 80
(k 6 20 0x27d4725e6344595b21e51451487ac220e39493b0e21e808a9a7a4dc9c89eaf213e54cc092f1d64e5091565d881a6621c478cb)
(br 172
(k 8 22 0x29c17e53d0755c629010cf0d68a7a1a9da0e56d0916a4cc4349b9d608393ea898946414529a9d951424298990bb4645684f98a5e45aa262a22ae8985130292893853a0e4dd3d0ab24a54c9393714e4cc628cf1134ed3110708688141cbb2624049987f27e4bc434eb17e618494b399e5e49989e9095844248f1134fc4cc84a0246429a4950f43443c891462ac4f4b518654c9b8a718a65853cbb131314a890115621d5110621c5e4545333944cc7128a4fc629392322644f58515233e4e57114549424e19c4395724a98a1e0a726698a021768697e18a9d8435012a64fc9d88128e2ecc3029cc32769e9273024dc68ca289d2ec5585397e64430d391472762ac5f9514344ed0141d03)
(k 8 22 0x41c908c30a798a4e44c93312220e61a762765983bb0221e3f81dccf20e728469520ee898b520e4f88914e4049e93719e1f4b78d6a1e28e03d28a4f89d2a29d97916a2ae388911dc4585aaa64cc4eceb0b52a43d97607d43cd31810cf6e45a97e0cf29e8794727a4cc5589997e23427ca326e2d4a98c314e65829cbb21e5444bcbf1074042fcc51534cc3149991e13329c3115720e26e938d32a24f89991a14e13e8389397623c758ab61c31441d471395144f48c90d3024c493aa64fc9989da026185582fc9d29c6290132d03)))))))
(br 160
(br 76
(k 8 27 0x24a2024248988999e41c55c7593e34c8510928c46cb30a93bc9892708393ae08428da2024a880829d09156629270c2494691092dc44cad11316c5398e34c5b9312b620c75883a0249c2e24e86d1dc9e91b1661527793306798e568698c715a49c4e8d29d85f84aa0256c6995120e4ec1a53d24a8185389d9462026398613b12b276849b10c27042298a254998ad2065a85bc4bd0327e5144e862a2633ca99331de46ca91a630c75a5a1072063bc939132545b9251664f4998ad1122d4a1018e50a0e50c46c6394b3149fa124f427d2709b4b422c518ab10a27c5a9272862749691b3ac21cb30c530c999033942745f92b29626c808950cf41c5992f10144c41cc31de2d50d)
(br 137
(k 8 23 0x4259518620e4ed5b0ee30454cc528e4bc9b9790549672f64093f18a9292d17641c5157118650cc726e24aa38b192d4044b50d5941028093724256c929811524fc598c12840c73159310e604618a11821dc339371162cccb06290725e2cc618c2214b28c128a51c8692d24a484bb0bb18e45862a7e40892b02ab8204850c55149f9792424b4eb0c51762023149da126c4315210a130c608cb30228a96880a7e2cc5d0cf54408093a154a28cf2ec4b4b2b264840d23098a20e608eb12f142a39024fc1071352d12a5485499619ea896e1a631c61a720cf32d2718124e778b5)
(br 62
(k 7 31 0x21a409010b285507720251ce52ae25469847982545070eb28a34c609512e29793f26613a53a12494464c524e28a1768392d11e4dc758c124a3151b0ab32c42840840a4e818bf0c53bc808d31d64fc2788f1162348105e12c998a70ce20c288629821c44487f14618e8189f0c72a4404a11963bc428bf26c1425d8c52f2214a887f202618b5)
(br 70
(k 7 29 0x14e5f92b29a224ba93b16e194eb14656ca893119e3942762149899e19e5ba1213f3ac5f95a1d66984345b871156204449d65942fcad20e33c5193b4044f5250a92540ca4050321a39420663a8e2dc2ac4353b33c3ad251072549b053906424568e52840a90e2164eb11234c154a716e5f88f15a28c5093b26249c6789509897e4d95b4cc19e4396606d4049d93f24e1fc284a3127214729861272a4ef029c9b2fccb155103494c1)
(k 8 24 0x42441c83a763043992742441c852ae4c4bb13b0954b4679652ae51c9fa0220e10653a06176698cb26627a33c8092b0de424998a126c928548bb10656c999732ca32c8098a05093b2028386395255c69a123048193d1961369893f2663149b95604593651cc719e46c41cbb2ca4ccad06790e598678c53bc15a4044f88541c4ec928ad29c4052f0ad254109154538a32854d0871849f9331de1fc628b330c4249d9765845492b1ca9697b21a52c2ed5b0ad33c30d3d26e4fc9393324224e5146198a4943151926255c6596e14e4ac618979763049693b2ae50c5152708f4cc9f84d8a916e628284c720629c9da0227a4049f0c53bceb)))))
(br 93
(k 0 0 0x0)
(br 76
(br 80
(k 4 11 0xd310d31cb718e4bc9ba024f42088b166514938b5)
(br 166
(k 7 23 0x24e6290f2b653c4684d92f4c4c715641cc08315312fc31ceb322594a89790a730d0311214e67861aae28a33d130314c726e4fc5593b40c2696520e44cbca022f231cad887a6249c544cf15624ec38a8a5e20675854aca1ca61862aa62065aa5a08d1663bc5b8cf4c46193b4cc1d433d311515147289516a464698c342416e29d3b1d64cc5f90109d40cc889b24e30d0d)
(k 8 25 0x24e21244d2d33c9b8b52e619eab8850a91ac3f8eb14e4348390321e4dcab9472a2989272124648692528a214678aba2a1224549b92527ab28479365f89d9131d640ca88d316a41c5113113a5b85f912115266398ef09a4dc4793d0be28c5488a92221c5387596e4084553b21e4b433d311d62144c50305493126ca70cf1528498e1d60eb40d2f10744c514489714ec42483aca14e3d83888a15244d310aba12348322cc922206988e54b4644989de62834ca71463946393116a434c31310d25c4c093d1862b44a96507a3948487590a43501)))
(k 7 18 0x33c3c89110f2cc266869a62fc3acc11654f418e4e80f29993a5fa0621a4849d99609b274818a70f21843e8eb1824086080ea4eb02aa88a0424cf122869811564e9212723ac818c13944ed130a304d90943cb710f2064c4bf10214f2dd371132ac42443cc126e5985f94e2766590719e808424998eb05fa62819ca4f4509520b7404678cb1124a9464094e44c9f9331163047798110d49cb28c71962fc598651ca1fcc3)))))))
(br 157
(br 100
(br 119
(br 117
(k 5 16 0x1252751b1822bc574b10e630c4f94b27249c4cc9392146429e8397614a314a2ab627a95947)
(br 93
(k 8 20 0x1595749996911b61440857ae227a49d4912726e5646295b0ee23297a82236465510b0a4e9c8c2a5a2ee1cc4988525e434294af0de27c6295b0c549d2113327a2bc308c124e4e462a4a0af57ca592d12616c4187724e1bc31457a6e3384993715619c9088f10629ca192551c48492a5610a24e48a0e086a4ea392f0854b4379571274ccaf8c52a24f49292b119514a996f30c51c545193824844594115710661887aee09f19d671416bc30d072a629e8d841a1a1224cc588b329e43c6f0fa30d6732667c2795b2be2bc8783b94f24a30d4719520c4586f2825dca98a7a36b98ac9411021bc628cf30656c4596f2ad13)
(k 7 22 0x1dd1343ca495d2965049b92123613a9e846c545132822c4929214cc55886a6e5788d90e0b667858a5622697833c435332752711321e4f86b94114b24e58899a1a1cc3a8cf464214b308c9820b12bd1330c294c514127a1d4a88330de20c55857ade52c309390f233cad94718a27c6192f29c27507)))
(br 131
(k 8 32 0x214a513a1768092d18a4fc9792b21e284479390a0a5a3093d0ab11e758790eb28c3ad5d14f2442949b11a14a33c8996217639452949256574868ab1d64f44d8a327c19e8c90125e5245090d11e26c9588711b4b47593219e3ac5048d93f11e519ae19e1ca465131d66385da4e12227451a2a03a93a4548115954450837962154a38eb1414045295a18e4642c457d6149c9b84ea822064385d90d294b988a92616226ca310d53c4784e94f0de24c588a325a23c63a365380de8d8772a62822369694927a2849f95b0ee54ca32724ac93abe1cc28d7306616c4d889b0e4bc24e5d8a327c6b84b4a30de40c4f92f27249ca711513e2365d86f11516d0d08f20c46c79027d812a28a8bb0a3214c730c2368a92b24e51cb09371562844489d1760b12364bcc34f45550d0fa2c2968b2a82394c1)
(br 135
(k 8 26 0x1692a2a79130c726e578552023149b94718ea78a78ba1222754d08b1d4404d70bb4352d10d51453c992fa27a5a4a895b18a53571034a0227a5195110e51c638bb0fa4acbe94d1363155d15114f2c55905d94a14f4f56528a5ac9589b13ea48c292b4e452454496901142534994bc26ea787730a4f4a38991ca19c6b8c74642ec4345d8ad1665bccf1894f52712b1011465455d2b24bc9ca2a14a051aca608ad142294cb9ae2ec0b1202bba8a4fca888d2c257886a9e2caad8a894544c2c66b821a6b9972d6b9a9211e8c9132b661ca8a5e1490af1825744eaca6baa6232454595392ba525470b10d717697901146304c09512a64f4c3a9a11e51c8695b2a62c26b92f1454052d06ba924e4d796123256c2b55330e2ec5888ca9e25e89ab203aaca464569ae13a4587312644c628bb1662c51b1452b24e48c97f49d33)
(br 129
(k 8 25 0xa78a193622a25e484a72bc454eb14a18653cb5a2615931d2513722a4389bab62264948c95b146504830ad95e5045687713627d27086886a4e5386b28e44ca295f2969982269795e9f88c98924a04eabe52d335dc5449fa2a0a492222c9296114257a6e22a60851caf132284b085395a2f8b282b5371368a8de27ea084eaa627e2a2539861862bc9f10604f881454a729e639ae08aa6e2b29293329e5848c95e20cad853a8e58861d1b0ea4cc908a51622b48a82951b26cae94928e8a92d28a584568750b62044594e21c1826b98652c186909152ba5ac589410d629c9f0a72ec5585ac869612665794f13e2049094718221c4589b44cab84bcaf4fc41a0224a564c5)
(br 117
(k 6 20 0x11b13ab78af11623c5692f0d6132599ae56c5cc930ee24224480a5611e8c86398618e4045588f27e1f4a788b27c2bcb9a660c74ac9b8a12ec588c5)
(br 141
(br 107
(k 8 21 0x978c729e0d6579472ba9e897a7a558a0a424349295522a6bc2ad870c613a5188b2ba998c32ca5797129655c5cd4f15a18e6246904735e99851a7e10c23c5198626ea0857a5e0c723c830c712d5bc9b86311e5594e1461468a9662a2524a788a8ea29457925282be8a788b0d630c3e8af1154ccc1115023cab5c53310e22c2bca728620cc395315328c22a5796652c2ccc1046b022e6ca98f11e2643e94557428e4ccaf53c28cc340428c378aea6e4fca394f2de1bc9395e4485593a15629e5195a1563588709d07528ca71412a227428d0130e52c3086b10e23c408a52345049988d11e89853c332442ad2f0990fa2144892f2a61ac4588710c146468812cccf)
(br 101
(k 7 25 0x4dcaf19c2446f0d62ac4988329e54c2349390e18433c7d1af2e699821d2524e4cca79671cc2bd1312714e9bade52c5bd3f0e2184c186f07d2ac2954f102284418930af21419d510874049991350429c1f4a5394146578b114e2043983293a24c998470de20c508e5226458908a323c618c1)
(k 8 30 0x14712644c92a6e54c998c30af53c51825e9b8c51caae93316626e4896f0af95eb394e27ac38a390e14f30c5b0b3a5e29ca99566bc59d4b155232584a494f24a9f88a89b85393215ea0899a9e2ce3ea5eb986194150c28214e59a7a31ca595f18a5f49f87d28e93859c405372c2464af27e314a892124a53ca188b1ca28c4394729423460ca1824ae649c2d92527a4349691531248537232244b897f24a598ab2bc295872a626e97816c872744585191e2329f93305995e61c3489d53c24e214b339424a5297614a49c7d0af31c5043469baca4542ed87069242a38a38af4fc1f463941234274c513713a568488af2cc53c6396f54c434b114119c23d330c72de97a2667859ca72962ac519730be21c5455f2de23c83)))
(k 8 28 0x30e1769ba9e28a868ab25a554928812de5d82bc9b97654d4f157244608a89ca56c4c84718a4545c49c9872ceb581bcb7ace5cc2e243567202504408378e63394d09b059ace3b9012ac5c5191415dca8a66978b78b38e6504908812ee9f853ca08395675ed2f0bd95753cb5a6e204bb9211574949f8c127c1cc5d88f0ce5044e88321c4dc53c185412a21ca8c8a0a4228a9299e29eab84945da5e8a82ad2f304c70479252ec8a88710626c5098911a2b46096b086a665789f1334845f55725612b31c9914f4dc31d3f51c1872ce0665d95e979211ca3144388128e6185ac808b888cade09e869214ccaf0b895e158504cf0f4404b3037ae2488114a29252bc4f9212ee6249b95127e2b515115304308c31026b88a82b53318231c8a92526e6b8c516253c8b)))))))
(br 88
(br 184
(br 119
(k 7 22 0x13a5da1e16e23cbb85ba5e21a618154bb27e83a3221e6089799e13d4bd2518a604ae89895a55c69a665ac4c54113226c5986998626645857cb488f2ee5ec4593a92867a7e0bb274928831664fcb709d12b1f434d2507a264619672bc494a914f3144949984cc952b65bd0d18a6085d93919e34c3a9251568c860a0e89887a9627a41c6784ea260f42d9430ce2a42b5572662cc2bcabace166538ab9073ad1b)
(br 97
(k 6 19 0x1dcbb2a683a3215e8994714634c4ad3f2de25e38836a665849885152f2c21ccbb95728e34c98a0620e53883a0e454398a563ca78e516a28cb198714e32ca18d346c2bd2511b16c5994b)
(br 131
(k 5 9 0x1532728c822d192ec43487a562566089ca2a27a5051b13912f21e8989933c4bca7)
(br 117
(k 1 0 0xbb)
(br 83
(k 4 8 0x529431ca1bcd286915e2d51b)
(br 135
(k 8 18 0x1363e91b13309caee4654f1ca14d232514658fa898bb9a60fab58b31dc4cc670628ee4c846c32d311dc9e93923256ccf0a68fa14f21a264628cf4cc8da264f49c95b51c26230515091464978338af34c4191b18a2ecb510118a4f41b8cf2a6256869450b519e3b94a26646cc189ca2a5548093d10226655d3113e56c8b2aa2d5152ba264454b315158c255732c21534cd190b653c21a5a8a92c254ca2889a663944c8c50aaa684d89d29e584aca72040a5e4da7a13328a3e8d329421a22a4e9532329993d31e58c0188305e16c8b08f13a2aa9998b132394c08b54c4b7)
(k 8 25 0xbb8b319615ea396718220c2bc2bc698fa13a51c989411225442a23b8b74bc2bca908f4e42665583e9a63947304954732e4bc7d46ccf0af1691f44789b2fa46d570d316733c9293e03b8cf2622a49d2dc4889308e5d97d29a5547289b12a234af03996e2acd309d236bb8671bc598a383ba36658244cf06796e4acaf28e20c8d88f06727d3f0af16e2cc4e9532de28e3b867a660ee488a8a1a16e4786790d53c0e6698ea25e72957264628559152de46c4895f13a53c69982898529162d41dd03)))))))
(br 160
(br 131
(k 6 14 0xb54e49b93d0b51468d92f14e13e62861a26236aa89696526e1768d8c52a62dd0108c94a6788d9ca21a9585293723640d27)
(k 8 39 0x988a2844caf2a2264ba93d2de5946289d14a2b416ca914650ca98b319619d1b2ce20ccf25a56c0cb8fa5daf668d011323151331e50c569552c634cb795d0678fa868611822d453d5b2a24f446d192969788689319e3153905ba1a21a579631572b2808ad25a1668c95b27a5bd3302a52d2625f4a98ab11e55c628b51963043091b44c33d332a25bca58b0a72464b186993e9f8a89374ac46c9f9392c64ac9e937494202999360ee2265d88f0e66185d92f3ac434a88545394ccb793d2c64c458c5449e84f0c253cae94b2de3ad572aa8d86095a0ee2bc8da3216a2bcaaa6e15f44c4192537658c599371d65b88993e16e959de236314659012ce63ca6857a6e28c6195b2664b44d8b72325389789d25627c2053319e2bd27053a36728224a793127a27cae951272979751ca28c5a93f2c22b44189b2863049295b1a646503))
(br 178
(br 119
(k 7 19 0xbb4e4b494b2aa5349b96128a4f44ad0f05d9028c88c92523643caa8b514e26ca9057a4a608928a53144f46295d176758929192966188c91b272838ae91914a4dc8d9450b2a88a39631221768c9370b722c26ccf18214aa78991865549295925e5750d)
(br 97
(k 6 18 0xe094e8686f12f5544bd852722d5072de30a5795d1074ac53c9ca8e14d44d3f046ca341c608b52563888d8b6494728b3)
(br 131
(k 5 13 0xc2a3253c9f0ab3045d88f1d69693908b45414aa7a1a11628c9910f33c3ad1b0e521a454a7)
(br 83
(k 5 19 0x1154049996310627c568751662dc7295529a4b49f9252b23149c8eb)
(br 117
(k 2 2 0x2dc8d8b3)
(br 135
(k 8 21 0x28d2d08b2dc9b2b22649795d09b34c9c915062a565648a8c12d41365b89f29e0fa2d52b32c1f4bb05b8de59845a6e21a1cc5488688f28c9b84d9a62ed1912d1964fcae93951c4fd1b0cb25e4548d84daae2442d9370ee2cccf15d0bb45446c6593a5542ed4f1532d4274d310d23220cc293f16aa38a296628e2f8a78b324422a2d4bb16632ca393e13a2ae4793608b119614549471425b8548fa46c478b3202528e5054a9e574698e53142dc6993209b2dccf09d1a653c2748b2320e6959030b613e4889c96a28a33cb08b513a418679ca51c4991b5ad130bb13632c4e88f20233c469470cb46c07aa28fa1522d5190959521c448a5a15260955026d5d5449c89b88b5144790d28e21a99a2a2ba11e4d9321a626e67903394af)
(k 7 27 0x33c19cb1996394819532ce8d88a85791914f404488672ce5ad1b16a5853708e2dc435590cb4fc4195b16627c9c92b554a689f2be584b497b0cf464a29152de55c9589594d2de5148d9512322a299a5e2d22b65baba22a53d0112b32c4653909b89f1f48a9250b734cab92b51c55c968a78de7289b8c2a5e46c8688da9e28e999570c22443a8579ca4c85d9372d44b48b137086818a291527216eab88b16a9f815ca91a662a2619e1dc9b)))))))
(br 141
(k 0 0 0x0)
(br 166
(br 135
(k 8 25 0x15d14a5acc397f20653cc29532563b84112b434434b7112256839450cf14a8c8392b61048b2b25448689919e21a4b45ba6657457499a8a25a9785b98a2aa55c1e92f2b62a4818c52569884f9ca29e515071534646545b95d20653c9995b2325a80ee5ba662d4a544c41c4892b26e93844c308930be5acad8b311e5d90711649c6585296a28ca10614b52953d052a260fa8c8c53bc69427262aae2561cc1dcc52dc1dcab98225e574b0a624f4a391917f2b693849d33166264b49512b653cae93926223c5492b142778a2a0e13a4f4cf26c2265853328a61c549372b2272938b09334b49596914746422c9bad60a349c5452b25e4dcb4aba25e56c778bd91e98865881a8e28a5d8cf11a4e84ad0d15d2ec5455719e5a4275311ca49c8c8de09522c5dd451ca17686898aba33c154cb14a4bd010b529e9e8678a924e3bc4790d264af)
(k 8 24 0x15130c30cb714a8c89b0c30de61c5ba4e0bb41c8b0498a32964fca3a324789395e5bc27e8ca0621a4c8a3a9e1deae877a6212b3bcd309ca0e49c978ab26e538a393916e2cca194f26e5547295d2624ac7798a4cc6588399e18a28e2e69796a2e699855d3313e264b58bba8e8689ca8a2624e4b0a565a44e456d554b45ad1912b4fc2666789996e51c97a9e15e1762048c9de34c2d8911ca4fcc315722c2ec96a0e28e81a262a2584274ef4f44bc12a5cd312b2584b492d4dc53d5519631453ca513651c618a796b41c53d3f29661c998eb27a29d01))
(br 135
(k 8 24 0x9b28e9683e96e234be937254c293922a4f4a285d94521aae84bcb70eaaa8a79ca2325289d21a4bcb587315a245132fa234498a52b620c4d8c134c2dcb31331194c4ef038a660ee4e99e41c32e99a4e2a629ea8886a6e52c9c92727a574808b5a2a0ea4f4a99274cc8b1131964c49b95d12722a868575132ec4dc8908ca264f49389b54c4644d8cb20c49c989193bc44c4d8592664fc7509d30a6096a1660e66787289d07a2d4548b3106254b724e41c5450d1de23c99)
(k 8 36 0x2054b4644653727e4e4a89de24e818b195527262ab6584a292f30a5fcaa9810831cc778990de52c9e8a91ca21a8a8969363145293911528a4e4cb8bb49c28a4593e232186938e525e40c4194b116538759561164e886a6e8381a4a29392fa52c9b953146938ef27e5bca385b33c272554c28c11525a4a989d13655ca593f41d4f2ba20651cc1991302314ab8b722a29d250a71328089fa622069985a91926257411a77a6616e96829877a662feab97b4945747290115d51d6f05da2a15e998932de574a88b561c5bc575574dc2dc9914528e394aea7e1a65982552d0af22a4c95d12f494244671474fc5749c9554cc4943996b25a4bc4bd373941ac4c86f24a26ca933c16e3998a1765bca892d1470ee478b327e4543bc8130c4049991625e2b696a0e27241c8093316130ca395740d130cf2664fccb)))))))
(br 160
(br 82
(br 119
(k 8 29 0x1120a8a425d886a664fd1310d29c15629cbb464484c52c254cb793124a4f41125ccc78a90b791227aa8aae5141dcc52ca16a599768d88712f27c4bc388eb10e2a44f8b718656ca593f41c5852726e2424dc8c9612924c42ba9ba7a2caab8a71425d8b308b2b41d88f10e8d8979d64fc154548eb314618464832a628461a4e1652ec9785da8a464ca8c34342ed5b0939769984f5372be0ec599312b62d45b95e23269846c5592f4f4a99454956302368c94328a4346790a2a44a8ab9165d4ad8b192528a54d2726644c1f54d12128450c998a724e5795f0a19169b97625e4982ec852cc9f8b298621a4c45393724a4f4b70bb3acd715105da129092527e44d2b)
(br 131
(k 7 26 0x9b84e98a27a57d27236545030e533c395610835fc46c9d15f59c574c52fa514bb14f5c418a544b8a362dc28d091423ac4e8831ae27d6512730c46c8f0ab4e45453f1374bc4242551915289852cab96328a21c41843abe22433cab1512b51b27223ca993f0a93144f8b74044646793756c49d2b0e503b99e24c53a3657c4792f0d22645092b43462c2ec891265d4ab95d1425f4b08c313a1d6959272a629e8d88c93e4fcb5)
(br 91
(k 7 27 0x2ec14d332a22842f976574c5925166979564fc5689f0808bb2accf09c8bb33c4f9a60cf2ec8309d2ca5a84cca8aaeaf89c835d331965581f3162eca988313e548c993953c2a25d9212629b80439d65daa22645495d2b69b88315632c6993f4ac22c9998a49c5393d)
(br 149
(k 3 3 0x6b9012ec3ad0d)
(br 98
(k 5 15 0x34d4f26e5bc4797527a4ccc095124257469a3628c5d8eb)
(br 105
(k 5 18 0xb310e3951b1120812cd3711e26c418692c64e4cf0bb29c508931862d4818eb)
(br 117
(k 2 1 0x6b8af)
(br 147
(k 5 17 0xa1987176464a995f33ca590924a20c5a8a4a5e5fc9fa365149c933)
(br 79
(k 5 20 0x176979312ae898d73065bc9c95e2b4598b51864849293d29622c518a7)
(br 90
(k 5 17 0x44c618a90d64cd1b272394928991361cd2f0bb40c4389327e11b2bccb)
(br 129
(k 5 19 0xa78ab46cb39392b6484868c32661425391910e5785d8b652c2ed5713620c9f88f)
(br 97
(k 3 4 0x2ed3f20d2f46c398a3)
(br 146
(k 6 15 0x2a6ab96521a26cb98892e21ae1dc5397623c2d97346d4f0d728a54ca497b2e652c59b0659caf92f2b62369f883)
(k 8 36 0x29e4245396d64d132a25acb197d3165ecb7969262524a194f4bc4597516129eab89b29620c4c89794e26256855857aae52c154830be2653d12f2cc2ed6735c12f2bc65a2629c86abe25e2622269795e65c398ad3062a44c8ae94e604b793d1669b8538991167285950129253c9891931e9f88991e56c4384bcbb19660cad84c9525794f21a574a59812320c4248770aa3943481f4a92124345954f28621c850854f44a8599261564785787127426e598b61ca404a70d70599ae659020d72bc8b06b9132bc890a9a1a326809952ea22c4a95d5441564bcd710e4dcae82ac7d43455c711264241dcb32ed1b032cd746c9f92f0d710e7288d9761ca9b8a7a3256d3115120c5953905ccd72ce52cb196f2da56c54a5e1cc515392ea394a493111e32c458a70d755c4d9194cc2624044488146cad0d714e2b49f92f13d4cc419392b69099e1664fc19c4395e15ea78678862ec2b8aea661963b95f15a20ca3))))))))))))))
(br 64
(br 128
(k 8 26 0x12f275452fa594568ab13e554a79612a640cae9071165d842829e7294520e5d9ae1a49781bce528a57c8493a13a1044494f4fc4689515a1cc4241cccb0aa254cf1322aa394979868d86444987d2ec899b5186988678478cf13e2dc539632968398a1452ce5d8c510a176ab89f11621cb194b27e4cc2ed032de54c658a71ca28d2d0c21cca58494bc4595f2ca3945395d10e5bc8188f13228c9689f19e30c84a1a16e6988393620e4fcad96f1422b45d9092664c49789f3ac44d2b)
(br 158
(k 8 35 0x2422429b99540c29a93a0e4b424a6b8cf5d49992f26220e848929de26eb28ac90958458c9695324a484c596f314508630d62a4338a308e20cbd88b11a2e628c468b324a18ca58471062aca70ba4cc83854a5e32cd711223c4c8d324e3bc274c112607735c53820966264498d318e6784398a1d6398509251ca2cc938c130c0a7882524598a3182b283493a0d22742d08e6b853a4e23c838eb0e63bc4986b8b333c395751125684e8bb0bb214469954240ba33cd09613125b4459ca20c5988f2ee5bc3144511a5d4ca8ef4c51b18105ecd72e218ca924e24cd8a3634c5b8cb2ea3042148d8d316e32c60aba30c5ecae9033949889398a26c3bd5911b4cc97aaa0c524a3bcb7a4e4852b)
(k 8 31 0x10d41ca58ad27e4946285d85d945494838ad05499e8491930627e96a2614b4b48b12d1de988969462329b92112d2323145992f27e4c484862a4234c4f9d61422b4a598615b30e5d51327e28c759ae13f41ca712f18ab78525650ca1b49695506b93a4297628c988350aa10e7288b1652644685943b9ae6587298e1764489518a67832c6299e5388c9d620e608a118620d1b0b3956284c098718626459a1a22caf96144ca48e52a65bc5382926b9552be61c698ad152978c346c6588daae13a9888ca7e19e2267791b2ee32caa95727e29d090e54b49085d98a15222ca996f2125545188918a4d88d9d6998494d72c65549892d236083ab65da2617c9796f1a627c4d93f40c5d4a28cb10650c6289f1ca4b49293725655527)))
(br 93
(k 0 0 0x0)
(br 96
(k 3 4 0x13d46d25274578ef)
(br 76
(k 8 39 0x2ba46450a265ecc715a4dcb195713f4c4a58ef27a4b46b8c314e4040c541d3749c4bd330ab4052f2ea24c448771de55cb49812a24cc4bd19212524ae94f262212be8b32a619e9b8c31423945a8a72564f49395e24e5196f11340c31c9b830aba24c5393d2125bca59032923949692b34c0d6959272622ac778a11a62bc478ad2aa27c6b92d13a404819d612b56c67a4a27e27e6388726e4c4898c309e1bc568d70e516a31484a7a0d731d2f24e18ab78b315e25e6989f8d64cc29cef09695a22662822501514ba880aaa212558aea0e22c2aca324a20e728839132742cc62a6215a938358379662b434877181524a895d07a0fa188950c210a7294f11252c4388f1166b85698e67a363262cc5b89f20e3ac7795d29640c958c32022850d)
(k 8 33 0x8d9424853d1964e486909262184a71661967292b1de44cb2a364fc8c9252ea5744f8830ce4c42a86d1651647286b8c226c27d0911628c495270a922426d070733bc8692133c284729a60c24344c533242424539270ab0a931d1b13e4ac31caaa0e0cb46ce51132cc1062cd3d15e35ceb10924a5093a14e3944cc4294244c8698608993921249c611ded090d25640c7292a12a15232c50a364c433ce50a15544e8aea1a25e819392b219e848eb1374ac30d0740420250995302484998cf1812b4ac91954415546ccf0cf34c2cd2511226c908c723249c9e92b1d640c619071de25471))))))
(br 82
(br 178
(br 128
(k 8 31 0x18121c539ca28c179662b43e88f1766788313622c4f4a494710e659672b650c1ad2b12b2d65443989b11e2b4a397326e4f81e8b31961944d88f2b628c9b88b2dc5cc9f89913629c4994316ea785cd0f15a264539372ce54c3c93f14628a95a0e212ac82dcbb2ce32c458e528e41cdd93744c33c5151320e5acab94727e4dcc094b14622ca7a9a16f21e57cab8a327e51ca4a1229c659534e42e651d2b16746c4094d26e29cc50bb40c15e8d95927253c8687329622ca392b14661822c5794e30caf9372061765f4af93729655c38961196a793f2a25648994d27227a838b735c46ceb)
(br 56
(k 8 28 0x21a3ba666b887286236a78a9b7259cad88f266a88e521a6e4778a951c2d48907524430c9929a1a51918a1565442ee678d720e8982ca3640c77a5e29ae08adb62086a66a8b22119266a89c1152ac88494316a56c5590d29e3bc34854ab22746294d6045453711357427241d71322534a794716a4dc868994ac1335350910a4086b8899672365cc57886a8e4fc958899ae3028cae22369b8a9a7215e8195949429e3bc5d96728e20c4792f087264244af16a30d1b2b240c22461a0e24a9b88798a12560483b624ad3d0a89251074f4bb27232ca1)
(br 72
(k 8 21 0xb32ed132ce17643895996176838d72863ac458a720609d2ec8f5cccf15e2253d2e69e96728641c5b0bb35c33d7d2be2a629e6b9472a2658678658af1de9e88d58c4f48746c44c9ea9a0bb1d623c33a664ac538990bb34d0d1510ea44cc3097a1e44c5d89f10e64475907043a1e61ce094f342264a88bba922052b29a40cc51876041ae97ab24252b15e4ccb388715a2268193f28e32c176999ae052678ab0d722c618eb28629d3905aac2565371631134bcbe8a71475848194510e10353d3729a2065c50725612f29c7785399e10a728b895352c29cb520628e5d8538bb18a5f4af89921c4f537062b0233ca9112424b0a362e29c82cc619451649b92b11b2a64ac9b9962ec46cc51dea88286425715443489943519)
(br 93
(k 8 29 0x2864ea1228c2094f03235cb484f4ef2be43cae90d6043bcb315e21e43a3617b21ac08b54dc4982050f4ac584a91193ac58c4f51b40c4254d1091de41c95a5e051c83ae657cbd92b0d230d4516a53c8c9571ae5f49bac289899895a3252484b2211b27a534c09431d640cc89024bc898620ef29e464a48a31d6236465332044bd4d15240c2852b10944c2e68d89f18644c9594d14e57420c5923286ae219e167232c097119e4cc7594715e778b18b310e34c5795721a95897b2202d885205710ce898930ef2a481a4a086a1e55cb18b32ba30c84b0216e9983113a6c4a492f226ac810ab8a1a684a4aa21d64cd39)
(k 8 35 0x6054727e8d96116643ca787513220c7288b33c274a70c53bc6989f15a30c508b7204c88932b253403b93a4643a94933c45a3634c77867a1e224508ad15e2265b8c312621e6285cc8127a604b189315a28c5a88f15e30c8d8ab24a55c732969982ba678c515a2bc5aa3654c86959226524465614dc3bceb07290228d0708699e0b322635cb796329eb896e3bc43d1b3224948c8ab1ca41c758ad16a22434cc315e266498c52b29784ccc540c13a9ea564e435d51)))))
(br 141
(k 0 0 0x0)
(br 146
(k 5 13 0xef29e55ca989d4f4658bea8e40840a262a699899a621de44991)
(br 172
(br 140
(k 7 29 0x83a4e58caf8b719e3bc7598b2b65d4be9ad21e684478710824cc4cc9eaa612246b0226e206a9aa20938e54f4ba97d605891560e52a64dd514bc2ed0d077a5e2a48198314e33cb79a129a5d43153d28e43571075a4e4dca78a71de41c3b8851272456110321e67531)
(k 8 43 0x16a2ba2b633d391314cc4089994d17654d611312fa80880b128985da0e17633c4096329635c7790336241cae87d1328682e2418b71564e4b79ab27e5a5012ae24c4d88f1de5452f1322b4599612d635d1315228c6988b13e40cae94319656cc4a8a29c56c43c83a7232d2702bc650ae2044290320e35c7288b2c24fc5a8d344c3a8a70e652c989862664e43bcbb29a32c3b8a320620426d313145bc49d7d36213aa29892da40c618939ca314ae975262a489393329e41ca4893a72a3844c7d1322d4a48891de604838a728a19e939612023153713709111260cbd97f1521a4c590711a6244f8cb30222c5ed6121253d0f10f40c4dca72d2266b98879071c414d0110f3bc41cc51864c455a7a25e4dceb))
(br 137
(k 7 22 0x212a89862645a8989732bcd194f05bae2544b0a666e434c98a8e28a32d3f0cf1a69088b206156ab853ca39b9425690b7ae634cab92f28a4fc30ca8a667785f55713a53cd196b1324fcb9a5616e3bcc517341c1514c5772fa1f42ec46a1a5745bcc50d32844c89c9851022a46990718a1f4ab95d2d2978b6a8a21ac4865a9e2aea985da561394bcb543c54cd08a12ae624b49452024aca78b54dc1476e4a797631519)
(k 8 21 0x14b1ae2b641c758a893d4aca789ba062a2089434559376e5192ec3bcd30bb21a2bcb7903232212a8a5e20e2e28c98a2322a251d0733c4ac679094c41de939872069984852b1ae808cb10927216a4f42d52754c4f4a8a5617115c9d12b2842753108c93111e32d5121227a4e89e99e4f853c3e93ea38598d71de9988c9512664685b8b9a662a44f96f28a26c9588f16a2929e9371392926b8849494c441d5d1332a2448a498a97899a724f4ab92b0fa9794710e23cc490718a4c4b089f26e32c4594f4050f))))))
(br 141
(k 0 0 0x0)
(br 166
(br 93
(k 0 0 0x0)
(br 76
(k 8 25 0x43c20440c9394728a54a322747788d2ba52441c87a1218e2a297a7a15d604a79494dc49d33049a1e5752b0878af4bca396b2aa4b46b953256424998a74c42d4c311925675835ca893a29d0d10d28416ea78a32565ac578cf28a2669e867a12574538ab1d630d0120284872b024dc4b53109b2cc43d692ae18e9f872aa2262ae94f28e4ac4b413eb598e654979451662dcae98a12d43c8b096a5e99859a1a18e51c6b92f2665750312d12d314a39452124ccae9a6153212184a29528c859931206468988ef1a651c4f863a062dc3b8af1ae2248490d2d431cc30d328513)
(k 7 24 0x21a544a3a1e13943c425494cc698cb156196b096710f4dc6394326253c6182ce4e99e284775cd4716e4bc595392ae21aaaa6625e61833d0d2a643c60a9e15263897b22186be93f2d22ba9ba2619e34c608c33bc49d3d14e2062fa89a42103484eb13d2025446b93728e435070698eb1bc9b8d718e49c7795128e41c3ea5614f33d19)))
(k 8 37 0x9d057a2a639372aa51cb294f11546472897a5a8999e2ba9e9090ab15a488559571ac4247511628c43c43ca92cc15e89a662265a88992d2ba27a9895129651ca78b535c2750d051cc74552508ca2a51cb295d29e4dc9695140c4c4499863bc45415e2cd1528a898b2a5a22631d1910f18e4984e87d1d42bd0311530c849a618e2d48691216513a4350329c4cceb04548121e2bc598b509133d8149c24e638a91ca1366790921a4dc6b9471228381caa993a26c27c75077594358899ae16c4c4ef1d613e9388a8638a933c729071251ac5a8899a6594998eb1de4b493a5e24a2d4890d329c2b4c30ef1a4b70cf1ae18698a020d6922838eb0d2122a98b70c356cb78412a252461d1525e1d628883b2222a38883ae24cc2052512f24e84849d093bc20e48aca20e8088ca6209f1955c4c714741c09b204c720e424968d311e558b595d4c44884f9663bc33d330d230c808b744cc5)))))))
(br 100
(br 103
(k 8 26 0x5448a8410694849d2da1ae3e9590fe20c588b30d72444d8b8aa2644b489ea822c44f5011011f51b2da56406535cb48e53225549929ea9829eb283146d1901254146cb88a7065404b7a1a4e45149ba2a13aad853a420d754d252bc17e49430915514bb14915346d270909ae56c4b52723277943096a4e83853caf31c5148c8a8808aa2a1a244a88e52bc9927e1451760c44093f59462a820f23482bd1903995ea0a6621a9c9271451513946104097150485173132114ce8611732442b5012a28a8ac857aca2cc5588110f2ec868a3a2a1a44554526639493a4a05da8a869992aa494a89ad1256140ba5894d0d624caf04131c3c84e8af2642bd011891b42748090a2cc4ccad155244628998b1133314e54b513)
(br 85
(br 83
(k 3 2 0x8da364ccd7)
(br 117
(k 7 23 0x40ab25e43e96915f504a693244ca294d28629450855115204ab87d15eb884097146c5053716d484504e51070fa5048daba22677899a720b34cd3d0c50e518a3e89911b4cc96a32176236a0a9214711450941266314528bf2ba2a2455210ef464454d72924f525)
(k 8 30 0x2954135d0114109e9988091e2929b8971822cc728a29022825d8a096226648a365349c8ef10326c5158b145494ac8c51452b227c9b8972725a4388b118231c2992b1028a82bd0d5b435a5a4af15131c1a471151684be94d0a89322a2929b129a4b55927210159541125284564491221ad5048108692518a35c8aad221421499266074489392a2b8886840845494ef08a9032a24cc5050d4948089130404295e3ba6618e4c8a088a15e5288f09927c4cc911623144ccbb1de304310608b149486969272264629ca8986b8e51024947790d17e31d1911b4842646293d22a5248692141c2a210aa08b11420e65d93925a23d1315113a778a095146c2f8a08d71a413a8993624a6089697e18a839492421ae9986b9223946105051b5148a92529a56c9c951242464b68ef18a41d5d)))
(br 175
(br 40
(k 7 20 0x15511329489901515731733bca487f2564848d86290122645475ace41c44c879332b641ca6a5a12246d2706723622a578654dc2cc8786b9822b48108129e1f46191324e818499154341d43589f11215e4987d14249c56cbb1ca63852857a2a2c525)
(br 58
(k 6 17 0x5f91354cb786724a17e46d2705f93a6b88d8d75ac4948dafa17e35d3705697e284599321628688d9ca1762650706b1766389394e12141ca48758c746c93863aae5cc49d5911540c92847a26162868609ae3bcc3)
(k 8 27 0x28a1a931521101434528af332282148a2b0a28a96899ab21594b4528fa18aa4896921554bc8ababa18e53853915041274274610af1c47292504995e274a491e27a282578ca236c888a98e266868114328f2554a88c510a28a30d15056a2a7588d10f4f42954113d22aac8a28b31850108a94e22a5689692240852887a7a5093217f4e57325a524c396b28231c9b853ac6a285797e41c2f86b95b2b24b48da9616f41c2fd4530c08e8d89717e4dc5987724a4f4ad8d753c5148313d49c46d570d74ac35d43096915266a287720e15e6192721e818568c12e62ccab8db95e2b6b483bade09325cb7a0623c27ce518a15e5d88aa4e166409070af28241d3701f4af5a425c352de59c258611ca2d2619272668da26125514ef09b89d28a52cadaca50c968bb0bb4842ed1312d2428184ba66202638809ae49c2de8c8af142524a8a7a55c2b65f92b2ae4649c92106a2fe6196927a49d153ac3f)))
(br 147
(k 5 18 0x2aa53c628c8a922de908eb20e226ad84c93943c56d2d232a691b14d4f49294536228aa0915)
(br 184
(br 58
(k 7 16 0x54d654649993d24217e8d89e9ae17e8086ba2a1ae4e4909595bc3ac8aa0615324c72885176285072921ae2cc46cbb43c44c2ecc306946c4d90f1322fcc70c31de274284c7136264598bf1ae86841c5551b30c5d89d1de464a7)
(k 8 28 0x2d28696f27256c1f547050ae6404cc9032de99880b4a2024e58514155424cc544cae85282d0eb31472a422265056527a14a8c9491391450b4a895d2024f46391943c529412565449e9550be3bc838710fe1f44d8c31d65f91503c8662ca2450f145504be9690a50c4294712aa18623cac8712d28a84e9d657886857a021cc7788f2cc628e5075a2a3143e85794a27c2bc8aaca8c8809422042824e95a4c87792127a4648091513640c30d0704fa0e46ceb292176878489322e62366189923228abe84cace0eeb7858aa621e1dc570998732ae299762ae0ce8d8de2e63e95e266404d71592423945750d055524c101c5152bc5e4a11ca2b4c7144058aa2a28a26a49e8c10a51625f4728c12d22344eab2314778bb4941863951b2965549c8bb06a5b44d8c71ae3bc2a8c5145454ad9432b22368c92514d41ca7))
(br 141
(k 5 19 0x25a544af25a274c686d0a5614629551d6808e50e24544086289d244372575155f45f51914918ec8941)
(br 119
(k 5 20 0x14a2746087530e5f47593f18a5449695326e4f4958a6a3212e9294910a26e48921)
(k 8 26 0x1152a234e3b933126244a9a2a4b462a261228c9692924f49292b09d10115d45432889a1a22abe95e3150f0a718424c5b5151861fc868bf27a3147109d41c15ea88732064b4528c508f2fc928d7292758810af28415e8a89ea021f45f8a50e54945388793a27a3288104e91569ca2a1a24ac8919624a083ac80a42394266c89691654049b8c1132544a088144c6a52d0b29768c88c88f1534849b98a0898c34042889914252cc3a1a4cc44cac8b2244434c1332544968c510239545080a1a5a46194f1224fc3a8a1296574ac9512924848c93925a41cd727a10d2a6998284a552444ce517961c409632ba878579372b235ca291929d4d05114e41c9b9b90e21d4a79491024ac868265131863ac56889a8241c5f9494042659127213a5d850472a262b4429424f444d251133048c8aaa4210122a578410aa1a4408c10fa5acae8bb43cc7))))))))
(br 88
(br 178
(br 135
(k 7 20 0x5e4b511e204a39012e2434a2a264e4434a293716aae83e90d1d4b58b314d2a29989bab22e234c928692b21a65b90127a434991792a2574b597e3043e98b13a15e928b8b4a5bc244bb2728989718a1845688991924a4e5332ae2cc4193d17e41ccf)
(br 137
(k 8 28 0x17616a4c85a8c30fc5347326e07e4dc69aba25a7286184e932a382dcbb1d42942dc7515c5481d4b72044b44986195e318a988f186504b193f2aead86984b9762a51b115434132244728812720fcc316e1d501023c7d13a1dc9c9012bc4b83b91226cbb112274248712ae4b43b96b24a25c4789b27c40861106284468ad0ea2647295611253c3b8c32be5442ed1b12e26c8c83b9222b45a9250ea998b304f8389ca2dc54a5a6283ad152864e44b94d232504339450fe4cc2ad1b21a2a49f8759a6314ef0af08a28e2244d85d8ee3e81f0991525b84e56718420226c2b8772bc398750c22dc9c88e46c435771062c62ec3a8c511a5bc4089116623c2bd1b0c22b49ca6e2ce83897107394cf)
(k 8 32 0xb5aa2206a293314e5549e94123222a29caf2ed1529e20c4b95126629c9e8ad1225c5450b5464728544bf1d655ca51668d82fc4b9532aa3949997303a2cc5a8a71a617e1a64c8771663954f46c9c875a064982fd45564514c513627c2322065a9d683845419c9b91b2d4eb18a2642496721a7785c429c8f22a4ac728a0a1a1cc294491668d95910d206838499de204c305f09b96a29cb78775443ad9303a5046295b2664f4aa8491ca404a290353430c8d8ea2325b8808809371d6504a889146c18683a3216a4d875a9a21a514a8ab22dd2d13714a6788393d28430d25)))
(br 184
(br 103
(k 5 15 0x9b15344c528fa46c8c8339562261b93d09b1131dc4e93d1ca4c94f0d314ca195e21a77907)
(br 129
(k 8 24 0x22a494a893330e3ac30d1316a20e2fc759820ce6989898a2824949b115266284a09250bf57d3d17e839763b8c116a5ec4d95d2a24e46293324a52c6989353c24a434bf5dc30e8a93e21a41c558831322d48d94b18aa384c4bf0c124a3b94b14754c4094d02ed131f50d2720ee378b527a41d0f0a9a261862d51b11b504a289e90d5e42b857a6620444c8aa4a2744949b0bb1bc11a618752ba4cd4d1452268785f90710253c5094b282758409564b828a929312ba879012725045ccb529e4cc618eb55c15e8a8618d346c838ab29a53943)
(br 131
(k 2 2 0x2265090f)
(br 117
(k 5 17 0x46c999472fcad8ab29a20c59875286232898b71422324f88a9de2a69c93d)
(br 185
(k 8 31 0x21e59cb19570b5305310ea256928579765348c939282284a790d14f40443d4b2f24cc4c49994a2565b85296651c182a2ab228ead9431de131304a694127226614243ca694f1a65dc3a95b0a62a65b8fa20cbb05ba8a4349c89b1225f4a993f0af30487a8e15623c6f08691527253d5707a4fc4d95b15234cef0af1de26cbe92612551ca793e21a27c3a8ab12643ca993f28e2b44196b29e26c989154044b89944c21e8984950f4c4c5057942266ab8b51a64f48091905d8ee2848a8751024b8699262fc399860ea2845b92518a30ca7)
(k 8 25 0x3044cc9fa262fe5f8bf87330c22639b2e236a788a8e64f4a89392625056730e23c318b515c29e898bf24c176898a65ec18643c9f8a144c4708f56c1ca899a628e3049b05b1862326996e2364cd7714f136a18a792b25c53865492a6229c6191b2825e430c95a0224a294a093954414a80a9e4cc4355b0ab21a25656d5d05130ca086195126c46c9290d34c1454f05121e809330772a24ccbc83bb0a2a46988a982af86995a1a61dc99073315130928ee4ac9894f29a21e9c90d1d557))))))
(br 160
(k 8 31 0xa39012e62aa6e30caf0672d44a85da9e20c568e503a8d8c50af4f4a58b314a27a9389b29a50c4f5072b65445b8eb080aae4ccaa93f15217332e26c5b8fa30421a5da6634c9c8c788f182aa8548de2be6195e0a9035a025da8a6344051b0cf2b42dc830bb27c30d8b24e4e52d057a8e5a8434af0952dc528a927e2b455d7d56c202819272aa4fd0714f38233d510579764e4af8cf26220c569515744b4b995720656c4b55124c24cc544c24c9395b2a27782a41568095b2ba544bb2bcaf85797e3ac6293d1de41d2b13921a62cb79032362b44f93713951c654a2aa20559761f4b4a2646c5989b13e1b44c8eb404255271023949e8a29792de51caa93d27e264af84a9a625686a0e1a65388d9de50857857ab627c6195f1062cc9588118a4dc538bf1472dca893d24e3bd25051c5f2a24f45295f19e59caf16e204938ef20e31519)
(br 141
(k 0 0 0x0)
(br 166
(k 8 27 0x1d651495a0e2f2608d32c6394489192b230cbb16e23ca295313666d5127e9684b4a79763953912d27230da311949c2bc544b551c2023944d4c42a6ad9475744b4c512d33c5ccab95528e49caf9514cd1327a0508529765794f0fa25c308b512627c4e96344c44c999a615e608bf19e4650d0aba7233ca88609332a25785bc9d2a63948c82d4bb1cc5f94719e2bc4088f2723152d139514b4896a024f423c0fa26a6e9885a94a28ac3a1e26213a34c2de968b52ae57493897256224c788f2bd1323224c4ccbf11343425cc314211e7593d0a115224d07264538988a3853d472ec4e50f2a20bb25cc310f4cd1312d2fc2bc998c50e662cb38832a65a49690749c43d3d14e81826d39256464ef)
(br 131
(k 5 16 0x2a2a293f27a51cbca5a4dca993929e4348a97d14a29c4b4a790d24e43d03)
(br 129
(k 6 15 0x1762ed4526e4355f24e2644dcd327a989512724049984b9572ce4c51514a27a938eb2fc2bc8693610d2fd430254bb44c468bf27a226868751a655886951202a788094e17e57cc5)
(k 8 26 0x1225141324dc98aae5cc9ca2614a3a87309ba26968a70bf53c4d823c57a26618af8d343444c2749914a9389380e62985b8fa4b44b8835cc1b83f08d13453d370398b64947510213247a263bc5399e15e08f2bc6785792d1a63e9992de12d5153326e898bd92643457c29aba19e4d83e92212d44c0ea4eabe50c4d96a099a5a89b1e15e434c314e12a24e434ad87d4b4c79570cf1f4af0c620c5987512234c728b52628785f93629c2bcb71451344c48f09b24c618c52641c11d4a28cf266ab94b2324dc868d33bd9502b52d28a4e49893d22a26cb71862fc779d627a14544cb794f26e968a71de5f49c849a2a1ca928a298625a8c889a1a2267580922749b99e899431862fc5385d91e43433d391d6304af09929e2fc678a74046913102a89d16a26c26c4f9824644887291a578998ea12677a263624b4c8a1a182808c517e29cab))))))))
(br 160
(br 82
(br 129
(k 6 26 0x89986b493f13a5f50113e1444c8eb26241c2fca929a5bc248d30c35449c8758c348444c80a662665a92704ca364dd3d11b3944f525)
(br 119
(k 7 24 0x10a5d945232b28849422a4a18a71d652c9f9572424ac9282242ba514ab142b28424e4ae6869212ae5d89911e14e9f8eb51c5b4b395b16e52c5389b11e3ac5984496a2fca191915a2a53315b19e9b9491133149381125c4a499e4ccbb142264418ad2568d89591b08546492aa20a746ca495124e41d3d)
(br 146
(k 4 11 0x10d2a257d45152204cf2965249b8c527a48493919)
(br 117
(k 5 16 0x35c838ab1652023e957266394bb2362364ccbf2924f4274d313330c24cc50af48451d27)
(br 164
(k 6 26 0xb895716a2bcb495f01d594408b72ce2850926e35c5595d09e9012d259c5b8af21a574af9aeb68b68e518a618594d74ccbb95926219e9395b28653428e8d97d29a4f52b)
(br 147
(k 1 0 0x157)
(br 131
(k 5 19 0x44c15642a1235ca78c32fa4dc959452ed6507d21250844a422264e88494529c4dd0127a2e66293f)
(br 98
(k 3 3 0x19e44c5d83d)
(br 149
(k 6 17 0x544b89730fa1a4bb1022a47289909928e1f4619311ae5fa368d889102434ad9392964844c89327a5085d96a27c284b727e27a6994d)
(br 144
(k 2 1 0x17353d57)
(br 90
(k 5 11 0x6ba7a2fc5b9390b74642750927e29c284e529a0b7186264508d344d0d)
(k 8 24 0x9c85785785b8af2ac4b8831263b8b196505a2744b14557c1f55714503b8fa55ad20fcbb15a10d2bcc327e01f2bc4995213a1768688113620c4688f13e5444cc7d34c29a5dafa10a4c81ae449ae27c398970b24e43b89521a0a2998712ce264aeae6152a79192bc15e5489d1732acce89712a20c21214d0d2725447115d1a4498812ec5682745797112e848ad2f24e4a8945202be99e0af33c1dcbb15a30c6b96618f2ecb28b715a2cc9c8594cf5753705f0a75f4af86b89229e2e6594ae8b9a321250917b4dc988b9a2613a55cd727e678b495a0835946b93f12e2faab9522be618b88d313a4fca289527aa882cca8b261ae4c56f0bf17c25c6bb1e09764c2f9521242e28986717ea38405652629f88092a1ae4c55d1a60ce6183495a2125cc17c7d26e30c53880abe55c2245394f12a274d68924c4bb2bc0af2ed7127e5ec869091262644f4d32851b))))))))))))
(br 76
(br 137
(k 8 35 0xcaae6678ad2ae1ac7593f06263c9588a1844085d2665f4869515142a4329692e225c31c852fa234a89ad2b64e819ea293a44842b6a28a59823654871062554da96705682f8ad2bca79b164c418973825a54533cbe93721a2240af28e2b4cf256554412ae5f43893a152309515942cca892627e2a525031c98a8a5489325464cd313157410a2597112d33c9b97b2561842a5071de574404931662dcc51862ae2bc988a92d464ca10c72b21944d9651a62d4548a295a2248693111a27c9296940c4cd27)
(k 8 28 0x2ac6789d35c6992b15a6d41ae9996a1ae2a4e51861862ac548b326e4b4398ef314655271655544ad450830be4ac538c71863e8629b528a29cbea6255d1b1360c7093292394aa93746c5689f5949895725a2bc6b9273ac15a2a49f9274646b8eb25a4ac9ba0e15e4b5670c340c23633c3f8931122cca594313e464adb265f42f89b2563bc838c343414f2be554538615149695712e5bca483eaca212728950a93142a43189731c35d4b0bf40c61a3659c83a020ef1ae8d90d08189746d01284464b716527a464564c51de2aaab92d206a8925))
(br 90
(k 0 0 0x0)
(br 64
(br 103
(k 7 27 0x27a434ad9432e224cae95527e59c6392709d152166848d326e5d8ad27e4289b24e25c638b38ca17664c4b89b0ee3e85696e2242148d0aa21a24cae92728e224952aa89854a3248455ce512d49448484a921521364997d0fa2242a92511a2dc4b8953bc5945152d24e1dc9095729229cc5)
(br 85
(k 8 35 0x2a42a5130ca2142f96f2b655499a364ea125ecad95d0ca142549432964ac908a5a0e55c59d0d2324fc469ae13a3f85d88692a4b84b51327c154274434a12425d9190ca5b8638d7242568b285d9422b49995716e564969ca13a4b52511b2ae9889689326c2668991b1ca31cd31132666088d8b99572f656cc5943126524d71362dc92a7a09d18e8d8ad2864644992525a5385b9660bb35c4f5091653045989b3bc1a4838852f64dc959432ba52c998892325bc8d93d14e1dca49213141ae8991b18a1f44b89f1de50c598b711234c24d0911a3045089d056b169692111b524465252667583ac2f85525a308e52de34c514508551a65bc728fa434909252664f503)
(k 8 23 0x12b0c544ca6ae24b45942854d17162c3486294e4b55b0a3a26a28868b718a9986350d18a4949091915a77937048496a9a83ade28a938aba7a2ca1ae7294513a254be95746c51c89a062e209654a26254628510692dca193d08526cc709d152be8a293f32e1445088512e2dc9f0bb2b44244a9551d6394c32de4dc5984248d96527e274a110a5245b8eb20e4dcb794b35c5352b14e435010ef15b1523148094541c51450884a028992d2922329292721a17629d1b11b1652026394527a49c46d3321a3188993d40d5f)))
(k 7 26 0x2424e8d20c2194cf2060b43183508a534242578e22dc484550fa4c4928eb08d8d231c568af20629ce511b4043947596618e4a8728a20cf20224d0929a46411b2bd6544c839271d61842889e98e4c4565550cf1d6729250c740c24a8996e5486391b1ca4049994209d2065389b2664f4759a61a61fc6394d30c554928951ca4c4c1)))))
(br 82
(br 178
(br 128
(k 8 27 0x16f2bcbc96326e55c818bb10235ca594914e2fd4527a0410d28683c8cf0732fc6b8bb5249b867a7a1ae1685f9371665585f8ea0ab5246b95729657c9bb42578972f24fc278832a640cc39370bf4f4a58a59ae4c86785797e40ca90bb19e408a7b12176a88399092ce284569512062ed1346c33c9b8812faac82bcc33422a49b9912f2244c495127e52cc38a72922fc9ea9a27e1dcb702999e1d46b96926e9c814d2de899595cc564a6ace4acab94b0448b3514a68cf2b25f85fac60e6a8939033cbf46d3d16754c4d88f0b356c3aa1235c9ba1e15f46c5d92b2964dc8194f3ac33c4887111e5444c8eb312564618b70d22049b94d20629cc50a6a265b4b18b725656c9e94327e40c759531565e46b9370eb53c568c518629d07)
(br 184
(k 8 25 0x133232292232cb9772ce46573244c38489862f6818a2a7221ed78a49420d729c5790f5a53d1193acad9430cf41c164a795d29a50c7590f13a40c1894928aa88488810cf24c4ea2611b0532fd4915e29e8197918650ca69072ba29c8c95b4344348c87d13243d2b0244b317e678489763ac2ecef08141ca18678bb24c33c1105992244c311474ac3bca7093464128a794329244c5250f2560ba5d93f5442745d95e84812b27454aee2e6c595b524ae89b20e58cb684129a1f48990327a3acb4883a322acc510910d0fa2ed190aba129c89b0cf50ca792b16a2fc6188c9392a623d07113314544ef20629e9e853d512ce51c819a530e52c0e8b5382634b993f0bba32ae8311ca2a43f95713a4351b1c40e23a832659a1251c5f8b727421246487835c7d18634d1317e17e578e255cbb1775242eca713f2849593d1193ac1564e98a33e0e2899a92c6524bb8c329e3ad5110d40d25)
(k 8 35 0x3942c8910e61e4b18b324c318679561d453872a6e19e29c410911dc048bb18a665511094e433c451370c44cc3a872122a6899b622324cc46499a263bc8d8eb212d086785fa364ac7790729e5b46b8eb26e53455a922268188d93720e266899422b2315890a88cf44cb6813248a12a494326e4ac539c12061048da8a14d424afa7a0920a1264464cf3421045594f54c43d372063acc497d292928449521692ba1942296b13a57c2087114e495a11325e4a78d728a2fc8c95918633d0d10f2364349c8d2084a4a0ea869764f4a289d19e3148195923646481)))
(br 141
(k 0 0 0x0)
(br 172
(k 8 35 0x29a55d0905dae29285fb0e57454c54caf2de55d3d0ab93d4c48496a27a101514af29a5b45a88f2b65bc678b71362053309ba625348690120e81a1e30c628eb084926544ef0389392bc28e578cf20e26ca9a022a4b495d5cc3a94329e56c2bcab1795345985d96e58c7593f1a68489caae21a2ed03157204405311572d44e461aa217d11251486aae40cc795b49424a6acaf186234679a111e204514932a255d33151266204808b72624246798a898b79972b6b894d33213a839911096c4af8275092644cd87099a8a5bd6b14d68454872b1a51c6988099131a434750cf15e2e2998a91a69e89e96a08f4ccd72064dc9895d1314950f1333bc6197918a3ad491390a3a2656d3121a9383a9332de2d42e2498eb21e314479225449b862a6220519)
(k 8 33 0x52d0f5bcab8b716a574caab650cb395331616c41c7712158cbc96d29e3ac618a3a4e242212559de54454caf1012e6156a194f40c424b897929e40c4e8b518689815eb88932fa43c4095f14f5a4cc9891a62749ca2629c7794324e545451134dc43c41d014ac2d28990f2662fcad8cf1a60b8a2626cc28bf404c4a1227448838a724845c41dca13bc3129093913233250baa0ef5cc578b9a1ed08d28bba1249c9095d1863bca7a920a15cc8792728a53cae97113240c53a0e2021c5790d093321e4ac838313325d95b28a53cab8a2b1221e8089d1ae264678bf2f244a1a0af132176188b526e898d317e3bc9385a9951ae3bc698812564e8b7a9229c9090329e5753110f13335ca99732d250cbc94f14e30c758ef3162ac959374f417e819072f25f49b94521e44c5153304e8624c93d3142bd19))))
(br 141
(k 0 0 0x0)
(br 144
(k 5 18 0x1032bc698ab1662dc639492324acad951212206989070fa3bc678a9)
(br 166
(k 8 33 0x27a524508951a62a44cc9e9822125784eab22e6c38adafa2123e97909d31c8193743cc28b2aba55419e2f2654b29494f42bd310a9404a584995b3142d4849914b458c84a32879030c7284991095140ea4cc31c67a022fcaa8951a617e4887289f29661cb189b1a6408579828795d2065645aa1a2ec5385c51953c4b4c301126795e7289530a55481886a662cc6987d07118a1562fa7e878612ce554c88751ca54d2d0ee5442a4b893a56486a0219e998434cf2cc2bc849692a25b95d067a0240d311a64c82dc4a8b32649994215e31cc31332126089b95321a5a85ccaf2c663c5b9391a64fca88b525a30c3ba322ed1306b932464ef06b8c718a40cb895d1524c49c91944c9e8c117e30ca48bb3ac51c9889893d2066448c9321532853325a3045da4e0b529e4653126e514a49391423bc838bb27a4352b)
(k 8 25 0x2ca1d4cf11328a8790d14e41c0d74f50f15a314a78eb23231caf0933143b8d314740c495ad11a1d46b9331572cc568c316e89824d133bc40d071152325150d12528aa4ae212621e44c9d08c92262862a0e122558c708d43444c498ef1363ac839191a630c8111218a5393d42444c8389528a3945b8c30c32b4628b890f55c454ef1ae56c9b8a726653c394779454f443d0904ea264cc7795f1564dca595d08240c428e514e514394c54945949684110a31c388c5465511090a9a5a67a4e0bf2065ac938654b509a1d4ae96b2866385f9662dc48a2a4dc44c43d1533c43cd705796a618a7034a06628b39572aa4dc6b95b15744c579d653c2c6c59de2b6a4a6221e26e98898a2635c53889a0e16e628d6af239444d0d29e21e10d44cc71d629c8389107a254428cf1865945f94b42501)))))))))))),
(br 133
(br 103
(br 108
(br 154
(br 88
(br 114
(k 7 18 0x4da2651444c8f2aa136a895722e2a64954f14547c8d92928229eb08b084b9864bc8b91f50c4a44cd132e645ca891f4ec1568b89910e1b49197d2824a48d94523e568558bb1165d43884c9669b8479451614cc9b91724a46c2cd4125247d27)
(br 191
(k 7 23 0x1864cc4c56708761c2cd2f2861227b84ca4a0bb2cc8b03b92a4183696e4dc0e664d132362083a8439865f84789b8a52cc5d89108f4cc7b95a136106488c3226b99570ac9868f8618d31228b822c46a6245ca09a1266264a90a52e2234b18ad1165c830c831722a4aaa1a0e21ee4dd3113217e2e89515a4f84f8bb17256c8b86b11e2ac4186995a29e4d95515546c8f89fa664953b)
(br 92
(k 6 19 0xda13e12e8b9372621a8488aa0aa3b827cbb0b22289f17656c3f8ab09e4594506234c8d93f2de0da4086124e8691509f2b445ca5)
(k 8 23 0x50c9b10221c46c479292821bc5d8812a64d87711e4dc558b7a62aa8832cc244a90ba51422c3f98623447cae91525223e1b4c324e4dc1b5130bb173244ab92f24e54c9191b252998cc93226249c8f92930a5cc8307f27c9507b8771a62ec438b712e4dc94a622aa4d9270da5f84183789944c489290558e646c478989222ecab93724e21c9492a12aa289f09256861973106264458f72ae5f411e93aaa8683a93108a4eca788b07f30c2c8710911b422c61902434928a919322654c9b8aa208a50bb18625e47c3395b2864ecab8419ee49ca784194a4a823c771364888689532c14353c22c611324a85130a2945b83a24e1324d88b14a4f83b8ab9064c49d8f716e2b628c8698749c21ca90950951cc54a2629849c8310422c558612661548d86d10d2a4bf14306d1224c8a1a6621c5195ab18c5961055ac68992923e4348d85594b2b44f96924e4dd17))))
(br 76
(br 97
(k 7 21 0x13323649c9130a40446c9b0b6254668d312e2fc17e8d9161028f880a2e1ca20430a520ea2cca289727c8685457312535c9891b2261165f91f1a62e29f830b0a25e8089b2ac25c5988709549c4591b1ae1147295729eaa85f86b09126ca3)
(k 8 26 0x1134047291b0324043a8412b45fc809ca5045181e47286728228d13574369660e68a872ac6266294729520510da568e52024d8202598e544c610899ca3885b82cc7344d5513e17114f29a58d310b34944490d06247c8b2a21b4b78ad13e4043f9ae14a4b81991d4288831792b4524a52b23990d2521947b9661c4b191f1ae1b43f89749c1565689f0da49ca693312e22c8b8a321a1c42b498a82668ae8b30d71665542a49b0da2548da820827286ba765c42025993329a395270ac93712a1e486a02d48cd25227c810899512aa5c4ab8ab1515146b889a661ae929730d746c5154922e0ea9387284ece52b5011331468a9664889284dc4c529122598b8a364bc3f9ae2b48f89ba4608a6682b4a919a224698751461b49f94f12e48d4110608f494918a193727e19ca78ae1aea292f23e34c4b93e12227c478d708a26d550d321c24517123404166478a326645d2709726e335150cd434bf))
(br 82
(k 8 28 0x4a8a313e1cc9490225cd491f30c6585da661ae5586f2a20de29247c5589717612e6b88b2360ec3398648835cbb22427c7905dac249c899332a25248f9ca186504410bb29244ca188f1365e4c29311222883aa4a112086224338e52ec8f86b0b22544683790e25c4789f09b14335c8f9165484588f9866684f84f10652c9384112e1243c85d0654c4b91131270fe6b87924647c3a8b913620c949512dc1ee50d611861726b850cab1868d94b19a27c505270c325c35db716134d1709dafe564a783aa6244c9f92f12208135c5454f4944c49793f2265142098b18620ca8a4649c49d170f20ee26c5d93e14cb303c9ca0b2244b30592542cd3117227cad01cc2089b30c5b8a316153d2714124e164c38b72a24fc5692e07949d530831bd5042c9432a2524bb0bb4dc35ca291626e22d4b04ba2e5585d9274c449ca2a5e26249c22db7186116a598b48d01)
(br 128
(k 5 13 0xde2343690245c5699508a548598aa12244d3110e0ea4a8c3)
(br 114
(k 5 19 0xb0a86a2a265e4ad95525e48cab23e4944594910e2dc568712522cc61951)
(br 74
(k 7 24 0x2cc4189b23e6a4299712a21e44488726645c7514c6b88309b0c25d8910f625c4f91f07327647ca326e0832cc6f0a322c2047b95616f23e46c811dc448505312b40de4091f2ba5144f90d19c24e5d8590ce27c8fb0a23646859a2e16626c5d91f15a545293342e8a9)
(br 148
(k 6 20 0x1332049f0dad292726e1029f85d22a34c27c7924a5c9953620b922d5111523c0e2b892e19aa285fa6228c1dcad)
(k 8 29 0x8d02cc8b35c4d8bf24e4899528a0b8902b099a11a2a4aa8bb13614cca8da0943344509130c2c8790e215420429840aaa44c8b89708117626c5fb52106524438b711e1668997b0f25541145d29e48c22ea193e47c27c975c424e4cc4dcbb2aa21c4887b16e23c4b877204034410454fc389525c8176899495c49b8b3032ac22342a89b12e6b8b88b311b2ec1c4450b25c8488ba152aa8830f23782e4b36a47b8a3266084919272264fca28a491758cca8050822c66685c87250caa95217241879184114890911525692504108d3342a8ad176a08b08c329e23c9b86193e15423c4d89f18622cdea821c4b491f24a524448ea29e4cc6194111249452cb954417e53c2b89722c3d8d30e62b4479272261165189b19620c1bc5f8cb1362dc4789715658c75030a825d88d89f1762ac5d0e209b144b908b12e28ca291b30c92a6201a27c4b85c8b8906468bf2c218493840b521941722ea8a104ca88919a1d50d))))))))
(br 148
(br 114
(k 8 24 0x162264b314910628879102584a5040ab22949b0aa13326c6914150c14a58a8a45c13aa78991029285b90d26e3e8295371275244591724a47829ea285313252420d3b0825296b24a5c48ba3e1623b821c1ac8f94a408650421742887712a2cc3c97122e26ea887109d2349286132c1bc50ca522e2c49b95608107714553c9f86d2c42949947c518ab282282598a088214691829a86286328a794926c2c440ac208b1462eca495125ea194f10e49c3b8a896623d5906907110a209492661543ea1a0fa2144da4a14625cc094132cc3149294972ec4d84d0e62ac5045b93a1942e86d20428820aa20a2204310a523411e5289b584584950ab13ab889f05d2cc568348c20b7204790b31c4d7)
(br 134
(k 7 19 0x12a28c2e49f041a2a4d85894f49c49c590b119c204d711559435c4a93a172a485c8aa5342ca92aa20ab58cd48ca102604cd07107d27c659271662544e90a09b5949296d0ce5740daac9710ba1275cc7d26e2e4b1181524a6892aa25d82c4429490ca15466867146c088d132254a68c2186334a494d2761432c49d9850aa1e42085d654b288d1ae54561)
(br 139
(k 7 25 0x2824c8a09162964f93f30c668204d72ccc294a16eb8879059986428970cd43c8a8950a193327e5044b8b726e43cb2902b084093a073204cb0b31c43346197e0d7334610cd2b404f2965290221e3c92519a1043085910a1b4d697110f25c4e85115a5c8458ac85d0b2234d689d0da25cb89152e45694f2c41862994b0822e48a86510a25c5f8ad21e18527)
(k 8 31 0x5054324a2be4cca0a9e10e9193f54c878a290f49c2ba264a52825844a86d22a49c258b94dc1725f9272c22aca086d2ba2ec4a85048b0da588259272646b90727c2e42e5431ae5049284fa8a16693858a3e41c810b906b89da1ea795d24a1fce283c862988c693260421481294558bf0c223c518408610f24c4b593308a1b49b22a51434a43c4d985294950bb12a108176a794a1b49d88f146544b589521eb085d9515c41329893e17635d410929ae0844a86baca614a889f28a5c45c93a5986591aa482646b843cc695928a35c988a220c3f96112a2c4a52cc308b90d2234ad04590f2cca899524a1914c4a595921e4fc2058108b59c35cb728a0a25699524a2ac4c94a166a08928c21a42fc8d33449c8d9411162142be4c49f282514d9a7e1024688d88b6842924c43890724a5cc9f5649182048a9651724f9071aeb886f1622ecc3))))
(br 88
(br 160
(k 6 24 0x3dca985187f152938772629293f1ee728cb27e2045591b2c22fd8f2f62345695d054a364a89fa662a6a192f17b48c4fd7120e1764fd130fa1ca8b81d4e519644c5f9072c25ecaa9712ba254c3)
(br 139
(k 5 14 0x14329e52cc690f2a6665591254dcb893f26641c56961)
(br 166
(k 6 17 0x97a1a50c9d8b927e52cae8b31524dca982fd0d28a4fcae93713a302a7872a66131554bc94527ea98b949c48c910aa294b490f)
(br 82
(k 2 1 0x9f925)
(br 196
(k 6 25 0x12f2cc61a4e2643b8a29ee868b994554c58d1f0772a41752321e55c54d4b1535ac45ab215b12a2a4c291323eac88b20e43cab85d2465ad6702ea1abc8869454dc4354f07d57422851559584362515594fc43551)
(k 8 33 0x34c3396344c2548a85d0ea694a29750d20ea5f4ae9361324fa6211b4c59510f4941534c4879452cc1bd1549c14c54c4b8ab2961bca293629e2e8298ee3024595d394494a29535440ea46d151f4494515270aca7eaa82ea6247c839860ba494b909193b5144b96d2ba3222a6aaa4e58ca1a4a1f44595712a574055452c222ae2897b1a22abf892a3e4fc555230c35c447c938ba0ba1d4919caac88a8938bb5145189d1a61f48f9632462b2a193f26689844d451144943e9720c32664fcb698d22625c5d54430c8d1276b4495370d89230d222cb19912e26045c86f27620c2c67b95b23e5bc6986722630cbf84d25e92ab25ac9b89b9ca574bc9515f404349422a36b2a5742694507a4fd5913a6b49189503e9023a85d08a5449f43407710d1caca89d26e2fd25564ae8ad0fa1364a88d08a5f5a1))))))
(br 82
(br 160
(k 8 27 0x9388b92720428632ea49ae4dc23659aa616354cbb15322e2083b9062c624e54ae624e35c236409664dc46d1710610639835dbb2feb385d8b35cc54c9f2a2d688949413654b6a654a28b1a7e28a164c89ca41c4a8ad028c812a21542c96616130ca48fe4fc0b29396125c514b096e224102599432a453c8b0598cb45c3994b1361dc448b714625ca2956458650ee41c449512b253c2d8632ce4fca99430fe24e518974dc4dc53d0948c4bc91a9a0d72cd750979370b35d53f2a24ed1308baca27c4b92728a1543a883175254b388529e6b4ca86918622e4499a1665684eca7a3627c3496d20e59cbd92f153081584a48a926e9394d034a4e5ec4a93b25e424458ab10aa2891a26194449768089393728aae85d90126e2ac9793f0a91ae062a4909266514ae97526e4bc9f9665844fcad0928b24f8a2a461a531)
(br 159
(k 5 15 0x11f266534b093123648c4dd170e522eb18b293b19a878b297225ec48ad12a2a430d75)
(br 176
(k 5 21 0xa6893a2e30e4f96322ea696526661d0f11757449ce54248389511250ca8913159514208a92466e434989)
(k 8 38 0x1760988d754c4c4ae96313aa4887b7a29ed48b19362252515a254c6858d496942e48faeaac8599751042a5791755b4166aca8a61429e45c6b89f17314c3b8cba8a22458c9b11761487937564228596040c3524b32ea47d4d0b909924e53c9191b2262a6928a69760e4594512cc448ad28a58d091252c659cda99d2da6146b91b23e6b4bd9a52a649ca294d262b48c888d8f74c595099922728978792765ec4596652c3e86510632c5190729e23cab9635247292715a2546196d30a2ac8f99514d514b294302ceac9caa2a2648c8d8a9404292878c29ae2244d979352634ca97d2d22ec29a4dcb1a922ed090811042cc1d15a08a988899521664a8e523621e594c28ab2365b4ba9952262545494324e5650168414925e394b32448089529ac4853c46d09524a2892ab241c808a7a261049889523e53551))))
(br 92
(k 0 0 0x0)
(br 76
(br 172
(k 8 38 0x125395090be28cb70e558c4247d10e41ca697121e404aa85fa5e50c1953b23e4fca284093621486923084a2e48c9997113655412a2649c35c8f92320220c4590d24e1b44fc9b30c2047287d1464349d0ab05597e808811464f842881334434928e224a504a909b0ee2fc368cd2a624a9b8a92445448092a2025686693f21a21a979274540fa2b4a910a4943a89f96e2546199529a9886b8c310a394439812ca0b4494a98559ca5549f97105d4c45684b24405d3941eb225b4c69852ea2b41295510a5c4510752624e88a8822ea4542e925102574c28c0aca388aa9254dc574a9aa22e24954512522a554ae8ab28aca855d254345243b8ad0da45c9190f09b25451a022022044e840a4a2b4268871865144a8655044054d133153554b295d2e24bcc292324a54449ca09ca0ea5687128a0eaa6995424b3)
(k 8 28 0xa885343a91f2ea63cbf4fc7290f23644c4e86f24a24e2769291f2265543690f2e224e6b96e28246c2e90f26648c1d4939712aa27649d010e2194ae92f21e849252cc4044f9272b454c3287d29a1c4d495213f4048993712e2a4999252ba2b45f90f21ab285b42666b9ca575410fa5c44289513e2a40ca848d72cc938559861c42e96b21a6a51712524e4cd416b42cd1b14d684ca8204ae99d246a0b1203b9ca575412ac36892aaa43c4f99930a2fcb288b952082a290115a5c438b022440ba4fc451270ca8c2a088f254514850ca226ba925186988604b73426444687d12a45c555090da534b31521f44952720e2364d85995a1944a89f16b1272dce550413345ca789f2c6848bf152394569375941058905948b8429aea09662344a8650aaa124c4b715217e2f84d95a136c48a090e23ec087d40407d35c7512a1957108b93f1ca6149291f17e849865444045d0752444050d28aa489f96524a66915))
(k 7 29 0x6b5251aebe8aa9815249789da7e24a8b93324628a8985199a5343348d1252cc32c512a4594bf0854c411b27e45d01334950811d43488b95a30c08a308cd4242cc46872a4a2c243892a925c4898106a48a9a4a22c4cc53d2545c83902102d68408b35c44b9ae2aa44d3f05b9172c24bc8d92328641c6993f22620c8158c20e4d9461664f855912254104729522fc5693aa0838a1a2442e915)))))))
(br 101
(br 84
(br 88
(k 7 20 0x3389b8fa3dd13244308a727a494b484da821131369a9d530298849cbb2945988d86f14f08a4083faae2dc4fc7327a27e5389140419c184f70ee504ab13a24a24e3e88f2be26e9988d12a18453a1a202122899253020b42f87d2d2294a089d12746d1705f88959cab89b18a54c298a50a34fc9b8a722e4f82752719d4c50f)
(br 82
(br 160
(k 8 31 0x4e8b32628d93524a48c899212c61ae4d94f0820e61287ba7e1ae16c710ca49c5146b9870de1dc53c9384a19c7b95f0724dcbb0b206735c8d0bb2dc1ae18cab2a644c9387313a2cc8f0f72fc2367294608d35d7903e9ae12c9085917e4b8950532261365d91228a17e938919ca44c908d722e4f85d83ea4e0e6598ab0b797b27e55a2e2dc14c9713f0ee27c4d90d2862cc918ab1462ecb1a6a8088085147d49c9e9251124842c89d0de25c9b8f7266254c5)
(br 40
(k 6 24 0x8511711b4ec599222ec4f8999ae57d3d2ba624a797d0850441c88d8a626a919315842459104a21e23c3c8953146347113149486921)
(br 172
(k 7 20 0x2c227d8d1ae22e55923584911945848512a0651bd91181084424350558d64cc4b8ba1176047121a2745847d1351641288b8720595249f86f4c41662ec7289112e24a55a7a17e18c5d85d936266558b329e3949d104244c5)
(k 8 31 0x32a17684a4243c4f4292f22929b8b08625cc4251f06f48cae90d1211231ca31487937204389794cc22ea489ea42654808712f23144cc8909ba7a4057312a5744510951448c868fa11740446c598f72d62425d89f20422e80af220238825c6f244b1844c9d9451ee4fc8694329e25d614cd3512109aa028b93314d434ce8afb122463e96909d52440545212c889e90f26e35c2243e8849934f4bb9a92fa43caf95b0214d56118a40a36236cc884935514b58afa9e5e4425892c622e224a1a3e26ac8884a461232669a8f723e8995d05353323e4d48128a8682ed3d21eb48408e2b282053b26e2364dc6b9430815a443d012a65744dd4f2e648491a7a51486857c9190d13d43c8118a5153314508d485950a28bb2464046f244584535011f4484a7afac0822ec0aca514629634945249a98934244cbe8a4a1246c49cafa42494878c52ba4fd31))))
(br 72
(k 5 13 0x2acab1947d1364041bc809769a8a717e2242046110a25462909)
(k 8 35 0x11303dcb32ba19cd713124a5b8a32364fc5f92109293b2be8d8e529a714b8a7a674c69752b25f4bb1092aeb285daaa17616849d3d5744ed0d11b24ea289d9274cc11223d272dc46d3f0e523609b1cd3b45c1564ec939ae2ec4493f19c114225254844cc93886976898214d72cc4ecc506b9669890209b3952350439426caf8a722e314558590b30de1592049895f28a5585591e29cd70559ae11e5d96ea0872a4628c5f8be1ca2e89d8b08394892ed130e25249e846c46caa88f21a6144da66494ab29e47c938a71652dc1053d1591744f549055c8d2665244d961595711611b43dcb31411c4d732a0de989212f20de8a8954d43944b94529216e9f9432762acb893d246226234a299510a3e85d023cbb12e3e9314d41f50d07329c55d6508d47c9084249745c10245c7d2c653c5d5270d75f4aa93118a24ea29950bb12d1b40428a394928d72ae4091f0ba1372ec4d8794d49f8bf22e25c628a727c4c50f))))
(br 78
(br 100
(k 8 30 0x2269087f21e29c5d93724624a21a494168ea2425f4468971a43e8559135944f53f09714e6282290a08526cbb146408898b4844c8149494a2e58844c8118c45435d211b41568b922544314538d727c494484a08aaa4a408868821494947d141102b29150814a435c5911318c1dc6d117244a88c2058902a08bf332614b495929229c8792324e47c489252a253c9e92905a5f54502fd0d1dc5893f0c616225d170aa46c45c9129444d172862342f87b30e4a4af9574ec7b94524a47c9b95112e43c58c2fa4e102a78830fe23c125102a0a4e4f4a893b2864ccbd84f0ce23c44c7715355caf87b23e3dc9b97627c2ac89890a665287b94613b30223625c90a4e4d8630ce28ca712514e28ca7927244e5)
(br 82
(br 114
(k 7 21 0x5348108d9028b8cca6621a584acb4221a249910b7ac225cc88712b2435450311a42c949204692ec419333924243892311753c939490bb0732ad3d10d27a24846cab5a541094956624890d722e44cb395b29e47ca18a08925242ec25c2085f2ac4f87129223c690b71644f5894840972ac8130255ca494f28647c2485924e43c2d94e14d204a99452921f48f9231e41c5510a72441e42347108a20cb3)
(k 8 33 0x1291ee485734348309e9395f08e48c8f88d0f23145589f26e408564a0902514a892328613e89892a7a1ee94827d0d1645651f58c204a28c60dc1486d49092922648c4dcb10d25d8ee1624a51b26213ea784fa7e13e2ed7f14e24413e49448a4284841853d2521a5ccd710d27ca287914e29a8489494128ab09511224c41464fa7ea488da2e0b130646cbe94310a49494a2e4c50f1270663dc558430ca234318832124fc478a30e624e4cc8d9232a21c4588a2a5210a8ba1e292204589765986b96309f0d72cc8516f43c2cc87b261ae44cc491b13e48ca490f23e53c349092ec16135c6716f43cac94f1ee44c94a2e29245c2ec9f2456515305843ba1a27c3a9025d90f06650c494a0a261e4204a722e1cc97))
(br 72
(k 3 2 0x40a2e5884b)
(br 89
(k 6 18 0x4c54120414d2924a02e8483ba9e5d54128a434205171415ac948551ca1648a8611049083988d2dcd708d19458923)
(br 79
(k 5 13 0x10e93a265cc6283122e4c45fa8235c2e6899622345390f)
(br 152
(k 0 0 0x0)
(br 88
(k 5 11 0x12516e49c8b93d26c2c86712543c9185d88144c26d4f)
(br 95
(k 0 0 0x0)
(br 56
(k 5 18 0x1f54129e25c3f9025ac9391527a23c1f42052922e1dc9b1171ca8484091a0dc30840896156518c5)
(k 8 27 0x1170c22345d93d2da5554127e48c4386d21a1143a96e514505130d724eac90911707b9252aca194f29a728bb13d1634a42ed4329a21a3dd3329e52413d1723e22e878494ab21a45c3fa366b923054ce54a48d92321c24a4cc8b9ca24a2ec9b21a664b4847073235270ab13b28647ca78772ae7284b2aa164468558ce58c8692321e5381cc1d4b72b653cab8f745c3952717618c4196328a48c44a1214128a869852ea5bcb496324e54c8f94f11239492a2602c867112595092765c486a824f4469134fc504a30e507d0ea8692a40816ea092714e5248790262834812e4cc7b9ae1563993650cafa760ce2763b9764fc4f52716f53c35c952042048932a28d410929024ec4a85929e4545192729c50422e558bb2664099522a948c514f16e50c8d8c50a629c5190e1412044b19b2be3145396d0965c4519431064a56b0a748c53c46a262522aa42252a88948409ae48479))))))))))
(br 63
(k 6 29 0xbb49c5d8812ae154b985b26c478650ee4dd0d0b12cc378ce9814c444c8d17e2dc558790d20fa4888529248426ce512e35c61909)
(br 114
(br 166
(k 7 17 0x484a889ea4e47c9b92e27a51812aba2ae5589e9212a299851ac612e7b88ba1e1464484ed4f2665249e8732ba47c4a884a4e2424ccb989704a1d4a0ac212e1b82052323e545372eca501926628c2ec310715443c88d22e0332c2204a51215f4c08ab14617ca89632e648c9998694861)
(br 74
(k 5 18 0x6749730c3c8bb102146b084b8ea528891411a44a5590bb144a49710c224442913)
(br 70
(k 6 18 0x20c732ac5389f0c325caa8529174d4525270ab24487861a460ee9b89495147c27e6192723e53caa88948421a52a260e628cb307d2dc92861)
(br 91
(k 5 12 0x1dc3c891a1a47c8b906176398790d629c811664cc47951)
(br 97
(k 7 23 0x2092e2449185d0c21c43c8b314612108358428a9e9221aea0a4e1dc55853a7aa097d25250cb092723e5243e8b32be1c44f4910b62423c93546c2149f13d26c15c0863b8d21042429a9270743e83b80e2fa15c398f203a4f88119110d49c49d411d44048da3e286a892e04089125d3f28ca5)
(br 100
(k 7 19 0x65092a261465589f224a088986707d25c449610712264288f13312e90879122528c51450c61dc244ab29c29c49d3d24a27c208f7176194298a30f644c244c52cc55a424d4a19372b6574a091f2ae4349291b25227c8787929e49d17)
(k 8 31 0x24e26e8483b92326e9e88da66106a489396912e664a4a6a44ca88a294947c53c9196148426c919272924850d1510ee484ab17d45c28c8f0532ba21a484ac85051b11e1ac812465584da9e202448a08b21764848791f5245047d2a228228c4b9672ae5449191f2864cc712264284383990a23c9a96652925091a1228a9393f1664d43290d21e4945593e5c410e214448a094620ccc9330710522155106758421d2107d085504ab29417d49c6b90f10e528a614a4784493e15153c9390f2ba4b8999370a21ac2c8771ae20c4787b10e27c5d0532cc8b9254a40a54cc869432c6554af95723e4948524e43c2f94f28a4d46b87d10e18c449510b22cca71172de58c9f95d2be5f487ac226a93989226226a292323e524a784ba021dca504d464d3d2d657487ac249ca79010ee528a21a4565811235449089b2e24943e92218420243c4894a5bc4f95d0ca1c49987b10645c3087d11e26cb889711220479)))))))
(br 93
(k 8 30 0x9994126c1551f26e5892a10d26c6d0898faa884d9ae0fa438266528670da4087210e2c44127a0fa8084a91e0fa4f41e92e14a9880a64a87b8999232761dca526d0d1463884dd5124618c8f92733223c1f4951440ca5287726223c5f8b226659849ca0936308102528925c42045512728a368d711e25c3093149428c26a5994a35c5b87b0c225c4d88f8faa784347d26e4c4ba88694a2cc9f11b14a25cc904a4254b31374348791f29446cba9694c4812023dca886d0c2a4826a9b91f21e55c939623dca493d14a48846c94a825e4128392fa4042e8592a212e388bf1290a627c51951236af8372463252109128a1662994933a1f44d8974241bc4a8911a40b31cc2b8a092521e16c4b9590b327c9185190d4cc4d95d23e4c42cd29204494c91222529087d0d25286d12a1848509084a521202a094f07618c2021e8ee0dcb994a1b4848255211aea98850aa25c478610fa32489)
(k 8 31 0x35c2246b9026494321e0870610fa20c9b14e57c928da2cc8f9374342a88f262226a79622029e8790649332cca521e1624f9090939331925291324a3dc8686114e4284f4a726247c8991524a524a9885037294378408c21f44d92227a1043c8711362c436986187212939252661bca08f71921cc8d90d1061b44b88713629d210750a61cc23c3a86d4f4c2871091104245212521e44b86490a1f44d98a15b0a51bc298872e2424b313f26a56cb888510e6189b1942c48900963283d294298452a61343e90d22a2143687526e43c4693e15c3791b1365f84848085311225ca513e314ab28c0c312e5294643c8b8b30c24545b88514e2c495))))))
(br 143
(br 105
(br 154
(k 8 25 0x1372c4262a899a1845f88b1762dc8689ba2625290866a2e27a2fc2c4c325c45cb909b96272873162618cd26212abf9530ad46c5c5170f610130cab11e162458ae97e15a5c4b708313c27c14cc32764dc952362244894f2c4a48bf15a1bc479252ec17620c9529246cab9690f223c4f88d0c286847972102252618b94842d2ab84fa7e4dca98cd25c244514b995a4dce51dc52827c732b21f44891b2a64dc244ab08d2dc20d1311e07a5184f97e2ec2ed0d0b11842c48b09f1766682aca516319a9491b29e90823c9f1595fc5b9711761f480a622e45b098a021224f87509b94945cad19133445ca690717e53cb88754842c427cc33944d)
(br 148
(k 8 23 0x12f24203496e728bb14f484ac99b0bb61c9297110d1dc9ba76254c684b98145c1a490afa2144c9652042b5712b25443147107729e314b9041a7e588909762b29e8b194d1762c6728790c25457313f1bc64c13eac94e9d8ab8e548cc315108114a1e43495d17d5c43158114f19ce52922e54513b10d4bc9e93f22e6946289910d2424092528a668514a694b13e6195916e35212ea298f2a65b49f92316e4dcac90219a8694922e265010cd0ae9ca2e4668952b22fca543c56531)
(k 8 29 0x10d5f4c085d9562e4bca9a54c92848aca122a892309f4fc8d93715a43ca509297145ca691b26452c9f852a429e8292b8a2e4dc8090f2426285290d25417686a8a1092a24842dd3d14e41ca518a1dc1f97124a2b4e54dcaf8612ba30c8d8551025fc6297d29a1d4a78529ca10d5744089d17246ca2a7628a9788d97d5a45690f2964fc3953d061a7a488565450c229ca790725430c4aa025886185298a14a90a620b14349e93124263c488b9212212b28cd24626827d0d32a5f45c8bb0da5c4404b89492c64bc9f97d21a2b5171ca25485)))
(br 93
(br 114
(k 8 24 0x714a43494d53c418b294942457c9d27a14a90890a4e1068981c49e8d7294a19272265144baba1841dc1dc534a288b2524186055f212124b48fa52852b22214434a920452441a6a10220d7109d49453c46c6912549cb10fa5445891327649c2394326a524248731465285f0a61634348313e1944398605a27c938a913a1a43e90925247820c589864245195111225c9b89493a2a4ad0a504b24623c329272866189d1122463093b16e14a2e82952935c3a83490244c1887d152214950850891f4c9)
(br 134
(k 8 20 0x4a5272a659424e459622ae1571dca554454d7b0cd186808808a553c0a55456348c13530d515c449455d4f50c2769aa3617355c92a5e14a274b195152458c61916294619350c235c2292f1594044d565041535730b14dc429495142145491b4840414dca18a4a5e4d4a52425c569083ac64bca28a8ae2162809210a194a494294955f461d6929224254975236ae8a286d26a14353c9b9164ec2e5490b1494ae852a426489d840a6a4bca197111b24a4bc9398616230d1319218666840a9248475)
(k 8 32 0x1564f4c59291862e4568910812a44a49526244c11650c4e93112e424ba84589d2aca98bf2365289117212a568d2186424979312a22d88488b12a25c5f88f1292a64187514d2441f49f14650c20cc315a2525ca920a9ab224434a92928c0a8a13b405651950fcb8822ca511e244938772266484d16214f404589432a655cbc9712d21445f952ba81aeac9692046d0aa0cea88989651125e51b2520da648518ab41c2e5210913342ac7515a2944f42a4bf52407e458bd8ee41815481116618ae9010b12a48da6e0b95c4e59b72a622466840ac62fc568c92024c44197b48c4ec6694f12235c8983f15a129055862588ee2048d92730c575372924aa6a0b9324112948bf1291dc9192f24a5a48089f0e254c4894a192b88c292a1d49b87d2124c4a296509156485)))
(br 81
(k 8 28 0x5f8669213244c4991372d25885b93a30c4fcc513f302918648b152c3251b1452b41cc25cc33942645fa1209f17e5284f99229c728c50e5096324378a714a204990529868690a11a07e204cd101264950e543c424a69352422ac8d88f21a2045b8e515a2c44391314a5485f89f85f057149244bf2a49289fa3614a9a9130da26a589522c45f8a708a1452943e8a21bc8d88312e5c43691e18a3a89893a18a5589aa4213e9489e91a0e61f4b704796241c274832042ac9a99a13e5684f94512e41c538ab30c4fc52cbe91b12e908ab1622b48388116e29c9190f32427c668669922c458c872fe48c5585893744c2fcc320e26a8d9714343142c51321216e528589122128786195a324839ca2d88084054f0ca394a588344c878ad0569ca6184e8e524426a9397e0329524ca1213e988404b124e2149293116e594a48bf2123a87293f2624245b98a2624d4cd0668a94d5210993244d)
(br 97
(k 8 27 0x13d1ae1944f4cd14a59c9ea5e604a194910627c5f92e2ac9d96d13d13d48458a4e948559272ca58ca49176644a55926211625c5597117e2c4b49234fc4fc52466a525ccb48bf156594979232e25650d04fc40a9e404b89212be5b498a5256455b16162a79692a24c46b93d29650c3e87294e194972e214a5948b1322424284ab1e1d45f90d1568d83951b2b446c9103c95117e24eb9a5246cb490d2469a814c4a44a445853151614a51574d42c4c51dc4d58f048a9e93852a7a194594ad3944049a9695249195904d4b115a7293d2b258c459312469f8a693f2468684f90aa28b9)
(br 65
(k 8 28 0xb72942769098a2b2274649810be23c39a4e19a9884e89094e5c890a4a5c4324971311f44a46497112e494b29592625145c9ae13b4fc6b932242a4890a1215d484950a52049196314e1d43c96e1f43085112a2748088d0e2544b894313e324e50849293950f0ae8892d650c9293120e0c49f8950ee5296210727a2544c90149c25c770cd61ca1893ae6134918b14d42fc5c89093a1ca5892245813a6b9070f623cab86718a5649f87316e2c4979b3276a59352268b8ad)
(br 145
(k 5 13 0x202314589162e4564a92e22e28486292a2b53f0a539489931)
(br 137
(k 4 8 0x296b88d70ee3992530e16c97909)
(br 159
(k 7 20 0xa512227d5335228ac99672762e25c8b8a362dc2a614ab48a5a368099a17e338a189926a3a81dc972b44250f14332428627c9d90922c4dc8f0a643c5693a0a69385c4a18810b92c45289520245c3152121a29643c5fa521522653515307343cb70cd12264916b18e5)
(k 8 23 0x2b41925c44a8ad0a69aa361624e839a4212e4854b04aa36274a70a712ec381aea992e84835cbf04ea4e3140fa64a36242809311534d44a8b1035d2717e17eb1aa646ca911b5c4531654242366b9720c935d4b18a4dcab97727621cbf85f2c627d531922c43b8a729635ce51351ca4849103e8c5394988c91222e458a1e192314484649722542a53516224e2c454a1a1223350104a4b1294e516342410a5c8890ea2547289a9926b858a1e31827c558a716e40444a6a2429489914952c5284ca1e254264c50c525254c1a4a526a46c1f8912867284f8a69ca5fc879711562e4b10e52147322c4241212e24594950cba9531524f4b692f26e2c44853b0d73944ec9b9734254b0cd14d17)))))))))
(br 157
(br 52
(br 114
(k 8 30 0x41c529628d94d24a524ad92f25218722e5bcb120e19c97a8643c26c9f12512550c830fa0a553cc30839412c448a4e9e8912fa56ca481906262c388532865bca689f25e4cc8684935c0624343a8191221cc2498642822c9294310630c879492b62149b314534a08c90da2444e88948426c872122364a44195a29a1ae948f210641c999210c2504b28839ee1163c96f0d752c56829a9e1dc3d86b861136558999071163149485925e20c136d7a4e1dc358e64fc22c670d743c43c87073424b70a51564246ba6e04e9627b909242898204b72361d409252899845a9e4d84d95a6b829a4e13a3d87710e1570ba21cb394524e4d9862ae50c9388728a554830772c42b499a0e20e20d2f08d93a9b85888134257c9792726e1f4418ab49441c9f0a99364dc8399244c4dc51513424202528809024cca293720e174aa9130ea162a6959254bb08bb0246c4695b1222b461901242504a488b2522dcd3)
(br 139
(k 8 26 0xc90299ae325731362c53322c8093715a14c3985b09e4dc27507266648770a55951b09996e2c829c9d1363684291543c314589221161364e92a1164f84d93714e424628ad0662e4a996f23c1928d8d609b2c422c991ec46c839861752ad1309d09d44d3f0a50328e635c5c93a30c3d89915a404488399621864a89f49c1624d8b91132dc50cc909d27c56847ac643cf710617d2c654ca6949564528315014dc878b915a5842829ba1227e29c8310d4cc504a7a361628a889901484d3)
(k 8 33 0x52822c5d54117227cd705298623c998ad53c35d870c3282be8574a094924a53cd72dc2948094e36a3a84191a56c9f8949ee14e698a19252021d5712269089094324a286b79764f44cd1b0ea49c4792911b654e085da922b4a295512aa090914e1f4468459724e8b398a1762e95912214f09b266458a515a1b44889f15750c22cf714b2ec50513484ac99222a2756505b8404a52ec899431ee1766998713653c2124095b13e29ca194f11a4e8b9484a293718a43d4d066835d432ec3988f0b79ae4194b0bb44c5bd6317d4052112134cc287d2ca56462aa62643dcb11330b10b129cd32425c4ab9272363dc4d85293a14a27cb90832dc19a938274529169991313646c6189935c22a4d822c9d0ce55943121294478b101cd332751313e1b4418b92b2648204b71e41e4908c322623c4689b132808528b92150d)))
(br 45
(br 114
(k 8 28 0x14f5044cd552d216e908a914f4945d856cb73dc136539252d219c53cf72422ec5494609d2665fc399832c2a7a962964cc538d35cc3d834d3f10ec9826cb72a6878584b756cc58f726c4284315a27c4389118611c2f8a90f664ca98731769385384892534d3706994e162878851023dc648a924e2ed2f127090936518672ae24abf88721230c9789f1561dc6b04e87b09e27c43976574c095113628c7b851a4252c1868bb2622e9ba262e210a619451221a69486294668426cc90f614e294a999330658c9997328a459352121ac938ab46c18a4d88915309d2dc529692043e88da02116b99370a94d43d89390621c1f4a097628c325132a22b2294a492217656893a5e83822cb70320ac438611561ec3685590a04f20c4d8ab04f30c30894a4a5d85d0999652947909d0f22148d0b71865684e94e13546c911252a42ec97a2627cd7)
(br 84
(k 7 23 0x20e20e4dc485092ec1728388726e8d867176a09352ae52cbf82329e26cb39170666b84d8d62669f83985da6693848ab627e4250f0bb26a3d8b89ae5c9172ae4fc4d86718a5544c90f2821ac41d0110756c53cb110727c5053722c1225894e05052f59c295070c21bcbb10e4dc4f93f21245d1310f0a9916999130e62c45691a26e2ec9093f04e136a7858a2619c314a7156176838cd07d2dc56d0f0cd2b4a3)
(br 134
(k 8 36 0x7509d2266493613a2a864a0e1dc478990fa2aa5c97f13e1461dc7b92111e5743391b1165584088b2ba528558a320eb188da0210e23c4086520e2944f8ab5f427d3709d1723c8851411651075cc3d8871f43a84d9621bc92921030a5e484a894f44c4bc278f72ae5588384f28c14aa7aa649c3dc9f029ae64048992720e27d372ec53c26ca30408b909e45443976839862aa30c2485911241c9b8792421dc5588513e2945c94e09f1332a24849d44c3b87b2e246c1f4a32b64d49488d2c6404ab88b0c329c3c84197223c5b9a6085202a09132ea3dc9392126e5744286f1132ac2148705326ca78c320420c998c326e63c590811443085d09d2e4bb11e1b4295350762342acc911645c04f2ec41a66324289012ba544b723629c4f87935c594a89072c256456452a521849a8b99922e6b88a31150c22e44f9512642653713729c2ec9393722e29d010752022144c8f21f46041d5415540a65289f224cd)
(k 8 24 0x4949093e17653ca33253f06e53c9f0a361cc993744c2e52908f19aad84f98627e978b70a314f2dc9296310a0fc4848f3262443b8a7aae29e6692f26c07661d4b4cc5051b09f49c0b796103d59d4f2047ba4249c559552e64d49ba92053ca3484a593619c8d9570d63dc588770c94cc618d31565cc9b91618633420c8b13f53ca5869ab619ab993726646c518b129c8785b84fa4a404aa931156524978ad18617629899a9e46c2ecf711a5cc8993721e6b84947714e26c2051b0a71643d8a991616e46c53a6e2262de6689d26e2c4ab8c92c652c4d93e49c34cc5a1e1ac24e22c9a8a726ca787b2262ad5b15b0c944c8303b93a2ac899332a634c4f9ee13620c8f0432c61ac3d8831861064d9ae8b8b188a93a13a8d9451864dc898b925e4a42e5271ee2ed07))))
(br 66
(br 100
(k 7 24 0x2b252492839a425d8ab172528650da2044848791a41c4789391231427cad0b31534dc9991320e518909222264c88988f2922446291517226d3f0a313e7b87d09f286504a29591321f49993a0ee2e43689f27e49c478c522613e568909662442cc6721e3dd1709113717655c4f865544a092122e22c484ab0aa2344dc8920e3143087b95344c26c7d13a204e5)
(br 148
(k 8 22 0x5ca1e28c4a8bb24e4dc539023dc6990f2b4418710b94344485d93a26430c5d89958c3350109090234c4e89927c13ac088912a1543e8993943122989ba5e20c938a70c358cad9450832ac1e840a022024844f95a2867b8b19a614e04e932338d31461ccb3112584568908f226c20c1bcb32ec14e4bc938ad0ee10c5d88b30c9b8a30e21ac81149282809ca2e629cb09312664fc2ca3355d1122e55b43ca50a50bb2044a86f0c3265070289ca4046684c4b92ec9289f12a2e8394be90211e6989d32a1443896514614eac9211122e4c5)
(br 86
(k 6 22 0xaa9452da605c51495f4468c31091d445d65204289510c22244045042caca4049b88311e28c5d872a4e3dc0313e0f2979894f444872aa22129f97d29446c9f9a521e5449ea6229e27c4695b4845c915)
(br 92
(k 5 18 0x5489145d3d1761c4a49515644e86122a5f49f90921a58453cbd8a91ee98921)
(br 70
(k 7 27 0x1463947110224463c399012a4248412949288099a27c419152421d4a88978a20d64897d0812742c8610a512227c6b90f1c427c5384f10623cb08650ee274d30809023c96615219a408d70fc0d727480902b8835c811ec5645d0394a089d21a30c438d320259ab226c99)
(br 82
(k 8 32 0x8e8d93325e424a89132421c42887327e244b324e2ac3b9492665386b1662448388713e5644182cc9398624eac8e61f4388a08992744d88d9465440ac8b2267285194320eb18f711b292584408a711623c419452624948b96334c49c9f8d32a21cc998c320e15c418459562645399a0408d746ca29252125442052f24e59892a426a41dd6308714626cac91339483829956166418594810e64f4c30670be4589083d27c4887d2ec1442c82ca1453d2c28d86b0ba4244f47327e434088b08724c465521146598a09210942cc7293f12245c712c61ca0f47d13e23ca90394102a496166c5950d2cc668a331260450c7d11e4fc83a3628a93886a9e165394a70b3212ac9512264c490a022a2404405171e42a6a0854a8a2448493d1134844f8b08e528ab2912292514c395b24e35c22e598b2a1227c5195b0b349c538e52042b8890b32743952f1615f4525510b333446d4327e4c50f)
(k 8 25 0xb314e5143d9012a4558550ea09ea3650cb329e1643887709e424399072742ac3283d1ae4d8559ee44c618d313e28c4a81021ca4e90f56422cd710e19454ca92cc4d94516529c54c564d768463d1b02b2398d71d4258a30ca21cd089128a598a95c42281c8629020e559342144309312a2404518831041cca908a13a6b87d12255835c2cd59226a0b2a14510250c339661ca559631ee27c53883212544699011745650d069931146559864c84d8809652b24bc9889d24a34c519662ac4f88f2ba266899211ca254619760a098a20c489564fcc789b09629cca8988ba2cc388bb24208a4a97d0f2224cd)))))))
(br 105
(k 8 24 0x45c569250fa21c869011221ec728aeae259cb090145c4393f21a4dc2e54f2cc1666687d17f2e5310b72542e42993a0992b42e8870fa4944e93e19a07a4898a0811cc4f8550ce61c999251122747295613a5d84a8c523c494a6a121321326692511aa085d8991662b49289d1d44fc29941102574a790d1ca27c4a96215a2360762994e514458ab1766185688b93227ca084f84e26aa285ca1a16e4a8479860cd2542e87b1861f4478711720e6468890ea5585045c9091864093324a57cbb12126e1745955921a514a685691a808bf9373941ccbf95127e0a65b8b8a2a24a9882990e4cc5c8c31352444dd452c513)
(br 93
(br 135
(k 3 3 0x4cd092cc58929)
(br 100
(k 5 13 0xab44c9d1ca112668b927a4544a49293e524598910e526c9089b92f2261163784716e54d4f)
(k 8 30 0x12a26648815a899362825984529a57c338550ea2ad2524226c44d332aa2b4b091b27a524989091522cca793a1ae0de5491e26a83884a6e15a8a89f1410fa4a8898f724441cc31350aa58c7b95d112534979090de4845650d24a6689096517115a9a925133112254e511e13a599374a41228d85510d26cb92042cc2ac5c9254d46688912a57c418c308e1bc459091742fe8990127a46c52d0724a57c2e49aa6e2ea988949ca08e26a5598610d454898e524a4c4378b720c4dcb31130aca2612494a1a2cc4894f10d4dd2f2c419c9a866ca921a22446c7d13e49448853d7f4d4af86f5cc2cd8b055a522cd3313316672829b4626ea9814c458ab46c9998b12a6b821ac620e61829205a9e2b46190708e4d88388b0a22c45984592a4f4618ab9ca57c9794920226c9890912241814d4f08b2664c4a483398653c2394b091494d71ee9089290721254c4887296912254433a5e4c4908f744ca5)))
(br 102
(k 8 23 0x9989aa3627a46c9aa2e4a49293111b4bc5553712920c5059b041d1b45d0104ca362950d1171170b353c869165149799229e192458a7a0220d21039a6645c8d9012be64ca9a7e29e4fc869373dc26c9f08b1561064a4a5a0e3dd6324a4c88d22a2044388912a156908598f24bc61d170da24409e5b9360ab2344d85d0ea2244a8991028d96f08d9161b8598ab19c3dcad13e6b82028b95514e584989290ce4fcb31ae878928568a51ae324488a88f7184b784d4cc339150ea224808558f630d13)
(br 114
(k 7 21 0x8b90f29e10f22c9ba521ec838ae8a71ae978525095bc53c87aae202298c9a4220e43c5748b2de524a8887a5253c848b8a4a29290a660a9484a0873504a9051244244671565285d15a14a3a837ae225e4dcb109b4d4b309b41cb184d98a8d835c8b24a166948ab21a27c53cb114e618a7a7e162314f70868b32425a4be94f1cc4d93710e30c4f8ae8f641d13)
(k 8 27 0xab22c15323c838b922cb1887314122588b926c5386b96e27c4dd0f0912023d8ad0aea5e22e459450914944c53508ba1e35d33242434c398125e9e9450c23148a8a7266494b8921099244849552628d88b81890d10d204d710e4dd410ab21e5886b93328a5ecb79312be4bc9bace29614a8da9e0e62369a95a29e9f9662961727ba260f75cc6dc731621ec25eb9a9e1153dc4d90608b16e3253315a8388386ba1a4843d96364c3dd3707318a8d8909171720a64793716ea985bade1164a82dcd72a445d0f13e0a486708e99a2e4a498897a9e1524ccd709887109253458a1e27845a4221e11a1cd4107345c8a8529621ae1bd290d74851b0ad21e45d3704095935d0d2cc1ee22d332c654d3f1372620c2454b78b92b2544548ad212494988d724299a264e8c3))))))))
(br 66
(br 178
(br 100
(k 6 23 0x295292821844487d1321668799a23c1dc9b20e27a978a289b46c4b89d1ca44c8a891137494a48558bb2e44ccd7)
(br 148
(k 8 32 0x17614316323c359ca28c3c96d2044190717e0d3584519810ee2ec0c9072b46047d2e22cc5fc1332cc813161a48b95a41c4587d14e2fc20e8697620c4950f33421e668831ca628890ba16614a1a45996b0b22fd1711243501045c86a9e4cca189b11620cbb86f12e28c59986302124e517e43c53d010324684f8205810a0b029196b30c879011664c89b98145c458bf1462ec61925266584d883114e20c16154c8093f204a5132668e5181104a48294814344047288d18a2b4348a22243e819564334294558e50cd2cc5121e2eca4aa222e21c3e88912e5444590d1764047288d18427c4d84f48f2861ac5d9ca56c9f85294622c5597117e2cc710408ad2ba29c4b93e43c28d01176604a09075144e809b4348123657ca592f15625c4e9761a44691715a514a493f1810f225c4e8cd2a24fc41ac2264b9)
(br 138
(k 0 0 0x0)
(br 164
(k 7 32 0x1174bc4c86f0ca3dca989d29e598ab0fa21cad88d27e10445d410d28485297e4dc14a5982b2409634cc102978a546cb6869504a290f14122e289ae5c42028daa212f2cc6112f1524884f88da022eca59672a61695048089129e266a595d35c4cc97a8a58cb8a7a0bf294be9a12ee564489530d2184b8a4a2c25c48095a24a2b45d8e528a212488792c2184b8986102628b9)
(br 162
(k 6 29 0x97913202529612a26cc23699b1e59c4bd3f19a20c4f852a46624ac8c31011445ca1a312cc886aba202b88528ba266348ad1224248784c9234f429553)
(k 8 27 0x494a50b32c68d86917ea09ae151495592868694b18a2b45044dc8d94b2d220c3c99924a6ba7a06a45c1aea093d1665653315a618a88cd54c27a8b9632445b4a0ac208145d710584a92d28b8056517604b34f4a5334b197143c0c220cc321e26e409612e24f46289d15a24454a4627a2cc5496115a434b89720a51335050d2d25bcbe95b24641c489612a64dca5a2604cab2504b18bb24653ca89714cc92a1208b9ae9b9091a65546288d9512263142cd2333501159069824a3648c2944f8d730d0d2ce23654909099a1a5ac91a26a0891a4a624b88911725452f09912f15d22ea090715d22e86889294264912aa25e62859b025c4425231095444248d0a543c899ca09f212555412362447290f15a091a826687d12228284a022260cd505232866182a4898c348c66ae22e53f))))))
(br 164
(br 100
(k 6 19 0x2b4469251062fcd70615294845597213aac8990d727c0c85d922172598489461f42ed4509d2525045c94a09fa4227d270fa28845921404244e5)
(br 92
(k 6 28 0x302528a7a424ccb990f26e2ac3e9252eca195927e5449882ec8124259840932314176a595958c565171172b4a2a521172048d2aa1662b45dae235c488a9)
(br 98
(k 5 13 0x2824d92721e40469a621844887d28a28c909090518e556475)
(br 95
(k 7 22 0x29c4b9012124f8bb1662743a92122e184b89412aa2b2504a88f70ca4c86d11626245ca796134a1148d93d202484a909911630c4f945252152988379ee434849510d248430a4a1762743e8611165c4549091aec28604a921a584948ba13156515)
(br 76
(k 7 23 0x949152aa2544f826c939292f2554929caa08564a52aa2544fb6617343d511511522366b9172c643d6b294a09632aa4544a91708d9294f4ae95524a729450c3434a885763c0a94c4a0966c483aae21ca2741c8de2824a5ad0ca06f0a25991a166488988989ee3945d0729411cc54a0218410f2944f4a929e4044f90909a09d55541186194b30a92444a4d312e25481)
(br 46
(k 4 9 0x598a92421e47b9510c2204b8895)
(br 89
(k 8 28 0x10213624a234339520f42c89f2f217635ca51a620c2c2939ca2aa80a82127394912a22ac9d1467249090f2f22829e8d32a24042884d0b2584468e51d49482c25ad090815f4558410294a4a51ae46c565312ba4848695524a115a50a51e453c808d73121e44e8652fa484a8b0a45415d29484ab25854504c481274b4951366684d28e522a5143c959122b8822e6043396d3125297d26246c4e88baaa48443d29099a52a28f705f2a42742394f27a694878f711a514d72047295122a202274a28f2212489712b44a49503c93a0e4438c22fa504c3)
(k 7 27 0x1332945687d0de20c3084f8f223c3587714e4bc9287522e25c4194a5048a8b1aaa25e057294558d2728208fa252b88348c22424a890aa26184d88127424a5495b12a29c8aa6251429ea091742443c2742ec9e8812865295d2da2b484816c9d15623c4baaaa082aa26c812f622c478830a2164d29450d25da62454a8872a021163088d0a527c5389092a45c3c9ae0e549c91))))))))
(br 100
(k 7 23 0x1252e24bc9495d15a1f44c94112549c6295522a244b189713a53c35c5c92327e27e2b92f11e2b4334970811724e85993e0ce938a7a02266286a0a0e141274f748585242584d3915282174929272f653c628890fa244b189711e29e41c4c89115625c2ac5d11227c218c515b49c5993620c334f745c1669e89139422c2a6404b329545)
(br 148
(k 8 25 0x58ce55053d2baa78a7ab6254a8852ada1f48a8f713a09d15a90a0e29e5c8ab2a62ba9f8939662a64fd37093976504a88ab12a86819d4f34c3952512508b8e52bac091521a21e9293f2044c85d17165430c515641665d94140427e598b951422e514691161e4d687727a4dc4d90d1661749288d0c310254c9b92528a45c9f880945302484102d2b1a164879951065994107929c2ccad0bb2aca894a21a29c8b87d21e1849f925224494b910f2644045596128220c90869314cd)
(k 8 28 0x598ab2a648c9f90d0e511b4f44948d899a1a26e4f4a1aa632a3952135c918ca98d3341ca93aba255411276942a65990d6140d71ca5295d20e5649189f27ea08a09252acc289530c604ac94a6d43c8a925e43c4687519a654c28912a29e95a5b4264548cd1231d55514124e484aab121671214cca521e56c9b872a3641c6695d29e254a892330a55486ac20a54f45495d29e34c4a9432a24bc9f92330a4349095513280863c3e923504494cd5c432a5acea9b533a58ca50b394a618469615549182ba7292f2a62ad3d33a53c91951564c296d151494555714244942050d2aa5848490110d49c348c30a5174565715148a85449f961294494b0a2e5c86183aab25b43e8cd2a624a4888321e2824f9612025148a848a121a44e8a9048966ca8b93142b22b48d94f041a4a938d30e530c66872a1224a4483092a18662a82244315451724557d)))))
(br 81
(k 0 0 0x0)
(br 59
(br 137
(k 0 0 0x0)
(br 171
(br 107
(k 8 23 0x2e4bb2ed4115225c730bb564494b70ea5345282547322c2e45d8862a622c29ae6296a78c912f24a8a8254a58e621a97a52064a1a97b2618b2e68690614a72854a1e13546c948a7ac214a3252113d6045dc94aa62524bd6d14b16b5cd4508140421ea6a1224a53d4113525e494d9a1a1168a880845a4243c9296b0914243f86f176c996609aae65d8b71735ac978a92a64f4928b8a96534495552ca13d58d4110727aac82ec45a6a8a857d21296504555732b22b4489922e65051b12116f494495292aa3242750d23617322c6f1095044955f2cd3312912a1743a87111b1291164cd4f1215ec0a652973106978490ca252558312aa174e513341c398b90e54941d51513e2ccc3)
(br 131
(k 7 24 0x831762b5210ad4d4369330734f43a80f4a51625d846d35244574791295b446caa8ab0ea14a5da922422791530ca986992127413aa7a1a4dc14a6193e14a4d44d51b202a282e494a1a4d4f709f1732ec809212a44044f9511692969a8809594a44a51b0a7a6a9b963135514cd04891b22ce5)
(br 155
(k 7 23 0x4f8a89765149785ca6a684b09410ea244a495d15a43c9f90114126a8d853d731528a8c092554c494d325e28259a1a2a43a89116b404bd8ad0d34fcb094b14146c3248da8a2a2b6894a1e1668a8ac9414cc17ca88a92c2505533341665c8439bb2ec489a12822ac699012a691848d1b21e728166395232664bc558cd504395250b92a65245593353509)
(br 167
(k 8 28 0x1174a4729862445acaca5e3244a49092f19a9a8668912e652c4094a292999150aa9865152514522c565090459a65c8398d3274234a92525ccaa94b0e54944a9865247b93f2c6454649330e62b44e92113e2a42e4bb0ad4d434cb70b90b934d0923c52c92a462e646c698a910e2947289f0ea2ed0d0331922ec0cd0d21217621a58c4cd2116c5cc8b22e4fc4b8910ad42458c9f1cc59d8710d0bb2e42186d12a484a58c51321d456891212918528cd404424e50b78990c229c488ad394808b1a424bc99880a6a2ce0fd871351229185293e12e9f84ba922425c9860e6242569ee17646c9483722a2e44a90d28a33430d351351924b8cda4221ac781a4c35ac324728cd4fc7b9171bc9b1612524cc7b94928a2964e9870cd4fc3346f1412a45d85ccb94d40cc5d85d8de528909252527289989f14a8682da5d972244648ad1ca4252304592330e1cd4b30cb3)
(k 8 23 0x9b04bd3d45c86892a925444d5235647289492f2465acae8cd31634c7b89e9ca25e8694d2825849aa8a5543348ba021494bcaa91b36621e808a4a4a54c91a124c8911922b45d94528213d6cd4b2a25847293513d4fc4f56d0b9ab29984ca0248434c3795321c4d5232aa22e5643794510e4fc5288094b43c4bd23141485090848d34f4a2923159434558e5086a8a2e4a52022424f49293309715619c59a5e366a589fa1e668849352524042cca52824cc90a9253ace0a719a4043c9612921fc4888b163484918b1a7e26ca5853a125bc4a54559c5c88f2362ecc3)))))
(br 107
(k 8 30 0x4544d44cc53d1b0de57c2796654c0d525234488790da16ca28991cc2b2599ee14aa689724214a878ad0252e42442cc81454a908a2543a85c9921522944c8951224543a88d25258c649361ec4bc8a8810451ccb08912a6544849630914942a5410814343dc9f1921414cd2102948122a9997d172244a996f2d25d44f90929e624aa845a4a4bc90a2e2524bc5687b1362de2a44cd650c2454b31411cd1b12a4e83f8732121843e8ad1222e48a8452da254348752523246309786f14a1ec184f72cc3f88b2d641c489351362545b906041212494b1a82584808929221229089739423c4b86125225e494aa95f27a4c48494b1524e851116174274b90da1665684092a14a488690a525272886935454a68408a50ea25c2e9b32ee5344586f31e54cbe8f72624245489148414a4084d2ea2b4228472f61cc7b90912e5443086d22a1f43a89112a879762820f253c489ca4548689f16645cc3)
(br 100
(k 4 8 0x5d90245c45c9b0812cc8094114b4844a4e5)
(br 132
(k 7 16 0x314a0925564568488ea25c5c82029795254c27d3724a2b4a51252ec61815a8bab269810143ca88872cc5d8c329e979ca4c44dc488ad2e22e42a4294e521e5989b97634c2e8c346c1a4528612a631440a421014dc4fcaea5e4845d9411175d4aa8c31a63954d)
(k 8 21 0xb914a43c4387515a22e21e5c92134c30c9f0d32dc4dcab2e4628ad1652948a94d10f45c90845ca540414d292821d46189f2cc0732644b97230c831650699729a94d18a2cc3485ca522cea08aca1e22c2445c91a1743a8a529c1661665694d24240446d0f2825488316e30c9b05c4d30a65c8ab202504868952aa5b4979450ea26c4fa0e29a54429a21e5296658c4388b0b326c4aa622629085caca13ea08989564e81f49286f10625ca512923c3083dc1bc5291b4c4b4a9e4d8434b930c534750a51a430c528b7252554228750d2a088da1e1525f853ca51661843a9354dc2944a88317e2cc4587513a43ca69210d24897602451b30ca8a9e2529f89b1ee4dc8684b8a7484878b71521666289d24a41ce5))))))
(br 93
(k 7 27 0x95081106a088f0735548786ba4a4548115621c4786192a4dc419070a519448432890a7a4e91524a9484cd2117452c9992758414113661a423a8a7a8a15ab8880ab21f41f43a97159414a90a120a548440973286564a29372024f85297212f2665f4a1a42648bf0c924469531)
(br 97
(k 7 28 0x23d4f082458ad1a67287d12a21c4091720e29c23cbd90926645cd3136514b084124a10c6b9312942e85b06994a4889228641c8b8872c229c4782b52911623ca690227c989712aa3c89389e45422ea08c225236890849122194a18ad10e1b4409171fc29cc508b2fc2b4b90a78d3484b291514e204b89012aa1844ca1a20235c8486d0f2244394ab1325849886110245c5f8a72e255497)
(k 8 30 0x9288b0be1644799208b073090a2a9986120422c52ae61fcd72dc2dd3f06244d96e6ba9e08106b9253249b94d1322949486522cb721e245272865142ac9f15a2664a93a1925f42548b274358872b641cae93f2b24bc8492509393a424a78652f6144ae86b12a10c8d1922644f8ad50435d710458e680839a8a50c489ca17e26c6309395d1325acac90f0c627c9f9452864bc92909394831170ac936424a689f1927283994a50cc509993a3153111721a2529094d2ca5640c4a51065c44c9720c52944c9812021f4b09712ca5048b8908e51173150910e41c10645972434d3))))))))))
(br 97
(br 107
(br 100
(k 7 20 0x4890224e5693b28a47c29e93a1a16c5b84694206f15a4986916e4584589316e2cc9b0349024a43784d20223c5086b1172523993b0b624c9f13524a4550308f8ea1225088d0ca5a4244458fa2b4455811015151b11a1c448966206318530ba41c9583990727a8a8908fa51424d0d10312620c2852f24e41c3c87d0fc2849b0751648f88f11627c97)
(br 148
(br 190
(br 52
(k 8 26 0x6c981172404308652624982509a074869491ca0ca5b8459361c43a8450c646cc10b91361dc4b8da1164a85ca4212e364ab17e29c22ca11272b430446c609ca1e4438728c20c28683c83a9824d4988970b7084388ab142458952d40ea5aa5615622c664909432ce4ac3f857262184b512623c5c85280128422c728da1ca29e9a901302484ac8921cab28d90e53044ac3045686514a7292120416a528a1116664d292514f4ac479351725946088152422c21c418e52b21849515a2dc5c8459261fc478d918226a538e65d82965295d45c9588b8811954d4a49811722341e4a52ca5085c9562827287294926a58498830926594c08a12b452447ca48e64ec3787f2c223c5f95f4841d4728389262b43f93e1ca4ec4a9990da1850d14136422c4c49f11e57c9791b30a45427d2508d4349082508a194c105b92a5648691725e1e45f8830ea2944f8c12d4d3)
(br 58
(k 7 20 0xa12ca1b4d499514a454468364c116a9a8a49211dc3043892122c32a529a6142c08c08a510411634c32d272943991511a305170d927624c3b92f23e2946992a0a534d2b0d34341960e25a8232c61240ee388b65849593b1160f26c83647920469886926528610e6728b3a822d45b8872924c4458ee3645583f12623c5386d0c2304204ad1425d87288d0592d44a86d15a4c559)
(k 8 27 0x388609720b6458d903226c1e47f144338cb12623ca08a492a1c480810c209264b94a0b24c5150c10b91c4730c10a5364728ca10d3044d04112625c6d0a529c29c6c9350da134398c12844c4610790933041f84d14e28429424cc1282484509a61b4ad0490129811211fca88e27297618214a6c91f0d91243388f06a1343649705b1721046d0972cc2ecad14e2fe4982b4c11b24d4730bb1ca1482947932c14e529251b2508328d9454304938a1079364698e52540da6c87f23e664268932b26042e4499822c29891a1a6124294e50bb2b4770698988ee5688b0bb16c2e46d09a3645986092e1265390d11a32c610bb0c222c509564083c83f8971c45988f19622cb5)))
(br 185
(br 105
(k 8 22 0x1a45090727c5d98527a958610ee28a398c111a0ea56895a2a14141d4f14514a4c8a28a55944cca59932ee57ce29672d655ca2965524ac82ec8f92a27c2ec8b12e25629eae9792ce3991504faaea58ab92b22ac482786f20e07f254770aeb7813eb79591265354f23c27d652c2182584989512ce664c38bb2ba56cbb907266b584597e9a89095f34213c3196b17e1dc22d350a2564468958da5bc9797212f56459d6504353c5356d11613d52daf2ee2de53d073024545248fb2616e27aae82db264bc4994a14222c1f87719d1707732a302a295f11f4ecb59330e245c1328fa5e5642ae1ccb91329e8ad93b504b08b795f2d62de979574ac809ca14923e52c298312a25285b06919c9d85c9760f48a8730ee1b4308d909f3050d0a693d47c8a9312965049984fa5e26ab582dd6d2622e4ac9010b629460a9214a5584c91e13e40445a760ea0e24acbb284b5)
(br 93
(k 8 23 0x11f4849795f15c4a88f10216e4d56308b61c53a9e24213820ea7a42318408952b412a47d351cc294d913512a4bd2b0a705092aa798210222d4504a91648497a2a1165c88f92b2da574bf93d2be4bc47853b425aca2b4e03b8d22944da4216c0e6909422c69588f2d426c8089d8e24f42551f14e2b41f8930c212e2544982d0ca3025a9951a4558730ad23e6088f16711623cb9394069394b511e1ca3a83ab22204d1847a0e26a5fcc695d27a2e4d394d25e5acd785c8a5394b6a9e2ee4bd2b5245bc4d88f22a59ca488fa964cc5090725eb284ac2b82709e2542d9671021243194a2ce4d8b3b4622c478b72920fc6c84d87d3050d)
(br 90
(k 8 22 0x17229e3161ccaea924c4309151dc5986f1fcaf96b20e4bc9d88b8389ca4d48691f12a2e43946906926a6cc5c89548453d872620ea6084d4752852713108b1dc304a0a2e2628f83a91e2ae50ca4a420775250d12a1165988f94f4ec0ea39942a587289896e4bd4917e57c1e46f2ca16c7714b47c2dc37a760a2ac8124510b65282897212a136348c227638849c2893e6089883c94a1544187d1821c467156358a898723e484958b3342664b583a9820e2458a4a6609c0711d5571bc544a50752844a92e07312e2cc868ea254cb)
(br 108
(k 7 20 0x141504a52c22fc5c4aea6a0c2608a594223ec9855a2a4595f25e5bc47c558bf151434509331824b85743f9161165c92f0813042549713e4345f8458972ae2fc9793257cb30b8a6a664af91f11a9890713317e53cc08a0b0e6643396f0954bc7291f45c2ca57d1715627c6254f2764bc8f95758c172608713226049d8750ce1825983c94a26445c3c9952765acc39425048384a83a98d0a22e4b34c5271351174cd2b)
(k 8 24 0x22c1a46092624e8f85522c318a720495824cad4cc22c9b10d2543956716654424c2b48b0fa29c4d8ea1264c8ab14b0ea3b89589f0ca1dc2a9331362cc558950ea4b8ca84b9ca4cc9596709f24e4cd170e55942e50d0ad2544d822d1f12e148bf03a982454b314e264558772342662924a89f2cc3192121a4ac8b8690fa26cb199613e124409610750fe3b8a48d62ac25c24a1a12eb28a70620f26594a04193e9394f2ce24caf9071274cc4796f14e4bd3b08d3022e4498278d225c3e84b91522c2344b92a514a1)))))
(br 175
(br 181
(k 6 17 0x11f0d34aca794f394a293d22a5b4395856bcb387296629e34cc290725686897a662ae9382ed2b12e4cca294b16657447d0d24e50c8b1452924acc39332ae5b493b9229e49d6109994f4aca11271274cccb)
(k 8 27 0x494b928a5943bb8a809211061c43b8b92c24cc9d9572a2234408b314e72818b71481294288931662fcb8951262262458711726c84595a1451ca4088d0ce608558ad2ae434305272665444ba2a1842b43484c9b22e46d0670a6594388972023c88f8b925e38aa483f0a5364ab8670e55945686d11e1443084b88b2ca21c47957126408a71825d8598c887293e2948b2de54423452c49c9f3949592e1ca52c670d907f395631310d9294499a62ba4f46108b9b2544b09310d24ac69a2a0e52e412e6994a2ac538a59328688b95d24a4ec3787f2da4c4938a6a1a998294e52eda11a111f24e58ce508114a9989387922e4686132c34c2961d4b78ad12a1dc8b9a61bc36965714938610c288b12a36492b8a23ca88610da5d915166304a29420ee47c988938ab93b2c6064a889d87a3b96504b9163951f07f34ca51590d26583aa2a284394ac976184b5))
(br 165
(br 139
(k 7 17 0x532de4f4ad93514a478b71a6a78698ad4bc182408b319c3045b0a78fe34cc390127a3b8e528625e9986c9260b756ca191b14f3946986b0be2b64988f22c34c9797e1420ee3a89a8b72665bc728832b21842847712a3496a29e3022954937669cc994d0b550cad93d30e3951f)
(br 114
(k 8 21 0xb085b9022ac194b93641761e410d21524a509f2d43644d15a0e634cb38bb15713c6c8230a620c7705b916939b75243396b12e64cad94368c0ee6c8a70e615b3648f0d62ac1f99f09759d7705713e08b27cb70952d4568ab14e0ee5d8b612e0d930aa78ee5982023b819cb728a5dc4b9012b20ae8d96b524a1a9e20d651a31661b42b899266514bb8bb24c29e6c825d4f1362b45a93e1764cce184f1a658c770b35dd6f0ad17c2ee2dc598ad05629c1f85323660c69a9e16e938930be9d85a89292e12ea295911b304b193b24e106698bb2b69789e8a50532ec27d2723625c18520cb722cab8a7ab650c49db309724eb5856dc55151f)
(k 8 25 0xbfa4e484b393323634c558971766bcb084a8ee604eb96f34e0b722c99899ace6dc6989709f13625da328669c4855b0b76054f15118220d6503faae2843049f2cc1a46997e0a4a9e3f85b8d32fe1f44d52727c8d88d92a116a181e46993e1f893b2229e29493b4e14353c9389b67c2f822c9f2ae4784c97e6c82cc8b0b31b224c3647f2362ec4a96b2860b354440824cb33049d92111e2ce5d90136e9a8d353c29e484771a61acad9655742f99f0b32fc55aee077236234d592717634d494bc58c5a8952e256ca896f47c2e456c5991f2342cd5914f1f4b383b97632a534aca4e0a24a87513b0ee47c498b32ca52826c83292304598950712ecb508096a25c9d8672650d)))
(k 8 21 0x2d62aea78e515a254ca84356524a55c58cd90a495a7292624246c6f0e51b25ac990c11769d83b96a21a1b24aada29a93895a621caa28750ae4bc4c88d862124a893314e514e51a624e9d8a10d324c394b30973644bd2b037ade15c4a9511b24ac8685f20e13636425c951569784bc2724c49ca12ec266b783a9652d449a2e5284ac9504a9763044c9ca434304c386f1325a84791667c55d7f14949c49c498d927c34c20c6f1fc514b316525623cad94f35e8b8478d306f41c9895725e99822cd32fcb7)))))
(br 154
(br 82
(br 93
(k 7 20 0x53453480a1a8d90d2f64f46c92b2ac1dc6f2ca2d4a7850d1f2369d8408ce25e47ca7a421025242049b3944848d9072d219c5b8572c22e41650d1264583a86323e6547f03f902524458950ab4ec8389792b30e2f90d60c4bccb913286394b38271164f4c189da9e5354b0a10e255c9291b24222c5854f21a24d410a7a765343a92123e2e503)
(k 8 20 0x44c5c89b13e4aca590325c3fa0225c319310b610c33880a8a6c86c9161722484888b8b9364abac211e9d83386c893a0244c23d1723e4ece51695942769391628aa588f92527645c3a89140c49d3d0972e48116f0b92027285ca2e5f4248a893e2cc4596a22e2d420c8112a27c5148b12718c264971261c49e84f9611d41c4b908f534650752264c4a29632fe4ec508bf2ba15c5391f01dc8f22cd92ac1a4254409b24ec22ca11262e455d032961729282849523c4f4558752822c2a8a422065bcb534c52c6988fa0632c24527069584498a72ca8681fd270e552c1e85aa8213123c8b20e1162f8a5a5e1ca8f88f9a62965389eaba26211e5a99723e2b4538e540c40cbf1212c2394218a7292504838bf25e5144c52725d1b))
(br 58
(k 8 26 0x23c1a49110245c2acad34c9889885bcad16f2844091e29d610e2234498b32444c46f25e1942b45b23e608508ab364206489315440871a50316e26c468711b22ec23c810ad5645f8ce1315848191f0e21a47f0c122c23c5089b0ca1dc8f8bf11a22c6c8509764b82ac4b88b0fe6c93216f2644103b89b29e5f4b092524e2dc8f8bb364e508b8608d2508509261826c86f12e41c5f8831362ac5b8b30d32b44588115427c478978bb22a558fa0ee13c4c90317e26c838ad1562845b82445091e27cbe93d45c3184fb0e0ee5991f11627a3496a1822065a96f08f49458cbf25e122a490709396a4ed3109717e4f44c8a747c1a45d92a1362acd907d0de2de26c838ab22e4888125e2cca146d712024bc8f91513e4cc3e92717e2dc248bb12616a0babf9220fa2c8610912042451b1495044684c9992921f48a8911a46989514e5850d)
(br 64
(br 128
(k 4 7 0x171514ac9610fe4c430891)
(br 108
(k 7 26 0x535272cc5b86f0ee20c9991b1a622c4784d0aa26c3281697625c2cc6316121c1144f88b0aa55827c4b9430ce6841e9150e6e686123622c478bb05526c55841362575690211224a8939030c223c3f86312e26c4a9a9234aa88ba821224c8a1)
(k 8 27 0x594ac89f1564f492853cad0c615a4389121a20c47cab2ec09d95a29c2d2ec729561ccac87712645c910fe2063188313d27c439a61a64c4a292725e2ac9d82b53b1565d8cb23e2cd1b0ad1761c83f8b092647c3949f1562064787110626c2e8b322c2449089f1f42eca5a9a1612624896909e49c3691a05d08f29c9e9252e44f49f13614e23c2288d16626c498da2e64888da8a276988538fa2ca29e9e94523e0d65c8b319411e819450fe2cca48c626265814a9a6087283094d2e43b8b31492ac6589325c58445c49d332ba13e9094b4f4a0860a8a1f42e5316d42d24c44f9a65049901a49392f30a50c8f8611264943e94e27a5b8b32e44d94128a2a8559a90fe23c9505da7a508818608a594f2b440c6f1169d8b71661824f87f0c116f21aa59212c25f51707d2842ed69060a2e97853cc11222e48705d9425585d8c125d15)))
(k 8 27 0x9f22cd311e62c2d86d2de5c80da5c98212465a065041c8458438d927c2b4819410e23b96126618c730ce25434c610ad122504308d912a5347f0a59725044a86b20e868569360b93651b091116184ab07f2cc27c818bf0ee2cc5650d2362842688b49c2cc1fcc125c0728693111f34d0108f0b3304e50a7a625241728192222e1fc6115147c5bd3b0d216a4b8c588f24c4c54506132a1f4174545730ae02a4792228acc88b9272b2a59b12367285a85c8610e2a89275a42e455c8b848aa28195d07123c9e8aaa362364c4a8a961720392362696a1724b8b75bd710b51caa08399312ac5bc98a0228254448a1a2844bc869570e529655872a4e20c2cc9b14f11422c8f23e0ee6982292521a2cc9f14b14534cb71451fc4346d0b79562fc8fa3609f2ac9508b284d926446c2b49d87291b24a4ca062364a872a8a4844f84b95626c5990d182538bb))))
(br 82
(br 178
(k 8 24 0x8b88b17640459819ca7102b48a791625d41302102929990f22442cca11411fd1b1414ac4f56103fa2e46ca799130227a958972de40caca664ac8122e5e41fd490221ac4989f16640c9795916a1c41c9912e449446d035444ac99a9a25ea282cd2544c25640cac9491225cc3a94d2be2ad3d22e1c4a890147c1725a4850b4a2e524e504a2664b848a4a23e0e55049da5681872872a768d88f94d2e644cb49451074ac47c3913b25646c99a9e2e4bb0850a49ca57c5b8d35a42158b3426652f11669423e4bca787f22e25c914050d04128622c2ae42a761fc504bb1ca4bc4b9071574ac4889292b5442cd5d28a24a89961266534d9)
(br 160
(k 8 20 0x654751212844584ed212ba60c4f4812be12a5590d2ec1295128a0962ec1547711a1ac6447f2864c4128e2236435011492642ca3629ea287f286234ca95d0c65fcaf91325e1024f8ab2c26c88196608f46c459332c2434ca895242405170313622b8b728e4bc4ba421bc4f89e91e2424bc959752ba534ab88f1c44f49593326421a38aa22369388da021166c88193b24e4848088b1b28b89784851b22e1ac4f88f11b4bd3d10d4ac808d908f49c81157031404b4ac21b225ea7a8a7285f9363890a25c4ca1a0e23f88b0715449e94310d32cab81650d2be4bcbb05a286264ab10d206c887290d07234c21a38a0627c4593127a5248f0ca06946ca48492fa4355d08f284b5)
(k 8 32 0x2964ecd895d3220ea4044cae644d0d14232c23d5710d27681886a9645c52cb9a5e25eac830248951435610b96344054924ea680eaa6951434509895e4a18390970b91962648f93b1664accd9871422ed272ba40ca5a7a2a20d32449984923e54559159624958a1514101514910f22645a87516645c478b919460451551494434a69215a41914bd0d072a1a9385252f2c2604458d32064ed590b4a5e2dc659071168f8850b52846252b0f22e432839286494a2afa13e206584b928a98822c2029092e284ae8cb0e54f54d0750e42ec570868ea0e44293d34c3946b1015149892514e1168b8b32ac24a45c8094d5648f92b1495144c4a6972284d909da7a1fcab949142574818868ab1031d44895d1725d945027ab094549ce51a6125590d30e44857d1b22c62ec1c89721a928a2a624091b)))
(br 144
(k 5 15 0xa38850aa4943b8611265345b8c6afa18293835075254255a1042a7a7290d)
(br 92
(k 6 31 0x8684ecb398b24a22c26965296ac9690e52e27294529622cd69272265341c94923e5955920449d093220e52d292aa224a9885a8e54ac534425515bc3950d2362849914d1a4308c11b22ec8a97d)
(br 80
(k 6 25 0x15625412f3644951b20446c8193d32a3a86c91e1a4514d30d31554251704090aa49432aa23c569130ee15d0912a4044599528a0e6928bb0c2558204851164684248f2d4594c150436915)
(br 162
(k 6 24 0x4b89129a34c4950956495931125202a0898b2a0e534c7d0b3254504852366c84acd95444046114e1b213d0327a4c8bb1822763648490129a5249e91523eb297d)
(k 8 26 0x13e8684108d8848ea9e9072fa5bc9899509e95545c988bb2345d9432de2fc84a364bc204e5081917204c0959594ad0811ca559130848409565694f17e95846a4a25e11a194d49953025a4a8a5649c728590c123c9293e10211a34a1a45c939572262b42a84f32a39492840a364ec1bc670ba4bcc111659a82136282469153641845388d0ea3e8468e21e424c4ac7291b25e16c4995922623692846a1a29a4f8599b24548123e4b849d0d25e488b504054145c3096a12cb58812a29987929a44c9591f08090929a20495ade47c5988549c2ac4092b0f2159174959470fe729512442562b2929072aca791f0aca4e2d50d0fe2828185a92b23e5f92e0d249c408ac92245840c55a4a45c9592f23e6984b8728e69e8d892f0771741c8b31b240c929810fa4ec53c8146c538a4840a8240c8f95a0d924e4bc5395f2ce6d48989f1a651c95a8256455a62103434ac8d324c99)))))))))
(br 117
(br 131
(br 134
(k 8 23 0x5954914e4f89722a286c08570c22c4284bb1435c4574932b6244a2a82534a199f11617ca898727e25ca789f8974a4bf8b717e998ac94951c24d6911726a2ec4f8cd2d2564a8945286aa82949aaca6045894f2be8d8525632e2554499472e64cc295414842c42ed2926a9384d44d51b24e234afaaa504408a50af93f22a5648f58c46ca793351c504b709aa2a4f89a97627e0e4db9710ee24cbf94f0de1422945fc691321c4254c124e1829f93e2e62e23796e1769aa529d8284cd1735343a8610e6214608529765d45885da6a2a24b827d3b57c4fd6f23626a2a29da8a0b5285491472a2b48545730934d49108532a5752114929a484a28b149d1f)
(br 139
(k 8 19 0xb92ba584a48a494711f5cd6f2ca17711647a662deb188f96f1625088fa7e2e64d4cd12123e428ae96327e53cac9411215257d1352428d8998a52fa46cac899162594b991f6045549e98f12a5fc47d4f11f27c5346497258c4d51b08327a9f89ea92306afaae23627ab094928247c97a761355cc5cd4f27657c97a2a4b8ab0f234c668c132a5949a8a531a12e3b8952fe142438b514e2dc2ba294b50ae106398851265645c8399822ac47ccd0cd2ba4fca707525c304c927d29)
(br 138
(k 5 16 0x27d4914226a61d2727a26a4991b0774cc4d48b14f594978bea76122ac86695715a2849513225258955)
(br 144
(k 8 27 0x5349996330e4a8912de2b4b98b18bb12e28c9f18b51d1f0bb2e447cc917324c4fc5caea29a2e64fd1f28e23e5589796761c7716346c4cca1ac22529e85689f14a23e8091617108b544bb94747cb09632da4cc9fb3a0c12fa9a8932c65b4a789aade5848d99d5a44cc22d2927a324b49716044a4c504993f13e53ca19a10ab404c19272c29ab1e05da7a948950a15844f59527e5a48513555427c49a820932a252975192214295631291923a8ad17d5045d5472d255549)
(k 8 29 0x588a50b52b4668912c22ec096b9aa2468ad2d659c4c8a51dc528cd15a24c66d3b55cbd9752a22449f11f2a2648949721722a213e9d98b2ee534b5a525e4c79672b6d48bf15751c59d1f20447ca530e3345d9510ba19a4c860a8e23eb78612c20d2588a797311e458a397ea285849f0ea184478c115a2c44888fade5345f8b91929384f879182978544ae96129229c9f172514b18c50c22c4b79474fc11694a661821d4bc8bb2de324308b12c2b48a4a3626a4ec55a7a11b16224d35554af89aa8210222c978431820d42949509a5a4aa8911722ac3a94217133485)))))
(br 95
(br 129
(k 7 21 0x3583350d04591e4c4b506551462a4e18a4b88691a12428a4352727a5c4b11315dc4b95d2d2484af94b434a293d13e2d658987058a6a93a3e04c8872422c5670ce2348f4bc264c90bb82e8fe2947712e0feaf85696227cb9091962324869155843248095b2be1724b8b313e61cb090d2aa5049986715c534434a6a4e27e0c51f09f514b08870f2538b18598ce2c459c231165cc2b97f13e29cab)
(k 8 21 0x12711e52ca196714b1d45598f2ca14a28e5c454493a0250d1f1494a4b0a1a0915c48694747c8d96a2b43f8544990e2668c50a3a3e2e48d90928a4f49494a5853f0992624282956514927d4108f21a14e1fcb9302504628da14a27c4583f92e4549387515a504308cd23449c2ac948ea9785583aa1a23e9488699a454429412e224e459551712b462a4223e27c5c94323615c4b8b728a59497897a8e6489f83b8a513f32449d01145314b089786f16a21cb293546c2824295620294846c772123143f0b51325689f96ea487113f234b30911474d4b1))
(br 139
(br 143
(k 8 20 0x14a4d4b489e9ca58cbf852a123169f94b1355f42b52108f0e618cb18a629ad386cc575353425f4bf96327e728a12929493b1290589725f43a8a1156b8a5e29e29eb994b2fa154c39470f22ac2399208f53cc2ade0a794ea5a1a15a4a48704b94a2e4192508d64d425c910978ee9084998230a8684f48f5cca38478b788e15c9fa9e30a5cc7f08f29c4249a95a0ca394b787732258c489472fa4bc9f96926a2e6b89851352b42e50955c1dc9e9571592b4a38c92ac9f)
(br 89
(k 7 19 0x3f9672446083b9322c49488d1264783a93d17c554a4a5e25e4382453d24abf8a516e2524f4254cd1725844288d12929459d8721a27a9f8aaa124f85548f2364bc2f88714a2dc5308512603ea78ca093244245031422aa97848a7e5fc5b86556c18a46c21455162284c39350911fc1fd7525c14946c47a9e1e425c4724c4bd032761561ac97866a9e4f93f0852064ec8b09313e6099213e304488b1236424ad)
(k 8 29 0x126b98731925849f03a8349825848a93f27c5bc9168c52c2f0ae2144583b2b614c32497075122aa87f0b52e4308a597512e57cb090d0ae184819ca29240c4989514a214c5048a7a588b095a17f4a4a7902314b487f0c240cb09413948a88d1562ca8d9091292c25249f91b48441852922172585631630b9394a3a1a27aaa85254f2644a4b114f2424f53b072a8229e868c11472044895531e5644a4b914f23cc28a0a96102418a08830c53942087f24263c4893b5cc394ab49446c525272b49984f8a597d1625c84fa1a20ca3955129484b49410d32b455ca7ac2296c98409561569f91b4d442417216e99afe9e98f29a4841dc9e92719a25c3f9550b69a85c98d2aa58ca39a718a264c593b0b650493a9e16523cac97d57c5fc49d4f4344d51b050a7a40cb159ca7)))
(br 143
(br 79
(br 85
(k 6 16 0x5680c469b163b8b385e27a1d8469032522389aae615a1822b5572fe538b988514222c468ad23c2850d07d3245b1062d41d84f0ae4044b82f19223c2188b12243499083292304af8c915715c4c89112e23c65)
(br 183
(k 7 24 0xd653cbf847a6a5155710616c5c8ee0dc53c4732661414a3b9265ac395430562929783941f9272e63b85f25c1ac2e52f0bec38a79271fc0ee55c978ea5fd670918ee25cc28c11922e42b8932865189198521c5d44b8a50974a41593b2be11e9394318221c849760cd24e1d4b3a6a424ad)
(k 8 22 0x13518223c292ab89712649cd394b0635f49d97213280825cb92ec23ca7090992af8870910772654d05355115a60d3511e4fcd398124a2fa2895f1012b25750917d4844894a1712e4c6909173404a595f34e27aa683291a101192a2afa1015145093f29462d212043a852cb18ee48c5383046b4f429d4305e03f1dc830a34842e4571769a88094e204c093b2620ee2d57113550c55c2b14211e908c385e5fd7312724220ccb95d57c49c4295f30258cae8938a5394a8860a423244f49317d65c3fb0a08b17c28c1c52f2963b92e16a4f4ac90e948a89630be4a44986b0afa4e72835a8e086438830418ca4587292e1ca21d4307734c0ca9498229d0d)))
(k 8 24 0x2ca534ab9270da2ac21aa689fa9e5cc908ee23698840a4a28a0a67282ad8b3325141d4f42c4ad17113f206588a8972172a787292212a2ad310755242e53d03b9569089e8e546c2b4be9bd30e644489430ba53c2aca5332304909234042a2a78b118286a6a18a1465884fcafa1a4893d2620ee5c853ca8a1a4c4b9afa29e608a295a425591451572c661cac9656dc0b93b5cc5095134e5fc3951b21a5ac98872a7e28c770814f4434299572c6a584d47748cafa520774a41dc404908c55f457d3d1655a48492514f4d4332b3ae627e569ca162c789aa065641cc8195648c41))
(k 8 26 0x1fc32a2aea691e5845c94503a8909424cc5993f23d2908f314588348fe0d24c83353c4386688b2b69d86b0b627a3048112a2e45298d07e63cad890a02b09150b911e9a8751322824f54527e2064fd310bf95b26a304988772cd291454948d8c797f434a487713e2dc5196b19a30417a521730bd8332a1410bd5f0bb129404a11620ee0ed4d080a522e48d8e54f41d4394428bb24261c608c08d2435291222c468d4d0852643f93f14c46c9aaaa1554d45c94540c57d5b15f2b54f29c52c11e728b926259c90834d2917f2cc34cb92d2a48a48a162c2cd3b53c2d8479451723b93f2de1ad2f0a7a92484439570ada9a55c9194110e14d032764fc57c9dae6a3943)))))
(br 129
(br 95
(br 139
(k 6 19 0x1224cca59b534e294b92fa1d48d8aaa8223e5685aa4214b2449094d0ea32c999255dc4f48f99a14ab688d8972424d50111b49c4bc8f9921b24f561)
(br 147
(k 7 24 0xaf89f0ceb1a465a8692d28685a9464acc093d242214a097d15a1462d4a095f46c1224048d94115a1c4958ee2cc318690f2528a711b3144344912b2aa2345697d2be5c862ac2075434b4931282484a684933429a328b909221c478d9236a28328b094f28a22c66a6a18c389a130207c4343b092236a092510a25c908b918a6485693d2d2504458972025842d51b28a2e4b1)
(br 143
(k 8 19 0x5c89f9772d4d39670cd51412eb894b2565193232c3348d024551434659012c426a5890119a10e569650ae28d1b0494869463b8751964bc5889f236648244b10ae32c808a309927c9093d26233462a9a0cabb92b2ce69cb59870760feb1886a5e242668518ae2ce8d8ee34c4f94a16a4c8ee2c4b495124215c3686328a2346c8a31314044b93523c0c959c7707727ebb91b19623c5889113e558648c514a1a6b1864a362b2588ad29a1723190111b2aca7)
(k 8 21 0xce2ccc38d308f11534c248670ea0da3650d0912acb10b34042649f16746c5383f95a14d3647914112227c568a721446c4798a1a74ac3288f13e52824818c5988530e3392313e21c2cd1b2ac1d4264a52428687909f0ee3299a0b191e25ca68931dc439871662b44f8790974d4bb8b91a65aa82294a894925e5c45693d1414c45c9972b22822eea8997091514b88ad27a9189f0cd1462e4a709f28a29a86a6a0ba1328a93561c14a2790d23c11a69cb38b14c414e2ad352a25249114a57c9190d12353cb2a3611b2c4b2931292554ac9415b53f09126a14e9189fa2a1c4588a7a421e4a883ca022141fd251160ae4b8b912b524c9))))
(br 139
(br 83
(k 8 25 0x1ca47c5696d27e27a2c69a89e89e9caac89aa7e5c84f535574809150a79a6908a3b6a17299872b4e2fa23c72a7610108d5f5352664fc5a46989727e4cd49192b082b46993335e67ca48cb2c2558b098227c2054f27ea08608479012fa5545696318a325612925349f88513e66d2713f27a4ecb8941202304cd0b927a3045651f52c1ca2b541202498c91722454f16659c9d88f14a684659472ee0b14ed6d14116632cb195b22ab28a099a28293858834d4f4f52f27e4d51b)
(k 8 22 0x7f2ac478b91caac96d126294a389f96109e962234499ca294be94d28219c3a9471613165045a8a552480a9e1552aec58598e55846299607290124a55459a9e24d4126a8d82aeac94b2425ca3e1592cc3049b1564ccb68a50fe4fc3b8b923e648a78b95249e98b4d46693f25e9e93f1494d42e54f0a618aa685c936182534b32faac8a694a28e58cbfa2a172c080b553c59ade9aa025b423ca78b9484334c90ac8ce09ea794727ea082de9a9212fe47cab1926582e464ae616c65a4e26a3646288b2c626c558c914f2e4728d35849f0b92024f4bd97f31616d3b))
(br 176
(k 6 16 0x24280b0651c9994d23658cb58435351022c52318aa78c1a7a1822b4629451722046493e0c12c464933133169534c19af0fe3348d8b909b2ed355fc9d93f)
(br 89
(k 4 12 0x30e4c59535e514a6a9e4f45c8990995cc9d923)
(br 160
(k 4 6 0x3350160c9e8e5236a7b2a5246094d)
(br 141
(k 5 14 0x316b89652fa26ac288fab665c648ad9361355a43b99632a2c63257134e52c90a9e15a5589aaaa4ec4f523)
(br 143
(br 83
(k 8 28 0xc1594a394924249c9f93110e0771765590d4d43946096225e2ee2acb1b16a28b588d1624d54d30628aad8ac977514a381f29a2b2559cf58cc08acaba156c29a73365d4ad9510b1a6a2ecb68570ea3240ee55ab25346448134e27a39897a9e1591cc5355c326285454042aeb194f28e909270c98a698840afe5ad730aca8a1693944955710e1d453172304809911461f44991e0814d46495a18b2e4a28952ae28a172698ee28aa78ad14d19a4989f946262d38c10c28ee8683b92f11e55c7d14f4052310d1594949f93152c0ee9a9312a249c1dc53545614e38b8b6214d5159b2ca21aac88509121c3a85d8812ac53d3f10d3242e6a68bb0ea52c9f9832ae21c8f0b10d23244095a162594908c91514d4931511a620834c66a6a5941f8f215629eac9212e57d)
(k 8 23 0x2926c956324a595f2e60ae289250a61561f86306e18a204972620faa685586b2b253c4b8a11d41d48f06f0d69385ca7a26a6144acb9065334434c92e64f421cad2342e42e4c58d919a405572561572ad450b953c3649716949c5693214255c9e88693d51c5696b03a8ae05cc385f14c61cab92e18a9783185b2e4a512f1ca5bc1894516349c9f8872e2098886ac93216a4fcb88ad34e234a68a14f44c4ab0a6aae2b4d30c548449c7907f1b2334699011262d45d8a50ea17634c519561a651c938a315686a6a15924a5c92128a284494c52022acc91dc12e9595930a3645087f0a63142054512b32423c438c153ccb))
(k 6 15 0x4f4b121a404988394caa9e9a8a79012aa59d450eaa79352b6604908c115a25ea49922b62b4b19472625553f0ad26a9d853d0d2b6a68b993e29e56d7f04d50153c3c8ad27e5cc9e9312ce29ea2a4629a514cb))))))))
(br 101
(br 139
(br 75
(k 8 26 0x1822fa1429491f22a494d90509b23349113f5a4418a705394aa389a93f44c252aba561b2848408cd04fac25293d2529386109485599a4098a2528d828e2c2959b223c808cd27a40929125252484c521a2028d8610c125253a822ae4cc8f847a024a44292522a14a2526693e14a8689a8a546c4189e92717e47c8691b202314af8ab94a488a4941424282334b787324a47c812524352b14125223c4a4c1136508ea26a2ac4f8c521aaa8ac8810c247cc091515613c2c90d0d227c2e8531361f4c908f57ca797d30e504b495d21248417d431262b253d3f2942443f12927c104b495d0e6424908930c24fcb71574ac92852a1a13f4d4b79252564843096d23627cab141161244c509092b2949512507514eac92124e15c208691064ac4a98229e8f84fca523e4243289521a305133944a40ac1dc9107246c348932121242c855929304999152923a848966126308a118a254b5)
(k 7 27 0x1b256d5f30e2cc5ecd9276b09330e63341f8219330e62c50d19c9f89513607a29c5b15f21c334b70244508d213c6733a2146095b13621c47895162b788349c558282849ca49c668af8a510251d4f08e8d8af8be0e65a91f0770a529cbf))
(br 143
(k 8 28 0x5b84a8959023153f0da284970c613c5185f824425ca54fcb189307f364628a15f4478c127c0c25b94748c2fc95a4e23c849432a265c3a9772ce3242b94625c7294f1422d458abe09f2d257d2710ec38518a497e53849d4f30a13e4baae0a549c9f8b70c69e85f93d2560c125cab89d8e549c3f8a715f2849f0a12dc25658cab9711423044393e29c950952c54504395714e5bc9f21216912e4c4be90927c868834fc318bf2ac2dc3345a8631222c45189511e146b1afa4f4558651cc4845f8831262146c8cd18a2943952916a2ac3295f1622551b)
(k 8 33 0xc94343a87f048a1a668b51621628a84f9561626c91b0c6729020c69087d0d231423ca529c4696f0479ca4a8830970fc3b8a10b60948ea608c510616c9f16211e12e949b209523c8503a9825344a8510c62142b8b11b23f84ba562520feaf8851423650d0a121c27e20c4d90d2b24088693f4a4cd03f9ca5a88683a922234a08791921226c97e08723ca2800ca716a2950d08115ca0801962254959460fe294728a78a79ca4b86d2ea254648b99222c423cb50b763c63ca30a52fc2dd870971732923645897e246c792943429a53c809450c6b084fa5221cc390d30416ea699d22653cc78a314e5d53f4d44345a8a696e364728c912928c608ca12e2945a82b98f16e21c1dd0d29c238479060fc730c103aabe15ca38b325c4883f32a364508cd16a28c5883aa1a144318950e52aa20c408b331e4fc2ba6a28257c5190e69d1b17311e3344d92b1b22d4418a34ed27)))
(br 131
(br 134
(k 7 18 0x54499965122aa8a52424a45654929491204458b11b247ca487710e122a7841a2a1165fac633416248a8a23e162a29172525a48a848a669a82e68f858a66a794514e554b483ba4625eb5891ac614ea08284750ae564558949721748f10e14f4cd1b2ec2c69791f2a24848a98b1b22fc5b89719a53ca284a4d92c49aa7e1632c44d5652be3642c58110a12e5292111a1165f8751414a52b)
(br 139
(k 7 18 0x1732aa57cbe92f5649091309753cb1855535256b082fa2a1162b43f0aa92b2c64bc908419722145f21c4042c49a9151b22148116e0fc8f92a14f4d4aa95f0b948495841a5e47c4f19316f15753d3547d0119a4545f53f14958c25d3d2660932b44aa5e07e458b094f30225d4114928222cbd92f27e43843a569486684cac65f8af94128e2444193317e4d51b)
(k 8 29 0x1cf30ea299f254ab93328e594b094111f25e174b28a31324b85b941052a524a8972aa5a53f13f62c5c85cabe23e55847d2929a5a4aa95726651d7714160422d131870ada025c545047a9ea8a3e2025596b2c2504b48e5823d6f0774a4b59416dcbd98f55c17355c3597b1062952931e505330a552447d1b2aa236a397f1294fc47cb49474bc48cac90e28a53c5cd494542928f9690de2644384b14695847a264a84baca9a84fc9726a5053d06691a142126ab99522a9484696144c53d730c563c31e998b1a7e504a392b15644ca50a79712821b4ce95127e4ac66a52978a797d19a2acc08973261dcab94725662c9e93f2d246d1f0116b9a5211e8f8912f663c9f947282a782ec812e49797d2362ad35484246202245452fa5852b1352c4a085d11a1d46696d2b223cbf)))
(br 139
(br 141
(k 6 14 0xb38285412765954713f14abe897b6652cd194ea783953d2921c52945257d17e2ac5095a494d0a5220c84935)
(br 95
(k 6 18 0x8a9931dc9f8712e44b8a512227c428cd0b74344357701fa56bf8b889fa1a4848a8b910a252a5a9e11f10a2d452836922868ad0b12e490a5e14a2b909)
(br 83
(k 8 22 0x2521654d41023155714b0fe808aba92455295245b8632d224c5091511517cb90911ca92852492a82574aa9752d22529091569d4f06964c55cab2be51c9986554f1624d4a69a30d620c5c53d1221ca454b912a5552f058d67266454af92562c5c83f25e1ac419735fc292a78ab27a5cc99a76115524a5a7e2925949d94b26a4fcc997f266868a38b992f2e4d397d32627eb193b1812dc2954b0b92c462c9e8a62c63022ae53d632e26dc4bae666c58d5f16364ca485ba7e15a5c472afa2b22b853d5729680a5231627a62ca7aae3044a90113e69c9d92f0a65f56918b17d2b4425735fc4fc4fc774351f)
(br 91
(k 8 20 0x2e49086b0ca494978d914f09f14120c2787f204b985c8d6102978970b944d2b0d94fc25e9594f2924549fa1a2d2434b795d20258c58d3514749490a3e2c20e54351f52c1fc2265ca6a22cac83f850a56528528ca13e25c8a9821424547719a14a5a8184692544ac5c95abea9eb1a962b43092112b39453cc59252caca8b8ab215a58895b022cab696127a2dea081d92b2b2584d78b127a5056714161c256b19412c2434b693527a53c90897292b988f99a2e653ca0a024cd29)
(k 8 21 0xb2a12ab92113f244a397269ca088f95744c608299561494ad61058a1a13555d611323386089588f92f2ad3509daae19ca50ab16a29429a8253c27e5854121a47c9aa2628218a899324f81dd1f04b85251f17d4f2ee292acafa57c9993d13d5b4a5805f58c9f0fe5dc95a3e2c4a7a5e396a085249f19d290d944cb18a6424ac8852ce26aab91514b4941d4b09150e63653b0ad2c2a0894a922261dcb907724c44d7f27a22d9302f850956898850ee2d44c9291264386b)))))
(br 143
(br 91
(br 134
(k 6 18 0x4ed4b604a8ae65dd6f12b0dc3f853d4b4fc4bd231295b49a858a8a2fa29aa592e11ab49130b156420c5752b0825289d93f2a252ccd0a595d4a452c9d895a4664c4596233429ca50a55a412cc114b484bb)
(br 74
(k 7 19 0x508cd2563483491a2de9884b0de27c498308e5204ac84187a1ca3a81a8e514648c2194a0c2334990bea8a5643a8a51952914909f91eae85292e11e9188096251c10658c3a8934a41d48f2ec6683787f11e48ca49210ea4085dad29a909)
(br 114
(k 8 29 0x53c58a6a4c9473065c8552da60429e9aa765f45a8690f226a529252960b9a6a51c9793f2462ecae97d15a4ecb1296b89850fa594535090a6a122d45686114446875292193264a38510fa1d44694916a48cb493b404908128a313e25c5741d8b15145bca50ad1442c4610991452c446aa21062b5210b1102498ab89317353c9194d0ea28c4b89f4041543496a1621d4498612421b4c08b51766944594b29e15acf99327e28c92a762ae4d49e94927e5c4264b114a0e6a587914628a4b9212e42ec5150129d29)
(k 8 22 0x9e828d2f2ee4f5570ee2ba1ea562bab1a520a29f96903ba565fcb894727e404535692124082a8c217d14a4f97613e05d27c830be1ac4a4a70991f427c750ad142368948aea564248109f5a413ebea7e116468e614a4c428901302204b48bb23c25cb909aa5213e9d93f28e2facd969022d9558ca397529492a4208d4d49e8aba52404a3ab20ee2e49f98112e5884a45a8a50ea2644793d2c62ec4a4171462fc9f172484a3a920b292f58c4c89095a5c4989570da9497516251ca292552c2ae4fc98a5612b544ab93f17e4f5350bb23cbc83ea4a302309092962e523))))
(br 88
(k 6 21 0x6325e5cc5693b0c25a4918733020e6434d397f172c7872ace0e62094b24a2e25f8a79674f4a708d8a31722b4558ba8e61f41cc5d27e48c46ca2a1a15aac88d97e5383aa7a2ec7714f4c44592b)
(br 83
(k 8 26 0x24c4f8ad20263ca385d2a2244469ca48c97909262252909250da1748132a23cbf9690c228c4b8911293045c85c8c98ad264e511a1d44a4cd0912025581da369a8558c11ca128498508ab28a545851471514a4c08e52624843f93e52826aa291b1dc1dce51f455cb99bb2024c4a494b2fa28a4792f5642524d44289f53c929451721f4499a72ce564608e514a868868b92fc2429480f4568e663c3a9871735a424975122294a4a6a26a5149794927e53c27d291352b449834ab2be89a8970761f4a6875146264498851012846082998a424810e1a024c51b129129514e511b43495)
(k 8 30 0x16a8689a823cad30252c7296d4a414c5d8508cd1352d5290b54ac0494a4a8aae1e42d8992b41322197e1674acac92332e4c49d95f27e61ca587f37655824c47a52d382648f5fc2044a49903e90a5590128c4d43f1dc252958e5294978564a6a8a2ba9a8bb1821d5471010b3ac64eca7a52314978a54841426c8cd2340da478cd4346557d1ca4049096d262102294952b2948730fa4fc4bd6905f434294a30a560c68d4b1975cc2046552920c488ac9820951dcab0a544c3045291a25e5c4bf05d26a4c8534a511a296524990eaa392e4f84c90d14a51d77))))
(k 8 21 0x9da1a25217650894926226868588434832ec1d8cd0c21bc438934ec24cb94ac1b499a9e09e94849aae26aa293353cbf8610fe142b38831214ec5c93f23c2d84a47286153c409670824c4588b927e194959b230a4c42827288d0c24c53b2aa28a8689da7e142a8957197524bf88697251c84ade2ca2e45bd490e6434c99151b252c478d604a49912e4585711e2953f1510948a527a455654fc5b825648d3f1224c9b24049f04c8ad2b2674c78a54fcb912f25222cb104892f3653508b48413e2dc6d24c24c6c94551c4fd1b2fc1490534345c93d4bc2aa3995728ecb8568bf20cb996e18c3598b2fe3944d4868b927a394cb97f2361ac4189112e4987710a5381ca17358c989594a4868a382791ea78bf2dc3945b12917e51c4a9b212a898948a0a1a25cab88f226b78ab236978850c622d5b))))))))
(br 100
(br 117
(br 107
(br 129
(k 7 22 0x5984c8933726046507f53ca3aa25cc49cbf3025c9530992742fd012c228e9085ca76242af88098d13a5948109d16650850d3328255ca289915147c9b95a12e53c4ed371122fc4e95f454204c10af8c25845ac9a8674544481f93a54c8fa2e0b32048b93606b27c2cc9b1262b44289d0b322c1d45c86725c73)
(br 139
(k 8 26 0xd227c4785b14246d7b13e1bc2994f2a644c5ecd389f2ac458a491e302448be89f2e4484650a124213ea4aaa0e62844f92730a5648d9372522e423d155cc4542f87f22627cad274b08508b92942ad1f027912274a485593e1cc8a86b0fe1f4498b921422a4e8ab14a2b42747f05e21452c8f09e27c319360731d44683f2ba154928992c2214368771151ac508a50fe15649922116116a49870aa46cb789b25e47d3506f0b905d4dc949352365d4928731fc1bc852761ac4f92f2cc0ee559290da14a3a89d91653c3f88906706d4ecb717326c2eaa796f0e64bc4f9662d23c89da366689d82a95a5249489d13b4943298114247cc1)
(br 76
(k 5 13 0xca22c9315a2fc4f84888b1dc5048d8651ee429662243f845a3e23e6689d)
(br 144
(k 8 19 0x971011fd734cc4cd4907927c25c40a822922fc3f89d8ee3352522a1bc2a89f2044899517e2945c95510a4e8928ab0c61b43f89296e2b45f88a2e61bcc109d282292378c10fe13b1bc9f2be13ea78378a22763184e94a266368751a42fa5a460a4a8f89286f0a78ea2667b92f2762444bd252cc4f8b7182294a10750812444b91f1352e45f95f10a294608fa34253c508aeabe2bab48a1a663124f4851511d432a46ca550413c93aea2528a89487b8974cc429432ba46c8fa920a13dc9aaaa23e2144d4f713a404289130ea4557d13309d47caa97d4948b)
(k 7 27 0x3693b0ee11ab2a521cca194522646c9384d12e29e5c8514930379265c93b54c9783793e30a404a52cc8f87d0b92fc294ab13d22a5688a8cd12e1fc890612a222c7b89f2842b45c48d92927615c2b4ab13e4d44989a9824941749289308a2ac4f9352e4b30a790a5287d5240ee1565095d099a5e4989f2ccaf84faa647c3785998213e5f87d2444bc2853728a2e44790106346c0be3090215c4487d226b389d)))))
(br 95
(br 129
(k 8 25 0x5dd4f2d258cae9872964ccaa95b12f26aa894f322524770c619cbe89f494c08c116224e80853c52d254bcad9494845a54311f0b95c49717d57c2745c525175524a293329650cada822d229e80955286524bea7e121135515272ba15cca8772e22ac4d5235845f45dc574acace9286f4542024e8b92fe59c264532be484b893322a15c55aa6067123654569434d42145195649c4d4b9091182978328da274c08b12c26e41234d4ae92f3724ca024cc4d44954f2da604d095d2aa6e499a2a2baaf8dca921252f2674be95925e5bcb492728a714db8aea029a8c5296684a489d3022c4a195f47d37)
(k 7 22 0x94a7e2369b8978c23148a96525e294488752149b97113208529e94842a824845596614f4845b0b346d492461291724594725e5f422c62a7e4dc91a3e05ca92909651a452447c9f1f425e2ac5c86913a58c6091b28651c4fa9213e8fa4a25210641c5694712e5c42447d1071ac4a45c95315649c991ee1065893e46c9b92304ca52494b30a5505351410b309126a55971172a486913f16c449232be1b533))
(br 91
(br 73
(k 8 21 0x29e394514505371413dca489baa63941b8928a78a660830a26194479661f41f49f11351c53c9091326c0fa4cc629351712045c92f4844852922a8384d8810e541c1ac7314f54cc98a7a5e1ca9985bd0730e3b8ba9254dc4955d0e52921d4369374d414c3093b4545cc3f98125c2749293530e25c9f04092e2e4b307b8fe1369789f3342ac9a8a9a9e4bc9993744d170cd03a93a3344d8650c21e48109739447851246404519321663f8c515a1d4448b11021f41798712e3940ee27a2e27c2d92353c4e8ab0e61ac8b)
(br 80
(k 7 19 0x7525ca288113a1fd071661449d88d26e7284ba4a252574b09410484e520459a7a224aa92545c20444a7e12f274838fa2824f4a489b0a22ac40840ada5149491523c4dd2309b8e654c559630e548c9f8610f61f448c9b1dc5944951744c3949f08387725e49c4d89ba76729652524548997624e4944e8ab28e41c395210b34547b88924644cb29460972cc99)
(k 8 21 0x2faa48b093b49c7b92f20e24a9d8771cc23d4b0730cc1dc7f07310c9793f1354cc94a2e13353c394a89011dc9795b2a6ab84953358c0824c85f10223c3f8ab15a494979660772922cd17322132a8a2a16649c2f87b28e2243f98120e518a7a462a645d1309d8a322e8392511255c9796308e2cc458a5a2625c918459364f845c9287d15b0ea2993a3042de4fa762b6b184a50710c1749709b0cc5189d96620e9792322690822c264a327e1f44d88911e2ec4e94720e3b95b13744c2c25cd4913e1e4468812ae25c608f72b626ce508b48d65)))
(br 93
(k 7 24 0x9a92910641ca397d2aa54d4107b94293923049a828993525e20ea193b4840ea7293620e44d871211eeb5848cf725e4ec1dd292269b81f5211fc149484e54cc2924096724e54c48937146294588909361b48aaba04ba52839272a628c1f51328a48c4d93d22a4f925206037a921b4af8ab8432420eec589724e3e8afa261568393e242298908c220c9ba3e0ae23cb3)
(br 147
(k 6 18 0x18cf70a32521020964292e0ae4f8554c51bc608fe204518270664bc3788b096508a55241dca993329657cdb97f18210a3aaae2929a88aa2612e818284972ae40cbf8c14948093b)
(br 85
(br 129
(k 5 16 0xa58ca1149a8518fe2c44293e8f95528259cb091520226c99937)
(br 89
(k 7 25 0x11b25e29252c6108b23c2455713357d7f26a26a39448a6e14cb789916f25c2652f3dc13725c458a50e624d17132ad82447f2aa56c388851334bc3f0852429f82ea4a17c3788b93e4044bd1309e87719a3045691510244c4f83f881226458533dc80925284a193b)
(k 8 23 0x45c6084d48ba0e22e3e8c11152749f20213e4a54109f1064d860a662e616f45c5ca661368d88f3062bea99011465442749f25c2748f92f2c65448d9352464fc23d334f40ee4184fa2e14c499234944bc25d3520e5945095722a898264308530ee1fd1f13c45cab8b6a924f44f8ea274ae9670fe51c3e89927e55ca12ca20e9793b28a48c9492539423cab9651425149292927651c508931461ccb29292768384f28e22e8f92f24a13525e8391f44c51d8720445c5708126412ea497311263c9291f2ca58c7f56c24a39441d352262b44d83727c394990994fc99a862362765243b93f16f1cd1723e48c92a6e12315720c8991b14613e90a3e14c9b8931ca1dc3f91603f89f11e4fd412ba9094b1294ecbc89489daba9b863c8f22c3952f13348c4dcb98cd2e2214b69672361c4a289112656c509321935049aa264544ccaf93f45cf7)))
(k 8 24 0x9629e4994f2ee4995f04291e9b95507f45c4d4a796f17cb395b0994bc2fe9b899454f713350c8087ba2609112c49a4a1ee50445a4209724ab99512422445890128a4bc45d132864f82983151722e7b815214970ea12232814c930ae22c7708517424cad0e5122478aca8226c214a30851351ca7b8a095b0f2948a311626c809321ee4f88d88b1712e5250a5a2e608a552453c484525170cd24ca082a8e6294f706117c24c9908d14a4592513e12ca10b08b911a27c971162c4174c514a4d429e46cb92660c42389b0ca49845a260a627c218a11dc27c8993761c25d750b923c608de2b64dc2848b86f1fc8992f20246c9aa7e2ae584ae96934e63cc996f2fe484af89ba5e5049993f40c3053b)))))))
(br 123
(br 107
(br 102
(k 7 24 0x10d26a5994514150d7754d4f28e5bcab9414ac5052f0fa1bc528489564983e8511324f8528979652825c535132508a08d225687899a2646c29527045a6a4ac348c11062fc55a2a14a4544f9350a507a1742c8290fab289925c27c8696529c21a5384cc8b2365bcab4ec2825f9272b246c85)
(br 149
(k 6 16 0x2424bd772ba264a087516f44c9392e2a24889b8b34cc252524ca8a53064349992ea781fcb32660b925c8b15650855a7655c53ccb01fd332cc4f87d3042fc948949722cc488c125e55c1dccb2c64ed0f)
(k 8 27 0x8b2aca085c9662643e9590b35142ac69524538a50999290fa2e452a424542cc484528b9434ac945121584970b34dc87890a261322ac850ab08b4843124c5253514302795686a76318b92ca1948a93511220c3d8a515623c1ecbf0de1f42d8690a722c9d9222ba504a493e14424c4d52921e46c938e208d9661ec970de1a4a289f1321f41724b9222949d8ab2844549489926a584a092113e2244e87d0d21142d93b09f0de23c4884ba661a4ae9561944cc4e8ab2ba5044f8690ca1ac3893b11e4288a8998b910623c378ab2765acc28992bac094511a5944f93528453cad2045048694b28a46cd28a50fe29c8a96f21e23cb594f172ab83f90d1565bca986f0fa2249a88f29e294939962ea11b1fc8996f25e4f5351494545055317e0c28688f1121944d45095a1a49d89a9154844e84993e10227c6f10d1f4c1)))
(br 101
(k 8 26 0x4ac9088f17e28c598970a70a5176318b128a0a54847d0bf1829a8538fe1824b88694613523d330e5504434728f64f49a95511a61c9b94e5141394108a14c3d8512661fcb796622e2b8b749c4ec868de43c25c999273122eca994316e266a78559531629a8b097d4ac9b82c5351f41bd0d0b75acb281f53513a2c45196d2aa2ec428c514aa0893ab21225989aaa20614347296f29ea2a260911ca1fcafa4e53ca89210de8d8be91327a4dca29831565c4b49512ba8a84f46f0e551529)
(br 95
(k 7 22 0x5589f16624422cb95754f4ac2a8691221b44f8a70fa08a9a94114546c29e4accd14e8a96d2c64981854522a20caa95f15662cb696314e5e43491b2b2a489e9494841f4a504a5732964fc369331065c89f166564528711625046093545c504a2915162244ac866a524d4908a54342f248875115264999350fa574609411214a527)
(br 91
(k 7 19 0x1352844e9512b627c7d10d26a3484e98251455850a7e2644ed150930ea2ac4793f25c484a3051a5653c5aca79073944a48a89f10220c4591e266275130c50c553d212e4304234628e52ae1943c88b2e4b30b90fa4547286927693825653c8b8a2a1a598948fa44c9d92616c5cc8a92e10d24c4f93212e5d90715666849869061334518a11822eca7)
(k 8 26 0x7d17257ca1893a0e46c515292521bc8997227644c770f6204938752741dc630939592865c946a78a790d246a08479060a4a763b9292c649cc19434ac0934a48b0ee5985991307d434348ab11248ca09355e42564549a865182225290fa5fc8990710618c3a93b156668524a289d4349094317144c9a83d95328646d3b28257c598ab5bc434909493064d49392b166166a0a5e14216642aba09314620d2b0c622caf84d54f44ca184b90d41c5994a1722fe598a323648c9794327633447a1e14a0e6839630de48c518532aa50c9e91308694a41ca188b2264845953518aa09491662e49f04b89097325e4f4938ee50c1d4b312141d4f08b57c5589f2440c627ca1129524488b1956172b897305ca52728a48ea1a3286868529ca0ee419491469d82e53b46c4348f0e51492843e95d2823355f0d248c1143e8939ca1ec4f95d2821d49a89393b29455a4243ca7)))))
(br 107
(br 102
(br 129
(k 8 22 0x9984554345ca096128a49c27c4db0622a9b9010bf43427c4d8f68b94f2aa49c3087f11215415c9b1422148a850a6626a9b8a20ca3045688d14226e8aabe2362fc830ad24213e9591724e4cc3091b0ad1bc808891069d84092b23e54c484c117e3a820d5126e29c999170ad5043c9812d249c488a12aa1d4990630f220c8b8a711646ca512708d404a88a2a560fc8d89b97e2668a85050145c45c9f14e26a46c1d5212560fc4989f135144a295f1415b44852722ea790f2cc30eaf8c126e2843b87d0c645ca981e50d0fa50ca88a8a8a2348b97e46c2848d8bf1022e2908912e412657cb31846248d89b1332cca707f16618c528bf14e47c8303e972094508a526525)
(br 89
(k 8 30 0x2520fea5845aae6041fc8a92f0e218c40a661168d90f07f4041c4a506f12b5945298522e5149289f2141fc8792b1ac1fc8083f94227c878878d62ac8b8ee0a11bc4291b0851d4538ab25c2fc4dc958fe0dca99a707f15d3353c2452514f17f304a28830fc538a790d17e3785f92e2ae0fe2fd4f22620c4705ba66188a58ce18c55850c4b8d3aae2aea99594cc1fd4b06f0c433abe26ebd8156ab80922c3184717c2e6a5a2e2564a45398717287825cc14bc53ca597b17e1ec4694326e2444295127a43c2e655d3307f43d2b2264bca98671e42969492521e48452c18a2e4bc3391310c4cc9089704b98229433a521654cc4897b2a6484218c22ac43d171425456f13e4988788b0b921455883101156998932961829783ba1a27d3b)
(br 135
(k 3 2 0xba9029d8a1)
(br 54
(k 6 20 0x13e4348b86329c8686b1121943a91b15a1bc15c4fa3e14e5b8990ee2fc4848504f96e12e45c9d96328a18c4c8752b45386f23e0ca5f92615a2fc5c8b74ac14e568bf4cc8b)
(k 8 27 0x8917e9083f25652c2f8a70fe5bcb18b725e1cc3d91707715716e1bc8b25e21a4b8c1055c8b29e99941226454a583125e19c6095a16e08e5595110a434488c148443425c8b2941bc4b94229c9305f91627825e9990212e4594517e2662799d0bf63cb2849a1a4d8428b224214a9487f2ca51424d0d0aa28acc8bba564d43c88b982156b7895aa28f81424354b0e629c5589922c9583f09a0c43c87b10a1dc9122e1fc22cc10865ec4291f0b62ae3984f54b684a892f129484b192b31620c1683f24c24d6f1364f98710610c139772ce544ba9b726e4d48b94f266a58ab2c611c3b8558ce1eca192b0de9d829c8b17e26426ca114a2b49988509f4ac22d1709b1dc2dd1312e0fe2845b8b920444c4b87f1ed2709714e1fc2fd1710d5948383fa4e63c4f853a3e4ec338c61011212442b88d12e408a129e1166088917216347c5094e22e2c82e51f2fd1b)))))
(br 78
(br 129
(k 7 29 0x50c8d9572a64b89f24c3e8b89729091f26e564b294509349422c9108b2823588b89316c24c7306126425d0d0971152e47b14540447ca08a0a4e418326298550ea13c428492fcab91b0ce1eca50ad30450811a8b9162949294e24a4085688304893e5c9331422948d86721e9d83a9431162de1dd152025645f860a4a434a28a526c29ccb)
(br 134
(k 7 25 0x8b827a5e41d4b3262bea093355c5388925c4bc7b27625e8a81cd571bc19cbf11f58cab0b208a4f84591a1b412e539821829387f14126623c369960b6a8249c7530a5942052918247c4cc93a4a1324954509b45424c22c9392529232d332529088f89324e898ab9412acb70bf23e32c60a3611625222c3c89f0b25bcab92723629c9729424cb9)
(br 139
(k 8 26 0x1d452477276154459151cc7d21e3b95327619c53c43c812424986507321e16c8a89322cb71152e48d853cb730420411e3989b1a4a70a7a9643cc989128644c8d8349829282668793725e9d9252de49c5091b0a11cd7b08b21429c8314a0850935243791b24e11c8b0d613c4d8a51065f8ba89788546cb194b14a4944988b2be558a1a3e2422769e9410fe1cc948a122409353c8b0fe50c2184588e2664491314949c22c6b2361263988316416e2868a95522c5388925244c43c3a8e60ee5086510647c6d10f22a4a49294322620c4295f23e2948d83a9826580b95246922c9d87715347c418a52de32c9f)
(k 8 23 0x5543a9561fc2acb70823044cd152522444f97d32a2e45287d1772661fca792732a2fc5c8b714a9288d95f12e1423a8a529c4cc6d4848780f6948a50a64b9630fe26c4a4b70be27a43cbf22649c52c4a455a664949398914a16c8d85590a28444d7d48425643c8d84f0a649c419254a42ac7547c1a4a708daae52c57d272c22849496d2b24dcb294514aa08b192927c8b04f92b22c5385b2261dc4992f0da53c99842ae213322d152de14a4d8cb08d88da4a2669389f22a4a5210ab214a99592aa514b288d20487a760c9aa225c3a84114a49c8b28220499))))
(br 68
(k 7 21 0xb723e9a97511e4a41f89a9150da6590d0f61342e8204755941d48328a0ea23c8689128a498a29172b4a717e06d1d4a11352064ac8795f10d484a982baa24a4a289a9422fc568aa2663282dc6511e4a4a28cb1262343f8a115a25c9f)
(br 89
(k 8 29 0x2292640c0bc6f25e13c7517e20c2095321a26c2449f0a0881434488492b20931547f1361148b84f0ea4ec8d0931221744d91612629c3388b2da2446d05399627c7305d5141d52927aca9512264ec2e92b0625049095329259415d8111522c1d56d06f1061689a92e26a8192508d124a280d5350911548188b1b4a1049892a52584a988b13624a819452044a45d1428782423a90353c53c3789721e29848a6a2524d5270879429d8359361064083da8a1b4978bf46c14254c498aa604959652260a2ab83985a484a4822ada4ec184490f21ac51481057564ad0ad1361fc65)
(k 8 24 0x5687d1362362e9532ca26a868830b6194a2824c7508b174b29450aa488498830e24949f25623443c538408a722cb704594e4b84f8932fc28a5684d4932a213c3793e3685690f1344849591721a2043e8b747c2344d44994e22e368b71361543a94222e4d44f90d22a26c5085d0821949588d32c17910115d352a2a783ea4a0fc4945f12559427d1527622a8d83089da92454ab89f53cbf9a12ea1b42094e54c3592b1062782b49f5bc26a5391724a8f82ba1e2824ed0d0ad57c434bf0ad19503)))))
(br 137
(k 7 25 0x13f2dc5895f0f248c9d92b0da4ccb1823c2049745d2726e514a893510a18c1768f91711749c2d8ab27c584a08790e61bc999350c65284b922055c4789f1225592e8b9ca2cc09f284408b116660499a2e6084085728c1cd15)
(br 91
(k 7 30 0x58c4f4a493b36e575271cca896328e59c1cd535cc4ec9e9412529593504ea769985b0ea5dcb59655ccac9512e21e48a92b27a4d4c189366c4ed8711711c2f80e64cd1730e4092e4341cd3f12948c25293a8a20c3783393e144558bf)
(br 75
(k 7 24 0x1f472a6640c9f91f10a69c4195332a2345f8590ee284af80d28b93a43c3889111e1cc198e529436848445d0126e43c488a12941f88127c0da409460813045f86d14615c7549c2b2539171761fc958370a6484b30bb1bcb88ab)
(br 81
(k 6 27 0x2422fca887727a5985307e53ca395123e17e9083725614e818e513f1dc2898312623e4f971244998ab04fa3e3785f9362763988a92b17e4948193f08f13e08a9294a87827d27276a087f)
(k 8 29 0x9f45c4782525f8ab2743787907a1cc8b89493b28e1543a93d2365895d29459843d250c2504998a72a619c8f92107e1543691b09f40c274e521a2043988f2ec3948b8673043f88b84890322e0cc16c4b0c14cc9184d98a0ce5984d89f434a70911ec29d1f11a22e42818ca713a21a2587b23e43c99941252204a10304672048d87f08616c5d96214e21e5d94111245c2762eca727445cb12a64a4771290a745ca98ae0a71caaf9350fa4ec908c610c2d8bb0f6284328771362744f922434a0860a2e54c8f92923c4185389295327c8d88f1065041d4630f64cc9497e1ca0079ca46c3f847aee1a48190d2aa484199222745d93f0b6539a707e20c2b8e62924f42ec2aa424dca28a492128a2c50d0bb4ec2fd352ba1769491b11f39457c8d8570ca4cca092911a214b31232b629c398831ca46c8f29527))))))))
(br 91
(br 123
(br 108
(br 134
(k 6 22 0x51c949622cc594c139495895ac215413a58a9a2762e5452d2524a887291a2563288905f9363a8a90b12845fd131550de494b48591025144f9171162a53519a15133499)
(br 131
(k 2 1 0x2949f)
(br 146
(k 7 21 0x12b0cd50415255a6a1364f8a08b34a42fc8b0849494acb902e5592b632c698c52d651cc487d14258c84965152a4a1e18b4ec5f94712b53c21d4925228ea58ac88725e284588a52ba5a4b294743d172ae53cc495b2aa5445196924e0b4614a54accc95d10e66cb19952fa51d45095a52524548c51324d44aca795724e58c9988325e9d88719626a5085c966544e5)
(br 114
(k 6 27 0x4d95d25e4fca987f14648cb58ab12e4cca485c94a27c53c8b15a564599174a44783793549c2cc872b65544c8c5)
(k 8 26 0x26d0914aa2949022ea090284a76166939534ac479472c62c2548598b4a564fcc889929a5f4aa945504810ca4bc4e8bf11e58c54a9e27e554b88c11325f42cd4504d94522c8b8c14d4ac86514f58c29e669520508a920460a6a48caa951136a38a293a18249c4d95128a2a48f44c294958a11622a44e95a1328781065284c89aaa6668a124e0ea608585095245a54d27e43d2b0cd5545f92f13a5cc9f14527627cb186d26a45cb695910e49d29094a8a564a78b12ea23c53cb30da56c549552265c84c9493142a41326692915d4d45885908b294194a908b2e4554a0a9e958aea4e23c6585884ca563145685d19a2e45a49394110e5289f2cc54c9aa461753149387908b294cc9472aa2742c8c11722b50915d15227c4388f2ea19427c7518a4250f09925627c2e8a0a122a4948b952531)))))
(br 101
(br 82
(k 7 23 0x4aca395225c6996314ead86924a1362a49d0694a445d330b0a1ec38908a912b20cab28a29e45cb309713128a8792a12b5bc4ad3f4340e64082f21e17c418410a25445086f06f25ce50b089d2a6408a79662ac8685595230eb197311e898549131561a4b508129e2a4c39632fe2d46989514e43c9e91324e4948697621a2acbf)
(k 8 30 0x671064fc8a96127a548c50d22d4a489d1361423a88728a1454fc5f96f2da0ea34d3519a2d4aca1a292434592a20a92040fa6988f17e868b52c42fc41ac626a2c4bb0810b5434629450c220c53d3d10e5244d9515342d48aa622a60c52a64f5410ca2093b1a62a42a93111a5845050d16a908eb82982f22e2d4c79270de13aa7a263aeb78a91410ea6684fd0d23416a6686f20c2c4bb09326c4792a11a28411a669523145889d09d4945388f2cc8788781264d9490fe21c4c4b52a6958b1142484204b308349c950b526a2c859a7a25692887a2e4352904ecb985f11a408e610ca98b312661c4185092e28a9a89509d31426c4796a2663790f0fe2a4e5133149594b188924223c4195d176514ba83a99a2a509))
(br 80
(k 8 26 0x28213e4d8609722cd250a729420e434959131325290228a8484241cc7f28a4f4a9a822e4a5aaa1242e87d15a27c3a9a65c4a489b0d32e42050d5941829d9714542ac948c21021824f83043f8a6494499150de1a63e8a544ca48b30c29a8424539a62528b92120e52445d351260c28987d0da4544d90d1e426a46a4e1025bc5388729e49c4d9091322cc304750de43ca3086a8227c308c1292264518b915a4a4eb1550c2494b286915a3044792b14e1bc3e94513643c8492717219c9d04c851a6a1a44aca50c2524a990715a5c47588f13a698869624a49389497226c8792e1821024853b2e241c3090f0de274478608d22ac588eb24e26c4ad292ec34c2950d2d40a54344088711e184538a78a62743689593245423d0934c8394924e14a949711d64a84ec939493021042b875956469ca12a424a9)
(br 73
(br 105
(k 6 16 0x8b9214a4668bb0ea0da8685f93527c3345a8a722e4182fc8d4241169594524a5449887f12b2fc99040865334a48ab13a4a84246b21c2e48f10d41c41c4d4ad3ac4acb1)
(br 88
(k 6 17 0x4ec9295316645d2515254c4b93b44c91853d3b4a4aa894a0e29e44c75a2a1134ed590b99824a4979232aa41d4d04d982988759330fe25c5488b282554519532462ccbf9134d44c8b9)
(k 8 25 0x26c144b90eb24aa383fa564c4184950b327a72a8225c5c84c45c91a0b953c8113e45c29e279d69481a4409ca5149889f226ac826d4f4542524089f29c4c4bf12b11a4f4398970d2564b2925424c104e8d24584e93217e5a8ad0eb17254812aa085f09b25644c9da9e43c812b22a4bb04fa7613645c598872562d452d3b2625554f1315fc568994d410223c538ab3043ac9f0eb2cc948299ca4344586096a2263489b15a26475058d7327cbb94b26645c16329a4f8b34ac3f856a2e16686afe11a27ca097e2ae1fc5f92f1562cc86a6a09727c8491721a2cc988be08bafe4c5410ab4d45ca2625e2561fd732ae44c990a69315fcaca1e116254599312262389588788e9d8a716106a2b43496514512b4a48795110f264989731845393d0b354c5c8bf11aa799a25244c4cd3b1ca17e958ad15221c458b929a26507)))
(br 89
(k 0 0 0x0)
(br 84
(k 0 0 0x0)
(br 52
(k 8 26 0x6d1cca985392b1164f84d90e1828984f94a1824fc92a121823c816a6222620c628a71165d8a99d622e998409254842649485914a2c4b50c113e41c458a512a2649493a1254a4204cd1625c8a085886d4ac9994f11e1243c8a712a1d44c8a51724845a89d2aa56475a1a08f484928a292927caa89a945316554999292de4bdab17254c4949a8ab1725bc9793f45c2244a87d1d63345295b14e8689fac60b383991a4f90654c5053f13a17c5748b0c22a69889790e14120d0908b53c264b91569584f91721253c47a1e698ad93529e41c8686711e29c8110727c3a9820419024d92e1fca984195609f2748b09d20e20c8787534c21c991454241026995a1471824d8ab10e13e7596a25234cbb045d271d6a098a1095049a92aa482e53b13e5344780da948b922e4d9071622d44f875304a986288d2ac524eb246294e5)
(k 8 23 0x184398a314e234589352665249f92113f12527c5c93312b53c5390f2121d4c10309828b88f0c12743d8569d61465a84f8a354c41c1cccd2662e4278a72acc121e54cad84f0c54fca58ad13e29c3d87515641c979270a73ac41c9d132294e51451d656c518e529e43c4e92915623c868b3aa62568384f22c10f29d5d2124bc5044ad0d2124c49986f26a494a39173348a85384795aa781d49f26228c4385f2b643c528b129245c4e8eb172b79a612f1461bd2b29e4347284098a27c568d32a623c5a84194f11e3ac4f96229cbb))))))))
(br 117
(br 80
(br 93
(k 5 21 0x24a29ca4909204484a7a66224479151414a44a9ae28c919130814dc3696516227c868a9)
(br 76
(k 6 21 0x399ae409710da58caa8ad0d727c479451722541ccb507522e72840a461a68085ca2a11e938279462029f90d)
(br 54
(k 7 22 0x2345248b9a6424998c127e44c9192115a5547290d0e50a7395212668b872a5e26e91913023d1725e72a4a2faa286093e28a94860a8e19c514ad504304408ad574212514929a61a6948b915a35c3e95d0f40c24a43e96d0ba524a298251d2703aa824a4970e524249ca315214934c3792326e28c5495728e2b515)
(br 96
(k 6 15 0x10d24a2248493d30a19c9491a11a4a8b34a4be9693025b4538a92124f4a4a022d42d4b69091ca2549f0e5152b2945)
(k 8 28 0xb30b34944691522625223472872a662968a87291349c0c86145c9d0a085387d16a45430a2e4eace093ade4f48491311a0fc5a93a184a5aa65740693949793b21240a422522d48f0a217424c9509e0a74346b87d0774849fa0e684518c5a464ec15448ce54cd411212ca1e8611172cc41cb125e040a2e4fc4790724272a7a102395450414945a91529211511a6b92511e2d486845c771a4a293f4a4234348b12765448992327e4bc4cd5728a454a4909254d30b31ca484408a09091668b87d24a2b49709f85741fcd7204b790d2124fcae87d2044a94b03e7282f45c14d2908b9ae5982791e27e899231171ae978504532b40e6838ad25c929a61a65a9270de1dca5035cd305a8974a51727e2b4358b313641c93a924f827a14430a2e2cc49a8218b53d2522a2d44a8792a427429c9095128a5242893b0fa48c1fcd71361bc5994a554518a911a27cb9)))))
(br 73
(br 107
(br 148
(k 7 23 0x1f4309ca4dca293512a1442e84f8ea4c41f4810b92ac4d84f9662245395d12528a5947282f20e17c2048f04e29c978ab92f27cc10d30f22ac979311665744a9320ab8ee4e8b309d4dc4a8a71128a89b89513a458bb1171651822543e8fe1669d8a5aae2ac4c85f1414bccd)
(br 164
(k 6 16 0x511fc4f88f45c9d8a91764d49993d2fa4dcc096145c8a95752c2662a4515cc4d42a5711723944a89d16c2ec4e8952c2404989151165583aa9a24a90879)
(k 8 28 0x23c26e4cc4d5215cc26a5491e4943c84715621c810a085491e8b9322424cc9b92561c2049a8ce14d08f495650a0a1a494a9a66514a892107ca0a2e4f49096f26e8b9214d48381328e5ec1395311634c3c847156cf8408e528a63c92b022de11e41c81212404a894527a54c5f090890a7a564ca95b2aa102a392516654ca894b5057f0b2a6e1332d28b8614d443561302424a890108ba829e84790d20251c7515646853d170ee07c92823d1726a514a89470c226e92ade22c598674ec11e92a6215d49449533212514a89012624852f02644954120254472961212b294515d534c393353c2824943a963202545650d656ca5afe26a9093127606ea985f0fc03fa2e4857f5cca985da5e8985994f25e8a8929330be54cad9732024dca689511644c59aae1754d49885757513d4ed2513b4bc52d1322a1351a6baaae1654958b07f41c9f)))
(k 8 35 0x22648c5491525223d0d116152808b325e07728e0a64789aa269b9552544ec5495924622cad10d524305210b33944bcb91371012cc589472e622cc508688f0d69b97324a58c568aba46454a392134c18223c58ae62a4b09212a6a784796a25432877116264c393b13a2ac6985f12e729332924dc8985389b2c60ee6986551c34c629332e43f92f0a72b45044d8a08ad26a89886ade4ec6086b0b929c9499a0ea59a2e09b2264bcc1152274328ad0d61dc4587d08d29c0d28b8d32461dc2b9452621f52905d2e452cb322a25c04493629d4112a1f46d1170ac53c5733426aa789d25e25ca29152464c43e8b9166588609764f818272a6a4cc3b98d13a5fc4c94d31e254aa9492a615a9b96325217227547202544a288b9166048688ba760e652c9f18a0811121e4809551165744b94d18ab986111a2b45c92f1734a52104aa2e548869212ec11eb991744c34c524ad45507))
(br 88
(k 5 16 0x4f92953c9f9a64545c9312de4bc4e95311723c394c51522ec518b3)
(br 157
(br 52
(k 7 26 0x2de4bc5849794f1dc3d9ae1d44a9550ce51c568871562993f14e22e3048f2b62ea9b8a990758c55c8a8479292a60ce8b87b0b522e5285f0ee26423c9d0d75fcada9e58caa84795a13280845cab9ae14a9097f262554928bea2a3783aa5e14e9f9a60a61a69794f10e3024595b0ae9a69b93f3941d4435172624bc4e91527e4f85548389914a1dd7315a22e6684050d4dc5c86b1ca39811e999ae13e3997608f45cc5)
(k 8 33 0xb7a2e4788d0ea51cc78c120e998ab04f4bc9f8872ce182ad89997627c4fc478e60e69b83597222e6284fd3329c266539321292545392115d27c2f93f1324bc8b9a60a726e54498872a4a27cd32664849484fa4e58c27d0111e20222ea784046f5bc49ca52c6484c5029a6e5d834d3713ea384dc5496658d2f1674fc4544f8bb0e649d0702d84c9a6a782f32e2b44e94708e2ac0f98724e1bc04f34c37a9a584ae99524e5148088d2b24d49493129e99ae649423c4cc4e8b51325c4531a645494901262cb829976b788690129eab847ace09953c3f0990ec14d070b7b6e59c55a5e1774ccc3b460b62de34cab8de0fc979531565645d88d5fc74c5f014a4c8864e84907a154368870ba2b43a86708e5748a94b19a2341f88b08d25e07c2f94b1a621ca787513c559662664bc69ac60d32749f35c77))
(br 59
(br 171
(k 8 24 0x4324616a698458d32cc8688d080a6e669531235843353514f45c53d6315211e5686993e1373153f28e0cd2cd2f1011334345492527e51c91ae2081394b90479a64049faa227e4dc4792f1725648a89d1668984bc938ab13245c92935334a88399022a47288f172274a50a8a1a27c9796313a10ca48e515248cbb072a524d4a88a0a4a2aab185f1274bc2a49794b29e61c438ab07e17c5bc1bd2f274b30a98b31521944a83b31e65c6f33622cb39870e623c2ecc396353d0102754b1cc9f0b094f4a48098f15a27ca39a617f43513129454d7)
(k 8 32 0x2d426e99a021f4a387b15a4bc558872e258c4f85286f25229805a962041f8471562fca789b0f62a64582d8e64549d07313c2953513e13a4a8b795a12921a4f5332a64249295126a4c48a96a31e2fc4f94f116b188088124a5c45581aca52748a9526b8484bf0f226c408952c645c4f85fa5e33894a7e1ca26e26e4ca6654c979712aa58c5f8a522e628458ad012ab7a2e6dc6b05b23cbb96729e1cc5f94735c2fc7514e28e9b8ab1fc2945f852c8a9272044596729a2ac1043a97e4e88aa6e3140f21cd2909d1d456a022029a8458992e4b30949025045045bd292aa1729a85116a0fe2789f45c504e527e1728682c64ca52a884a4d74c4544a091749425501115484d30aa8c52024c9210bf4a4928811725c472946129102298950ad1cc4f887146294bb))
(k 8 26 0x2968385a8939162043689f35c29c6b8e614a4a8a092713a568274d72e42c626ab990260821252a2e4d49f931202395370814545f88382746988153c8f0ce56c3e89b26e4cc8b91654cb797d2961b4398871253045587508f22a164a585f0da4e85396a4bc184952620e55cc2e8430fa4bcb1869aa64f9ae13e484bf0c08a526a58c279ae57460a0294898aaa0d7404308309a64c48492522e4348a8b92644d454ca507d2d43f8870864bc9b89711e2b44a9760c11274052922a4942c8671761d49f9632c24c4978bf14a204c5))))))
(br 105
(br 82
(br 108
(br 114
(k 7 23 0x13521e5e4ad92326e1164245585d30a534424992465144e8411721f55122e26a40845d1f2c4172424a2aa22643c8690420c48b8b10fa1044e9691025354f1170b31429b95127e2528794511e1743eac212920458ab211e5148b9692b21f456821032274a39512922c5814bc9b9332a252cab9472b256c9f9452921666b8ad0622c4209790d74d44188f2daa0907)
(k 8 31 0x12922641c27cb313a0b2224a787d24a5445c9021f4468831120ec8995114c328a7a6a2b4b187f11e47c43ca89160de1668796324644ca888f28a12c56ac20fe4a49290f25e5884581654943cac87d2c698859a9628a10920c92a3e2821fd170b32741fd3711e4f845a0e3981292cd0f05116695963302584449070b32c4730820c8a30871121f42c49d10222c47892afe1cc8489493545c91828529196564ad9250a114f4944e9592c2598b11254c44492343c61d1312511335d4508f25627c6b89d28a13ea884c8ae2c52f08f16648c508794cc1722764087d13e2248995311e6ba9611e44d4720e278a390f0a34ac8396315a9f84c88311e1643281e5532043f83509ba9a5c8448822c42652904187d0be398418fe2242993e17f15a398b603e26e2592913e3384f9461e832ca389f45c4e8ab2b2194568b128a4a435895a7e49427d3120e23c970811ae2b44b82d2522aca485f25e21c5089499641cbb))
(br 101
(k 8 28 0xce2849984129a1a4328d71061548102789f212154672542548713a10e47d212ec4788f8e61069f895a1e0538e64849a9472048f86f13e8b8378a4a1e2342f8572661041789511e20c4f8d70ca5983a87306b1311cc1956111a4095126a082668358a213e908f22fc21e418d728e2ec4f879079254484570824484f8a98c09614f448cb316227a949025442cc871532524a8398bb48427c908b327e45d410731660f8328bb12c204ab11e1e8b5013c810de104928ea15c4786b13a4844ad0d17e4b8a784196f0279022747314c2ec410530871769592119c14d5d01cc5310623c8f86f2048ba5211aa884783a0d21789b8d72464cc8793f22e54c3587b0871cc5988312956c55840a8a23d3d0872d410e117574a713e47c810ae274289232423c88491725ce5)
(br 80
(br 90
(k 4 9 0x831748f2562ec3584121a41c44913)
(br 75
(k 5 13 0x256869210aa504504e50754f45893526613e25441c7515a2c51724a11e4c929)
(br 183
(k 7 23 0x22e8b90947c4382b1530f45595b29e0a4918848d64a49993709e266479071721721f4d705c87a4c88782989e26a3c8b91ae574535450d70d62b8a88278ea0e4991092c24cca4a9622ebc88f9452c420c5588692a5344f9767292509904c8ea5148b8551022349a93f1ccae8390994a45254b0a7a6a92895a1a2c4b3)
(k 8 28 0x35ca2aca4f43a839a7648c45d811621563384f43984c8f272841c41c7f26a398c88f207f4f55d17d4844844c9128b83a8fa0399ca299621321f42b09f90f0e51cca38671068b88f14d1ac1cd1f1565143e82b246539024948494b2424ec5387924644ca79330ce1654f55d26a0ae6b9024944185d09e0e61ac8d03c84f1cc991231650be2b44192128a398990bac08ae96259845c919330f223c8f921292544469ca1541e44488724a23c7505344c9aa1a03f8a62263e92513b22e4952b29e23c569491cc2787911213b1064344789d8ea51c6b8a61743c88d0fa224a727c1fc524812541ae54c14d1f0834ac2a923226242849020aa0fe408671564a90f09da3e48c8985711243c9f24a5d89e8538b305613e1e91711a4344eca28bb205c709e54c1ae2cc8784b0f2539173564fc86933132254469536141cc53d172e529))))
(br 89
(k 0 0 0x0)
(br 52
(k 8 23 0x13e4587904fa964e87315a58c45c84a561164784fa8a14e048bb21e2560a29090d4a44a53112b1765bc9f95608f22c425531d41565d91711e4349510d13e43c3a92510d22d6507d2661e4a29092ca1d4e506b8314a46c52f1292e445d090a59ae58c9f94720e25c5d8838949ae5d54f0d725219c8b95350445d0917e9084eca0a524bc9f9094dc2545d87d17287884818a52ac856d21494605451294c54908ba4227e989652f2394589412469a8849311723949915d29225295855b0ab1a2e53c5fa522744b88b972909130895144844e8922421453124a11760498962292252668491ca604ba96d28a48c9b94d226bc88b89b9456055904f9894844a97924a6c46c5592923a8ae84196a5249b8bb15625c8989d135564929450644c81448ba52204668391e41d5090ab5951f)
(k 7 26 0x25613e2122993e2ad1f1cca78b51461f44e83983212a2c4bb0cd56c47d3710e0fe4cc928b507645cd711716a48ca8a0e0e635c2b0b129c1fc5887313e5248b87a15629c9585f27a1945189f13c5f88f0408d66544689515621c838a70f223e1fc8b99a45835835aa22545f84f13a29c9893207f394b9))))))
(br 107
(br 148
(br 52
(br 114
(k 7 25 0xea22c18a9232a869b533a5e44cc9d9716143687914d204418a092a3129296526a2962829986711645c4989992a47c929791415c4505011064d5a91571164f8a09b215a55890949106184b50ad574292494a6a822d46c91f21e5dc53c4126422e4e9721022b559)
(k 8 19 0x32a9086f14e4a93113e2e46692b4d429c408a60da9b8378ca242669492624acae9071764cc4aa6a2ac8b08b43c4049953c8f9572de184254a12a661cac9312962420d52f09f4dc2550f2d48797d0de724c99874acad8b92c64bc6754b24241caca2a25654c3b93321e1842d5314943048a823581524a68650a12d443c7708141c32ab1a4229a2c2b1a6a15d53d2504fa6e5cc58d5d30e958a48b792b5849093525e998a589ba6658d530d910229c5589915a2549295d0c143c2b44114b144658775644cc57535405170b526e27c8094f2964c492892a92204aba8224a928655945393509f2d4668310ee2e4558412821d4304510b511561521049a424a9590cd4050d))
(br 58
(k 7 25 0x3624f8770ee24ca68a7092ac8613024095109f654958184ad22c064992024349083648093a184289210f27284ea822821ac9a90d16627c3c8514941dcac96a1352b4809412a64f4a695723e494504b5182434728aa081564c0855106504468410f26583084949d1b447953102594204990b329c5bd3513e4845a8bb2844049508113247c3c84aaa22345044116a1352052120e1028086c481304254b3081434cd)
(br 90
(k 4 10 0x9d27c5251721e4dca086112a4ec728a1)
(br 70
(k 7 24 0x27cb9889434959650f257445ccd09d2ac2a9310c14d44d50128213a3085c94e1724c824c9f2541e4408732ca27cad040a2a494b30992b2728ac91721a454408c113a504d913524a454cb0ca8b34d40fe8b8892a623c8f965604bb8c109d4ec3089f061254a1)
(k 8 32 0x2fa4ccca95d072524499510815140c83d1ad454b293509914405a2b51526a308ac84a0ee2ac2d83b8a20d44796110621c9d81c9262ca1289d262454b90a693524c988192420c42491707a23c5584f21a2cc4f90113a2ec8a8ca1262a81b51f13a60847cab9495452506513e09a928832424341a8551822cc5399a1262644e901262094b68cd0a2102394a889a3042d860a9a154ca9251e41352cc47ce507a134a496d256604ca94d22e20499182154194b909a8e5194a095a2ec8a9b243c9786709e1b44795927a4dc808ab0f21949890d2425042a8b311629c6089f204365250b93345d9151744041e44c8c2304438a693a3942592a0652042085d0aa07a6091206a514be95d2a6184b29350ba194cb0b690213a4cd4512a184a1)))))
(br 154
(br 58
(k 7 28 0x2b29287d2e62fc838890ee1249996122611e8a88a91623e208654734ac54d2114b24224c650d92ac4dc8aa2e1564dda90a10da364448c12b25d84c9660ca4a81a49511656845d4b2ae4845693d2a61848a90205596647c378e61dc478a717611e5a88b0692b45504990256424d170924848391314f47c4dcc116115c2d4cb1661563b99a16a1a50d)
(br 70
(k 7 18 0x1171cc9f0b229c248571022a6568309660ca4a84a8cd081284b18ab292278264731022cc5651712a2ad6f08119a998599172e445c44d692b21845f8ac93e24aa89412664c4a9a961823648b8409421444dcad1565c51511312a4789791f08753c2ad17276494ac9ca13e2ad0d)
(k 8 29 0x1fc1848b15a7283f972694ac8cd0652fc978b32264c8bb2960fe9089091e2425384188b2961b2408651264f84f91226227cb51a10e50ca4c9791122d4808d215a8a82d8932824cc308d91666088a853972868524611324546597908f5448092a0cd2e48a92117632c898d91822d4870729721fcc88ab0b3276524ab91f3225c48b2822825a8cd4942e49096f1ca2644f855a82404b08a493715644cac849a7647c6c95a1722a8a08c12425848916113e2ac398ca2b28684c92a2d517073095264608b51f41765385ca2e0942d93324a1fc264e508b84984a4549089f0ba398690809ca5d8fa1325684092a6542e4611822d4a1)))
(br 138
(k 0 0 0x0)
(br 143
(k 5 15 0x52472a7a2ac95860a1a1ca4348113d2d48089528aa69310c22ec92921)
(br 160
(k 8 25 0x285533165848694b2ca2644f96f204545372b21322740c82b07f0f42494b17e43455a2e25621a90a5e24253c53d0927a20cc58b7ac2296868aea6e55c45c95aea564043394b28930fe5550911e2b43b89d29655c991cc1fc4256f2a62fca58bb117434479214cc1663f89f11e43513045075264ab92121a2ac9799a11e254538b321a1a4c102052b25531072a56ca8c082fc435bc988cd2562cd2513e51c599a149427a92ab24ec4952f2ca20458d3332644c5452b0615543955d0752b41b2284e529255c4c8c12ca4bc5588f4241ca508c114b4f42fd252ba0c864d090509ca1dd172ea4ec458b321a2ea898849822765244586b4944f0ab3341fc8692a2569891a0ad0c99313649918221ca69811963342049d4ac8693b2ae2b61652551424a398508775244a91311e55cb5)
(k 6 28 0x22e1ca9e8b787a4042288b196364ca9852ea395172a24ac3949d276296868c12ba182328bb19aa684c92a12a98845ca12d44c4ae96f49453545097a2e63c958a116a1d48494524a89921))))))
(br 102
(br 148
(k 8 26 0x282a78811822e49793312558ca29310be95853c1449f2629594529658c6717d5c4ac8bf05cca08ee958bf1828b88b94e4841dd3f20e0ab84aaba9a9812a6b18a7b2252c4d4550ca1bc5e545055ac6254b524a2c6485170b511a1d43099124653c53c9922e9589fa6e8f8958959324948b96143c5c44b84f98241c20ca30d62acb68a70b52ec5c9594341d45c96623e2cc1444fa1e2fc4ad1708110414e62c952eccb08b11f20c8b895a661544ecb509516a8684aa422cc204cb08241d01)
(k 8 25 0x13516a2ac5689aaae4bc1dd3f0ab2343785f12e0510d29a89aa6240484a3e25e4182ac92a3e434a394f4844342e52129c4344088d32c15a254a087d544988831722624092f14e4c84990d2fc44c86ae214117e424ca9711062ba8f860a1a95840a9a404538cb28eb28a7a0e08121a30441a6aac840a1e0a6935234459254dc3990d0b09214d48482fa823a89a94e24a096a099620c434bf2e24bc4d4b8a8a27e8782d45707d1cc4dca70ea0eea986917e4c93e13b4d4929211824bc879412cc15623e609a12e29a8b8aaa43c0eaa08612b42ac9513d13d305530ab2d40eea08b520e2fc5391f2643052515945411aa9a4208d254399754042425697213e3284d54143517))
(br 132
(k 8 38 0x3943e82651713715545cb0a924bcc288fa4244c919424c4a281d4ad166574908ab1491494dca115d5143794714521c4784ca5e1423e85c5172bab2839a2e2b4a29574dc3498f2c21aca994b28e67cb19652764f44986f2924bc2c63f85758b2a224c9d9635bc9794509948c58d932a60ee379474ac5249e90e07f4dca712f20c48ccb0a11764eca588b4cc2ad210a7a46479ca2fd4100fe43942184812624848f85091a4a9250568e62241889505a28211e72b6a664929312d432c44c4f4ad30a1444394d2aa2d5170a29b24f4439664944aab212e2ac4789f117594c2945053aea3644799530a1a4550755644acb31424945a98211f4f4b89131162cca487d262484b9)
(br 92
(br 88
(k 8 21 0x11a2642de60443893494731461064b86ca2a0ee20c3483108d43c8b08b04b2642a88a11545c8114d1154ac7d0b8a564e86f1324dc9f92f17e41d6f23e1662289589922c4184586a2d24083e8c222ea58b21ad4543d08a9251064ed512da44ca5853ab28681dd0f51c20c1e84722e51c5186107722c21c419474ec1cc6b1260279b2b784cb2623e9d93d13f20e5cc9da9610e4ac6b1664e89494b26a1fd5706d126538369022b2204a292513220c5992e2761444c89310e5341e90d0d250840897154e503793a0a2aa2729325649d9330aa0da5389a91a296409150acaae52caa96313d5b48991545cad)
(br 46
(k 7 19 0x21e24c12e4092945c5590d04ba522842287d24a44caa84cad254498921156958369511263985b082604349572d225c991511849084ca761023c9611667284c86c87f1dc4091a26a132728948a5a6a2cc369251828b83ca8e0ee3f894a1a234a7)
(k 8 28 0x9e544184728ab15a5449714622e5388ba9622e8a8b34d49298102d61dc6153caa8834d56f2da1049d9131162f2c9aa2102b489722a0f40b31ac8f8a2ac9170b329ac089d26412e8b8b313a0f4878593040b787d544d084112645ce52c244d3504ba7a4081caa88da184c0a5611ab28928d20d42cd1507a43c4e94229a09943cb325e51c56a6211313b4f4a7a6a0e49598113a45492a4205c5514ad3513a51472a1a11a2cc47c9d86108b53c53d171560ad24c6093529c1468796640859a4a29e2cd5113a11f11f53c979373948a96d01fc40a9e72b021a49d8c294e2762687293a15aac836a2e2345993209609d234b32841ca3054f292534ac83d2da29c41a1a14b4544bce52fa9082928791f296459374c529)))
(br 131
(k 5 15 0x4d45f2ac4d4811a920c2c84e8da8b86f25e23c4a96d28a5648a88b)
(k 8 24 0x5992e1a44a8409421dc1fc9b883262515811254544acbb0bb1061e44b86d18120413b22c86a6a6091511503a9422ed0d2da4c4ac92a106478b293a21a1429a88b2c655c8091f5146c847cbb26e4a9331124fc80a1a2345184093e4940ea5d93a24a1696103d45c4dc61040a6e8a9623e81768f91525e45c28d5d4343285d11f2ac27c8f2d456821c651372745688314247c2845724a166478ab2644d44d52f2f69b96d2b22749f0c21bc4d4b50d21410ea508b529e2cc348558ee1bd0d13b12f4553f1371b229ec0a4629e4596313b52c4dca095910d48c4caae1b227e9ba620ee2eccb10d0bb36e2ba9b9692465f43aa6a13e5a8a793a2ad1f151282564aa9632ca23c5588d1664d498a4a050464d594dcbd9632faae969040abab08831596dd3513a2ba86886ada27e58cacaaa21ac08aa93f52c1d480aae2b2132a0a4a8b8205171a123e9a8b548473)))))))
(br 81
(k 0 0 0x0)
(br 101
(br 135
(br 148
(k 8 32 0x4aca50fa29a8b93d2b655c95a024949d2e22244090127a5ecab93b3064ac928b08959ca514b89254cc9d0fe3992310624a508408d924e20c3786111e24c469660584a54cc9d14e20cbdac613aa88a298a0528e64ea626042cd150a55745153f04494a5a8a292e1ca1ae9591718a4fc288a1254274b11710c79572b65c49593b0ea16c39ade09e5a883126235010812549f9153025744cc97112144a88b114209e2d5310813649b07d16a5d83e92516645c5d87f27c45c58c8ba6619cc584a8fe15c4948317614a3988b8c21020e63c9662d4cd)
(k 8 28 0x848bf94a2c5595845a99525655d3d3128b85d94222e2c5272c6102b785284e8a934e625494041a57d28e0731762c49994aa29552a247c514ac9572b61ca5152732a5ac8f95528e5f4a889e91e2d48326224c91845c5497516227cae87d12e2548d02ca40a2e4ac588d92fa5bcae9524c45389d8b116f4c48096313e5449d16a2125d94a47c4f53f1271614f48b9912fa544e5181099a2e5299123e404be96f3349182943e89b4c466895276a2a9a0ea2c450a4a0b14c4929095c445d15))
(br 93
(k 8 25 0x16f4ec8a94511e1fca38ab84353c4ed8709f5ec4186d0832a4b188715310629c9509513e24ca388f10e1cc8aa620ae8b121abd95913a4c43154d2829b9472c68981d5374242c4949312a6294a7a661572944382a652a9e4a8a95242568492927a2125cc94a6e51c4992514d4cce513604f94d394532fe23cb396304621c08f26c849ca1624f8a521a9187703313e9589ba3e173394528e62122184c55311e4184f844a125489b92307524a21c808b10da4ccb998f4d44349d212898b19092aa66cb98a730e1dca093313e9da4e14d2745293b1062fa4351f33a60c50427d234a42048f0b51fc44c5283f24660c4a9525c52109b23e23c3f8952261dc498471061442e86f1b228259426a20c8f9ca44c8a89d1d42e840a525090d08133420c5cc9b88312a998a78b649cb190d0be44ca509d9423684987f32a60cb88a71422744a88f2a4d7)
(br 147
(br 157
(k 5 23 0x1068f9291b21522d4a1136254669c314e66cd197f05e23c2189d3264ccb998716614a4f84f)
(br 148
(k 7 23 0x16a2844a81cd371452fab9852a4656cb59612f672a9e45c9d17354c1cc5288918a2c45088112a48c8f1061ca3643fa7e47c5f89f027c8f93754ce52664b81fc9d12e59825c25523394bd8a711e1dc5991f17e43813a20c6c8e67291f12a2fc4fac60811e429c7f12e2cc8b9531ae4cccd)
(br 166
(k 8 19 0x2669b8398a49354cc4ccb327aa783f8c0a5689899a8e256504a39b94fc54c8305b07525c8f12b47c15241ac610e9186689d27c555091090fe2929a852a4227acd8468b20fe288a92b22660e6a991f24629c8108d184e510916127ad99314dd7b2b648c584be89716a5bdab16f26e4ad330d193358429d234d426a528650c2a28908974342c24d48158c4d4999621ca4fc998e62621fc4f8baa7e55c9594912e2d89f96321a4191f19c1dc288b10a91fcbf)
(k 8 22 0x668b508d2742742347319a25c1cca516a282ca8399664390d13d10e47811e398d2225591522a610116d731cc8982fa564b979504a391527a4d54f13543426c9e8611421b43b88128e2e66b89523c12e624c29792da5acac8772fe2f95b27ac384ac972cc12e505734cc0e64784794a41a2e12e16c4182d8899530ea66c5304a92e1f49d1061e447a2e58c9f14f2564f51f02746694514e225012949889b16a58c9186d0ee184288872fc48c2820fa5091aca8b51523f85990d22e5cc9a88b9b251c5f92310616a4c4a2a0258c2749f05b2a4b1))))
(br 95
(k 4 8 0x5047f26a22e5294513627c948b1)
(br 88
(k 4 8 0x3f94f28a20c529314cca389f)
(br 153
(k 8 24 0x11a294848d72563651713d0fe454928e528a42498a6e0d92946693122a4949594720c4dd8708a8a54fc669252424c49589b9095bc3f92e1372acbf93710144d4136e8b96328e27a9a9450734ac1d47f26235c1fc2924ac734fc8688b92e58ca29315bc25c6b9060d72ae3f91714126e4aca29312ee4ed3f61c9284d91e408a683f9aea78a08811262244a87714a4c44799122e4fc4b8a899a20c809631365149da521ae2d45492b21212c9294526244cc79631561ae24223c5496324a63c9d913274a293119a3141dcb51cc35c2cc7f13616cb19312342a46689d2c6528b792e12b5fc6b963276a38948d926e2cc9d89499a2a45294712e49489a9eb9923)
(k 7 23 0xcd0a6a6ea78b51132053511347c27e66a4220c224b52a226c53d2b09ea428489e9421ca4ad4922a26a9286125c20429e9a93d47cac9552e21848a92314e49545089a4222ebd85b20220c3a884a4626c2c2294aca7e54c4d88324639535080a7e4847308349427d4514911325d2b50454c89a6258c9d8408b8a7e454908611422d44e9511ca47c4dc7f28a948d7)))))))
(br 93
(br 82
(k 8 26 0x1ca2986f13a1146c93b0b22ac928a71362a49b89511621a6c877366144508871562521da3e4cc978978be1731dc395335bc2422ac438b9af64351f0be4cda316363c22c6f08910e2541388b59c830d90eea78205290d922c25225e53d211dc5089b14c4f0b78a64a4a89492624dc5497f1164f59316f0fe36486b060ee4ec459252ba4c4908909352ea8f96126e16a2746913b3651313521a24e17c1dc6f01f22c8309e254a78860de4345493513621c898144691521bca79412ce4dc4355722ca88378aa25420c379ca156504b785524e4a4d906f4cc47c5f142a990f05a8879162a4a7aa64c4a08ad13619c53c449b208c2d87f12a0ee53c2626ca1e1fc55a6621c49c545130ce16c4389511643c8f9634ec5049b90f226494949532852b)
(br 134
(k 6 21 0x5cd330aa51492a8221c898931dc1f93a23c9a87f04e8ee5484d99a2528f8499161651f4aa87728a2242285d0821d466959156534d9204538b5)
(br 148
(k 8 26 0x3693a13a9983123e4942085528a1fc3e8c107f26e43c37872aa613a8f92526a23cb39ca1bca588f2621f48a92523e41c9a90f2a63b9491653648119a22424c3e84726a3946c88919a1266083d0ad2ac8b0458e50fa2249311e26a6c8a223e5384992b1ca242409350a21266091f03b88b086308812b45392a1022548304598224c8787f0de47cb29251ca23c3b8d91562e826c4e8e54841c85915a1245385b07e1745046111e23e4a95912b4c4a89012d429c4d44a8551b2b1833b7a604275ab13561cb29450861bc5a925182544a1)
(k 8 25 0x692828791f24a1bc4187d11e29c4d85394105a6043e95207e26c6909311e2d8548504672b4770498ce22d4d13515454c2b5494241f4d92042255105492647c6c9490aa424538831361a45d090915204a293708122c4a89a94e6089096a09522a5595309a10c5686d07e1442082d07d154254368d916a594cc9370aa3a951182508959092425f43489b28a22c4384514e09292b204ca942305350811942046d1252125482844245388f1161dc812923a92f28a938204a121222c5494516aa685392a25626a9095a2a65151f08f1565242a9092421b4418691362d44a8ba72819c6090f23e4c41a88f9161ca929090ea408a70d224a4d8cd0691023049516aac8394558a488a3989587e4ec1d45ccab14f54c4ad331162985512a0672ac9309544c9d))))
(br 85
(k 8 27 0x18f129292494aa9452fc9891521a26e95854aae1ccd920e2623651f0b629c928ea998a72fe58439a2e4843e8811722244a97720e4dc5495724c8b0cd5bc4252f08111f0999166c91a4a4448a114a2545508919a4ac4a9215442e697855d532fe4792b3944a45054b2021bc8992103f1ca0fa364990de4942cd4503949286106224c22a5e998d248473013c8b8a11660d9394a2929262b7a6624c16f45d2f25244c9593717c4bd2507e398070c261c8115323e4bca28e52561855708f83e1cc9795758c4a91514a4e84e8b789d2624dc459210621348a8550fa152508998ba1ca3a86904bc72ade4c4ab90d2424549d0979ca454a90774a4b092b06b2b48107e3989508d33430a97a6a2265283a97e3383b8411524248093130e13c1f86f33e274728950c21a4b79490ce4bcb5)
(br 135
(br 148
(br 102
(k 5 16 0xd92e61d4449022643485915a2949d8b514e12b22eb992a55c8f883)
(br 114
(k 7 19 0x2044d86d14e2544997106b14e24a6c87512a5bcc108b2b45843c9712a22555d0539163f84ec8b49c294b30d91cc1724593208b544770810933050113316645cb29910f629c4c880926126ab8a7916292a58d924a132a893a1932964949d1b20b922d5114a3051f07714d264b5)
(k 8 28 0x5988b8284a89650c256c0a84909a3049d2cc22e0c259a2a1d45c89914a40833e3a9452749285988b172264813022b5530a59162d8305152c654c2e89294a514a68aaa484e814a5994d09a16c349631654ac52d532d64e8a68e6605490da19573077142ab84592a0b92cc4d8950821b40c82b14223c2b855584408952024c40c8b327a55ca292529a4e852c4789d5248093124a5449e945172b884ad336542048a8ee1722744308111623c4cc9d15a3f84eaa6163204731012649303054f022c9393a24d494ccb32c616d3b06920c8f95d050a2e2961cc2e8610ee0f4939020814949595d0c249cb31331644191f26205352c41893092966399ab1820f430839ac63022045c96d29a5742a91613a9385291aa485248111652cca8691494c4be9652b21f4c284997223cb884591a575153644cc2843989545cb5)))
(k 8 27 0x2c228412622c9d10626c9d88094a224424b515a27a5c8204e55142d55113d24a4696109933460ab247c1346c901126144ca92f0651b2b883ba12184608a12a44a854c812c25452b13324a2e5311255f44dc5c5090d9424be89b45c26e979ca2249d91f404525610e549c188512ba2542745491f0aa508729954ac5c85499a2d416120c812a6334598a12942755107512a6082de59a924bc5a88f106584b89812e624c4a93b08347c1cd5d4c423e4ca8aa6915))
(br 147
(br 137
(k 5 9 0x47cc14d47511e504604ab9320fe508d90d945c2b52f)
(br 89
(k 8 22 0x3f84f89d2122e4212a093528432902142418950791524c8399091ca1ec4c89b1060cc771290fe2844a8ba13a8a9251954d4604e50755ec4c89f0ba508aba5e1e49884f99a468959ab14229e3b94a0be27c3947f0dc1fc8b1371b25142a692a8230aa68ac88d4d4275750a922c1524581e49d4a45092f2942744a4d92641cc6084c9b24345c83f94a0c41bc6ca5272a922822745489f0ee33453c8b0a53641823783f9b20cca586109d29c2849919a2552913c1412049d21a26c528e510d264ac83126a22c668c106f09e0de1cc2789d2841bc830be28a97841ab24341fd351366c8ce1b24a4a11fc98945172194538ad19a2522349d03129e1984e8ad5642845d0a4a620e552d410c2404234331dc2348326a152458990d919c4d19121a364a285d0da1443c8610a54a49a937076194669211825f82641bd2f326b988d29a6bc2f93729627d3b)
(br 80
(k 5 19 0x8f2924bd092425754127a2248a9450f21b4949351060f24f8729b230473)
(br 59
(k 7 33 0xa54a45c8a922ebf81311a4595331e5bca685fc292198e64594d27445c90a5e19c2f89f1571fc5349094122e1845b30e1bc4acbf004e9991641d730b60e42b88914f1fc3798708c45c3595725661c7285b0fe2e6998a603e3a84586f03991613aa487f5cc1bc7513e5bc978a997e1522d86710c0e6b98b912a294cd86f1ca52d1f03f96a4345f9530e62e4b792f13e12a4490607f17222483334184d90450f24083789f25e47c22c834ec22c7b)
(k 8 32 0x948a683490126a1f5493944c47525e2529086c93e3983990611a2885547345c3048909d2b44a49914a13e5a93b12a3344dc21a3a92526a1522893154c9584d88f17225617e26415d1f2aa2e6c79570948d62423a94b1022249f19a4ac5330ea985fac63487f11f06907c478bf14e06c3f8660e63043a82d44088911e2555314a1d44e8d21883a8991bc29c53453cbf2745aa2e16c25226ab993d0c106ca28a6972182ac8d794e5a44aa3e292304bf15221a394948cd2642fd4107f17e8b87291e4184495326e106584750fa2e49589b2ce55cc795d09c1b9cb15a2249b9930f60bc0f93e1844e86714e03ed784f8de1175fca09292ba59cc39372ae6bc1789d10c2783497f23d3b0430608a993aa49870de564304bf14f2d45248305f8fe30444886334694cc8b)))))
(br 82
(k 7 24 0x14f5cca08e52ae2981dc16640a52a7894a822522cd9f040a5247869202694b4a9e4d44a8b519a16c9e8694c42ae29eb99674cd210198a89b2574c183d1023354f63c52c53d7f30e3355316d11e4183b88691e8984a5331ca44d631614ac4ac0f93d22652d07041b1e26ebfa2e1b25d467d4914945c2b86cac65444d50726253c9f0729060ce9d9132ca4dca28d90a94c51f10e458a1)
(br 153
(br 69
(k 8 26 0x9292923c15d10c7f13644cbd96b1b254d17077172138498525772e6aba6a1314dcb30b322e46844cd910661d670a592609b92694ae64ac1b89b09913c1fc948a24f4ac8a928a59498ae6534958ee1731441b07f1d4144b3033554c38470cd13a08e98901172304498ad1521528a92b36424c3642994d19a2545489e2da9e14e1b24d8abae64c4a68a4a4226e958a492130666cc395529a1d4409372563f8930d92cc2f11312514e2b44a8a916650498849a2e44d3710611d9f0abb4e10647a761294dc4ac5cc9a92b4a4a692122a11e252b9a92a7854a820862d86c91a1fc8b8de24245c95913276514ac85746699f5cc9d88f1264552941c494a9894a1a1a4a083094b45c1852b24211752d351170fa53c9090d0fe22449aba1531a4b509913666828245c993649a9152a4bf)
(br 157
(k 0 0 0x0)
(br 95
(k 5 21 0x1821448094109e264308690622922e89a8862e49087515a20c4481b0d616c5a8a9)
(br 65
(k 5 8 0xb314e224348de1dc8388f25260859a1a5148388911e2d47f)
(br 191
(k 7 22 0x4a49d22e4a41b867274ab85d24a3049a8e50ca398cd1b20de4c89514916f6dc838751026ecc599b26e36e2849e94f2642747d0771845dd5720eb984ea6e0165988b9823f97b2a611c9305f25253c2387729623c8998b21a6dcb3a5e0732746c93514e19c6689513c0932a47290722e17c732ca4d42185489e19c608cd16a26e6c9870de11c6b064c331fc5b0a09351014a4b312616c479b72ce54c9b)
(br 45
(k 6 21 0x9b11a0ad2124990d235170ea09c6697b10d4bcab96709e2842747709b3645c8b55bc59c6f007d13c2759ca69364acd197b0862545486730e4dd4f)
(br 55
(k 6 29 0x2e6b790722e0a1234949a51724c4a29250ca114ac93a3995d054ca78f26c93261c1e83f08111a10c1f9450ca1142e9591362658106e4543644f0a28811cc6719a598509522544a45c96121a61c9b94e1ac47877)
(br 35
(k 3 3 0x1214bc771b25983f)
(br 195
(k 5 19 0x455650ba53cb99514d4c09a313a13ca39572ce45c9ba961ac349bf33e434728b5)
(k 8 29 0x2b56f29e274948289322421266086126244d4b1012d48f1414dc408b30a494d2824849a89914b0c221a548cd45c4dd2b1372522b860a0e1654a45dd4b2c621ab99210b34d54f0a93945cc4b24c056adeb99264dc3e83b93a224539291320f4732ce15953c959351ca304a098b37e2de9b98322659d5716a1ac7f053d4b0371310cd6f0ea0ea2c91e4dc958811666c80a69b96726a41c45c6b07f26429249b860fe1194709355c41c370564bc6c8435bc348be12952c7f0a25049e82f3365ec608289666fc328e52560fe9b8a71122b41f92f24c6c8b50d626c6704d8364b352c8b85f09d23c2688926a1d43f8e6166338a712a3345a89e06048496644c4491a3f92f0a723c5cc330ba1a413c9b0a93642cc5491512a4d43c8e50be364479022524c83b96a50803eb3a9609e599170be0ac9092351724a484a7829e599829a866a5226ab389909e2d47288f1fd9f))))))))))
(br 148
(k 8 25 0x1ca0e6304d924aac9311315dc066a493153c27d671736c4338a8b0a254908bf04c89e514c29ab172204db81f2ae598ac982544ae8a713253d350c264c8a9452422ccbb8950ce3949315728a19c7289513a1845b0598bf19aa795928a4c44a8931dc26c5849289b0d253c288a61042d8610ee484a093d1810dc5f8b30ce8b8198470bf24cc397f2a62429e89eace4c4bbac613e292a78672c659d3b0a887912a4989909f58c1885b0b312a608608b319a23c569830b315cb189936455d6716a3f8bf85654922e614b093d2c64f8b30822243b8bf2624188b87f2ae3645a9212a60f46689526e182ac88321a0ce9d8aba8a4c51f)
(k 7 25 0x13e409b21d4c19631321a4c89550c24f43b89d302424a09530510bf09b55c9d8b334661cbf9672b61fc4354f5045c90927a54454c59a6e9286ca9a13a4944a8b50c22a4264e51828f89e91f1822cca7935514b08a789294f3648fa623062e48996328a8a829e2e49320521)))))))))))))
(br 88
(br 117
(br 105
(k 7 23 0x45d730e528445c6f1ee1428a84993e4fc26e8b8ab2be28c9495b13e9d81bc931ac4d5312464bc5f83985f28e3943090710d13d0994a4e51162b42b4c1135404604a29562524345293e13e4d4bf29c27d6f27a4d45f9725444c889122284349590e51548095d13e4344d47525c17c0925a4a39370c21d4e529c4898a18a1bc3f9451062d227c8920e25c9509a94e51d3147c47c86a261ee27cb3)
(br 80
(k 0 0 0x0)
(br 92
(k 5 14 0x40c8b1372ec1328f92e28c4d44894e24e998812ae24c9d8e51661168b8f7)
(br 73
(k 6 19 0x7314e4bc278b329e4c4304b515744c91853a3e4544b8ab18a394c12de1cc7b8a922a1ca4b89d0c12d49489b45c53c44d412ec1072acc128c4cc8b8fe23e8189f)
(br 123
(k 4 9 0x3949f9172b66089f28653c51915)
(br 139
(k 6 20 0x94ae221cc6ab254c9b9692c651c58d0d107584a08999ca26e2c68f8ad13a4ecb394f0a656cb795340c4a85991f2c6244c512e26c52915)
(k 8 26 0x8927c62a061f42990d20e234a71462742064dca39071126092921a5a8a90c62545d956264b589729e8f83593d14d2be5aca38b5a4691903544a3a1a2bab190716a27eb5a6a1454d4be95150c48c40d311244fc2594327411e9a8ad1761b46114f14e9ea3e2462069a88f8a729e988ce48ca898d12e23d7320e5ac3d88197651ca19554dc26a4fc9f2be4dc27d2318a9483788711ea0822c6714d5fd3308754c08f2eccc8be999246275010da6145347513d29409d514c695329e2443aab2868ad18a8188186315a4ccb981d4d457d2928e5552709f16f1315143a9850da544a18a527a4d45753740c5053f252978a38418b55c51b1312b24d5152fc10d26a13e9e860aba2745d9561b44a96b29e2a47289912e8faae0bf5642885fa825341324797129a125350752943989390e0e6628811565984f829c869828394f0b514e264a78e547d3b)))))))
(br 147
(br 131
(k 1 0 0xbf)
(br 92
(k 1 0 0x9f)
(br 75
(k 3 6 0x504a693514629cc78c5)
(br 98
(k 6 17 0x26e0ce4088326e504c127c438439464a45a873054a9a2d49d94125221c538960f75052b32c32d1b04d93e2a47b93b2561bc5294d1247288b)
(br 67
(k 7 25 0x4e8b540ca2881963494a384ea5616a9f97e06723c40a6a184275410c12c6538274bf15427d29226254304b313d2a6494aa92b21a4a45991345c45c7309117e28c4e90d46c29cb4941262494959170afa82599291372be5d9ee21a61494881a7e4d44089516626a29ca98b314220c5193e9199622c4c90f)
(br 55
(k 3 3 0x26628c538a1)
(br 82
(k 7 26 0x2064049e94722e2ba45d0f2524dc19d0d2360c6398989b20c65193513514d4349b92928a7b83dc7d2041065fa5621a40cbb08f25443cb309d15345c4a4bb06722e1e8879461528685b0922544893e0f751c5d91f15906327a2243b8bb114bf1220632fc4d8a30e64ecb507522e879314944dc81840892a2e5349b8bb21a1469a93e21a5a84f9174a42747b2661cc2a91b14c40ca732c3f88b)
(k 8 26 0x51cbf09f2824188f2b653c9b9530912cc918810e64545a88b14629c898a109514746ca994513e5f48694551c8193f2a647c3995d10343c9b9791315f45f54122e4f45aa9a14145c9d90f13e23d690f763c22e2cd4123e8987b8a722e2d4b484f8fa504c4ad60b52aa4fca2a9a435230479ee47c65492886a6e224a78aea624cca9892a2e40445d3d09524aa2823d17454434b996127a9d92210224a8693d28a4ec00ca70631cc479330a290287898a464d80fe2983f88d29c4792220cb3564cb09f9ee1968b8e54a424a45ca093316a5cc16cb994e4dc91847a522ec18c4f97e65853a3e0da28c998832e647d1304eca709b1ee8b8a0a7e48c898538a913448c5f09f266d39291423643647f0a747c5d996534491230a74dc4587329620c9787f2e655c819291422fc8996626535))))))))
(br 105
(br 137
(k 8 23 0x4ec4f81cd2b3141b21a42692e5043793b07327d170d61dc1063b8ab8a63dc1596a0c145c5a8c20ad4d4ab94d23e4eca28a32625c83b8f71122b4409610d65142f8ab28421ca78e60c2438aaaba1224b8ad3dc17d6f13563c364451354c45c86c9174fc5649914a22e4f93b0b91bcb309716a2e4508b31b21849f93328a54498a5e0b30e61e87713a4cc21c612464948093107713e48c9b83f0fe4cc2f95647ccb04fb9a63c5055719662c5594d2462ae8f85049a93e9b80d49288727da112e20c3f92f2be3949997626a83813e2ba9584fa6a61c28d4f4ec5987f12532cf710d1962ec9988b16637895ae62765c89725e36515)
(br 92
(br 157
(k 5 13 0x24a8ba3e46c9a93f08343498897a5221e8a8a310d3dca717629a53d2b)
(br 172
(k 7 18 0x4995758c47c568929b214e8a856aae60517434aa9732ae18c0a85b0ee1cc2a92220e7b8554d92cc4dc7b89715657c22d072665d8b1a8e1262a67ba1e16620c9f94722e43c1e89114e4384dc538ab13f21cb19672668b95b1662ec879ca0494bc4588787e0c64895712e1c428a8fa8e2b629829a6e14a10e9b95b39443c9b97621e20c4b95728e4dc4b11f25e558879661ed03)
(br 139
(k 6 25 0xa5a5258cb79ca4fc1e8a694a654c296d1ee3145f935171554b092b28e2de8790d0ad45447d031662522c891)
(k 8 28 0x13d29e22c252729262944688121a8f84984a2fe9893727e1f4c294e12953c98a5629e1325c52510e4f44944588a2068a9551354343d94d28e2949497e25e3dc959574cc5444a4252a79ee4d52b14e244544830bf4dc25e9a98114a554af94d26e4a531142204a38e55ac17e568a321a46c5d8912aa3145c49498721a25ca388b27e554a597d26ea2886ada21aa6af217126a21caba5626a81ac247caf9472fa3649f99529a58cb593713a26e868b9a5609452aa22de9989aa5e46c408a2a5225262886a2a28ab6a0e25620e7295729622ca68538b225e41cbb10746c1cab8a8e262a98a52aa13d5153f26e1ca23e8392b10e364ab9254d48a8f75a40994ad452de2fc6c9470a740c9991b06d4bc51937094a4a8f84590354c40d3f1021ca25e818a34f48a87b43c53c4950f25e4fca59371025344b8a8a1a5848a96d27a1ee9886f26a40cb3))))
(k 8 25 0x26e1967b84085305e4ac978cb28e12c5193d47c9988fa9e5c43698a4fc1cccb32e4f456865ac257c4c93b1374bca701bc9f2045aade1eea9827c658ee4e8538f72cc1454f44a8ad47c959560ee43c4e8f749424a8f90325c264458b32fc47cb890f13221c4b93718a8d89a8a9ab21029889ea8a5042789324a4a49f85ea288d2a68793110f2b42988ba5627a729351cc868629295144493b29c5692b1ca46c8693522e24d1f13a12545c8687d19622e4eade1960a651ca088b10e2794608b93e62a9622e21a2523988722e46ca383951b40ca71465a828c9f1172cca78ae89f29ca58ad3dc1121bc3e94126a434239470563dc494cb27c2cc832665d8538f708b2d48b8fe23e4b84489d11f27e1766595d12e12e8193e2cc8d91726a5f94a08692e5d85d90e2fd07)))
(br 98
(k 6 28 0x9e853d034c4b09532ae1dc439332766591528223e9584c4929ee5992f30e3049f8752be5bc9d840a562645a8b314a24c9ba624944395343c8d92912b2ac2cc95a262de46c8794d20247c8a9292068b8e511625c838b9)
(br 131
(k 3 3 0xbf29e44c364b9)
(br 75
(k 5 15 0x13222c9993116623c4d89289922e434d90de2d4518a70e621c55913)
(br 151
(k 3 3 0x349314ad3b)
(br 139
(k 7 29 0x5bd5528229c1369991e1cc26c752d254cf714a50c9b848a5626623c830f74544955f09b4049e91f08da4a404959612a64fc8f94d2be4dc9e8a526aa78bf054a365650f0cb27c1ee3390f14e5987f11608693a499721b294903)
(br 83
(k 6 21 0x26a8791f1264dc309812464cc5588d8bf08751446cb515621e4d93308a8189ba2a23c5982cc49a2a4ccaf97317e604ae9ee9892932c5c88194a434458e5)
(br 67
(k 7 28 0x26c418bb26c4791b21a658378ee256ab93724607f0b51bc9fa1a53d130b0996c095f113394f704d9ee2ec32d1324a2269b95612a5084d931364254a90f727c4549ba062268f8298bf08697e3647b8fa0c62a87312217e3787f0f744c574b51ca2a4a50494cb15a7b8304519ee1fd6f2362a4728a11b24fc4f93b20626cb321e22c4c8b9)
(br 51
(k 8 24 0x53d252fc3993314628443c23d2504da1e0de26cbf14d184a08731762cc46c928b33dd311030928de87829847cbb1523793e0de7b8298f712a2445493f1dca532c2a4a293721a204518ab2ae24c3993b1224589904793625449a621ec3a8692524ac2fc3dc951dc4e84aa1a658879463043989f14222c7296a05332c5990d0d2394458931820f4a590302d4ab2a48186d13222c598e521a4d8a313e284ab8bb1fc21a21a454911761bc408b30e60c22f996266528369333044c89f1168982824ac9991f0bf4fc535034c44f853d6116a46cbb8f743c27d2913355c26d0d32c20221e5f89f891a06624a89252be988a3a822ec156869ee4a4cb09897e9aa8a13f29a0ea8685f0fe5287ba564a49a88b16a45455a6e10d13e23c2a5330f762c3dd5912b5bc23d3722a1ccb89968980d44fcab0b61cc8691309a0fca912a2048f88b3047d)
(br 143
(k 3 4 0x51ca50bf0dc3994f)
(br 92
(k 4 12 0x6c83b88b114d90da8697e4fc5093b10228c728b3)
(br 35
(k 7 22 0x274bf132304b30d22044a8e50e628c5a8a127621e5acaf8a326698a564d42f812a959ee4d47f246106948899660f743ca52064f443c4550313e4788189f21a51491ab216f3dc8193d0f723d251312065f83dc4795905e4a94108214c2f8a324a2be8682ec5185f262364af90f077244f70aa1cc6f0f717614ca527a2cd3b32c2fc958e528e57c5a8a31424ed4f)
(k 8 24 0x1762a44f9ee43c3a865a463641dd03141534504a68e52069985d90f4a41dc5308f2d42760ee5f89f32c298b54ac3f88b0d927e11e1d49a91e2942484893e494af8ee28c2f93b1022ac1dc73039a2a514af94d2824ccb987513a43c409ee13f1634d449933244a0a364a42545f87f10f27c948ab4accb4c43dcc101325cc40a9e4ccae94113e28c39a622ec30957182284f70de5982629293e15220c1b86d2362744f89d88f0754cd0d32ca981dca913e4353f0f728c23cab0bb09c2527b854a6a12a608a12ae4347f13222c27c1969a92b2a48697e2de72899a0629627c4c88f152574b98312ae1dc509664d83685481983ba1a4d83f9261594355f0548fe5582587f17c184b309b23c4ac9891512a53cbb32d13)))))))))))))))
(br 107
(br 82
(br 95
(k 6 21 0x24a92901112428492863354115114450559172202524910e22829881dd0d47c47d4d09d4a41328fa6a21a495210a945c34893)
(br 143
(k 7 22 0xd20d65c8a10a134c4889308b2a46c8909122ba4a4ad0b51729589d15d15d45c1528da4a2365a9961162449508120226a4a4ad102124498870b65bc429122c6de85d08b64454845af6908aeb0e0712a5252ca2524d4564b525e2a42d23ba42236808911721a683a1a2ba2ba9496909e916c393515d5449889790726a5150d4ac14c2053d21a4d4a48ad0b65385392b112144408710ba434229212021f457529254bb)
(br 151
(k 8 34 0x1b12929494328e5f4a69352265ec959a1149404ac84ac86a82b4850b32142a897909495d26a4496a1024ec8392b2ae3887294e244bb1724949881dc4494303b1a4838a70c610242832a562bab484090120e50c7114124c9889124a5d8948e52e424d3503a933394498d30aa244539a332a5e4ae9252852105d9134ccd9050a3628225c9aa42564899311325689e8338f70a22843a8d91222d4569311063acac89b202484850851dc499660b5504448d909e4a44e869a424042d87745c03e8c63d8872ec4488d0ee13c4b8931b245c3792a08693a4840bcf72ec504eb14152448931163404404d90b5226728a49332ee52c489212ce5f49a95b1b24dc988b51d616c46a362648b82796625ca910d1352cc489211263644a83792514e364488a12ec2425d9690b34f44b89915a234810b32a4cd08516a2a48f)
(br 89
(k 6 23 0x11637abe39422cd91322445a89d10a2644089511a4844887b11615c538a12de4a44e93126eaf8d934c34c6ca9605390a5bc5a93126eaf8a92363acb90a11a6278f7)
(br 74
(k 6 19 0x959762445484349aa66564948452a228498837a826597634aae1d46c8971524dc808912623dc8d90d26a13c379161a622c2fa2e2be53899)
(br 71
(k 7 17 0x2a4408e50b5484a095d0d325c3389111b266262319ee44c998e52be25c25cd348446d370812de92824ca94340ce7b8971b257c365131263b84cce54a4cb05a9334846c9252365fc3a8650ee45854a0e242568458eb16a24c488ad08319d17)
(br 92
(k 6 17 0x2a2459caab94720e564868eb2de3dc4c8484932923644853125d5f0772d42d8908a12624283788545c5448b8a913c2d535)
(k 8 28 0x2925ccb695914224ca2961102276a09791d62e6998499ee0a948499a2646c34d170cb56c32d370e51472ba90829a365dca29132660aa4982992ea189b91b22e808548f74c44c854c8995234c909332a2929070812b44d48b8a115a34ca88bb33420454811a549292a64e8e51260c42b83d1122996314e18c22822c690998ce5087112b4ec394630ee2ae1587b13b51c4a490a0e2665494513344c6c9012622422822043d9169282994e5d89905d8854ec685332b62669b8c0952266574a086329aa18909d644c4f54728a404485311214942ec9b961196a49070e5242674ad055cbb10a9085312144c80925090a26604a093b2620dd2b29241c771bc2529995d0e2244a093115749559050ca992522cbb03894155cb28ad14234c5f19618c758f728e2a45395933416134c959291321a4498a14f4569252c6274a58a90b522d1757c2043e86b1061943184596a19622c77126202549631d652d0d))))))))
(br 148
(br 64
(k 8 38 0x19a509151b28a94927a514838970ba1dc4397f2de46c7b84f0d31cc9a86f23e27c908a72e41943d09316c3346b11f0be4d42786f0f725c3d8c20e626a6695f2822849909319c3a8890732542e44ac8b93b1424d4cd08b22e8f89f14e224ad099925142668921171cccb0b90b925c9d8310ea2b4248671122344a9ca06227c809b72fe2541f8f72361a6594b323e13c8a8ad274434538930621244495d28219c4f91712a484508ad23c5041064e9ca2e450c9b92f4cc514cd115284394d913723c2e54914e11e9a8e984129257cbe94b0ca61c44a3e1ca928a091f112254538a6a662664795d434bb)
(br 78
(k 7 19 0xa496528a25c2085f13d20229c4490d2ed8f04c8f724cbf0bf364a688b8b547c2fc9f16516a4045f9315642d49289f17e2a2ac8d92622625983ba2ad0818424c4497627c8a9632b22fc208308e6584809311a57d0988551c4270bf2342eca10770b5564a29151ee46ccb)
(br 95
(k 6 21 0x499323084f22a5645c9351172340c9b20f41892121a2964f84911f1ee22e4990d20246c599213342e47d0753ac2d889)
(k 8 26 0xa884d52134c3889aa6212a3383ba021722d96a06f2d41125a9324585a9661a65082648b24c2da5aa8223e9d8de604318892b21c45c89f2a2404479a65a88328624c508b35f411621c4789334c2649514247cd90329724d48d08692b544249610713644d531282116908752022244a89f25c24c184a89313221514d49096a4a826a499322d47b87b22c4d49f0611212e45d09913e4ac908691d42d434a1a0ea1a55909d8752b222cad1723641388b9261757d135234236469666685c84dcd3194be9590aa1743e9611124843a90111a72825412a4dcb54d4378d20ee16c1f87d224a484595a11f254929420752548f05aa42454a5951262514668d9112574568a726697837a1a0d22b4e513524a5f42e93115a1c4b9131564bb00d63dc9523e18c6f2d45389b11723c46893166284284d90be27ccb))))
(br 154
(br 58
(k 7 24 0x13324a254a08632843895921a244bb15a282494d912e16a459170869692925f44889326e3644a9762848ba3e03d284811322b2244b309712a1ca4786308f1dc2f86923e204cb0cb16a2264893e0e22646c89f1669880a489e4593251c9791f0ce6c96f1765f81dc9592a2fc8b84a8499025687d11a08d5048b27627c27ccb0cb29c45d1f11f2a21c4489312642428f96f13e1362886126223e26c911665041dccb2d4cd)
(br 76
(k 7 22 0x8107292e5c8cd0b912e4f8988d24ec08a66a3e0ad3348b023e3999a308890fa1a4278510e24a8498c21ac538391b21344b95a1942e88d0fa1a4388ce06f1ee224978ee22c4f96a172494a111f4045ccaa94b1ee2b4538729261a4669221a619c4591e1250f650c8b845a365bca392f3648f8459d65f829646c8b92f2660caa097e404d923e1cc728952ae4ec5a88112e24ca9)
(k 8 27 0x22e27c458a92823dc30855cf72761ac49966404448298a908a404989512ae19c7b8970c2574a090d3644cc2452b21a154339912c2404a8845a2a4c424d2525e1373648b87746c8f8eb2fc4a8e50cd11f2a4cb02f93323e16c9283f2e4458710ce25c8a9752b24c51f11f15a328550ba24a7290d12a4541dd3311f524bb08f9724cc6b0ad1ca2444b8cd22a2548b8d31bc28445837a66808978b1a4a7b88f8b4a5e44834890972394a70484998830a9284484954bcbb1164044ba8222e2e28f8d3362494a08cd1332924948b89b1ee2242eade0924a90136422c9f03dd332921ad2f0ce29c364d313e22cb30448d92661744690127a58c1a9170ce5497f0e624a8f8449a624c5399640854893276244a486914234c504ad0bb29cca97908d9763dc4b90d2821a4698a12a22b42b52110d454488ab9169980ba5c949065594811164346989b494395170488de1023e99615a4f83097e19629c4592a478b5)))
(br 160
(br 90
(k 5 13 0x2924ec6691324a55c34c8b08a254728a90754341c88f)
(br 64
(k 8 32 0x13d15517d2114e5f4a5965266584458a1aa64dc4f51b15225655d6f018ca113a7283a8aa1744486519a09d112484a12a4458959ee254baa1225e8384bce53645bd0109d2563350d2b22ea46c4ad0d5145153116504ea5ea297f11650cae95344c286848a73825a43e96d1215fcba855116434aca925d84589345c13a2f8a711625c468d90d92644a8af86f1522345099a14522c848f724cb307293728a54cb792112f4ac1dcd9236194669769281cc45c852621ec4497512a6989d11616c838e51524f890824a399422242242992e378d314e152468908d327419a6993e1ee27c2d87324a46c3f32c0ee3783a89f2661a42a877284bf85d27a1944d83a89f224758a712e2544585f1a62122da494ac9090d272892a9225c4489509d154284d90ca9789589f22e6688d13227854c909ca5944854912f5144490d2261763a89511a56432c7d0aa28a9293113e1528b8509b22648f)
(k 7 29 0x9296f2ba22c9892b22e2642cc9f25e46c32d7d2921bd59262654ba95516f2149e967117334a19092a25748381668d9329b92f0934ac0a63dc9325e1bd330b62925f4eb2fc5644c86f1161743e86911e2242757d34c21a5992b51432c9508d1965084688d97e4ac4c4cd2b44ac5491b12e1ee8992f0a4a4a7585b1422b432c9522e19669a8e12f1bc659472b22b28b8ad394908bb)))
(k 8 27 0x17e22eb28a112a0d31512cca4ab210a3dcb90c223e808a10459722cc9310d14b45ca694528e19c3ad1f1453dc9797e126214308a12025744a8d344c44d311171ee5f94527655c978eb23e1ac869130e625d59126549320c0a4a5c9171122544e8a92c2404508ad0ea2d4e50bf13128e5ca561222d45c8a12c2254988378b924a868e51a4534c094b0aca9284859a6255c4ad130994042650d11e29a8f89ea8a1ca9290222e12e23d3332c4357d236454908bb)))))
(br 123
(br 117
(k 8 22 0x1073049a895152a493e5549796328e5bc5193f4ec1cc8b9320e64f87d1224dc3a8e53045d92329c27cb91212944fc2049f0ada7657ca725e48c3f99a0c525226454a924d83a86926a22cbf0812cc4351305c8811dc3f86113a3944884d0b63048d28e2a4629322529889112a2cc5c9610e219a5288115a5542a4bb16713257ca496127e7288d92525e48c8995327a45c599571ca4549d9311724248d2424289b94724258c72872a2614a568a70c12ec839261ca58c53913132524aa89114a2ec244b315a5082344c8d22cc44c226409662e47725e2aa4289294a1722554715741c204a112628e26a59a6e4a4d3)
(br 105
(k 8 27 0x671cc65925125102468a0a4613e628b515f2ec132598a750427cc10ca2548111e484205550d22ec628b542426228a8492521aa088d15f2ec5a8ba1092764fd410538992aa2745a9255047521a3788b9262a65246595513a2d48a8bb26243559045c46a1210286a822a84093f09f44c469171261fc5091524a434ac8959964bc5390707513e284bb9666686695a0992cc869211822ec4a8669964884fccd0ad166ab8c11225643043351730e28c929331132d4ada760ee29c6f12627e6c8669612822d49e85a8ee988aba0e10213c9e83fa565142053132c2445a8a113247866a5e525351510555345d9722762de4fc8395f1264bcb699a15a539590ad13e5989590e0e60ae95a6e2562e53111e32d290188339664fc228931469585995a12b16a8ba6a1969084093724257c33a760de4ed0d07f18c45845a0e12151c8f0b911eb18a712f2eca5)
(br 137
(k 8 28 0xea2344cce50c66087708f03661ca982f2a429872a2e0fe848729360929ca608851a42843faaa2545049293a26a11a3f9220509334fc6090226a4789e0fe0eaa0abe0a91224095f1bc504bb01d5412ba4248a92532c2355f20e20ccd1162ca57c9f1311212ecc515a11532c99907106184348c12624844589f2d426a13a19d212a24cc849251422a29889992521a3a85188f27e488848b52669b81d44ba7ea08242728deaf9960de6688b12b2cc5687f2945c899)
(br 101
(k 8 24 0x21c3ba56564a697728e13a21c9b14e09e7283b8871223184f12e6348488323c538b309589b2ee5b45393321a4f46f39428218a3795127a95a7e0a72129fa9a5642e69d895ade8b825684a7ebf94a21212a528e516f2629a8479664344fd151d41068495921a4943b8a728e3948d87e2c651c9b89887e43453895a664548d925334504256668ea3f89889f99a454ac9250a945c45c48ade1223a89b1ca4689f9460fc9297f2ae54c998cd12a958a083f58c3f895aee2cc1fd6d13f56458d8b09d936b9860859d412669fa8a1ca9b84191e45d290b54a48d94a534119592924949898b2ee634bf9710a129cb195511a2442447f21245d5f09105053124a46cac91726a594a919a544388a71262249b94a514349290ea434bf)
(k 8 30 0x294929531dc4f89711657c1313345d8a3112b189d13122c3885513119a5143e9330c22242d89d0d24d92115924a45486922252122429721b25044d83a9161dc34828a1a4848d02a49b0aa2245688b92222cd94d44244592b1324984e8a92124d49e8548a248498891294bf07505492b5dcbf41c4a44595f21c0834bc8495320e3b90218128229c5f9765f9070de5349a9454ac4487f1222a44b89d15a4c45c8632462344c8a32663949f9491b29b8348810812e4bc941266424468b19b245c508e53041a45296a12b26c5689594a4d43349309b5144a43f09a1dcb305152b24a4c94d2ae1cc4393b25e46c8a8b92422544ac15295a764cc4792312e28cac8691164fc6c94a2928b8e50992ccc5)))))
(br 117
(br 131
(k 8 33 0x11eaf96f46c9b92f2a217e4fc3f92f51c909825244d48b0478ea4890113544c2fd1f08f9174d4a28a32264bc9f08d5344c86093a25caa8a090a45445c9090d2ba4544b8934a418c548e514e24c4f97608b8a724cc10a74ec5c8a31160f45751f10a2644b8bb22a568950ee282101152644448733022ed4128a44c9792122a408bf23e10147d293141769094921a544458911ca2b43150110a5289a89f2ba25c4a8a910a1dc8691b23e534948a51764545c96a22e4841728b92123e57489a6a274a2872a820a551cc52aa4042e4899324542be5aa1a15a4689e91f0c623e9090d3044a890a52698484c12844a45288f8949762d45092a1722e8528a1252458868c5264468bf12908b1824d4a71461325a89aa2a54c4d5172264f8458611823145d9331423184695212118a8b98713240450933204cd)
(br 95
(k 8 24 0x27c58c94880880a529f8bb2124f45693147c46d4109ba3eb985395d1769a8404775dc27e4a4929351768f977266b889baa613a2ed2f2e44e91b10e20ca18c112222c539332124f49892522a17427d3525ea4827c3a8a547caf8850834a4a993325e48ca0a422625c4a197724613253886a664bc0ee9b96328618c4dd552a652cb792f2669a829d1f4f411a9793750412f20ca4ab21069a8b1a8229c4d46118226e48a4a26a8a8b392517d47ca995f4842144fc8b21c24a2425391550c9193e8184c52f236484ad9432e65249b8a483d29421c9115922a5cd7709914a8f8264832665dc48a6a2ce4f88f891a5e4849a9765489a94126e57c8693f13546c9086f29a1222a4389252949496627e141274c995d17650c9a88f99a2e4488c143448d092664bc2648695d0a61f48495322a184998a52821fc8d0bf92f0e24c4ad842a865cc6083f20c9b95304490a4882a68daca4849a93340447c9f2a547)
(br 70
(k 5 10 0x538cd1823285f182598538a623e4488b90609d0ea20c97a2e3b84b936182478a5)
(k 8 34 0x5395a27e09f1d46685f62c2a949172174209452ba4dc4f52929c20c654d44a50d1290ea298868c20a327c6f04fa7a5754d1351f4c1045a523b829ccd26484827c690823344887109f274308931121444d45d1722ec14e2ed3540cb509f1a64b82e49918c1762244985d13a244508b529c4092a0772ec488991122045c94a1311dc90880a524fc308953145480e62b48193d2fe6094713e1fcaf895266538771a6294aa85399a07f2944f49f59c2fe2b44d456ac66089e922102a3869ca7334528294833151f04184288b24c698730fa1fc569032ce27c4494e434508b50ee2945484f99a55423c4fa6aa0826a4f8cd5045c8bfa522444995b2aa13e4793714a314b30772524dc8f8c521a17c4187f28214e314cd11e4c82cc9f26c4d42e49913a8989a840a8e2b43344c9720a7594e508123c265030911a44f8668910e2274849491ca1844789f2d44dd2925d17))))
(br 89
(k 8 29 0x9f1cc5a92e196488ad18a12e564c521a1ac3091524a24c810772762b4508932569a84fa96668bf45c13e898fe22c8d86993d5b44ecb694e12e44d2f11e26a5c8244cb21a4545a88b20229c9793324619a9d8831ca2b4b692b11e25d0309125e4c82de5fc6588f24220c568bf45d4109f2642052b0a11b297866a7e49491893424060996494b795b11646ca599a8b88f15929cab97f26e4bc418e52562649da5208145c5a8a91b2314419571161fc5c91315a4ac9794a26ca2931)
(br 105
(br 132
(k 6 18 0x9097d2e225ca29370d632c89965504528a723e22cbe8a09422443f83095a2e425d4d1012d4468539820cb504668959322e571089a824f52145c2348f)
(br 131
(k 7 17 0x25e57c9f8ad0c226451425e5da1a394a70bb4ac4acc514d4844a42b462901564468a51426051707310e3785394505395a668458e50c25d9210b921c7f072a8a478868cd11a57451d59304294b50bb50423c508a507755d13)
(k 8 22 0x75264458574909221a43b8988751821841d43499a14a4a8772029a89eb0a09f122668772644d47d1125384947544c22c29ccd23422c5d8568ee5c82642e99a48c37a5624a2d50d0528a68820aca70d6172af94918a14a6585292e0b929d4525614a2b4609592343b8cd226131574990a74a48109f204753346c88725e2842b40ea9a93e60a2613ab6849a52069334771290ee614b089d112628669321133346b0992d413c3b9721ca24456895093334a504d4608391d42e8813422d46288944c4c9494ec19c19c5aa263f8b88b18b92b26689e94121a4949b98227e9d89e98a1f468c3b90e19a2544894a060a3e668c53264ec5313b46c1843b8b92d41dc4f89dae66584fd3b5844bc8929c17c3f8608c544c9e8a524a4549486b17229a999494ad1704c9222b4988bb2521d429448a424044f82f21a1944487d0ee44c8f)))
(k 8 27 0x11a4f89a88714e10e5297e2d44a85fada0ee9988a86e15d2fc58d252665044aa6211229c8115f25c398548a726c26d1b0bf424136304668a910631472a6627e2be54c508cd25620c8689528e3953329454d1f2062125f84b93e2824692509714327e818572ce56c8f90d4d425c8f45c0815b49a95126220cb187f3348689f146394478bf4a40672ce9f8a720221cbf12a27c27d292aa24472a8a23e23e2e29a91524248c419552566691b13d2aa51c4190321a4d492a8214eb196d28a19a948848fe22e47aae0a327c55484a2e394948a694a23e45d47256282a2a6e27e26a9288f94e0e51ccac89311a51cb393d19a99a760999412aa13e9095915f5053313e5f449973286808c10a5424304911ca4dc57d2b1815bc92a2e544a291526228c970158771361044788b8de1f49b8c5a821cc27cb08ea2d53f2a29a846ac61fd13)))))))))))
(br 103
(br 139
(br 105
(br 119
(br 102
(k 7 22 0x26e0a23992909f1412b452d290891a41d48b09f3144b9021024a54712926a30894a824dc4b8a52b4b589f0d622cc08bf18a1949323e14a4889494e2529082ea4ed412521e49095a234c08911554d462a361212b448972159244710b2a524d539)
(br 132
(k 6 21 0x24459aca58c7b9851ca4f49ba5e51c29c204b30c34353312e28214a245373145f8292b294a5551b0710a53654d08318a2b51f099122554a68c54b49c84ccad28e2cc6c96b122308224a518a4b44891f4842b4b9)
(br 137
(k 7 23 0x9b274868b312327c1e84f2ba1566c87315a156296234d90e69a8971352942cc4d89d0e2294a697213e2e51f0ab21a408cc8b8a4a564a69812fa1ccae92f1328c89c98a1669083c8ab30c5845c94b1322b2c0a5a25a2726ca8214a43485)
(br 89
(k 6 17 0x274b10d62ac8d92d13226caa82446125e1cc9e88533e398791365343784293e1c4a08b12425287b16f19c4d52d0852e53b0b111a26883)
(br 141
(k 4 12 0x296574868a514e9d9621729a92d242504be929)
(br 97
(k 8 21 0x10a4e412a949020e6559352c229c308a7881244294a49234842453309317e2547b08124248c4189311a2641d93312216c3d95a0ad2924b4a3a523149c95d266a0855ade1562e42ae2824844587ea597b12616c1d9a70a641c97a9e4d90d16f073564294ab54c4d49093911649451d612464b4b7852936156bd8ab848956a9826cb94cc2e455a1ab188f85c91521a5ec55ab253ca9962398eab89190d24e4204b10ce27c388c50912c65c8b89612c626ca506295658c5c9160ea3157d0b09332fa2548b17251d4d1351b44d4790558ea908568294732ad410951728685290d17227c3094713d2b49c8912153b)
(k 8 29 0x172488990ad26e25c810bf14459d290a522c3a8830a53142fc710b9534aca7230a1a5a4a996f27a2043e9350b89364884bc9b0fa278671591b4ae84d9724541ec9726e0f65f88a8fe26e3584ecb947cb10568429225c84897e1f42d86b0971c42e49b24c14a5883d11a264969350ca2b4869372ba4f84885888d1324e9350912e44956305b1c44e45c8c21023f83d22a25c4295612d27648d4f2fa6244fa421624dc86a820852e4276184b9102172a7a6a4e4728751062725c44c8851569485c8e2242c094d13e50473)))))))
(br 123
(br 137
(k 8 27 0x2542d85f24a13b26c3d8ee13a2ac9f0fe0fc1ecb30756642ad8b12d434b106125a4c85598a04d9629d83995653c3f8172961ac4188d122b985699a09b4ecc709b69c14cb903f5fc13ed389db7633890a860c75044a8912c22b4968cd21a2e485085121204a505847b2442cc9d24a2144690d18e424a088927651c3487d14a2e4419b202a8ee204b11cb1d49a8950f25f44f88519a282628a52425349706c902434968a51664e44b4952422822c44a897404b7)
(k 8 21 0x2144e96726cad13b10a5692653c204a52eea186d25a484489365c84049b0e2584908d61323b84d93e5045585689d1222125287b1591592149928225e14f21492a52101205413344cc504574ab59c9f94f15a2744c8b61412c21ac8513653d7f14d2522684f48548c52c459412521ec4f89d2722549294f3642445283899a21aa086689a5354315515a9696610959c4e8950be1ec6694f2dc53c4894d1062b43d9012c22024f94116e132b68b30cd294195090731d4bf0b312250455a6a1b20be18326d0d2c24d4a9a764b426d4f16629e488978f62ac2685b202464b1))
(br 131
(br 132
(k 7 23 0x1410504e51acd91864349b93929e4b43b89333e5b8a715619442916112488bf0f61322051b13614a1362ace510a4e4908528992925e49cae2694969852b408d1d4ad31c2048092127222ccd1412464e48688b0e2604969652c2204535212e2aa8b293d25a2b4c892114d5c4b90850c729cb192d08a30c5f8a52722e4c5)
(br 137
(k 7 23 0x588b14cc808ee5589d16e58c4183daf62d6368650994642ad210b926c628235390de364b58910ab4d4909ca1366394b03094b2c45bc1dd4b28264cab16e4845c8c74b4162254ab18a5c4908cd11a20c618c71d42ac5b93725e5f4628c728612aa08b911a4849a9932e2404a3890986574669022021329690a0ab2bca5)
(br 102
(k 7 17 0x5591a3c8910fa2245f8b91212b44046d0e20ab2447521a0ad0fa3143a9552ac4590226c0692924f5014a45f90d2aa244850a78ee9a814a55a86174a790d10146ca996526a5784893d2d223ec084090a58c3491915e4a499)
(br 97
(k 8 23 0x13922a5bc3d87728e25a26cb910a29c4982149b2b44a42c48b2821f4951490b12950d0b924457847caa9164b4908930b62bc538ad25e524a08e614e2465698e31a10a4d89316351caa85398a1ec5c9392f62445894d1572f666c639162822c45297b54c2528d8a51395f46390d2bcb9a9e2e69a8ab254339331322044895528e2c6bd96f15a294244af04592a6c8bf15729c55c99906524498bd9362722ae39a5a1562bcb08ad091294a090a09922c5e4ab45559)
(k 8 30 0x2c44d9412ae1412b51b2ca564b194d2d617d46ca0a02394af09b4d54f0b14cc9184a90117426c83057a9e1cc429222ce21415ab3972066c98e51064c8488852b21648d86710664c810e518a2d86b07f10a20d4b08aac61225388522c404728729012b42e4c50d652c4848111620c22c4d9190d246c4e8c5244930911352c4bf0a59724cc4c8b109922c729012822542d9230d65b8629471222b4ab0832364dca592126a46418a5886b1362ac38a724347289128252875)))))
(br 137
(br 88
(br 108
(k 7 22 0x752ccad0b926a3b85316951c528174564955841a85327625cb94d4388750973944187d14a9c83ba4a14b5c4ac92d274cc85853909dab2b9a1a1652b45ca860e512a5794b132a78a195d17f5848684a90d2469c94f16e4ed370b2a724fcaea322ca1f49d89936a6044e8b0b2a49541)
(br 143
(k 6 24 0x2761564d4c299913a1bc528c34e45b883061a72205933564d4cc99f2ce4cc33963534369234344342b09ab162444195a0ab4e46112e102358ac9355ec1dc72a962b29683697b53c244d39594941dc25cab15a314b9)
(br 128
(k 6 12 0x272504629951222ba57ab22b2b989c8af244caa6a0ac64c9ca4626a4dd4b13960427e2d90d09f2bc4c8c5282b2897)
(br 75
(k 5 11 0x13653c4195e24a3db622663898b29627e504a59392fee593707712f5946b07751c504ad)
(k 8 24 0x48c534395652e60fa998c34e4a192f1652b29284ea821ca528b72ba0ee13e48a6a16633814a2da6a4089193916e5545541dd392750d09d21a368558368d25c89aa6e0e5564348569392444e82b8530ce2a84c83583e1f46182752f2720eac087d07a184618a62e4338559224656514129e4e52504193630c1e92a314296245592d2184564b31864646d16e296534c0963165504aca669685589913e20ca08b79360a6918a0a6631e9f833a962dc7f07307a09f1391dcab07e244a793312f19ca197b56450c271431bc418a50a689aab29d9372825e43581eaca1ca55a1a091564398f62dc1cc14c1e87b0890fa399432ac4e57129e2dc5cd252321b42c8835ac2542543886b1062944d94329e5e4489ca1580c89b0e62dc9d0831220f4b92bc9b15e294ac9630c6164ae96913e48caa9410ce52c4ec9192266427d3726a15e5c89b87a1b40f44e8fe20547)))))
(k 8 26 0x2029c88121224425472a3230c928c515a21458c952aa564315094dcc189b2324bca593910131c4e9250af12523456a8e12abc82ac854cc1654053b5842050d50413a15e7289d99a4948d4844e49088524a2b462a3e242264b914b0b315a8492f10630c579252725ac86919172244d91411372442e8b921a2cab08692724852d0579124eca788316e4cca39692e216e2cc9081912231c194990c230c27648902073296ac9332421dc408ea5684893605b4ec5799a2b25048f85d13e5e4b49392421d4caa5a2823e90d02692225c4c89b2e5352cc813643c9792e614c9994718a1f44489d13b20c3187f12a1b261897061a428f8599252142765995e19a2143493610211290891394364b914109d3949a88143426c25e618b327247c19caf4ec4e8c527ca5))
(k 8 20 0x12551d2522cb126624c3292d292244b084d902272aa96f2f61b224c4f0a717e4dca1852ac2428408b14542728c949099a32998852d2524b7a5eb994714748c2cc9904e543554a4a2a2a62e4a1a7a2663b858a5a0911cc14a9e92f2cc869470ee2f65c9630af4b4309154dc26662ca997d32eb996f13651c4344e84f10a286388611026044d8c75941f51525a4184553721a80a7616e2ce2fca513229c4f4b912558cc890d0c22e29485784da521ed013340cf8b12cc638775953b24a8d8598b3937294cd95518a2b45c82ca59a76a689bac25ec2045853729cb584897e1845350125a2729185995328e574c090d46d09)))))
(br 119
(br 75
(k 6 21 0x648ad3348995909a5bc7b99229c5f8ac97255c998a929a1ec2dd412529691f1b215a2e44f8c914a1aca98ab24c31455a861b25882054914a55c258a91624cd2709b22c3dc83)
(br 141
(br 132
(k 5 17 0xa91712049395d11a484448bf1562a5752b4aa8c50b3244276499ca1224e8b9)
(br 114
(k 5 15 0x22d4109d3249688514a19c939690fa4a46b92112d2fc3d8c5)
(br 89
(k 8 29 0x1ecb922cd70a09ae4c85d0e20f23a89511e0204a535cd913629c3c88d07e3142e8b91923023893533422c7f0ae4d4ab94f24a644c095d0c258c62915172b29232a632446852932488458911344955500b8318ce4dccd22a4a4b48bf2c226c569260911875044ed35334204ad0d949c2a96d08d4a4629692c22645b0ad1924a4b69611227b8a085246b867294269a13662c2b58408b6314aa9270e29e842a1a48c4991515a5482fa4f4c90ce2aab889da6a668649725b43252908535c3f8f74846045ca5a2c226c908851262342943a8a90de1c48a86124624c9695515a2e565274364b1)
(k 7 29 0x969530e6a086932a2425c88b17e4349689522a494b088aa520e66b8612145395d21a4549292d2d26049d9632aa5845faca1ae2c656a6a1c42ea9d9560d7275270711fc9b0324b183f07a1fc559270d21dc731724d8d71165286709b3dc0ee5c92f1ee1ec569612ca294910d7252294d918a14a548152b092714e58cae94321a5046c9354ecb1))))
(br 137
(k 8 26 0x9696b2e62b2504428cd1414d45285c9923942b4a09b2126628b124e2dd3309b48c3646b09dade2de0fe49d612ccbe8e513ea58598d9126594629270d62c43d89f16e418a094b54c5589c9212dc488a509f2c42dc58cab1cca587b1062149d24e162585330f21fc26ca92861264b4308991622ac489720912c4d90d916e9a84fa820932dc5c99a14a2a4c50d929e50c2664d4911065546488d13e19c2dc3f141294a1a960f6b590d17214a2649d1412143649312d26cb33dc15b24d3330c2e51f)
(br 84
(k 6 21 0x1222944354108d204d72c63148a95529a4b43887b24e2ca4b4ac9232a65c4b18c52aa9d8102329ae2950917248425e23442932454914cc9c849cd92c43dcab)
(k 8 24 0x55c4cc9e8a518a4253b2ca10c4989484799a0b648c9317e20c598669290a18ceab94d49c4d8b930c086966498a52961a4214e525299872a865845c8fe2c4810f21a4cc97d1122644d90d04f986a582944da527283cac221a588a70932dc4d4b90b92448b0850935344c8910852945893a1160fe66858a1a266949531dc2b45f89b16e24c6b8b9266166488c926a9682e48b47c50c1671725856527a9da462ccab09915a54cb183525fccd9ae12c9191615a35d3b24e122b19530911ec5885ca729989f156266266a09890e22444cd5313a2fc4f86911a2c43d87d20c4246b88511e2244f8b117e22c9488d0d21f4668b613c19a598fe1ae2e44a89d2ae4e49336415a8496d286314b0891a4e4a44ccc916216d2ccb92ee133364869610d92e4a48b124eac80655924649c6493a166968690ee0b94f53b1ca53cf7)))))
(br 123
(br 101
(br 132
(k 5 15 0x1795c4a79273224f4714e4a09010912049094a52496955)
(br 137
(k 8 25 0x15ea98b326a0fa5596226c4987906f25c7288505895225c348af266194528c524415e316339623956912d2322949387d3421844b81c8a50fa604258930da394cc8614949d0b106f2950104a94abe83954d06f2945f50118a625211250c51d4aa84b0ce4d54104886c8ea9c95515e14a4e869033a7253496a322e25544b1ca12729501242b088083e8b10c26144287912e26a5b839966364404af0a51a44d44e92a9c8b488095e5045ba8e2c2328808b126c72a1a28211a2244e87b0d25587d0892c41d43e96e1ca2989a8ee08f2945b8534649683baaa24c2025489d1224d849496935282404ab0da2025b8931cc404b32044ba7250c9d93325a1ac318b12821e416ca508e1bc25d3512252c4083952125a1743e9330772942954126a2c4ab01f4772ac7509d23c0fa4096e1532ac5052d0da428a098a2ccc9)
(br 147
(k 8 19 0x16e66cd98d93262548d9431664eca982449d22a13a245472720e45b8d90914d4949622862c48d9531666285999208322c4e86488d2025848685d1164d4e51662546285b95211a2a4868e512a2dc6289125caf040a8224a1e929090a02348951224649a94d13953cad89493d13d4d48681f0721f4c908ca8246c469332a64f4450832148d8810f2254338910d625c1f0af1f425c570732a42a64189717e1c9ca07920d470e514317e3152114d2c45488104551c5cd330c92cc5f50114d1f454d770694f49293562ca5)
(k 8 32 0x39812a5784d9470ce9296253ca493d2021732045790129e22c388b73942c4c50834844e553086a662c45785f08d62cc997d32e242a996729e4b54d095364478469260732c4a486910651c499010e20dc448430f2314751334d42c217c3c8890ae234c3902728712964d49c8b14ccb79531265f4b492109310d60cb9a022e63951b17314120d2508d8e62bca9a9e2362050f2949995b2e662cc28792b25a53d22a1c4aa93529e13aa487d0c215e5885288511253c59306314808a08b11b4478b7126204c94ec484970b10af0af12a19c3a82f0be2e6419192943d8810af12a26ca90589521984a8fa39826c6f12a318579b215e24a4193a24ac382546f1061e44091b0af2a48c88615e6284721e52c2723992913a1f49726624c5fa86055a664949092d272164368772aa53ca494326a2345488d95e254274a1953202588494b11ed3b11b18c4992212946cb3))))
(br 137
(br 85
(br 108
(k 6 13 0xca12258a5a5488311e4b54112d4cc4a9191192ca4cd7112d434ae84e8711225048c85892a225391232324e4254b121a4048d0a5161504598479220e65683998e2822a8b08ad32a5044790d2c42952507733535)
(br 150
(k 7 19 0x1362443e845242214e50b12bc498b318e2745c82a4338419ca25cb14e49983387b152254578b912631c6294d10a485550b11ca264ad1412dc0e6588610ea264a99672fe2dc4d54118a2cc12e408428c22c47d09d15a2cc4f96d10a314a0a422425c89132412e589351662dc6287d04a2e49d90d2de1144982b0b12a48f)
(k 8 28 0x5542fea09772ce56c9a8573361ec14cb14cc5c8c71355f41ec5690a272b7857ad2266a58b9941296928b98e554c20d2327e1014e458842a823169994d1ca204504b58ad20214c4095d139424a98331324cc93066a662c50d0b12b22946693f4d41022b45c93924c638a92021ec3495327e294b759463c648b74845641cc564734e45c8cd15ec996d2fa29892ad25dcaa8ac8f62faad8668589352bcbe94d10aae84947b2c2a59530b126a214c0a1a424155434bbad652c5ad8b4cc56c3d92319254caaa8208e638638408a924a31c5688324c324af2dc324ae89f2c24d44884694a54c4d47b24a4cca0a420ae8ad694b992330e5d4a589f12116cc5ad60cc64941106b38a58b719c2a45b8c923d3b)))
(br 100
(k 5 14 0x568811729d8568d6604488e505331c1acaf08d16c5992615ead8b1)
(br 77
(k 7 20 0x20254a822742cca508d2dc31c6909d1dc568911722cc9313a2448c90d0de16c418b91ca314394488d225c93a9a13a908498b712218e334ad1ca25d350e508f434ae89f1724d4548772c4298ad2c44949712a13aa68830731ca3d88696e3142b4b913e2a449823ce5264639210c713ea084c90a9684f84e83d9ca1cc4f96b0aa5897d0a248427cb909d244569350ad31c2c45b18a404af)
(k 8 26 0x472464d4378911062b4628b913b2944ec8512e2764949c9350ee2b4628b952c2d84e8ad1733344883d8fa20c5c8c50931725289a8669663b8928b0a822b485594588298950b0a6a29ea09392cc8c87d0d213a4689a8932b42a6b589d16e1bc4b88d2945c81fd4b1530dcb11669c95921a51c63863a6a11ea08891061a43e8a099a14c3397f11a25cbd93b16cd924212e12a5489c96620c5c8e50b3294282598951ca25c908ee4d4628b15341ec4d4a99a9336634d38b72c23144b8c7172a59412f61f49d8691323952d15926a5748493315a4644d52d11a484a089a941404a6896aaaad84193b29e43465c6f1721dccd97305f1acc98b712e2c4af))))
(br 157
(k 6 20 0x14a56c5886385e4d46685556b16c21ea1ac615756c8511e53c504af0af1562e415ea19624bc4f88f16e564a695b5cc9b1431264849a86b0b627c5b8af2b25344310611eb38588ee4cca98c9)
(br 141
(k 7 19 0x49c9b12639450c59881126568750af294bf8ab2029496310255454d2f21a4549284a9410eaa48404b315e938569321012954f33428258c8694f24a2bc5699a5849092d24ead89114f2e424e579291722acb10770b349d350578578853344c96637645845a4e4b42bc911623944b89d0fa1a4c9)
(k 8 22 0x1330b18c93343e89d12255c529192c2484729250ee5f8b10d92e44f52d09114a468a91225344c84289f2949a855c5f24c58ab214b62cad8b650429627a4fc9aaca6693624a4a452d3915a585631551b24fc638991222b490a122121cd1916d294a55c559322172a6884aaa212b08a4a82282b18878cd50c908b126a19a43d291411921b2848b12b6868a089499a8ca6604fa72849412524d45cd2527a0912a619a40ab25fcb18a9a824845889e909282b0855c9b0f62e50d4cc294948b90f62b24c8b15b4122b9b363b85484ca123252d2cc31a404b995b24a6c8b913622caa89c95552464a4e2b65ac4d8b3a422445c84ca865794f)))))
(br 107
(br 101
(br 100
(k 7 25 0x5d4998891dc9d14e53c2ca422349b8a08e21b44889991656c31855a8613a22c7309d49c1c4a092527e94894a020910cc39a362e22748a889a0246d0d11b26e26e4f92904520c378732ccaf031236a5854d2508b24aba839a262bc2748909293ac293522a4045996e16629cc48750d22dca58731262050f)
(br 72
(k 7 28 0x4081f93a11c378a70af13c1066185d0de3384e8660ce59aca4cc8793715e1a4a989d2aa51c3586f0664549690924226d1b08126e4243b89b06646c490b326e3a81e91e13a2a4a98af2125586192a05d2bc52c2d9132949f1351cc22c7b)
(br 84
(k 8 32 0x8b585352aa2148c92520452d2715e54c2dc579772725a4a49534048d872b021849081144288215cae927242524aa92526a4fc077214928e514e11635889104169270c210a4948d82108a23c448611ca399551394d4339012342bc2053324e5344d51b13a2869289b0e22147d12a055a664dcaf11611a93845a961bc9687112a28a820aeb689d8a08b6156998b793321a08d8a65589e8de2f6998230ca10c1ad132862cc4a8928fa2362363786322c869015041049d029837a665c54120250c5988d8c6254712bc0ae8d8650f24348982f0722244e85b27e0ae4585791a2263581f08e3382664fc3b8415044e9122543c9010862764589990218cb704ed1b07c8b06e19cb59592724d49993713a66c4a8ab2cc19d770462243887d09e44d4b19b2a69383391e26c19493294156428e51332dd0902cc8d927126458af4f48693924a1dcac82942d9664689b0661c50f0ab05b2949f)
(br 57
(k 6 18 0x1025b86950446a662148a92529e0e2185130949029387294e0b2a183092a1b410446915112458228792cc1b20414cd092aa4949686924ea08951d42aa1d4929752aca792721e234c187911615d1b)
(br 74
(k 5 18 0x890830fa55844a6e5285d11a1123783d2bc15ea089d19c8a8751b21842748107b43c36885)
(k 8 25 0x339611067286c8b64949c8408511b20ad2902b0c4bc8b08854844844085b2dc46d0d24e6ca961748688f30c30d7329214c52c2b10a4fd0126e1bc8b0d910a53845912282404a19372a6224ab12644c5dc8f9212524644fd372364cc4349484495610a8d86308d862ae841a4ea095e2020ca6c80829e9532044693921a48485126598d699b04290259a1e04f0851dc4dc890852ac4a49f2bc4d89311e204a58c31c40ee0ee10622489a8229ca192729450c9d93e1ec1048a8559ca468a08664dcaf0da27645845a96116308898ea16e4080ce409092525dc2b8af31e5f4a3871112234a98772ac1a4339250e25549b89b1024549394f0da2988b46c498998b728687838840a4e1711149b89310654c57939242428192aa081294848528852121ec9c882a08948c206124e12d410aa5340c82b3321e48786d2e23a9152cc9d))))))
(br 97
(k 8 34 0xa53642442448f29a4a4d905750ca50674043c8a0a361f452c42966236908710a5107214811351848a91621a2766c80b26a4b48d87b49c1163391b0cc26447018ab25f82448d89d9565294e1161ca22c3c90d23e0fc3b94a2cc8d0b324c2148d92926c36414aa19062fc8393e1163684895a1160e50ee1caa087d20e5598117e29c389214cc4988f21a5843c94d2524fc1d87b0d60855049a8bf46c7307294a4d44996f1364fc9992713e2cc90871102184368a715a2140566c8510c2214aa94722a4b4409224a819c8b03b9668d81b23394aac88da522fca3852956534395350e220e3587b0d92525381c4a526a2449b0da24c3989f16c365130348a59662144793910644c358712422fc4d8930934cc8694a3f842809c948152da424ac89e6041594d0921a45993911e12c5292508d2148b0da4b4214790851cc4cc9307929c2882045848d87125a4e42a9569a89f244b9)
(br 137
(br 61
(k 6 20 0x8089158c5c4730862e22d84c99a2543224695a13ab087f0c213558d410931a43345d09f5ec5b921102202a5875)
(br 147
(k 2 1 0x15b3654b)
(br 37
(k 5 20 0x1414d48c94d11e1564991f2724858b106664ad855a1a102b08b912d325330d62949d89f)
(br 165
(k 5 15 0xb724c96885172398c914a3647310a32452893066126469662664784e8e51264191f31227ca993b)
(k 8 32 0x16556c41937286364b316e12d09d06c93a5b849a6a47c2a4b927e2149092d1ca5584e99223d330761ac732f64ec50ca084cd412cc4ed6b04e9664884f8b32e4504730b34841dc9982a947173235650de644399bb0aa1ad392a656cba89a9b211ab48868d227d411720e26484a9220ca2456f135264564a381d0d61544195319227cb494d0628c8728890621dc4a845302214244a526e2b6a083b8d225e86961574504ae891494434a0a120e6968c489f484ab05645495530e5844f95d28e4dc9a9430e6152a0a722824c9562cc8497b2423242950d40449419b28e4949c9bb2b65748c92d106254b72ac4f81c8d24dc2dc630e260ca9864cb74ed4103b8338fa214668712765591f0d216cdd87f10627d0111950c4885ba421012dcc902aaa09352ba6649c97d2de316b89095cc2943b9b221ac294324a2445052d159464465532ac5689d8911b22b44e9729797b4fcaf)))))
(br 141
(br 89
(br 150
(k 2 1 0x32499)
(br 55
(k 7 30 0x2a49da7a3641e8af13d4944ed010459b20e64c88d0e22545953b4044c9432ba134309792ea49cad93329e0e43298124a15e364294854f4848beaaa07a5d41c9090c2554568595b44a952a091506119a454399014a414a9e86512a01457955032102928550c24a45c893a121cc8a93a29e4a521057871234398ab15a1fc40866972264c91650d95dc5787128648535)
(br 108
(k 7 35 0xfe189025bc1e94b5942394a49c8a83926a1cc5785514e1643685d0a52e45687909aac21fcc898122a424910c60cc1fc4c8f60ca875504452124348a89121429252a5e2822e43c8ad0725b4428c20991434ecb18913020bc3baca4245f92721a455010495654f48490d17ea984892a1c4116529252821dc578ad0e62643887f4a41021fcb59531220b62c8550ca5f4bc9a12e21e4939610ea52893a524243989521a1c49d)
(br 78
(k 6 22 0x99a7a5496b2d26d4c09252a6064158d3aca2a5a124a234a798f26e52c1697500b23b8b69d83a91629ca994a07716c6112a0f61c47f0238a52ac5f86524a4ca820b6578a7a4e10a4cc7322a14a94891)
(k 8 34 0x5f8a6b090a1643294f2a6604b485d07a25e1529d95b2a61fd014f41e4250e255452525594848731494543092110114a1244f4428492f254c869010cd0671652141c9532941dc2d0e627a92955212276be902548550c21644ec2b8730fe56cbc925266184ba8e24d54104293b5043c8390ba2684094e0be29c3999210a4d4368670722943c8c92b41023ca521363d80ce5287f14e1ec30921214b903b8295410d43891a2142e89b2421ec8496d2a614a878b92bc26c3b8852ca5b4388ea26a4a84f4a924a404948c92761162bc5395d0721c45052524e3249a875252528b926405845d22c318ab25e5489907a214b6a7a1d4938b299a132809811354941d59129e54c398524af32415e9a9a13021ccb694f2021dd150854841dc578f642491)))))
(br 82
(k 7 33 0x4f4af26a5749390d29e235411bc388690ea4942c94908395e3b90110215e224630f224418cb28d629c4785597e10c878548fe1525c8504286a096f25e234a928e4044e90d26a16c9988129633472895136558a711e08c5689121e9d8c9026618d73504ad94b2ac3a855a020cd214c392724a43ca58670f24d43787f0eaa18911ca3644e8810861b25c91608b2bc5c8cd17e49d29)
(k 8 30 0x2545c9211361c41f84d1122a44892d1ca3990f10a06326c4290726e1e4488b62744a4a793d2924b4aa95321e4dc3c8ad10a224b089d0990453348489d234770aa09d264850961a410a5493628e4a8592520a9234630a94dc56a821b42e89d9221569095e10a21a5794e0e63a82aca190213a398911322e42c86311a0cc968af3243247f0335352024844886f09a85b21eb987d156494a9840521214c908d08d504a92bc2143e93a2124a4909611525c8448ea1490c22a66486f1525584d0d61d43f8a7122264448571ca16ca089d2048b0204ad17219ccd2524b4214d90fe3944e87323c12a1166c93b334368790fe214968264ab21e16c9b9610ba484488469725784d93a3947b05c8a185c9169d92924e6486ca6a51cbe92f1355942c86d1ca1dc4a8a910c1564cc7298b2429a92d28e1723643794727e49ca78790da948850224ab28616456ac653cc921e1fcbf)))
(br 108
(k 7 26 0x5726a2558b2322b4528338ea4e44284eadea093b17226a868408a517e2b49aa5216e0ba1cc8106c2149c8750ac2825baa61521024e88512a2b41bca558420450d412761d84089d0f22152f1712323884089d2de29c498850a95043892f15a2d82b9372c218cad9531264ec9114149c22c4c8b894b4bd0f077141264af)
(k 8 25 0x2922c216ca915a5548a93916e4a4308cd0b94d4848755941522744193725225424c711321523b8a190a4e48b15a09a9524349c877252498630e23f83f992a089ca4210d43c948cd27e2e4a9a5e09d2143892112a39824c2d88303b1fc810814bc5683f87e12622ca197724e54c3fa9609d11c9b0561352e20b722c3190915a2daca6b437097a7652c2e9192720ac458cd1dc21473102b2939136264399552ba1d44a8ad0a2116668710c2324204551614d484a824681cc849275243388b15c4dc3989914d274428c917254c9105056f25270c9e953132192878b91224852f2d64dc458c588309d0deb595b25ea195e282282428a08a52a4205530b71321324291a10a234b908132422c54919276308215650aa26c8c93b09d03c7108b1521266689c94a3245045112a286388ad084165215412325349491526a2552f08b484282a488315c214912ac324214579324d52d))))))
(br 135
(br 101
(br 132
(k 5 15 0x149099966464ac90227c2881a47113e5991b12e1d4b389b2ba5648c902b885709f604c885cd1b40443523)
(br 147
(k 7 27 0x14a4f8349732749289982edb9691695bc1d4b30188a52747313d24a4346704136448d2d169324b10f2214c597d05893a9484192e16228850d6124a524d89912fa5b4c08b7184204629ca162388a186b34666cbb89dae627c2f967316144be8b32bc252528c94042c23942c4af1b2b9923152c4856464829c8113e5d48c8588da254be93a5243252d2724556124a40491)
(k 8 38 0x13a0d0ae250cae8e530226c498af0e28d94713eb292307a6cc4cd5b11252919133564585370ae1543d82dd612b21448d8af20234a7a102c497d0fa2e2324be98512a5d4ae8d915e48c9ba1a554091902549192965287904f5d41e89f9372863995d5342748ca7216e3082789b91b2bc398579526448087b2441614f53328e55c9f91b2865a4236529434dca586113326e5a48d87d0ee2241e93f2a4294549870c25a46c93f15e1151913d5544f43986d0fa1a4a595d27e20caca0229a4353908c93a13a458b2a725547511b314b110d2fa4dca4a2a1922a44989f10a394488af2364dd2d)))
(br 69
(k 7 22 0xb1192624be9772da58c5f90d24a4a4a4813d2a4a51331cc2f89ea8616248a76276a98528b12e4276588664dc4cc5c9152324b4869370ea6c85288d10d2665491926e84865ca524652cd998918a9da7a5f49b90d2aa2e49692546c50caf11b1724549392510a2547b123162365290a53241144697f0be4049382e52350c9b87b31cb3)
(br 132
(k 6 18 0x1710b2ae22e4628ac91a13a1362c2ad84558453ae6464810cd604498af1711c4a5099a92264ab95d2a64ecb095b46c565910c22928083a8a518a214aa98b12246ca596727291899a6e27cb3)
(k 8 31 0x528c921a15ea18b89622e4928bf0ee4b42de4fcb19152ae4b53b052a76549392520ac5c87f12211a6684f48d31c56d2512d54c5cc49cd962c58d6729607326c2c47f276a182764e94a2e49290d25231c668ce1b258c9693b095274b993e0a536426cb923266cbf82cab994a6049f88a55481152454969392325643d826c5c9024685493914e1ec3b8b92c417cbf8e22c22344c89d2a6488c94ec56cbf15b15b2e56707350c6f42ea4ea76a589484896729a4e4389592aa4f48c97516c4a53f2966683b856c93334968fe998978450f649cb085c9324a4af0286b28c75c4ab8c5052a520855957118a324539891525e44888d3343da7a58c868808b28948d28beaca5297512a669610feb994305cd012fa9d8512ea2542e9332a657894ab61ed4909b2c4434b9173494aa864a5a8d9660a4a7614b4ed0146c9494d11b56d37))))
(br 97
(k 8 30 0x46c2ac81101364458931061165f8458ad0d913948c8c922252908710a7a92484488bf1268094a23610645a820ee565350a5236628be9390ad4a4a695926c26617b4e4830c24545f9690e253c4c91629cb10489625f49687128e5c84a8c7a764343690604922cb4ac656ca787b2de588850f204b2ac7105d0922acb78550ce198b1aaa14a5389314116c66866a423142ac990559068085389310a5544a8b118a4d51b12227646cad2bc20c8693e0831dc4f9532860ad131351231632e49a9362022d8d919a1063d849a262bc081202a199a47c969561724d44287508b2acba8951592b45356315e4b53b09526a554b0a3615d2424d4918b2a725bc5795a22ca6871504c7)
(br 137
(br 99
(k 6 14 0x1ca2b452cab2322c2b78610e524c15aa08ea1414b45b8b92864bcb899215e3253912d2140d2a689f2a6234a19414845945489a95e8089b9391654d46492d4ec394d9)
(k 8 27 0x1015ccc989ba8e56463d6b16b20c6055324253c302a996b25e4d897ab61623d8c9a5a10c4dc1cc2c42c473394126729521ca3a95d32448921212294ae8c510a408c58852b46dc5492a5585b8cf9922583a8860662781f49d8b133250cad95e0eea58470ad30223458891324258890af314671392421ccc092d0ea184a58b110212c1dcb720c2c43f82a95e4d4ae8a926c1fc1fc9323c3241624094710a15e9c92118a558a92ba1564c855a6a2942acad0775cc2ac8f0b298a49ade2422a40ca3b95e5ca6611a54ade624b2855a821a42b86d141274295211414b44e5531011ec3a88510223c204b798a20c394ad0c552c5b07f13659c56c4e95e62c918beae64e4a5ac61364f854caf2c623c3b94b27648d7b099a826c82bc51c672a62143189113e204a59652accd))
(k 8 28 0x10d2121c4339732a609b19f52c9a86f23e9d9930ce2a49c98e1322042fc7322c2045c559334424638c9404425210772c44ec274459094cca50588cd4cc910931365cc669b3162132968fe1331fc66ade0935c49c8c928e4b45697215e15e14a9d875404314e515a2fc648910a50e52aa628bf18eb285948118e2a44a97d312434aa99a15e90840a2a4b45c85dcad27a23c45a52212282a38f618e1129e880b82a097d2e251c3156515a15a8486f4ec5f816cc933431c64a9219a8686497218e8a82a41a4c92aa51c5ca769685ca4215a334bea5215a324af1224d84d8aa8ab2bc204cd0af2a426cbf17213694894a2a4682acaf0c2312668c719239438a6a0a59ca64c5388f28e1f48a8a90ab0ba578369921529a826d6111648a761ca528d925258a360a52964f4809614ec26cb71622e483))))))))
(br 145
(br 119
(br 108
(br 137
(k 8 24 0x12d2656b2964ec2c9430d64645994726210ea9a4a2aa2c5351252b224451956132499070a329e20c55893151264b70b1153264ad0989352cd2709896224c5291927249c8d092a6a434cd15125e49c8a88d04bc99544aaa6a184a7855155334a289d1521f4c08810d24649c96131c22a4bcb195113a29454ab2244b2947286464a29612724c571063ac663c51c4d4ad52c4a93b0c72c25acb89432ac438b32aa214c087ba4e14a49caaa8a15a5483087d4e426a938ab1524e456962a084d9351262ccb9)
(br 105
(k 6 21 0x8d94b14e4d4394b108d2b419d470850ce5f85698e2e25c94d0e515a8389a8ad55446c7507327c4c44da72272b182ca2a22a1225cab21624c4990a547c2e50d)
(br 143
(k 2 2 0x28c86891)
(br 89
(k 7 21 0x12713a654c48ad1274ec419392ca053a4e58a821cc102a099a0b14d4b28ba2e249d150b15642b472a5225213621c978853361cc949414c4568832b25949913b27ca68668b1276274538a913e86842842a364e4b914101445927aa09ca264b08ac9221224658914e2669788d902282418488830de29cb124a27ca5)
(k 8 30 0x14a14f26c58936334358bf09b2a4398891264fd410cd4cc334a7127514335712ca09926ca509b22c3e8590ce16226c9146ca688321a1165b8668938a5464639070e2232a684e9622624c8b19020991d472a6a2ac58429cb12442456507104d873294b196e46c568cd1562449c92712a15263858a6a2fd4508b15a4f893937286594559553221f4c09252f24642c529454136588ab16e5450d28c28c2046693622c6383296e11a499252a22525294108a9464954b262ac88680b64d93519a1ccad0b22443387d1ca16292a361ee9989f4ec27c1565886718e1fc528a925a4e4ac95a434b9)))))
(br 143
(k 7 20 0x2b251c518c710a2326698621ab59250cd4cc969390dd9864345b8a9266274bca2a146434a6ac628e58c488e52e24e48aa8a0894347295b4d46485190d22a5884549c9a65c85691510d16e5289f1254d446939139324264494c915a2a4468c20c351c3b92214621cb11510a3494671390ee21c564c71cd1308c8a330e22cc30b14cc31d252c64d531)
(br 150
(k 8 24 0x132a28c52a54113e58486a4e14e348d30812e4a685d0ea4e49a85053d2b69397f30e57cbc96f1ee4cc9784093a8d9390a26485c95318a2dc4f8b314651426cc95443248d92221a2e4548a329a9084ea4a08526c9090d2aa2a44587f13a28c4892528661cab0e510627c428a30fa314928409521d4aa89d04f9352cc979450fa2e491091174504b295113e1e4bc86127e2447284e9ee648505811a42a5610c71ca132aa927122114348851bc9c92144c03a8b65689141c2049092931a554a398e27ca58a093528c204e50d61612824a4ad2c61fc729252aca68408e531427c8b21a6186182e51326531)
(br 157
(br 137
(k 7 31 0x20c52d6714d51cbd95b16f54413ab7b6e11ecf95f06e14ca284f1629c99328e5ccbd9a332a5d4b69552b6534af9612a2514989ee28ebf856a860c334c670c72cc2cc730c74845bca39512425853f161214434544c72b62cea5a821561dcb596e1ee30ca0926282838274c715227c5983f0e619cbf94316e41ca38b3a7e56d4f)
(k 8 27 0x28a1a619c2d94d08f334c31621a63354b0c324c4dc770cd1b41273949f98634c4991627464cc708b3245484dc478b6598598a62ccaa935172cb85990e1f44d48b262494628699221dc5889d0a09a6558a909d232938939410fa46449c691261dc554d32624949b0939652cce504693615a539551ca58c9a95f26e1453245682288d3342b8e52cc938a915663a361623245c9ee13612119a4fc5b0772acc73264dca38b12dc2dc39927145167584c323624ca38771722147ba660ea3944184d85bc9b324418d331cb384e956106554c316f27c30cb10e54cc5ac618b12369384d96f0ce1f4438890f21a4529931625b86697216654866a8e868618bfac66aca092927252c548e514b3dc5889d0ee0fa6149a94b2aa2ad1b2a21ca274bf95519a58c9cabe18649872a6e51c46c6394b29a59c9a86753d07))
(br 152
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 88
(k 0 0 0x0)
(k 8 26 0x1ca6386489f26e4593912215a2e5070a344c27263956186528324b713a2e4528ad13e244538a91ca4d89494119a41c459ee15651c9b87ba5226a99a2a0ea1922e4b314a19a9b87720e3dc4e96d14f25e4d43387720e4dc3f95a2a4518ab0f724472a361722a24d4ad0313242e4613325446552546c418c746c518d31ee5bc629371069495913e51c294c333430d070711867283093a236548294548c95144ea321869c856c6b0c713a5584e92f19a20c838432f64d8a29528988989b8a717e56ccd20e204728ad14121a948c513a2a430d4b14f5844a53917209d44cc90408310cd184a8a9e4bc9b8712c6494548e546c236b892535a3949993f15266461961272282b1a7a1022a22a286939143325711122a430a8a428b788513a58c8d8acb021d42b8cd0d23249f94b15214a8c92514b44c30c8d0c94e49109a99a28c3b93f1862ac6394b28e5541ac45ab226aa284d4cd5c44e86689d44c54a2ab2921))))))))
(br 123
(br 114
(k 8 28 0x514ab8ad28e4fc4e96f2724cc54c8d827a83a76a094a4a40771922341d89b0e69d89d93d4cc1bd551264b50725258cab0b15e44ec8d92214629494a1e23c46cb317e2369b814aa084dae221c5693b18a54d5716f1f45ed3725e57c9489121e59d3111b4841b2528af8999455d4d9aae2622e98d0932344a57930a116be8acada2a6b285d90226e648499328c8ac84da8220e9a9292721b29888326646490a4e17127631ca390f18a59cc293f13e4f49693926ca29512b24643e88726e265250b10a30ee2cd5931e4fcd911a22440a4a6544957915a4dc479530d49b2b281c4b89812324c98e132628850b69321250da588ad10a28a628c7564545012724c49084c902968928c20774b434a9a166494931511222744697110e4d4c90a924a2748c8d92724c47d0498ad4d4a50b12ed13)
(br 144
(k 6 20 0x14125a4e91512a314b685da121dca51224f4c289518a29a459154ec568c92f24d44ed3310922a9389d97204994a849134c445529)
(br 99
(k 8 25 0x614a5a5a4bc44d352864f48d92913626e0950951024d4a38fa334be96359c468a39652f649849a6e16559c9b44d4104d849a264cae2136458055a02b3937504aa90f2728991b29a4a44589a93916e514948b3906464a695921e41c4f99a274404ad36413a5d88d2722b4648a5ae21bca29151751328990f236236a89314ec364b593b25a1dc26d1321c22a4c90f16741c899721368092d2ea5bcb39392f655887296152478d30d92cc4596b316282a28ad21e4f45c9434fc364b29152a22e44993125a57cab889a7e4bca28b8a520a959d0f26e4648da4a13f5049e92523626c2e9571132826b4c09650e2ac94d11b22c10a898d9234594a2a6a14129650c598bb302155014b4515295e40c20ea5c473264668a091a11a3684fb0a4e42e246aaa494114c51452e45d4ad0404651dc6295215620c9309d2ed09)
(br 154
(k 7 27 0x1270d92acb32864dcb095527225a3085493e15a3785596e15a2344f8d62a65d81b23994d26e4c9272722343e8bb0fc339b24e4aa9372c21848388911e1b2568bb11a14c3e8b612249896992898a291655c49ca0a361162523b91b4ec1b25994311e4a45d93717e55d251531412ecc38a0a264ec8093d15a27d3112728a998a891b0d95044f53320e66826d6b16655d15)
(k 8 26 0x4f48c88b2ea5144c4a29632feab86c8a55e41168c9273661b24c86ca025b4c398b126b98b5aca15944c44d414b4594aba2a0991628a9292365c8529632ca9984b4b943c5945353128a5b4dd8532b614ab095511a27244cad9411268c8bb0a0a9a5957314b2b444ca0a5a84869842962264a914a1a42c4d319a1a65c8c916e2b5132d622c34c848429565f8558a32523245b96b1161f8b3aae2ca9b83492a1362ac5c92928a34c4196b1162e2849b22768a858a320c528c4189b2964bcb5957172364458b61131164eca91b24a44384d97213a4188992a2444ecd31923b85fa6609b28a454b098527246456a260d925a8490214c3652526621e5c89b8d922c5048d0b0a1250ca2aae2b2948c9109109594878bf2da50c424365134944a8b09134049493d0d9464a50a09630c55950917b43c968b92da454c5ae60b0a5aa0a4e081364b28a0a4a464a686ca5225226842916324cd2cd3f)))))
(br 131
(br 114
(br 132
(k 8 34 0x1712ec5588317e0399632744688f204b791b31a1a45fa1a49c6995350428c1f44da82b29852ea236499391391a49b84ea8a28ea683907d6341d4512f2276809912ec5487911e2ce5f94a0712722fd712028f869aae08fa8a27c9b9273826c4d09812042045d937236a087910a5545f8410c21c4d90b289f2de4bc288e22fc9c88f26e514a995915614a5baa226e04f9762885d0ea4ed5110254c549121762acc709313631c6c92723644c364d318147c4f95710a4c82ed01102274c898113e5e4449572a22345053909d46434c611412fc8f95a2762142789d2ae2a44ecb285718e4dca324e46c3087123e6285292211a34d21)
(br 137
(k 5 14 0x693156b5ed452c44087d26a18e648bb4b48c8a7a7618e428639713649c921)
(k 8 32 0x4e9671321e48794f26622c5883987d29628259ca794311a5f48d90d2644487926a51856a4e1569c88d95216238a761628093607d11629aac9364bc13a1248d96f10d5145188f10a24c6c936a08204a94d40ec809512b4bb24214646c911a62fa4d4282564bda321169c93726aa281765ba765bc58a1a1412a2a29010e2244b795326e1f89ba826c4c891f0fe604a790f2a21e444871152a289f2ae2988f1392821c45baf2176504b896f2a62c42990121a4d48fad613b116b890d2f654c9a88f46c0a216c0f47312f19c4a84709d20c319762443888f21e14c7709b11b4ec4489d96e4d41f88f0b647c548de1414ec1992f2021466c8770d24c84cc8113b16ea08bea022343192f2a662c4d8912ac29e4ccbb49c22c8095111b4f44090a073144214ab05a274389262821c458992058a8a3791f27656847c29a66464ab9591222c48097e484a5)))
(br 134
(br 93
(k 8 31 0x514419554249d06a684c884eac20f4328c312a334594b9042461b024096104e89f204164a908230c4a84ea529d92f0811864283e8c324c224409162e4a50da98d2ca4492934249c2691f25a554668b91445fd35282584879592325bc8d90928a2824a4712941c9a11b15e4368528fa2542695529a6349a9995c42045d1993242e4d91450aa1946c9351522e4504c925e0cc618711841f44ec38a820e2b88590ae6242149d986254255355440b69d8332b227c8c92f186214ba94d2e25448f88f87706618c4f92f12613e428408522541dc8b19a5280be2d959082b28ab4b44ecc924e364750210d9564a388907709b20c3692d0ce23c558a330c68c9d8b70ee438a2af2276b686188b53c948b88ab13e2a4ab8c92aa9a861a4e13a364d38250624b4ac8ab2e42e46986727608c189651562a49489d47c2e42acc313426c9da8213a5296210a30d21)
(k 7 27 0x13a184604c713e2524d452869334156b08a33244a4d91412a45b90930e1f43f86512a514a3a6655cb788499a19c878a510a58c4f88b2040b7204a349c19a2a4ab1c450442a4207526c5187f28e27cac86ca1e4d42696f0d90c946d2723e5885595913e5c81025189325229cac88d92a6c885052906146a392133420c4ca4e0ea3b80b65192d29a2949094158c9f09499a4d4a098e08516246d630c251c939726188789516230c9a8cd282274d3))
(br 144
(k 6 15 0xc08bf12a6394f1a6568bb2daab8528ad4a455ca90c74d417153d570a558c558852e4424a317d13e4e4cd1850aa938408b944c2e4c9)
(br 154
(k 8 25 0xb71720b69389b2a224e5f8c92ca55c6189512f0a7a8a4a8a295619c8993714a224b10a51c42c48105114a1626196523e224458fa3b84592f266504a90a51132a4930a095226854a4e1612e25648f93b204618912ca4a45687516c1b4488a92de49c998612e419cc92ec2c45485492616c64a360c207d26c504ab07929c5d9924e44a84d84a93246c5688d1264e4a91162b26191f061a72132648ad0c92ecb913b2b2aa82b454932a298e1220a8ae24a4b08b931c16cbb24e2e28da764e427ca711f2a4998953342e430c9c9131612aa4dc999292025888711a3b8809162442c4ac9790b62645ca3e1345284a926334d3)
(k 8 24 0x18104ca021468489f2aea088d0a34f44588099a4649c81a4cd4a4314d30ab28655c9c8388ab5349684fa825d4809862ea1092045591f2a24e9763021849c9132021810c22a49c9512da4aa82334d29551712f22dac79a513ab28aaa12568132899713164649e92921e55c2653b272b28948c26480c22648530c898479a64e4549092e42a461a8a9495b31a234b095521e1868d8315295e44f50129e4dca588da822aa939130cd46451436541424186595294e42726c93d1d453c44c4993264859c4a53930c3a90914550426d0115246c46cc955d53)))))
(br 144
(k 4 7 0x13514a56cbc96b07322a604a5a9e4dc4dd41)
(br 135
(br 114
(k 7 27 0x2dd4b5bc4a5272fa1f4b689f2ca21cab92f0bf51c5bd551294b46393f2a6262a28c91321012b24d89989b1664bc9f89910a51c5f94a59d0d12750c5648f8cb2364bd3d14529a89859caaad654c4294521a2ccb794312d44c9eaa20aca1a31d1316e2b45f8cb28647c388a6a0252c9e91b2e24cc94af22e214744c8f9292c464a4a14b47c13a9885f8b32344486907334c32c815348985488728e49c3296711244c9924a46c274c715a31509)
(br 134
(br 132
(k 7 26 0xa52745b885294a9828c6594a5998d1120772951f1736844bcd313e408ad94e17659d510711445f897a0231c308d9161302274d09912f25b4ac8610a2214a295213aaa8528d229a1465485b93a152898d324e36414ea698e4685299a14a5c92d)
(k 8 33 0x29ca1945274b10ee58cabad66589310a29ab88d92ce1362c48dade29a61c611454fc4ed1f1655542c4b91322b22885d4538aba8a58aa20992e4710bb2ae808b58b916b49cb28bb2e62caa88991662fcb395329a948a2a5e0cb26c5c91b51c26c32c26ca716728cb192f5ac4c8b323e2fd150a5159264cd14509493614e49c22c9b2f6b097156c9f84d9875cc62da713b51c1b29397e2c266893aa61662c4538bf0e254d7f1512e42ed1f0cd59c9782c561555330588d916b2e4a70ee2ae5f88323e2645851b15b2cc55d2721c50c22c49c21565152ad8b317e50cb39362e52d16125a5548a8870b1514b691f2ca4fcb889faa2bc849ca1947564a693b11554444a260a5051a3e2de658659360ae2045d0d2214498c7514544b38b718e365130a9264ba9ad5643a889aaa5f455c8d0932b650d2f0b15949688a992184669292664fd25))
(k 8 27 0x2345144b52d66499564b3202604296ac9455acb082e492ae6b88a594355c5faa61728f82ec5889135292aca2d6a681b29295723ea9a520b8a4a24cc733449425aac90131ca916329c1434b4c72ae938ac92711a9981762a4a59334945ba8a56cc59670d944c495632da2ca9e9812c210e6690124e528534594979452b625eb99272ccc096154c5652d0abaa6808a717e15b2651f4242264049498e244ab8bb16247c6688b2664a93b19611614e2dc56881196584b6955424808951594b45ad151155e45c84593b34c1a6a295120252c9c96131c2945ca7a196998b88b8aa2424408c749428a6589b2766486684fa762e529058a8a5b49493b46c2968988996328a3652518e2ca29d1529a0b144ca18a71964952d089946649290b94f428a9ea6610946c4d99a2269d9669f8aa97523e204a589e9464b531)))
(k 8 29 0x27e4b54f21225e2ecb913f10e69c8f0772745585da8a13b2cca595b1762aca298f3020fcd38b39b22b86909918a2b48513b51c2cc51c9b65c2ac9d92d2dc13e9aa3e2a24fca79414dc1368086192a27e448b711e2cc4693b27227c399415c4c696326e4bc2994720256c5046126230c5053914f52c25e4c89625e276a787528e3766188a8d214c9b1416044d51f13b424ad0871724e94d11f3144542654128a4e49d89d1722b485141199404205613024c48f9394b4c7040a8213f16eb38b925e1463e8c314f19c28d1f08127c505372c44284a99a27e52a1a08fa4a5885191f30c5994f14d31c4fc92a6a15929a2acc71cc47cbb25e17b1769da6e2ce15a638b8a8e47c4bd37080a9e4dc3e947212b2892a7e2a28c863a726c859d592724049890d4b425a4c939214e5))))))
(br 151
(br 137
(br 119
(br 108
(k 7 18 0x4c84c8e21a625c43ae62744b8a926c4c83f96615a559620534944947d1324084c8929025292d1252668c86983a9364689f91b26a4cc5d84c9a64884c91921a5cc638cd1722b4468812d228a5445687521a1c446ae24b509058a72514849951323083b89913514a51c3e8b126c849394c423657cbb0b62ac5152511b34cbe8529454241025d96e1564c8870ae9271524d86b07d2ec698ab23241c9c98e0c22646b927266494aa9392cd41)
(br 147
(k 1 0 0x81)
(br 152
(k 3 3 0x23620c8f8d3)
(br 143
(k 8 21 0x25d3308d0e65589aa3665c1224b94a2be1095949a8cd27214aa68a91720fa6489ab2e3883e922172309761324cc4895a14a61819ca509925c8a9390674d44d4c70b91862b48d34c99a1a5a4c399719a314b58c3132324568594bb494639153422b69a91b20413329424c9912e1d44e88509a97692aa25cc8693915134c5488d102448a38d315a544b4851cbb16e25d452a65f4b58990d32ac6191b2c4133515511b7264638a929a204a98c32724252d)
(br 150
(k 6 19 0x1024944c8d31862554113e18e30cad16e314aa859481326a284ccada8227c618b3236684bc8956c4cc9531722742ec8d8b912a314558d313a68446c9918e30c2ed412a61929caa217b5054d)
(k 8 25 0x1510cd17650cc595115a2ac54a820e26485d08d4e4308849020bb5049c9514cc31d1b0d491b19a544348e22242097d2d61849c88695d15a2a541286a288492245456c549a11ae2dcad8298ce1856317254c2824d98e5d84db0e266b58528751e44e4848c5322724d295d1322a4ab0a939431c9993a2b62b66baf630e5149c9690b91f43092e266488ca95528a2829aa361594d5150bb34a0c94cd392a62ac5491904ba6a3151b0cd4348a83947d5742ac548610bb3344b89d18a2e49c89116e8488d8cd2342e25d8c92825ac4ba4a2661765298623624446d511662dc929321923165d9390ea23453cb30c92ac334831ca2724e8a098a2c62dd0731d6524c5889f8394c71a68c96730a5745c95509d2129c8b28c954c4655b14d27e4e4c9a1a0a5424598c32d65645596727e34c638c92865554509d0ac9a116eb98b3a828485ba1a28a699511ae46c8ca662b264c6b9692ee504639534953b))))))
(br 107
(br 89
(k 6 16 0xb7a76494465412d63b8b2aba13443c429264c927176093324610ad27e4648a93921a6c8368c94b423415e9b88330a4c893061495350419ca6189f9370b6072579412362ed09)
(br 159
(k 8 33 0x2ba4b88088488d715412a42a5591796142884486b0fa3885d13b4c4a889117228241880a5a1a451d7d13332402658d41212224a195d0b64948a93e24a8c8469512fa2dcac92d24a3195e1220a962c6697d5048a95d0c24c4a89251012a2334a0aca1d5350468892661a45c8632324244895e6c84c8890c21cc9686910a3644887513a4a89a9022b4619561012a25594d13e2b49693b10e20c8688f13a1d440925394bd848a4e43c282578a09691b256c489310d652869052b2e454c29472aa2446686b2344d47313a1d44088f1352b45c9193363948795110e3251b)
(k 8 31 0x6c8ee13c8941d4126224c489524943195e1549682bc2dc775ccdd9b7171614cb8510c2868549722b4ab06b5ec9d8b18d90975ec1dd6712a4c4489512ec2de5786ca624ec92857ae24055305789517620c8493b0aa1e4710c2132989011742665048492d12651cab0b61ac319a32d656ca997b2de65c5b8d20bb254750991b40c6b998524a26409da8224c4b97654cb4ae6224c296f2028684995a1e4811b715e4042c9a32a65bcbd95b2761b4c910914d2643092d0bb4cc92a1e25a43527032e9aa82404489312a223c0c69988113a4a9564642ecad1352e48497b1928d826a579410d21844494d13a24439881192494cf96f16e5590f01dc9d172869762b4938f60952a25d98615e5342bca510e58c9b88f0a513354430896a02274569561d440852a4e46c30c809511025344a88913a232545330c2424929767284d4a896b25a26aa08912024245293b24e57843326274bd8404af3949f)))
(br 131
(k 8 28 0x5b1925d96f18e3245c88911a1ec4895d0b659449c30ca89764f83899a1565482d8c395e4d86392d34d350811a4057ad6b78c31012a53513a504b18a0a4e33487857a32454348b9aba21e3344189d2c65cc3593e15e3d93212d2646490a28230864a7626a5cc878a895d4ec408a52022c44886395249c4e96354c2e431d3511a324968bb14a2caa08c313e58c4889d24c26480953176184d91652a24b4a08c31562b45d8a08ea4e5090b10bb2a4968cd1a62e4b29514cc099aa2579561564890921e1843888336e1511cc5594f54c4396315b34c5ad7b0a89569b86993a21e4f92711e0d92646989d0c26384c8933141324995a0ac8e640537126194574ab266254478c70c227426ea89922b4bb12d0bb424295192041065d9552b662cbe96726e18418cab29e21c4f9532c4e5)
(br 105
(br 114
(k 7 26 0x1452b29b8ab11e30cc497108225d512364349a94a15e4e833a664940a228a494d923e10e3653b13a25d512644a84b839932488398ad13e4cc6184f26e5a45d93912a968611351869888490d262194309352664b54d18a16716626a9b94f264408559862fa308bb13a29e8d829a1a29e9c89ca66588224a523631c868812e64b485)
(k 8 26 0xd913923e51c4ccd913623c2b43653730a4e44d966099364c3173334614b94d434859a7608727c8508d8872544d44d9561cc5c89d0ae65c2ecad91b15a26c9d9970ce5983e83d93226c6193b212b395e09516253c3986d10e4b44791b15a2e4409374d44292e1562cc274d91724dcb704d91a23e5682b49b11e23cad10e1644f8b721e46c650ab4944193b08fa6a5c9191655349912e12e4e93909893b34a4dcad13a1b23e92513b2e4b2a2a1b21849d91f0d60ac3688716643c9c8830fa2dca689d25447cc50b328253cc28892722bc5690a2829689a89a932125212a09710fa3155913a5347531c27c4b45945997611241a8243c2bad89414e40c2a0a6614a668ac972063a7229986165294294894242ed9114f02ed4f32ebd96e59c4388f0bb27259ccb9721ac4188496631d71065c535c4598c70c24b58506c86d2c42e94d0b14ec558b3172282468a50b94243886ca661625785290a4d82754d1950d))
(br 89
(k 7 16 0x464564b2a4a2662291b1915e45349d91b21aae93926221a8083952d26658a9a5642e97d0ea614468a51924cc939796ec2623b98b2b649c8cb2e0929332364c8a526c229b22b21455949b9252945b8b690218426d010a53642953125a84858884aa231c98901272184ad)
(k 8 29 0x5c9921d44489d16e1842bc2bc19a38936638b72643344945c992408a894d4044a8564994c4488995ccb29011021fc938892725744289121225c3d89519a2745348327c6286495a09b2026393127e244628b90fa49421a4c93f2bc8d87b2a42bc568c939421aa39370ee4945c89b1525286650d2d24649891b10e2043093912225c2bca92c413b26d0d29a4fc4884c9ca4252d02e2639011222749b31665d592de2b49b8b90be1ac4690d10d1325891b0ac9363d9b204dae69c8d91122a49f89113b5645691b23254472a661091654050d1624648a89f0b28b126686a4a5544a8611332042124dcad95518e868c913e9d8162ac8510ca154b489321214c30a1a2155d0a5364489312a24b4bb))))))
(br 119
(br 105
(br 132
(k 7 21 0x1663148f8c32724c44892111a4cc5f90d28a2145d94d0bb2eda50fd4509b30c9e85da9a0e68c8a89b2292408a9b324c49094109d8c324c34a1a29a465371411325984997e125186b290d1024294a12e2661e45f9ca26c538ab1322245449118e3151b1631372949c9852a24849688f8a5264ad14d28e484b9)
(br 134
(k 6 17 0x204538c32c490824c42ae24ec249491121e42cc810d21869094a17d5c42ec5308d1f4aa8a72e44e48da6a3893b10e5244488112a2d2498a711a484308972724d496a822820ea2e29494a5549c93511247ccd)
(k 8 35 0x232394b58c717610a66842b0a5549b8bf28e668a50e251c4f89513a2ac638bb18a554930a56444ec8713b5342ec9d83395a61857c4ed4146c6194726e314aaa4219a0c2b28e55244889d83499a16c31ce513aac9390c712246846c30d3b29462955242335310c34b423653853a624dc9d89d11a31c62a3e136464618a710e25c9c85b2c42a2a793d26e4c4908992aa2446292d2e4b1872894a664c496a8a26219c4789710e27cb194710253c4c49914e2345589da8231c4294925a514618c51724e4668fa0989262c4911ca1265d8ad25a3653504993b2825286c962274729213324dc6392d494a1854d3513a644a58bb11a1a45885b10e26c1e5712364a44285c9b219a2e5332428a834861a5a2c45596b2fa54c429452e6594b18b2a2a36507)))
(br 141
(br 93
(k 7 22 0xad1022a4a52761ecd38912d661c0f87726a204a2a662be4e8a096254c0a623e669514ccbb92725c5254b0cd4dc558648a7aa2093295412c614a988a0a6a12e4085292a192488a09522a655cb10d714525cc3a66102668fa0c7296544938330e64d46126e1749889d1922e4488a517e59857424d5f0b3524295712422b5413266cca993323e17509)
(k 8 23 0x129242668a7266649632aa434969151454d4b914512e4cd5109a9264b4488ea2aa5f9362a45445e4ab29426c488fa12e3249089d29e334998a935c9385f8ab1ae295310638970fe52c9b0e61f4728a518a2fc29cc95044cc338a512e2a4648e52c43146399319a274a89532662e4488ad42426c469650e6308b8b0a19253846a6a2fc3386b9723141d4950a710a4899a1267286b93a28a28a6b9521ca5884a933162274948b91225f4d91570732965394a26a18e64a5a17d36498893a6a075365411625ac4d45b0d91344e8c725a3244984e9352e4991651ca1b24cc538791025446689d17d244a5424b3))
(br 85
(k 6 24 0x121286425652a22a2a0892a4230ca19072942a52d1222e45884b51924a9484f4a529a24294aba09e21a20d6347c24a8c90d324bb1192426393f4ec58d150fe18e59897)
(br 99
(k 6 20 0xbb1192ed274a5410ba2dca18619392aac888c9261d464861a4a2e4868668bb1922a4714ec324a394b11a46483a420cd465510b92b62ecab97b19252d1f26a45430d31)
(br 77
(k 7 24 0x25292852a1224aa5886a5a25290894aa221258c9393129a2c4909ee5d93f1270b34a49a9871621fc429552422e4a2842a2a1622750d0b32fc214c90660ee418971252a24ed292ba2a4289091094344aa32214a29631094b4aa884a4e2444a5210a5534484b91414d4484172b9965242b1a2a5da6610d2422c48a95113a25a505290835f42fd5b0bf2e4bb1523647b8a2a9654d07)
(br 131
(k 6 17 0x14513a9d93522a2524285da5a5f43f85da920faa585da12186454930b13dc9b8464a51723dc938cd43412257cc326a4dc358f729690953)
(br 53
(k 6 27 0x16e5288912a3642385b10e1ec59884972314294c911a2c430d272861092ec8313229c3c8619224fd3b17e25c49915)
(br 138
(k 5 17 0x5312a2a4539190fe20cb10bb5c4668b19861d430c8d1574849fa662644c485)
(br 165
(k 6 25 0x1515b448852aa2264848399865344ecb113b49c57541464989352aa24a9b892a921654957d125214a28424bb47c4b47f27e1ae4b85297217290943)
(k 8 28 0x9305445750d0f7424a51511442b45b0a0939435291414b4424af88f13e16c9891947c10652962171294548ad12a5349685289f1868c8610a0a32988b3a3e23c3308c94a14a929925d83b1292325a4a88751922344c8a724a47c598f625217658a4e1411ee49ca51924a4468a74853b27e25c30c2dc6b93528e1dc274a71262d8671225ac7b861892a1251c3e8911ec4b9292e25296d1b2424a48850949412950d0a8a5250c9297312e5246cab2119294ad07f2a44786112514f2b2335292a64089d89d12e58cc929a5549a92d1225d88492d5144a52709d9512ec599622122ba8c95f25a4d5211291922ec588ad27a5649a8912a2162939722ec5b95d0f2364a9ae25249c93d19a254628a71522b42d9351324b4488c916206baa6529592722a42d88d13233464a321ec5c92147d33))))))))))
(br 123
(br 131
(k 5 22 0x514bd8ab2b64e4b79692c65744895115d43cb891913219a9984c8ab54ca591524e48472935)
(br 105
(k 7 20 0x9f93143c4987d0b931ca493b25a4dc21cbb96328a52c9889b26e8494f11e18e52c9d91927e928464b32c490899a824a45140b12e2ad93624c4f8bb4eca994f16e14a598a7a1210266859a6e8693504989fa764d8cd2422cd15)
(br 141
(k 8 29 0x1ae4d4b31523149d92712e2c4578a55043240955cd412a259864a924a48c96d16219aa793b14a9992d202244878ad172408d928e574348af11a4ecb186b94527a5b45c93b5942e8a486ba829a8309264844045887515a574b8a9e141242a4a522949b0b31ae7283144e966324448809522bc5693b172638408c916251c9a96b15e57c5290f15625cc1859ab65d835c3ba6653c53cbb54c2ac9a8b290d2ba51c2ccd71922942ecaf0d94d490a829b8d18498b99531cc948c907723cab09b31c5c453d5d10d35c9a94914f4c421a6ba820a8aca6b8c74644046ca4e12258966021d41294ae8a2ad649c9a8c921e598ad12625c9d8c516231ce501dcab26a544cd9191ca25aa983b92e43cd70f624c2c54f4cc99)
(k 8 28 0x94a6e525412e24e414ab9891172554a292d12d5fc5693d2922bd3317358c98859a9e119086a6694899a4a6b8912624044b97f26c4b53513349c26ca48a51321f44086326a2a47286b06625c9b90113e4fc6ba8631c2924fc9c8614cca890116221aa18a913e3946396b26e5143e93143c5044a4611924d480a420a528228a4e50d24e2e53332e5fc4cd4d2425744f852a6e31d091250b2a66242a08b12b265c44a1a4c42b22c4c88ad0f6598ab29e484b495f62c8089092d4642cd432fa5bc9b8c756c6ca3253cbf92916223c93949242554be96913357c2cd8713324c4b997262404b98a78fa2529b9431090fa8793554c54c2ed4913e554ad93724a141464ab2024fc9a87d52c49515))))
(br 107
(k 8 30 0x948564a513d264868a8a4a4b42324e4948a62643989dab2b2827e2d899204b713b29c5c5092ccb5a661512cd192525549693d0ba29c3987b2f2424be9911ca4dd6546c10217686a664a54d0811ca27454a0e1663086841cd5328a46d3306e50c3087d12e4544a8bb24480826c1dc434714cc9b8871025992d0c24042bd250f62a64994b10650c3e94f12e274c902a484ace4b53307d56c568ae8c22543494b286a089d9860a52ec9493f21a4046191b49c4ed3105318668c649532962bc84a4229e2f652db72b668ca8921192264a994347c30c7292725a9a89f)
(br 131
(br 105
(k 8 21 0x2f650cb496f2824b49b847d432d6674aa9411494cc969354840f62a6b192d16e4dc4e89326a9089e2821414a4968932d6b194913954c2c4752422ed7b13609cd195b2a6184b194114e5ad4f1415548784087123e54ccd4342e2a18aaa6a43cad9391221624c8852ca1626c92d10d524a8941266ac83352152c282b298528a2bca889115a314ac89929684823ea8a325290d424a492126a266a094328a29e564a09b228a4a8a293a17e488c516229e9685283995e2fc4a8ad13a29ca18b125a879ca2520b9204578a88e22dc258619564c8a1a6a29c4246111f4844e54b0c3504c7)
(br 135
(k 5 14 0x57a66424a19492045889513e24ca194a32496891202544a58c7)
(br 97
(k 8 23 0xcd0ab15a4842b45c90925a408968cd4045654109623e9a85695e2b29c8409212d64998e31421a5794a04a94a29c498c515a1e43d95e545330b189523e9082798e4ec4848530e5bd71282334278af0c25349a8594a526c4388f0af2546392d434bb0578358249761a44088f2d24a86120c184ab08657c5f8578ce154a896223e58c4291524e4049092d28e24c4ecaf29243416cbb18a24e484a50bb4d49f057a6a49c58ccd24431c31caf1624cca38bf13640416cbb122294d9)
(k 8 24 0x24232458ccd24e4241ca52466ae2484a50424a525a8f91524ea28908714a45155102ca96902848af2423644a95919549c948c9504b19a529e50c248572b2464438b8a1a2745c93707d4a45cd492942bab88890aa2748c8e526e5a42828ca96212969150e549c28a729414044b5912042cea089f172404c9129172324c712923249c668b930a5eca48c20fa4248faa22453b05ccaf10d20caa9412a24a48c94f24e2fc6c94b4cc4f9620a54646493b12a50c668a0a4231c4cd290c749c4ccb126a53d5b))))
(br 105
(k 8 29 0x5941c48488492526e59c1c4424d913a3343a88554cbdab20b62c898a92184425650b32444dca8859a86258538d609b95b2cc48ab224c7b063a624a93216e9984c84c54d574c895b2ca334535090a74cc81084aa2534e521a0a74dc409ab3366449f87d21a2fcb3829d0d50c92933084a7629c5f8599362555b016ce54ec9fa6224a3594a1432e4669312121ac9d93326e4356b1372b62fca189128e4c44a9330fa15cbb0234b32325ad7329c9b8ae96b31c4dd511121063889b8f614e4393919a14e3085f0a726cc8a762fcb39790ad8e2928a48cd232998bb125435290812b614a61c5d9792d624c7289b17e51d2926e8d8276ae97924a8683697214e59859a364cc4ec579322b6bb859a620730b6244a70f67284d8b9184b1)
(k 8 29 0x4e862d6521a19cb197b2be554d3ae22dcad96654c7289728e2622fa4ccb30b316d28a1269896b5cc408a921a538668fa0b35cd091092625d95146c2a23b8d925a09c2385da125542b8950ce58c9f8e52b625c869472d6b3816e59ae2a682a2598a8a364642cd012ae528b9262166948b9a1a27cbf09fa624ccb10b149c54c14a848ad11a334ad8b924e24ca38972aa488a9a324a45382ccb9ae258cae8e51726acb292d204524a8a7a2924a8710a99665893f56414a26c2663994a244648b12fab9aee544264d908d9010e62dd731525384d9191843953105ba666685dd332a2564af17608e29d272ae21cb310d0e258c9e95b24e0772ccbb1ca2ee8d9512628489f11b31c3e96b4ec12759c9e8b12323344b9474cc9893f17e26686a860612a2122728a9ae21ca588b72d625ca385992616286a6626650c9b2024c42cc9518e4fc4f90629a192159424bb524ad8b118e264594e50c659ca992525250d37)))))))
(br 119
(br 141
(br 107
(k 7 25 0x732743e9510fe22c9a9210e2073524479022e453d4311247cbb0274812ec5c95114e36895055902db850c4b976c585c8ba2342549903f82491629c559530e61b4388529322a63c8a78f62e41fc5c90e2b42049393a6c84e8e5234b305b4b29152ba8caae2d6b786cb0e25c54c9294511a4fc771652e45cd4f26a9986c85cc5954b3645d93365452c43061584468ab12e16ca30b328254cc90c91764d52d)
(br 114
(k 7 23 0x234268a98932ec998ab12d2043ea762c24a9350ba2645982a99229e538bf1332c4ad8a0a624d95f14631422871153214698a308b24c4a88906f484998939b25d8870510f22ae999210d9104b313129c2146491a2ae10a3794b12e3b8598a711226c3b8972c41165d8a72865251f0bb146204bc9211664cc3c95a15f33650ca993355c939211625f8364b3264a50b1132324c295d2a62fd25)
(br 81
(k 5 18 0x568388661ed4524c998d912a1f45f92514e224cd093274628b126215a8f83791a22c96899)
(br 100
(k 8 29 0x53ca52ec7b8b318a21c5c8c7282274908184bb1ec4684d90219a2cc990a09365685d9561761165588d1c47b9665044c86d0fe1e4a984c98e224838a718a2b4258730fa06f4ec9b0732fc28a164b887d27a2645293b2e4628ad2742ec22cb92ac17c4d91a19b0cc8724c2a624c5290a3148c92528621c558572823349714549c5881726389926a514b33163145f84994e19cb78669ee18c9687d1622ac9989d0a71cc2ad0713b21c31c6692e49c5b16508519a234b90f21fc588c524e4943e89713a2685d92518a2b44c8a72763351f)
(br 67
(k 3 5 0x97234b30a21ec58899)
(br 85
(k 6 19 0xa2a8227a389792425294313a0ee928e9a6234c4b8a718e2344c8c516204590a1cc3097654c908d926234ca18a72e44ecb3)
(k 8 25 0x6c8810f22147b8c731a25c2cca08451360a2a899a09b1326688512e31d7f13a29cbc83358d2a22cc3289927610a2283492a1022cd4511a6849a8c219a2e269a4214a4ecb109b09b6152709b2822041789b2425687b31a3086692e4c4388669332cc455a11161f4292484409a109209c690ca2541c82d22a4c4a893a0815acb12fa1164cd35041c9b4cc3d87d17454c598b949c4ed2508b28616641c238e62fc4a8409074cc17c4d9121715147f00b2a63b91f05108e07c388771a624a5f95324c24c3b8428fe3642493b0933dc3388105126250caf9163e83e83ea8a4cc6692125c2cc5f49dae69394a0d92423484099a224929350fa4c42e857c22d4129ea18770f75cc9387313b52449c6314325c1985f9a62ae9984e93312ea994a1724ec5f87d1b25880eccd23c19b4eca525a274b318d0772421b44092d2765c4398891621267b8b317eab8a79b214925aab8ae49c9b1bcbb)))))))
(br 105
(k 7 20 0x51c3349911904da2a6684994a434a184e840a2a46426ccd26e5d8a0a728381765c9b25046196214726ea79491565acad9154844cd2515d2325151f11515a3953f05c51f1ca8c8b9266a588f97133650c99a62cd8e518e19c969452de52c9f88f27253ca09572d621c4d8ad28e4cd3b)
(br 85
(k 5 22 0xbb1168689d2950724a4848fa7661cb793122a54c6c861a961fc6389b12e4fc518b3)
(k 8 35 0x13b24e2fca48854cc5c94115a27d0725a4f433e9985293b49c9e9775cc49c4f96b282a78f72860294712823649ca762c50724e868838c2058a76394a89492b224e4ed454cc9e89997220ea793610d4cc364a50ee64c498de30e98822c8128225c5693128a1a4cc845b0e464cd06395d22d1f0a0a765948f9ae28a49ca309da3253c8faa6266a58594648b10e654c3d95908c9ca4d4628a549c1ae7b87b11a6353115d21a66852a922e42692d10a998afa7e5988c94e11649c990f709f24e5da421454cd2504e9722cc5889393657c3c89911a4fc66a2a21c10d294bb19a464a59151ca20e4547294b2b4a98c50c72d602db56458ad28e9d9452a652c9a8868853944851f18a0f28a93149c4ec4591f1729f84653b11947c4c8ad09a4549f85b2c44b422d2717e3145c8932a22cc538b111a2649f8790e654c6b886a762427295f4cc22aa48fe24e4b41f96b24a4fc4991523e2c4a591928cc3))))
(br 123
(br 105
(k 6 21 0x5d93b4dc408b3067294418ad28e2644dc5f92543c33541202266a2859a6224aa5859a3221e4d8a784099a40456947282264a2a0e13b2e48398e19a43c8a93127c4ed21)
(br 101
(br 100
(k 6 21 0x2a24851b27e5249b87721e46454c80a1a4543885990a224a289d90d236514939ca0ca594a2889276404294b321a35d4108b1ca46c7d099a1a4842a87910a5148791527435c35c9d18414a459621ae39481)
(br 154
(k 4 11 0x46d5d1274cc3c9251122667289729e484808d9)
(br 88
(k 5 14 0x43c3644e97d25a28d3b654c29592ca0ee929154348091b)
(k 8 29 0x24a3944b8552da564279451026b93127a1335ccbe96b2b2594af94b272465250c621a9f8b32ac9383ca9e10624cbb127126458458ab27224c5d92728c4c4bf1192dc12a409314dc494408bb1392cd0f11b106438434b2a665048c91b2bc434379532822fcc29452961ca8d868d312365bc43d5f2da51c176728d91462dd3b2a62cc435270caae9970559854ec4ba1a2dd330ca2fc9397d29a594a594559c2ec3950f24e52d370b32829e82ad334fc46d79057a6646d210998b32ca254a590d654bc93f28aa182ec51a762dca19532422bc5f94b27a5156b10d4040de484ae93d2e61e4468330b68d86b96652c3e8bf12a4cc5b93727ea783489f9669285749f8bb3361cc339a926e43c869162543894528e08b2ec498830e20e2664492a22349f90f0714cc4ccb717e2ac598599451e4e524a8c94a2ba1bca897915e0a553d2108b254b5937156151465330ab5043d88d27e266878b724a44915))))
(br 141
(br 114
(k 7 15 0xd724d571bc2cc8b1ae528a32646b95330a64cb0acabe9312ca5144c9530baa484c4b3364294584d92c42cc5da4e31c50cc90c08b1262a79252a646466cd92be43c35d5721c26426cb1192968499432f62344c8a19624cc648ab05354d3b)
(k 8 30 0x9d2645c94715a8388f0b2a0ea093326233626c18e3498b2be41ca08970fa174648a315e5d89953c1744692126654c9514f294588af899a869a92704aa4229450cad0bb18c999731465945c9ae04599a1554f10e1fc578ab13a5b44a8579655cc5194910e2753d0ce3344a87b5144d91924e12a102a29ae0cd204ad14f26652d430cd4d417435c468af0e254cc921e50d5108121e2a6499354c4324bb063932808255011ae5249392d15e2646c8a2992a08879621851413642d9ae2141d89317662caf86719250c4689ea1e116808808715e44d53308b176a78b129452445a425982824986b935364908bb1332b44e9661a45884994a51c3787d1725f829631d8f43c9e9452e255cb28a5a9e504cd95f28651cbb93b1762249a8a50d22c525))
(k 8 27 0x5c89b14649c9aaba16e0a55043db2635c9a820d0721eb283e93e1924785c962061505630b18fa43c45936136294a309b29e3789baa610a93a1a20226e52a4214f204468ad1325b4588a78cd294ac86c94d4c4a2927294648b115a23c5189d29e1ca594730651ec9385792a15e498988d70954fcb393612a968cd1bd1caa2a322625c9351814842bca79272142b46b9451313949aa929984353310649c49d01052a82838bf2f2a1821e26d331cac58ab2fa4dc2cd6b232276464b128e232a1899a6a5044f8c74942c44f89b0c709b22d070af49c34931137484484d71212545653516b29e668ad4544dc6c966514989ae5fca0896ace1ae5f8ab99a1aec285ccc296129a5992a1663354927a2629285289b53cb186ca862e49387d13e4fc9a90122a31d4b))))
(br 135
(br 141
(k 8 21 0x15d0b956c438a2aa62b4388ad9a62bc2baada022b64044b94b22c56cbb1454945155d15d4ec58d252ca2bc8cb0201b2bd0116d54413b525732c25448c90110eb8880af20ee5896608718ea496b4c45ccb09250c7404a88b10929669881bca74ec26d6b4fc26c528992fc29d330bf1661ecc485291a262589530fa51c518399774ece50a315a3144e8a71723229889710e394588731768f84e82c499966988bb1465b42b89728e1ca55ccb99523e15c6c8a328e2ed3b1361a44c47d2f26582664948d17214a4e8578a5264ad8bb8c61023d892af214a5384ed492024cc5293f2a2a296615a2b84097615a348950a892563c19a5994a15e6489714640444aa65acd7)
(br 105
(k 8 27 0xce2eea48932a64fd330b32dc4c56b0d61a42e4772ae254638729534dc2e47320e08d29cab93621c5ec98a8e2ec5750d0c71ca8f8a48b926e2c4a28af2ca404b58579ca4c8528c747c5d8930a528c2cc870991840765792a132449390b34342945f5743945687913a3148a885116294349490af2545984110d067294810c227e3953118e5385b85294e6bca396b4cc1c45ac5390d2b216b31c5d93921a54c3db0e14e4988b0bb2a6528b356c225470a71bc9985f0ee4da762621664ec813345140ee9b8a31063353b0a547c9f)
(br 99
(k 2 2 0x2ba2cc8b)
(br 79
(k 5 18 0x16258a1a578bb22ccb20e2fc58c459362b42bd9314e2cc5152510e1165c9872f254c66899)
(br 101
(k 8 26 0x15e2e24d961394394812a22542623984dc8f93d39471133104328310e511a408204e52542043eb360e527e45b1209d10a28cb38af2922eea8a662b86c8e529c8094a0e224c4d8f60a326c5288913a15c809921cabc852d3114a9283882cd3b3365649396111626c498973125aca516b136364b70a314413a409762fc294c914e1763085da022c2bc92543414aae92d2a25943b8b30c20d24e8a3232868aea6e45444a76154b390128a47c9e92526252cb10349ca0e24e88512e15cc5)
(k 8 26 0x1870469461ec468cd27e4b49b9021c47285cd492c2394ae8bf5c45ccaf13b1ae334a2a3234e5ed5103987b56c6c97b1772da9da621b21b28c9620772dc54cd737a2b6bd8bf0d728c28a3b8f60eeb386b99b69c292ad94d1ae69cc797315e39458a4e4d849cc787b1924b45892554c9897630a2fd3907b0812945448d31e5646c8af0d71c42a2c78b72b256c64a8a232c08b124ab296641d3328e5ac2943248d0a3204d38b90ce1ec204b70d749c5f9370a52c404f1169d8e20b315e28c26d154ec5c92d2c41622b6b2a661ecab9471b2534a990212a3089d8de90226ea885d22a6b97614a4dca70bb5e4524595814942c50107b2cc5193720247cab9592d651c498b72044b8330ae6645793f0d22243e8a713266a1a0468b72cca99930bb8d72dd3b0b15144b872a4e1762345392a0fe3647b0d92e42c46b8ce1ae214588a724e51a665ac3e8cd2c64fd4b))))))
(br 105
(k 8 24 0xad061ac65c4ab88a92a2bcc78a894a1862acb597b25a6948aa421264b44198f0ec1212e5635242e45691531ca9a8629e9b85d94916b4343b9372ba4f44c99a16330c4c9412ca4b4ae8c529ead830d7d2824b547043486986be92d28ea78a71561fd43121314ad96528229e2866192d28e56ca096558c484cd0ee574455374e42e6a197d25a5acad8cd2a24dd3505ed734e463c434cd15e26c96976272a395310d5045688692d1732bd3514f464aca66095484a989ca6a808a197d0f626c668792be5aca489310e5444094714320263822a662ecb192d282465451410ad2928092113a21c5c95112632a468cd0ba2942745297619aa38b11474d51b)
(br 141
(k 7 20 0x2acc92144a92122a15f30ca513a156628b91369099a2e4c70a72ac4c96b0eec292d27a2c69094117d594a28af30c528731264ccad034abe2746493d15e14634e1563498626cc72665ccbb057a824b4619ae156334334d751c1566384d92153c8087310e3145c93314a1f45ec399652325acc328e22c294d754c5885c5450bb12d2b48f98763c0c4710936ec43840a422e46481e456ae2484c724e9a8bf)
(br 97
(br 161
(k 7 22 0xa09411a5212945ecbb17e29c518611211e43345d9021b4968a89b21328a8669351465684c89f59412d484419761949a8992a65c880a8a1021c4a696331a4e458d2105154410a5c85515e28c5d88b26a234930812ac2e46f28215a8098e07131c404a51022b42b5410ca8d219a4595728e504a88528f24549a94f4842c6264c757c4d52d254628a38a50af694969650954d44084d2ae26a58d1f2022b4b1)
(k 8 24 0x455bb2b61c40f25c8a311a2b4b18951563349392d2042056127250458c4f92615a378a8856d7d2b2b19a51635fc8c858a5a2d649cb395d4ccb78bd85da66bb852abe26658d5305dacaa4852a9e534049294a8885096b18d72be4b4a7899504214a99411262545c8612be4b46c8cd0d29c846845ad61bcd997d15e564a996f2725451509917263a1a05ca668694513e276529572fa47c2025789f10e4cd2717b57c2b49913b54c4e44c98e176584cd4d40852bc6caf25345f95914a588cd3365844ec814344f8b1abe5bc8098128226a5052d11954c3c95b2ae47d470b915b50521))
(k 8 31 0x2ca58cad92708626cab92d11e2bc4e86128e4d4450ba0cca78b987b24c6484e98e2b422c9518715c808b194f2c40b649d732c61266389b04f61c3248927c106b190115611613e49cd699b5ccaf886926102a48610ae1a480aba126a78a611522c31c4726e524a292709e55d4309d0a5434a30a510a61cb696736228c125950aa5cc9695116214a4b45892a12a6393929249ca2a8205793a4a8d90af4543d8b92a2194428cd19225a1920448ee9d94a1b44ed1524e0ee6b8cd0604a50b65ed9519a2e46c8850662a844aa216296a1a1026948aa92298b287729e564938499b22a2ae8330ae053294850af1ec969496142822149094a56450493077694295850ba14a8c8a0a6e4b4a487b0e209b214810934546c8bf22c1022745ca1a614a88ad16230945052ae614a648bf15a49c22a6c42f847192564388b91361b4af2c490a6a2821636555d29a614968ad1a533))))))))))
(br 139
(br 100
(br 117
(br 123
(br 101
(k 8 30 0x11e226294c50f213cb991f0de13aa093d25266c2a86b0c64fc2287511e4091215c2248d0861dc4fd330e22141b42663b91f3064ec369131169083191e14423c7115f46caf057446902394aa9152fe4fd5315e12e4784310a60c8d86362423c910e508d23c4593522a3986289d0ae18a3488120c4541ca2f92e49846c6f13d13a5b87522a5080ae4595ebb82848f0ae24c3b9821134e48d9752aa4acb792926a52c22c8308b24c2751f22a304b109711657c438450f212e579612da314484a508d28448824d4f0cc464b108b0969f8ac88b2dcb3)
(br 99
(k 8 24 0x16615e4988317f21c2782788e57c20c9326a2e6468af05e21c239664bc3e8450932744c8691fc5253f0de29e5fcaf8af17c15a8a8ab97320c9f14901a4a125a684b0a7a4d46d2ea234274af1732b44196313227c8f12f2ac454b988a972624408850632e6c287526a11c484ad0a615c5c49088f24c5ccab13d0ab24cc11630ae2fa3e23e2b44a4ac9212c2554b948c39423d4f0992cca69412ea2b519057854d212aeaa9854e4ac850a5a25aa6853d3951c52d9513950448452d2d5d44e46692d4d513)
(br 91
(k 8 19 0x12b13e144559212e629255cb30599264586292f12f2825992913e9685c95513a27ca107f25a728568a115613e4ea7603f92e5988b59c5cca79621263944b4b313e33519081292394c11531625781a41d48f1321945688d22c62896966304224af0812844fa26aa9350b652c308948aa12f2e4e50e51163c85cc729264b89096126a5052d0ae8d262825c81282224228650ea55c0c24b98a1029d89a2a64d44f8621442ea4e9821264d4b11412aa668108310822e4274ab0b91441e8c12bc2fa9092b25252444985284ef)
(br 87
(br 89
(k 6 17 0x85554931592fa8a8871154a4608ad087284229410b927c454991155d426448a6a12f20ca508b1263044389723c22cc5)
(br 119
(k 8 20 0x1f45c92b15a1564b44f94144c1f45caba18a1f84f8b64cc4ac5dd6b4a4276558652ba4ac99929142a9827c3f8932ac1f92d26622c2d8a118c57c6b09485355c3488d2564cc831132a64ac5695b2d21f414d211324b49994114220c9717311f1cf54cab87f13b24cab0d622c4649e91f20c2c49e9534cc54c5892e1264691e2c4bb858aaeb094708f47c4c87d08562c55d7d08f2e44b55308f64c2ad190662a69481fad625da70908935ac9d121141276234215890b625d3d0854b457535162276121282294935cd7713562cb1824c8553d1b)
(k 8 32 0x12e959412be1634ac4ad8327cd794714265c58c4bd2b4ec4ad731630cc12c4c8a110e1bc9d8862c61d82f849a3e2996109f0bc13a9d8ee12e4588f8ae2c6558b187e326d384191e25655c55a6613b47caf94726660cd383f18c2745cab62560ee99ace09355c1ac9485f1162996754c4cc2e4935ac64c27658c5f24d4f00f48b0be24c419621ac3299b0ee26ac492111a25a23d5304291e4ac329412661f8628a98770be9c93326ab58a093a1720fc5593e898a993306f20d1b)))
(br 89
(k 8 24 0x1331dc9591652cb791914a214ab84f533256668995cc14f1fc4c92b24eb9922156af8499290ae2c49a9152aa56cc0b1e0ab2528ca7e14f24d2f09317c2e6228c11324f86307f0ee14c504aa95329663cb7a5619cad92f1de18c3bd4f284106ab90e09e9de0fd7313217c3b91913e4bc478c526a4b8998c524e4ac409592825549093517289877862877126242aa94f0ab4d499a5e1dec0877ac210e078630454932444b8ae25e4783708527c4a49a93211454c8b13510aa08bc92924260a9212f4841b9352c259c4c87715a22c54d412520a624cb1055962162a0877aa62d6b385f11e4a45b155284554850a105354c2152f1535549a8132a692f156628752522b8bf9621dc0948c8870611643f9292ae2f897a7e1989f0551152d)
(br 119
(k 7 23 0x378a546cb5ae652c8c84eaa62a6438ab93e25a59c1dc9d48c504409212765249a91e1fc2a68d88f56c5052f121282aa84f9231c45884e9422468f85051958c46c978811720ae22c4492126a47c8f07327c508831772aab18b12445845252f2de2948c89eab65545888ca52484a591f26a4b8b093918b5c4be872a9a4d49089ca8e505130751ca4d4918a123e44cc1)
(k 8 29 0x2ba09d0ac8993e4f8c5126454af92927215c6706758447c472ee14c589332b611f25a9c87292224c4f89c99a2e28a92924223e9a822c691caa689091f3048f12312d44c2453921c27d470931825ac298773129e89a93f5040e54b58d2fa3344994b14256ccb96f28e14cb599f2bea989c91f29a5f4af94b28e4a48a87327a24c97058a3e25cad89ca5a352a08bbac21ccae93522a24c9488fa6651c9e8de22a116304998628ee25c8f13e5ac7f0b10d29d820c66a664a420c9d1829785e52d2de51cb893326aaa89a95f2d218c9497d13ea491b)))))))
(br 98
(br 87
(br 88
(k 7 27 0x1390d2478229166b449897012074269752aa574ca99909711b2246d072ada46c439952ea1a4aa8aa05a96855a0608a248ca922122094394555340da949752aa5c42e94d20618808a45a7a0d44b91b0e252811ea986f0fe20c4d98904a654369991149690329a2447d04b8ae0c4248a50e22e4b88b227a11e48a3215322c8392f256164ae91b26e4a515)
(k 8 24 0x65454298c31060cc338930cb1bc910876444b8488fa1125582ba4e49da824b48a87d1541f49b92238832c9140c1f4348631661861f5530ba11455859252122449030640e222c3946f0c623c910ba1a43697211e604490a985d4e4528591121a47913901dcb95f49125a2ac8c9291395042e90a052b025254146c40c29e8a9331562144b8cb5dc2c93a07a0915c4818931122144f22a46c5593725a4a45104b8692066584917206c6b4890f20dabe88501629412852aba51cc885d08f27a9c845252b0846c4788705732c83896912a984b8534bc2258910624c8989b907136a08488da05a112c494d282728438932260444493a07d062a097129a11e5289d122778528299225983c8a682d14a4ec4992261823c5d252504574a087927a524979390de604310932e48503baa64bc659392aa175150491564ec5c99526e0ba22c850ce32c528c340d21))
(br 91
(k 8 37 0x348219964fd3328e56ca49932522244388f06114cc096326e0561855306122c0821f4af9530aa64c96a82359891562c2318348ef52c10e1a5412b24a45594b06454d7d0be8c2898564a49028a93a09b0eea997211e4981f45c86b1161bca08409125f42e8410cc3a88f25c082a08b91fc282a592712e564349572266449c8614bc24c2042093a3c84549d14125c378a09de0d2478779561fc25d2f2721d57109325e5984843e8450d63bc478770d21949330c2885744b9021f48a96f26e2e4369470b91342044b92612e3f93b2c40b424e4e88a4bc6187f1726442885c92e1e499)
(br 78
(k 6 22 0x693bc21c5727e10697834862504299635dc219131163941885b10a094948832064489f9361123f88fa460562289094a53c4888f)
(br 101
(k 4 7 0x810de23c389411361864891f)
(br 77
(k 5 23 0x25a2a8410d623c3780d12239425e819622243e8670ab1dc9711313c188a78c61e4228408d224c5288b)
(br 60
(k 6 20 0x4ca9a8da425f492890a6e6541753d2264ac584410ea1c42e49e91527225e908715c48f92e1144487d14a14a83869)
(br 97
(k 7 23 0x214499031221fc978a595b29a9696641cbd93925cb7819c41d2d23c2f88709e65ca396f1061fcab12f4ac2457512120e0c42186d2de8f96309939440c23216cb313911953d1f20607120447a0e174970811a43e93b2c419ca527e2be0fe559270c2204a580f5292642d8489061224982948b1542e52d08b5d4b78494ab3941fcb310e14a4ecb104891e29443aa61b4ef0b320e1222e549107504918839565f49f8a50d24ed1b)
(k 8 23 0x630819334b4225750ce56c8d88f15b44ca48c8972409621742587753c46da705f19c2c48f096a9e4846f05d32a3685cafa0c23a9392cc0be174b310654c478771121f48b10320e23c2993d2665cc5dc4b47c1fc46d2f0492c42f92211e4a447cab25e4c92e1143481665c87d0c2224971321dc2153d0b922c4b55708a2c23485b48510e27a348772ea2b62cc9e927272969495049984393d2441dc45a760971224e4932c41f5471711574f496989242264a492f47cef0288712ac1a43d12240ca5))))))))
(br 138
(br 144
(br 78
(k 7 25 0x11f16e5b8cb142469c50c249c4589f3726853d1716b45c4ad20e1541a427d73296a483092249452caab52156948229724bc104b8ad2065a6eaa90330a5b4a597123e4ecb992f5f41969e9891ae40c419332c627aa58b8a3e41c928551725f595)
(k 8 26 0x2ac25c5751f1a45b9070ae5594f0c726c468aaa5e19c2ad032244d4810af12248c4183790a1cc4694910235855ae216e50858ca130c12e4882f9425984b89b0cd284a4a5215e19a5b93e17130e3a9372ba624309490d60d2ba8af075234ad17217227c15ebe99313e4949788712e6388b1861cc2e48f0892dc658771022e630cce88129617d2bd530c34ecc492f12540cb68928aa27c659492cc2dc750638ea2925b9420852bc21c911661cc214970ee15e4585796e23cab03b88b10223cb8a6a2acad0638ab166338c305325c25d2f12f11e5b99a4985a49ba8e68cc99030b5a6ab18b326622caf96d15b5dc2cd252462c6aa8aa98649c978a39634e40aaba96327215eb8a9e16630c6382b9ae25cc78b752c2ba9ba5213e0ea348c3172115491fc2bc9e97511e52ca78adaa624aaa847ae217444949252112b685c8af2142cc751352b479))
(br 184
(k 8 28 0x2aaea4bcb188b0d627c5f4a496e4d95f2e627c359232565548f88319623c9d0b20ea2929592324a22c3f89f32a5f49795d2845659917d1e42b22752524647c9595d2664d4148410ea554348190856044891a2b2234b48413321643c9530cb29227c9d2bc1d4558934e42ac5988f06d31c5f4ae9422047101fcc35249189d26a4f49790746c2bc4e4a12da5245247513a94824c639661365588f0fe47c2c8668911dc418639071161e4368e22342cca113e0e25789d2646543f85788314230c958772446582a96e1e43346b0e22881a41dcb4a922144695d27a408792465549c95a15622c4f9632ae4ec578b733248ca792b19654c1b5550b688a9c89c94b4a425cb312946cb1)
(k 8 28 0x23e5745549394f2766659118eac937058a7a2a6a48a99592cca789f1492665c8aaaf21165b89ba56266524959370e2654af12b266af84ed3d15631d2360457427ca788911a32c2046a48d57424c8508b1c58124652c579912f2948a4a4a0ae91f2458b3364f49591b28e48c2496318e4dccc9294d44d479016f7053d2364095d38a684389ad2be53ca98af2c6615812aa6542c59124a08b2c5b15a4b12e648ca59b52d26649599d31a4949e9552da54cc08c288a048b025c8890ca24c5b8ad1b42ac730af1e4e0836b421849493718e9c81029d9356449497516e5e4b4afa09f1b46689c91a1a4d68910b30d4b68ad02a1542e8752ea274b4881075524928b132a4f4a1)))
(br 143
(br 114
(k 7 25 0x8317320cb118e2341f4a50f21943b9211de21c31c9f0574715c49090a618618d609f14a5c85322c27ca108f24431c909822424e8529964dc448448448830deb78570b14dc24cc70ee32c4847d0893041a49f09990a3f89909325c31ca10c11941c442842a42284214972e44f4910899122845c87a1334f49d1390b94d5032bc2bc60852a7a4b519)
(br 146
(k 7 20 0x908ee13a1fc651773041dc4f9422e66395618b2ad3d12f3124788d1564883b9825f43c88b2764fca395b2ae21c638a130c35c4ea9e13a4b8b18c12fa4b4bc820ab22043bd371214e44b85593a2ba948529422344c912182658508ae8b8a72624ac93b0d6b98559225245c5690ab12e4a53d25a1829b858d4708956c9794929e9089092d274af1210578e22ac4f5215c431cc314f24658c2bc770d652ca489d4a42648109f24453c6109d194b9)
(br 154
(k 8 23 0x931de062588cd0c240c4888d2c43693d1221bc3289919a184529721dc918ad0c111e2423b84597231c524ad13219448891a7a6182c48f27a408418b790312e6187d0e2252588911323a89e8c74dc2042bc9310e1d4609ae02295e5c88d19a4844084998e1625686512215724cc3132252d885698223c9f0550b115a3349e8993224e559171294328668c235c244b90b126e1944c8a51223e8a693d32230c4fa4213ea486192313e2c5292ac27c499963222b26089727653ca3830a722f2328b48972043353d169272614979993224fd211215f489)
(k 7 20 0x229120ab334b895a634bc9811321814849d0814a43882ac5d2842848d08f32c2b4489860fe949790e21bc5089491a5788902bc770eabb84593d3bcab09325c5dc1a5211222b4d7097142164668751ae40c48489122978284af0ca4f86b86b9265c8909692b24f4a494b34a2e46b93a04fade9e94b2324e4c588b17240cb112913a30c819961214f5372940fa558910d2968c1))))
(br 148
(br 89
(k 7 26 0x1824d425d3526e215732966dcafa9e4e4081235716443058f08d2bc558a7939584564cb0c35b43343348529455d2f0205353346586d2da584694a55242954103692e589260529165f4a589716e0b4108410ea334588c10c249b020e24c8669421621552d)
(br 73
(k 8 32 0x578830af4849b90710e25c0c4ef0892ac288812143b94d08f4d4494c1060a4a5b85788b1732e25dcef2b220426c839821dc55d2f0b96048d08d35c53c5798610a4c8214af08a36809097242b0a638ab1ae2dc2dcc1274172389211824f826a4585791a4bca9a423289c9351d41f54113532c0b922c3387725e5f44f9de1e461883057ae2524b088b4ac25d0711e15e4e89b02b35c6587529406b22d3507d13623caf18227c5589d1965882565c92e0ef2e43297d29a584469212bc2563e9821724e87793e2c430457ab216e3042e4af1629e857895a9e5046089f31c2e43e8754b46043082bd4f3049ea321252ee4d93d2ac3bc5788b2944949e9967284e46191b3a2224309ad26e2ad352821492dc1286d116114619372561d4c110a294c099a24a5243a8810da614a1)
(k 8 30 0x1f49288d1593042dd950852e4a683e9ca2b254ccb0429425782fa4f4ca96e2ac3792f0fe23c6389f10a728a12925b54113d49c2ac5794a32a968b087d1164e49a9de58cae93318e20cbe9213943bd8513e28427d2520e53c958d714a23465810672aba5f4242a99932725f4bb9336044f96d14213e25ea988d294388d09394942b24fa6a578d893519a5b4909811964b4b70508412da6b46086d2bd4122461823c2724594a0c60c64d91a30caf0621cc30817caf1b411a4d9821832a626c711124f84d96e26a4b4308fa16e408268ea26a1d4249192961843989b0af154cb04d15e55818942274b1)))
(br 190
(k 0 0 0x0)
(br 153
(br 88
(k 7 22 0x3f96e224b79071822443943181f5350ba5c82ea7a578730b72741de5789346c0ba1ca4595e9b825cb90af4d43189d14a4d8729561731229a897156408b09396042dc4888f302284b309e96f296b09533022aca09391669d859822d3b2364dcef1d422641cad89d2bd031592be63cbf8619ca4fc1728195e2b2c09234b416e3a8af25a8c85288f08f4d422c7505624ccb)
(br 87
(k 6 15 0x9c95622c3b87d12e23c890ab5044e43bc890fe40d2108b1c41e82752108b1c44890a057484cb0893045085d)
(k 8 30 0x1ca3bc4481dc4089d9ca5b8b90ca4645689d91615c732ee57c2aa5b94920644c8ca5e214418408399590ea464ba8aa1948195f0c622c72956156528136469412dd2311b044d551365c84ba36238851911bc9b89a92f30a15ca08754e45d49d256464898772e64b84535e13c3285b26e26c8d94b1822143788d8fe398508ad0ca13aba82f29613c4d9391821fc8186f10a838349372a60e622c3a93925cab0730fe0de5983ab222744d94a2ea12e559121911411fc7526a2e4bb8a9a5e1164285994a166378459566b84589107515620435a6e9180663996e6443594b08e48c8c89b0ae19caf88311244c378a53949308b16e27672a7e0450ca0ee3bc234e52924b4b68b92b21ca2292f2749a96e15c4bcab0cd644284c30cd2cc2e821a7213a528334379262b49b9612b21dc968a11162ac7290721426c559122444b91e08f09eb164ecb69ca5b86f2b215c504891224d45288512e46c279771862cccb)))
(br 78
(br 158
(br 87
(k 5 18 0xb898112e32cd296932660c214591de1b44f8208c65644bcb1077ae232ca0a364b49f891)
(k 8 31 0x15cef1d41d4c711a4bcc289f1954944b5590ab25c56424cab2145d44f98311a488299ca08531cc98aaac25644b89f1221ccb91931065284f96232c1fc3a88b2b25b45c89f2aa0a69ca494459611a42c4b92da5641cd2d24c0731a4e524a234b68651724bca48c21969f96e25e7285f0ee27cc589118231c53cc498d122308d732a2142b95f05b9264ec428575cc558ad4844852534a524ac8a0829916ab895b0a06d564c2a5a2de9f8a09851ca4fc65a960ab25ca58cb1622da5b82852129255ca592b534aa86504847525a5b8912362c46097932a52d815d4156a08cb2955301fcb717251c2b91b1de31c554d714ab9a4e03949bb02082b6a825b8c127e694ca8ad2be5845c87791661441857053c3bc530ca4dd6f11654cb71824fc568912c2ba91b25a16e9288508526e4b4a586131c5289d92d2b25045093f10627cab12d4ad23))
(k 2 1 0x2dc75))
(k 8 26 0x2ae272579030af2969b8ad18606a30d3d2361cc3bcab07d0452bc9f11e2d24589d8971d5351421414d52d14127aa98832e2534a09130b91c4479030aa574af1260b9174b732a1262dd3519528425c41cab14240c7502b91e2bc4998615e469ca0728da2bca088d584c09690ea4b409b2dd350752ac4dcaf2461564f9531ca46d4713d534ac9555d40570c653c498c34f423c2b16f41c8995e52c939031721cc4d89f09f25ca50574b794a9e92716e5544086d08f2441292d0ea52c308730aa3048199626a4fc608aca5a4ec4f8cb172114b312d18211519)))))))))
(br 119
(br 97
(k 8 33 0x1cc8158409dac2334468b313e26c3f94949d3d23c9585b14255cc11262944d449c4596213b4d4cd0b094e24c750810ea5082187914252847a5a4ad33075194be852cc130e1acc292b24a22c58a520ad22d1f0932145c8c509b13b10d2525b91627c4c8a194e0ce1a4b90a71e44a51f139093a56ab89f1fc2447305c84b11a50ca72ae4ac5b92923e2c44d10a1720e6458852724a48989b24ce52a60e515cab08309a95928249c8c95b2c416d790fe8693d10a2e66295730e57c1192c53327a458ac91347c11f4e499a1a49c9e8a52c45695725a9d8850d65e44ed1331a1620f8b998a61caf87f29eb78a188b5f44346512728e23c9e8a718a2b8ac816d5b49c50d3913e5dca796f4a421a458b12fc55d2b0b107d314528772de14a2989908523cbc89da7a41c435132525584349c9062ac5f83d28e266ad8e1a5653c948cd12949d531291434846086b24e23ca98a13364ec418ab1ccaf)
(br 89
(k 8 30 0x2bccd14a57cb58932e2484f715324e14266a522ac3765292756c49cc112562c2bc9b0f72441bc9287f66c9b9350cd4bc614529552e4654528b93143dc9aac614f4f4d711b1ee2b24bc244529592820e4269951792bc26d3d24c9499a52c334a105714e15a5089b0ea938ac98a4b429cc14cc3365053d26e2ac284c118a0cd3b0969ee2f25793b18a4bc6089b44c14e2344d92713258c5088546ca989e9272ea574b89692422aca690d1135048c96d15e56466845182179525353dc32893a4ac482bd5313d49c2bd3524a4dc8984b8962f2508ab121226a19390c530a9488dac61acb6896ab22944d8579ae52429d3b07b95e1ee4d44790f25e4993727262ca584b27626ca499a1ee3faee29e09b2364992721e1cca98671ee284564b6a52668c548c4a47b8c527c44cb1)
(br 95
(k 5 27 0x17f27a2743087521e3949b3061fc9c8630d652c9593312e22c419271623147b9472865dcb6959)
(br 83
(k 6 26 0x11b2764f45ca6a2749e95e49cc1969162574aa95925e55ca59634944087513e1dc529363945b8f728e47c62943)
(br 79
(k 6 31 0x2a69c91924a4b48392f2ae51c5c87312e23e174ab0ca504838ad2c24642252118a1392c655aa61224e97b1354ac2452d09723e5c8508531ccaf08535d130b12ee50d3d18253c3dccd13652c3dd2325249c3f90f)
(k 8 32 0x5f5711425d47295e5243dd3524a46496857b8a2baa0844b2241ca18929820e52bc7313d26c4f4d72524bc4b87b85089331255c979410498a11067b92eaa8891621829a84e8ca47c274c528e64c928e5122214b782446092b24a50c9a89aa8255855a1a2a65c89692147c3dc8d14118a45886a6607b80b4e4ab11a1b4ad9332325884ace525a4ccba92518a25c9d18912e54c4188b13a4947313508d1ca2744c9194cc9695324a2ac4293657a262ea12d25c929472924d49d8571ca2144d8912ee4f49492f1625594f286a587f21e0af24a9e9410fa20c508aa9ee1d49a8ad09d2e4c186b98250c13cc09432c42c5630d726a1d49487f0de9989e98a39456c9746c5045349a9ee5249095e51c2b9432525b43a89d0f744cac8970fe5593311a2b44d8c525e2c4a790f17252ca502b6898532c49e88b11243c9d8990961fcaf25293822cab48c1554e42244696f4cc8f8a113335d13122304495292461fccd))))))
(br 123
(br 101
(br 137
(k 8 23 0x11e4d42a80b03e57c26a2d8334341dc6f13a11e3695e24c5b85292e1852e24e84e8611265dc5893f434a088f5542dc4b88f31425a114c5162234be90d26a5bc478652042dc4b91f26a1bc6284785549d2dc8b1223a88c88f12e4281d49727e2846286511e2c4528452cc1d4434b08571029a8652326087313a52857b566bc9a96f31209e4b97f12657c1297711e284488631622cc4d43a9192a6484c108947cab0578a6a423492d2725844e88b0cda7251c3a97f23e4ecc397311e204af93f08f15e55860a9624c45aa612b2acc51351dc29a5788f2f26a45290d0de1f48c9591221ac3087510222c9a893234e5)
(br 89
(k 6 23 0x3c8a5182284b68a710a244358832bc2be142578a514ea786508e20c870a51d4244509020ae478b5a662721f84ba7e1225894b16e24c5590f)
(br 73
(k 1 0 0xe5)
(br 64
(k 3 2 0x29d2b2dc87)
(br 96
(k 5 11 0x892a615ce50ee0ee4b8610772c43a853a2a0ee4e8ab)
(br 54
(k 6 23 0xdc6320c5514cac9412c24f48c89aa9e224358650ee0354ec6f083114af0af1f41a43b93523c2747508b21423cc508695e1bcbf11b21a52c4b93b29c24ea18832664ec3087516e314328318b710e4e88f29646ce5)
(k 8 28 0x4895f2965cc9988517e2843949095d23622c9a93b3064cc4288709d2ac1a4c504610ca50de25c5b8398a50b21f43883992e10c358c507321c4186514e0ca488399534344eca98b112446c4287d17e0ec8c8891272948f08921ab686151b27a5048ca520ae5c494a6611e5b8224428e62fca78a78ae57c87849d150cc4b8948860b9a76a992912e22c83055a766289d88312e3789d8ab21c7708b2665c4289391226b4bb91916226649cb995b23218d5329e47c94ab224e9a8328712d20c44b885112282509890a25c49689105295690899ab24d48c89d90e23c9484b8ae47c54c94a9e728588a988311e1941c84598a52426901266224258b74ec18c9d0ae4a5830b118a1ac9d88912e419351ca4642f9af2b24a4938650e216c5f84d2b643c4b86b0fa39843d1b29c4882948b22a29c4b9192528681a4632741bcaf90e4cc0bf4348b0b612c488830ae51c3588910a25c4350caf)))))))
(br 147
(k 4 9 0xa69593314250c428912364b8af)
(br 82
(k 5 16 0x8a42a8646c712724d448875334b317227c8f9211622744b883)
(br 141
(k 6 25 0x12611e0be504bf12953c2b8670c62644586f3344b89d14f29d5328251c478b927a4bc508aa8ae2244e8912424cc358a726a314af0454b43e8b10d21cc4193b)
(br 72
(k 3 4 0x499662e437883)
(br 95
(k 5 16 0x6388f24c931322e4ab1820934ac398ee11634856a861565799a47cb09211624b4a7883)
(br 83
(k 2 2 0x18e598b9)
(br 172
(k 6 18 0xb30de2b45b9022cc388c12026149991f0c14d45c85598a8980ab23cb71129199a04096e4046092651c9d97353c15e49a8613544c3053b2325d4ad8c50ea394b1)
(k 8 29 0xaa4b8309561263594b3022743a8730ca27c55c4f89d132285af2765fc33829b2e5589a96e32e47d4b0ab11c24cc109f2b411c6f0734fca785f31c1cc9f89f10e5989c8b71662b418e4995e2acb9047cb78ad10a9d9262ac2acaf172478224af3151313913531c8688915e1143292f2524f444d332325248f88c9132148a99a12308947d132b64bca793b2e6525430c70c50cd24c57a9e04996e51d4f2e68985b8d6093116274728c514255caf1660ec58cb90ae25cb38471625dcab08996e50c468b131e53d3b05ba263784994f4bc5543e889a6a3149f0b30ab44d230c747d2b0ee15e24c8f80bca98a10612dc5694b2fe17c8f8ab93e234584b91668989d91e454c70b359c97863827d571425fc5ba262e45fc8f9261fd2b0b350c2ad3311f25c83)))))))))
(br 114
(k 7 32 0x12d26ab09251472e41225ca3e1cc3288528241c9ba0618a47c38af20912e4398975bc40d3b28648c32cc113a28422ca511f4cc8788f047c9d1414dc4dcc509681863ad655cb1821d4749c418730b626c4dd3312543c3f93b1264845895e092919282584c318a8197e4ac4951b0c326623c5f92b2c656cab16e4a42ad3d)
(br 107
(br 102
(br 149
(k 6 31 0xb302b8932bd152f63025054b10a34245483a6653c578792ea5a4a692f2824983f8c2304c095314a554ad8751151cc2790f10abb85995331c2324a49789f24c42b6a1162cc60a7a25e9d94711515e8f91b11229293913)
(k 8 25 0x12f0ea1148a89b2820af12243c3996666c2cd7711b0d624c4791a0932821bc2d99b2364ecb314e4fc2ccaf22c22c894cc1d5530a52141d49b14e2944388b0d623c53caf17e8d8b70a52ac4988da1a15e4485598e80822ca71a45244695304524c770ab51c16f24c24caf11215e9da6654c9f94718e49493a261564f813522cd0971126a48ba98e5549f9594544d91b137404938166aaa02a085295529a4d53313718914f1829aa9241c898a4a862e29f889149634ac95d29a4cc428a524e202a091a2e29283050154c4cd1940c149284b889aa3629446d210f25988d95610e24cc10931d4a994133a63c65450a024944f8894a41ac4d48c8ad22ca689f18e15a898750b6434948ab202206a9849a7624a328ac90a21a404a51334bd1f))
(br 99
(br 129
(k 7 19 0x4549c9492426a5154d44549d26e18610653a3e26e47c6b0831265f8568ca08d454bc89d2ee49ca99410e657890850a3e4288a937554554136538bf0d69a9374045549a849a2a5c89a8990c14049394115e26e9d8578bf26c30c7515a258a79152024dd1b1412da5348c92125a4e49d94f2ee30cb306b11f30427d2116646c2049b23250525)
(k 8 25 0x2e640443ac650d1b0e654c29cb3054c6965485043c9b18ca987353c26c21426c750b34545252946c3e89f042a364549495622a3982cd2720d81059a7a4a455a5a08d29c4186b3064bc20c7d2c654c4f95b2de9d8558753026148692744c44c45494b020b49788a8d251c3e89f135404539260a1a2a10242956494568bf14e53d1f08f9564b44b4935b42ac49ab2021515284328992ccb909d92f11e4fca70812fab6942654ac93b19c3994b2926088b4544546b13b2e429c7d2c6286a38a38931fc1543ea560c21d4284ad132286454a70f22ad1f060a2a328ca89ea761942989b2524645252b4942845549313929c5583693e2643e86523ec089da5a54c11552d4f08e14225e5390661c5598f0a72769fa360a150c2858118226a8f86540424c8f93b13e2ac3e8991424b4b09412144045592544cc3))
(br 96
(br 89
(k 6 18 0x979150de0ea9b86125218665422c4194e4bca10a7434ac88a9021141d54110327c4d95315526a4949e8af2b221e2049092f13e40c57a2a2065092613508ab028691b07127ca98752340c8a74044dc455592b456465)
(k 8 30 0x11b13532c4192d23e40417446d1526a47ca9a060ad26c8f86711429c8f11a08a8c68193525223ca1032c40a661bc7324c8784d8771fc54c479010ba2c88783ea0692832c9b24a47c49a0643c3b8370ce5342d9020de4192f0fe54c4688f2562849d08f44c5f8498772bc2b42509d19430c4d96e19629c2686123643c236a3933186684a986540c948d48774043f89093a368928730cb4549d81b92626c40cc32264f49492b093252578a18fe4f813c6308130c2048726614e3792f23e44c30c8311e4ac32c770a743c3f8bf16e3a81363494e4ac3f85cca124c454c09592025844da0611a14e3493a24aa095312930c23cbf11f22a1749f08a90311e504a99290f21049295e3283291b26a2bc9287d03524c2748d2a61fc6192223e40c8787f25212c498ea24a8986196e2b48b))
(br 97
(k 0 0 0x0)
(br 78
(k 8 25 0x13e29649816c832bc4784f95a104404ab103184ad8405030ab15a5349d93347c8a93d25223c8b08f97524a51cab43417750c22d332264ecb792f2ac1dcaf21e49d2b0af22a2144388f11a1d4929422924cc9da3611620e22d0326c28622c9489991b1ccab08547c9385712f24c4f9251061fc8784da0623481020d152bc1d4ad2364f4948812563684ecab0ab20427d0329c2e22a624c52c9f484b0a061165091b27a4a49597204a1332ac9f94b44c4d89f22a1fc879272dc2796e2669388314e23c8f90f30a2669088095e2441a51514226651c9488309647c8790210649c89a4a50c2ac564830b652c5b8a710244c9f11f40c1f43490a24254c5594314e4ac9994b2061543390f082244a52360770494cc8183326e22a3695e52c8d88306e26c478a70ce22a878a10ea1844588115c4384050f102164368572a6244509772aa2145289f24ccb)
(k 8 31 0x234d69421fd1510a584568a51321acb30d21144492114311b2cc4c92111e0c438885504454468692de23c9b08d2824994723e2b21162fa5a54320e5ec24d6b1965bc598452e246c4daee51c9389c91f1894dca69252326348d179266a0844ac28182928d94f29d2f13327a4949489992922d530b323611253a1a22a2e41e93709e2149c9470ca22446c484b940c1bc9b11e1268695323e9d89096e0625212245ac24922504b089b40c9f093046a924f4cd85125e5a49488d94249c569771962251528247d2b13521a20c5c9250894cd131291663b89a891091484a99192b224ca49712c20ee94894a364343186b09f1c44a44fa8255850489336284c48a0a264bc469430c64dc1ad1b0a72cc3f825e9394a8684493621a3686593e24c4ec9091b0d6524d289b30a818a69351565a4032ccab2484535812da26555081859292c090d2424d4235a91032243b88f08f5644346525e27cb68ab45501))))))
(br 129
(br 99
(br 128
(k 8 36 0x26c2b4c30de2644995929a3049b8a71fca490728644c978c126e61caf91f04a0d44186f1261361ac4186f0be1fc5392f28418656a960fa29dbd132565350d495a2258509b15a2284d99a08a4f8a597e2bc06926c6194e13a57835ab627d5509324e3356b0ad95a0ae30c898af0ba4d8c12d6604ac8992cc15a9a95919a2bc6509b19a26a44cad0865742283e9325644b88913a2bcab0979271d51b1552820155555d0fa5648990a06925e47cae8bf30254cb489d29250d4f0c35644d4af26e20d15)
(k 7 21 0x29c8c99a2e423e2f246d4f1021aca7156464c327619a4ec89214ab24cc09712b22644695b1862e46085f44c4d5070ab1725f82ac568a747c9d8a99410fe579060c14944091b2825d49d93a1cc274ab91926c5989298706923e9a95328e52444943090a6a4bc5599a2e44856d30248c2ad3714f4e44e829c9b0a753cbf90f14f48c524ad18922450d2f0b4a6a25eb8a0e15e9b88792f29e59a762d253cbe92f46d151431431d527))
(br 92
(k 0 0 0x0)
(br 155
(k 5 15 0x8ca6690a8e4fc4856f08d56ca48ada5a47c225350ea02ba9e5794d2721cc4e8752665892521e2728a8bf)
(br 97
(k 8 24 0x242a792d2724643c9130978af4d4a0a022e632cad9592464e42ad2f4542352509fa2a4bcb687d13244c358b124aa9824d1527c2368097e22a5392f524368ada4249ca692d0ab4d420e9aac24e4899190d618491101156528598fe1564286089da36458578589561fd331150af4046504ec9395b29c454ba97e4fc83a36242454ab09327c2344505fa2a3285591b2944fc7f10a23692841cab2b62b25f92729e9a8839024648999a1812023044f86b20e0bf1fcaf2ac1f85322625c6594f2b68f8214ab162244c5)
(k 7 26 0x27c7d44c3a86110e3045088d11f2c43789b22a46c3985891f2251f1f4be92d052464aa961122504ab06295549c9f935404ad8504ab4cc314808da09f3148f90126a26d4f0c51414051b11b2661b88d9162364849a9690571cd150c523e1dc8093322a3795e0d659826c398912ac598b120421c5791b0af26c5283e93e4949991523e2aca70939330ea4056118287846d4f2fa47c4f961171504969352662acbf)))))
(k 7 25 0x14f282aa84da6a114b692f0d64fc9c92d07525a5245786b4f42bca4ab219446c8530cb594b08099a55861855a369d88d8fe106334890919365d49d13514d19a54c4e9632962e52347c3048d8c59392a6554ac85a45c9428d92f1122745a4acafa1444f4c14ec30d2913b1c4b689aa024dc5b5212968a86688a8cd186c09950fa2e4b096f2824a480a5627e55c579811214dc5695925e4ac296b98c34d513)))))))
(br 91
(br 117
(br 88
(br 101
(k 8 25 0x27c17c11c9e93e0bc27d152745744f1151bc53c22a95a521e81bd2b1844ac37a6e056254869412ba0f43096926e13c37aaa09e1bcb88930fa17c1683b2d52911a1844d9552264acb29333620ac8c82d0da24c8a96f29e51c9e85f4e44dc21c358a11361ecca88b13e8693d2d24544dc9d2bc12a5289d2a4256a993d26e19cb090d2322942089aa7226e9483aa2a13d104b51524cc730ea8c8b24584faea16c5088d0c22324a83a966116c395b25a1f44996f102272548f715e15e27d13094916b084fa1a13e5549b1711422343087d2748f)
(br 80
(k 7 16 0xaa19c4a8921cc4a46d15a21a83836a7a51d2b12e0aa8a8c320e1f45386d20444c9f34c434af13912b4f44c86112e4b4a39ca23c41c4f4b32765944a855569454969292262bc9d08a8a519c308e521a4b49c8a693a5c84f8e5226274478ef136224b5)
(br 105
(k 7 22 0x15a26e9c89e90215a8ca562d4c19792de5948a873116464b993d0de1fc9f8d61724a4af04994e4e4ab89715e4fd47022c730fe4cca713a4bc579ca26a4f4394af1472964cca090d4b43a91913d4e40fe9991626a1d45c8a72ca4b42bd2b4a424d1541c2048693e11615e4a89f28e2e51303988b16c3f8b92524e4b3)
(k 8 31 0xe5394c52324f43787b22a18a26e4aa5a2342087d1120b6528a713644c598478af4ec394930af1ca168578c525a9583e8c519c29c2552907e21c184990c31fc1688911a2944d8ea18618a499022762bc9682a9362cc0c89e91e2243084481e9ca348411354343e8348498fa9581f4958954b5270955542cc4a8ea608968931362344487f2da4545a87d132294182728d24e47301ca62a762648b14e26c3f857a5a1744988d0da1cca397218a2bc599192265c4aa8c088f4e4958410c529451d0d22a1865c82cc6286d4ac5a88924c23c4a8d21723992e1ca5483a9712c25649493d2aa19c4d88f1664e84e84d9ca1644787f16f1023a8b31122545793e1de16cad))))
(br 148
(br 64
(br 114
(k 7 32 0x29e498c525e1ec4f86530424c6d0e61ac4647712a1e42a86911a11a458f70c11fc26cc713224e4e81b49987f13a49897132868d310d0c23bcd70c114f302498d3093274574d74f418226c4e891986498ef12e4fc6ba4a18135cb98490f23144386f18613c1b4c11a622c3995d0fe0f47b85512e958778821329b80d2184908930f64ac998be4e95f04ea7e3e87909d25c4786f13e30c4585532c0564e8971a62e44c92f1861fca5)
(k 8 25 0x53c53c671731dc19ccb0671bc30d3f06f55c1d55b0cb54c2e661a0e186334ef030ca719c7f12526c13a1f4670493145c8b08a11e41e44b8b20b305e618c71841f4c10c32941fc3d88d1410951d4b98770b330c3d88d24c14124c438591124d44a9327783f94a25ccd0ef0891dc3d0590c155c3787f20e0f417c4b8595245089b1a41e44e8cd08d294ca8c532d2b0c30c14d419c95282968498933056329a23c5987f1ee1ac41cc70c113424d150b62543a8890b316545457c8d26a4943690733406aa48ee2741a4669a612a6586693211627432d492942243a8d314e1fc1d4990da494a127c5242744dc1a5491428a84f07a4fc1a4b92ba2341f4c15942840c6b18b32a6a4a4a09386a608ab2429a83c9152542742543a98250420855972b9829cb92da5044a8aa282292929960ea4c84d4551494544f89912a32ccd0cb1424481e4b90da264608ca19a2ac6987b25e16c3b89d294d7))
(br 150
(k 7 17 0x12a4d4611954842e4e5196242628398868a5a6a26ab29ae30c16a9aa8e296628b904d8d2728434b918a5243f87d1662bc448f216a1f45107d13e41c953041e43092e26441cb532a0b49386d21a5049e94907a348b68ea594398b928420e1b4729bd1a49a95917231539)
(br 96
(k 8 28 0x730691d4ef0d722c2756315611649826d2b31c598950d70a11a46388b2ba2ac35c9b0fe28e53834ac62a647834a423d87d1ec9b2a6a588f16522c438790ba21a4483312a4d4629212ba0e4288398509722aca988f24c28e34a7e3b853cb78a99de3493f18e23c5989555c33454c998ab27e58c448c5aae3492112a9789182e43e92b11635c6924cac8412be1b43d87f14e254e512b14e2e43293527e3bc5988f1ca1fc5249530c2245089d17225415852c690f2a480ee348492ca3a86513a3944a8b90bac08b320e4841955d05a8d2564510933349f03b9ca27caf83696648427c7f093254838ab0279371b4a69212be41cb28892846049d23451cad81a54935c8c8e549c13c4f824c9b0ca1b45c8771de4dc4a9ca35c61844a661fcaf)
(br 144
(k 7 18 0x6b9121dc778a7294454c30579ae5049d4549994b25e5044593724c294c797206ba9e498a54d46389b99a0d72bc4e9274f42e49c98a0ef1a43c9ca0a554c2bea09ca6b4655890a51e46184a91a164b68a1266314cb0af0da3dc7289d1614544a8b90cd3bc9f04982d2e66b89b91a15e9a8e513a13ebe87524e5b4a08c567434a35c7505514ac292f18a50549)
(br 114
(k 6 29 0xc494711a17c379965749c8ab13e25c3689916a3486595e15424c7d2c604111e3498e1fc2bc499aea08c314e181274499950ea2d4c52b22e44a879)
(br 80
(k 8 28 0x4a9a60da24cc71251549386992e32c4549d07a034a1a275155943dc698af27c12a698b30d32bca50950da3a8274d319624c268890a21746b81d0d31d4b509c92623c2488d0ea4fc5798614e4549916a4ccbc89722a0f43e939332352c28d2104de82d1950fab89271715b435c5d17217292895aca4f4c88990b32947911509598662497b52144e296d07a3024c88a8ea4f42752509564431d4104e92a5a96518422a494a08c20d213d52c752c649c9995d21a534b69850922be8ab02594cc87912a1541a4b914aa486383e96a1849393922a654c286d0823026552512a5745782089f25e698578f729429c44ac22722a86388f13e2545387d14a2cc9f8af30c264b90750c727c618af32c31)
(k 7 24 0xab9a631c2d54913559454c5106996a658278ba0f49c8c32da2922925281d4411492949385a8c2188090b56d42d452a1a0512d4b887f2922c88d19d1b44ad492e2929730aa2944b88918e51cab8b538a0624c96d24e27c9d0528891444e86d11a25caf12b13a2bce493f24e4e4448448da2d4a498a36231430b2aa084e88a9ae5c84e8310f60ce9a9531864e435cb92da0f479)))))))
(br 138
(k 7 27 0x52419ccd04b90227c369264846b8c716313e1f5490a7115610931447b8892e22542e84dd214ec292b08892421ec978f72ae548990a493d256234930921a43c90d081104288b926e29c308893340992043c8693347507f2bc5aa6a284628cb)
(br 123
(br 86
(k 5 24 0x27a668d304a194448b512a1848995525a1545647511a5b45789d2a64248c9391724842cca5)
(br 154
(k 6 19 0x2966688f59452d4930e48c4b93324c9c8639a618e9d8ac95219a2d44499610d504a50899825789da421362247789316644cab032c891de23c5487f13e528959825245a8af096b092d)
(br 160
(br 64
(k 7 27 0x4ad4f1366586394209d32c970a1154978ef1661423f84e9160d2b193b17534c595090971ca528a70752a63144e9320fe478ab10924e465610cb0da5244c92543417ca6952256608494c10d32849f0b084eaa63e8551a64244950d4b40e53045f2ba22c184972ea29c4782a89b13c3949f0a734c328991523bc9308692619cbe95314a3144ad3b1962accd)
(k 8 29 0x52ca498e23cae90d31cba86d10d55c258ef06151cc98baa9649c4ad5d2ca112228971162642c8af23431c458af32c32c608b319418232c8d27655450899a1a09d284609a115e25c938ab21a9292d27a728368af4e426c7296a0cb166224538820c4ca9210a21caac8a12aa304b690916a5483948688712e5bccb1212a44d8991422cc7783a91e1ca2d44e8656c45587f25e58ca50e52562cc7788f0fe4f43e96308911561147159394898b32aa25c659392423045798a1124341cc992922a45988f1826685483a94259c4e889875304908669de29c598539a611a728b514a5849f))
(k 7 20 0x12f21a4ec309591324f45a8c52ca494a492d0a398a132b88a919a19a929b10996446593d1824848109918a7289095e0c11ca5948d21a4649292d256524691424e4b08a684f4e54cc848b317248c668d32c64949785bc9292f2052b2722c23952115e27ca5))))
(br 98
(k 8 28 0x65825d654641894a4b4309b107a12cc88e52125549d88118e24c5785393a52c4b83509a729490e50e52ac638ce08f3944e8a73042fa4c99a19a2cc4e8aa0ba1e826e2088118e4c8c10552cc538b22324ac6594915e1546095528e4f55d09b0e5264650cb25a524ae89719a0ce2a8da1320d24584098e1b42a8c119a3a831c4789319a4088b0fe25c578394978932049593a1023284e8974245a8fa2ba4f49292d062304558af35a1d4369552124484b881362334a55041b1212338ca9caa095558412613c4b82f9964dc528409125254125a184978af0f25845c9551869085786919a1e539)
(br 153
(br 80
(k 7 25 0x2823984f27223c7784e99635cb286312e1a6408ad15e2a434c528cb141242a68513425c42349ca1a4f44ac839a107a34c18aca295092e2124cc99109d4843a9021e4608af25a728529720aa294c308d2545342bd412ba49cb8897264434b5)
(br 87
(k 5 17 0x208990fe22c379ae1b4908b91353042e9522b49c8729a630c1e84f)
(br 83
(k 8 35 0x2054113622c3f9ad2420f2469ca10249854b162244a8b50ea2acb18ad33651c7786904589d2042d90927211a3093507924c9098b35c23c7b054a82668c3049902608b788d13aaa8465652b23bc9f947272554d68c3182cc84793f15219a2748d0fe66c60a6e1651864e53d093394529720d319a62d4129a5545c9320c124d070c11724d52d0d726a254548930d732ca584091e28277858c812e4668849860694d4c11614b42052106f1ec30555272a48294d724e2e4548a68c11a62949b8b93949693516a0423a8cd35a182618992aa4e50d)
(br 150
(k 5 16 0x56493136224569491322d43953519629669897504cc9211724dc4d561)
(br 63
(k 7 22 0x9aaca1d43489912e2ac3d84c89a902668504a94345646690923c3e8408e512e4e8b09722542ccb098619a9783388f0ea2744087b1722546192f232394c103088d1d460895172c089a88d22611a9b8b925e909260d252889)
(k 8 30 0x1940ee1561bca935c4d8191261ec478204e52ae4eca492b25e1bc732aa49c9d0cb14435d3506b93a23c8b08125c1542199a13a4a84e88b0aa554348972ae2949a95a0ea5a84e83689d204338510ee22c5a8a50de4fcd308f21a1cc5a9861210a532c9d1162b45a8c319a3c8524979214d4aa89d2725c822c4d8cb08125c24ca916a295410cd0ea4bd212245240824e93512a394930f222cab8b511225c434cd17227e699321960d335c4acc330241c930ee4dc9c86f27e424979192922645a8394a90409ca102234478d20d43287d2741d4cd0aa1529a8c304786524c77ac20ca448334992d54118406e5844791a2548689d06baca2fade67c23d8f03e4dc5991330226e6055f0815245a81cab98c3235550b51521783a89613a2c82f8ce49859aae10d4d48911351c5952b13b3bc2346f16f4fcc1))))))
(br 83
(k 8 25 0x2acd31dc1d89f0b61ac4d8d72ae32c4b42d95a2945a8528968c249ca693a2e4304a08409ae32c3a8ad1de2d4559260ea6681fcb930c35c274c14341271ca52d4124a409392aa58434cad19a2d493156664b095d27e394a487f1162d4938a92b21ca658d34d41022a4668c14d4919720532ba4e4669962e43b89d0fe52848d3524a5549c8cd14a234479869e825a2e47f34c9903f813c7283d1fc6189551c4f89d21a6986124e1b4498729523045a94214114b35c8127e1026583793e2825289a99a15a6185291e0a15046b9550b632c9d0a91825544e92d14252cb91cc50424c8115512651cc111a1355cccb0ab58c1264088f19a618a394218652861932ad8698aa839a6a24e9d98135c9684fa4233460849c929025545287f1164b466935152a0890a7230cb3)
(k 7 23 0x548652a4cb0b30ac3d8692ae2bc9786b92115e564abaa6528330c624c6986592e0642047318e0ea508611715d4838cb484398592ca2bc54865a56524728ad05994a6b96d2b2242849573946b89f2ae564938a524a1bc2a47f0b218c9189186311a1bc3f8d215417c7287f13e1a4938a931c1a43f92b0aa1ac4f95714a3986ba5e408205210aa064ab89f15e2943082f9962b4ac9a61a696a822e4494142908812b255c8d1722d4c1))))))))
(br 105
(br 123
(br 132
(k 7 32 0xa787a15421a348d914e4f88d16619c2a88729e57c1eca78a70d6b190f25e4088694251c242a68f221a3f8ab1414e44e53311f2424b94a08113932ca5202668b900e64194a40844a1a1e4189211725242086120224c45050a82aa84f8a716644c5f91f142114c29651726080e6a99611d46d11927218421a50840982a08a489323e234cd254568a991f0792325291310129c4a8b917e4c8534990c996f4acb995f17b53d411962b49c8b931c294b5)
(br 102
(k 6 20 0x1632fc8912a1f49f15a13e4088708153c3053509532c47ca50b54344a486ada296434a704b90259880a2614e9d83589525e1fc5988b14e5588f93223e454b9)
(br 95
(k 4 9 0xac92529a1944186b182294b1961)
(br 137
(k 8 26 0x9f85089d21c265815f4a09b222c5a86529a25c968fe1168f8950693024084e49d69c4b56d18b2822a84594a13a5047d1212e431c8f94f0ea26abe96d16a604b2880ab25341f49512ec483489d172cc87b12d57c254a09350ca2d4284a50a7a824d52b4341425295929a19c51d5f0a627ea083b05e11c285010f64ec2046388b0fe2651f1390de47ccb0811669595629607c3093b14f1ec4fdc119553425c29422c815fc3781f94d53c308c11a45041ed355a426a508662e5610c11425043c8970be1fc4a86d0f626414c4b07d2748c8299124ac5993e0472fe9f9470f6464b189f95a2c22f89f86f0ec32c4587353c1ccbf8b947c32d2b16927cb1)
(k 7 30 0x8114f162458294810408b122a55496906a990d12b50463ccb29248429c5291f20c5947d22c3088930e4bc2f8908b91e42e5332925d4499555341165c93209e5a843ca392b2944f93a2aa3689ea6a30432cab4ec4e42c52b14c2e451ccb0fe48c2f90e1426384d50d254162528a12cc4546b)))))
(br 107
(br 148
(br 149
(k 7 20 0x9509312aa78790cc598e512a1ac448fe1bc4585096a16a5583b95e04a88958469165284ad0afaca302a48d6a2a2ca9994d2724f4a393a1822cc47ca14bc24c3f8ad30c52c53d8132a51c9c8af27c1a45c9321322b44a88aa922bc6585689916a4e51f334102508ad17e32c5982b12a21c6688913a52864d4b29a0ea2be4e97114a15e4a9331a94e4594cd2c20d65a9490a12fa92ac651d41)
(br 153
(k 6 14 0xa10d22cab89012422d654cacac222c5595f1664dd536042a655a8e1824049b9912424354d0af1caa08199195b4a48a6a824346922a234808a132c5bcac96b4e45ad2f15f52c52cc3)
(k 8 24 0xab2d61415749292d0c12d47313f60ca38c081bb2a2e4a087b1842ac4f049aba2d4a09250f66685095e15e58ca094961c3565ccab5bc2deb5a1e48458c8390121a4f490850a9e9c8a384e8560bcc092d14753c4fc4112d2bca489292633e6052113727e9c996a392f17e2b4cb840ae254c2ad5d0c15e44fc771854e4c88b2a3212a2d4a114d59c8a9350a149457492a821cd4dd6102f0a0a4ac08492a65954906d2425248c9411329682923484e88d1025c8762be1585c96613e669731495044fc27961142604cb092a824d44117330cca8624b7935524658a4a3e196499830695941a4c193e1851fc2fd6513e2741f8cb57c24aa093518247c4101911a61b1626a27a729250a4a4257cb796330c598cd10213a4d47b1b426e1e89d125104668c3056484a50498f62fc408b314e46427a5e08222cb78398fe4ca9e13e5345244b12547c559370b0b024b553051594295191ca2ca659395654b)))
(br 154
(k 8 22 0x9e96f13b23e2bcac8a50a590253913060ac26c901061264296399422262492f15d5053701f4568af12a9b8654544c9912e25044dca527a4b46691f4ac1fc32c8b4cc9c86c91f2024f4a395f27e35622d132664ec29c6f03b91a24caf12a09e29ca5044c732de2941794112a51c9993b284458fa075224b511f2822bccd2ac47c9984594e2c6a397927a20c968870a74ecac91304094a1b48a93915a6c8af1825094f0fe0ac9e8452b24ec278a5116334568af0b21ac5386d1664688f9325c841c469824b49587514a4ccaa9591155845a9392824050d)
(br 138
(k 0 0 0x0)
(br 160
(k 8 29 0x1823649792d242309251422945a84cc9e9024fc8c95914a4946c8929820c24c8a125a1fc9d15e13a4087710e5545086713e424928b51824ac3f88912a1ed6f25a48489813ab7a4a58ca693325e2244a92d2421b2bea962786c93d1261fc4484cc9d2344f8952420c8a58a59b21e86c83f94e2ac578b55742761844999d0565246583d4cc5a87f116808185331b20b54cca394a40492a722021fc5399a296156584468aea6e54c5953d3064e454d7915310cd916a2248995506929c9f9011cc554ca9492ca0c48987f2964649792b326604499692ba29c5a83d19a1644cc1e94b19a408c125a4950d)
(k 8 27 0x2ac9904dca552c13c8152c5a8ab29c289592020b5266acaba9e852a562129783f8529424051f126181294a791f25e4ac0c9012741d57d09d95d296278a583251c2952b12647d710751561945299a2926084494b0fe5548990915e24c8f9591b24041ea1a0d927a0c54d302196ac8770a214a8f8af15a24c5a8190563351924a4b425e9d91f48414b394cc9792e24653d2564fcae961182102869490a7554b18525371ca4fc8695527aac91325a2d4929211cc2e44bc202c792f21a54c5f88b3a26443e83499a364288a5172468a98f22425aa9a5846b5591869c861)))))
(br 131
(br 137
(k 6 11 0x398af0775ac5c8a510252c4582e5390a0a12409b219a0ea274a58a525e509561b21fc5ca5a132254aa93925e4d4578ab12f1acc7)
(br 85
(k 6 18 0x13317ce523e15a5a86f25e2e50915e15e4a88f94a15a2e4a596123e48444ada21218b17d4127e1bc4251f28e4088090e4d44e91525215a2024a89094e2649a8c12464accd)
(k 8 25 0x4a4b09495646c8a71266ac5096f15e13947c49aa63ba82334b48a0a92554525154ac2528fab24b44ad7b2c251d631494dc52445840a02b582bccd08b5ec22c9b9494ac7294a25a24ca48a114a47c57880ad63d8565394341b22bc8f9552b2b188b27e4549a98e2742b22c56321a4dc9e92d1635844cd391333949a839496ab29188a8c2186608ac8962849089c99a5c85ecc318e434a496b2822749ab362e65bc8f89333e58c3f87507722c5385353c20458c8f9ca4d4999152921164180f0e517c22c6128e3343584b2423044bca12565054b08d10d132729550e54f4534cd0a08e62a83688b124608b528e254998a08a10a1434a50469ca29c499410fe16c4cc8f916554484ad0d928eb584c9414048114131c18e5854127a4dcc4901040a025697119a3045ec991535f49c91f1412d44a94725a4ccaa90d4ac29c4088b2e509)))
(br 137
(br 128
(k 8 20 0x5885588692a0e64e42c4af2842b48b4d41a46508d304575550a112a5a83a82d53b2ea3993e2661569a8a3a762bc398b5196278408b298f434284ab11655c4cd3b18e0ea6589a9b226a284615041552662bd0d0c231c5597d4e49d0d95645e46511a4ac4a861162ae94d37a5b48495526655c4e9322561162044cd2b4d421ca089d21a4ccab93936422cb117b484aa85895e26a6592e13310d4e49d95d2c665c8fa9a51c30d85242194be9752ca31d81095121204cd)
(k 8 27 0x7d09ba6603b8be95a1a588658588cb4cd3f09d28e2b4af29e1129789f09d15e1d87319126a26e4e55922caf9572f6272a58aca4a4bc4ed9b29e2723d84fae251c659622126092147c26650821a9ca968f88fa5a13a578731fc2744ed1f26447c9a96521a2b49c9611942ca4951f272484a084f0de2bc9788fa1a5542952b2c25589c852a422b49289c8529569a8cd322604acafa1321129a8af1474ec658b513a6381fc2c9624bc608831322048490d2420992c4234ad18e25c558a5135204a78c12428f8274284551dc368c119a5641e8972122944092151c29440965194b908c852a12a08610b09125ec3596529614aa0a6a15a51d591356944fc9787513a9990d0418fe2b52d12547c22c2043fa5631c505471065e44951f21a4b84d47f26e1949294b2f24ec20d1f1cc2b292875232c08266869372c44d45c91a19447ca78af1422aca54e4d9))
(k 8 25 0x2b26c97325a458af29a524b9182284408c594e172528a7ac63169b9011394cc2cd6d2ca32c1b28c8978a68b2b0251c498771969b9614f432d330a543421a58a7216224c1e95e15e8a8728c230480a7614f54c9b9a30a497229d8b14a20c5989ba6616c65a5216f312724808b132227d2917e4e49687d276594b88cb14a1ac99a5609f19612a568b314915a2bc65a2a2d5290cb29c9d8b89321325c8a53340811b260ca9a7613b26457a029b9710a74e43588314958c5352d15328eb5886a6626e658a7a463045f8b09334ad09)))))
(br 119
(br 137
(k 8 25 0x24c5c8c310d3344c8b5024d8722c578d6295332762424b88689c9b2494549621623346c89747c584890529ae4e861982272628618c554c26649854a76a385c8d92a621cbe8b5106304a38c515e2752b17d141584869530ce224588690ee47ca3a961b247c0a5364d72bc47c970d727447cad0d92e425c932ac11658936468e63a8590ce1b43c8971522545a8ad13e2cc4e84d9625948f92d27222c528be8b13143645889b2642e4cd0504813349a85915a20c4e8ab142584ac8b124cf7)
(br 167
(k 5 19 0x3650f25a5996b1362848a8690861dca49531265eca392b15e15eab8f7)
(k 8 31 0x2762545084489b08b35c8d0ce21c35c8495e1ae2d47ba6a09f52c99a462aa5f86b92b2942956d0a913a2344a87d10e26c3b8691124548f8b515eac8425413141023145087913a529330909564689b15e5c821cd93342a408135c84916468bf1b223c2f8871724ec4e96f2ae284a98ab16a314578599364984f5330ea3dc4a8bf18a3348689b2aa1342d8930c23048a91924a4e496a1e06ca82598b50fa21c7b8af14248c9a8bf1362e4669321523046296215e0a685b5ccaa95e5d48ca1a9d96915a589630ea48491861075116398398f221a3280e63aa666684590213356515029a869ca589872c6424968a12fa5bca987919aa582d4578a52aa424a3ac254cbeaae2a69588689f15e6082c49c9213943c9720832bcc50c129cc309d1b24dc5094124251c35c43cc118a3dc1e4618ad242669474cc7282c5592bc22cab256948c585f2562e4908b110e26c8f8af14229497)))
(br 123
(br 101
(br 137
(k 8 23 0x1652a4a540453d195049095925a49432a49c49d5f1422bcb4ac29a8959662c24fd9912b1642bc8d14127e5645791f25a614b29192962764ad4d54c54c6d14f25425d8b12b0cd4d4578a93322c2c595321249490aaa14d4ac9a9612e2564aa94b12a11a3a89aad22d24784ad0112ca9880a4e27e9283aa5a47d0d14126a07a4043494b294368a099a2a6b284598a184234a102c8de1541f83a9b22cc629620a52a4959561524ac668af2543149a88cb16584a78ce9c83692514118a9592103691a33462a7247c5798e13a266534529022ac478c506e1424a84099a2c258837b260be318668d910c5a8a99612a46ad4f14f31c1bd2b08d2bc11e5795f31619ca597d19a10c6388716547)
(br 157
(k 8 20 0xfa2742bca10af26c8d09b25426cc514f18c4cd3513324c5a89591f24e4cca590d26a668114754245f4b7a1e30a202a085752b4f49a89ca4a2029984054d18a4cc5a941484a58224a951c5084592a15654c1d52b23e728398419024385350106b394334810652a450a1a2960e6558af29e4e8408a143ca50434a55344048f092116c789d08316a4d820caf1b40da5785e256a09352965294f2aa43cc08950aa1a43e86125a49c6c90215e2748709d24cb1)
(k 8 24 0x2a64e44690d27e534a392524e564a51395cc808a9a72574378a7a1295853d2b1095bd8312723c4acab12b31c1d4b321a5644ac84a5a2964352550428449d2b56c27228295a9e26c294832b2405290cd2569a9210731271094f4b995b1534ac668aca3e2bc54cab2944d83308ca1226d0d0508a490284aca232cc84256562c15eac8ab23443480872b5a948b2a6a998a09390b0a7a9394f1274a4439095b41cc4649c94d2825a492886a560e6a785fa6a23223cb314f21c8aa4e5884694126a26c308950cd53c5056d12921a2ad2b10e584908b114227493)))
(br 137
(k 8 39 0x29e224af84991e26a8f8af14215e3690107b27c2044692a13e1a44b09524e184ac93510225c508ab26c27c50a765944095712a3045a8509321421898105e13c61d7f08d5344e95904fafe498a0a9e4d840a5a1fc1f85089a2825fc9d8694ac5fcd90bf92652c6b09da6a8f8499161bc21c2b227ea08932962b28f947165534aa8b50aa0bc831fc4e5af01e0fa47c1f0de0fa1cc4711f1322984f136558bf93f29e47d5309308326c809530de5798e0c124c53cbf89b26a5e49f98f12b2649995f0932bc3d84da1aa084988d27280848d4124a464959352ac5699a1322021a4aa92b2ac9c8c12422bcc5155272314b90950932044789d23254c5483d0b24044f8ad25a4e43a88b2ca314b108099a1cc4d8831522e49083f2c227c588a1294152a08a513a2646295f27e1ecaa8ad11a15a4ad0108127c27d2d172282b083fa420972e4b11210d95049a98213529ea08b113e294504c1284b3)
(k 8 30 0x12f07f4bcb332a314a98b52465544fa564cc2f9675050908d23cb6899ab229c3049f92f56c2651f08153c36527095936364a7a6a0b3424bf0958c524647c848e5534938d92c22849d97218e304548952c222c3193318a404af04990f28e1ac5688311e29c7296d25a2fc4f9232e48f8690fa1162ac7289725e2245689916a31ca7901564a08af4a42fc08712a53c5c9732b2498c524e408204750ce6086084ac932048496d24e9183a89a1822562ac950ba2563c8c510f2a45c84d2da49c6127226a5696617e34840a3e1165644ac811292b25cc5696611a6c8469365b49394f4044fc8f8c11634bc999534ec5799a0e62cc3346928253c939611062e44ac19a4f88f10e20c9c8ad1414643a8b08f2172a789e92b4044c9662569d85ca3e6c86295e166508669364845f94a1593643689511a1d4439230f616c5f8a9142304b1)))
(br 88
(k 0 0 0x0)
(br 95
(k 7 21 0x25216621e4991a30c7284999a2e45a8a91122529681162344e90f58c939094ac584b336454ab21f42192d2123342793f24a26c938c316a4c91f35c35d2102ccd722a314b68b519a55c8792926a49c95a6680847c7f2944b923)
(br 148
(k 8 29 0x1424692b27e27e278831822664d896ac612a478930f609323549196598a71124e49e92d2a62b2264d92da2da334690b349c80a1e47c126a49192d64ac92a5e10f49ce509d081304a689514a574728d91321a44495353c2745387b2022945095924e5a89f059859a4a4544a8e513254caca1e4842f91f03056530e51c568951322252b23e668aca7e2a69384992727c09e58c8b504284b512720c196b29414cc5bc998c14bd4b1491810562545684a893234a687327a4e4594cd26695860933504284a515f564b693f24e4b44f8fe11613a658932be23c8f92b2ac292a083b87d11222c5c93512a9591516d484ac8a0a021fc4994f0da27c6095e6b852c3290711e4ad3316a26c4f8ad127284a989914a404584c712b39452d1f19655c32d3f2da31411e4592b19616c5987f29e29693887364668af12e618bd8cd0c348523)
(br 107
(br 137
(br 108
(k 7 30 0x4cc9a84fd3926a15eb0879294508af4d48c89d2721025282f0be21c8f86b28e2841848088118f62c979595ccbf9671962043092b2a6278ee424ab1391ec594a090615608322c8d1092643d8b90da212408ce08b4d4551331d425e56cb08c115a284bd89d1021d5412a623c731394342a52d050a7e928399661962bd2708f30c04922cb31fc15e4bcbe8ab504a992607f186322499164dc50899156186479270e627e2f94726647d4b)
(k 8 37 0x31655a3e4ec6684325a184b08c11322cc478404ab272484359592f657c2195e49ca085d45a86f0ea1649da8222cac8ad11e2544ecaf83b939155234ab2d61e42c95911649c31ae61414fc9aa765788f12a6050101ccaf0b2a088f2d656456aca13a408c12420c12bd3708b2cc40446935284968224af20c21a4e49ba9a204969591824851f17299823c9986f1332bc4cc670ea1844dc7332c93b061012bc1a457a7e2bac38559424ac4fd2124a23e9697b24ead81614048c95b2d2494af0af484668b910215e5042788121246466925234ab18213a508508c22663a88fa5a13a3d927256b184098621a2747f10116513210d1fd4127226a2a52f276141234af12b116608558af13a4a8c34cc9292603d22c9083fa82184968a116a13c494731824d493a96055033274928b90de558b519a12c958558d654c908430c61b44f87b03349c47c8318224c13c990c21d45854b10230d47))
(br 101
(k 8 26 0x999161a46184fc731060f4929350ca2de1ca9986525657c378cd12623c4f952116449475043c85508f89d9165484ea4e1ca3487909d2bc4d426654c7d4eca487929e8085653328e4f45389311260445aaa0ca2243087924e5543384592629ccd12726a508508aa2a69291a45422c93a7e1dc4d8871064ad412a657c4988f0f61a43789f23e0d95048d22a224668ea24e504950a12d45649e90143c4f42823b85049d2ac4688f4cc3654b04dd534fcaf8af09d43c479162a68f82ac338810f243cd920c266a08ea53c0a6998d929e4948690f49c364a10152c193b50533336152b28a6aa62a68f84cd5348408a999562668794f40411e458b2a1e3344a94e0a61530be5483d0f24948108321e808750ce5bca388695e08653840a3e2aca78460d954c8688705e51c3d9370864f43a8a719349c6314b29e43d2b0a102756516523466902254248652722842187514e4350f2cc4cc9f92730ca5)
(br 85
(k 7 23 0x3347326a4544a89327603c12657a724943595b0afa824c84f58c9e9471331b21842a963424599150ea2052b04b42da56541364b326a999470d6224539152761ec6f0b19330865b446887102564419b22743a94724229c9794a09795e5090947c13a9790931e58cc09612424d4af93b14aa588f18b4fc504b5)
(br 87
(k 0 0 0x0)
(br 77
(k 6 23 0x5093a99a9a599152421442186b0c22b41cd410d21e44c8a516a23ca38cd04590f4cc6689916a5943388f404448a7)
(br 73
(k 6 26 0x566086510248450819152a689f07f07f163584968d935a4ec9790d4cd35026a2d9663348113a20c1999f0b357c158691ca4b4258991fc1f97b4cca789f2a64ed4111e11f22c73)
(k 8 25 0x1acc30a089d5bca9a4e6c86122a07f49cc123e51c44811e4f4aa941292ad83322c4543f8479b2a588f8ce08ebd80fad623e3052b080986454404d91025ec9783fad63b83648b1bc1bd374cc09f2945689d364449470d22548f8f61322562a44e87b3652d07b07f2744a8a51325f4449530c34cc1d94206ca8256c9aa4e07f204c09732324dc06f2842295906e1dd6f0a11fc8a83612c318954cc6192d23e23c5b0c115b4048a83791f18223cd914214a2d883af62a64bd6b20c0771fcb322a47c454d9135186398a116b424bda7e22a061a966c8c10c248493861a0229c8b11225e4e8470de1ec959374ec2666c81146b22c4394f06b1dc509021ec929530861d42747f24e4349c94a29c10252a023348a8611824b50f)))))))
(k 7 27 0x2764b43095d08130d0911666c4d8c50f609b424ab0a14fca7897a762de919792b62c644d2d0e52bd410e546430c8d099434909390ae92d4ad3d04ac932651f0a7a26a582853f2d25749596f25a5244693d27652c5c8cd2b29a815930d3b4d515)))))))))
(br 117
(br 88
(br 119
(k 8 28 0x12b5744a53330e2b4aa96912950420c3925e1225553b0af1742d81fc8f24c53d4708f48c34c811732462662d56f23e5a4610ae8aea769e91f2ac5bcae9732ae5a44892f24653d531294641d4a113558c2aa0829a94d4ccb295b15d19c604752a63949185329e47cac872a5286841c94a66126958a715a2445094f2a623e558b0a760a62668c90725653ca3ac62aa3942353519f47ca791943539024d55434a992313923cad92f1532d48f93d1021025685695615a9584593d25656ca79552a6204948ea09353c9e96f2664bca39530ea4acaa9228a822d1f2aa5cc0fc8f15613453853a76284b911f1ca23e12a9491926a54cab982122368244692a617c4a92f34c464b5142a585093d23216c8a9290fe2d527)
(br 89
(k 6 19 0x50a5655c3390325c4b52f1354a4b695914f4344d53915523c25a4b93521a4882453d2722053f1732944ac9ca3223212a9591629eb18ad)
(br 131
(k 8 21 0x40c559034d45688709a204b1896a56458390951323689a9a611650857c4186721c9795529e174469030da2b49309508f4d4b50999534e48191b2de24c4694a16a2554704991623e409350ce272b69592aa40c4e44a49c89e47d4f11f106478348592b2234b495323640c2a88f2544b495a5e4b8a796109a624c097f15311eac84094d5c49581752d55463d1912d2aabc8ac92d58c47d470972944992208729a4085f2c64cc34c4892a23e9d834c692d24f4468674fc2e49f8ab2325049da06102102af89723c21a4b87e12612e40942539065a45a51525a464ac9392520831248d05a54746c9485e28e1e84baa62c64bcc898725a464ac8492449e8468ac92e4f48f0ca90625ca51262e6168254912ac2346708f40caf)
(k 8 28 0x11a9c83d2ce22c9992d142454d395903d05b54c8a99617d0d2ae4bc339550c085d1225cc492a6454498ab8ae10665a5623e1254f0831220a67286723c57d690a09472d24552b12653c4792d46c0e520c8f4f41650313d2ac29e5c8ab2a646c3690d12a4a4408a50a65bc2d9150832bc4ac4a96f21a4644cca5ab22d2408479393944ad2947c4ac294c797953d5b02a902508acaaa1061fca7864c8314d4702f8948da8f88d14a2d44891920622c9325c5686089710e23c2953d106264ad8608822b43387d0da1a49d8a10ab40c5c816ce516f2549108f0be4fd61069a7a53c4792d05327a5a43f891394285611690fe438498c11a6568a6b1e2521fc5c89158c8a8b3a824084888f27e8d814ce50f64ec8188327a578478b955411e4885b2aa46ccb13b051d2d27624c530ce0ea3d89dafe2828d9a727ea782994232cb393323e86856c9984b5632728f89324e4f491464a7))))
(br 98
(k 8 23 0x1ca125244969410929723343087926647c8112546cc292b084a8283840a2a12e8c9324e4395210005252464249920e484b091927a121494998652c2594818bea325545a9ca47c5c9392ac4a81225ca5a664729552562d4be93927a484b084caa6a68af0279021fc97939166334458711253bc248750ca2721962c67791f1491dc9092708125c819221165c91e116a089c88b2ac5bc40caf92212ea984108f144a38590f257812e408ee504b7a562821022e44792f2be254971161e448a365282085288b1c4a4849a4214a4b86d0850f25fc478970da538538a508519c1886d1263bc928cd11e22c8103ca8e1c4990ea5f4b294d08a0b41e8192725642486d15e538690f21c4e50cb0e22ac29ce50cb4e48c961106106394af2541021e4388492c258ca54ac0f2958af08508a9c9660e22bcb504b94e494a491f1061145288b20e4ac388b305990a0948388f07a25c0c9322d4289392e529)
(br 83
(br 148
(k 8 24 0x7720e1f5653047527c41c1511a1fc27cb908393e2286092a0ea309270ca92a66860925154578971592142bc66a2a0b927c5912313e172408cd26420c9391b0fe14c208770792bc4b93d2945ec91824269a3648c929631dea78831a71fc9f8a7a3e32c142a78ef2664546595e14a86892852ca122a3394d11a6386393e0a51d4578972540b620850b2a454455070b220e9a88f8c26689a89f14213e6684aab20ea1fc7d30a26a3383e97217293982a383d892935126b186994a2e2b28b1aae0a131c610b320ea0869a4632c47c9725a14a57834d734cd3909f4640da1d48c94d10e3bc8f8d312e06625c8f8ab2143b8c093210481040840a824f46990a1642d83c8ee1a63f8931720ea4b8af2941028f8cb0f216c5587f27234c4289715e465250a52b24a8608a54cc4951b079234e5)
(br 48
(k 7 23 0x3e8ad51c84921232102999392aa121234408d218e4c8399421324d50d0a49a65957d0c11e451c9710911a05e5690a2122844ca9a26629e72899244122305353226044290d1428f83aa2a28e4e43988f09911a9988518e4348f8972323949504698e264228870fa3bc428b312a164524c12d21e45084a8ef27a2b43b8852ca264912324348a99a1631235848f92d27e594174c1322242729794d4aa93910a284b9)
(br 82
(k 8 24 0x2f28f87f15e1e45085053526646c5797f24e27d4929e15e2645091e2424e5610e52ca5c82ad471ca27c2bd3f17248c9c96142419a1644fa8e0a63a88f17256c57a4a23e2de839270ee0ee8d94f2441715351f161595191651231561fc2ac730ea4fc929ca0a49c9252762cc568590ce4244191e488b297213b2443f8f210223c3a8479ca494970b934c244af04f9226683c8a691e1a65c8af28448c72a36464524728d319a2cc56a829e8698e505b14b04220c918ee41ca08aca323a82515e08315e56c3488112e1cca6891166b29425850d)
(br 80
(k 6 17 0x1211792144c8a3a1a0ce348a0aea46ca693f0be3bd47266266868791823a8a793d4944849ea7221a488950398ea8f915)
(br 72
(k 7 28 0x8a99a4647289087916634c8d87727e156369570ee5648387524e32c7291b4f4a78524ac90725a47cdb99b1d4aa85923c174b92fa6090d0e50fa2688fac607514c1108f4544c81d4ab24e24e8683a8ee46c9299a1569ca6a2c65342487f2fa47cb392519a434658991ca4648d04d1152e48508694f2e63a92a13246c3986d25a5241155cc9fa6a47c9193d2964b4848b9a422348119a5f44a939232214ad)
(k 8 26 0x23431c478af2ce24220660a7a5244ca6a182b295a15a729250c71826049296547c31d1521a242b085d29a0870a39065653d0d42c811052134478aca3e1142b26088f08a28e47c8c98e28e8498d2b41d4e506d4cc58d15075264584569492326342090922a3c88d2043e89706086920646c9f95d166638c107f2353d07901553d2ba4098e1a44d0fa18e36872869867115a108149c11a69a2a126398418820e52048d92d166134b295525c9c84baf29a88a9325c827ab29021545c90a1824a827a2acaa86719616c3b87f2c647ca397d0fa6083aa369a83a98e4948a85d10a1411d441132434cd))))))
(br 73
(br 148
(k 8 27 0x2d4c703a9424849f07509f2d43e98221c5a98e4cc4f87d0ae1143287126a13e3c90623e4587f0b50ce2343a92e13e2c8478da2140ea3e95929e4a826a4f86510a5c90216a6686394112e4c8b091b0ee52c4188709761cb189792a2d4654c111e04d11a2324a8b5334a09610b22843896d0c12e49f09f18e968959325985089f12a234564c132c23c4c88d09f2043a9ca116284ef01a55d3049c8712425784f89592e1a62fa4b8650aa3884191e5643bd2519a2d44bc8387506727c358cb1de23c5994211e1c45087709f2d44191b1a62889084b8e2214668b311e46c7f08b0794944288f2bca5)
(k 8 22 0x27c9e8c14d49097910a2765286691e097294a10b293e83892b1a14a594c094d5f42840e4a5434434b510d0952944895e21c102244b91424c85248c932308488529423bc438ad1023049088d1d40ef2d54115a2bc23cc11420b523c668a12945952b0af46c234b903345a9de4788b25616c731960af0b317c9911a294a392e11e2144b8cb182284838cd20416a5c8868972a65290312a1222847515a0ce3f85c87920425d2f23609548c2387f23c6089596632c774cc15a1a43c87519641c9089713210e8d84c8970f212e3f89f2b24e4b908123c234af08d9225aa6a166c08511428a81d4830a62544791516a26450941166334c7))
(br 160
(k 0 0 0x0)
(br 176
(k 3 4 0x10a53d492522bd35)
(k 8 38 0x86a12394ad8650a634c9296325e1f43c86b0724fca392b10627c4589088b2b227cb90ac8e24bc5c965116128409565287799a3f8ac95a31c3083a98221c5aa3e0ad3bc3341ca4b84b9722b4438d308322c1a45c98e1563084b92a12e66848a1a3f84e47f1ca1945c8616451f08f1ac2952b1032cc2942948f172388b508b28e524868cd14964cc113d2924349588f8fe21a338c125a51c9f19155c2051b0b532d3514201c44194a51c9f88b11a8f852a421846087b23656c5585f19a254438fe10a598b52ae28e5088a91e0a51024847f1663044a9571427785ca5a32d29014a47a420e25587b28e0ac2985912a1e48a8c747c8d8c12bc04b2d4564ad5c44288d2c655450855a8e838948604b490926652c8a95947c4a84092b2321c4948eab8907029e3bc4b92b524488412aab88b523e49494a2a6685c8a218448ca113524ac894d15e0999221e49fae23344a88b15a106244ef29499)))))))
(br 119
(br 105
(br 148
(k 8 22 0x6693eb883fa8e14b28e56953162608ab915286b684fa4212647ca98af25a504308850f22e450a72286cd8409211621721dd795c492817b1a1c4c989c8f6a58af08b2fa498484ad48c272a1a8e25a284b28af292a9a9e27222c2bc3a99a35822d732ae574968564a715a48458a962bca991f39412f22a22c5c8d24b450a9654cb69ae07f24c5651915e334508acace16729aaca92435330ad0ad27a1dd7129a21c55d4722a15a51d4912d5ec728539ae134508612a62145795605957d24ca095f32e4d41c54b0c55bc9191528ea790726621d2b)
(br 134
(k 7 22 0x29ca69350f6172458b50932bc5f8539ae4bca184e4b147cbe8aa96313e3948ca4613b2c5590589365fc7f0b16342345891f5e464c3f8bf13e50c47ca752c26647ca4858ab29a95324a5546b8af45430414c328851822851f2ac29c204508a71228f8bfade1424d866472ac6464489625a45594a19cb98af2962fd330429ca3d94f2d22c68c9930e55fc838530a535c45452a5e2446cc33a725f4928b9ab24b57b)
(br 92
(k 7 24 0x309ca4e4a488113647cab83b95611443849a76588812969a8308991a45a84984c8204ad47cb1159605150ab08729cc106d1323884cafa01549310e3b9134d48f8d70da1c41e8a71225088f9330612c42353916aa681c47d1562044556116a1e4be94931428422cb12945949ea12099a2a47c9da6a1844eca5a7a315210628913624f4994b44f485)
(k 8 26 0x21c3f96213c26ca59810565389f14a1cc26653a5a18a428a12fa47c66858a2a4089912302b0af47ca4aae50c10a4c98a0af2c41d4c541c14755ca1b1635c50ca7246484ccb4e23e26c4f87715e48c9588545405c83aa62ae2044290918a35c458af22a9e84884598a2bc35d151ec29c07b2c58b47c5793d10a454194c51fc2c4488a715e0f63f8a489aa2a6091a23e4544888516531429ca15f49a9632c4398d72a652cc096d226564918579422144090923218a9684d5434544f4b1b2e14e90ac22b259447ca709a4ec5093d10a2c52f06087f15e5884f8c547c1dd3d12a2842463f94e1cc6ba9a07f29c6b89111f21457842a7a54ca52ac1fc488850f214215e529552464e4969213564d4a087b2f629c730b122c4eca49792aa53ca192511626cbd9232424e4a093528e29d7d08b31493))))
(br 87
(k 8 28 0x9104185b284908c129c29d8d2f20f604853b29ca520c2b8730661424c84997e0cd24c5b4cc4cc9089144c4347f09322c304ab13312ab99072de498a712a29533029906479912ae21aa094f13911e8c8b0ad212a729534ec5cc4191630e4d493a860e516c5711357c2b2869192d261caf9472ae8f8aa93320e4655b1332fc09c91a284d391911e22d6320cab9532f6394ab0b893320c729392861b4a7a7a5888688695b029ac65594f0ce588a72de0b14cc7b2a68a8478670da1642265292215c428650f2628ab87f18a51c2c57b0b157c5f9071430e68a9271264cd2b15909a89322d3913219cb795b1592b4728a106345894abd8a695b51c9694922a27c9aa4e17e5ecb28a728e16d4f1574ad29)
(br 147
(k 8 25 0x23c27658ac24acad85887709a2545c86511a1d44ec5885888b1dc8f03d94e52ca68e66084ecc15f42464798a07329c3f97d2b622c628b511e728588b60a3ac2338e52ba494ac9392c4a4a766d4be98d2f21cc8a8348fe6050d047886a8e5897d2562e46094211521a50c4a8e5304918a50b6948a38c50914f445a5a02f69485b29c4faae22cb791325648c4793b0e2434489893948510d0a5a92948a51321c44ed410c51943148112921453ca125666953)
(br 148
(k 5 20 0x2563144d94b304a39ab23250c528c52f624c9ca66284cc9532462b250ce506b9828f87290a0a122d6d)
(k 8 26 0x15916212c9a89a9233043587305aa2a8694117d2466285891f394434a51235849e86089aa2a5044c8a525a2145086b18a4088a99a0c5244869724f43a835ade26c9a8959261323096a0fe9c87723e2450d1264ac5689c9724f48c962159244a587510616a478b31cc2d447a421264ac569420b914a499ae093434bf15929c424459592822c48110d3024f4aa9910a2184b689c96248515012652a1aa0915142314850b115a468b990d10d15a538869221228f98709122c1e539159454af84897e2346292b3341572c4b50da2b45f8650f645442822d0d24c2c4b929229c294790a51625092d0a51623488d07312240ac205a8671d48a96107f2c424ce510a19ab283396626a2e9470b320446a1a35c508c52b22b45b07f04188b4d4aa923454399190b143447d132124ec5992d2822842c41fca5834a769a8a10b6539829982444ece524d53)))))
(br 129
(br 154
(br 141
(k 5 18 0x27e4946094b246594a722a22a2fcd7322292b889eb2a292498a396241c28e83847a929d86ca8220ebb921)
(br 99
(k 8 26 0x1360c153ca70a59ae26ca10d71ac29d070d94e44b91e21c4b93928e57c9789f0e21ac3d89b2b23647514f1ae3f835ca394e364950ad98257c4387f11e12c359590f68085c87d0fe564808349b24c89d9562bc5542f87f15e4e4b30d91824eca58af44c3046b90727a8f83487112a50435c7d0358fa52c558b327a2541d4b797d2c253c9b4042648f93e22ab483aa4e23e565391725a8a795b296504e08ab20e35ccc88d23e22aa395514b4f449c2024da9e41c55893a2635c48d1f2aa5a4a5b2a23e5c8d4a76031a7a4043da9e0b6938a5ac62c6a48ab23e5388f8791424f49d8811ae5bccc9152925a4992b4454c38811755046c8ab2b24945a8b32262bc56d1f2aa1e4cd)
(br 92
(k 8 23 0x8aab635ca794b11629e698b30e22849d92120e27c34a7a28ea48a4afa44c17e6989747c09b29d151ca5a4b885d07255423453853a7628445a7a49489817c8d47c4ecab2f26086088394e4e45287f08b35c5fa6623e4ec29c8f88b35c47c9f05344c1cc4f8d7272598b09632925e45988712e204a113d12e589250b9ab247c9c94953c11a458389561a43097e14251cab89125e27c102b19a92fe49c899662b23493b30a4e45ccb123e2fda136434c564b113e64458cac9992de1c45087b2b68f87292e454999320711422ad1f2fa1849c8c12c2454b5)
(br 85
(k 8 29 0x5649c9012d2504ae955058ab2839491362cd7324a25eaf97f62c15e9999613e9188f97313e4f4839551969f8c98cb29c5fcb7aae20e55d7b0a10a74954b13d09fa0e14eb9a661fc29c3a8953644e4af8e52aa21c4fa262b42c4a15842bc438b793e52c4ba8e2722bcb28b12965fcb78e515a2f28088fa9251c4d9552c2b1841d73083a728f8b093e2e6524cb15a51d1508fa262964e49087b12155c655550a132c1fcaf166b982bd6349444d611754542e6a3a0e5257d0ca9610d2c593d15e494be89f2aa13d584e515a5f85fccb28266c9997704f93f2ae594a08c15642086c8ee5dc9990762c2849ea3e5f447cad2aa2bca391333432e839772c652c99853aaa4fc66880afa2944e54922a4946c8b31615bd3b)
(br 176
(br 101
(k 7 23 0xd89223a88b1ae26ccd94716a234578454c16544fca39412d21b4cd962394be977272554365131551622d4731151f4122588bf1ae27caa9156a432a2bc58a4e14c209393161f4bb91316a454a106085fab22048f2465046c84794e5f4ed89f1ae5cd01)
(k 8 26 0x2046b82c48f6544f9570b12fc535772aa37a5394f22a58c204568af17e2d54905391e1257b08f1623e83c8812aa48ccd87716629c23c9b0b15cced8d71b20aa60a0222a1822b4751941220b156d011826ecbd89513e53c8f1ae24634ca7058a7a2044a9630c15246a54f13e8a93908091e6c85a8479628985a8caac86081d55b15e1ec4b88d17f4e4cd91e398ad88098b27a4544f8a7af6564408a723c30e5a8f611e6b8204b166c4057741c41ca78a795b2265f46ca0239444cd310735c9c8af4ec69a9e5cc839150ae1cc3e88d12a44c2d8d70839825895f0d61823d8568fe18245827cc125c22caf17e12e2bc2d86b13634ca10919626c8478ca2d469))
(k 7 21 0x2965645295b27a4857324e0cb304668e553c53cad16366ca707b14a5a8b317344c32caf15961c2bc1dc9e99639456c7b28e5cc6691524a3640596357c13c484cd48c0a62b43d94e66c899872d22b6afa3e0d610c528731ca2d49f0d729253c6ec7b4ec304928ada965fc328b516657cc391f2261dc470cd0771ec57a0e19a53c27add9ae5cc3f89f1663949b))))))
(br 88
(br 172
(k 8 23 0x2c254c8f127204a795d26657d3d14f41cb489e847aa62cca789519651d2d29625a8989693905fac272a8212d2054d16112322d151934bc41cb1a3e0c151cb88592ea6c4ae96946424c408af04897e1c43a91e92811e9193927a2bc6cac234c5aa7616711e9e853c332bc23c57a0e52c41d1525e44c8f846a4a122a9ade2a64f48a93b0af5a4a587524626c598978c111e41c6c94e0724b88aaba272a08838cb282364b397f22658cba89529a408a39634b426d250969471024951305d0fe9e9233940fea3a3212527a1cc5389b1227297e55829c4395b27e2fd3d02442f4f5790bf58c4e51511541c29c8388a4cc388b395b51c294b30e524a8986c89747cb9)
(br 184
(k 7 31 0x2d248c9985a91b48c8396d38a614b295f34e5cc97a9e5849988d9ca314658b34f44bd5d1225349f8534910fe504568af46453cb904052350497891a7a5f8a092e1994651f2260e517e2acb995f2a646452a7a27a9f8aea3e9282762fd0112e1a4a599b30e5ccaf8ab1225853d45453c0a553c89aa632cde91e1165c98113d5b451d3b15345459c89a6627a52d1f1071b254d231630e529c898972ad39)
(k 8 23 0xad8b328e49a5ec78bf15e254a697f28e5754f10141c14d204e549c8f84098128e4ec5597f2c2968404972de41d130e52762049792d060a82a38c523eb181649324458447ca39225d49992527a8c8728952b48a82d45594f534929bd2ba5b4b0a7227a1471b24ccad88b27658c57a8214eb79ca41c8c89e9674e44f55d15347c1b247a26494a517214a25ca7a825ccaea0254c3e8b92ee202b693312268454d1922a1169c89ca4a58412672a261029d869d3d23e27e9da8e27e16a9d94f27a5bc8d9692c21d4968ad182454a0a0e1134e49d8ab0e54b48a852a322728084b916584394932bd65)))
(br 82
(br 141
(k 6 20 0x13b14e58cbca023649fa82a782bd4141c5988095a5fc48d6714f0a724e9e9ae0a75055b0a7a9656cc29711361c45f8b5494404910d31ae908b2971242ae8c5)
(br 92
(k 5 21 0xd926635c8f8205695943c8512f25245c48b27254c50a7a142498c5147654be8aca4a6445a921)
(br 169
(k 8 22 0x101272af8710a12149784f8f21b24887309741c4643b85f2ce1ec9995b1369188094125e4cccd017a82928728408772264f88b1364cc5b08f20e27c3c96a13d12e6c8a6ac65f47292f2ca8f8d309e91625c2a9471a61e49c8712026281ca6592e558729411364bc4b848a7241c4c91924a1e48f88527e34cbf0398e52028f94f0f656c22d0727614c4d9131ae49847c80b2a694cb9832f25bc929750f22b49c95b28e4cc428d712e0e6404b54842426289f1422fcaf)
(k 7 28 0x2bd391b22fccc93f099a0e2cd3d13929c404ad099957276c598113648c5f941394b1947083a024f4b494917e2023b8990e220456a3e2e652cc397f2b657c52cd74cc698710b66045989f14b48d3d0cd1ae4fd072ee246b1880a9e44c27c728d747d6f072a469385c4ab31447c578a7282315190a7116164408559b24e44f84798a56d250a10fe2463892609108099a3144090733215ebe9562d54d15a27c4b8791a624c6b8578d329d21))))
(br 160
(k 8 31 0x3484f92a19c9f99a2b451c808b315a1fc5f9391ae2a96136a11b53cb386b13621c3f95928e102669131ae2fcd306ca9e56ca70d941c29c9f10e26ca1272464898a6a02226559590ba841226469193340d2668fe2024bca792123244c338d72724b4b331c10231c6695a3656510125c2844a95e11a2b4650b22ea334710464a730e4693f11634c2b56d2b225c578ca9421c43e9392142bc29ccd17e35c4ba661ae3652509e9423348c9552b22bc928929631666c9872a64cc4a8aca021b23293214e2bc2acc087d3524644d8af2643887539446c5592516657c9789b09382aa9e54c97a7a2ac028192be4fc8994924a5655504a3640ae5389b11625cba93f1251f4af93324624c3897d2a61a4e50ab1941a49f0d71ca014af97925e064aa89f254364a115e12a568cd3044ccb5)
(k 8 36 0x5091e25451c66449499ade5a49394d0c5901155244ab1662bc23cb50a71ec2cd5b15768447d692769e829d3d2aa52c8a84899a398a7b22ac855a5a4642b21c4b51b24ed9918a2d43d87712a1f4244cd10a25c729132324b49d95622a3986105a2bd531262b44b4a126460840499aaa49c9793b08a2548f98f4844b451d196d448c29ca11b256449027a0c92f24e47c9905a154668690fa255011b218406b1152d4a68b3264a392315e27a6292d232ac87f126254669222b4608ca03153d22a35c5996a394912d25c813b1a6928b315e5355922a4fcd0922404308a11212024bca486510a394b291524a468b95f43148c85c49984d1b25342ad15264a99010ea122628559664655912a14d41c4a8932fa6684aa4225a508c115a4082e25752f246484a596d4f492879172304b18d709924a939190a14b45698e2022429eac23529c91b)))))
(br 88
(k 8 27 0x2662bc9f8771021145699730621c2d89b0d62669792318a51c52d1f0771a9326464508751592661ac5f2544b49b1162b4919560a39014a413d6f0c28d88b48c8a896a725cd4f11b4fc48d3508b1ac25ca39352460fc7b14347c22c2524597b14e2e4a3a465f92f0a712d22d33135236578ab25c4c85792a1ac5688310e64c3689c9b205f47ccb86b22c5549992626c5852d0aba6624c6c8af30264ca711f48c26c45ac610d1721b4249163643189b18a294579332fc0bc4395525e47c55a2aac84e44b9562e4a392f07e8982ae454a1961266364968b92fd6310219c5785794a1dc58c40ade4f44cd3512e51d2b41c2ac4d8fe6985a4338c50aa395390ae2444c8a50da32c279152961cc5c91b4ec9388f)
(br 98
(k 7 22 0xf23b829d07106409012420f24a853a9a698a511b2440ee8396a13672826d071724584ca961fc214265132125245c94f126236264a7122205071725e43892119a404a594907e46c2d877294564e516a4b8b324e0254a7a8e25c42a5224cac8650ba15c3d93d1ca4ecd32bc5f88f)
(br 107
(br 108
(br 82
(k 8 27 0xfea693f4e4428a1226266d59832b653c9297d0fe4d48f08363c13c451662660aca96a689e9484a48116c1021242ea96264488951661dc8386707615c9c8a12c62391608f20c29e2d8fe4aca9a4e020c6749c8f2a64a4a592b5bc394a08810f653c2289f8288b290a3f96617910a4187b13c53c998b30fe4592f08323d1b11b04288f092a591615f19c470792be5e49fa4a0620ce4090610a9c88d8a25c8488b08fe2828d88b2a6808a683da3e58c0382b06711e46c32642a6656d3f0320e4a386b14e0f42f92f2de55807552c3f8952de278a704a429ac24f54d1e41f54104f19c81129116508c790a0bc3283f8b65e420445956296215630ab4e42ac4192216f13c42a3610a0c89491b0acd3)
(br 95
(k 5 12 0x489324a49391b0fe035a9645a6a5848084592651c2d8d3)
(br 92
(k 7 25 0xc70d64ac3d8ab26622c52d4909146c27c50a4e1428a8a10a622c550a72442481907b4ac46c4595627e4f817b8209427cc10148aa2ac7710e1c427c938a71141c4652353525a4943c87d1a108f0e29a89588a5949697d28e1029295910e04552c9989f29ca68509660e25583e9ca08119c8d92f29e1fc939470da3043c8ca94885)
(br 52
(k 7 21 0x4507a638752521c4a789f2361cc6994704e1fc9912512223c418411b44d45512524c5851514121422c77564de90729e46c4a5a910e27c8498124e09c969471261b4950f21f42021dc9598127a4a4168270a2184a387f2648d)
(br 160
(k 7 23 0x75010ca2143f92d14212f1d43a8e63ba5e54c83859a5623c9917d1424592d0fe49ccaa12494494551810aa9481664c8a74249497d2544649588b11e54c9d92727a4a4928e50ba284c10439022847d06092a5f44c91a0412144a84a46128416d6d13ea38938a7a969a8698c727e41ca789303509a539270a723c265530b61092ac8b0992124a840ac211e3f85591a1f559)
(k 8 25 0x9486d04993508d29d952da639070ee2a82aa8e1e4be9650e52640c8594991ca8482a9161fc52c6588712a9a8b31024b456d292360aa53907232ca84088d14e1758103227c4597d2ca608304468498ea1e43387f11627d291f41692c22a93f25a1449e95d292264c09422c21fc3e8b31825254d1295945257d2324e41d509135404411710a70b21c43b87d0ca23c4a92511654c509820ab0ab5853524a54c869092323a8a99261442ac24e598ea194c087f2364b49293248885027a4889aa020ee329564b4439321b43a8930ab4344b47119604f2ac8a8870fe2140c91e0a734c4593924e1fc479952fa5d463a9a1562448d0328812644692a2ca4d42f93f11627c3f96613b2cd6108d1f42cc4c8ab4a559))))))
(br 128
(k 8 26 0x3a9561e43683c8d60e611e338ab1a64a43e8790c221d4b1a629497847a4e5943c92908b32c398ea23e14a2d93e0731d4a10ab51c14a3388b12234c2d83ba5e8d96a2521ca5594708f2443286d1a432c4886b20409e96a948ea0a132a575434d423d13135534ac86b31c1cc63852a3622c27d5f196204b308b0ea3943c86521226c4f94d0d6204ac8a51222cc950349325f84a450d350fa2545294227a4a49a9321ac3d9272762446596108226c998e529c1221843991f2ca21c4f95b2861ec4a9132b216c389350725a8fe1222945f8b30d646834d4b24c18e52ca12662543f89994e1944d8b308d0ea142ca8b316a948a397d54c27c53ab224e9d83fa1a46cc1)
(br 90
(k 6 30 0x22c29210e508c2304868b315622c478cb09f02a48850a762c290a6a2fa8f9551615a4c096d0a4982aca2a1e47510a09c4a4a529a1163889508b07e4c941)
(br 83
(br 105
(k 8 24 0xc71434549794d2fa18e4556f27e58c20533040956454b909a94239840849a864cd472aca495929a6049c87910a304a791914a69cc996f1061562d9330fe8f88f8b943432645449a86948d48d61592142e49322a1844bc9128e1711145686147c2945c88126a505210b926a96834834936464a393d32647c15925122608908a52aa4943e8792662148a85285e27a4bc3e8832669a8948da254a394225e9da9614f0c128439a524cc928a494f32a5a4849772964552f3560fc21d3b13d2141fd2d13f4d51b)
(k 8 30 0x8104193b1d4af881156a193f2122864d4672848c87b136069204ad11e09da9e6089d95a4249525a0da0849350fa255432ac259421149913b2e4c706911911e39a6614f2044389b23e27c2d89532c0c14a54b2764b431d3513627e4385990613d15a4084729e4b4439722ac52c9946c11b26c471064b44f87d12a2649991f1fc18247c8d93b0ce4092d1327282b4c723e4b4659332ea5545343e9ca5942e93b1e42766089b15624c23ccb0b6284910154a10fa4b44991531c8f87910616c3f8b91224281a4185493021b44988509e8ce23c428832844a51f0e5464c712232c9991a0f649c6582153d46ca5))
(br 143
(k 7 24 0x15a3d98e9a9650a11844a4950a6564c89811291c42e88d12526a0ea0e6928aea6a4649315b4fc50d152264ecc1049a6a1d4329395340d324cad394658398ad4cc242568751ac42827cb908b2b44388312a488252698e617c3f88b135252568871422544188513e1d49909913e5f81ec27c4848b0b621422ce550c8997f2b63f96f2a61169983f922284a514912222cab)
(k 8 28 0x27c0696a4a113b11e4f4af961654205493025943e895060a76ac8599960e64f8608fe3a83f8f213e4d4b9116236488568d6214116999724849d85529e4e43494b2fa1d420434c4589b25660887069484b69494a4ad08a95a4886993229ea682525698256d2f11512a15c1a627c692725b40da3991a254a7a520be408992848685091e2140b952c4552b3044798b1775ec1cd5928e1fc9d89913644c4298e07f2562ca52543304968cb03f93325a494c12261162f94f2de4ec65a6a5349c8a69422644289f2cc930304458d21548487d302308191664bc08f1a44395a4949e94f1cc1fc9b0ca1a64c847aa643432a6098e4e422c8513ea08728911722144d8992fc27cad9332c65b4478950ee32cac88b28e2449d9560978f2698910ee0f24f88f0d322ca5))))))
(br 101
(k 0 0 0x0)
(br 95
(k 4 9 0x404869412c2424a689496a2648d8a5)
(br 79
(k 7 27 0x19a534a6a76509552429a96d06094eac846a5254c918609b20a116aa6ac62764d48b0b94ac89a0e15e3883643653b2264ac4b95516a83843504b794b28e1fcc70d330e6044095d2de244a58cd0d35044b8b50e622c949491351fc4d46b0949412b25eca398e2444b87f0ee52c9d88d55c12e45472891276ab94b264578d940425225226c1d9252843598e20e458948563644ed150e664c4eca7122214668b315a1fc2b4af2de5eca59260a652927)
(br 82
(k 6 18 0x5788125e17c5591f41c3589b13912f244a708119ca593b1134ac0a0a525792ab182041c9470a25e4488a141c9e95a08129d0d1ca1ca22c7f)
(br 105
(k 8 29 0x20251d1b284b986b1064e48f89125e4ccbd96d2c626cac94e22c9585395e2b229cd904a94e4ccac88b2564bc5598210a5c88096a23e8a8454b98af0a122a8d92353cb281eca123e5b5012562562c2499333364fcac849b16256579470b90ee4fc8a93625e53ac61825585384aa022d4cd4a424c47c8b0b95644e5230d61226691b2569a8284639b220c101284c730466846a1a2025a85090229e4d85588141c2ac57ac20d925cb944c09b10946ca725e2469992b0f622c428aca2a244454a115925645448a3e2bd0704549b156838c7107564bca8e29253c285130a71dcbc8ac91347cb193b4d409e2bc9187341c8a8a090a2844a51f27622c8d08315e4984d51f1fcad)
(k 8 23 0xa704a92320c9fa524e5632da53c6684aa9a14e5c8651411265789195612b10648caf88f29e46c4d8974a4b522a3425c4959611823349095f2de56ca092327a46d350d9182ac827648c9796f10a46c2c959135304a74f44a8b5256aa92a53c9c85d12e23c3d9091365041d49a9092d435894ada534538ab2b23646685392b2044a4538cd1b24acc78ab15e8da022524d4405592c62724d5231295ec4e52d0812b248c9691f1169e8265292842053b159246a9846d351432e2aca2a1a51252b2b44049a9391722724697b2ae4fd13))))))))))))))
(br 84
(k 0 0 0x0)
(br 100
(br 148
(br 119
(br 141
(br 85
(k 8 32 0xa517252c9088112e0fc5388b1424bc0af172b992b3264989293530aa98578e626c438a99ae4bc968a70af2fc214508ad14e638afa8612672a8a1ae5983888a0c4a093d0af6049090a17c4394325e2c44096f09e494574c10de52c22c3dcaf2ec538b78b62de6b8928931324e8274d710a3080894f4f724a5790714e398b30c70b62ece50af0932eca99431325ca7618e41ca195b2be15ca98bf1622e52316510a584ad98709d8f6ae89d8a2a4aa99ad13b4bc4b8528851195154113b0f75044b8572b6276b5923654574b107d67c20e4988515365497842a8a4fc4953b2462a6b0822ca52a64953d15d24a398b914210a28a1787f50c9685ac8b0f65e49796f1024951f5dc50411231450a82ae8a9a760a5505491621264ed6517347c24ca496629256c732c22ae2425254132654cb792d4f454c4ca462822c543604eb)
(br 145
(k 6 21 0x24ca70ae4994106d53c9287329623c9986b2ce13528a294cd29c2e47f2cc31c3e8894b424cad0e52742cc5ca4e314588438539265f82cd3b30429e5c93d0ae4649994124a23c608c516221ceb)
(br 147
(k 5 12 0x5047b3364bc7592d1420a14bc469612144ec7287923e524cc94a2baa98b08b32922042b98a2c29a943)
(br 151
(k 7 23 0x228b124c4cd3b27a47c4b8a124ccd8ad11a2749685530a12b242379721cc3345121427aa2b4a0ad24c650931d424c589ca14e6284d81c4a12a64f428a37aae214484e512e1262c9762748f94a1512821e4629664c81c496881162284668c709326cbb18214a538fa12d394504cd18226c5390e19a19a4989d0c22642ecb914e4b4bf11f0b327a54c43a8a294d70114469265c89d1420872cc4e8972946b8c10972c4eb)
(br 95
(k 4 10 0x15d2a249499897187614a796f1453dc83961)
(br 88
(k 6 18 0x2ee5d8932ec9e94311f3acb78e51431ee379254ec2ec5713b1846087f0bb25c1f48708b0fe1724b96615e5394b)
(br 181
(k 7 21 0x2bd6514116520e5d98711a62c409260aeb996513261c4b86f1424998e3045687f07b29c24d5f0af21c55caf85d94e3dcb30a992652c8797233a54cc59a32ce29c599572b64ac9f94b5dccd85cc5c50f2ae484a89612b666c54c6f24c3f887072926515192fa29ca595f53c2ccd7)
(br 117
(k 7 25 0x172264b32be19c2348b0e61943e85c88a166479261ec4181998a11a2b8a523e2241c404f5448916528249961085484224a11513153b0628ae234a092e5782b8af26c3dcc106388513223c3287324c55ca50ae47c3d8c111226c6f0fe2762845293a15e3dcd7)
(k 8 23 0x2eca723e50c928c111e234a09971433dc5c55308539453d0f11f31c29c29caf1ca16c8788509e1d4a989b29e1326296613d2ecbd95f2861bc668a718e54d0718e2bc5c90f55c508a986395e2954f0f63145684ec6698e2bcb30af15c54ca0971172284528ad14119c99a8a145294578a08a62cc2bc9d2324cc4c8ad3dc55c598b91324cc8f0598a11ee2954f18a2b5870fe0af14f1f4bb1ca31c568cd13a1d44085c9321e42ec610e64b89d8610b329e2425798e4682e4bb18a2742b8ad1321bc4b95f14a31d070529661ec63830aca494408c51ca1cca294e49810a5047292514a1d54f14221ea288330e0f6af857182314468f70fe5998321c10e52c30966274d7)))))))))
(br 131
(br 145
(k 5 17 0x544a896f29c305334d4bd86b10a2c4c30ca224528c50fe43c4e8f7)
(br 117
(k 7 22 0xc32bc4991a30cb71362ac4f890a5e126a088313d4acab94909f4ec274234af12e2fc558cd0de55c9d871294a98991621212ec619422662be9794727e4e49e9372821429383a98a1429695727654c6690a32a2e2388c10c20c4da86d25a204ab87534a8c83b8a50ea274588af2a2634205990b15c463d2d10ab281cd4f18e5cca48ab1535042145298655c4c93527659543)
(k 8 29 0x26d3b126126c396b26e50ca489d27e4e4a88f70fe25c4390f04984b4bea4e2c4c34ec2e496a8e0c153d210bb276565430939864f8bf12e24ec393710d57c438969511ee61caf8b926e5dcac93f2dd3513b1261ecc2973286232618af11a2e42ed271322b46513554c4ec9389ba3230d3b24e5d83d04923c13c33b0e1069f95f1ee15e878618e654c6686184e8a108e3dca0a664fca99434bc1ec971321bc4384989d27c266619361263f8790c31265f94a1391f49989d28630c97852a8221c3c87f12e2a230d2116254c4c98a30e27c4ccb907d43c3c93f1ee1bc4c8c503da6630ca188327a2e44d89911a5780e29d95e4fc9687f1ee31c4da4e0c21f49d0b925c438484c324e56c3f8890fa2645c8c70c2204cd15a54c5f90a09a9863149ca762144c89b18e1845c8932a61fc4e8972ac24d2b)))
(br 135
(k 8 28 0x172584998a724a2ae5289709b304284af0af3dc62851cb913e5447d0de2747b8b110223c63a763041f49b14f61c26c6114f5e42c49da8a0931532c4408c12c2544172a98dea78b2abe29e4d97d27a2a6bf83f2e655d2b0c13342e413ea898a2a25293d2c20f664caba9e112ac8b10c208f3dd4509d8af142514309ad24c550613355d02bc23a7631c2b9264cc4d91607d27c99a960ea294af94e0571946285895e2843a96e09996e4f49caca5ccbb91f2ae151182959490c22ae5888123e51d452969289b88b13b4cc7b92513625cb32ec4ec2ed3349c2dcd7)
(br 98
(k 0 0 0x0)
(br 140
(br 117
(k 8 25 0x590a52c43d1f40e85d0ca0a52caae91214a6692d0eaa88186528930ca289322ba5943111a17653c9d1656043dc8f85112428a2348f9250faae8b113a3083883113a264c28490c24286143295d11561092aba4cc5989b0312bccc9230ea4b4614b1304182275652b22c42a94523e4b4b8961145156266a09712c25f49e96d25a47c6188d132564599956041d4264589250c44110a4084095d49c5041145f8af0ca2cc9f8b72464bd850aa174d688d1321d46d0ab13e26c398574af294b892708911e5d8618fe1829687bac213e2685791a156208578bb246a08128990bb1c436961282234c0926182116558992042243a8b3156504168c30aa2ba4c862151294449272c22dc468ab1024b8295411024285592325e264618bf1662148f8c201f4b7132b2aa22ec0faa79331062ec812f24945f8852e247c528af274e5)
(k 8 40 0x668b71021fc5885949309325c7d1066c4be84506e15e2f9251161bc1b49f0e631d2b2ce49cc18b30579472ca12cb394f51493ae6266af93d1334dc24aa292755c27d4b2da5645aca08932e249499a76204bb07296d30aa88c14bc2765b84994a256578b31652fc4b94b14e4fc13329659c93a765d89f27e2fc3f8c72564342eca52ba25c66a5e1ec4c936266968d893b47c3dcd710e25e08a182ae872a8224a6b858ae2296514811812652b2da56459956156294294cd17e49c5891f13a9188f82be2ac4ac832b25d95d5441e9b130e124a5800493296615812ee59c458a5a3e35ca513348c9f92707d31c28a5299a05524c4104210a1887294e0fe46828ac2246568569021ca2dc5d8ad19a308294bb0811d49284d8622b4469232c41022564ccbb24e3947d166136538cd15e27c468ad304c3))
(br 107
(k 4 7 0xfe4b4578b91122747b8ab)
(k 8 27 0x9d85093a4b52f32222c5395312752cb098126e4d4a085c92f1ee13a2c4a08f709992647c31142124ad94a23c4d92d4ec47d252ec2ca5d8e52dc12666a4612519ab297727e4d49b92d1166049192723e5b4c10a112f1ee0925289b2be2ba938831321e53b13a4f89a92725c19a918b2a5e47cc70cd2fc12513a29ca79334ec938a12422944cd5b286504bb2bc4b48708d03b9ca594bb0da3344584098205d9026088d14a928bf0e52bc2c2578bf0ee2e42687d32a6143f9251821b4b112f14a4e43a8ca0da15eb988b19a65c5b47f0a731c96a3e24e4cca193f4d426c4c8a727e1fc10e5895d2be4b44c9712bc638cd5641ca9996d0fe604ac94317e21c5395f1735bc4588f98e4989f8c11622f25c43fa4a1267286519a1268f866ada26a939210772952330c3dc918458c324261c9c9251dc294652ae5845f88727e182a18c707326c3dc6193f2bc31d6d0c31fc2949d16625cab)))))))
(br 117
(br 131
(br 99
(k 7 22 0x13e2bd3b4549924c3588311557c2982e5731f415e4990a25cbc89b08a9325f82e51528454cc111b0cd45426466a6a558ae89b1565d88a8991260543e96e16e4045d8a10d41f447c4993b1531eca78bf11a4c8a11d4594b58b2a9e4b4484574996144544311520c50c3f0b958c358551651f52f0ad9512c65d8b70bb47c9391b27e13e968499322bc46d0107d3048c98604521541)
(k 8 32 0x47d4f24cc313a186578afb022862864e453caf4d57316e1863b8a194226aa489aa4e4bc1766188f8fa4045896118255d3b17324ea9861ac64f85311f15423454458824d734849f2b68a89a8ea15f1864f861a2a4284286f18413e3e8c34fd512b24e49f8b129a55cc597b2fe5e45f9431765b4b093d2922ac5b9632a64bd6504053528cc087d1353344b89d1422ca429321861862ec1f4af1122645b84c9721728a86190116e54c9d9614d4588c113a4fa5618623c5b84f27e99899a6e26a8d8498ab31413a2ac615351463044f98d2da2145b59527a525212b249c8d8a11325449d8750a793e30c62a7e5952d2322ca54c609ad27e3143a85502d4b4209710da46cab93b23252541))
(br 141
(br 99
(k 8 26 0x494a087d2ac8512e21c1a8e515d4d4184810991b420c8f0850fa5089784145424c2d1811d42baa292d26a394a19250ea4544b8aa0c2604908e50814948a842a5653c4793a0331324294f22a25c1697e1412fc9f88725e464bb87b0d64ec9596127a23ca792511226ccd0750be618ca91a49c2ac5789b17e1fc1686f10e4942a86b1450852843587527a4642aa5e25e6b850a7e4ecb30af07a50c9389d1ca0fa4094f1862cc468a11a9494c117327e49c66a461661268f94311548c454c30e527a978c89651864f4ca85d28a3dd2b123494b9)
(k 8 38 0x5caee55cb79870be11aaf9410fa2245089d54c6589590e11652859962304930f60f6518458de4d4419430fe47c2cca49567b93f1360b34fc5792522a156ab89d0fe53c8f92b35c22c9f97e24215f4ad1f25a4ecbb88f0c6204c303784b932132809331561426192d1492e49e85886f1323044ba325991f13a1f52f0c09452b621c4b92f2ac6186188b24a18c408c113228d1f2ee24c6589b045a9e4ac518871822c4a18bf0994bcb58498c6494378c318a4fcb32767285884b4bf4bc4e88114632c9d8d749c121214bf27e9181f4618c126664c9288f946264498ab1364ece51ae2bd47))
(br 146
(k 7 24 0x13b0b718e9b8c328e15d5445f47117660c6b8cd0c24dca2aa23044fd850ab9824fc6289914a5455d07725e5fa322765dc9fae612f5c4850c1276658a8965172204608cb2e6618bea8e2ae28cb29411574fc5c8c1196295234ac5c4409425249a91f)
(br 160
(k 6 17 0x15d2fa35c0fa2bcb75944f9451869595714531c9d9271452ae9f8b28c74bc31c9592313b4fc28d3724e2095d28a3427b893186314cb061276204be90a06216e4acf72bc2ecc11951542ca3ea5e3029e9ca8c949)
(br 128
(k 8 28 0x182234c89bd16e25ca6a421022a9791f4ac83e8ca9a8b113a2842b24f90a03b95e2fc4787310652c7b9230fa4f8ab162528909270aa3049a8b726ea487514351425c4684f95e284a297b0ea54c998bf1626185788517e4c89184848519a1d4bc95630c514c111f49c1a8551422ca4d4bb2ee15e5b95331c156529852cc2425151f4bc18657c3b8bf30628cb184599a18e3e99514551c51c294c352c5753b15728e4ecb195f2ca13e4b8c75cc5c52307920430d2147c2baa59ee28e9f8b326e14a998b74ac1026146195d23e908991452fcc5)
(br 140
(br 114
(k 7 24 0x28a4e90220c23cab2b229e208cb08126c518b307d2fc5787b94514449c9f030aa29f81249f47c2bc5504e8c24288f9860b71848d0579261fc9d8a30821d49993724649c5f8bb27a214448e213b2242ad2323e26c4f84fa4e23e6198230210438ae21a95444b97113a1c4429271021042a93d4bc12614f2caaea5e4cc55cc309325c30d812761ee398ab07148c5748b13aa893d24e104a5)
(k 8 25 0x588b313a22c9d88115e5746b86130225c5b93326e4bc2a28a84594a5143787d23e14a919ee116528248e22dc1c4b30422ca328310ea28a308aea2a2ca46aa22741f45744b91532a458610aa2ccb109311f5149193b1b4594be86d30a19a8a84914f5142086113a684468ee2ba18453d456042244e87d13e47c1f4b120442a561454fd270931574bc5b5372864b49391f27648c4f9851762ac3e8352ca2749f88a9865e44298e061614b297124eb080ca4f8ab27648cda9331660da4e83e90210261a8a1d4c10811662fcc5))
(k 8 30 0x2cc0f49193b17ece9392ae2bc5353c4387f0992ac4848d0c75dc9a8a4af212658a6e26c22ccb16e27cad85fc8b1371463dcb189716226d4f0f727cc18ae9665cc33ab9aa6172af85c97e132918459210fe05dd93574ceb025c49c8bba8a614a496329657d4f0af21c2dcbf2462086388b3352b095a9ea181dca79772ca52c9d9433dcc89512e22c4ad89b166b58274c709f2dc524bf2f22c49aa4e1212dcae89592651cac9452e24eca193515699827ca794b2462ac4086731c599630f222cb695b0ca2c4998cb2862fcc3059aa6322185186264b935255d5117d33419a50ae2142408379629586193748465c41ada49cac9334bc5940f65c89b0af5744686110229e51a5649cbc85cad629e27cb317e21c116bb95f28e284378772d652c5996e2ac172959374bcd7)))))))
(br 146
(k 6 19 0x8aa6662caf88716e1cc5c85c98e1263f8a513225e144c58a12bc658a70578c10fe29c659664585b94647c4e91b)
(br 123
(br 101
(k 7 20 0x24e8d90f3949987288d94a9d9151ae0ab15e4e83c94a1272743788d394ac81dcaf29c35c8122a2850d1268d8772024fc9b91f21e4d48a96516252c9987b27635d4f0a094328c5889d14a439451ca1ca8d94b2e64cc8788314524d3b0fe35c5f9161565984492b0ea2821844593a2ac538a12962ccb7)
(br 93
(br 145
(k 5 11 0x93a8241c9d9152be43c4791f0c7102538598a725641c558e52e430521)
(br 141
(k 6 18 0x589ca41d4f292162b59512e44bca109d4844aca305c9165587b0b107b22ca50a125e5385f9490a131d4112f0872e4b30bf23e9381664842b926504588490d6284478a710649c8b16b2acaf)
(k 8 24 0x6054521a5047288f95317251463852a1e504408cd53c514a095629e514b706f2e655cbba8e41c5251505f90f29ea28a7a3e2dcc18559062e6a090d22c4540af4aca18834548b24e2948388094e3047285383e8a71dc9a84e9ca5ac638a305094e4f8609021122944e95613e26e5794f22c4b47296e23e62ca492b0623045785f25a15e22c5587d4dca18830c141c934348695e24ce51122155d14654c5b82850d27c9693d2da5248088f10231c284cd28aa084e8a713e51c4dc6f102514305350e553c29ccd10d2e4a891507d22c274c721c29422cb595e10e14aa986d43413a86972256a486691e126639830c721a838a70a728d0f4ec5740a729e5c82d4547292d0a55045747d23e0a5215014ec9a9074842ba2c4a3a1e1ec5b9352862ac29e58a1a5e4394a70e549ca089da420a7335012323082942bcb954cb3)))
(br 167
(k 7 24 0x21c13222a459666391f24e2949085f09941c116c297e141146a984bc458a314a5248d92126a454b335cab91f2769584ca8e1731424993b1bc1265994e2562ccb393f2424d48690702e48524c8a8d746d5327647cb79390e66392f2da564528cd14e49d4311b52c334b70fa14526a214959210aa46c478a70ee1cc3e8a524c839271ae16e9786f28e4ed33)
(br 89
(k 6 19 0xa122a16e8789f23248c9a895a4624c668af25e639330cd2fc2fcc10854043051913e2c4465415143341dd2329c43487ab210e9385193307546c1d49691b30a8c8ab08d4344bd4306527c4cd35242454d712b085264a5)
(br 147
(k 1 0 0x123)
(br 85
(k 8 29 0x28aa299a2142f28f8fa29c35d7710e8d9410d758435d1914b19a3a8a4a2a4dc8390d31c1a315d47d1b2920ec8686b31c334a72825bc5892f11e4dd3b27e2dc58c418458b12a22ee465410cd20435d4716b5254514b4d41f5011352dc9d86ba2a1ae838b5a462ca31c9aa1a9589594510a4d4359472be4bc9f88f14e4dc8396324699846c434d722cbc93310a29c979632465c883ada1154ac99a4213a0d6a28bf2367289093b14241c8087125e48ca505149913b4048386b8de21c4045950d1f45ad1913b28aa086b94a48c434b94ac4ece52f21ae998a70d74845896d1dc10263ab222a35c388668fa2ba8086ba0e434908b5a6a21c1a86690a232a085fada17eac8e52f229c9f)
(k 6 26 0x8d8d722a59c48d430c75dc8c949202a292b46cb793922a1ccae9010ea18cbf18221e5b8a7162234a087b26a28e2ee4595e5b431d590ae8af46c8a94926a54c9c8730d721c378b12562dca093327e9d85b93e4845290d)))))))
(br 114
(k 0 0 0x0)
(br 98
(k 0 0 0x0)
(br 82
(k 4 13 0x2a232c3f89d0d74049f88728e27d0f16248c5d8c3)
(br 101
(k 4 6 0x13a5b8b314625d2b08aaca1d50d)
(br 69
(k 4 11 0x224639262dc3587514e5e4b326615c4e87d)
(br 143
(k 7 26 0x176228cd4d44ecab0ab35c97855a561ae2a92715e6141022e499214c70de156868558ca0d628d5f12e4044d5431351ec114b934e214578ab1510ea25cbb13529e574428b924e8d83a95127e5b83a92d4bc0865d91b27e35c808974ac4e4428bb614c75449d8a331a534409812da4b4ae96324e1728d93f1234ac5790115a4e45509a92b19a6392715e58c4b8bb27c24e63a421945898683945)
(br 79
(k 6 19 0x58c214214bb09928c2429a8b919a404508bb30c5c48698640495a6a35c938c12c6604b69410d44e866851176174568ab13a224388c115e2644292b454c741ca5945)
(br 95
(k 5 18 0x156879150935149688913a4d4808a2a365043792128651cd717248c938c3)
(br 153
(k 5 19 0x2764541050d0fab295d045514b393f0fe126958572a625e80a1e4844353511227430cab)
(br 160
(k 5 16 0xd71ae869634ecc78c12924fc5251b13f4ac438ea5449c95d04521431caf)
(br 89
(k 3 4 0xa79154ac3f901)
(br 162
(k 0 0 0x0)
(br 131
(br 76
(k 7 27 0x22a454a189b0ce4349387925648cc32c62746109346c3e85c8e22765588a88214e1fc668369262e57104489d5442525a2bc454618a22a248c4692f12f30cb887f1122bc30c7d24e4283091506112658c5792d2461f418986214a1030986604c2a0263865)
(k 8 36 0x285351230a32be0f65d84991e9a94e2bc29cab15d21449c3a8de15d26c51aa61569782bc3d94e8a8d731c1f53f0bb2dc2ed2b02e6338b71355fc559591575c44ed392d6c384eca15ec28599292a4a2a3341f88315655d5f11e60cbb8afa762be9a93d46c61d6f2ce26a4550d15e11a22a434478b91ae214b19429f85c8a226a2ac498e213927e9d9492c69782848d10a23cbe89b2b42845bd3549c2b2c394f13629e8d9272c61e457aa62ca2a29aa5a0aa8c8b2809353cb79425e43d89e5ec8d9272720fc418b90b919a47a6a11ea989aa1a2ac56a462766545c96311b24c57a560a7ade9191b24e075565151236a4595810f229229c55879136204ad2c615a25d2b08a8eab6982142304a4856aca5749592f15e6150131c328b130c24656caf93728e4bca99492da214bd93f53c8d82ec56ca72366390d0ee2743f93727e51c978b70ca2acb909798eb186195e18666861a4e2863695d0d74ad21))
(k 1 0 0x13b))))))))))))))))))
(br 119
(br 99
(k 8 30 0x61a8e1754843e9192825650d10d4b4494a12860f624e3aa8e57c9798b2d66194327e52d4f14b0c34ed07147186285510751cc41c4850333426d0f17227a1128197929a594a890f5149a88b29c5b88710a276759130a8a260eb11621d5111a1ec9da4a334958ad1031566185cab21d660892a1e0a140c9a8ab29c9e90d0539868c84c85c942388b893527643c428b5a260a74648791329ac08cd14240a3e16b4ec2b95b30e1fc2154f25a5e49284ea8a10a75853a4e8d81a8c32cc1d626a594ab44c3d96f08a14c2725349a93d296b587722c22d59085226a284991a23c0934d51313a1942f8872e24f44291b264484c10652cc5f88991b2b422c9c92115a1cc8392d2e44e51f09e9262b42dceb3342824ca321665382651343cf7)
(br 117
(k 8 34 0xc393728a1dcb89132a652ca185311ebb9671222064b43987f10a3048716e4ec959194945c8a113e5849088f860a4a9e92708c9564fc669271424ecf70ab2f2232488cd10a554204488a123224c9ba4a1ee9a85b93e4c83045ba4aa38464ab15a51c818cd50444c5b8a128e49c23240c8b24cb105acb1aee5146295f29a52d1f2322945096f182504a99610e52c44b5472aa59c338b724e50c9088f27a618314a51421628ca9e03e93ab78c2a8a54c9b8f712220c3f8a524e47c81a660734cc5893609b8eebb9670ce164369350d213a4dd330b94849692713e1eca18b727a51c7b97e062ad6558ad2e24d4a18911414ec928c10214b79510fe55ad64e88c93219c5894f26626c508cd24e4b51b)
(br 98
(k 5 20 0x40d4f1dc8f95311e2749993d26e41c878f724e2dc27521236504b08a514e18649cbf)
(br 114
(k 6 22 0x244a7aa24dca092711e51c544ab27224a869072364f443cb72c42ccf710f1262ad2d0b72843dc850a89272328193a0a2aa25c8f726e204478a11822749e90f27614a8ca3e16689889)
(k 8 32 0x142554b293524240c868a50e619c932362ca439251821260769e8f717251424ca513315c284730f7464818c10b923c8394e0fe26a7b8a72b43dc9f3342dc9b08b2065887d1321dca391f028e588ce60826c751252c4af89910e818651331364789d8f221a3f82a94724c3342b5032765c49c87947c515510839829e8b0858a1a3348b09b2964f43caa62e4c307b935102434908c112253c928832964fc938a5142668b31621dc3989b44c22c89087815d0329c4ccf73345892728e1dcbf07ba262e49d90d24220c8d93d24e4e8b291f2a251c2d822cc30b71164854b28623ec09822644889f8fe2fc5993d0e646c528b92ac23c4887523e54c4393d28e43c8987f23649c4e8f74b42cc8987d29e494a393b11240c55846d730ae19c9689b20e51c9d9131562049318647c85)))))
(br 117
(br 99
(br 97
(k 6 22 0x28e514558568c2214991424949c93d1ca8f88a91a27c498b70932e41568f97614750d2109089f2824f5012c224c9297323c93847a361562ec5b8932c2504909274642ad3f)
(k 8 23 0x22c7d2ed2111646c1d58108b55d412761654048508b6143dce52b25141365d853c9b1412ac89a025641f49f11a4ec8d9431729a8819015e453c53ca08c09ee458930f72ec9795129624e819594b45442ec6125a2fc8d86529a564bc8e5171594a2a8e0979032ed414e428421446d2d1264592b1764ed3d15f055a722e44e9164f51f04eaca484c28448ab9ee57cb98b70ba654468c139427aa7a7640c2ed1f1452b51912705caa28f89b11e4ac5c4a116e4845f937454172bc85c95953c968651991151c54529a2020511b444cb90f2405514d42151b1012e2568a88da2b45e4b71562348da6a554a69a13221d42c96d3022146109a862408a8871464544a29421015c446d3550444c559ca4c82c8ab0790c29a8b90616842ece50ab4e49e93b0990b91e4a193b27a234208850bb1569cae20468a12e2a8b0a4e89b89d5041362ad5927a408a09714645645b89b28251c47c8930447d3f11546d25))
(br 141
(k 5 16 0x4dc9689b27e2048519649caf94f1864bc10a394bf25e205211322849d893)
(br 123
(k 6 20 0x428498ab90a7299530e28c4dd732422ca958b725a4d44b49f18a69c9b94526aa0896a5639427c932de61caf89aad689811689a42264a12761192fc5bcab2568f847c2ad6516e8ca6608b5e515)
(br 95
(k 8 29 0x5dd1f051a6e2669f8ad2560fa8f8991865842748b1622826288fb024545c4184e530a2becf8c30e626e55872aa62b4b0aca8c861a6a23eb987293f49c4545da4209f47c909412668092d0b1a8a5dd7131664460a7e57c9585ca7223e9a94d2aa484a0843a3208f932194af94b5dc909552321d5970e62c60ce5ad3f1ca5fc909412aa558a797627e4d4e09a1302304b89390e61625c8bb282ab85584c93a29e5d8c1272484495410c32c52f04e8b8956484773144fc156c596f11a2c4af84f0b239436a3e2fe3194f13951490941159554a6a66232b088a8aa843a3e55a021012665953f54c2740c69a9324e42644e8fa2024548b18a0ab47d253722f2a695f14d0ab39533189484184459330fa2641fa9e9b84d53725a4e4c18c328a13a8c8c529a2e52740c45547)
(k 8 29 0x312144608a12ac604609021328084c95a1ac498a51622e47292b29e0cb2266045093520466915256594969571462640ee555372f6614b89672a65144d9652ae15a1263f89d2724f49da5624e9f92d22c4843089951c13e40a5e0a093a1cd3724e22c3f8c11267289ba4a5b827c485011f49993d27206593a0c22f89b3943f8a316227c488a510a8c89ba4a454819762ec9928c4293b2e4a68872864fc40c810e623c3a93318a2c4b39012322ac24c830b922c23ccb2a605c8ee23c9e93b29a8f9ca50493961127484c3)))))
(br 123
(br 93
(k 7 22 0x6684989d31c9a91e314668a31622ccb78bf25e25e5084594aa08b194529c57d271212d64f45f90f23651423cc716696831c8087713a5e4b888129d1f0cd11617127d410a7454a291b2de2429389b94547c87a7616629c90845a1e41c8997211327c5b8b1146294b78a128a5c44593b30e4545c88aa1e2cc8f92f4ac20e4f93d1124ac5991b0c257c5f88f17247ce5)
(k 8 32 0x28cc708a98e28aa25849c8b111b2043084e94e0c70a72cc5f91b2c647d6b3341075656b2c69a82accd2364888da6627a4ac5591b3949085190f2664848d89f9332e266a762b220e9a8fa0b346d41022d7f24c909352ce4fc5597923e0ab02f264a38ee234668b713e21d5326a5ec3b84f9262dc6695b09947c2e57110748443d2b11f1712e4a5b0e29804c518b927c830b909f5ad6f0b71cc5e4504ab2869f84f31c47c5f12131422cb104e4558a10e6334a28b722cc708b27c8c9212b415728a28d414fc5689f2cc5149694b2f2af824cb71722ac8f07d26a6089144c28c898872661f4488cd0d21dc4291b49c2cca5))
(br 82
(k 7 28 0x28a3e88d10628c4892527e49cbf2ce51c729070a3434588728852ec5391b30c535830f60e530c8d8a31d423e6591624a47c38901282244b89210bf39429d0d236318868b926449c2ec8d97e1465890e1ca2148d87314e9783b95613e51c53a1e21a46c4288b27e9d82fd51334334b340c47913)
(br 67
(k 8 38 0x5d8608ee1724d84d8fa2ea47cad05f1fc2ec6b30c4493f15b49c2041b48f91526a3a92753caf92f0c124cac88931c454a699a1ac4f93f276214224bb4042ec9390127412753c4f88d21a4d83f95a4fc4ca821764548305c8ee9b8264c724e1f48f8911825f828d010bb27c4d9451262244881dcbb2e49f8bf13a4dcab12b26e1863f88d27653c5f8bb27e598b591f2724550f09591b2325043f89b102224184598ab2ecc713a4ed250bb1721fc5989b2b624c5192722c2a2a782aa3e46c959632766149392f27e2cc4587f28a4948a962101186505271466584042b83518226422c4f53c2045f10159cc59830434c125ea79b72ae56c4687324e2aa8093941c6689f27e10d19a9aa3e11f304ab1352fc5349d17221a28c5c9211164e45d89d2ce26d1505f986928809664dc9d90f29d030cb20e43c2ce46c8695923256c4d90726e5044ea0649ca393d21e5f9ca3145b913)
(br 129
(br 135
(k 5 11 0x185890fd71132434b910d49c514cd20229a6585c8e62b24887f)
(br 72
(k 7 30 0x29c13e51ab24849c9510fa1e4b192f075204669251362e44f94d1561cca70a7146a28518a732e1cc589152c65149788527e3b899a7611b29c66a4e14627ca39ca2324e49695920e4ec938752422327291b10262847cb11fc29a4351f10a1fc9d8a70761a4588930f615c608ab2ce56c23e4f90210a4d83b8aa2de959272365d827e3b97e59c9d95b14261c608bb24e459860a896227c9c8c130c8a96614e4e937)
(br 97
(br 99
(k 7 24 0x7514d29e43451a8e2347529c9a93b28a1365d98b2722028a8850931461324d8ab0f2132b1a561262ed5f0ad1768c84ca4a14611a2965147b29c24ca1049946af8308a32ac284850a110a5da3e0a74bc28d1f27c454264509612422048c94124a4eca717657d5b19517629e80a4e0a34d4a092f15a29e4d89791f1425395f2f627c558b8a36202958b2a721262024084513e194b283f1561ecbb0bb21410aa8a768385344ca0253cb3)
(k 8 26 0x8a92b2c21c412629d5147cab8a10a34044d84092114256c999196549c94e1e45c93f28a2152707513262849cbf4bc25a4e4388a124a4d46b18a4fc9789b0ce156ab8a727c2fc4f927534434b30a3a3e55c97927132728a696209318a4544d89f2824848097e146939872ae2cc508b10ae3348b003d4746c28cbf29a2c43d91f25e4ac4d8ab0ee27d070ab2be5ac9a91907e102838a729e0ecb395b25628c3d89313614ea687523649c458b12ec27c41cab24e46c3a9820c504f28c80a0e46c5890d2664fc8a9452de22c728b32ce56d3b))
(k 8 33 0x8094128e05451f5652511f29ca689a89b1154dc3a9072c253418c5389f1364ecbb1471722fc8fa1a4642a24549589b1024ecb94954f1372b626ca99572aa4349c82851f49440991302594b086158926a5c44095353ca696b514189184af8ad236a889d1512ec40939242978176a7a8e9384c93b1cc29e9da8226a0c14d54f2ae51cad92110a8088da025c43c94b53c5087f276204468b910a5148c935027c3a88510283a9e4648081da6e5d92b10611a18cbf1010bb56d6b10124227d1507d13529ca99591722348aa5e57c4d4509192e220442941264464ac93b494544ad8a89262842f94726e29e9590d2324051f3342eca391f28a54c5195910a08f97e26c8393723651c8c88c94e434b893b2a66693215aa08c111227428d012f25598e4cc5348b27e25e0ea6687f1823945189ba821425d9271162c46293327e27cb3))))
(k 8 27 0x3349391b053b02908852ca59ca992b0ca3945c43f9271132ca4d54119a0a1334a70a12e43d8ab19524e4e45c88f08a194429860a321e5089a9364645f8830fe23cb695919a2ac4f8350612241f4650611144849d0b90774eca705c85153c4493b0f62acda83f39551036986614ac8b90b94d4214cd13a194184a0aca24e72a7a5d8a70c229e6698d2a650d512f64ac879812da52cb188527610a142498a74e45588113a1422e52d049aa26090d1654644b4e547c102538e523649c4494113a44c990930518ad926a792f29643c3f94223c4d4990a7aea504b0a4e26a228a693e1765389d12f2ac5bc8994b0a7604584ab89f2f6604a99432aa9392f135226555411135944856d1134ac9b13547c1f44e8ca1122b44c98113a5555909314e284a58bb1566149a9594f45048508533501))))))))
(br 119
(br 88
(br 129
(br 134
(k 7 24 0xa68874fca084925e5dcb195b27653c50461182a38a687722c5451f159494544595452445dcbf14129a2d50724e0eb544a0945464304494915fc2ca3aac21820ea3ac2c8690ba1f4218ab28a4ec928351822d5710ab585350b1aee3949290731a5fca69412ce4bcd315123249458d3f25e51515)
(br 92
(k 6 19 0x3145f88f15660451ab2544e510e22c184454f43e8ad22a23434d7d0ab27630a8a8eb35a1b4598e54e452821ca313f1561ac21d710ae458a78a8ac65c4990874c44787f26629c9d8559d649d35)
(k 8 26 0x28c28e3a89521c5855f0961645987b12610e7285c5352b469c6108722c21c8aa562c2938538ce0ce21c7f1652e2a28729475343041471d4b527229d712622b421c56d5f2ce10e758a720e494911660912d4244e526c3ac7b0eb34e3080c45e54715a3944cc3aab62969a8eb5c42c2adabe5183a83aade3f8ac8a3ade1ec43a9a20e58c8b09ea9a54d271470a3244508a724aa291e1632ea504a78a68b34cc628b558492869a8a2c29c8b7aa24ac564e54ec11c244b520e534a09311164c83f8b52c2ac9452624949d97709216c16c9b0f62844088d1dc7581d47711a4942b98209eb388f967096458409072624944d9222fc09e6088b1222843f89b17e514568eb07d2d44d58521c1fc41c9129c29cb30b509121c3b94d2822b47588b2544f44c93b26a22c0bca398227ab388d12b5dc5f84589931421d25394ab)))
(br 143
(k 8 24 0x1a6315392c62d6518951065590e1a4418951a66089118b52cbea2a11e28c989192ea20d450a30d344cb913f14621d0d0a39a62b89c8869467288a94b1b49d84391359c061272518ee1fc4985b2b64ac23ce51061242b9672765a815651486a2abb94d302394454d311550c394570a359ca591621a2324349e8612562647290e75933091146434a2887276534988c10b5a7e4ec244ab1828c8a59454f4244b91351b4a71191062b48696e28e604729391d622d29)
(k 8 30 0x2524345688111e20c1365192b1025149c8514a31dc56883166254a105520e34c9110d0a3a2a519390b60b2488953ac2446909aa2a20c598952729f810223c569461463baca2cc4a88352c504949070d234ca58871b41548a83794215c408499d623cb394b21a4fc5a91626a4545850d49c4ac418a720e5582a2a594663c9f849a8e27e5a86910649c2569fae62e6368c51228988692911e4945289516a8c8309ca304ad9192c6604408a51722acb383122c5396f09a23c6293d0d324e464910912b45bc998b73ac4ccaa9632322b49e8c513334c690a8a1a49c5dce526250c6293d2d41ca309264ac2b2868eb51c59c3b94744c56c51455a329c858c6dd5516a4e52725651ca889341c24e5a9072853b03b9654545a875a1a44c7f)))
(br 98
(k 7 23 0xa76e53d1ca818b934252cb291325a2aca68490a725a1e4a793b1725345349da7a514be896a26a886124e13e244a88b928a1a61e47714d554968bf0da3944192b4c44282ad0729633541083ade4ec4292d17244d2113d5849c89393907534d291710a34a515)
(br 83
(br 129
(k 8 25 0x6b1561ec4987910a3ac5188d5bc1e4aa8851464fcb387f29e27659d6134e264814f42ad4521a132638429722842644f48fac64eca589b1464bcc5a6aa897f2aa5845052713553c5bd0728a242969192b423410e9a97510a594a79671725145bd3b0912653d1555044f5a756c21a668308815943344c946142a092f02cc6f5849292f34e2844d90d304234b928a9981cc4c89f4f4be90d1565148f95114aa689693124218e508368ae282408ba86a12a1e5610a1434228868810f22a8ca90a15a55866885594c28594cd2945354508127c295590908ea26491121156608b951c5044ed354e44340ea5c451895142234cd1822b4304b928a2c655a6a31c1d5a731a51c8c9252aa4e515)
(k 8 29 0x929029d899272334cc9550da5c41846095528650495066a5245493040ac65f4a294329e4a49c97111a5844ca6a24a454851292e429e5ec4fa522529c98f29658caa8ab23e5089a881129284b18a31352e458cc127608146559081504a6aca0992142094a0a5204584a288526649d150852e4910c384a54f5ccc78870a14e49f89b2964f48ca2a2ac9d89eac65d452941262554a6a424b44d49918e21466985284a285314a20cbc89b17e3420eab2ac249c335191275642458104cd4f1225091a19a908519020ee968caa5214a4a4b909124e1ccbc9812a22e49f14709f4a4c10931421423b9474542a2488cd47d0d0ad1351292b44689531c0e69d94d2d61ec5c87711a26d332722b6204a112924c284a09511324ccb190a0ce4f94709517251426c811423341a5390b215ab58ab26a234d31331824884692914720426cc1050a4e564a289b4e4668b90872441d49928c594284d329507))
(br 73
(k 8 25 0x13d262a391930e4eca295333e4e4b78aa93917221a23219aa08f64ec5c83dab229e2e54d0b526c594d351c0e64c88b28a2e4489591021a65285346f11e51ca31064e5070eb11e3f84ca3e9984ac428812de2dc9925a5149c8a131c16a4ec28c912b283895945276638e510734c40d871333ac66a6a28e1cc668a99472564948c89aa1a514afa062dc469395dc25a4c88316e464244cd15a284a293921c4d472a260a324440c4342b48116e47c469215dc2e4569d61d6b98a894f28a5649098e28ada8a88c72e628c3ac818795dc5b9324cd3515151c116a89431451500cea897221c5ba2a294998428b712a28e279ca0a54cc758c70a55448a8812ca8c8698e52b421c2bb02545470673345994129a4d4529652fe20c569330e622c3c93b13e508349254e422c6392b09c92b1365b4acb02214d30a51e49da0e14741ca287910a4e4638814b431c2e4eb47d29)
(k 8 36 0x16a08696aac847a061f4991352b25c85c9022346089a95a16a9c94514312221a3a8284cd8558819774345dc3e92b2728f90e2ee4783e95931c142638ce2ee58d730cd3ac754d453d2128aa789118215c4a863a3e184358b90a35fc21c672e62063b8a12861429589928a494aa94723240813eaca6a53cb71031320a131c8686511e2ac2847d0fe1245b818eac8eb4d51f2323a9472342b45c97d2ca2558124e8a828ea892106761c2849530a264a693d296c08a78ad5943c88b1ca0fa358c124e0eb4549388b13e4e4958e55cc6695926251428c56a322e5290ad0412ca57c2ba9e49c3587912a22c8f90a2e61a44c88132a0c718b4fc7f13e51cc094b19a26aa68a38c24bc9888aa8a11a33450a722dd1f10a49d1318134e534898ad2522b260a5a2524345592b0771724a423ce52ea4f4a18cd13ea383d8ab5144fc832941d6949592ca1425b95f31e464b394d14a4b481a6641c9d941)))))
(br 117
(br 99
(br 128
(k 7 28 0x812b45a8872e64a42d41d43095a24c5d9392868f8cd0b2a525084a95914252c3b8be23e4d54d12923ea381d44fa6a2d4204a107e1022894d16e958304419510c2504aab2a2acde9a90de5642093d0ee3aa6a1f4b289307e534a39291292846694e12a2d4508ba12a29e2528f9424bc1f88f83e3944d52b2a627c29d271352b229ca688323c25e9596e1fc1514d531236424a396528228447ce520654c958872b499)
(k 8 27 0xea25211b484849152ca4ec8684ca9a21a9489eabe52d4729c7295314f4ac14e465292ec2ec53aae4d42568a83ba829780ea819632a6594b893b3169e91523c55ca3a7e1fc5a8728ba21cac88b2066050d2322149c8c111a1264f89a9563343a86694e1322d49c8831ca2e494a620a754429c752f24f49c94214e4082854d1724c4558751821fd091351352724fc8c94e5683a9291422148c8ad2ec1451547c46432847d471034c429d4d24e4c819d4710d2649fa82212a18929761769585ca6a46d67))
(br 95
(br 143
(k 7 21 0x8095a2946686129a1fd351620a50a52d495ade27c468a32ee29c5888b40c4ad2928e0a75346694e1fc3d8830aa1cc968ea4a4468871620ee264b50c214a428d309128c1fc8b4341544584886927cab09114e214348a52522d4264a31165c81d4a50b54a42447f0c222c3287d28e514428ad101286494969450ca1b43e88b10a28c30a1a2e423c244872c410e8691a314e5)
(k 8 25 0x15926a4342ac40d0d2365392109394a2024f9960eeb282350d212a392b091242504438ad3942949a94f25627c8d9534bd3523c9f2f2594a08b3aa24e4528b91565149690924a464a194727e4ad5713f0439331725c4418ab2ae40491394a38cb08a25a8d88196a464b110d2824287289f4a42944c88310e584848ab236504429212526283a89a93227c9094d1962664ac658a313e4853f0cb2362ac871336fc0ad2c5034f421a58aca1629482b462a4e3b829a589222b41f8b72521dc5189f19a1a48d10a45893895a6a40d15))
(br 144
(k 5 16 0x32ca74d42ed290a74ec4194313d14b404a19291461fca518a28e8a91949c429711275044992d)
(br 91
(k 6 20 0xcd146304a28bb26221aa78a11ca4bca093915a4f5271264245349a9612625fcb99671963955712f1968c84aa8e2124a53f)
(br 69
(k 4 7 0x932522ae8090d06e59c9f87f)
(br 160
(k 3 2 0x52a06d694f40d35)
(br 151
(k 5 11 0xac9454d4418ee53c5c87f126172a6872a8e464958a5)
(br 149
(k 5 14 0x11a07f21c1b55728e94894a8a2524049959ca396f142244a18b926a4348093d272528404a532c55d09)
(br 169
(k 0 0 0x0)
(br 147
(k 6 17 0x3ba1a25aa7899ace5ec428a694228e9f8792ae5cc9c93115a4f4304404a51422c4568b09355f4a28b92e628e4049913d21d0315926a8a91b)
(k 8 23 0x2c614a3b8478a336e69cbb8bb28e21c5145895a182204ab40c2fa8188191eb38a29394fc62c4121228a4e51915f09114c4c94710e28414ca30a120c428c119a091294bb1352b259c4292519a284a288317657c438da868534811765153d09fa1a4f49ca520e2304988528e50bb8ea234538aca7a2e69d98b4d49f91e2845a8ee28cb193d11a214668bb27e0d26088714e284c2a520a32b45d93d59c595470a5202454b3843a6a46428c931760ee538c14342b49e88d1424643b8991572940ea4343f8c12523b887132518608a532c8109a8ee4a4848a723214a2ec53a1a21a40d47151252a288093226a9ea9a0b51dcc284d5011462145093f2b4488608a74644d4bb27a08d40c9f87f1322d54d2ac9f14f06508f0a74a4988991062e64993922a3b93e0a740d3d09910413529d032b42a24fa122c4b9)))))))))))
(br 129
(br 131
(br 88
(br 95
(k 5 17 0x10d26a1c4c2893132114ba822a8a4046291b14a2d4478a6a4e11a568ab)
(br 54
(k 6 15 0x46c96a9e5f4468a7a6a439b534a6140a754499a6a7144a85d372a28434872fa2b4a0a7621aaf9390872e4434608d9176978c5)
(br 83
(k 5 12 0x3a86f21d1b12a29e3b93929a0911bc9b0914bcb581157f4ec3d84888f12a4ecab)
(br 51
(k 6 21 0x14c8109b28e2044397d1d4c12c624c508304752b428d390751745c8b192261411545055a6ac887311a0aa2c83b94a2648f)
(br 154
(k 7 21 0x11e10e5183b8b92448d846c91204698611b72362ac9c8e6ab91b15a54c5c93325a1729c81b156264c597736e458305011515c52f08f9765846dd3951415f404b78bb23ca28b923626ca089929a20499a4e2762de3b98b171204a997d21a29412a43a8a1161ac6992f1cc4c91b0de278b094115756430493ade5dc4cb365fc47d2b)
(k 8 30 0x17415c7710e47cc8aca2e45688d2721648693640aca4ac9c8488b25f4a0927126564468a115a2e48b09da1a3081dd0d16a128479651cc2b4350bb2e62e25ab6a0910ee5f49c91ec2821a3a9162281827143129e49c9693923c228aa0552ec4e45d1220d4698ad5142042d4308c10b22b43991e664c288d0a892d2b23043991e86945256ba822c5921a114a509131451c2763085bc8c899a1a2329391e5fd4d2ec9585148f0e63653920229e4b46993347c2ec478a2a4e5fc468d925e3055904354d2fab68992d4950ad11b23c9c8590f62ac21c730872045292b28a28a6986993617123cac8d312653c3b9451b22b49597f23e458de0ee2d4c293908a47c9594508125a0ea2b4808aa1845155130a4e414d1d44d86b2665e43108a1dc50916234202458730c24b45096a16a204a28a54348f045314a3))))))
(br 82
(k 7 29 0x459454855b404a39450e21cc468511365ec56d1f2de28c9d8a123c5c84597611e3b8851514344345c87b11a1cc3b96f2b64cc6686f13234c488ce09128cab0f21762443b9261412ecab92727a132a293b2721bc479210ab1cc4d4cd2ea4041dd5114527c2149097228a3c94e14e5f8808479162e45f96a29a4642455928229aa989503c93e282339021d44c89cabe132b79010ca6c85c565232202a088b18a2ed1b)
(br 76
(k 6 22 0x51a8a5bcb2871102668bf2aa19c8d90d18e11f5141154d12a1d4d9256102968308656041d4a12022a256499a6a13e18a48972122568a696a11e2fc9e8590da554a2856ae24d4869330ca2d541)
(br 98
(k 0 0 0x0)
(br 92
(k 5 15 0x5597627d7116a5cc3097f25e57c5692b17e5e49c91f)
(br 95
(k 3 2 0xac99a2d535)
(br 154
(br 162
(k 1 0 0xad)
(br 143
(k 5 22 0x284ca9a12f21749e83f2ee2accc9b52fa1a4a68b50bca9e809530912024697f19a66c95939)
(k 8 23 0x24eb099907e5d91b15614223445a762be14ea79012a65bce885da4e1742848d1d12b49792211e4bcb79332d40ea4793316a5accf83a8538bb25aaa88b0c126c4bcb549c2049310105098211e538ea055284b51364354f0811422d42a92a0e612a478a723458450afe0690f63a93b2be29a66c8087b2ec5598e176959015e4c297d2be22c5d9572aa5c45bd5127646c408912562acad12717953c4bca7961156808cd96abbb2a06098e508509761425a8609221a45582854f2362ac4d94e66c2b6ca93b29a585271ad202bf8d4a721224692b1f41f44589508f4ec1f9992a62345445d90e66cbf89b18eac84a91b047a4e11e998b50ce2842f97653cb28b09161766385392f4842ec4aaa20ea49cad0755fc9599a0d622c9595f1012ac2b23a9761614ec9c810aae5cc95b2e142bc85d8ca25449d7d21a156a98ac93d5944f4ad12d2d49f)))
(k 8 26 0x699022665449c8a681f4811953654f13e4bd41195069555270938ea364410bb0fa57cc291f10e2362eca758c2048528405aca955156b697653c8d88b0e61a44d853947554978a115a54c8692b13d31c5589f0ca6081564a8d929aa09392c25c4bc8a323e0b4228c10a12424348f9391d4a88655f414d0a153c752664343097636a56c5bcc7aaa684a694e4ac4f49f119364558656044884a8aaa426681d48156416f0fa1a4ac83ea5a4cc5593b0820eae088d2044f4d92aa2e24294d21aa0939594a28b5))))))))
(br 99
(br 154
(k 8 28 0x5d95a469421fc5d93925e29a5a83b93120428cb909f12d28c9919a959730bb564cd89794e27a5357b092a56a591b07715a57cac83b0be2d425e8f96137a5d4cb91b2844accd2ac2c614622a404874acbc93929a5644085b0ab4bc49a3e29c4e49591520214ca7ae625633993236c585395f14f30a554c59594057707f1260bc5bd73172334ac8a714f1b44ad151764d84bcaf931172564bb2965ec8d91e11e4e42b4bb256ad8655512d61a48695f2b25045d961272102a7a8a4ec5341012aeb7b2a4ed5b25e14e6c95f132136cd89f2729384eca12562de29d3119a2d4a28b915a256a886c94d2425645a8b914e73c931594549c89c91a66cb3)
(k 8 31 0x1b2276a78ab19a2053111e2845191b30a4eca283ca5a454b292506cab29e8650b21425a8b39720a629c4793e46422a4bd4f26c99053d2f0992149d94e4844f48087f2ca4946c8ea1644bc9f0a728c2acc116aa0826ca694114d1412b24b44091f264a70a7a82508a0982132afa8e2e4b7ab60fe2644696612f0fe234b31412025384c90a27c608b916a5152714d4e463c29653ca73163a94527621c29d5b0c125a21d272f2484264b32b414f28aa685154d29e519252726c95b1660813653d0a68a3264ab8c14045a8ad1724552b0751474ac6c93b29a55c4f5272325149296520256cbb))
(br 95
(br 147
(k 7 23 0x29599564b396d2c22349893928208f4049886514a9989f15b2b44283a94614a6681d5951463984c9b21b2a285289929c8c8a6899121294c505a872ab63348f2d659ca088511626ab088d14629c6ca7a1620d66c97216321c395953726846297f2be56d1b)
(br 143
(k 7 18 0x1014d4729652e25140e521cb11325c94b0e529421d6721a16265855ccb1a62b44591e10e364ab1465a87f03f22c4685c9b21b2a287521a2ae55855ace16a478398a61791ac80822b560e29594614f4acd31571624bcb1a963b8a283c91e32c1d48b11a0ee8682d47713e4c8589b210d1dcab08d33451a9a17207710e7288f116364b10d91724c84595632c1c45699a2ee5188e21a0da658b90d92aca7)
(k 8 24 0x9b364a894f55cb393d2444785892606d2c5152021e44282acd926429e214499ca5684d4b33343949f18a0e559d3308d8d32da52cac87f09ea9e5ccbf94513e4d9391b4334731392e4264ab29c15f39467067334a50b90b93643295318a27c568a511e46c4349911b1b2b38b394e162264ab10a0d91fc3892113e434478a525aa08ee06b4044793d1572828d9151361a64f93309b2ccb509e9323142ee6c85dcd95c43655911b21a5a8ad16734cb104796a514a08d319a2645189b13e2aca50b11b258c9c96b256565570b8aee9a84c8b88991b4a08589631d49c8ab0d927c5294e9f8959652024349f93d0e514e0b114e2645194b29ec589b5bca9ace2e6d589793e2ae4988b266a695b)))
(br 159
(k 6 24 0xa70488d6a597729e59c4354728a0812325384f87e55c518b12ac4596362c508b128a6ac5188f3a666ca79a321c29ca794514a2c4cb1712b472827cab4e44d52709926c53d2513d2cc514a7a56584a092f)
(br 143
(k 8 24 0x36422c5157c5d440a9a0fa8081dd573143a82b91e4f41ca2ba8e1b26594a09c238a583b8d64545691927a4aca293206b2ae5cb0e2ae0ee4b5511474bcb584318222c2645f12f25a1957731623c659561160452ac8d21c7728a16c278b9364668651fc5698729e15a4593d0911b28a8a69261328088083894a5d8439571d44bc5cd6b54c17254c770dc1824f466ad62ec9588e0d617ca994d28c146a28a60ea14240996036aae5d8993161cc5188b23d3508f13e4d4438810c5a8aa686993d06c16c3b1573646582991a2e63a96b0910ad082699572a246434c7709533480956122264b90f60da0ea4f91920251c4a9821475145c8752d6264a308c9022ac2ad330ad23c1d46d2eca714f0538bb0fc728b10a34042d480a5e22c3d8ee1042f2b58651ca5cca28a656c53496a8e32c544659454acb69191472941dc4bd4719656c999a71624648f07759d0d)
(k 8 28 0x2b46096328e4e44f9730e65fcad87912207b5cc5193b0a356c202b0a9e4e53525e1fc42832c9d8872ce53ca398531ab097d13d4848099a4641024cc8f11a5f4df94f0fe4bc398855641554f480b2a8d89aa1a2e4a28db94a14d56cac8b914a2449909f2366285350d0fe0fca39192622146294528221a4c91b14a4e45c9b214d51c5150d14a3145c8732364d4b193925e1fc8096229e1636544d93b2ce29a9896b342b797d2024641f87713543408c9f10d4bc13d585352cebf94503aa6a8d8c52e62e4bb))))))
(br 101
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 144
(k 8 30 0x4d89f1062ac4798e0eab791b17e28c1a426d4f22cd28cd24e94840a6629c4885d11a282282638bb1221145a92d5545bc285272e21ac538aba522b45c95111a24c2e25d96f2aa08b13624c5398e27c654c115a2350153c53c910c733455d3327a9a855ccaa5230449c8d8634bb58c458ab2261291f4c12da2b424c8d31c8489113533429ec08bb4cc1425d96a29e142a692f156584959552a208b2ec3a8ab256694ba9552a22b49a8c131c26a5da2616a2b56d0bb2444cd094b49513d0a115a2d43a9392a633432a5aaae695292a22349790a0cd4a4c508f31e52a0e046cbb013d4f254a993d17294a0e394a593913e4bc469a62943f8bf10a49cb9a8e4fc9d915)
(br 163
(k 5 20 0x282569ca315132561ac478bb1012dcbd93f13f29441cb11074642dd2908754c8a8a717e46cd3)
(br 82
(k 4 10 0x20e29c2794e868d90fe4fc47d2b2763945f89f)
(br 88
(k 7 22 0x8f887176af93308753c1dc73094a6a5b840a3e3649517214d4e4bf41c41d2f2964548c91b0951b22845d88396353c9785da6617e9694b12b57c8a843a361511654b5070e6494a591528a20e9a91b5542448f94e2ac2ed29202868958fe4ec9f8e5)
(br 159
(k 4 9 0x2048ca9e2b4508638c2394488814d4a08c5)
(br 114
(k 2 1 0xad534c7)
(br 79
(k 7 27 0x14109502d1651d4458ab2842545108112a228850621c4690f24e4168b919a49cb54a4a885c91a2b449cc105cd4f24e2ac849425646ca021b24c817650a52252608d927a53a0e6394b2de1ac3f8c522a1290a14e48c9591352e41e4cd15a29c4e5011824c4848a9a8a1761d4c090110a424810cd30261c9922a6383713b5bc3f8c59931dc0aca6a544a989aa0236442850a728384291a45416ca71012d64c98e1dc3587f55c59d4b10e8f8bf)
(br 91
(k 8 29 0x9785092912d1451952524e52d11a9a894ac615a4c92a838609393025945a8b956415a4597e25e564d91354ecab8438938c12ee5949eaf25c45d9132c22e4668814d4959452c64248c9390b1a9a09c94296a025c4458a795a3345c8c11354f44b4992a226a4985da8a28a95a5223e53d3b1010bb2b44c90d172ac8949550455342a9b21b255424d29235070fe454c709a86c86d0c25449e9652f24d417656d630f624c95971272544bc8caa6a3a8b51821713645a9322ce9493b31c45869a1a83886a663145387f17e55d41)
(br 99
(br 63
(k 3 3 0x8b47c6c8ab)
(br 160
(k 7 22 0x26a2aca894d2ec12aca95502b8ea9a93909aade5582d94e8088509aa9e58ca990907514eab945272b889ea761324f49d8ad4ac2a255cac9451029a92b2024e4429262a64d8930de46c429632565088b2761643685f27220cbc8a7364364c11392de4685d89695112629cb194553d2905da9e4d4468c143507)
(k 8 27 0x8082aa4acd91562ec9ca9a2ae5e44694d2a6564938a32c64f415b2ec752b29682d4754e428d850bb2e4284ab0a129e334938d911a1365c83890a204608d21630ce4e4a1136304bc88f2a253c55a8a0934ac991452a256a5221225a25a3a86d10294a021569785d8c112a554a741c1512ec9492f16553cbc8a68fa55c669611725d8690f2b88a8ab22342ed450d48b92f2584acb0e5144ecb519a9c830846aa25684b53949c4c8c115155431e2045512a24c5d84107e1e49c8b89391394b4ac8d212660840956534534990a110224c9c95f1361365a83f08a1a4538bb29a2ac4c9591f501095a3e40494a7a8388f9b258ca5a6a07747d1518d1455c4a88d90de54c4c963095404aa88d21a29d1b)))
(k 7 19 0x15a4a494a9e2aca715929a15653aae14e63d1f2362b29c94516a10e6694f282408c12aa47ca894514f0ea46ca2a6a1425a869434156478772ae334aa8851165948d1352024a52b14f2b220448965302214990958b922cbf0bf314142869b28387f))))))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x400000040106010000000000000000000000000, 0x100004b1098000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x40106000000000000000000000000000, 0x4100004b1098000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x40104000000000000000000000000000, 0x4b109a000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, true), (100, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, true), (148, false), (154, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, false), (109, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b3, b4]
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1.result

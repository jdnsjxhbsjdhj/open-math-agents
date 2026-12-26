import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 5 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000010000040014000000000000000000000000001, 0x10b0028000000000000000000000000000) :=
(br 89
(br 133
(br 107
(k 9 18 0x8691524c65ac2354a28ad1571ce928a95144e8810ea24c4b48894a1ce92a7a0a927a2092509ea922986aaba24a5694203398e50d4b0f759c5253d0f736c31d173d42422ba5daae2ae99a5607b2342a45d94210e34ca70831ea2844454922c4d85c8a91922349753c1a63048d0c124c24c9d0930da20c4392e12b454998699333d43dc50a4a31e4b9020ea2224689b0f6a787e2ba4ac4f4a89374444e84aca113a9d869852ca12d425c5489d51421cd5524524a8854893b3231d5f16f296698a4a827a85589082ea924385094a2752d4bc15aa48524a2abe46cc392d24e5a48ba7a1455a4614b4880ad62d6bfaa627a24ab58b58b51261d4ad5254b13d4ac29492a1a15f44422ca513a24c274529aa90a3e05325c25cb50e706b1261e49709e49c7b98211720429d110b5294d327c0db52c9d2662a42ac5847aa662365a8e610228a1025a9ce444528a59ea2748b08d0fa2a44387a94a15339c8b0e726cbb0f508122c3d49d1527b99e07d26c26c7912e16b3d4a9097152468468638a93d4c9064a3e22c1b4f522256834cf51762a4a508b1762a4e70971ee15a5d8c724cbf)
(br 128
(k 8 13 0x5091a2b434c5d9620da4e83c8a913a0f2ae87d07d524b512d15a19246853a3e1922a4e70c713e39c9d15d13a1645496a1f4450cb06393a2d445b0a22e49865849b322c83c9422a4a50508930b21ce0f25fab60a6a496a16a978ea0f20f24e8590e70f23a8a50c213a46815b0c55d1e41e4592d449c31d3f0b539c8f89725e509aa2a61cc4b92757d451535a45b4a2ab60b2a089fab20b694213a9e8a091a282568da2d5ad095a2e22e9f8a716ac288d8a325e2b43a8c71a61f44e8b55241467381e53d32c4391f25e2fc45cdb2a4f5)
(br 121
(k 8 13 0x14f08324e24e20c9f11e27a5a49713f15a1829ea6e8f8a78830eb1064f8bb097a861ea2d25652f11ead8b4a3e4b825d1f1962ed3745c23e758bb12625c4b5370439d62a44987a92e9f8a5849a7e8b97e286284a08bf13d142a58aba6e1423245fb0228a969ee609825a86092e1824586a83c92eac83054f23e5d84984998223c5d09714f2eccb04996a5f84dc959824fc27cbb11ebe84f4eb15d22c4b8a317616a16a6097e88849cb503296a4b88b1462ec8a92520419c568791452a4608a311f25c1f53f08d1822a4bf324e7)
(br 149
(k 7 13 0x22c4cd171412be9788d27e2045ac8b22e5bcd30d347cc706595745c9f08b17628c638932fc13c21c930a14fc6392f0339a64bc648c73d40ce508ab1264f8bf3dc3a42ae748ab9624854f14357c8f8bf11f2ba1525f98e2be246ae99318e4553f07317e19d33060a7e5dc59d4f0932fc3045f94f19227d6d3dce7)
(k 9 16 0x47c12e8f81848139c50a4a1961028fb0a65416434c114cf204f50d30e722e9291a0e628ca502ac9d33c33c2ae7b9ea4088b1261023d49289339c3d4bf0a3234334a50cf11539c2fc16a339ce1967aa4e0f20ce24cc113a22a518a119a7b8494c119a28c2c4bf14a274eb0cf156136758e71863993e11e24e73819c444eb2fc2fce71861466593e3a8c75fc46c55cb391750c59d3b0e749c9b88ba3e1511eea78a7b0e57c49c24cf714339cbf18747c26c4682f9021cc47a6e2988a8f705f9aa204e70a747c2ba73a4a60836d371374445fa5e19e5142fc50a5e564d34f42a4bf26e4b54912f43421d2147c4b47a9ee28a28aa19372ce29ec38a2a3e7384e9ea4f496a8a1b6a48e716b47cb081654526e574b0b0e11619ca145c292538bf0a792547c4cc9f08b2fce71114bc7b84091f45cc166c4ec49cbf24a17e9890d0f72ce45d4323e30e4cc2fcaf9ee0e75fd270f71a62fc6ccc395339c15954ce719667a9e21a5251f14c34c57ca10d34b48888897e97839c8115a1542e85252522e46825c738db4947d1252923a8658e7454c1634bb0a113d5748f8a90bf23e23c9315a32c14e27c5199611632ccf14223e6387597e046916c38234a312e3c89eaae13d204c114f54428cad26673a4a0888cb4dc53d2521a468b9097136548298a72a250853d252225fa2a0ea075184a30539461543390226625c6d051a5e3987d0a319e4585188b1e41d4299492ec24a4f48d2c20da2958515b5243e8479722d25098e0da0a64685fa92294ad92f156549ea1ea3dc2b2ab9ce08d1b43d4739022ae3c8a4926a788b88b92e6583c8810f717e55c8d0bf14e5484994a27e45a861521842046711719e368549851e51f514c9)))))
(br 121
(br 139
(k 8 18 0x2bc5fa1a17e928478bf50c10e5fa562862569ca3e1d69b829c5f9523dc27c8f8bf2ec2a47919133411a2c92e23e23e7b8a92e44e89f91f17e13a9e87b91b4ad0102fcbb2b447c4999a11a3dcb908d17e334a952545010e8db0e5f92d0bf39c4e8358751265f8812222851b13a1768f88f8f24b8b796309746c4453f23c55ca593f16c1e4274a710e2dcab8a591f25c23d3f3ac4f4908cd05da7a484668ea11a1b4bf0bf25a2b29a9211694f44f4cd1e4af56c1ecc31622a4e714a2367a8aca5a2841d63c95e14a2a56916d0af2942848d324a48548a157423c5a45f95e2844d85792e6d8454928f53245a85093a2d26690297849c4e93f19c0d64e91f22c29c4e89325e36c5f95e6b82e58513d564b495d09f5841d4c307513d067116a489729c2bd6116127425c5c9265a8a493d2ba4d4d512b0cb585150aca3e2e42b53d514c1)
(k 9 17 0x9a84595a3d41e44b97e16a958ac94929c534ac85fa6a54cc30ad93f2fc2fd6d28a4ecbb8f54fc9711f09f92e4981269ea3e5044595eab849461a3e504b70830bb2fd4f11f09eae65788f0af25ca7a4e1ea2bc8fa5e16a25e5189793a47c0be4e94b29e4584e91f25c2d44e8ea2bcd70a294917ea795d15e2561429e83d92617e968a992f29e5444992d47cb5054926a085089595e928a9a6a7ba361ce9f89f15e29c92ae656c39c56454d252b636c57ae697839d252fc1ae15265853aae988f758449432c54ce749c49d3f53c27e578d71eea182b29f8c91b6978a317653c29ca7a4e24ea989294f46cf509f9ae29cab8538eb29e738ab8bf1252bc2bd4f0c129e739ee15d23655cd71ee1ee738af4bd2b45413f39c39d4f0e72bd2b10146c9b82ec30d150db29d312922d453d430db2422d4f50b509f29d3749c5746193709f8af1e48d96a5f89085d96a292668bf0b50408792d5212929e85f8908bb4f4f5151302242bc8a897e14eb484999a9aa3e88828c57a9e2fc9b88a8bf12e12d2fcbb09d2bc2ed5714e15e2a4d50bf2952f04b84b9369794926e9f8a785fa7e27e28cd726e4bd2b09092b29c2bd4f25e3342ecbf1860b95652547d0d))
(br 117
(k 9 19 0x52a7a1d51724e14a50c8b93522a7b81d4a79261265292547c47c29c8b87d04ea1a4548b8ca3dc9788b936bf87b97e4f84c49f26e47c4552f0e71b68685142d29ea5ea784b57f56c2bd37097a7a56d1f45c27c938e74ec2748ba665d830a574a992f4f4b996145c1968ba4a28a8f826a4f4a747c29cc3039d5b47d4f11f50cae93325e45d114e436c24a5084e8b139c5f15e27c5f86d95f2742ec9f1523dc52cb515e738578f731c14e4088d10e9b84697e8a84992515f2953f09f98e8d827c5b94228c2049b11a16a4391b29224a57a5e13e39c61a3e1864bc1869093d2964bc57d4f47c4bcb70bb2fc09f57c52c932b617eae92f2d447c9793530c458a593f25e22d4f0c14cc27460860a9627a21cb529ce744439c8f84f95711f13aa584186993e54d4f51452caf97314b29e4f96914f5bcbb91f149514c105498246caf15723e28aa5ab62ba5dc6449ead210e19d6d1772352f45d2b0ae96a15617e9f85a9494bd1b11b11b2d49db0a4dc2fc88a4e2222947505b53f2d42952b47c47d0d0af1ce2fc17e93a223dc9b8ac92b08b2fd1f4d423e49c5291617e9988f9862564d4a751501)
(br 123
(k 9 22 0x49439c57a6e2466d82bd2354c4dd4b13926e9f83d4a095d36c9b97314239d2729e1253d43d5434bc53c285451515aca996d06db1e27e918c7a5e1527394e13eb085385b8a31823e89357454c19c932460a619ce71561025752f2d52b0a997e2a68f86da925142acf51422bc2bc4b44999e0f65f8369620cf2a48d0933043d52f2b411a568db19e4bc590a499e31c6709316e4bc6085692536c638ea11a14f1f44191e58c0cccf0c12fc9354c33c5f8f61451824990e0c124d2309707d16a499b629e2d51f0874bc25ca11252bcbb07b0cf0fa5154f08b2342952f049a7aae82bcf54cc2a4a4a826482848717e16a4951f09715652ca095d4bc2bccf35c2ac8f85252f21c5b89311f1774bd4f1532fc578a4a8295a3601743d96a47c3aaa68d85aa564d46d9331350932d52311b11f3d42a4b52ac2368f9331b66b88d8a526697833c99899a928d94114ea2a021a611626c4999e1061b63d95e07b46cbf0578a117456a5629252caca3e0795746443244685d604a112b1631532ce58d2b12e15f14291976c2895a6a8f80ce63a56256a193312e7384b8a10508da4d4408793245c8ad13a7a830a8da9e9684089f1011ec668409423245c85d05d2561ec5691aa4a8a0bf4ac8f82d49326aa485d88f8bf17d53d2b2864cce709f0da1d45248d2bcc11730a0a864cc53d1b5b49287a8a1a66ac89e96d28a9584ac5249eae650aba2965651f4bd17)
(br 115
(k 9 16 0x14928a22aae9354cc4d48a93f159524a1996133455210aea2a9d8458c329e2fca1a1a234a329cc925624c5886a95227455cbb0bb15e4ad5b0bb2ae2ba52d2b1454fc176749793044948d14264857a562ed0d125256b38548d49793049c92b4dc2aeb19390bf4ad5b45433c6492b15b27456cbb0bb2fc53c4e4b52625789e92b16a608958c11929fa22176274ad09596a2bc4355b26a80a4611614b3d49a98625648cb507a93530c1d4b50b50b54ad0131c2d4a7a4e25643430e959232d4bb09d97648c5154b0b51769594e4951f1270c752c19c6092e2ae578ad9270d70a90cf35c8b08b4fc15a459a93042746089f15a202a292ea58a598e65857ac612ea98ad87494b52452c2b55b4042b53717e9984e9330932fc979532ec10131d5b15b0ab9165f9761762c6ad93f2a4504ac899ada4e86a5592c6172ae9821575b4b793911f58d45060a8213656d592bd2308f8ce30e50c9785d8ceb183a8bb1521024e84d97e23e4998e13a17e5d82a44997e458a714527d570c11769985d9152862ae9c93316d4bcaf4ad17)
(k 9 24 0x18b4fc22c4849e9a66598711f10e53c4589f27e32c8114a14e5b92f29214a96853875284d307b33c13e6592f15a33c5151f11f5cd4318908b5049352c27a6589f84fccb14e13a4f9a647c498cf52d6b0cf13e14133caf916938508a594e13e8fac623e27e49ccf56c11a6588b126578968af23ea982052f1432fcbb047ca496152c5fa8654c1e2458be96111f5a4aea9654c5fa7e49cc303393611a2045a846982398468812744bcaf06b27c27c2748d0ce34c578f21ea1e4b08329d22fc8312699827d4b0c72743591f06b04f9026988729c27430d1f22c0ce2fc4fa964988f8b197e5d85f89f4cc29c49874a6622caf4ac27a3a49d29e2223d52f09d2bc2425788110e5d82ec8d07b2945497e14a26c978a908725e5085297e07b294af40444452ccb15e67a361760fa204478bb4bc25c9f8b110e49c528932fc0fa648791021764e9011266785d92f1424041423d52f27421cbf15e10e679ae17e1ea51464833d252a5411412564f428545624514498a114e1ea4b88f2c4514578a292e6183a89713a0f65d8b130407b49c6093f19c26c730a110e5d8af35c12e4082b4810971f425c7319e2bc9d14f0bb1ae408f61021ec15a4b8e619c6b8b719e16a5793612e13a578bb23d2f45cdb))))))
(br 109
(br 131
(br 122
(k 8 15 0x9723649ccb09730c35d2f08d986186568b123c1f4938a716e6793a32424a504d70b733c4d450d212c45089299211e4bcc328c5f856830c494611165691e08f2844e9460a130c30c4093a5389795615a67830c8f1165f83c8b714e529a616e24e4f88314a1265f84f883224116529561631f44794e27614ab1853a564049c90a22e29e3e88b1862c65393928414e3e88110a28c46cab14230cc931c6a412b26ed49252842b44589f22a25c518a899e2c83c8931429cb3214d5e430e498d70d727c348b215a1646b8699420b249d4d2042846bac209310a2ca72c286b828c8306727c4b89d12629c811270ba348408831261024395a3321263089f10242a92151164c88beaf20f29c8b686789d35c5b57930aa48458b74f43ea425a846d1704f96e4592504ba2e494c914e25e49449449a1627ca984989f29c1a41f49f25e29d4f31c4fc5396209f15626c3989314e6396a08b24a358b10b12d41aca72fca9)
(br 101
(k 7 13 0x15717e1429f8c30570a324d0f06098e53c28c22d6b18353c30d5d43c5aca09694fc29ca0a4e12528a4f86386393e6b88796e29d63058a1e67a76064a7e4b8284c349ca789396328c9ba1610e29c26c5398e27449c8b27a10e31ca3092a1e28ca299e9189295f2e63e88b2c624abcaca1575cc4992345c1525f96216f594678b153c28c53d2542c12ea28518fa1525284fcab9529291550428c35d0f09d2dc9f8bf30d1b)
(br 73
(k 9 18 0xb115f21e61a6a29421ea996a4f42866947496a284a89350608baa28428b516b53c30d4519e186a1afa14730c30ea98a9a9e4acb528a8794152442c16aa7a3627eb18b193f45c58ca295115f4fc2beb1a2a28257c6bade4e5431391690ad53cbfa362be9f8b094f27ec3aa60b7a9e22d5311b29eb089fac6878698568850732d4bf1d627c20cf70d730e5185089c8ea2fcc71434fc30cb089fb2a2d50f4ac116af85aa7e55aca27e2ac6394e27c6b95213e568b116a1432d43e98216a13e6396953c1065a91b0a125cc30a918e30431c609862ac8f0a70732d4a897e28616aa899e18e2d42d4bf18217e6182a54335c8b0c31821d258c305792d468c8b29e87aae0ba0a298653c6b8b554c25cc117ea386b55315353d3f06391617e2b5410c953c5aa3628e2fd172c613e09f2d50f10f35c304428b196a31cbf0a91421f4a74ac2fca994733c1628b8b288b0bf455410c71925385f8b199e5a8b188f13e57cb78bf30c27c678c2a8e31d4f50d730c116226a454608ad1626183a887a6a4545294f2826486494e13a31c6096a14a2a4568b533d3b)
(br 80
(k 8 18 0x13e1061a49f1ac2b822c6b2043989b1460d620c439a60e63a89d2d46b8ab1230b51a6b28a705a9a625c548d20e634d2f07324a13a5aaa627cb704d8fa4945389295664829c49cc91ae43ca2829c64a4a5490210b2144794a22e0ae1ee418fa0fa3484196a5b85386925e5581f41f553574a794324a10a538b50862a63dc938a64f98e14e14f4d44d49734c4f88f1251a68696215a28a21425d0d27425c408a492f42cb50368ea5244ea0221a5145a88f2c455c58a4a0b793a2de3a828c9d1f458a1e13a9f89f4d41e4214d313a24a4b83a83ea4a5189fa6a26a50d2715d2924d54529cc3)
(k 9 17 0x13e6386394e11229cab0c733c5044789194a1ee33c8309d13e5386b95a5b89292f0ab29ca089f3240ea9282b91216ea083a93e1121124f9166084187d03e8ea4548130c3341d4c10592c2614405451374d4a9022ccd12e588a72242a4608a192e56841855c9f58c5387d26e5a8328568ea6148a85b84589f1f456a6a081584b509f2462dc5a8cf29c9d1251ac4e87d3043a89291234c61849cc31a6538cf0b982ea4a4d4a90929523e8752fc2a4cd014e9297e548d30ea24a6084e9860c14958506119a27a60aca14e186a29274d4ad09b14329c2fc539520a613e3046b90634cf709b13e17e2b49ba1629c7510f14325c136b79811cc1863ea4e29c9d09296554cb18d31272caa199e5aa9234833cb709288914e6395225e574cd0cd2b420c748cf0fa2c6a196a054aba3e925125614c90b530c2fa4f87510e13621c518c220450cae8a9a4a13f494c70678e620c519432d4a911711629d450a312511b33ca932434a5a99a30c2a49d031887614be843a4a1463a95aa484f84790f30c29ccf15606129c156699ee12e27c590ea0f727ccf0358591142f6bc87d574792d41d45a902146648678c914e4481f4185492d4618b71562048699a14e4bc5914e2248683e88914e978612dc64833c7310650c29c4bccf34cbf0a720411229d991021e85b95d0c2a2830889102434ab2942ac6684d88b99a6790b0c92164b8978ab28c33cb513a0872d4f708f0d66184088594334c418ab29cad59422c638b50b52fc5387b0bf2ac2ac4f8bf14729c1f46388911e202494bf125324a908b14e4e8a619e22e1563e88b31c2b4bf0cf2d44e8e612508b29cad09f2a425c50c1a4cf12e4f96a16a25c2788f19213a13c47952638549530c2224938cf2fc8309f95a27c878bf10b2d4c355c85)))))
(br 135
(br 107
(k 9 17 0x2c6196a589314914f4c49282c6928d20f650a960e69585a94614a49b1216a9d9330ad10122c4ad450548a11d211286916a78458ea10d22ca50a110d16130aa7843a6e10e958508a9575351f414c2ec7b1161365185d8e62561ed4f1060692ece92d415e6794549553051937292a588094b5cc32aa594925ab18a490d2ba10627415c9353c9b84196a9d815c9b07d22428c8705724d2b0cb182152498a10932b42a4bf0972ec25cb516e12b24caf0890fa51a6626e0794dc2ece92d44ad3308121c694dc44a6a26e2d4a9126b08b0895a66a488b13f25a4ac24c99b5ea785d8518932a422ca54041a4408750892bc2bcc90932950d24aa9aca11758c13a204732d41365a84acb528a39aa62929282565a8fa2b458d251125188696724a99a5e0a90a109b4dcb512629453d451454955309b94220c988cb60c2945088b13a09b494cb0932fc494c107310e20cb558c304284498a52a45f8b512b2ed3342c4ec8a93f28a13a28456a6a26aa484e84394209d28c568c124c42c4549d1264da5613a808858508ad2ed2504096e13a518c9434c3)
(br 101
(k 8 16 0x25a3e88b2943a84983e91215e589374d446c4582a537256528c3126429150894944d411624d352664f90b12b04f8b74dd3315d22c1263e93353d651472ba8a84e8a309d2bcc30cf0b719e44a4a29842857a2e2dc434c35940d6b295a4e8cd2561ac58ccf1264056526254815ea493a3a8869422c415a2dc5789993e4e88690122c49cb491222249a6a1622bc44857895a2e4e8868b130d1506795e0d627c33cb129e54a4a3480cf22c5d08b51d311632ca4cc5b85496280899a2e13a6181ec1e4b113e22433d0b2a46688598e928638b74ad4509d05791230c4e8ca2565889303e9262b431c9d1129a84c44b8931129a899a6e20475099a6e30d150478fa1d44486b494c1)
(br 95
(k 8 20 0x1524f99e25c28a8d9512ec2ec33c5d9525289caf24fd7f11e2a614abf9d22162ed8b13f5b42b26792b5cc46ca593927e51567181256b08548792161632a4cf0b534c544bb4dc34c4fc99b5ea782a55303595233d170c280aca25e2ed0d06119211627e4f88724e548308bb2d454c3da8a12e09f1f4cf13611b08b58ca988da666784188b2c6859520fa2a63cc999525d84d81ed1b1a65d8ea04797621ca93044484388d99e2145d88911e568d2a4823cad1761a65288b98e15a6089b89b116294b513306522c584b5080976a795296845ca389898eb98988c355c224528b14042949889895a3045aa9e16545c30d5710e9583027496a1172b46119222460a924981a53104b8c28d2428b526a5683493625e3c89784b84790a22c3c8d24f8c901ad372d4989828882b4548870bb23d1708697652812ea982990a5da4a30c5a80ea478f21ecb1153246458528b51354c49590d24c43448d25224af)
(k 9 14 0x2021d22990d08693a2a45882983d9760ca3487522c8baca0bb434c114a0a48ba51c96a0228e988935145fca990b0bb0bb54d490bb27eb2891aae112112a38f71532ecaf0531762c42c4af18251a4a18e638c928a2dc588a48ea80899885434514a50932d431ca28af4c4594214892161a44cc7b95e0b298257962929361920c921450a4a15e3287995a14255c1a4bb614608b11f42a4648c116214654d255954f12f294494494bb1622b4610588c61cc5d90b45c1922d46385a9a65088931c9982995a0fa274b70610791d4b52141d48a84e96a888142b28a3aa62992f2bc0e62626996a33c15e6795215e5685096e2c46909d04cd53594651334948a8b13049b1250578b7674334649e61114ccc10c14bc9b13342c0a6ac85245496a4d8298f31f461426ca157434c60a66a993b1ad370c103a9a62c4284f71824f85096e16e275110f724c07d2a4851312d434c0ae519ee274a103396a30ca99261312d51131c2b49f3dc698c117630c8b8670930a12ec618339362744f8a331c572764042ec691861463a88902f0b6534549620b12a6509ee27cb720c1268b9250932d4588892bc22e2d49995e126608498730c14cc928c90fa4f82d48734c22e5786990e5d85084393e61834c870a126c498c30c32bc59c7486913114c13e3ea5e1366096a24a45c890349424198e102224284b19060fa20c2d4a14444ec850892bc58c6190e2a225ea695326c0a6508c3514b71ad2b))))
(br 133
(br 107
(k 8 16 0x4554310624c4b93329c50cf726625ca792618e4084790e24a4f88b2a44cccf09f0c709b32c418932945848111212e2a4a104f95213e5293a0f52a43d8890ea0a94dc730408ea4e95a64820d1b14331c9984f9162863a8891265f84e8ad24e22c5f89730c4b4164930831160ba0da2a87523c3e895a5e5083a84994a1427a9121ea0c323c3287d1a4448810f52844993a06d23c1b49d0a52242fc8b10217e498459425689684388f3d4408a1126549760ca4542a49f12d1961a4498892b423c4f89713d274750cb152929821421022844d87b4bc2846145094f54c9393e0812b44588327a6784d8971165f8a489bb0a96829c4b99e102978a497e15a5489f3d42864b84090626e3e84193e1025689b9361761d4a1444b5)
(br 95
(k 8 14 0x3494e176b384ba8a2cac385d825cbb16331c75a8614e1364ba662ce53cd30b115a61a5e2621526088f152b38872b44b8a498e15231cc908b192152568b114a8084c4c7152222b3a569f84b88b1313d4b292d05a9651f42d4850ea22549085162868194538ad22c528b38cb25d3d49c58c80858d4f3d44bd0d27a16521456a862ca13d595a914322c9306990a9589991b27e31ccb14127a968609011061d411b25c499765a92b0a932422c4b9672862362ecb191e56a928b8324eb101246638999762665689992e2fe2ed430b10b14ac478a534d37)
(k 9 15 0x55cc313f0c953c9b0d606091e236a7a864182f89fa02286a788f32c325370648a197647875a9e4cc698648bb2c693856927093a8a6492b4fc18c6192714f28c6992b4bca70b39864f84bc45c9b0a711e9f99212f45c29d5f2ae3322a53f404035992538c14fc0a33246994e4052f59c3d423c60992202146979231a6538b504e91e5da6e1454fccb0a714b26c26e4485fd3726c97a8624a6584d892a6e29c659ea4f84d84d9630a7574a08c30c12d53f22e0a329c61c9b4bd2b31c11e2ed4f09e9466489797653b1611e298698d627c0c11a62c54f192479060a353c9b1230bb25c4384798e27c33448c8f2b4bf91ea7a9e5bc5f2ec23cb116a27c54ccd0933048304f8852ec568b52922c6638c912f4b4a750c23c3465195314114ea197629e1461cd8b28614e3d453324324a98d619a3049b4dc2b45a8c11262d66989b09b94e26ca98608c920c698b39464f92f053afe28ca993753d2b3dc1a648c8f1060a523c23ca9324588b522205a906b38a918e162808338972662ce5195a1ea6484bca3266bf94e16a29e2ae4d82b4b529c28c7b89b14e2d565214116808ad1069688a8b544415a418bb14a2c4f503494f19245c9d12d2a4514a50bb2b45891ea1863831c478972044f84294a648b116a0a93244b4ad29c2864b8d340450cbb4dc12e538a502b49750c25d33246548a332ccf)))
(br 141
(br 107
(k 9 18 0x3046384792519e5d8b509716a578568b514a5f89287d114328458ca8fa7a9522bc448a31252841f425cbf15e2845196a07b45c5a93a1212bca562415227423d4d3d419eab97f2ce2e6ae94305d94a0a56bd4719ea791619e25a2225d8f52fc9f84e95e5a8ab92d29e998578cf29692aa61572565b87522c5a8ad06b274678fa5288304e9964085294f24a4786586599e4447a90e182274751144cc8909d1121166581991e2965181842944f16aa79061125f89f9561162744495e2b8324558af0ea2d45b8ae15e0ae4797650823c11e5d8cf1f417e4584595625c652a45786786792e5a8890971822a45a95a16e0752ed2516a508478ab1162bc2d4cf274691010cf29e14a2848b16a5bd3d0a1296928358a7ae65783a823cbb2b4528579125f8f6b2852d1708f2962bd4f0ad152294bf15629e4b82853129e2e69e8f5097204292408408fa4e96a29228a80a669782bca493a24216e23c4399505f88322c58c8f494a90b52748a8d22ca448a5117256574a48a7a8a2565949d0a34948a996a085084793a28cb788313d1ea4b847a5e2fcc3)
(k 9 19 0xbb0bb28e639531621263d4639ee15f51c31c61a2e2ca18e28d5f1622ca57c608c925cf717c1a4a08808d224cbb12e11618cb70a29762149d16207b494ad14a6784b8d316e9f8af06cd5328ab983cc532a65cd87145504a584192e1760812ed3d09333c515531a415e929827b8202b28fa3d52f14519e324638af15f24c5149188358c514f30ad5cc3cd2f1650af494c145c29e22ccf04e97632432451ca922c608ad3dc20c4047b45c24a3d4a92c40d2928851620a945c58a2aa08498bb18e18ea398628a33ca550c8f017ca99eea785095e4fc2bd2f14f0832849785095e2a657c518ab14a21c578a98a32245f31d2b08b11e53c9382150128e11c45c4e8b148c5595e05cd412dc142579863042a4c909d28224cad45c9714114129e50d470a2a8295845d015941a56331c2a4156929155042b480856956b28569012c4cf32c1960e657912075034a2e21cbb23c2148b99e11e1d49a912568578f52c45a82bd3f06d112215170af3241e43a88b2d45588b88b8da5885798e49824c12630a8e08b1f44f4988ea33c691e65a83a83c9ea1b4498892c40751649307519e0e6498d21ea588309125681d4458d230c1d4610f2225010af0ad304c925c49410e67867a2e2dc8f067a2e22e47a020fa5883d8612240d221444a7e202588b188949c24a348f510a5d8a185da4640445c438e61566499e4595212754c45c7b16209faca8b8a58f54945894107b55c2152d05f24d871650a932c968935140fa4c4a924a5583d88f15e9784ac8515e24cb5294bf))
(br 139
(br 151
(k 8 14 0x3d8428a19761e42ecf30bb1f497097224bf13a2842ec579ae18e2bc958c63cc9d17634c618638f71761e6578f60f31ec6190a1765086486992d15e3d44aca12142bc7a92b27a4e8d61014cc798929452da5243cd6550c9729c2bc5bc6798e25d731ee3989593d15a69829cc712e618eb169169322b29490c9565430ac94f2bcb79571d626e50c970c13dcf305fa922caa1a664d84fd431822bc7b89b8e617e618bb1d619a29c324af0af2fc4dcbb3cc8f)
(br 107
(k 7 14 0x5697631c9383d92b27e49c15ea393907b5256328ac4860819e5a8a10f52a48b18224d890508a9624a198ea593305cc2b5434fc8b12758c5cc49d432bc24d2b08b17e1066789305b99e4e84e982a58b9853d7352cb18204a712667d4331c58c49d432ec2dc4985f97612657a66b284793a3045a858c8b33c2fc9352c638b995e4ac5d8638679522c65d927127524224af50c1265da66a084e8c111609d22c8f1762fcc3)
(br 96
(k 6 9 0x20c970a931c5b8933dcc929e4b84395a2c45f09b1d224c2c54315a9f81d48915a5785d88909e952458b10f31924d84587524cbf16314951c2bcf71632ec49888a2a5148f)
(br 52
(k 9 18 0x19e2022a44d4ad142578358cf2ec2c65d8af23c33c2bc9b1065a8548bb11229c5786995a5f83e82bd372564e83e89d11e5b83cc9d32c16e3a89d15e2ecc719e2fc11e5d87b8bb33c29cd30a292e5f89995706d4e4b19272bcad0cb0ad23c5b85694929c4499a06b0bb59c2b54329c33c831672864d85d88b15a25c678932fc59ca18b214e31c5f9d218e2dc5d9425a8404c710e18e498cd0ad24a4049593d1265786396a14e28480893ac24f4b70458d623cbb08b0798f62b42c94e4045b97e16350ccf2a5650752c6638d314e10d274cb2ce29e9596e0b191ea792b2ec494434a493d274b3850a56578bf0478972fc53c91835a5617eb397629615e538bf33c12eb38a132cad0ad1962ca5154f33449424a79a922ca5253d0bf4ac176b392b0bb1962fc6793f1f452c3d5231e647ac233a2967aa020c73d4a12a40f529253ace2ce1f4bf0bf3a459c5f8e94ac1ec4d8f515e4aca12d58902bc8f2ec6989b1261232865d84795e15a2ec6b0af10d2dc9b2743d4b28fa13a25613a7a96e32c5f8af224594a299a17633c3a4930a49364e96a0b1a921765fa4a2c223d3709b4ac2c2b2a8610e196928b22c2498ce945404a950428427a578b093d50ca713607510a5790132c4fc32caf11e5682b4af1429589596a14e24c4b97e6185692d09e8bf22ccb1653d43d50108b224508224b708929c3d4a10f52fd691352ca27ab495e2ce19629c41a7a435270a29122b47490133cb1)
(k 8 13 0x17e356548499433dc1eca10bf4b43345d84597e5885f85f926444509a60ad2244286187532449cb494a1e624e998932a45895e15e284192679650cf2c461858a7e4d83d42f8c350cb39062ae2dc2c4f30f31ecb1857a560f60891ecaf126a185889715a6197e11e25c67823cb119e1762c46390615e3d84d986a18282678b195e30d4359c17d2b0f329454a8214a678891262862b8b99650f34b47a9622865cc9b8929e63d8499865f84ec381965887b18650825d8b0cea9633a91a9e47811647b16494bf12527a53cb1ace1412fc284b11869585685d8f60f617c5a53f1426382a56523c15a3d99e14a1ecbf09d1ea284b10810f6a48af93f17e524c350d45)))))
(k 9 14 0x2ba3e8b527c22a4f9865052b1212fca78304305574ac5794f17e86817e9593b12512329c9995e8a826cb70af2465388f0a995e4acbf4353708884454331d2b4fc4ec3045f8638b71762fc60a9e8685f8418bb4c51110d4dd2705489d276136888a315e9590111e9786588f04d92e978434b753c43423d1551c5d92f16232c64a1a2568a851a225382d5111434553f04ba2a0b2a6e99a2214a8685789ba229185d90d246a789b92351c12512e578f52628a817642957294324af12d2c460a1a9797e04ea2a2bc868519822d52f22212e484304399215fc579530c115e868608b544427c3052f26e51a666b82747a99613129c29c2bcf532ca182eca794e35d37445273cc0fa0fa7a93107d04f95295aba1761ea9393f15e4bc27d3709313108350c4c49b27c5752f15e9585784388113e7a9ae5a8a185aac655c7a9761469d82a47b2bc668448f53253706919527c5fd2f09f2a4518af4ac5894e1521764ac9f2865a842a5e0b52152b5942a44f8a927c4785499e42aae26e4ac538b50a928d3b12f2243d433c8f2c40cf2a56716a5781e4af112668958a330525454f7))))))
(br 99
(br 117
(br 128
(k 7 15 0xea0c923647cc95948913a458a90ab10d1f45494a17ea283e87b88b28454aba08514a44846c85aca2bca913a20e575455042744f8ab0af22c53ca54d442c114ab12628a4fc5590d294214a929c0f29a8508a71d43e9861d21f4478a115d12f2ba4287d1645f410a308498eab2a920451d2428a513a1658509c93d2b24b46656513d2bc418b23c8838358831268d8b2a3e5481e51106117e8f8a94d4b5)
(br 163
(k 8 15 0x958af674a295b27a16ea789e996508a78af4dc2966992314524c5ad492da2566195947c2bc5086094e24c4e8c295d2925a849a6a7485786986190624d2b14353c53c28457a7a29e958579d22b69f92f26c20c4f4c324a53c35a3e1522bccb46c26aa192f1434c450ccb0c316a26a9891729e5752b0b514216ac28a51962e44f46a8c329c5244f5792d29aa3e8888f85aae654c3188da8634c46d232fc13e7b95b29e3349782849f17e2bc24c50a9ece827ca117e2bd2505f90e2b2928a713e30c97a8608516a57ca789d09f5152b0852fc9b92f135272579d20b518624ca789d4ad3145453c27d4309f0a720c928a51568f85392623e22c92941126b99370a5926565171272c2618a08832421d22749098612130c4fa8695830ca70c124c548b715613a458a788326c152ac95e1565f8a548d0d)
(k 9 18 0x14b0bf23e9f8e653ca5ae64bc22427eb9a0e9d90b0bf54c54c8389b29e32c6314f23e1ee54d0710742c930a50e626c40911106a1829ce906b4bc4198624e50ca993b17e22e968f712742c1cc18d434dc50c45d534bc4f46197347c23c276618aba465cd1f25e22e4d84e91f32c7b8bf09d15d3dc9692f2a69bb365d84bd1708b0fa5f8e90b997e92814c8f0a124a4189353c20c2a6428fa284b99250a6242504930af13a1acc341c5ac91891a2e24c494485731451569e9868f841c4594120c5cc8aa2e10623c4d83a54112114a4d47d41c0c2c19354f4930890ab20c5da4a23e5049285791f4f44949a8a114aa7a46165524b092529624a4d53d11f5cc2bab293524a4f55b30da92862f217e7488b8418931f50726e09345ca2a3e1165054314322e42d2512f14142c42d25049a9e2924da2e13b5043dc608e62bc1f49309321629a0ea984950727a09341d4914947cc35fcc908705f91627417e74911196439a613e21c648ad9ce1125b9362ec45ca703589f1366986996eb983c8c115309b45c5b9ee16a6988b0d321c4848b94e3983dc4b05714b27d1709f34c1ee4f91f2424453b10e41890854d2516a738a9a5e29c53c908e7115494a0a76a1839c9f9362de578730a78ae41857a3e2fc2bc8891f21c4f4a748c27c2424f91613e5a827a9e16a5789d9231ce8f85144193e0d68f90713d0d65786487495e5143249f26c21ccb45c47ca58b99233dc6689da4257ca724c0ea5784392113d20c13e4fc8f8d6a593a2960d652c4f93a4bc9097209d13e8a89309347c5d94224226a1e49093a539869584dca7a2a14f1252bd1511615e61a5647c4f44448fa5649824d1113e1425589e9865387b8a70a70d308d2a67b8af4ad9d14549426c8f0a79421a697a7a26a2145a8a73a455c9e8c2a8a19d5cd4f1868fa2e14223e2e67492127a49830d5f22e0934fd3b29c2ac5c89312f284d3092a7654c5394f13b574f741d39)))
(br 123
(br 105
(k 8 12 0x4589794247c47c4788b95328422d072dc22c9294621e116838d711e1428b89b29449450d172fc5b99e46a4a48c9091f22c8f94914923ea98a9a9e4ed0f12521e8584d88323e272a1826d4323e116508ce8b9720ab47c9d8933042ee4ec4ed5f06945c931072ac2ad2f12f0a4a6e8785255d4ac83a1611a20c9f29c47c27cd717e26d4b25a28445d1521e11752d1f11f4ec830a11472ba14c349062048508309f35c54c42d3d28420cbf13d12653abe26a4ac156308854fc454b1a420ab4ac48c931ae53d5d41c4842856f08fa0242d4b069142ae867855aa62e485524b5)
(br 133
(k 8 13 0xc91172565492113d5740d6bf89b08b9364ad432ce10f54c499ae2b828d5d2a69b8a14ac22cd70d7256b386b9414c428c918559ae928a98bf1ae9b85184982f9465f8d750c5045f85f92550c458d723c45c27d6305da86bf8739652ae9589ba1e24a6b822cf52464956726c6d10f2860a32fd63035ac650d7f0a74dc16aa989daba484d757c13e9593f2be12619224cd70ab13124d2b58c2fd830d71164ac47aa616543ca31631aeb38609410c9aba538b54dc2ec3d424cbf12558d7f0930b5204d71413245f52b50d4904bd3b28c5f54324617d2be4fac62862842fc9f24c1531f55d05594e48c930bf0ab1f5413241265f8ab35d07)
(k 9 16 0x2ee28c41897a7617e39cae93b20cb58a35cd1513b47c29c5f92658c0bf1f515116a988a87aa8229c458a98832d5210ceaba404256ae89da0e29d0f2820e75752509b2762a695a2a15e43cc1064a0e0af2ee83a564042ce4955725a2bc8f88b2fcab48c256418418d624a2251f08935c15e9294208b14c9188313b33c7d04189358cbf14f05ba9e1265f96b4ac9192f0bf1635249095d0bf59c50496a9e28695a8e0e758c2d48b94724c41d2343c1475254f25e292bf8ab96341c53d170cf50c21e2fc934ad010ab25e6b9362425249a9411ce25622c17ea792b0a5504504ab604850a14945245282fd2b29e4bd650854ec738c10b715650aba24a35ca183ea5628613b1f55d11410a3e83e9424b449a9e10a495410f5184a90d70e751d1528d1b11514e8a95f11e11e9d9494dc28d2f23e13b09f4dd5d26a59d0f2c622a43c8f887a9e35d530bf27a8b813645ccf1731ce5f91f20291a8607d13eae8ae97e29c58c5044d9268b88b90617e4dc45ce753c20ca18ae94658d250c3a8a8f82fd1729a23ea295d0ab4545156f48c5745a94f48428c5cc51a9248c2e64ed5d54c594aea720fa20ca4a9a0b722c54c5312629c2dd235150f4ac23c26d0f0a31265cc24d4f1732ce53c9b2fc2a45287393622e6785f91ea187397314543c28d2f4ac1ecd71432d60daa9a3e0cf14cb98cf23ea792b21e499631ce30e5cca3a8628624cbf05faa624cab07d2c64949784ed651aaae946a481ec4988b2fc28c5f57c204468b719229e45ca0885085494a90a92d423e54926172a282988ba8a4e8574e70c624c47cb728447cab0ab35c8346cbb)))
(br 115
(k 9 20 0x5041392bd2526c0cf2763e88b20d4f15b1369b8499152025fa461412624945056328c51c499630bba4a3d42bc3a949106a3931075106b18b90f63245b8a14943a8b512614b24d3143d5b26c0ea4d827459c8954c830b51172bc26d3f09b2fc930578bf24d634ac45c418af25651c5184d85c99e9284996aa191f46c58c49d4326e1262861068fac619c4849d0e913a87a56136136468b50bf2a44e851a1e284a782fa3e11f1428b8a1887a5647c8b95d17e3e8508b722c26c50a4a41a4605f20c1493a43a4a28cf3349eab628a2f895a5e4d85250f25eb3826c750831464687b10e172498a496a2ac2bab39525f89585a8a92fc28d2522e28e67a861068fa365d820d1b050b364ec58c8f0b496727e8db0654d3d0f552c91820c33d1b25e4fc9b11f3d55b11f5cc2364bc5152327e4d91f1252420832e450a6a9e88f89b11e28cf550c20c1d219cbb0691ac5b87528430413a2f96a2ec8705c8832745d91a27e23e4e92613a22a5095e23e23e5d86b2ac52ca497f06710f1ad2f1064da56618929430558d68f92b04792513e43c43d5d26c9584988b47c26cb56843244989e9252825188b9362ac45c3d47d2a45a97e0531ac5f94312b24c23e499430891cc8f0a097e11e92946af85195b16a22c54c5196724a1012d45d92550c879361252251f1634ac27c648448c128c5c8184752d45497ea4a1628a11222aa795204991629eb19761d25b8ab2841263e83ea9228c4193a21646ca58ae95229e458a61522924e84e916308a782855d152b1850a3622c48c9d5e420c274a909d52541115116504c109f11a28443d0b0a12ed2509d08d11f24c1848f0fa204a908917620c9f09317622ca10a92fc2a4c145ccb)
(br 131
(br 133
(k 8 15 0x4eca4ab25acc309d27ec18aeaa60b90b628c6690217229c54823982ac84bc5b29456450ca52fd6305f8a32bab1855d634849308b0a5246204a713f26c28c5285f840ac617e918a329c4fc9b12c29c4bca113628cc32a45a9412ba48c9088fabe08b29c5297e0ea5192605b242334810c357c28ca50a32fc0ea5f93b14228c930a34dc9f08118627c5292312655a56085142a18b194154c8f93b61caf89717e498b18539263d89b8e62864f4a091f48c1795755314e282919562ba5245252526e4f4a184e85f90a24d4128c61c9f85187925c97829c518ea9e85095621a9d892825ca3156b2a92136a092330cc90a093622c25d5f0a992e25e6991e1531acab12f12f34c55ace1564f8ab88f24c2d46585aa92908648a51265f9ae13a284528b296a14a6145142858529c2cac296a2c8558939462fc5aa920792845189319219244aba15629447c7b19614a518932a501)
(br 105
(k 8 13 0x2d6a195d23e56ca28678428a154c5c82849314e52a7246c2d68b84985593a126b593954c30c4995356c1ec4fcc346cd70c32ba91822c57892845a9e15e53cb556d5309d12628453ad625e33c9b13932c28d1b43c0ba3a4368919465086115d09316e508a714625c448f216a428748610974f45193a80847c932d4a092554c5382acb50ab504928a757c4f45fa2e0a72ad2f0a116347c484af48c2c68b8484832d44596e0ea13627a5088d24c5388f98214e47cb909eade4549d30d2b)
(k 9 16 0x146494890e915f4845f8a30934ec61d7709294697ae615e2742d51f0bf24d530608e624c8694e14e15d19e458c393529d3b28208529caf0891394ed2504694e11a459420a14ac8f8af0a74041d2678a74e42bcbf2ad2303f1425144e55704e8a725e4fcab13e95857ac650c9b10f04b8c68b843d3b28c8b8b72761d49588e22e5f82955d16a879260af26c5749ea0227687a462762dc2fc498a4a1e2bc9b20c56c43c9327645c26cb723e4585788f085246404879366789584495e15e808324e933c24d3f0b52028f8649011265f88f8831532bc20cbf2ee28cd72ad1b15f09f0b724c5dc1f453abe55a5609d20c59c4e8a758c58d3d0a724c0fa4f844a4a53c574a728d3b0d70cd4ad1708d07b1066692110f2fc234514bf4ac8085091f2f29e8469252825182fd6308d2bc58c934e52332c14e33d7309d4042bc930cd1d2484a094555c878ad93d28a28a55a3e2c6136136b1864864a7e49c6b09322d6b1ae40414648d0112f25cafab62c24d5390c10834e49185789d1162d501083192b18975ed431271460d6214790a113f26a4e8cd4542744349299252427c6490248c3343a49f05193a284c92729a94e2c64e420c9c9722748799e2c22ae58ce927e1ac9e88a94649a7609f16320c930749265089790f2464d81d2418ab2845185a93616a49a021464bc6692129c20c5392f14643cb905ba4225e4288794613f2865b52f28a8a93a9584992315f21e5185b53f09d47c57a4223e2bce919a2ba145574a113a808cf46cc3)))
(br 133
(k 9 18 0x95893852a7ea08594a2a8280824d4114a4f8af937494292928525252fd0f13b26e2563c466a7e28c15295a7a1764ad2116312626e49ca3182a483c89f8a2a1eb19373323055d10f494a713d0a924c5f89f15717f50cbb21e4ad1711f0a632c17225e508d657c22c5f13e0bb8ce9794e11613e978872fc5151712128a30d1f4ac4bc8685a8bf14e4fd674dc2560a14aca4ace358891491492769794e14e658514a50872d4bf23e8789583a8a329c6585a90a1424786183c94e0c25a93a2245fa026984bcf512f4f422d451631925fc530c356c2145289f842a2e6488b97627c4c50f0bb292b389f94913a4b53726c50c50c7a99248c618d30a9123324671012ceb18449252622769ba1e2864dc9f29c1a622c8b91230c34c45c61a7a4786994327a53859d2f17614e808c93d51f33c4bc4845490d1434547aad22fc45caeb0a28652d612fa126b493b2a6186a685f93d594326b4ada8f95d0bf5bc4f89ea4e2964ed0f09f59c21c4d86994e1ec5d8ab4bc5712f14b14b4955308b1421169e8e608b5ad4312534c47c930bb17e3044e89f1722851708119224c7d0a117252cc31b430a58424d0d2baa588fa4215d4852b0b59a630c889434bc614a98a5ace7a845d8512723c49d672560a72d4478a548422235aba11e34d2f0c99a6484a18659522ba618be9e8498444499164f8a91565fabe09f5ac2e9110752ca4941362e88f92643843ac211e7aa962ae11258424cf552d9107a9610baa5b0613a3048d85aa5a08121cc30b592547ca0ac623e21cd306aa3e49a7a1361927a8d311217734d2b2869785484f9822e41f43a96a16a6997e1aa5f521524d7)
(k 9 17 0x56c6a94e27609284584295e748a52624dab66794f16a8d822c6b92511e20d5b23e2fca783a54f11629d3b0874ac91976097849a92958a592b584d70a59aebf80936ac97a566bae620c4784bd2b29c26c9585094e48d6723e61852c4492b29e498e932c2244584594209f2840672e48d0ea9192b29c146539aa1262243084ad2f29c2465397e11615e53a9e5282243a8815bc4688b30427c45861274136b38978b793a9591f30c26c53c4dab224a9784044e90e29c49a561361e44f83494229c4e9d212623c3d92f09b21c5383c93e294bf2d4d30a70a49262844e52b11222a4e8cb14e7487484daa69b90d04e88726e2d290a861521522745292613a41a9609d4ac9797610e2e643c6305a8a92fc26d0f11e2bc830a513a2bc7b10f17e2bc8b0508a910221c8314b5cccb46c2bc6712627c1748b06b1ec4d85797e5284f93d30429c4089e94a5c84596a0f227c4489d14a13a5c8cb21c21c4fc9c83f3a43384e8a74bc8d85a82e94ea584f44694e274cb284d335c2842b613aa1a7a296b98274bb16a4d85a9433d450c46c870274672052f1d2959ae61812648c97936ad88333d17))))))
(br 84
(br 117
(k 9 17 0x3cc2dc5788b92121a41c9f19445c83a8e05baca32a561e615e4349594e14e41821ca72ec20c458868a3a0e5393e9a84ecbb0bb2dc29c5d95e28e29c45cbb47d250f726e41c304a727214e27d471460b211e24c3587d14e4f96e16a26e5ba020891ac22c22cb710d23e4988911a538a110626c51a56668434832bc4489b142998b513e1828b8588ab22c15e418458f724c21cb51620ca6089f0b51eca7029d0d25e45d4f26214e43498a5623c9c96e1492567b8b71152745791f11f43447d172ecd511f20e10645c4548f24a5781acaf22e5082bc8312523c27a8b9425d84f82950726a4948f95625c738fa0e741c0d64952b28445c8f2dcc910d1211334349d10d22c6084ac939334353f1154dc25653ca712e494224958a5a9e4fa3e2024ac8fa3624211a5893d2bc1925b90110129c25c3053327c5788d8c115e4186094683829c9d0f24fc27c4e94f13721a9f89f9424f4b708f94e434c10f31922ec8f13d11a27a3c8adab257847c890fa23cb145ccb042887192a487b82ea5620e60895a36434e711b1826585395e0ba42c1f5350ab2464d43d8ca1625a842d4526a2d49f08705d29c21d231562244f90a2026491629427c434bb1e6574a9841d4723613e858bb52423679a7e4e420e4f923286958c94944fc3e85a8d629c4190d0b54ac9a834834a020f3494f752422c8911f14729c448a516c1ec449011e66589c93513e48c27d4709f224649ce66841ccb065a3680842aae2ca0f2658f745414e42845a0286829c4590a0fa4ac8691223ce72dcbf)
(br 121
(br 107
(k 7 16 0x86846c3983592e9f8479162361169f8f20f222e4593f10b49c4fc9710e4f8434c125a4fc4785d45c8b236a789590d22a51a9647c57821c559153245c83e93315e5286494214e9285396a978979331412ba95836a9250c4cc8b9432949b86aa3e4d445cf50a716e5aa4208096e8d8a312e2bcbf11b11b24aa48b994b454648a496a12b35452aa629e9a892a7e26e2bd2110b2fc53c928ab47cf7)
(k 9 16 0x1ee29e1951f0a7a3e6485ccf7256418419122b51f041a3e4988f95e256a799a23e9b85889a864aca8788f93e53822d0f12529e3253f2422b68b8a726e47813e4da2e2dc7b84d847a4a878a18d613e21e478b74dc25e4846a92516a47a3e2ba09f5248f90f3dc23e7ba2e0a14dc4c50f4bc214a321a26e3d491a425397616e25622caf21e11716a6694323c2565b8b547c334334af1464d84397610f4d44d4c122a1ea305172421368685782e4c13dc99a5611f3dc968b113b2d44e8c113b2bc50886a1e21a459aa539ce17f1315a50f2664fc224af08fa6a4c4ae91749c6082851721a26e21a6094f2628788794921a24e1cd171ac2dca4a7e0f245c8f52c45c4d4b70a74349f89704fcb70c129d0f52c1e48f15e2e8bc84490126e8b82251750c29e9fa3e4c443d5d05343422d2b11749cb113722e2669f89ba4e2bc45cbca3e11f45c8b48423e4589721e08b27c0d64ba1e6082ac4c4b71ce9988f1169f82350f08d2d28b88fa4e5799a6583dd2b1314cc4c51b1ea4044fd0d0b2a6648d3711b47c0f24b865a7e0e68d8a71613dd17097029caf10a86a5e2927b89593f46c5cc91a3e1654348fa6e27e23e524f71491ee5d8b193f2bc3d45948f46d1749430447d1b0234c132c2d86925c13e1ece723e23e524831367b8a31172bccd0cea5a08932d3527e26a9884d48716a26e0e49f11aa489f84285da364fc234f75244fccb1494c42ec588a494e57a4a15324a29c8711a0a7225350a78b94d45288d27c2d4494894fd1f046a4a2a62dc468c959453c65a2a1129a84cd2f2944542bca52c50d43cbf))
(br 115
(br 101
(k 8 17 0x8792628c4348593758c42d4320e20e918bb4d53120e5248088399e2247d1075146a8448790a3976224bf1464286a8a38fa308b190b1632568788a98210a48d3f29d5d14b135246256418539468789aa2a0fa8584ad1548448d0709307d48c839434fc58c9594b0cd43d4953c2fa9f90d13f292b288b0851126a89fa8aa085250f0a342c28ca4a0e04ba1eb3a3623614683aba29207359d0726e9088d866a1e2fd2b10f0e61562fc610cd2424b8cf14e9fa6621656c43c4547a90f52c20d1b60c9583483c9ae304ad89e92b20d7313f0b119c6084097617e28a64a36a1843d5b13d2b6ae97d2b2304644478a15152308d0bf27ea185748d1f46792709313e6b8a14cd17)
(k 9 17 0x22c61d0d08b2829583549aa46ad8838aea5625649aa610d48d4b10d50c50c41d6711f2ad3b0810bf48c8794322e4d84ed070668bf41cab4cc08522c3e9075743554911716222c578a397e4d826d23256256a38c916ea082b4d717e2dc4acb12d419e4d9260ce0fa12b2bd3320c19c47c8351c25698a822565a82fc95a660652248aa8216e4e8b535cab46c43c4f517136b39310a70b720d1f1175752311723ea984dd174cc47c4bd3352414e9b9171174cd210b685fa668b92150c2b6918419624bc5fa1a16a25e5383e84099224c918a11ae0d72054345c2fd0d1234842468ba3e0734bc54cf72462c50f1174cd2b03ea5615e57c4da6208b2bd6709b50c2562d56712b50c1f4a4916091a2eb3a7a4c4bf14108d4ac8b88b9022569987a895a6a3e821d2f17e5a9ae1268fa365d86b85d94e23c2ed4305d0a49362e441c4796a4cccf0439765687b94522a608cd20410f17640a92102869462fc58c5a85fc8329c2625749994327cbf15d26e47c47c810aea924cd312ec29d0f5642fc22c5387b10610a5f8a4936a2899a2a21a518538bf17627cf53242b445843c9f9165384597e2424ac8790628643450d2b2ec50c33d0d17e56c879469185c8324f50ba194428989aa2c4a70a722a608479562565a85089b10e2426b89f2ec0ca5389596a2b4cd24d0b))
(br 123
(k 9 16 0x25643c4b4cf0bf2020af0a32fd1523e9584e5351f4a48f516e2842d51f1252bd2b0a0a724fd3b41cab0a0a5647c678d724c25633c908a99ae55a6608a9232fd2b26c1ec20e5b8b91aa304479462bc50c15a4da0e1922b44d91e1465f99e087946978cf35c1926b88313641c14959c95a4a18444854c851f42c4449165f85f8a48b535c8f0b517e29292a3e1351929e84d4d752451d251791ae80880a62679568d86486491e1232b49b1374b42a64583164daca14c8516528c2c6325492ac2b49ea5a15a1566496327e7a97e2844982ac2d481192a48ab88325a45845aba2d629553087a564982949325a909ae8588f82fc9ea2e1592a68ba3e5cc9ba462768a82728b88b8bf1a4609530bf4552350c10a3d49da2a4f48fa4212d47c1ea308b697924615ea09169e85f848d2522c1a4498a12d5351355742865f84f4bf59c2fd4f11e8ba3621e10e1252fcab14f1166789346c35d2f10f4dc4951f02d51f09899e5f85597335d1b26e16546d0f282a985fa2e14146c51c8b9065cc1ecbf26ea1a922822a69e854d2717e58cab892a824b487a9222e2fc9192d50c286409314dc52421ea4a9e35c2fc498a52469e93757448c498a54850b12f14208b22e5790626c32453cb729c5cc5593e0fa2bc13e3494e24cc1115216216878930ab2bcd70429152ac34855cab48c5250b042a924f97e16b2a6b992329e45d1f4acbb)
(br 107
(k 8 16 0x46c5f94b33c9d89996e25a46ca312629e13f06514a459264cc1cc3c99e0ba51a962c6b399619214a4e8cf15e21e1cc4bd2f2c63993d0732fd2b0b70f521c8307a90ea1840a661064cc5791f484bb1260af46c8792108d85d4f452c790d548413a4051b20c1e52b5cc33c49c9fa7a13e90a8629614a9f90f24c4b49089f4cccb45c5589984495e16e2fc26c9d12117e4484845f95667a361164988d9461560ab30699849a2e90890a562c69d88d9172c64ad3d32d0710f14f11f5ac648a0a369e8931330c1192928931aa3d4204b552c20c21c9b0c90648e60f2419164cd4b0c121e4989399627a5da2e09b58c26c4f8ab4cd2f1491920fa558a492d1745297e17e13e2fc4d8ab12e15699845926a58cb17686821d0f0bf58c4f84395624c2ae9e9164cd2b0b50f23044e92d0972948d85289322c22cd54850b)
(k 9 16 0x4590609f15e8696710f2dd630b124c49d3d16328c4d42423e8a123e53887a1a10f22cb193d2dc4849393d2bd2312145c58c58c8315621e2dc5bd3d48c498a34ac162578a09561062c64593d2dc45c5188325c18447c8791649a361211011264692e2c45b84b8c205327d2714f27648ca30a313e5385895913e13e519670a325d0f02193e4043085b94e13e4054103d8ce27c399625f845c8d09f2dc49cab2bd3313f049a0e2029f92e07907940424cad25c9992717643d170cd09308d4cc971621622ac7d1372ec2c28b87d49c43ca30839469293e16b58c564a3163236a185582354517533035925176468235251f41ac8532450c4fd41266266a292509390643c9f8a2a668b94a27e4cc9e945282495232fc1021264b827ac63c89e8e62ec518a28588f227e5f8a310f58c6713d2424e8a289f10214327c6510f4944998217648c48d2714621e99a5a53a1624e2bc28ca3851a022b51b0ab246498a48ab4cc15a10a64a360ad48caf26c2e63982ac6705921a5789b9631564e4734cc2ac930809161163389348c22c5251b2765199621a25a10a9991f15e5d85192652c41d3b08711724a24a2fc7d0974c49b12628c2145789341c8fa360b9ab2b588383c93f2fc2fc3555b0bf5147309b11258a6617e8d89d9350bf5248b93352c2fc16b26ea4a96b191718c45c52c298f249811a4597e20e224b10792bc1a48b93613649a460a4916ad94665a1e11e1462ed3b14e14329e9d88d97e41c8b16b0bb2049b04d88f28648c6955c2d4a4850cbb4f459c50d494041ad0d4b414f22cb51922368392f3243c92110e27c809362b452487901125324a312f24225a9b9760a48ca262ac8ba11e24a3e99224ab289694a48cbf2140bf22c11629a8aa982ed252ac1925f8bb50c1169fa468f8ac85d9491841844ba7e0bf214529151f44552113f0a49232fc58a1e1cc40497146538879072369281924b8bb50c5f90f45ccb42ccf))))))
(br 79
(br 139
(br 107
(k 7 13 0x61a964ac4d84e5430499e63054b09d1e695916069274cb0e91e64bcaf01425a91604f22cc152d0b0c12dc8885b9962bc32ca11e4304870a71365a8524c116a90829d212b42745946526a24aa982bcb713a5285396a748568459122945a97e69850d4b1491ea8593312f3cd27)
(br 96
(k 7 12 0x6582ed251860cb4dcd30cb4ad6713311e838e72ec578bf1111ce2ecf3186126444d30a5a922929292732c3cc2bcf7196b0a862222b254c5fc3cd535944691224a514b90a2b0a4b461535145624c689a94b2c61ee9facaa48d698528a4d56947c3340ca538f22160d247c499a626a7988f9aa4484991a2c44ea1a2b28f93515326aa489291a4b4d30469a6758af14339c2244088d24e658468ad30ce9)
(k 9 18 0x5b8b9162214eb0968a13cc758968b139cbb19a0b132c618799ce162758e92bc3348587992b2ec2ecaf0cd06b324eb3dc19a508ca8961762fc66aa62a6654ad1530a5224b10a1444d31370bb50c3dc93026ce717e5da5620c5ac4184da862fc58d1f34c42c699860b141c4982f86b47c2564993620c4acd33ac34c2562564db5e17834d2b11c2ed7f15747c2ed370b91125f9e6c385d8bf0234f71d62c9920bb1645f86d2243dcad0812742eca116209742c758589962fc1b4234b913a2b244864902284589761471632dd1f0591422564099614a969a6c28404b18d353c495672da2ae214658698cd0d332c738eb2852b0eb41d5d1430eb47c32c8f95a2865f840832d911e43ac890cd2b45887b9422e52b0f31ee7a875a0e9a819e4099a18650850850963334bb0f72e42e4bf05fb022167b8ac9d610a66992a4a8a17e3dc888b1334568a1172161176888b72d44e8af3cc2eceb0669a12fa4988142d1f42ce91e620c4794b0eb29c4d54305393a59c66a5626c2bcad0972fcc30418ad5f450c8398608122c5dad651c4991133c1272dc908ad1764e85689095e2ec8717e2847485789a942668b132c0871d25393a13a3288594323e2745ace90da568214e90652fd8509c95a9284ea2a10d445350af1761ee5b8ad26a5081165baa6588418588a197ea985399e0964d89ba222a68f96a698a58ad0eb2e42b4679ee1765f8478ad1022849a99a0da58a8a3487b8668b513a3dc2567b91f17e5da16136292a194f0f708d29c57a5628a25652a3e10a47cbf08925a47c57ab22dc4dd1134c1ac838358b2a0ea99331a653ceb0c30bb09b564539020b52b2409a611f34ca512b2bc2d44b84297634cbf3cd2f)))
(br 134
(k 9 15 0x13b2762fcb726e26c22d2b0534cc2fcc312f32a33c4693b29cd30998d2304cb0538929961a653cbb47c47c658668c14fc25669a6e49cbf12730c1764e89299224a5c8b10d314e10a9788b294658588cd1a4cf13318214e928d314a6ba160b91463350b182112578b717e19e1464e986065304528a10b122c428508ab1826686795e14a4d442915274cb41c4ec58cab24e25628cbb12b54c19666a9624a29d430aca2a5042ec8514b1572ed250bb29d0b39c4ac4ad870d219a538ab058a5627e5c8a5135304bf12b4cc2fc2fc8b1474942fc731260e62fc2fca19064ac4994e081296539a615720c699561824acc347c30e2fd4f1960a3106a78cb23e50c8b05f9065386089d4cc274609869383346908b61c428af14627419630d9d0692fc66a8e28e19a9a95d24e354c10bf19a2c4ab0a51721161166a96210a5584594e2744946183294e354c15fd073accd13a28c4b8c3a6e2ac6b852c519ae4fc484ac8b147c8b0458bf53c6084d8bf5750f05899a28c4688f97226e528d74942042bca54bc10a5ba821114dc2fd2f07d2dc53c2953743c13a5b8ab17e1465c8c135d33090a3e2fc6b840a5e6188792f1862e4274979a62ec294bf065304304b129cf3)
(br 159
(k 9 17 0x15e6b82ad151ae999371151029788a8d749cf3079a2a13692892a564ccf71d60d3196196334eb22c2bc7596a1ee2867594e1a666464a928f81f5271949592b39c9311e15d4aca71360a54acbf032986938a192b404305333ac6b84982bc5b9261266ba562744cd370cb29e17e5a8c347c1a4998ab1ae809e64bd1103053314b266304932762bc6199626c22c1862d458a3e9d8cb1451671964da662d657c444b715f32d2b115266524c10f716714e4cc9b276979a619627624a6583596a30d1f1361ee4948f84d9161164cc2b89d53d3109b1a632d373cd0f04b8ab4cc4582244ccf72ac73a560d62244e92e304338908b12bd331162669582753314e6185884593a49861a4e6585fa8627216e2ac5acbf1cc4955307d24a3183e89094e9984289393a6184e5211ee499d68388386088885690255855850ca7304b5126324182539727387b87396a06d24c1948b30450c9715610718c39d433ac10e758f703c96a608973ccbf15313650c5a8538bf26e558a1a6667816ab39372fc4452b23e0c64dc80860a9e2d69591f0c123c5f92f29cd310f12650c0a687a660bf13a5391f34c266558fa65828a5fa621d26584b9ea12ea185fa560b3ad6b28f528a8f8564559d6838c930d0b)
(br 149
(k 9 19 0x13339c10657ce715e16a324bf3ac1ce32c5f8fa29d4726e1a6274a72a651c830cd1b43347d0d35ac2fc5c8c918229d5d0c12bc51c578b70834d440869aba19c20c851465a9ee051a4a304f714e30c5a8aba6639cd745430c30ceb14b53c296759ce2ca7b84e4f75ac52cb547c1962bce723e2fc2fc275374cc2dca31862425d92f15f0c320c51c60a42186a583596e25e16a4bc7918222cbf08b19a30e1826694e0d2304b50ae8a496a608498a761d4b39ceb0538c347c5b88f9e6698538bf23e6ba221961532fc5a9ee085196578d71ee9989302fcf72aca30a315e618ce98b051b0e6682d9ee1491f4bf0c38fa9085a84998622ca09d217e22a2fcc350c182ab842b0e2d51f3ad070bb05d92117e999870b384f2ec33ac6738d711f0afa3e23ea788361c19c5f883196b3937044ade2fc499ae698668608739965d8d755c35c47c5f97641c8b065a6e34c32c5dace21ca30539a61a69b8ab1372ec14a4297e1562ec5f89339cf742c0d23e91f145644a5885819d0b15e2ec41a66b389b9d20cd2dc47cbf25e25e508668524cd13a988bf162142c58caa3e53897a6e14219c19d1125e2bc8f8a3053a1665ace21647c5a84097624ce934c16e7489b0bb3341825886099a3a4cb39c24c17ea992515317eae8b514e5d88309326c2165f8b516e2bca316b16a1462dc8324a26c654a734c1265f8af1362dd333dd0f)
(k 9 18 0x16a30e14e2d50b5b421442c528f75ac2762c96ac2852af230c0e76554314d614e90b68b50d71a629a428b542d1f53c6a830d1f24e7a829a5f44d91624e14d53d1f0f75ad8542c3a8d51eaa4842d510f724e7aa2a029cf55f4c296d13a7981769d9ee8a8b5a3e9b852449ccb28c0d5544608d716a9992e126458359472bc2ae25c32caf4cc4cd2714958c8f9862921ae2bd3354c2bc2950b0c34cc30ca318539d4314910a7b82e4d514f14e8a8a53ad070a594332c32c0ca2fc4e54347d1109d1622945aa027585da6e2029986593333c444d313335c2945f83ca2a334519252422ae8f99a50c518a992712755d21066a3e73847ccd53c32d4b11f4ec334545212969b8939ae20299a227982d51f1372765382b4f349c4dd2124a4ccf70d30f32fc2fd250459a6b3853c798bf0ad4ed310694cc28d2532c1ee9d82d4bf14f4ec9289dad615e34c7b916798a78d30f7157334f31532fcbb0f30f353c929961e62fc4ecad30d1f047d5334c0fa5f8d313a1a62fcb509d32c2745a94e262609e69ba1e033422ce914661a4e19657865858a3e87a762760f267aa63dc09732493ad60a8a3e54d6b09314632d4f292495471871d22a25a45cd2747d3b1391462bc28c6097e32480a86758b983c83e9621825f8be99a658f70578791ae0ce609961ec0fa6595651890b361495e4c58a9a4a0faa79433ac1462bc61afe1462fcd76442d66ac2a26094633ccb43d3341d35)))))
(br 69
(br 139
(br 107
(k 8 18 0xa792b43c658879ce57c43c5f10b1e616e658568b71366183cd3f29e126878b719616e2d51f21c3cc5d11f1ea2847903d97232c5b843a9e0f28f9a62920f25c875149274448933054b15e326698b716a12679840996a58678c146c578a58a59a63cd3f05c9a6284568cb16a9c8969872ec2965a8a595f29e698cf0a146c5daba30616e3044e9e630ca1a4e09d2b45c8b50a7172c08699762bc302324a117415e6a8b53054916b2ca5745dd6930219e8d8af1761e652d274d53d1432722869a94b16a29614f34c4f15f296c3867a362365d85295e2ee9f865a4e9e86a8af1122b5490e719658c498c30b534c85a0e09d2dc274ad15e2ecf54842ec30424cd3165224ad0bb0ea1e4b50bb2bcbf10b11b2d4658c309d11a2042e4a525a2dc658529266989391b2bce9)
(br 96
(k 7 13 0x49ca714f2dc5788f3ac4ac0ce9594e2ce14e8fa8e25cd319208d32cad029d0734c5f89711e858bb21e05b9068f8cb10e136a7828a8fa7a484a58a5a562968694e29687829c5aa3e4acaf3cc20e20565053c9ea6a3a8d515e44844a4a1124f48f03e9e625c29c9313d32c5f8959762bc21c9d11f17e23c4995aa48498c33a4e7)
(br 173
(k 7 12 0x83826ce913a1961865788f41c5fa362ce5d94f1362fc8fa4654c4d90f2ec26ccf11e1065fa3624c324b189aa020852fd2b11f1ecc31230a2a4643c9397630c669967383249710f17e29c4996a14e1926799a30d0b0cd083324324cb11f11e618af91f4aceb)
(br 52
(k 8 17 0x23e3587d12b43c6787b91e4347496e08f9ee4844787b99e19626c87274bb17e13a19e23e4b8bf20e61829c478a12ec4e8f33dc2dceb10f41ccf26c8f84192e428670f624c1ac4196e2ca28652c47cf72ce4292108321e74821d4321a6a82296319ca70539aa509a65c85d921055284cd0538a13342ed3508799e4d4799721422422fc5921a6a85c9125785c8a111f19e34c5f0284e712e618b71a633d070af0f734c9b0cf142418858930f72164b8d32fc17243c2425ca0e6986990f42c42ce70cd3ac42c8799e2867994e5a8c283546d1741752121a21a2caa09451ea2d29096e1961a620cb757408f575252426143a83695d1426a8909ea142a290d48c3d49306996941c49c9e96939c7b83a84ea5620ceb4d4b1)
(k 9 16 0x41c7385c9a6176418668be14e3345d8d31d26585c8d31761961726994e2ae3dcb714a8f83a8d30da0c25688913524a6487b9725f87b8a70bb4ac858c31e639c34ccb43c2943693519926a50850a1a0da588869721e6435690c0aaea495e08706b2bd2b04b9863cc418bb47c50c439a615e50c9b0eb2dc2944d8a184ba164199e0909a64b89c99e3ac57a0e15e26a24cb10752d424c588892b4bf0b70e71d6256618d310b33c4b8b720c1864b8f715e176678d347c2dc738eb19e478958bb18634c1ea8599e23c9b0d31621622d42dca19362bcf70699ee30c8595a17642ce72fc2fc30caf16e16e4e49f9a610667a0e13b0e17e2166787aa467b8588538b27388f8e7214498478e7284bb11f1ce2c45c8b73cc2565d8f332c2e4eb08794e14e8f8b719e2fc17e2c99615a17e9e9674b4d30cb0cb10108732c7b9422fd4f12541cb68738cb0cb1ce15a8388f2853d0bb14f1ee508b70852fd2b0f7041a1669861a360d32fd2b2c6b3aba0792c42c4ad0c92741b47b8c9284176509021ee2842ecc91962b4324bf0d31aa589121122943dcad04799232c618a72845f8b2cc839c4985d94232d2b0a153c30c7a8cf196285430c29675a49196347d350959a619e618cb19a0a712b3dd1f08743c32c8f0a13343343599e5d8648d317619234d3d0c9334324f72b422429cc90612e4bf52545)))))
(br 134
(k 8 15 0x518a513a918b98bf2ec26c5faa619e0ce33cb916ca688513a5b8c11532fc5d9a619e1a65f9860e954c13a5d95d4ec61861ace1a65f828cc312613a5ba966b85382e4cf19212e49cbb53c1926792b4fc19eb28a78a72945f869a4a8f85f9861922e4494c10e92ec5f9ae85834d3f13f26a2acbf0d32dcab8af0c3284859a648c958ab16e2764accb20c2849192b1594ed0f0cf085196518971563354704d4e934c13a95a4242c42cbf35d070bb0e933c518cb0a130c5f82fd3509b1425d99219229651a4a246284af1aa2161122469a9926685d82fcc314629c65a6a0bb48c224a335428e618519962ec95a4a1aa1065da16589ce2b22bc49cb10c12fc29441cd5484294cd039c9329c2fcb714d2bd2b0739622dc5088513a16e274578bf4d452a027582bd2325635c4ad471230559ce95a7e12e564738a38b72ae11e7399a35c564a716b4851f0b10b72ba2c45da9e52c304cb43cf3)
(br 144
(k 9 16 0x12b28e2dc3ac5a9ce07d39c47a4633c47cd31ae23e9385cc55cac96a5a4182538af1cec3855cbb30c29d6b47c1ea53a4e7984fc5788f0b6a562c4bf39c274498b11125f88f39c39c5fa7e9e89e8b533ca1855cbc96e35c6187a83e88f2d4e747ca79732ce27aa392b2fcaf88f08f0b72fd4f051cbf2ec4388f192a186485d97e6785aca797e8f86794116a17eae9ae7b82bc61a3e1927b8b70aea6a5f9d68d835c1066b8b624d3d0a715a2ac49a3e0a517223e64b0a428295430a70a74f51f17eca85286ba3e39c5fa561ce35c2226b92714e4b44b4f71261ae738738d72fd3d0e71ae958538295852da2b4d71a611e738bf0cf1ce35d2d47cb514d02c88f0f750cbb1e64ac294608b91266ba7a6aa161ce30c2d430d1f126698cb06996a2ae5885a83a9625786797291830ccf1272ae8591b05aa3e52420cf534c48ccb182b18295395fc39c1f4c31562c65f8cf0c332c33d430752a650c418c30d5504eb08f99d1d4419491962862d4f534c1d43d4891722ae1d455d390f7575790a71a632c5948d4702d51f2923d4d306a94e738cb18613f47cb70d518230c30ceb19657830c5b8a32d4574d52fd2b11f19611a7a832cb14d423c42cbf0d348c578b73dc15e7a93530cad0af8a317c2d51f17e2bc4fc4acf50d32946a86996aa983d48f9862bc52834cb924d4315308751c738cf0cf2ba55833c9d09d47cc346c2d4a48a99ce3550b35d07)
(k 9 17 0xe71962ac5f8b715e19a798799a613aa582fcabb0e52cf702a2929412bc30d3f05d8be2bc930b19261266486b0c9064abe4997608aa397e0b1126618b70c361c5fa3e7387386ba7e16e30c738b147cf3028c932fc558d710e47c2fce717d29e1495cd5714f504af3dd1b14d26a9185b87595e14e5f8278ae94b2be2f821cc347c32d4f0a71822dc5aace2ec4f4af0b717626c578a495d29ccd04396a30408a3095a15a4d4c92fce70bf13f2ba799ae8885385f13629e5d83397e30c29c5fa3e06747cd30b4a3e23eab86997e6b8524bf15339c39d4f1ae7ba1613f30c6588d93f13628c8589328e63ca4a7e6989f99643873873a7e53839d8b0cb59cb7024d3f17c519ae12539c658a7246578858b715e216668d72467b85c8b51ee2c49189a95e1125682dcf728c58c2d85790e4989194e1a63dc7392342cbf12309317e35c57817cd317e558e761c65835d1b16e10248d870873ac9f8af30c2dc658c30d73dd6b47d0716708f85b976c8828487049aba2949c96e2ece90bf29c2fc5d84394eb39a615d29c33851ace858274a30a32fc28a2fc9311f52d53061a963a55f09d2962a65d84e9862fcb71452ba9d824c5f96318616aae8a490eb58a9aae59d0b35c16228a2149d30c2c4af18213a658136b390e48c4997615314f24c4e8b52465d8cb3a4e71730a354c2fd230b71ce14e6a90b0a996e918930932fc04e8af5ad5324c2b88735cbb05d8a494e8585750b2fc2fd230a709d24d3b13b29e2769891f2dcd33dd0f))))
(br 64
(br 139
(br 93
(k 8 15 0x4d86b8429361361f8a521c50ca792e10e0fc39c55d5f4ac9b94e0699231065387e0870a71ac3987b0fc339ce1120ec3287b85e0ba5392e14e32c4196e1a64bc909ae8f8438575372d22948f9ae0d67b87b8418ca4bc9b92e13635cb70a19234f459d2d08756499a9250ca289b0e72b434c96a7a9785a85a9a630521091abe7b94e4443483090e538438ad20c0d329c6713d35ca10d716e3d88d8539a64b85a9261ae25c34c6094e24c4f4a132c35c184a51422164b8f70a52dc9b53c4f1252b24bc1426599a0d329c1ae978979ce438cb19a2dd2b08312b26cf70a494e35d0d43c58c4f51b1ee136608799860cd304cb0f710648c858c32b458c9e91b35c8f08f0428ba4d8a512f2b458c23d1b33454ca18d627416539d433dccf)
(k 9 19 0x6689709084984ad2f28442cd72d42b50f29c4d8cd0a71ae1ae5090e25cd30cb32409e10a6987b12666866a162d46599e1ae25c2a687842cad0ad43c214f30c60d23cc3c81e8ae4bc9b29c1cc8303a4a721e429261363d81a4978451d6538ce12607a4d90721c19c4292e08d126338a115a21cd734cb904995a2d43cc1cc498799d6126879ce26c0e69786706b87e9f84d8a19262790f05f0ce2ca49a3e6994e1e64b810c3ac3cc974d41aeb29a615a47c7321e10e1e47529c29d250ad514cb30435c7b83d83da0e0a14ac830a51426b852c6b29cd306b93a0c2699962424f4669e614e19c3d8f311e324eb01ad2b10647c6b9a614535c878f61ae3ac9b09d05f25c4789b3cd5310f12b41c678699ee256759334bcb701f4d320e2f93a32c5c8ad21c468438cb0ea4b88304e92e35c6993603ca564e89b43c35c7581e4a125d1f09b23c26c35ca121e1d64789742c2b41427582f9a64385092e09ea0e2f8569965b84e9ae2924350f10f23c930214d32b421e568cd24c4689d03c96a5c99e07943c4e81e48793a2147314b13d42c4d84291a304214ad13f0f221c8793a69813a8fa5630447c60a8e4fceb0790d313a798c112f43c1ce609923a49729cc3))
(k 9 15 0x30433423c879825185b8c926c19e5c9561965089a9152743ac4bca7976528668c115635c658cf0f31ce35c6792f03399eb197692869813ceb13f32c26c9b9e65b86989d1760bb24c65a1e093196878f328cd71071e69780532164e9762ace90851468385d90b4bc41ccd33d33087972274658c911f11f27435c35cb71e408a4e8328f26084e992a58bb0bb16e1e669869a1e182838cf1ce978858c117612633d0f10b32c2144e9ce125304eb3a441c4784798212d39c6b8cb1723044f123073ab64bcf31a63046b87399687824d652169584e99e5194e10a13a1ae878508854bc29ceb0a71362748a98213619495976358838839ae24613a839ce1962a68384dace8785b82a649a1e6ba5614e679460ab30426cbb0c129c6486088528c41c758e7284e90e719e1365b99a6186b8b926a0d728c658839151151d4b753c7a82eccb16e528958b711516e12623e5ba0e698478d32ec47c12e858d310b3dc8310751c41c69847a165699e1ea1724388d8a32163cc9705b8a31f49d09d2b442c7391e6b96a1ae1ae2ac5d89e1d21ce41c4f21a5b8838f715f35c2d45b86b956738be1e63dc838e716a3d52f06ba2a2869a85c9ea1ae20cb533d330e715d4ac3dc678cb1a6918609d611539d0d07d28624e889490e7434f30a526a2d47ba3e24606911a498f523e698eb0ad1826589a992838e71768690715a0ba24d3d1151823a8978b514f3dd2b1492a256496a3e12b2d53f0bb16a5284e8b916a42a1653a3e8f96a4ac4d88f21623e12e5a847a7e4984f53527457c9f94e0d72d446cad1366782d49312b39c750ad2564281ae39d2b4bc4d8a191e12626673a0e28667a2a16a3cc39c79833d4935c9d033d3327e8388394934c8f91b2b4f530d21))
(k 9 15 0x1e42e47926caf15628cb111e1721625d85895e0b1494c1192468234bb21426c5d8b10d31766793a04d99e5c85d99219e5886982191a5f8c22843244e86499e17e19251c69a0e126578a38a397e2ec959d612f34c34cb717e8782fc51c9b12e9f82dd6521e9b85fa5e79a6617e10734caf0b12dc41c5d90b33c224cd08f96e2bcc10bb10f2dca14942bc234bb19a324509ce0830ab1e642c6a91217e468bb0f321660a6615624a469726b8a60b7274508b109d25c518ab0b91822c4bf0a793620e2f8970b12fc2748f3ac1565d85f962334508c913a73826a4993a2ac64824ca3304d70c916239c1625189b48c48cab09d1922c50b33c7d026c972c41265885c91a5d85c9462bc66828c8d0ea64835c9b11e6088384daca21e47c4d4d752c47858a5e4844d4a30ca1ae16228d0712612e35c878cf1464d84991e2bd152741a64d82c91a28c5b8af2142bc256419ce25e45c9b0f31d642c8f097a565b84e8a30ce8789f9252568f85945892f2d23a82752b09358ca38c94542753507521507284c3))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000001000000040014000000000000000000000000001, 0x100010b0028000000000000000000000000000) :=
(br 123
(br 139
(br 99
(k 9 16 0x125059a46508c92ba0a544c47c50a56342a189291abf8da95554c5cc3452533c14a9289285fa3ed085985f842972d08b6a3e9585c8d091f2cc4d814a92b425d8db50c495470853422345c89944c6114b0439a625eb1a562c625643a8610634ca1a761361364f88f09b2fc33c5c9060d616c5c84790e4982a46914229447976898b98b9913344b083493629c25e46a561734ad533ac234524508cf2c2a19b6b28698499d636ca71a626c438830c92fc598648132a995e39c97966b9a5653c0da548d11712143449904c8d3214b90be91a27cb294728525050cbb0e64688308d24c2e4d30555732e24687b2cc4ac5aceb5fd1f4544ac6d94b24644ca984f8af14e19e6d8b325426a958aaa461065d8959b6548428b28d639c57895a3e17ea394a0b9a56a99428089f953181176a18438b347c47c5f849850d531ce5784c91f0b8ae65791a2e6978b72cc43a56049ae62dc575232cc9b12329625e958b8a5a2ca53caca3e698a985cd532cc4bd2b14f0f653891853ad60a15c454a962e2b983d92a8f9d6173142a18b9a4615e959b61aa1aa254692a619e47c26c8f61c235590a125a136b984696524d7144d3d)
(k 9 18 0x5f8598832b44f9761766885685688d2ec5b85b932294599a62020bb1b12b52b5b4c2880a9e4949e868a3e122a48b3334325052cc4c8a51d22857125e2553d0bb25e8089193b1e617659a8613e20c5fcb19a617c21e5d8c91dc2dd2f06897657825457b3a13e5bc5bae22c6979660ad5c4498b70d22c6698951e65fa561d63344a84999e2fc59434976898668669661665f8669b633c29c4f8b1852a3e5f8cf1632dc4ac8714912b2968f8b119e599a62ce13e2cc9ea860692b42ce879551dc21ca725e17e5981dd0f2842949f09f2dd2b14324611a688a488d5551f2ed451cc1765853b0b7a7a918929b627a799430bb29253c4f4eb54c59433467a4a8987985b9d636cb086d99e2965f92a14b1927989e89189a5842a4584c916227cbf07719cbb1362462ca8999e19247c899610c954ceb1612862dea79b634847cbb1363ac6da5e1232ec2b5430eb2866891f050976648bf0f32a629eb18aea861769d89294336c47c9ea4666a8a4783ccaf14508a9925788514e1165b8a93ac1365497e27626c4599e27a21c4f48d12b454308b104908d214498b10b323e5284f8ca11a368a151432452a5e11f13e23e438a15145889322647827c8f1422a41845390a0ee568d25d83b8b105f9160ee4d89316ec380aec388d214d107729216e8f96616211a47c7716e23eb1824d1f59447cb314921d450bb1260871262dc53aca284588b2aba459211a416e8fa5e6997209188b29cd315212a2024ac8b12b2a42a469a2626cb704bceb1162dcb92bc26c8999e13631e1dc1dd632422924a9a65f847c770c212311f294a71360d25148b2e42949f03495d404b108d13651c0fc2a92328e26c913442468f89b11f50c1a56109b5542a643a7a2864788f86944c2aa9593d4bca92ecd5))
(br 130
(k 9 16 0x54d2b12b4ecab0ab36c5e4614539411b69b86d8499665f464a6e2e45595e998d32762e4568b1156699411b629c2fc69a668382358d0ea29a2fa989620fa978c2a7612f1854928295a42555332c21b6bc8a108f2aeae952b398e2cc59cdb1575749f94e05395eb5853b1a15e5f855d6f1572fd5d4ac31c5092b56c15e2ee53ae64ed430c704c98e485791a614e6d823c5f95628c1164794e2564993b57455490a668389984995715e908c72a64acc3a629184ec22d3528c998d31b653ca49432621231a617e5b9531ce458a1857a4627628ac788734ca70850b91aa458b718d162524b294613b2e4a49a631ab0aba53c998c68548af1762dc63aca6da568785082444fc97a561922ec23cc717e53ae60c71814ad6b12b2e231ca70db4ccaf48d3d054a4650c6d86da6e0592e52b26a0aa9614ad6b0a94ec2cc4fc5552b31d2316b2766d8bc95548448c31c498a19b62cd2b12f12b0ee9d9a6c389584f98e9a94e27626a9787593b2a628d2b13b34d4f09d9524dd4145448c48d611664844ac698b70539b627c598264588b327d2b09f2bccd133246678918b0a564ccbf2ac2cc9d9230bb9161a69da561462c49f1525c8598bb12b48caf94712b39c908cf13e09e8d21e44c95e0af2a4568a52ec14e5d942282599b69b89d8ad8284db52c1b6b18e727a95895a76398558db2765184f52b2cc2ca5c9a613b184264750af4f52331d25)
(br 131
(k 9 16 0x4887a83097e5289586896e36c990b73242ca4889094a254ab1251b644c4ac9316e548498909a65887595e04f956928c38a08af13e47cab09335c1a2878ab28d2b055a4a678334ab28a54c2ac92a2a15633d270558a7594c198e6d8938b71a22bc9289298e18e5c86899214531d1f3ad3b12102aca308f58cdb090a82758d34954708f9a605b8ad34c28269a56508a916235c5f8ad2ba89aa62a66d8af1cc36c67852c9f14e6485496e16ea0833cdb27634d5f0d32769f88997e1534acaf23e55850469a5652c28d430cf0cf5951308a9a228443d5d14a2642bd2154cc74d42e463823ca916231c1a2a996e2aa539b61a64d8a9ab61323445389593f29236c9a9a6a5863853a565746d9532ac18e6d9534ec2ad330a48bcacaa98d32764cc8f9d6978256559520429563d4a92fc6885589333c2ae678a10b3a4a8f93b02acababa504931421569da261564d98e24231c9595e092856d3b5750f14123c9789295e638af8b918e688578ab18e26c4d53b33c1ec3a84a9263d424c7a9565f9460bf5743d4568bf1726887a92a31c4ac31ca29a215a9aa3e6985482dca91562b42b4cf3d41565b9454ec5742ac53aae6383b9620c72dc2dc478ae1a62dcb108f08f31ca70a74bca136d23)
(br 135
(k 9 18 0x518ae8d15cc14a27c5ba566994b17909928c6986baa66d9334bc1769594b2a6a691304bd2b34c2ec2d61165d95d4ac6b9330bb44c2646894639aa60b74ac2fc2fc8b34c2caae9522bc154a386896229451ca92ecd502baa99424cc6b97912b55454c6b88359c928e66d8518499472ec4581aca325e1655742ecd113235d534ac0d6574a3976a185385b9420d64a89928e6994b12b36cc74d41aa1326396e13e26a1a29595315357420d4f2dc6494617231cd70d12ba678ae8a494e13e29c2945398e09f126b595316e45a560b91529588a98ea783553120d132922622852b0a996ea787aaaa23c3d5431732868f9a25d8a28c726253c479b60a3354a9a662564cc31cd123e17231cad94e35c162668c717233dbb08f0c218e518498b729c4ac689762b45246897233cf513529e0b722c2dcb912a9585c98ea6831d2b36cd34ec54c1325b8571920b74acb38418bf54c54ccf344276344578bf3549511e0b717e4acd54d4a30a996e14a5c8a9895936256b388f0d111ea18438b744c4ad5d0c90f65f8ae92b0934c4a728cc70a109518e17210e63ad65342e55d4ac3d5530c72769f85f8a715a2c421c4c88d2e4d10a98d5254514d112b31d3534c26c142638b911e24c5886399210e538e7073936678bf28ca90a708705156b1cc2a4d514e2e48b24a958928ae952284458a513b29cc70b70f60ee286418418f52fd530a711a1ea549aa1aa244af087087234b9063ae22bca996723c5e4588a1514979a25d820cd124a6da4613e2dc17e548bb5244fc8b13f25444c255534d41463d8a591e2c45b85491626c4f85b9721522fca715333447c478b88b89aa59423549276d192f09b17e1aa8991f26ec789d93e4d43549baa65d85c93113b47c9a9531474dcd334411e0ee5da6e26e4d92536cf3)
(br 137
(br 154
(k 7 13 0x16f28219a4fc9909513f56cd10a599e35d6713ebe84cade54c3245d94224c7a87a87aa825f89da7e0ad1422a56b0bf22d2d03ba4627d1f2ac10ea98284872a46782a483116276ae93e14f54ca09262a613e689412545943e89f2825285949d87e1424f93213e3d424a508cf17eb28b2b0e5054731c33c284b091f2ac31ca9041a8229e45820c91344bb0b11522764a8688a32848f96e2f22ec558b723e282b28daa5a5f8588b7554d5)
(k 9 15 0x23c28cf50519aa5f84dc54d572fc5b95625a9f855d531ec27e2d623d4f2dc8706a8c72ae4b55327e4982ac6d0831aa2648aaa64cc9f09f0b14fc3d45fa422421061a29289927c53c8731c28c7a9532dc4844ccd524d470b11a2126548b38b3a5a6a851cd15c459826c990a52ca9698e1eaae8ae87aa5aa98b6a4267833cd51722824786793e3346b819e35ca94fc9095612b20c4f9a25bcd51722ac2e48f06a9a22accf28c2e49582dc994fc689a60ab93e9586787720c22c4783693e9088f94f1a233c4f9525d85042b83693e8a82e56509f2ac9904fa4a264688498c928e47d6529e41853d531535945196e0da1724189933c24c27cbb0a1132518ea15363c8f89284fabab789299ed098e9d85555723e1a62a45996e27669a7e2ec24c20d570754ecc70b31ea11a3548b0ab9162cc932fc31ccf5741362aca91aa33c69af29f88a8a115c30875234126548a13542849695d2ae25a5faa66385bd5d4ac9904a88b2fc648cf0cfaa65992b0549aa5553f04c8bf1526a95531d410ab01dd1f2345f847aba33cc705f9412a4698cf09d9572343a98e9fa4a12d0aba2a498f526e1362ecd523e5f8870499532dc698639662fd3f01aa7a9365193b1372ec454b913b25a6399e68a4617e55c11651a564fc2dc9f08b4841322cc4a89f2fc648b11722dcd10458b711e5985b93e344cd16129e08f2cccd0cd2dc5c8d509f3441729f94111e6b827e8fa464b4b2842a8216ea997e5481f459aba49447c2fd8b13e6894f2ecf3))
(br 138
(br 145
(k 9 19 0x54cac9210990a149490afa25409d8da63942b885c41dca70fa468be9325485f46d9326885c49917249414e23c3d4772344c95225427e4ad251322e46a8fa08f07531c9912a0ea489450992e46a9a2c482fa5c52531a6742bd615cc2e292ab6554152b9a021667a847857aa6a1a821263acd12a656c344bb1322ac9f8a19b64785d95315636c830639a295847c95850956638db19e24a5d8ee0b95ac1ec73a4a25e6885792536c5587a8ab504244bb2cc0913444689556c24d2b12b49428c990992827584c9565f8548950a988f9566393f0934ac9914136c121354a90bb156214c708d25e5993f15936ca712b0bb0e72cc5598e36d250478a325626ebeaa611e978d507519e24d41345730958930ea598f511e4f415663a3e23e5f80b359d1f31c6d92109518e9594e2b6a0859c5f98e152958db49423c24c5d08f8ea1dc47c47847aa62e93218e1462a47711e429450958bf2645d9aa11f23c2fcd517d2cca292217e34c950990ee5c9a2c487e2a614e5c4db0489890da5c4b30fa959350b916290815e4783d9aa28c910b710e508508fa1224185090a1625c9a21621622dcd10a72ac9515417e4dcc70a1937494a912536c11e5f8b3a8250c9b82bc28c8f4dd7d34547)
(k 8 17 0xeb04f90613ea18515732865d8468b924c484688c717269a761d65989a82e53b27c5cd3f166798638ab0e753c354a198e3545b94f09f2e5870a7afa555254ec0d34fca79554ec5157313b1727989a9ceb58312be853aaa2d6b9a76b287994f54c2ec638b708334c4ec5f553093585350578834ec5b93e1554ed6b09da8a6d8518db1552dc4ed53594d14ac54c1a61455acb31b6b98156959352a6b5ab61a6a793227e48423e9a9e61715ccdb14b0ab0c95c46dae618eaa94f4aca70eb2562e210e959662dc57c4c9a611e6d88fa6a68a5e15b3454705945b4c94ac594db2f24852f4dc2a4979430a1890ac69b9b65c4604bcaa61ae9d89ba7e4d541))
(k 6 8 0x2a45f89b8a49aa2cea29a20a91a291855a769f830a4ca46524c70d512f5145cc2dcd14ec1dc6aa4616648cc74ac2fc638a531c548d61a62ec9f95a132254d11871a2a286899f35535)))))))
(br 103
(br 129
(br 99
(k 9 17 0x43c3a86b2ca57c1d5351794145ec5ed3115b41c8f8f666c48d8b028c6b0f62cc614991040d68fabe1320871ecb517241ad615259429d1716a6d848ca71062cc5985b0a51ad0115b4f427a8f8f607b47cb3acaac8b290136c2cc4c88307b27c528db10f0db4bc9194eb9883853a462b69091314a5188a898a2626287847889ace22a44d0716753c1d4b38872cd2f11320e8b8598a5a0e91811a5488a93211a52b521d487891ace8f8ce10729e2cc988f24553b61c4843c51f08fa7ac58ac8ee22248c1ed1f59c1ec20cbb53c45c91855a3e4eca794e0a936d070bb27a2ad7309e94e28614a98a22276838a7a2e2964ec6da461731ecad8c5a968f8f2055a3e23e59cb309e966a7a5e50c9d9070a51661762ad1f13b41d2314307547cb2a2e338418b98931ac2344f89314a5d8479b625e59cab44d6316111f0ee345652923d4988a081dca52646185294e1322da3c92f2d41265a9a280824c624992d45c8f50b51d42644988f0ea52a7a9685587b0a31b624c469230f65382ad1f1dc1ec832760f64ed5b0a71064ed4f12f0f656c4553b41c2e42545a85aab63584194e2429d8db50c25e8f84f4e709520c91ad623ead93b2ccaf0870309aa4a8354951e414c3b852a2614a9e853a0e4c816c7a94a2ac254af21414e25420c9936c4c53b0992ac2146b14323e12a4c84a9663d83d8b30ee1f44a95b0b34ec6d8a70a51ac7913b25e12a2943a8d64796a059294a4931234214438598338d65288f0f610e4c93b2e4d3)
(br 120
(k 7 17 0xc20d25a822e47c431165a9321b48388f28627a22d1f2d4658c3176254750d512a3e81071a48b2d48509923447c11623eb2ac624e47c97a7a11f246218f54fc164550a7166254af2d4910bca0e2f28f94a0951231a4b511a51531107069132d49430918995e51f2c447c21d4b0f514e53c83a5e48434c8f96208d48c8886d4f4b9)
(br 106
(k 8 17 0x9511e2c45284795212124e4788353c24647af211114a8b856d2709927e19c5852759c5cd1748c979662e65e429ebc8a62acb38b1242bc8b98bb48c771233444d5491231673443454706752d8505988319c479470bb4bd3d12308f166a58a5a925cd1747c14a15e5a89912a28e294499529e8a335c4cc9385ca422426891f29222247d792c2a189182c95e05aa7e55cad91748c2d5112cc4f43445653d079584b349c57c65a9e27a24e519ae13d45c8aa86166978564af1592d40ee91ace52c2bd2f0870a54bcbb47d010ab087146598910a096693848976059a7a9192f1ae5786b94343c2ac19caf2962ed1f3d41662d8830cb43c24e51c9793b2da5188309916c4882aca30f62ce5d93b19d870338528a961c1ed732eca58689561664cac61761541ec20d8721e3c8ab2d41a2b69612ca2229ea5a0a92ac9d85999616a4ca7e0b391e9d85297627c1664a8991ec51cab34d13)
(br 92
(k 8 16 0x22c478458f64f8831e41cc41c8991f1ec9315a12322c85061294116b293211e0570931ec7910c4293f1328a82646b0f62b43ca7a16614a4784793e0a51e44393b0d64d445d0522649811a498b61ac22649a768a84584ed151134149326a3d95216a2644688511655821c7b13223e14f4c48f8f60f69e9260da2148287b22c1b44288d20c17d455311625853b0850f651c47d072acaf08707d14a59898a9e35c12648c8d1052b45a88b94a9e8c384f8a514723d2f19948c5653547c2d4689170528cea889aa1e126126558a515210e2a46d61c20d2d44cbb09311e29420a21c67058a0e3e9161ec20c4787b2b43c88390508a9651659912361447d4921422e3588726426a1329ea0e4c48b94f13547c29d0508d15a9088889926a898ee1562949788f1171ec48c8d2ccd3)
(k 9 17 0xa344c35d3d26256c20c22cd722ea18518a889f2c443cc316316736c9196a07d48c8b11728643c589a62c6ab83d897a7657a0e13325e54931054a025251711747c162698ad43c1528f91616617934d1f48d451171072ce2cd230b545445c83a26b08414ad12a075144b511712445c918d21232d44a8f233650449d6522a5485491723e2821524c52322e1592a51f58c2545da4e0368ce598f218669a8a1161590ba3d8a327e12628c418e71ac4b48391612d28ca3a4e24e9196a2f230a1169e96a07928d311a207928c484919165496225a4bc9088992d49c28e9394927a8b9572465d853c52a4248c568bb34d5323c32c2b44545a8ee34531131524246659ea0b512f55cb31ce51c93854861996919214f42fa5956327a24e1a23386889928c54a8e27a968a895912754c96a5e25e698938b08ce9f82ec671522645a88f13f59c2ec5aa5e3ba2627e4bc404348b0a7a5a94e2ae0c928a2ec6725a2d46986895e12a2ed514bc2d4a703983395e2d469b1691845a4e132a3a3e14613d62ca391334c9d85a8b124245827651a264bc91aa22765796abea4e16ab294b15d17d2cac3a761169e9470a315e97858aa20952bd150c595d48cd3033a5e898579592461f53304590634d2159c22c6989795e2a222d352ae5151f41cab)))))
(br 131
(k 9 17 0xd108b54c1f4518774d44592a11f22ca90f554c34455d1f2bcab0ab08d47c9d98e1162ac7395748423c484ab1ce18e2ad530e74d4930c71524d9170af18e43c51d1f15949c4851713613e31c49cd121e4543351f047cc72bcaba2e9d82e53b2b626ca28f11250d12bc909569985591f1ea1162bd210951dc126b98af23e4ecc713b13614322caf45c0832bcab17931ca29a2919862c6146246a89332ac9091711621e22e39a6e04a8489a2b386b23e246ad9562c29d9172bc78996049849a2e3caca1a227c638b53d45586391714b24c670f50ab1231cc879a2a884d55106731d3b09f1520732ac2aca93448b9968986595112f11eb1823d8708f58c55a4a0f290852d2309da46558a9a4245c8b0b116aab84ec979231cd0f09193b2ad271572ca54c45845a9633250c672462ce50d3b12f2de4949e89193d29c20c5392559429c4193d2d56331cdb0b517247c4bc48c48d1f1ea55839a8a4dc478f125425e47c9552422c54c91862cb927a45b0e4bc50c22d1f514162788a4a8a4dc9545c0b25285292f1e41263c9491f424ca483d8f24a85b8931a44689291f14945c9791326427a8b89ea5e24c9a97213626a8fa4663892892a264bc2642b44ca462465a91526a15a90891a4a7a88b8ad5244849336cd3)
(br 115
(k 8 18 0x8ba760ee544579669984893e13e428872ec478548b31214ec2cc4c88f45c638f616611723e598c74ec8311f22c2cc2ed1724c4d86a8bb28c47c19cb32ac4cc1ccb311621e45c2651f31cc308b13b2ec49d330a90e62ac9b8ad47c3550f054a4e1169094665847c6a89b2a45c93727e1362d426ca91165151712509b176a182ed434f43b847a6e0ee8f98e22e4544cc3551108f455671153d431c29a021594549d94349426d2f26211652c9d85d9aa2e51f0264d522a4fc929362ed371175144d55b2cd23)
(br 135
(k 9 17 0x15e8ba860cb45d3303ba2e6982ca82a665342bd171a64bc24a82aa66d8594d144c5249f9131a61652b257489a0a6d889a5e2461b66b89d8871aea1891ab6176b3a5a5e459c6daa21266b849a7e8989292f4dd530488954d42ae4aa4656c9b93b58409532ca595309534c4ccdb4dc54d2545c13e1dcd30d336c688919250d147c8b514731170b544c5785789312322c9a8a513327c4dd172ec11a9b9a65c86585f865a262f232c5d98547c143254cb1a62ecf504fa2647c774d413ea19161464fc5388b17626a659521a617e9b8918ee8b8a58a1a762263d813e2dc790ea2c49511a658518cb22c4048993704a996579222d428c8f9132a425e4888d1314b4458a92265d9a26a847d350cb0af4dcdb1372868b9e21361362624942354329c9b94623e2f226c4448f94b3444d4f550c47d3b30c1069684c83596a4984c89f06b2d4c30832ec30d3f0791ea2da968e926d1308f9132d444ca307906b254a70a71dc468468932e45cc8993214e47c3a94a11a454528a1a922549b34c20c3b84c93613620d6736cc7)
(k 9 16 0x27a5a8bb50c5789b1662c61365789e9769980e69b95e20a5d93b09f92d1cc9ba966583d96f14912313d524af1cca593f0a50e64bc4a9a62865d827a598a5b1635c73286a28a79432c624a1232ec96ac2549372de4fc4dccd23c26c9184d89ba02136b2890a7aa18a1847a7aa798e0ea26e50d65162789b619622e12a15654a4e338a8865a4e2cc4d4a927616697937163484a30b18499522cc96a2e1262448ba6a0da909761762ce4d8b712103ba6a8f84da2e2143549a9373d49505592a318264954fc9d8ee558bb51cb094f0d547c1aa1cc558872653f18f4dc1e49ba421aa5851727c2763d54f13547c404294b92c28b8979114dc22e4c8439ea4ec2acb707d1328898b4fcb304297226c264b308f10e26ca508f13226c4194627c4ec950429325584c83b8b325e3588f06710a1f4ab13e5a98e6982dc9796f0914dcab22e088ac62a83092519c2c2a0a5a478255370ab4944bca79372641dcb50a545cd304790a1d45a8794fc176214ab4cc0b196720c548ce0ce46956938978bb09787aaba484c289534c68a6e35c15958ca8a6e585330b197634d171cc2541641e4a089320c0b2bc89526419c4c93e5a8a509923c23c4293b2a4152928214a9264294b726cc736d13)))))
(br 128
(br 99
(br 84
(k 8 16 0x40c44c8ba6a22e22e53a4e26a24d1f11739c40c6d9354bc2a649a4616631653d0327c73873a1e1268bae641c4f523049ae68985397336c4dca589328222e9a9ae09f43c48d2f14125e8994620622e5cd2b1650874d5131734bc27c29d2f1ce518b989348c7961c44c9786886b14e51c29d3506b504226878d129e5049340c6d84c4bb39d2d06da0e14e91aaa5147a9654bc9a847a5a206958e706d8b9a069788f0e72fd1712f1ae36c8b88193214a1ac438c60d6558518db1765b845c8f24d130529234bc5b96528e4d48989a9ae25648ce707b45d1f58c4d439c3ad2f1842ba899271cea084989a9968b824d1319643d230a092610f24c9936c20e898839d647c87849a2e2e6184879b6358838eb26a53a7e1b614a21c51d2740c12a819a24ac4989a9d648c21420648cdb1eca70594a74f43b927264af)
(br 80
(k 9 16 0x4a95d0578418f26d89a89e95e699321b629820c791dc6d8832bc4788713661820c3b8eb2644d8872cc19c7d04b0f23ac4f423d2f2262c89a90e2ba4d96a1d62264d91709936c264b30fa0eb1649a96a9f85b87d1ce22610e9589b30c132879b65182dc55aba4bc12a88859a6a1d69796a2a641c60d272b61dc1e4a313551c49c2269a8ee8f82bc950f21f48389b10e9782e81c8f21ea368b5444c309e9b626e8194319647c4dd0709b2cc41c6da568b8d615d1e41d44a81c82586b1e535073164b50b521e22625688887a462568f8f226a4456311126a338595354b4c312b22a11e12a87a4612a3c852d0f4d44451f26443c0fc87a224d44f91616a41c9593d05929459a2e4984987d0368934d56316a2949685a91721436c6189f24639c8b1131b6454968d25d84acc3087986818a5881a6a21e93a8e47c30c4f9d641c40cdb12b13e135254ab0ab186a590f1b69781b63b9370954bd0310f4ac1864a9d62e62eeae8aa98683a460ea40c27a6d84993d0fa21452a061786d9634ac4ac1866dad24f50745ca7)
(br 90
(k 8 13 0xb22ba8b9110b71ec3aa226b9030724f840d8529430c4da5e3592309f0b72553510321e47c2cc29a2221e166919135742fa918b226a8b8195352549303d92645c34c7593e4bca70bf11f1d42cc47c5f0f65985f8ee3a841c9320d35077114226598a99130bf1dc45d491d4938c2a7a2c81e51724e0f29188509316455c3ac9322212681a26ae8195350850ce2e92a4c91f25e2fc9911e26a5285b8759262ac1ae4c90e9f89a8fa0ab41c0cd031d64a8558b994339c4bc95ac618683883a7e15d26483a4622648c2ad1112a758ce2fa2ca5f5630adaba61dad17d25420e498b34d448d3f049a6a254eb1e42069a90f1652068b8af90f48c45c91a3e2460872fd6727a17e3c89aa962ba4d513444d31842ac54c8b84aa1e5648f84fa264f4d309187926c4a88991723e4984a95681848c9b14113f54c9303c9362bd2f12f1ec1e49793e07d184ab3acd1)
(k 9 15 0x2ac30c6922e2bd0304595628c47cb713e1162b89f926898126699462bd0f09313e12621e5191130c22caf1132dc790e713507548cb308fa464989f10f0cc8ea919172bc1844bd031ce558a726440c1cd3f06134c1d4af0930d31d64f8a704795e618538f6126518899232dc7903281e92a0f642a062562ad071351112463c9d6222978b316c47d2722253a060b330c771172145f9d651c3d83da5e1668b83c89530c6053d2bc3ac9f045a2641cb71d426a48c51a0e2068b89fa2629618654c79226759264c9a20b22fc4d87d02c966116174950fa26a47c254b31d43ac1dc951b64f4a70f42464bca70a294e5f495123222458be93211624c5997d28a1f44f4be92a51d1708b08ba222ae5dd2329c44421422c4288a255171ad8514309347c40cb31031033ac6d94e12640c7d0db0bf24d47045a2e1b65384592624e3d8a31ad351e44d44c89aa7e12623c4289f8b1a6a4c8ce0ca06526449a6a3c89f89194e45c591692f226a9f84fd356149e88fa8a5f49509f91f09548d851791329a9160d540c3544442cd1724622b0a2264445e59d282534b297d067116c0a6a29a19cd688f90320ebc9890f22cb0e3094a08a29c36c2221a4499b68b86da2614d614eb254cd))))
(br 106
(k 8 14 0x43ca311e4993e618a5117186598ab162818091a4e5991f30c97a065784885285a8ee22e458b335c589760931768988ba3e43cbf04f42468b962162aca062fcaf12328c8985d8818b12bc2bcd143ccb11716e1150a745c8f9332cc4f8959560b328c2ccaf13e1624d85992611655a065a84f99616222e2c824c45a6a3086d08b1a40d2588fa0c24682c858c59244b52ece70c317e2062bc45891a7a5a85aa4e13e4bc3085794e0952bcbf0b52c51704d5154bca78d726e4ac9394614689829caf11a0b32fcac8b11dc51c9aa4e8f84d8b30bf3445449f089ac68b88991616245caf2ecf309a8b30a3a6a5249594b27d1f12b4dc2545f8b70b717e3b84c9662264f8af45c27c1dc13e9a9622551f059a2e2ed370bb21c48c8f40c27c2c51f2262ec658771472fc32d3f1160952c448cbf45c22c14e2fd1713527d6716714e24c954ac27c27cb111e2550343cd3)
(br 85
(k 9 17 0x32c579a636c818eb0afa061d634cd123c22c9f17e13548ca482554740c4995e11640d232de28c5f13e24657a562069f81426193b246578d34cd0725a0a740c515274bc2667389f8e74bc48ceb09a9ce8189f9ae0eb27640c40d2b54440c9b93b2565789da7e2566986989f2b22b281859c6b1a6689534cd0745417693823c5796e27c9f9e614929ceb0f31663443acdb2fc1669392b206738799ae88816a6184d4872ed0302352340cd30889274d45490308720e1321eca70652bcd13ac6b86694925e40c4f9352b279848ceb04a85497e758b309139c4ec7593e9a92b0438a73ac578bb10734cd112b1834fcac9e6b78a484f8b32b2534f30af1a681a6e1332a47990319a3ac30cc38f328e14e9d9a6a2a3e0d3344658c31370309a69f89fa3e196938bb2dc36c4fc8f4bc28c4fd270cb2063ac698724442c4db1764f8978b30b71a69f89f0bb36cd712706725a7582146123e458cd12b28c28c931332ba344bb2fd13)
(br 71
(k 9 16 0x117196ac8eb16e226a38a39e69388b8f322615545d0322aa08818a91030aa9866155909545cd1065a821a45388d4fd2308f9e640c4bc338588b722cbb08b3ac344d35141765849f86195e8b82952341c8881d52328a878968c322e899b60d10b540d230db1a6838d70951861866ba2e24689887a2a1e617681a8a4c57d1470bf0af3cc3accb1ae1965984f9a69f89d9233ac5155916e8f891a1e4b43ad2702ccbf59d2f12f41cd10798b31ceb19132961e691a2e1634bc79896a2621e9889790f1571ea8394110f20e68834d0729d231231632ec2cec594f2c657a2e6dade09915e166246a09d645c7997e28c2a4918f315a14e2b42bc54a2e284db0452c4bb1230f335c8b8bb2065a88b8599174fc45cdb1232bccd05d91327c599231410b729cdb34c14b4bd0f05da068b8d32b61b6a186990315945d23081a2e47cf31412b25f44bcdb1e6759a29b88184bcbc95d29e6d86d98612d2ec61a061a269a1e16a9884c85b2be186838599e639c8786ba0616e5da4e14743c5b8b317e12d099444bf3ac30cd714f2ba334a085d9866da260689b6978f32064fc878e71a68a841c5d89334428c3d4d311343c43cbb36c0c32d42d4931622b651a0e1a26d8bb40c2fc5d9d616673a460d72ec30c2ecd740c40d3f0c31762cc8b45d53)
(br 155
(k 9 15 0x8791736c61ca92ec48c8b94e6d8e71d6578b10bb1b611a579660539626d8548a32dc3ccb30a73ac36c5b8bb2bcd10bb12f2bc5b8d72d42dc6d8a31762465799a2262228788781ece748caf07b11736cd714622224645cbb266798a0896a5e2829189fa3e7597e08529c5e4578b72665084f96a1662d49905ab0a2c46149911445ca381d4a136d490ac85f9b68b881a46ae85a8488f213e2445190a05397e2c87b1464684f9621d629c9911322e5984f8fa28e2fc9b344d307599a0951a2578a393e22e5682d47993e539a619a1326985784f9a64a8f30579b6688a90d31ec2bc9b0db3acb709b09995e44c879b61a21ae5151712a6983a53d48c34c988d723e7997e0612b45a86d82ea2e4883094a16a4f808529cdb0ee468b712227c4d8d72a41524689109121cd12ec650518518bb1b6549ae1ae57810e2dd1736c4f8a70a33cccd026cb735cb51410b32d44bca09232a44aca70f32264f84453315e6d83c85dac62bd172fc2dc578bf0b714627cf314e2ecd11231231b64a8919a227c1764f8ad9033443cca7444ae881a8216225652ca70b117e4d827cd717e47cb31590d636caf15d2ec35c574692dc2dc4f8bf23ea283490312a16ea29852b51734c73)
(k 8 16 0xb710f32c758c30b71760b72a4f310f1e42ecbf0bf244618ce33449c30ceb17e3cc2fcbb26211741d2b11740c20c498c3176196818669e68f87390318636c2a51743c8b103035cbf25e8b88ba0615224c5295947cbb58c2b426a56a1e0872444a84891a8b845c43ca724429c9515a6885388b90f2fc2dd1f08b2b49934c36c69855cb390743c8193e13e97827c8745c41c256879b64fc43d131d618697883a2e3ccb70bb25e3cc2dc97a2645cd711720624cb51466188b045986878a90d72ec9f89f39c1ce8b86d8a911610e8ba0e1d68988b8eb2544c53f09fa0ead8618f32d483aa255c48d6325a44c8b93f4bc2a49988b08712a698999235e459cf543c2824cca90a945c2a49535cbf10317e3ac8f90f0bf1d69782ec8fa2e256878619d6458799173342fc1525f8799768b87985d9ce8f907206b183cc57d3547c11f2ca5f86758cb784f90e8b854d3535c4d44d51f13b4ac8ba1e69a8a2bc73))))))
(br 93
(br 105
(k 9 17 0x44c9784bd132466d96e12f09ba5e6da2625e95822d1348cbf099a262269a85788b2269092b1668f8599ae2664dc8f824d1f0898d24f92f1663387d1364f87727a36c5992f5bc4386d91f13e25e25e5c89e5386a8468d25f8488d112626c2fc8709b22c2b47709ea22598a10a547c50c9b93ec381a4771b6344598588ad25e9b95e04591a24cad1362d447ca114a23e598b7a5e14a2e4af35d1712f13e26e3c4338798a518627c4194e8f84dc9f21c27c9191e29e1268f89091e6b80ee162284cb4dc4f4b3286215171ae15627a13e2847745d1f117504117484978979b64684294a21ca704bcb92144891f344af40c0bf1dd532464ec1dd3305950c23e2948993e2c4568a11729a88b953172458172a3a2ea482d66b97229c5b89f25e2ca2664fa8a14e2e4d50cd26659c9789f45c1dc27d114dd2b0b915e06329c45c3d95e9b8284588a496a9b93e0fa6a821c918ee30c8f0898a390e5c89f11e3545891681815e4887714221d3710623c4948ba9e1371952b12f15a4dd13097a6e44c8b8e66d8a9854c9f23c56827c8f234234595372841cc23497a6e488508488e60ea27c1d4a115a1843e91e1c8488488a111ab2915162a285389b92f10e4f83346d8e650821c5b96a478ad04d8ea5889208a06b29c4791a2bc3d8ad1621f4b93450f)
(br 87
(k 9 19 0x49a868b878953054a4a266888235331ae8ba6e4bcdb06da1e9d87310a166828bf1168b8878a924c5285993311724a344978e625e538f136c55a5617e45c29c5f95351c5592f26e918958889b611e8b92349c43cc309ba46444458548d50b34cc2a42a4d51422465c897a6e9e8959168b84c4d51728784d9171664f9ce22e4ed1f10521e484cb04f48b2669092725e1364f90f0bf54c17290a921110bf51c9e93353c9394336c4bc3551f2cc28617ea791e2e42e45f8599e23551f1231aa54c5ca7a23e2cc4da5e8b9e611f0753449e947444928549ce2469b899897a5648c14e9192f4dc4d41863b9a227c354b32564dd1f4542a64cd2b12f26648d370a9a5e2a6478549aa2953d0c31e62951f02ca7a28448c8f08f47d7145ceb09f0f613e36d370b91944988289b27a4bc589aa0f649c4c49594743c91879a3e256739161ce49c97a820b927a22a5091a2c4284ad14a09226e2a8ea02e91a36c358ca27a3484193d0874dc672a45846a89e9651521dc1dc594dc910979052b20d6b28db4dc8507b11a11e20c4f8871365485c96211a5289b8b90b94548511410648c488a53545886591f594a19168b81eca91170851150db48c2e9529b91a10e4885548d32411a23c428428f69b9423c4214908f1294214b929c06524429c479b60f650a6e0a112f23cdb54c5c8194911721d4d511724c2843a962688689562562ac56c8f05588f62d1f30d03)
(br 150
(k 9 15 0x1ce91895a4e3cc9a8b38bf1ae2ae35c4acdb1d63cd3d13727a35d4f13e1d63cd2f0b324627a27ab59e639c0d51dcb49e631d6309f1ce958d747d1706b93d2a42fcb30d70d747d1711713710ec59a223e6187991732c1a24bcbf23e7588b89b8f12a27993e0ea2844bcd7054aa64ec61aca25e1d4a7ab66389b8aba2e49c4f54f06baa22152f0bf27cdb44c4d42de4785489f35451d251594dc9789b95b44cd154ca49e61d2958748a935c565170a518639ca398e22624a4ac23d1329ea986892515351c979174dc4dcc736d0f0c4a9e22e0bd95345c8f4f4d705a8ea56c11e45d3d63cc709ea2e29e6b8c3156bf8639230b395916247a2eaf84f55f22e738918b313d53c9b89eaca44ca8a5e2a61a111ea3a6e1a26a89a9720b929ca986511e5ac2e4c30aa90e688d554414aa387531d0f13708b0e929cb58b5186878e70e949c60d172264f84f8344ab29c27cd50a72e47888b9ae16a3449e8528ea0ea295230a145cc747d03)
(br 69
(k 8 17 0x4950f12721e43c638a144c9d85fa8692863a42a3851cbf05f9b62824f45293b4855721e6b854d052262fc9ea56089a4a4c4b3a1e50c6385faa24f52305a478a8e89a3e17e58c44c494494f129e514db23ea385f91f31c50c8f8a29b69e90f45c21e9588fa2665844c1524795136c51cb143c9e82acb70b929c4f5171173c43450f47c2e45391722623e29d0f27a939e60a7a3e3551127623e9183a4c70e95144ad051622626aa1e30e0bf61d3d1aa8b9ce0f10f151d1f11f27c23c7988708f91e618db14e8782e478a3e4f487a2e13d354e707b29e39c2a2af8be20a3a45451343c45d1f35d03)
(br 177
(k 9 17 0x26a8a855d2f1b647d130a711f27ce70899666b88985384f98635c68a3e8197e5ba2e57c44c88a5e49ca18c327622614e9789f07aa2622e4997e6d889a462768f8cb095a3e16a91891a2a2561655651f45ce708712129ca484f9a223e28e2a647d2f44cbf11f2dc4bce70d122629c6d92f27a9385284786695947c97aca23e1a4978ea2c435492a2a8b9e62be45c23c8ba9e4bc27c6585cc9f30c6ba3e0d54bc4f9ce0f347c29c8f1ce35d2701fa3e23e43832ca11722d45289e11f13d5f0508a513d4f07b08d32c9f0bc96511747c9e95220a5087503a8c25a91e63a062189789391f04fa568a84bd2b29253ca1897a3e8b9ce34448c8b98e0a94bcc1a260999ce8f99625e06123c978b512627c2fcd122e899b624e0d14f51f1ce4bc53ca182c55947d1711f44c23e4dd131b65f9e62462462464f537256979651ae0d115624c6d98e27d1322a49c4dc8aa2e25e29c344870a727c345170873cc6ba3e0fa30c8b89f10673a063382ae35c498a116e0c2479b689873a3e17e22a7393e0ab2fcd110502fd2b4cce728e28a4546b95947c8988a85fa666d87388713e23c689628b847d3d26a13723e688b726a898939b60b94d4738b32a68a83b88f88f8d23a85551f2c447d3328a23e2d2a7a5e11f2e4b0a2a8b9e61b611e6b91713e2b213e6584f98635d1f0870ee28445c4f14e27ce740c55)
(k 9 15 0xbf14335c35c4bc9ba2e24653a0620645ce706a96631c25e7393d45c45cd711718e8982841ad1726a48c5394f31c4bcf31ae81a3e0bf44c9291124e25e798738a7a2626e9192740c31c978f317e44c4d4e747c09b23cc713e8ba8e2562768b92328644c23c8b88b91a6d88b9e618627a8b9350c709f30c4794232447c21c8b98e22e6b9412a42344786d93e47ca70c70c7284d109f2c50345444c27c899660d526a8f9ce2a68780872e51f2269a9493cc1728f89785c8d539c9b9d644c87a5625e5f95b29e50c5953709bb1689a1e26657c9ba463ac8a84988f14e2e2798ac93543d1f3444dc8985faa66b84ad2f12b1152229ba4635c2fc2942ac911429b89791e17155c9b92f12f2d44bca535c1374bcbf27d1311125e23c4dcd71370cea6a9594911e14255d2554c1dc5b86191e53c14c68a6e13e1626897e1426b86203a942234528aa78a1e6d8738538d74549191305552326a3c4a71aa8f86891e095a5e30c4d4e947c88897a264f8284cb1132566183e9ae1371724f8d54cc2e4e71471e223c5c94e22a55448d7d185564d10db0d532c36ca99ae0b935cc307d1ae4786b8c3192538518ac91e162b29a214e30ce70c50f40d51))))))
(br 83
(br 143
(br 129
(k 8 14 0x1211d20e94d421c8b13e6587997235cf11654dc63a8e0659a2798a38d134c63ab21721694d54518e1352e55930c0e6558c30ab1a65ac4f83e92d1926194f16b26e5798e068956698c33cd2f0d31e21e23b83a47751456465a6e0f663859cb194731c789370c35142ac498c334c2c4438638f630c549969e81a69ea6e115564c716b554614f10d1266a291a063926324791563cc1263c9a621c618579625ca461662b20d1564cb4dc648a596b0f632cd71860d72a461a8a08d106578b9a5a32c4f52326e0ea0eab2a96296b198e0a58f31265c9162bc639370688b115ccb34c24c698f31d622c568d73c517)
(k 9 17 0x2662a44d5713452b09f4d4514950730f2909a61a6488b312b2a42a459821cb32e4af1870f158cab8909564582bd2149cf318e2560ce1dc3452b48cac843a8e15628a2c4d31aa0ee5a8b91529a83ca421562764f89a9866381ec619472766392110e2ce478a38f32e49b95e2565242fc69a7e48427e4f866a425584fc9f23c2de9f8559a622c579a211612630cd11565c83ccf11565989e8d12426a8a589fa8e50c4fc5cca193eb5869a762f291859d2313e2ac7b02ca7e2bc3c89f30cc7444eb13b26e16652d2b0af4cc5944f8328b2a7aa58ad26613d4bd2b1451729d9a619f4acc309586a99622caf02fd7b1ed630cb2665ccb192b34c1aa30caf07b2e4a2aae798b194b27e738514909490f432c514d32b42a4a2a561720f2a296534429459caca8a0a29a26993f15e58b6609334ca4a7a1a227a132438b11526a8698795141a22853d2b2484c70589427882453d52474ae215218e2a42d882242152a48ca0b6958594a28ca4f86995a0d5484770f10c3354871234dc690c713d23c48c11eb98b6578599a613d685370d33c424c79a8a06131c8b254eb45c50c5b9470d517231c748b74ec2dc63a462a2618d706a9967386154517e21c4a85646a9a21525fae2524f343c15b31c2c663a764ccc30c724630d2b1351e22ac4cd1728e4eccb039a5625678848c97a566893f2422463447707714b344254f145c48c24d171866382ee9aa460ae18e2e49345c5591669817261863b062be4f8a295f2d2a385c9ce9a89994b45c31d3b3ad07))
(br 138
(k 9 19 0x9b811e2fd21256738739372bc2bc7399631c15e9b9b611e6989ba7e918d72224ec4eca134c5787b1061a64984bcb34cc4d855c5b31c2cd6f05b4dc12f4dc6558c555332bc31c589a61a6a29b60d331c6d8b095e6184fc6d98e27e494ab94f1474dc9586da8613d36d331a6579961aa32c619ce02dd2b57c9b9a623c354928284d50ca9e8a786923c4acb914707a53c59a6e0cb4dc6392a578142638d534c9f3ad1703b9370a2ae216a2e49b8b24bd2b09f4fc27d351170735144792a09f59c9788b895a5ea288f12f4ecd134c2bca909d92f0f54acad8a1a4669834d2b2866184acc3246578284d313e2bccb31c514e743c2a42e53b0db20a638d10c319634d3f2b251c57c5f5474842ac4acd30c712b34cdb4bc1d62bcc30a11722acd3073156658699b62be36c2852f1874ec4ed3f31d350cb0a2a561a2a194b0af32cd30b29a66d8698af2667585cc34d4b31d3f45d07073a421314852f097a9e1d6738548b912a57a5636c172698a90d51729587592b11e578c2859ae215e4aa7a8b89288b8a953cad94312a4c50f3cc48c21e2cc468b134c16265952a28af16a32436c888b51171a648cb11660af16636c36cb145c91859a5e68839ca90a92446148d325370218af12627e4f88535c3cc19d1705924c6893511721e2345790e10f22e359052641f4b134c518478771a211e43ca330c35c11e6bac61ae3393f0852bca90c33acb90b52ac41c478db1262642549784d93287849a9e0f630c5593524636c18b5cc9897719c9da5e14343c4c90709eace41d2f5644eca3a9ec385a8b91232344ac99192284ad84c8750850e64986d8c91dc4187b0f41ec6488b92324c11a339b65495e1321521f45a88561c9f31d03)
(br 163
(k 9 16 0x12d1052bcc71114fceb48c18e2224848b27e4b4eb49c978e72626b93d1051ce9b8ab1e22764d4c713d024c4198e9e95e0e72bcaca6e9193f1230db4dc2e64f44dc9b48cc729e97831d3d4b432c61a4636c4f9054c4a1832d2315e9e8ab29e9384bc23d3710627cc71ae26ea782bc68a6ead89e8c75242429ba8613d294da9054c51140c25e818978818f536c5f9a62066148294611e578be8d3186344a7862d5b29e3c5350a31160f126e279a6ae8619794f5210bf2462424d4af13e4bd330d11d62465485145591e2469b9b61d62a29993e92a0e28631c4cca1aca2c42e432c758b2a8648cc70db172798a7a0611a30d6114b1a659c6b863a862c2919aa116a2a7a08b0db1e65791e15e5c8a29a61e62ce35ca794536cf10d30c336c30c58d6550c6592331c29e1e257ace19648cc728a75a4a0c709f19b2bccb0af2c5030b114304695e818818ce20658cc7594db0cb3cc26c358658b74cc799d6036cbf1a481aca35c4a9451aa53c35c9f34d37040cb289e2069f8af34c2fcdb0af32c26cc30eb142a28c58eb24640c619e223d0745c28665848c1e49f14320c358a315b286498989866388b12d0748a927d27057a6e8b883a46658e740c0b926d670d126a1aa43a864dc919a2574a493727e4d48b9961a226e355175ac3449b89ba2e99843ab61362c44bcb910722cb584d95e0632bccb11753c61a064ecd308b8b117e52d250cb11734d372060d340c578688bf2a53109b524495353cd0f)
(k 9 18 0x40c2569a8a58951a21a66d90348d070659a226a818951313547893743c40c2bcbf15e2b6c48284cb57c3d55918f40d070a28ac98e819a2574b7945624b885150334d2f0ae98e41c31c819a62b26da6e24e9f8939e63ac5bce748c49c49c57d2b41c8192f12f19630e638d308f26e6d89b9033ac3ac578d32b236d3f48c73a0a25635c4ac459ce31c26e6b8f113731d0309b12b30c558b316a39c6b8db0ab34d2f05586d8ab186638919ce4c53f29e40ceb44435455c3ad272064781a48f2e45f852c799ae0c336c9598e16a29653cc740c40ceb17e06b98ea59030a5abe2fcd55c414a63a5e9686d86194b0a18ea6d98e1b65c44aa461522e5030c30d5296b88b592a186818aa93748ceb4fc31cb88b928635c8182546ba7e27e5cabe196a282848197231d4f0b511631c5993f2866a84d8514d72aa95a5e1aa5141e44c98e5f9a61e63ac1ae798eb1a64bcb91432b25544a84795f5bd23093ac22ce91a0612b2467582847536c48c75875a5632c48d071a44acd725e10648c97a06638418e70f348c6184a9a60b22544ac69246758959ae6a8554952b22ca564a7a060cb40cb31232b24bc758db34c12a75ad61235552b4dcaf45d3d10f159444565170d71465c82fceb0eb39c6d8d72d42e42e51758405ba6e8b9252a49186b8cb43c58a8a09f49c1ce958db09f4dd1720eb183ad2b24613e8384bcd116a25495a1e22214691a06a88595111ce41c87811a658509b635d6516512a564af8d74f4206b28e755423440d3d2c5171031b61055651720e1467387348c27a40c9a8a939c45c8390f24c91835d03152798eb1625c82942956545c45cb912341c61ac224630c1668b92124622e9b9d613d45cf3354af03c49b8cb28635d5f0570b12e4af1aa2564fa2e53c2465f91715e8388387aa469785153d04fa2e9b94f25e7983b88895f4ac2d6565372862925152b45c28a4bc6534434445c9b26a4ec958932e50f34d33))))
(br 88
(br 115
(k 7 13 0x14309f4dc22a95895a0e55839845956a29634fceb24e548759160e65a8459372bc22c45c73514bf1170455312fd2123c2a4ab28a2449f8e60e6758a311623ccb04f44794722c41d0354c22c47a8a206484ab0792ccc31232622628a865a1e45c2448ba3e6a88188b88d2bcb9)
(br 95
(k 7 12 0x13713745c9981cd372d49388b90f3c454c34454d0f2829b95e22e9692a688b52a645d0f27e1b645caf10f244f30ab0514cb1cc579523c45aa0e22e2f22563a55343c22e6591f44c24c68a0e1d24c468a8a196344968af0af2553708391727a5948fb527889084591f25a8b84c9a22bcb934c4fc2a5371234ac26a8a94741c21c2e49f28e25e558688b330c22d6b1e626a91a3e22a504a389ba0a5149a89a9e26585c8d14b4eb)
(br 91
(k 8 16 0x9543c9192f26e6884193e1e21e243cd31234dc549961e29382763b887916254d347c28a4dc284f127a3544dc8391f2e4d31368b8458d128c59810e6a88b08325e5c8689371aa8786a93e2540d2458b313e254f134c54a260b912b2464bc8f9a220e8b89534c7885ca2623cc30950d119a21e5791e20e5bc4f51713715325635a1e22e43d331cc44c44d7922e4f44dc89942789b624625653d1524e27e1429788b08b23c4fa262ca44c2845ca7a27c1cc6695a12627ab7a5615e99a2e0a95e4578e909f2e450a0e7584dc4dd3d0af23c3454745c23c9e9332565149ba4e1a6514578f147c29e928a39961369983453756c4dd1326227e8fa1e266494368a52e447c478b9454f3)
(k 9 18 0x799a2a39960a924a658a393728c6189f99a6d81472464585592a698698698ab344a31524386682848719c698cb3ac344509b615648487862cada6a818878ab1032e4d10932064786883a9466d81ccd31220a121cb5254c341c20e61854854a8e658eb04584d89509524cd323e8389b996438b345c32c548b50d11962a4a30b912332c668439a2196558668b511e11e518d330c1a2518c336d071dc14220e5593133426e8782acb5116758a9146689030689b67984ec818f31dc2849b850a3e8b85aa6223e2acd10a98e61dc4c4d543cd307599a22e20647c79122698a32cc4ec6a8928d543c5186aa4e0f343c51a6e24e1aa6889b9d28b851a0e2062a2518d32ac244458a33c4cb27c21e20e56c8f54c40c22d2b08fa064d49190725419cd12ac40cf106b1b45089111a8391f1273544f51721e1aa1aa509e611622e8190f0753448f008a52a2e8184a9a222e07540cd148c2ca8ba1e9b83a841c6922c929e26581428b92a13234419c6895645c0e64a8d14dc254f11728389f11707720e4dc8f9171cc4c44a9aa2e50f0d50771532546a8ab2d44d44a9860f2136264751061324a9a211a5ca0669830c78a3e4bca98ab12122e23d0703a8a145d371a613d45c5a9aa11627cb908304aa464bcd512b54c5583c8832e445411e4da2e14323d1f4dc1b45c87541cd13ac091ade47a2e2ac27a4cca38a145c66823d170f2254d14dc4dd2705a9151654cca9a6e4c41cd2b1473c50f36caf))))
(br 73
(br 153
(k 8 11 0x43c618b30878e65b8b50b510f28cb90d116a5f8878b71ce2068f8eb35417e798918c345c6d865a0e15628c4f9ceb18899722fc6d86d96a878b71e24f8d515641c5ba3e2563545590339c0b943ca30f144c8f9aea883cc770959aa2e50f28e16e17e7889e9728b8514d112a2ad0711712a2ac5c9ae6987390339c548bf1665c881881a2a264839ae1d641c81a3e17230c6da1e12b172738bf28e1e62dd1f0992422fcd735416a4f44c8d120a2fcb945caf)
(br 143
(k 9 18 0x1d608b35c5ba7e898a59a60a951cf30eb1ce2cd230a5a4635c79a061032bc11335c8b1ce2fcb92de19a32c819e2354106758cb0fa44c878879ae40cc75ac1a64f86997e2bc2ac6996e26a838e70739662bc699d62b23ac5c93d0eb4443544ad3540c51c9e90344c4ed0709a9d67398e5a83cc8b1522cc39c2a4b90eb4ed6f075a6230a4854722663903040c27ceb1e6bc8bf226564b90b939d350b503c96a484eb0b534c4c875a261e6819aa1e651d4553c10734c81a8a28a39ceb05aa0625640cd32e4578818a38870ee758d73544ac5e4579d60f222cb512b34c52d0f1ae2765243a4aca6a8391312b2b652d0313f0992bc8792b13503f2cc57a0621e73ad6639862de11127cb52ca234618b331c31caf156758578d318e5c86393b1d652c91a0e1a65654509f98e2a4558b7196166578bf3542e64b44f8ab3ac5ba2605645098e9e88720e91a066884fca29d640c344d305ba8a34c5f8e61e657814b30cb540c1d26b8345632fc9e92134c2dca90698875944695e5c84a8a291a2942946108893e166468ea1664fc51c4695e13e69a2a2e60fa0fceb14351c2fd1320e0ea81843996b28e714b1964ac698c4a0e39c4b4b3054a7a2941d48d0755950318513f4f41166bb0e5cd131ac05c8cd2e232ae6b2895a2a2ca688688b51d4172ac92141c16a458578b53ac5952b28a9e9866382fc9598e12a2ccaf2061722bceb0752ca284d33c517)
(k 8 17 0xc30a7a06698db1ae3ac40ce71e621e4fd1310334417e1864fcc71471866ba2639c2e4a112a27c488d11cc5482e49f3ac13e5c85ca1e5184fc879522e45a8c310f34c1d4bf31c3ac9d85ca0618e6195e0b51a2b08bf2ad074d409895e9d98e44c1e428e5a9a615657a0e39c1522dc504b50d32bc65a0e39c79a7e9088789910535c264e70c721e39c6a94f2d431c34c34cb509936c73a1e20a6bad627e276444a2850aa62e435ccea6a878eb0b509f2e4484c741c31ce730c15e9a8bf27e444d14ac21e6393f1131d65b8958f32fc30c0c74acc355421e2fd2b146b98e913f4f4e748c1d6b985f95e35c4fccb0af0af1ae9e90f0cb27c4786997e345430698af2c6a1ac215e1d674a9e13e34c4fcc727618e658eb0eb2bd070799725142bc2bcdb31c172254af3ac2a63984397231cd306b9a636d634ad17)))
(k 9 15 0x13f3443449b0db04d99a5b8d327c5185b96639c2d4598b721c1111ce5a93e2c234491146254bf04f4c92cc2dcd309522e798879b640c12a69a0e57819a2ca2e1d69088990f22e264db1172843b8b31422d51f13e16a8b8698b543c34c75a0e6887aa1e34cb541c8b857a06688a30f30f344c3450708396a8189794f3ac2cce75e43ac6889ea2e50881a62a985785c481a4645cd11463345aac2478578b3324a109936c4f85789933413e15e6694132c950af147254d30a10be99a4a96e1325f84789f1b65a834c6d96a2dc0f25b4b52fc4a8c948415c4c9d62544395e28e4f82caa39a65f82a6b984da664c4595472bc2d49f36c12a4389f32c40c75869a5e36c4f9660af43c5a8d32dcd14dc226b882d42c9372bc21c4f98639d0304f47713e2fd712c28b84448f96a0bf13e5a8b223425e4f4591ce27c5b942598618da1ce4f52101e53d13710e758992421326192f2bc4449f17e2dcd135427c30c2d4db1969f89a9421532469f8aca263ac23cdb2dc2764c88188f10e4fc5a89519cb31460e632c951462141a2428c3164928978592d4a111a12a12a7589b10a288658db09b2144788d0c325432c4699a3484f4a124a28c1a2414a1214c9095a0e23e23e9783692a758bc9050b325503123256518bc9b64c95e15e5f91334447c850d117ebc8578b233a9a8a30d10d130c20c4ca6a1a2428978a3164a10c220623c484690c32844d4990b306b2845911125647c9f2d41865091a1320c2398688ce28c9534cc7))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000040014010000000000000000000000001, 0x10100010b0028000000000000000000000000000) :=
(br 144
(br 68
(br 82
(k 8 12 0x5da1a1764f82789d40c1dca304e94e578538bb07d13a3d8a331c14ea58eb0e731c5781ecab2ec33c8f82a95e819162d217e2ac31c3b89f2ec7d09f3529984e8615044ed895749689f15e544aca4a07723e8b88f89d8fa27645d8531c31d250bb0fa4949f0dc23e5788f9720f6574a09562ae39d250cf1ce23e2bcab13e5d9164281b68d9074f4818ad90b2ac478733dc53c9d09d47c7d06d8c22bd330614850ba6388195e2065da2e0bb1f41853313a2bd0d01e9760f62ecf7073334434af025274a711f22e46c1ce8d839c6123c1851f15e9e88594127a9588f8e90bb50d0305055742d0d22d81)
(br 42
(k 9 17 0x41c5389ba9211f534ae868885a564dd7d09d53c5347d17d45d850bf18e29257a1a2d22baba8baaa22baa69416d42bc27c11f6654d2b2b5885aba45d8501c90ad490d6540eb2dc971820db274ad17e0a627c6d8d12bc3b9e640c2bceb1a221a4584e98e26e65a3e20641c739461b61963cda132a13739c6da461e64bc4bc4bd0336c6589f10d08b40ce751c45d7d29c18e758f309f14f54ca0a2618e6d9ee05693a6b8eb07336c6584bca08f6214c709798e32c7394f13e2e4a302d0a331cbf42d550eb09f44c47ce719e19e2bcdb11f11b21a579e61b612e798a74cc18e5382e8852ac214b90b915656a160c71ce32c5fa1614942c4bce70af5050728d2507392f0ab31d031812262e47494324a99826eaa8ab2740eb19649d553024eb3207e1e63ac818a6045a064e8f6ac84e8a709d18e8b8659a2b4a3e0af0a735c73a0649447caa88fb3a8388f89f44d5109f0559d2d490322608b19674b6a1469299e15541c41d5b29e302a18539414dc544e906d8a341d591a90ab615133dd3505c97e0eb41c1f4db2ac3acb70eb11617e6d95e1b62fca70af40c20e4e853a6e6588590726e6787b8a70a742c42d1735c20629cd715633c24c8191b11665a3e8285b828cab21a31c21aa093a18e5f84e9723083b95e1964f836c658b711f2ad25082aaa21aa088fab2159604b74cc53036c7b2bc10e638db1965186388f9d632cab0752fc32cb70cb10a13a6d8eb27cd108fad212f714d89a955431c5789a9465a5990971463044faba13b31ca5b120ae2063444f93a2045c8ab54447c4ed0d1072061b6868f310d39c8f8cb1355929d15)
(br 66
(k 8 14 0xaf20636c39a662e43dcc70af13a17636c1a49f5f51707588fa06578bb1072dc5c89d34413a5d8bf16e3e81ee8991f54c47c5b8af0b744cc717d2e48b12b22647c2363d9130f347cd111327c40ce70e71ee27639d1f13e3e822c5d91f1a44fa2e18e2748d8959722fc568ab42d8508f1562fc4f9761566791f22c26c568a31d41e68b95e2e42a2c288f8cf2a229285b120cf634caa820cf6855d10b17639c36d411572bc504c7292bea3692828cd1083903344a89590db1ce3cd2519904fa6e495410c7565172bc2bd3f05b857926688a305327c559ee1ee31c518c20c220e8b8289a24ea2a22e35c8d8275332da5748a9d61a21a24cc9f3dc3ac1dc524bf13e7b8b71ae95842c9319636c558318531a24fa0e1035b45585d97227427cb68af08b2ad490d7196aaa3e11b42c11e679172166d8eb49505)
(k 9 17 0x1030a89595dc45c7b93e9b845845aba9582759908f1f41e429c29c9f2743e8611341d635c4d23e5caaa0da22d6d04d2aa1f436d514942065587903189a16e27c7d0c222c9d0b70f4668ad67427c1ed1b0a30da4783e86122e23e4593a17628c3d97212b22c1f53323e55a9206945c2fa3485929c268790af27a3686106d3442dc1a4ab14e2bc31c4594e1564b8349365d87906918e5b8798790f6578ba0fa4f8be95a17629c638730c215e3c8d10790c11a49f23525053a4a1b53513a11e11e6d85785791f27c8193a12e53c27c42cdb29c10327d3745d851a22aa2aa8f91604d2bc1349f11692836cbb13e1b42ac4f92e25646c8b0cf0da578309721b61f41f44b8bb22e4f88b27549414250cf0970971ce4986687b9167996e15a60822cad2fc1a4bb0e708f12546cbb0f22fc9b0e70e72ec6782fccf18e11e7b91640c13d3328c13c5bc79067a3647c45cc711f4348b040c868da1dc534cc47c608bb4942dc15c26d2f23c818268f66895e0ae0ae5789711609a478c104ba6e4088388f8979828186087b9461468aa162ec6d98e0f21286d90d11e31c23c8b334146638399ee1ee4584950b4343d29c75))))
(br 104
(k 9 17 0x1260ea7b828d5b2066780e63d8be9264293d0af0f70f64bc971d51b03a8e62153703dd512143ac4dcf71163a87ba7a478ab07505fb0a10a308795440f2a88bb17d1852512505a9e82069baa21849eaaa46915033c7929a4949aaa21843dcae96901e49313413487634126c68871842b94d3dc678c3216564d685b88a5f55112f0cf4dc24d1f1ec85155234b903dd512e44287510510a5d8fa0aa8a990d1b5412d21e40daa08ba8a86746d1841b53d13d2343e95207b2164bc9e9412b440cc3107050c493ac6d92e49c59ca1a06434af10708f42c5351f05327c0c48d214216b688a20e15ec285698552415e42b2a47c868aa23e23e40cc7079a3e9b84fa2e3dc32c63903051282568619232bd0705da0651d110af48c23d172167587b9e617642ca70af2066d840cdb2b431c18caf20e32a18ca730c750eb08f8ea1455928215e40d4d4bc30c14e1168f98681841d3325647ceb0579d67b8539e615e40c5392f36c25c4f8af32c555540f714d95083ab256ca39511eece8a8883ad2da83dc9992f5545551f6a42ac1e49f2eec280923aad2654ba9412a29ea6a13723e26ab4b0a43442d6d0c591f07b59d892ea5453d083aa2be84dda92fa22eccaaa06d5a42143a8cf2ec2a49f14619d1963695e2ad414549d)
(br 116
(k 9 18 0x2fa1464ad5d04b56d2465a4a39711144697d27429e45aa204ba6629c418654a72049d2162b41336847b8c21723dd510979b61ee638cb2748d02ec8b184a8825e6397608b35cad15e4e82b45faa64dc234ca8bf2e53306108b22e4e845aa27b90aaa813a29d331173dc8d0f242c408d08a713a534615d411617132a3c86224612b575852155103e93a47ca793353413a22c4921a5d541294126368a70a51f53505794a174368810b88da1ee4095a09245c8d0a50daba95513a9e85c846c85294468214b90c11d628c8d05d90a5f4a542c5440b2a88598c71848d08d4f40ee22c85294cf4940b892e2e97d55403091eca94f10b1ce53a7a11726ed096e2ec578a98d28b91e1ec5594f4f45c46b4205954f53311413e5390b5f49d0db544554852ba3020a74dd0b26648c6352f555a112b6544ad890af0beaaa53d815d4186aa8a709312f29c99a1a45d7109f94ec2853853a1692829c8f10b4942bd5313aa8825e539175556904b96631c7b8519821465f89b0971465385393a1261b64e95e9e91a4d4574b48ae95526610b29c29d3d186468aa89e93a8b846a4a11a22eaaafad08234c354455c8b95d246ca9352e515)
(br 92
(k 9 15 0x8515e11625c214c708b22e7b8518f717e9986389287baaa4ba3e30818e3e8d094a308af29c292638af33c1f41eed094d26a29e52822c92b422ba494959256854946c9690a3088d0da5d85185d87715d29a6393506393328c850da3080776855d24a428a325a5287214620e1ae41ca323e4989a94e33c2944288f90b22cf706d08f17e3e83e94a19e0ee7390a08b29e429ee5d83688192523411a959252664295ea8820431c7949404528c7929436a7a27e1ce40c85a9e2ae8b84ac5ac99aa25a59510708fa06ca8a7a1aac8a7a9a3426553d2941841ed030d22566383e87b1064f8638b70af1ac518ee0ee14c8d0c318661a3e2bc97a566384448b53c9983b95745c8555429c29ca50550c2a784dc8694915436a6630d750a79172265d807d1ec7717341d5907b1031763baaa2b51f11333c47c40c9f4cc2941ec690c71e436836aa29ea6a22e42c61855d0b27c2ed030ad10331c29c7747c5348b0a498e05f23ea491627c42c28cd70a4a06618619d6aaa568293a0432ec1264294631c9f8369ee22e06945c2290a29c555252bc45c206428b31864b8ab14e27c4cc5388124a518aa0538aa638f70a710310c23cf72ec1e48507b2664941ec928f21b48b83691e2064295e4689e9552b21e65386b8a192b27c9e9861061d62768190726a0f69e986638b78aaa664f4a8853ab23ac770cf18e0c71ee42ca71dc4f86d0c2a78cc81dd555644dd6906d1072156d26a3426a423d694f51727515)
(br 164
(k 9 18 0x2a211f2756b11153c47c9ba2e1076345f5370a095a31c578a718215a40a7a10b29c478c11461b61862669ba0656847853853a2e4bc22d4110330cad0a311e1dcc718430c7d2757504088d6246088531a435a508f91e2044aca683091a0be30d070611eebe93a08f93a308f731c2755109d0bb45ca8a6e13f42c40c8594e1161463cc30d2f2ec27425e81a8e3cca71eed08a3839c9d5acaea2225e5f415e4ea1a42d331a113341c2753745c20e5382c91a0db29c8393a42d59085a0e4dc2ed0d047976638579ee2cd411d429c7b824c6114e2167b883b1a4684ac9bb4256853828d0b17c18e36c8594e9785693e1961d641c8ba66578859173dc29d1f27429c2ee8391f275511555502159907506ba1615e46d5b20e23667883a66d4afac68be851822e46c3542d3d174a919a154810fa09a428ad93d18d33c2bd070bb47c4f4a723428c578c719e2ec75624ac84293d10b15a15a33c5da363088d88d95a3a81764689a1f415a8b8ea60b4223608110ad68751532350b54525022c368c2568858fa10b25e8d87514e0932a48b9333dc2a8184ad22c2168d89a40830c30823c67afa8d95a0e4850810669023a8b690a102099ada40b426144dd7d1855111711747c6b94f10730c47ca7067a0ea18c2a76075aee83a5e13e5544cd7522e61440c36c838bb5dc9794e9b82f8a69ae1dc7b85188718622ca70c32bc4f82f8fa0faa784f8af4cd2b27505)
(br 212
(br 44
(k 9 16 0x3b89f93b53c8988295a0bb1dc3acad4943aca88a309336d0705048f28c24a46857951454bb08f0fa4ccf70445512b24687d15a0f25294e0854543087d0612b4734dc1d62ed2508d15a2ed3720417415eaa830c775f46191e25c5187b0a315435ab21eeae91a3043dc8531c0815445443090a568a902b492aa24283dd511f4a546c13b2060aa638ac95225e5649d95e1862bcbb2341b44dc2bd0717e15e5194f235414543e8a094a2050d04696644c15e3ba4a11a838518db29424a3d88508391a518aa94f6d4494a531c1e44b85791e28c11e4b856481aa2538a32346084790a1ce40a6e20e4949b847c9b8f723c4dc85902da8578971371cc4589226ebe95a1412b42945688594615a67a4a8d85785394615e4785f8a72b222ca505d94a3e8814347502b4c32823a9150810ba91e204750f28d8569414dc1e49a8451251163495210250415e929150d222250451a6e4791a12e1cc3c88f05d9662a415e3a91635c4929418456c6b89715b15e468921a43c881085a4a608a931d3d)
(br 20
(k 9 17 0xa8925022c828ee07e30c30caf03f2ec30cdb1d4490c3435334f431cc34544594d08b26c2dcbb1d40e63a88b23c1dc555541963ba6a0774d49994d4146905b8771763a83ba6a4081865183b91523e0e64796e3a8ab0cb1542dd351840ee45c1dd0317511e6d88b1d4be8184870ea22d350478ea1e636c40c869ce3b83086931c45c8f93522c1549f5542aa34a0a23e41c41c8ba6e12f3cc1aca31d440c8fa0a4094e4e829c545052041a44383b83b8d218629c29cf72041b43490e0aa45a6a102102aa9354149d24a09723c23caf14620445840867a0647c1a48f11715526a308a71dc4593a1354f44d51f46c33d251d4ad0a682dc99a0e12741ccb13753d350b708b30c5d8ea09f32c1ed034144143991e4e9251f462c41d6f16f44cbe85787d16628d371594341ee2bc18cbb08b10d18e2a94e0ea14e3b93a11e9e8920aa1ee1544acc72cc4e8bb0c722c610bb14e0aa4e8d215e15e538bb115550cf0c227a639370614352501cc639663082f8970ee146538bb15e8685393a0c729c4e8aa9362483985992e29c1849d1463045791e07523c23ca708f14e4b89b0c72ec694541145444f4452ec812340e623c358a70478e64e829c8d21c4d09d1843d821d9d08a1ec468da0f607717e47c6114e2b4871169a89e832c8193a539021ee0f68f8f32663e813721a39a2a268610fa4f42e24b53d2052506d11f102ce85d414a9)
(k 9 18 0x2ea9e86da4a1ee29d371d415a1acdb0971dc2828a8cf0754f4454a72cc8f829d15147182598a70f628d151131ac4551f55429c22ca34f414e2bc51aaa1ad2531c304454498cf28c0ea4597622a57a1a468be84b8830934343b8a65982ed0d20c3582a29c8d4541a86d08a0da4f53520a54829c575150a74f429c9e98e15227a63a4a4691b09291a868f20c20c216631c4dca71d45491a2ac7d04b85398e1ae47c3b95d26e9284587b4347505d87b1844b83d95231c2e8fa21a4688587b0bb12e1e429d371d412e8d8a70a731c610c723455a7a52861881895a5e25e6d90b29c5689991703b8ea41d2f27e4d83c8818c71d431c610612a45f12b27a10e1ec9b0752b41848b09b2ae4b430ce715e26e5383a916aa86d0cb15e45c978cf1dc2bc29ccf0c344c9590623826d3716729c8389793d1ee31c5f0b71ce22a6587b95a1864cca74fc16e5051712f1ce538839864acaf1ac39c5788399e32c15e998c31162949b43421c4187b0f21d46386d12f30c45c56a9e28222e8390d1554ac5053d08a53c77069126126aa8834cc31c8b84395240c9594e0be5548287522cd70a516e4d47d08308322e5486098e1964582987b16e22c7709b95208311a8198e3164594e2aa6148295a2aa4d47d47c9d)))
(k 7 15 0x8554c54c6121a4948d821440d751252b54114f21ac682056d5649a81ee5688f31a14663485ade31d9914323486aaa3a836a1aeca8ea535810a087595e528e6a988598e46d751823a824a4a1ae3cb122a414ac491a125624814f40664a7312564751260751ce479462b24f9020972045d28260853ca08a30b8a1a2e2638aaaa98930a15523c1e4810a7a0612e8590715530d0d03c86292ab23129e91a1555042a55921515)))))))
(br 160
(br 138
(br 104
(k 9 18 0x2ac2fc2685792f1762dc5d11e42814619c5d0f42509b16e3a87b8bf11b17e55859ceb08f45c32d03075a5e838499ee57859cf72dc6d048ca31d636caf17e1ee5b83ac5f946174ab13e2a825c3dc7597e33cb304d8ea5d89f05d8f64bceb0eb41c6d91e0f44f49e9d64dc679031d44dc3d15c1d50d2bc4f4678af2ac5f42cc7521a2a8358750188ea5786d2141cc3689a1560aa19c8190d23623ca3026c7510e8b8869174bc4350324e0cb225072bc25e46c9b95e7b8ba4883d84988681564b8ee2448688f4bc93aca07718e23c5b8874bc4bcf724ece8da0731343687b89208f0ee20c8993e2464991b1642fc438b715e1345d214a90cf04d95e2363590a0f71d43d10310a1ac490678618ea5783a8af3ac17e3a98e28c594a90578ea0f4910a42cc1e8820ab1b41d4af07a4484b84788d97e17d3dcb31861ee2fcc71650ea758da28c1e82588a18631c15e8d8c70925f90a33a18e46c8504a114a91643dc5b87a97e0db15626c83903224224eb2bc40c15e2b90a638598579d62dc7517499023c24ccb19e548da1ee31c40ccf1d46189f09128c1ac2a95607210e1dc45c4dceb06d0cb1ad07244350db1522283688213428c6d8aa26e052478758ea7b95e0622d241c5d9012aa2490a0772060a341caf0db3dc44cbb154368cb2249d)
(br 188
(k 9 16 0x850db13f13641c8515e5489f8d24343a8c10cb09311a63832cdb10740c6387710d0be35c26ccf27a20e6593a0da429561ea0ee2fc9a8e71ea48848a1a5981ce9a98e2144f5712dc8193f19620c2fc41d0346c6d10304d46c3b93f17433823c599ce7b8d716e23d130773dc6d83b90e41c32d3d2743dc8993d13641c930cb17e20c2c91a548c21662ae26e739521526d88d8cf25e8684bd0d1b6b88598658af2a44bd710a313e09155c518751dc578e71592250d494152368559121d44ea6a1ce1264bca909d33d030e711317e41d3509d33c4f8be92f13733c669b61ae41c6792f40c32c978b707513a6b897a0e20e67a1a998a608a1b61262ac738358af36c31cb705943905acc97e44846cdb15627c8f07397d1d63a96636840c41c818752bc4e9122cd3506d16626c3b88d2a41ce3a8894341d60979ee4789336caf19e11e4f85785798e434a30a198e28c49857a6a15224cdb07515e8697e18e0ea609060d61d623c6d11a0e61d6478ea12640c3aa36302639662c93213f1b44fc4bd711ae49c839b60da81836b3217e13a7384d85797e9f89793341c41c3091a1664ca1a07713e2cc2bd0d0b34f4a192226535027a36966214990638af2cc868ea2ec5189f0a991e2cc8d90d0af4fc8d164c3)
(br 128
(k 9 18 0x1990924684185791a15e4985b8af274a90ea2143d42cc3694640c668114ab18e23c9d04988311e1651b4be9ee0da9f89b90321a46b52352338478bf11a27e6586589b05d5a4468d28d89794f2d22ea4793a0bf554555732b64f41dc1dd3f08d2fc67a4621a136818774bd892a4428c206d21a4d421a559b6308af06140c4f91221a09b1244e8cd2342741a4658268ee468176398f72345d06920c234592a427411e54865883a7640c7a8e61dc2c91a2283b84ec8f07732c419520cd2a49b11b2fc20cb318412623ca917e2ec4f8af1b421c5b81a4af2347505909211a0671ac5d1ee06b664ce89b114a913a184850af13e0c25b83690d5a48945c56c56c27d0727411e4e89b166a183089d55436c31c9d1669e9861ee26a434739ee2dc8683b97e2482507a27c5592e0ea0ea2c83d28c57839c639032363acb30b328c448b28f52ac2fccc88b8c72064490d2bc6d10d0a33d45d05909b8b2578b7156428b28128b217e4285d04697e20c228825484188927499)
(k 9 17 0x6390321a21a3a818431c491d4b303b92e31c1ad0306b1cc9e98221a4f86386d04a4342283d28c18e3046d4f72cc868af1742fc36caf214990f529e46cd689385da6e15e838a79532aa25e819676d41b65787a96692b324f428c2ecbf0bf2bd0d2340da578a321a2cc4346109e94f0c71b647b5a0c218e9eae20871dd3504526c9d03b8ea21a1748f0b30ba3589d0492345990d20631c5b8eb1463a85999e21a4e8da4c84dc770770af32c6b83b8af2fd0d023caf1562ed0d07526c6310d0f71dc1dcbf45c4341ac6d11e154db1372ba22e2fc7385515e868578868624683590d226368f52cc9113d02bc8f17e15e3b91a2682763b853234438991742ca3688d13a3095205f81b47991e3b95e20c20ca305d1ea26e2063dcc71d646c752cc31c852642cc2cc1b48f206578a305322e40cbb0af13227c5d8a331c2fc0c4af1461850d23425c20e9290a0832149913d1b45642ea1a0db15e479031254fc09314c354341a4818af0ee24cc71ee469522c84fc9b03599616e4d8832741844e9462d22d24695e1ee0ee10d24c7388d94663851a060b30f4af1d45542bc311744e93219621c598531061a42e85f93f0532bc638f723424c1dccb0870d24d88327426c2bc8d07b2744507304a20c2289d264a9105a9017c638bf0db2bc9907a98e30833a6d9324f93f1b419d2bc4e8898612ac2ad5d1b5030af1076746392527e40d9905793d1b46089d06d2dc1d4bb45c4f4578cb0ee2868181d53d31c4f4d713e9a80765784dd331dc368a617e18e46cb72640949f04995630a1a0f7214608544af10717e46c851070f40c72bc753049917619915540c1b53521a5783a9822986116489))))
(br 134
(br 103
(k 8 15 0x9348c236ad9ce2365791307520e1dc57a662468184047d0921d426c9d11296881853d0329419a9993f44c9b82eca54b49f825cbb15681a262bc73a5e41c1762bc5b9120ea4d9070528fa2a42a49b32c22c8f06d1525fa36b283a45289918440c890892342ac6951408b224184a329448ca291a1f428c751541f41762485da2628c1b63b8c24e85903e92e2cc518932a444c1ec40cab184550990cd146818ea0592645945e46d93a3e83e84c97e2cc518c20fa46d072940da146818579763a8cd08b06b28c6113a15e2742fc9f1560c2518969031ec4cc89b022dc552253505d8fa0ea448690478972942ac19c6594a3e8c233431c3a8cd236092579321791845942507d134a91992de4fcab94523525)
(k 9 14 0x20e5f8548af35c8b8558c304699625e4b8831362a4af12f2dc40c26a8999636c9f2743cc8990320e04f93a2a9ae2fc40c7522423c8b8af0bf11a979e631c55c9681dcaf36d17036c928eeaba2632d4702f85191a2bc4fa8e8188d84f12b53c26c2a52b51c26c418b32bc4b49f057a460ea8d97e738978f30979e614a5146587545cbf16e9997625e27c4c8af12d093594819ae1ae40c4ac2bd3731c19a8991b4bcdb22e1462fca593b25e4ace709322e1467386682bcf34bc264518a540c18e6ba26b289d1d44cc3a84fd3344c8186c47531a0752bc739036652f2cc6689d1761325f8b715e08d1d44c88966523152aa87989da2e2a45b8c71960aa6b88b88b996528638991122a4978184c719627ca540c2742a8a539d4508b92e2644988b0aa0774bc4b481a2617627cdb1462bc9d06d9031ce308185651f4a50a320616e4e84b9032bc35ca51d425c27c55061294894d50109797e39c83826cbf1ce5d8598d72ac4688f2742cc99122224154bf152a2820c518aa0c7154b30552fc22c25e51ac64fc4e8ea2a5550d70771ae81845d8b25617e5d92339c1526b90309939c3a49d514274cb051a6e2fc41d331332ec1dd2f16327e9588d8cca8e96aca52846d65112077224c70891ce518234a313423654873946112638c216618e5f89714a3a84bd1713e0cb58c5e5452fc39c39c7731cbb4950b))
(br 146
(k 9 21 0x28e5f8579e631c25a7595709b9d658d5b28a31c8d87991b5bc08f2fc9b9e630c658c7286a3846d8d36d170db5440f32bc2bd3d13d36d1716e1b66392f48c56c2bc49cbf46c4f9ce096a2e1529391e0db49cab12d2c6638a98c746ca8a260899962aca914653d4925a55ca588995651446cc71794fc9b92f0ad0cb2263e88311293846d4311b53cab86b91349c0872a5132c649d3f18b4bc9baca3322a523054b1a8b807b2b446ac254a7a13503e8bf214abae28d889aa65149baa26d82cd1719623648cbb39c15623cd111331c8d8568c736c19c28c39a360855e4c70ab2bca941ccf0a317622e4f87591b176184b315626e18207539ca3176a98304970a52ed1716417639a560478b316446b324f44482c982184c70c308d31c184b313e0758c24795a0c222c679561d646c559222fa2364892d0896646648d2ec1168d88b8db1764784693e11a1f4c70892acc15240ab2fcbb08da4e35c1ac3e98eb284bd650db127524bb0bb32cabaf20d74eca48cb17631c2949106b2353d16519611ea48c22c25941cc459655248d8a48612ca1b6658a489abc92d14904b95a234694f4cf2a40d64f84484490a11b214bb0eb11e4685d8ea5f85183a91e2b423ca926e26e398ab33c0924c88d0852a4c73450b)
(br 154
(k 9 15 0x67867aa21035553309b9ce1462bc5f8a91b68388199e0fa2cc528838b31523a4771122fcc740428c63a7a146146579ee19615e9b88184e9231869e8ba83e9564fc224af043b065bc9d4041567a8af3dc13e5592f1862dc274af0af13a67a6683a4e0f71b625e5d8cb1ae2c22ed4319e4e82ec81ab613aa3a6e2d24dcb897530234e13ad68b8b6a13aba89bb2ab7a7a15a18640c2b4db14a2ec41cb70cc90e4f46d88932c9d09d15e0bb2bd034dc27436c9b8fa132274a50d254a0210733c7b8264f72cc2741d4990598ce528579122dd010b32ecc745c4fc40c9f08b2dc9f1861d65b9070838b727d3327c4b87309f2a44cd0335d6106b8bf4053704ea2e4bc5f9760bb2742ed2d3dc32c1dc6d8931761521763ea064e99e19e0e649cf50f72a29682a4838bb40467a06a984052d1ae15b35c9d06ba5a6781f49f05d867952b0a5a7b827cf51162a46913f1ee1b62ccbf13333c9306d11219e04e99eb0a663e99613e27e9983eac219a1acb099e4dd032ac4fcb28cf3020932a45d87bb060d6ad8b09b533d2d0b708928c609ea28e0ab49c0fd6312d27d0109d1121323e99e8198e8982b46895e20c4484987d12f20e6889791736c45cbf1669984989795e4dc36d170bf226798b709305f40cc719617e0fa9b83ea5650c294e939cbb0690692fc58c2f8afa2641c9305297e17e549ce1ae9785f92d2cc35c2a4b30891814ac8b20e27a2fc449322862ccd12bcf71030af206a181d51335c5984c8893a42ec7d0d124c14a449962cc5fa262bc22436ccb4dc1129b9cebc8d69650ea2244ea9220610328cad17e2dc5783e8a50db274a90af31d070931160af2cc15e599ae3a8548498752645907502c8eac084d2253d33d1b)
(br 128
(br 141
(k 8 14 0x1510c20fa206968bab3a5483105914915a5788f17e0af274c70992cc6d09915e0598c24c946206528b20bf67420c3129213a65893345751d4228165710818a51032b45984e9a23aaea2a85490a1ee14a5f86799a30c23cbb08528c578049164bf214498611ae478a51361ae9f8b72563e9521d449c49d2b1794fc5c453ca48ad27e2248536c8b08383eb165e45599e4bc53cd708511226c4195e818428a485b8492149906a1123687d08a0b25285288f1792862fc6b88f2643095263aca12f53c53cb897e2ca958e90c71034dd9d06b15d3a4478d70854dd7f13f0bf19e9b94f5cc40d7908b97e206bc85fabaad85744905d0da214a906d224214d158545)
(k 9 18 0x2aa18ea793f0c70c72cc49d611565786599e1232aa93a064e8399b64fc9785183d9d61526d84e9866389d89198636c7592f23c1ee29527051a467a9561b628c36d0325e16e75a6e13a48c12f274af27e27d034cd0715b1962cd2d063831d272bc4e8a9199295074aca285482fcbb0992cc54aaa33c23c7384c8a931c0fa5494aba828ccf0d141c739ea1d227c5f89e8db2ce50c5198e0bb5952f13318e83a5609f23c568a505291e5484fc8f5142a42a48508b2b44487d08f11625c5987d3d452956028d672246d12d1ce28c750fa176428a908b0fa5298e1ce31c6b93a93a160ea0c3065aea578b71d41dcbb1524e88185d8cb0cb2b45b93aa284f9ea0af0d11524e8659762fc5baaa159275452142ec2a4cb15e103176548b34dca50f709749c28a5d8b7274294cd0bb4dc3cc9b95e10b5146b92f0af4dca915524e2a436c852ba0d2ba8bb1ea9191e0ba9525282ec578aa9b8819551142742ccaf11615a668a51d408192f6649b95e189174a955454d6d21458c4dc4c95e15e7b9ea26639c819572761529784fa56a28e625e1762cd0310350c9e8a588b49c4bc4e98625e40c4dd4336c166a28579ea958275551660ea5d499199294ae8529529198e8b84acab84ea5a4cc1857506208f36a24cc70410c24e833cda8fa25a309560410babaac20818eebaa6e5480ba1671f4410658fa2caea21445952cc94a12d0c316e4e8458d15857510314a9b81dd570d219949d2d17540c4298e3a89b89ba060a95852d01f45495623c851a29383dd374ac3a840d2f09ba7e4284fc852069382c8b0844b525a47490a1d461a5a63aca2e22a23322c8c68c6b120bacc95242863893b323aaaa1461ee9b87b95622c2ae45c7311e112559760d11562dc890ea1a23e85a48921422496885664c73d513))
(k 9 17 0xa28b292758452a161ee8d8a296145c13ace8b6831c752660ea7b8a95857510a16123654859049c9fb32b08568cca36548cc912167286b09a2428639031d56544c7486b4a88b25846884cd171ee1b53dc3027b98e89851831d130f74ac6d06395627cd142c893d4a485f81228da925849b8679816f46b98d524448b88b28b8c4ababa85e46ba362867b8739760992fc4ea1644c5c41854946c91927112de8592ba112daaea63824eae9712566397565409d45ceb17508da4e48caf3dc33c4e8ad17e858bab2a6882ba7b95746c738c092d0bb5751707702cb024b4b32ca9584485936c2caae8b88352aeb6ac08af25a2c83131c12b5951316542c44d790610610d620da946c59485895b6a2c9172c25494a2564dc294db0f741c41cc70af0f754c2445c48d153286294892ec3dc5d8a51ae304c7068922b08aea6e8b8af85191e1469b824e469466384b8678893449584598e55831c5911252a167a84682756126e1a2a98c71d407b93745c6388b84698131d0b6a4688eaae8a95553d))))))
(br 136
(br 164
(br 122
(k 6 11 0x46c36c7994e1461b68d946184a322e4791a0db46c579328087991b27a6086886b8e72cc4f8db42c2bc558b922e6784dc558244af46cdb17e1352fc7d0db22e2fc850914f428cb92ec053af2308752ca4f48d332304c7)
(br 130
(k 6 8 0x2e29ea661d697899a061b64cc5da362753328e26675875a7a28e6ba561a253c2669ea2e40c9799e09735d1f)
(br 154
(k 8 15 0xc25d8488bb1b42ec2449e8f6668b91820609b63e84d06310e14e36c7b1841f4308da4e84e8c322e5a415636c9d19a309992b430c32c691321323686d93a28c8d88b184cc8308991b43495a0d212e4c8cd1f414e4e86d8fa264c10990348d61f49d2e44509111f07d10622ca1182244bb0c226619a8f9262ce0ab12e75a5e25e738bea9621e4ccdb1335d49d1510615d4cc87d142808aa1422bc4886d84dc539b65791f0ad1b6206578a332c29c5199e1032bceb0db27a28cbb2742fc4585f9221225984e88d9465d85d91f27a608244af13a2eca115c10e958bba2e14e6b8bb97e12267875a5e398578a723e14e608bb1662846953d31c75)
(k 9 19 0x49c9791f2743e825e518a71845a4c684ea02208c1234a88344612a22e8869220c26644e85945f93213a68a5e16549d3f2764cc34449c67836c9d27e858f30559b68daca19e99a6e13a8b84fa9e639d609f42cbf1ae3cd650ba5b4a68cd47c17e2ca979d642c7981f50116542c999b635d2b0a7aca2ca47d2f08f99e9393b0d14cc51c4bd0121647c6b89d4ada505d95111b33c85a6e19a15e6d90b4ac1d65f8f347d852144ac23c49c49d0b2069b91b1992a29981ecd147c0ee6d8d709f4bd2b5944045d88f93aaa85a49d022c615545c8592342344ea1a2a8b099a2293d04e93742c80aea080a0613a85a5e0bf49ccea8621a9f886a761a217e63873a1a3cca9a3e09d47c36cbb2165452b0deaf220636c304f3216538a3a2e35268a6e0a74cc12251a1615e6789d09d09949c2853f0a114626446cbf16697a0213b46ca5846d734cd3d02bce746c20281851a163452f04bcdb275174dd7510121617e5d88f9171b64bc4591e2748511b10d49c9e8868a740c8f829d030cb1dc24e539b69b893916236958d1067835a1e6d84bc57a6e4ad031d61162563b90d39c9d06b89b1762fc53a5e4cc6890d236398878f310b1e63ad1f23621a47c8b12f2166d91e12f17e8584c90324e6d8939763ac9e8758bb47c22c5789b1428d827ab595d264458d14acc759475))))
(br 154
(br 180
(k 7 13 0x558f52c22ca9590d0990c719a508d147c1e644c8d89f9d68faf22261d644c79af229c3cc758db1a2aa961274236bc8a10db275510750a1274a322636d374bd1309d47d795cc36d2b0db3d4226308f52565283e97e2a228e4e95b58428425c53883184d12ec21ab28879a206daca4bd1b0ad39c8181b4990fa275135e42264eac267818e6193709d344284995e515)
(br 188
(k 8 16 0x12f10331c4bc4c95699a262b50326e6784cd2f35c2cce7099a26758f30bf43c50c8984e8e70e72ed3d1ae1329b89984caee27a9789b8fa2fc274d11ce13a4584592267a3621a35d0d1962cc3e89115a2265f99e22656cbb1552267a85f87d0cf3444ea6e10d18e3a84c8f221a4e8528791f4568a140527029e97a0256c9ba06137404db056a06a18819ce10d49d331373cca713321e1ce8d84e8d11722cc638b9a367584e84f97632c5b8c319e1263acc744c4342ccbb1162746885d89d1a22dd1319a79a3e18e10f29c8da6e29eb389794f56c53d4317e13a6889b859a5e31c738eb4f425e758ab18e46c618cb1ae18e738f347d15)
(br 204
(k 8 14 0x7d0da1e4488b914229418eb882c8a1434a997d2ea5747518e3c93709254c5d46394f2863cae2528578ab1b41b4a10791f41b4ad4046a42dedaa021475c450c4bd634048fb3a4e84e83c89b8b91b4a193233a50a2a0791464bc4e9720bf2e4c185ca5e36d9d0f522647c4e98528451c8792f0e74ac2ad1f29e29e29e81a6e80aa22562ca0db45c9d21e99844c9d2ca4985389d2264dd510b29222e450845c89a8e43c43d332744dc36d2b544bb0a38818b29763ea2643c2751733c1cc13e2886d8f25d427c61a264e83c94a13a3ac7d40561)
(k 9 16 0x44c8fb3a5c8675015f444d750e72ea9e833c538992e5850b913723e0cf3453d0c223e8693a2940a71d44919d1b43093216f36a4f49d1371032741d4c709d1f4990750fa52a0213d1aca787723e29c5687d1a448b0204e8c71853d09d1e43e86546393a15727431c9909d1d44bc5509d1a45bc796d5010f315726652d0112d36a52a1a0528f22ad0115ac28915c429c544269760572ec751172369e88d99e106344b38818a79b686868a8613e29c6786795619e5b8fa4e82489d04e9d63c87512221e3d94a0829763e89591319e4e87986d22e9e83d94a5c822c510d2274ad5845d45591b0b912b46d6510f29ec28798db1ce1ae39d030a70fa4fa6e15e20a8f8bf11f43c8da6e18ea786ba5643443d1f13d4ccaa84e9a2b281f46d845d031a49d06b13a13a2283d0fa4c8aa95a2945449127c28e4e8aaa3e23e35c7d15a43c489860a34dc2448d94a31c2950d09e8d24e83a8b22b41f4b939d8112f12f35c8f87d0be95b404898a129e4f4aa91f2742642758113312f26433c9d12f1ae39d4723e3084e92286823eb287b1ce13214e4ea5e3084c8da1b6348a131c1472fc9597624c2ecb29ea22a3365da7a33c5950d06127a2849d0610ea68a36b8821e5c8410878cf36c4dd051f43a81ad8110f1f4692741d4ad14a21e40c6b9421ae11b43cbb27a45c2ec7513a0f31a4154c313e5389b91333c91585a9))))
(br 150
(k 8 15 0x2093a2844ca1a5ac1422750d4cc31c2743cada0a11222649fa1ad4961664104992660c727501122868154a75a50d27a18eb89420a14356104ea7a6648085189d202868621422caea13a4042c822c5d09d15e45c5d880a9e22c4c8a39223aa1aaa82e9a211621a0b8a02aa8678db34ab093a1a953c2dd3316129c4cb320aa93a585712b47530a2281643e8a1916cc822ac205da5644c80ac25a409240d616a4d11335c43456d04dc63a166890155429e2849911322c1769b9a218e13235d6b09953c50a0245d8521420653822d2b10140c2cd6109d27c0524c88b31c450b088a8b8539a92020a340c3e853966202459170a7a0229cc76646253d164624a59691692965f8ccb4a53c5a480b0a34ab083089d0f22bc5183c98e1335c49914b22d65434a5)
(br 158
(k 9 18 0x2f22f28aaa611533cdb08d22a264c71511156252b1371d647d05082b52105585890c3b028aa2e23e36c414c75941b454c638db20a4c86394a1b6538414a714a9585385398e54c31d3f06b92b2944055322c2345e49936c451151556251761436c23685823d5348c4bc5fa5e4151b16748c538979ae6d83c9720a514e3085289942c6098ebc897a560e746c2164c88d31d810b914a8b88b88294719e8d92b12b4fd611170cf22e35c97a361162ec518c71824fd2b0c70c739c26c538489428b859c8f29e6d8638459ce18e53860a2e59a46c4aba26654cb0860aba14b45c55833ce71ae4ad1b15314b46d1f22c4ac29c9d091584274b0875aa62ac774fc4cc8b85097939c798d705fa7e14a2ec24ceb45c978b99ae33d1b05d0da558488bb0794fd612cc1152443112f1b42848da2e19e1428b93a10545d6136c234454ae8b21a4188528f21b46a48a8292f21b4454592642956103a932608414c088a1d4348228f20ea4546d2745098eb88c08469ea296274b0aca0c22967a8795c426505042c6d0eac0a2a0b3a2a2ca3cd1f12f5d41d463aaa4e84e87918e468c08af2b43d4a162422a758f309911a1e50b055cf5234558a716e2b4610c70eb1e52f5e4d1)
(k 9 16 0x3cd1721640c40d534bc1d640d2f51c40c27481a7e27e63a464ec07949c9da02ae85f57912f5c45917208b90313a4c86910a184c7142d4ae20af31c591729584154717d4ec9f86384794e2e4a9a46c28b29690a75e5370959370bb2068b863a1647c9d0ba26e2ec6d90b17e47c8512f12f47c939430af13a959d66885c52b2062cc6890d06893a27e344798d744c828cd47c47c6889d18419a9b90d25613e4cd130429a28f887a0a21e6d97604c98e2c82c9b613a81845a1a21aae8868fa2066899e0f21376145913f11329652899266868b08f5574274d14054d0eb22629c8788f93742c8a875a5e1ce1768d89f25e44c1965f8e742c52cf311f13e454eb4ac23623620ac28b947d3f1772a653d3716d1535d4aaa5e0bb3d4ba9054cc4fc80aba1725acc288aa9e4cc45473b2a14a4fd5d04ca2a5847512f1ce7a9554acb30a58a7a6e26e97895a7e132a189ba667382e52b1712750f11b35c39c43c731ae1151b49d0af46c55a022764bccf13306d2ac8d93b2564dd1340c05fa0242d1b35c6789da1e16544caa8f54bc4bc6794321e918b385fa360e66b89d14e25e4fcab4ac20aa78678d74cc0a15b423c828ad5e4a7b322c88294e11b53c2eca76153736d51)))))
(br 164
(br 146
(br 103
(k 8 18 0x4484495e1125687d11621636c46caf22e4288588508536cc708590a1d41887d0db234bb042a3642c7388d95e47c1b621e4284fa164488591a5d8cd0db1a283aa212f24e41c8791b28c45c3444f8408fa10645a160e646c51a1e5d85194e20e5588d9172bc9108f28c55a164ec2ad0523e46c23d0709d90b28c4bd0721e22cdb0a34d44bd1705d8839b68d99a21e334558519762e50d0a31750a35448d8a5916858cd2cc2ec1968d9b64fc3b88d9a222c8b92e08d9562165391223641c8d0852e439c8d966638c208d42cbe84b4a5a160ba5591f21a5f44d10d1028786d885a4e2168792f15308f15631d0b14346d0505192f42c66a1a2168faca2168382fd0b0d6a165648510b41c36d470cc88a9a830a0abc8598102b9a2e6d8205650409894b48d840a9634aa28ba29646a1614b1891148141c115054f4a9)
(k 9 17 0x1e622c4f8689173ac32ce718e1962668692b20a35c51cdb030d3d35c41ca19961827382a53d36d1702bd33434a893d3cc30c738868a32962a4a89e631d0f0939333cc879070c139d1f29c50c8792f2a211a45cb292721e8d88b9054f42fc46caf14e49d33087a8e4ac1029385fa8a0c263a362569784fa660a718445cc14ece708d854896a665fa1a12d2aa8693d2b28f8a3853ade24e5791b17e19ab1a2e0894b48d88b15b12d2fca2a5e36d0f0879b6a89e606713e2a460a2e22e579513acbb0c709e97e18e3acab15a308758569b6a88738eb2442fc6d98206d91e6087583b92e17e6b8609ce5985f8db26c184c7142196182838bf1ce18263863a56022c9139c568c123c2f87397e4bcb328c75152136284559071ce214bf05f9ce6389f28c18e5d46125c1463091612e39c30822c6390a184bf13e758688cb1d636c23e75966a8839cb31590ae23cbf15648845883a66664878998659461b64583398eb186388f92e41c6b8a297e29641ca3a7a8d835c454b4a90c70972cc57cad2fa12e8783aa962a63e821e3e8c7594be88127a5486b91f17e1b68785499639c47c7398e46982358968810cb1ae36c8791e0bf20e8696312f2c22fd2721e5188687530404b4cb4f45d13d36cbe89e91a2fca95145c8ab047d6318445831041d6319ca916513d1d4c10db50cc729c14623c398771b63cd0f10f25c12e6d93d45c558798ab16336c20c47841a1a2e455a4e25a22d0f29c46c1527988b1b62cc2cc7b06927c13c3d91a478799722acbf0a925a1844591b31c5147490d15328c5f91b17231ce72ed0b))
(br 134
(k 9 16 0x1812740c2ae82fd5d2242fd6168425e46c878f32357905fb42b8847c8d6240c220445cdb23e4cc8594e17e5d912112508ba27451c6844ea1625e2165fa3e24e4bc3ccbf40442c5c51f4cc2ec5f8b8989275172355535a057a0e93a9a09d0c2468bf1012ca2e44c84bd030e929e36d0b12f17687814e749767385da2e4e84c99aa288a04094e618bf1761223329995e023c7728cc30e72842ecdb0db0c328c43cbb19a538cc9692bc42cbf49c2d25d8bf0f32bc4e8910af25ecca3e11e2fc488a10bf31c4e8a795d0bf244bb0912bc49c31c6da8eb4a3618e17e858b986da16122448bf49c18e859ae29640c859ce266838309e608b2bc5086105f8c2638579222742cc4c99a8f8638979761e626caf2e6048a5e5d8c722431d0709911e2bcbf0f308936c4899a8baaa080a5e42c2ca7392d20e5f94618e4b49d90707394605349cc742c7994e0a34b49d89990119e31d2f2cc25a818c49e657832c42ce72fc404264cf2bc14685897a0259a3614e13a284c710119a1012663cc991229795e099404bf45d751d41261a819c60a4e18219d1f1161528d8fa11f5ac22415e8191b265990a31845d4911d4156978bb08da0e1274cc9795b40c29ce708333ca308199e23699867a2e132578264af1768790736c9d1532661031969984b88b1121d4cf10730d271e614f1ae32c5f8e749c79a8e17e1265cd330bf22483a3619311674874b0659cac92f1674cc0ea5f9e61522446099a8faf213a30c558b317e0bb14e44844a2e1b628c9d23ec0829c598ea4c85d8a11121b61144e9321f59903ea5e28ca940535)
(br 154
(br 139
(k 7 13 0x2a4509ce4bd1b30a0b346d3707518225e14e619326382ec6d2e429c29c450772065c8af0771063a8978e713e27a1cc3098633c4cc8fa065695e30c4f4a71d614e41d3310333c7b8678c725e3ad1f19c47c5393d2ec21c20cbb07b976538db304538971764cc47d0312620661a0a19ea584f881a3e2bc870af19e6d9964e8568cc86d88730c40caf0cb2ec9d0ad15e9b83387306b10e1066d93a0d25695209930c9583492f09930cdb31d01)
(k 9 17 0x29ca336c6786d9061b629c678d12ac33ccb14f0a940453a060ab3ac6592f19933d330b097d29c2750130c3dc31cc3021c9d30c498aaa662d2a19d603a9d62b5012cc0d1274f71022e43acc726633c6197620e658a78639864cc408b939c15e55855952798a983b91608154ca299a2e41d46698e2d2055aa2af9570a75a58b2a62ae638b4a8a9783682ec670da5c8911322b4409d20ea1e653a6e0ee0ee2d6bcac60c358cad0c351432ca994553c30c67a660ee2ad691122a62ac614cf18653d514150347c59433c79a3e04523e7b8cf54c47d2f06b93a1b640ccf1d42fcf50a985597e7b85f9ce1ceaf8739810f6182a993b47c24c31c9d17e2a60ea579ee4c8458a98819ae1f4598f617e7399e28a97ad60af12e0f65f93d54c3cc7ba3e1e62ac3da5e1b641ccf34441c6b8bf09720a40c40c668eb1ce498419768f98610728e35c8f8b9a5ed286bb363022752d0610fa738b2857aa630c73afa99a36186132549331a20db1f43b94e28c4b9e60cb1f4a19a22642651b1860a962d3315c15a33c5da3629d450bb18718240c9788f986d685650315930c564cb1ee3356520433c33c959a21a21f5010518809b63cd6b2642ec7992f29c244c31011455942448085da5641d5316520e8da6619954c1a27b8cf17622d1b14e19aa2af23985d88091f2644582ed6529c688a390130c24c5d8db2360ce6180ea3da0636c8d932bc98e0fa23e2a25d8aa0bb47c678da5c840c939b61b624c459ae4eca1933097a065386da0e14e41c939860a34cca59671594b48299646c39c27c5483d86791632c61a062ed052ce2767ba3e0d623e828cb13320a35ca31ee0a121c2646b13e1dc3e9b64bd2b2750f))
(br 150
(k 9 17 0x991a20d708b2745c8c71012fd6b42ca78684308ba15e3dc9d45ca681ee4082150131c47a3e1a29384086131a8b83a48111611711e275a131213aac90a0a9405531140bf2a68ba562168192f11749c9b89b85390222e4788b89925e63a3e2a622e9b8c70770bb47c9d24eac8ea0c72154d5540af13d2cc51c97ae22d630cc746cac8312568bf1669e8c1189166638122c4a7a579ad2b28b8ea535750d2836d0f6845fad61a15c52f04f50b5aca7b1223eac86f50127a25e20626e6d88b1ee878c72564f45fa16b589587ba1e23e3dd3305fa66978c354da1021e958895ad0b29e47d892b22e80db20c2ec59d3d2049d0d095a0a72744ca7a4583486784f45d29c8113e0b34f48f040a7a4189e93a548c111429c890bb0ba5644490a8ba8a0d129e8d93318613346ce724e0549ae2cd1b10f2ec53d2712f29cf30978c7404998bb19e8186b45d8c231a2ec568c110231c750cf1763dc89053982244638bb17213629c5d91206d264608ea08a54a7a8b88792f2ce0b31862e8a9b5a565a313318e564750a285da6e538bf0751765989f15a0d68da2b461102634a91721121f44f88515263a2e101132b8822ec09696b42645d4f4a888934435a204a907305d29c5f9821ae8d86197605d2245488531c19c538c70a7204ac8ea2e56b42cf5)
(br 158
(k 9 16 0x798cb1690d2978e746c1ee14e4692e0ba1b4bb19a30e46c9f9520d7624e28db3424e8c0ab28b84c8625272cc4e91f09d4ac1b41ac3b93a2e246a2e1b633c6b8cb13f2365993311f58c46ce72a50b02cd891ce3cd1b030d892d28da5e3128588f86392b2c217931d27063b529ba161b617e2749128e5841866396112240893a568daca26611b2761223cd27302b984e9820b346d4b62446d6926e8b8ea13b17654c618f70bb1ee31d470bb39d1b26616695835c5f8c71361b659a36166798c314e4ad2f0234a91722ad2712714e638938bf344312af96616528c8da6e24e9989fa5626e1866089b98e97a1608a0339ee4884894e09123cb495e3a846d8d06d05da3619ca962432c33b5a25e4dd592341e6578910610da5493210e2fc7b83695e0991d4b31766085381166b8b329c3dc2cca7264c108911a6384c8912bc244bb175173d430c18e19c31c9d0d722d1f2a218e47d3f42c0ab4ad1f3dc47d3310b266978eb06d9321323689d0c21b69585784e9ae6187b9332042bc5f89909917e7b8cb19e5483a8610b31b41724b94b29e2ec9d0b32a4c71471ee2d642d1f27e1b63dd4f19e45851cdb03992611e6d90b12f1ecf73451b14e2fc59b7aab94509a174bb11b0d25142e92e52c3ac4bc4bd730990d2c48c491b166a9832c6d24dbd2a4c28ab8c494512f4fca90c32a6a59852b2585a502a45d0ea1b4b312f2742749306d30d690deae25653303aad22ec54aba126183274c30478b3a6647dad28ab88568398c34ec30c7713f47c30ccb11b23e49b1212630c9791f15d4cda1184126478670a122c2a421654ca92043dc509221ee29c9917426e5d8489423a82e8752bc47c6188d9532665788f99e23e4dc8f2758145d05)
(k 7 12 0x20633c618cb2ecbf4dc7b88725e2166384e8f735c4cccf46c03b94e2449d1662fd0b0275431668599e8b85d827d332746049988daca7b88b81dd0f35c2ecf717e1764884e9521166042649d31c0c22acb493a2fc4888b2250b4ac32c6b8658a90b333c5da161ae30c5998e09d30c30c9f0549a2678d717931c8b8678b353c30c8b9168182a69d9764ac544b33dd1f))))))
(br 128
(br 138
(br 154
(k 8 14 0x4c87b8508ce638638a128c25caf0bf06197628c5794210d19c544af1564b815e298991dc24c7b2a46d05f93229c508ab21c17630c3594228c308750f7264830991e431c868970bf1512bc2bd3322e368610751e40f42643ab021355922420e1ccc30c31dc44851844aa25e45e5530892b22bd0d181146332604a131c750a71e4550d108194e30c316839a2358d723e2840794aca70990db5cc519060f729c23e3c996688bf8a353c1523488697d184114791dc146a79420f26a53d5c428cb38f75dc345512bc2bce70af30ca985bc9b95e9e87b9532ce8f84493ec08186418da27a15e228f20a760489132ac82a88703108a3c83c8d21a225c938a310e6588f81e4af29c4c8c31a227c831450f3544a9853a9e14e54824c610f2688991dc1863683498e2a4a15e49d)
(br 168
(k 7 11 0xa3a5648c9793729c1563b986176236578ab1b45f46d0a31749908d9232655d0f206d2bc4b89b94e468668af30cb3061a461869d8b884e88d30c234164b2932cca5e0b32645daba1ee0b29794e6d8132618aa861a8a4694f05529d2f12f4dc27e8f93717114e9595d4ec9f0225654bc4ec5d8ba16e13f1129795e3a823c8da5e2ec8517d1ad4bc9d0ca9120ba214a317621e47c9d48cd1)
(k 9 17 0x4ac2cd2704ea5643c7b91b27ea3851d2b6040c751d2b5a41e68fab217d60425647d7130a2e88d0d114eb48b48b4a56d08b4aca30aaca760f71744e843d2b5c42ae53d712be2369b8c2a96e48549995f413a2a56709d19d2a54b08d1525f8cd5a449d5945c61c61917165434a78d106189910ab287982c9324cca929e1522ca46a1a136264d15e42ec2643c82e91b2a440c6890a12e2ec8d13a8f92b05b8a126c2a4bb53c214284266cc94f2a45d13ab6ae22f2aca5e073a8e9987990d49c9b8ae8d12fa1a2a28c0a1a4dc565334ec15e748cd0af2fd330eab893b0db4dc4dd7d04eae226486ab210354d890e71ae11e79a4e8b8638bc93f54c4ec4e9432f28681e50d18e26656c81b32ac84fc9d08fa6686899aa61b663ae22ba45d3748c06382eaf2819892ce539330d08ba235172a429c4cab211a1332a44eaf22844489903a88d665590618db0af40c8d15926565434132bc88913a688a38798b34fc4ec7b9331d62ec8181b65491a30c9d5140ea4e9a21663ac3cd3f1a240c5d8db14f3dd5307713636c14e45c790c2468739423444ca1a1525940ce4c8ba33414e3b8309323a80c475099174a131d714bd5504ada129c8b9890185171b454ca7b02d681669993f06056f6b5171b4264c75642cc8b829cb31b65d86d9460ac8ea4c98eae87384686db5a8b9520751329193b2d24bcd1029c9d48c9785785793213a2ecc745c2747915323411a36818861274db097a362bc1882c9322363c83c8991d4b30790990f27b9a215e29e1d4c725e4fc5a52b1665087b8979a21ee4c87392f4cc32c4acf704693332cd712626c46cbb12f11a274db45ca95c53d)))
(br 154
(br 134
(k 8 15 0x1b4228f22642063c9650f3206ca85984b94e2ca5fb3220622e1e4af224750a7b325d47d0791171456659d29415e2fc538ea22e19629d0f04935c1e4a32741e4a558402b87b6647d0da8986917e5483cc53c2747740c518459ce23e498c20b2cc84b85292329c6888b0fa3c829c7d0c20c23a93204f8ce22c738978f23e84d04d274348a78da54af22bc65857932132308bb1161323d84c946528690830772645387388b9962dc790791a49d0c708195e1663093210355c9992e12f14f1ec990bf30c739460cb01a94e818f214e3093a3a829c6106131c29c599320d24b8898db2ec7d0cc8da1a43e853c771d4a15c412e3a854c9585b8f6898e70a736c5793a12e27c55847c5b8bb44c6d93a3e899848ca726630c750c21123694610f1b61b63b873946d494202f93a89844c971b45195206736c2666d8f62665194a22e11228c750da0ea348a92fd81)
(br 99
(k 9 17 0xea33223e819175cd9d1ce3e87b847ca715e3a8598da4c8f512428831029d0312e4e8b30a30db132538819663a84d0991f4790a70168f23a89d2240ea4988b03094e47ccc840c5194e3c85d4611271a42bc48ca71e47b27404f44c3386d8f648c7d040c7b1f4a72a408a3e8611424caf20450f61f45cc3e8972ca4c8f212741c22c50a260f64fc4c94547d7909928ca512f09909d3ac4bc4bc9d40c368308fa12e2ec8194a2842fc7b9032a51f0c313229e8184c88317e6d89e9420fa748b72568b84ac6b0a1a064aca712b1dc6b8bf09f146a7a1e12f4fc8786796f1464f868a5a22ea58a194b14b43cc344d710a90c344c43d2b04ea0612b2751349c1523c85388b12621e618fa2063aa460b7275170792942062bc7513a1f41e4a52256114324605da4629d3740c28c6d8c320639d2b1d62ca27c618a78d118696895a96898264265571422ee50ca707b1f461a4629689a0e0db52c9189f1164ac898bb1661667384e857932618b745c2fc55d03256186b3855cbf28a60c1dd593ac2cc9585512b1acf709906713d1347d81)
(k 9 17 0x2c248c95897828ca920691a0e22c7589712b2ec40c2f254ad6345130ac87984b8b754c4f9ee40c2bc5e4a918627c81a5e8f86189f32c61851b3214eaca4e2c2565031034bc2a4a9a3e36d0704b93e10327d2727e206978a989f3dc2dcd70a993e35c5ba3e89829c47c14661a263d9275e4d498515315330d591711434ac6b9275f42a436ccb12e49c2ae7b8cb2ec49cc311325613e2ec7d2862b253a0618636cd75850f27415a2bc5d9b614e1d636caf0571b65da0609d10f36cbb12723e40c971f416421c4e8a7a2625c7d14e47c20691881a4e0fa2845fa261328faf20a712e2747d584a90e717944c29c75a3e5983e8bb0bb0bb1ec9d0bb28c5688f9662b6399a29b81cca50a70ad30c5b8449ae4e89392e12b2746597612b2b216e3c84f8d13dc176bca5e4ea3ea2817e9192f0af24e688db16124e4fc97a061ee28c5395927d0712f24e3dd2b19d0a91762e6a287b97f5bc81ae217e5c585027cf70892fd510bf51c6754529ac084f88b3a41f410e818f7274448a55643dc30c6d0568c24c84594a0a5152978e908b3dc2a47b8e92647d0a91161b4a103d93a2884e88b1a57947c1143480f6358ce16e0e63d93a2ec2664f9ee09d1148b19e3e80d49d2b41061dc9d09f2844bca903393e33c7d0771262743d93217e4ac8b1b41b4890bc95228c9988907d22ca544cab0a115a2a44ac4eca792b72458c53d6f2aacc82cebeb92ab834a8a14e33aa2ab24e8578cc9769b815732cbb13d29c40caf16e4e8598db17627d3715728a61b022be1030a727ccb0af36c6b82bcdb1ee2064faae4e8248bb1031e44b83595e61827ca913a2ed3758517)))
(br 134
(k 8 14 0x4485097624c4f8a792f28c5787493a0af1132066391229e508b89692c262423c8b0ee4e828c6391229c6185188b18e4caca1122166394f0d717e998b998629e25e578538ee2dc9d0e71e60a72250b22c4caea3a840c4e9611e4224af17628e52c6d91633251c185892c2a78b59321a513ab8a665285d88d89da9e4fc1752b22c1f5331320bb52c9f95d48c8b26e46c618aaa661234dd7508b4ac551690b35d4d285a446d791f5654bd4d0748b88458d2558790972dc9d0da23436c1745645913a1842091a5d8224136209321642e86d9810db236bc8c26382e8c08c20d6459172a417e45c6108929c459765284481b4a10931b64485b93a6388d14d1b62fc4f8a7844a6645ca50892842252f0da12b54cac94d27643c2fd1719d4bc4bca1234bb1541e414e1164488f12e528a11745486d33545)
(br 158
(k 9 13 0x13b073b028b96509da2e4bd712a208d45d690c091aac814e45d69302549591591ceca8d09175c44ac8db0a85815a2bc8b1b444d551ad1644b4b2b2a11b12b31d6515549c91850a2eae848d812ca46cd10c722e575892857125e15e8b8509890a1264b30a131c31c5793a3684c95d164594b8989345751d422c8b88985d8c4a4629e8991b6141e430a2e2280e889ae2624236b88834cc46889865a364586558118128ab8846ad28b95206bb02da9170968a146c6d51718eb8863917216a28b8ab22c94a0b48c24489912e1e42644aca31a207a264af10b31c508ea11214245c959761421ee6895e2cc0af1255906ba36c09321322246042ac89344284b312f31c2652b28c6d08d9531160da6d92b28c0da8b82fc613449597625e5c4af23408a30899294c49a245c2c8a711605a2ca36932114114b48f222e3484d11b0e713725e6d89e1175a4b0aae4ac46d5311b342a286d94e1ee09e2ed172ae1844c8a723c8d2a4f5)
(k 9 18 0x2066555504cd953d551042c8560545018e5f90a4c8a70fab286556d079594a509907354436c14722d2b6049990a165545891895b4266a9aea2caa28dacc8858c48a7b5a7a9451b508b665655a422c4f8ad1992144eac22d213a13ab48bb11426452895a8a21625651c8b6541532149927652d6529ac08a989da362c2918c728e11f51c6253b2464c852a9aa7859451c85ad227ec49160d736c81a9e116598c209917628a1e43093a2b44529d850550f20f21149d0498ea1ea458850791162a61166391b164a515a0b49163486d0f24ead605594a09588ab593a458c211e16d31c5d8852ea584aaad62d64e8fa18e514146275530c2ada554c708991f114ab12b5148dad64c8b6836862508550d21843e9ea5d41d4ad2c213228545161045514ca93a18e13a81aaa618558879462bc35c578a707b14e8189f2564e895a3699ae224614a184348b088a4e88f9561b64ad1b1131b654cab873a56b482e87d12b21455443d455c46744bcccada5293215646c2744502eaa651c85079a3e4ec899552ca4cb1210a1f45344bca391b1f4d6ad21e654cb28aaa766b491b0207b31c8d86b93a4bc1744c90a55429a5d8933d58953c28ab894d16f0a28a55c5991536556d05d57126ea6b520b89ae3e87b95316ea6ac29989785f92b12f47c5150f1149194e548544b49ea07d1144c9555c45545a5952da604a882dcb89462ec3dc555952a45d079ad24bdad2c2428ca91f21e4bd450f50c325ed494553425e1464bc40cc75cc44d3b09b42c25663a8e18e2bc8f90b1ac0f25491e2b485594d1)))))
(br 176
(br 154
(br 123
(k 8 17 0x1574f42bd3720e4ec9694f06da6e8786893b25a898688ea274d121e5494f27e26613a25cd10a92047d12d22c53ca398e898a711341c16e2ad131e64cc53a4e27a0fa99a36b289595b2860d11b691857a568392d04595e35c345072561f43455f46c3441466da9e87aee20e1529690521e57448d5108dababc84b56b24e48c82895a1e13a4ad4f22c4ac15e2fd2b46c9392312321e838b34cc0aa5085b8ea08d9762bc530bb0a65193a246ad8ad3455306d94e0ea59a2e1d6056a566d8a343c49c35c4e87d17e2cc7589f83eabe55a661eabc82442ec9d1422b4532e21e4449a28983ac9d45c9f)
(k 9 16 0x146818db17e869250c709d30d1710743c21ab29e612331c4fcdb29d071e649436c2bccb0db2747584e8c10f224e4882f90261a2e0be8989f8639a28d841d270a527436c4ea2e44827424653a7e186aea2e15e8d82fa2649a7a09d20e9e90f54415e8b92b13e0b727d130c30818f24f89e95e2065192341c4f444c8193e13e618819466b8619071e610d36c1dc9390732c9f16725641caf0cb2dc30c899ae878206618b715927c5fa0e35c6d8f31651861e640ca1ab213e5f8cd43c2241ae40caf2744fa2e5385f92b20e2063ac32c5f93e20e5b82743e93e6ba2620e8d9230db0618b927d131d21865cc30caf4f41d4bf45c13e5f82fcdb44c958898cb41c30d4302b9b6256a98c335d0f24d3314710f49c43d23025d1343cc315b2668b845d4f2be43cc7061a362a21a28d9234dc29c57a4e40c07725c7b0a88f65f8928d14dc1f52b43c4f51736c28e898658b714713a4fa2e17e9183b85f17e4b5273ac2365f8a71512ca4942fd3314e0a724aa89131ed0f0b28a143d27087a26619173ccbb1372b611b36d332861ec938b987b1261961ed3327687846c519968388384cc7b43503086a6621e6d85d8db0e932d1303ea662ac4589394e8182ae65a4a8d80d144d0f24e24e44c87a0613344d0724a2668d86a146244248a71070d144c8d93a2b4751ec0db2750d06592e13a43c7b14689907055c971f51b11324e1468390620617e8d91622aca26650c06ba4eb2a1a50d031651b62669da0e26692832c41c7b40c55841ca393f2acd11ae12728e3e8939474cc28e2a9122982eccb1ea92a261132742750345c9f10725a12611241caf46c46d2313728646c61c564d159461d512668784586ba662b50354ccf))
(br 150
(k 9 20 0x13f15f2ec9f8ab3dc1eea78d131c6d83dcd10ea294cf0db4cc594d713f30d1324e494758458f718515140c86a9e0db33d250a68f6688c346c33c33ca711314e998999851334354f1530bb4ac518db3dc2ca428f53444ccc343c17e5d8c714e2b64cd030ad94f54c8199e4f42eceb0afa260f544cd10a9a7a8d89ea6629cf748c27436c9b903133434bb24e4f44ccd713327a4dc9394e2561a253c99aa643cf73cc11326c6910356c4f8ad82fd5b13e9b9761031b6678c329c2ec2a4514451421027a81a4a91ae678891745689d0811d415ca54f44f4204891262745d42bd0d0810bb435551d454c54d0d2942949f4cc1763a83a8d22a42285494a2ee0b35dcf56b444c2ec752562ea9e85494aa989f3dd170358ab27a2e83594a33e3a83a8a527444c86829c755544294524a4082fc7513f4f4879861ea0409ee33d511254f419e409121145d04789eaaa6144e88a3d4a912528a868a884e9521ea45c92a36112868ad295a1045dad52c494a90a94ac4953b13b1ae0894952743416b4ac9d4fc08b8ad114a94943d47527e1aea295514a9eb1212545c6b9a10bb0cf17e54822a963dc568d6a7e122494754f44950f04ac7527a8b89f0753dc9f90f28a4eae225643435c35d0f07d3dd3310d21e4fd870b58ea24ec182a52b4cc3069393f434434a529c2146b90f0bf27e17e868ea61863831c8125627686a4e35c54d0f49427a31c2fd2559c36d530d743481a361370cf2b45c8bb18626e638bf214d15950b)
(br 146
(k 9 20 0x16618e61a7a048d3f4f4a909e952579b6086946918ab13d30c0ce9e89736d0713f4cc11751d0d2a24f4f30594f351c618d743c49c5450f07511b4f51721a12b31ca78af1e649c49c5fa262ca55d0f0c113b17e9e8af089a8eaba2e10f2fc82881544db12726e1828b88b95e544eb2ec15331c2349da1a8382bc2bccb46c06910a1f51b2a53b13b4345cc91a266d88993328a8784dd0f0d115e8d8214db32c4fd1341415e4f4490db2ecab891091973166294ab8af4f43e8852a42bc2a4469b635c89a768b99e2a628456c3454749c1e41e45091b36d3321a182544a7a562be9e84f46699e44c4197626c528ad14e2cc2a4c71826d86398618e2ec224853ac43433c4f88913629c568c121a6d8d210a6b84885393d2a4a155c5446d86da9e514868a2a5614f36c53d2b21ab288d895aca2ca9382ce48a3651a8e2565953d13714f256518959450a351c4dcafa7a938a3a1ec78598d10ee36c4f85da7a0f236c9e95228a4f4a899eab99608f1074dc49c9ea2e658eb1071826384f8c713318e414a706b3043a9ae116146be91b0b318ea58a9a6e67a760f21468d9990a9a4e598998c727c20e29c4298e2eca9057d3d32c6b8cf0ea0814f44f98227a27a5998e8b84785d95249c27a54a361524585492e27a4089390728c57ca593731cdb0b30ea1761ac8d0db2842349e95231cd13d50b)
(k 9 18 0x48c9388787b9471864e845c6193a2fc5380964e8bf1b43c8815c50b1172252b07b91629cbcaba0cf22421640c8792b204a74dc2365d9652566882a4a71570a72a4db0b399668854aba4ad2706d9ea1eaae865a565f82cd270c730c458958cb3443ccf54fc2a41663a92b34428cf54dc19e6d82fc7514a95a6685849ccb0a993f2cca10d12bc9d9ee30c24e65a168281b63aaba2a499a0e0f21145494a0f727e2cc1026899e858f310710b2a450cbb13f22c579b67aa4615542c2952b0bb16549cb8a0a4ec2cd370bf18614b27e7a9a291833d0b10b3453344c13b33c36cf7574575270f527654c5797131c42d3f1054ac2bcca9531050f527e59d236249d97513f32aa28244859471022349f9ea2e6828795c4d11234cc1d45c463a0a15e9d8f512727e3445fa162ecc346c604234cb0608d22052b61d891aeaa83055519ed09ad2b21554ecb9ae23a8578f708f54c858c0b5a09d30c6905a4ad1b4450890da2455d18d32a0eaae90215d5cd7141446c4ec692a42b22e8c0aba5c4a504888594a1146546d574468938368a1575890114a50d2d0995189234a90d68da5155913f08d2a4679590b33dc810c48a990b3dd8735a2163cd5b145564d10a28c127e33c4fcaf0f72a5235c4f545d3d033c8b3d448cd120e25609d5148113d1233dc429a282868a66a683ccbb08d91667845a460cf1763044989111a28455045a1624ebc89589394eb2917266528998819d21d2858cf10f24614a9985393319e9d92b36c1145b89d9232066781a44542c792754508193a2341ae4485da9a29a27c5793a2aaaa1d50d))))
(br 172
(br 138
(br 139
(k 8 15 0x11f1ea7b85399a2aa60425c8d31c25c2647508129cc105391a5d88508d06d2ec234810f23049f1252bc0cf49415e92aa64785f87351447c9290731cb686396f28a9e95206b186468971020da2a49943439cb488fa4627a41c36c11a269524eaaa0ea1ac6644d19e9284189d0b21062e86d1520b306b47c41049164304cc8af4948d31c27627663a4abe836c1dd2f4ec4954b2461734eca7a4e51c9f8a7a6a868468608a909e952638b27ab5217632c23e20cc729c2bc31c8694529d810338aa2bc9d06720629c608cb27c29c32c9f2dc61436c85a7a4c836cc716e2ec578578da7a82c95d2148916f2a650c6381b4991821021d6a99221662bc6091a06d2bc9d4f44bc91a1a0ce1b63acaf08930525043b325c43689f2149a9d21d61ee0892644f8da1869f98e06d3ac494852bc11e27a47cf72064681dcaf214bb10d26a1d620c5d89e98636885274b9)
(br 97
(k 8 14 0x3a8ee868b9a6a0da4e92221a598c71351241242291a11a4094e1225d84684692249821a4888124c5d8da12640c851327480623a9352643686383121a1b44e91a1e44109e8da18e3a8369352bc54c27ecc98e5149e91a14e41c3682486d264234bf4343d44349e91a4082049e98e54c9a945081174c106d945234a98f210228c2bc9f98e40c851641069186d8a2a7e40c4f49d0a28b263ae220e4f447d452a60ea63a6a2865155d04bc93922a581dc5f88f13648a7e0da12218a8a6050d5e40d62a8bb13a1e4274818c7081a1e47cbb27a3686389d214b9)
(k 9 18 0x18e21a5791a14640839cb31b62a42a46098e2bc6b0c715211aa990d2ec2ecb903baf227c5c8db11f54c23e5789f19639c2bccf40c4bc4091f1562e4b30246578a31dc1767393e31d0d10a0af43408d42d0d33ca905d92221454ae209139c33d0b2cc3cc468a90af3ac1664699e31c428469721824348954c09a548548b21e428c578ea16640831cc115e2ac8936d2514c4d4868790ba10211a358558b31b42447505d2bc2902bc75434148e90da0eabcaca2164983a80f4752dc5584343d2bc1288d22427d0d11e1064682a28c128369661661e84508308f33c5d0495992bc868609463a8b2057a0636c6382bcdb4f46d0ab16e2bc8188991f2cc29073059a466389a95e2cb0202c982a98a90f75144f83987508923cdb0b32ac819ea0b718e36c5491e20c2093a0c70f42bc590832a48190a0b318e18e858818c72240e65988f10e1ac3d89733c6d04d4af3ac2493a19e24ac295d0da2042fd3f214b926410b20663863aba4d4488188af057a5ebc8790921650d1d4548b9105047cf706740cc702c98e3985783398e6d86391e3a9121ce2ec599071ee1766384ed0736c25e338f70c723c31d4508f1e50b0aa8c710d41cae8f529e97886a464cd030790f72ecb92340818922c8bb234304891724082e440c8590710b494c72344882b89791a0eaa78248912fc18e2065791a4d5070bf2e440a1a1727a8bc8b928a3c8638f32062e44085d93e32c5589d827d794d499b021e640ca28811ee31c92863a0e6d8f52245511f13b10348cc70310920f22c8750730f24c881063244276c09128684088f19619e15e65a1a2ac48cc74fc5d0638418ab40c658819e68f82ac8598e9e897881a866d8819851331124d48107908d2f226952838978bc8f31d439c5c8f21e68f8a7a460971e53505d9ce4088908d13528c358448aaa0e6d94f1550d274a7)))
(br 146
(k 9 22 0x45ceb0af0af32cd10af4342948b9071ce6388382bce727a0a339d0f48c1528691724e43c8f99621e2a48f887a6a23e8b93d3cc4d53309e8a341c9989e92f45cdb29c304868658c3041c4f28cc71d44342142a9a215d2947513e5f88697208f922758c11461224b9662a432c5589713d45c45c3d4db27c4f45185491e2de688b9156434bf15317e434e70c58968531ed650b31d425a3d95d4f451c688b96641822ac4f224c71ac49c2a50d09d90d28c558bf2668385750730c32d170a30892ae6385499624e969b615279828c45a9643c999ce53a1627a27aab8b1a265e44f5272ca544998448850892fc45c51c9b98e7a82fd3728a18749ca292d434cb42c4dc2ae2bcaea6e514899b6153216b295245c9a8b921a30c63a1e0868ea5283d90a22e544544db2242ac9b93d2ca12ea993521a2bc43579057a7a8b88b90d224910bc89a549e63322142952d09697e47d510969a2488a909f22e22e469822ae5449991f2bceb0c1048a1a4cd6526a45c214488c12242053d09f544e72ec4b459c5f9b62a457aa628cad94b1132969a9430db26a998cb43c4cc2fc899b615236ccb4149d86da1a2c61161ea518a1aa236c65a1e918998cb08d4341ec65a6a8f84489788d1126da2e0db10d28c28ccb58c21a518cb13d2a4670db0ab345511232bd070a310f11645cbb1172cce710715326ea596f0a317154d3311609a4f459ca99469384dca943c4b82248b2a2668b88b192d4344348b1450a51dc968f536c2ae9ea2e0ea0aa468408a3244224b293e27a548ab344bb053316684ab83aaf21522043aa7a224c742ccf)
(br 150
(k 9 20 0x8b8756344489f8d124e54c398b91022de638bb3d44889d195514114a90b33525c4a545d3d044a2e8190f05c88f0b943c4f4c73d54f1d21762765384494719e8b8818cf4d436cf705d95545d3327a0f5664ce8d68449028b840aaa4f50b19d0db13a8b9520bb5b45982167a9510452756d43c51c99aaa4f4d108196b1a28597349d3705da6a32c3dc2d6738739452cd2304e8912ec5294b3ac5bca29968b8116448b7b528b854a7e09aa1e4e93d3442ecb33cc2044fc6386394ecc863ae214e18e8b95218e618429651ea68a160755945485d8a712622c0a71ac579a24e84093522431c755542da449ea3a44dc224749562e430c0f2539a24e8a28c31964f859d4529e2943448910f4d4c713718e3ab3a31630c5ecaa852a8e62ca68d3a966387a8891674cc689562162667989909f45c21cd14dda940d1f0b717625e27cb90b933c20c8794b2d6638678c71ee5582ed171364f4549334dc53c6a5ad06d27a5c853da92a589053d6731c26ea7a6a36c31cc591610f4d497a661ea13a9a9a213a2063cd2f45c09d3dcc71d62fcb287baa236c594674d12aa22cbb1551529e8b38e933d535cc13a3a555042aaa5c89988913355436cf512f0ea3d44fa2ed48ce83dd9d4d4d115113a1123aada14616e33c731521123a9654f48109aaa218eb286893a1765c836a7a18e3a98689852cf302c8891d43454514a81814cdb2b6938a90890b29221e6448ea0a751ca512f4d42746d92f17ea297620621e40d6516528e52853da94d429444a8a678c68a51134d44bc1e52310344c9d04e98e26a678ea13518e818e7594274cb05d95e15e8788b09d14a5483ca0679a3e0bb17417e488b29122ca6389d1d41125942249d29c2fd6b294688154c713a5954542d0d)
(br 154
(k 9 17 0x10f20609d172898879ea555331030e91535e51330a67841d2f3dc4bd3d08199e8685f88696729e56c43489889a1ebc99e16741c74a66061ade838caa6e3cc739794f44ecf749c544544e721e13739c868bc8e75bc09143d7954ccf1570ab41c9d8f51ce7b820ea7af2206aa8b31d2998604f722632c4ed071073d429ce74f52312f0d493a678449ee1763024e8498f518639cab98131c4fd374f44f44f49d28a99a2e07d19a488c70f20fa5c887905081a6e51585073a1e7a85592f3cc39c55d9d14a3d5a9063a0625e798e7434116c082acc707b2ec7d08b07b1e4a50f3334434529221ea60af2448638b793f16360430c91434750449162642e4c331c558c306a1242450d0a9112304811723e8458990f71b44519a07b1121dc4189122c2a47d1325282645398e19d2242eda9186868409a25e47559432c758224bb1161b43c8af2e414a25c4c972a98ca99d5141722ec7bb3a334810a710217668b0a1d627c459070658578f644844b0a15e7a865a0e1ea61a06344ab5442263acc7054899112368c32ac25c54c6396629c558a919a4085587925e5ca7a07b39c434f31d63dc1ed1318555c41ca28ab9e644c22d0f0eb5459d0359961ce41841ccb29c32c1147d14e689520a73441f4a9087224224f71452e5810d10a62660d6879051ec43ca710f1067b8618f720aab9762f21767b9071ce18627ceb053887344f349c29c9b83e8a708b1ad791a90872ec758c70a71047715353c30ca98a8a5e15629c8741c1dc0823b8a71ec838c306b264b90999171545386b1161e433d05225032751f)
(k 9 17 0x9b91f11234442c919430f718e20654a3ebc917044a6e13a8fb3a12705e4d149d3714326e6d87aaa604c94a9198e858a895e4ec738f50599eaae85794e4fd233dc3dc9393f13b15d48c8598e8387b9530f71ce49c49c9b99e859074cc41ca28e724e978558eb19621629c3d4c331c0a731d0b22c21663ae215348c49c59d4542c156858991862053f1725981ee488b906d2a5051d6514799a28f8a88829713449984b8c113a1a26388b24e1324cc689529f83d5570c34fc9992736d130c28c29a20ba1642a42c95d1723c94a2043115705294348d450b928a998a2a6ec085c9815543025c55526e654751230b317615e75aa6274294b915331c8588593f4dc6189d85da3e32d454142bab7848d6f3dc5bd3f1692ba5bcc715d54c2bc63a6e18215e5ca660ba234235a5514f545d3d12714a14a3322958547c0fa4e99e10b36c25e2944c98e818f304587b2944ec22d23604bb11f01dc5529ce90f31031e68f90b4bc26e59d4708942cdb1791e409b1e474a8e0b73cc73a3e14e6d85389b42c452745e427452a4e0f334434461ae62fc44a3eb2a8a1d50d)))))
(br 168
(br 154
(k 9 17 0xcb0cb1864cc95a1e14e7388f9ee0c3454999d626e2562ecab4941d6bc8274678bb5f53329e17633d251864dd13075a3e19a5d8bf27a739231e619a21e5da3e3ac1535ad1b1e648cf70f744d2b22c22a2253322a47d1321e46c579ae2ec2eccf1e604ba3e4f84ea2a0fa5d9d65c82dcf719e20a0aa449761561ee33d1b22c2ec6797219e0a67b8c31371565f92209793d2bd1f0ab44c236558c30ab25c9786195e10e2ac4bca32aa75a0e0a30f26592f1868784dc8fa1e7993a19e284196838cf2744587592e2bcad13719e3cc2ecf7044d072745f9d61763ac578f70b719e9783997e8d8274bb1e63dc5e4eb54c753441768983a8cb454918498bb46c15347c6b92f29e8a9370af2ec539e633c47c2f2a986893e898264731568a9450508eb4548f84c8a129e8983ad152bc96a6e15a4f42dc4c87b5acae847d5315e48d330ad3443a42aca59235e57719e1a22f29e8439ea97a367b83a9ce5988383dd2b12f4f4ab04559d41cbc8f51794f553107494674c282bd2b27492a1e0ab45435d330bf54c12e8797609d2ec5593f26667a2622aa288384ea2a22a2bc2bc5fa464b4509321052ec7d14e20e928284d10bb674285790734950f4dc0bf674674f74ac6751330a0a112632d135e41d43d87b8bb1f41815e4af265371370af1ae3d93f20e20ea986b9862e65f92f4f413267a4a8d9b620e20e4bd0f10f4ac8d8ad99e1560ee25e5384f9962cc7384e9ae9b8e9256074926959868a812f5e45999e4c88b10730c2e661a1e1462f233c9d156998878c326e5da262f24dc41d1b09f14e3cc5d8a795e13e1765c8970b92bceb17915667a5e0bb2e462ccf08b35c33d1b0d754c9ba2630a07d33d730a712630cad179224a795541424c4f85789330c2e49b94e35ce947d03)
(br 138
(k 9 16 0x4ac2567b94e0b94ad5d12b1d6a9839d2b25e9286b84e9d6618469531869e94527611b2bd3f0a126571023d53234234a707990b23c50a4a04a11454c75264590c333c798e71d61ce618f554ca78da1864fc519020f748c0bb54ce71ea9789fa36ae846891125137264488e65148d8ab10219a2ec4dc3995e0ea4c942958578a31761e62ec758972349f9725982bc890b21127387394213a5c84bce72cc47cf311f33c17241c8116725e958bc8814dc0f2578b2a6e5f4a28b20ab4ad7129c2e45585398214e35d3710f2ed5d155075a5e8f87490b0eb4bd2b12b1ce919868180531372cd991642491a2042bc8902bc8912f246bc8bf1b49297110215e0ee4ec499662fc2bc8f1022c932025c6d224599322ed5d0f717e2cc610af12211e2062ca6e26415e479121325589593a204a7044c9e9434bc8f0a748c9292b10721e4bd530bf5145e49d102619b6a792b21e51446cb2a860af4ad3f27a27aaf83d93b2569b86249ba76a988390309313b414f714b3ac2263c93a8f84ac3dc9f4ec4151f51c9284dc958a1a1e33cbb12b0bf4dc9e84299e1ee8d8838f74eca310f2750b0859532069b91f1794f40ea5f83db0a9baf2a99ee42c9f85da1e30c1ee5790f36c47d030a1aa647c8199eca82dd2b12b3dc47d3d0db4fc2647b97e28a4eccf5c421e9594b11f0af23ec08cb13a9e889a7613d2bd3f625230b69ee0baa6ed485c8a5ade28ae4b3a352d885b45799d1b42165d8c31b64281b633c972bc5d8ab10f2aa6193accaca0958bf15e758aa9b6b28758cf40d690a15e429c2dc5991f3dc2ac5799e23e19cbb11f27419c44cab40c11e54c4c8ab2365789f3ac15e6d84c9d65fae22ce41cad92b1072bcb19130b34ec8f841d6740c33ab29d6316aa842965515894bcd1)
(br 146
(k 8 15 0x19e1e639c52c9b873aae2968f84b9ae858c4902a989792e3ac898859764fc42d1f21e41d530eb4149f10b21eae81ce33cb3176a991617617e43c5587314622c6ba1695819629d0f42c2fd2f10f15654c54d1310b46ccf08d82ad3733c9e8b8a5e85847caba1682859ccf44c2fc9b896a5e25e226afa3e23e595333ccbb04796733d070bb20e578ab891848a168f857976759a225e33c2462bc48ccb33c2145797e8d8ae8a392f11e1e69b850a8a5da1e12f28d0710729c35c8390f0eb0cb1eaae833ca31572ec878eb6140a12ed993446a4758d497640a6e26e1765f95713741c214b899e35d1b42cdb)
(k 9 19 0x4cc166cca7e2364dcdb12314f17130d1f40c12323e46c852ecd10978ea3cc8f9232165541452be8591322c08a45aaa9585784ad0b0f347c3dc5f8af25e17e85a36689ea11f2845193321630c28c0a324446ca13dcbb48c4dccb2268281ec142bc91f54c9b8c7a5e2a6999ee0b5a3e5755305da3e688608f719a28d2b42c4dc688b925623ea985094a1ee7aa2627e2ba7b85792f27e20a8f85799e4c94f1054cc3cd2b09330c3dc3dcf516e1ee578cf0bf12f2bc3dccf414d146cb3030d0748c42d5329a4ec9992f0a52aa3d513023cf713a4fc1567b9372bc9d8cb48c32d0b41448d4f3025cc498cf1ae41c658aea6e2a6aba0a14b54d3b25e3423445758929a2960a11d5235c5750f725e2fc4ec935141ae9d92f3d51b36d3d0c322642c46d33047c7b87ba2617e1ee91ace4293d65413d146798f7654f52aa05d99e3dc79897a1e42aca08f93ac28664913d49e9452aab89a228c9b97e216878b71861ee798d705f9ee918eb05da1e7385d8d12bc43c4ecf71ae3ac738e92964f82ca6889f3dc4ed0f44c274558b947c30c53d471a28da562164bc4acd719e1ea50c42d2b26e7b853d1b48c28ab69850a2a6e688999d253d0f04f9760853449999e1765f8999ae899b60e746c4bd0b05d8eb05794e61a5e27c32d4b17135c4bce947c52c7a91b33c2ce678d744c1d24e8a791361425e798579b635d370f52041d2295952e50f40d2d))))
(k 8 15 0x25e25e4c8c294f1134ecd699522e4295d0434bb4b55521641407393aca82a9125c429485aca5350d27609d0a7186b2a1a9784e84292b5743697141545022c311e42e81e4a50c7594450c712736c186d688b4ac114408c345c47d7108da16aea0a9e84e88115e958a791734286a8e25641543085a1a9b84cae221a2ec2ed6311727430c3c971132114af4bc12f58d032160c7264a7a3610b4346da4e13253c4ea56a28a296505ad2b514a7ae29d808d554c7176c392b0679328daba0839322366198e42c08ab8846aba0cb216368a16b51705393a6da7a8a85c8a115a2bc40c758e722c276a393d0e747c23e5c88f9426186da265d84493215d46c39c8b2266784986599e8b81ce0553341b49f24ca10f26189945449c2b42b4c311232c9da3e4f44ed070af18e8b80c6819122651529d35)))))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000000040114000000000000000000000000001, 0x10100010b0028010000000000000000000000000) :=
(br 154
(br 123
(k 9 17 0x5589f09f2ec2fcb516e15948c0ee549d66384a89f0e625c5d9a616a20c4c84aca126e9b95b1564ad1f09f26e9d9a62562769b94607d2762d41f52b27c4dc1f52b29e29ca92ec31e959572cc27c4dd3b0c72868f8599262fc579d61422d42d5512b229cb085390291a2a16e2925982968096627c3d93b0d3276418699160c61f420d3b24c4ac8f8a71069189591f29e27ca39d663a2e08f9d648cc726e0fa5d83e95610631c5d96a29456a421231234ecab0bc92147ca49a60951522bc24cc745447d792b2524a095524e484eb41c2ac34c5589f16e96822e4f94f4b4c712d12d2049b89698e1334b4a09566784085da6e1762dcab16125a6394211233c1dc9f8cf05b594ab13f1ae2026794f54c1464f8cf31c5d427d6129e1465a8994dd3b054895116558b10b593b2ac9f16e2ca638a88c11ae2f263aa68fa2611f3ac0ee559ce25c2ac24ca912a608a317f0bb4bcb30a91ce1665d95e25e1065585096628c1165595e6b83388f85495e6b8b31260af2d44c94111f57c8312f11f284bb31c57c132b19562942244c8bcaa6295410932be2b8558d20a92ad650b3152588638b18912a44b4b31ec126aba4605195244893116738548549ce2c458c9351c525172fc44c488bf1492cc2642cc9315628c525172b424a548448fa31c59849cbf22cbb0599524b42a44595e294d733d1b)
(br 131
(k 9 18 0x3044ad171ae31c2ac35cb712228c7d0638fa4f87397e2d24c8b48b48639325586ba060bf51ceb0d70a534c2ad47484aca3e15e2864f89129e3325442e421c5f13eb08518a91a6b4a8e2d22d25782d93e0b6a88ab8af21d2b12b1ae53c2bceb0b734c40cc34cc51c206a39a612e08740cad13e618738619d634d2b09f31c34c5a45a54540c545332762acd747c36c6394526622cbf24c17e2c24dc9113e54490aaa20636d15063a068f8618db1494ccaa89ba2e48c5fd212b410625cc30eb2ac5f8e70b2a2e524559a64bc2e62ee2f2a2ad2758d347c2acdb14f2ee2ad2151ca715515a27c5d5470db23e254ab1722dc7384a986182868bf1132366da8e28e4f86988f96e186578619ce15e22cbf13e36d2b12312b4355554434c8f828cad0fa20c304950bf2a48ba8e27caa8558b90c31cc4585597e27c47ca91462362acc14ad690c110d5545cab25888f9172421a66d8339522bc484102254a346c46ccd09d9865783b84a91b2bc30c9334d4711606198e2bd3b2264f8738af0db15e24ca90a944cd733c2dc2fc34caf0bf36c651ae146678459860c323ea98518eb2fc678a29032922f248d1f34c2a42fcb558457834cb70af2fc5aa6e3988988a96e30c4f861a5e226958cf0d348c2bcbf0972663ac254af1162a415e619452b281a3e5584a85595228c498578f60a49524a8fa1522bc3490622c44c5184f8b72544b84f9162f24985a9323c844c40d2712648d792845848931d01)
(br 117
(k 8 15 0x4a99a2d24ac2563ea2a2449995215e528ad04f853d1513e95a2e28e28e8b8868b927c20cc70af31e13ea68a890e95a3e49857aaa22e21a27eb89221272469e95a1228f8568bf27c47d150c30b0aca15ab492145c30c99aee1732868f890a2e21c9f11f21a1569b86189f49c30c4f98e81a8e5382dcad0ad10d47ca70ad2aa418544939225f82fd1f27c4dc538ce2b82b8fa1244f82fc7d43445c8309f15e2fcab09f2e5470870bf49c46caf0af47c5a45ba2e22e2e49f4acb10bf152102a79125185592224c22a5f90e16e4b85f8434bf49ca70588ce3049f08a97e4b52f15e1521564f8b515e30c1868684392340c40c9f29d1f12d31cbb05b8a48cb0bf29c61a4e868af086a4e9f865854a6e17e49cb545415e5fa5e24e13224d230611128a98e25a24c31c9f1a624e65a260af30c2e66193729c18453893112638639512ec49c5899613e14a868c708b2a4bf47d01)
(br 115
(k 9 20 0x33c24e678cb22cbf14e918509864b50113b51c4041dd231672fca79472ec4942ed4114e9ba1a1231274dc7d0bb2d448c869868a8808cf50c48d330398514a921a5d8c748c55a5e27a1769ba420a894f2ec57a1a2a24c4b4a2a9581f4b52661012562553318e1264599612a22c4accd093a566389992e61863a460c720c27c3ea860a8ad641a462a2928b502849d8eeb994327a2b41dc9e98e618638a8a9e0c758cb512d2a261822d6949d2b019c932a496a665da3e25633c5c42bd2b2b250c9da0221a1cc4096f11627a1269598e61849a660c7454808cf14e2c42c48b0c71cc9988126e65a2e08f952558a50ab22c568c715e28c4cc5f8998c306718e5a8bf1968f8959332bc9307703e95255897060a56578568609560ba5497e10622c33947073244cb146588578a39460972ac4a8ad0a3294579ae15a498548af22c25454922678574929025041624ac1dca1434c316a2c61412bc2285690e95852a4232c0b555c9391f58c1cc872425f88f89133c4ac2c695aa256d5f22c5249d95d24213128eae9212f23e84583288b12b2bc890bf2425bc7d504292bc8c9a829984396a5485a823e4092f5a4a107d16a54850912639768d85684589b8ee27c978a711514ea797621a4549b8a72bc22c418af0a7115204bb2a612b2bd1b02f8fa22c539566085d84bcbb0ab4ac770bb20c4ac930a353cc709595e15e9793f30c14e608b909b982588308809266386388b2ecb3025d2112b4548691b17c2785188b1212ed4f08d9765789f35d03)
(br 129
(k 9 17 0x12e699011011669b830c9585895626e2e65083ea9e224bb0bb2e49f47c6d82ec5893e6589392309e92217347c9f14661827c51d3720265a2e21a15a66a5e4fc5ca2e51c4393b15630c1968f93e1611728b89f53c47c9ea5e6984f8ab13324e6197613749cdb29c29c589861ec9789343412661a362e44046595624e0a130c558b914e8f9764dc28e46ccb45c45c2c445ca74dc95845d37454a98ab21a1768d8498991472366194f09329c8ba3e6988d89ba4e26ea794309b8ee979b6578256578ce20c4ac2254718611233a3e14228e30c3d95e53c1ed1f29c51c1ed1f0930a653845c651534548927c22a5583d98621c284690b094211b47c899864084088329c28c610833344485383e88919c27d41236548508870a124c4f96a13b5952d2ec1b428451c47ca122e498f21a425c61047c932925082e95621c288610f61a4950951422cc538af0be27c9911229e1569783c844a2e4f84983393e8f89783f58c142a4893ac29684c8a72bca9404c702855f2ae1f49329e2d430c9f05c93227c54c65a9e1820c157c9310e13e619162d42d25c8c316531d1747c12e2bc599264fc8f91715f30d3314f1150815945949913f21d170af24c2bc4dd1f1ec6d8a392722a2249f13d15a27cc329c26e5a85089931c518b315e05393e638991262d4a914a80824d4f086a9e3d88108b47c14e2d51f1165046d90e1692e64b887126126568a730c05f21d472762a647c6394f282498ab8568a11022f9862bd5f2ecd7)
(k 9 17 0x434b10b105da9e1764f93f2dd3711725a9781ccb122e26e5d89f8ab16913e14280a1a15a5c96e8f830c4fa0263827c8b9374ec6382653b12a15a4b49f1dc1629d89a25a45c2b45293eb2827ca512213e4c8b292e31c2ac9547ccf1330ab47c47ccb2664bc5093b2825584596e15147ca090e0ad2e68f9860a947ca088f9860ee9783d966af9762d61428a93e17618631d1f11f27c930548a31f40c23b9322442d49d92a1161524897611f1dc6594a0a947c9305b95232c6391211213eb99428080cb1ccab13e19651840972276598932a4568c30911120fa5285495a2ccbb33c32c6388b11509f0c347cc71164cc5792628630c30d3b14313b45453c30d3d52cd30d34cc2764086129e5994e1421962dc32cc72a434d374042bc458658af46c1cd1311b2c2488c333d1735c2ec9f8998698bb33cab29e29e21c4f89719612e678968cf12e12e509a69b858c5b9761512452d4bc4541f50113233c2a4950bb2d425a80942638658679432bc2bc7316511219e9e857a0212e1ccb122a6983082fd331cc458c110125c51d4b1591a68aa1a16a2562651504194e21ca0a8e1322dc254af4046798e8b8678bb05398e8b8898af45527032c4897e2842fc9b9271dc112338979225796231c22c25e48848a4e1225288b2fc1dc588af25c2a43485a8af2846189794a1221ec458a52fc4b4a490e6b8348979426397615e18e5f92622621c5f8594a516232c910771161164889308b294bb01f4a52a43b85292221c4a87b1326b85d848a5a2540ee4c84c9225788910e17e44c932b4cf46cdb))))))
(br 139
(br 144
(k 9 19 0x1ee44844ceb5bc8f85c88942c2d4678cb0c741c1a44aa9e2242d4a48ca15532c8516d2949d0b9a7653c5f49faaa1035546584098ea1881a6e20e4dcb71268a85789f1b65a88716e33c9d1022fa20434c33c69274950aa89d1863090a17d2744d08d89d25442b1a10a2548d1752aa448a52b41412355514a9e81358d0ad09f2d45293a15a2949291213ab89150a54f44f431c5d28227430c3dcc72342bc5ac8d54c50c3045aa7a13a9990b65413aca82d5954f4b9047a8252c455275f555055ccf41c929432b622650c9d9ee0a52fc4e85f91e33d0b14947c50c9da2ab182e95d15d22a46842c2e86196ed095355411a30492b1242c618b92a62d53d15329455455cbf13d41c55457a861729291f1554b42aa93ad2ca8a48449494ec6146354950c4ed690b527450c899815557d06093a33c308578a1a364482a48931c2d413a5785797e30c5b8cf6053d5054720c1410a091654b021e45aa7a5a434c5aaba0ad14a26c13e294b923654d0b19ed08968c09475545545aada2949d13d5044513d0408a94f4a50c74557105ba2a4942e28a982254448b894a1494958910b50429cb51742e42a5251825544548512a14e5a8890a38b72d44f8811262da4a8999474b44282bc36c8f4f42dd3310342d55274152409410af22434d5d2959509d26e1434549294e504a488d8a495e6788d9031a62de5253b08b49d0b5f4d7)
(br 160
(k 9 17 0x32d3711e46c25d0d10d152928568e710614a6b8528d30951061b68696235caf04e8992bc8906b92b1f44b87b10613a13a869125b8bf1072bc36c5b17e35d0d2a616eb182bd0d2cc16e34c5f1964e926998b785c56f25e255630658af36c4190726ea385c419c9551d330b309d132578398b2a4a548549166b85b50513325ab286d9654dcad33c0af33c4ccb735c2fd550cf2b42b4679621269586b8c71d6a3ab60932b4548b10ad2742fc93a8e27c958106b2a3617e4483996227d2512714712735d251254bc8f0cb0c140c758d31669b82a4588c14944e8850b313a335550cb2ae528608a95950d42c0892dea382a54746c44c9f4941828d88d97e959ee2ba20618633d1b0c104e95e658929a630c5b8cf20c15e6d8f72161068191e08d9067b841971274c715d4dd470db046c6516e999261a64e8829122e25882bd050c4885aca4b4c68ca548d310b5d4cf14a5681ee5f8e61062243dcbf0af0832a4b146c1272bccb05f34c9d09d31c5752f4ac2d45288918224c24ca904c95220a4982bca92944ccb71655249d06d8398ca24ca90af26e5284cca92362e2a59272924e99e6ba7a1952aa31c224cd2542b4851695942141894a2d42482b4cd0b327428e2555d08f2ba2757d0bf6b4725492d44ec275571965b8c22ca0af36c459232fc2fd750579ae5b9550a51ae5986b96a1ee2cccd11b09b40c2544384e8cf214db1232cc5b84284aa564998e08a09d1948daea594cb2a501)
(br 164
(k 9 17 0xf709991f6842fcf7184678be867a8e47c34c34c204b93dc8f85c94733da107597231ca70be9ee152678a114e268658bf1a618e27e7594e216408234d31630d32c6a398e42c51d1b1027b8a5a3e0811a651c8db166786791b36d654942aa0c25a88a4e901032d012166342165c93a24c0bad0a66aa83aca90cf2fc4985493a30435c6d99e9b89da1640469430d4b47c33c36cbf15e99842c9b1b630d2f1695c40ee1a62450729c4e94242aca2aa2aa4e8aa1520d318436c4d8bf594a70a747c0c25c8a933d251550db2ea8089d2550d137256276b884dd3b5bc4dd3f09d19e4ac2a50128eb48958a5ae29982cc699ee29c51c8d92208d29c6796535cb8a4a10214e3dc3091a3346089115435c2441146921c2845d02fc650ba35842d4718431c9d2642ca8098623e4ac2bd3325a4996a34a13b1944958928eb29c55d433c598c30af12219e5c86595233822cbf1722e2698d0a8e30cad0e711f31c1324995e2fd2b0598b9274488a109d2b46789f95e24cd74153d)
(br 146
(k 8 13 0x13219e5c8c10b722436c8696208d31c7b9521531634dd651374f439c7b8a99d68a82fd650a94550d069aa61a642d0d28e4dcb124449caf3dd3b162b188aab62aaa983b886a86b8847d4352c5552d0db0cb1a68584d9ee16531ca99121726785c962a3862caea8e54c51d6f4f48310514a1d61d642c539821827b8cf1550c358d2f5943043ad2f0c151cb19434543042bca52c41f454c4bceb4557127c2de454d30a1936a395b296286918a39b61724dcab8cb42d0f)
(br 150
(k 7 11 0x664b0835ca930a5a831c5645d0896555535a614850c725615216e408db4cc4dca706b8ca9e824ca90db55c9e89e9ae6784089d40ccf36c40d1f27a10a8988196a54867854a8e86ab2b2858cbf86783295213a22ac24f4a3aca2b22b24cc8527aaa827a638d72a4b56046142b434c852069f8c290d51c6a5375951f08555459454a7a2c410d5948533d69)
(br 158
(k 9 19 0x27e33c2d41eca50a51e417424c9d09d0f6528650791a4568499821961964984997e2766782bd1b11e61922b886214a2346788ab1219e0cf2cc5b8c14cc29c99a0619e9d92b5c48104549d2062345295d1e4274274c715a4088a2ba0f220461891093285151716b4ba8da1ae11a42cb899e32c52c35c3295f4cc2942de5788a8d8658a51b618e818a74dd6516d24e2e2bb835c5d68449d89454312469a15541e46b8bf2d4a90939372a46086d95526e2744092216149cb782d4a95548335a26eae81335bd5520c25eb79610db2c22aaa99734cc915c55913730215e8d857b16186938c49590a16b420624cb914741450aba206204aeaca18231c46ccb26e8190b16e26c594db19ea395211f4acb7854a36b885385c52b206658cf2942de4bcb0a564dd5519c23452856d8935a9590311b18b4ac81aca3042945952b3160b74ad6f5c408a578c495949d5520c172b28a3a3608b31e698679b630c8188187712659a0a1a646ca5105584152b2a6e5688d88d83988d8af4549d0a7081274c75c46c48ab12236d081946390213a52aca04e93231c44849982828a11052346d0cb34218e4dc31d0308b19e8daca1035c46d91b18916e2e9a145418e6248191aaa95209329424cc70da22c42c499523055d35d6911b0da0a16b41a44c8c29622d4264a51149bb0215961459063a2a2ca5aaba0b5575610b09a11693122e9ad454ba8b514a08daea3286d0ba624aab0205d14ab08ad9034546055509d6259505f8329968d83298e256b0937594a9050a2a2941422065a98e18e3dc9f91e91834d2305b88a6393a18e40ca9a5e17e15532c528b7275330a51692bc5688a9422c4548498af654294a7aea2d2294a5aca29624c34d232d51b5c501)
(k 8 15 0xa18ba58d4b286b286ba9e2caa386998634c810a917450c589b629e5ba5e2ba16632c69a6e6153b095a5e256a19472a64ed050d328e29629e95a5e4ed710a5b424eca1a4e10313e20648a5e286a794706456550c36d074fc2ea8697d4ec332a1a6618648c578eb1b650d2756431651c878af27695848d3f4358905c4c4a5626ea1ad21534acaca764cd8105645091a48d4314352c5950729e2669f832d7315e50c9999d2ae93857827cf72caa5857d8124c296b2a9e1962dc7b8758a7996638c11a62fc61836c9d2d5471a13025c5334ac28e2d4859030b19521a632d5d29d7d15d34282840aca9bac22862cc4fc5f89fa9e21a53d3b0db50d231030c736d2f03bae2174b095313b2b246a6613b604598bb98136c595694dd01)))))))
(br 130
(br 152
(k 9 16 0x31d5511521630d611e45684e861afa60829d7d15a308c6a9a20658854cb30c31822c50311536d510479821f45f4b08d22a24285f49d22a3041a4b116d2b49515116419e53c53c9d22c5f52b1754cc2665d94e14f14e4e9332da878428c12562751524a40b5a35c73a064bc42c75a4e2068f8a8a4620648cc715312a14e454c710336c13a4550308b47d3f15b1ce47d2b057a5658ad62d6454588fa16743c2e457a0647c7393f0bb2cc2ec8faa60b7554a2a569982e48d0fa2145688a92a0da589862a292b32036962b488185529c81081902228818fa23e4584112b23e42c22d135a49d0b20cf27445443cc72065388b186494588d207d14e4e85799e13a598c311f31c35c95a7a3c88a89596223e858bb0859ce47c87a6621e4e94f11350413a4f82b4810ba81879115254a704f8c747c9588fa2613a8788191f42c1b43496245840a4a60ae226647c14740d4f2d623e87842c8b4aca093327443d5124aa489f8bb15a13a48c32c43cc740d870cf23e458b1063a0613ab58ad25614e5d8c214a14e40a7a1ce09ea066394e36c95b2a17627c8794d103454958fa2164ea2a658eb1b613a8598d29c9e8638c20da58848ca70cb2c47d0a4a1636ccf53c2265888593a4f54112b17e17e6d85f85b93a4dc559960b717e8794e0db43ca499e27a1b64e95a18258c1b43293a23e308b18fa5da66494a9)
(br 138
(k 7 14 0x12b18e25e49ca75a4998ae89530c12a9b82752b31c992864ec2ba4c85395297ad23322c2ae92330c99aaa04ca062165752b5a4998b49865e53d13f25e12329c8fa7a4cd7110f20e48c17ea190709948c61aaa24e2a4818264a92e299a7a061a7a27d0313f28e63a3eac8558b313f30cae84bc9193729c6b89199612f1ae9e9862650312336d51)
(k 9 19 0x13649c31c978b119681899899aca2c4a3a5616654cb49030b5a929786b8b49a616b34c990bf132ae8a4ae217e998a498608b5944eac295a1619e54c878c72e226e9f853a064ad2310b2924ac35c990995444acc312b2c422ccf28e0e712ea482a54927e5f8b31654ac1cea4ae299a3629e2b2618979a6132564a798e18e54830c34d4f64461d592669f861a5619624cac8498cb0d361c40d335942b4c32a215224d795251f1331372061325985f8cb0d335c1565f88b2ec1ae698cb2742ec2fcab0bf2cc65849c8b304e74ad0b0db16e16e32d370bb35c4dccf13b54c51c6792b12663a260db2fc36ccf1491662660c22bccf36c8195a15e196998a397e958c710b095274d71651162566d8ad93709598e56ca940ca98b6a9228e2ca6d8c104591252949574bb46d41032cdb15726634c9f8b285499652424c8b2fd2b42c42ceb10b4bc15929cb0a4e29e2ba479ae4cc97a0614f126284eb12732c14f29d2725e818cf20e9186389993f186738738c30c31ce34d4926695854845a92858b589915e2ac0b9524d71565644798632c62c2accb14735c6194e14227435ca731d0347c35c274c710b2fc2fcad1620bf19ea485796613f2fcdb4cc36c5985f9ae1665c81ae3b8a391e2cc9d31c990bb05795a2bce71562cc859ae1ce5f8eb0bb31d6b0e72942cccf057a5619e17663a3e53c9305d9ae2fcdb10748c8b16b0bf0af14947c934ac59863a4636cc346d3d0c70a9156157594c727ab389e90b10b5955d0a921e304890c10bb4f44486090b22647d6554c54c6b89f889a8e4f81b4a11826daa21ce11b43cdb0a74fc5884fd5327c54ca918eb892b04ac7d1762157114a15e42c658898a9a36678eb2a5410851764ac6b8eb1ce29c8f823667952878458db18619633c58c8d97619e9e8a72a4284b342c3ac4f4a92442fc99063976176b28b2a1621e67863887952bc86b8bb4f4b952525)))
(br 145
(br 144
(k 8 12 0x20e4e873a1622a4fc979ee10b29c7b8bf25a1032953d2b442c24c7b8bf2d42747ba8222a6187b88397e2dcad0aba0e40ca75540c729c29ce723c23c5393341c29c20ea098e2d423cb73dc3ac504f70a741c146738f742c31c932fc830a714720e2825692a11652899a2a6784c4a892f2747b94e17e99845a824287d14f13729c4584ea6223614e81a7a25ea094a30c40ca792725e11e7b8b71ce1ee14a7397e5a8544b529e204998a7a7a1f4214c3454bb)
(br 134
(k 9 19 0x26619622ca510f0a394e62515116aa82fd15176618678a3867ae20a55e4cab125394d12719e458608a130d4509d162224408538a29168793725e5d85399e2ea8fad61f4604baa9e18e334294a909d214489321626188f8c30bf1ce858a90c358c30cb32f228e4e87d17928656c2755526427431ca71662fc5d8d353d1505c85c9a619e54a2a14a1d6549375e424451c8795234cb149559039c89045274114b156458ca3858a1e679334b429c4fcc718617630ce709928e30cb70eb1ce5f8698c715727e458639324cc47c978cf30d4d16114f2c2aa9754b50118529e2dc2ec6989b14e14e65a1e14e43c29c34d0f1869691e10f32c4ac8d8c334d3f05093b23e34c6596e9b80ee9b9d60ee32c30cd314a8f90f13712532c969b65f8624a698683843ca317e2e429c519861762dccd0a7274e713b26628a4950f11b0a34554710a21e4590104691b43cd3052a4a1125884ea2a1621164e971514bb0991766699ea8895839ca399e418548a54045f82c48f0a31525b8c717eaa82155508933cbb0670e742c6782145499e31c2a4b71ce5d858ccf17e41a4a17e17e418304832c442cb795b28e95828e6390667831c2c4cf1124e8b717e30454885089294bb51541)
(br 129
(k 8 15 0x53ca08db05aa0e4c49f9372822826192f24e4782ec558c323d1f16128a2b230a8392725e4dcb0865952156b8a7a0775149ea2a25a32d0f14f0a52745c82a256b168f8a789391ea288091f4dc978658418a511e4bcbb43d3129c16a8f827429d4f51c2545a94547d31020c995141062eca7a8a53823d711061765496a9e84ad450c32b29ea2a5a9272e216a4554714752c95853d154dc4f52f1155642c254a5a2aa2d461a6253413a24ca796a2540932a54f5d541404c709b94e126668539462c429cb50bb26c5c82ed2f20e4fcc309d12b2e45d96608f087926548549321264e8a11462cd0110f1454f4a797614f4051531ce7)
(k 9 18 0x1ce28619eab91f42c25a87853ac222c4f50128265851ccf1252824b4bf196558808b724a7589f8a11310775cc55d151154fc5092d3dc33ccb0678bf54c2fc9109b94f54c5da2a2a24fca095a24e2e650c7308aaa69b89d404e7023c3baae7ba265984c48793a1954b55903b8bf29e98a025e42d44ca2a12a2d4bc88920ea68585150b52364b473a0241d3d15927a92841c65a0216a5d94750444c3dd150b512546c5153d159454bb0eb1134b41415852d2627b898a3e25a9e81429eb0255c8fa2a0b62ec4d88b29a4c4a092d39d010d32b249453caca5a5342b6969475850f10141d530aaa1e0951555c4b08ab454a695940447ca3a5a494404aaa829f98e0bb2264f48093f22c5148f9372fc44c9512f11f2fceb13d0b89664b50f23e2cc2ccbf5ac2acb516b2555109694d28a87ac20bf6553112d504f711f13d3dd070a916e16e8799614d4042757104948b186a985d8cb24a30d4526e1452fc8a9662e55114527ea09ce12d3dca082d52d4049e830ca7ac25151511539c5151f13d41cc74ac2a42ec9b85984288708f4b43ba9e6794310627a08b5c4cf141404cb46c4dcb70bb26e26e808a08bb25a6389b8c74544552712525a67a2606d0b5614214809522c6404cb09797619667ae28d97e2765382365f99619620c808ad157214cf142858588989765bca390b1570b14b48596a264a28a8a2a226bc85fa6628a28a55c8daa2162146a899611e50a4a8786153d41cdb))))
(br 133
(br 144
(br 190
(k 8 14 0xb6a92838f727639c658304d705d9ae2947ba4a1ce9f8c307b95a13a6b94e14e15a9fa0e2f8989430b54ad03157286a585384291622465a4e2a6699ae16a2cc35cab17613a54cd33dc4ec65a7e143166608bb0bb4942244d94e32ce701ccd72d4668499868393e22656ca98524d7061aba9da8e1ee10e5a97636c61a82ab8458c31463ac35c8194913e5d8b349c2b49d94e4fc49c34d3f41c2a4538c327e658838cb39c8f0b91522ec4589d2821662e4172a19412ed2515a15a4a8ab853a76504928cb294cf)
(k 9 23 0x11613a14a928a396a29c458ae8b32044c49327c574a1845aa24f4206a39435ac19e29d5d4eca6906126182408a51721164e84596a6b85c5852ea12a459150890d723e458bf27a0faa794a21a14a5c85c88317627455a8e4eca70950952768a986b4867853a3e2a665454d6329a23e41d470bf1a158ca39954349f0cf0b52fc73ae20ca96a4cc55d2554c54d3b15d4bc435710b5116494598c346c30c5aa9a097494535335bcd70a511b614ad52c5b4c28d6aba16a9e97508f0ab2a43dc8115121444a4a25610d27d471472e428d2b494ba91a2a44e839c8d4545689516a2ba11a2a2c289516a2ba8aa8e6941dd6d12516a6d8548ab16a9e8d490216a5688a22a4f423cb524a2eb4230a05f92b3048d12b24a5489515a07d0b4b55741e49d09d9534546591f4c42ac204a9a4a9eae205d8cb1f42ec8b224684685252eaa893127a528989332a620ea5943151286ab851ce71315458f0a8a624ad1f034972126294ab4f4c089591f0d74f5036543041ae5d8a39a6172b58db2d416a499160891f439cc09721566586b96a5285a8b930d4d57c254664b596a19634c668b915a29a5bca990e15a29a5c9862fc2745689516f2144493ed08a99b61ce3dc930b30f72ec54cb517434c6688697e2b41ee69972468b78409ce1cea9ae204eaae2ae13e4e9726b8bf0469724342fc8f13a73b2aaa8a38ab8e709551d9509d0490ba2fc8929436a5aa7a08917e528b521a4286b85a89d1124f94715a2341f45a94aba82ec9d1490cd39d5309d15286aaa0450ba5488d85fa8e468659b62d40ca9e88508b224a549541))
(br 134
(k 9 17 0x1691866b86ba5612b35d3713b14240d2f13b33c564959ce27e17619e528d353c3049513220e61a3e29e4bc679074cc1475a45ad3747c2ba42a7608534d2f2661962745c84297eaa85f91b11b4dc999275d430c6091f255490215371a32ba9daca25451d33095895a66b2a9a14ac29555444fc34d2f2761aea785f9a14dc9585d92725661835c618994ac2fc51cd714e9b8e719e2569faa217e5c53345455c35c959ce41c1ce95a7e2be9d89d8bf46c49c54cdb14a46cb297153c8f83b85288a8612a4bf0cf2c435cb9265572cd89083564a38aca0623e34d3f2860bb34d2f059a4e9d85555928e6553714f5c45949d937454a70a3a3e2f22f2aa90149c41c2ed591362fd2f0bb09935d2b13b25e49c959626189b93f14e4bc839270d75c4594ca99e256a6a66a28514d720e1ce5f91325e0d72ec36c4982eca913222ca50bb17e28d4718695aca2ae20e4fc51c5d8a79ae9baca1b61aea385d94a6552f12a2ae62c4ed070bf53cad852881a8e9ba8a8d82ec214a90952c52b5554101768d99e33460aae1629d89b9961965f8598529767384885386591f2fc672c622c55cdb0cb14b47cd30971372ec2ed2715720ccf14b19a1162c4bb28e73ab223e162739411423057105d14f0a92fc5089a0d317ea785fa8e2968f8e75942ec2fc538bb2a4698c209f2a45d88d13267a921760a55151f0214a52fcab8a117f47d3711f51c1765c8c135c2965185285897e14a678528f62ac22c9f2ece754525)
(br 138
(k 8 20 0x65922266244e719e196879521711748794725434c14f4ed7d1ce9893727c2ac4f90f1a61ee13e3049e8bb39caa87b8a32fcb354c1962f85da1e21c21cf709534c6186982acbb1a6af89b12653c21c5a89343cd70559962d2b297e132584146358304f70f72d43dca30298da5da8e17e12c990bb30c20c35cc32d653d7d54430c810d718639d3127d2b0872a499854a3633c4f8a712e28c29cd3102b284785393e204bb1862740a7266ab93a30c5f817e9b93d5449896a3b8428d213335c931371373045889291e17e8d85387d274cb36c23c55cc326253c5a86d8d30b535c176304d74cd0f0974fc32c186958b535c4c53727c1614c4d727a1aea7853c43c8f4c54704f90f51d371314fca70b514e35c4cc8789f2ece70db4bd03)
(br 146
(k 8 14 0xd724e55c33c5a8a89761022ecc139c55ca10a78a1b0ab58b88d74f45f9590bb17458c998678af90f2ec594cb53c57432d4331ac283e86106132c9b04cd4f14758c0e5595942e97e19eac956a291b0852e4bf2fa28a5f5850d730a12746caa9412fd471470fa19630936bc8408509ee3ac658af99e1aea5a7a54a9228a0b90a110f2a4bb1662acd70c139c514bf0812ca4fa92176514588f717e2ad7107717e32c294e71373dd650f7524ab852a1e30c3dcd71961763dce727c50443c7315f2e455916a8a5616a15754c5251b1dc9b8448bf28211646c524a297e5489918610f46c4f825cbf4dc5396a4285486ba361cc23c2a49b13e8786b90f13e30497060a1e5199610f52446ca88c316a4f4d7284db)
(k 9 17 0x294cb49c30d07065a4e24e5f93f39c4fccf0b325652481a6e2b224c52a760db2fc9fa6624e40d2f0cb0db35d130b313736c5949d8935744ed5304bcdb5942a4b55242ed0346c2cc294db0cd196555030312ac88a549850b32b22a4a50bca065859551457c6d959524504a49592d42ae1662a52f2064ccd724e25e35d070c110e32d3f1492827b83b8998b539c6d8930498ca4586d9965fa560b5524126458455145292b1650b8ad25385394a2d4a9854a6e81a3e2d62d6328931492d41426b8bf2ae32c499b61b6528618a4a8a2d45295327e3b84c8c32041b65ad492822d45293f22c504a987b9421425a8504a54ec658932cc2d24dc23c8f8ca6b822d1f294524a096a4fc97a068da7a18632c33d130b528a8f8939ce14510a2d54912614549ccb0c29398d1624f4b89672ba73867a26155236a4aa62922d4a9a3e54832c49a362929f85a8a990139c5893d13a16a5244d1554fc524cb49c46d3b2cc13a5385393e1968d86599e2362943b8b535c89832c5a8ee8785a8951822c4691266d828a6588b11e166102294bb13736ca71ce13e54cb597f21e0a52742749f202a79ae0a7514c349c3045d86b96a2ac5d44f5870b5654d319627a2b4c347c2ec53c7386b94f5048f27e4bc5ad1f46d0304ec5149f3dcd31552fc6d90319629a8f85584a8b591f29e498bf13e20452a8a1565a8b939c11621e9993a14524cb918613a558398b92341846192a15622cb508b033916aa8c320422c2053d294d74ad31)))))
(br 151
(br 109
(k 9 21 0x19e15651c1564e8a112523cb70b705b94a5554116a9b8282429151f42dd2516a4f9764fc12d4dccf28e25ab79a616e4b82d44b486a821426182e2ab9569297610d25c504ab4cc9f9ae0894544549d0bb141214cf1574045a4a11014b4c702bcb11414cca48a782995e8097e1222ac2ac8f14a2bc5a85a92e5d84acb1176618152b2a0228e8a84e88f14220461976638132548b340451c6093a30c514214ad2ac548c21563e91507b12d1f44296a142528811865d9ae18e2ac5744cd4506ba661523e84e88f1122825690ab28a52ec10a3e8912662c44c8a52fc22a3b9662e60999aeb2915264af33d1b0274b5655210af0892fc898cf2662aa4f51549c2ec4c42a2969765a8a98b115144d251470a8a4a5d91216a4e8575650b149431c4e96a1534945a95e2a64dc2ed5d0c72653b4545bca3a0215e2ca9691529229a544a495d22a3e810a548d32fc89a4a6786b9732921ae8085d8b717e8688692d2a246d134cd0f0b715510a5042d5311554b51311349c5785797e1624542fcd30af2cc608c308913a63a3622a929213ac2c49e901067a762d44ecc345450a0e2762c69394e09394e20452976226878ab1361764f827cbb2c41472264fa1e2bcb508f15e698454c141c44c808bb15e6184f83585794e8a93d04c9520fa264ab057a2a53a020af16aa3a1e09d14eb994f27a45429e3e8a12d4bb31d03)
(br 91
(k 7 12 0x5d91f4ec2ad15176504555214acf70e74cc49443553266878598878af4ac8691f34c434638438732a658d2b057a5661886a761a69989b41c276494bb09f34c34c6923e2844345d98622a8382a4ab0558ee5d89b9a62cc51d2b35d13027d3b0ae8c31dd2b06998e508959532bc1dc509662762745da428a854d570bb14263a264b4eb)
(br 163
(k 8 15 0x55819cab16a4d93255a0208926c9f04da0227ca740c40d0f05a9822029b95227c57844c9f26c26c495132acc73ac24216a2acc740c99863a360cd2564d95e156539ce23615318e808b10b150ceb2fc18e11331ca4a362fc99956226959ae113434a48c708d98e2bca494324a4cc9b24267899854c99a36102639ce50c9585050d19e1ae63a262a6242959ee18e16931c55a2a484999d60b28fa1365a88f14f204c714e08929cab2662bc0ee5589b14e2c4529ce81976095484454878b117610f21ca706b1762acaf40c1ae43c9d14e63829cc733c44c575250c704d94e8192b0a13dc5784e9d68a92d29213613681a1e23e29d2127cd308692141c8988393e31c44c1cea0a1a4f4a492146c31c589d620e18e434a722614e14e96a3e1421565385795a2c44b4cc96a13625d1b4044ac4f97311e2c62cab492d28a8f87393644cbb40cc3)
(br 82
(k 7 11 0x8f9d65f8b114e2567b8b9039a3644c8790d1ee5d818cbb0f746c9988696603ea1a5da261764d9ae0a0a268692111307d2ed3b10d13b2cc908bb46c39c9987baae4d99e1ce818b2818a422a25388fa6226440cb51034f44cc9e89951443c44d0d494d3)
(br 181
(k 9 17 0x7b8a2a0641c1668a9761768684c84c85c90aca8951122c88691520e44d6508913e41d630bb5542ec1ac5d94e44d0f0b14044f48a8ac8ca15a575590b9484c49691315b4aaa2a0bb5544f8cf1ae2b49d1592d29e88a22a27a3288a86b93a27c0c72747727a5388a99e22ae2133184514cf1ee1522ec564b905d8fa608a1454568818991032429993a0915653d04ea5a13a98898a2a22a565451594944c53d115951251121eeaa93d0555212e24f93109f18631d590b243c13a9895535d152341522ec4cc4c8c32152d1695142563290d05397687a922662b2838aa9328a8ac91321e92aca40843d25097122304448a914e2745aa2a24a9689893d09916a4388a9222ba2a23051510313e26d311323e890aaa06d1323b89151431c75a4a1521a64aca298e0c347d0321428a3ba1aca821c3e8a71664e856421d55274810e711b43c838af26c1769d92b0bb40c2cceb11547c9f17927a27a4944eb4a1d610e214539764ac215010e726c40d0f455ad0958f72ac18c9b28621a998639862cc6984f8b33ac2c431c9d17681b2a2289288690324a9990123e4f42567391b0e740c758868a12066982bcb130d152344944ac41d0366447c4fa9213e4955d08fab22d296887a4a4aca0892a921428098e23e0ab5047b855a021764ad491363ad1b21e0c747d032a423655839d1b2665d89f8c730c25d031a6186524a0a0e86aca258a490d25614e4cc9b22640c21cd30ab0bb16a6b85084a96a23426c4493263839c7712e5988f92120e538588bb0c729cc306119a224758638b33dc2d4599252ec6985d9862065390e1f875821cf70a71362cc439ce5d85989734c1425d986176226598ab1a66b8be20e4845985da1e1768184c8589862d51b0f721e1566b98e5782c51b18643c8690712d34c31ceb11b2ccbf10d0b12cc28a5d8a2a3644ca91210c75149533c5d)
(k 8 15 0x4544c88389b166538f724a20e61839cc32ca53c5397617699834d4f11b63429c5daca0f746d3d52419e618aaa2a0c3455310819715549e9310c71a64f440d31574a7067a1a4b49ea9221e55496a662ba5252515b1ee15a4a85d8c3081a864eca709b1ae99a2a1ce1827ba4a90b4209eaca818c7030c9f08718e578599ce818598a99d67ba2a18e9286188f91513217661a068685589f09f31c34d0d41c40c276638aea1a40cd324a4cd0f1450eb0b327d4f31d1f40c47c5d9ee8a82c50315227d0d0d318e18e758cf44c1ee4faaa1d6838a8a021ee10ead8a717618e34d3b2660bb45499a068787209140c2eca287b8b9976a993f0a931d150e704ca2a819134341768a90311541c89aaa21a2065aa0227644c8185a9a61324946998e878ba22640c31ceb09d0a727cd31131a6aa84f98613322a18663a0649c928d31d62ba7b8818c744cbb067a262747b8a71ce176698638d340d0f20559))))))
(br 157
(br 135
(k 9 18 0x2da5c42d4959032942e22a4b514e25636cc1a9ebe8588db0db29495aba13a31cb093755409d2024f8930f61b624c8553c53c990bb29c5853359451c998f72022c46b96a5482642be5d8db13aa78a7266b29022ca2a646c8b05489d5941f4b290ab088096a2562caa7aa220653b0a9684ac545892cab586d93256499a8a09d2d4a7969155574a8a9204ad5d2024584ea661a622d4f1325289505489947c182284bb05da3636da52baa48b094715147ca51012a25752b2b2b284054926654495aaa2a2584152429510a9182b085d88529e29c14ec29a154408ab0b2216b5458917329eac93ab284e8b90aa2642ec5888aaaa5a14d584535812e2176545892ba236b291f0931712dd330b2a662c46112d2c241c8f9332e253863932a2a1a046aba27c5ca5615b2aa698b919e31cac93215d34c6785b8cf36d450a79a65385445446daba2a254c63ae29596a21a1735c5454cc4cc31d5d20615d31d4f0bea9e9f858d7d2de5752b4c515)
(br 131
(k 7 14 0xdb19e2a45a92b16e12711b30c73a0628a46c46cd731c49c46c6399e6d93306b9863ad1f15f4ad3d12b44c33c9f861ad22d24cd0315528a958c288192a1ae145254c34ac6d836d1b5744ac67a6ea882bd2b12b554c745428e75a8e39c67867a921862bcd746c938595494ccaa85451f53428e8d9555840af30c30d4747c5ad555642063ac738d7544aea560cf2aaa89335050d)
(br 137
(k 8 15 0x21a9b9471662829596e13e9f83b8bea42176404274b74342dcb31412ca9b99e6984f9311a649420c274d323c4c45da6e13e9f8a3a3e28e6798e1872de9b8598bb34c929330929a6282544b2869b0e9b88b2665b88a92b0bb53cc715522a40557115133494495310bb19e90863a6ea385682a4cf31c5886796e4053f36c1868a89b89d51c809215951516a50492976274614b0a02478639011152749f2661251654dd1b2962e69999e18e13a4047709d2dc2dc8b10116e4946194723c4f8658c316667a7e0b5a1a6155118e29a9085a93f15a9895324a8f9ae29e25aa095d22a16527ca097149428227c5044f9ae33c7704e93e282494bb5cc2ba504bb13e448408a553c22c5a95a0b562416aae93e13ea894d51d2112516a48427d4126612527cd34fc2642ec264d32a64f82f96e20c51cc794624c27c4c9255bc34d4f4acf7)
(k 9 17 0xa38a38bb31ca793f051480a821662ec51aba2ca92a6e1660b123c499762a645a9e50c29e80857a8e6599e08b33c33c8f15e578cf27e54c599572ac18647ace50c1dd4f0bb13329e578a791eb9819ca310117633c8f4dc0ca5d89d20cd70ae9691692ec574b489f4ac31ca9ab28a94129203b97633d590c31768a9011121015cc404c352495a1a26624231cbb116186186514bb14e1769294f4342eca293718e24a4ad0d32d1f051c6512a2d5491460cf0cf2bcd70a515228c4e89296b6145a9769085588b0b9a92504bb15e19e5185198686820d470cf0831868f8a32ecc746ce70958a7049c9d51c4798e2bca782dc494af4ac5388f4dd1505194153c6385988a96e14351ca708f56c584a4a029386395e4cd0d09346c236908578cb1332ec27c3b94e13e498c343429c698af4fc2a2869454ac4fc295210c309353d0d23c5c41264184993e50d470f607751cc30a793a5d8a2a5663a3e75826e19e24cc713718e4f890aa65d8638485a12a69b9a68a85d8578e71462925d95211e26e9099e08b1ec2ec928b514116a47d2115333cab35c17620cb191e50c20d1f08f9566b98e8d93f013e3e883574498639320ae906594aa9311264f91f0ab1465796a16ea7a2a959ee09d29e224a38c335c11e6b94329e4dcbb0bb12d51cc70579ae2829b9ce0e72ec29411652a7a16a15ea793a186539ae27c2d42924e94e2242d53d0d730d471751cea88a7a669086145a97631d2b0c315e59424c9b8e753c4f8a782e4d712131c36d2729c4acc351c49cb1066a4e34c618e740449c9fa668689589b85795f4ac538ae91e13ea7a8e14e30c4f84fafe16a24261abe4cc4ccaf15d4dc5f4b2a9e6b898a7e14e13d30cd72b653c11eb397f29e56d4717d147575370bb07d2ac598af0c72642bcc30bb2052b0b3564e745503))))
(br 172
(k 6 12 0x2ea4b4b29550c71b692952162404951015744b49fa1a8985152741c10f24e81893a1a30c50c9f86192d24a869372666590751ce70a495350d1f)
(br 160
(br 137
(k 8 14 0x10351c51cdb05ba4e206a39264050d086a66559ae2c27b86d9654dd5f10341c10ea38809b6638be16e1b66b895851cd718e558968cb2dc2dc4cd5536d010cb2c41aeab92d14a2dcf74fc4dc938c71260ae96a59435d252ec2ed2751c28e63931093ac26b8558639b62dd3740418680a0e0ab1dc29e9092618eb292d3dc8f18e49c40d3713f4ac65a024849692502d4c74ac96aca20e35d510db092a8e6397618e2ae12663a424fc9b9271074ac9282a525594969ee4f82152d12513727e86849a6615221a9fa5ab285284fd0d10d25a54aca15646d2508928c594bb32ccf)
(br 141
(k 9 19 0xc30bf39cb113720e80854a661ce1465f97615635c2acc729e2424aca997e7b84f4e70e756c40cbb1ee4385246b9524fc51492a1a484cf0f709fa0230c588be9ee2fa7396a1ae39c39cbb494152808bb1eea28ba08515e7b85f9ae4fc83835d2127e2cccf05f82fd2115f4ac5797633ca912a19a35c8b39c27a548ab0bb33ccb0d740ca506982c50d095484c341c2c49989595e4055f107242434bf10731c5248692112141c5999e20228631c83aa6166a485da4217e17ea9a567b8a296553c930af19e146a49064ac4d9ee2c4bf0224e711e558b12ec1766b8bf21c2fceb196196498a485d949494cf2a426654a7e0bf0ab0bf2c4bb0549761dccf39c24a51854976294d705d99e32c930b130c2fceb434152136274b50a92650112639c3ac4ac15eb1906558a312b1567389592124cf718611e2fc558e71865d87389b33cc7057c20c8f0a796a514bb21c53c931012bcc718610130d070a7a022bc5d9ae15e23c3353d39c9fa06a38638af095854a8e28e9f97e2068396227a498a48850bf12514a9e88f1034dc12e438bf0852ac2fca551cd70b2a8e49451cb531c08922cd72bc494a493d49cbb0850bb35c9fa6616630c4fc5497e17ea786b8c351c524698594bf162294bb4dc26eb295e10a15e4a8ba93a0932a44ca8a638a48a4aca83a0214518415a3094765423c1846512d2156514a0a52ec7d10713d2b49914f22c2ca968549491329b8a296210a22ca540432c294214579522ccbb132928514529762344b8bf1462bc4c8b309d2544c4969212b412a3987d28a4949688712d28a494852a4d733cdb)
(k 7 14 0xdb0b5182759ee17e998cf0cf36d210cf16261a0e4c42d4619270c72a4af09d5244cce741cb29454ac9685ac52a0213729e23c224a50e74cc5789f2740c71aeaf96a53c4f8af1332a24289b8ab294bb4850313f0b74dc4e9031ae206588588bb89d28e2c4af41c53cbb0bb1261765889d39c55415e99a060af0935553341d210b28bb1ce143594c740d2d4344dd25)))
(k 8 13 0x1211324189323e4cc24c98a2a3e92509d4ccbb12123e6185590d41d2b061a3e41c8789b146a58838909512ed2b14e26c5190743487a8612528687893a1a4dc53c61a3e0c34549b8bb48430c92a5627e9999618622a6392d24a27a30292a924fc0c32152d2ba1565a565162654b8986a294907729292a1a1491464c89e96a54899867a4a30c4941f4a52ec1525d96a90a3622a15e29d210bb2d48d89985585a93e23ca7a4243c9391b3042425383e8b514e5d84c8a72bccd08a96a2642564b49912b2ac454b540427c4ac7d09b53cbb31c41c95846d2b2bc29d3f30d03))))))))))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 0 238 (0x200000000000000000100000000040014000000000000000000000000001, 0x10100010b0128010000000000000000000000000) :=
(br 92
(br 136
(br 78
(k 8 12 0x87a0643a068299e10e95a6240c9092b30c2062cc95986938414cf47c25e9e92121e81a869392b1a64854723e638878699262ec618cf46c51c1829ea064851715916328eba86386794f47c31d2b24e4cd650c313e34463aaa2564cc679ea85846c858bb13d40c2ec9f21c29c40cc303496a638771ac234908358da1f4b311f2364ad0507d28ce70288ca214349262aa3d8d64bc24c5d87b41412e52d1f20a4c85554b14b4ac4cd051554849f0e728ceb)
(br 103
(k 7 14 0x5d86a8fa2d4569a62b49a8b50ca9a8d520a2d432872090a06428d21e24d4828fabc8909021ea4d49793209a63490b4216a16a6a86d1329e846c578c711b0858f693882a665db3221a698cca0620678aca0b54cc2051b04f87d2d43286d15a2650b10d2142b50309f43d51)
(k 9 18 0x1ae2a28792718e26e15443443c639864288f8c70d721e285372a2484b512f3d5791791a62146385faca6886b8d14f412e7984b88734c4ac8798e1822fce708509f2d4d75ac12b39c9f1ae1ea87a661173cc7585781f5213045f8a339c2146a9ae15e1e6598c71a610a554a69352ca1029e9d643c6b86b8e71513ccbf0e74151f1552764cc28d3125609a9088f9212664ad510d510a6b87391f29e2fc6ba7a859260fa28c1889915a0fa5a85550d11f31c851a631c579322d42c8a10a32045689393725647c3cc9589215b45c818814cc8508192722e47c4ad0b08b35c2fcf32142504504390a114590ca234f108b132194c1594266818a3a4e22e31c214b508128c4ac8b59451c79a4227e2beb18639653c490a161d62ca698428665651f4b526a8f821599085485a102fc8b2d422c851212ba52cd304acd551c4094623e43cb18469ea99b1a0d508b16c558fa3d41a4b50f52b4c11340e742c46a422564ccbf25e43c21c27c758d325622cbf25e1aa908959552cd1f54418e0d647c9a9825449908325635cd5142206092484d318e1e67891a0aa568242228eb2041ac651353cc114ad2d53d29c19c3d46d0d717e1ea3686964c4297d1421e28784dc979330da6a8f526a1a45689090a2846945f4d50bf55447c42a4210a2fcf506aaaa97b1a2c622c8d873a3e8289a24e4cc49c51ab208b0923e82496a1a40928f855a6e4297e0d74dd0510b0b19ae3ac8f84088d39d0507d30451a561175bc4ad5d26697aca2062fc5544d4b347c30c4f8eb059a5e73a5625616640d2f35a438738bf10a5189bb06137354be8ad06b9aa4286d08523453c9bb0a3d52154445c354738d725e47c8d2ca4d4828ad01e966484b50a896a5089a88f1ae47c5088130a5946d4f4bb)))
(br 73
(br 139
(k 7 13 0x8fa661162b44e86710a95834d1f2569d8c486051f1814ac2b5334142cc469ea09d9474151f20a52d1f1661ec569163289591b266284b54f406555c99a7a07b1f4184992fc4f54b0309860f630c338992744fa0a9a89994730a5544597d050d7d4cc5d9ea2fa4153b27a9085f9354343d421d3531a4f52d)
(k 9 17 0x26a0bb4c49992d1e643430c698bb2f233ca3a6a8783dd4d13f12d3dc8789697e29a6b53129e1ce3dc638d708b2fc4f8274638bf5ac35c8943c4f4d109d53d054ac86a1616f2664fc6b8e712b41d050e740c41441d2b21a4ec11e678e703ea866a8d70d712b39d050d541d031071051aa39d2b3dd470bf2064acf30619ae1ae478c708f3dc57d070c120e23c544d515a9f85a9071ae4f822c689aa2a24f48d2fc2d26a94b53c4c44f8d70e7266a184ea7e13a9d87b8c71ce1125f8d70d753c4fa5682a169085150b04291abca56c693b2ea4b49e9aa1862f88b29e858459e64ed4d4840ca85aca28e27e15a9e8609aa43c35d2d42c870678c71ae39c7986b06aa06a89334f430d0f4d410b5148d151354b286a90ea58354429ae30c31c61a0e2a243c4594328e41cd31ce13e344f32fc43cf706185d92b10a3e861a8a206194992746881dc9d09d5146101323b9072747b0ce2b454831c9d1853503094e13e998c30c7265a10ba8baa162aea6a625545654528609d4cc1ed031322b469a6abc89d96317635c50c838674ad650458c32ec1032648b1762a4468604992746aa5611a1324e9ae30214e33c618af13a818a91a256a7a82a3e10b25a4ecd513b2349589693d51c28a858a2a762427a94716a2664f44cd0b355a107b92b21643c7996a1ce47c838cf0f74f44f52104d27a439aa21e2567b9eaa6851c859031e69e879a7e28e9593359410e8f89e9ce2568390f10f28c344458c71322b4bf4d441c33c3dcd10e730c5f95a18e23e678bf0bf39c47cf72ec20e53cc727e4cd0f0eb1ee0be7385fa862cc39ca115343d2b4151b))
(br 64
(br 123
(k 8 14 0x608aa2161ea4a5342a46083d2aa1a6909ea35422442d3110b29a2145a9174b47a8bea4ac68958f530a47cbeb5a16aa6892a162beaa9175f45549288a25ea6a42515a11840ca9084ac214bb1841850f13e10a6b8998892b5a109a8281763acc74946086b8eb17624a829171054ac615945d40d546d5d1554c4a29256845d457d256b442d651215f44ad2d54433c2cc5a8959523452f08f26e9d907079a36928928929662b668859a662be978194a914e2cd271854849592d42c21c34cab1e65651f0c6ace47c34c5d9e6136a3863a5611a59a2e1a60aa2a4bb25609b2a4ad06995a308d74153d)
(br 103
(k 8 14 0x8d88b42c6389d97627645c6388b9520612ca0dc8f13e5a82a4d7176458a2aa28182b50323651c8b8bb34c46c8190b089414418c31512d447cd343c23673846d350ad0674bd1f40c30d071031362cd052a246c4593f47c25c458854849790f14f49c22c414432fa928b5a5a8585d896a1e6990e0f613e5a8850c325c40c8b0c34cc4d8ab09913e31c4589742c43ca910f09b31c4ba3611a22c35c9713e2b40d4879365d88384390543c1128195a23e41c8790615a26cbb34c4f)
(k 9 17 0x8b9511164f89598e43c49431ceb15a3cc31c519ce4486183598e3084489706b31cd30550a90c149427cb51a643c6389090a3590535c2ac638558aa1862566093d1122ac4849e9ae1126986191e112638d61521ae44a0a1ce35c6184498e438758449a62a4638971851f06105a8c26985a90f1cc42842c879a626c22c871562cc1a64298e39c31ceb4144ba161168b861a1e41c48461a0626c30cab10d097a7a8f885a0e242b28b526a2853d45c5147a93543c1cc2d46110a439a612e30c21e7996a7384ac21c4ad0b45c87856a426989b1032ac73a0a1e618639d470d547c47d3d3ac4bc4496512f18626d3d1d61368298e2786989a90d40c4dceb1ce2aa3d4b28b28c14cd8d086a8e23e8b869a0a27e998c20d72145a8a906122c6393f1653050b085a3e182818eb54415211e5a88a0b42685488b194468698c74153d0612a21a6618f31ce11663a1e3583cc8f0c120e11e938c742c35c73a0a24a4144ad074bc41c7994714735d0d0d6a5e4ec968b392f4d41355912551c34d0543ca329c544aa88b886ab26a9ad29a2d4114328b50d54356510d13343c40d4f1ae14227c6ba2e9a8969514940d329c4ba2e0b335c1a65389745d0b13e08ba7a8198e1a62250f1d61122a427c538aa184e741422c448544b511a29a564450ca18d53c4d9171a14f4d50894144f48447c484f318e22e31c8d90523c22eaf88ba3e6b8509ce2a24f827d0314e30c26ce71e614e608819a61a66ba5e26e4cc8294d2ce5650f1ac49444885aca21643d5112f24e46c7391721e10a595054ac30c6b89a92120a2688d8ad39c544f306710523c6110504d3548947c12e738a70da0ca1ce3396a1ce5682b44520a0ee6a9ae0d72d48f4f48710b15107746c9387391b3cc7588292531c31d0b4bc30c639252363cc8f08f10d2669790535c26642cb32564f844892a362aa4955125a4150f28cbb)))
(br 37
(br 163
(k 9 18 0x4e8d24286b0851b43ea425640c623c13c972140ee4b8fa9785d8a71165184788b2fc1e64bc13ce713d45c45c8792f1ce5f873903414bb0e712110d2ca34d2f27a22cf31631ae31c69a2e53873835a2e22e8293a11b21e798d718e1e669887a5e136739ee24a22e39c23cc748417690ab209e1764d8aa98634d2f06994e18e594459592ecbf0971761766885d95235c639ee09b2fc818e715735c2b4d34150b2343dc458858449165f84b88b4148f8f72166988f87d3ac4e8a315e6882fcf720a9585390b1ee33cc709292d3dc20cc71842fc234369aa86808d495170d742cf70b2a4a978858859a6828638eb0d68690a18642c45c85a7a2164482bc82a7a4bd1f19e819322563cc23c3ccbf46c2ec538799163442ecc31a64151f0959128188d9071a625e41c8288311e8199e27a26e9084591b4ac98882a4a256839ee5584685d8fa28c2ec7b9161b428c24a3e85fa3e20c0fa47a42bc8720a18a73ac8587b9761ee42d2b4948faca20633c518a71ee0f71f4bb07d485510f71d63c435823cf723e5d8358eb116818879861031f45d9464e8858e70971165f93313333c3dd2b1ae1ae4844850540c216929171174b4869210bf414eb2249f10b11f2ec28c4dcc715e2ac22c859ae286959ee28667822d1f0d62ec2ed4f27e21e26a23c969764ac4d4a31066384191226a4bccf40c4f44ac9aa2e1ee45c9f90f23654d2513f42c43c9aa5a18227451a421ae3dc8390f4bcd30971ae2ac578bf08947c5f4928c1a6a11a9e89aa1e5d88b8579a643ca73cc87)
(br 181
(k 9 19 0x1170578a92fc459e639c2fceb0d706b45c45d330b347c7382f93d0e743c31d1f30c25e6b8c71863ac9f10325647c6990e4e89e8eb21e29621e999e61e68689590f41c39c838b31ae1825588b9d68f94e1ae0c734c25a439ae0d7414b3069a0a8784b8d713620cc327439ca309912e2a4828369aa12e4697e0eb2fc6b84398e30c9f0690f612e8b9a635c878bf0d31ae4f4c723413a4b87317e4c84593e1a643c870e728c3552d29c13a438a71462fc29c878d710e1ae43d052645352d1841a64b87994e2cc34c818b335c4f88798613e28c468bf39c23426c8509b21c5184f8d71ecc71ad0b0af10318e23e39c7b07b1ae979861ce5f84d8c60ee47c47c4bce70fc1668195e15e6b81f87988d9ce8f8d61a64bc59469a2e35c29c859ce5f817e3ba5e112275052a28791a21a26e23e39cbf46c819560d62165f90327c0a346cd70e72cc27a4bd1f40ca189e859a166987392529e26a5f8929210af4f51713543cf321cbb05d90a0f60f64d840c850f64b826cbb2243e88f916828990ad20c4f88586997646c2ec8da0643822c7308321c414d310740c40c6918627c46c9943c2068291b29a20a9a93b22e10e979ae1ce1862251f0bb1a68b84fa161521a625c7d43c34c25d031862ac85041a0625c45cd32646b0b50b530c50cbb04ca2e698b19525f99e10b4ac21639d2b15625e4ecbb1e627d2114d4b41a6958bb1e61664fa2e046a0a20a4c8f313ea2a1e0872144b55515125a6a96547c41448454a1610e58cbe879a9613e13e4bd5d27e13ea596329c35ccf13b25e5d8a588d555650ab10542c738be8bea164f84150b21c26c798d31a24691217e4b42291727633c35c691652ac21ce725e308b28a2a5e2cc79859b42a8a4a0f32245988b0909e62cc23e7994e55c42cd32342165d8f321c42c46ca935c1a628c871162342349796611a5491f4ac2ec6b99e16646c908958d72a4ab4f4f7)
(k 9 17 0x1864cc35c9593d0eb46c34d0f1ac27ca311721c1a6224d325c25cd716631c184bf2647383ac8927c27c4b88330c1f44c9251a25588791b16640c8747c1d69990f12f17e43c869e621e8383d89793213a30d050eb27c2b47595621d1f29c131077414c30c328c5f8fa22447c40c3ac774bc5f93e0c3414879160e746c2250d11f40cab06ba2e34c45ce7046d5b2c64f5173cc40c698f343c872ec2248290d0c307b2ed171a620a45ca588f90e4bd030d32068382663da0a52c97a1e6784d48ba063ac4ed071553dc2cc698b197e262678ab98685830c4349792127667a060a1a4a7b8e716640c2a45a87b93a25ccf09d20661a1616315673a660da0ca22e3690b2244348f933274eb27c30c1ed1721a07745d3b11f25e758d3099a6a19e8290d1ce23e9684388f20a4bc9688fa6e8b847d1708d4bd3d40c4ec13ea18d325a8b9ee2f255c8b8a2a4a24ab193126615f4c4305252664bd211374b50b2ec2ae24a9093d0992fc43a3e17e12521ce742c166929ee0af2647b93315d0bf4d44d4bb21ab2817e2bc99b164c8579669e85383593261a2e7983e89289f18633c33c4390a10e36af21554c48d13223e21692892a664bc8687385d99e9a84cd354b48912f15525e98935069a3e4c50513521c9d43d59)))
(br 154
(k 9 16 0x558d30991acaf17e31c738758bf27c31c8719434c4b8aa15634cd515a09934d050eb21e30c4ac9f13313e0f627cc328c0c34cca3a2e35c51d1b41455c9391b21c13245d3d13e13e0c313e459ae39c5786198e13e5981ec619ae69a0a2b230c5690715e23627c22c819861868b90f1066b8e721d1f27410f25e798eb1ce9982b5332568381cc2b4770bf1f4419321d64f47b11615a35c8706b17e4fa2e0d143c41d0d206a8830c43cc712f40c43cf32644588190f1ae3cc8712718620a8193e21a55a8e0819e643c5790e1560d63e88913e1ec40c874bc12b1f4c30f622c598ab4142664f84b8993cc4388b15634c6197e8f94e0630d622c0f64b8879168281ec7d28cc310d22e5f85481ce44a662d468a360a147c57a0612e2250d10522cab0449e622e758959462a22248797e13a8288b27c46c5649785489f2a25f9e641417e564f328e8788b98609d45cc70a70b51462a51b1e61e647c4bd2b2362251727a5443cca8a1e7388b88b9e66988292f12f2b28783b8828fa3529781ec9d4f45654f0d72b44148947d0321cbb13318614745d030ab03d88740d6313216340c8306a44ca5e58c56a0630c9d93e1164bc618ab1a62649da8e8f82ac1ec33a0620656a3e2cc5fa3628e40c40c569a620d070bb09945c4f5030972a425c4c95a10346c1f505274449ae2a640c40c8b26618e12e3d89d082a0650c8b30c54481a964ec21d1b04f8971ec2b435d05274bb43ccf)
(br 163
(br 28
(k 8 18 0x10a28428c9d08f18c9742c1ad0325e6985f8578c67588194612528ce7041a7a14e6890d3cc494ac8494a713a435652fa619321251d64b83595e31c27483146448bb04e9861864ecd3176678478478bb594be89d1a46341b4bb1332bc1845a87d08f1ae928328d522446ccf2a40cf494449768282f25490a1523e8928f520a44a4204197e8590520e33cd111f1a641c224e715e23e67a065583583297628c818d50d50d5206ac94d1212d49281765fa4a40c51aca3e89585da160bf18ceb20624a4ac6b8d528c28cc31dc2ac619030d513a9082fd0b28c8327c0a942c30c32a2e0c21a4b559456455cb195142c8d9a10bb2161e64acf723e46c46d075952525a1035f4328b50be9764284297d1550fa81b4210a79a4210b25a7b90721e3cd4d0bb15231c2a431d2128c2b4d10bb1a647c678d740c35cab41487)
(k 9 17 0x17e23e5386b90721615245d7d26634cafa162be8d8d62ba2ba6993f2c653861a3e09e236958d32c61944ad270d71ce99976928838468d61652341164b82fd0d256b28d6858b2a3e10e21ab288d0d14bc8184fa42538468aaa425d81b4428bb48487afaa8822eb288b9ee1369784a484594870a9414cf08d029d65434938bb20e2664fca723611b2a4f70a91e6328d359525094679215e41252ac6d02895618c25ccf1f42ac4b85f976156538f708b0c66785fa0a4284ac518a70d219436a422423e8548f314614e22c828959462ac6390a9290e055a4a43c2fd173dc22e9299e40c869323087a90510b20e40c8693e13e6a84848d33c0ae19415c8511a5d47aa425588188f9e64c845c9910b27d2d082a421034b479905194870bf15e10b27ce70f731c45cd30993cc22e698b2a36678d09592ca3cc871170ab09f2ed0b20e0c7156859ce1a6678558e73cd7d10b0cf2ec22c438d134c73a0a9291211a11f0bb23440c7a93e908d613e5183589f3dc28d051030aa93e8588d09f414414cf4c42149914312d42c4852b0d34143d445d0546c2ca414bb18633c414d340c87029c851ac51a1a4e8568b293a1ce24e1ee8d81ad0347d652642654d0631ce82840c9935418622e69835a064c86333c35c22436a064842244c9a21251b4a91425587b881892a16b28b493746c2be92a2e0b22065d88b86b19cf50a91a2236459033540bb45c698ee344638819521ae33c8f9168291a2560c335d170f734c31c8b8c30d516a6b8cf40c23e459170d740d070f70b524a14ea79ae30c5f86b98e858928d5169194f321d3d))
(k 8 13 0x30c31c2fc6194625a5aa161ee29c2d50b3ac42c0f6428993ac21cd309f3dd550e72061868b8859ee1313dc42d0320e2ca8b906b189d92f2663ac82ac69d9171ec30c9f10e8f8d308711f4842bd3325a49c9d86188f90e27c96a2e8184f9ee13a2ac34c871252627b829cab13e21d6309d4b450c3451f30d0b2ec47c418bf12525a438439a609d31c3698612d0f728d0b27640c6193e26642c69932878434d5077485030a74348508559422eb2a4a2061f4650f70bf10e4295224a2ec7b8da10d12499045d65494868d522445c818f14f4f3)))))))
(br 84
(br 128
(br 109
(k 8 12 0x13f25e26a4bc6893311615aa99334d48b08a21422c998baa289aa8e17e11e2eaaa1a24d499a5e96a1e41c2825544f457aca9b89789b92a554428f531c685450214c717e2bd6528a9585053728a99829c598f65fc184639262fc15e4ea7a1031ec9b99e0d731c878af1a22b4598bf21d3545c2c6a09310c7174184bf16711e0655b419a9bac608f2146ba9ea08675411969daca4b44b42fcf3276c28de89791a05d26442c33c991144bca9a6645da11172ce35d652faa2845ccb08d35c2bc8b9762662acbf04197e4c88593d22e438c73d51b)
(k 9 18 0xc72aa614a28a084790e5a84f52b2064bc59c989031964cc4bd2b276878f716509f97e4dd0b0bf09b33c6b85190e2352f14112f3dcab1371414fc6b9e619e4dd3b46c18eaa9752ca17e17e359554351f0264f5189234639754f4be95509eb4231d450cb26e35c21465a1a2c263aca8b89781949542c2aa5f8aa98e4c89890d2345049791f25a45c664879175548705aa36434a689fa8255846d0b05fa168f90f61425a25a8784ca3620e43c9d91613226e67a2ed097d5145d5ac15e4c8638990f32fc830eb27c39c5f89f28c28ccb19e2361961035945aa4e4ad410f54c416a8da5a41c2d51f04caca8695608da9a7a85f91a5f4c288189790e4288d9ee638cb0832c65f89b8678c749c40d2f5d41e68699a3d431c2ac654f56508d0c7215550851270a098e2fc2149914133d1b59446d7d21e5a89610e0c721cb511b09b21c1362647398e5a82064a98e5585599a0ab40ccf5d46585188b0eb21c264518cb1e621d551412ac9e97e21612d42c678e72d49390f23ec28baa3840ca325e2fc28c678d720e266146819963dc7382750710722ceb10e3cd2704f99625e81a1e18e32c4c8ab4ac0eb22cbf15b27613e2ad3359c54c2ac284c740c998f34bc10e174bb15626e1165597e1d6639ee8f84c8f30872ec1ac598bb40c09931d0333c2964f9968ba6a10b4ac28d0d0f70f731c4eccd13b52d1f10b1d641c4f4c728e3cc2546789dacaa0a362665049d899a7a1ee95843cc719633c33d4b0c74f53545c93))
(br 158
(br 133
(k 9 17 0x67ae22ecb32a64cc58c494b316305d2cd713dc1ee5da0a23e20c6b85d8c754c9989e08f32c738659424bc639462d259a0a10622c651ae54c7a8b512b18d35cb89aa2d2206a5aca31a12f60cd712f4ac67867ac6ae85fccf13735d3368449454c23d1726615d23ca2a4e22e39c2669297e4dc939665d87b8bb20c49d630cf1962062fc4dcb320a20ab197617641a3eac8a29630738659ae166638bb23417cd504c9631dc448832fc1dc4599e19639cb18c7056966678b39764dc39cb18c71768f8f625e25e638d710547c35c688c11aa2f82ccbb1ae6788d8c72fc8712c1373dd2b13718e5385f99e0909ee46846a36256236598bf21c5097623647c5088fa5625635ac62a61632d51b1530678e6d0a8a0b424aa284396a6384584b99e6a9ae2e86583d4c135c35ce70cb3545a88189791f35cc19532c628cc7097abe14e41937082a3e738979ee5d832cad0871365d82ec6ba6e2e235ce72cccf2056b047c9092e46ccb17605f22c509ce1664acf704acd517cd70b5a5635cc70bb15a35c8f24c2c641854cbf18231c6590726e3585f85387884ba365f8a2a0e10e9b8d65689b84397e20cbb0bb0f721c3d4bf1962e24b85d99e59821c598a717ec5a561052ec2cc8713f31ca113705da6e8d87aa5a48417e5d8a7aa6928a790720c20c4954b27e4b56323c0e62045d1252346f449c9592f116d084ab1219622a8a53410292aca08d32c978bf17611e4e9ea13219e408c72d4d736c24c28c5f8d61962fc64cdb0a331c7391e25624e18e8d8f728ca123e23e6b86b92504798e49d8f0928d563d21092b16af94f0478bf1655048318e1271ee479560c723ce746c49d3f0e71e20cb20d1b47d6318d0d50872fd2d23e2ae828d0a6ea985043392b31c6d88b98217631ca09ae18e5849b94e1ae31c4b8ab2d4156638d714e1ae4099629e4dce740d47)
(br 139
(k 9 17 0x1032cc738eb14e2fc39c679960f733c8d8cb1d64984185388f08f33d0317e2ce9986796621c5849336c23c819661668d8db33c29ceb1453346a8194cf32c236678eb1965786591b2fc16640c8117e08140ccb0813ac196b290524c46d350b0ae61336b56711b53c5f9b656ae22a64947a8468479b65689d1aac68538eb0cb18e18e53a062fc7b95308d95340ccf1031d68f84785088f62c32d1f24d4706da5e14257831cf70e72bc102979d615e6d9661665f82cce747c23e599969587385d13356423c5645d40c18c41a8e11620c46c8f36c14e4ccdb13733c31c67a061067b81cc50859936978cf39c3ac4b5331ee8f9022063ac5f84490226640cdb13323e53c194db102b88b88893545c4b50db4943426ab1a1255c482ab21062cc99a6a3d8ad9530eb0eb3dc7396612510259a561668d823d8b1372bc5991f40c8708b27647c509265d84e81749f94e13a9a88a2969286d9ea17622cb51320598bb2044588a17636c5996a2542ec46cb34d4cf011e5d8891744e9026a85d9330db14e659031a551c20c2750317654d890a7176274b30bb31e0772ec458610d627e539661b64eae228e4954123418e4e8a991b1b62d63997629c14f46c8197647c5390623647cb321c0baa289d1ea59452d3524cd7)
(k 9 17 0x6393317614f15e33d3b26e1cea98498baa8ea085592f05da5e35c5689aaa6534cf0ab1ae15654ccf196a385d8688ab33c5389311626e5985599682a3e81839cd50a747c47d273ac4ac4ccb33dc36c0b34acf731c8f95349449449c6ba76a590528e6d9531273ac5050326e2a649d35067a4a998938d74bc28e2666aa825352104e93335c49a5610552c24ceb0cb20a998a395654c2ac415331d69584994740d1f41c26641c32c6392618e81824d473ac6ba3e0e726a6b8931d61ae2667399608f504c70671066886595e25e5993a0af08f132638d12745f9b612621c2824dca397e15e2d52f12516a639b625e8f81a4a08b290e17e9a9b61569782d4db1aa409ae23e1845a84389b4bc4ccbf05f857aceb58b5a3e68c47d8722c2fd5d0b5504e72ec21c21cc714f25626a5991f24c5044dd2f35c24d3b17e1374d458cbf022cd75044a9ae1ac415672fc35d3b10eb582bcd712d59c50a8e24a2562ed0526a8f86b8a9a824148f0b9aa62cc9985ccd74ed2f2ac59c9b8bf0ab1768f8a088323ce718913b59453d5313b534a38598d141451c2bc9114f2ec9589a8b511e6ba821ea2e2598409ae4ad2f36cf710710347c5f8358db0b523c49c5043289511a414979ee5991f0b50b358c65a061415e48fa0e4885e4bf0bf23c5789308f28c4d8cb03d9b654c9a92f1353dcb31031668f95a16347c49823e73916bc8a989323c32c2ad1f40c494979031374d49d8812cc53c1a4a797e11e9b9b65d864ca0851a8e0ee23d3b0874d4b511a1666a84d8598952d4469411142046a8478b30ee1469d96a1aa4a93214128e6a88d0bf05d1dc5996a0ba0bab58db0e751c1446da824a9161664d423541494d733d1b)))
(br 78
(k 9 15 0x3dd3507b4144a99e11e4192b1aa1661ee21c2ad2139c3dc9f21e03ba6a758b328e1ce8594e26a26e4ad0f22e26a839b61ea4849a88f824d2d2828590e1264a84f8b33dc2549a9b66b982043c9346c1dc4489b4cc68a36414ab10f1ae45c539b61051ec3b966678eb2bc49c878b2a3e055893354852aa22e51cf54842b433c39c6b9354ccab0cf08b35c879264a86b95505f35424c5592a33c8789f42c29c478af05595e99851c670932b51f10b1331268f881a2e4f84f91f04ba1623e839032b4cf08fa6a4c48d857a5687a0a1ae0974cd0f13327c4784788593e5388d92713543c539172bc4b49890513143c42d210d741c35d1733cdb32c27c4189a91715909321d2116621e1a24283ad2f4d46b0339a245c950a722e43c83a0a8f8878ab16667822e4bca723643c95a8e6d8a0821482a824f81b6a08ce0db5049f1412652b0991b6484d721e13e4843552d25643d1714709f25643d3124268a160c613e13e9590f36c4ac45d0f13e0c26b9260af1b64d51b13543c8f90621619e8d91f2ac50c45c833ac46c2644d46710624d2b13535cb33dcc710b11f63433c85b0a35c8b8e70c71ce45cf511711735439c8d10227d55055855a06358cf1ce978355371373d451442cd514705b215031ea96881a820eb47c5051b4d435497887a6a9590e25e2364cce71332068b89782fad64cc23d1742c0e729ccb0a742c4585398e8f87388194e2568ba1e25611e8b90b3ac11747c8b25e23e9994109aa8228a99a6e67a0a22e1174152b1214ec2569aa1e26225a7a9051052be2ad2142c2d633c8b0f5184bc88b8fa1aa3d49a92f1371ecd10f52ca35498a9e20a26a3288511a354968989265954146cf71650c74d4344af1ea2aa3d521067a6a10e7aa2e08f46c95895a2e828969350854ac82a1e141262478a71ae4ac43c8308f3d50b36cbb)
(br 68
(br 93
(k 9 17 0x1ec36c1f51b0e40857d0ab0da0f610a6a0f31b63d87ba5e23e4ac9795611f21c46c7b1ee858ba1ee1b49f0a28ba0ba9288d8d711b1f41746b91655840c8599e25831c7b2fc958a711e33d2536c24a7b9210672fc6d93e25647c932144bc658174f345c6390f10f33c31c5591b3dc2848d8af36c8d10221614ea294d0bf5944bce705150425ea2a5a07b8fa4f8810d636c30445c408ce1752f0bf0bf33c4086b11f2367b8db1ed35097aca46825e679210392fc0e4db1ec0b62193e025a3e46cf31ee36c29c6d8832bc1472fd0b1e66591a0db16c814946511b13339c8188d88d99e36c4fa4a22e47c2c68f93b46d53099a362fc2fcf711e5588d93324a40899899a06a28a98558ba1ce4987b9b62052b0af17e47c27ccb0db58c15eb191f39c43c8f8e72161ceb199e04fa0639ccb10b36c6704ac90a82284878fa29c9791f12f344f74dd050e714e14e97859d2d3441749aa2e14e05f1752d236438969173dc5048fa0a22cd512d2b21272369a90b3dc3dc55a4a1ee4687988d0f727c6b10f10f13e2ad3524a0f70e50b11a5189282bc8d46cdb0f317d1ae8b8e7484f5)
(k 9 18 0x13e788e70ca23c3c48d08d20663875a1a3544845951725649836c6508198e7a848465304829021ce12626a24c6732c6692d1561ce14e3550309332c758ab1b62fcc10cb1828d8468298a71ae344932bd3308d9ce0d620c9f0f62585d09521c2ac63902182498639aa758638968eb45c82a0613540c5f8d535c11a2ac27c43a4a13e8797e2bc6b88d90f34421cd53cc26a738938f61ce494ab033a0a4b4415350bf2149293e1ce414415031e622e565250815148d1aa65a3e0bf0ab39c97aca0ca1e6558db04f8ca8f89f06d2fc8d0418ca6d85594665a4a13e32c6d90a21a2ac1746d97e4a85f845956304d7099a9a15630479a4a7a8494494ab2fc969a21826a89688b94125a6b87a95528a2149f1214ac3d50f0c10ce0ce4685d2aa4ac1950f25a21e8da4a63821e5f85f9b62ad1b27e0a297e494cb19c6a88d9a222d0542c25429c559d60558ca9a97e182aa81744697e928579b62147a85f9ae0811dc484a08468558ee928fa26a0813d52518425a8594e26a54d1731c20e6092d22e6a824a5192b1d6638db0c74d4d1023465494cd08f92b2ac688d50234db334a98ab2bd053dc24a2049aa1e27c58c8d97e0f64589304f90a24cdb1ae08b1b642c42cd72fcab11b25a8186d88112656881846c8f92a2068292609140cab12521e46cdb2bc22c28d1b1022ac28a484999271aabca0e20650caf1594b42365688795e9b89b93535c1ec1ec7310240c51cab0ab24d1f32ccf))
(br 178
(br 134
(k 7 15 0x42c09b46ccf14e3041365d8cf35c40c214469765788198e9785d91b0e742c1b43cc858cf49422c8551c33c758e70c24086b8cf1969a84085d91a4bca728c29c39d6324e0ce4f92f156858ca0f31ce3289f2ec21e3299e2c62c6a390b13724a216a392f0ab4cc45c2654729c12c8599e32ad619e13335d0b1d63cc33d2f21424a21425e4294e1c87590b2ec67ab21323ac194bb06533d352fc23ea59261d62066788f93324ccd)
(k 9 18 0x3549b89b81f45fb3a23cbc9ee8d87b9262366785d92b12b276638cf12685814e2ed0b116958cf05f8bb4cc22c5da1627e67a2e17e2665d8c713333c4c899a561ce49a3614e09332c45cc739c24d0309f92667868ab22fd1f5142fca98eb0bb31c65849cbf23e5585d87b91746c2fd0b11723e4ac52d0b31c4ec828bb2ac22e7590f0871ee7984bc8791f31ca9a16ac8758b1a163ccb094e258829171333dc31c8da16678136678bb45c9782c6638cf3dc65a0a1761364aca198e2565585d4c70f72ecd71d612721e519961d635cc142c810eb0504c758c28c58cc721e8d845881196608b193329c75a1619629c8d8ab3cc42c29cf31d68f85f831d5d2662ac35cc142c2fc6ba3623687842cc13ac2348d9e65d88b8bb33c2fc2ec8f16331c87855827d6f1565f8811432ba63a1612e31c5d8959562b62c66b92b61c2c6a08a199e5f90f0bf57d1b3dd471170d758d4129e51c58d172a62761ae8b93f50ccf25e3ac45cf302b51b33d0526619e1ae9991b2c64ad0f11711e43c21e35a362362c623d4f21e4184196115643c9b0a790f2968d93b35cf7093a8e3dc978f32665384d86b2a62ec538a999e58431d1b19d2862342b8c710a0fa236358ca5f8129821022866399625e58ca191e859b69286694f15a04ca6e6785da3e16347c1dc51a6e1061464c8cf1165f8a09ae7b84c925266132579ea13347c9346c46d2f05d85f9633dc8f94546c53a5619a1252fc6585fa5624a17e5aa3e1bd5044948b0872d4bb46d2713712717e24d470eb2068f91b0a70a747c578cf4cc4dc6d84f92f23e4386789f2fcbb11b17e2fe638d519e7ba2e0bb4cc4c91f0d711f3cc8712b36c2ec46d1f196678a58cd1b64ac930419b635c678609462365f88111b31c46c9d85684390224d2b2ecf743d35))
(br 188
(br 28
(k 9 15 0x9f11e25cdb14624a558b31d61566b8438b19ae27cc704f8495632ac671214fc8d99624235c46c738af1ae9990f0cb18e2d51f24c3cc49c979254fc51c43492a1609f2fc82a3e1b64cc85a5e3387392f08751caf29c49428e23e5fa4a24ab3885a1a24a908738db4142844856740d6321e20a2fa9089aa1e14e8695e17e0bf39c28c5f9ae17e6d9563542d449d25125504a794521c43ca391f24d1b2ec40c23e4fd0320e49415ab18479762446ba1621849a1e0438be8f8b3a0a14740c85a1a17d20a8594749423e6390b1e24350f19c43c43c33429d0547c29d2140c43cdb2bc5f410ea382f8ca24a4795a28eb1817c7d1414941964a8ee2fa429ae11e21c11e6da4a1ce499761b628c3d99a24a24a6692215e2ec4b8a319619649a1e8d99e2424142ad2717615654c6a937097a0a909d63cc4c48285585594b31c2ac6397e9285d9aa4dd0b23e12512f31ca9a164cc9b85da6a24a6da1e21e2422829293117d49cab07b24a20a4954136c2acd50bea824c85f54121c42ca092124c0ad5d5312962de7a854c7b10e21ecc85fa823544dc9299eb186887397e35c67a4e41d3546cf7)
(br 48
(k 9 18 0x4990b1e61b61ec32c9988f94740ccf11f055aeaa38db2fa43d0b10524c671252ec1ce868f320a41c41d2508d14536c558870ba07749443ad624d0b083a4a24a4cd0f06da166789390551c43ca38a3ace21c49a3e33ac6087a8e5d89289285f8db49cbb42c0ab4950b1274342ed2133c26aa98a98cf216a28a9a8e1e642cb585fa6a86a3e4583d49388736cbf1d641c5a8e742c6b8cd051cd721e27e36cbf42ccb0558871261ed0b31c2fc39c5992699863846a1e17e2fa438175472acd705d10521ca39ce1ce31c6ba6a11e24a5f8d708d3d4db08f21e499762e22442fc494495051748389115a25e12cd75ac2446b8990f621c83851a1e9a8a090524c1a4a0885a4a21e32d0529a40c5152f26a266499b603b09331c770771941dc8f0d71365584a9052344d4505251f443a8e67a3625e1163d446d074d48590f0ab4941229aa3e29a3d48f88d8ab12623683845a3e2643345fa4e9a82e88d4841268d92123e8285a1560f31ce4689626439c7b07b045a3e41cab4d4264db10521e4d4909263287a885a4250442c7aa4a2428382ed214149a867a4e0f54950f5f4f7)
(k 9 17 0x1630a722c40ccf08b0d533c8703e90e19e488cd46c43c21d1b3dc2cc5389f0c71ae2fc2fc2fcf718231c8d1aa8586b8bf2ac3ac798a705fa4a3550b21c2fc7997e7990b3dc42caca1e468858ab28a978518bf39c1164848d1a422d351213543ac494f723e43c8193e11b4dc9291f21e1454949ba164397609110a5588fa0643c514bea1613547c42d2521c4846933c4b0f31660a717e494879e65d85985999e3042fc4948f14529c2fcd72ec344c742c0ee6a9ce24246c4d50706aa6a5151f0539e619e2fc55cc742c42d0749487085819d1b51c2fc913dc1ae8d9351221ae85848a066782628d9253dcf313726616a17e9a9851a24944bd4546c1163b8299ae24a5f8d142c23c68a065d9562e88d9210a09763cc97a4a0bb4850320e0bb48487a660c72342365f85f91e25e49c8797629c63a4a08d8c74948d48450c4954124e4fc9b90e8582cc539074944949f08d0f546c9ba4224a4d47a95623654d0f12121643c873dc11b50443c5f883a3685a4a24ac294d042a16a293533cdb15329a4d46790721a26aa084fd0b10b19a9986b9e65052107999a1d63ccf721a2aa9090b47c93)))
(k 9 15 0x21e1768f88b88685da2e1b63cd0f2fc3d443d4532d2d10308fae2a288596a11f4b44d50d19c21d0533c2ec3d52710733c5ad1f0cf4cc35c4350b05d9ae8fa2e10b2ec2ed4710b33c3351f2665f8858bf17645c9386b90b47c47c8ba1a33843d0b10322e43ca717614b4d4cf4b5630514d747c45d5309543433c0cab597e8588595321aa391609696a35c658194bf18e415450db17e31cf542c0faae8a396a26a8b84c4b51ea8584d4bf1b64bd332ec2fc5a882ad68f8998999ce2ba5b45753126a4b4be96a25a23e9d93561426222899a6aa283e88f2862668fa0a67a360bf5545545f45550b12634a87a621534853712147cb522e10f2426388b9767a8aa85f9ea33d2d16b12b5742fd3322e1568f89341426e8789992f46c46c6395347c8ba6a7b83c42ed550f745c45976081304a711f344679aa9089790f24e47cb512112745c39d0b25e10724c87893a169983052121622e6a94e2764c4879ee7a85a92f1331ea85849881079a9e47a1e08716a1027a8cf1151712f0cf42c11659cbb19e8b9aa96820e909aa33c5aa820cf0f31025d9173550d08b99a0859ae5d87988d2fc234f71d61e61ee42c8710b1d62167b9562045d19ea382042050b2661027b84099e2ac5d087887976a383055342c7b91a6d8878d708f1567b86094e1b610f1826da163ac798408ab3dcbb13b24e1567b86da0e2168793333d7d4942ec5588585a833d7d494ab5d41950d05d05da4a5585f8650cf1211b65da4aa98f522c484a09251b643c31250525242a3823c6d8ca16a40836c8149428292a8ea988f8505252fc67956435630b510f1560db45c87902b785f8bb02ea4a67aa64352d1858d)))))))
(br 52
(br 96
(br 158
(k 9 17 0x13f25e2bd2b24e25c63863a6e3dc40c6394e1b629c17cc742c28e6399610b36cbf11b065a362fc9985fa5e16a859b615e2fd1110b4942bc5f8a711610e274b51aa9085388310b164c75e420e8b88b88b9027585d9ee17614e41cc31968184198e032a5e1329baca20e3dd2512f0ad42c83a8a6d91e21629c58cf716340c3dc58d0b20c48430c4e8f736c40c4085f88936c36cf745cad12124a1968b84e96946c45ca708194e31c31cab0a72fc58c31d031865aa16a38458a714526e32c4d8db0db2fc36c6191e4d5172ed670e70bb19624a8585a9869084e88b3ac7b816a40a4279812e618652044e9373aca70c32d41e64cca711e0ee4e9762565f87995e05d29ccb0f322d171171175a5350af1070ab1aa5798613526e798b529c4dc62cab1aa7588b88b0ea65a06186156a383a88329c17e20c752d41324ec45ad645c61a5663a3e08f08d30c750bb26c2fc8b0d52440ea5692615a4b899081849a663a84c9aa13235449a2e1211d48b24a57821c3b82f916087354812ec6d93a12d12b35413a6aa425849ba1612624e2ecc31e64cd170788f524c888810aa10e9a85d40ca7011640a0626c0ba408409aa7994e2163a84d93a09d26c4198604ba5e4e9b611b36cf72d4d7)
(br 78
(k 8 13 0x1110a70bb39c4b18e0ee3a8ad0c335c2d493093a2261ad68893342c4ec88a3e10b24d4110f20e9a85391f40c9f1ae858e72d44cd5504fa667aa420a731c6b8eb1030eb27c47cc730c30c4f8699ae99a5e0c328a97840d2127cbb1ac2428593512124c3542aca99674d4908909268f88b93713742c4d50f1214ac4850712149c18e9684b5034bc29a819554844849724e8fa8e1ce19630d1f1273ac63885a0625e24ea187d0cb47c31d4b4ad1121c2d45d85da2e27c6381d5751212ecb293535c13525d0f10f2164f9174cc839b613527c34d1711b22e23c4cd0f36c29c34cf50a73545a87a8d525c45d554844d46d84ad0f13e23d172ecf7)
(k 9 16 0x5a82ac9a8fa334930458d64948d04686b4944983ccab1f4f7063825d351949929c13e12d251aa0ca6d9452ec242174a722c1cc9b15a1764f8f72045e4930ab1265a81029284f90f1ae6d97607d36cf703291642c86af2514179484bb3542f26a9264682fd111b61ee2ec3291a04533481594165222539252161567b8ca3d45a92226831c34cbf1b65a88f047a3e56849423d7536c3684b86b91609336cbf12131c4896a09720c9904983993736cad2224449b92d093505751ea28e9297e13222c928f11112d456aca4fa162424cc5f8db2bc24a1068b95e12e5a8478d088f4dc9f0db24c2bcc73dc1dc11e30d0313712523cdb08f1cc4995a2360451dd171864b8959220652349f10b23e4587d2ec4dc264489031e224c7708f137194b089b8e63c44993e26a1d65f861a5e1215e50b04b3dcc7031cbf10b3544d4870f3484b522ca71d446c8b89a845a8e096116658eb2bc1ec5d10218e22c4f9268f845d1f2b447c23ea38f32643cc7d1b617e4595611604956527c8b2fc39c7d0db1564c86d8812b50b02593224a236579b6236638928af4842fc57a2e1f4f710312548423c1dc9308f27c2e8d509f205170f72166d88192126a36c7d08593e4845785f95622e6d9165d89a8d52160f745c4bd0d0650bb19a9a93e2580e64084f97e25a5a1ea12d211632ce40c4b93325a16445c6a8fa1023d5210d5434770558ee27c1548110b1ee3ac2ac5d902bfa4a1aa27c5590d05540c638a38f322c176978be8f3176908872052729c89)))
(br 90
(br 158
(k 9 18 0x5d9ee176538e720e2bc29cd51810ce20cc71071ce26cc301d53720e40c6388383d97e908ca274604a112f35579041c194bf36c9aa36354538c724a1861e285857a3650848a2e02fda51d58935a908b218e13729c5da2e1768d87984da367b87984bd1140c2fc10e5f97617e67a361761763ccbf07b24c6786394e18e4e8678bf1762753745c6b0618c71ac2fd3f19e14e2fd5b13753c2fd2b42c0813028ba6e354638f112b0458d63c4bf18e0932fccf04897e41a362ea14e2fd890a7254a6a422cb1621640c408b299e30c4458d135222b1856ae22060eb354618bf45c42c4dd172220d68d8a136c91081a2e1862b5210c726e8da8e20642c22e53a5e25e8d8cf041a1612226d1b2fcbb59c0d636c9d040ce7276a38db484928f30c71032ec4d85da664ac19e52d7317620c2ed3336c19e458c715f2ecc31e68b86785d867a068b8f34444ccf70770d630c9733c33cab135254508618594db33c9d106036c48ae63b99e3dc4a8832bc1164e93615e25e3098e1ce2ac2066792e12e568a110626cbb0db12e12e244bb1ee5fa360a112428e459aa1cc9b8951560992fcc704918e6d84a81d4db33c9d0508924846aa2209e19e6a95f25e40a166b8b894d2ca1ae2744183d8ea2b52126a13a28e5d8931562bc5384092f33d030811ee3421dc52ca73542046aa061763cd3703b9764e8a58f717e55c8b45c29a5585f94d54c8d8d2b5a3c42be61a6a17e9b92a0ce2366b85098609d30c19c931162ac5f8b194e958498a720c2745082e92620c5f8b194e4b4bb31d1f)
(br 78
(k 8 15 0x2ecc72568588fa2e9684ad892fa5d53142c6b51720e6d8968d31763dc638ba9a135a8b8d620649c408931b66b451d4d21c45c6643098e0c318e35a062ea4b4db4bc18e49c670675345692a1ae4ac35d1b0f545c83a8226649c8185da1e2661864a8db41c0d3185170ad22e5d9070bb49cf705d856aa625cf70c32060c21ccd325430c638d317554d2f09549d1f4d426c29c7d10b28433c63a3e22e40c4f88598e3584b8af18e33c33c568bb29c31c5da562664d9b611f30c2b4db0cf1ec6392a8887b90b23e20e35c9f0d733c42c8f8f705590225c6d9ae1ae2fa678f71b6ab8678ea19e36c7b90e5688586d9ae18e4f86b99e2661ae858f723e568a626e2228f8204cf23e569761ee0ea3e86994e1ee5d83e89b0e61ecd735521)
(br 178
(k 8 13 0x2ac0c333c5d851c8b42d1b0c33c443a2e0c23c44b89b0cf29c398ab36c33c3c50f1ee47c8593e01f49736ccf0db2ec2ecc320447c47d0f081a3e15e9386d8af2c69994e46c4cc45d6324e26e49c2fd6346cbb0db12b43c1272ecb18af36d1b09f47c46c54d4b31c46c6a8c728647d173dd350a5867a363ccd71b633c40cbb4cc36d0b4dc29d3f26a17e21653933033a6e5d88d99e17629d4349c52c45c6391b3d429d2710353c5da5e1760ab29cdb25e27e1a697a1652d2b0a73acc71ae21e6986393e5f94f256858f314b45c56859c97a1645c7714b1a64bcba8cd2043345f863a4e4ac8b47d11)
(k 9 15 0x36d994c44c5552fa23e14747c9baaa9682fcb98d54dca186a96d35c0bb51d371eeaa8998f719e838a389347d21063a6e1ee839170a9b028f9334d446c36d214949790f2048589b03b90e5d89790f36c5f8908db12e2eccf1110d31ee9a92507b92625c34c9b48420419e3993296aa61072046d897a6a31647d032ac19e1860ee678fa4b82297e12205a4095a17e0ec35c7b8ee47c319320be33c1dcbf20e49843c7726d1b03e8812ec2768f92622246c9099e29a21ebea160fa254f711b2aa3a88b8c3a3e22e7ba6a638c2085955444444d51ee958a391147ca085f45f4db3c5310730f71e221c4fa8e9282b48105d1026d82088a1226189b23e4c88d9261cc0fa4b90229c124bf107206558ee0cf2fa8586ba0643c951842ac6a86d9421aa1113c46a88d9ee509161d41749113e26b1a0ab11126e6d899a0635423e4a98e504390bf17612e7b87b85d89a1ee8d90711f24c91047d37244938d518e53a6a09354c7b9256041aa1aa4291112a0f52557d0e521036d372445d51f24a4c42fc35c951aa2b52133c1944c4888e623e26639a6a122262244929b68d8d50be9114c4a093530249cc70db03d98e8594726e12e1b66784b98e1b645a36081b42a397d35441c17e34d412fa8591f24c47cbea22908ea093afa6d8bea6247c9288188f95646d3503e8974d44c91131c1d4be81f47510a63a4226e19e126989350cf15a90afa47c9518579))))
(br 86
(br 97
(k 9 19 0x1010329025391f23624c23e75847c870d71d64f88f0d711e8d89099e39867a1e05b0eb1cc951b612a478c20b610b27c5390f19e4388f04710e33c4789f19d270a745c671ce25e838cf0cf11e888ab8ab99e9089f8cf11129c838e607e29c156ab8e68f84f8a70870d65588f49c1b63390543c27c27d1f11f13e43883a5e24e87841c6b39c6b84399e2da064e853899899a2e1ae8784a99e28e8393a10720643c504732742751b10508233a160ea59482a3e4288f8538479262a90f17904287329d650ea13d40c8799e9f8809070731262fccf10347d1b33412a47c5d50123c6789590522e22e39849d2b43c45c93a0e21e8f86d90a4e88f849a661b6808cf0e723e81a365785144e8ab29c83883895a2e49841493117102c78a991b15612a27c8193a9a824c9f4451f11f10329d5b09d0db12a428584a740c23c4999aa384083092a1ae3b9070d721e41c8f10f36c4f82148f2fd0b11712124a838838b2a3e56d0333c47c5f91708b92aa588b8a294e6d895a0e28266a0269842d250979211dc204205672424385791b33423d0545c21c274a7126256558328ab47c29c429020da2ca4091e21e4d84f49d11e20446d2135d030b38af45c8d92b04eabe6b857a4e12d23c8094724e2bd0f36cbb)
(br 101
(k 8 15 0xcf2162ec09d09d484cf17e24c24c5f8829564aa822046106784ea1e2fc274af36c2166d90509715e8886b89715e9092a1269a86d8cf156818334532422bc4e93e9988593d16509f4d5271271020d636c9d4442040cf4150f2744d42554749d3104f13e28a9589b93540d1f07349427c859374841a68388890526a81882a165594e1a604695e34ca703a8e6678908752ec33c409129b89f84096534d4512109514313ea086e0875a46da6e49ca59331ac5a53d1052aa9088a26a4144152135c508b88a388a8f826e90a0612a36d331a61493a10e15e6783b97612a2024388a1364089346c12633d1b0cf27446c1a6538cf2748113d23634cd709547c10234ca711a0e625c3b8bb33d3718517)
(k 9 16 0x12104993a23e8da0609512e34ca1a2e4d812a9e90535c45c46c3a89526445c8524e9b845cd749440ca736c3dc7381d68189f2565594e05588646d031ee6784795e15e7980e687a6a14e8892509548425c1949314e8b810a53a3e14e959332424941cd1727c23c679026984ac92857a3645cf710f12b45d0111b18b45ccf09f50c4ac830679322369292121e26e2363dccf45c8f0cf07525c8092541c48444440d174dc95925117514484ab0359569394e6d99a1e61a6358930933343cc4989d21c1067b8698e708f33c214d70d31e620c4788a8b820d171ce95826d1706b35d33069a421a68294e4086b8ee35c6789d0d721c51c334cf23c9a89345c5385395614e1054f44516527a329020d727496a668189091b14306ba862bc57cf746d251254ac20a40cd74dc0974947a9355054f12d43c0ee578cf10f12e2acd74cc46ca1896879a4a274494968c225e80846d4f20a9e91e0c233c578d7050503184a183311b2c67991e9b8578872669580d64ba6e10b4dc4193b23c20d4f25611e6b881115171171172bc1952f0920814bd4504cc938f65788127422e819312164b445d111214bc45d2523c494ab29cdb2ec2448d92b1351cc254254930951260e6514bb145202698ca1264448f05d84b88f3cc418ee12e49a368b8b383099a5580cf11a4451b26e24d171563ba4219a10114e399a61a611e6692614e75832a161d65593e07534c45caf11728a494498752ec29c850610d315e8b9251cc10621c498a619e2861cc1d97624d17065264176a28c208a0d62bc990e62144c46b91a24a3613224a4848890134c878184d342c57917092a8210624d1706124a79892a1e0834948ba165d91e1251221412ec8546cab36cbf)))
(br 102
(k 9 16 0x39c186478658fa6983e9160a67b82d2bca6a1ee5e4b1a4a414a110a08b91e32c23c8527c8d92221a4948281d51123425c7d0752144443a869a1a2342348540451c429120a632d350931a63ac4d4f711233c952fc1d43cc8919e4c845825d4741c24d0f09a93e1a68b97613e34cf70889a639d030e75145d8a3a1a4948292127c9d91712675823d1736c2564d4909a608520e69a1a1a678823e3992510a8688d1e22a8245651651d42453d0951b64286d92e9f98625e25e9f89fa6e4d43ac9aa4e4ac45d6308d2ec42836d0709f3ac8b1353dc5f45548d20a9098e538538508458cf5942693e20608527ca704594e83a8e1322ca42a5610329c22cbf08b3ac8d9221d624431d2b24c7988286385fa568d9ee1652342350506da369288f9372041844aca11f41848508513d194912ec09f12f10a5388b5949117525446c46c8fa1aa2a025582251f0d311f29c75079a3e9e84493d33c4f44908d8852248289b88f8bf0ee29d3511f554828eac08b289e89e9761b6928929ee4782c9255e426e4792555423c11247a4aa18b29554041d422e44a4a0f3196b5a7a1e6888bc93d24d1f23455414e1ce1548911a2369eb0209f0942ecdb3c52520a404a10809b643c8f88f9261b6868658994d410149c8faea342aa8868a74d56909794e45cf11012f24f5110a719e24d21254af)
(br 106
(k 9 15 0x9709134c1026989530c1028b921075254eb0d333c0c32449532c45c204eb11741c2552127430c95851c41a761869588094750d17135202698f734c7ba563dc670551d44a84a8f725e6b84aa0228e5ac9d0c30f724c699328588584993b0d345c7507530c24d2b1067598e5386989d09d09735c3b98633c0cf274c340c35c8b097aba33c22c4a84aa0220ca706994e4e8808831ae13a8390b09533cc304e89624c51d05264c708f8f70459268d84ca166397e5581d46d0478d745c9d0cf22c2f24049522e4284046d13a46832c6792a24c9103cccb1a633c4992a5384e8258931d4275010f313a4288d09e87519e4a853a1a489860f304a94e4e901266658638752062542544393a6183cd3d22c7b94217e18e34c4f4c351c29c5f8f74d450c4d51f27a498245014344f48199e4c95e1ae1024388f04d90e0d345c770871f447a421360ee23d1718625e11e909051f50311711e2423e9ee08723e3e88294e1862425387d45c45cf731c4ac4ac8b9ee0fa4385384d99e45c4787b88f53d2122cbb)
(br 95
(k 0 0 0x0)
(br 76
(k 7 12 0x14e7b8399b61b4828951861241051f46d9561b6448699034348b90727a42cdb1ee53849845c9694e6d91e06b41c414d70c72224f40e64f888a0a8184449f21ca708381f8af08e23d170914448694e6d9860af20e1dc478d736c438c333c9d)
(br 80
(k 9 15 0x9113f274a724a0db12a0f344440d3d21ca71550a71d50107b11a22e4f8a74cc36d252bc12608f24c3a89f1cc25e2a8bca0a1d67b89e8ab2543dc4ac952ca4bc82a16338408ab274a711b2ba12a10b154bc8ba414a70bc94e9a9161ee1d42749507529c9a853a0a116bc95e0921747d31c1cc20a33812a439051b66595e13d2bc7b0488db4f48f27412f10e4f4b28ea4d423c952bd011260c63d92e1cc255030ce2042544bd0d26a24e4e83a9791072759904ea0643d8115413a1cc530ce698db11e3a89528a0953acab0e613d11e819051b619c9d0671dc9106053d42c3a93520a2991f04f1dc958aa10b4045d31c10d245470aa4f49290b3c42744929cc305d1811b458cf109a94524a9786183b88b91626a81a7a28a4d44f57931c5d13d09f4d4929ee11729e4ac9392f21e2e82989e8ba9282eaaa0a708330c5d4d4db1541f44942244088d19c1f4ae92511a24b322669e899830c30c8f46c39d3313742d3d08f5e48784589e8c31264d49d0fa206bca3e27a4ad2560430c2e87b2450515507b13a0914f49891e6d87b89b93d36d3508f49440c274c308f36d050db0a71b623c7b9054dc13c6d9e24f8478670db29c36c829861f4c71d4bb)
(br 93
(k 9 15 0xaa98e19e8190a1dc33cf507aa4210323c40c85047a0646d2f51c2064292144427d350452046b0408d623d3d090a2e11e858554f52aa8ba063ba3e6388b13e85a8e18645c9391b4d48788190f0f526a9689aa3e49c45c8fa42b3832d3d24222e4290227a3d49aa2211e0ea53d110ca09b31c4f90a2aa4088f8d74d4a2a5e4384cc9793727a8184cd2142c34c908b5a062a645827ca731c23cc347c21e458a0a0630c99a362d62822ac738be14e97853a1e2bc61881a6623e4cc61865a821ac9f4ac11627c4091211f29c578cf4f411235ccb0d69586584fa3e0d629c7b1944dc8791f19e3e826e99873126658959a62c66b8208ce3b83389b99e2bc9b11f26e47a2e828c3823e4bca18a663842a56b589589594314c6990f51c27c31c7b4d413629c6312b34d1706b87b1f44d91724c21643cc714e1268b91e7b81f411cd30a64cc7b25622e4bc2e63b9430a61ac7b0878aa4148910a6b88189393742c49d2f088a06578699ee0f60971ac4295e8b94e061a369e83e9114dc46d3121e2c64eca189798624d171410ea9689d8a391b3d47b89ba0a1eeaa90b1034f52123cdb)
(k 9 15 0x808f710118c10a1ae4ba868592b08592718ccb04f9b61b643c810751024d84f48fa2e27c8d09f33d0308105b2864f9d608110a8b8db10f33c47836d031ee4f9a628e10a1ec14c47a8e4a82148101b90aa38d627a2043ac698814848706710a8288f887a8e10a958409222563383289520a47c9588d27d1108190e41407547c3f0be0a68792a20619c9f4d44f48192708710a22e3d87e24e0fd0712d12d45c9090723c41c9393327cdb30c4ac17c6787b90b27d41047c7b1ee42c9f1ae5390113708694e41d0325647c498ce09342c39c41c9f07d49c49cd74cc2669381f483a826d849a42678a581f49f4151f081a4e4848284d5032228f93b1ce2428594e6586381f4a710311142ccb0d64f8910874044849391b13547c859ae2220be409011ec1f442d0514e33986558499030db24e09f25c9e89e8438aaa666d9211151706d91121c21c4850345c4cc878f64eca7027d4745c2028b9b6a09960eb11740c36d0f06b41ccb13d24e40c8784853d41c8f09e9961ec41c8f47c4444ba06434958d345c23ceb10339c4ac82a1e12a8391f07b10a6394e6184a8a709b07b35d17053aca23e4c46ba0a428828a70d74844388b88ba1a4c445ca736ccb0c7091254c333caf))))))))))
(br 76
(br 103
(br 90
(k 9 19 0x858a3a2e28e25e818b346c4986d84981dcb305d25eb98ee6b89336c24cbf11e25463a361b6838b589112741c5990b2668180ce40a1656463885a068f81b66b9811660ce568ea2d6604ac8931643289b8579ae2e8a093751c42c478858b346c4e859a6e17e6a9228ba7a0ee1371dc83a3611b1dd0f1072364988d88ba0e1669790f40c09135caf10141d270c315343c9991b1562cc302af91b2c613a66487ab2818af9ae4dd1f4d42ea8188192742c20cc726a20235c8194708128eb192726a20263a3626e24e859b60d60598d7244a3aa628e8d8a39aa9e8938db2742cc610d74dd170bf1ae87a5a22e41c43c58d1702048b2cd0b1a610b2049390f36c52c4b8d323d531072ac42c8b82ba7b9663b8a310b0771ec1dc8536c42c1dcdb0d72cc879168d84786d90663a4a26e35c4789d07b186738a585998e20235d3742c35d0f13d24e818c39370d72c63b95b0a353c5f89e8ad20226e6b9662e62b45fa868d88d84aa1612746cb313745c4d50f47d11)
(k 9 21 0x1661664889f14e2ac2ac8182ad0746c36d3711706546c819665788585398621624a3694609540c8595605d1ee8093524a5998e0fa2043081228b8f72cc2cca719429caf2364447386ba1647c9390312722e7b9663a8194869b6a289685784f8832867ba2e43cf503ba1a4283b8b311b3dcab08310d20e45c8594e23e29d0f1666385382069a8a741ca30a34f443cf530c9d09b1ce35c49d0b059a36819350af0a30b353c49c951128190b43446c46caf41c2cc6986995626a26a206c098e4a887107055a062cd2f2bd1f0b31a6274254af1ee12a61a2e6a8878f70ab24a46d0b10b042a3642ca33546d97e07346c0c28b9ee4448f90f06d8ce9390312705b40c8709313a36c36c4cc734dc0ea9a8398db0734bc39d031941949aa4e26a0f49546caf0db0438ca579220af36c59846d3526e59d172663dc2bc8ba0e26e5050b08193545d2f04f56745d2d09528a36c5fa1e25e26a8d8bf44440c0d681a5e15e4a824d3d52c88a3e6981cc579a62365981ae8d95e6d88149426643c1ac730d740c419b624c8f8978a2a3647c47d0334c15e6da4a2ac36c88a164b95a13536c41c9f16508f8da9ea2e4445450d0db2064188d9451352b457a1e087a6e15a8391f10723e308569029a8578b2444224a893e10354430a1a23e4192a14e0ee29c4dd1120e47caf10d2fc46cad2820ad2d28b88da062453d11b1861a69b8c714e21a4dc34d1f0471168395e21a5fa6a17e44417e8da1a18e34c8d8c32864351710d40c2d281a3eba8ea23617e21e26caf0db29c55aca6148509f21e46c2bcdb0c311734c5585788136cad494cd))
(br 123
(k 9 16 0x16a2fc638ba845cbf2d44bcc70c71ae2fd6546c47c45c538bf0cd1026989d2b436cab0a713a2ac43c6131c47c6b963256598668bf06ba3695917166a0a0a1592cc1ae59a3e36c6041052ad1f1b683835c5997e16697a16958a3858d4714b54cc714717e31c950c72042b4d10608c717e2e96615e1022a63a8c12cc5bccd0af202639b61562fc54cb308f36c4ecc724d1b05fa163cc3ccaf2ce14e6d846c9120228a4bcf30c14ac46c999272fcb312f041b029598e2664bcd30a59a63cd1f45d3d1791e650c9d92757c1a6af966202758a185a9e63acb5a6e8f86051f1469583acaf0892ac2bc9594336c2acc711f25e1826d82bcf32fc6396617e36c304af1aa17e688c728c1372bcc115631c2acbf35d1b06a97e2754b1e63344994e2d4578959661aa7584bc9d36c34c5986131c4bc448bf46d170b50a72b434cd71822bc1dc498af106112958399461826b9b611b24cbf0d326e17e8d9e687a6a13a28a25e5151711e0812cc5389347c879a62825589a84e9a628c5150b1172d4559b62166b8af11b0d345cd505aa1e2564e90127a28a166c0a3625e8f85993d12b47d1731c12b31c6aa2e0652b53528e49c1668b9350c739c558639268d87991743c256c69a112b54435d3d0b31849389eab28597e9681a65995a35c5385688b9664786996a0b3514c108299a13e60860a1655851cd11564d40ad5ad0b514bf023caf36c45cbf0c1216598609ae09ea8242cb33451b0a706518228c42c5f4a3214890a70a721646c2588d94658c46b3229660aca12b51c4489594e0da6ba7a27636c36d632560a136c5b05b3ac28434cb51828586da8618242ca309e96f4acb19663a85048b92f0871ec1dd0b1ce5a8a716628c6131d25)
(br 128
(br 97
(k 9 16 0x9d1946a81c92a02d12a368ea26a1d44104393a1d44508b92e1cc8884510312e1cd3512a5a88d8a318e49c4b8ba0598db1d49d13d07d4d46d88a254468be8b508fa224344bd0f4d465135164236598ba1792fa9a819511126b288faea3546d5441dc21c9d16710b4b46d85a91f25a4ac878bf4d46508f8e623c638ba15345c59095a7a25687887a5a0d74b49da360ee4b4a5a3e36b021a621a3a97e36c368868a72344395e1ae4582e8ae1d608f34c978751cc49c5590d2bc6b02bd2f1d4c706509391616553093a825642e846d414bc9a8ea5a83e9350a992e40c469b60af12d271031354bc4686d44414e9a832a221f487274490d513a1ac25c3ad2740c9a8bf1ce14e4991152c1ad3d09a8af1ac5384b97e05a88a5e14e0ea5f8af36c444871942bc5a823c6d3543900e96a2e88f86b07729c592442365f8a711123c1ac1ac8b0a72cc29cdb2740bf4d4ad24429c9714631c47c1ac3da5e28c31c5990e12e49c7597e0ca222be8398874d49506718e34c34d1f11f4b44444997d46c772d461)
(k 9 14 0x21c45c9513d4ac4f9a61a623e4989f09506521caf25e28c47cab40c758e7021d1f07536c2361b6758ea49caf3448188f9e639c6b84451f02bc6b4fc8f89f135255170af36cd32cc444538b50ea17d1d45d019575274db01948756429c448754bc4bc29d27256518578a709644442c9d0ea2486d12e1cd2f10a11b4bcb510e28c5d12f26a2541944b8818922149593a6db3246c95895a7a10e9389aa3e1271cebe92a2ea46cd29354bcb51b628c4bca71842bc24c52d2b1d636ca99470a392a4ad1f4d48d89aa5a23e4ad0b604c70d30444eb25c490eb1b411b25cdb2bc24e36caf0c206106149c8b3ac3a861504a2830a221a69a92e5689e8b28ca0ca9a9450698295949a95a11b34cf52441249a86d0b31554448f9351263a98e12a518598a39e60da518259a61222253511b23e499aa2364dc24cd51072aca282ea5a1268690a26e11f4dc23d110930754451b2cc45c9506511e4f859a560ca21e3ba6a23e1a63ac59a2228e7383ba6a0958968591104b2224b47b26a10a4f8e71d44d495926638a389326a47cd52d4bf))
(br 133
(br 95
(k 8 18 0x28c304518961a65684b85a91e12d4dc4b08b88b12aa38b346c12c928ee4b47396a28c4298e4bcc724e4cca988d89b14649d370654ac25c54d2723d110598966a90d1d42cc24420cb515d18e598a312e888609120e45704596a2364289112e1552cceb04196a608598ae0ae3043047528c558ba09718e12e31d110592142cc458850652b51b12525a478ea434db06d92e1b646c26cc713718e5996a224868ab18454c5a88785995a1b6478194c127c51a6e2a64dc598ae1b60d722259849c492e24bcdb2d436cc11a216651a361b61b64f4c1514344ab0654346b1370ab3046386089710a31cd309f1b6174428c75140c712cd33543550d29c3542665691f1aa6988f92d1aa5a8a2a562ac5188f89743420a95895a7a4b45150f31c93)
(k 9 16 0x34c4ac9f1b639c6b8758d51b611726e444a72562224f9a613a222274b51b624cd708739cb3021d1725610e4f89539c5189293711125ea887393a24e53ce72361ce8f829ca991b17d173cd3d15d0e749c8b91f25e9596621e136818731162064b89d11113d5ac9289ea7a40c5154b17d5f09513d21d4f0750e61ad2f13a598a592f12a4f9ae23e45c1261ad1f0b335c47a7a06b47c4fa22206878a2a4a698958d712e41c1266b96623cdb3042766b89e9422565a90f04bd252221ae26c6da7a5a847d3d12a4145ad2b2cc751121ae256598958ea43c6d93a0478ea5a93e069a565994613a1124085d22224cab08f8ce27e1d5994448503aa1a4e8685694b44ad0509d60427436ca38d75a53d06992d1d44141d5812149ea4a12d0db19c36c6a9a69786b93a1744912f04992b47c40c4ba8e9e881a4e2565951124a1474bc87946608828a3184a731c06b35c13e6990224cb30d336cad0c125a1363169e8c125a1365189e966638878c720e12f2d45690f35c27a5a8b323d1b12d146414d507714686847c8311127a20e6d8d720a5687d16b1b649c5ad1f2225993a15625641c8693e0b541c87056a9649c838a3a0634d1f04e8ad51469893956434d70ad1ae13a5a8a343c6b0870a3a364b88f92d11f4acc70b323e11e569ae0db4ad0f24c1a649c34d2d1466a90524a0751829297913a11f18b51c752569e86120a6392e40ca590520e4ac4ad0f10f4cc45c958f32b243d2f0d749c2749e8610c11752d05d4954509593d31d11019c7713acb8978db41d0d29cc3))
(br 143
(k 9 16 0xab4f4439e6578e718e12f2ac3a93e608559aa3442ac4f8c134c34c2bcf31ce3accd05789f34cad10f1e611e5687995e2ac738a389f25e3cc51d0d3acbf0b306896639c609d61a66b86090e21a4d435c73a7a1565784d4ad08f2bc870e70ad21c87a226188b85689a9ae1168398622273a0a11e0ca5987d0b51d64398e4e8738d717e206598598b282cd6930cc709d0bf2b5450f30bf30d1b15612a6a85f8af0d331c598879ae1562bc618d740d534d42fc8b8698c213a8183aa969682fcaf19a2844e85f8cd2ad0d0971ae2ac3acc71a62fc35d0f0bf19a798618ab26618e599ce8889982de61a56838ab1661862569989996673830ce712b31c59a360e746cf310718e2ac4d4d30c335ca385996b18e8b86a9e681a7a4984ccc30b31ce2bc5f86998e1ce498958d318e61a2e20a34c1a66186998e9d89da8e39d0f0c12ac2ac608bf15e39c34ca290d15631c2b69aa8618e9d863943266b59868389a849a8e4bc4bcd31ae13d2d627aaca6a17f5652f12b51cc30d318e2963d96b45d031270d31cc309030c12ac3448515a2cc10322e60a7a4b8608972fc4346a95e798434a292522e51c9a98613a4384389a92a59cc111126a63860860a223440ea3b91130c63843a4eac86393728a28e8697e1565143050d0ab4d45148726e31ccd3aca7)
(k 9 17 0x12b12f36c41c6b86b95e1ae63839c6b06b35cb312f12d2bcd345c20635cc315e31d050c708ba062b4618ab35c5986b88f20e698598979ae41cdb0b30ad2562ccd313712f2cc959b60b334c36cc735caf0c108330c639ce8d8478b31171864ac4ace718e81a2210711b09b435172bc25cb31071dc21a8b825cdb22e8d886a1e22e6988ba0e5f8578c310628ca787720e2fc599ce2224346a9ae1d60b345c4b90f36c30d0708798613e6d9ae09f35c25c46cd713e43cdb1d60af30d074bc1828784fa0e2cc2ccaf28c222978a311112b45d3d39c25e39cb321e41d05275330578599d640c8390f1e66884bcb321e6989a895a8a13f4ad1124e09d4ad0f04ea0a8389395620a928d509b12f41d0d30c222328ab1aa434bf1170ca25445c8190d5948889390d2221948b93a1464bc2228ba6e4946a8ea6083cc63a221b62bc608bf0c32cc23cf30f30b32746a9a61e62b503060a4e1828189f92f34c274af35c40c9d88198625652cd30d736c4198e8b840d7911e83a7a2762768792f20a0ab26e95a22a886991741c4ed0f24e35c7386a90f3cc1d69b873a2281897a1a608869b62b4434ab12b0f335475879a1a1d6558db2fc23c8386b9074f481893a222de8792512522e24a36c97a0e4b49386697e2750d30c12f4b45752b40c4aca18d309d36c55cb1a068b83b94f17e2868892b1031b68ba4e13b40c40c9b43cc751ca7))))))
(br 36
(br 96
(br 78
(k 9 13 0x810c327c6b1ae1ce256758d310b31c8713336c47c8b89f26a7b81ad5510e1a67b8aa9b60ea36c5586593ea384389a93e5686d87aa4213e8384f8db4d4869ae1b63dd0f25c31c4b87386190b32c504ab18e43839cc3216658c72042cd410cb09f39d331331333ac4acc34446b06b0c3204d70e722e27c6b9ee18e25c4387711720e1f885a1e21ea3897a7a3dcdb49c1ac0d66b8909ce9793d12b242a186312b34c9ea2e5042b2409211f4484c30e721e4590e2421f423e5990f11e27d173dc25c4784cd1712b43c45c879ae3b887a2221e4f9b65d8234d50ea1f45385d854cc347c2a696a1626e14e3552d45c42c96a8228e35c8f8408752d44ad2f0b523d3d0ae61a4e22cbaa3e56ca3845c53a3e9ea6a08f14e9b93d0e714e3e895a868890e15610e5a8ab49c5a95330c594a98a9a6a14e3bad62a61dc93a662167a8618618f627c4d4ab10e21635c8394710e5a896099aca4d43a9025053d0538ca1d42ed351654cc4ccb50b54f5111ac41c42c56a1e2ac25c55a5e26e4cc8393e23c45cbb36d03)
(k 9 17 0xdb2340d62d48111a9e82ccd517749422c2cc28e8f8d722c2ccdb2343542a8ad20425c2349b1162b423c598ca1b5174f43e9760149ae3127a91f0aa11621c17c6b8871741749a8aa5a851d6526a1a90203d2d4ad0ca5382987b8d622c204ad05504f8aa1b64789b11113e6a91a05f9362cc8d17426c6502a865234ad1651aa3697608b354a716a08d2ec0573547a9ae23c17e6a91a1ec5583d96a0f31dc6d9ee4d81ee409aa0732056529c7d13422c27c41c4b9065a88d0fa1e225cbf08384f97e4f4b51b62cc8f0872ca0db21c5992e1b647849cc32041b6928408db5949f2b412111e22e35c73a4a5791a1020db14cb311f23c444bf27c0962ca6d88da425548d0228531866d91e11711447c9291630c8726a204ad0bf1ce3e97612e2fc4184f845c9f2cc810fa24a45c46c4f96a5688b8aa9b61b69287d234234235170fa22e4084096a0b52048b93e479ee21e23e2383d2043c48b21c638269aa1ec1029290610e3e81768b813c3f07747d210c316697897a1e1748125c2424d441873a4a1dc8128e22c2b5270774449f0770bf10e6a87b10631c21c8110b1ce4b88892727cb50ad121096186358739ee21c8123ca71d41ec23cad0ad0db23c5311615e36c4093605f896328db08f8ea19436c908f70ea5d812c6da4a858a61021943aa2e1766a93e10b22c12c4088b47c22c8f2ac3cc1569297624a4b88d9074d47d103047c871ae3a8d50aa1ae47cf72042ac8186b91f2045d0409ea35409c3e91f08710231d351d48687a8799aa2e8ee1332ac1d44bc6a8ba2167b88720527021cd50d30e73dc25c5d10e408408f61023188b45c9090d06527c4b29c89))
(br 80
(br 93
(k 9 15 0x2ccb35449e91a22eb182ac5d42c6d9a12345589f102a282e8db42d2519a45c86afa31236c1750d08d19a0cd495a1204434c3047a1619a86afa0cd2349f5544354d05d4440fa36c9f1ee3349e84e95127a4085d13d20607d39c97a3655a6a2220879a658c57aca6685d11a16533525057a4a1654951708d28a1ed0f047a8653c21653a4a86842c87917494d70d12a245c13e3e9174353711711a2ba88a026d8aa83da4a2ac42c9f163216b28a896522e2748091a7b90a0f75545544083908d4f4bea4a1022347b8cd28a165545252143dc45c5444f0f76b43dd3d2046682f9b69a86a0db21e49c4791f25e3dc4e93d1ec0ee738a696524a6d88f0db13c2e8cd12713a7b86d8f311b39c859030d31d6624c69512de9782a8998ba8ba7a40840820447872b28852024f96a2362162161ee6d9a2116739020af22c6d91a1b616673a6616f4bc4acd708f21e6d8599ce1ae2cc7b49415347c5f0d12bc2bd3311e5581c823c8108d22d3d13d1ec18c409120fa4ea2e0db4948b83ea5647c39c6daca6188888d0f72042048927d05)
(k 9 13 0x11a10a22cab1aa4149f22e26a438ab11634435d050f65789a8658c318e3e8579123541ac4390a2350108516616531c4f8639861669e96a18e828638851b64148942c12c12cab0d51034d44290e25e16a43a2213511f2d45690e35c8108716a9e88d04588898631c8ba062142ac7d4142d41ae5a8f611a5788f10a6d93a18e36c4f86d91a05d36c4f86d88709b1743d8fa06b4f46982b93e4081c881274b50b508927cad0db11b4d413425e2b90b4f4811352028b86391a18e35c4fa0a24e4e96611f067494c726624a13347d3520a599567b86d83dc9d0e60aa354d32cc2744685d1b661813c6d8f72043d92e0ba11a354c32bc2ac1ac51c870d336c2e8af0d1274c31ee4282ac4088d154b28448448aa2742169e91a09e3dc7d3544f42345549427c6d85d1252044690a6387b86d8352222688911a4d42345527a404cd0db0392024381c88527c4e93d09d08590e1acd30ba13a6d84e9353dc31c6b9352ca25e69842cc71ae0ba598eb05f3ccd54f4812d4a7))
(br 90
(br 104
(k 8 13 0x10309b2064588f0af23e438771d41d44782cc750d64048708590e22c3b89f2b46503d8872744784e9361761dc9f1f40eab283a9364284284b85f8678bb25c539b63d8a391e1ee0ee40c4447d26c538444c710f34c6792d26a36c9d1252224290e09d31c274cf09d41cab18433c4ea628189baca4d492863a5a13a0ab2750b2a21a64946d8f7594f50819113165384bc9594e2742ed671ac29cad0352cd3d04782746b17c17cb30d319e5687e8f80ce4f8ea0ea478978cd19e0ea7b92e26a4c51126226e6790f36c359070d347c4393a0bb25c4e84b91e10e33c4795a9e8ee06a2b44956521481)
(k 9 17 0x9a842c9f08729c39c970339ce7b8298639ea1ea6d92b24a1aaca19e29c4948f2b41dc4789588190b23e2990705312b1ac771f40c48304335c9b91f06d8ba598631ee3b9071064b83e88391e4ac27cb307b8b325c27c8f1dc5907d0670b30d63e8ee0aa19c2f0b20770a45312541ca70969031a62cc8f1ee19e4f840c9f25a6d83999a568ea20625e1dd3524e20e1ce8f88385d95a818f51351763b90e21e4ac8b9070d31768f8f53dc1764bc7706b3d42ed034c40d63e84394e10e41a2210f444958d720e2227a84dd2d40c1dc1dc93aaa222ba85693340c33cf54c4db2741cc2ca3cc8188f8f61e2858d50d539ca722c3b82ec42c6a94e458ad20c5988f85390e10e5686b9b61a624e40cd707b31c6b05f0ad24e1a9030e706a359664e847c8894e116818148ea2cc40c7395a47840c59ca711e20636c772ec22e6d8f72cc20c40c8f10347d4706d88346c8582c8f72cc33c6aa066b92e9e83a87d0770cf18e30c5590215623e4448d8d325a2ac8140c44421c6685d204b323c1863b842c418cf0f329cdb2042acf70c305d9b6409660812164051b31c41c2fc618ee07730c5f96602e8ee8d98e1867a8fa03aa7a47c6790146d0325c2cc34c771b62163dc31cdb1ec23cab0651d49b0a70f70bb45c8187535c19cc30bb0bb1dc1d43b9ae0bb0fca736c4782286d9020d736c7707718c25a6d88ba6a444b309740ccf0db1351b623c678ee22e4090e0539021023b88711123c2042045720c6703593d2041dc8703b2168886790f36c7b31c9d0559a61ee46c8187b98e4d87b896a0631c5591e16b14151c115110d736c23c8146c9721461))
(br 86
(k 9 18 0x8312e23d4713612523c8d95313a6d8479660750c620c33843cdb17e4586d8e65d836cbf08b1b646c478732ec2fc6d9666991a4d40d323c4ea8e1761764283a8a727420c39885234db08591e1ce3a8bf11a4584ea6a6187b90326a2cc40c390b320611e42896067a824288b17e23c41423c4ea3641c4516526a4952f36c1b63986d90a469561b625623c8f8d72ec5f81cc23c6136c8291a21c23c7503a86da42318818ee5384cc539962fc6693e10e23410f2ec6306591a17e438eea3843a6a0551a64144b27c0ea468870ee184db45c1d49a85f8961566d91644847840c4d44299610a6d8329864e86184e8963690e18406593a3284e90a4389733c0871b6578772747b86d86da1e41c7b91e29c4b825c40c8f1b65d8af0db25e5044b8872ca4e93533c7508708310e1dc9d2ac10a43c4d5272741d4f706d95e1cc2bcf733c4d50127cd108d8514cf42c358d70cf1ea6d842c6da620d64b52f0a723e21d350a710a33c33cf5484c320a4e89e84148f8d626a4148702290e9e822c9f4840cf16d03035a7a33a1612713e4146710b13e8188b0c343cdb274cb0468678308ee4e89f2cc4783594e13e4584e83994e33cc30db25e3dc8290a69834c2d99e0cf25e3989787511733c8526c1ee14c7527c4499a19e13a538539ee11610321c1ad2f1ee4e846c47aca8b853a4e1336851f1176253d21e335452aa0b639c22d0b05b23c2be9e8cd47c3dc4688b43d25045a2e2be8da422285551f26e2fa98887843a169285387711e8b90a11719e19e8fa7a13c40c8f09d43caa885a6222e9087b8a711e928ea1ce1166b8234d745c3dc8f05f10e23d0f03b83b9668b88191e6788590f11611e23eb286989b4f4459ee6886789b4cd052ec81)
(br 78
(br 68
(k 8 17 0x2160c729c32d410d74ccab06711e43c428cb36c2041ac6d9566885599e21647c7b8a7097102358538559966d93e19636c1eca707590f21c7b8939b61ecd11350ca26a234f540c14d0506b06b36c5590a5784344149091f0847b896072216b28729aa0634c650aa0cb27c3ba0a11e6d90e11b4d482847c6510a4f99e0d606b32c8718c0b64386302d90e18c828966a812c7aa420726a95606b0ca25846c9090a414db12110a414390db20a2a8d51ec0fa6d832c650ce184871162ac08e4389f18c21c6d86d9163d86d86d93e22c558d62880ca414611b45550d2341545550506888715482a6a4848686b204bb)
(br 104
(k 8 14 0x10e3dc638c30ab10721c7b8599b693847c3595636c3aa0610623c1ac23e3289e8db1d48740c10e36c7521e5547b2bc23c4190a26a4844458551cd52223d52126a43843a1e0852bcdb13517d484cf04b12f26a514db1210eaa39ee0ea1b647a7a5d8418850db2cc0c3404a721e3d8908b333c4840f6878f70c329cdb09a9b608f17d4c4db1d46152133cbb1650db4d42295615522224295888a6e3d43d53d28a5d85d90f13f45c858a29565385da6a438c21d65d90b22e3ac4f9ee14e698a199e1ee3ac698cf21c21ccb12f12f08321ca730c4f42ec8894e32cdb0db0db4bc8f91727a4d449c8f87b22e7b8538c719e889661ea36c8389f23e4d442c872ac81)
(k 9 17 0xa71ae0a70a43386d8ea20c2ac7d31c15621c5f1b6618698cb43c41c29c29cf731c14e438db10a6187727c18e6d8f733c47c2aa4da2e08328626c6b90f45c26cc321c1d42f94e0ee8285144294e20cdb06b84194e228558d70a443c5391732c4d8d609f0c3266978d61362563385b20a32c3b90e10653c299ee21e1ae829b63e9760fa2ec35c8f87714e39c30d270c327c17c4f92f2ec6b19e24e22e5d8973dc49c4ac9e9331ea338829452ec2ec6592e6d9660811ac0f61f845d4723cdb03288136c15c858cf186186208ea19e23c6306b1b6404878419ee3d98e1b6438b58a085048331c6188559436d450a390131c6ba6a0cf18e30c671411866ba0a5583dc7523e1b633c4d42d99e6d8ea6b830d351b68083b88a1869580f69a906329850db1eea283583a882aa83a89086da224d48111a7a86d91e5981d4f505cc7b4bc484ab1ac135204478d69e8554958f548426e4ac851173d54728a14f40c908f54444bc6ba6a2161ea6b86ba3e9e90e12151c18c4198e26a8b89a9660ea51448485204f70cf11e5f41f53710619e31d4f14e8692b27ab2890b0a19e1014bc6b8f69a83a88f08f21cf506b8fa20c30c8f256879b610f26c43c8f8cf32c36c678811f447c26ccf21e8b85050323c26cc30db1ce2e667a6682976308af)))
(k 6 11 0x26c4b88b89f1b65788390329c3689e90223eb28514539762bc1b6538ca92836a0a4489e8ea2cc5907b98e1f440a3617e558db0f734cbb0f72cc2226d8214d340ca71842ca2ac612aa51501))))))
(br 68
(br 96
(k 9 15 0x11a578950bb24c21c810af25c2165f83d82c8ee102338958cb1d4bb27c1640b4550208e61641687591e3a8478811269e95a0652ec2085d8aa4e84786a97e41c1dd1f2564d49089aa1a3d4bb0f542c434639aa0ea2367a9353dca30d51ea4d839c6d97618e20e43c810813dc3dcdb28d250d50bb2ac4393a3e8558813cc9d8e727c2ac49c9f41c6d8559ee0a321a4f83aa3e354d70db10d24c3d88691f27c2ecab2bc1ce3dd35296564968869b68784ec8593e18e5d8cb1a631cab21aa3847ccb07b93e5d90d1d6216639021ee42cdb0ad10b27c6d8ea13e1768f90d1b69aa4a0908db35c73976146484639ee2ac23c7b8479ce35c28cc712543d0b12547c2ac9d1f453049c66a6a4f88105f8ca5581295a15e174950812742ac36ce721e45c4d90218c47c7b1944844d51f21e494750578ca2e8498ab3d41ce5f9aa5d87a8969260bf51c6512a1ae1ae4f8ea174194db0bf35411e5189b13e12127c6515a1467a9021ea1029295685916075256342a3a7a4d48681e83b8ba12a3a8108a38ba8190e0ba22c4850b0868ba818c72ac02102d20c651ea1546a8964f88786388192a0eab487d0751dd1f25610d4ec4350b4842542e87545c9312f097aca1ae6393315f23e95a161ce42d0709b9ea51434c8f9aa56421d6545c0879ee13c7d13e1e83a85a1aa3d422c650a5350bb0e622e42c978ba21c256859469681dc0a45d254268650f322e7a839d3718e27c858ea9089a8d50d325432a1a0ea31c2ecf71ea10f28ccb0a339d25204a7)
(br 95
(k 8 16 0x9590b22e4589e82ea6a434a707b13723c32847aa69793e1b68d8678ba0a71d445c9f3540ea3541c84d27c5790e04d56346cf71e641c56d1721649810a5da0a4d46aa8a23642c5190524e32c578db20e14747ceb2ac4d44f41d51b22e41c9589aa862383aa4210e1ec5787595620a4fa3e4a9a20e625c344a315e46824cd111605a4149f26a14e28c0ae9a93e3a823c750ba2150d0a30a327c1ee4998e126a288b8ba4689a88f99626a33ca305923e4692a6681ac8b1e227c4683088b1e21d44f85a1171168da8a11b0d61da6e1b61161eca083a92a12a22cdb24c9788d1cc2544d424c31a563ac8b07988b24e5d8eb36cab0929b627c36c8b23cad)
(br 93
(br 86
(k 7 12 0x4b1264d435c484ab1443a84388d07728a46c931e223d1708d14128e4784393a22c55a060d733ca0a364146114e49c23c909162363dd250d706123c5388b42c4dc9a847a4a87893184398832564dc1d8929e22741ec23c8d29d1736c22c81)
(k 9 18 0x33c33c579260ca28c870f61963544dc7527c29c678e602bc6d0e48713e105096148928723a8879b64783d8cf14e0ca0ea1950d0698724793e053aca2bd3d14506da2e7887b88b93e1ee5386d95e32a4a22eaa8105551d411e3c4638812369293d1541511953724a4ac1954516328a2bd1b0af1cc23c814148d3343cc29d0b10b41433d1b2ac27c21e1f90e4145193e20c3586890e1a23389098e10e0fa4f8d14d421c878c62884f8f624259c9a91709f5644852f09a93e7b9050338a34d468921103414871350c746c8283dd1f1dc4152121a3d87213d45c90886a665044843290f3448d04690d08d1ec31a2e11714e9a90d2421ee42c5327c0ce4388f1561ec0ce17c3593e2ac19c6d0cb18c7d08293e29a0611f24e9e92d1173ac9091b0cf1ee8590f04f9ee34c75a6a68823e7b8f613e828ab22c4b0289ee0da4389e8338a31813dd351543592100c28b8aaaa9214148690203d90a8d887a5e49c9593d24206143446a8a0f6aa84f87b4d44ac11a4d50d49c2faa283da6a8d82888d45c5508d91a22e4389f09f484f50879171dc53853a5635d05145204db27421a5586d8f727c4b48b8db0db08ba6e978f7684be8d108190f2043984093d45c36d0d0e70f727c9798e9a829c8fa1a21a998d108f1028b88d8f14f5651d41b6b297d51418e4bcab0ea0f6858e70a98722a63a92727c36c7981e93e0f714ce72043c43691a9284348d0db10d22e5e48d4945149310d27c0ba9282ea8a4089288d12628a14e174db4341c84945d205a106d92f1eed084688bac65e4102cea1639d2510b4f4750b190f2f20ba234558db42d25063a169eb5a22e0af36c234f713e1b6938e74957d15521aa684087982bc5d2ac330668f71f4e712f1d423ea992618e1ee1573351f14c6d8939964fa6a2a86d89ba6623e3453509145c2452b0979a236c1d4914f456c8b8db156928084a8aa64f48b414a1))
(k 9 15 0x1a22843444f89a92a48813e81a3e27e47c4848f90327c36c93a02838539ce1054848d91f14e6b93a23e39c6b8498a090b35c738c20d324c4389f45c204739171b69284989f09f4048b01c8f11563d8731020aa3a94e568478cb10e29c29c658f611e0db23d2526a4f88f8f720422c539ce66836c818c227434c8d89291e66866a2e0fa10347c274ad4cc28cd124a55856830865274a733c33c216be96503d90233d352743a88f9261b613a4a93e0859b60aa868812748d0cb13536c8199a12a6a81746d8ea0ea19c8d06a92d24a8589f05536c8109e8cd47c9691724ca109a8d510d2142144fa4a508ae8a70c25050110b06b23e809a213e23642c29d0351c3d48103593e6d849c9f0c29a8a08a08fa29cd711b4049d2acc709e89d11a8b88b07b29c49875893a0624a8390f09d48440d1b34413a5388b36c10f4dd3320210145c8f94707b4147990e1e65588d86d93d2741a255a66a0812d43c40d212753322e4944d449c3912120a25a3e4f81ccad14107729c9d06d4948d32c20a43c9f21a13a6d86da4e1b61b6a9a0629a6649434c45cdb29c458659031b6236244558db19612140d071ac40c8d90711c41c8791b27413e4a89109543d1f344cf06890e31c7380f624cf714c4588b94e6d83999e0da31c3287521a4f846c3923e0db28c658ea14e43832865a2e3449f2544848b88288f202a0829a4a18e22e6d90329c8d334af))))
(br 96
(br 158
(k 8 15 0x3541747b89a94e0ba6a8618aa438598f60ba4986a82165392628c4b8499b612722cc4824cb363422dad354752d436830c354b31d45a8a28618888ea6a94e147354f708b8889165983a8f328a26a788398af0b66a94e4385751128241c2d4598a742c9984846189994e85861a3e6a8598a395e8d8958b35148b9264a8328910bb4d45383287894e23c0b525c6511e6d8258db30c7508faca2549328a5683a8358f707712e23c699265a86b97610323c638f70f71869794627e0ba8b92f06b31c4782d49347c42ce70ac92e24c4591f24a3a87384ba2e5d8ae8a583aa4e0ca4b91f2d425d253dcb30b3085b1625c5f09e2162cc8ba5e11739c3ad111473168191e1ce22e90869a224bc6392711718e8188b9eeb384ac9b8938ce85839c4f11e8b92535c1749b9350ea338750e64dc42c6b0c7206b181f8798ba1acb30c321d9b0eb216928399ce0bb4ec20d0b1a626e81ace25a52c909374cd1f29c81)
(k 9 16 0x6b8b51aa2fc93095902538fa08124c5d0499ea568494db08b1b642c40d4123c25a46c7324c11b1dc859665d8b30bb49453c970973dd5346c87873a8e21e978d71253dca30f10ee354a720436c53825d1b3dc11e7ba2e26224a518d512554d0b28210224c42cd54b4b515523e45c1466aa562667a87a95a888ea0ba48835ca314e45c28d0b08b94154cf713147c9508792628a36824a4b9761b64788d92a2d426e818ba8d54448393529c5d45d51111b0ad4dd3524a29e6a8a996a8f88f8328f10db1265f4b50bf0e728cd54c412c6da4a2fa49c929ea0f50d529c950ae9aa5b47d4450b1d4494915e4204166c4a8a12a868908aaa5a216928ea04ad0b4947530ad689d8a991b1763dd210e72564850b10b41c878baa1abe87885fa3e23e39d1b0db0d31668f899a36494f7040aa61252043e8ea5d8408af4343c41e2bf83a8ee8f84fa6e1029290d29d350950f513e3a8a70a76144dd5512f4d426a26a3a89a87527ca71868f83a8a711f4d48d8c2a162ea5f447c754cc46cf524c4ac9b9351ea5da22a883292510205d8a74944995a2685396a1762d4354a71f415a8b85692b22c27c4583990253895aba09b9ee4b8a711613e2d44589b94e4088f92614ebca6a26e21629c9a8972047d0f15043dc23cbb07b9b68d8638db41c51c1b6479ee8b84f91747c54c4acc70a336d0b4947505a8a71764090d24565))
(br 80
(br 83
(k 9 19 0x4bc21e9ba2225e96843d2f41443c93a4a26e18ea287522e3124941ed1723447cc49aa0b347c8bb5a23e45d650c0a2e9a85d8c71228288f8d512288a7a0b320631d1f24a24a8788893d49c2451761426e879250889e29e8821d6668b505734c78a6e0ea408c31174942ec9ba1a19a8f83acb535440440c7531c1464bd0d30aad849d110c71b6979250f145d7311f11f3c46a83ac9da3e6389aa4e14542d250244c3355174f47710d10d2060ea24a4082b88511e3d9b61b64f9761173c43a8d32cc11e8b86d9e21e28785953742cb511f26a1a6599aa24e4948791707b20a8f847a026581d440a2e0754044191f27c4998ea784383b82ec9f1cc3a8854dc214599022bc27c8b96a16621645cb527a6a81746a8671061dc469221aa4287510222e92986202202859051654449e98e12742c2445445510a8890f22e78a5608134c6d81cd4508514636c5952f4342144f9e2097aa22a935204c308693530c939aa24a0d55e53521645c82996145414234494f15949e90131d07)
(k 9 16 0x6383a84b88f31c34c9f2d4494cb0ad0a315a434698ea12f2d40ea86946838b28752a2958a28d50c73c53d30c1666389f16a458358298598ea9983a89a8ee2ca9590728a4f46a9860ba45825c6393527a3a83593e5aa0212513d45c494d30ea5984098e2ca5f49a95e13e19a35c8108127a6396a13e45c22cc098e6a9ee0b345c1e2638d51a645863842d2b35c7388693541c31c69a3e27a8b98609546c9591709f34c54cf709f35445cb31b62621e24b48ba7a6396a4989286686da4a4149f0429b63a82a9330ba1ee4281dc4788505527d251d4810751ae4986d951216409ee102878e711e1028186b86b9021ae3988f1ec2164b48131c47c929270854ac9f2d415c19c57a7a24a3a91a16a2342d43383a8b546c5786dac6163494f720ab282d4670f626e478af1229ea2e0cd27c468b29514143350102d50b1e62167391720482a7a08d4142e8b524c11a4288110623cdb22c1dc80841434c811dd1f10623e0cd20a8f8ee4788d90324e47c8b8c712f4153d08f23ead897ae625e2b431cd723ea183b8a68be4bc22d0f1252bc2050b08527d2b30cbb))
(br 106
(k 6 12 0x2d44045f90327c9f17e8092d2d4404a30392bc27c8097648840851966242478498a31ec2fc5792a0789661372451724228e8390218e2bc4592a53a7a0cf2542d5012ca4284b464447d814f49096a3a88d)
(br 102
(k 8 13 0x214ad08328c40cb30b559423e6185696328e838b30ad40d510b310a6d8f31ce8d867aa234c5942348faa24f89e8b524e4ac8794611e569760b31512ec9713e082aa24f86999e2a25d95a7b8878f70db11b45c8199e10a11611723cdb1111b6214c7234a70ad2fc4186191e21cbb06795a2fc8510318e22c8694e2368094611e1464691126a59830c46c9091724a6787b23c23ca72d411129c8d0cf4d4146469b60bf33c11e4694e318478cb21c16a20ccf08330c6387b96621c81254611011661ee2fa3c4cf1ec134a70c314e3dc678ba24e14e9592a2b4a72a28292527a4054505390a174f10ca4385146d82e9663289b8b315c414a313d3c48d11122e0e62ed2b20e28a92834d334344948693547c4d4f711a21a5150127c15a6784d4ad30c5449f10728c47c9288281dd1b4f4f709a59854445a0a43421459a4a0c2434651352d45944b8654f4bb20491)
(br 90
(k 9 15 0x14e4d458c33cb19e212e3c51b1a62c61ee22cb1b321e251aca0f128d3507ba2ec08c0a5a3a92107b88793e29c839b647c2ece70858ea4d42ed2135c21e9a9212366989a92525a15a41d2116547c12a46c97a6a878a592d2624849b890afa8599ea8819cb30c71ce45c7333c950cf22c236599071ae4b8a311f2165388b8bb18e18e85896a0646c8f045c9560447a6e12e28c7b9ae22e5d8a70bb24c958ba2061471768b8d725c39ca71a524c7510723e35c67a9a9088391f1072066389a90725e1666d88fa16679e29e836d652fa23c9a82157d09519e36c5fa362fa638f124c10abe8c61ee2ec2b439c8f92a6784294e12a23d3d0a69174f45f4cf25c47c738598b1a6a21e85aa231c9311709299e2ed1b067a0636d4d1a6c680ce46cdb0bb3dc9715a23e49842c8788da5e6d9462063dd35594810254d712e1a6538e70879766d83589530c624a6859a6a28cb299e4086311433c24ca304987b1dc5692e0ee05324cdb2fc18e4987b2cc46c3b8c70a340c1ec638b324c8308107b1ee6394e117146408518e717d23e61a421ce40ccf033c771ce409ee1ee1ee598a324c0965997e478ea3089e857a561860e65d89a85d0971ccbe81664aa6e27a4d51b2fa2b8598953c4cf067ab2478f60404bf4b458d3546c47cf105fa5645c3dc5d26a2bc61a3633c195172cc8381ec3b8a59168d8f147d3d24c4dc12abea020d610a398968f62162ec2fd5923c3904b194594f127c0ad4d4bb1862a612647c9b84ba361dd351b6a886783593716640c27a6a1ce4a8db18454467a5a1a60d622e678f711b36c770b33d41ae5d86994e22e4b4cf40c1ee598a724d3d20491)
(k 9 14 0xe619643833c7ba36428438c322c2226187527a6989084388f11a92842a6610a8b8479160f121e1e81ea6e11e6983b91a5397610210b1ec1e6399261b6234cb03a97e1ccb325c2fcc30c30772fc214c33c4a71661864788f88f8a713d41cf122c29c23e3992632c5992e11a24c479ee69811b24c9b8ca186479a61864099e0499ae29c810a73c439829d332160279028d99e658bf00a47508e61812cc32045f91e51824c850598f61dc618a709314e46839cbf1b6458ca22223430c1d48d12511a16c2f8f66d82347524c8f036c931d47303f09e0b6478cf0a719e1187b8cf1661251948f12610a24c479ae1b83b8e61262f9025d8c218611649424d654144148d0ca1ee33c8291729ca70f4610d44b48508f19445c6ba4a5d88892532c5449a91f24a618328db12a33c2692d634810c320a186498bb09333c154828b39766d88b99e1b65f830c7740c1dcb30d30db2fc8b1948d26a09311e33c598ca053a2eb28cf1174d4bb0cf49430c95099869a2e494bb19e829029e81ec439262ec494cf1650b286a9a85392516633d051116344153d2042066188b9021865984dd0536c8f02a9764f4f10e491))))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, false), (148, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, false), (148, false), (156, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, false), (148, false), (156, false), (100, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, false), (148, false), (156, false), (100, false), (116, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, false), (148, false), (156, false), (100, false), (116, false), (164, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1_H2.result

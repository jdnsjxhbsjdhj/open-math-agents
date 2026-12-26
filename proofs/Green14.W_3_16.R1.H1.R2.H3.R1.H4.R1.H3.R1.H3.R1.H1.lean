import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 2 partial colourings.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1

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
theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001040014000000000000000000000000001, 0xb0028000000000000000000000000000) :=
(br 148
(br 106
(k 8 17 0x1845989f0fa166368598b209d2dc5f88b8f62292712e294b31e41a427c5952b20236b5a66420e4ac7957435c47cb701f4c71644594a448bc9914840b2ae99915d4848d06d2420bf1362dc5585f916369120d25844493a60813e2289d14ac28750fa0fa12b2bc23c839161ae4f8b31e4592d420e698d705f9761160c22fc97a1e6994a39c224519d6868234a711e564598b284b8d725629d0d2da2c64ad67093196a7b2210f176919335e435c758419eeb083ace712b35c6591228e49c9792b22e42c51cf750c10625625cb31e45e45d1794844ac738eb21c2ce4394b2b21262dc792244ec5952b13b3acf747c16423cae91a26c27c3d8758f2448598369124b8ae92b21d370af13e1562dc53a561ee9187593615d4851b079112174cb41ca9)
(br 146
(k 9 16 0xf72a433ccb09f3ac29cc315d11f3dc4e4eb2cc18228c9984f87399e2ae6ba16176759661765488954c1d6578759761d653850a1617e30d070ab0a92ec698b30ab19a2044f8a92845f9ee1423242bd8f102085976508c316ec0850aae6b84488b10b4f441ca70ab216518b31071ae4f996958272919ce13e39d1f1231868389ca1e0bb5151b073a8a28aaf95721e58d0b16312f59458d3d2de1074f497887ab239d450cf20e9c842ca955d530c11021d6549850a76653f0a993e30c43851a16324a10cd15f4f4cb0a72bd650859421572ccf70c159c3dc859471966bac22fa30a5093b5152b0b311225e8390b05b9a62465391b0893ac4f4bb02cd2f2dc294ab0ab4ec43c47a461a64f9ee27a4ec9b88f42ca104fa1613e8390f32c2ae50859a9e0f64d8bc97e11a1463a91219217ea398273aba63815283883982294a1b5e2ca95828d5d17b2ca47b3a1761ee608b514e25d6716627e4bc6b89f0bb43c2046b45d0812663d8a31651b47d0519ee29e6388f14f4bceb0f7097ae6cca8605d14a2c85a84a0b22a85b85b98e36b0a0f71122ca3e89f31c5387b9ae14e6484788b087aca3e89f2ec16e1e85b8d20875845d2d4a9284164614a10cc94a448334891b448c9593309c91e5d83d99e1531745291229ca92bc2c629c4fa0e0d746ccf15742c1ec4188121628c3a8a291214660a1e659b61512ec508679962ba53ca89a614215e5d9b61464ac4bca99a615e5f8d713b30c2844eca728e544db19619619a578c915267a0e08914683851cdb31c1129589f2fc4dcbb0bf47ceb13716613b29646992146a88bcab215d284cd39d0d)
(br 90
(k 9 17 0x1ee12e22c7d031c8f4bc0d2b29ee50835ca12c214258420d3d0b1a7ad498e10727ab69614fc0f75843dc8393d24c24d6d0596a431c6a5650759071a41a4f7584a16b52b2042a69787d05d2056d12f4e4a0959165405992c24f51716d16d1a444450c41d611664982cc936a42c295895a8627a838d72848136c23c1a4bb09580f53d03d13d6a45325e5084ad6319e2564f89397643c9bac2d6902188664b08b389ea7e45c95841acad49022281b622c4f86d8f614e17e4b8fa2c8d22b45289d1821162cc28c31ca533c1a49f08713e6b86b8c74ac45c294499660930e620c24c7b56c1cc5310b49cc71ae0eb2561393e2c829a50854c934ac5936c79053c9eb5235d170591669f89e86b93f15b59da931c0d22c9b60595952b06ba2e27c9f86b9660bb14c2ecd736c2566d8604d48ba9e8f731ca10ad584816142164f55312320c2022ed530ad1028596608fa16639ae2be75875a0e08713d20cc70a116e6b89e92f17e75a5607907924c3eb2239c2b64983c9ce808be8d20cf24d610539ce3ac5b83e9765085d8b713d204d745c39c31c9b06b20e2fc499d61d639cab1ae2b61ae5599e20235c999669f84ac31d4320e4982052b2861ec29c4acbb1261ac4ac9b174204a6a0e50835c7b90b1a440a5a6d95208147c9692b0ea4f40b28f9372561ce13f42d1f05941c95ada0e715eb68db14d09692639c811653d6a44f45447964403a8db1063485965452836c498d2548859471e40ea5fc690f21b6a3b4a9e97d5e521)
(br 82
(br 162
(k 8 13 0x4f4399b65d98e458cb2244b89690e5d88908b25c638c227431c2dc2ccc70d329c5904525a5f8f20b2194310a10539764489d6640971764b459614176c29424083c8bc88b8b243c9583cb3a448164250890bb1a115481069b122ca7a0a731c5b8f250aba08ba024ac3ad1f16c19e8fa0e0c736c8791f11f3ac678b31764984f89719e20207b2fc651841848b11725641c590ba08303a2fc4fa0233c0d6808ca093184591e4408184b391740417e30a5641c2024ad654f48932ca9)
(br 194
(k 8 14 0x12b2361264ec45c638f6698bb857a567588d99e0f60ae869b61a615e6d9771142dc4389d8a115e6d85d8599ee3d841c7b24c4ec5799ea988787b97621e4dcd30f747c47ceb0db1468393e276444508b307b24c27e3387b47c19d2b0932860b69b94617656a161a615333c27467a0e228a99d62ca17669843cd354c14e24c508a331c24cbf41c5710f04993b41ca998e45c7b09712b2fc458eb1a69f93b26e50c9e88fa562846498e17e418638cf0bf404b308111656a16ad847c639531014fceb25649c1f417e638db18422c3d8188fa548d4902285071272564ec15d070812842b53715327e2ca95a3e26e2a68f8f67b820ca916619263822a0219628d2b42cab)
(k 9 17 0x9e88913d2561121d57311e2e697a7a1d62c866a0e5081d5610eb4f5115745342253d2bc4052d016e3c8cd17619a9b86d92f4f4a15748133247c64408b2f28f85595ec08aea224b53d25e908758d305f92f124548758bf1e4af0894b443c36d070d318e7594220e2fc2eceb24d0d0acaba12b3dc47c9b92b42c43c95850a166d86da361b61b69da0e166324324a917e2eceb16129a0932a46d8831022853d0932221429daba1eb0e27617e18e58c95a162424347b10d15d2fd0f32c2cc43c8d09f99685953051a169699e2161669e84799228c5f8cb3ad5b04098e36c8f8b3059a764fc4ac8599612b27e3295e4b425a9f92b47ca904192b2242ed914844ac508cb1b68695610707bae65097957436d4d14d2bc8f9111374b45748f92d0c714e50a7a97b4a06b0cb0cb50c3d12b56c5906591224c4082c94227507087869a5e95863849a0ead8959a953c41c890cb0cb095976509b622c284c7181312b3a7a1b625e46c6d8ab4f44faf2ae89e93b25625624e45c4ac4187b43d5b10b2accb11719e3dc9590f24c1d643ccb1062fc9595e22e4ac15e24d2b3dc75a3e54869883a5e20e22e25641ca14bc4bd0f1266d8cb067996ad8ad8bb3ac0671850724e47cab43565)))
(k 9 15 0x31c284db0db35c448d319a1461424e895b321424186d9366182248d13a60820d2b13614226c4988941c2851f3325b8da161274638cd04494328c4e8a7093ac24f98266417616d36d2f12f0bb25e9e98e585ad284810224c7234064a7a6391abc825c29cc753c9588b90b29cc707336c35c970790a731cc34f431c4046d0c7204a313d1021026d97650853c8384498e5184094e27cc157441c10f2dcdb04795e64836caf2b252ccb04084128c34828d6152c28c5788125629d2f30c39c409764e88909d0a709d2dcdb12732c15e6d9a624e63849c530af56c34c6da5e5186d92713a39cbb04e9b63ac69a96508cd43425627c36c658bb09f08a608932758507918210f2565784998613a558126308a7274bb36c5fa1a2c2668434559b613d5ac4341768795e204db09f102ac98215e669120c14348d0ab1d61822ec4049f93e13e868b993333c3acab12c3dc5d92606724c55a561ee1d64f4c113d32c3c86599a4085781ec691964ac46cd71020f69ca7a2a64f86b92b19649824cbb1962fc4bca98f6809b6548ca0ad664508c28648638b712e2cca112b2b4112c29822a8da0918691b6c28c90f24e8c111a2284489e99d0f25090225632c2a636d791024acbb0bb6440d6bc83ca0e4ac2b48717936c9d042d3d5e4b38db0ad41ccf17e879363d85d05d22c36c8714323613d36c6b20e4783c81a4559966d8648da4b8ad0bc992468558db1d6a3a020814fc224c113f33c5d82ad3f28e48c8797e13d2ec608b316b2465f895afa17e2ca9eab28b845d3d20e176958b318211659c9689593e5f9b63295208d2fc32c9d889107285670551012b459a9e08d3241a4ad1023042348905d9a1234b49791b650a7a08d16e50827ca12b52b57545)))))
(br 93
(br 109
(br 146
(k 8 18 0x999531dc758a78256878ab21a3ad652e6978a192321e49c5952b3dca10f710d25e54d0f23657875850a363dc5786b9471334ad0f11323693a0a0814f44bd331433dc3dc87a8e9688788f1ee49c9786ba3631caa8bf21e414be9522c2538970c71dc448d10f71ae1ae8788d91e342a292f2842a45f85fa1e60a9211b2a45a8a10a131d9d04f4a131c4f450a36c0827a40ac250c57d5304094218e47a8e27aa2a5a8584852b2c61ee9793302aca2a567b91351c28e54d130b312ea788324623ccf0a799e2cd1b11b49d3b)
(k 9 18 0x53d2142c9693b16f50c13a43d4949c91850c4ccb527649c82a925744eca1aa24844bca7a8a2951b1490a4a4e0af49d670a285096a6b8194af2fd2f5a4978b528225e528b2a8aa7a360b553c8595544418e2fd274b454c8d8a548475849d2d2764bcf715511e0a75842cd45099a8a5f8524b346d6713b236a7846c8f15e15eb092f13b515430c70c749c5153315f5bc2fd1b35d174f42760bf2bca28a14bc52a3614128a284a193b46c52a8e17e93835d2d15e2845292308f53c9da1e24e4ec5552325e292a182fd4504993a6b9434cc4cca18a1a8e52a2e868548a7a1e29e50d1b16713914ea7896a7a12d5954329422e99846c7714214e9d8a48a143d2f10b4b5450550692e291aaa80846c20c8da9e27c35d0b15e10b31c9191b2fd4713b2222bc5151b08d94a1f446c6511b1d475aca2924e4595512d52f0af0c742c5fa4e1492661512d5654442dd4515128a9789ca461511125ba76142102274a28ee20c5f8a48a48ee63a168784bc3f18219c1422796e10e4cc498d743c0ce4e8870e6434af14516a2922bca9126294bf45c13e3b9050a093e968a985593e9d80bea79021cc4e8ab28450491a5e0be27c9305092d276554a8aa620a16a63a9216a4b4aa9512045249d09d13e10e5ba8a8786b82246b0ee2cd53089274af3dd2b08b96e27a63899a8e27620296a1e27a9388b89e8935cc6149e863aaa9d86795f1ae2c28b92f444274275330bf15553d3d1564bc3aa5a5a8878338b71020ee50a5a24c45d8505d04ba5e338b71429d94a28e15143ca122e49c88a0a04bcb712e50897a2e1426b8cf17e23d3d2a2266a08a988f4e419eb389716e29a4f4b3a364cc27a67a8e26613a97a2e12f5350f4ec12e5452f15549d1107b13e06727c3d96a25e43c49c81274508338bf2942844e96e14f1ae45ca923c5c423c810812844bd0d1d52d59513))
(br 115
(br 99
(k 9 17 0x1521a43e8b512527a4688694211a5f8b9887891a5ead88798527aa18529471431474948d1431f4bf10f11750c9d99625e32c51cbf09b1394bc9d93d1172cc494bf56c2fc4d85f0408e925e4da1ea1b4253c571212244bc2b68d851a5e9b88da4e43c4f49692f26e8b850d1b47c21ea191f30c47ca1853d214bc5ad173ac3ac8faa61434f44b454d3d47c26c575432a627c27c814dc50c5155316692a16c581550513d1d44ec6130d1f594aa8a28d220432c33c4fa6e1868fa0a4e813ca12344bc1949d22420a4699a0f610242ca14941029b91f3541ac284498ee50c27c8793609d2043a9662fcb51650fa1664688912623e0fa2753708f94223e9da7a8289daaa10211a4489d35421c5948127646cb52a54911b02994230e44846c759125cc398c31ac46cb989e92630c9d8ee8f82947585316a3d89f085867234a31161cc4997e0e61424989e90b28c24c4f44988950c42ca32b65285185f0ca1dc4993a65abe14611a1d4a103a9422a8651aa13d28e9299a14121a91874a4e4b43a48114928a9e92127446c9197e0652746a8cd22427447c3a48daca3295504510ea28bf2a483)
(br 134
(k 8 15 0x28e2b24bd3b0a2b0a1d2b994f20c3a5494ec5bd210b9a76978bf47c1121d2b98771493345bd214eca781dcb34bc5fa4e0d650c4ed5b2a6335170651061655246b8cb08f9454ec8b9064082a4cf0a943c4b8670be4d8af06799647ca389b24245854845a8e5f826c528a4a3e979252420e947c97a762826693714728c1065297e3ba3623e152535213ac49428614e51a1e53c5715e1026692117e0e91463345f8ae12257ae211f4eca1874a5a504a79211413345c45297e418294911520c2204488a894a748a15141aa2de4d8aea4a2b85e5a15142ccaf4bd23)
(k 9 19 0x11a1364085d2b213d25e4dd1b25a03baca20c499d23dc2e8bf47c655bc8f97e47d33049a36658eb2863dc4cc4dd1f42c9c89ea762ce47d2f08f99687a0a23693882aaa0e60ba8d97d28e24c1ae9e9025a84482250525e21cb3a3e2ce6b8a710626cd51372221794dc97a4e2462b50116f2164cc5652729e92853d254f41ee41856a6620a6a8509028f85a8811aa4449788289bab220a54c4153b25e40846846ab21022b2468caa284e8813543544e88124c1d4828d54451f1451a12fa4bc82902182aca4aa49662a65242165a9272369e9051aa10b4f44eaaa27650c998a791b16a27c52a1649c978ab4942d69996321627630c8583ba660c34ec9995650c294b31431261569987327d6f04f2da2244f4e9052a7a3289d8e916eb9aa609e2e6286c296d2042d53d15f12e45a3631a61450c99aaa17e969aa8f8468c918208914a166468e620a2342955d1664f44149d2363d95207d11a11a529523b89b11b0b350ca98aea464387b84ed051668f9530aaa0a49ca0a6651c9f0538a4a3e9d95311f25e54ceb07709e26d1b09f4cc5252709d3a44145489d2aa2948914f25e919029ba420a95242c6b786789f4cc33912272554909491d42cc4495e09f19e828870774bcad93a28a28a35c5155b1452053321628a28a9794f4ec07b16657a669b82b4b312f35d530a11361366796726e2bc24cbf46d3d09e92f14243ca929e2364dcbf16627d4312f26615a968b7899ada2953d2861ee12d2042ca414815242052114f27a524771052a45249f5bc9d272065594c28ad11a1529e82ca4689315a32a9227a5082c85693d14227ab2a92408c78a50f722c9d5142a45f82787329c204438ce0e63b8b30bf1124fa6e16648c42c9d9231dc31aa48a4aca3285997e2c64b4893551f14912f0bf27a99a8a12f51439aa617150426652a8a524ae9aa04f8f65f86b10e4bd3740517)))
(br 123
(br 164
(k 9 18 0x5651f4bc9b90f24a07b13e8f9431aa8b8a185f46aa42554a2a6e53c49d2f13743c4bd250a709d50d1703448d50c6a8acaa6102698a29852a62c654d5927c1026986155328a29b1e193322a99430a9906b794524c58ca1ad618e54cab47d3b0a383552128a97a6e4ec2b659a2e12d4bd253ac2764bcab0ab18c54c4bc8bad64148711717e2861aa6993e1522fc4f95607d27c27c8728c484a8a5ea38879371dc2850f28617c418a194e53c8f84fa5e9d8b98c621e4385152f0d347c5955321e8288794308734c34ca709f2cc47c8345c8117703ba2ea988baca27c47cab1651aaa384151f21e27c57a762765185552120aa09269586b83e97e20c58c771aa2ac2b26883e8652a451c49c95a6e4e8ad0e426c10e27d4724a3b827d474b56b12525e2869d86aa4e4b443ca2a6e2585489b8ab2aa2344acd551c0bf1a4a90772350512e2e8468be8ba5ac4f94211e27a96859a6e1554b52b09b1a620c43d431d223c4b53d12b4dc6913d1d224a6b8a9a6e21e28c9789f4ac770ab05f57c9b89593e2be9785ad2528e5149d83aa564dca7a1e27a27c47a2e2be4dcbea4e4b4a12044f435c598831562d628cbf10f53d2b24d0b)
(br 87
(k 7 9 0x8b91f45cd547c4f5372a45cc8b8ee2424f93d1d44f5051aa2424bd3724a6882cd1f26e20a26e6a8a548434455a4a759525049c90122e26e554d11391a28f92548c4dca926e4389f1262742744596e13a1823a8a5059202469aa0b720c448a12ad2b)
(br 175
(k 8 12 0x12312507724ab38c2a869d86b8aaaa6226409371aa0c22249d4b44949e89306aa26969161594ed1f091a3e53c9e94313d23e898594810ee49893889a5a4e4a111f2fd1713713d4b42a442c771429282b290a76242a9a3e45c2765389da6e2a68f88f97e9198e12159c898a3a6e9baaa44c8109da263584f48150c1dcb28fa2e256a5a2264dc29c978a28ee3d844c5723444c9f1132dca111306727c9192f1530e624a898569a616a2a44ea462847b0a2a4634c8996e8f89c92322e23ea794312d29a8992124cd1)
(k 9 17 0x12112d24227a829521052a55d03b9aa1424592154c1cc2849d1aa8b8548930a92241a4b510f25e4e8468930a947c44a760ea5098e20a514b308f2560692563e89b11e968b313d2764dc2429da2628a4ed2b1dc256968b345c20422d2b08131c5989288127c2d4a928428a91843d534b48b92109097e9e8529211aa8992610b1374ec4ed2f494a985089b17e919170a293b43c4ed2f17e9584f4a149c50c4ad4127a4ec9314329e29e5b87717e2a623cb313e1361a426c811922ce5289192f284204508a90ce4e98e10254d710bf13b44d1709313a1ec24c9110223c1264792f1dc594a13452d13d12623423c3ea762d40fa4994a2761cc248309264e8968d290b6e2b82ad2b0eb54ca18a8a420ab4ac90a0a13d54c9312f564a684ad2f51c2849785b83e926272c0a560d354c4acb31d656c54d134b43ac898969a62b2a193947d17053d2b0574dc9e9532848b92f15349c4ad4524216b09351d552ce58450d532b214750d2508f1569e92f12b51459d4d14d15959d374b50b62c226908a7a5643c49c9585cd2328e879422720bf4ad6545c2b634417c63ade898b315b59d5348ca78a9a4e12344d2112351c2e22a6b794148cb28ab0ab51d2b14f0a996e878bf24623c2ce6782853d0a11a48f07b2fd1345c242a186793d54c50d471450bf50d2b42d2d095a8a4e44e46154545c5156508ba8a246969395c431d4d2428f8688c705ba2616e96a9e0c754d0f09e91e404aa94321e8b81f8a296e29e278a78c71262f8ab4ac13d2dcc713945c30aa2aa61aa908485732ad1f08ba263a4cf4ec83))))
(br 117
(k 9 15 0x57d232562465f88992542c15f106958225232fc29c5fa1617e9b91331c27cb751c34448c999522ccaf0a0a6e24c50c9b14620c53a8e5449985f95e9185f89f44c85a9e25a2dea484452b2dc4b89291327c5244ad210ab44c524574afa7a888899672425252d09b13a4445088f48c4acada76638918d52bd2f12b14e25c4ac7704395240895ace14926e9786aa165984f96f12d35442d5513b4dd2109f08715613e3bade4dc21c3b89092e6a830c59a5ea2830c4f0ba24c918ad90e478858ab13b4844f51110e48ca70a192323ca38aaa6e514194892fcd1090a762465381ec771525f89713e868979565cc4bc7b0b4a5e6189362c4849ca222d29d859d2d0c3484959730c35142849357c2ceaf93948c5141ece92221869189095621c8307b13e14261861a8e24c16a618b32862fd0b0b54454931d1f044832d5b274af0b32b647885a5e2a62b6578828a515323d3708f57c484a293753c2cca78a9a6e0872cc6191e97a7a0b751c8292f057a5e2d25ba7a53d2b0c725e2be5b89e94f2de2a6b295b23d13082913242a3889a6625c9f12d434554a289b95b0b5ab6b390e28a918a2a662ce4f4998d616923c9b86b1669789c93d12e898b58aa9aa2952147d17)
(br 133
(br 107
(k 8 16 0x2d42d5531aa29c5589311225e4ac9393a05b5bc4995a16a27a408ad13a0ce9584396715f2921dc5fad68784192b2a644d2722c27a908ad122658b50871068f9020b521c47c8b5ac2b477081081414899211164e8478bf23ea38574a4a7a2929785753d16321ea4a0a5084790f17e49a2e24223625a4789d14916a4acab28a156328a491f355470439aab58a293d0894842ca9282e9aa0ee5aa9216a509020ca43c909265486a85551123416a8890e23e21c6784b888a6e979022a653c932cc2865084587b0a124c4144e9132051f09b93a8784083d93a9783b90e0ea0935249d23c1a44083a94224c7d043a5644c9e91a2fc0552846a90224c8916b0870faa3821d5f1425248108d194484932a4256978b191f4f48984b847abe908bf2d4c7)
(k 9 17 0x1171661669b8998908d24bca2ace2427489b89b8409661592cc9997e3b87484f9534dc5f8d2a48a49171271494bcb316f24e1614ec99891a5eb3a260a996614556567204684ad4dd2d13d121292a7897a6e8889e89e98e29a9693b26e51448458cc7246b386894f0638ee59c438974f49b94554c54c62d6345c5349e94520c28a419232cc0c726e414279022996b1372cc45c83053106b19110b50ee2b4c35251f03392359c4f58712e2563442fcaf98e14531c8f0ac9a267a6e4889d10e2b45088f09f29c5249b9231062fca908f13a9084788312e53c4f9661372fd2b04fa9257c4798e93863890a5a15f4853b27a4dc31c90ace51413727d4304b98e2fc9352420a4dd492cc2be524c714e9585f9068f89b9331260bf12359c7714928a4b4a714949ca904154926e51439a5660c918b394928aa198e24a4cc959511554ec28d2d1514dcd143c5241d48da7a1894f43a9415542aa9e94126e5252d2421555244dd3d6144ac9b92713d4cca185493d5742c29eab2126a0921414152a48a4902484d514323e2364dd412662b2969212941594f5431262cc50d6726626e4cc21d2b14347d05087a864ccbf5151732c12e8f8cf12b21e1475244b93747c9f0524978529d29593e33c81019d1f4ac8b05386a97e95aba0ee47c87aa613e33c4b8bf48451c21d0f08d10223ca717e21e2225fa6e1254dd2f34446c204a48b34bc142399022cca71061ec4988b0ee8f89790e25e8781dc8f91a1ec498a52fc294cf03da6e2042ccc113732c2fc47ca55149f45cd3))
(k 9 17 0x2b64ec4e496a262769b82668da0a23631d2f0639d29da922662929788fa46b3891854a764589b89ba7644c9f12510525e54d3713944c28a918414b3a8a54d332268f93b34416d4cd3745c48c47d47123514a494d1331334b426caf4bc5946582754d0830ee52a2612f2953706588f90674a8a28aa4a768683b8870ae94951c515011454cd37133054d0516c7493717e16e9793e13e544874ac21c82895a2e23c8b13b14a2fc2954d2b245c524cd13312d20450a5e8689191718f29ca38b72f213e5f89590d4bc524a895524a514234bf4dc1dc888af21cd10b51aa2be12e908a8a5e4f88f9661564581dc9796e2fc4b8a6a6e50467822cb748d0d08909f12e8f84fa1e2fc9b9a21714b4409392424f426c294bf15f07b4cc9f4dc5544092e25a4cd0d45d1334c0ee15b46cc70872a4958b722297897a9a41434c49c13ca18af34d3d0b727a204498af0d54842cc5497e998978a38870bf1a64dd2f0b34154916520a4dc5aa7a29226e5aa428d82cea38569265f8a49474142bc498b71022a53d0b28af4f4a094505dcd34f42a6829455bd4916e97a568b825e6992113d0934853317e27a82a2e17eb29771055ac6a8a98d557c93093444a388b98610e9788290f1025b8ab4ac4451b47c08731c90855a1aa388290212d434b712d5044849991f24c2aa568a39522d4508548ba14227411e5a9525b8658a10afa428f9028b85a86a8771028b8458bf4ac25ea989319e5985088d31d1144cd7))))))
(br 123
(br 109
(k 9 18 0x23d3b5bd4f16616699a2e4bc4ccd70519ae2ce5994f2de938858d728a16a4bc9d8af53c4bc6b98e21629e508af25e5986b9569282c29392111e117584979029e896aa651427e2be8589f09f4bc9d8af4944851731d430c715e14350415252a5a15e4b55548c14e91a7613a51455a6616e87a022924e42ca5553b1ae2c231d634945555313b5342dc5a8ab51c5245249d50449835d5343c126a9943173282a4a421550b74945a9430b7514a128208f514a08aea1e2ce679434ed2341c24412627cb51461cc66851966b08408b314628a4998214225a13d34ca10d24096e2bc16e1a22244a95e15eb78d71823994f0931661552dca4a1e35c5190215e2cd2f0731651026085a92d0e64c84096e1823294527d530338a33044f86095229c284af06734449cb516e4e89693b18b0c12cd2f18b4fc4985b9421263046495e2ca6b9562462469d8a11ae55a5e1425189b10e15628ca99231dc4988312317c0d35945f126a78978a1afe2ac4f0931554ec5092d2a64f820a1f4a909d2d54927e10b25a45d65272aa88ba9e2929d85ba8a878918448731362aa4a88d5cc10e2d89b246a188792627259c9098128caf31d2b)
(br 105
(k 9 22 0x45c9993921eb988b90b2962ca54c55a722169e842d6550490a5648c5944f50b0b325e21625ea393931d2509e84e56554c40a562729794545c15d3452525654d23284182a08d514716a8590f1054944dd590958b542c9990225620425659aa65149e9390814cd1705693e096608950ad28e8b85390214e6386694b24a4844096a34809f42cb2a56256879021652052f24a5085acbb84f8c745c61c42d6f54c42d8f29e4142de8597e216a39414ac31c25cc116a90926a48958a993e25624a4f96a33c1aa5aa2e22e14f20d2b2265b85ba422565585bc9f2824f427d4504b9aa4f427d3713d54d210958ee20ca191327a8b98226e4ac1dd470b3afa584aa94d0a5504a2b6a1122ac610294896742d543142515a11a14e44bc43c9794f1069591359420c959554f4c74ec26456899142204448a71562dc1d49e94a6386102d48731c55a562b454c3393e0992ac5f8da16a284d1122b78b78a5142132184752cc27a52831c9e953156c09490a52cca112f2765249b9452b4244bf09789f29c568ab0ad24615a9783a9425989197eb78e622e52459863942344554ad4e42d41024acb515622654cb722c4f8538ad1261225f9a227a1d4b352d2d0b724218e4f8a289ea42a9821e5549313e2ac9c98ea481dcb5142126568a734431c54cb71452a64f8ab2aa9584084ba4231c2cc204ad16e35c4faa610225c204ab0a99024f8b895aa48294ab1652dd2b4bc29c568a99661024ac2053b15329418e9d9264f89082052f2cc669562564f4908c72dd051450a9a8a2fc5a9a222c1ec1ecd1256598959392ac272959672a62f2a298e91827c7307b2fc5b85b9021774f4ac9662421cc20c9f12e12d4ac564aa94527cb30b31dd53163059a8ab7850a7230a4aca50aaac64f98e0b727c5a89c889294d545d1f)
(br 117
(k 9 18 0x22e07512cad0ad21c484932cc126599212ac24a5985987747c55890a0e44c9f15313d39c928a2a3e4ec91aaa24227d4704f9024bd2b0254598a923c4f156578156a4a161472ad21121414485410e7242515232565f89083a88993e13a51439a566096e15625a9f91f2461022469b89d4ac5549e855475102d4857a0a2ac4f4a5484204584a791e16e53d2b0598ea2951314547c2749f08f2bd173242444f9391211524e430454a56578a307d2762bc2424989f44c485072dc27e5a8b72acd508b92323c4f89d12d35423425a439454bc4ac9788d27c23c9309eaaa4b45a84ea8aa985aa9a0831dc9789f26e23d0b2cc24a5994612508f45cb329c324a294713e5f9a228a2463b841afe2565148d1134f45151713d0931dd4912354c27a4a8891922952109189789f4948b850a56ab8ab92626e48ce705391a54c9e8ab4ec1dc9ea9213612a53821c558ce4bc19cb728454c9f19212b1dca990126424c5088927a5287aae842c89833a2e4dc57d230a114324652a4aae89190512351caf1252d44eb021921924e8aa92b29c3244e93b2dc4ac4ac64965126ae90129407516e2555515629464a424ac5f89ea3e28e92b023084bca4891a024955709914a284c915327c47c4948faae19247d2d11f57c324bf15327d8128a4fc3048716e24ca99234ac1d42f0755fc1a23aae2256418528ab126284c91234044ac5f93eb789085089f2e24bc7510613f2dc9182d93e2fd2b12114a2848b8bca46649015747311322e47c9794d28210691895897a2e48d5d09f2822828093d13d3253f1470894ac2949f09f25ebc8a38918834ac4f93a2569e8c9484a90b98b98aa92646a764dca094725e4b4a189da5617347c5948d17325620d3d45c16695aa60a945c5b94744c0ee0571dca512629c294548af23450af22aa3a8a9955405234e4c7)
(br 133
(k 8 18 0xb7849d472aca289092615695a922926a849c774dc26c23ca312622c28cab08f2d4a28594b53552d051a5a07517ea38a48594a94b50f166928a3a7a2464f49089ea866485193717e4f83252327e166aa82ad2d26e4f8bf44c1cd2d28c4b49343c9b9520d65a843c919265385391626e1529696629228c1dca49664ed2f0648aea46979561362a6558a31264f8594a192627a2252d2fd2b31c4940c7494772b6ab94f0b38a29372cd2d2c69e89eaca24a1022d45f95a17e4f85fac643c9ba9211e9d859c2d4529669685f8b61a51333c2cc64820d3d13e28664a421214f5330bf48c2fe59a4e14149c555490aaa8263a6e2422862cc4f98e929ce25619254c5f92609e9822a49316a90843d2b26e1569792531c2cc126548ab13e958498aa9922d5214b431c31cab16a2cca109b98e11e5583b99e2b41562d5471165f833c812cc31c9092612649426c5f8b34acc1524d7)
(br 137
(k 8 14 0x6385486798e4fc2ac6baa64e49309d2422726385a8c72a52d06a93f51c4f94f0b74b4a9a5603b09f1aca91161061f4508c74b4958a9a42256274d524c4847b09712b43c9e91f10623c8b2dc13c1464f91f31c4795605598e749670e924ccf4ec14aca8a9aea242ab9662ae4b44982fd2b17912d4acd51465b86a82d4932fc64a421aa0a9354b73440b09564dd572fc8f96608b4fc6892b54c4ec54c6aa5a2766885aa426785588d1390cf50455d3f24c931122744589fa822ad3b13f28424c55a3e0b55052d02753b0ea4984993622c184678a32dc4ec8f9566a843c930cf2ac22d1f256a998e918648b50cd0509260d69d952638499822c20d25541a49096a2aaa086392a2564f926354b70b719245831c932fc5542d896896aa6498968ee266908a592d4f42d4aa89350454ca10c712d54d1f2cd17)
(k 9 17 0x11f27e82882aa62929688297d2a6908908b70bf2ac9793f2c254c96945504156156b994b4bd2507b29656c4d8b8afa18247d4545c20a6485486a92a22c4bc7d1425b8828892824f81dc51851a76978a113e20ca989308307327a9095e15b12f54d7329258c5145ac5ad535250547cc716b2baab90528a52c1422ba9e98e324ab0829562951f4bc5786392620a4f852d1f20a5b8a984998e2dc97a821734bc5b854c63a8a4e4a4a3e19a4f84995e8b96601dc9694624d472a25c428e828a5126b2811a35aca24c49d415acab1770c7505172fd2b0bf20248422c308968458ee5f92f15e2852b0bf24267854c74a022022fc7d13723e32480af20cf1f48f93a28440420d1f224c712d12d093484bf1422569d83989b89d3449095e1a22bc9699e26e738478af142089047aba80a82738aea7620ea6839d5d1422a5250a11012a52d07911a25428429c791d429450a022f239ca909b12b5cc3b8c21431d53b4e4c728c34447cc111f3344e92714625e25e1d48707513f494a115717c1ec8f0a712f1d42689d4b421c4792625a202a696328a28a9581d48d4e51f31c136808c9046936b784da5e18e8f84bc9f98e0f68f83d8979369b9251dc56856982738a98272aa8aba4a4842652d1d44dc90af26386393a5783989b07b2bc11a738a08f69b8528b75844984d8ae925184969410a30c2808459264acc703098ea2849815c77126ab92d2acbf09b04e93626e5588b1dc22caf15d15e4e4282ad9ce8089312516754c4e9454b4cf2cd23))))))
(br 133
(br 103
(k 9 16 0x4bc17e87a6615225e82a2e4849386d91b0cb344414a28a556cc494520a409112b42d45691729e4188b8e72ae8d854ac2568abaa631d7f0ad0b331c49cae873a3661456d2129445cbca8a24e55d053242d4614524b52ccae8970ab0ca25aa295214d2043a89d484d74f40b50c71dd6707756d4927a51493ace54c28a97966968598b3a5e9d855c4b8ee0772d459a92a782cc770db1331dcb50a914536d2d35c0c949c4596628a15aa993e166639ce15614627a8d8970a7a9259d3314943ca90ab0b30bea92329524884cd21294cb49434c5244cd1725a4445bcd32b434cc71462a627668a4a28230a44445d754f42952d0cb41412d1ccae98e2a6518974942cd453242a654899a2e6b84d91716a27626cd1054a662b4cb18e14627cd343d37073a6e4ec5150f0b32924ec6583ba6e8d89d86382d559524e70a932d2707314a31c6b8b30b30a559cc91b696856d4129e1ce9b8cb48d010cb052d171962ac730a34dc338559ae9982ca9f92132c9714125a36c909a60b62d423c558a0946658968d225c2a5ab12d1a228c2d4db5952708084f8a559c6485288127a1d4b34b44b56531c1d42ac9396a242528d50d14dc27cc71ae88a261861ae5989714a20a25c9395a1562424b829639a3659840887a762a69f86ba7a274484ab22cb509385f8ab2cc8b0a49665ac528459928d86487325c8784582048b1cd6312744c13f5148b48ca9054956156a99171666684089ba2e2946684fa4214a4b84b8b354cd312307d10148cab0d121e23c808e644c44c9190f22427c5a9a630c54d3d10113d564a28a2a9a25a3257113a524b331d1f)
(br 115
(k 9 22 0x930bf50c9993724e11e559050f215a9e8a314a6589e9ae07747cd5192334354b5045a3e089525272465f952080a7e548152498549962ad3f47c92ae214923e28c96865a4654ace0e6053ac650c32c9347ca08a1a6e4cc196a48ac93a9395228a9192a09b9121124dd1b2a4929235741825486a9aea9825c938a332c47849c9d27c28d5d07554c6b824e9ba9209a29e3aa4a4f409d12a56825cad1d449d3d5251f0bca6e15a8f847cad2664b43aae24f53f3040f20ea53ca354cc905ad271ac998359d628c4997e59855860a3e1562cc5bcbf13332c9f1534f41165f89f0cb47d630d517eaa86a8b31d424c5a86a95222c11e46d3d15353c449822fcd71532361d44e8a53252109319222c13a2b4cb0cb24ca90ad29c49c6484088f1924f427c64a8a4b880916354b308f9964f423e498750d71929e96613a354a70539d69b98213d1aa27a4096623e4989b09b35cb519a2365fa2e16622423c9b0a396a9e8a38a909b92551c4dd235746704d8eab889e89e8eab185483c8a32f227e3596604dc6b28c8d0fa2645497e284c909184492d24c2a4cb47c5189b43c54c4989d054a864482c649a3e28cbf0a99561d5370930a3224cb0a9a4a4d93e0b349c9e89bab659c2baa094928a5f9430a4a4e2fd2d21e2b64dc9ea2e27e54c24d4928649c2244e8934b51f404c7)
(br 107
(k 9 17 0x1251610a75145592112d12d5148f8d6648930ca11f24a6496628a0b62922ac690ee47c6b1125f86591f2542acd502f82f96643ccb0b327c3245994e0d5484ab0951272cc4588d86711625687a2e14e6d8958ad484c30d51412566482f9665493a03aa360ea938ce1aa36ca992e1aa1aa4788fa36458ab13d0d63989691108b484a709f28e36c4093a5a8a986d88b1523489b91f32c4dd110a0a424986a855d531575846aa5a28e54d1f11f165494971211aa25c9352c4b48fac622e36c4dc4a93e53c274a2a5e2fd330b312d1062fc8b0bf26e88827c8b47c186348db2224b84b84b8a493eb084191e2929b996938a985a91f0692a459a920db25d110a911f2cccb46c36c18693a5609e13a9688914e47c514cb126548a492e8798222247c2de39861204284a788b0b327c4985994e0b32b4ab12f30c5f8b783995a2ba539829585386581cca724cc109330c5f83b84aa3e4b4b305995a2fc990810e64f86183a96650a2e1562cc27d17117256b785995352c292a594e5a8a982796a24c56a42102484508930ab54c9734c2ac508b34ac979112424942549f1372cc254ab0b304a895a5e4f46711653942ae83a8408ee5a81d45088891f4dcb356cc357c4aabea18ab91e4dc2244452b1363252f29c3049f12f0479a69e8a4a6e5a83252f13e47c448932ac29c4a89311216a4da1e39823e5991129229c9914526e4a8c205f2ac5bcb32744dca18a4a3e2860ab926a9a3e46c5f9374f41d45089e94e9284d9431494f4224bf4bc9708992e089aa64e86b1131aa449562265f8a10ab26e2fcb316328e5385a9612822924b45088f23e9e8a725661a4e0b625e17eb390f1a43b84f55325e44cab95628413a27c53a5a284db12d2cc324408598d6102398a9a8e8f8408928ca5146a895040a4e4f99606543c932a4c7)
(br 109
(k 8 15 0x12f27446c5094325d3f08da42a78a1a8a08092ea2a5e0a130c8f1454b40a925d3f18227425d4f09723ccb0d34ad170928ae2cc51423649495a924b4a919429458c4fccb25a5491e15293849d49122444b52fc13a5394514513a1cc4ba7e4f8a284e8a2a4a60819692982a784e9862d413e4cc93a92089515251262d4bf054ca49020a9305450c327430c30c9d49c9f4ad0f12f25a49c91861a7e12d0a125a97896a7e9e89f50c0ee92888a865f89e99627a2ce91a0209f17c2a430ca70a717c16c9f0a926d3f22e2be4fd270538ee1ac48c9b4bc0fa2845aa924945255d2ce14aa2826c50a92a982d5655550f04446b50c1849309b48cbf4ac19240495896a4612e4f95213e5a8a092d2563169ea5e13e24cbf44cc7)
(br 117
(k 8 14 0xc3055ade9f93e14e34c0d552c9094e559a22a4274a289d95929c9b96609f4849706713e0a752429cad27a618a515225c27c4b96a3244b45094909728a8f8a494e13a9b85689691f5553d2cd1702a5471dc9092511b0599a29b88da4224222c929560a95254547c2b29ba5a15646d112fc29c9b94325e47c574bf1371662421429ea3e23e5a93f2beae8a113a25c47cb514aa3823e59942186538a55fc2d44d8d15c47508911f50c6885582d91e8989f94e2264d89297e4f814a8992d26c4b49f11e11e4bcb3059a5e9284e83a9424b53713d24a2742cd550b31d41dca547c2a4bf3241422928f953143565371454bca089ba7a24c5051325a25a57523404c7)
(br 101
(k 9 16 0x40a2e4dc9989d2ae2a49f83689fa922de909570b4a3e292998a793327e47d3d14523627c4793d5041dc9ea428b92504793f26616669a2e9b92e12208b8b347cd31ccab8a927e29228a27e9ea2e27a9092509f9929b92e28ca70970c92a4528274972b425cc109730c62c4fd5f133246a78a79371aa5184b859a7a2c6af8ab2461929b91e24a5249f29c27e1494dcb32c64f8c31068fa4e0775245251708949c498771465484144a9824e8a512d292514ad095946146548d34dc9f095946618524c122e3446191e09f5242924a86489f126548cd4ac24a408a913a4dc6a9a21052ce958d50c35545253725a49d1729d0f09f1920d128c9118213e56826e51aba18424cd324e14a4b8528893349509f14a28a12e528ca0d626e5195611729449cab46c18c294a31271468785290644c2252323ca92fc1524eca2a3e14144d271492269f8938894dc2c693a4a068a3e4fc204969252925388919a1664aaaa294608ea09609d48c55a7e27e50d5f0a493e5dcafa6e0a327d270a194a24cbf0671563025bc548cd24c14a9e8ea1264e8399122c634c9f0ab1662948747d2b02749f4dc9584f84fab2a1923054937256518a113a20a24a4dca31270ae4a94e4089589292b50c9b93f29a528828a2a3e4b45f9268782a4930ada4e50ca694515f2ce968a0a565283a8a528449d23404c7)
(k 8 14 0x14e4f81cc5594529c27d3713c52c0a49669b8d552ca719c1662d4a70533348d88f1dc4dc59953256b78808ad1823346195325c184524a292d1269586a93747c11e8f853a6e254d111b484bf0418cd2b45091f25a3a83a90e2943096630c30408352cc119c5989729c24c4dc9e94e1dc1dc5390e5a8b584b8ee47c5292d1265fa2e0c328a4dca71253344dc4dc9694e5a853839a6e4785bcaea924441852d2fd0f09904f91f1423a84f4755549721e23e605010a523e9584dc4ac9093d47d8113743c97827a95a3e2b627d2f17f4dc4dc95aaa23e808a4a1e23e24c29c9f12b43c80a8ac98e612a24c1ac8095611e4f84f97e17e52859d2b23e25a5351312e508358968ea59ade12523c236479494dcb784eca757c51d2b05093e8b82ce2ce45a56a392324a2b29b97e28a4449b9250b3125285490ad89f27a5388f4ed2f08094e4dc295251492fd0f574c7)))))))
(br 128
(br 139
(k 9 16 0x4ec9930cb55642bd1b25618649c9590618635c51c51d372766989616a5986396a28412caf15a698b31ce1a667ad60960963a8d532c1f45d4aa8ea564be88d2ca2669f8618cf4ec930b515512b21c508d50c729cc3196236548ba2862ca8d92b27e0ea30cb1a760cd1d4978a917e9989598e2744ad8509d554db0cb18615a2cce7059a5e25e4cc879866d82fccb0d72cc16e9593b25e6d95225617e4bd1b18632c598e723e2369b98e1494ac6591f29625c9b93b34d450c70c715e2d28d85152b32c9992f0d32b29b8898d329667a0e15e15346cb713352434d650d351c658c914924cd7145186186a989398e4dce713332a59415e998a528a4e8a196f2669784b91e14a614ba85092f28635d6528a554c70a515d0a1624951495142d2979875942a54b46cdb4f43545a822d470a932c6483994b24cb29ae1571dc638398398d534c4b8a92bc48cae8a912e4cc930c34ec5145149d1aa31ccb41c4cc4ac3388f0af55c49b2a12aba832ca92aea28638af28ab28ca865aca0d61642895e5140be999262ca2bd3b294db0599962d42bc4a85797e9184e8ad047aa6274b530c1365993d25e4dc50cc331ce75040d72d4d316628a32c618ca2a616a26e47d5534cb28a50d722c4dca90bf1662dc34cad2b22954513712a668e626650c9195e15e32c919130af36c8f0d70951662d4d31966a86589e88b44c6d85993d14e24c30c4f4db5cd2b0d749c678b695548c2565086992639d5331d39)
(br 145
(k 8 13 0x6385984e8a531c2dc638952a4254c339c39c5195e18e2ac578b70c7294eb052a1e6d86a8a914636c6989933c0ee6d8af1962ea44ccf0a9256256cc86392a19eae95313b36d0704998e2fc9d8cb0a92bceb056d532cc152b19271554fcae84a8a51125f98e1862cc518254d5574a5852955296574a9434e750434c67851c979b60ea36d5543c07343cd32d41cca59d611613a9f82a54d0ea5542cc5f96a6389795514a13ab8941434e74b434455ab654cd09596141642aca95f41d695819450a9a638b32945342fa534c759c958be9a2d295d0a98638d324c53b0a4a8a98254a9a0e638cb13f07514e47cc73ac574a99ceaa8618931960b366412251b0a574e712a256254599a66a85589510710729d5536d39)
(k 9 18 0x127059a360a946cc70ab0af2dd3704992713ea495e51c3a4ab12730c6589f4ac4cc95a7e83827e5289f92a5d429e958cb2aea2a364e4db25a1ae28c5fa6641c19a6da564993724e10d18e6b8db24e9686d99e1654b45293325649caa8d532d130a4a4e4cc759cea085f8c31262ad1f12711b24e44c49c67a5a24e73a8247d53013f5cd3344c5c52d11b4dc73a821495050721e1568fa9a15328a12686a3e21e958b30b51669b91b12b12b44c8d91f16614543c44937434b706595244c14a28a548c343c93a1a3445999e14729e8d94504aac26142dc61a8a236a4865a9e55425aa791e2720a52a52d18689a1e6d8a482756114b27aa28d50d114a8d99615628a43c5189713a5b8c336d070254539a2a2865a1a145345070d121a46caf0c911f32d3f11f4dc4dcb70e91b64f52b25a75865847ccb4fc6188f88f9334fcb31271968686192743c969ce9d83b8c305a9451928d8b735c9581566384b4ab434d70869ae4acc313617e59a2615e1454ad7f2e6256b3811a5497ea488f14935c35c6189596e1aea78508cf2cc1524b97e29e4ac5944a92b4f4a88b2a9257a3614a5d44e49e9424ec1525289d4b42949d831d0f4b45085b8eab2a266d81426d91f31c2546da561b64d86d92728c1868f9332ac332b293b44d0712709b26614e86886a9661859a76738578d10b330c14a3b8b51465941dca915e5f8a998e0b331c31cc30a54ac514c90ab17e2bc274b316a29a1d57525a18eb29a28f82a54127217e31d2d16747d133ad2f)))
(br 103
(br 131
(k 8 15 0x6d8c946c594cd13d1b647849cdb3a430c9e8db59c28c74851ace999130a385493743422d2146ce704ed1b36c4e4c72260c25d42a4d516a908ad8909aa1b6b28a3a8a86a820a59a219a868c309f21e3249c98e9d8d347c46c47cb38618db4353b1636b446d950b3851a1a9d96f10d4cca99795f42a623c28e51963434b3a76b2858d6519651c898af18634d5949431c4342d4c730c2425389f4cc274578d32aca58699362765183993b14634cb99b621e89a5e26e2a69c85aa9a2b22a6a896d29a6894515b5041264ecc70c759d5d0b515a116a38c94845bc659470e92ce9d9b615215292857883294234ac8af057a4a3a89294a5b42356109d534a0992106a28a8861a8a1ce978a2a7687a1a9180f228a549962d42e699a7648c7306b9474cc485232725789d93931c24c24cc70d732d1312336c4f42bc751aa35c30cb5133282b28488d75151b0a4ac64e42968f95a16a2b4a292628e4e4af34d17)
(br 115
(k 8 15 0x11f08691614b22d1f26e548274b311625d2710d28c4350f08ba7a43c9291f0b354c2d52118e434c315b2bc4888f93a2a69396625c4989395611f0814f4b312e12e938930b32ac8795216616655a4216649453d53242518515170b347c4f52130d330a30c747c4dc438bf25e2765185e53756c19c638af1465c4aea9e598e909c93f2cca282ccc714652d534941d5210a30a53244e90f0c92bc668325451aa548648cd13a29454a8e86a4603b96a6b8c90ab27a13d35c28c4597e1026589352435c102a49968f8a3a42548828568c34f42b4cb09b4dd1708909b1f44791f31c17e548a38a92ac5281cca932443c54c519ae294af4351b)
(k 9 15 0x5845053727a4bc10245cad10622e4f84f92e9085686aa2e22e4fae20d52cc505370d54856711712127c4ecb35744b451ca50994e44ec5596a6384fa1a0e62bc354a90b326624c4489115a1aa51422d05274cb0399961962cca90b3039a6e505732bd1b088a365a82d51b0734ccc30b30b32d41cd1712e5742752121a0734b4194cb126494a90a0a1a08144496a4251a266b88289988f2de2a4d7274c5899a8a25e5153b18e9e8a3852a820eaa4863a8a868598bf04897e16a1525792e4cc575731dc889ae0b353c5f8d73253d1650890c951435d650ea294504914f4cb0bf166141274d74351b13b13b32c6ba4a14f324325251255ccb3a4622e2dc504d716f4bccb21a4844851127a4bc59d3b24a4b8584cb0a94b41ae4b91125a4ea4e15225e6b88892224c9d85953b51d1b05596a4b4529a60a912f27c24ca55942a53d0b2a7e4e49393d2ac1255949ea76a38bc841ace5a98e899b623614615ead91b1a636d250414af15aa49961d228e9982a46d9d2a28d52fc1b6929ae0a90ad9451cd1732c13e8b9a654c9d85244bc7d15e8d8d71964da6e6893715e4fc6a86893a0d14149d93e1a2619531491a28d8d312323663a3e1962464993b0ada7e1614e55326e30aa693b4b5130af0d736c1ae6da6630c5651305794a6985286a8b094a89852a6e0a532d450e90a544c66a3e152045a5a6595ead8578a95253b0a2a5a54c9d937099936ad82fc97aca2754945c224b096d0cb534534a52ba2b632c8fa8a544294518969522bc8f8cb495234350f)))
(br 143
(br 83
(k 9 16 0x29218658cc74ec4e4b19161054ed2b08693e9b895820c2d82daca27464a7628a919861862ac4bc18697ac69594912b0aca8a5256327a52d1712b51c2ad2134d07166266266a589e8a494b58c64a7628a91827c4dd3b43c8285ba462ac8b9a66580e699a9627c4686b0812dcd30f620c34c8b0c724c34ca59660c14cc699868b852c4bcc70c712f58cd310529659a2e2ad2b35c27c4ec5589f4fc59861881242434324a90cb24c558286a5a662b2658a1a765992e48c12643459a9648c559161862a50f39c52c5ed430c32662a427416c9f27263828aa593d274d109d4ac2744ad6f18ec78ac89c92b51430d3d2cc2aa2749508d52c1e4b3434544545750bf93e6155927a9083da6e9d86189c8a94fc10eb39710d54b42b5453442442a5474345145fa56918a489c863a7a5245b16621c2aa6389748431c9d0d127a59c255492420d152c9d93e0c327443a56b784ec95a922ce52d391552a2909aa8886a85687313e24ccb0a58a94cca397314524c919822424dcd31731061269589d15948c48d37242638b78a59aa48c344a28c712a2d89703d92a31c4f84a94527a25c812742b4a3a426181d41d49355430d2b28a2345153909528a4f84089c92a6a89593d294b345ceb)
(br 73
(k 9 17 0x4e5110610a296e2de698e6059a8a54d4b22c284c71654e431ca945c5784f50525cd70a2a764e42d47710d2dc31c5b8bf20a959470d321a2a4d722615a35ccb43c9594315e56c9f93312e8b88b886917256a2895a924f4909a646c514ab0a289eaca8b95932c4354d08b9a6a389e84a93d1d227a9591b13d32cc74ed0709ca7e43431d2b1070b325c1d451c831491665552b1921aa4ad210e94e4c708320e2ac648ad16615f31caf23d3b0468f20b3234951d24849f0d5166155524156a3a4228e9584e47716632d3f31c18e29269a764789c93d2421a24b93f2bd110c10a916a4793d10e1861524f89e9664e8608b31a616630c9f51423c549392bc0ea2a41a4b5594234598a9624274908f627227a5a8b3256618b287513a4f98e8b9d614b4fc35482a6613a16e6386391b27e484b515a29622c63966618a392125a15a35d3f2725580a15153d18e8b94d13312e22c6a8c74448d92332c28a4b49c8514c32d632d3d45c294548ab4844444595156427d4d0c348ca383a92104f284c73ace7)
(k 9 16 0x1aa638970830a93056339c918ad1ae4ac51431d3d0ab0b1902738d5524958b1a422ca1166b88345c2ac22e4089739c87ab21564848ba0a1ce919961172b443caf10d2942a64ad0f29625cb71562462bc978a292f1634ac8b9212dc4ac56956839a622e0ab2468691727a22e27d2134d130579821964f8e70af4bc2b4ab2462565f855821caf14a548a293e354688971a6a380a654a8e2943a92b13e639d6648ad13e30c4ecaf1212b25b8aa89f2d2a688705486192e2b2418649563a53b31ca3861a5e196918598999134bc64865859a960e69985c4cb44c22c639868b863855a362bd4735c1492969d8b493e658d72268786b822d211212549f84ba2e6185590611725455a6648c4f85a8a1030d470ce9d95627aa192331c25c414730731ac4a92730425cd504192e61a6648c30c8b08331cb313d08bae2a595f2364cc22e9eaca14344449d335644854d04f88b4844f51718e828598a494325c27c8312722c16613e548409564198e12125d3309e92e6182dd5512243c734ec22c63a46659ce0ac96644441ca3956324444cb27c16a4f8ab08f30ce70b516628e618a50cb186418ab01e4b33445a8c708330c9f15a22e1a2a2861a4231cc925c1552cce714a192558444959662925598e308608d112e32c438aa9ce1ce25c4ac9f15a6184ec9793e559231cc27c6382429d89f13b45c9592331c5286595e4184f4a53244acb30b32b4a93ac9d)))
(br 153
(br 83
(k 8 18 0xab4346aa4e4fc1dd231235dc2de3344f8ada5e8693720e4ac5992134c6b84e86721e28619a9593d2424dcd314b41c4dc8697e0af56cb30579ae15525caf8bf15e6187b1aa27c1ec6184eaca27d0f32d170cb12a61a7a30d451aa17e9b87b13e20c41c9321e2bd170cb48c1aa909462ac15e8b93d25e599ce24651c4dc0f69b949242274af28a15e12a2bc9d28a9e89b93d4fc2bc9fa1a13a43428a959664849f45c4dc91895a8e5f88b9ce13f15a8b89093e4e41dc27d171174fd471172ca86863d3b27e9292b41ceb05848109e84a92e5792f2564e84b44b95e4bc5fa1a8b88ba462acdb)
(k 9 19 0x22e22e8686695e51c4145f96e22613f2fd1b14721e578434af12b11b2446490f28a5fa2e6d832459a2e2565b8bf32c4342bcb719625c2565993e21a899d621a32c3245aa2e48c5185795613e16a4b9860af22e25ceb29e43cb709c90d2bc3b90f12e69815e959492542d6959474349f82350d45c4f97e8385f82f89f1a62fc57a2e15245c698d51462bd2109f89750451a2622e44d472222aa514b295329a3550f35c46c4e445d1b2422aca9a7a15e22e618a31962ac2a51b29e2fc4f90f246839ce10d2bc9092b16b2769f89390d2564849f09713d2425785792a12e4fa2e22e2dd2305990d44c57cb744c598c3107484518658b31864b8898771669783b8cb49c484af0cb05596e2bc7716630d1b50412616e2f883136282598e616630d2f0c327c26c254cb2bc2bc4fa4e8b9ae0cb45c25cc31260aca926594541d0f0b294546c0b9a365a9ae5152f12f15e5b9230d749c50c19d1303ba562e22444a9962565995e4bc29250415c578b74fc7303995e2d9272966ba2e0e60ee4b93e0b71491dc93859d1127d2b12b53c49c2bc4f8e68682a4af26c0aaa2e869964b8978608c3146a49ae0975351343cdb01664b9371373249585c47b32caf25e8b85484f4750c32b49b8be246a782a4cb2565792f2dc07912a41454a562566588892d44d1727c2a44b85495e0e92b65785792a5142dcb9a7e8b82bca90af186a488b9a24349fa7615e97a0e7581466b88b9669e81ae61a7a43ca1a921463ac6ba9e27c22e49cb31462bc6ba6e26e1dc3a54914649c4fd3d29e1464f854a1e6582dcc304ba7e8b90f15e1922dca9065a424f89095628d0739c9d))
(k 9 16 0x18e45d0f24213b43d37246698879864ac15e95869a8a16ea788f0c712e4ac5552729286849d49242a19b61261a6a18458db48c34ca30d32ac4fc64a761a651490a5612f34c92869a464ecc341c43c18643c57a1a2a49fa467384e450c49a9e2721434852b2bc4849f25a638b98aba469f8b396e0a32465b8c74dc43430c9684fa965252b27248434d3745c242959450c3434559372fc1b6618a32424e44853728627695a0e758222638db2762dd2b26e4bc34c28a6985995e958af9452ca1029599609751419295864a86484c714525e4782d5611a612ea2a966d84bc889a656c3d89b1969b8b78cb39c48414a9091e5142cd372722ae57d2b3ad171210db4ec18e95895a8a52c478a1a4225e9ba2e1862766d8cb49d071210caa42af8b2a7e13f24e2f830d2723c49c898c32566382f84191e27e23ccb46d170b71965785ad4915297831c8f0a398e5bc6ba5e25e4fc4bc50d3f2a45154b0e608f5549706194312f31c3f49c59c9581cd2b5cc12eb0a8657a2e0b70b751c8f24e618c916623c518ab14731c4acb74bc1654bcc928e0735cd2b0b349caf46cdb12127e15e9d84ed551411272bd2b12115f4ad1712114a6498e1929782a432c95292a086191b51c1cc32ca92968b9ae186484292638a4a4e9782852f4fcdb41c27e2de1924b8b32929798e2a631c505214dc538324a926e5785b85488296e1f8978c717c2226394e25e57a562564bc90a0e16e1412dc5f05496e978418a919263852cc314b4fca714512a4bc970c91061426189308d2ccaf0c905b9923986192e3023029b89095b25d550d152c2b4504c92a48f45ceb0b322e14345ccb0cb1274ed2113b4dc2b4649d60c91462bd2114330d0711729219275a5e1922dc484c30c319232c499474fc1ae8ba5e152578604c912e49c56c9b92751cc746ce72753d)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000040014000000000000000000000000001, 0x1010100010b0128010000000000000000000000000) :=
(br 172
(br 92
(br 121
(br 95
(k 8 16 0x7b08f2ec47c47d2527a6983d98223e2c4af04b8fa04525cb10af07d454991260931323b9aa0da24c5505522428ca50b194e12329c36a2a13f1dc69a160a3132858c60ab14a3b9172ec4990a8684948522e4fcf50872bc21d1f0c610a3da2a1174548689a0bb21ca290d5949a8214bb2942145387ba3e5b8484928fa0e71f46514e449521254bc9f892a8a4dc4cd111550bb22e9b88ba2649447c73951085aa25a8299763054311f14a4dcaba5e90811f42d211f48a8b10f22a53105482a9761e51f09a39c1f49794a44449a1a0f543c89917029c5aaa25d9330bb43c17660ad624a558539d68f849843d7347c98a2a9a93e12122e1aa8694526a4cd571355949e85155105d8895444ca6a4c426aad8ab2dc9ea3e1625942143caa24f5250a712542c5d8b13d42ec9893d444d1)
(br 143
(k 9 18 0x54c2ecf50f540c9f854cb322e9e840a4209f05b1ea4c8ca2d49e8bb4d40f2538b11dc4544085a86d0fa27427c811124f53f1512624f50305daaa6b51708a8ee4f41651e47a94e0d621c991943685390203cae64f8770aa1b44091213e1dc538b70f52cc9d4d44d44e86d11226a13a3e88b1942744d4891027a85b8f5116aa84f8f5126204b5484c105da1e4ec544b308aaa29085790f40cd512111745414e32a6a1b44543b8891f422a2253b354929521aa29c29c6188b2ec4e8539128683b9450811175cc7aa4222c4f43d5214fc4841ac908ee9a89291708f16ea781dcb10572246d14f29c40a1a35226a1dc5443c90211225e7aa424f4a707b156578588a743d0334c0da4e8791024b89396a21c818a91165990f1453dc1512d4b31522744294e1020f6274266aa96504f0d64cd351f44bc8127c2244f89d29c24c85042b1619c1b49d21c28aa99ee1022243e83d96a274428a723cbb04e92e13a214a711612e4f85384e91e214bb30c10216a9e92129c878b10b13dcd30589a609734c6b15b2ca2249d95222c2a4ab2dcd1)
(k 9 16 0x1150c145c4ec8ba5e9e829d154c4a888b9ee43423c4fc4552f242aa897a1a26698a1a98a1e21a689330e740c9089a9ea21a2bd170d126222e81a7a53873897897a7a8b9311ee59ab611711743c478e756c57a4a10f4c415e8193f45455439d3d48c48d1711511522e9ea6a15522a98a2225e1a288859a6a4ccf5029cd34547393525e45d0d087a1a1a68b8b34954f0bb24e21e08b10d43c9d10f2ecc31a64b8594d327627cf712f1ee45caf0c110d30ce7043a1e0bb3d4c31173dc3dc819a61ee578e723c45c4bd0b1762fa8a85da4e2bc7b96625e0934d4868989a287888a4e0c14f497a2e1ce4bc9388b276908688c31ce9294ea185985989994e42d1710b08f45cbb0a71ea9782ed1727c4448b8b110d22e8584393a18213ea894f13a24297976738264a713a21c2242949d13524aa8976222998699628789984f94e434878699625b82ed0f3dd370970c12dc2c49a89396e6182c49a9868789785453543c438ab92522e4dc9393e5d81a29d90f11e53cbb0d154c9f9170852dc24cb33dd13)))
(br 135
(br 105
(k 8 15 0x928ee28a5894eae836a9e9d88fa4a30c10a575231232ec8b1154bc4ed174340a74ec8ba2a9f845424ca3434434892040ee27449a1a09945c6d05da3e45a6a1814949a844af21121367b93510b11a5bca75443dc8584387326a1ec47ade4e844892aa2ae84947723e2bcb108113a13a4687b1625d9a212d21a4d48913a14e24cc788513b604978ad93b2bc888f54544c43d51511556c96898a76a389a96f15b4542744ed151ec4ecc347c4448a8f512d4948fa16638454af12f2624d43b91f12356ca393a26a15e3c88724c30c5784988728a4e8a52ec23c8fa1608350c8f85da266788389a8d122e5796211e30c8b83589921667841ccf4bc42c4dd2f20e4388390b24c22cb129d03)
(k 9 18 0x9b04da6e4e89314503da6a4e90b47c23e8593522451c24d7909326a8f8a390b274a740c24d130518a99261269891725e8182bc4ea064d827d131171ac53a7648c85a2a13721a50c8993a25a8f97912d4c49a9152ec48c9d84cc4d515584a8a2613e4e8b15cc51cf513555445451ca88b14c48f0359ea1ea5388f12d3451f11523e8689890d26c43447cbc9614d49da0e8181ad1f42cc30a324650c9d8870448b14951722626e4bc8f91554c4989891f0a34ec2c6928a9a5a8584389f44cc71172bc25a1369fa2645cb73dc028d374b459ca1a4a4c50b16e2164982dca34ccf70b144c6197e1330534d48689924c18e8aa5e2462a64bc21cbf2149b84d8bf0468d53dc5888720d430a621a12f214d126a2d5130851024d48ba661062a25f85fa8607727425a9793e24d131ecbb010a2648b344264c71432ed2309b14e34428aa19161163451f1cc4b44b53f14c50c9890685831c3449d47cb084ea0e4944ec6888990731c5312545c5150d05d9a213e9a91721a1a28988f89d27644c44d1531d8709d13f13a4f85389d31c8b87aa6a27686a5e6184d51316762c1155451328abc8969ea5b4455610a756c14e9aa862161ec4cc4cd6144c4155b17310b195431a29885d90b0a18852ec20a4c55722c1710b0d14149a87e1164d43446b1063386886a56b2869a90b2da2a29889aa5a3da3e08f93a2bc7b08722c9d847d3549ca389aa464bd0740ccf0c715b28c47c91a9614e47d3b26623e29c2a429d170a743523060a3e999760c730c2ed0d26c26263844a4a24a8ba161311515cc4154f26a53898a861864d90740ce7))
(br 93
(br 129
(k 9 16 0xc329e14e14e13e2f83b91e6180f6a89864b88b47c1562352f14e5784b91f18222629c29d1f2be6184695e0f530c9f45c2ac4bcaf1350972269783d8930971dd1f096a7a57a2e69827a4ec674bc4b424d7f23c4f896a9e0a74b44b57f47c4ec96aaa13b0be27c27d2f19c5184b46d10647a8e26226a9697908d14a9e8aa27a0be4bc9d8a526a969150871862768ba8a0a50be968b3a8a8f821d3d1434d49889ba0aab82d8491550923d8854849d12f03691e48c3d88359c2fa26eaa93a4d4b293d12427c9e92f4ed6331c3d45b4999111174d49792750c1ac82a621274f4a183da2e31a4854f08d3d4b30b10a78fa4bc6896623d0d099896aca2ce8aa5e41429ebfa6a2ce4bc99a762a24bc9e841a62a38c593b13b50c4cd6745d13484a29474bcd12621a29e8595515aca19350771a250c7d18d1471f54f15131a99859cd330e27a9188345c58c17d2d13a5a89685486d07b3453d21a4844153114f0f69a9168f99e16a0852d49991715e9b857ab60b314621ca8a6ea789e88b8caa18598aaa662d49e8854c450c8314f22e4d86194f4344dc4dd2f2864c4868af29ce7)
(k 9 19 0x8f11f2162269792e126126868859a222cbf15e1860ee9288126a0ce59842a2e21a2ae21a10e2fc8990a158468810fc4dca78a626e3db0e24e434344a9a6e5584ed1f11f4c4a194f48427a6193316a21a5952514327a6382a92d13a6889693745d2f0b1a1a2a440a8a8599e12f2d4458ae89d91f4542628a92d54c48c4ed5344c29c5188f0b554d0b31c4dc9892722626249491a7612312d54d3d2860810f52515124e98a1647c979a217e1569b93125a2bc4dd0514349c8f8929310894dc11e4689293e1aa6894f44c634b6a3e22623cb10b51a2a9a7626251c9394f286113494a7a7685892a5e9088f8918a29025945288750c4490a2c5251454b42bc8988f23e53d3b0931029e8478b28af50c11a67a760ae58ab61a6978918a1a8a276978ce2463d45151f0892bc44c9f08d4ec47c7d12660a2e7b81628693125a23e435251ee23e9784951f4853b22211f10a29c578c34ec58c618f6106083204a7186608608c354d1704f5051456651711757420a27c5f8aaa2e608a31252ac2992f484352b19551ea53c45d3d24a9aa6622e18290845cbf25eaa8515172668f89791f0a3544ada1a1521254349b14e1dc408a351d230518b50a66394f14e4cc57c51ca197e12530450cbf59ca785994347d211272664843052d28a8b89284b4a72fc14d4f22e86a167383b88522a0409a285a4e18e91885847a46829110f716731d1312504096a3dcc726630c3dc8984297e444579a2a98418d12262cd1f0e70859ce2bd251254dc898b9a3e09d42c14c8d14a1823d92309f2aca703d89325e42844a4a554d109d0ee61a4218e0a742c515232fc29d2709f17e544579a211e0ee8f986868999550bf47c9782049f12e24d134d425c24c8f88f9ce23e4b8ce0d61068f88f8ee4282747712626cc10908f747ca70c121a4943d93e1372342253b16a1122a88108d4943dc850da4784691f26e2c4af45ceb))
(br 79
(k 9 16 0x938f74cc39d1713b41c1827ba2608b13a23e4998e12531ca30bf24a4c4739ee12d1ce6385491627422ca196a6784588f90731cc342c47c3d408b4d57913f6a51f08ba86898b988b4c44556112f41ccf13520e23e8a90d1734c4c340c41429c30d1f40c0f22d4a705a8d547c9301ca3e4e9d61d658850c7b07d0f4275450a611a9784ecc728653d0342c47c2fceb05310e63a2a24a2864dd0b1172cc3ad15117182899eeaa8518298a324e13641c518a598639c4998e8589786389a926838b123e8989791f1361731ea8f90730c47d510c726e8584c4c739c5884bd5122a9d90b53c4554322e22a8382c42646b4d482886a1618652d2f47c4eca193120e9088389722e8999e8184c413296a7e50c9389ba4a1828b85f8989ce90a161ea979ee11729c29c3451112145c40d2f47c31c6183c9a24542dd1320e23e5393a08b22a9093125a4988b86d2c40d66188b0b50ca1b44e87208b8d62c46d13a4c89792513f4b44fc8fa62c5882854982aba1614b2624fc97a1647c8b9ee75afe0e704497e454a313621a5588b1868591719e44c29c6190726e11241c53a961868589b885a5e1825390726c29ce71161ce558af098a2612d53c9882da2641d3b23e0b547c539072accf40c24e5f913068a164cc9312d276458639152264d8739132ac50c3051345cf70f70a72345883b93a0b24c88b0908ca4b4868538ee47c3391211f10644c9894319422650d8b22a4bc8d08b1a2448d6143414225131ee1162d431ca91ac42ca32044844c56f12e12e23ea5a5e28a8686084d1463544e95216e354519432ae20d27157146355030b71aa8a8f21462641ac89873a867b88a92510b45c890c7274216359862c46d3ad47)
(k 9 18 0x9d9230c726c559ee30c1ee47c678b144c13689a2e1a214327ab2aba839a643447c45c9798e2ba458bf07babac7850cc720e47d7b0a722a18230d1759c44c578bf286c2831d1323e2fc83a7e27644c30c5fa461268f889a2e86861863a7e47c48cbf15e4bc1b4ab344eb0eb0eb43441cc339c47c638454c714e41c9b091a5e5188b0c74ec4ec6995e15e5585588f92623e8b9d61627384550730c44c44ca791734c578a710e15649844cab30c4594308f28641c89a7667a062662466388b90713d42cd31172767b82dc699ee30c31c61853a167391e0ab3dc30d071ce1ee41c938989ce85873a6a5f84789191f31d0308fa0634c26669a0e3dcaf08993210a234a713630c23e818859ee49c3388198e5a831d1f11345c45d03125266839a61a641c8b95724e27a6391609b0f220e588e75cc908588638f2618871ee2ea4549a8b14c49d0a1a6a4ec9193322e39c8395e6788b84488fa7a22e8a93b31c23e274589a62fd1308b85f92e69a160d35941a68b8d547c45d2317e1261268b89d91a6388f8bf30c4848691742ceb08b91f22a638af10e42c5b8b10a730c57cbf49c47c4e88908d4f45882aa1673848c8face24644d531ce18e9d84784e92628a3048d1620d3514670c71a64088a88d2145ba2e7baaa1ee0cf44cc724e47c31c9391f3ac3dd5313b41c7382fc519ee49d0b1071531ce639520d515e2fceb0eb31c1ea898858932fca78af3dc1a6899231866782a53124a7383d5331236748f92541d2112318e24e8587382c5230892169397e2bc30c498530ce6389da0e75855a261ce67a1a10a27626d1312d1a6858c315e14b34c85a0e10753c1f8338d31868f84995e75a2e10ea598e18e3588b0cf29c11e29c4c98e3553b08b12e5889b14611a24c318872bc4b49891f34c1aa5a95642c132868a727a41ce70af22e1ce63863a3e28c29cab3ad0351c83)))))
(br 84
(br 121
(br 138
(k 9 16 0xfa0baaa88f94f09192f43493859555a90b544c598af10627c4d99a4ec434bf02e8ee27ca2996928899230cb45c9992724ab088697305f9534d466a3e57436c86a4abc85f83e95613a4085f92a14e478408830a723cb704513a0fa3c85907d1031b6538ca4f85389524c176a9a4a9883c4b795328a4340ba8fa4a5f85388996a2bcd50ab0db27c2bc5593a24ccb15b15b47c1742291732c1751310d53cb721439c304a705794e494b310f24a2ac4f9960b71f4205251aa1ee4988753c23c24ca715e21c65a8615632cbf07d0ab2fc5782ed5b0cd4bd170cb126538d54342fc7b85aa1e19692a260879267387390d2dc39c870814bc4ccab099a8a5bc9f089176a989a93316a6a85b8ab08a92a3e26826a56d0d45c8794327e26a9d892857ae642c45c9b434c5886a8656ca797e9793324e0cb4d45f8b524a1b62ed2f44c51493854d554fc4fd3b17321a5e42ec5cc7b03b982358cb43c224cd1696a5350bf4951f59428a204558408652745847d15e6085d85d873162a9847d655144cc8f95629cbf0b10935145b8af09d27c494588450fa478ab32cf5)
(br 78
(k 8 15 0x1212624789b94e2cc44c1128fa2e0899165b89b07722e26c539761366da1e16622e8f84388a22c194a70fc47c5393e6085d85994e6a8878969415fc25a4849aafe4cc8f85b9128b84f8328960f24094e07943c5547aa3e204529125151721a11f45d4f2625056913103ea1e9690d16128a26a86a2e1ce9089984f8fa22e8589094e9b9131dc13547ca714f4cc47d2122612a5546a9354c4a091749c14a8f88fa4e0ae3b90d2ca4599606636c0450a25891e21d0f05d8fa36c9f12e2ac5984c8bb29cd1)
(br 88
(k 8 14 0x1f55507d4dcf51450cb43c9f91707d1125ba3e29e45d1303e9ea07d3d59d2da07d3d55528a2e68993734454c0bf43d5326e398448921125140baa28f222e4891e2265587d4941aa89823d2545c4954f2864dd4112526e0e68791f27e7a8952aa23ea99251f455854d251b421e369aa9886888b9ea44c8f8494790ee2e836a620ba22c951251ea254890290a526e0ae7a85a4947d4841744bc40ccb1f432c8191608b494494890d11e4250af1b41f40ee658af4941e4d10d4112528bf06a34545045d471dc51cbf23e4a8448a51321e44a86d3550d)
(k 9 16 0x55456c56ca99ea1eaaa9610f51aaa7a5a1aaa186552d434435410852163dd3106b15e3d442c8794521a4d4928b729c10d43c7ba4642c8992621a0d621a538cb43c42ccd12621a5ba3e10f24a488f50ca2420ce868f7214bb0a7065a6a4949091321a4f8438cb1aa8589b91311f17e3595624a44c49ca72dc2dc2145b8e61dc2fcab08521c244558b717422c21a4fac61165b8c11ee1e2438fa10d2dc1dc9f194bb1131134c43dd2109a8ee3551f24c4d5e41768b856d17216276ae82ed17065a2e858f74dc44cab23e28e2ba5d8a5a1686857855a164cc8faa69289311f21c5b86b1b61768181ad374fc36d2543c5548f88f10f1762b6a391f1ee92a2e2e62a65da2628e25e28e5f97617685a1a26e11e2ac2ad0d17327cbb0bb21c2ec45d252264342ec5ba3e3582ac6b1768589297b23e2c28190d29c3445a91324c4d4b443445c8190d10a5385fa1623e2fcbb51417e44cbb05b94e14e658af17e10e122359761061dc5392e8f88980d63ba1e47d371aa2ac8b9ee9aaca14e27e0c143c73a069b91305ba6e26e528529ea8b86588b97e156688a99172dc2dcf50bb3551f1170bf25e49c879132ec2dc4f8a508ba6e4085f8b711645d4510f35455a3e2264dc6a9ee9a88990b5042ac505131172161162f25ba26a997d04d4d147c674be96d2aa8b82e94e3dd3748416e8f890885aa61ea438a51b64789a90b11f1632ed174dc54c22cbb51442c7b91f2ac40a4a08b045a7e116879a25b82089f11e1a2368af2ec2ec2ac5b9a21768b8970929762ad470b729cbf43489))))
(br 135
(br 109
(k 7 13 0x26c5f867826c2993a9988b1a26585f8a38a39624cc514cf32c595530a9aca53d2d12314f266a995e92827458a5a2c6928818a98b59362752d42c54ccf12f24a7b892857a5a9984bc859334b45797e12d42c678b11054c49a899a4a65a6e2762244fc9da6224c4e82fd352c45d849a8e24e9a8cf1352dc4d93a13a988f126e9986593349409b196b399e5bd2d44c24aa384bd5526a495151ee24d07)
(br 101
(k 8 16 0x22652d3522a26a29e3451f0d54cd3b12551c14e9293523e918828275310d129e31a8e26241448c98a3e4547b14f11323e998b12465948aa6a81828e96a6e454a193545c51447c47d1525a4c4a708f92d262639331f423e4b49a93b29d0d09fa4647c8b04ea1a53ca1a2e73840d3713322e26e68a5a53c554589ea17ea1899a9a16227c594a292d2c611abc98e28a20c39a2e928274a194f4cc22ea2a4a8a89f8c393f1151623d5031155e45f89fa9e538408a516224e4f858a7e2fd3318718eae8aea4a09f25a478c70b12aa4e8589aa13a3d9a298a1626a4c43991524624d1f0bf4c44d52d29c4fc27478a6625a4cd371f44fc4dd335744eca193125a4592504c48fa765e44d52322c4ec61d3525a0675144a8d526a4544ea46538a29434950d1432625144c4a28a62c23e847d6b24645a062ca26e968b2945173254ae83d92e9a89aa622ca858b2a0a123435253442ca4550d13751450d2545ccf)
(k 9 14 0xa302247b26ca18688478da9b89b22696976132498a390b12f43482827446a8e9893529c26452c9a92f29ca28b522e48d1509385aaa69a85ad2d42c4d45d843a5a2352347d0315b18e0fa1acc74ec3d88b44c4d8af1372fc2de4d93712331c4189b8891252864c48a98e5189342c1629a94725e1a21ea9a8b3aae9189193b2868f91713725e4d431d4314348d25098aba4ec9aa2a1912c2a994f11f0d69a92511326a42c9189da62688a393b29e8ba5a5d9ee10e1ac5149b886a763b89b17e50c2ae1625b85f1431432c49b2ec2b69694e2fc83a460929332ed2d0ae8a34c413a5da1a9d84952d26c8f88a8b52624cc9344c1574945149ba5ab3892a864c41a298a7613a1e245a3e8584e9161f431ca707b1165a9331a28f82bc8b43429c45a0e44c4d43c53111208534445a1a41ca31330d127422c438d10d12241dd331351ad1f2ed0333c14e5d90b10b2662ed31131176a18a992313f42c9985d9168f84c49b059d2328ca708b47ca1a1a0a394e22a6389a99e86a060b1182818cf41ce7)))
(br 93
(br 123
(k 9 14 0x9393b13b156978db09da7a2ba92892a3e918a18c12155b23c579062a63d4e70c72a68f85991f2b6af8bf08f27a11e2bd5b13d2fca18a188f1612fcf515725a8fa468b9370a709daba4553d08522a988bc89d8688ee2bc604a74dd2112327650c48c6d8af1414ec1b63455d5953749427ab395b28654d1711728622c928d147d0502acc71f431c4790626e6885744ec6d33c1b4aaaa61562dc83126a0859d2d14129e5bd2129aaf8ae8b99372aa9093124ea385588f03ba76678ae8b317eaf868a3e17e33d5348c48c5748a9554ec29e40a5a09f2051f08124c17c4f8cf17e98a6a10619e47d23127554968418d625a2a69190257c54c6397e8ba260e760c4995313d1ea2c231d252fc53ca713114f3d4b302ad2d2622a67a97e1534f44f5272cc20cab8b353d671230bf494ab873a42a18494c9aba286ab8a3a5a1ce91893aa69b85553b26e2764dc851372045056508b9029689292d3d422c494d12420eeaea620be4c49344d0b)
(br 117
(k 7 12 0x8f83b88313e26c47c9e91e8b83b92516e298438850f66387745c23cb706b27c9d1330770d61943546d31c4ed1734445c2e82dc5f23e1ac1ac9f08f36c22447c8521c4093a538a388fa464cc48d0307b2067389289ba069785bca9a7a12151c9ea6e49486a2e578b5)
(br 115
(k 8 13 0x12126a8f9822bd332a60fa8688f858d1f484969310af4cd3b11f4bc49c868af0b192147c57a661274cd534542aa1126a53d4cc2a6b3a3e53a3e6590222cb30cf4cca9a3e3b857a8653c2c4f54ec58cd495327a33a112aaa669b85892f4351713d05fa7a8b8969451174cd1f11718e47d4f09d50c9b8ad8a791616617d2f22e1634bcbf15e25e2fca74346549aa629194f2a62fc558c74c44cd4316b12153c53a3e2a659d3d0a1a3e1820b2a2a7a8b89192722e47c50498a5a53c2c49d0bf29c684419168684c52d1563053742c1823e9172b66789ea5e1aaa78af286116869372cc2bc8b94f26c2bc8309f29d03)
(k 9 15 0x434a726e26e8b8908a3a1a21a9b8938a2a668b886917294bf0afa8e04956319c968a551cbf024d4747cafa462c693896a2e17e274ae92d4dcc7045d3b19cab8a28ab8d122e3385fa420ce93a3e14355c54c78a3e4ec8b047a4e1874346722e659370d121a4843454f11f22c4853322e4e8928599020bf45d3d07d22e15640ace1024ed0d12527a988929332629ba5a6784f853a6e0a727cafa4e13e51c8591747c12714e3d93348c27d4709d1474dd172bc48c2949aa9e1968a8458a29662a6a78b092342c8a891a2e9e849c1b54723c53c8a96608f1a2a7a5e868688938d127453c9d8d119c5a898a6630e49d2d13b45d1314722ea183e8a7ace9e92328e41421c6a86a8f6b382fa8a6889989225a5a84155728e9690526a514aba461ac9388722c48d1747ccf09191eb18498874b458c9691236859467ac62248f91a21441428ea093759491a9e96979098aae8a8b2ac63e89696a10b2044149f29c5944d46722a4b44ec2488f4f5170484d129e20827c12d5f45c6b20a0be1dc1f48f0d620c1251721c0d64147d2624f4555170930571f51306b20d4109f29c9d31d0308312728a5393d16610a5face9694329e13731c538b355c5742c65f88351ca79ea24c24a25e20d3b50c58c2cc214bf4b42cc9995e50d6713d53c2bc48c999452fc23cb313d53cf516311e48c2fd3313b2cd3745c07b2bc8b850c8d26e9782f90221c49ca793e5385381eca731c53ca1a2e18e42c918af4dc8f40c4b417d37097a7a5b84f88b51c21496a4e17e1614f4a391e5bd1709891524a4f44ed2f19c49824d3d4b427c4793a6382749290a10e2cc1948f10a96858c6707d4b41f49d1352250308f24ccf44cdb))))
(br 79
(br 133
(k 8 19 0x3349b841cc123e4945a8f72ac6d83dcb53442d42d48694616a8185a9b625a4d89283e8772d4ab33c23e45c5b1ce10349d3703e9a21a21f42050d28c9f9032ac117194c107d2749732c4cc484434cf28c50ceb14e26628c828609d6448448cf25c2ac2254521a4587388baca3d4f702294523c5286d1e2434b11311ea28ca187a92f24ab2842a1a24e4fc4349732d152fc4c423e269031ea3589b8e723e2868199e25a32c7aa4a24a3e8b523e5145852d0393446b11f33caa82fc7a86515326c1f4cb494689451356510711e3445842c2a08fa344cb27411e26cd116a49826cb0a8605590a3e8cb1262763d46b44c1ce2d91e053555070f50f53dcbf45447c969630ae9ce1348182ad2522a658851f40e47a9a22fe24c65a2e22643454c6581f4cb28d251130fa8b88b89347c1969b9a2a3824c3e8f509c494db102aa91209316c4bc9b94b40c16ca388a91aa18bf29cc7)
(k 9 16 0x2988f354b71827b824d3b19e6389b00faa089da6a6389a96a354609ee5587b855c9a92d23e7b9565f89884153347c86829d1f4ec4cd1713324e29d430c114d4709d2ad2122e4953314e1215048b92726a44d1508ba6649c22eb3a2a28e86a7624e2c6998af33c2c69d8578974cd1f41ccb0a722a47c08f225172c422e658ab09b07d22e4eca0912a388f92614e26447d172764e821c3593a112a389308d29d1531c45c224c711657848547131454539ce26628641c8f1154c411e6686b0f60fa45a3e1320fa639170ab2d51310711647ca716320a0fa9a89a94122c5391732ccf40c1ea978224af4dc31c67851cc74550324e141060a867b89b90327e53d474849d845460a063d52f0f70a32a64bd151629284548519640d2741c1165890312531c13232c5ba2a4e89385897e99893055a060d626c4488a91e638d113b49440cb5059cab26e6585597e26d3333d1336c22645cf70cb1ac3dcb10f724c514818f729c50c4348bae644c8189d9268f847c47c792744d497af223e45c9308694e2756506593a2d4b109d22e4bc57a2a10a4cc47cd50854548909391f22a4cd071824bc455310c7494899eeaa8899171ee1a21823b8bf47c3dd255c41162d4818a74c429c8f8d115545c41531226909450811560a547c409124cc45ca74942765388fa2e22e498368792c50d0989ee2bc15645cf75844e840ca72251551ceb))
(br 65
(k 9 17 0x42c2bceb1b619a11e8b8d11aa7b84b4bf39c45452d1f0d54cc8a98e8f8a71ec4389303d91514e63863a3e8ba0622a8990b0cb26642c8997e0b110329c21a8fa763d907066a3e4988704693a2bc5984e99611a588539828b88b8bf13a859d613a29c5885fa4e13aa78538b141c45c5f90742cdb02c4cb13a938b7047d173041f4cb17e598999462bc274c712123e45c6384ba1a4c4eb0c11aa13a63a06738838939b61b631ca9a2e2768f85ba6622a20447cc109d1022fd1748c0d66389b1d618e598bf44c44cd50d111e2fc6aa167baaa07b982a78b70971163ac819960be32ce711302649d4547b8be29cc70eb1531968b9071ce22e40ca716e8f813a918669261ee8998e41c5588a86394e48c8990716225a48cf736c28d0b0c72167386d8b121639ccb23c32c1569388b14e8191f22e1965b88b8cb31c40c639171a222e659d620e7b95e1171626d9131413ac52c6588f9d6858868af10b1d6588c72667381948b22422e6389090b226559ee5fa8e22e13d2cd2309344c6590b20628e48c558a31ee22e898a3883a3e39c7b98e1624f47b87ba2a6d855a1623e42ccb23c2c47b84795316e898358868ce3dd0b22e14e63850c7b9621569988694e738938c736cbf08f98e12648c438b728e8391712314e22e8194739c2ccf72bd63)
(br 72
(k 9 18 0xf744ca292d10b49423e2bd3511f4fca792511f24a7ba2a0a740c22caf902919054fcc089f95e23ea286aa5a81899a266784597e12d4cc19440c4d15e4b53f36c2665788f835a069f9d612647c57885a5a354f74f41d6598858579b627e7586d92d1ac2c4892fc2fc2fce71b65a8598af0db2fcd11aa0c62341cc47a161626d82c4951ec428589aa12e4988132c24c688d525a26e738db15e7baaa1330bf42ce722621636d072061132ac578b326a36cf711f3541267b90b23e6883b88f0e729c13f42d2720e24e6d8739165f88f95e65822c8b90b47ca09431654148a859d350b0ace96a261272664ed1515e83845cf719644c85a4a0814fc5cc93829d7347c2cc5a902818859ee57440c85a0a24a899074f4cf58c36c688e70b1091ace50c8385589347d031614549288190724a26e6d95e6784b49291333c858e71790ba1b42ac892c42c51732c1962ac5188b42c838cf051a1a2ac434cb39c2bc7b93f3ac19c9e88b15e4b4db2fd47)
(k 8 16 0x11520e10728cf704d8679560fa5b87a97e7ba260d126c45822c51a1a73813a5289926c518a192647cc714e858254ab08b1ce1a25588f9aa26c5396230428250d0b19e22655817cd147c23ca794345c26ca714f4ec48c9331d0321a738a719e4f49993125a49441d2525a24ab18478bf48c4998e1552ce919314fc9989742c4fd2708b0d124ab19431ce8f84fc4785897e25d0b16e898858931622dc6784998e2bd1704e8678af2c4d105599e31c7d08d10233ca7067a4647c8b0a50af11633c8d1452c51711705729c55a16819960a727a6793706394e4dd2f1430a1a4a1964c4a1a462c65f98e18e9ba1649c23c415371267b8608b117e4bc8aa0e11e31c11e6394e15e2469e89332c4b44dd3d040a7a24ccb0a726e1968a9eaaa82c467a46928af8658b118e578cf50c27a81a0e8b85589320620621692917162479331161824b9270468fa24a6392f16a2de5899e10a1626596e16233cbf44cdb)))))))
(br 76
(br 128
(br 136
(k 6 12 0x23c5994348c2ba9196f62ca988b9334dc3d447c950c721a52a9a1a29789192f1d48f83d10a6889521aaa927097aa631c918d2aaa8a817ea996a1a69b9030bf43430c3690d27551)
(br 138
(k 7 16 0x67a1a3329a9811a64d4731462443690d54c1f42e95625412a559030e71ee2fc23c7908f07347cd354cb504d45d6044886d12aa284d49eb0226a604650ba2546049331c164164c72140bf2bd0d1a626a5a886986055b029a88531c30c2d4cf18e23e578b140c47cb33541f46386d81dd351f4c293d10a12444813e618c71b69a8ca08f9171dc9e96623e1f4c31b58121a4e80e634c23c7954c47cab2d4369450c3274f5)
(br 134
(k 7 13 0xd145cdb0bf30c296619e61b663861a063a849cbf2953512a25e39c3cd3535431c2343681dcd12744512aa28664c719e2dc5754d0538931e4758294bf16e3cd1f0a716e4ea8a4282154526a1b42fc28a538b731c7912728c1e68f91724e5782bd3511a5144d4d51241273ac61a6a514910af54565)
(k 9 18 0x8196aae8850c735444c27e9ba2e09d49d0b09f8db3d4578ada2e99845d330c733a15e42a4e8188b857a4e2c65ecb78f71674fd65031d171a2ceaea97849ce710a1175bcf5061aaa818738a18d33d481aba91b320da12766481a2622641d5d10348c21430cd50bf594d11371375951724445cae84916f16715d45d370d29a297aca049575230c71a65996758ccf0bf3dc5793307aabaa796f48c5bc81a2e55d814f44bcb28688429b615e81a4643d5108191326ec08c718142c97a9a266286638ce93d2744ecd310309d30c8b8b349c4f449c9d42c87a8a47c117554a1a7622e578a29260c341ca188b94e8185f861a4e89831d171031b6878638ab44d2f09d9272066a875a8a1a640d370d1175332939562061d64b84bb32638aaade8f87b843cc71a61262468197f2de6189996f2ae544af17e83826e91a061862bd0f4bc13a514ad8ee30c5f92712731d1706a89798e34d0317e5bc2dc4fa7689813b25cd31ee25e27c4b9d63cc28a4b9863b8b78b7a0e3dd530d318e18e2b6698eb1dc1dca9a0e2250301e50330c7593b0a73cc5589104518e3559949d1f67440c2ae52cc70ee18e2cd031032744dd4545c28a8b8a798e878b78819732babb8819774dc67831c9316a2bc41d031666a88189305b4dc3b89d15e58843c930878e65795722e40cc30ab92640ca7aa691858858a0607334c5ccab0cf18e818b99d61f8838a9a062ac40c838ab22c34c67a760871dceb17e61833cb513a0cf2d4578b734c688bf1ac1e654c8b08b40c206a89564cc34c7ba7609630c9d9d64ba3ec0859814e6188b1a69189195e162898a297e246598a2a2e13a11669a3e3c85bb0219e12e5f88989d2cc6d0619032745b8d50d333c493d535))))
(br 104
(br 121
(k 8 15 0x9f11f0974d48893a42c9f2cc4947527a5149288f92e598853dc494cd0b113327c4dcf736c13a12e9381e49d47c47cf72cc4289b9a65383dcb328c01943eaa2494369664b88b19a8f95613b34c668b327a24a45d5b10f53c2c48b855a3e9b851a264442c451a1a5b85580da5892e8b847a1e28a23e8b90b26a49ca192522243447c88a1e5388696e6181d44b9d626e23c4b9a621e3d4a308924a28a3290a0a342c5889323e868478ab10a434cd075444bf)
(k 9 17 0x428d506527433c75096a169293d0899ee31c3dcbf2060c740c7b91e11327469a2e19e494a094322e49c99a0e22e20e40cc308f8a740caf10b2fc4949e99e1462bc1d4b30af414f7245631250b783aa666da2e09798e18e538db07530d3d40c494eb093a7a5883acb31a621a41c47986057434478d52fc2065392531d0b09fa6a1532164dc7534c2a63a8b340c26a31c868ea75a3eaa85892713745c8384e8b1097a5a04e8eeb88654d4225253ac8285f83998e4cc55a0e8f8b18db1631b68999e16543418e428810ca23e3ac638ea22458a4a3d423e4349b8ca55418e538bf21419444a4a96a160d544c7a94320e25a4bc9da3e2262268f93711f41483a6a2c62ca1e4c70b315ea89452e22c5253dc42c1952d4449f0ea2bc8694e4d88331c7b8869b60a731c9d0af27c2bc8394604e8ee1f44198e41cab0db10331c7b99a13a23e21a27a63a161d68b85794336c1228687540ca70ab44c27427e8690329d0710710347c28d1322e67986125116514868ab18683845ca736c53c28d072267b96e19e4b412e32a4a63424a3aca708523e858cf085a4a7b8428d521a96aa224e1aa8692523e2bc4948f90d4b48907a8da5146aa7a21611e1b6578ab8af435251aa1d634cc71134f4888ea5f84946691e24a55855a7a0f2a283a8f52741b4d51451aa2a21e475434b151c27416529cc71131ee47cb712710a5f88fb1a1372266393a16547c89986968368368d3514b1053aca225050d523e1052768f9375145150d10d2bd51034c7715e7b87b90d36c44c9b9432f215e6199e1a644d3304e99e3dcf50a70cf5ac4ecd30d344c34c8b47d352223021b616e31cd359447c31d0b19e5386988f96e16e42ca719ea88868b298e5186990b0a333cc31511a6266448679b657834c790af1a63a81dc731b4b14950f))
(br 188
(br 134
(k 8 16 0x4943a8e72c451c918db11f294538722823aa1626a4986691214539c494af2c4bf0b12cc0eb0ea6696219a8f96e0793ac25e47cbf16e7985b9b68a89d04493e274878498830ea2244ea8e10f2751531c47c5f8544bf26a8a9aa092aa21d50b12f1515149a94e0fa15e4a840d351d4929622a22a2668af45420e4d489a2a25e2c489a3e4e98610f15e978878db16321eab84190f39c3c51f2229184290f23e44513051507226a393513527c48d1f0a71072c50f40c4945156342ccf)
(k 9 14 0x10b2262dd1320e4f44bc818e72551523e2a642c33cc74944bc36c97a4a8784a84f49558d11047c8b16e9e9e6063aaa9186052312358d3d1234944dd0511f10b555110aba063ac9f92713d0c719e8195148c31c6da8a10524e42c899b610b31c67aa692a8e025d532cc6da7a206515230a9a3e2e691a2a494f361449c19e89a224bc9b850d454544bc8884bd153cc36d4726e10740c2ccf306d36c302a398e9189b8559e693a7a18e10b51c3cc9f39c42841c4f885182ab8f336c36ca29ea92aba1ce31c9f89f8859b624a63a4624a09d3d463a2639d2f0c714f25e679331ce42d0321e062ca710b28e67a065bd3d13d31ca6a3e2162a618e2c50347c87a8a29e2269f95728a18244c3d440cf34f52f24a0e74f4819132ae998698f70a9a7a515030d325425e52c3131c48caa94b4fd1f4544bc4bd1302cd2f2aa51d0309d44c51caaa1622633c73a663cd3d0c72aa2aaa989fa7a13d54c4cd152cd1f4457107ba6e0db09d1566984f9ee898879e67a84ea0a22631c6da0e20e8a84fd1316543c3dcf5036d1531d0724c1ee898c3062c970775bd1308b43cd305792e49c1ac9505593e6184b91615e49cb33cc56c698ab41c2aa3b859a2a28a939d68f848d07050d0f41d1510f20e29e63a2649c44c44d0f13355445489a86a9883a8a1551e69ea6e0f624c5585a9160d6578b315b1162fe55845ae22a64190f34c75862ca9ac65fc879862a6aa84f8a70d52cc668af3cd1f40d35))
(br 200
(br 68
(k 7 11 0x638db2161b61b623eaaa0e42c8312506390b1d55545c156608b140c408ab15345c5944298e9289291f51445c5bcbfa1640d2d12555455a3e414a18f512d23e1828185b9ea898759134948ba6a4f82048f899a269695d1b60f745c4ccdb4944a8999a631d0724a5b8bf19e31c91a3e0d341c8194618e30424cb744c5545951315e6da6a87827c334578bf47d351b611f2dc538b10f53045fa2e14e1a62bd1f40cf3)
(br 44
(k 8 14 0x9689a86652d2224f90f1e61d62dc874d51f13544c31d250ea5a89322229ca285aa5a23e5fa161433ac21d0f12542c8985752558c45c899e624a6d9ee11343c45c10e8fa1e9a9412c64441b6c395325e9299e0a5244858678cd1d50d59443c2060cd1d6538cf27d1f09f44d35085aa69289791f28641c0ee29c579b692ac617e4b487843ccf47d0d0206334774d49f89aaa68f866a1a79aa20d52069a8838a99b624454c638db614818938e725e48c88abab18608a28c11aa0eaaa881a3e3c52d5c424e8582cd4545c6d83c4a740c3c46a86a9ce45c930731172042cc8f1aa36cf73cd3d)
(k 9 16 0x7a4f418e435350f34f4888ea1744f40e69a93d2bc4587a9825889318227424d3512a13a3690d1d420e4e90a0ea214a893d1742cc2e96509b0f4174a510d1ce9289693d26a6a88690a4887a84d8298c11663a8519062543d0f52742742750b0d613a304f71ea1823a84ea7a228668f505f16e9e8cf174810589aa30ac689d1063d433c4e90a27a275551241d11f20613a868998b723e3dd130f72c42cc2dc59a2610f31d25162a782152d26c23e1ee1e92643431d2d24a25a4949a90d16c888639ce5f8228390da1b62cc493d47d0af13a24a5442750b09d5c49982741a6bf9ee33c75a6a434c691147c9f04ea8a21a20d411654b44886d90b1ee3a8cca4a21a14e33d035441ee31d5327e1ce59848a069eac60d60951a6275352068f88f92d3d44d44d4bf44c13a9aa0a4445c454d3549447c4ea1a8783dcb70f73546183587ba7a2543a889a6a222539821860d65990d11336c9d3cc6511720636c638c311125430c51a1a13a4346b1255740b4a163aae224acc83a88f98e1061066387d27447cd54d44f49509d16286aaa28a3549284e98e2261131f5732ce49431d072aa113595430b598e24e9d88b47d3507b98e5143e8b11353555d03aa3e3d48892a12618628ccf0c31064ea1a8782cc9d20613a5594509d3544949a94513a3558502bd0347c589251531aa5bd3d5c42c44e90b43430c5892a28a24a558d510b4355d3cc41)))
(br 68
(k 9 18 0x3dc7385fa1a36c8188f98e26a45c818a30cd4342acc713a678434bf11531c5884296e11531c11f4d4c740c85881a1a0b76642c88f8c74d4eb049ccd4349a9b63aaaa23e18e34d1511f45c3ac8fa0e1a613529cc740c4548f9ce24e44cdb10d22636c6142ac89a1a9a889a4a6789793720e2868b86083e956899ee1370db31c55a4a0da9689509d43431c9690d2050b025a8188ba0a69a3e42c9b8cea0e18e36d0d051a1a21a818f544c34c4ec8f92d1ea2bcc110533442a4ab1826e3a8818fa275351994946144aa2a1d647d0d0cd42d5527c40c9393728a28a918a79170af4f493a2a15e22e66889917304127304c728a2aca98da065304678cd205250678cd286928db226454c14ec4986a90a02fd0b604609174948998e26e738609ea40c16748c9bb021b431c8186d12445ccd08d0f51b63a9829eaba20e19e8b88fa0636c454c711720648c6da6e2665051308988f8e742cc716536d2566433433c8395e19a7381d4b73ac6a88584299a25c579130eb36cbf03a8d519a22636ad213636c490458ce20c5193a63a1aa3842d170d30368a54940e649c594b4c76642aa494c712d304810b695545496a7e0af0596644bd5728a929b60ab9b69289298e24aa2aba25a18eaaa0628a4a83dd9d0af59c4ec6d9034dc34c7b8cf50c4cc6750347c4cd130cf3d447c638f56a419ea98d318e92a6a0a733c36caf0752c46a89a91533444cbf4350f08f23e09b8853344fa2e2548696e0f52dcdb14e08fa1a669622ac6a89689fa2a14e0ee5b8af45c26a7a93f25426a538a315e2ad031b66088a83353522a4949f06512a23d1708f36c2144b8a30af3350d2fcf3)
(br 212
(br 44
(k 8 16 0x4b44b50d06382d5994dc81a5a44430466a3e2bcc729c35a2e36c67a4a16a9a8f10c719a868574182aea2e9290322208ba6e44caa91f66481a5a3c433478a6a17e31c66a1a3aaca0479b65742269a96621e9fa6e0a333c33ccd13530c85a1a1862cc60a0630a47c8693525a2d4f15442cc45cf31b61a60d351d0b0b311729cf30a730a6d8f704092267a6e040a3e32a24ec289babaa398230a20c4912d554c710712640c31d1f11f10b2d4cf11f3cc40c799550db4d4a73c53d0c288187989347c3aaaa0b33c463a7a0ea8988b8db4942ccf530447c47d551131b647d2526a18e9e833cf13d4b50a315e15e4fca743515)
(k 9 17 0x4f53509a98e27a9b8f1102254d308126a254c308998e41c31d1543447c8a90b2d440c5799a12a11e5a86996e08f44c839860b136c4a97e26e5c478823d5d36c30c8115d23e8186d861a0e3ac1b63b88b33c42c16c579d65fa1a1113c436c61a1a4a8ea13a21a53c8991109d5044bd3d24a1034351f2ba3a98ea382fc5a85a2041f49d0c30c62044d4b31d422d353c4398ab1661862fd0d1372944084096a1e845cb51661862cd3521a3284e8b319e36922092abab29511622ca2767b81d4f12c535058aca0cf4d45790b24a3aa1a3d44dc9a9034b41032cd130a710d2cd2d078a6a08a1d50d13531c82a3e26a23e4b4d30b299e86a6e0c319e9aa0e1e24dc45c89a6a7a93a0db206a8a224f85742fd3504a96a57481aa29b8f10174f14d4b10f126a8a89b830d3529c4793a09d36c89903047d0312a48d070ca618bf43447c29d35031454274cf1ee494c743c33445cbf10d1d430c5f85f9661e24dd030cd4350b11f16613745d2501d4773341223b97e868a092a0ba2ba3aa7a3d4b10c321a22e25a4d50d2fca709e986186818db21a2cc9d3cc27a22244c36d3d27492ae24dc11f2745398e9a88b8b888a8fa63822c47c7d31c9b8ea18e4dc1d55d36c1f49551c19e47c818ab24ab882294720e08893a22a3e6389e92a574186554c74d48303a8598619064eaaa21618e618e70952bc31cb70b10c71623a97ea382bc63a8e083a8e41877274cf4344dc554c71250d319e36d3712a3e836d371ac4d48a90326e8f82bc36cb72745f83e96286a1e0a747cb794f0ab44c92855afa2ba4d45ba6e0b31b62c53712a09e3a88522a5f82c4bf16e47d0d3cc41))
(k 8 17 0x10d26a17e47c9126613529cc1048a1a858be834d351b6ce8f52da7b89a9550946789a90749485917304829412224b4b69550cf2066c50d1d423e929032226058506a90d1d58d04dd1321e9a96d0b34944dcc284d53712d15ea9a4a6d8c2a7e11f19e9aa060cf2bc3ac67848ccf1e69299a11648c6192d24a85a1aa8883879a2e2de514639ee29c47d3f0d51e29a87987ba26598418a71e6555030c2a062066784dd0334c738f314718e7ba7611320eb18b194e2c67b87510719e3dd470f73cc29d5536c1e21e62cd376144944b5ad54c182334a72a61e25984b8f12aa354b55c50b4f42e23cc45ca9a7631c29c54cb336c302354f34d432aa295342d3d11f1bd3046c57538a6055505a83d571305ad49451424cc1047d6333c788789352fc6a8c72d424e678759261ea7b94518e354b3085982216788639aa494a7067aa647c6a95ec283346388527c0c70c4429865381e666a7636caf43515)))))))
(br 60
(br 128
(br 152
(k 8 19 0x66858a6e1a63345b8951f46383e827cb715e2ccd318e4e8ba843c8fb3a134b122c19619644c8598e4586393a4cca50c713e21a4684f8f64998e246be84989f2cc798e740c31d0d1b65284f9a619610a6399e13a5b8bf05ba1a4dc638852aa2065299a26a25e8696253881840d0f1662062069a98e1534d52708198e8f93a2aa6682297d1232262dc3d50f15349c23c5ba3e14e4d93a4a98611e4dc4dd030cf05f99923c3dd5d2cc40c8b067a0639c5f93e2fa4aaa60bf4dc4e89b95334c458678bf2cc33d034d44fc296aa8a595727e47da55c49e840c91ae2ba88188193627d5d09d11620649a6a1132dc27a888f624c9531cb5)
(br 136
(k 7 12 0x274d28af8e70eb0d540c6b4c715534a68a5e2c2266a98a9a7e12a3456f13f31d231330679a2d28b1b0a9b8638818e73555d4f4254d5354c30fa29d230a74dc3352f0d54cc2bc979864dc999661954f53f13736c8693a16e21a5988699627e5f94a04a96623ec2aa6246ae96aa884589193d30c4f42dc91a7e68868a6e095275330c72954d)
(br 138
(k 8 15 0x2354545c4792f36cb58c7a9e57432c69a2e2cd0d1453d416e5382dca713336c4f87396621a3e996097206514cb0cb2bc32cb745c9d015e818622e215e599531149d2ba1b640c275450b154c27cb34d466447c58ae25748f14511f40c6d95309d23cae91a6188b8a71621f44f406b1d49d4d4c319e28a5f95d2442dc2dc9f0478a996e1885ba2e6192a17e2bc2bc598b745c23c6d92325e12a86965095234a704a88f5c4c31452e2434b13341628184e8c32cc869aa2a613a4f81a69a8452749506193a39c67a060c32464d49d2cc12a8189f93e1865991e12f40c9f8598934d440c9f354b5)
(k 9 17 0xd142c19685a7e24e575131134cc41c5788998e39c57c5754542c18e938d14dc2bd3340c0b3344d51861036542cd852d4b895d1ab0b32ba161254c2830dbd354aeace555031032ba2cd3b0b093740cb79512a6575730c41a23986790740cf548c2bc6392328a09d515032ba1955bcb284a8b118e16e4e8a55146b44a8a50d15956149c1ea1715149d57cc597309d554654a2ade16ea9a6614540c206478b74fc39d334dd170a58618839969d8e71e62cd2705286196213aaaa4e2cd0313b2d404f99683a4e36c24e618cb40c59a660951a64aa0e3ac458e61aa54d4b07326e6d829439c7d1ccc706a94639c61861996938b30738cf0af32cd514e54c2d53703e94e2ccc740d230d309f15e206514cb09e9062c26590716129cc314510332cd31452dc1667989d9a62b665ade4e85784a9a640d370b506716e32c7d0ad8cb40c6b07a93d40cb307b15d4f54331d170d517e2dc3d4b116a1a62dc25cc32743d56515d24c3d4c70b132c13a618d319e16a63a06898358c30d30d10d456c3d59530c276b9afe39831c5b0d63ac770d118e19430c698c7274275990eb4dc32cd507b27632c75ade1a6678674d126630c45aa64b830c6893a2542fd370cb1666a88998e93831ca996a2cc2cc5398607b2d4cf15314533cb10afa8a6583d8b509732cd540d1f4d45742c46a9164bc354d115d2142cc739030a742c34479a5e13e29c12c2e96624c5b82b85f906528528d122d1f0bf16e39c598669b623e6385f99616226e9d9a619693a2ea28688a514e0d123eb792f0eb49c24d4b05394a818d6116344a5832ce71d693839c8b40d73039c6789347c4e94e1735bc32d652b68b847c9390f67435491344974d50d))))
(br 121
(br 88
(k 8 15 0x4bca3a1a49c9984b8db07745d374942fc9284ba1a2d47aa4224230c9d07d0772744d85984e8ee478f545428d0d27caa8e64347713721a29cdb0a9a424585f88b19a47834ca519aa28458da2666a9120ae8451dc4589d0da8b8b34f42425f4730979374948f1034f41f42ccc32741163d5213541b640c4551448432c8f8af49443c34ca751434c8b14f4fd0d5e444c8f9270ae9b629686a4a2243692d6444b454c8b1030a743575153051d9d334658529a686a4a090a26a989d5548a8618c113a2ba9b9ea9885188993a4f412ead88f1316641d49d1ea22e81aa624abe87a890aea534b29550a316a9683a9554f456cb297d4953708f8bf4b4908b335447c43c4591f09b3344ba4a3550d0a39371142a8f50a717e9e83988f49422d1f08793a43555514d1)
(k 9 17 0xf72cc27d0b0bf28c9105f8ea618519861a63a89723c1d44aa6e1668686189510f5448129c28cb70f709125c3dc2fc751262166193e0c30fa8a96e0ea434af3343348506886514e4f8cb0cd254890619462bcd509e9662bc859450af1172dccd08f8f71121eea996e698499aa27a0d628a7ba2e24c4484bd0d10d254434db13d514a70a312f12a698fa1126a97e5284089293e1371aa5f86989b97e4f8e742c1d457a7a10242d330a993e1372a64fa163551f0b088f9a24848f10f17e39c899aa498688812a609f3346991e13e5f85f9aa081355153dc34c3444851127a49c34c6da0617e2ba688e613d21669868aa240a6e19b344b091e5396a0ea14e9e84c4f5454134f70f722647c4d84b8f512a28c3b8b31364084591210285aa613e08122e8f94e22e454b30a71667aa8a09f12a5a91708b9020ba19440a062542cc3ac5990e254750811ec45cb713313340c26d171ee2065750b27ca74dc10347c20c4da661f49304d454484f71126a9820f72cc2cc2cc8b9ee4cc9f14a28c25c3d8698f523e5a94e14e2048b89513e5b8e70998f7344444b736c14e8f9312bc27c40cb309f2bc6893335410319c7594e25c7382cc6d8ae29e29ce707d27cb712734445493868a7a47c27cb745c4c44d53d0a749c29d1f1174cc4cc6a8a6579961ce45c49c4b5551172aa9a8aaa6648440c4852726a15e9fa626588b89a93f2a645d0f1ce27a93a86053a2e57857a5e23c98ab616e8989a85992154c9f8368b340c1d4f51312048b87a93127c0ea5390f3451f30c9d))
(br 135
(br 109
(k 8 15 0x3dc9291e274a98c713328c57aaa33c5885e49993a5751526a4943054518e658a288a90b23c4b4c72fc196a3858a2a1a24e881a9e0b13444589b33d0d05a85a8fa45ccf16351c1cc67aa60b533c9393a20a18288a6625a7b84b54706893a99a0609f2d42d49b0a9936638cb0aaa62494b10d32fd0b4dc16a588345030cb4549d0b124c31c688bf0852764b4b533c4c4b793509a96eb093717e99a260b151419e588934d42aa4e89a9822c51511551c928979253dd07)
(br 129
(k 8 17 0x4545899a07d20e344a31310a72745851313554c6a86aa3e5a84d50713b4c44ec4ed070d6a191f2bc20e5891f0d525a25a869312bc8b33c05d2c49b94e45c6888f88fa2a13a9896a69824c2629b94e26e2249a85aa3e4f8b134c518af30415e5384ccb127c162688a71ec2542bc2bd0d29c21a579161463e84e9a2678578589354dd1713142c4dc2044c49aa6e5389a9626099611313626a4c51f2d44d54f22e15e6884c4a79372864354714f2ca968b28cf25aad891a3e1312864ec888ae5150b11f4d4a731c4d48a8275610a595724eb993527447ac20a72747aace13a25c52ca72aec58b132c63a621a227c578a590b29c65a3e14613a2624a99e47c51c51a2a2c5130b996509d2a628d552a22f28a91f4d423e9aa8a1454d4b141cc3)
(k 9 20 0xc70528b531c4d89197e899ee0d1068a6a588c728c12a31c932d41f4689361a20c7344a994645c2148b48ccf13b0276a194e9884eca747c4c4bf123276455070a31352751309a92a26a8f84a97e5a99e28a589861452a69a8c70c321a31ca30514c32a64a9174cc30c9b39c1252fd171a228c4c42948b26e24a1b49b12528c2951f31c6184d84e898a86688b394331c30d1f17e0b126c63a6e45ccf42c51461861830c57a3e20e6189396e4ea6626e14e2bc9d33c951629a9250cd57413e2dd3520445827d2514e14e518cf16e27433ca19252bd0d09d16209aa8a6184f946678cd04f99e2c4bf16e13364c33c33c9549c6695e6884e8b112d22a4955b15e8b88b84fa6a2c49b98204e8fa22c48ca71a28f98e1820c59232944fccd29c29c7d093304c716223e618488c71622de49c9d0b1334d11370c74951742ccb01968593a2c53128a15331c589454943dd350a70895144a85a9a219d4ec658934d4494b113727698898a22ae8a2937145575171650cf5750d06394e1965b8c309f13529cc107d13e5889a96a11213e589a218e88813a68a621a292853a1a4284948521a8b8494c718626a54cb50cb45c23e5b8bf4341f49a9172c41ee9d8538c347c9b90b344735bc1122c4d11250cb47d351450aea4a5153745c514594cf24a869312226686589f1854ecb284d5611aa5153f13513641d5309d09d1f44c4b124a868434cb0cb50c5f88689d53d17454d3)))
(br 163
(br 72
(k 8 14 0x30cbf19a3ad0d16a21aae82fccd08691349c9f22c21a3549ea7e2c85a90223e19a868c319e34d530d31d633c738c325433c5f84a94521a42ccb0893dc224eb16f30c1d6408b50cb294868b21862d4608609022224a90d5851705787597e8691336c554186a995d19e9e89e9aa1614f5111112ba9b841cc351416444a5a08399658a1a8186593706796a32c5382a691a063548f95e9e90528a07734c658af49424a47865a164b441cd5117514bf0cb434d1)
(br 51
(k 8 18 0x13312632c538839862ca14e618af1621865a84dcd31961a632c811d660a2e08111e8baba2e252c29e4e9170b22f2664b530a0b24090a08514e928429ee45c42d450b54f55d31c45c45c5b99634c7388baba10a45c5753d31c9513722e5387511230445cb11373dc8286184796283a4a49c2c51304ea2641c92a2a24614e8290b4c45c493a5a6d857826e8b8a72bccb19e20429c8b87d1a6588d509e8cb2748990730c18e4e92a1262c2539311122c28a89e9312c4c111713111747cbc95d29e6387d1312c4a540c1b62062622f2a294a638818c733c5b87597e538758a30a753cb10c75744b424663a8a8b87591f0c742c58a4a8685f93d11127a57821d0319e24c1268f9d619e538db1464e8214c71b633c7b89e8f717e47c52ceb1b649d0b09545cb50b389ea2e5394320e44cc30952dc4f447d3124a11723e4b8a2a069b82754510b4950d12321a42cd52c4d1)
(br 79
(k 9 18 0x16a23c47cd510b28c49c49d0b1ce3dc9d22641c22a618bf51422e4341648698e41d451175c4578858d3146216a297e14644c215311312269096a52867868a3e49c428f542c344a9a3e1ea6d8e70d10214eb31c9d4453128a41c32c578a716a30c30c839d634c41c5b8a517e2d513484484484579272751711714e8684c4b71862625a90d45495011665a1a22e68a8a5886d8889a61b67b8428a311311e698f742c47c30d072262fceb4bc21628ce711323e69890a0e20e51429c8124a75842cb53dc5845554526e26e4488f45c3dc898939132ce32c9b94342c49c30d0b47c39c6592e63822d0713720e7b830ccb42c969b660827441cc329c5286184e96145caf0408b2608b10869624cc8b86094e0c14842150d31c4dcaf22423e909152c25a886847842cb531c4bcd514e5f430436cb54dc31c65a1a9084351f515790cf09b1135f42759931c11553c8996a26c619331eaa985c4b5182222664c758431c8fa6e0c729d0d4c503)
(k 9 16 0x1262149390318c9d09535445c872bc518bf06a99e5b8cd063a0647c34d170d533c21c26c930cf54d130bf36c21ceb0eb1b661853a165a83dcb712a216408c31031032bc63926117584a28c729cc107399e2d42d4d50af32c2546d97e5284b8a28999aa818989254341468688f36c08b2942e84d434890af45c23c54cb510b2264f4d528a4944950d344b115b0a73045889d0cb0a70a53dd5d22247c98849ceb4b4c712f1622d4988ae98213a8a89293120449d2d36c164274638af16233d31137053a7a3557922aaea0623e1d642c8884e99540d3122e1029e92a14624a69885863a2e54c6a9d622e44cf711f1172226392a2264547b90b22e4b4db11f0d519554d3d13d58431c8595311330c58853a5e18e32c53a3e98a06b885889286da2a0a629c4585398e4498218e5289d16a1ea4945bd070c114e2d53709d33c23cbf12510b44c4bd3731c4bc4e93747da913309d09d3d44d9861365a87b93730442cbf08f93a3dc5292509b2d48990b31d3110b1b615e444eb19e116275070d519e14e4e86aa6e0cf29c8598e11f54c53883afa61a06bca4211614e6d88399614619a4597e0418cd14a2750329ccf0654a529cc70a757415e588eb49433c5f8cd0db2c44aa2e86845c34d0b12633c27a4e92124a61834c8f18e4848892a12a5f8b729c10a4e89e86594e21c2549308b33d0309d36c275071ee2249295e1024dc4985791e18e4d89893d24e4e96a0cb2162628191e4f440c75a1a1b633c434cb27442c758cb354b134475))))
(br 79
(br 184
(k 8 13 0x27439d3314f0e74cd3f18e8192f24a1ee8b84d8d122212550c7394529c50c55cf71ce598479432220ea6397e24a554a199609717e29c23ce74c49791753d0b0cb13b5448b86887393a32c4b49796231d0b43408193a13a61a2e998bf0bf4542c45fa1613a63845cd320628c4b8c733c5cc45d3b116344f744c33c6a85988f34c6389a9062de6587590318e9887b18622d030c120665881a2e19e89854cd33dc2ccc28a996a858ca075966608c321633c5fc8a89291e2dcd30eb40c7711122e1d6898899ee18e5150b0b530c18e858a9a5e4d5312fc4cca28759132148584e8b11ee28a4944cd553ac2bc4b996b784ccd316f21a758f70eb5154b3451f)
(br 191
(k 9 16 0x36cb520621a8b83ea0e28a4bd2510706b2748b8989266188b90320e34ca712f0e740c1f4458a71133449da0e262939172c411516cd3131254639450a29a26aa7620e618c112120e97834436a768b9d622220a8393513b45c34d1332c112658a298620ea589a9163ad030a70c119631ceb0cb2cce747c30c4542d46389b4bc6190744ca291f22e39c59427632c9d19a2bc588b545429d2d10729e9088288b25e8f88391f11f32d1740ccf09293736c54d071073ac8b9133dc4dc5f85f8c30c32d4850a320c598598c31463383d4d30ae94a5f82cc9d344668688688d321c4dd8b2d4274c305a97e3444489d0bf2945388398628cc74bc6589f89293b54c9b8bca224b42fc4fcf54c454c8916504d96abc88931c3d4c2ac26085a8851ce1ce21431d1f4c4484689274ec31d571072628a8989ea43414e47c1d4bf3ac17ebc8d113630cc74449511709d13745c66829467196538c12cc4589b89d2ae5a88f93721a5885a85aa3e2864eca731c32cc340d0b)
(k 9 16 0x8fa868593713b2168387b92511f1254ec9992d42c17e30d0b1622743dcb314334d17514898839270cb47c8b81ec65a667389385aa2a444db08697e24e4e847c32d275e45e52113a638b39432d50b25427e34c49cc742c18e859b64dc23e4cd2513348442c9da2a838858d345c4cc20c8b196738938bf05fa2e4dc9386e22647c8b9352d449c3b94e7b98210708694631ccf42c42c42d131366988f8f719e52c9d9662e628641cc71a6618a18678d122a89889a4e41c34c9394e2e6998495073dcdb4bc19e4557320e25e29c9a93122e22e8a92750c4c49690724eb09370c71731ea5a8a71452cc4dc5a8f534c5ccc31961dc45d0747d0309d32d0326249c4853720a24e54c2749ba425150724a16e2d49788b9822fd13090a0e6a88293b1034bc41d171110b52069784088f305211174351512f22a41cb10498a59862cd030890c741ccb0c744c2264385388931ca28668b1434eb0c30eb19640d073542546a91525e29632d030d5111434eb34d1f04e9662fc6186d9451a62fc2d4c719a138274d12c434499863a2e18e6d834cd14fc47c88a4231686a5e111344638cd1152d4950f516a31c454cd18681a1613a12f34cb516e0d34bc4bcb30eb2bca28b734445cbf0d116a6384098512f13345d210752ca9a89aa7616a7a98220e44cd53dd55)))
(br 170
(br 65
(k 8 13 0xdb0d130ceb1a621c86a4e4d46d97e1b689869a0610d2a68f95e2dc23e89849a06638b08d121608f274a707593a578bf16e15b5943acc31b61a627a63a061a6a990b2d414b28a7590347c999152a66086d8d31d658a2e24e6193a15e4990d086a3e5394511f4943446d94521a5888b857a062553d0c110d4ec58a2a1a636c484c342d071130c74ec4d4db0c71663446da4645427413a56c9994311eb296a0c71ecc109d1a6a98b145c11e5f9211b625a514b342cf7)
(k 9 18 0x5a88889198e2a64b51709d26e939154f424a8b93b27e49cdb1032222062751509d25a45453d0d45ceb0454b74f45fa2612a24e12a6193a13a8a9251a9182908d141c2cc0c47aa2a344b105f86596e8984d86a92a1a265a0e1aa0d145c5790727441ca717e25a345373ac1aa30c9395e41c41c9394f25e538334a736c22e49cc31aa65a06998699532761aa54d3310d48c34c02593a639663d82bd53166354930a722c22e4e88694e65a0618e18e54d031335bc41cd330c34c25c4f4b7275130d104e899a6e68a2e40c45845d372cc2544e8b509329cc708b96286830caf354eb47c21c4d88b11a22409e599262fc4449512e28c58890a0e4f49f9252966391f0bf1649b8698cb18e4086389ba4e26e166b0a7a494d112d23e9084f4d13348684e89e89d31c9504ba1a36cb129d0b08113a08f5c44c4b113a25a409662e24fca598e262494969b618e2d44089b9620d32cc9d4d41a63055316a1b69b89d053ade2246084f31c6aa420c71b62bc9d11f27a5a89d91f26a4c4b1344f7025d0b26612642ceb09513f42c97875a3e4d44cc59d1f40cc313711728a85881a5e6984450b0cd454db29c4cc4b84aa2a032d3512a4ea7a0ee24cd50d51969b91521a818db2bc44c3450b13736ca286d8588d142d0d1aa5f8538819862fc4e8af0c32548684945151f30c8588f90b2fcd1065a1a5884bd1536d070b515e1aa5f82688f8ee24c274af2cc41cdb3dc91))
(k 9 17 0x20653d032de515231114b414e818d12469799e25a5f8919d6494454345253dc54ce708a90357cc38a28b34b4b78bf4f567099a7ab98928b0a8a6584cd3d2062be9f8a99254b4a5ab62a608145458a4aa789e89d10b5854345c24a5891713522e1ce9da2a21697a1a1a22fc2c517186186102414528b145c28cd133c33c9744c22a29ca5857a1a21a5f9d633c2d47585fade7387588a9667b8539a61661ee39c5fade4d429cd10e743418633c658eb2cc86a2a398a288f0b1196538699aa14e86a061664ba3e1869190d0e740caf1a636c8591316e1ce8b8c71272424942bd3d41c45c45cdb20e44c858639ce57cf70e7113073a868b9ee21a938939b6266838998a322e49c484f742cbf0ad898a164f46d91749c2a6938db2062866989398e89881886a16ab89a889a624842cd1511345cf713111649ca184c50329c4c53314330c8b9ce086a8a91899a428399e0813dc638cf24615345cb30b71a633d1312132c22c7b85998e7386992721a85822ccf14e2a68b89a9a61824c50b19681a3e22a27a21a65a162168f885a262168b84388f886a165f8b293b45c8888b99e2bcd304f4cf2cc33d1321611f45cd33dc47c455230bc96628d3304599a8685f98642c4d486a8622a839ce22e41c93883a6e24e33c6988b44c7b9b61b607b47c8a95e15e6585a9ce08f2d45388f88bac25989e95e41ccf0afa7a093ac29e8d52bc4f50730d0324563)))))))
(br 68
(br 104
(br 88
(k 8 16 0x2021aa21a4b480aca129451b425c25c1b61cd3509a0b6aa87a06d0b4bb43423e4b8368e62ec25c39a1a9b88f1aa3a85585d8a31ccf503d1aa4a880836caf12e2dc538e66989f1d60e6518bb4dc518f31d634c5f8bb23e24a4b8e6515530af14607525c468a71cc2d0db0db2bc758a31760bb6745753715b242be857aa69286b4f54f45548590310b0b52d0bb5148f0929452ec8393515e27cab0f721625c798cb081a7a4b4bb13d3acd515427a4782aa6e5941814dc4f953155251215f41d449490aaa2a29aa1a514cd)
(k 9 20 0x29c2fc8294621e0e631d0b0c723e81885aa206d23cf72ec22ec088507313e578174a715e43cc709aa0227a578578ab10f28ccf11310748c4ed551e618e8b90f2dc24cbf11c41c578808b731c49cab0c70552ac43d8110a898d60429963cc7594e34c31c3997e2025581965b92e4f87595320643c9e95e8f92a07b45c44c9f21615e1569a88f8af485070ab29c36d0f0b190610e87841caf27ccf0ab0650aa25c9f10a10a51caf08115e3382056943c6050131c05a3dc4b11315448d3d06b45c898aa43c8f8aaa1a4844846511f1348d03f025842328d505a0af3dc43c8d22627a4d4db1547b0550631f4226b98f61c86388f88ba8a4f8cf07b11327d2114428e25d130d60d68f9562aa4f4908a28422421432344d0aa4b4f512d0e433e08e4b8429a84d4252421945545521e288d521c1548f92d1131175553521a409764e84e88395613a0cb51c8595623e80881a1e678658ab0559965193e33419e5781947521c498154870f710e6a87b92651823e0b47b1543293a19621447823d251d42bc6da1a0b61ac9d0eb26644c7b9aa4f828e8192d2166786791349c579565d81dc49c6a8ea0d542c9790e5d8cf1262aca70a30a335424c6a93610d28c1eead9aa4bca28951ec4cc4995e0652ec539451aa43824a49d0d26e3a89690a19623c498ca0aa2ae8686525a2152f12a1e61341942d51423e434f320e32c899aa4f8494858329d68f84d12624e518cb1272bcab2fc91))
(br 83
(br 96
(k 8 13 0x27c11f24cc712727e4f8b24b41d46645940c31c9f8b08c70555753d0bb27a1949b847943575170551ea195450cb0f742c758e711727d2510318e9690222a4f4950bb12722e7b827d072069996312e2ec772065fc4ed2747c55445ceb0cb43c1948b9ce13e20428cc715627421c6540d65025d9d2068f91728622e9e9e617347c47d174b45543e8798d318e8f8f711f41c1462789717640d0f3d5350810bb0bb39c798eb24a41d6f0bb0bb47c2749f1e641cab0a39d63cc9787992f2ec2ec8189539c2064e93e9b88592f0f655449c9f31d21)
(k 9 17 0x4d42048f89a89f10d36c24e2a90f204b7082a6a20a8b88d20613e13e9a88f36c27c818db21a409760ee5781348108ba6a49c40c578854344d41550d2028a9b61761064088d13e7b98e0ca1352ac550650aa5b82a98e4a83d88b90b0214d49f03da6e22c1349f4141dc8d04698e41832c552044dc39d1f21a79a424e83985785593a244cb1aa34c1cc34c7a92122c21490879a4e4e96e09290a4f89a90d3ac494db24212a43449cdb2bcbf0a392d15e8192721e929351251ec47d4727a4840eea38ba1e8678e60ce2ba9e83388b43c4f8731241b68192727443445d3d24e8089688781dd23156a3a4a2061cd212024298e28a1ee25a8598e18e408214c707d204db11f0b227aa28cca5a8188588bab64bc818859034b47a89790350d2104fa1e26e31d0310357440834d2f15f27c4dce745c82a6a1d63cc7390325e1452763385f85f21419c93a066d83d8818ee57a1a5d94a0868732fc16ccb3ac40c19c9b8d51541aa4590d12424c8f92e6983b8730db0770f6678954346588f2bc26a458479030e62a8d528c1cc478951563541750d244b10551451451b628aae88b15e8b88aa7e2c80ca2ca8a81836c8b89f4dd35042a8a4a85544f8aa95e10523c3b9769b8830e690811a8ba4240c4850b28a4049e83983da7a17620c5790327a28c8d28a2c89092a0aa4844aa2a07b2953531c0a55144aaba1624b82148b51c485510b128e25d150c716e2ec5504987b27620c5da425784f8850f61061d622d43246176578429a652a4a13e25d35434cd))
(br 69
(k 9 18 0x33447d012dc4883290d2ec44c7a84f91f19e9a86d84b1b41271449f434318d318c2b8238f613e3d51744c32890a0a23e42841535134211272420d644cbb0e6288226b290a8682890f19e4a96e13e19c7986d9764144b4d520433ca304fa0e18e2dd1f2ac9d10710d47caf10f13e44c54d1f077067a8a3389f45c44cdb085abe36cc711311336d0d04fa2e32c51c80a0e1e648d351452761969a91743c43c65a5a12332d270f318e10d214d314532d1f04348556c8f86395b1aa7a89544cb70831031ce5d8cb11f1766389f1e69088390d10d10347c8399e1d66388191e18e6595e12547c83817c80a3e639565285b89306527c42cd5156484bf069a3e2fc23c0bf23c7514a0bf23c798aa08f33cf54840ea5b8da1ea5585f88996e41c3d44047d2ad350bf2555305d0da09a5d8d3156147242678cd1032ec0ee6d9031e619e69ac60ee3345da1611f33c5b1d433473842ccf1d639d5b05d0bb15e24a061a64894a07a2bcbf05d19e15e5b92a868869270ada1a9186d10d47c32c33d1724e4a82950d4947aa8a020cbb39c79a463ac7b90b20e19e2868790740c4351308f28655486a4e6a9621ce45c43c34c79a2e17e15e8b9b639cbb20e04125449cd507d2ac1248f2c420e7391321e45c49873a4640c45c739ea49c23c908814b50b13f2061a61a6908909e64149e8918d349434c53cf34d42ec55a06a98578ab31c4d45885d1022554547cc1)
(br 41
(k 9 17 0x11f2ec0962dc2dc82976698a34d49f07b9764088789a8f52dcdb11f16e9080ee7b90727cab2741cc5587a8550da9b83689a93e6a96226a29e4dd21096a1e39d033041b49b86d9821621ee9ba4219e27cd50813355d09a9230cb17636c9096e4e827d351761b44d460a42a082164f9472745d9565746698e19e3344289112e2ac6385b93a16216e6d84e99e1b663843cdb21447cd51ce23e669768686d81b4ab06d26e6d9450938af36d532c49a88118e286a3a766d9133dc2ac579d642c2ba9d84b9962bd0709b93e50ce713747c8788790709f39d5310f10721e44c9f4d413728e8590f28c1d4878b74544b8af95610b54c91a3e22a5798e6082266d9070cd3cc334e707520e6996231d0d49441cc59610a335449c7b9072c466835887a0a3dc8993a1623045b89a99e3353f0d527e2bc590ab0cf16e16e4e86795615657a6a4a86685542ed450f3176b093e13e55a6a4088387993ea981ee44c9f1e69b832c9f1761f430479a3e55823e9b828c9f12e5598233c5548f96e40827c5799626e698cf09f2ec4dcf3275210a319a3547385799e0a327c4dcaf3041051e64f95347c49c908a2a3e6783cc9d13533c968c143c739768182754f09f16e2aa57a6e16e89857a8613a50ccf36d33)
(k 9 22 0x9d04f93a758f309d34c1964a854ca51962344a93d31c40ccf2bc39c32c4198e13a678970812dc13a6393609d4cc9f11e0cb1dc4795e5d8428398c72ec31cf71a613e488af2fc4844f8658c72944cc23caf2ec5b86592a1762bc970a515d3dc254af2142ec34c9f244cd023ccb26e4f84088f2864d840c9b08127c4797609f2ec2ec8112a23c9d06393e18e4a87707723caf30427c1d6578bb0772450d0608ee3982ec4f8f34842ed0d23c2bc6092a5884282143d34c08127c0ce3ba6a21481a6e2049094306744cdb0f436d0d2ec16419d0d0b70ce0f743ca310a13e9087a15d123664a0840ca310a908818db4d43d2ec60501083a6a4844284a63826a4cc9f0b605b44cdb2ec24a2ecdb2141cc1ccbb089976234658ce6389220203ba6a808638369a632d0f10d3cc34d212dc44c214ab0409152ac8b847cab4d4156938a314a9099619640cd308f9966793e11313740c91a6a0da8684f88f09ba5e3b9b621a1964f84fa2623d2104f86309b99623c678da818af84f8da6385191343423c23d2f2266da9e2420a8abe2aa6a454810a510f21c21e3b8f62049083582492132c9f06d23d171030b736c36c408ab25c7389a99e999764e89a84d47b00e4658770d69a88f20a2a90d0ca4f976488a084b88095620443c34c9f2dd350aea6a204a50a090a869aa2661221764282190332c6393e28c5b99a19e2dc2ec9f0819aa2ac4944d4d528c6d03546d9460d528c9f4d4908aa081a6e1cd351030559030e414a6a6a91707536c4785fa1a48869875334b10970bb09b45c45c969a632c5590210728c59040a2e2ac63040a2e3684d89684ecf71d44944b55343ca3156638698879762ac554a391f31c2ece740c23420e196929463a94d28220e3dd35092a6640c8390b5941d4b2935454db3047d)))))
(br 104
(k 9 17 0x3286152108f0bb4dd2528aa88818974f4544a320220e19e4787721a2041c85d10d135252024d49e89e9aa5385192625a4143281752d43420286a6a0f724cd50539a63dd450d54f4bf08d1b6428c3434478619aa17439847c8790b544b282e88f9aa9e90210223c328d521c47c20414c651aa9a86a94540415c15cd31b686823c20485196a8a4a07d0e52d27c206494cf0f32fc4d50f1371654949e90d0cf3552d12724643c928899371aa969ee518698868a719429c5707223c0f74949791f5448127a4b97608f27a4345d09b9070f724e9aa024341ed2d27a174d52bc0f72a685899a0a9289ba6a514bc88182053711e1a8554f428a2aa025992223e20242cf315b3dc678eb04f9a63cd0f0d31264947a9310eb4f4810b311f15444ca310325c24a40c7509759480b3212125c4843d48127c24ca31f41cc578970d31024790121416e4b89307327c4283a9023283584d20224c4b8af2455310f13123c40491102be84f89707b11e29c1cc9f1d41d42ec8f0e640c2dc42c9f6642ca4f8ca117555012140e64f93d24429c27d0b0f75948185384ba069e84793d28c814dc28e43d2522e48c40d2110f1474b59909f12620644d2110a3285949f1f445d0110212e9e98e0934d48f9311654b49e89e853a164c47509ea2640857842c930e41d653a7a4887ba420af24d03354b5)
(br 96
(br 74
(k 8 14 0x18663841c41cf527c888f31cc4449708f1e231ca30c313123e4dcb527a24283820e6387aa1e2fca308893e3d4b31d50b1032221ce9090710744c41c14d4b0fa22c27cf110f2d4354a9a068f8998f145c20e5184f8ea2a25a863a7a11659a160c70f528cc30af45c3e8578c72cc3d45196a8a9260752fc4f43da7a8589aa2e4848783da2a188355310f30d51d53d5fc18e818a3a1e18e8591528c47c42ccb2064f52715d039d5140d2122e5142fc93a6a4f5371211e611521663a621e69b873873a3ea8851cf11aa4dc738f34f51103aa7a242a891541ca7)
(k 9 16 0x7b90325c3dcaf1d427ca70831aa5182423a83a9666a85710307d2824f45522a0ea4b86731c1d48f93d0ee3992609f1661ad0b0d527a0ea6394e458288a708198e2cc5f8c308a8ee6990b091ae234d3d11f13f4f42fd0b3ac7523c11623e40c971d422c5b89f29c650930832dc0fa5b9ee18e3b82f97632c2d41b63cd152164b84b9160ca12e739760975448a93d1ea7b9660ea0c31d45d8932cc3dcb523c14f1d47712511eb2847c47d311764d47524c16a32d6542c594f710b0b33dc0ee929761ee24c2169b94f2665d8a60ea4587a83aa3e39c3b83aa1e5aaa216a19442c1acb53d422e3b8652ec83a2a4f80fa81847a1e18636d071ce8a8838c70db1ea87a162662d41b63a8fa1e627cb33dc32c898c303b8cb1d5250530751dc23d151f49e97651849a624b8ea518f710e24a262738ca2a2454531310799334c481a2a3b893925222595430f11151dca284d0650ba24e7b8a889a917594775cc1744844f10ea7a3e0ea53c3e83cc9713ea88438ca9b820c4b8ea106908338a312e8aa0e11731c31c7bae210b31d5d10b22e39d3f0c7137575031173cc9aa7a539021b42cc1dc9f03b86520e2165f93e3581f4f728c27caf0195451174dc9a90320428a4098608a8ca4093e53811e3e8c328c32827a4085d45c4d50314530ca71371865789286d26e1944093e5d8818619132068a93d35422a39827d1f35489827cd541c1cc4f4b507d3555324c91))
(k 9 16 0x13d0c719e19e0aa5d9463dc1661d4950cb2ec9f334214b714e0a30ee11635815cb733d510f30679063ccb74f44bc3e8679163a807e6996e1a66594e05388b90347c67b029e88784f4770ca53819c771f44f41ce1e8ca45aa20ee214752ec4f44f4598772ec3e89f21e11610a5387d1d4c729444c8b90b0f710b0ee20cc708536d2520623e45c81a6a09509344c3b8e74d49f89287736c4b50b0f711333c3dd1f1ce90aa21ee2a29292d3d436c33c6d92d22e0ea89a9e262a89851eac68858e70971470f12ed0b15d20cc726a1263d4db0971ea2bac0a2e1633c455cb1b024fc6992d40d3d0950d527c29c8511e08639ca309787a9b64f87a94617d33c9a92a338678e703999e338c725c2a68b85da4228c54cb309f31c214db3dd152d42025385197e0834f4af09e9760af32d0105799e05d2ccbb0af1766591627a15e8097e24a17e8687728a9b88f1aa05faa29ba5a1b606a49cbf1961750d077494390658bc8ca355350a297e86a0210121e9a92541c11e15e9b9a60ce5f8d50d52ed3d29ca514f12d4fc4548127a19e204b307727a20218632833d3d2948f1171654b42cd350b34943dc4a8db4548113525a4549e97ea988b823d0124aa9afa06b27c27cbb1b64f453c3b93d1ec34ca78678819a69e9020a513e8092d0ca4f4bf4dc33c4554104997e1352168191524636ccf4f4f108aa064b42f222a5f93e2068088f94e9a857a7a22cd52d42fc6d822c772cc1664f8cb1461172cc9a88ba662d4bf0b317e21e519863585983d93e20636c8f08f07391e5a88529423cc30f126e5187897e67815d3d22a05d05d23cc314a2341ccbf092ae232a8a5f40724fa1a0727894e26a4346d84fa062fc738a708f09f204a284f93517e33cb30b536c27c5f8e7435510478ee8b89284d24e4049e9161174f45151524a1029a9ee0a2a3e8190b13d44447d251253dc4941dd4543c14eb28bf45c5150134cbb33491))))))))
(br 180
(br 84
(br 128
(br 139
(k 9 14 0x2864bc6d89798e11e939e636c3cd2f11b35c4ace70db40c8fa8a2061762ca8d85da06a28a29669b8a2824d450db2ec81b0e28ab1867a362bd3b1752560f529561081a4e115451a715f5152f0b3079175370bbb4608f1158f1ae5751b06d8d746c2bc8189d2369782dd2f0ba63ae21274542dc9d9ea1669b92f6b449c0871a51b06ba364783493a8a850aea11b24c4acdb16e7ab1206da8a1ec451432b426e6d8418a19b651d452345b89592616e0d63c8639ae17e4794a0cb62c196b991335c4981065291e14ac589340c31d43195654f416e14a26e5bad66542e8931651e6a38b08bf09316e9592f6854543427639d4506da56b29152ea06b9431669da3631d3d0d716e42c818739763cc20663895a3633aa29b69785990b0b339c798529762fc28a658b333c17e2bc5994a27c4f54735c32c9d92b15d44cb749c19a4d8668bb5f41f4be9661765b8f310315ea385d93b11b2865793f0bb19a0d21ecc740cdb4dd41)
(br 104
(k 8 14 0x5950b25e16e24c4a8f5534429550bf0799034352f276a28978c70b293b33d0f0b2a7654c5951312f46cdb0cb12621e46cdb16533d0b06d97e11b4dcb724e79a5a24e16e8d875a3e33c578ca8db14513736c5794759446cb71711752f2ba13b5c53d454234434b718e5152b24e33a8d90a17410d4ac89aca49c8d8ca2ca195b5063a2608aa2b2a1265140ba63a062bc9512725e19496aea02e8899b681a5e1b646c578a3a069b88188d8af16e9d88195d4dd0705b8af41d2745541)
(k 9 18 0x46c5b8e71264ec9586789b9275d57d0799132dc9d0930ba8682b8678bf2344b49310d2063d8ca0bf4b442c46cdb12d40c73aea25e0c740c9fa3618e9388da5606b62d0d594a509fa6223653c83a4e10740c7389da169b89d9074bc46c6da5a0830d6858b714b25e8d89f966958ce85f92a3350d51432c41c4389340c4bc4789319621cdb0c739c24cd716633454c838659b65b832d1b12a2cc254b733c32c7397e8a8a385b84bd1303b8be8d82fa562dc9394a10b4b4939ce16327e8998e4ec978b99b62f29fa36236868daa5a19a33a27e7596e18e73a56b2859d3f0b994a97850d1349c2dd071790cb206528818cf2551b5d444c2069798e32c4dccf05ba366b8e7081a5e838cea7611b19e39cc749d15504aa81ce1dc950ba8ee39ca50a526c36c4d9751ce11b654c716e8aa82282958859ea98840c46cdb33c758e712d35c25a6d88d8869766793129440d4704796236ccb19a0ba294236baa8210e2264f851a5ea38a0896a266d98e0a323696913063a5a9790d22a2ca3acba8959b6a096ea78fa27e36c4fc32d030ca21e44cdb4b432d2b08f9e619e24e4f8329ae39d0b11b4ed3112b1e619a2fd0b11f5350d10f13b44c8591f0969b64e86b867a7651c858bf46c2fca38db25a2fa799650f3535450588bf46c20c81a769e82fd0b4354f03d53d27e9d86da1643c4c51309da7a9385954529a86aba16624e2a636d2d44c33d0310b4ac8382951328a4ad0d06d96e27e65823c5796e29e5d86d97e29e439ae0d740c35d3f13f14f55c4b49d9ae6d86da8e1031965295316e9399e1262dc6da0e8da8245887896a760eb2069d907454454969e627640c4f50721a9384ec2fcf35144ed3147c08d2cd0317651c1366390728a6d8869e62dd2f09698e2fa938b5895a7a4ec51d0f5144ac5ac6da5a9b863a5e28a8f8a382354751449a1a0878c75c56b28e2d628a968f5126ca84aafa36d3142ca7)))
(br 144
(br 104
(k 8 15 0x5d1471472ec4992b2be2accb12720c2b49584f84fa2620c8d92b21665a0e05597617645c930899aa435472fa6792b0af20c23e4988d95f25a5d98e818439551562768588f8428af23ea393e2b495842cad89da5e2ac9d2ec2ec5d0aaa0e2b45d89f063a76959267589e88508309d0852bcbb0658921e49f2aa8aa7aa1a264ac939312aa674758658f541c11e419371768b896a5e0af2ec6788340d4711b2064b442a166d8a38a3a2e08d2ecbf1550bf16e4a96225e16e7a88531a16e968951895d4aa94d47c45c214bf42cf3)
(br 139
(k 8 15 0xaf4544d436d55274275131471ae2ec35d1331c2751b06ba2a51caa88aa3e33d370950c726e35d1514a18e9aa7a9b95d26a26eaa9131373cc35d1f09503297681a7a4b44b42695a12a39c469ea26a3d41f4b119e42c9f0a41146a88b1ae29c4984bc3553d35c2ec6b95347c5bc9e94e3082fcbb049a6a6b99e2864ec35d3d0a52aa96a161534b4a193d2aa0654f4d520ac68aa93d26a8ab2232a4dc6751520a4d4455550ca9ae4d44555511520c56a0e2ea3029aa3e04d057b0224c5b9ae9a9550c71ae8a8ad4f444c304588639768188d9ce26a7985b9b613d4d411b2c5353122354722a5f4cb3d489028e9ea2a1ce7a89b93d355a125a1471eaca9155541124f44ea3e23e49847d3d17e35cb797625ead86aa8e0f62b4cf22a9a883a0a5f4b9)
(k 9 15 0x216216bc847a0615a678c70d514a414bb10522a4484d53d2dc7335c41a2a2265d88399e18e6550b09514a4148927465428e679374d4a79765b5790cf0a56548299d2244d53d2168d844c9baf224e2749ba2a33c9eaea0d733c85a7e1124d52d0b10a39624f8a390611e2750b14d35c20a29aa393e35c89171155534bb07909f2751511520a5d4b6842cd48956550d0898cb10739c8198d4548d88189ab2a414baa8e20a4550b5e541079162286112a3a360a390a4d439d050db3d51b06ba36859764555d1f457c2a6959ce1132c52719e26a8387390727644d3d06baae27c478a199e19e9390717e8588294721a24e1aa8390d042a0e67af21aa19e9aa7a0e75e482a162f244cad809a09a67a363c5354f44152b0cf434895048f89f84186591b13f41d472b65890b046d4712a5886b2b62169e97e1ce3cc8d90b2ec27c46d4733c2ac5982ad2b0f67387991320e5b82cce71065d87397e276434cb0bb20667a3eb584f4819ae10351ce713b47c17e2ece70ab9aa29a5289335c5549f0a99ce95a161753549ea821ce13a51c9f15a82a9e45840d1f24e36c40ceb11f4149580e74548fa56758db13d49c4dc56cc727a81a761554d50711509b8e747d353cc40c4d4f310336c83a5e1d61ce9892f23e24e24c73841a3e2564bc8f9e68a88f8cb2c628c5dc6a9e61ce97a1a13e36c5f8e725633c65a0e13133c25e9898e2ea2f22f24fa6a9b828644a6a7889b8cd18231d55046a2a554caa1a1623c53d1a118e4352d40d470a3a5620647d2f09d16350ca594f4c453d3b04f98e49d5d03493a1944a8d54f43543289530452c8f9550bb4ac5c482a9e50c3553b06b8e73553d22c4f44f95528e9f86a84f4d531d2d42ca7)))
(br 152
(br 104
(k 8 13 0x5888f92625e1262354721e14721e54c3141452c89a6a19622a8990323e9d99e10f33c9aa361962c44f93d13a638bf04527c27ccf11b19e354369622586790f0cf10a5f8ba27e47c9342c11527c4b2162ac20c8584f94e2fc578ab51c2e82ed1f11f27c8d8af24ceb14722611a3544e8899764bc9aa1e2a618319a5d54725ea295509d4d51f16b17e17e2c54705da8e2fc8f12627d0b3cc1152fc5ba363cc8190511544c44d47057976145454b143c43c9b92f24e29d0b0bb2062768791b0cb42c9e92d33cdb)
(k 9 16 0x8331c45467aea4342fc35c5b8bf10b49d1558c42c9393a4fc17e414a2a160e742c834ac35493a5a0c723c2ec1ccb72742ecbf04198e2dc5f8ce17635ca399e16e31c5f90319e1b685aea0cf27433cb14fc96a2609a95a678858d52ec1269aa7a11a8a86b95f21653c1b685a4e41a360ada365d89d93533c39c5293b073b2a4ed1542c2dc10b31c5b8cf45442d2706744d470bf0eb206588bc832c6745440cb133c42c8993a4f88589d16e9584550b0ca99e8188a9ce09d45495a0a4d4bb50439c27ccf1153ac6d8589472568590f10f2744545c555282294bb06daaa82a9e3e839ccf2362c451c5d8b143c898ba8ba9623d44d50533a634968a98f15551f10327639c40d1f28e4153d15f09f47c9f8cf09f51c3b8818f525c434e70bb4ac4f45897e8582a68f90d3cc2ec35c4b9661ae6d86d97e1ae67a1621e0b8a062dd3d46cbea7623e33d0553c2ec1ce8591321e2269d9625e433d351271ce4ec959134f55d02ed132fc11e27c9d12d42cd72062567390d02eca542ca399e13a1ce5d84d4d713a6786b53d162bc86b881a9e4fd0b46d4122c12a798cf13e26a82879a5e818e71d64ed1f18d23e2c49ea5620613513533d0316e8fa4e12b26a1ce59a3e1b69385784fa4e1724ac6d8bf4bc4d51f2767984bc2ece71e620d47057a5e30ea39374d435c19cc726e9d85796b2766da068a87384554b2864ac4ac9d9ce19e829960c74ec73827cc70f132c73a8e18e97a061aa1968185f92f4d48f9e68788f92b26e20c204868a1a564fd5f05da0624e4ad7d10341440cc70c75c4ca86694f43416281af22c69fa8e24e24e4b55f2566d8a393b1b697886819ccb36c9f90f13f1ea9589e93f21a7381ccb105fa569e89d4b451c9f8c5a1e4bc43c418f11b6a7a061ea1e29597147d6b42ca7))
(br 120
(k 9 17 0x1ae838588cf45c8785d87a87aaca8b88b9034ac2aa6d8f32749792705da2e3d50f0cf41c49c8d94315545cb151c5944bcb289529c4e822d031762cc28eb599617629ceb2c425e818979e61e64e8b10bb3ad1747c28c41d910c740c35d1312b32285842c67ad68f82266b8ad4bc51d0b5e426a8f8419271761962fc234db4ac47d6542ca711321628295895a764d420632c75a6a8f88188305f9066d82549a8449aa6791f35c568a793523e5d89aa568d9169e84e85d91f12f28252da94d56513525e678ca25e858a094721626a678979355948f94a214ae84293553424c9a92a21647d5504694e25e29c678c117e449411321352fc8b08b2554543450417449d4119c4e9350671431e64bc9585fa3e36c49ceb0eb41d3516555436d3d0b2aaa15f4ad3d09d4bd0b29c17e7982fd7936c21ebc98e4c851c41d351b64ed410174b12fc679328d86d8bb0c70b71262ccd70af2fc5d0349ae21565282166504758aa9b69b89d91b086ac6798eb1b69a83286d833cbb1b6b18f319d4545d15)
(br 143
(k 0 0 0x0)
(br 176
(k 9 13 0x26a49c355171471414b42fc22e6d90f09f21e45d130d114e4aca30892fd474d4bb08d95b2829688d90f07d15b45d1328613b44c36d1751c46c43c8913a8686b8a9a8e27d074d4cf103302206a28aa945117354224a51453424dd6b16b6b444d4d0c73452d0449754b54142c2fc9d92b0db5d495a4e25689a820bf44d3510b4b45749a99e40c5d58f2ba4ad412164fd1b14126a0bf51c4ad3f19e859a214512b3542fc5ed5f2762be96b426b50b29c06768495032b12d094308d40c4551425ac68958af5552b57c8f0b72bc67b426a824e4aa8e2dc49a821aa554d08931ae7a8354d70d742c33c96a823423d4969761aa42ca0a5652836cf56b415a2ec538aa8f65786aa7e2fc354cf1a9206a0a6a8ba7a22e1472ae40d0b1472964dd175542be0af625174ad3d0d72c6a08a088ba2e33b1aa09963d4504af0a394e13d1751728ad088b9e60af505952fa93854c8b85cd171a940d375046253d1e64ad1b15332c81a2e2a65b887887a2e3d82e9173542262686d1ae40c9f07d17724c6919509f6448daba089a8e4fb520bb07b33ccb13e20e498f30cf3528189b9071031d6d48f32bd4104387b2bc6782e9aa3cc5dcbf21e2ae36ca1843d6332c36d0327ca74d515)
(br 104
(k 7 13 0x19e51c6d89f44d154bc22458858c899b62a6a3a2a9385688393f1e651d134d49684f96328e2b479a6e1032ec8390b4ac0db45cbb19eb68302828da1349a8d512a1b54148d0db11520a4d4bb16b28e4d4c70bf4ac5b8ba9e84bd151d619622a63a1617e7989789790b2ec9a89f33d0d)
(br 68
(k 8 14 0x594d742c5d9431032ba1b640d2727e2069aa2643435c19cc70cb2fc2fc65ac621a79a2a21625e4e89e8978bb42c42ce716e1ce5f8ce4fd2b0bb21a1ae858cb19e2dd2d10711521a6b8831e62b49586ba7a0ce1ae434c71063cd0b097a1a1ce9e9450e74d433c5f95f29414a9e9b633a829768d857481881a6a5d840d152065d86d99ebc90b44c4d4818b6a26a38898eb206206216968528b746c899768688a88a91b51d070b70ca25a528868cf4d41656a51b276274ce82e90a8a9ae17628e828cea1610d42d6526a958fa0528d535c24d6f1034dc40d674f4354b6a862164dd9d10b0bf2ec67a1a21625a28eb2a1a5d4176cea0a1769a82ec9f454675031f425a5f8cb08a8ce0d74f49599d42c4548331c14a3553d17e4d4675052ec4f423cbb2dc1264146d976678c28b833c5d86786b11e35c4d58f2ba9ea362561ae3553d45c11e9e83d97627513073976868838968bb43436d3d42c8b)
(k 9 16 0x968c69651074542ed376742cc4e91b0b331c20a599761052cccf0cb19e26e5789d0cf1968d88196531c36d2d1ad3d02fcbb4dc42cb2a5633c7d11520e0ca58c46d030c742c8a8954f446d35033d3d26e2344f4a510ab288da2a899ae1372160bb51d2b16e24d650bb27428e2dd2f09346d1526a12f46c8586ba2611aa399e86827417e358af2761aea7a2a22a40d0718b4ad9d1654b49a8818db063a8e36c5291e2069585da6a24e45d6708d0db22e23685846a063289535c11e3388b9ae8aa7a2060fa14a17ea792b42c2dc40ca514f4bccf5944a867a6a1134bc8d897a9e1769aa2a8685212f26e35d0312f41c7986b937081a1a206638db0c70db274851634d52f27e8988985b889a6aad8cf21636cd720626a1654349a8fa5d89a9e64fc56a6e1b610a455372a6a7864cbea6ea18a39371ae28e20a5699e42d0712f1474d53d46c4dc2a69b8db45442c89ace2b422a89a9e50c32c08b2ec6540cb38d691b4d4c6a7a31e33cb986daae40d0749d79)))))))))
(br 92
(br 144
(br 139
(k 8 15 0x13d2364dc8f8428793d4a194a073a7ac689e9ea674575373543549785da6eaa86a86aa7a8a8a38a52ae9692f47c23eaa9763cc6b93a23e588cf4dc51d431551ea2ae52ada0b151d5d1374559513d26e27a294f313e58c5692d6b40f544d3b0d34dd7d0a39a1555051a90cf1a947c890c151c2ec1ec73b0a4e8a389f176588758699ae17e5d8f34543542864e91b061294579ae13a35cc10529aaa3846cd72dc20444835ca18f64e89316e79a7a16227c4b8791022249e85ad131ce3ac35cb707b1162dcf3275550978b156c24c818af0c34ed3d14314330c2bd551aea384f5b50af69425d551552751f2b535)
(k 9 16 0xd329e4ec4d55b09f2c4a881a6aea2a0c740c1822f8bf39cbb15d27d4715520a176a3a3e1ce35d0b09a93b10334cb10a38ab3ad1f047d075ac4fa16047a8e4190b10349c8f84fa0e46ccf093881a3e53ccf17e31cbb0cf0bb51ca78a68a6a8e859ae0b747c5793f09f15e35d273cc8b12b1a625640ce712f12f354f30f34f44bd5f0738d723e9e823d3d29423ea39271474bd5542c4f44ac7aaba9d850d3113113139d4704ad874c53b0e71314ed5d5f41e68f88fa2a3ac27c2152f2d61ae8a8cf0979e68fa0612f4ad0715f0bf1ae5e44c56720ea3883a962aa9f84c4a528e098a8e52a5a14abe8a3aaa18249a8685b2a0e72ba49ceb0bb27e4ed0b10b47c04987d5e5470ad5aca793b4c50312f1ce256758a393125e47c9fa16aa90741423e34c20cc71ae15a67a0623e2fc979e639c51c758ad41d3529c2b479820a5f50313ea38d321628e0fa2749f0f67585f8853cc2710320a34c9d8eb0c72068593506a8853ac40cbb18e42c69a8e23e7989626a20e2b42ed1f34c47c9d9d623e4ec5690740c29c5f9e6276679261a620e9591f2363ccb734405388fa86d0a5e4f4812fa15710a25a6aabe554bea1623e4549e97d2dc56c8f845aa650c97a0a0cf35449889840a16aa85ba0aa6847c83a5e2869893d27e27e41c73a562164fc939e6216be8568bb4144ac798aaa162aa4f8cf5356b08512b1ae4f48f8b71268a8989aa2eaa689891f4153b081af24f435c789135542766ab4a14d355751073d42767a82150b09344c27d031eaaa8adafa2164bcd56844f44f57326225eaa869846aaaaea2a25a3423c4c088592b21489aaa11f4b59d1555e442c6a8e72065d5311734544b4f56554706d0a317658822c4fa3e4f51f19e2b5131d61ae968e7067a267a84f83495a8393a23e1ae839130f218e58ca389f09f1a45524c2b49e902113274274f310239c9790355447c5f88f93e0b747cd709f10322a544d741c7d4d4c3))
(br 152
(k 9 16 0x10f0c740c1a68799e9aaba47c2064d51513b33c8fa5e17653ce728e42c82833c8120a51c06d4b48fa164ec8288f88fa0a0bf47ca58a31628d88f88f96289a6ab584b50b4344f467aba4584bc82a5610b4ad150c743c33ca393d2d633297a0612b4f53f1155743293d2563cc1947b40c758bf1a4508818c21e47984f8ca27440a2a39c4ac4f84589312b52c588a340d0f09f20656a6a1154bc3ac4d4f32a239d2b17e17639c2fc959033cc26a959d6a389792d42d0d29c1942e6235154344357d1756b427c5990d35429c6799527a434a388a2fa4342c486885654215ad1aa3684ed7d1621734bd155748283d8498d28f9a69594625d03103256878e71f45f84f8690829164e88aa0610f2749317e3283489f1032a233c7d08b13431c1949f2747909d166588588da08b274ad0ad2042566990313a4f4369429a9860c351c4b50b10f5f420455a6a1625b85d9262d6312a389313b42cbe83e8930f2204aaa6a7588788593527423e9a93b2ec46caf33c23e4b882863a1610621e20d3b29c6790214e5f443c6388d162858ab19e2bd4705798e33c9340c28e8f90b0a396223e42c8143c4f84297e24c654b72fa13a1e5353ccd1)
(br 120
(k 8 15 0x819854f50b0368aea569ea7622a9791704ac4ed5d45445554a6817e639631760da69a2aa28455071323cc8182650346c31c598f321e21e0ca8f88f94a8194e23e4f4ae88fa0e17633d1b22c4ad033cc5fa3e206599150f343c0ca4390f17e6393209f43c27d1f1665388d83e833d034f4798eb17e8f85fa5645887aaab5841d270b112b2ec678b346c5849ea2a25646c4ad0f1f4c30aaa5e10e1a68aa960d66782c6aaa5e8f867907083b0a6995511f3acb10930f347c578f511f554bf45d3509f12705da8e2dc184a54bc2952b514a885286b53443c5391711510725c4e85291297a6a0614543688514a29a859460108691f5352ca26455d5515508a4288f8935140c29a87d10a5297e0bb534a88a544d0d)
(k 9 16 0x2564b4a685f9130a192b2ec93868a2611220a5da2ea3824e61a261863451b11345c2cc6ba6e2b6206a3a0e67a6a08129a3452d42c574689350d741c41d2b10506790317e2ecc31a25dd35033d3b2ec0da67a6aaea360509aa04d13b11450b12468a5574368554890f2204d10eb19b1ec29c4987a93a13a508bb30c284d54d5170d520a102295ad0da1a28ba169e8a385ad172be15e0bf555a109f655472fa958aaa6e0355a145d5d4f44f429c8b95e13e0fa22e5087924d730870eb4145faae11327c61b5210f13e898a70cf4f45783e94681a6a8a86b45b9470595ad40c9e8b2a2627a95902102c2a5a29a11311f5950313743c21e2fd4710285a5a6889b813e618da1d62ca519029589d94f0cf1ad276619026150312b02ec95ad631e1a61e88540d6d51c20557654204a3aca21e5ba5e12b5953b2fa68a2a2c51f17e17e958839324549791f12f5ad0320e14b58c9da1e538458bf16535d131632d614e7a91365425e41d152763d44545d84fd8b40c59a260b762c40c9947c40c6b86b97627435cb346cc30d31e617647d0311f10f13e4ea26aa840c4ca3e23620647d6310322a9e9070c31071ae33d0309d265131033d5a95e421e1d6958879e61e643c5b8bf19e898958c5a3e83b526882ecd70eb09744c9f0aaa1e2366b8978b18934f51f0bb0cf35d1340c24c4085506b23e329a256a6a27e0bb47d470f34dc6252d0bb2c655440c1aeb593234433c8f9861865da260452fc818f210f454b5a9628e44c5d9469a8969430bf47c2ca6894f4dc4ad4d28a4fd0b43551))))
(br 52
(br 128
(br 134
(k 7 14 0x2165392f29a262618a696e2bca0a165386d8ea5344988b95e63828e53b2a2bc4b4578931d4a6986969312825142564aa9a1ce9793151ca79152aecaa82554a29b62269396e4e82dc9d22413a618658952bc8d05b8a2a2e698af11611629636c9794e2568b98e11f22650d7309d12f5144aa562e6aa889a5a12b1554d0c726cc328411f2ac5089594e22e5792a15e2dd5510a2fa2848933429c57853875334bf)
(k 9 17 0x2388a91e1f4284282ba8ea98863915049a2e4ea7a1429685690a0872ec284559b62fc594ad2227a8959aa16713136c505030c309d50488a5615e8bafa65440c504c709ba826d86aa2254c4dd175d449cbaac20c344495a9a11b27428239c8b893274a698e18e6aa7a4a8275950b129cb291112a1b68a816e2c493a8a19551537455170f30da09d49c276578bf46c952ca9eb0a1162626a85d11f0cb1864f844cc31155048b8a731c0d645a564e82aa8a93a2626a8fa22e56844431cb72746a89f2142b4a28853340af2c46a8d31d44b4a08fa31c2266392b0658ee31d1706b88f30c538958fa6d8328ab22c4ac6185398e18e45a9622636c505171174f41b63ea5e5d93a25e44c6d86394e28a568899163548509d0db22c0a7274db27c8185794105793a2ed3d45c8d0c427413623c9d1aa33413d2ecf52848b0db2b43d44686d93a3542c51506d942a2828a6da5e23631d474f42754108fa06514ad30c3542752d1f40f546d3d10a0a14f5151152bc5f89e95a22a5886688511a28a4e87d505171b42dc538aa88d8a72d6216444c34c4a69411134f4c70ab91b28a45430d111e643c85a622629e86193d14e5044ed454bcdb097a825141aa5789793a3353d11547d170c7036d9551442d7d4c45f51110b504a68578bf18e3ac28a8a9ce9ea564aae22820a14ad3d1314440a731c262639164a84c47d2ec4c51122642c8b98e4dc2dc9724e0db1b4bb28445c23c972b418e9593728266b0e19a24ea0866a5614e2824a98e4441131426a98e2c5314fc42c44c95a7651c8b84dc4aa2e4c485a8a53415a9584dd452c48a93150415a98a2269825426cc3156137504ad34c26208f215412b4469761764585f98e1621b64dc879762dc3e82dc55254354a291545ca146d5d))
(br 152
(br 83
(k 9 16 0x2566094b12e22a12b454a193f4442ec49d1541439c31c93a2a4344ac4a8bf0c331d1151c484c38e727e9d93712b1152aa8885684e94530d3547ceb12f09392a25e10236d2716e4e8b12768a89a92b44416e34c578ad2545f89ea561e29093747cf313d078a3eb58b5830d1f4f4bc88fab69a93b0b10bb18e9a921063a426089b95aa381d4a143407525456a8e30467a2211f1626985095e33c4bcbb09531d1540c40c4ad1f1e620a9d881839a6a5889d9352ec31c59c9509d98658c4d4f3206a58b1454186678a192b1a63cc818b14552f0d30979a617e79a6a29630d0d27e0af284b390515a2c50351d0f09d1a612a1213553d22a27c9f204d322236c445432740e4434d55e40a1445671b64849793d574c704e89f31ccf0970a125419d4731c4086302044b31c33a7e0ce9590d08f36c12a298651ea4f93a61836c20aa38db4844093a574bb0d32fc0d322c951b65889082752122c2e2638b594f484810b10754849f12140cae90d3050b)
(k 9 17 0x5c4db2741ae4ea6a2063a88511a0499ae4e8cb09d33c35cc72162fc950bf0971a62fc950cf40cb10cb4343042dc758454bb0bb33cdb23e0bb50460a1643c9d09317650867832c9d27c43c699b628213e9a97640c609620c71768a8bf11b0b734cb10b730467aba3e88589a8f508f36cbc9132ec42ccf16b27a2265d88fa1e0d747cab12133c2425d86ba9e8593a04d88f9569e9761763a844cb70d723e43cbb274c112110b2fc7aa3654d1f19e43c42c90a7e1564f88790b36c51455a0623e34c5f90b08333c8192a28e1d68f847d2b20632ce714743d350cb1472fc46ce719ea0842cd510b4848d88d9b623681a9e13d49c28257c9da367387389342c46d0f12133d5d2c48b00da5da0631d1521a1260ba1ac3c83c9268aa6a0c724c9506d8e721e5d9ea1761768aa1608111b36cbb10a3ac23caf0309a63ac5da3e56834c5792a6a820656a3e15a0ea3552106d95a27c6d26a1aa4087d2ecc10d70b708f065a6a9f86ba5e9e8cf12108f36c4f8cf2ed1314711e27c9f92f3cc35c9082dc5792a23c4b9e631d1f04fa3e0d64a8ad11e32ceb12b15e28e5d82b5132ce29695a3e18e6790d14715e24c6b8bb11e26cb79b687831c5091e1ae5584a93e1768788899e8593a23649c9588f9e644c8790b09d05b93ab58879a61ce2747995e26c51ccf2542ec8988a85ba3679867a163b84a89313623c1dc4d88f39c87a0625e2bc4ad0f17e42cdb2c4c3))
(br 176
(k 9 18 0xbb05d93e9a90d50485843cb7176678a38a084fa6a8a90f2166393a12a66846c1e5154d44e94d25a42ca113530423c11e608bf42c3cc51c6ba2628e878a292d42c13a285351275753d2ec49c9e91b127434cf22c51c454838db4547990311543c5fa8e13e21e5da262ae454578bf4f53515b4b44349da1606ba7a51c9d1350cd20e4f88395e8a835d472ec5f82dc50caf454454a294b2de4eca6b4222ac6a1e95827486a5a67856841caf4d426a50821a6593e135254af14223c9d45444c285150db4f4bb0ab09e9765084a93a85840c63a2618e8390d33d2730c43419a286878a38a3a8683a2a4f53516b276066a06a3a6a28e554889050a11ae4dc4150721e9aa2a2ce9682bd354f52b10b1454148193b13b1034fcd6a7a10730c7990f4d451c4ad1544410285a5a1d6182818cf14542c42d2d4352729c0cf34c20a6795e25a4d451446d354f4bb2b4859150679960c355422a61a6a18e9e86195a21a6789ea5a53832c61a7a0a74344d53724e4ac4d4c310d5549ea2a21a6795e135222a394114125652c4d53728a555152264b41552bc798d635c35d3f19e23d3d2dc1ae9a82bd47135454db13728251caa93544c26aa184fa8a50505095a0a408479354f4bb27412a13a6d9134d49681165daba2bc55c28653a7e24e604af0c32ed354f44b49ea1614b6842dd451674d4254af15d4f45da2a50825c4f4d72b44b49b13d2bc4f82b431d351352053d25a434a713f11e2ec9d040a7a27421c4e91226a499050a7514a089a8d70bf50ca288f15d0da2053d0fa5d90d51c27c96853a7a5150b30517)
(br 188
(k 9 17 0x5785d97e4f53527e33c41c35d1b2068a90b113067a6e8da1a27a36c4dc8988996241d350cd09d4d51505b8c335c7986691b33c5f90b18286a5e09544c2366da7a1636b4a3a6a42c4d417635cdb0cb15e9a93a8aa4e0d52aab582069b90b1574fd5508daba236618ad14e4dd3d51c13aaa94327e4dd5335a5f42a6aaa0a07991f29c61847c9baee53d470eb2dd554bc1825891509f15e18e07b3cc4f8b71948930466a3e2541d68f8e720e589162b41e68f86394741c3045593d40c17741c738eb51c6b8bb1031ce8f8f34dc6a94e20e40c5d85fa2612646c46c4a9622a64e84aade13a2b4ab04e92a304c747c27483a2a13a62c2551b1aa9e9869a87a93d16e2c46684f4db2b44f4950baa3640c698c70f52eccf0b119e2ea9e84e9ea07533c274b141c51d0d30c30c82a161131d4678850852750751c798899763162ea8da7a0bf5d50b09a97633c8290b0ea2144a9ae19e869160952dc2dc9789f28616e4bca192a6188395e25e5da2a0b118226a4ea8e35c40c7a90b20a5d8b18d708993a674c69768a8faa0a42006193a5592a30466a7e8f8bb5345354310d4dc0ad1372751f09ba8e5d90b02bc9d15a9391f5ad5548421a47c85aaa44d2f014261a262aa50ca706594e9ba8e1420fa1427a8830ee2545684e9d62fc25446ce715b3ac9330c126798d31d64c8a38f30ad50c9f94e8f88f88f8ca1dd154d511)
(br 68
(br 144
(k 9 18 0x5348288587a976a08cd0828da58836c4e85d90533c674b717e13a4a8c719aa08c20d31f456836982ae88f90527a53417615417e9e8ea5890d20a20aada820ea678414aa9622ad0b141334162a092a0f5504558aa93d2dc9d0adb1619625ce716e54c639821ea6149f47c05d25cb150c4f4cd02a9624a85884f9e2aa8738f30b74ac2ec9f2743050d5ac25659ca195521aa3858ab61629e8cf12aae91633a28e20e42d9520aaa8858474f42aa2ed3520a27a858f30f10c131d0347c3050d08d0ea2769692f0bf1ce1a64552f09d42d552fa4144547987893740c83a6ac384349eb12a78698ad041d0321aa390b3055d29c27434d1f27a13a15a5388b2366584e99e31c13a12e8991e22a13aa384ea7a9b94f09693a4f4cf12d10231c69a3e0d64f97610a5f84e8a709d18e47819e3b93a13a4f86d47c4595e11f1ae16e6993a33c638bf09d2bc950cf0f32bc2bccb08b34c174398db26e4b48d9761e23696216e0e625cb108f2b426e698aaa7e5382dd354f42b42ed1f1e615a3595e16e3c44a9166684e89f13d2c44985d91627a31ca70c709f35d6f13d0753d48f0f51f42044584591e1f46389a8bb27423c6389d31253a8e17608154c2053718e2755509b8c75542ec459ea9a8408c74f45550547c4150b30517)
(k 8 20 0x33a9393725622a2ce45d3712b31d3d08a8f52c42ec458cd4f40ea9e8f530456aba1ea255991170c706ba2e46c4595e17609d6a4d74bc2b45897e9ea6a13a34c6792b0b72ac18e8a95e2165f8c14344ecb283d51350417626ec290f23641d470650bf25e16266b522551f05f91f20e4c86b91f11b41c47d2722c11631d1f29d3d4d40db51c5da364ac751ea2164a85da6a9e90f0b145d5d053a7a2744f4951aa4084bd5d16b2ae97a062551f25627650d470db3d42fcb145c9388b87990347d0f12f28e23e8ba0e14e41d3d4d55510722643c6790b282a689aa8a08145c45c6d12a13e16e6993d09532d3505549d27a5b88b95e14e5d9b61424f4aa94131d1505f8cd0cd1822ae8ba3e25447c9d4d4ae9452821a622663a2a13a67a1a788cc93510b4352d))
(br 80
(k 8 13 0x2269d95f31c29d1f42c93845a3610b29c5d9ad0a75752f12f04fcc74ad0b08116e41c57a3649cc34f48b84a94e30c5b8b134c5d96309507522e8681dc5518eae88684090d1741544ea56b896555415e538bb1869ea2a18613e31d151761568184b85d9ae2bd1b10704aa2a53a1a0cb454554959862aa5da1e18e0ab32d030a735c698f347c1b65889d22a22a6383b86ba0e5b85ba3e2566147a9768ba6a21e0cb4d45da7a27a4e90d5342548a840814c5531c9519630d15176aa86d08594e0f32554d43412a8aaba0770754ac7a94e19a36cbb14711334c47cf311f32c5d8db2742865389b99a2ed154d511)
(br 20
(k 9 17 0x1b623e4ad175c4638254228858958c74bc818eab88408979b64fd6513b6b53d0952545d8c713e2fd1713d30c4c88b91f09d43c36d15103264a711522e1a6aa869a3e23e878658bb40cb14d44d44f445881a6a1f4554d32c460aba09928e538658c34546790b4342b48a95522647ca790d4443052d29a0bb05da6e47c751174f44b4cf2b41d49e85699e4a84aa162aa4d5151551ea6082ec6b21a16f3cc9a8739d65392d10b1f43d451cada6a23e26e7991528e23e8990b5543cc469ad4f51704ecf50bb6549f94d4b48289f87891308f49cca88f9ea2b5470b75355515523e9a851d551710b745c4ecdb0eb5ac7516f234d682f91f4d4254aaa9a9e986082aaa42cd335a5354f27427caa881a6e12a4e8aa8732de12a78a2e17622c2747513727c818fa0754d44f98b0788eaae87d29a186196789375546b05d8ad1751d53d29a4144bc898caa6e5355523c1d414e3a83a91e458458fa22e1165b93a13a5683e89711e818aa91728e22e9a93e8f962908a3824e45d6709709d25456a42239ea12b1f50519d5941764d85884e9763e8af45409d51c3d48a96e3a88d1153cc2dc798cf2543d4b28cf27c48445c9d0fa1ea46845cb10fa3055d2ec6b1072da594a7845c5da2a9b883a0a1174545c48a967242a388a9b61e64a9054f48f0bb08bace1625fa7a0d68aa6a0c72264e9051ea4ac3d44f8be9b609f274750fa30482a422564683a9320cf2744553d2164a856aba13d1e644c9d4d4d711508999e26e53d1527442c5b857a2a4a93543541)
(k 8 18 0x9a86ba2653c1822ed2d4ac3351f18b2764d51529a27a454ae8ce9151f4674950af4d42742ed3711326eca92b1474149aace27a20a45446cb2893a6a26a6d857a2a9e93a6ba82036881aaa9e95d1d44f49510a20e0db2744aa7a24c4f4a70698cb2c51f4d41f434c6793a13624c4f4a0955274db10a27a468658d315e27a6792a31d153c40f645c5693a20642841ca69372264d49d0ba93a504a68a08ad14e9aa7a6b82bc6d85398e30c9d0c715a4288b1ac0d6618d72bc31ce72162ec42d4f12b4bc9d04bc9d45d3755411331c8522a468568428d6668554b709d2548384f17e3e846c7891613a13a538c31dc11a07b30ca7274c715a8f88286d84e98e22e9baaa60a420cf2bc0af29ea0a2a1868f85b8c333c2dd0f274468274b72645f85f82749533c9a830c9d47cab09d3050d))))))))
(br 76
(br 136
(k 9 16 0x2063450d24e969170939d631c6b9171ce10d545034ac31c868af12f35c618938af18679834d3743c4aceb4d425443495aca20a2144985389528421a49af2a88598b72a22f2538ad1845e42fd0d1d44fc9792b22e12b25eb29d629a738f327454431c5fa1a61424c951a2aa82dc6b83993e2fc1a24e98e89869a1e12f0ad27c9d12f2bc4bc4f8ea2fceb0618b71793046ba262fc669e62fc638b65e4cd1562cc4389d3ac544d30c743c3044b89d3cca74d51f034d1328631d1f22e21a9387aa764bc2deb8889b0a14a86a5a25a44c879a22f2ae830887b221ae23640d0d1d47a85948db2256886aa2061a26c893a26e1b68d8a396344c43cd711340d790db0b3274d14d4cf04acc10e42ccbc8c21662949d04bc9f860a6eb28a52f2255a906d97e2da95b2a0bf53c8f91b1375e5850c3285510b35540a7195651a221430c49c428b33449d0539862fd550a70ea5086156b2952d42c47c21e47d792864ad350cd09555436853a6a16607a4d4c71d4a101dc47c654d57918e5549d031c31cd30c72752b24eaa94f15521612f0a713a87aaa698cf0a740d37082aaa16f0c71d5553ac67a3e0c75555d34515)
(br 160
(k 9 16 0x15e1b6478d725631d3d26a2cc31d0d274206ae89514741426e8ba2a36c5c45d0f517e9a9621e60eaae97121a0bf1d4a50b88ea3d4528868ca4ea1625a0ca26a6b840cd71d445cf54f45950d10d454cf13d22a166b888a8b357419e9e9371ac4ac4e86da6e3e830d654d416515e9a90b10a4149d2ba6b8b2831d652941371d56533c25c669074d444c8593a25e4dd1543441033caf08399e818d6a7a9a86da1a42c8a86393d02b4b140d3508d99e11b36c85a8e8685786da063cd154bc6b42069a99e27a53ca1a8e26a2551503cd3d2550b49d7919d0295651eaaea7a4b4335150d30e71a6858db15d20a3d53d0cd17e28e639034544f4cf12b27a798da1b63d446c8b86b94741ccf25610746c4bd1306050746d430a1a8e40d170d317e958f304913a22e7a9ae9e89e8c70af27d154d4184518c119a14a558818af25a46ccf0ab35433c2dc6390a4e8b191b0752bc4ea2a8691215e44c638a393525a3d446c34c23caf45c5fa7a5890d09a8eb0eb41c8b93e26e41c41d1327a17e4dc579d634c7aa8e20e0ea9b83a98e20d0345430c41cb116619a3d4bf42c41c19d1303e9468188990720c28e8993e20641cad0c709f36d0b33cd1)
(br 168
(k 9 19 0x5549d840d1f4bc34c61430c5e4cf40d1b1854ac1aab894d171256979420b72068f9a20cf4ec958ab9034bc4fd1f44d3d0a2a161ce42c5156510b1e695a3e11f256b294d4dd0d06b89ea0e1aead840d794dd1b10315b26e8d93d2842c42bc9d90343d2b11b4343443cc34d6f1d63985e4ad0af33d031e210f20e40c2cc6d34c6b8f10d3334a147c35c9d834d7328419a50a3e13e33d0344c2069584dd550c3a8a3ac41d3b64425cb78cd3451f04eae66149595526e898618bf0a2a565390f2c644c4e85799e868b588692b1868fa36b2a6a28e0af2cc7390b4ac8d91336c34d1f11b40d710db1b4256579372545948189f1669a851cc32164dd0d1470b5a1a9a93d25e4dccd16b0b72cc2bccd08690f2544ac8593e2cc5b44f8b321aa98a393d2a642c4f51f2768189589ea3e9a9865085f89793d5ac4d4cd2242dc2bc204b734c594bf19e2562fd0d53c20697834c44cf321e41ca14d455c9b9b626a86af20b7a3e36c67a76276a2895a8615e47d4727a46c5f53704dc9f1d68f8758d341c4f483a561b68785188795e46ccf4d44ac9ba1620e4dc3ad1f1632da1a68990b2361b675a562ca216b8aaa16b4ad0319d2262ce44d953326d4a79a92daa3825c9d08527623cd317e1a6578aaa0633d0f4bcd14541a233c598e71b68d844d1f4344ac4288f8cf3450b0688e71821a2ca835d352feb594f46c2dc6783451f0db434c30cf2fc30cc143c4dc9591f2bc4d49593b0d742c3451b0c344c4ad6b11353cd35bc30c7388993728c19e519ae186182588cf15a878679a208b47ceb1371ae47c43cd134c46c2aa9793d26a3451f0db434af40d2d)
(k 9 13 0x4bc34c9b96e2fc67a2e1a6256275552cc16e30c938bf554db02e89505b86212b5c43d1d436942574c713b5947a90b1d57946c818c74bc46c63a2a20e4ec28463a5e95aba15a47c2752f0a123e9588a9e612b36c8f9031e65950b6b4256a391f0cf11b2bc8f8c719140d2f1a90f52fc67a1623e18e47d472360c742c42cdb0638ea81a5e50ae29e82851713745440c2ad1f22a0c34555519e2752f0608a5514ab903061a2a50a1625eaea1a0c22242bc9d1714f54d0a70cf1864e93d0a3a362aa8b87590347c8796204e9664586d83297e2cc7b0b125412a13a32a3e23e6790623e3eb2223e1dc59a2a0d31d41d44acc311736c879621a62c51f0c7031c7528c5787a124a728433c41d1510d1d6574275150eb2568390f29c4ad8b46c6b9432aa43c2ac6b93e2ac9d90f31c554eb09f3cd1f052aca2750d0c74556b058aaa434434cf0b14ac3ac50ab613a2063d8b1ad6206ad93b25618e75a3e16e8a86d8c13d51722535))))
(br 68
(br 104
(k 9 17 0x1460ca2ec9f0bb29c63821c51c12c6b2ac0fa559b66582d1212344088789f085a8e1d643c4bd0b10f2344b21c33c3cd0f28c89a2e33c5590f0f50fa4f82483f21c27caf0771ec27c3190a6d92b43c8d9170d64348f82aa2636c8a9025d82ad4720e12d2262a9026393a2dc174408931b610643ccf046d3520a658852ae2bcbf0a7067a765b8bf05d21e0eace95e19e15663a060c222a5545d0418ba9090a16e36c504af2867a88e0a08ba2ac9795e10f2bc4299e19e658810ab2742ac9f0c715e24c409461a632c126484c71b6316678979a6838f32dc6b1551e635a5551529a5141753d0eb21e3cd351028f92a29a27aa291525a13e32ca3851ca2a1e698bb1473cc6d83da7a355350c722a4b50b10309f11343c6d84d4d341cb711f3cc7582bd1f11526a5b90b32c2bc4f50b2261a64bcb70b713e2350f10f25e6d976a894219a2aa22e9a95e0d31d497087a6a5186688190f2bc2dc970753ac554a345428c659ea07a4a826e909b647c9689bafa19ea28a093f25a5145151f07522e534a0a6e5b85b9451051349311713741c879454d4730aa92d1543ac4bc2e8670ea6d82e8f21f5150a3051a825f445caf154f520a22a15e7a87581b6a3aaa90890aa22069e8578eb0af40d411d41d5051241b62aa8a4784a8135174bb1dc28d2b1453cc3982e8f62a8578a3095174798da26a33c33cbb1d634c7d0f50a715e9a905124ab028cdb1e61b65d92e25a8785085089312a6988f0bb32c1544a8753ccb70bb23e12e6982ec4d24c9697e0a1a0a5187512a28a4b99e2822fa5049ea2a1561d53529a13536cf507521e8280d6a087a0ae2a92a57a3621624e23c0da5192d50c40c9726a1f4cf0bf3cc41ceb354b1)
(br 139
(br 144
(k 8 18 0x53c33c2a64789f2ecbab3a589536541eaa9aaa1629a97d15523435c2ed9d5053709b95335caa8eb59c2ba504f553d470579762dc504d7040d551ea2bcbb14e9b8638bb26e67ab613e17626a6ba6e26e4a826ea0b3a56cb114153caaa2a0f52c431c2dc9d1a66785789d45451c6ba6a1471a632cb15550705fa828585f8cd0b73045685d8ad0bb3054707512a294304f526a5884790b27425c35cbb1a631ccf44c1ac2ec8f09d35caa84786090b35c4e8830d716eaa8969766385dc73aaa28e0eaaa91e206b384e9353426b9ad4dc1a12c4f51e62b46b86ba822862065d85d9ae3041eca193a3cc35cad4d51b4f418e7a9a115726e5ac1d6a38f118e50cbb856aa6d085b8814bd5514a0ea2bc588930408ea4f87a89bb2a2eca50752b454c6393a96869a0a1ce0f1206cd94a0f6275771822b45552f0f12aa2ec5696228e50caa96f2ae31c9f4d51f)
(k 9 17 0xbb2848a97d514434a2aca0ee2ca498758cd17632260a3e12647cb112f16e4e825434cb147c615432b68181d5652bc182819570af51c6a84e976aa84e89313450c2ec2e9a63cc6a8698f32dc2ecc71b650841ca5a0631c176589b67aa6a12b574a19030caa8a8a8a2a1a34234289a5a07513423ca135a4144aa7a28615a3044549d27cad93d0af09d4546089e97640d771132ee6785549d13e29c528a1355355844f428458836ca11622b45da7a3355d05b8418db2ec32a9592623e21450acaa28a395e868274459ad4f4868da808568c11262dc2fcad16229457a862dc2e92a176304d710166450c4b5610d70a195ec0869ace9ea6a12f19e16e2949d4d44d4ad0bf09d2dc668a518e4a8c21622945691e13a0e618cad1b406d4043d53d49c59c51d4312a4f46ba5611b4f44f5271eaae85ba5a1760bb35d3d13d15e27cf54d48b0b297624c828d50b12c29a8bf19a19e5289a9823e84e8cf09f14a25a55d131ce5d85d85d90a5f81765290a2fc4998e0bb174d509d2542fc738b733433c8091513a5785d8b70ee2bcc143541))
(br 83
(k 9 15 0x9e89e8639032044aa161431ae5545093d2ec5186b98225e639021ae4aa1695893a1e0954f51f09b92a1760e61749513a3352b09531c2550309d09d31c8145459451c9baa220612740d6b1e657c4052f052a5e49c4bd2b5954543449c87885a0628e2d639c7997e868818518bb31c9fa5e21e9da5a14224e86856c9592f435030f34b48284f96e31c4f8bf4ac938d71273cc738798e74bc4bc58a068a84544552b34c73839d2b24e65895a9622a9d8a39153cc33c435512564550343c3ac4dd3b0e758c5e4f30cb1e633c4090d40c19e338c108113e6584f90312a3d9e21473ac27cab2761d633d030f114327ccb1e6b589787b31d1f4d420a39c4dd034ec83881943055a068f8e711f2868388f9ae9a89a84d49d454869e620a26e41427d3540c4d426a4fa068f84fc9f41c20a8191a17e434f311f1e6c488f88fa061e640cf11565884ad0d26e19e2ed031e61d68f9cea384b4a18aa87d2ea4b452a8e818869e60d35d4ae8698db18eaa88541c3351520a1e626e81a6a97a7634c9e8750a54b4aa8428b593a4b4bb12a33c25a638bb32c31c31c8b3341765297e0e65549696233a4b4c142d21)
(br 69
(k 9 18 0xa385d8bf42c22636a064fc1cea684b4bf42d0d1132369d86b50b0e72164087a92a9e89593d23e8288687a90d28e41ca1a1e1629686b96121a19ead887a5615a2c4bf46c21e58a2609319e2ed0310332c8d9622dc608d718e2545fa1e44c2ae4f8ab3ac27cf309e97625c669ce8fa6a18215620e788ada36588554e72ec3c442cbf0bb31c8da7a0d60d68399e13a18233cab0ca1ec54c678b72042165d85d9ce1ce5f8eb46c33c838b71e642cf111321614a4f8bb31d1f079a3e18e738bf10b33d0d48442c33c4fc5fa562be898528f510342d2720a9e844cbb4d4216959454344f4938cf12b39c1d640d2b14333c8685da26a39070bf10a09a608214bb2950b4855d0868f34b4a6879a7a0bf27a9392b42c18eae92d11343c8f92b4ec82846d3b2165d446cf511f216a99051056b442c9d8aa8bb162a392d27aa6a42a784fd1309e9ae18b4fc51cd744c59c9e9052067384a90b10b5749a8bf21a2bd074ac2baa38bb19e226255010958d751c2c45d13d36c52a1606ba7a89a6a93893858852a1636ca6aba29a5752b0bb13d2741574f4579ae4aca1ac627e1628393d5e5350a517e1766085f8c14d50d46c10751d9d0e71032ecf51070bea2620ea194f51d7910716e2ec41cbf18b39c6b8c74f441c758d756c4f42eca527440c50d070a535c1622ed433d4cf0a5434226528c117e0756757519d4150b48541)
(k 9 17 0x6a86395628a5d81ae499761032ecab11a25441c7a91308d2540b42ed1b11a8199e5682350d0c726a10a8689f9966d88692a0d72ecad27435c4d49d095484668ad0454850845149a9052b42747709d3d4db2dc4845d84bcbb1212dc4844851333c484bf13d05db529aaba6d86b86d8859264b4bf0d740c73a1a0ce1b65d85d9134bc2ec2fc934ac4f446c869769a85d93d5742ec2ed352ea0f47aa42638338ad0f5404952941473d53b12142c8a8455214bc2c505121162aa85188788da425d8b0a2a30467a6a21a8082752b1b630413e1b67aa2613a8a8b2a369a82f25884f95619e5d8d71132953540c13e4ac46c4bc9d2ed35216404c710126a2955d0f504acbb42c27cf52944d51510b2fc2fccd0bb30427c838b717e58a420b70db2ec850c710a26a4b4bb0afa2610318ec5a3621644d2b06a5372568d85ba5e6daca528594bb304595150c135466a1aa0850515089a5e1b6294b28d55352f2a25d8594a5031a3625e44c7394a2ca95976a08cd01b68daca455412fc504c1434176a68c120aae84e8a6a1a40813a8696e18e434bb06d3044bca5206176408b14b40a56147a905624162ce9051ea4554105893e35c294bb5352153c7d)))))
(br 104
(br 88
(k 8 15 0x555072564f481846c27d2b4d47aa2619e85881a5a12f0968e6518d32b6b789792e52d0f13541443c8291b26aa28a98db20614547c8da6a4f44d53713509f24c5b8db4ac82840d3742c2851f20623c154756742e8d520a6249a8aa8b7b52b2a5e8a84bd0f09d514514f320a40c43cbe9354dc4551317d26e85841513216a98818f317d1034bd0f0f542c8291e16e3cc4ed0f21633d1b4c44ec9681ea518af13a5152d6546a80faaaa2ab286792f22e5953d12b5f4a6a0224e4ac838839061d614620e57a4e24eae84d49d8db22e578d345445c9761c4ec8bb3a21633c55507041a6a7585f9e6ad834c9f2762bc075a8ece95e1d68f93509a3a92d1e69782e84d8a712e36c7512614725e578cf256258f340d21)
(k 9 20 0x11131ca74c44451f1d48093d08106705f0674bc4bc8f24e2964bd0f07547ca70a70ea2428398e61811543c6714e1d48f9866784782141392126a6191110736c3994e4f84bc8b9a614e678879961a630c97a3611543c0ee8799e2028b9b610622a4387b1b624c4f88a8ea2424f48d90725c27d2f3acaf08589f34c24c23d0b25e2166a89391711f4449f12f22e55495a6a1551d46a91a14e27c4ad1f204eb0a7049a2e46caf36c45c25e9389792e2f849ca723c47c4d52727cf310b33cb32745b86185f9261b624c7511508a328d50db15c4d55128e5f83aa1617e8088a99e2224e93e13e408404499352fcc709f10713e43c8b9112424784c4db10f4449a93a0ea8082751113d2043a9e608a5f88f9114dc28e28e859552423a83aa5607524c6705705742c4e90727c26a3aa7a404c729c2221ac6d93e1b667845c4048f36c23c6a9261aa908658eb0cf36d1127a0ce0ce67a6a3a95e0618cd12f2564dcd31d451a2a3cc34c34c751372045194e22208a4191f0cb19c3a99e1454550127a5b92a18e21c0871d51f2bc16e41c41caf13d0c334d0312f222758ea8a88f8b718e22a8392609ea565990f11e27d0b0811060f50b48f92f3cc30c9e8ba16e0922148119c18e4093e08127a4ed1510f4c44f52f0f321e9a85789796e9b89b89d49c15f4c50b31c4d50d08598e4bc42cd31b62bc454b74447529ca1))
(br 139
(k 8 17 0xab81dd1f1ea508959852aa3351519e4b423c418d711e31c698ea20ca70be9ae0f63a96616611e619e62aa20e2268f8ea4f47996e1e610351d370478ea8d96209d5bca3858a161ea4a93e023c75275550754f44a89f2344b43cd3d2944f43a87996260860b2290835a27e9a8af1aa9e85542cd3527a6989a95e8a9420d74f4ad9451ad0ea4b50b2942164f4a533c13e9a89a89a96e2cca28514a1a6a61a2a21e35c4d5470db28a8a99e21e968aa859a5a8583cd5b057a6a23c6789a96e3d4951ae9e93a0ea10526a53a7a60ac214a23ca18a125e35c255a112f2de29e8d8578d30d52753b5c44544bd715541ea9eac2162354aa8c7574869110cd09b8da47c669852c42dc9d08d19d5f49514a19134c598958c74f4a795510313a97869a3eb88b288d32a19639c67431cbf594a51712750d51501)
(br 97
(br 88
(k 7 10 0x9a9211451074d50310736c40d0f10f20e20e368418f34849593a26224e47cb303a91622a798db48447c3354520e1e690a0647af24ac7aa4298935202284a2833c4acaf1dc6589b0e70f52bc8391e818839432563d44d4bf36c26c5f8cf2cd1b)
(k 9 18 0x9f15d2224789792b036d1523c404c7334a28a38f54f49525a2f23353501d4cf5e5210b08114b73349520433c2624a99a42835c6785223e43c838e70a335c2dca710213616e1ae518a74ac3553d0a38ea20d071473d5210830aaa4279a220978c6538b707a94e28c578931d424c834d495075a3e50c808f522642c47d211211151d69aa0e23e2dc42cd710b43c4549aa0e16e2bc538d749d2b27c41c8f9132422dc8790b20e484a719e10253a624445b90747c85098a3e13147ca70f542c47d4526aa5820d214f429c6b92e1115c425c954042628791315541c3ac8390610695842c6512141c9f13d404484d749cc708990727c8584553122610b28d2b43c43c6b90740420e14541d2727c4794e113444538bc90a9784050f2bcdb1270f329c4049796e31c42d3f05f25e6b8cf12b39c5ac31d111024ac39cb747c15e8f879a3644c2bd2b11f2564f8cf4d4b32742ca8084590318e9e89e8f54c4215450274b327ab89034540af2cc2b8818db23c4f4c71d449d2d0a38ea17428c933d42dd451b431c2cc4fa2a103455470c721e85859a3e06d8a64288f88190f4ac7510345427c7707522a8394e4082a251c75454216a392b13f28e5457d081afa8a85ba3e9894d15d13124e45483afa262aa94d40422a1ca8a11b1d44ac1d4c72dc3d83a91f24d3d13d0b71d4d503507510b22a47c8783a9e6988a61dc2a91120e05f4ac0b63a9ae51ca68831e69e9024a85787396627c1e639c8a9072753d08108792a36c9d51c102275151ac2742746395e0951d4b713e8f840d0f27e47c7392620e19aa289390f20e4e88aa7a09f5151f11f31ca74d4a114722241c28e909112544ac578638731072bc9510209f0ea6394529d1f0b09025145153104fa0a9088895128a4f49542cc1))
(br 83
(k 9 17 0xb721e41c20e5ba5e102859a616e758878b28969261269ea161d61b64ed030952568590727c1546d83993e9798e1b65790f21a4845192b09f20e13e879a61e634ceb2dc2dccf041cd32dc2dcf32166d82567391142c799351b69384ac812228f9962166988599e598758db0812d60968ea1f9b68584d50f33c20c9f31c9d17e1451514446d91a09d9b68a84553113718e8090f444a293d2544dc08a31c9527c1cc754d44d43d8a10cb13144432d350b32849f0d32dc4c485434cd0869113cc1e65ba1e26e8182dcd30b73351f21619615e878d31b642ccf10b20633c36ccd11120242ceb11f2062560ce8fa16206979a65989584d4d327c6d879a4219a216514d30db4d4738988973cc34d2f0db2bd0d2fc51c968a3a5e1269584fa4214740d2727a0a7a2281a0226a28e4f87b25e4ed1f04fa5612b4451f2027588188192f256909b609d4ac9391f2ca23e4ac93a021475d5111854f40ea428d727a9084bc9ea0696827e88a624bc938b2a8a1ae51d215750b31ca50458269a623c6d8b893520266a8a2022ba598758974d42069a90b4c42ba8a92736d370b320e40c4f88f484b10988ca09aa893503ac738f347c95a6242c838ea5941074848f9270573cd47081a429d849c9f14518e8fa6a4bc8584c4a38caa6e3a90d0739261ec8586390f1e62aa759032a22064dc6389b51c9f5e511254414584752ca2553d13708f51c8590526a13e175452c4c1)
(k 9 15 0x3382cd6d0b1454a312e1666999e19e1153548d88f2c44b84f92b0b336c9d32c23ccd0cd09325a528b12fc28c24cd30a533c3acb10953344ac96898a2a23e90849ceb1ce5990d14736c35ccf274b702752147c39d0131c142808c70bf42c404cf1353343348d11113133c4d56512651ca50e717e1ea67898a02334b157435426258a3e42c4a95d30421a21640511111088a0295921354950668d52bc69833caf28a6588098e8d92722647c9584b5011849e9212dca504992a14624c8130435ca108188fae29e8bca422362aa90a62588bc88da622622629d911404234528811261666088f21e27c588468d50b32545897e85888849d79484988cd1471ae43ca533d5d0b315e294508304bf0932cc2cc951422950b06396e334254bf0a52bc4342553d35427ca140419a57810cd52dc46c54d031032cc6994a67834d3f25643c96828ce71d636c67a3621e2568da8a13d5e450810690af2285350af40496927354b15ac8b))))))))))
(br 188
(br 84
(br 128
(br 154
(k 9 16 0x28d031760e74cc41cdb1433ac9b873a5e2867b89794f3cc274a98ab26e2ea0d64e8af31d034544544bc6789ba1e35c6588b40d0d08786794f2a61dd0312f21e5f8b54553105993705596265a0635c4cc6590d39c7b84cccb0cb56d07067a062ed5310726643433d0f52c1167385f8cb45483853a06758659e6938838418b317e2859f0b315d33c21c4590d2fce715d3d41f4cb14f40c9f98e1e69786596e1b68788684a98e738738f321e5f87389314f40ccf0d10af32c4bcc710f36c164bf41d7310f12621e578868ab32c52c2556340c2fcf54c417e8396f26e56a461ce10731c5f85bcf72ed230b992331c12a638be2b42747b97624e5f89391675897a0613312e3dcb71662bc5d92f1167985d85f9e640cd704a9162065588196641c878bb33c5fc2accf1031e6939968f85d833cb71d636c3dc4e8cf2ec47cbf0c28ee2fc839aea98798eb0b528481a6e17e025ccb1f4b7274679375842dc2dc499ae36c4dcbf10333c1164f996328678b30cf0cb1166b8eb2dc4ccb197609132c4597e8681968393a16e28cd709f2ec678bf09d58c24e4cc24d412dc5f90706927c13f32d0759c671331765085f9ee17e27c8b2ac10e3e8a50570f5345531260ce5a824d6526424ccf0d110e24c5a8990f24f84189f2ba48c5584993234843d031423d52f04e99640d4131d13)
(br 152
(k 8 14 0x23e2ba12727e8d91f22c47c8da6623ea39e62ea97826e6d9434bc51cf329c2da44c5d5034bcb514f2da2daca86390a2da2daa98b6a06528f521a1eaae94d0818ab98ea68a69b61ceaeaea918998a711b2d43d46daba29aca87a94a07aa9aae85f91629c328b55d410349ca70bf22c53ccb06d9ea8d853a3ea2a161375d49994b0ba98eab881aa60cf40c274c749c9f82eaca94d2545d4658ba98e36c5f94a19e08b33cdb0a7a7e5b89f98e27e5fa8a1ae2ea9f8b710a5f4b509314f1ae818b554d1b1570cd09325452a362150d16d29a27e40c1268198e2fd7507d32d1303b92623417c5d14cbe8298cb36d7316b1b624c6793604da066d8e71f439cb707d53c1ae2e96a1ce2bcbf45541)
(k 9 16 0x43c978879272662668d8ba0e751c8b0b71474dc428a3a4e14740d2f0850f32dc49a36b289790b08b46d950851e622627e42a3e1132dc42a5e10a2ec65a6615d4fcaa97525e91842ccf14f4bc46cc095d48c1264c98e4cc95534042a5e48c995340cf236a293249d650b28bf264610a2a7e4585fa66584a502c2baae699963031ccf58c838d706da5e35d3f40ca58ba90d14721a2dcc5a5e54d570db2ae0a3ac681aea4cd371751ae32c59458d0314f0cf4fc57aea2ca86a6e067a6e36d3f29e41d4509b95b17313f56ca7b32b296d14f1034dd450638cf40ca78b75d52f46c31c8588985d4cb0f346d6516b28e85832d13554a2a7e13f32d07029473aea2fa5a8ee5144295554c53c176a794a2aab588d8d7286a38638ab0d727c294cf44c29467a0e81a4e08b12607e5d82293aaa85d5030cb06d9071f42299e2fc3114d214a505f5632266789b15a554554d10aaa1a5f8578db12629e73826cc740d7525433c5f4c689f8935d5570c739c16641ccf40cb548d4108d8639b62fc46c6d9760bb18eb58ba2365ba5e0af2dc2bc44cb710a898e71e69fa4e1e646c738ba2062bcdb12616e39c28d070af2fd330758af2dc2dc5d0b28578b758c8528a10aab9b639c15e2ecdb40d2f0db16329e44ccf15328656c8994f31c53cb70db32c39c6d446cadb2aab8cb2fc06923cc715e2fc67aea91a82065a4e0f7175230baa461ee5b891a0627eb28939963e8b985faae4dc9385fa0e40d3310316e0babe85baca2464996aa0ac25742fa36c196898e720e5b89f99a99839d3354c2dd1f06da862baa58bea6e4fc54c4fd5d296b882fc6dae62e67b8b70bb235410738ba47c8794b2fa17646927625230db0db3442a68797e10f17443cdb31c21a5f8be28436ccd11326625c594eb2dd2f55515)))
(br 152
(br 86
(k 8 13 0x10b11f344908738bf0bb4144b19e46809646a1634ad612533c46caf12f3d4539050a740c8791b33c5f89295e15e7b8f66d89e8cf1ce47d3501a4cb274998f721614e274db10b33c3d443c650da206428724f85d8af0bb3dc5f88799e11e1cc611ce1b61b60db59c5a91e5d8bf19639c7b48c39c1ee9a879a7e8792110526a8f85d85d8d211e6784593a8d96e28e1ee828a787ba0a47d230f711f39d0b1450f748d0f0659ce4d439d1f0e743c85891841a6a47cf746c93)
(br 121
(k 8 15 0xb722639c9789297e14e578b1891a9655c9f9271714844d41f4459761764e8db19cd15144587d29a5889343c21e35d7317e0d543d5744d4705150353c2fd7115caf9a2634b688194f27eba853c6893a1a249a6a2a64fd251452e24d4a747c39c55c54d2114e9b8909ae1ce9192724a2068f8b894d0db40c434818db23e9193f43d330bf1475d444ca509b9ce9a89aa3e27e6a82be8fa6a9385f89b91f4d52313515326aaea422369289f873a6a36d0f3dc294294294e76acce865b1e284494f50a540c1625f88193f43c5286b93eb58878f50cb63c484e70b114e818818cb295470f7226498a98a9a9a8fa161272a60771853f206a092f2ba1662fd4f0a093f35c5f94f2a647d330bf0f519653c8f8a08ba5b88d1f4176274a78fa24d35043d4b28a17ea191f4d44d52120636c36d2f29d15)
(br 107
(k 8 14 0x8183dcdb08b32c33c4fa062367386da4a20686845a8e2dc7708f2ec6784990a07714ccb1534f427c22c9340c5fa26a088d8db17624e44c8190f054c692ed1f13e45822c9533c22636c8783493e4593a2262263dc8191f22c93041a0613e3994e9a87382dd1b21e2ecb50b544c2ae5da4a29d2f057cbb36c36c4d8b331c14e6d94732c558338cb0ee214a50cb1b650814a30a1a484539ce0a74847a92612614a90a3e17623c5388f92643c22ccf40d0b)
(br 135
(k 8 15 0x2ec8f91514542c11a17629d6b28e858ae8a2a0658935103085a4e23451a8e4f89f926658b711b11f09355d2314626a89891a16515232baa18952969a95717126aa3845a9a26a246a29574348589995f4fccb07b1462e66583dac21163b84cd452c45849340ccf12f0a59a211a31d5d0934d48fa464cc24c9aa261a22fd0b27e7b846d3511b50c4d4538cb13619e51d0d48c59ca795d42c32d330a794e56ca189b40ce709311e26c31d030a3a26ab8af1130ab8f627d034dc41433c82a4613692867a6a1a28a99610b32cae94f0615142bd572fcdb)
(k 9 15 0x55c6d8b999e8990d23e0f52fc8f8f70b199663a1621648ce71270b994f48c5d51f33c48c6791f2bc24c5598e39d031671531732269191f11b2469a90b3dc42c7b9b618e8188f89a84d461504f720624c998a70a71962fd0b39c0eb434e712340c9282c5031b60f52fc53a162752722626a42c638db3dc40c32d0b47d4720c4d4978db1ce20a758758cf206998a19332267b8a78bd9335aca194b27e54c294534db57449c39d155050b10519e39c928679331034bc73a2a36c36cf71152064cc33d1f1533dd1309304da2a9f8a2a9e4948992f1ee1268fa16b889a92f22a23e36ccf1412067386d92f3dc36c6389399633c24eb59ce1250e49794a24e8191f42d6310324214e8f88189344c40c6d85399624c73a1614e14e3ad0b10b36c29ce70db19639ccf1342fc2eaaba267b8459563d47d07a9051f48f1354342fc3c94a14414c6d1aa10326a2167a8fa2d4692c419e898538b8a428189a90547c50c9b9ee4ea8e4f850cbf48c4f94f063a4a5fac61151f4c10a518e49d1b08d13e5389b90b13d216939b611f11f19c2351b12322c47d8f42cb995733c2dc4f8cf17e1272c647ccb11685a2608f13e47c58cb529e6383e83e86923c46c44c9d214cf0828db344af0ab92733c6d86795e458a389389f15e6d94e818578bf0c14bc22648cc72662269b91f2741b46349d49ceb11512315350c58d3755c2bd270b1a822c65792f171246534a0aae4d455d2546c51c17e9183d8bf57c4faae4d51321628658c2862fc57a4653c1dc5fabe8d9153d457c8d90525e29a91a3e7b82828d84996a638a282d4c75750b03e98e8a89e8a98aea869195710b53c54d0511b4bca3a421aa50459c58a8a0fa8aa1a22a16a8d88d820d1b47c8b4d41f43b88314e26d0339cbb)))))
(br 144
(br 154
(k 9 18 0x6b8c20c2458870ab1ce13a2ed1f09f2c427d030e73dc7d0ba1961968d843a3635c438934f4a795528673843a4a0cf1ae4984cc9f1ae29e498ab32c35c4f9ce8380b11f49d12622ccb44c51c24cd51162364386a9e62b42245d08993e2ecb1075a8e3ccad9532ad1f1630a98fa458af06522421c28c6593e3c857a368189a13332c13e50427d4f32d130cb50c58c5d8f307d51d3725e2a627c9b8d725e8184bc4dcbf51c5052713753c4bca7a864cce702065bd47196a78d741c939632bc2c45d8f74942a6938a395358c41422d7353d1f67427c3ac2b50718e36c6b8f32bc2dc63a2613a09e93a5591b1aa9988b1072c413e898f32ec41ca732c13e63827c5f35c27c22cd741c1ae458a72bc41d2f40c0fa3b8a70f32541165d91b4f42bc831962365f841a8613e24c5388341ce716b10322617eb1aa611644d4317f16320649c89aeaa3827453a8e206a98a39532ed3d0a39d644c33454c8b40d4f0bb15e31c6584fa4a18e3547994e0e632c6399a2261ec5d96e22d5547c6904e8932826b86b91623e759231e639c31ca3847c9d28e4f84e95a1966ba0e15544c495373dc0ad3ad0726e50c799232bc1aa32c25cad15e2f9630af3344f441caf19e47c8b40c162574194e751c47d5329630652c60d5d2a69e8b18418bb50ca58f31ec2ec7b8a38e729667883aa65bc4f49b8b1a86578b18928ad51c5d87b9e6afa828db022362c4266838839eec18bb1e62be60d1f02dcdb1ee3cd8344c32c6d87b9762366b8f313e328998a79168188f94e1262266397d14e2e46a8638658a71068393a2a628e4cc9f1aa24d03554f5)
(br 160
(k 9 18 0x6ba7e13e4fca792328646c44c8f3dc2dc2dcd715a83889835cf719e0bb46cdb4943dc83afa0895f48b08910d2ed550aaa2641c9d099a7a06135d1324646c44cdb11b33c17c6786b9168392617e4dcf31071762fc89844c9321633c2fc46d0b2ecd70599130c742c499ae27c57c53d1b2ec919ee26e22a899e63baae24a1b68a90706b85996b4f4a395336cbb0db2c4114cf49436cd10c0841a8e35cf727e458418558cf35d0746c41c5689f12f2ec459d606ba8e4bd2528622c939e65784fcf311549c8d8cf12527a6d833d1b35c30458d2719e2c68d94f27e85858c6393e2ec6b87984f9ae1ae2f8cf27417e9b8c73042ec9e9161ae8da262c64546a857819445494998928fa22c9f04e99e494ad0b728e48c9e933216aa8af9552ce2dc9288b35d0732c4f413e9b90b04795f29e554bb51c5798e10e24c21c22c9357c22c9f24e10e27cafa6e2ce22d4f08b2bcd70454c74dd2f0328950da12a34a7a1764550d08b27c5699e09d4cc18249a2a13e5884f99e16a56a0e818b684cc2bc67a3642cd706a91659a7a2c62166b8baa9eb384553d2364cccb16d29e5d48297e2660af4352314742d5509b1123dc3cc9d19e0f72246091b02f8fa4e89b10e2bcbb0f32064fa6e08da7a8190b0bb415430558d516e4f84187d3044cc448529065f89985fa16274d70d70a351ccf41ce7)
(k 9 17 0x4cc5f9133d4938e719e4344cd0748ca7891a962fa55c55d534dc49c4dca997641d0509992355c73a1624e24a46c7b91355c34289a8624ece8828aba86c0842d4f23650ce70bb10729d371a126649cf551c42c21a799ce1ce6082ece73dc3ccf514721a53d1b4bc3ac54cf30a39ce818a385d8ab95a9b8b78e750c4353f48c55c55c9fa4e40c73a161ce25e8191317625e40c899e625e51d5305fa6641d230d712344cf709728e85b2a22a12f58c2ed3714325e1b69b9ee5a88188191f3cc574a389ba0e52c41d4348c8594e15e28e3cca98a3a469391620617e798a3abe16e17c57a461ee1e50b05db2635c6d8cd16e97a66d089f93311f4bc819231233d44fc99a26b884589184fa664bd0711f14e23e36c9f2069b84fa4a081a6e48c8594e1ee6889b8d14bc2bc1a4c14cc45875a4a5da0aaa84582fd8716a8d8a70bf1761aa15767cae8458a751cbb57c296a3b020f719631c20da151c39d5d0e72968dac61061766a881b2aaa829c931250872d453a8e0ca529ae8583d9ad11a56841c3f1712aaae8a78e746c39c5f8c71961ee3287a9a229c29d0351c0d51a42bd0329c0da819a22942863496a1ce3dc89873a06459762aa234ad48d3d)))
(br 160
(br 146
(k 8 13 0x4591b27e1134fcf712712744c49cf729622a9f89fa366d84282fd1b14759d4754cdb0c742c851d65d8b1063a0e1663b8838db46c9f99e26e2c213e35cc759c898918854fc8d9eeab85d91b0bb3dc0bf59cbb27e2c44fccf55c4fd5326a216868d223645446c588cf0cf454db0ab41c758106b19431e648d3511b36c24e6da2a41cf72bc2ce8386b94731d7b18eb395f58c8d863ae223631d0d42c05fa4e6d91241d150f32165d85da6a1d616279889a0e9f817146d472ae2369390736c858a39134342ac2b51b11b35d3f33ccb)
(br 137
(k 8 16 0x7b9074cca78358b286b96e99a7e18e26a67a3648c2dc4542dc9ba3610d16e6b84dccf36c7ba6616736c3cd3f49d652144cc1268daca48d8102ec8531c5f93f12f26e49cf320e11b2dc2ec99a1a54c9e85da166b8478bf0bb4cc8594736c4cc931233dd57083a2a0bb4d5372ae2469f8db36d632aa0cf36cd71e68a8b117609b9b6bd86b89759d0b27a19e3446da8e9384f8b385fd6b4d50705b93e36cd70cca7e49d5f086a6e1629f8b72fc2c64fcab1aa4dc36cb393a1765b99e99817cdb0d705f36ccf14724c66833ca38ce5b8679768d89a9166586b91505f0b3a666babe53c36c4549f31c49c558931b64786ba7e176978b1947099a7e41ca785da5ec991b16726a2ed270671764cc24ca393a24e6b8be13e46ccd33d03)
(k 9 17 0x2fe9a8db2aa40c9e8f71354fca7833c858f74f54306ba0642c7ba6e26e8193742c9f89bae62f611636d0b5ed3d27eb087593d2c6514cb42c58d0359c4f49f90355427e8aa9e1e627a65a6a20621654c999032c62164fa6e8294302dd334d4678b39d642c32cdb2a64fc2acaf13515681a0e9382fc51a0e2ec758999e612e85885a6e868b39070eb27a434838b39ce0be5ad031e60894d44d49f3340af4dd0320e6d87596e8aa5e03367b9228aae63cc49d0715a42ca19470554cb1733dc2ece72c68a89aa0e2b420e6585699e15a738c71671634dc9397681831ca786da0e2fc658f71ceb1865a1655440d2751d3d11506384c9ce1765fa2a1d6998978e733d7307997e40c85857a0e17e2ee589ce28a67a8e86a461762c68a8d70c70bf17c668b31ae19e65a6a11540cbf8cd63c1632bca2a6abe8274679ae42c588cd1e69f89f8bb13f36c7996e1ce5cc654d6873a9628ea99611ad32c6a5654d428ea9b1e06baea9386ba8e28e1ae57a6e16697a0625eb8a7a28e6646b5532e24fd4f0e70eb13739c67a8e20c1462fd3729e1ce40d2f2ec26e5b85f9ce2bc33473a5e79833d2f09b9ce5f845a1625ea59ae868678cb17e39c6d93f091916b18b70c095713539c1dccb0cf40c6d8be19640c40d3d21a45820d352dc4cd3f51c4cc28e4cca98af58433d432965ac2dd5b4d4d741d1b)))
(br 176
(k 9 19 0xa393f13328653d151534dc26692a1a514a6836d471773dc43c83a6621e53828a58ccb234899532ae678638bf0bf44c4943456f46c8f171226c795f17e4fcf713f32c2367b99e15e33d070af27e20e938c740c0f6818d511a53a7a2e651c9f8c494b5150d11b0bf514555a10b9a7e4cc3dd3d5c44f4b18bb21e555530f735421e6848d1d627e798f75744dcaa8a59674fca1afa0db4948696710f44c93840d3f4f455c7a9eec4a2a9188d95514548c32c51d4515540d2709f91b2be9986b87aad6554a6835c639b6af86895d51c52a4e05d98e659070f53dc32cbf0c740c2eccf48d3d13d15527eb586b89b90f2a66d84bad65f5332ba2d68d89f8539552fc7b8c719e43d2312309b90f59443d234cc2469eae2a2a2a0d721aab8f51892ca658b28af8b2aeaa389bafa2a62bea38bb4f428e9ba4632aa298e26618e50849c50aca9b8afa7a514266b2b0210f5149e8b29472466b53732c4f4a593328a7a9b692a1620e0ab3dd132a619e9b85c835c7b8bf66c67833d3f066d3f57cd70ab3dc13a6bae6b2816e6d8d71964ea1e19e57c16e41a8e6aa269985d8cf0d71762e62668799e89a1a14721e678d712536c51ceb1e610333d071ee4f41ea7b82ac5f17e5d8a999e16543c7b10f17351c43c5d55f4cc7b93e89a4e19e3dc83859d331b61ea7ba1e26629d030f727a56a4627a0cf4fc93824d3319ea394527ab28ba9271432bc2bcb2b023d4f70cb26e27a28649cbb28e2e66b90f13d0cb33d3710f28e838ae0934f435cf71a42cc7b90f20e3daee13d35c869430b1a1e89851cb19761562bd3311233cbf07a91343ca3a0ea9a3627e36c2fcf31d615f44cf720e1e61ec6d8bb43c21e58d372662e69e94f2bc4dc6d8eb1e628628668a2641c33c33d1353c29d3d32c2be83887aa64f425cbb8b514e41d3f0a74dc1aeba8cd53d0345535)
(k 7 13 0x8f851c53a1e2ec28a9fa3e7981753f24689810a5f91336c29cf31d647d2f0f51ea515231234fc10e97a8e4cd0308d3ac928978d718e8982fc45a3e1766384899e85a7a0d746c3d5235342464fd2527a42c0f31ae9296736c4fd1323e21636d3d4bd15))))))
(br 92
(br 136
(br 103
(k 7 15 0x21e0ad49c4c44c56723e5444bd4b43cc30b30d143d33063a8e2ba8792115a2cd1b12f34c21e8d9ae17616a6b869a8e27d1302fd51434a693d13e27a0d25da422424f4d10a1a9a4f4c742c52c9e898a8e4193d26649ca892f24223d430bb14b27cb313d2421329a9ae1474155b04c8ad08735c5da7a24227c20c98ac651c7953c4850d15114f1512ec5445da8e35d351354c42ed3d44d03)
(k 9 20 0x11f0a6a3e39c698bf4fc63836a6226281852a1a21aaa8c2a7a1e627c878c73441ae2b55514a27c4f45f8e75452107996e30c818d3041a7a63821cd318e26681a1e18673828e7598e2cc30c639131664f8d30e743c2cc484599860ee868d13cd1f27434c26659a3e30a2a247c294468ad4f52109f4fc554d142c1674c50f2429185695504f93149d4727a28e4f49a85f93527aaa8689212b51f1211472628684198e919d626e4c41825f93711f4353516623e6893d13326e48c938aa93728e1669e822d3526ea8a3e909e61a20a3296a38a3a6e9a851d354344d55d2aa28e4dc9794326a908738d754439c2954f27e29e63878a5e1ae9ba7a8194e13e1e6859131d640c142819331e627e85a8e21626a4c50310b2669091335c21a9193513d42c40c85a6213e2cd3310d46ce709a863aba98a1e27e27e3c844d4d2a2cc8304f31ae34c39c4f0eb12e4584b9a222646cc70eb455351351510d74d5132968681e6468ad16a2953d045aaa27a2fa8614ab693313d32aa885687593e13e7983e9ae9aa428f9262620e422d2129a24c81897a1a2fc5549aa422f8699a214e878b193e0311829a931242458fa11f0d72152108b2662424f97e13e4dc484d744c10a8184f96697aa22622a29095a0a22266889090a4e82fd5113a528429424f427a6890d24208fa266b91618e8784bc99aa6485511424686183e90e2ac4689f15d08faa29a861a7a0d74d56513121413e3e9aa26268a5e09f47c578e748431c214d744c6d0274c72fa24e4593d48436863aba1212264e8c70d71213cc8b15a285351351432aa979210639372753d0c744d031a4bb))
(br 144
(br 154
(k 8 17 0x24c35d130d30ad13e578579ae838b99e628646c2dd13181226698a184eaa651cf31473ac16e3482745294f1ecd70a52ac6a813a638d260a7a0d322c618f313e11627ceb2b41ec5b84f97629c7d15f2745284f9127983cc499766984fa0e352304eb09f2b55102ec7b1e63e8890d70773cc9d1aa1e65b8ad5551f05b89f47c538c714741c41ccf3d414e8385d98e35c798b339c06193e8f84198e26e738cf1555f433099aba1075754715f4f451c5da9e27a53d6b14326e13e8f88d9ae2ec274f354c0d7274871262664481ec9d126182224bb2663eaaa2f8698af19e09f23e3e8a735c1f427ca755419e3095a0972743e86ba0e2b4c354429c57830cbb35c3ac698a989f35c1ae838ad30d1f05d8f635ccf22d03)
(k 9 19 0x688f354c10a52a5e15347c6b9e63ac698fa40c4288d39d472263dc27ea390316b47d0b1030eb24a39d4714742c89b1e27e4588593f24c47c4fd1325e5baaa1ce0af50c9baaa2aa3dcf348c081a8eaf9553cc20652881a8e2d6aa8b74bc2be296b5a3e12547d472062be738a389fa3eaaa161ce26eab8b3a061e68990748d510b514e49430c3487a90e1e5472742c4d51122345549308b2dc22c47d0329451d5f3cc0d512c368f204d1e49311f05524caa8e723440ca542c2ec2ed630832e6a387b9e639c41c67a0691a7a26e28e89857a0613721aa38a8a0e7384cd5728e27e49d5524a2867393142c20e336a19571e6ae93f15720e15a5b8e70ad33c57aa211e2bca191327eaaa46be842c9315a0f2529232fa1e64cc55d2f103246a5891881ac635c162529e6a9839c39ca71a69b873a0e44c44d570e72363cc89a4a0ad50cf551d5d10315b2661ce86a4644c4bd0b1031ee49c91873a6e44c85aa621624c1ea8990b48c97a861ce2164f88598e13e898428870fa25e21c9d05a8d24f8d511226649a060d313e8f8af1ce928799132dc45a8eaa86388f83554715f295031667982d55f056aa652847cc111f40c5f8a55ac47caf95520639c35cc751d0b0f30f320e45879a06155274469762aa56a469eb4204f9ee54ce72361ce40c29d4710327d3720e20613e9285da3e26e0bb40c858d351c8f89624a458a3afa2a64987b96e1ee31d235542aa978aa8aaa462b46ba6e123555435b421450cbb0bb55c4f8d74c505))
(br 152
(k 9 17 0x48cb18c71471454145157d14f53413e638216a6a9e41456863ae62caa6cc85b82fc73a162e639d2f6653f1631055cc5694f0ad6544546d40c40c58c5f50317d2263cca79662fd2312357c1f435c8798e40c56a5e18e39d4d57411333c7593e0bf27d3d3cc9f0f322d1319e1e68d8d30a71762fceb15a22687a3e1665784f9ce14709ea365d9ce27c47c47c5799e39d0f0529266b824d133acc715126e57425e8a9631e61e633d2328e2d687a9e28e336b1854cc3116a288f8cf56c2ec67aba22629c67aa2b988aac207924c2948b08b2741e63c9429e8418690459623695a81a6a25e51c91849a2619e39c4e8794d43cc6b86b91340c25e5d8a310f24c13a8999e26e19e89962b9821e5d94629c5ccb139c77073a8a29a6a9150678f29a858aea24639c85a9620697a9e1ce14643c678b12269190b0c31aa2942bd254bc9b04fc87a6a48ca38e70d232aab8fa18e1f4a511a2bc5447391519e14e85893214bf43427c4e86d0415733dc4fcf3216498678b98f32264990a11351c11a428588f7515230f324c3dd0555c42c42d471952a67989ea46061215050a39d643c274f307d545350852a24684149793e28a878a29e64d47947c48c6786792617d24c2150551c1f4ab06793a1b4b140cd1)
(br 168
(k 9 17 0x23e12347c1768f8a19ea44c4fa1e2ec6bad663c27c34cd12dd2f08da4635c8189f4dd950b5a5e2d6858aa88f8e715e8185d8f32cc3cd3f48c40c2d68592f0af48cd1624206919152263d55d123036a06344bb15a1a279b5a9e83dd375f43d43cc6b966a68654d6a5e48c246ca91f0cf1e6d6858a7ea9a4a2262460d12269b90a3554d2660a548ca6a8a10a14aa2a4a2260f34dd4d6b44557d4341e648d0d0bb1a624c4f827d1f35c27ca11ea8988f88fa262bceb12f36a43443c1f4d744c47d2340c2fc698598d108fa8e818bb0a39d65f81f4bb10343ca38f533cb111f10343cf307a9a2176758689e643c33c878eb1e619e5da069787994f21e4bcd71072261760fa13a4ca1a236598b747c47c878f209925e8f887a0e1e419c5183390f2745da268181b50328423e3086d3d4c30f521a49425e818aa9d659d1f09d0ca19e4485097623e5a830d031e424ceb44c9f6a41b446c91a0621a5988190f27ce713d0a54348384f8b509f1f50f0998d70bf47c7d27a1e440c9911f13e44c6b94a49827cbf10e28c25c790a314e30d030c120616a499322bc50a2a0b52642d49313e1ce4b88195e67824d1304997e4f84fa5e21c44c3e86b90e3d45f94a11325e8194614627c6d1034f4509762c887867897a1e818758618539624bc75a0606b274d147c9288f8d726e20e6886b9162251b2b535)
(k 8 16 0x125048d5d454a2966087a468a88a8858722252531c20a63a7a27a13f4f45750548c1aaaea8a81831d2510348c2c691a7a2baa38da2062468a82163c91a2464e8ad0ad1b53d34417628c9f09331c7d116188690652945681031f443872145271331a48a9232744483e833d2306546c9d09d13d4cc6911b12340c87849a264948901f45543c4e85a8d493a8393d05b93a13a1a4a14dc1548945581048c8d899a264e8d24544f4650fa60881835c872264e91509f2841f4890ad33c6d09f103236a38819e628a4550f14721e106818eb0c33cc46c79aca22645440ccf27da91332064f5551e535)))))
(br 76
(br 128
(br 154
(k 9 15 0x166206618ab0af13740c839b63dc798eb0db075ade9f836c88a7e4b863a0616a2855144c40c1467a8770d540d131132845789790321e888898eb20686a66050a26b98eb1e63dc2262846d89f5cd070db22643c1b43c94218e5aaca0f73ac8393313343caf06da1e4dd1101f49d10f34c5795b31c25e43d1315e29cc31072862bc538b333d0345440c35c30cb544c7b84e8c33cc3ccd10f72fc40c3d4819566781ec53d2f1568188b296638598a710d0b331c3449d444eb49c30c28cab04a9a66a843cc327431c2dc558f55746d897986508618ad94f2868a9272bc41c5795a29e2b46186395b5542b5371372cd030db09319e2ac458bf1b6838638a718618e67a0617e7983b90312675ae6918a985993a093aa661a062bc50ca88598f754c2a6698cf15f2a68193e1ee97856a460af16331d0310333c31cf75ac7b0b717e25c698af3cc40c12e8793f28a1a681aa612e40d0d087b0244c44c9731c51481a4e458b12266989505792a79857a1a15e598359ee1a635c67a062462dcc71071e640c2cc5f9ae1a27b8cf16731c7b14f21a31c34d4510d28a9392322d5b0b1a0634c40d1529a1ee99830c771a23cc25cf715a41c5faa2095162818a996e2fc44d2f0d313e2bc978bf3cc1425450341d730c724e1ee2dcd320617e27e5b9e69b8838f720658c3dd4d16f4fd232ac2cc51c68897a46558b798655412222c4b97e8684bcbbaa29b868937186938938afa8e638b29675144cc30d4522628a588a38b598e2aa61a4e15e44c4dca297ea8ae617e5bd3f3ad1f)
(k 9 18 0x42c18e8582cd375351f14b21693859829453a062cd450b718e2ae6d8c3274214a311b2bd2f08511f21ea2a6610a08a215451a149d5507398631c67a4626629a31d3724eae8a692354446c3ac2dcc32ca31d6b1551a22e8b8995068aa24e96536c4cc939e65741a62346ab0a67446d6d2fa65423c0c2b898e624be89d0d1435551512e632a8d9a14dc0e731d3f3425f4938638bf4dd5d1992fa5545f55d50d230174c713a17e6da5e2ca5ba8a8a831d3f05792aba833d3f44d1f13352c4cd4713350c0614fcc709530c2bc6199e91a9a0308a32554d21a29a33cd14dc2552f0d149c4ccaaada29a0ab2aa8fa7e49c97aca36a50c4cd4d5740b32fc6d8bb91334c434cf4fc27e34cb309d36c869034dc1643682bd3f2545d5532069785d53f09536c2fc5753f2d48190d4cd5144424e1d48183a87a4a81d13a0b42548501acd10cf4343a8952142149d0da228518c70c73dc4543d52334c24d1b1741232fa3695e126638a290a2742fa4a96a328618b50da13323640d992cc1b44549f0f50da59a7e236454db07a9ee1ea174164851265f849986186818ad0eb24626e28c6da062ea8d95e6883ccbf1153ac6b8b30af30c48ce743491075aae166818e71574cc8590d12f12f2e64290346c2148d9034dc434ab87b9072bc274e716613a6d8568b340d235444bc4fc3ac6d98e54d1306d99e4cc8aa0641c85855c36d65206b8a3625e2365f8cf1ce8682ca86a364545ba6e12a12a8182c88a92a226ba98e36c31c5f8c34344fc6d9033d5230638b52552718541))
(br 136
(k 9 16 0x24e3441e69fa3e1b647d2f0d10d140d3709326e1268f843d3f236434e718e43c266899ae49860a4e4dc3913f0c742c868c214b4345c4e721e23e4353304fa3e6893a11b18e43468a3e43c43d230d724e434a1a8e1ae53c4d91f1ea13e68a6616a614a38d113a9b99ea683a89190f21a1471ae67a2619e43430a4ea692f57451c50d1f11f1ae8688582fd134cc48c8691b33c8a85d4772aa1ae2aa758899a619a2fcab27c1d486886aaa45814e4f8bf3ac9514f29a17ebb9668fa7e06b9b62be67a2654c81a5e30a2a642c47cf32cc236678a698542cdb0858a739c6b89d1a6818678f36b4254798d70ca214529554353754427e19e9ba3631c34c9b85686797e42d1b14731d2f12f15526e859ae25e738698d715512f35c9b9b628e688978aaa1663a262667982cc538c30a3ac66384e9ce97816650c914bca794733c6ba061a222a274679b62ce2a65f8a718e4dc2fd4742c33c29e4dc674bd0304986399e27453a8e13a4184196616a569ce1a24dcf348c0579662dcf3085966698d71ce9f87387393a17e858d311b35d5305c47542c42cd710663a3e9e84bcb705996e3ad1f03ac9711334d1f2064f827c75a3e93846c8331c87827c1a65f90343d3723e3ac27a8d89d3cd151ae0b73cc758698db2fc47cc711f35c8a88fa1e498759d6aaa1a50c63a3e18e9f9370f324e998d31ae36c97825e63a7a43493a0613a4dd0f29c4cc2d4d71a64dc639470d70b9a5e4dcdb15a51d1b08d9ae9382d427cb344c4f4d712f50d03069a6e31d1f0d30bf36c4dd430c347d0f33d35)
(br 160
(k 9 17 0x4d485842c6ba0a33d3729e50c4ccf50b386ba06859354f40c70b333d03031d4f40d7117139c6d89ba6a3cc7ba7a2a266468a0e0ea0eb39c39d451034d46a9621d628e8592620639c9d0d528a28e4199e1ce2fcf343523085a0615b51c36cd70b195e16f36c6b99e1ae7ba6e9a9812c650cb9a6a59463833d6316349c9786aa9e50d0314729e41d53107286166a9aae2865cc2b5070d4a6aa395717153c931030d7254e74f44dc7388189b9ce5950b0d52162dc738d74bc2c49314527440c6d92f12f13a6b99e0d517eab85f95b59455cd70db5cd330cf1632b657a6a86a3607bae61e23353f20e9985988d9a231d8124612f4344982dd0d27e9986da7a3dd570c08974d4789570a3a46a5879a4e7a89984990b434678f721435c49c2cd2f1a21ae9989f27428e97830d4716a16a6b9634d40facca4e6784f8a38a3a5e2ce9999e49c1474d4cf24eb196281a261b641c7b93f0cf0e70db42d531134fc41c514db2367bb3215313f3dc51ccf664c702fc594d746cdb0db44c19e898e71ee9f8a298eb8846ccf0b139c31c334e71828596503cc752c47595e8682cc2fc599ee4148695e2c535494093893863a063a885a7eaa8db165990cf05b8ea60555083544d10939b640c40c938819a22269f8db554951070cd5550d0eb13f39c31d0326612339c83155495710cf4d46b4434db0db08740d352aa12f2cc39c81a4627a44cdb1134d486ae20bf16446c9b8f71f44dc838f710733caf13a12627a4dcf722642c3a8eb0eb40cb30bf15e559a24885b8b58f720650c89a5e16e9b88990b2069989f8738eb54d2703691215742c8392728644ccf11320e3dcf50851ea4cc9d1272bc44c9ba066d8869074d49f12f17e24a4bcb32a616e3dcdb0f74d426a978b74344d42cc9513e36d273cd15)
(br 168
(br 154
(k 9 14 0xdb43c7991512341c44c5b97727a8d8538f71862e64f446c87a6e10f5cc6aa0e698879133cc0b27b9ae5083ad1b0b1a3641d7311b20e3cd1511529e8788a90f20e2c639a46079a2a36d4f24ace846d250588bf36c354f72a645458d234dc2369ba1e2aa27c8da0ec095e2362266b84b95619e2e635cc32468388d84a95635cf70a395615619e8993e17e13e559a20d744c2dc33c5b92a87a362fe3dc77344418d7226ad843c7b8e625c898cd22cd30ab06689d2ac1ec5ccab26ea993e56c34c669a20cd1a63b8af46c35c7b89f22cf3048d95344458ad9472e25547714725465444ca38ee4f855495184eb0b197e3026b8c313727e3028d846c972bcf319e09d26e46d1334c57c979d659a3e0a715660844d4721e58829c1f4669562b4d347c36c538d51e641c7595e1a64bcb30c12266b85cc588b999a41446d3d15a8f86ba264bc4350f086aaa23ea38d741cc317527a1628986da9e0baafe8f94717f28e838a9a262be51d1b29648c47d0f6042ea4bc7714741c47cad14753c9e83e8339628984e8af35c3133d03)
(k 8 18 0xa390347c2068d91f4dc20697836d3712f4147397112f3cc35d4d46c4dc55d2f42c39c7b9051631ae498f30414ad30c4bccf0c32166b8b59e6818166b5a169f89790b344414b747d3d15320630a3026d833cad186818f32168f8db15e39c19e52a06103515555c447c3a8951aa6895d1551e6c48688db13740d054f4be840d455352305d5471475351f0d508fae2a286790f4fc534e748c51491a6e8685994711348c0b33ccb119e0d347c3ace714285aa611f3cc2465158939c6250b1716b50d20a23644c868c08578a75cd2317155c54c579134bc0a11cd5710a858a9999414db49416e8f94306da4a8584f85993f5ac1d65551f2ae21ec79a209121eb585b9a23cc5d16710a40cb88b394314340caf36d2f05ba5e828738ce8d10d1654910b89226d86da1e28a0c36556321e818689031b6aa8819953cc8682cd1f0608b52e69fa265149293d62482a4605b89148d375f515))
(k 7 12 0x1e68fa8a2144e88faaa2bd2f236266918cf14e31c998d740c7983d52342c579eaa3877126284db05fa5eb2897a068d8858cf1ae28a798678678b548c58cc71e635d0347d3d10f13d4bc4f51f0db27a55d330899b63cc4f50b23eaaa2a21e27e14e6da2a0af4bc7991f1a6588918db33d25)))))
(br 68
(br 144
(br 160
(k 9 18 0x5b84dd3524a3d49797610d2ec8505f18e0c7144b71060ca20650cf521a414bb27428c5299a2161ae1b66789346c4f49ba061b62dd072b421a2146b8cb2940b47895a5f84e8db11a0ea2ec1d48711a518bf04798218e3045f0bb2fcab0659b65b86b8cb18e1952141dc738cb49453d351ea5d94a13520a05f31c739760da2ecb727415cbf27c27ccd02a9b61ce8182a8cd27c20a5d8da588fa0a199e578ab08d15627cbb057a862868184f9ce588669961622b4b718e26611b20e579031eaa198220635c8686789f1ae898f320e0c127c578c750c9d0999b640c639d618239c7b8cf15a35c639261072ac7b86b8e711e6086098e13e13a6390d2dc6681d4a30b70db3dcbb2c47d14c19a32c5d9621e62bc51cbb3ac79927176738838d740c2ecf530423c5b8bf1765686590718e15e6b94a14335c5b8bf27e1623ace75442fc1547a8a527a838c71ae498838839d631c6bab60b744c2953d27440c40cb189341c5f88185fa0e35d4327e13d40c5fa4e28609d20d0748c2fce733c2dc5782751b0a544cbb12a2fc1541e9627b82fc23cb114a35ca79ce20e35c9315a21a50d0342c8b1811152aa4e8950651132548299620e3dc27cdb1762aa79aae0f32546692615e2750304f86393a83b3a0c740c36c9d0a9a2631cf70b10c727d071e67a84dcb713a1d45f8bb214d1)
(br 154
(k 8 16 0x2fc8384fcb144c27c196d4aa28f85f8ada0e5684e8ad35c1e627ca713d2ac2bc41cf536c9286d8c20f32acd15bc4cc2bd0311320e459031ce35cbb15a0d347c41ce72dc23e5b99e1ae5793a18220e47c6b91620e569561b623e39c569569285d89d1ea3ccd154c39c5792511332c44c5d85d8a71a24e84ea867a87a9132ad7d0539b639c304738ab304978b129c29cbb0a73350311320e3dc798af23e40c9f0588af176818819b60a72749f14c39c29d0318436d2505793e09d27caab022ec799a29b8106a3a2607d51d030c122623e3a85391f40d550cf1ee39c8f8818eab188f8a70f722c4e9ae0ca2944597663851cb18a62ec1626da4a0818f71ceae9763e88f9e60eb1b62fc6684198e32c67a8e0cb22633d5115f574bb05f91f2c4ad0e71ec799161760ea588f33444bc9989d35d1b)
(k 9 18 0xa514335c03d20e434a539d4708f18e1ea28e81a5e3a852855c46a8e92a1603d4b151c568cf1d45da4620649c44c978818ba9ce868f153c57d250f152d8913326e50c85b5a29615a2ed2313319650c49cf551c31ea3a6ebe82dd7f153286b1839d8310755d4714a10749c41d331474dd7d1ae82823420e53881a3e3a8999ea6086692a12a6890b0788aa1133cc3cc75a5e1e2858ea3d4b10c12744cc799130db19635c638e742c36c8688594e22c31ce70f5345235f40ea22c43431cc129c0aa3345d8d32c439cc149440cad1272754709192f29c48c8b085aa63c463a4aa183a87b94710339ca724a9b89182fd2354c1b681a5e39c3c50b4cda10cd18220650c9794723c48c6d8e72164bc2dd331cc5f439d472661a25f53754c36c29cc112332c4588f96e4ea0aaa8bb8929ce554ae89288f9253ccaaaa62069984784eaaa9186390329c63447caf9e635c1620cf23c7511b29463916274688a751d890928652aa29553045a4a25452a361ae1d4c735a3c50b0b10a50ab3449d0b142d954f44e8d74145f82a962344668579570d715435ccb13339d7d1374bc39c39caf1ae0a74dd951d43046517d20a8a88f9571ce9280e65f4bb1161165794a32a1768299a17626e41c22ce75f49d082a6642c9f9432b4850be9234dc92b3a1554bca597d1552faa39ea2fa09f41425e40d0521652850d0521647c9295a09d654979e642b5a0c2aee9f97d11f0cb4954b22625ea7883a4613a3d53d62551)))
(br 160
(k 9 16 0xda06d1629284ea2a6d88a98e153304d6a062ec9f0bb48c6692511349c13e2dc9d4542944ea3622a60866846d4741c11b28d4733c304d740c33c608c0a2a63a6a0bb0552ca4998235424c3a96227435c5d89f19e182638b140c2ca4e90a0bb244669ce13324ac094a8685f89198e17612a4142550b22a6db5a08996e4a8c715a9f86789540c41c31c66a3631cbf095454838bb39c454db1133d418e5d8d711333c44ccd40d350978979ae25c4788d8b2a26678e72ec4a80772ed571ce04a39d0b1265289989528cbf0678bf1ce23ca53350d18449c6393f0999150ad494db11515322a6d8b20c14953f664133454c119e2c64546d40c4548d857a0644c3053f0db15ea18c725441c18227d072862069ba2a13341c5793d0db3d481a4e20e8289f873a5e1966789b9ae20632d3d2862bd1b05d9ea0b71564f9961a636cb10f51964a8678b140c2746098e8984dc9f18e46d254d427c274b709f09f16e8a91b25e6b84e99e39c33ccd09d31c40c6a8e70e74944a96213725e999071d657a1a29839d0d0a9a36678f70f721a33d3f10d176304c7058a0ea38d70bf20e678839ce8d8f31074fc2c49f8c744c44cf70b10bb49489a1a9a88393f0659b64fd9913d40c36c9511b2264f43dd0718e5153549c28e2b46d0cf20e9a86d867a6a4a89aa064fc41c2c4678bb53c89839cb12165fa1a9191620646c8684ea2a10d27443513089a0e9a82bc9b8af9969a89ea068d87b8aa93a1334dc8390b27d156042c42369aa260af46d372062269786a89d4f44f50b11b0af4d50d1351aa2064a88548c20c4bc9f1768aaa209f41527097846cf71569b8578ab23c4bc9f11349c3dc4d51b21667976156236579961568384d4cb08a93e4988509328c5588d875a2a49c838f72bcbf244d1)
(br 168
(k 9 17 0x24a1ea2bcc48999374144153d22a6d829cdb57413d41442c828a6c292f33220ad6a4a454db0db1f46d0ca81b4caa4a5752313d1434950536c8f91627a41495067853b0a574255ad4f46243052332a8a94d40c15e1b6b1b2a43c6543dcd54bc4dc5fa160a9a3e45440d2365499a0a25e44c6251512f46c46c47d8942c13a8a8d52c65552306d8f72ed054f450c1b6b190f16e9793d1e625e1428aa0a4cdad04dd1548d7d0f308f92f2265d9474142ec79a46a69a209ba361e68f8e75342fc28a8786d9132ec73a9a918589454941234dd4d24a4cdad1155f50d0d71472c62465cd5347c9788186d91f16348ca74dc47d9511f13e4bc81a0e1e621e918738658db48d071034bc3ac5acb799b0eb1766a8ee51d1f53c47c65a4a09ba36236839960838fa65a4621e8684590d2a69b891a0e6888694e0878eb4dc839a28a95e13e2ac658869629288d89b94f14e869ce0d132c4dc9f2a613732ccd13a89843cbb11333c53cb115e09d44d3310d1234dca740c22ccd12a29c999ce1163d85385392a10d48c8d916266a29622ee19e1f4539628185f8950af22c81aa60aa1d43285892a274d10750952745b825d0d2c45285b99a2b49f13313a0c24a84f89529caa8d13551f6041a25882c4d12bc6b9222ac4981ccb12bc5197e39c36c9d20608b0fa4e89b96249440d1f11f4f4739960af16213a6d84e93e1ae818aa4341ce588ea13e14e4e8ca5d85d8b106d4342c5031a26a85f88992f24a47cb133420643c4f8b123e2a9250ea5689a1ae1762c4db07b8d736c6aa661a63345d93327c27c2ad0310348c40d0f29c2365d8cb0f329c55a4a1ae1ce668cb1aa27c8b0f710f36c16e8d8878e6274578d541c34d1f12f44c41cab0550733dc3a9761762a65b9e6689421a63cc8185550f1b69788f88f9ee39c6b8cb10759c9ea3616e47c6789d0d154c2ac60a5e8985591b162305253d535)
(k 8 17 0x49c20a4cd1b1050d142c4a95d49d3d15d15310b10b30422c3a9421f46d36c9fa4a0a742c5f5330d159434499aa649479a2a29a09297e3053315749c81a168682855d14a14223452a4a45428423d570c12bc50a4a3694f2664545387d36c29c41c6d40c31c15e8291550c3050325420aa28634799425544885bd950af2fc514cf35ac0a7a6885d8a6aaa51c55c2bd3349413a81a8a86a461e62268790711321eb284cd6520e8d85587b84e9b607a0f360455344b715a1ee4f8cd14f07d0b736c458d21b63d86393e5d9420db1ae9988b14e594c107b886976459150eb2ca1b63d94e14e14e29e6da1a9984593e0f62367b88da1e3ac46d0d07b41cd12bc45455416e33d3343ca38d741c79827d4f2864f44556505da4ea386899e2ca2ca55a662662ec8a9aa8986792507d12a998d146ccb06ba6624e33c1426b84f98e33c7d2ec2446095621a578ad0ad1232265d91627a41c878bb93f48ca740d35))))
(br 136
(br 83
(k 8 15 0x13f13f14740c47c85947345312a248497847c34d0f1e698898a7e53cdb4fc9392f28e9885f53124ea1a0627e47c81aa226265a625b887986938a199e28e28e4052721e818e725e1ce12a758f347d3508faa2555212742c2758d71e642c35d034f42aa798d11a61e65990f21616b43c4c4d30af39d3f08f9273cc73a6a15542ca893536c35c698a39964cc5785a8cd36d034dc161274a79661ce294cf0d31273acb710b0953acbf0cf34442c528d31b63ac5d50304f92a9a84aaa217e4899a1d613324e7593e13e7990b16e60a1a1a62ba81853c67a06918db1473ac9091f2aa15d14a2ce47d4b0a55b452d754c4ab85d53151c32a98a864dc47d5542c5541863ad2325e4dc8f830c5742d470afa164fc8f9ae9e8a5861a8624e758759272c68f881a5e0a1404db4d4c7)
(br 103
(k 8 16 0x1968195e4d44d9aa1ec2bc9f11f18e618bf0c72dc1a24f835cd530c354b70f61d4a32542261968193e24420c93848a066188986895ea3847c47d4313657a1e09543cb727427c31c8184596e51c8789f2545799a21615e31d4f11b1012cc22d0d18e8185b87557440c9d0b34cc2dc404b3184a51371371712ba354b31b627a9084f98e8589086a8b3574484950b34d46883984a9ae6d8c744c166458919860f699827cc742c35d1b39c42c4dc950bf2620954dcd736c4d42551f26e638988db3450f09891e09f4c4b308f11b4f4999ae15e31c9aa021275844e8c723636d1340cb5)
(br 73
(k 8 17 0x638d111f11f19552c668db1ae18e35d135353f0952d4658b321a40c14f4351f22c6d91305b8b347d1b1752263d4c34fd510aa834d552ea8f9154fcaea422160c340ce7040d2351c51d0b31c6b86b8d30751e6688738d706d31c57a7e15e2946b8b516f3cd2147d3d081943454a389ea3612e46c698739861a639c8d99644c31c2d47322a2cc4b8cd3ad1f4d457414f31d0140c4051b13f44c286618b50c753c454bf0af56ca3a1e22a6b84fc9d4f451c4b857d3f21e6385f88b29e738879ae8581d6b7a6a16e5987591b15e6889f8c316a13e6894d31c39c2d50b1a22ae6baa68fa6217e10b21e5f86984f9d68f92e23e43cb7059a3eab887913206a386a86aafa206a990f35c2742cc25d1f13e40cd507721e51d1b39d33)
(k 9 15 0x9b8e62424793e5a86d0eb1031e63acb52365985a85aa6e23c4dcc136c4dc8d92a0aa9a615e4aa1e15e8184f9d668840c59a7a6a86881b66895e878e713116a5b843ca1887a4e989861a210e07540cb531c31cc31e628e7386196e9e87587398e1ce43c5ccf313e13e7a9860f330ccb0b718631cd309f07993e5987586193e579a28f830c9f0b534c4b8cb0eb1ce5986988792736c344979d61a219687a0639caf0d309393e6591f065ac253cf30e72cc4d81969b9b64d50f27a5ba664e819a35c8d2cc688a107d2940ae3d83d98e23cb509b2d49098e32c26e5a9660b52a24790d26e5f93314a19628c7d0c117e4593e09f31c1a247a1e18e6b8bf0c7584c305f84a916518a504594f35caa96619a2ccd10a995d27c0f6ae98e0bf5755113755447c1948f14626d210e712135d3d2d47542c5d44c4be96a594b086a8b52ea5b4869614cc3544fc8196a26245aba13f206574b555421c5985310616a508951169a825d3516e2cc469a20a50b7135354a3254354529661660ca4d89a98e3444785b92a5a8618cd1a2468c21b62bc2dcc30b72cc26c30cb730a3d4a117e23422c5f94a18e26a26cb713710b23c8193515d1034d4c727c4d4a52d412a8f92f24e12a9a88d3446b0999b64346a85a96621e6985a8cb2bc49c34cb51352ccd106985b9d636c81a6a534c708faa240c32c31d130b71ea8f8299669a8579a212a23e9aa9a13619426cb50b715e23c4f85b8ca4a8f54c4c327501))))
(br 128
(br 138
(k 8 11 0xd1345035c4c3098ae25a86895e2263acb7039d532cc40d4568413aaa866a8a28a688af93719a5c4d6aa26d849cb325e57454d0d20636cf304356b0d136d2f59434c618af23e758ea32c2e8d53449110328c5398620e2bcdb40cc347c27cf711f24c7396614e29e658c32dc9d0a71ce23e5f8b31370c3274b70b7186508cf25434c1cc798d354c34c14cb31a24e89b9610bf54ceb0ad8f66a84386a8d341c738a726e8196a9a82cc2ceca95e2dd3709d0952d453a7e30c11f654d150c54cb893f0c336c8685a89d0f75f4d15540a730c9d16e1aa2e64e84e9865785985995e40c3b96a0f73445390d166498598c32841ec6186196e33c954d523)
(k 9 15 0x21622c9791b0b714e2cd2706da5e2dcd112f4cc2668d91f5c42dc2548b0b714a588a7a6e51428a589a214a2c459a5e13e2ae25c6996e24657a66a683445288f95ea6aa21b62963cc63a4e08393a93a6610f28c6782d4c7186978589962cd030a514b21e53829d2717ea78d1081a4e99a1a18e34c33c639ea24c41ccb2ca1aa4bc618c740c20e4dca1122254588a510343416e6593a93a2624e1aa32c4a8a1574738574c719e2ba598589968187388393740c2bcf567c2dc9d21e4e84e9620e6508d51d620e5a8af083a066387384ea0635444cc724e5198612739c32c518930a122d071e60e62bcdb065a4e7586786a8cf2bc254c70c318e538598a726e58a06b9a4618616e358688611ec44c22cd308b3cc1ed6f0499a63cd5b1332b651445986398514898e6658638cb0255511ec658e67585b8688a70bf2a627d331ec344b30d32263cc8b13328a1dceb0bf32c970c30f354c3ac79a8a1ce33d0d0eb31d2708996614e638899371aa5a83d8eb4bc1ec33c8b14530c7596216265a068fa6a0b71ae4354d17e39c18ea393f47c28a8f8799ea40c5752721a44c5aaa61530b9986818cb09d16a75a3e18e54c54c33d370a116a54cc75cd131274353509fa364dc3d50f1ce14a575270cd1622da5c4b514a8fa1615333c5b4a298e36ca788991f4d431c599351b65f8b587aaa618ea388584aa266d83ad1f09d44d3530c29d0d4bc54c54503073aa629e81831d5309b40d6d059aa640c950e714b40d5d2d45b42fc52cbe98eb894d29440c40c9529a574db029ca798e39c5b8af1712fc6594a8686d90321a09b30c31ca52baa6aea1b62ba819ea0b5126638d30b533c24cbf0a513a1ec5889329c54c274c730c31c49d0d22d3548d31))
(br 152
(br 121
(k 8 14 0x1422cc2fcb11ce2bc6b85790b05794a344a70cb27c5f84b91aa28af0bf05a528752c48aa1a11617e14b2fcd308b334a50b734429cc309f0b729cc110a3284a8a71a216234451d2127e11f29d354dc42d5307b96e2842dc578bf24c6185191a1662bc5198224a15e7a9452c51b1470cb4cc6688512a454858494b129c68a1a2b8528af14e14a658539a219a6186194214226a6896e12a1ee22caf14e60832c3a93610d494bf10d2949e8d10d12ba7a83457121aa2962398688a11861d449885915234344a70cd0db19615e5fa4a27a3a8d11ea5891e15e0fa29cb308a9966d8d70cb34c53c4348a93532c54cd72dc24e46caf09547c51415c4b8d14d481a1e35c4f829d3516627cb730c9d)
(br 135
(k 8 13 0x274618af182186509b62c429c6789314736d0308f28e514d110d2067388d85b946162619470f534c30d0311528e33c2d4a2a063dcdb0d320653a5e0735ac4f868a8e0a3896b38a3a7e6386392657428a5383698e2d458a0617e17e588b536d0b14513a2d419615e678b55c433d6d2f61eaae9a216239d0d0c7226196b994f17e2bcdb0c3051ccb30c53c935f430c8fa9a09d30c5a99e13a5885aaba16231d4540d23093853a3e0e68a94216e142639ee11f2547b99a23e29c8a96a14e18e4986585193e1ec5b92a1260ea4a99a0c72d46894530ccf07a8b55443a85a8c31268a98209f15e3d84f99628c34ca711309f47c48ca72dc50c40ccb0930d132ccf23e23e7a9864e8b990313e1165450d0bf51415d4f14f274514f515d09d514d12c535)
(k 9 19 0x5899ea7a0647c898678515232dc6d9ee24e3dc52d1f54c31c48d0d26654c31c53a0673850ce706d8e74d4f708f9ee55d1357c2fc40c6599e0cd434819ce0bf3d4f70a747d0b031ccb4d44bc8fa062ae47cf70898a736c4d8939d63dc44cd114b47d050cb39c1cc17ea98cb2942950d049d5f294c706692a2be7a8b5182284db14f0e74fc44cf724d0b12718e47c4548fa0624a4d4f70cf23e1a67ba5e26a738af8a290d5ac2be4998e14f32c57cf536c2be639452950b58c22a99840d4d2a68f88293f1ee89881881a3e2067583ad153dd2f04d94f0932fce70c732c5aca2a3e25e6da16b893e073a4e868689ee1b631c32d0d42c14a24d2313721a58a0609724e6d865a6a43481a2614e2e28585b9ee9283450b0c740d1f08689d3ac22c2fc26cc712729d8f0cb28431cf542c3ac618d147c36c1625f99655c8fa2614e18623d610e719ea986da6e19615e67a1a16a33c24ca714a30cc740c7501a50310354c29d0d33c6182065895333c5f9b623e7590b10b3dc40c33458a1a73840c6789d48c7b891aa639cc720c8f8672863045189b12132c4793740c73840d1f49c92875865a068689b9ee053a4273873a4e40c638f50c714d344818a5aa64dd1f42c47c47d4b24e19e4288fb3a63c5cca117523e414cb2ae40c47c818f74d51327d4706789d11536c2d4f714e97903081a3e4dc30cc725e49c928db061a069086d9ee1b640c6388b44d050f514206710a5298e14e6189297e14a09f31cf512139c20d0313736cb507393e40c4b89314e254c10529662fd0d42cd7)))
(br 144
(br 121
(k 8 13 0x48c126858a513aaf9370972de2ae8d881a6ea388591320616e6b88189747c294f71034dd53097a4a1ae9e8a9a8610358d3713d3dc1267ba2616a1ee9b8a549d5d1130f554c938618a39ae818a98d10b112d1f0cb42c2dd230c309626e6d9714bc48c7b8b5a3e1aa8592f2cd5510b1532be9e87ba4651c5553f1030e74347a91311326e9fafa27e3dc8f93710d28691b5a0bba169f94b11351c919256245c52f13711f554919aa47c9b9032a62953d24a2464dd1313323644c54d1f3d59554424c2cc30d3d1961ee898b72746088a847c9d44d5309d173254ad85ba260973dcbf46c2365f94a23e2745b8a74dd35)
(k 9 17 0x29c738c7574898be8aea069b91f0d5434574a79272264dc8faea1ea4345748b18e9282bc9795741c7a883a3e44c2d44bc598a398e4ea0614729c2cd030f52068a8b148c47c818b142d550538c32748587590b11b12a4dc22cd513a738d110b31c33c6884d96a30c53a061ce34c29d03216caa8e0a723644d470b12aa2d452a06b8a7a2aa53c46d3d08d8c70e75bd3d296918858aa8e71552166a8819552753d54c40c30c858919aaaa867ad639ca9a8646c6790b18636c658eb10740d23103226638aaa3e2aa44c32d0b27a93840c638d514e9e89e92a27440d272a273a8e4185c50b1aa16e9b8a9a8613740d2f0f708f41c55d0b15744c39c85a1a1964dcd551c4bc8a8b590547c758a985b8db28e97a0e1a620e6d8979d644cf70b119623e5a90342d55032c7390323c86a1621699854d254142dc39d474dc1d66a9071ea4dd2f5449f08d8db3dc12a8d9ce49c46d0309314e3dcc708b29636c6a89b91332c44c7b89ba0622633cd558c2c68f98e0f744d7127c0ea25d3710620e6a89518e2e644c44d1f0a740c24c4f9aa5aaaa1aa16a08b2d4d527c1ee1d49546c40c8f84f81f45a93e819aa1aa4b865a6e29c20c752c446c5b8cb1aa5285a829c8347c1d4c10cf14e14e608f727c1d4a531d4708199652c24e819130c70831d42d69993e8387a9ee13e10616a4f8d11ec27ccb16e8faaa0e732c678c323636c27cf70418db2d4738cf14e30d0358c19e4189f15513e13e5b84f9968fae206d96e4b86199620e4188391352c44c8fa4e0fa32c27cc70539464184183e9866aa06a393a9a89b8678a71ee55439ca513aa386d8a19333dc3dd1b4bc0e75748191f2d425e638bf2950b08190b3125f54713741426e8d8d311b36c8388fa1697aa209d0c7294608678a513a30c6a96aa38b74f4d7))
(br 176
(k 9 13 0x86a6614e9389ea2a28e9288d84f4f7494a2834481a6e4f51541414a27a8d93721e3056b2ca5f46da2a998a293d14723c4f4c71454352705f8ae9ea5285290d0a736ccb04f96629ca109e99660a4a85857824c654a743418e86a16a28a38868b71665c54533c7b9a24fcb98b9ae227e345550cb2e66388990b18e5cd4728e58ccf14714749ca718e18e9b8aea0e818689033cd3d09b93f29c36cf70a306729c4189f8ea63852a1a92814e879a6122678eb1532ba7b89f9e60f733c3d50b0cb34c244eb34413a8992526615ea185f8914dcdb10f40d1548c1b687827cdb1d68988da0e20691886861a260db43c970af40c44c44d0341c9d079893a0616e8993a12728e81a0e2fd3d1665a8579a236c2dc4f99620e618798898f32dc1466186d96e28641caf43c9d09119627c4a97e21e21e5b840d0f10f36d0724d15086a4a3cc9189e88393748d0310324687865887a063ac79a2a5383d45aa262865391311b2cc2ccc327466844d1b22a48cb540c236a3a0e12621a658839132d424c9110709396a89a062067a85b8cd51432c2fcf52062bc54d0d26e4aa1e6788994526649c5151b0af0af3ac24e57a3627e46d1363c4942cd1323636cf53dd35)
(br 154
(k 9 17 0x27a4995e27c2cd1f07b1b6538e706190e39c4f827c832bc30c5399625e24c7396616627cb727424c5399a1a226e434a70cd1ee39cb307586da368a88aa1a5784f8978cb2bc738c32742cc538688db2bc3b89f1ce5a92219628e2451f1ce1132dc554eb16339c29d4743420e659b61968788f91311f5149f0b1853a8e27d1f0c341c73883a1e1966aa065885fccb2061e651d1f065a6e13e8189ba8e4bc15e9b93339c7b846d532d640cb99470bf4bd1f58c14e588539222d64f84f8db20630d7f14a838b18b1a1e3ac17e538eb1b69b8ada062de92b2a21e0b148c6da0e22a40c87a6e20e978b996310343c7994747d4f030c930cb2750f0b31868185897e14734c4f9032a630c758cb47c54c9b9ee89b3a15541c30d0f0d108341caf08795e434a70b98cf4349b9450b715e8d97e11b10f24d7367446c2c49d1262fc5791321e33cb12445282dc5719e4a8a293e2b6254a298665824cd10cf15e2c45b8a51cc1ec5b8c31964f84985b93a0d32746593e0752543ac9f345150a50b12444a89f3351f0bf0bf3cc518cf0eb10d3344e89f32c21e8f91b30ce708b0a529c29c9d0cd09e996578eb0a734c738458af13e29ccf2c441c29d732b64f4c340c3109326e4f47b869907206162658879b639c54c40d3d10341cc32740ce5b8598b725c4f8f744c47c43c9d0b741d4506d93a13a32cd10b41ee8d86887744c2753d0e753c2e66d90313e8388f834d1f43d450b713e40c6d8e713d32c79a6e2b834d1f1e639c47d030f332c40c47ce75cc3cd5b081a6eaa8a28db20627d070a749439c4bcf320e9e85987996e36c65a26398838599ce23643ccb0b14dc7b8698f32060952bc344b132c7ba3e6a9421452a68786d8cf166146a9a263543cc879071ee39d1b11b494f5)
(k 8 15 0x46c40c6193347c43d2302d55347cae885a362e2574919e64bc22d0505aaa65746595744c3cc8593305fa162dca2a3e4bc8285ba266889791b0a52be54c25c838529ae29d6b47c59c9b8cf2aa25e1e6a294e39c83a4681a7a17e33c578688a747cd697d0cf1a26b453a6e1e629a919751aa6b4bea6686827d2f28e2460a2b1269847d7151cb10bf42cd6a1a41414543c9f236ca85f8cd0b33045a84f8599e634c21e39d71434b154c51ca992f10712e335451454dc869b69285b9250db21a4dd0b11f41432c40c54d631e62e24aa7a1d65151f5c4aa90f344166a9a264942fa68a862266d89fa1a2fa5553748c48c3dd3f2aa35c7995d07aa7e4f8758d319e246618b70b727cd11231aa33c4f84f4aaad644cc340c155345570c140c554f51035c4db4bd15)))))))))))
(br 196
(br 84
(br 144
(br 152
(k 8 14 0x414254a71952d44ecaf8b54544f4a395b14713b28ead94e06aa8e9ead627a3cd3f5d41aa85a9e2da2be4fc9e90b24c5b56b16e48ca39a20baa8e2ecb51a495a7a1f420ad49620cf2d48289510a6884b482a9e4e8529051a2c6a9a49427e1e6a3b1610b31c51c859aac383d451d7520ab5895867ad66a9160baa7eb594716b42c8a8fa19521640d1525a46cba94d09f93b42c35d034f4b513f15f4ec54d8d2361473dc97879a7e54cb149414b42c35d1b4f427d0534a67435c5d89d09f4154d1750d527c9593d06aa9a5d962206c68c6a4aa7ae220a1ee8a858a9a4957d)
(br 160
(k 8 16 0xbea8e56c57c46a7a5d87996231a4f50b08527a7b8b684aa7a2c42686793a215951132fa2b63dc56caf49435c5da7a1675f50d454274a5032867a369e87d24a5a84ea0a09a09306925452b6a27623c4ecc715e92a7a31627ab7a2a18e41d7d06143459052a5a15b216958859ae41c8687d2742746a8ab95d4351511524a7984e95a2b6226b38afa4a0fa8682952d4f45964446c196268650ad0ca67afa4b432c8517d1964ac5d0adb1615e9e94a12b15744c86886a1651c18457a7a28e9294aca823c83afa4349ea2a10b27aca99d2542ce62d251ae226b6840c30815e8d94ac09ae2b53d22aba89598b05dabacea0a4486a84d0d516a5d88588b09e91e8d8f71531d657a4a22a1aa9e8f32cc42c2bc499ee51c9ea5611b3dc5584a93d31c6a8baa2a8984544fb3a62c206a389f59c24aa390b0fa9582695a838455071aa1766789d434d1)
(k 9 18 0x16a8b92b1ea43445d1f03c8c14548594f042d4f49c899670f515339c3d4d594f316434ce9816a52b05392b32d2551c25e42d2b1ee54c0e727c454bf33a9592f51d570a7b521e2ad96d1852dad08928928f16a47a8688d54ac2fa928a51aa8696228e4349591310d10559d0b0eb19ead8a792b2267b82eca51ea6b91221a58c59c7ba560bb59c3dd2b494b687b92f56d154ed5d02c4c891b5752b11544c6452523eb888f8468b214e6a8758e7216c588f9121aa688918e7059abe8585f86a94e11b2fd5d0b74944fc5f8a32d468ace27642d1f4ac4ecaf8469ea55cf712322e73891a0628e29e45d234b48597359c49448c2050316e2466d86d92d2065cd476bc5cc3dd23063a4681ace2be54caba164781a2c096f48c9391716f57c45ca7a5a55c24646881574b310b28e10351d2d13b5cd1f2ec17454c2045d05d24c24cdb1962365ba2e16a5285a9530b51a492852aba1122a62be52a0614a7b91f53c61ca79ce08117449a2e9d8558db1712044995d15730252a1612610b22c53a9e0b8a9e9db2208b61d47040b228b95d354d70a9a4a2d424aa991a56a7a06ba169e89e9ee44c5d92b16210b28e9e92b0f720e2363226aa7a62c51d2b10b1234f4b353c4151f22c09d3dc1ae7b9122465d94719142c224b153c7d048ce713d40cb992d6a4c8b2a12b0f759c8391f2244ac9d31a17611f2344d16a2553d3444ec13ec2a5619e6455b12b53c83aba0cf09d344850d70852be48d8510b344baa9e1a232867858a9e4a8d54354d)))
(br 152
(br 104
(k 8 14 0x13421a2bc4d49c7b8aaa1e0baa367b8db08790a678978db40c86832c9f0cb24c558cf42c9d02349d5544bc52d750ba41492846aaab884e8bb1e627c2064e8cf51c5ba9a8f8898274c71d62dc6d8f72843543dca142c47c859ea25e1aa11a7a9768da7a23e2ac7582bceb07740c2ae899ee226678578ab1ee33c6351c46c859031ec2bc1e49f19e2acdb05d9562e827ccf21655c12a959ee20a8f92611b226226498db1667b96e8a8879064b8419361b62dc7b13f24c1068a95514508f1ee30b3a1349d16a08a2aa8a88d96a414790818c20c22aa8fb3a4a82d44d1741ee2697d27a534ba9052aa4682347b8a22d42344d12a7a86d91b16e3ac12a5b9e61553d4f715543c4f8cf1f4b1)
(br 146
(k 7 8 0xcf42c42c42d531613dcdb14f2a6b8887a1a1e61e69f8cb196858ab1ee6d89f90f10b28a6da36434b11132a65c44ec979661ae4ec7b8f34fc17d32d6128a869613d4a287aae62ce46c9f99619644c858f750444d3b36d15)
(br 83
(k 8 15 0x21e14724d0b096a7a918a392b24e2564fd1f09f84ad7d27e81a2a2de8fa7623e36c2ed0f4bc47c4f49790123e81880a1a91858d471552ceba95b0d50d54fd3d29628e52c87896a7eb08868ada061969f8cb90f35c39c2c50f17e27d2b5150b5ac5845855b11f11f4ec42d4b13b48d67049a169f8638355551155f439c49ada4f53b10557c42cf30f34bc126b69610e74f4a5a4612342c4f4eb1e622aa592f51d2b1571472c652c97851d2b2ea2b53b5b420435cb918e3c5550c1a8e4fc51d235841ea42d614f50361c27a6da5e46893162a38e713d33d032562fa8086d85d4788a3afa5852740c9fa1628a42c5145153d1450c748c78aaa8193f47c48c5550b05d13a334808b140c4ad451035c440cc710b4fd0f1454354f)
(br 90
(k 8 15 0x10f0b333c7b93f10f4ac17e2cd2349c04331d032a64fd0105d93f4f44f4f713d50419e9e89a16649818ca50b31744f8a0aea5542144540433c6a9622824b47b87ba7aa6a2612b1aead8589ee0aba06678ab98e39c31c4ed0335c2ccdb14f20c9f92b4f44b44fccaada2daa089faea5f50146c40c3dc35d631b6206a093d4ec58c931032567389d8959ce59835d3b3d42063dc5daaa0ba598aa9ea4f42cd6d1032a61eaa393d282caa5e8a824cdb15b1ae81896a7e27a678bf18e4f4ad94b6544f4d514715b43ca58a3abe36d1529e23635d755c42c435d155f421e4ac93047a7a6a89f0c736c4f44f9ae1b65f86a962aa86795322624651d671b627aa789ea560d54acb15350b)
(k 9 15 0x1a44685d28e0e719e32c6da9a4b45894a0f71b631d4d13a7a85d87a92d2756110f41443c308114c740443c9d1534155506b89f98e4985da5e1362cce7034a262cc4a92b3dc294bf1964a84797e31c2c4970cb08f31c9f86399a4988f31c558b31052ec5f9ee1262064a8a533c27e4a8f30a52364789d0693acb71dc22a6388f11b246678499ee2fc8d0e71ee069404c70414ad1a4cf1ec08f44c5f92a42c8691b036d3d23c234bf45424e5890b0c72754511b1ee23ca79aa418658ab8db49c4148086d90b454c710521667854c853dc554ba91517533d3b08aa164ac9191b115434e70ba88546c2151317542d2d1f54106121a21617642cdb2741b64e84eaa6216959ee24625aa9842ca99ae8d93f4f419e91854d0349c40c42c9d47c28a95a0a1361715148f27e36c3e8bf43c534534f525a5f43cd7546c869620818f546c8792b53446c46d3d5c4aa88d9555f486a020bb4f436c9f99e2741ce818cf48c8290d05fa7a89848c93a064ac2c51351c36c818e70bf44c40c8994a14a8688990a2a6aaa020d736c2bd2b0d54fc829ee20a13e57cbb19a2464349f90333c44cdb0e72fd0b5041841968f9261b6414bb10321e1341850b33c12a85875a0a0d742c659b64e8598cd47cf31d610f434579962ec1ea73ab61ce1ce8f97e36c1ce5d8bf1b68588590f2b647ccf2c4504918e723e1ae6d90522611f39c4b8db27e176678bf42d3d046cbf5d44e8cf175294428a98db3d427555195435015ac8b)))))
(br 128
(br 160
(k 9 16 0x2bc7390315d1e64a8ae9ce33d0d2da918b692b2ba42855d232d446caba7a0db5345290d103236b68ab90a2d52f10304aaaeae8a549c24646d2b1034345b51329a968ce835c5d047a0612b46c81a5a25a9fada1ee59d7d0c74f4b515714f5f48688da9a4ab6a0d705d1a5270b78cb49d672da31619640c6d50b19e2062954759c5a8b348c206b68d704990344cb5067a26b98a391359d2d1230c717414aa99670a999e32d034b53d5d419627ea784797e9190d01152722c7ba2621614f15e638bf48c40d1314743444c858b315e40c6d845a4e9f8798639ce2bc31d031b68b92a0479cea989f98e5a89189d0e74353b1272ae3629fa5eaa844c0ba5b947196b089dace9395b09d24e1ae106938d227659a7a15727e58d5535a2aace8db09d6549e9754bc5549d88bac256d7d08190d2cc4bc9385d8eb2fc9daaa1669e8738bf62c3442c67b97ead85f85fab64d8478e710333c23c9d0db2bc2bd5b1632fccb09313f3dc19ccb19e4ed1348d15)
(k 9 19 0x52ca99750639b608d584a991348c8fa7e22e9393b1172161428996f17509d54c5bc23c559ee62cb38a16042849d1ee638604f71ce41d5352c39c658a9ae69f8c0aba9183b82cd810b314f36cf51731071ee2bc63b0218e81ace14f3d4cb0b52852346c1ee45ca7a960af45c23d1b2aa918a5aa62de97a762ba1ce1ee6398b2fc978af0c598e9f8599231172a65cd675bc50897a369592714b1660b345c818aea8e2952712742c2dd5511741c5548ba262968a88b88b95e42d2b059a2a08d2ccf514a27e49d550f5574458348f529c5741a49507a90345d151a22948f16a91ac29e82363453b28e2ba4fd230d11ce95a9a4bd0d15525622622629c58d5542cc70b55bc4f51b21a1232d561052d535b49d88192b51c25e8d94711b4ec938a985fa3685897a269e8ccaaa4344fc42c91a9616a5553b5856b0554c742c555231554fc8d913031d0b23644cb54f486b2a53439c6785b50351c51d3d15527aa990d1554ec4eca9aca352a688989da3611e40d2321a29c2ca35d1b1f440c6b96ab092f53d2d))
(br 160
(br 68
(k 8 15 0x1251254f4ca8678cb21a35d7d29a5743dc40c9592327e6aaaa7985921a1b42ec730f31f41b49f1aa35d151150cb116928d75144f45f5250ba31a6a8ca25e11521646ccb05d2bd25024525174bf1ae14719c858929ee2c68d94d44c1769294a1632bc9396f1b60ce40c554e742c59c2bd553dc4149d4ac8508f0ad9aa869452aa09e99e3dc85a369d84a9454ac31c65856d1746c2ec32d0b19e4354549581052a5e0cb15e8aa4e0af1ee5d8cb08545451c52a1692849482a1625e2bc5fab61eec688695d51d2b67410b175450a3a8a428658cf12b1844ac4acb0a163e94510b43419e8590d494a51032362069588b9ae1ee32c638cf44c44d0d3552d)
(k 9 18 0xbea4a554b110d1575558d05f8a52c55d0b10b14ad0512731631c8289393a16a57426a36494aaa7a24a2faad96712f5741ae978af4f42cebea1a17625e638ab97e2c65789d0b1a5e17e91a1aaaa2a27a434da92529a968a589291b4f4328a521a23627a95a0a0fa2c49590d31a1959d18d21a4f4aa9151842aa8293a1748aa4a574a698d18d1944e892a7a22a8688ab2a22a22a868455544d12513a1952d0a449436c91836d711ae2da5c50315b2d624d2b1055751b2aa1b524ac08af1254b410e5d99e5541949692663a7a5f41850d1731131ae2fd0d12741c6751b16f296574aaa7a29656c4fd554951516433c25a6b8969765545549d4f420e8292d24a7b84e892a5a8584b485a561ee32d2512533c4b50d19d56c4b53d2c436c8d86d8b9a368986591349c3cc5da4613b35cb98aa95e9288d8d54f5151250678f74957317344c5f867a0e24c19e19e19e8d9ae2ae8585fa56968a6976574aaa7a2cb2201f459a2e55481b1a25a3551320e1aa8689a24a1b622e9d90b085a4a65a4e1951aa2d52740c2966785aade8d828e81a4e44d571555740899b63dc9589115335c5d091294294cf4946aa5a9e84941b6938ce3044e88ba7e6585ccf31d657863cb9a4a8d836d1355c46c46c694f433c8b865ae61765f8f7067ac649c9f90d2bc19e65a2617e434aa8cf55d232068aac22361ee4f52b0f744c8385d8658af2c42bcf710a9289e9256344f459c42a4a41ccf0b127a3dc488b50da194428d50b35143e89a2364fc6a85890b28a26a1a27a4e82bc48cbf10a9290316724a14b4951724e6588690b1ee40d5b0aea7e27e9292725e5d51307d0af1ee2748555436c32c8313e0af495470cb2dc49a0e1ee2753d454d1))
(br 176
(br 138
(k 8 13 0x14e9582ac57a8e3d42bd2b05f91aa2a4a1b65545bd2b065a4e2fd5d15f4f45544f52552c2cc93a7e2ca256b59255150b0554db27a2ae59a4e54c4f4af9532ae8d83cc51ccb49c62cb1aaa41d4b0598f54948386ba7aa28599530cb55451d571260cb2fc6da8a1969e84f5272de58caf4ac24a6d8cb1262cc81a7e8b816e1ec2ec6783ca1e469963dc33caf49417ea28f714b59d2b0cb2068795f15e1962bd3f4ac9385dd3f2c62bd251252ae898f55542cc31eb793f2bc234758aea162cccb1471a945cb3a0617e32cf54f523)
(k 9 18 0x49c1e6b790b21e4ec4ec8592b52c3dd3f494a28b388b86aa562761b68baca7b8126a5a2e5ad0b10b3d445c3dcdb11b3cc3cc9d97618f45ccf06da8e28e9da161275748396319e0f757459d6315e9d90f0f7216968958b1a764b4166479eea5b1a9285a92b534276858b28a3a1692893a9a8694513422621621689a2e2165394f4b442d471650cf27ead853833d230bf45c898b63ac798870db22622c8d9762ceb1a8e236196332b2a4e24e4ed2b2964b42946da8a85a4a11614a928b190a25a24a9d93f42c4955512a1170a4d53dc25a49c9594553c4ed5d53489048c5ad0b0f745c45d4b4ad2d14f3d44ad4520e4e8838b30688cf166a5a3624a9692b10749c2aa93a0611317e55454cb327e0bb2cd6725629cf71131ee67889a4e2367585389399e19ea385154725663a060a751c284f70a731c81857a5683a4624a18e34455cf757c344344529ea5f86899e0d725693a5a28e1aa68aba4fc23c678688db3dc95867a7e41c2acbf22c48cae86b852ca398eb38d157c48d3f1232be958bf12333ca742c1d614e818c1a16658176918bf1b6478568bf5ccaab5e1ee60c91a2608f51d0705d97e3dc1aaaa95e46d2b15b06d95a5389186594ea38bf12324c2fcf712725a24d0b03599644c51cbf2ec3dc57a562dd2325a40c7b89d17642c5cda109f8f748c89b5260d55065a4a28e9199ec58478af0a594e51d0320e19685855caf12d0a732c8f36c36c8d97e11e2bc5f9ee14b51c8585790324e568bb33d670679221b620449a161224948d04788a11e4945d11a31a494af12d24a6797610220c919aa0ca4b4ad10b0db2bc2bcf74acb311b0578ca4e88590e25a2bc2057312d40ca709391b23c2fd2d15e5d89389d90352c9699e30220ca99131665b857d2b24cd745d3d))
(k 7 15 0x16725e13aa58b147c35d131174952d29e29e2cab6885aaa24a89a7e0bb19e92a7628e22623692a760f319e92a7e8a8b591713f42c92828c498ba8aa56029d65162454678f551d25053d6522a4fc8d8b14953b57410f47c55497892a7648c7a89592527e8fa2a2aa85881a5ac8896acaa294d))))))
(br 92
(br 136
(k 8 15 0x3cc45c21e82887a9611aa392f1b14fd5d13a3021863c8b713e20427c7d3452b0eb47c4ec8188f8cf434216898b2889aaa8fa7e27e2baa58604a7a8e52cbf14b28c35d130f54bd2b544185294434d554446c3ad4709f22635c5aa1614b216a3a5625e5daca2ce53c9d4b41b443c818932fa8a9052ea11a1a68a98d5545b4cf1e4d104eada4fca7b324345844d4c431c678a897620625a85881a4653822839c814acb510308120679829c7390231697a56d683045b4455551e58513a8b823e8a9e62cac28da1760da618b50bb46c40c2ecc70ad33d2309198e34c5853b1d635c7994e22e4bc4bcd71265bc10e4697e0eb29d3f4ad5d05391a2d45689d08ab023682bc4ea5640c4ad0b0c70d53ac31d0b16ea38cf11f3cc793453d)
(br 152
(k 9 16 0x5b9034542163556b153146215150d51f44fc1ee6aa5622a8194e4089e9511515d54f0b1966585250d528a5545a95327e2aa81902a8895a5e554a987947c2bc618da22628d0316a8a89d1152c42ccaa98d2060cf1ee4088194e8a89d1152c45788a25642c24c8f96612f2169f82355514a51427d154ad511471262bcc70a322615e9797540c2ec414554af1344ad152eac68b2cc84ecba986354354baaa22a227458a9a115162618bf5142c43555128aa784096d0bf4542a26aaea216a28514a516d2768aa5e2eaa794e10b5448992f12d2fc545754950d05893a0ab1847d06120440c40d0f14549c162a39552a2415570ab8ee7bb3a03e8c27b8308bf6743c92628a28a4959d19d554a6a3e0f222a4e95e22a194368829611f427a6a9022345787b87b8ce43c43d4505895e8189f1e63c89a03ca8a2682aa3caa2128a88920f60453dcb70554d319e42c5d8d5544810cf1ee2fc8590524c61046aaa4e8619470f72dc28c3dca7136408be90524c51c8189342d15214d1)
(k 9 17 0x28a14a2344ec4ec9390351caa8f31e53d05fa7a13e40c59a2a9594d08d0cf2248aa4a1654942aa0c749411aaaa56a3881955514454558525a2ba0af45c958449654ed251251ee35485a7e2164f445c5baca968cc8cc91217d4955d13aa39450578b31ea9293d4546d03dc7d22e35489925182448c68f312720e46c48cf727eae8ae91708f27e5390b1e41031669d9235745d8ad33d3d03553d0f444c4fc878a313e3dd2b27aaa92545481125059d3b2aa15e594254944ad15604a6811e8b88b95e33c2ccf76053d14524acc81654ad554542bc10b45547276b288928a9294d0f3079a4eaa92b4f47934447c599470b2a7e20e43d2f13f1535152316f42cd10eb21e0f744c979e628e858af05d95e918e74ac2fc5791f0978f73cc918d710b4acb308d966ae88588990b2ccaea7e15548c838d72262ba95840a3e2ba978a7b0a8188588590347c47c9d90b46c4ec579032aa2aa14e81a3e9187a8ad2aa979a29e842c8990261417e858d71ce07ba164093b6b442c9f10b10f49439d4f6152b051cb2a164ec91a563542163552b6b46d09794f2049d88f92b2aa918aaa8e1b44ec91b0a81a5a1ae25697897a763d44bd1f24a2560f31eea9a3e3329793f13f1eeae9660cf42c8f895a0e25e25e51cd321611f34d3b43c4bc3d457a560b32bcaba4610f48c4f8919768f89e869a3e9d89793b246aa9ee27a41c9584e95547ceb3441a657823e499a6574a71d627a6789d9ae25e5544ed071ae48c48c3ad2f47cc30c315e08748d1f12f3ac4bc69a0e2764f44e99e68a068a8a392b043cb9aca8f9074545295529e9d895a8a0e7515250a54b4b113f096a3648c8a925256a3ace095a4629545012ea2a8e48cf31ce42d3f1470d514a85a5a5f835d3b0b98894ec5f8d129e8f8454859471326ba5621e9682cd3f4951343551)))
(br 152
(k 0 0 0x0)
(br 76
(br 128
(k 9 20 0x4fca598e1231b69faa649c256a393b15311f1b631c85a96216b2830a5e55c5bd3b185181256b6a8e16a30263aaab88246b69556654f4b449d5d04b430aaaa394f2ba868869812baa6811755d2b2ba1654ad4b2aa18b52c33d530c7206355031d4b522c2fca30f717e33cd357411e8aade18e8d89d0819aa27440d1b06aaba63a9e0c753c7b8818a333cd10591a229e1a28b90746caa95e91848c40d4712b46c7bae253d2d60417ea5813ab78698c752d7148c2fc0b531ce71a61aa2d50348d5d2ae2ca9f89fa5e49c24c818598b54ec34a361032ac44d530b346c28cdb4b46102cc5f9a23dc3445948c9692b2453d10d0a7a768d84ac59a7656cb3859a962769f95527a8a841c59d0329e3dc68a7a2aa43459a7651c9f8a3889a7e4ec4ad5b2aa2de59d3d4552302fd4714b4ed1547c40c6749eae21ae2cc81b0a14f2d6b28da2ca2caa389d434275554b42ea9e96513d2d4275151656644f49516509d674429a253caaa5ea88b694d10314b206a796d5d4aa8f51170b33553b11b4f45449f8739136543dca59ea3548b82cd7346c354295034352b056d952ea1d658d5517544d2f0f54f51507a9a22aabe895855d672dc355550b72aaa38a38b74f55d0611745ac2e86aaba5f491059a0618e2e8ce89d2dd991992952704eaaa1661ce40c5bca34344acaf5cc3545aa9e15e18631d030db15e7b883a1625642ce759c58c34c818b195e52c2bd1563c2bd271152aa0751aa434369ceae857a4e5f8b890d163554b6a5ece88a8611223485b89595e33c43463a2622a5543dc739aa5f81a66391b2fcb52142cc166578922d4574689220b33449d0555992ba248cc95d2d44891e7aa461952a2b88a79136642750d4b541)
(br 160
(k 9 19 0xa883aa4a24654418e9695149431c8d95124c2950d0bf1850b1511631ae5445457121a9299e2ce1272d55521a16692a2a25a18e4548b8f70b50f72951b07ba5a4acd511b36a31d0b5c53d07a8da2e2678b893a0c74155d060aba2742446d09d5551509d2aa10717ea389d2aa8a8cf43419e1e866a2a22a3687a9824a82aa24a8aa1a10a4a891aba2ac2151b25aa888d8bf42c4e9510aa9668a8cf16d46d0d15549c42d2b0d712a9e886a5a18e5c5251844108d8c72544f44f5b51131ea495155c42464f4c725646d5d0cf434596a42aa8692525a18e1625452d2761ae19a30463a460ea529ce0d743503073a564b4930b13d50b09695d2c4a89253dc1ee36818631d452aa85a1a4e89592f10b4355b086886ae2968a98b10d7545252b653c838f533c0da254f50db2561aa8b9032ba555714f59119d22a0cf2dc56a4a12767492862d1312d58c8393d0ad3d424a5b8c118e42d2b1634142fc898479e68ab5a3685faaa35c28e5546ba7a27a8982fd051aa9588519d4547aaba1ee05baaa2fd1312741d152562569e89e9ae4a8928d51130af36c48cbf45428aa399e35c3052b0651aa22a6687386d8eb16cbf1ae24a16ccf206dd8668b10cf2aa57866a2a22a608c758c246574bf19a2c4174c142c3554d1152750d2240d68a94715e2ce7b8858a390b40c5fd3b1573dc57b3a22a27c5790a15e67834d1513a7a8798752ba9e8216a5a4a0af495170b1a768a892a262aa24aa392b08ba963dcaea7a28aa7857a0e91851d3d13d4ac62d2546d810aa9454341b52508da4a48d1527a33a494f705f90a494cf10724a4f52f5445447b883a2a16617e7b90b4942bccf1ea0b33dc2cc5699e9e86791524c0b49d244d1)
(k 9 17 0xb293f029c85acad483696233c2742c51f2de22622e8f925594276b299ec8a5a3220da50aba19ea68589255142ba9794b0b323e9d92503cc775553f45464491848c61c91a8e35c8791b5148987985891f17e9190b4ad0d08fa462b6162958cf29e28a254ba91347d0d14546d3b057a56414aa8819530f3344aa8345532aa82a3e1e611b2a6514591a2b8868aaa2ba23e2bcd14ad230738f742c8986a91f41cd342d1f20e20e818839b639c39c959aa3cd2312b0f347d1b01d4d347cd72853d11f16f22642ca2891a369e99d4bc30e28d2b0c32569f91b16a089a1a6153b2060ab51c42d0d10d43cdb1ee9d89d9e29591b6a41653d13d2064ac7889f92b27a2c857857a7e33c182d4a765150d48c55404e9a6d4a5641c8f9036752f07717e2bc13b4ad9d27a434c111f3348902bd0f4ac4fd0d12b12354c67a3e27e8582bd2b0d347c23ea99ee2cc434cf4ec47c9590b2ae5553d11f0b7b3a514a9a5623eb38aaab644c9ea5e68a2a27a27a618b886196b46c30ca28c8ad68f96618228e67a9e206614a785690359d130b3a26614aa889a9e43cdb1992aa204d49ad13b6441eeb891f4f453c53cf723ec2a560a7b062c6b38db51ca9861a1616751c47c67a1617e91ad621e36caa8d70b14ac89a7686a5a25643451434c878f734447c31e2c5474347ba7e21e4f8a38579ee4552b3cc3dc21aa397e35c539b621e3dc8f8758f74fc6789f855a3e2bc2853d13f3ac23e698eb514d10f720e2fc9689699e6d886886a7e73a461621ee2848f94527e39d232cc0b19a63ac8f1132ac3ad453442bca994525a6d8b19654ac454b34bc3dc9f8eb16636c8da0a25a51447d531451ee39c51a561d686847d3d28e4ac4bd653450b49551)))
(br 144
(br 160
(k 9 16 0x7a9150b14943dcb68a3a9e56c46c8b1d48a8f51b61ea5da7a22a7989e8ad41c54483b3a0e7196a38f30b12dc27c569b615336ccd0b719a36d9d0ad2952523c2064fd070bb39c41c9586da2e39caf0529762bcc70db18e56d2f0f12162ec9f1151a222cbf0739620f12c49f17e17e8a89291309f45c5f9763e88395b2062068999e22a49451d5b10514a5d54f0f33d40ea34d470f52b5070639ea1b69296d14a56d1323d8b02ed172069e82ed7f49422d07083afe4f8a98ab0b72b463a2619653c918e720622e33c7ba2618231c4e8ad0832944fa0eb1817e738cb42c3ac918cb27a2162ac4e9ce83815e839a62ecf50f519623d17083a7a2eaa7a0636a1569295d0f55f51351c32c698ca9d61561272bd073dc818738bf12531d0b052a4a1ee7a8fa1ee42d054ad6710b0f34544f8588951d439cbb19e2140750da2585d16e36cb149425e5d8e715e16d42d952950d0be9ea1743c47522a1b68284e8932541ea5d93d22a434b712d0bb05daa646c9691631d3d2261ee18e5b51321451d0d0cf27a40cf529410b5d45b8ea27aca89520a2fa43515304d7)
(k 9 15 0x21a2562968f8f75ac5ad3b2a623e8b83dcf514a2a62ed1f53c20614aa78c28698ce903305150614c72364294a18e7aa5615a2567387394a92a8e28e12341d5b0539ae959670a59ea2a6a7a4a1ce53c81a1a97851cad91b32c7b9251ae478c6aa631c51c929e2a78b785287d31c40cd70859aea98f14ac1a623cf708d31c1a2b399e0fa6ba260d34ac2c4668a551c6088a92510a5d8be9ae86a76ae88a8bb15a32a18ea994a11e19e458a9a3e7a8d716f23e5ac5ad0b22e5382c4919ea2b43d4a553c4ac3d48f1e61eac59a21130cf40d5316e68956275670a545c538d11d48f08f0cb59d1b06b0c11d4c70e708331c5cd8b12d46c68a3ea382fc54cc11533451f0bf55c55ccb2b62a656c8b8d123cf302bcc145c22cad13b29431c45d6f29cd75d451c2ec51cc70bb46d6715a0ea1162ec53982334528ba9252b48f16711b2fd2b05398222e7a89508b294d75753d06884219a30420cb111f10a6892a29e345051051a22c47d09797647c15ea791f12b12b53c898f723e9d92727e4f48b1134b4a553436c868cd0678d34b4a520a0db2c52f15311f42cad0a7a262ba2ba6ba5641c8f842d4f4342fc65852976335251f406b94a958f50958d32c4668a54954710b2ba9e84f4f308da5a4350b2460bb51d2b2764156b1254fc05fa56a3a1a1ae23e2ae6b8f5294baa764154f22c5ac4fd6f20a3169784948392b2ad470d7a8e61c4fd5f43412d2950d2ea4147a86ba7a9d895afa5385d88aa564fc798978cea564354710d23e9d8578b707b2ec8509d4f44ec4ed1b27a27423e9d94754c36c698f34bcf534551))
(br 160
(k 9 19 0x11711723c608d514a0ad1621252ec5b88a93a2b4616b46d059cbb29442cad8c13d4808d515a2ac82aa63c4638d504f9827a82ec6782d96235b162ce2c8568a3982478828ab2462dc9d1b417656aaa2026b91609f23c6a88515a15a30856856a2e2c883b3a15a294d7080ac24ec49c23cf54f43d4216b38d74152b10110b2023d48f19e9191609f0739623d4859163a88d10533456aaaae82eca507a9050b46a8da25620e36901574092907202cc94a2c89d19a6387a86d36c7d07b9b64f44f45fa5615e42c8992718e35c8da0210a35435c6a8674d54acb70f72025286399a2b46582dd0133c554958939ae5f8c20b236c0ea5b8d60db4057d0b735c2dc588ba2024f5470d724c0d555445962274274ad15e91a2e4a85b440c589aa44c51cc113a96896a8a5548a82c44e8fa2942ac514a51842ae3e982978b186785791e2165f8aa99aa78a794736c1ce1845797e9785f8a6aaa17e22a6dac62742fc67a16b3815e7390326d5b0a516245c31cbb12f2dc67a2628e28ea295541d230b71460d71ce1265f8c252822c9514a09240cd52c45542c4d53044bc6d93a17e0c71ae528e72ec4ecc142d2b0b19761a63682494733c1283986d42c51c8585f9ce2bca505d94a66a4a8685542ad0723697897a1a0592fc6587d18b0551aa2155b23c2064da1a12a434a2a9e2aa5150748c59c2c50d25e8984881aa80b3a65880a9e2ce534baa2693835423c7ba2a919272aa4bd3d0c70db2dc19e6590748c48c48d8b18e898578a30912ac2bcaa9622dd273d40ba15e559223d45b859d5108b9ea515812aa0d611736c8f2aa57857a1a5888504796222e33c9127e65a4a1632fc46caf19615e4e84e98e0d65b90d0931ea32c8188d90d2bc1563545528cb14acd1)
(br 168
(k 9 15 0x65829466a8e86827ccf17e33465a7e19a16e25e5d84799e21665850962298a2a1a6d89284ad254bc9d92d14f0a7b065d4575134ec19ea38cd4950d09d94a4949f87aa5e4142aa9da2a6d8fa27e20e32a95a7a0bf27651d2b11305ba7a838bf13d4ad231234155d1131991ae51d2b0bf2ce44d0d4b42542fd0d47c21a30a4353b16308699e8189d48d2d20a0e723e35d0309da068da7aa785146782c4bf21e95a1616c4ad630cb36c19e1e64f92b63d3f10b1b67aa4a4589292f09e9161ee2169e92f2044bc9e8b227a35c11a8a90b47c954ac51c41d2f12f2164045750748c4f4839154acdb1611614f42554511f4b50310713b13b5151f1450db2fd2b10316313a918b3a162069da5a1b63ac738f30bb42d25434a705ccf721e41ca3857a5e9184f51b4ec3543a8f52aa5d8f34f42ec86a7651c5353f47c414918828b728e48c4150347c2c50d51412f3d53d2ca554a2a5627e0af16e3dc3dd5527a9584f4f712b3ac5fccb47d3b12b1ee43d0b08791e2dca58f710d5141628f95513a9e83dd2b51c2fd3f48c4042c45d8b74ac47d130d319d36d6711f4f4aaa5e8a84f8ab14525e5d88d95e0af2ac2ad1f0cb33d230cb0a9a7a51c47d2f2ec34c838f31ee1ee7a96e5088f858cbb2847a91a0b728e8f80da5085da3e468af0bb2a646c7548c4fc5d1234142bc8fa5e21a17e9ea162a642c28d2f3d4b1494d1)
(k 9 17 0xaaa8e4ac2c64b46aaaa0b14b5654ecae8045a3654c6aaea5548a8f548c95aba2aa4a831647a462baaa92b34496a7a29611b1a286a764ac9695d53443414522c5348087d48c6886694e45d0d4ec56ca388285d91621a538d111aa29014ac1652ec1d631ca71822fc5da8a2ba17ea299e8690149c42c48c29c68a56a290155451ca2820d0d45c44c4fd0148c4346082bc9521a22e2ba53982aa8488438ab274d14ad150811072946aa4641426c2eca115a8b91508f22e2fc9fa1610b22c52a3627e42d2b574246c092a1420479969183aa0624682848cc722a40c8ba1612345c6d8cf4ec35d2b57440c57823a5649c9529c0b723c5bcaf19e15e554f70a14fc32c5797e9191305b942196488af17e93840d670d615ec088d942959a29e86a810f29c811454356b1131014354f13d21a8b8521020f74aca511327e868c11f52d0a295b22a4fc1766d8c716e2fd4719e86831c8f0a394e2fc4eccf13b2ed0d29416e13e5d9630ab18e859422346d13b0db1161e23a8da5685289e84f8ea36c568638db2946690d13d45d812043cc574284b9a4ea3846ca14ac4ad550a154c142ada9e14232d4b1650eb2bc65a7e07b29c4f8af17642c41cab4eca282a8cd234d149561))))))))
(br 204
(br 84
(br 152
(br 138
(k 9 17 0x5747990b0a3ae222833d0b5f410d42ccb0cf15e6da822162ec8faa60bf0cf13f35c5f8b70e749d410eb21e47c73abe2be2be6d8738bf54d050e72062266b8878e733c21a659531ce5f824c7936d47065a7e43c5189706b1b62c49f0cb1ce6788790335c36c7397e858a6998799951554141e628e23ea9a0a99ae22a63cd4f0db16eae8a99436546d8cf574aa867ada49450da120a978a18a110f1d63dc3dcf353c2a6ae97139d350db24e2fc8d84bca7aea0be2eab399e818f313319e13e7985da36738738db08f2fc679132dc3ac8d9eea08fa09346c40d3f13f26627e9591b39c8f8ae8959ce28453c8791b5c43ac67a3e27e81875903585350e70e70e73dd2b2261ce758db13f40d2f1710f7574819ea17d31c5f895867a7e2fce71536542fcbea821664ac6b8bf1b6b88b187927e81a165a8758db19e3dc585030d514f5149b93f2be4cce715f15513f1b6b59755f4b08b5873b2aae8a795f17635d770cb17e256a294f5c50b08792b24e29e8fa6a798598a297628c6d8f30f3216a7850a8616b5545c54f40d2f0ba9b610b5d4b10cb23e5f8588bf3cc40c5f8a339c39cca8878e70e74ad7123eb38738818bb3cc858819b697887863a162665ac2ec4dace818db09d15e75a0aa394e2062aa8f867a1e1b67b82ac5d99e10333cdb0bb46c0fa6da4e17346cf75043ac31c51ccf40c3dcb70a089f1f4db4bc27c1ed6b07b40c5585d8ba1ee4984986595627d4742cd1)
(br 128
(k 8 14 0x6d85d2fc554bb16e236a985f8db19639c2fd0f42c1625fa4618e33c9787aa6a51c2ec26a3d89f123294c753c4d467844c67aea9695d09f5545b8869cea091b5d49a9135d48da82634b695d0c755444c851353d4cb1f414a1465b8e72fc3d8b11260932cc5f5031034d4cf10b20627e6b84d4cf54c40d472ac12a5583c93e08a5b85d50b21e40c898792942949331cb505f9b61767b88f90d39c39c1768da821b6858234bb28e5f889a6a6b8a290d236658ba96b40c9fa3617542d0d21e47c6d94715d15d5d442a4612740c8791f4d4cf22c3cc1e68f8b1a064ad350a2a3e49d2f13313532d0f16f21a4dcbe840d352aaba96d286286aea4611a195514beabe28ab1836cf517eaa94f12b14348d5d42ca7)
(k 9 19 0x23e6587388790333c2acdb2d42152f10f03485d3dd2d19417154d0b25e57454d7d2829288786b9b613ea98878d740c7391f10b4bcf5082a8e14740ca799e3dc8f8a0840d0533c33c89a1615e758f30cf0bb0ad27d0f0952dcdb11f20a13e6d90f0953cc7d0f52265d43c9ae21e48c4b5132167ba6608792333c958eb41419e82a1623e42d1311321e6d842d2d3dc8b12f04f98e2ec4aa064342549a8f343c2668591f0a393e31c56ccf40c75a0a2864cc9f94f3dc11e27c6794f42cdb29c1e62ad4714742c6791309325442ca390f1ea47cf70f75f415e4a8969ee11a8791348c49c42d2309543c899b66893a10639c8f8bf27e27d7128a3686a8ba20a468f508317d3cc9505b8970d524c4a87b1a423c792d43545a8f50658bf1a4878cf2543c84a91aae808a348ba20c174790859aa5a80942e8ee2349529c0ee3687b10d20c9684d13a0cb1e63b87b106114478d217e46a820732542688f8269552345113a1241345290d0ba3c85b88d8ba0baaa90d28a4d4828d50450cf2d44d08594723e5f90f1960ce678659e64a84a89b19653c7b93a3491623632a5d43dc878b7354828da1e42d4458d5134514b698d0955f4a69752aa4e81449509a4148d09d11a254f53441ea1ce8d84ea6a414450659ce2dc4f89a14a2d45d05f8cb29447c29e8f9969a847a0a2462ec8f823d1b3dcf50e407226823c394b4cf11b08d2ec758f30ce0ce458f7026ca511b2d4bb33c17eb38cf0f706733c8b08b3cc770f329c39c32d1b15547c4e8f52dc2869a89d05ba3639d4d2aa2aa9b90d43c4104783ba6a658bb0e726a2ea8f97e1ee40c8f8798cb43cf50bf2d422c8788f17626c4f99e13532c818cf414691f4b1)))
(br 160
(br 128
(k 9 18 0x2ce959e69fa363dc8691515d12b0cf4fd1b44c4dc2c26b9b68b8b1a1a45c2ed2b46c59d3f14626e50cf713f5552f05297e2563cc8d96e27e3acc749c17c31c9f0c759445cd70b748c44cb299e498938eb21646c4fc7b91b16e97879a562ca18e598b29ae498ee0b18b1a3625e9389386da3622c7b97e42acace86d88f036d2f1673dc3ad3724eb290a12667826e4282246306790a338830851942da261268588991b1dd6535d8f0b89653dc2c2af91b25e236a7854cd71b633c63a7e8988d8db4ac33c54cd72369387b88d9ae4fc35d273cc1b68da462ca44d0d0c71454fc35d2742d2d12320e4ac4d4919d64344cd1724e2c25d51b08335c2666d8f31d641c5d51b0aa91748c8d88b9ae41c4cceb1e68aae60b735c58c35d1b36c9392b09a97e2ecf311523675aca14a4352d2bc25e5d90b12312325e8b87b9d62ce8583e9466384555d15d48c9581ecb35cc54d07042aba858aea1a2b422c42c8951cbf16b086a9e4dd23286679ce10e23c6d89f04691b36caf12d096a268694521641c50c51d6714553cb0a2a45c1665590711e938ba96b2e6286b886dac256cbea362ce2ea36c83a9e9199e14f226678ba8b52aa8386795e1132466797622a19e5a96668858cdb25e12336c33d6306b28e49cbd8b19555d52f08d84e8d62bc8508f17444866c984e893a362be9686da8a2f8898a793722642d752c64ac2564ca8a14a48d2759c19e4a86d8cabe98e81841cd1083ace3e88b08391b27e48c5947d107234448478ba8a82354555414c2ac7d0ba22c44a6a21a1ce2e845294b1099a4e24e41d1524620e9588b08b2c68d8a291b24e8b97e20641c9589a8b394f51495a2e28a58d1b25a22a58c33d352aa919b612719c9f8c3855a4e58d15063a4e07d49cab5d449d2b07d21a9a89f90d13e2fd3305844493e58ca7a6a26aaa88f27433c5acb295f49d2d09d21a458678db22a5d51b44ccb)
(br 68
(k 9 17 0x25c9189d20a6589196e39c438659aa2266386a9ae10e42c9189b2fc2866592333c57c82833d374cc4d51311520a578ae8578d68692508716244c5b9065d82d852a263cc4281ae8d9b60bb1ae4287719e8985b8bf0851dcf309d3ad650518bb17e33c8513419e8689a94733cbb44c31d1525641c2ec679ae10533cb105f3050316511519451c8510d107574a516329a4dc28c97a1a8d846d2b20e5550539c26e5d83385da3682889a5a1034146d93a0bb1ae16e4fa6e16c4684fa0e20a4ea2a1e61745da4a25a4149299e658fa18222a428cf01c9b611536c5f19458867a0a05d19467865a0a5b8829ee1b644c958d728625e8685d8cb1b6354468b11350d745436d051aa4349f1242ec0ca8986d89d454d70bb1823e835d6133c3ac35d134345f0cb24e4ac9190d1e63dc739050cb0d72bc738eb41cb74cc21420e4f88996e658af12d3dc2bcb28cb33c4ac9f90d2352514c16e8991510b0f745567167256a189992741c1aa8a97d2cace95504cc6732c5552b11b2bc59d4320644cb2a0a0c740c1748509f2aab0a6e075a2a33caf08d86713e8a8858ba2ec42c8d15e4fc5148d99e6588d9ee2161752d49441c5792f0eb2fc7987996e1762bccf0d52c50d3445342ec44d4d3dca38a699e21a1ce49cbb086a46494cf58c33c8992316c44c968969ee4e8918bf1132ec4b52542c8b)
(br 104
(k 8 13 0x43449c4349299e1274b50b12d21a998f76344344dcbb0f332c6b31d0b51c44cb710d24a67892847a1633cdb063a564985788f49c1c8798ee9291325a24cf7057a0628e858899372166d8b71263dc4d06da2651c1ad0d2756505aa5a0bf1b41b4f711a95833a0e4dcaa90d0ba5884290b08515621cdb10724c41caf10724e126898594f749483075a8e2dc3e8a3a261ee2bcdb12708541c92829a6e658429264f825e638b099ea3a0613a12344ccb23636c4989193326e8184992f3dc4ccaf042963226b285d09f32d252ed15)
(br 176
(k 8 14 0x6a86aa5a25a19e65a4a16f4945f8a28a7a5a0d742d272ec5a85192d24e3e89314d21649c22685a1a4dd33092a4e24a0d74fd1333c2ed0d12542c17e869132169989986ba6a4984a23656c9693f11b44c1ae8d88da264388da9a4dc20c96a167b86790310319e8d85b849cbb27e27ea39b68982fd4704697e6da1619e4989b91313546cf713565167095a6642cdb13f22e0ee9a865a0631c5d881ac60cb4d44d50333c4cc2ca56a7e96816e35d3327c31d2d11e33d2744c45c9a896a267b93a22615e32cdb2a61ee9f9472ca4689f16e26e2ee49ccb0cf26e579b60db1e65790e31e5ccf745c4986593f19e26e6744dd6535c24d070db2bc20c498af2dc36c49ccb1654fc36caf0af3dd2514c22624c594f721424c692d444c44c83923236069594d733c418f311309d2dc5197608993a19e28d1b594851272267b8fa26a1a94d5132ce05d93a35d131661769ba660bb4dd2340d15)
(k 9 17 0xaa92512d06509a1b636a1617649846c4bd0d2ec35c739269989688d94f22658d2b0559ae29e63a4a7b86b86b897b1a8694f06ba9e928469132b4cf59432c3dc2b4cf266899230cb41c44caaa1a4e810539c85a564b4bf09fa562dc7399617e868a786d33c20d072c46342dc5a85f8fa8982fd0d0bf31d5507d53c55436c5baca29e65a4a2aa1262dc929ae2aa5aa0e8a846c5d90a24c3685f84f1f432c49411a6d8ab594869761165b86b9262682164153717312b1766ba360d758cc7594f702288d27e928b507d4d41c99e29a1ae4951b0d744c40d0d33c21a67a66266498498bf4ac2fcf315512521644cd73dc58ca783ba2649c53c4ad2711a92976b284a21635c17d1310b22665832d334344ac4b51312f434bb01dd654345699e4e844cb297e1072fd351650cb4d50d0bf21a39d5514733cb10d716305797633d6532a5f53709baaa938b3840cc75554f0be95d58c35d5508daca234bea9e8686b86ba5e10a5f8cf44c0c73dc26ccf5942bcbb0bb19e65a4a8ab5212b46c9288d82dd1b4ac16e42a267b892a1617e86846d2b11b494868d614f1dc899261ce2345b82350d1654948399e19e4982d49f11a24d3304516a8581ae9291346c839ee2684282fd0d12614a8585f99e18e7b8214f749446c9a9330c724c4590b1ee89aca128898aa97e17ead94303da26b98b9a4a0cf5ac9193553c33d0710724d15093a4a2364cc9286b89294f0d7434cf18e8992b0db4dc29418ea38cb19e17e528d617e33c959b62264984d42c1b64bc63a5642c4dd05085a4e46d250ae98e22c28c93a3633d130b39130e50d0c124a2564949b8d746c5784288f43453c8691612976b2817e8589292d31c4d457458d5b29ecea36b29ee2261261769b8cf5cc2bc6593f49433c498b19132ed0d0b2ac628e8686589944cbf0f714733c4cc9341c5cc33d1b2de4fc59c7b91b5f427e92ae2176aa89353d156a459)))))
(br 176
(br 154
(k 9 19 0x29c43cdb22608735c9b84dcf31165f85f82551c1e65fa2e2364948991711323622d2736cbb0b70b72a650d2b2ec798408ad17e89a5a2d68d828d0f49444d3f0f54cc44c5da4e24e4fd173dc40c1b4d71131f4a786b9474344b54326e67843d1312b02dc9f35c2dcbb1d61560ee4089302b44549c971271eccb1273551306aa264aa6621e4586d94e0770b70f63ea2622650d1721a41ccf0b796326649d2b14f26627e8ba262aa9184593341cf72741ec594bb0bb06ba262e4a9a6626624c50c7b36c6504f86b84fa1ad48ca6781ecaf24a7b83e85d9962ca67807a3ea5a7b94a19622c5392a08b2ec538f72aa6a91210726e4f84fb3644c6a828e4fd3344ca190d0a34dd651450d74fc11327d476a57313317e36c45cf72bc28ed486b8b529e89a068a8998878872d444c9592322c54c59445c972941f48712a2064e8a98839165588a19629c1ee2dd1515d48c1b63ea1ebb88796a0932d49985a9332dd5316510d53c8b0872ca24d1715c4cc8694f16622e32a6d88199e32d430c71962fc448950baaa8839030b531c5faa63d85d8196a18bf0e46b90d1944589d0f70da21c4906d134194910cb22a26e31c24e4e8ab32c40cd719e8981c90e0394b4a309698e7b8fa0878723288b09a12412912051a06638b51162dc5f8a29960b4196359031147927d01)
(k 9 18 0x2ca21e8990b23643d87079a4e4ccaf302266b98b297325646c4ad3365421eb2843d6542cb1996a382de4cd55099a1687aca48cd6a9e14a29e21ea391b2a645d654dc1ee51ca9aca9f86788ba661335349fa160a3226a6833d132eab2a8e86901081b2a5c42fc8bb421e6b2a8a16b50c13336d4511353c5ac6d8f34fc4fcf735a8b8bb8ad95545d710b29430b54dcf713733c22e9b92b24a46d3309f96e808a18b5b421ee99a46a98898959230d51e6899ee16e35c91a6633d4d08b18d3545ac5ac9d1270a74ac89aca1ae24653a0217e29c29d0f1ae99833d650db0db44c9d45c450db0932aa3d46d8d61b65691b3441752aa9baca92a169684dcb8a2e51c0b74dc9390b36c5faca0cb5c47a89993f5942a6b989f8939b6b293728a8b8235452a64cc53d3732a85a4a0bb9331774fca28538f719eb9ae211a7a95349481a460b34dc95927050d6545c5397e48da10a3863a0685845c9f9a128ecd8539171ea09a9285393340d0b234226818d0ae62e27aaa61134cc12e858639022dd271250f349c3cd3327ea38b786da7e4cc9b94f45d6555515))
(k 9 18 0x9f91745445d3308985d29e8aa5e28e858aa8b6a8e19e9f8aa9332c492a5a2da4540ee54d2d44ca785389fa2e33d250a38a3a2e92a86b2836c50c999472ec1b68a99633d2557429e8f89f95b2ba19e13e9f88f89f4cc47d6f53d9128e22e27e8faaa0ee28c284bb0db33d2511f3d53515525aa689789fa4627ea382755322699845d2b17d16e7991b1472be54d1f0e71551b6818f325647c206b390f142b6a5ea28978a7897a5646d455940a540c6d89fa262b52f0b6ad68f897a362865550b0aaa662e6a1a4611f40c32c6da1e2da8d90b15523ea2a8e968c884fd235555d0575135cc2ac9fab64ac35d4f0455544ac48c81a9e1d640d55033d4f27c978a79551264c8978cf45d1331c5f445c678a325a1469591f24625e8998ea1840cd70f326658d1f0cf0c745c9690f50c10f5748bb2295a8a9aa0213528445c43c51c5951f14723ea2955226434f3024c528db50caaaca2caa382564c8b15ac5acdb5145544dd534cd0b11b17532aa1850d552eaa394f48d2d2ba29e4ad5d2865546b94526e19e818b583ea562a6999b618e4aca2996879072aa5ccb59434b44b54f28e28e55533056a5ab283dac628e50caaaba898518cf18b54c868daa862ba0f7575432e6aaa462a628617ea3865aaa206a7a5a07597ea7a8a10f51cc394f58c17e5b85899699a3e0d758cb985549d4cc10e264c75746446ba8a14a1948945d354044cc9a95549581))))
(br 76
(br 136
(k 9 16 0x97886acea395b28653c2958521e4dd0b12626e4e863a260d74cc4cc6b9016054f21a44d8159c6d92f5b5032a636c858a7a56c889bb0a43543089880a9e4ad9121a9f897811630c17e2c94612b02b385fa1aa3aca14729eb2819449d4f595010750b90ea9fa2628e528a39534dc5aaea0a193f25a4dd0b13a1055b53323e43565036d0f1ae39d330b914a0d65aa161ce18e85882a3e1028793a21e09d49c9693e35ccf64409d12713a85a5647d916354d22a2c654c4dd4f22a0fa1648a86155340565089b0a36d4329a57436a80880b3a29e14253863a02b28cf053a0224c67a1ab881e5010a391f31d9d11b1d636c5f8cf43433a80b020c753c44cb297551da91d414f0ca2b661ae222669a0218151ca7b524e854d5d17133c53d1f10f089ae28f8a794d33c1b6a79531e6ba93a2261ea44d4f0d74344cd2b11f11f4ac798cf21e35c2368f90ea188f8d754d6512709f9335cc4fd5d44c57d1f0c317e274818d319ead89792b19e2b54316f13aa7a02c8a6a22a2562368a96625689895a3e2364dcdb26a11330467a064341869a867a1a4e89a8529054cc30c5f94e14a30d0b22a16d45429e85a6e1034dca709344c1e295a3e23e4d429caea56c285f5352ca8698221a0d32b58533c590539a612647c2150d30c16e47cd31d442c3a96a508a78d7042a1a12b42c8b2fc4ac2145191529c8f81ad2b165434bf13a21a67ace1ae21a8f88699e8984acb32069797220616e8984d4b515e6b92f0d736c4dc8f92f2cc40c8d89796a434cf1430e74ac4552f17d4cc33c8f92f4d4c308a93e2cc2cc971b611eae90d13f214bf40551)
(br 160
(br 128
(k 9 20 0x1554544544288d85fa1614686a56b284541ee9590ab2b3a2862aa4558f24c2ca26e57a364d422a5788548c20eb1a5616324d135cc4345752b39c15a6789790a2cd0305590d5949a96f28a10a5aa5a0d525418e498a194639c166519ea1a2bea2a4d47a8ba9aa0d1225650ab49caf0d51ea4b8da0da2284a94a0d721ab285583b8cf24e434af1b465052a5a3d45d07b8db3446b8eb1a615e4b4b295d1ae638bf03908a4f82fc5d28c2bc6394a0451aa868a897e035a5ab8841aca575672ac85059835a6a26a3b8ea0e6554950af08d9ae1acaa90a18e2e82e92a2285944526a214652d419028caf10473865073a069688690a0ca0d71dc41a6a0ca28a20c851146888905a0c8968f52ea454938da4e830c2fc594af0b45a8ca15e4281e82386a87a0e89a8d11947503d1f43541f42bcf5344568720a32fc558e71ae166698c30752c45a8ba08311e5a89f1b628c15c24e519aa22e5a97e0ee10a5f95e11e2d4b3164910b703589633cb51752de226b283a8a1aca9393521a968be97510d4ac0f359442ac68b92d10749c3161b686aca5d51b2bc31c31d231662b68b8b70b117e868554b5174e706b0cf0c318e9789619e2d4558b348c898678d31862266381ecb32bc2b45990e9a8554b517415e639b61a234c6788d16a16a2e962818818db1a65bc53cad96f5f49f93317d4549684ea8a09796e8990b22a09d36c6d15348d751350b734c49c469032bc5aaaa1ee36d5d3d449)
(br 104
(k 8 12 0x5792320e15524d1724e99889a8e898d520a4dc838899ea25a8d9ee0db594ba99d0b13d431d5542c13e7a99e0af36c8987a8a195e13e2bcc712311e5b82bd5131a599ee0bf54436d651663d50b494274588af13340c27c28d471452743a8af33c2fc4992d42d0d05b87b9260cf274f520c18eaaa060bf3ac938d32bc1461b65b8ab59441c50ceb0ea2741d53711b1d641d0d2bc0ce5888998e162678a340c59481906a38858f7057a8e758579b61b62dcf527d15)
(br 68
(k 7 13 0x13e12a588db22a43445c41c8d883a4a578b10589462bd0d33c51cd50788da21a4b836c6d12a4548695e15e554850d50da5197e26a0578b27ba4a4346788a90d354aa98e26a146116679ae3542bcd30869816a4aa98e4e84555508d84a4d4af0da43439c8a84dd1506541c8295e20a858aea1ace8165750bab3a9a94d19d1aeae82bd155541950d40c36d172064d485a56216ce81dc93a6e8a89aaaa4942bd0d594494999153d4c1)
(k 9 16 0x44c938be93a26aaa8cf15522a26a4e98e22a17e9a863aba35c67a6e0fa42c18eb89ae5548aa4a28e146618839562cc5787396e2260b344d332166b86784e8ea454ae98e10a2bcbf43421a21a838498e746c1ea58a2e25e8982c4c31ae2fd274cc24aa98b7a5a12e4344a92621aae873a4e10d1950303aa4a7aa161820f527cbf26a1f42bc4d4c12263d43d4d32cc2147a9b615e24cd706d0f50e49509d2ca46c44d5d31cf709a92524440c44c752b41b56312541c27c83a1a20e26a898a8a4a434d733c124162578e71ea3a83a92621a41c8188399e15b33d1324e4e849821a6b8ee36c5699e17e33c6d96231d6504e84b8ea8695d0ba2550b035c754d43d55d11a18e5748509d1f44a9ee11657410a229b62cc1466b89f97e19e73a1a16a434955444164442c33ca3a5a216998ba9355c44b44dd753dc4355d0b55544342bc434cf4958d12b22646c4ad0b19e434930771464ac8d90d093828d0d294bf1860d330c7895a24a2263a8932d50b26a4948984796e4dc9f08f22c304db08d9464989289331c31c2166396a23c6a889a6e3a9ee20e23644c9b90b45c46c8b041a4a6389aa0624a6d85b8af434cf5941ce9593320621691885a3616542d131252164148986d8bf46cf701ae929b68d90712520e9a90333c16e5286792686aa220e4342cc1d50317e10b2cc4f9ce1464983d86b23636c1d4932bcc10bf10739c17e3a95e0ea818839260d63dcf52d427c36cf528e434cf45459))))
(br 168
(br 154
(k 9 16 0xf72aa56c979370619234ac3dc6ba2630e9b94f14f4356f11b3c444c27c27c8aa1e12a539a61b61a68089f0d329d071e60db4048391b35c1669b8d50a32dcf72842464b54f1730cf30c9684fd0d59436d5344c8d848d0723619e9fab615f41c35cf70bf1b635c53cf743d2b24c1b64dc6b895a0ec08f31253dc41c4ac9ba3649441c7594f4356f092a6e2369794f11b43c8392e05941c2c50f2362362468394f33cf113710d16b302404b99b6c58a110d56ca789592f11b29e7b9668a95e07720e698554b93ac35d530bf3cc698ab236899071133cc2544f9d633a979054540ee2d5152fe25e1822bd152cc5ad533dc4588986b92f3cc4bccf0d72cc304eb1052e64ac44cb312a6983224aa0e1a68298639844cd716e0f32ac9f09f30c1dcd30bf21a13e4bcb9102758929330f334c61aa60eb30c6b8d322c3cc35c57cf744c3dca99a624a5cceb2cc43c6991b33c970bb8b141c644eb1911667984fa5e78a3e0ee21e41c29c598b22aa3ac6d912608608db35c322609aa25e47c27cd71462c4798eb2e447c47cad11341c47c2745187709d25d135cc23e6b90715ead858d2f14621e898af9ae95986030c9d4351316635c44d0709104e92e8992f47c44d5b33d03)
(k 9 18 0x13f43421a16541441547246654b8a7ea2a3e10548c8d848d0d5353708d8b2a1a20a13ea98eb1e68f903202a29134cc1a28fa5e0619cea68a2a469586892312f3cc7389f9d62ca868798e70e747c8292f12f0eb51c6552341c28e6892b21a8794e2e239c978a9913594cf09b90519e3cc414db5941b6828f32bc2bc2bd050d12854723e25e7385dcaf0d147c73a467b8608678488d347cd10d32cc4dd2b08b1371564f84f9720d347c97966434a1060a56738214a11651ee3990f19e1424b9b685a4a16e14634cb314f0ab2d4db1251a6688958db2bc46c2467b9a227c4ac97a26156256244f714e3cca31866882e4d134c2049f42c42c4dc44c9ba5e42d1b36c851472361713cc5c523216b7a1a2022469587b8caa1e22613a879e6688db10f4343dc6b95f19e13e3450f23e858858db3420b942d654dc42c6b895a1ea68494db4bc730d70eb1e635d0d10b54c42cdb29a48c4952f3c41626882750d15e4048999e14743425eb38ad1628f95b0a31629591330c2c4918a32264bcd697281a5a1ee2568f840d6722636c4ac79a7ea386d828c6da1a39c68a8e92867a6e0d318636c5fa5621e39c9b8db4942146d91b11b4349f81a6838c14dc5186dabe142878b39ce95aca40d0b0b595347d051131015c45f4579a21a647c7988f9d639d2b17d0e72bd0d073a1a1ee95b423068185f58120606895ebeae65c4db11f14351d0510f034d0f1d633cd147c1a2a191f0f74dc9f95e24a738c28cf40c4aca1857b026db2a918044b1e9595327e32a59cdb5b4af0eb0d11d68f8db0f71d61a63546194236cd5a56b885b4caa562da2cd3f39c2cc5c55540c48caab3a21e2da4ac75895aaa17210e7590b0d32ac34cc31ee33cd119d30e6a50351c30c698cf1ce674aa90320429e6991b2261427596e13725626ec595e50caf81dc4695e5c4c3aaa0af3448536d654bd15))
(br 128
(k 9 16 0x4ac8513a0215331142752f5542145d4544346503993a2bc194c70830ca5a85a8818b531c5d0b718e2062466891314746c7703b98e868a296733c850b510a2aab78428d316a81aa6968b28428d305d25c2152d514918da1ea2143aaba17e12e6786b8ee2d433c47c25d4521a274638ee368509465541b45a8ba1061dc868818899b647c1dceb051a8e9598e18e5f8869ae33c754d40a74bcc713a25c9989982753321a5155508533a2aab2a5e4ad1510d18e13a25657cc75145153f0afa869184ac5fb2618ea2aa62aa0b28ca6883912f1ee2fc45215471135bd2d133256ae81a630caa8ee50c40d2b6ac28a6183b9a61b644cc75cc14295831d731dcaab2a32a4346a97e2e64fc57d452aa206a7afe11351c44d5529e4b435453cc740ca317322653cad94333d351e42742fa9191750c0b2be8d11475953709d06da06698f713746c45d1f09d54c51d3309d3cd451331670c3266654115a154d232ca4dca784ea8a40c1a247c8520610a5552311b20687a8e0f55c428ca985f8a31b6a3aca10310aa3aaa0ba2142146d0b22fd4542d2d04f88919417e34c892aa31c6a8448ca0ca3a87a0ae224588c31742283b80c3554db31c9b87a1064e8ab34c4b9131b65098e1a69680b54712b53caf1d61144e8da1ae47c254618d71cc4485a88915c30cc71745d45fcc2a8e51416ec2a6e1aea78568b550c6506435c15cd319e0c31cc1cc898f72d45faa626e32869a8a16630c33c7b96a116579aa2c889a9e5548994511f5d4d31aa2262d44b88195622c5799e3cc47ceb0b316a22c578cf3dc22454cb294f44cae95531c2cc2d45ba266b827cd315e1a68785549d31c6b8cf36c494d581)
(k 7 13 0x9a8a38ea1628f90b13f2865541dd7713a3d4cf12b4cd3564454c7a91311726a50aca3223d55d143135077256a394f284aea1a1422569a867a1aa6829cc11352162a68983aa1a33d651656344354d1642664fc97aaa3d4ae86393510d0c74ad471134fca145412f2851522627e8792d13f28eae850a6a22a9983ac7547c574cf1171d63cc142978a3a2e8a875a3e1b6164cf59525)))))
(br 136
(k 9 18 0x286858a197e9588594f0fa2d4d70d733c4349b89591350cbb09f97e4bca113e2fc1f4a312b4bcbb16324c4cc6a51f2d450ccf4d4133605132ea2ce07d59d6d4b49790551c4cc898cf1eaaeaca48444c3285a90a1f443c344738f516a24c87a1621e35c35d132ec20a5d8829266051f13404f9ae899051348792133d4d0414bb534ca897aba98839c8512b185484b50d730c13e959ea17e21a47c81a4211f35d1306ba2617e618b50bf1ce35d2142c9310f23e08b4ac4ad3f0eb26e39c9181dc851aa85a1a5f84356728c28d0312d60c2cc4dd034bc1cc4b96f20610a4ad0b23e9094e07312e5a90b14734c5788b10b43c44c57a066784f833d1340c28c5293543444c4588993e5f82147588d2fc878e74ac4ac7389a88d4dc28e4d4afb0aa791f48427c598b6a0697976a881e4bf0d74bc47c7589f9662da97826e2c93529c61a06a89052ea14f167544b6a5633d5d0c19754dc8294f1514ad6105394625e1034bd0f2ea146b3aba10f574bf31a28e21e97895abe2069b9535b407d40c428eb5b505059d5d28c9f8a7aeabe85f881a0ab0a6218526ea888d31a604be879aea90a2a2561336454d0d1127534a3b1a1056445358d28e90823e7aa42a893515b1650cf4d54f01ad1326e47c86a6a5b5470a7a6a9089a95b25647c4ad052ce0d147c47d4f2b620a95a420d244d0d53422a1869a89a8724f89a96640c5b45b4f54842269aa1aa8b5229a9889f847d1325e206a89614d482889a5a5b498819e28aca689212b49d)
(br 144
(br 168
(k 8 15 0x8990726624657883a062aa7385b9ea23e125614b69ce4b440d55079aaa6155f2950361c5b52d22a49447c5d8a75545b8aaa8e9785b4e70cf40c968b6a6225eaaa46ca839c9fa5641c14761ce709785a9ceaaabe256be82eca51aa9685da4628647d036550b047d9517d2d56d17d2464bc1ee918e712326e798ca94ab690a494ce92d6b4286b593317d16f20642d5530a4954717d1735b5530b6aa69b892933092b1a5f440d5551c24ac697d54ce70e715540d2304c4b68f55558d1371035547ab2a454635254bda10246c2a5a2567391f20e5a83459130a6aa9a12e19e1266b8aa89325c3ccf544c758c29ce1ae838be8a7b0a5543d4c2b2a08d9ae8f9071f50307988f9d633d130bb15a8dade20e1f48f8b50899ae41c63cafa3e23eb5ae60b140caf45535)
(k 9 18 0x2fa2753312f454b78978e750c918b98e723eaf84288b8a1a1652a5a0f315aa98655310b15f55f4fc26650d3117d4fd5b29e14a1ae4aca393a4c463c5a95e1854b44d044d2d275810a52c43225d8c693a5d4b68891628f8414c312b07d27d3311f2565a9cea686a5810989620da1951504986389747d150d32c47d16a19d2bea388194f58c35d5b15a4c49d24aba851da90b52b492afa9a8829171471052048b94e18620639c8108b0f72048d11725e5347d2ec4cca68739175f44148b24c0739269991f09f23455045c93976468499d635d051252b42b4f508b1232dc3d90a448458829122d43c8698639124685358d08923ed092516a40a160fa1e4154468f53cc1549f1062ec176828f522434c44ca30aa25c3d0791a4234ad2c40871ed1f1d629e2251f1f44fa3e31c458d25d88b91f063a3e9a89993520673821d3522e79ad60f344d6f1171174d497ab615e22e4d5335f41ae4151f0d73cc2ecc7082a3e73822d1f2b68b92622e1a6898979d639cb705f1e62bc3cd5b106918468b510a2d64cc8ba0a7b831d0314f22e0d75351f24cbe87b90348c73a1611f2146552d0d124e578d308539c45c8990b06947c7392e25644c8fb0208b34c619e210a16f30c8b89331c4b42291618617c7d0f71ce4f8229a20d25a9760876549a89a92618121d050478d22bd7d0618d222c1a4771061f43c93e181684ca91a81a8e4e840c8d15f0a3986c98c98a9a3e998a388191f17d6b22e2d45ac8f8a9ae6928c0895a3e5b83dc8d3d5a110b13a1ae9991728e0f26883d87907b8d24280d5031ea0b4812d422e928c32357d45555))
(br 152
(k 8 15 0xad47d350aaa0611f1f53529a5b52f1350f251842c933dc47cb588f9868286d21a040a56102a692f20654d0525e698699ae39ca3a16aa96113415ea688593a2fa819a2434aeb1a10f21a518cf23e8f94eae94f14f33c618d115525e25e9ab068187394d0af1ce47d2f59c25640d2f1ce8589a84590b4ac39d0d1a25f8a38598d12aa8f8850bb23e508ae8c325e81885a5a8982d499a5653c928d112b0814b473b2a32a2aa5352359cae88fa7e7baa21551f41aa3e87a2aa4e8ad0451aa4d46d14a13a1243691a12e5541a6aaa6a0af3450514a40c792c4256868a3a5e0f22fd3520a07594e4cc43cd141451c2047b94718e50a5e21e14e0fa4989d3cc24cd711333c7585395e9aae60fa25e59895882966b68a9b1a09f4d57512f28a6381ee95b42aa8d147c41421e82a1615d15c57a5e1512aa5d52f0ba9a24cd0551c19e31c20d0f1f44bcb513a5853540d15)
(br 168
(k 9 18 0x10f34c5f8eb48c2fc698c31ce35d0b05a9762169596625614d3dc42a1651c534d51236b4176a69531aa6b52f0c8a3e2d689aca68819eb3a161462c489b2a19e089aca5d9023452f050d0b595ad24681897844cf317639ca984f84fa8e2950b0c348c6b45d902958979650468c32150b226b285da5a2bd4719525e5b88108d48c4dc5ad0b1654bdad3444bc256859136b4b34944bc9b87b90b28e15e1e67aa5e5f491a7e1ee3cc4fd0b0f327c23eb284f95e1667aa5e95821430e42a56b28aa9261555941027a91f2cab582044f8bdb525556551c47c47d6b6b45ba5e20ebe83dcbe95e47d2334428c594b583ad652aaa3848ca71a2d686182156d0fa688b683d205954bc41c9591f0d14dc9196228e89a068a85d8930b18b2a6e7997e60c40d6712b2664b4b12fa2ce44d4d04597e534534a31155f5230cf1622cad68aab421ce518176468459121e451c4b126b29230a72944b5ad2fc48d7d42d0d08b20e07d1073ad2b6443cc9f1832cc058a5687895a0e458588da2b45284591216b0f343d1f25641c7387392d3ac9f2fc1163e89d14f2b64dc7b15a0fa448c188a9ae51a0633a0b33d55d16f12b53c838206b5a9e2d6bb8b5aca5bd1f12b56d9111f4942d68faaa9784dc27cf31265f85d9862dc2dc4b88b34c8382ed0d33c30c2ac24ca327e4f88109f22c509ae25a25a6b8bf94f47c7a96615335c13a3e93e21c598ab25e1ae6986b84f8fa6782746510213a568598439462747d30d0344d35)
(k 8 16 0x4cc9f8a388ba6620e5386b99e9a86b895a868589990b0998fa40d355542a69389b9175cd2751c42d2d0d14cc3dd3f14733c33d3549410a6884290282868a9a0853dc45c4f8ad414798d126aa281e6a995528a226a3892a16b2842b2a1a257505085a5aa6844d3325a14e8183e88ba8643c43cd726e494bb11324a1f4cf4d489024e68842912a3a4a24aa7868a8625643c6ba9ac687b895827d3304f95a67a269a850d2b1ae8586782ed1751d052462d6027cd74ccb2a264153555419e4cd132164154d08baca4d5452744fca985f91a32a859550d110b09d34481aaa28e155494f70b7a8eb3a2eb2851ca9b2a555231030bf15e27c6891351c9f8b28a722e9ba0a0f31eeb28b38bf1aa859232aa6542568184faca555055142acb58cda9e5944fd5b0d710f17e6181f573595474d515)))))))
(br 92
(br 144
(br 168
(k 8 14 0x10719e4fc2169989196f4f49fad618625627ac591b42d5f0b529616a9f8959ce4cc4fc838599ce91895a5aa6889885aaa5bccea2640c23e79a6e24a738738c33d59551c26623eba88d9ea28e5ac91a2a1ea47d5513713e838aa963495954bc17547d1b17530a8990d4ec4ac23e29a73a5679858ce720627d3714727a0e7575371554cc39cb548c55c8f96f08fa7aaf88fa5651d0b09595b58c8396d15d4dc9285f9ea978ae8b793711a8a97513d0d71ce21a53b0a52835d1323e0fa9b96a14a7aa76d0847d1326e22a2268f9ae4bc44ceb11f09b93e6b8cf40c0eb62d4712f35d070d739c2c4618b719e41c30cd725e10235ce746d35097835c408c31542745788b2142de4096acaaaa0fa9a9150cf1ce4d419e8189322a1f429d0b61c16f35c13ce7204428858fa5ab0a28e5bc4fc5bd1f1334dcf320613e6784085aade1b43e90335c53c97aaa18629d155d40d760ca508514a9d897b2a14ab594d5b511)
(br 192
(k 8 16 0x57c4f8b5b0a56c3d452852a2e45411ea3a469b867a96614588cf22a9b84fa562aeb69730cf56d3b0cf2ae52c49439d3751d7d0b11334ac4282354729e8aa0a057afa57c8b84ea229b8e2859cb79257142148d4ac2ae9595b073a566bafa13e13e4e84e9ce1a2588d34dd475541854ed4b12514a9b86ba2e11e918275ad1028887393751caa82c6a395d11355c8f859a765ada12353d0a54b41eea7852d3d47c47c9e9ce11315553c8fa7aa38a7861a7a51c5751335c2d50717527a23e5290515b1aeaaa6610b47d2d0c709f3dc838e71551ee5b91f15e08f96e4e85b962828224c71ce1ce6b88f9862bc8516a95a9a06ba4aa394d10724628e81a9e5541332749f29e8987384f9769b8929372ce678a78d3858d554dc9d8aaa9e3d88da8e2ae53c3cd552b42be6b955162a6a3e20e44c8f84ec75aeaa7a2a26e0e735d750cf29eb58b5a3e5541e635ca7b362367385f986b186191720e35d674f535)
(k 9 25 0x9291f2b69d91314758c2d42662251f27620a95ada2d68989986110a86a9a0b35ac58c3cd1f1632b461d5b0f32cc216af857d9b2b67893735d750afaeac688393715f45c55c2b54b47c4cc8b93b35d6d4f44341022dcb58ad47d2f08f90b4cc91873abe4bd2b24a3d44cd1311f1ce0bf56c49d2b23eb58a6aea9e856873a0a20ab589196b29658d170e744460c6556b2ea97a6e0f52aeb58444eb5bc61435c4acaf1eabe8bf18b5bcad91f49c1eab78b7b0a60c57d7d23e898ad98524a4cd751331033d42fd1323e11a256738be9861e658a4e24e97ae6a388988fac622658d7d2b69aaaa0f34dc4d45cc9329a998f51171ea9e823c799ea1ea498ab962a387a89b9ee978be8b315f24a6b87589f19e34c5991b0b13cc8ba6e1ae9581865d9ae34c2c4469ee13713e6b99e8987993722686a7622a2da9d8468b113e9b88a9071622ed2f0b695f23d3d2b625e0d745c9f4cc2cc6b8afa261ae8390d1075b4cf40c12b51c6b8c129c57d3d16227a51cbb05da6e41ccf0b10ab33c4ac9b93d2ed1b0a3aaa4f4959ee73aba26a2b62b67989f1764bc6b879274308895344148547c5d5071ea1334152b21a45435c8393515b4ac86b0a049d331769591311142d4d13552c20ea6ab6be89992f1154ec2be9988aa769589a88a8f74ed1309d99e20a978a6a0ead8a5827cb34acf5056a6a4141eea690aa7aba14b1ea9782154d1ea1128f94f4cc5742151f29e5f486a7609d39c61a7eb688f846d4d1115d45d535274c6a5a32a22252d2b08fa5ea697d0a69054ac8f94f10b44c7aa6621645c91a5a10a2be4142b50b2742752f2464553f0891132747a82751356d3555414f48c9d8458b54445d5351551551ecb68ae9ae8bb360b348c2d53b11f1ae2d6aaa2216aa68aa856aea9a98629a29a2041548891a29a5aaaa22252a1611b6bcaa8aa91b47c1551256b3065d49a8558b5186a6b162363169a9ae32a45c9d8d75bce74f591)))
(br 136
(k 9 15 0x16ac286d4f4b08c2840853d3d614216b09a29690d59461515045505226b084bd754f412f4ac8fb2253c47d1312f2ed6509d14f13ab0813aa7b228a835c799325853d3c53501f51527a2049791f13ac88c893d4d468aaa09d05db0a434c16445d49ea6a3454d14d16b1334cc67a5a47c4b53753c22e9689a99ea592b094ba8bb4dca5a6a3d452d1323ea381f53555434486a9ab284b444c9984399e47d351246b42565391f2264cd351a410e23e35829a6a249a24e82ca9a8aa9052cea3a5647c1468189a9ae9ba2a11719e4546d08108161cc716540c45c5550310b26e26e8daca1322ca5fa56535851370f32668f8aa95745c23eb2a9e1325f88199e23e45c5f98611f46c5551739d354f58108a84f83594f44c42d6727ac2a560b506b96a226a7b0a4bd2b2cc2461ae9bb0a22a2cec2a562ea408d6a268189592f09d186898599a617e4dc1264f93d35c35cb33cc878cf12b39c44c9795514e53c35c7392f4f435d3740d35053dad0e71132666b94f19e21622c22d132fd65214ba83ac818d719e3e8a314219e4e8994d42266b8cf0a72fca543551)
(br 168
(k 9 16 0x8f8534f32469e96524a32a51c4bc2059530a9e8ca93b57418b13ec2a8e4bd65185534216a3835d0b5946154d4b44ec51c9db0a1666544ed65575154ac4544f52313b067a2a97833d1548d5d13d16529e8db0a11f25eb2a5a8189287a84c96524a85a8e12b49440c92913594b5a5e4ec4bd4d0b50b523e5559548c4dca692f276d6827d3f1234dc2569182bc4dcf559c3e98b23ea38b74bc4ac2565b8bf97b316a3a5eb28b29376b49da2a68844d1f089a769593724a24a8595f10b28e39c52c51c35d1f09d44c5b84fa6e26e95a7626e85a2a1ae15635d332941472fc6790a2ae4fd1309ba168f8b195e28e73a4ab282966baca11326652c44c6ba3eb290a5d54d0e705894b4940da58a2a11e8991a256454a6b5a2952343423e2fc57a0e3cc6b91321e1e616e698cf30c87858a0e28e5f8918839866786191f3cd870838bb34c51cbf03697e798cf2ac30c275070bf3cc4b54b04cc9d132b28c344cd7434274274c30bb494e725e30244c4348f913276b290f1134bc43ccf097a8e44c5d88384e9ea47d0f30c17e5d88f91351c9584ad1529c51c3e91f41ceb05a92f47c898978c343c5b9e668830c44cf347c53c8fa1e23e23e798799561153cd2f09344cbf1132766788986189597e44ceb41c73844c6192e226458af107226519ae4f824c5ba262ec578899a6061a7a4bcd709915675a3e18613a47c4f92f35c35c931767984999e1467396614714e23e95a0e10e878978b11265acaf03e93d25e8f81f58b53c6445d54f4342751308b13229cb333c738c185951519ea5833c9944c9e8e735c44c44c5d93e13e5187b07d2c42cd2f1ce9984b84f8b110f29ca30971e40fa5383ea0e14e6b8ad34c1ac328aa95a1ae508978fa15a8f97623e15a6784392d08719c4987d11f1ac519ae27e7388d9134bc5848f8b088b44d0f11f07944c44d6112b4349f274c340d35)
(k 9 17 0x2dd170aa9ee3cc3dc8b98e22628e7b91b22e6b8cf1171e633d3f2a440842d550f745c9f9a215e4eca593718b4fc1f52b0a95548908b93b2aa2157d20aae881882aba15d654c30a3b2a0c757495860b2a4086055d15d40d052344950b29a27eb28468d6a4a25622e79aca3686788192329a46846a7608ba369d88d8f74cc9f88da560bb45c81a4e4944fd135942063292b05f95a8b9550bb3d465495a4a859529e835d472464fc1527a8af13f3dd1717d57451cbe88193f28e9593327e4949b8bf45c35cb589342c5f5232a42743e92316542cd11031a282aaa19e22e195234c351c23423432a16216919524153d4544ac45c8188b8a516e8995210345cd108b9024944cca542c42cb38d153491a5a0999ae89899a8e12b1a4eb1153cc4cccf0d706ba664e8518c71d63cd151132064cc79976137454838f620e40c8b95f4f59b0af2b6d6824e839464f44cd1b24a1554f4678c088735d171671ae23653c8a9e62367597e15527c40ccf17e22a33cd727e89aca11312b1ae0d27890e14625a438da4e89e94220a13a788fa1572742753322a4f5811021331034549d04ea7e9e88a97e27e13e838bf21e498b38b333c7930d35))))
(br 144
(br 160
(k 9 18 0x2b640c9d92d10d0ca214828a51252acbb052a1a49822d2515e678928ab3dc21c468933c40c723caa8b529e858bf15e0c720c6b85b97e2ac2aa2c91e1ae9b9ee26a5683c4950ca2b435c29446b02928328692d4cf02e88d604c6b5e2d6c58b89ae9294d0b565422d550458d29a89688d294bb4f40695f40da1c86965495057b2a228d11130c70cf1172bd3d5c45cd071075f420e998f727a33d814d44681a236cbb0db32d5516e33c8519510a5282ed2b2e219ec098d12b535052746742e8858bb04298e23cf7032c4d2149d27a0b446aaa2fa17e27467b029a841cb39376043e97d13711612b5b52d6548694a0d7604ce8ca17d2eca389f17d3cc33c2ecaf25a2fa85b160bb62c7d08567442d0d1811ee0ba4288d216aaa4a1372365b59d16d59ca689baaa8291203dc5f48d2ec4f851d0d0fa79a4a07a8282349a84a3088293a15e4a8521a20fa268610e4248248da1a407b8ba2358105d196be88694a9290512a4496224631c55c818af2342dc9d06b43482858c3dc79ae6928b596316351d3713b10d58d670b195e09b95e92a764fd5b08186595e33c1aca393eb18ab95549d075f4434788adafa11720ebe94f2264f45f56f17d4356304ed255f4f76344dc9d84f4f70f71969bac61ee8984a9820e75bc254c14355d05f55b4942bc48d6f18b45d3d13f24a3dd7316f32a3c4be99d59c44d550f124640cce8c70c744d4f5c515)
(br 184
(k 9 17 0x13529a2562769a89a94e45c9d2ba2daaa8aa90526a2aa42d2b53c3c427453cc70935745ba564d51515514d26a5549d08519e8591544c4bc3c5554941ec2550b10b25a256738d746c42c6b87b31c1142952d10b16e348ad0f64e842c693c429c928418bb2745588f9253c45691a9e84d45bd551168f88d12a26a898aa9ea04fa56aa8952264b4568c747cad88faaa33c9794f4d447c4d52f1ce196469ea4e831c21c9d4ac5584ad0b25ece846a3e0bb234f526a8a8ae92f216928468f507d5545a89d1551844a8aa85a89a3c8978ba256a683c49f17e9a9621ae4ac6789590e25635cab048c8f2aa35c8113a2550b1551ec1149a95a2c431c928f50bb4ac8d4f42909508598e3d81945398e468e7046a2e3c56f053d5d15e7888588d4f44ac8588d05191a1ed3d25e1eeae98e23e9aa2a1ee1ae47c959ce2461950b1e28d8b223e2fc7b89295e4bc9f8cf0690fa4f8162999154ac6b8cf5f410b27e6bafa3dc8f92f29e4e84957d2ba53c8f0e712b3dc4ec7b8a392339c8f92d42c495130b54f4184810d70fa29c9d5bc1d64e84e87b90b45491842d4725e47ca7a0653842c8f903454b508d16a9e8bea4a6387390b0b190b2d4ada7a29a4fd330f70e755d5d0e72ae33c4ccf727e4acb10ba96248d4f0caa6653c9d11f4bc53d2546d31)
(br 192
(k 8 14 0x1374ec5351f0a6a767b889a8e5f426e5289bafa8b857d1713748c9d8528b5534b127a27a5f42ec79a9a2ba23ea693ed683e869256275051632aa24a13a14ea3a0e44c40d3713333c162a79470c75349b8d5aaa8f8aa879a6e7b93e4f5351351ee1e629a5d95513715e3ba3e22e7b93e1dcbf8a30ca9aa8e2ba45c8d224112d099e25a35c68a3e1aea792b534344a6a8e0ee09f1dc4908a18434aaa0d14ec8d27448c838cf0f74ec4ed1f28e26a8b8d74f44cca3891aaa2aa82883a9a23e2baa38f74ac2fc554bb4d49e833d7d1ea0ba52895224b166c5549994727616233c6ba9a4b433c58a6a20a29a9a95512a12a6b93a1642ec1945910305946d350596b53d09994f14d1f48b95d29435c9512b5f428ebe94d554574be9553d417e9e95529e14e45d371372368fa6a449ce08694a2d4beaba4945f43dd335545552d15d6b447c58cafa5653c47c5aaea08f31c8da7a16aaaa9a0a69551f4b14150b)
(br 208
(k 9 16 0x2b617e2de5da362564c50b095a163c82ed3121a4ac58d3720e8a84dd1530417e4bc35d3b4ac2949a844a0a2768aa6e1ea8389d85da6e455313dc26244c83a9a0c3a8e3dd554ac3d53d1852fa5d49ea76236236a3858ab61ea9e88d95742c42cf1095a8e2150d5748b0b10e71e6ae89aaaa1ce33c58a4623e85823c6b8cf5753b16d4b447cbe858a7651c39d5515d4544550b4c431c4c44d9732b65d8d753410b35d4d2da5acae95508f17e418ad4f4b509a89e89195b4c44f55f61d751ce57c51d2f14747c5d50b27a4dd8724623e58d3555420c41451d0b10b4f49b857a4631e97aaa4ed6b09e92f5ad6d048d151e69b863a5626e8390b1372769889ba7a216788a593b28e86aba5384f55729651cbe856d7d1471e635d750b55b441c95a0aa693515f26e14733c6ba3619e7b89e96b2ae256a397e1823dc4153721a1e49f25eae825a5d54715e9b839c79a6e2c46b90b57c40836cb11ae2be7390b2748f886a5e17e274f103c59f0f557d7d08a1f44bc8fade20a9b8b521a4faaa998ab89e95f2b6b689e878a3ea381eab699d4dc1476753762cb989d85897e33c97ab6ae8adafa07aa66ca8caa5e3161eaca91f2269a8b597525e266ca86ba2a11258a6e05f91211265a6e3c44dd351dc18e7a89aafa23c2bcf149c5ad3d55517)
(k 8 18 0xb5b2ac684ccbb13e8293516a0cf134b127aa691533a22a2062faa6a1613a2c50525e0f32162164eaface881a6a4f42264e8b7a162264093d12f09d42cc71e222640d376555513b21625ec68caa9a1ee9a89a8f718229e9d897b2a8a833d352be4ed3d57404ea0639c79a3e35c28e3cc9d29c6784e94f3dd350d71031ce9a8574ab9630a740c89a6a4f8ae9e68a84147986ba1648d7d55413e459331e61b64b4d11622d46ba9a14f1a2a69ad32ac68a68e70bf4d442cd74f57504955718d42c979171635f5152366b54b20a1ea4553513553d5d13a26aba855d954b442c8b923085a7ebe82753309d47cada6a10a82aaa08da6a48ce715d23485a7a13a1032745a844a0ebe84bcd131c4d4be8be8c72145a89a10b62c56d4f16a9685ad1f0798e7274838f613a9790b27a8d84ec979332150d53591)))))
(br 152
(br 88
(k 8 16 0x2260eb1f49f10b36c1f5010d120c344ae9760bb42c6da1e0610db1f45f4aa9a28a885a562e22aa22d7d26a5350f14d44c2dd1f27410333c4fce732c3dc7996612f39c4f8af4ac0ee67a261155c4ae97e19e24a7b8899b639d6f10522a2069a94d0d126a51c1f53f5d51f2ac39c25439c85849a82ca89990b2955d0f349433c24ebaa8e45535079aeaa6a1a1ce3d442c9d8ca9e621a7389a99529a878f557440c494f32aa48ca39010eb24628c4a89f4d57510d24e2aa8a82950b0f348c3d5155743d49da1ebea6e0b739d9509fa2abe8a533a4954112b0d23d452a9a0f35357504a84d8a51f55d4bc2fa16abaa9a505231ad034ababe92529a29a7a879aea9d83593b15d2b6be85faea47d351752564045da7a2ea11ea693505d4544fd2515d33a5285a97526a114928d22564d49f92a10f1ce23c5a89a33c26c9589510f32c695f42fc348658bf12b39c7d3d41a27b86d95e1ee5d8b719633c9d5c51b)
(br 138
(k 9 19 0x10f29621e4689baaa25627e9b93e4f440c7399e2e2a781f4ab0799031463e84e8f24f8a795d25439c6d8b720c27c6883496a4988789f16b52c79827cf353c678a78a72362e25a9ce3da6a1ce19e13a9aa1e2ec58c9f41441426c9ba0a5f4cb42c2fc898a31766b8859ee226414859d61767983c840c32c7d27d0b36c44cb719e09fafa58481a165585f81eeb090542c4157527c53c40cb51a29ab362ea66c58c35c5f9714cc58d0309f94eb5881a9e85885a4a4685590326a5542d48198e4dc869cea386388f9a21eea787b84aa6e46c1e69f93711e36c4fca793e43d7d17d2ea67895b42ae93d0ba9736843dc879371b621663afa21678aaa11a43c4cca78479a211a27c99868a164e85750b1ce639255f455c3454b13f42d1b5c53b13504fa6a6885bc27c9d09f16e214c734453d1b5c41a233d6b0b88fa3d4db26aae84f86d96e2343c53d0b7b424dc78aaa2de40c79ae2538b8a4a978214c70f163413b13e368456743dcc88fa2544286d8932342358d57427c42d470a59969395b0b33dc5fc81ace08d8c249c5aae616a5d87bace6b846d731733dc4d8af1a240d370858c246c81840d3f2d468a9ebe833c7b89321636d5d15d39c81b2a15727e898db15e1ae8d8578db3dc3dc6351333c4cc9387b8fa7986d85d42c33c9f89f8b51266ba06b087383dcd1266b086b8ab42c0b32accf25e39d030f71d61ce858ab92f15e8193b31c40caeafa14742c7595725e21673ade0d736c3dcb70db0d12dd2f06d9569f94f0f729e4fc930452fa35c2ed3533d1b5c541)
(k 9 18 0x12512d42c35cf536c2d47aa5629a216b088591f55503027d4b282bea1a0a71352d5752d62563cc434951ea42c4ad3b0e713b42cb515b0e743d355742568591f2261ee5bd0f14d26a19e2167baba4cd1b5c410b574819562825f50d0cf5d58d0ae90b0ba98e4cc8fa064ada15546114120a20a16a48cab62cb78504cf58424e47c51ccf2ac584f70b531cb792f44c2ea4692f282176899e22c23c43c4559161e21e24a90529c049a564a95d11f2567a89fa0a538a531c14a296a698e3c4b542c13539ca69161ae9d86791f27e8592f17153c2deca971504294859950e717e9a835c67a96a692b16729e5bd23171504b546d3d08d12b42c4f882a3e13d4d44fcf727a8d92d5c4c688da9a1eebe89e8f755486852865aaa8583ea0aa088584bd7111b5d4a508592aaa88fa6a23e42d051355054f0979052e281825665a4e52c9f8db12b13e638b099e2e28f92d42c4ac8193510b414978f343c4bd0d29c414504799963dc46c32d0f36c304294b735c1964f8af14e35cbb14d086b2a46d412ea6786793727e0c15d5271ee43c20a678879ae256538a08ab2ea27d2732d0b4cc5f4ca83dc9f23e2ad3509f55421e9a87b33c33c7b8a0a3625631d0b23e498185552342bc42cc709f3dc234db0f712a42c4699eba9a24e8ca84ccf534a2ce5f47a96f6354d086a829a8b3a7a18e049a1aa090b1ea4ec4347aa9a29a3d57d25431c89a6a0f624c7aa360795f444d352d42ae5f91aae82bd3508f9e67384d4a505a8c229c7b0e724c434cf48c435471470654349f19514f5342d55d42c27c4348f94e97aea0a08cf1168997d23e23e5a9562ba4b4baade0a78b548ce708512b57424cb542c43d2f0a526a4b4a6a3e246a091331c24c3d93b13b2d4918daa824bd1b5c501)))
(br 160
(br 134
(k 9 17 0x20e05da5e6b88d9ce2268baca48c2066789fa262ca2264949199e4d56316312525e588c699e246ae8b60b1574554b29769b8b293a2ca96a8e0b72aa12ac6b2a0cb2546796214a44865089113274850bb18213a3ccb712f2bc3ccbf0bb26e8189b9d615e13735c4e8ca0ca75a2e17e1ae51c52a2667aca1962bc41c6b955604584c0a5a1e6b1a6a998969632c25f45f4b102ec852c653d47065256498cf12d49462c5f8968bf1966b89691b1ae4bcbb295651650a524a5189297e2c5b504992d1ce40ca56544fcae9475542245889d2550b05d17d1b43e855d952fa5288529a57458c27e358b728e9693716315d4fc6452d15e9589fa2e1031ae3084ad5d26e28c9790a8d83e92d4d56504ac81a7e4dc44c5d9034bc44c5f9474b44fc678cd26e28e2dd2f46d6512f234650af2ae2ba7388197d19e9a8b0b1a4aa02126226b085ad5d59c176b99072aeb090358c24c4cc3453f58497a26ca8b19574dc44d2529e6b432a0ba99ac2c689a9172bace891883ad60578b6b996b2c6126b088d175550eb12f11b53c9fad627e898898f32dc2264949ba8eb182266ba6653c8b92626e26e899634d56515529659c1629da6e28c26e58865a9621640c83aceb185999a16259c25c8da963354f5f515)
(br 107
(k 9 21 0x12b5c4b6b2a0c72e62b5130328a544c7992721619e6dac2032a26b0a0611336c52a36b288da9e1372ec6789b9ee56c4cc67a2e26e81832c9d1122b65d88d961112678f744d3504ea663dd070b2a4e46c49d2b29625a55c4b4858a3a2625636d1b594bb0db1652268b88da7e678b281325faca2cc46caf26e9593527e7ba4a0932ec2ec1ccdb4cc598a598e10e31d031334dc4bd2b16a2e2a39561b6438cf0db29451c6594f2ae2bcb7276196ae8e70b8a4a6542756508360d171654d42ec25c3b8730d26783590e81a362ba23695881a6a13a4cd170cf495070c712b09d4bcab0bb21c6d82ac194db2ec5291e25e13a4796e0bb2948908f135274788c724c7b84d48711b1dc3988b8972744d4ab26e6789697e898498990469b69282bac0a365285f92a5542946d96a28e558225810e69b81dd130772cc4b4732060ca2548912663a169e893858d0b494798b893d46c999352060834f444a7624aa7858c5b857a6a4fc8b88746c859031032fa9da6e1064ec36c65ac60cb4fd330db28c4d50341c57455c2dccb4fc9d85d06799621c16c19e998e631c23cbb13a2248536c27d030b74d5131332760c25851324d1510b14740c2ae4fc5baca65417e9faba13b13b53c25e55d714b49baca254ae9b68d82768d89e96349c4fd3731ab280d69b94aca8be92a5751714b2ba1563cd272664bc96a6a2ca2c636cae8b08b2a5a9f95625e49c9698e14a31c17c4fa6a4e85945aa7e294818195652ba33c429b68d840d954dd1311309f6749b845d3527615e998b55f45bd3d15d11355d951350d21142e93d08516a2342e881a2e1f59513324ebeac22bac6845d3522627a9d8b18b193a46d335c449c8989bac62362069bb1624e4d48305d9b620cf708d2bd6545501)
(br 89
(k 9 15 0xcb2169284ec65a4a8b9030b69554dd0519d58c9a867afa5d9e6beac65c45cd3b49433ab1aba08f32c5793b0950911342ed9d2069baaa1e21eebe9370b76744993553d1509a9620ee32c19e6593b4552525a3082ed171d622a7b90511742d8d08a88d2ecaa90515a4e816e1b45fa0a494b109a9ee4cc0be82a164ea5616115a4dc4dd1b33c45c971572fc42cad98e15d55c9b9553dd130bb05d31c22a5793712e2dccb11516a2b4cf0eb0af36c45ccf20615e24c5b89399e2686d8cf2da9b8ab9eeb08638b8ade4dcb695539c49445ca532a2c2b6a5a6040bf2ae8d9ee24c294469762bab8917206574b697f46c40d8b0db5bccf11710346c48c8d93736c8f0829ee45467852976554c712715d33c499e22ca7a05d03598e2d53545c5f50b0b893f2ba9aa2606124d1b11a15d2269a88a1b4ab2355d26e26ace8ae88d654c683096f2ae58c6d95e368cf5f4234298b51031156116118d23cbe8ba13f32c7393b0cb276ae8caa6e3ea2a0fa20639cbe87d2ae175950614d4a51610c72942c289a6a968638931b62fc2fce703133c5793b25501)
(br 179
(k 8 14 0x42c2ece748cc58f12c291a064d44553325a0cb5bd170af49c1b609d4cceb13358d171ee18145cb193f40c42d270f7206b0ac6276196b1aba15eb283dcbb0d12bc5faaa2c22c6bea8e1461eeb193e8aa6e04499639d330b73dc3dc4f5631334b50b1331ce3dd730bf19651832d0b15e9185d863a1681a5632a1ee2fa3dc584bea6e91831d3740c274819968a92d2561ce40c33c6da6e8b847873a562fcb285fa5a32d0b404246ca90509d27a93848d0b0b549d010cf24621c4ea6a13a0c13ad332063c51717d1272766d84ea6651c32c4bca39d69aa2a83865880a0e20e2742749f11e13e23d175842d413ab08534b18d62545847719cab33c2ec559ee1a213e65867b021ee9d865aae40d370bb3c42ca808cf2464bc674b883b90365449d654549a83590b1ee2252d31d13)
(br 71
(k 9 17 0x8aa4a24a53cdb097a3689889a0649c11336d7b4dc455070db16e3cc9d85ba4e10731d2f574226454b1a6e2c63c45cc79a364dcbea4a28e8389b927405171030f11654dd1312f27a4dd1716f2ae51cb9880aba918b78b7a7a8d8ad96529e14a595134b456c9793b1230aeafab1a6e16f404bda9e5cc584b9a0e2765853d1652e65ec81a262024ec46c9ea9e13b46d135c51509ba2e2da45c9f89b865a8eae97146c51d274143dca79130cb2e620c898969e62fa8593745c27a898b0a2ab188b88a9d629e4dcf710b3cc89af60db1e68a8b191326e7ba7e92b5e2b649c918ada5a20eb094f15736c5d8b74bca388198e39c9390716131a6046057145c49d5d4f42365958122e2b628e8a8b2af66059d2fa3cd37081a4e4dc49d2d09327e25eb889baba8d89b897aca49c24cb545c39c6550348c1ce53c9ba4618e9386da5e31a8b93f4550102eceb18e1b69685d9968b83cd2d22ab8858a7e196678b891b18218e96a1692b1625e48c42c7ba4e1765a85bd2725e8289d90312f44c44cb0a4617d5845f55d2ca9ba2a28e0db55c49ccb13b3dc2ec49cf3025224134f72bd1705d8b155d710b10f34553f49555)
(k 9 16 0x2264fcdb0db49c44d1517e18e2bc36d270db4bc9fa361634ac15e6d97e0e69b84fa268b8638bf42c31c578579152fc31c933ac11b44c8baca4dc5799e0db1734d49992683849c8b84fa5e6384dcc72bc41c2ca89a4e67a06057a7a8b9250c744c5f88b99e2ca5cc45445d255845ad0315f19e89a4e1352ba89a7e26a46c9988aa7e49456cc0a2e26a81a0e18e40c274678af45c9a97d27e9b99619651c8590331c0be809172dd2b22a196ad89684ea6a455610db1473cc48c8ba164552512511b2066599e11563492a0e31a2ca9597e0db5742aec0a4a9b89b842a361054dc80858c4e99653d1527c3dc8b84f8f731c8d8638f760445d7149410b206958959362ca8098e2c4688cd0758ee5ba5e163574c696d2c22da97a0e13712542d6509291b5945950b20a5d89a878a4a26e82842a3644851c36d634dcb094f2e28a84491541c46c4152b24a5897ece8fa2ae5743dd330f715e9e87ba7e27a8587b9122065bc5791727e575150839ee44c45c7ba662469e90b0bf13e2ed151cc41c6088293545c13f4cccb20e5b89f87998240c1124f93d36c97a2a22e5788a9a206b45c8588ba5644cbb2743cc22a9f897865a4e6da260af2fd1720619685895935206839e22c62ae9e84497d27a226a3a4e13a9f8858aba2e44c13e9fac6274f70933022ec4489e8c2ae825e5daae5ecb785d97e17e9f8af12520c2bd2711308d49440d3727d1531d55))))))
(br 176
(br 133
(k 8 16 0x50a66116b584cd27236574919ea2d6438813d4255230409ead69712565384696b6544985d2549d87ab5a12ab8a2e9e8850655372464cd3d29431c22e938bf0d74cc8d89583d9372968b88b9160cf1566b8bf27e998931942668b91b2953d59411e1ae2564fcc72cc4dccd1472ec32cbf4f442aaa02fa43c8d5555d48c2c69f89f29eb5849d3f5944ac25618ebe91a14eca89faca27c55a4e2269b8baa66a3a2a14a1372666d98f0c724c52aca102aa85353327a294f50f514ac383161b6b390d1aeb28b29263295505da76594a545d2d12b0b321a9985d8c70b352c655570db32d150f54f42be9eae24b40cf5f428d0d18e408bea8e2953b35a13b21abe8479964b4890bd86da5aaa84cd2b22668c51d710db63c639ae0db44c32cf345c4ac9e93362c5f4aa86ba964b50d59525)
(k 9 19 0x40c878a7a4629a33d0d24a26e8a89199529a9e88a8b8a7a27a96a2e21e24653c8ba024cc5f82eca52022ac404952062bc3dc6522420ea7a2a20641c40d174f53504d12b27e28e8187a87aa068b88b9031ea51d710cf35a9da7a19e86824651d172bc45d250a5a464cd71342246ca85c5174f448cf34542565550d24ea691a02ed4d18e89a1a3dc5c4b393f2068d8928f75544347b91b0f71a235d130db0931b66ba664952d06da669e89f8f706b9ee928a7a0629e49499a4e25a2aa51d8110355c4ed3f15746d0f14729e8a849c7bb264b41ee6059353c2aa7baf617e276a7aea22a1ae498cf16e9fa269a8879471474fc35ca3a1a25640c9b93f24e44c9daaa15e29e55d0f10d4fc44cd70a307b434bf4d44347b933534f31272662be31659d2710309d4cc9f8af8b744c33d3b35c3045fa563068d85a87aa66aaa7a0b50b74cc4ccbb19e27e658999d69e881b065cc33d131e69b86ba1a7993b17e32c6b92b27e4dc3dc9f93711a8a8ad9124f45d9130d733d250b722616e7b81a4b73cc8185b90222616e9990333c52c9e9262264dc9586b9250359ae9f834aaa9e9b696856d2d2364cc53d5724e0bab26939570f71ae40c5fafe22667a8e14f36c89a7e13f26e6b98b2ce9e89384e93f4f42fcf75553545d65099a2614a958838f319e0d733d171171ea2269d89d9ae7ba4a276256b886b852d1733c44cdb13322e7b8999e6b28998f753429e9d90d4052d01e693aaa1ee5d8eb2068ba2a13a19a36ca7079a9e3ac899030ab20629e65a8e28d1510313a26e8a9762c61e644d15028ccb44c668899b62fd3310f22a1d6a3976112454cf6fc21e58d1320ed683290f10f0d144c9d22e454f70f322e40c678999272ae4dca794743c4dcf70d719e4fc5acaf8d73dc2454744c4cca793f26e55d155944cc36d2b1e621e8190713f28e2ce99a2629e8a87ba2e13344c8b9ae27e434ae93711351c9d95749d014d49f))
(k 9 16 0x12f02e9171d68f8ee13f265130aba8e0af1747722e0ee97a5604fa566094629e44c9981b6b295d4bd15053aca9f8aa9130bb5953b1551472666d848d0f32c679629286789289d06514a8baca9685788b86da5621e679032c417eb18b119e978658c890f35caaaca25e4e88b90f14740cf514f17e5fcb2887087962678b2887162b38818eb4bd1f4d40cf36c36cbf13b25e6ba360bb35c639472468989f9352268f858858a464eca392f22625e53d1b40c12f27e538b514b47cc70592fc0ca2765a895244cf42d3d05a87b8f5226b388f16547c6513a68995052a9a99a5a53cae8898db12f25a4ac4ad0b15d28e919562264e842d2b15d12f51d2312d44cc715f2964cc31d2345c23c3d8919621968596527635c96a369e97d0d112b32c6b835d1522ea784bd151474cc44d2b20629a12d5346b47c40d3f11327e52c9f2fa162919562b64ac4f84ac9f25e89897a2a13e4fd1f2462c622e89895a1e25a55d1f10353c91b4e256256a7afa63a6a2da27a45c4f547276b8891831d034b54d14d18e3425c53d4ac48c294b121629e96a361ea29a9ea6e57414742c8991b4b4ae92b046d034dd17594be829453c95aca2ca2bc52a6e4ccbaa9a2ea4aa1a175434a69472fa2ce63851ca698e28eb28839561ce86a56086a66a68c716b4ec1eea6aae8f835c44ccf17e8685d50711725cc710d594aea9e18e16635d172269e8ae85da2e22eb18af16340c5750721a1b640ca6a1e15d53ca68af48c2ba4f52b19eab840d570b15351f14d2ea61d2d4dd3560501)))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c c0 c1 hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [c0, c1, hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(0, true), (237, true), (113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(132, false), (148, false), (156, false), (100, false), (116, false), (164, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1.result

import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3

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




set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_0 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e5059c80000000000000) :=
(br 70
(k 6 13 0x9e1c43d86307b04918c438da11906a2242b8dd25c3688708f10e1f4248c62d8228208551124b90921e3084846d92e21c690c30da0da348710c61ec67)
(k 8 18 0x7b88f0660f42d81e92e3282246519e15c5510b03523c298ba17a18c610cd07319a308668ce10f1cc908670ae2d8248cd25c4844b8591347b05f0f605515c4b83d1cc25c1ed1f07e0cc318238971cc6702892e1743387b0c62d8fa04725c3384b8330be18c498fa0c61f47b0971122a8610198ca3344984b8aa06619c2b8ba398d219e12c2b81f07a07a3e8511260fa4049089325c36c7f8b60e624c8f0dd0d224c5f89718c0b618c7d0a23385f88f12e164248f63685e85e8c208a3685502e8651cc36c6d0c22d82787b24243c7d21c0631852109205b174238498ca25c24c690c23983343292e0c2338f60f648c4b82a8971cc1cc8f0be36890817d2319c19497033126398fa3583687307310e4546506d0ca4b8788730623e83e83f0ae1949281cc7d0d624c4b88917c5b03287d1cc4488f19c71))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_1 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e1059c80000000000000) :=
(br 74
(k 6 8 0x10e11e18c6d031a423882e88d1263e89086d0fa1c46b08911e1b46e87d0d6338448330330ce3283d0b644c73)
x88_h44_3_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_2 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e1059c00000000000000) :=
(br 55
(k 7 15 0x24c3389709a328bd0891743688986d1f444c4a44b8fa24c6883e89a0b28583e8b62a80684917612e898368b60b63391a1211f4858610670c24683e8b63181f86b0691cc1845b0da1548704692e19c7106305b20a398318da23416c3888d19c95)
x88_h44_3_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_3 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e1059800000000000000) :=
(br 58
(k 7 13 0xd624c8d81e8331a41ee2587d04624c3dc6b0c64b83788d11218c48c2e89311a11a3184519c0e43592e2d84684b8b63084a82d8de25c4784786f12e3186b1263683383d0ae08c254498090460cc5b0330ae348e6236184248198e60e61845b05b09a3683492e0d47b)
x88_h44_3_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_4 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e1059000000000000000) :=
(br 59
(k 7 19 0x630650491742683e86504c8983284d0ba1781a8651641743e86223a2d8208e10f40ca3587b0b63a86106506a318308e24b822446a1a49417c468fa11a328ce02f92e0b52306b0f616c7d06f11a1ec6910e368898618631f4328e11cc18c399150730c63388d0871b495)
x88_h44_3_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_5 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e1058000000000000000) :=
(br 60
(k 8 19 0x3d2c48e8691f40c624c7d1ba17c650650c22081947d09e1146687b0d406a24c7d0ca2f43089a0fa2ec17c6687d0f49081305e2a83e83089a18c0f45525c1cc2b8530b617c124398530be1946311e05e4b8228ce2e8328f31fe0610e63484f0aa2082789a25c7504b8a617c2d8208e91ec3181ec4d0fa16c318ce4683e86906a13424c8c8ca06a1745f0930f616c0f90e2346d0db0f642c268338751046f0cd06a19417c1ec8999a3f4550bf0822986b12e38819c3b09316c16c330be126298630690ce358818f10d6484610671263783a86906611417c571cc9503e8d10e21343688a0945e86506a05e0f43187325477)
x88_h44_3_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_6 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e1018000000000000000) :=
(br 66
(k 8 19 0x8c8510ca258431dc29815c9720a368690218534846f0970650d225ce108e144378378531545f0bb12e42c12c21a420ca1b82888a08624c258612421644d19c1244b82c8530ca17cbb0510fa2292905907a25c4d1ec0cc848591a6114908df0330ae24c470651447306903d09a15c198ca07a11c32a3a1441a47083d09242c2a8de4381951d1d604b154858de11c0d43292e3583587b22a3f4398970733341ccbb05f05e1ec4ba421f61cc3d8328950fa048498ba0a21747719c7902c85f0d64b83308e1e42b80f83308e0f48289a0ee2246f1d4174268248ca0461043484b1bc2b84b8f10f20ea268f60de12e2587b17c1143c87b19c13c7e83f21c8d)
x88_h44_3_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_7 : ClosedState 87 238 (0x8810000000000000000000, 0x400000000000000077e0018000000000000000) :=
(br 72
(k 7 18 0xae2341264284984b1342988d08d1263686919c1243a87d062164368dd1ac374468468ce2d82b89309319c3486b17c1b43486b18c24c3e88d2260ea1b45b04b91a1d4631bc0972342f8694a4898530d63b4268630753443545b1dc1ac2d85f0ee1bc1a4931e411a4286d06d3748703e88d03e1b4e51aa17c7107110e1a41d46b0da1e48f)
x88_h44_3_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_8 : ClosedState 87 238 (0x8018010000000000000000, 0x40000000000000007fc00c0000000000000000) :=
(br 69
(k 6 12 0x478118391d41844797a1aa2f4550591340a27b8bf23a1e465119126494710450ae1bc808be0a22e8134329723543a8370a22d86d)
(k 8 19 0x498710da928490ea2b8218bb2324841b49189624c6704b1bc114288550cd0ce3e8590e23986184b0e648c7701d8934a4398f21ec1760e43a89319c1d4570da0ca3d8118411c41c4730ee0ee2cc6f49c0ea3283a84309a4782c88e0461b4398e21dc6311d21a0b2478729121123784d07b2461cc7718413448c4497a3f46681f8e61ea37815cbd09a1d48e8ca04f1d41a8650aa3882387309210c7d1011124948f0631b61cc770238554a4398f209a2f43b92207e1442441f8961cc2249319c484188498c21e4398910630e6918da2f82fc8c82b07e0ec258be23224c6711d0e2318730270e604c1d84f09a1845704b06724c1d8478c6328398710c63b8195250ee3c8ba0ea1b430877023a461d47d1170ea185250611121243a87b15c17c9289a2422fc12c338be1d41b491082174650890ee1122f8611bc5b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_9 : ClosedState 87 238 (0x8018010000000000000000, 0x40000000000000007fc0040000000000000000) :=
(br 67
(k 5 9 0x23a1743782a8652f40ba4499a1341bc711aa1ce11c7d)
x88_h44_3_8)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_10 : ClosedState 87 238 (0x8018010000000000000000, 0x40000000000000007fc0000000000000000000) :=
(br 66
(k 5 9 0x24d290ea08b23a4990119e1262dc458c2328164bb05924c328be19e48c77)
x88_h44_3_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_11 : ClosedState 87 238 (0x8018000000000000000000, 0x40000000000000007fc0017f80000000000000) :=
(br 53
(k 8 21 0x4588902289613c2989242821c5309e15c2586e9263485e83b08a22c22d1d1942165e8cd06a288224498ca1d6484258f12142248e8d22a812c1690a1163289313408a458bd10a08a6583111323a4485e8fd24c5910b1b60ca154668dd2248f06509a15408e5f91604d0ca2384b214478c611119611c871f648c03a439231161548911e3682a85910a08a4586509a22612d1d0fb09e3681091d0b249824c4396e38421c6d0aa4488f18416e4284509a1b4738be0dd0be0dc2585706a154892460ae474870849124742c863214112258e51161642892610a224530bb06e21c8e8ca0aa17c2581d23a0bc2c41a8b214c6d1110da48c8f17442c2c8630da3740ec278632144792223a3741741d84d2e40e42b8552142143ec2e8ca14c2a9121b62248597e1f642c289211760c46d05509e4888f19c0d2174329261ba4746590e06a1542e91223c24c158890721983088f1163681b489089174348ae2445b)
(k 8 16 0x2fc13c8b11d15c11a4584914c124658498590ca2384691d22c23a21833096234458ae0472245b05910a1fe44821c5d0aa1949309a2987f91e348258870660ec4982581991115c22c2312b0ec4844f22413c238448ae08711c149163281a445126144488a612222c5b0570a60e42d92109a478da10e2347089301648b12c0cc5707610e4985309e16c2448f1b408e16c2b8279264488f1a4610930b309323a448d20350c224c3f08b06a244468ae0920ec498531161162d89106e3281c86123c22c1c85511e2444d1b45f04997a1341243087a17a2a88e88a0931645d11a093494258b711d11a2c83084f14c324268932164490a24e1342785508912611c5909314c4888d1a42f88f0248961641989111a0454a43b08d16c12c2d8a611a2f88f1b4670590591a40862dc4997249c4884688e1262e8498be1261642f8531a43390a08b1941244889317c438da23c63))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_12 : ClosedState 87 238 (0x8018000000000000000000, 0x40000000000000007fc0017f00000000000000) :=
(br 55
(k 7 11 0x24c22cb94a44a42e8459052cc6510f10e1a4828348d316e2e8159052524691210524c6a89a08d4a444842887122328a61210c224cb908d1170c224cb9196948908930d2448468b311224c651222f81124986920e134bd0cb1222245f057037164648911746b)
x88_h44_3_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_13 : ClosedState 87 238 (0x8018000000000000000000, 0x40000000000000007fc0017e00000000000000) :=
(br 56
(k 7 16 0x494b34a41949304488a244498a609a1746b0650912cc3b06f1210622e8378aa0ba23c6e84d1ac8b0531161741d8570911ac4f037916116298478d624c688b20911ac4982306714c458da0ca1b42e83282306e1042286d0ba4589104123c4688e88f08e0c44888d1a46306d09e1641b44988d18c458c222e0aa4786511a15c498234b3244368499122f82f8328329be4583188b0ae4788786d0be488068c21161b4178572345b)
x88_h44_3_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_14 : ClosedState 87 238 (0x8018000000000000000000, 0x40000000000000007fc0017c00000000000000) :=
(br 57
(k 8 16 0x2c4958871141a80a41a8ae16c308da1540c21442d88b1b424c5d0aa3882e8550da10e888931642d42e8550da0da1150d08b1642246f14c224228550459121c46d1664a45f05ca4644421c6f0be24c24c438e23281782e99211624c648b20870ae2281d0620ec24c6d0b22582a85d19c878d620a05d0ca1e82110c08a1e9050da1283905e0552242c4650ba258610b111635822d2b11218c308b208a154328ce0c22251323c1ba2288b0c608a22c2f8651ae5e8308da1121943088b4340f41bd1316221c2586715c8d)
x88_h44_3_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_15 : ClosedState 87 238 (0x8018000000000000000000, 0x40000000000000007fc0017800000000000000) :=
(br 58
(k 7 18 0x1010cb13c0524486509a2b8468ce18c34c218c907213c268651ac0fc218570391945f06b09a17c6f0d11161ac234631c424a448651250da1946b08917c7306506a104268711ea2e83688b1aa0e4358b60de4948085d06d2025a8cd1ea0ca4048d16436c19c650de2021b45f0e20e2318328b60c61b46b24413c38865089134598590cd1ac2f86f0b317417c2c8da4981984312615c4448e84f1121b4458d611615c468b217c85)
x88_h44_3_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_16 : ClosedState 87 238 (0x8010018000000000000000, 0x40000000000000007fc8040000000000000000) :=
(br 67
(k 5 10 0x8a1744a8d60ba08c2282f1342083b10304e0ec4588e19a354238b21aa22471)
(k 8 23 0x13624626c8f0de13623c258611341784d8760ce18c410258c21b43386f11c1264547507609a494630ce2c8158451ac08e1ad2307626c7103091e1b43785901d0da318228d607610c7149c082255150763643086b0c63982a88f24a1344d8f204509a3586306e104258731363b826826a1e1247b037826a424d8b50570c226c770e90822c86b24449c1142686d0a44743d89b0cc0a85107b1363c8470150a21e42383b0430f6318aa16a2f423c4d8aa488be11f122358430e624c4d89189324a1347103aa2a1845501d0b211e4887906e318ba0610724a81c8ea0f41ac5d1171340c68a87508e17c2683b1541ac4787708f0ee4a84d1c41042689b0761ac6f16c0461bc38a4a48c7284d85b3dc1241e85d0da8f82c86b0be9382685d2441c49322c23c2087101d49c2548a8490b217d2508a26c26ccd09292a3fc4d0590e610c3d8aa04648c4d8f71742ec2e8d71b489))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_17 : ClosedState 87 238 (0x8010008000000000000000, 0x40000000000000007fe95d4000f00000000000) :=
(br 53
(k 6 11 0x4b0ee24a3d44d0690c21043d89287b1c44501d8f20e2228aa0f248c6d0330a21b43c86f24608a2a82a86f1c49506108a0f24a82289511e3885519c39c918370821542183c8951bc1146e84d1a463)
(k 8 15 0x9231c228aa22a4ac3d83988a0c46304515c7512308e1cc6d06d0a21546706307622c2686d1840a45f8d105e104268330f211c6907307314c11c378ae19c3fc9291d0661bc6103725648c238498de1cc6d0f20f20b43386f0e69381b88f06a1b4168670ae06e318498de104510068c21e4638498de07a0cc378e621a3389083ca2a1cc6d1549504b08615c4982888f0ae1589585712a0682b8514940c42389511e3389184109a1b42a85f83e0541341a83b0ae24c47184076828458b507a2384d23a1264a81d89514c6f05311308e2881e8d207a308e60624743784702b48c1382992a3a88e8498de11c791c415c1e4490820dc4944d0e90da1c45107911611e1d4228711a4268510ce2581d428a2a0ac228790950ae388a607115c2884d0ce0a23488608a0662543484b23c7308f0391d43487918c77))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_18 : ClosedState 87 238 (0x8010008000000000000000, 0x40000000000000007fe95d0000f00000000000) :=
(br 62
(k 6 12 0x630930560b52321a1260ac8680f14c33c6b06586b1269188602708614c35a46238918eb19610cf709300d154478378a61ac2485883d14410c20895066144631cc4640ac530d61cc77)
x88_h44_3_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_19 : ClosedState 87 238 (0x8010008000000000000000, 0x40000000000000007fe95d0000e00000000000) :=
(br 44
(k 8 20 0x1da0ac2592523a10c0f42285514c1bc930f618e044498da06d4448e8530bf08e24d1509a3e8158530861ec1ec931d41cc0983b03a88e1444b0151260f4288f614c2fc3e8da478398531dc056378150a624c0548f04a8de1544788e1dc1e8c20731268980f11d0a623c3992a1262184781509a0f4610f61dc630930f63388e87d0860fa23c470ee3484a825451052474450223581b8570f62544782d0a643c2d41e8aa104258868571dc25493037a1e1dc4705c86b2d42888f1a48b)
x88_h44_3_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_20 : ClosedState 87 238 (0x8010008000000000000000, 0x40000000000000007fe85d0000e00000000000) :=
(br 72
(k 6 11 0x611161b6104630c119c30c23c218d216a1d4570c218c770750ee4941d52708a1546a8e2053116478771641165a8dd1aa358218530d636c0e90d06b32c2383186b1dc7d)
x88_h44_3_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_21 : ClosedState 87 238 (0x8010008000000000000000, 0x40000000000000007fe85d0000600000000000) :=
(br 47
(k 8 24 0x2fc18c3584b0e28e87911e1a42912a0541e4330888c612c3987a0521a4510390da1142884a91f15415c711131d434a4e1271cc1983a86d0e22586b11c0d43481d9110e6928ee1110ea1b4348c60750d28e88f12c2987310c0563983b92118c4942b8630ec258289110e6358b22321b4298770660ec3587311e02a0f4591840529391307112a6d80f8760cc1e85123a23a1a4288964981e84d08a08a18c550451ac2fc6481507a1445907903a3481d8450b2388f606d49c1642902a2261e8510f2104124550571a415c1e41385712c4722c14c3b88e86b0e20741e91708b23cb50888c61ac18c931f40fa318771b624c7503396a02c3e86d8311263a84715491)
x88_h44_3_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_22 : ClosedState 87 238 (0x8010008000000000000000, 0x40000000000000007fe85d0000200000000000) :=
(br 46
(k 7 19 0x1820dc1f8cf0ce1b42885f0310da1646f0660564841dc7d0bb1261262f92a23c5303d0de32c158e6246454454368c11261245f11e318398cb0a600f4746310c0e94742908f0f40a82f88f1261983887711e238510f20934748485102a11c5912c12c2f85304b1da10c590ea24614c2f8c64880885f08a1544a8ed07d12a1bc6086d18c6b03588f2444a8248aa12a3791616a23c0a8d307a0d610c4708b0be3682f8f20d63e84586b1bc69)
x88_h44_3_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_23 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fe82c8280000000000000) :=
(br 61
(k 6 10 0xfa1dc4782a83d09a1f50f06d09a1f42a81a86d49c490610b619c15c268610f219c550760a21e44f0932245f)
(k 8 17 0x10c3181d83e84d0ea354630be1ac9103585f4942586316c49c9282b2520b22543b08616c10c158c60b618c571840ca258c30ae16c2546319c0ec15c2884d0ca2446b05719c3445b0b50ca244631b4034338e203b12a2b8328ce13c3585b1e417c2b91f0ba18c1f45b8490962362f86b0bb0d61f44f0c63683a90f06b0ea93823c550fa368370960a28d8748368ca46c0ca7d89e2f8b60511041488788e1c43283886546412a5a84b05d0ea8d86d1ac30c328be3384a8570b6134318258d609e2548c85117c40c479091941122f8478651ac671840ae19c5f07509e1f46a8d64888e89111e43c23c254470ba2a8f20ca0be4886b03185f0ea9389116c424610ce2c92618618c5b82d8268750fa3186b0960e49105b07611223c8d8910cc3240f04e12c10c6319c06603c6b0860ec2d82445b0862b80c83718c610928951ac1185b07612c244631e477))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_24 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fe82c8200000000000000) :=
(br 55
(k 4 6 0x910f207a1943ea520e206a1b43287d4847b)
x88_h44_3_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_25 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fe82c8000000000000000) :=
(br 57
(k 6 11 0x3e08e8c82907a0be1ac510950be2d87902d8b21c419c7d12a17d2903ca1a3d8858d512a378899290f225477)
x88_h44_3_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_26 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fe8248000000000000000) :=
(br 67
(k 8 17 0x1480f24a44c2382388f10c0569491d0510ca13c8f1210de1d83e8c60ca1642b8d60a20f4368450ca258ce0ae18c2c8c90a20f43681e86d1bc7302f0e60963389204b1943186f09e06618c2583119c0cc49863086368378e62a849c228e60512d437a4206f484370cd09a2182184d08e23c258651542782546b09633835824896368c20471941cc318611dc268f20ca05423c358a20f434c918da0ae1144a8e624e13c5504786a1ac2384d0891dc610771e45d0790ce1b42dc1584b0663288483b0963b82e86d0ca3585924419a8783d0378a29392512724a4543e87710c6082b8930761343248f0d63689284a86349c2e84b19c23c9392517a13c2246f18423c3b8f21de24c2c86b2445b)
x88_h44_3_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_27 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fe8208000000000000000) :=
(br 66
(k 7 17 0x1e4368848911ac25808e808d612c2b86109e1e4870438d612c218ee028a4207c1b84f24c5f12505922a1ac2184f21c21c7718c3b42548a9010961842783b0c60ba2c90e17c3b82583b08e17c5519c41c2389484b0ae3b8de25211c13c2b85508e2c85f0571dc3243c8d63981a8410f209e15c590ca0934a42b9150c22f89489a1dc7b)
x88_h44_3_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_28 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fe8008000000000000000) :=
(br 69
(k 8 21 0x4d0a211c3289308f4642082885f8931942c8710c2086144308aa2781d43688522613c5506e1045708f17e4642380f0320dc208c606509a1442c8610ea4788509e15c4b0bb0961542b8411bc13437a1e1c21ac15c378b21c47306524a47494808d25134378f20d51ca43c8f0711123784f1130f22b8f60c615c308478630ae1bc650470de1b46a8571ac2685924423a5c82f1861862085f8b208a1b47101709e2fc6507284b48c8917c4742f84d0bf1644746511208f194448661122284885515c5d04d0b723a12c4786311c1b82c8710891942689e0931945f0910fc0413dc3c8ca1345710f1221e46f16c1143685d0c911d09e1bc910260841e84b1942c8929010b2268344ef1c487)
x88_h44_3_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_29 : ClosedState 87 238 (0x8010010000000000000000, 0x40000000000000007fc8008000000000000000) :=
(br 77
(k 8 16 0x224cd17a23c174448258892fc698c90f7096174550de24a15c378c2908258751a639c6d0fd04a8b61dc148511c42a8158de3983a86b0ee0a243c3a86b0de9287e84f11e1bd2110b06a1946d1e421a0b41e84d0ba1e43707224a13c2f8da0934742f8ea2f43dc318790c212c238308ba09e18c2f8ca0b624c3e83309618c751542f46a8de4882f42e86d0a29290d09a1e23286f0f24589284b0f217a3f46b0c617a434278e61ec2b80cd130471e4288eb0ca2f813c3722e09a1941a8aa1ec24c754741e48b01b84f2fc6988b1b485)
x88_h44_3_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_30 : ClosedState 87 238 (0x8010180000000000000000, 0x40000000000000007fc8018000000000000000) :=
(br 61
(k 5 7 0x4921e0921648f8c20761ac898ce0962a8668530ee3745b)
(k 8 22 0x11e3846509514c2b85907306624c1246992312c1cc3b1b423c23c2089312c254530ae12a2344902309614c1d89a07636824c490a61941d86d47c46424c9517424c4785309a0945919c1c2328570a61642344a91f19c444478da2784788684a89e3981783b17e23c498ce16413c5d04512612c6d1542f44a85308e08f38c238da17444c2e8930a6338b60953341884503e15409c7102489616c6d0b21e649c2c89e07311e5d91b19c6103b086076268498b21262e83285912a3984704a8ce1544985914c2b83388f13c24c398da0732548f84f12612a2986d18423c2391d16c690510d21640ec6d04b05912a3986d16c49c8d8591847702585d1b407c2384b0a2194610b621a23c550950da474154328ba338144670aa16c4a4611646b00f87604c118330d60660563585319c38c248b63e812cb30460ec2984984b1b44742e88d16c44c658691cc16c158931846f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_31 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc891e821700000000000) :=
(br 41
(k 6 12 0x4882a8ce12c3786304d1e44687301104a1342449310d11a228ca17a0ca1141785509a2588d1c4234214458ca1c45707984b214234428ce0ca2b8428c6144388198711542146f08b1cc95)
(k 8 18 0x3789288b0b48e80e4291265c86f91111a5f815cbf0b30a449a4617609618c2f06d24c088498ae4884844990a0f42a83c83b0ae368229090dc0ec4692313c0852cc289260e42b9162380e436849a462fc65047041066398238da2a824c650a21b4468c60471b422c6515c194208498a21e612c208aa3788e8ed19c1b213c458c615c378730820e60bc1086d11c338d24a80442182f1262886c89321e1cc9186f08b104630631140f23284a8a224a22c6d12c2b81c87902210c178570da11c4f1031de0f42fc950932cc6706f0c619c2b9220e60bc2589304110c2b8aa08e05e254730c60a21542388615c498d23887782b97e24c12c318572441bc2b84f1161683692107618c2787789322c470bb08a05e10c6d0ae24c19c6912908e2a8e206d11c2587888d18c1a45708d21e3cc258de06f0ca8e8ed07624c672544d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_32 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc891e801700000000000) :=
(br 53
(k 7 17 0x2b85312103b12a12473116328498da0da334510458ca2082144b0a22280b44a8ca1444749183112a368ce16e18c22c808da1443289a12a4347884a8472145506d12a16e22c450b919c268551c4194288670da1344ac948850da24c5508b1c491042a3614c3884d0aa2546f0b508a19414c2b8632143980a8930de2a87f84d24469)
x88_h44_3_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_33 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc811e801700000000000) :=
(br 71
(k 7 15 0x19a254288e22a8104790aa244388ce1341442547309a2981cc249260cc2589110111a1c4670331341cc488a6328124468ce1c45707109a2442a86518c0aa38891091134244651ac1ac468359a639c2a90124611a0ec198ce2446d0bd05711c2444509a2344a8488da19c69)
x88_h44_3_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_34 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc811e800700000000000) :=
(br 48
(k 8 18 0x8e17e14446a421263682588d1bc208378b508a0940f83d0da1541a8411cc3381144b04689611c2b9162461bc930378da0f41164a8aa3988e86f09e0ac498ce3284991f08522c22c450dd02224c2285518c4449184b1b412c328672546b1190c622c2b86987321e08c9503688b2541e8ef11c33c550150de2546a8d6166498e20672542142a8951ac11c1888d18c0d612c9503a22c278931942547309511a24c2b8e2298398670d612615c3589118c134468911a40f4488da4781c4378654a48b832a3a23c79)
x88_h44_3_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_35 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc811e000700000000000) :=
(br 59
(k 7 18 0x4d09e15c0e22b8178570861e4690de1943197a1222f4d10570e214c318691141223485108a35822c5707210c3482184b134358da0d6104318f31843cc4681a83d3ec878410d239838c650d21c43084689a1b5230b10861341146b0c907a12c571190c6308868570d61341e84b14c8502186124a7982104522223c4b23a0da49d010610f40f41084b48c95)
x88_h44_3_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_36 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc811e000300000000000) :=
(br 46
(k 7 15 0x3b0e60da1a4bb23a0da258672542540e445a1a3bc6509123a254918490e22b822c570723b81bc950ee464458710430ce3489a04d434228d108615c3889514c3f4228dd0d20ca08c37a3a17608a318951920a2194674940c2244470851941a46f4346b0730ce08e1444a86f1ac1cc2b8e2122228618d239c144678ca0d643c3889a0e243c3584b12a299260530c6308298631342185706707a0ca2591124c054148651ac8f)
x88_h44_3_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_37 : ClosedState 87 238 (0x8010080000000000000000, 0x40000000000000007fc811e000100000000000) :=
(br 45
(k 7 15 0x610f2052368670470ae184208d21260ec1484704723a23c690821aa1041044b1cc1046f0ce4a81a41e8610ae478b90570d24a81d8ce3283241e89115c6c88f8c21b2218ee08a1e42541d84f1b4338258de1544d0348790e64783088b0e64a84a83d0ce1cc4503d12a19c6514c30c6482104596a1549104d0aa1144a85d19c6b)
x88_h44_3_36)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_38 : ClosedState 87 238 (0x8011000000000000000000, 0x40000000000000007fc8898820000000000000) :=
(br 45
(k 6 12 0x7509b1e426c8d0b217c3887d0710750711b49b0dd0e24584d08b1941c4308690ca2c8498fa0f21f43687b0922fa3a12617c2b8ed07e24a3b41f8a61a40f4551bc0ea4d8930861b467)
(k 8 22 0x1ba3c84d8270da3a806e4d83f1b42348e90d11511c1b88e8f21b413c9b1941941e49b17414c368c20652cc4d83f1a48b09b1ec05c8ca26c868ea1e48b0751161e4308f62b82488e8330f2194368a64343a8114570da3d8fa0dd20e4587b02b4541ec5724a3882a87d24204b1d40c47b0760f63481347b0ca2787907909a3693606e1d4218650da1a43e92620a1b4499251c4474868790c21b4348710690ca829162f83c83e88548408213c571b21d49b04d0d21b43a9160f2374930bd08524c4584d8f21c52518c0ea1ec1d8410f209e1e4468da4d87d08d0fa3286d8931c40ca498bf0da1c43e8be33809c3183b0750c63e84126c22c0f4631943484043a93619426c6314c0fa4988b02b1164d8be1261264943d04e07526c5303d0a63d8691c46f0248f607b0fa4d8ce1de1b41e8468d22f84d85f18c0da09cbb1a218c6f07b0be494338e20de236368378be26c0ac7122c59))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_39 : ClosedState 87 238 (0x8011000000000000000000, 0x40000000000000007fc8898020000000000000) :=
(br 59
(k 8 18 0x3a83a8be184348654a422c2886744c19c288690de1941bc7d26c0c21d5292263681443697208a328328be10426c7d02887d3cc2089b44c570651361044247d0bc0dc3d88b0a61a4378393444a44d825829a4a0ec4d9c61da8584307b1363683691603e13c458ae2680f85708b1b44d82f0de02a0e41787517c7102986d1341c82f0710de2b8f21ca3443384509289b304458da0ae1e83a8f708a47c1c8610861b45316c0fa2f86f1da318948710960c68d8c304589a1c44d86308615c690378ae10c1c86114c59)
x88_h44_3_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_40 : ClosedState 87 238 (0x8011000000000000000000, 0x40000000000000007fc8098020000000000000) :=
(br 71
(k 7 17 0x13c2580bc3a896388aa0f21141f4771ba052388ae0fa288218330a21dc258530ae3284342b8ee0fc2a8711640661943e8a61c41f83d16c10c198710750f22b84b0a616c5d0790ba21a2ec2b8ea09622c650fa0864847117c1c46e8b507a1342e8228ca14c3b8591841f46d8f70aa1941e84d22607a3883a8ba3185d8d912115c8184d0c209a3a8da08638c388750ae154308ce0e21342f8328ba37469)
x88_h44_3_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_41 : ClosedState 87 238 (0x8011000000000000000000, 0x40000000000000007fc8098000000000000000) :=
(br 53
(k 7 14 0x7109e0ea15c3887d10a4983c8f606e4581989304f26c238790471f40aa2783c8ae45a1a08b1da8d8498a61a46f01b88b0de26c768561e47703796a1743e86d0aa21a1b4378931d424c8517c1641d84d89e1b43887909b1264287719c18c3c88b0ce1dc3284587709a0ea61a3240c3742e8a61a48f)
x88_h44_3_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_42 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc949aa28100000000000) :=
(br 49
(k 7 13 0x1d8570351f42545307d1942cc2689507612c5f037a461724643c8e917c15c268931948b0738422fc2887922e09241c918690da0a23285f24c1e4268c20be2b93609326c458ea0950da1d43c92612a4d84d07607924c7d08b1945d)
(k 8 16 0x958330820560ec8912a19411c308550da1941249184b0c20aa1742592a0920dc2084b0aa022094498d2328de0ba06f3f4598372243080f42587924c1b889086184650690f21849b13c1b4328249050ea1e46f04a8de1743087513c4d22c0fa194930139261f5150961ca092184329162786f07e2981744aa4a38c3c81e5251840f4258d21bc2484a92308e0ea2681a51514c8b03e8654942483486522c9b15c0b4348378349fa084269c23bc2544706f1540660e80108b08612465027843194288d21c23080e9171bc1a40f86507a10c2784906e2385504b1d4930510ae0fc2583d0aa23a34814c34a3a096328da07a14c7511704f116308751e49b0328fb4842783b1f45f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_43 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc949aa20100000000000) :=
(br 51
(k 5 10 0x22a1443791215c254530531948287089517c4946e8208c243c2ec498cd18c3a80fc890ea12c498be1f49b)
x88_h44_3_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_44 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc949aa00100000000000) :=
(br 53
(k 7 12 0x9e12c793f47282b0470de1950904f18448c6985519c1921952302d0ba8c84109e076224378aa23213c328d20d21e4238ae08e2242a88384d18c1e45717c8b1210ea2241d4298690fc07e3282f49412c4f10d15c45c1346311213c2a82b9160963c8be2461940885719c9b)
x88_h44_3_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_45 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc949a800100000000000) :=
(br 57
(k 8 18 0x24a12a918154208510ba3783c8448aa1444705e15c8b01e9120de0f4954a4254254f30ce35c4f00ac2a8470f4109161924984986d05c1984489313c5f0a608b1261752509e16a43c671271ea2f8d621e2546b83390d4a47d06092a1f45984987d0aa1a46518c0cc2790d0930890fc27a4a0512242189317c04e24c89176338798950ce13c5705704117c278d6072319360aa1bc3385719e11624c6b0470d60bc2b86726c18c1ac9b1262f82f89b14c75)
x88_h44_3_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_46 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc9498800100000000000) :=
(br 61
(k 7 17 0xc212c2a85305237811294966278350448de1d8278820de09c1783709e2681546f23a3580fc930c64847d08a89e09c1b93609b43c3a86b0ca0fa136878750d61951b19c0de4486b1361f45704742683d0f28c8aa38407a1443c86f1548b0671124549b0560ea1341786b18c5f)
x88_h44_3_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_47 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc9498800000000000000) :=
(br 44
(k 7 13 0x1945d0d21842281f84f14c09e9290d0ae3981444f04e15c7b02391d24c1d43492707a4d86483d1ec288be1761843d82e8951cc4742886524c2fc398330d22b8c60c61da14c930f617c8e83e9363383989281f09e4d8498732262f80f8ae01a0cc671ac4944d88a91d0c6238370651ca05c1b84713c1744a89b08a2b8618411120c64d85117c8b)
x88_h44_3_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_48 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc9498000000000000000) :=
(br 59
(k 7 19 0x450f23584a86b18c0741e46b1cc18c9188604906a2242287313c29835853096268368a21121b4228750a21343c8ae19e15c358ca06f43c398ba458698bf21a1bc208730b706e10c158358c63e83783186f2f46886d194138228470f229a5208b48c8c84106e3080e84b16610c2982b1130ca1447309518c5f0d30de1f41581c92303a464159163d8218698630821f46b0bd184254570ea4d8398258630fa929231360561146b25214c59)
x88_h44_3_47)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_49 : ClosedState 87 238 (0x8010040000000000000000, 0x40000000000000007fc9098000000000000000) :=
(br 70
(k 7 15 0x7504a0bc218571dc1dc278570ce09e1dc8b06e04e0441c85726c738278770220bc2b8c63281ec5885e1d42184d86918426c348ae06322c9289b0d23684517c0ee3a9210732561dc650c20ee1945711c26c228670ed484114571340e517c3b84d4a4908828350ce4d82785f0de19c398ca2986189b08b07a2a8690a607b0fc5705d2023d46309b19c59)
x88_h44_3_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_50 : ClosedState 87 238 (0x8010002000000000000000, 0x40000000000000007fe94d8000300000000000) :=
(br 47
(k 6 15 0x348348750ac0ce3287509a708228770450ee3a8b50fa1c80c2138390120ec650f21ac3a82788b06124c4d0fa0cd0ae4348b1de0ec63845224550398932421dc6581a0ac711210a21c43c81e84d08a15c8b0aa1ac63)
(k 8 17 0xaa1141e4308c60ea1e44543c85521a47457094916126248de0ea338ca0551d42885a83d08a308630551a448c6d10106e12c2a8690610f2154369963291e0ae1a4378630610d21442787923c2983503386f194298750f22a8451041544741b83a8ae1a40da5f8de32836c6d0c20c424c4308a4789a03a86d4444781a0ac7103704789a194228c20c611e278aa06e368154328351d4570790551846f1272421e43687523a338d60ea49c9584d0ae0e22889488f06f1a48c8c20371941a8690ef1341c8711b41d412c378da9180e8ce3b8248898478a20cc3286f1cc1cc1d52119c7d0690ca1bc248328b50ee2684f0a20de2b88a8b50fa1141f45107113c3783a8b508a1162887115c730135270ca3b48f047a4e278370ae1f4550458ca13422c3d08a09e15c5518444c0a8510de49c328498aa02a1443b86f0fa1944d19c89))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_51 : ClosedState 87 238 (0x8010002000000000000000, 0x40000000000000007fe94d8000100000000000) :=
(br 45
(k 7 15 0x14c4487d0490da478248750e21041b47d08f0fa2682687d2244f08f06a1343886522c1d43e83e86508a1b48f0dc22c3e84915c47c116388aa1343687d1bc0ac3dc2287211222c8f84515447c4988b1c40d44485e2f83a84d0fa11422c3a8da0fa1e8ed1dc026448498be1dc67)
x88_h44_3_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_52 : ClosedState 87 238 (0x8010002000000000000000, 0x40000000000000007fe94d8000000000000000) :=
(br 44
(k 7 17 0x8d230e203c12c7890f0ee23c6102b86f12c8786522c0de134770da34841021a4e1b44591509e2a81e84108f07a2a8138d22d81948f03d1162787105e15c868e60e20f4228750e61842d41e8aa2f82a8368e234c7d05f0ae1dc154398c20ae458c609e17c3781a87d0de22c2685f454138308ee0c22b91203a1f47283ea420be498248ca1dc67)
x88_h44_3_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_53 : ClosedState 87 238 (0x8010002000000000000000, 0x40000000000000007fe90d8000000000000000) :=
(br 70
(k 7 16 0x1150ee17c2248f0ce0c242c678370de19c8fa4222a22a3c8448751cc3390b4344342f8770ce178138cf09a21a378908751948b0478a60fc8181104e0f4430388f21543081547548418c3b91e09e4583d15c1c41948f07e03a278670cf06a3b8298791bc6d0ed04e0f4454118da19c5907505e2d42f8670ee0ea3685708622c5b)
x88_h44_3_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_54 : ClosedState 87 238 (0x8010002000000000000000, 0x40000000000000007fc90d8000000000000000) :=
(br 77
(k 7 14 0x1946f08f1443483a8510e22b811e938731248a8751b413c2283782709e3986d1544346886b11a1b4790792361f44683699a4541150f06509a3b8368ea3380dd2923e1bc3390104913c1ac1951b1dc1343888f0ea368c20ae1d41243a8da047a4e228c21543b88787519c1ac7918c1ea3942a89208f1b4308ea19c5904f0532461bc730aa0dc4347909319c5f)
x88_h44_3_53)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_55 : ClosedState 87 238 (0x8010000000100000000000, 0x40000000000000007fc92da802000000000000) :=
(br 57
(k 7 15 0x888b70961bc19c7d0752540f42583324219c8f0449760492ec8d8762220cc8f08f06615c4b0bb144359260921b42c43684f24c0e4298fa0952243e8931d43dc8991e4d835815c37912948338750da4d81e8671361942591e3082249b0ae0160a4930fa0f42882a8290fa378be0c323c0fa4d8651d42586e86f0ea498ba06912a0f48f02907a498e20de11c4784b04549411c0b86b04e13c379261261bc3a88917c0cc498711f45b)
(k 8 15 0x2982b87617c6d03e87e0cc258b60b63882a8928e3066224248938950da3a8b60510ba368690e21d48f0ae0e20f4468478710ea368378751545f26c1a43782f87a9361362982485f1f40ca4848923c2ec4d8ea1c46d02f8492241246f0bb1363a87116c9309311a1bc1bc1f4b707d0fc0fc4a8ae24c1f48f26c23c7119c0be1bc750e20ea11a1bd212364d84d88d0e21269390f0a61268d88923c234478ce308448711091fa498448388da12a2a93609312a26c3791230823c8919c6b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_56 : ClosedState 87 238 (0x8010000000100000000000, 0x40000000000000007fc90da802000000000000) :=
(br 69
(k 8 16 0x2885d0ea15c388891361360f42a8470ae224368710fc1cc7189b04f0aa0fc890e21ac48c208fb15d1105709e18211e2a8ca14415c3d0de2fc690710da1cc0ca255230e6378918730de254550d24981d436a4a1263780dd251ac2544f09523c8a84a8ae2681ac750930fc1b43711d06e2544f08a06612c3891e12a10c4986511c5b01f8da1841bc30a3a30c398498e21143582189309e3481b83f26c394348961f61ac348ae2f83682692a35c1d4550378620f42a86d1a42983686f16c8d)
x88_h44_3_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_57 : ClosedState 87 238 (0x8010000000100000000000, 0x40000000000000007fc90da002000000000000) :=
(br 59
(k 7 17 0x668ea0f42d45d0571343281584923404f12c2188f3ec3483d22a3681048b1120dc3684b11a2d82b86504506a1948f11216c698e60e623c3288d19c23c1b82b8e64a46103491e2f4469360b623c458e20da1cc7d02b88d22c198610861f4338730b626c5f)
x88_h44_3_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_58 : ClosedState 87 238 (0x8010000000100000000000, 0x40000000000000007fc90da000000000000000) :=
(br 49
(k 7 18 0x771de30c3489092a3989386b11e0862547315424c3b88d19c0e62542991e1bc1c43792619c3588d0ee30842c2985711e1c43589b11a9190f11d19a1b83588209b11a2546f17c23c2f8aa1941942b88f1a443c2a8691cc8b)
x88_h44_3_57)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_59 : ClosedState 87 238 (0x8010004000000000000000, 0x40000000000000007fc90da000100000000000) :=
(br 59
(k 6 10 0xa60ec3585b0530b6254218218c61ac670448b607913c530861ac6d00f04e0cc0ac358ae1620e4218c634423c1e8670d6918e609e1cc1ac670d31b49b)
(k 8 18 0x4a429815c03c44a360cc5319c4a411c53046368430c607e10c4483383309e0f4570c62d81c46f0ca17c8685d1120654841d82f86d16c2e8899129292b1190c62552324c1441bc1f9a20ca0a43a97219c04a1e46582f0be2b86f0ce31811457086094928671c407e1bcdf22603c219121ae0940b8da11a05e1d4c307e10c7385da1618c13c6d23c1241d9210b61c432844a560310de13c4707123c23c6348c1242d9130ca1bc5f24c0c323c8d0660f424c198630ae1d45b0de0de3c92a3982d8510f20f22f89507e0e61b43a9263588e8890de3344783783d08d2540f4510d614c388e60a218e254530c61ac3788a83d1cc9084689513c791130de48409a4683519e3c88e86f11223c5b0931945504304f0621348919c1bc1bc4786b43416c4799622a1a80982f07a19c8908612a0bc731b49b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_60 : ClosedState 87 238 (0x8010000800000000000000, 0x40000000000000007fc91de003900000000000) :=
(br 77
(k 7 13 0x1052c42181292b2541c86782920a38c4d07a0da23c3c88d07909a4a8d2086254d905d0e21b41b4691230da4a8ae0670963284d0652542b8258d212a2e8d60951341283909507a2b87e8791a41942e8d63781a43583503e23c2b9161b449c368de19c75)
(k 8 18 0x2e46883519e0c44a8948371a20d44a88f1a4072828bf0d61d44a83a91e3280e43584b194468571140743283111a1d415c450d62682188d0ca12c2b86b0de288098bf07a1d41444b08e1bc5d11511e19e8792323238809a1c41e916258098278ea1ac25a460961ac951230de1b81784511e23414c951a46d0950259191d43881350f0962e86522c0ea4682592a23c6d16c3a4368690e90e92344786b1923283292325216c5d02f0864942b8e204b23c2d92a3982552324e0b62460d6878692548ca4a09a948ce02f11e094b10e319e23c4d07204f1b40f8390a22524643787114c2d8648951041744686912a398ae06d23a3286a86a10413c4d10f2542546f1ac79))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_61 : ClosedState 87 238 (0x8010000800000000000000, 0x40000000000000007fc91de001900000000000) :=
(br 49
(k 5 8 0x12a1a22541c8571e42184a84d19c11a2183906915c73)
x88_h44_3_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_62 : ClosedState 87 238 (0x8010000800000000000000, 0x40000000000000007fc91de000900000000000) :=
(br 48
(k 7 14 0x464168732524746192306506a0da1bc9182d1348b03685d48c2b91e1270bc728d708f0f433882069434134328952f44785704d0ca2543c8411bc9b07892a3942b83c8d61bc631250861b416c3691626c7102086922c8789b0ce49c75)
x88_h44_3_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_63 : ClosedState 87 238 (0x8010000800000000000000, 0x40000000000000007fc91de000100000000000) :=
(br 47
(k 7 17 0xb10bc1c4430721ca4346109a07110c178390c21346d036a5212c3a43284109a1e48b0861243986115c0ae4588a2460b69292a12306a4a86f04a8da1e4288671a49b0c60da18618c951d405e9583988b15c1c89b09a1d45d)
x88_h44_3_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_64 : ClosedState 87 238 (0x8010000800000000000000, 0x40000000000000007fc90de000100000000000) :=
(br 68
(k 7 14 0x68857096114368e64441b44a8c21ac1a4254510c212a3882d8b51143ec6d09521615c3689a4580961ccbd114268348228961bc6d02b08616c8d4a42265b82709a09a2582d86115c8f0b50ae23214c4784a8d6116255111b44343589519c3447a8b63a843c8b07512a23c670951ae0bc3388f1845d)
x88_h44_3_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_65 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90df9b3300000000000) :=
(br 46
(k 6 9 0x1231fe0d423c458be11e22c6502591e22c9508f14c23c5d846a421d4198468ae4d81983d0ca0ca31c3a93614493)
(k 8 15 0x431264784992a0e1224478479a60960fc3449348c23c8a8b908f0fc4119408e1764788b2264481f83909632823c450960fc9504a83349c898478ca498aa0cd11644822d1511e0661f8ca11e368369262882084b05522c1a8930460aa1d42f0e722a1d49515c09e1162491208a12c6d03691e2882dd2509644c7502f11e3283f0510ea2b84783f09622c2b92a29809c3906d0ca0922087e112464330449162b836865114154198892542245107391e3ec750890951942e4510ea1b49317c10317c7502b92a46c6d0868271d43cc6d10d2541f8a61ea0929291308917c15c2785f07e22c9504717a1b49315424a17c890da24c1e8a224623c23c551949b03a86506505a1d5292241942a84523c4a45f06507a1145111a0720721f88d0651442f4478aa11a2b93607e15c2587511a0ea2349b25467))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_66 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90df9b1300000000000) :=
(br 49
(k 6 9 0x2f8478570be0be498ea0ea07a4988b1740ea4788b13615c2a91a08b126918ca2560e43686506512626c3685517c1547e8ae19c95)
x88_h44_3_65)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_67 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90df9b0300000000000) :=
(br 48
(k 6 9 0x16615c3384a8630da478478750da1164a83317c22c4683311e11a23c6326c15c26c6704a88b26c5f11e4484d89507617a22c368be194478458ea19a3743685118c93)
x88_h44_3_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_68 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90df9a0300000000000) :=
(br 52
(k 6 14 0xff05e1da05c1783b16e23c458ff224234288a607e066478d70ba11c22c8d19408422c4f08d1d419847863194950b71162342352312a0662e93624e1441983d08f07a22c4d85519493)
x88_h44_3_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_69 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90df920300000000000) :=
(br 55
(k 7 14 0x224928448b71824d80ac890ba2343aa360510da4d8650f446c8288917c4849282f9162a84484b14c24e4d83a8f307a12d29216252184632540523684a8c21442e84a8ea2461e88d89517c3284d865154930ed0ba4140b8230498ca254254612243a88d19c112458159361ae1542e92609b4143384b25469)
x88_h44_3_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_70 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90de920300000000000) :=
(br 60
(k 6 9 0x5242c20827831a524a89283f0ae12a1bc4b1e62980cc498610ea478951944a4478650662f84589505d0ca234bb05f0ca6a89083e02217c468a214c9b)
x88_h44_3_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_71 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90de900300000000000) :=
(br 53
(k 7 16 0x9308b1263a8790498921e43f0e50961d43482f0290f2144328950651b46a87e0721e43283e03a0ec6e86d05c8f0690da08f2ec2591211e49c751261e422c22d0d2544f08b1260fc3c8498d911204c3691e126279360d21e42a85d0961d422c3ca1a2545704787919443c550ba1d424c3c88f0ea4a8ce01d4e724c4588e324324330a21e45f)
x88_h44_3_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_72 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90de800300000000000) :=
(br 56
(k 7 15 0xca11c8f0ae11623cc924a11e22c10c088250ae2884211619c43c2888b0ca4787a11e1551303391e22c4f0738630964783d2540fc09c4788b4943183188f1842345726c0be0bc128571547089b1e40521e48f0ae0f29284a8ce3581e8790a217c0ca3388f4940a42886526c2e89285f07a3682e86548c93)
x88_h44_3_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_73 : ClosedState 87 238 (0x8010000200000000000000, 0x40000000000000007fc90de800100000000000) :=
(br 45
(k 7 15 0x3241c8331760c63081c86112c23c8d92122a3c81c83522e18423c531210961846523423c4d92a079454358951d40924791209205212c2543f23c1122a9190721c44701091e1ac3a83e0ca0f41886d05c2244a84e1ca3cc2483d0960cc3a89e0e22541a44a91e179260d61c42243a8950821e51515c2342081e87525424c3a8292244941c87914c6f07991a1d43c88918624a254178610ea1981c525232498498490a21843c8891bc5f)
x88_h44_3_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_74 : ClosedState 87 238 (0x8010000080000000000000, 0x40000000000000007fc94dea00100000000000) :=
(br 68
(k 7 15 0x710ac498158960961d4470471742546389b1262685101907a26c788ae06512a3883883d11c4d8be03a9264d84b09b17c6d06909b49c12a1ac391364583485d07a2b84d8390be368b60ba304088271ae1ac24c2f83f1b42d8920750ac6d85b0270821243a936474928ce1260930fc359761368985b0e212a16c1b87115c61)
(k 8 19 0x4b01092a1ac6102592a0f46911504e254358570b61044d8aa12412c6a89b1440f40542d84b08226c9505a06b1c44a8571545f02f84a9363485b0931c42882d8d50e2154610922688586b0ae0e28881e84b17615c6906b12a268348208be498ca0d226c2a86507a2545d02a92a1044d82547117c1042384b13617c4d035a3e1344a89319426c3283d12a2e8c60be1242543b0950aa0fc4709513418c4a84d126328da12623609c3483d0ba1b49b04da524a84a85509b1046303909a12a4d85717c0962685512a358358950950da4d8a63c8389110b60f2268410ca09a12c2a85b15c25449c3c84f1ac16c5f0e21949303f0d60a63c84a82707a14c5b0e318c4983c81f0ae2a84a8da0da35c1f8551849b09319c75))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_75 : ClosedState 87 238 (0x8010000080000000000000, 0x40000000000000007fc90dea00100000000000) :=
(br 70
(k 6 15 0x75830a420c61e46d21217a338268b60ea2250f0208c20e20ec2089e1242a83c8ae11c1c44d0c10aa134348be0da2ec348ca256454908c616c194388951748b)
x88_h44_3_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_76 : ClosedState 87 238 (0x8010000020000000000000, 0x40000000000000007fc90dea80100000000000) :=
(br 68
(k 7 15 0x8f0348510aa1948f10315c2391604a91624d250c9136478da12615c5b12105d22c0dc5b05d09616c2b91e06d1242b8aa8e84a84989b12a3685b09b1545f0690e216c3685f09609617c288aa26c4f0930510ca4789086547422c4f08f12a25826c9311e1545f1843b48686511d0ca15c1f85f09e4d80e86523c67)
(k 8 20 0xbb1920dc238ca4740e44a83f06e11c6d03691e2545d0368950ca4784f08e10423c328aa30809e8e83308e30c47a460728784108b24612c6d02791611c498aa1262d8ea0669160dd2512506e47813c1ba4a11c5b23a3c82a92308e16c3246d0f208b0da4784709e3a8498961162e8458792545705a85b12a3684a8c2072254650a20fc23c5d018c8b1261b4530222547506d0ea0ea12c4989a16a328951e40824348b09e1544a89315c9b07900d23c26d251c409508e3684a8ba4581448f0ea3881548b0ea2d811c8b0963082391d0950b61c49b0823c8be0da24c26c9508f12a4942392909526c23c4a8c23c8478e23381688e89e23a10c3f0ae17c2e822c750ae12a2a87126c0ba45879096478288650f212c3a88f0e2498478288d51ca16c8b18469))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_77 : ClosedState 87 238 (0x8010000000000000000000, 0x40000000000000007fc90dfea8100000000000) :=
(br 56
(k 7 17 0xba2542b08a258530aa1a42da3a0964852500d23c0dc2789289288f1a41e8b60b704e2d8228962a89288f1b42989288f1849b12515c474258690b61fa238368954140348f02d84f2541e86d11e1122a86926c5f1250531b44843685724a2d84588f08f16c5f02f88f0ae9082f916309261ba48c07a2183943c0be2181105e254478d217623c2289a116368468bb09a15c5b0329164988285724a01a4d89318463)
(k 8 14 0x7e14c2fc4f0ae24a2891609e1162b82a8a623c9308b23a23c5b08f0510564584d88f16c5f12507e12a2582cd231f61545704b22a15c4d025a461547d8ca07611a7d8450332022244f04514c8f013d1b22a2b8530bf1f61948b24c0a61951b0c911a1543491e116498b624a49c1c8550b61121341541692a20a4744a85b0aa3291522c0a6468218532242d869126478be0dd04323c092918c31262f84a85f12623c6522c630570450dc8a8474570570dc278b60554948a86911a3184491d1724040d45d23c18c2288a91606614c7991223c2dc5b0891545f03d09512c9326c6d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_78 : ClosedState 87 238 (0x8010000000000000000000, 0x40000000000000007fc90dfea0100000000000) :=
(br 51
(k 6 11 0x4949509a17c4784a9260b60cc7d80e86523c09c1947e8960e42e84a8ae39c9b0630248ae09c31936468da07a1344a8570571b40a61a4b70c62548d02da2a4842f92623c71)
x88_h44_3_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_79 : ClosedState 87 238 (0x8010000000000000000000, 0x40000000000000007fc90dfaa0100000000000) :=
(br 58
(k 8 16 0x218631270228ae258531270ca2f8631840cc2289508612a2586909518c670168a618c254448863681f8268962460cc224fb13c24a12c6511c08f10c6e92a3181f84b0c611a2784d1544543184b1b43dc1680f22611e218950650a64684788e1545712511207e1a4950da13c2b8b60a630c8e83312521a104550ae2e82585708e14c3282987116c6122c07112a8a8490c21b45304505311e348ce06722a0c44588e0d43087116c2f85d82991617c22c2685f16c4f0388b640c1e86708b1846507106914c2f86518c9304a91511e318478ae12a2e84a89611e348228928694840d223a4e15c1a41a8be2d82d85312617c3341b8c63082243890d09a4584585716c2f86304d24c55047893454138468c62546712506a18c3645f0ff0ae1346711e0d24982544922c19c531230ba24c551b49b)
x88_h44_3_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3_80 : ClosedState 87 238 (0x8010000000000000000000, 0x40000000000000007fc90deaa0100000000000) :=
(br 60
(k 8 15 0x750c2254328370289260cc1182e8331f62584783497e3ec3ec2a88e4589e0410661261a46504d1262591e06124c458308d21161d84b254570930610ba1b42091e11e24c24c6119423c1949308f134208ae1160da2582306e10422c552545302791624c2b9251c40ae4a84110b0960a48f0351151163281891e0ca3085d24c1262590f08211e2a89a0930ca1d4690460ca254550822989288b1c45b10722a1942b80ec2492a194389263188787985711c2d88781c87614c2586d86616c8f17c0cc2981487109a1944b0b60d211e868cf04a91e1344b04d08e308710ba1949319c1c4208650651d43343a9a206e116278531030724843a8be1663392a03517c2984f0d2868958711250be23d210ca09609c9288f0661c44d0348be23c29a1a3688a8cd07e0da1842685d07e2d87e86507e3183085d19c0ba2a86906616c4f24c9b)
x88_h44_3_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_3 : ClosedState 87 238 (0x8010000000000000000000, 0x400000000000000077c0000000000000000000) :=
(br 83
(br 77
(k 8 19 0x234268de0b21943082a8652245d8851cc0a23989118c1cc2d86703918c7d08d1fa134488448e618c2147d1a40e6278d920218c6b0bf2322ec6e8630fa1cc378d307d1346d0951ba0662543f09a1bc7f0188fe0f42246706f112254551211843689307f1cc19c368731f417c911c4089115150b209c1243f861254254630f31b4750450e244c2d83491a1342344a8ae18c244368de0fe254751dc0fa608298610aa6785103492a1342e8be1943a8678da3ac3ac8691a0a61cc7990a3c81d4429a20de8984d0e20ce46c878c61e44543888509a3e88191a3d8144331920f44880f83d1f42fc4712a1fa1b4388ca2421b4488de1e481)
(br 63
(k 8 24 0x13410e4684d0d308216c951841842c84512a3380746706a184438aa11e1342883307a0c22d89518c424254670b62e8134318591121742712a11c45c1a8b612a2a8be07a0960ec4702a08a0f8188aa1446d11307a154730188c611c1984308708718c5b0e63e82484522a23210c318be3481991d1a63242381986716c849131ac1b41f4878550da8a88702c8fa1243085d07a1589292a3784682b08611a21c61092144399091a6428224eb03d20e5f90508e3240742c8311bc710711921233c43889a06a1a4398c63b82685305908a1545b0660660f41545b0c2318730351ec18c771090b60cc398d208a1bc851d4304478478920661c42d0a61ac3a47b0690aa2f8f21aa0be8a8450ba4141143b8ea1a20bc4390a4886a8d301f48c22447122087474368de1e481)
(br 64
(k 8 18 0x2487505104925c908e60fa104238910ca2fc6703086d10a32819a3a10a244470a23588e8892161346a8bd1bc3dc358bf07525c6301f92e054244331121bc2883789319425c488c62f818c2f9ee19c24c31a26075194898331ac8f07d0e61bc950e510a13c8e8244490ca358750ba09618c3992a3b817c3a8630e64b84b87d19c1ac6d1c40aa6190b08224c318730c90c63b8911e41243943e8670f22f8f61aa1f4428950850861cc378428f27184904924487)
x88_h44_3_7)))
(br 75
(br 64
x88_h44_3_10
(br 62
(k 8 19 0x14c1784306b0a60cc2191232c3883791a09e19c4986f1d4484358930e21b47902b1dc32c3a86b1cc1220ec5708919c3781b44709e3583585308e0ec7307308e47a4a21e1c43b84f0771bc39809c8924213c3884d0d61dc2b0650e61c4359269186181305a0ea0f22b859234494468430d62384687216e47c46843154234368e22f81bc931e211209a2787714c3983f446a521d8498399ca388908530764883b8550e2358ba1fa1bc344370a645c0768c83d0a2124328731540782985f06e1448d02f966134688e2112478478f608e3b8b61120be36c930858470aa448910724040844889a1dc2446d1ac34c430a608614c358794841dc7b2142243783307e10c468248ae14c338358468330a6598bd4949184f022446a521d83304610c2d8531644a4918da1ec87)
(br 61
(k 7 10 0x2e48f0d50de14c7106f0e218c770650aa1d46b08884d23c36c368631ac1b42786f0b218c7106f04b1947749c2e46586f06109a3b86684d1ac1dc368610ae1ac710710d61549348c1265f81d0d10c61b46b1011a22c8688451dc85)
(br 60
(k 7 17 0x4d1a23fc8581b4490d42091e2563447710b0530d41a487855122268411ac1aa9082f0e615c1bc6b1c403e0e4dd10a15c4586b0ee1b4388751941dc358d105d11a388c617a15c23c410711342f42b8711943b8318410e2358c20821343288884710a9082b8f70721343a8da0e2358be0ca1042686b0610ba5f87124c0ca5982a86511a3886586513487)
(br 59
(k 7 15 0x4343a83d0369ea1d4cf06903484b0ad231341a82351124618c65035a2624e0acd10a60d6318298631346f02348b1bc298631c41b42346506a3982242c86d0a61c46f0ca0ea134328c62f82344d08d19447c6306a1fa18c3888d1bc5d0f503d0ba1d42248d1bc45c3a86b1941bc3516c36c8c9010354442f8688530c63782686d1c4910688632161ac6f06109a234218530d68688681e0d61a8868611661ac17c6319485)
x88_h44_3_15)))))
(br 63
(br 66
(k 8 24 0x12409a2582b0660d41d86f1842a8530c118c124570ce0923980c44885118c198430ce0ec238218631a424c730a63e818c4983d0a61f5230c10a618c2592a2c810c3d85608e474451ac42c3183512322a45d251dc2423a44746b0ee24c3e8520542443307a0aa2385117c2c43985302b0664a8768751643b84b1250d2154298930962f807c23a4633c378871ac5d09507608a3583588e0c21d4288bf17c3b9020de09a1652524221c8d0378d60cc4443b8e6344218148510de0ec3982f8a69091d0451ec891211a248c0dc1ac218733d47e9121a48f88e859061484550448be1f42487514c9b)
(br 64
x88_h44_3_16
(br 68
(k 8 22 0x860663347305505508e5886d0d21846084b1a20cc09c1d8451ec2183d8a64783d88d0fa3ac3783982b0de09c1144b04b17c3d8429083781e8f644c1984347412c1583307610c3982488e14c8702287d47c8585d0ee19207c198da0862a81c45103e0cc3792a0872d437a3a3581bc2385f0ae39823037a4a3444b0860a21bc0f8d61ec2545307b08608a9285321c590f50ce0fa2f86e87d1ea0cc2b91e09617c3887b09a1bd1d12a04d12a8e8c905912a3583b08e14c8716c0952e43687a0d61842e8450f65f90f2120541b43087b0cc124550d212a3340f9090662888c8d10aa238269272562545b04303e11c848531640961181707611c0886b1bc8b05f0de0721bc4707b0b28a81706e92a1f42709520e1143685d0fa1b8898410ba12c570270b20ae1bc6d04a2546709504b3f48387d1544ac124954149b)
(br 77
(k 8 22 0x1f422c2a8938a204e2282a89608b0ac5309a15c710838371c46b1210d60841e8938550de258da0920922a86d1a4254638710950de1a429a560c409c4aa42032938258931b4750690fa09a388ee04e4ac0c92704908a1a51b0690de1f43b8a20d449c1bc2aa42368f20921341e8550d21d41d4348551147b03a88b4ac1d445a420ee38c73a4e04e11c188751162a92204b2e47284a8cd49c188490ea1dc670389ee47c1d83109a1d44345c8c1092144950690de3681b87101e3b82552309a1b4229210aa4148b1841b44a8388951e61160f44889548c350350821c44a85715424c388d22f82291506a0ea138388ee1d24581888b0ee2884a8571262f8498571e642c3491f0531bc6d1742547191707201c09c4a8490931b47504a86d1d45f09a22a434078ee21a23c3a86d23a308678c922c59)
(br 67
(k 7 13 0xde22a24c1d8471b40422384d0490e6178411841249384d0820ec238aa0c219c768d50e6144530f302f134208470ce14c5d0254610ba1a42b0bf116228d6062196959270f615c6a8848691cc33c2685d2e431d231c40ba888470a6234358d100b12614c2085720e11a3192a0c23342688b1c45908d02d38c33c4699619e0bc6b0ba11c1742388d14c7d)
(br 70
(k 8 18 0xf212c5d84505e10c2087307914c2e41f8c618615c48c8b86918c3d83086336c8582187b1048f0530e6172288630b90c623c570823b88286f0c622c7883189523c18c458571dc4d03a8770ae298690861220de10c808914ac6302a91e484731f409a4a82f11d0863e88892102614c8f04d11e18c771643ac3c89191608f18c4324a23222c5306912c2fc7b0918330821ec4a91e3982a9110d23684787b022074208691840c28888f1641d49287d0c64886717c3a44847312111e298748c60e612c430cb1d2458ba07d32c7182f09509a12a1348b1dc238ed12114c32c6e8951641ec1cc88a4a2f88890b0ae18c3d91723c5b)
(br 45
(k 8 20 0x107077444188f211e11e1e4550de10c758fa0951543b88b0722384983f082144104790431545307908f1542389a0511f41c8550951bc6b0cb16e23c6e8eb2460c42548b0ee41c710378461cc2382984308e3e84a88b1c4084771d42fc4985304512631c8f0d60e219c37a2a07a19c6307d1dc23c358951344843989308e0fa298ea1e21ac2583b8a2458b211d1f41441a8730fa3b84101c8ee2685f8e222a304471230e639c530c10de3585b8d10923ac1a91e2e80cc950ee16400c6188f0661c82c88a04e464618331d41d42c83912c1643a87124c164389162f88f82103b86a1344a84b144084478be1161c4114458b20f4268410ec48c358de30822c710bd07a134590dd17c7b01a8fa0722286d88b1742a83b85f1d49102a91e3b41542c8451ac2388b84511e2f823c7e9e24643c86f1f469)
x88_h44_3_22)))))))
(br 64
x88_h44_3_29
(br 67
(br 68
x88_h44_3_30
(br 62
(k 7 17 0x3e0ac668fd0920771ac498590f68484309e04615d210330761241246b1a6135250318431261ec3d19e0843b82f0933240f68a893164238da03507615c9305d06a1dc6306609e298f21720e42187b0850ca3ec67a46242464318710a6468688f1174671110621ec218791962342149588e1742144686a2a82c83b89508e368194b907b234670671e45b)
(br 61
(k 8 17 0x15436815c8b0924ac650690da4ac948571c41a84592b104234288678ca23c22c5708a2683988d19e114388a61760e21952b164056428428aa1b4044258451c20c4671ac1ac1acc92223b4388228da11a34c2889e3b8094178e21162b8410368e21a412c650ae268388a63c89491d06a23c3686b0b21ba23d1108f3fc23c4d04f11e1544b02b1c4234ed18432c1843691e1643881344f1dc0d46b0a6084164388210ce34a4608b1942083089124e4ac7708608a10c4d0b214c5b)
(br 44
(k 8 19 0x3708a19424c6d0dd17a4881f83688e1dc198530ae1e81b46b07a15c2385308b1dc430698471b41948b0911dc4f08b0da24c22c6f1240ba8a89308a25415c45895124328e609e3ec678378960da2388986b0ca398aa116114238238d20952c473073116328458ee0ca154459222d8328950911342a86d0e61161b40f8471c422c3287711412a368370aa498c2069254268458ba0d21dc268b60622a81b8551846305f83b09613c2b92a0fc054228aa14c24c1d8d62421342b8930aa318918ee12a48c948631a41a4358630ee488278630ee3090a09510a1a4329720ca6781c8cf21a1542d08a1a224c318ba0d23987112107a308ce1224247e8298611c4908690ee19c0ae348550a61dc8502f0721843ba1e4681949109a1544a8398b619c1546109312a3685e8910ba19d0f0672348f)
x88_h44_3_37))))
(br 72
x88_h44_3_41
(br 66
x88_h44_3_49
(br 61
x88_h44_3_54
(br 44
x88_h44_3_58
(br 62
x88_h44_3_59
(br 59
x88_h44_3_64
(br 57
x88_h44_3_73
(br 55
x88_h44_3_75
(br 53
x88_h44_3_76
x88_h44_3_80))))))))))))))


/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp


private lemma fact_lor0 {f : ℕ → Bool} {v : Bool} {a b : ℕ}
    (ha : Fact 238 f v 0 a) (hb : Fact 238 f v 0 b) :
    Fact 238 f v 0 (Nat.lor a b) := by
  intro x hx h
  have h' : Bit (Nat.lor a b) x := by simpa [AtBit] using h
  rcases bit_or.mp h' with h1 | h2
  · exact ha x hx (by simpa [AtBit] using h1)
  · exact hb x hx (by simpa [AtBit] using h2)

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ ⟨he1, he2, he3⟩ h3 h16
  have hxq : x = 87 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 87 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, by omega, fun z hz => ?_⟩
      have h := hs (z + 1) (by omega) (by omega)
      change decide (c (z + 1) = 0) = decide (c (237 - z + 1) = 0)
      rw [show 237 - z + 1 = 239 - (z + 1) by omega, h]
  have hfr : Fact 238 (cells c) true 0 0x8010000000000000000000 := by
    rw [show (0x8010000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 76)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true he3))
  have hfb : Fact 238 (cells c) false 0 0x400000000000000077c0000000000000000000 := by
    rw [show (0x400000000000000077c0000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 78)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))) (single_fact (decide_eq_false (by rw [he1]; exact h01)))) (single_fact (decide_eq_false (by rw [he2]; exact h01)))
  exact x88_h44_3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3.result

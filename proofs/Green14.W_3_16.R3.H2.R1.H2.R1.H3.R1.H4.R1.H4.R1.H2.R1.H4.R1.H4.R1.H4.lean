import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4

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
private theorem x88_h44_4_0 : ClosedState 87 238 (0x8820000000000000000000, 0x400000000000000077d5050000000000000000) :=
(br 70
(k 8 18 0x2e419d2304b8ea106134630ce1ec368650fa24819d13176134278490da16c890458ea19413c670da18c2d8a20be2243f46f87525c1bc2487d19c19c5b07a1263683685f0ca20c8b1641bc3e86d0f6224338971842c422c36889164308ba1163a44b81f8971f48f80f43f12e2c8e22560920e5230a205a364288571643882c92b2061c4651dc37c6d8490ba1b6388e91e624c6908684587e14416c3789718c3a87d02c2c822c530ce1744b88e12e3346c85a22e454378930c648c3a8971a479)
(k 8 15 0x2363d85b0ee0b24187f0e51841448b09707f12e1ecbd12624620c4b9620e21fc3d86d053164698630631dc41818c4b91620c3f96a958ea02719e0fc1244189718cb10de19e2c46585d0fe20c4b8ea08a0d41e8550ba18a328678da0da3a8f609a1d41d4550750a22e83a8ca1b4931e40f61a51317618c1a4710f205944c3188986b1c44b83386d11625c6947c32c2e8398e21e52b02c8c92f458833cb118c324318731ed1b02d8710b23787508a06a124388d20ea2e8fe0392263982d8731841246d0f2498fa0ae24e11416c228fa1941343c8da378268550ca1e43687d24c44c338471d41628d8670e2134498d20ea1643683287506613c2c97a21e498ba19214419c690ba24c610228fe1341fc590370fe134550451c4308791ec89))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_1 : ClosedState 87 238 (0x8820000000000000000000, 0x400000000000000077d4050000000000000000) :=
(br 72
(k 7 18 0xb61542983c8ca11a12c2983c9262e8570be1841e42f8ce1ac3881e85d0621f44682f84e1761d8de11a11a3c8288de1743e8248ce1c422c388d63186582b8c63a812660a361244685d08d19c388d221a1f4458868be1ac3a8da19e124288570d218c12c358ce1d4388ee1924443a87120e3547f)
x88_h44_4_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_2 : ClosedState 87 238 (0x8820000000000000000000, 0x400000000000000077d0050000000000000000) :=
(br 74
(k 8 18 0x25609615c3e8368c219425c7104b0e23385b0d512e3b91a0ce2341f8530971c43582d87d0aa0d4770f23180d47311a1e4448530ce0f21f4448da21e1e41cc3c8fa164710712261e46b079194930550c216c368670ee1ac398798490b23e80180f24c5d0c712e2c4398ff1151124982e871112328d20ee4343587d2440d42e82285b224468630fa0ba3b8308e20b23c82f922378398df08d0f2224670890f2244530ba112244711263a83783797a1d47f)
x88_h44_4_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_3 : ClosedState 87 238 (0x8820000000000000000000, 0x400000000000000077d0040000000000000000) :=
(br 64
(k 8 24 0x4f1960963cc3109110c134488650fa04a2187e0fa1dc358561161e86f8f31541a43582e08d18c3e8690d6248468910fa3fc358f31743d82b8268be1043186b06312425c7b0ff0d62e8da1821ec18c4685909a248468ba3083182685606618c4903d0fa1447b03d1062e8e60451242f81f49707a1549102b08a398268631841ec6d1bc0fa4587311f0fa2a85e85111a2e8651230d6368e211647c489130e245c918ea0ea17c2e88d0910ba3680f90906614473073122309260630de469170491e63687e86b1ec1345d0cf22e1ec651e417c3988b1ea09a1c42e8da0923a82487b1848904b0de0f43b8570c62220d42e9221cc3cc158710e62a89311a1ce25c468f22360e62444689212e2e8c24a84751f22e1341243c86f2541bc1f8ca1443cc3c8ba0e23a8358751b47f)
x88_h44_4_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_4 : ClosedState 87 238 (0x8820000000000000000000, 0x400000000000000077d0000000000000000000) :=
(br 66
(k 7 14 0x798590399a20e614441a163f41448a8e21e413432871106369260490be2c86123221620c890cd20a3982e8f23d8858150fa25c178df0f64843c8d20660d66289117a0b20dc2686d08a4985e8e63a81445f08e1fc42423a4634c34c329261a43c83c8e6408229230061065d8611fa202464748e21b60f6499171e42e45d8791a48d)
x88_h44_4_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_5 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f2590080000000000000) :=
(br 58
(k 7 18 0x570b613c318350631c43492e1e618c388488a61a425ccb1dc464388d617a33c670490410c20e4530d20c21a46706a398489190d224a0d4610cb0c2104731e430c39c8b8f31cc3091e19e0d4258390ee1cc5f0bf0be18c3c8e30d623c3984588f104298348ca2c8948790b23f88f92b02b12424451008a36244610e21645d)
(k 8 16 0x6b88b0fa07125c3e91e11e2c82d88b0e2164514ac0e25e82483685b1c41a8e617a0c2298fe1fe0d429871236358670610ca1c43e8551dc3042a8490c2164328710d61b48f0278790da619221161b44887911b06a1c47725c630198570ca358671161f430c7908b0c61e47304b04719c1e46b1161cc610e906a0a23a4318a617a0542883319c388ee10a1ac619221050ca1e4730911848f1a41cc458710ee1fc4787d07d19c1cc5912223e288328670ee1cc2d86b0b213cbd0478e60fa3386d0d61c40f42a87f1dc458458712446301f44597a8f8910e21221dc6306a0e22a92e24a1228c83b87d1162445f0e641412e4288f1161dc651a45d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_6 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f2590000000000000000) :=
(br 55
(k 6 12 0x1c8269050ce308388d203d1348587103d0c2318ee0620e41ac2d8e2104348670b23e8338591e432c3c86321e17c910cd1130e2174c31623f81fd1b19a1b4236608c21643048a86b06a3c82b86524475)
x88_h44_4_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_7 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f2510000000000000000) :=
(br 67
(k 7 21 0xe20a22fc328d30ac2284f02388a3481142e86b0d207c1e8948ca0283311e1042890d15449c4591316c0565f84502388a348174050822a8478a21946985b1841a4428650e21d41584788a364910330b3186608711f4368248e904918c124730224241b4309b220e10411c2d88a194591fc0da1fc4287a3348987c8962441b43f8911d43341990f1646f)
x88_h44_4_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_8 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f2110000000000000000) :=
(br 70
(k 7 15 0x21c21c6f85d0ce12e47a5614408621c379b211621d2909605b0da2f88714c319191d23883388f0458d91c45f08b31c69031206154368d90d211e18c378870da25c748e22c823c2d8e20be368650ea1bc3387f0788e2458691844a49085b1210c216d191210a62c87120218c07e3886322c79)
x88_h44_4_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_9 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f2100000000000000000) :=
(br 64
(k 8 17 0x2ec5f0b3122378770ce0be0aa184488de1dc3cc488ce2581442b0be2063783b8c21d219c2887125c25c6518c06a17c3e8660f40f82f88511c2d46f02586f41c971cc0f4429270bf184124910911bc288652324389085905f0664886185d0fa18c6107d19c398d60d21c43186586b2d41ac3389734c238510671223291e252252164970330c6338318c21a61bc308e63a81d87311107e0d46303f1ac1948f1e43f43f4730bf21c0ec1f86339c4789103f11e2682a8671747f03b06748417c3785d0e28c8630389e24547386312c8d)
x88_h44_4_8)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_10 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f2000000000000000000) :=
(br 68
(k 7 14 0x9581c82b17a23a14c7105f1862390b1bc0b614c258de1e60d4388ee17c3391a24a10a2982986a1223883f08d19c690f302b0663785f0ee116298298e621a338ea0650ec5f83887714446c750ce2345d01ccbd1623788d06f11a2e8fe03b0864b8378c20491543785f19c0ec258fe08215c5f84d1cc25c2f8770e6349020863042047103507e1c44b0570da3983489114c1fc488ba0ba1e21ccc116c87)
x88_h44_4_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_11 : ClosedState 87 238 (0x8804000000000000000000, 0x400000000000000077f0000000000000000000) :=
(br 73
(k 8 19 0x12c6907d164388348a21742fc2c8ca0fa1c42e82889617e2c8288d21948b12709610a2e83515422c8d0388650d611c2e9162d86b88b0850fa204cf0d70721a44586217446840a4e21216c458b2308194288592144688107111a348ce0610cc2144788e09e0cc1e86b0960f83885d0c20d45b05f19473013cf33a46690f08d2fc1f51304119c1f4468b23c82143d20e0871c41a83f12c6b8590a60c22145d08d1a63391207a3cc2782782890e2581545b0e2234698b21ac338da20e2264143f06a14c2e86b8e21641543485b0b2338de06746c4580ce87a3622ccd01885d46c338b61b40b61ad1b1163983488d45475)
x88_h44_4_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_12 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f49c85c0000000000000) :=
(br 59
(k 6 12 0x10616c2f8650c30a6338390332040814941999e2889282a86509a2486e84d19c1248d0a60fa1945f18c0ec2342f86518c3b4510330be4089604f2362488d86a14c5708d0d50a68b9290b21ac2342285519c69)
(k 8 18 0x1822042387d21e0651344900cc159021f44984919420c6122c2984584904584d174328fa2b824c2e8611f45b0498ca10215c3042e8350ca4981949311a4b8fa2f81643084d0fc1c81948b06617c2690221613417d291760fa2c45b17417c5102490214c4b0408ba14c571ac0860ec1984b1260dc810a220c268571130a612c8d07d16c6702a8830a22788d0289161942e88314c194498ae04f46c298511ac22c468b608e2c43586517c24c6e8510ba1f424c8d00e338248b1102234971e40921748b0590a21142a88111a11a2d9060a61744184692e3c82786e8f22049308312e234408469163284588d0ed0ac2341d87e0347d0551ba1da2e82e89a09215c8d0fa3381342a85d4346e89303d1e422c7d1ac3442a85d0fa14c1949310b0ae3589717c630590a60811743088d08e418279260ba1e4278b611a22c498c609e1142e84d19c0cc4685925c358468dd17c69))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_13 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f49c8540000000000000) :=
(br 55
(k 6 13 0x20c498530ba6886d9761061ad130f30a61441acc92163b87d02712e17c3ea420a21f43385d1262345b08d0ca0ca1e8610aa1822e82e8a21261443b85b1f4630cf0c530479)
x88_h44_4_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_14 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f49c8140000000000000) :=
(br 58
(k 7 14 0x4b08d14c3042b84685114c8885d22c4446b02085d1ac2988d17c174359110be19c5b04b0360cc3382306716c3588485614c770c10a6174234670ee1ac2346918c11a2987909218c2e85b04b0b6338de0ce1a4474618533049311d081182144328ce0b68885a8ba15c97)
x88_h44_4_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_15 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f49c8100000000000000) :=
(br 54
(k 7 11 0x8306112e20c0d0358be0a63a9be08a22d0702f8ee06a3588303b87a3642d9168d84846f1161162d83e853116318408d625ccb0751161bc2f86b06f0be1ac4106b1061bc5917412c8883b1161168382d9be1b28d85d24c1d4222638d520e175151822268483a80e46c67)
x88_h44_4_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_16 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f4948100000000000000) :=
(br 67
(k 7 13 0x1ba164458658df1d46a83688b41c3546f04723409e1d46f85530418c4699641c6a8560aa0ea3288d0d42d4728dd09a2341142d87932c1e819511154278468430a2378a603d1943a8550ae0ea6e86a907234268921da0860ac1e8c61343084f0ea07924c2183921218c349160ea22c3186916c5d)
x88_h44_4_15)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_17 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f4848100000000000000) :=
(br 68
(k 6 12 0x1743ea4a25c08e458770be16c298ea24e0f21744188e42c6f1070aa1240cc29996438658c319221c3a8351a446c838690a61b43e9260531263a87d0ee42c3286d06d16c67)
x88_h44_4_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_18 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f4848000000000000000) :=
(br 56
(k 6 14 0x20c2d8670ee10e8788b04590e3284492623225c7507515c07e19c3501f45418c748df1aa1245705725c8d0598590d611d1d0c636812e2b8c703e4686d17c25c2342ba3a17e15c6f02f17c7d)
x88_h44_4_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_19 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f4808000000000000000) :=
(br 66
(k 8 20 0x961ea298204248861d41d8228750de1c44b03514c771290e22341b8ce0533b48688d15c2348684b05319c5f00f8470ca0cc810350821c47507115c348d612e4a4388d124c126238810b212e328710ee1661dc5f0f521611c388d61e83cc1d8510963b8570d60ee194358be126194468510723389a0ea1660dc6709718425c338d208624c6f08106216437857076358ba08a24c1141dc8c8a624c0581b0d63a8178450e22f8da12643c218490b112e2f86706f0e2358fa0de0de1c468a1e13c1bc4920c0ea0ea8c9090e41544090f1262c84908d1a487)
x88_h44_4_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_20 : ClosedState 87 238 (0x8801000000000000000000, 0x400000000000000077f4800000000000000000) :=
(br 63
(k 8 19 0x938aa1061dc3383523414c208350aa2284584589219c650530c61fe234cb1d41d419c650de2044a48d1e41ac2a86e86b0a2184530ca234870351021244382487519c4d0469061ac2345309a1ce18c7a8ca1d45d04587e1da2046312509c204288690ba0fc268960c63784685318a4387688b1245904684e1d41743a88d12c174630ca2f8938318671940c6658ea1542685d07a184468b60f30ce4687505b0ee22c418f31141d45d05d0ce3186f1f409c2f8430591440dc4391a08617d1d0870b4124ed0871722687d2141ba3486f10e4485a8890ba1f471)
x88_h44_4_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_21 : ClosedState 87 238 (0x8800008000000000000000, 0x400000000000000077f5050000000000000000) :=
(br 70
(k 8 18 0x4ac17c2a87b224268448411f445c6c88907e1342247d1441343e90f206144448921e61b41381d8531bc3187b09648c2f8b208f1b21f4f309241c448c2082144588718891845c90e06d16223c590120e412c3d8871442d84109208a188448c22e80ea78a2a4042f8d21720ac40c898831240d47985d16430818c4910e0fc6922c1b222c310f70fa22449047154116819150b236883889184650c71720b614c458410a22480283d0491645d02707e14c2d91e0921646305b0a623c2886308f184671e430c1f4649e612c1241a8c718c22c4d06319477)
(k 8 15 0x17a1640f4194b524e3a80f4268551ec134338331d4228690ba3c80cc7507607616c690b21821a45c8c611439c618ba3e8618450d21743d8da0918350491547b1e43e80dc3585f1e43e83e8da0fa1f8d212c1f45d0b91621243285883f2561747d18c194298470b519617438a4e04b14c418634ac18c7d1d48b0388328732d41e8348388652c5271d414c328238710a606a32a4638c0922c85308e0a638a563c81a8d51961c4248268711162e8fa4383ac2a8bf06a1341941a84d19c208f619a41c3691f0fa2e80d47b02709a3883d8ba19c1983d91e1ae1f8d203509a668bd0ba1b48f89604e1143681e85d06a8f88d8350ba6b81e84d0ba09c228e211c2c819cc10ba3e8de03f0348d86085607a1344903108a1b47104114c0f45d21c89))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_22 : ClosedState 87 238 (0x8800008000000000000000, 0x400000000000000077f5040000000000000000) :=
(br 64
(k 7 18 0x551fa1342e8164478aa0f42685d22c07b09c5f0c2174318318f31a48d04711e3fc6701a91e22c7385f09a3681585d04723c3383d91a3283d9191ea06a1344b1ce4482185907618c258691123782883d0ca11c378e2089096368411aa0c20f4350b309a2242b08b1c4154490630961641e8ba438388490ba1341b4891cc18c7708f1860ac598630661cc75)
x88_h44_4_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_23 : ClosedState 87 238 (0x8800008000000000000000, 0x400000000000000077f5000000000000000000) :=
(br 66
(k 7 14 0x42c9182a8611c4114918d61ec0ac53055076268288b21942e4389231f418620c750b10721242c861174408418d247810c198db17439c198831a41b42c8961da134738f51bc2fc2085106e1347b2243b890851102102248590c21a48d)
x88_h44_4_22)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_24 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5cba100000000000000) :=
(br 59
(k 6 10 0x428ae02d0b6698390a63785888b0aa30c19c5b1740a25885e8511bc4b02a8a60d40f4458ba3488c85511616c338330d214c75)
(k 8 16 0x33809a4289715d2b07d04b0e50f2328530791640dc5f0791848503f0ae1342a86519c9306989a1143e87922604b0a6648bd0c124c0f03510a0ac2483910c3088f8248fa1941a81c851214471bc46c8983787332c1da1bc471f24282a8510ca06612c570b608e0ac2d8931bc49011c850aa498570a229824c6789e0e6188498c123225d1f19c7501648524c3a8278970411846f04b97a2ec1bd212320b2498ce0ce1844b1190aa1845303398241c5b1210ea12c3c85317c1d44b8550fa458ba0e642c9087d09e0dc2b8258930de1a83787e12e1544988b14c49c4281a8de1262683f03b1f4670bb16230c2986092622c5d0670d308e8d8b608b0fc29822c852363045d17c6912103f10c298298ce08a15c658e612c32c5b06903b0f216c6f0a60a6398be10a16c6092622211c9085b25c45825c7508b1a42d85d0be24c15c2e8930ca25c67154174458d31846d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_25 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5cb8100000000000000) :=
(br 61
(k 7 17 0x19a0878414ac2b24e114e105119e15c1442d8ce0ce1dc2b96a05a144348348b63281580d09219c750ba21409a0fc8b0620ec638428b216c3b8451f416c228790b24980541e91631c3c85b0ee0ec2285917c5505503516ced04502d9163b43c885076114552321dc858720bf086428178570a2398198ce0731248383516cef)
x88_h44_4_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_26 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5c98100000000000000) :=
(br 65
(k 7 17 0x6f1261a88f9251e61823486f0ea24c5d04f08e1643984509614424c258ca1541946903908e3790a2323bc2e84b0471a42ec750a21844585514c22c6b87510d0de1b4851e649c7481b82d0961a40788b0aa2987e0f311616c750b10aa2e83307e1141d46e88b12c308510de248498b10d21664846f1191621bc288690fc1442e8ca338708430370b219416869082338428aa24a308228921821845b11b1e47b)
x88_h44_4_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_27 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5c98000000000000000) :=
(br 56
(k 7 15 0x1dc13c3399a23220d1d04716c7503f0ee3341791d1ec0ac3c82590519e6691d1bc4542784307516c3988e8ce2b8328270ae0bc1165e87e13c16c6f1a44541bc9497a04e38422a3a49814c278510d215ccd25c0f4328450aa13c12c3d8931d45f08b0d108e2d8728c225c5d01f83924c2289191f1746d)
x88_h44_4_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_28 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5898000000000000000) :=
(br 70
(k 6 12 0x8a8491213a479814c790b61b47712e0bb0ca15c5309616c671260de1dc2185b0be24c11c670963888a84906e18e164288ce10c9085b0961947b0218f616c3389312e30883)
x88_h44_4_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_29 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5888000000000000000) :=
(br 64
(k 7 17 0x24c474388490ba234830bf0e23a45711d1da23422c5712c0ae8c84109615424c6d0d22f43e84919c1261f8458ba32c24c7108b12433c328ce11a1343386512c5f10d04e24e1142685515c32c7d0c23984984b10615c3981989319c12c5f1d419c2181f89e0ce4b8898830ac1345d89212e388138971846f1271f207d1cc8d83117c0ca5e90d0fa4581588b184248f6196124338710831d41445d11123477)
x88_h44_4_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_30 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5088000000000000000) :=
(br 71
(k 7 18 0x24e1c43286d0850da7282f03943c134328ce1f61f4591ae498208670da1c414c2d8672c4498ba02c85b1cc930ae17415c650c20ca3389608b1f42b8530da0ae12c6712611614c498ba3a816c7d0850ec1346708b1b416c309150da498d212e0a610d2122215c194670b61ee25861234184468650f21441d86906516c16c3988b1f440c308ae3d87d85a86115c2783089612e1946710d16a22c1845709624c5f03297a34c468d239481)
x88_h44_4_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_31 : ClosedState 87 238 (0x8800100000000000000000, 0x400000000000000077f5008000000000000000) :=
(br 67
(k 8 18 0x831a4278650ae14446c7883f2420dc278f206521a939130ba1d4468aa0f609c3981385d0b2609191192063b8468a60a61ec6908d0fc2342e8aa0822344f1842228c83503d0fc3041f8aa1a446c238a62422e8b603f046124418f225646c1a88a11a1545d0791c46d0570571543082986916c16c208710863691e1c21540b2154730d21943687923c43c218e21749303f0f632c6082e86d1961dc551f41f4106228930960f46d0e51cc4844784b18481)
x88_h44_4_30)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_32 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f59f9800000000000000) :=
(br 52
(k 5 10 0xfc2e8fa1d43692503a8590fa2f92e0db0c24590b24c4843086d19c4846f)
(k 8 17 0x5f1260fa0ea1b4df02986f2e4394ac1543e85886309a1943a92e12e0ec238651b42c4788ce22648c1346308e1943e91624824c7505b1bc328649131ec4ac9188b1b4411051b219424c328630ae17c238da1ae0f48c8b60450fc4f0de0be1263287b0b615c2786305f1b48c92e06d314908b90c624c8c8ce38824c4b8e20fa11c3d8be03f12e3889e15422c4b85518c328498971d41c43184f19c12e389230aa11c6d1440dc3685b1211bc498498aa1aa41c970710f625c498c624225c3887d19c4841285b0a61d4158490aa458c205b1ec49c4b83d09e3789302b92e328908530b624c4b8c20b625c498e21b40924b9030750c20d43e8aa1ec5f0970de184630550fa1ba24c972420fa2386d07b17c328ce0ea0f42f8610c61946c8278531c4369162c89487d07d222484b909706a13c5903e962458828310de16c710e91845d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_33 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f59f8800000000000000) :=
(br 60
(k 7 15 0x7d23e12616c3d82b85b1342c8aa21e1543e86a0b21f42385b0ec0a24585b13c0ec0e85907e07e0f42c9162f81d43e9963781f42e8531546191907e1bc631230fa4640d42783b0fa2f8ce07b32c2392e0630be1343e83f0ba458930de25c69)
x88_h44_4_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_34 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f59f8000000000000000) :=
(br 59
(k 7 14 0x7d2462e4972061e41e42e8410e28c83887d0de1e42b89e2460923e84d06a0c42083e8a217e2c8aa01b04e1bc4b88b48c8c8da2424641b51712b1f40d42c8510e2318ce05548c858310571642887112c45c2688b04d1162484b88b0d43e85d0ce12e3886f1a40920c49711602e0ac1a8aa08a1646d0b119c65)
x88_h44_4_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_35 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f59b8000000000000000) :=
(br 66
(k 7 18 0x30c410a20d4858470772461442f8671161ec2489a08a4989190b19425c8285504111c4242184912e15445a565c8e91210921dc0fc8b0860ea2f84b03124c8c8e212e0fc778588471d22f4551e411c328b20a612e464710971e4134328aa308498459d21e42f86f1e219c69)
x88_h44_4_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_36 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f59a8000000000000000) :=
(br 64
(k 8 20 0x761b43884308a86110a3d833086212124308fd0da498f705925c5f04586d0c2058ae08522c3687112e278278278b23dc2f8931941263cc5f0458aa0ec5711c07110a458ca0e22785d08b1263087884987b1845f12c24c248458f20f63089709e318228790b211c2b88c8931c42fc651210c63e8ce0c625c0fa908ce3a4498d210a0c2104388670ca17c7b1210ec1584309e08e1c43d04d08e1141247112c444388c60f619c849210c62c8de0d30c658815a260fa7b9210631e477)
x88_h44_4_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_37 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f5988000000000000000) :=
(br 65
(k 7 13 0x2e83e86937d2711920a102348da01f8e2194349ce102258408590921a46307d1748b0750920b61b4208f6354458530ba2a81247b0590ca2988b01f116388588ba308958e30eb0d42883b0810374849382d0fa3d8248da16c6705887e0e28c8458d215485)
x88_h44_4_36)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_38 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f5188000000000000000) :=
(br 71
(k 8 20 0x1c41983b0961ec204630a609613c5d0810e22c8128ca1a41a4388631d40e218c1286525c2983d0d22d8418908971ec318650ea1a4551262460141645506e17c828691b430c1383d1063644b83b0d305a4084b8408b22a84b8d23084842d8fa24c268830831211a430a2e23224c7111f1263a86d057126328ce06d17c2a8248ae0e21b4590ba21216465117186338409190a6308692140a6174338414640be16c7d09a0d41d4e705a2a83f0930b61ec228da232408908411020cc2d8931a479)
x88_h44_4_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_39 : ClosedState 87 238 (0x8800400000000000000000, 0x400000000000000077f5108000000000000000) :=
(br 67
(k 6 14 0x2b08b1b24844508f21a144348aa20622c348458570ba2a8c21214a41a4198530aa2886d21a1d21d89088b0d23185b10d0b63d81f8691b216c8f1e40ee13c3687b4642a822c791a485)
x88_h44_4_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_40 : ClosedState 87 238 (0x8800040000000000000000, 0x400000000000000077f5dac200000000000000) :=
(br 55
(k 6 13 0x921d4208650be0f22683d05f0821e43a99a2461943380f0aa2e82f8450f6368708551a4388248672520aa2283383d0be25c710f21d493)
(k 8 17 0x931540f64b84b02692625c288a609613c471741d4238970510ae2040bc1e92e1d47917c4143a82f87525c0cc1d4970a21e4930970971e44088e3082d42881a92606a4b8a60ae06a4989717c691230228ea3946b84b24c0929583da4607a3c86925c09a4b84521622c5d0248690f24b8c235838c1d835102134970930c21a21343492e0d23d96a0460dc2a88092e24c790970d211c3c8be0f225c4587a0f624c24c691445903c8be1243d86b07b0ba12c2885711d0ae349161ca0bc258258b2498ca0390f6358470a608115c1f8b21021a82f8ca0f61644d0d10390820f42c89a1443283711906e1a47924c6705f0a21943c808c7905f194289260cd0c2498430a64b8498971ac2f41784f23a338e20be1ec0cc3d8ea0ea1386507b14406c2a8ba1c61441e8650f20f22e9163b82f8510ca2322561d45f25c4986285f06a0f42c8471a46d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_41 : ClosedState 87 238 (0x8800040000000000000000, 0x400000000000000077f5da8200000000000000) :=
(br 62
(k 6 10 0x25c618f60f21640b42f0971c4930329262883d88a0f62c43946b9262e85e83d92e0f24a42f83724c228498671c4690791660ee1ec2287125c6f)
x88_h44_4_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_42 : ClosedState 87 238 (0x8800040000000000000000, 0x400000000000000077f5da8000000000000000) :=
(br 57
(k 6 15 0x3e8310821242c8f620420445041092164650811442044b0b10d62042c8ba05e0b22b8d204d1142c8470a23a81984707a1443286f0b107a1d4668f221e1f4450651c493)
x88_h44_4_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_43 : ClosedState 87 238 (0x8800040000000000000000, 0x400000000000000077f5d88000000000000000) :=
(br 65
(k 7 19 0x184248550ca1642cc3b8590ca1343c8ba20a2f41143889611c0e43884b08a3083d8a60c213c218791740d41d8451642a8248791944146d24c458388790aa0970da678350fc8b83d89309c4ac4589a3a84584f0750f6668a207d0ca4b83a91612612630a3a3481348b8611ec958691172560aa2781c8690b21943c8ba1443684124c6710508a42c6f0750d214473)
x88_h44_4_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_44 : ClosedState 87 238 (0x8800040000000000000000, 0x400000000000000077f5d08000000000000000) :=
(br 67
(k 8 21 0x18214cb90a2186061102378654643ac289261c92902b8932e5230f108210c309a60ca14410c29893184e30204932e4208394240622b86107a144f90bd0ca1440f46f1021343ac5512407624c570931842886504f0e6464618a617a3143d03b0de0d42887e0e224c2887987547c551e409a408c10820f4134530aa23a0f4378d61ca144258ca2e88e8bd02d23a0e21a841045116358ea1161e8218530d61045d1a44246984748107e3342a8f208a11c3d0fd027174868ca1445903486f1141943487124c2c8da0e21c610c619824141c449a321ac0f4378d21540ee9585123e1a4130238d21dc2a8b23e815439092044188410651641146905707514c268590731541f8f21447b)
x88_h44_4_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_45 : ClosedState 87 238 (0x8800040000000000000000, 0x400000000000000077f5508000000000000000) :=
(br 71
(k 8 19 0x1e4588918590f21cc3098604d0fa208490660ea19c470720d6388398670ea3c82f8331942c86687d184930b12160da1342a87d24c510c324a0460cc2988b1d46988785924c570258328e29281e8670e28c8184c32162b88d92609e8b8d21621442c86105112e1647903d0ce12e1b4571a417c3684324c5d04b0ea30c7282e8794847b90210207a2044f05915c204328960ec1943305d10c39873879246298408aa246164198d608a3683683d0e2194408591a487)
x88_h44_4_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_46 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5dc9d80000000000000) :=
(br 52
(k 6 12 0x7d0f61340f6908ca1644182688312c1246311d06a0e62e8610ce1b41847d11d08e8d82e89e498238590ca1163e92e03e0cc2386509e19c0fc3187d25c5f)
(k 8 16 0xf61642382c84d15c2d41a82687d1641f41e85915c9704709a1542492609207b21633cfb1ce4583983e91907a144bf1d2498ba24e11c2880dc288f60d41545d09223637c4f24c0aa2b85985d09a22c7d25c5f05d0960f4248228930a21641e84d1aa1748b1ac19242433d2107a15c0e44b0b224c419160bf12620c8b0571262f92e3281347b10612c208e707d05d2fc698328be39c9304709a22c174328be0d4971b40961945f06507a0cc3982288e08a1b42e86503a4b82b8651549319c2fc3e84f0490ba2a86090606d0aa20cc103d174248670ca498134ed0ca43422c5d0da1162782b86517c8e92e3181f8df0f60d42486707d1743281f85d0f63680fa3384917c1243e89e17417c6d03509a8692e03d0ca8d9070f61b4134868830fa2485d22c61))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_47 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5dc9c80000000000000) :=
(br 56
(k 6 10 0x7e09c1b8f63d40a21943e8f609c5f1270920f43d8f512c0f4328471063181e8f10ca1cc20c3e8da15433926039a3a11c2791616a1163e8fd17c97)
x88_h44_4_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_48 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5dc8c80000000000000) :=
(br 60
(k 6 9 0x6a09a3d8651960aa0d41e84d0ca4987b9170ca19c6292e1ce1cc2688b0be18a17c970931945d04f0ce1ec458970d617c6d)
x88_h44_4_47)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_49 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5dc8c00000000000000) :=
(br 55
(k 4 6 0x7a1947690d05f1b41947d)
x88_h44_4_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_50 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5dc8800000000000000) :=
(br 58
(k 6 11 0x1fa134389062320d4388be19c3782c8411e6134730c618232c248590e21943182c8ba15c8b02582b0d6608490e219c93)
x88_h44_4_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_51 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5dc8000000000000000) :=
(br 59
(k 6 12 0x7d0de1240b81d02489618c750b10cc3f43787d1041c44f07509234c1a8590fa2e81f4490be0d4388388ea89879)
x88_h44_4_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_52 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5d48000000000000000) :=
(br 67
(k 8 17 0xd43887e8e524e0c41e81c8692d48b0750761442b86906509647c9186a0a2134458e23681940683f46c1390d0a207e1c46d0562783a8310a20f41648b06e0e248c2086b1b41dc4586513c5d0fd07e07d22c2b06a1162e8860d220c1a48b0830d211c6d0fa24839c1e8511067f90d1543040965e85509e1f8938bd09e4345d0923082885e88309a1b44903689e1443f11b0d40a2938bb06e1062486d1747902a8da07612c358430f21f83c8cf20e1585a87d0aa1843c8921c46f)
x88_h44_4_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_53 : ClosedState 87 238 (0x8800010000000000000000, 0x400000000000000077f5548000000000000000) :=
(br 71
(k 7 17 0x1fe1ac3483487515c328830c607a8583482c8ca232318798631d4970c31160a220d230753cc551260fa1261142a83d0a22b81a8451ac328ce06b354228571f230c30c4985717c348651b41f4268e503b116368368d516a0f4328691ac6104585120c144971a60f422c6517405a918230aa0aa1ec5f02298a1b46905e16a1d44111718624c3a85f1947909308a0ae3c82689309e01c6887906a1a46106515487)
x88_h44_4_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_54 : ClosedState 87 238 (0x8800800000000000000000, 0x400000000000000077f5558000000000000000) :=
(br 62
(k 7 14 0x648790610f25881a5250ea49ce30310ba1a43186d0790d28fa320690f28f8820f215c25d2719447cb901f1a61a40fc2e8630d2308398f203e1e48b0550d21e4390610f21b8308630f21cc2d8a20c619c2d87b1160fc834ac0ca3c85a82309a0f45b0c20c620c5521c03d0b25882f08239c790ed1cc1c4808c21b415c1e86919493)
(k 8 18 0x8b89a2f40e83d23e08e25c5502b8872c41544b92307120c1c4318418f608e1445710e5aa563a80a22a83507a1147b0208db1541045f0ce1620fc531863a81147b07a06614c3d84d1d4570398a615442c208b64382691f07305e0f4550ea498f212e1cc4382a83d06a15c268f209a15c134730aa13c458971d459021c6190b20c288418ce0b636c931e41d21d40d1c45d04b89a1740aa3d8930ae21c2e8f205512e58822d2b07e25ce71263a8c20e21748a84d0790aa21c4196a0a625c1e42a962938ca0aa09a4985d10e0750742a9620aa1d41343f4750aa1942e8d52c52b1a40b50f6918651e46d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_55 : ClosedState 87 238 (0x8800000000000000000000, 0x400000000000000077f5ddc000000000000000) :=
(br 60
(k 8 15 0x15c19481817c329922ec2c8aa24e1543687e0f47b0cf04e0ca2b87b07e1960b23d8aa3a8418818b5106958ba19a13c5885a86d08e15c3297206a0f43a8410aa1947311f06a13c2a8be3183281e86506a8b82ea1e1b414d1f05f04e0fc3286d19a3d81cc530821ec268830ca3a8d20b9304658798c116232d2325c1942e834a3636c2a88785d1840ba348288e60ba2aa560c10f63a879835154268df0ca0aa11c318591743cc1a8650f6338328e29183a86503505d13c7321e1822d82e8650da1d4550610ba0d40f43a89a0a6358651a48b1111d23cc9706d0ca0ca5c8b10651fe174378530e22a82e8710ca0f47347c93)
(k 7 12 0xba1642284d0ca3986d0c21261dc418590b611c3592e0733142c8471ce24a0fc318d64581ac348ee10448c418ca18219414c7b03d8a6308328d24987987b07346c3085d0d21c4970691f620c4b96224618c418348570f61ac3196a33c1c43d88311602b1ec388cb1821b42e96a4b85f4ac75))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_56 : ClosedState 87 238 (0x8800000000000000000000, 0x400000000000000077f5dd8000000000000000) :=
(br 62
(k 8 15 0x1381f05516c1e8f60f61980f47b1621f8e30351de1543a86b1272561f83d8820f6328c611407e3d83c83518c208650410b21247515c1fe33cc11da0fc358ba07e1249285d03285b3147b0db0ba388638fd0e22d40fd270c2318d20410bd0ac228f623e48c308790e22e88d84d0f21c46f023a3e464808d24b8248330f615c4b8690ca08b0861542d8f61cc238388731841f8178591752b07b0920d42e8630f20f63dc398bf1c432a3e09201f0ae3087312e388350ba0e23c40f86b0a2124188390b23d86548c93)
x88_h44_4_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_57 : ClosedState 87 238 (0x8800000000000000000000, 0x400000000000000077f5d58000000000000000) :=
(br 67
(k 8 18 0xaa6686f23a12620c6d1fa0d20ca0d44842d84f1b4c90278732d4668650da06a1b432a464ac2f0cd09e5d83287a09a1dc2b8b10a60e21541f853172958b224e2d41e8ba07a37c1b4328920d42e832873092388388730ba0ba919fa418268650ba1443681c4c11fa9582e86548c1943685307a8f9263c81b43499637c3d87103986922c3b8610b61b4b50ef1da0a229848c770ca2b8798410e214c658d20660bc1882b01d0560c47b2c52703285308293823a460551650f0f345c1043d85903d0d23282c8a68f8f20c149c389263a83c91f0450610da3c84312716c3f0791963541a83f0ac15c618d507a37c658921ca0bc2c8ba05a124318938510f22b8e21160aa2d8710490ac368451ec0d20fc790d50921746087916c2a8158790d21546120c18c6a8fd06a37c48c7e8e20b622c5d24c7d)
x88_h44_4_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_58 : ClosedState 87 238 (0x8800000000000000000000, 0x400000000000000077f5558000000000000000) :=
(br 71
x88_h44_4_54
x88_h44_4_57)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_59 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0153000100000000000) :=
(br 74
(k 7 15 0x9243c2f84d0ce1b43281e8651c40429184119619c498610931c4750368610e21240583307a498388ea0ea19c1a87116c1d46515c22c20c7507524c5103aa562449383503a8ae1947102588322c49a362561841a87147444d1f06d0c219c0c25c83924d231bc20a5e84584b1068f87505f0ea4984586d1bc5d)
(k 8 18 0xd619c488490550fa49841c2f8cb0ae4892b0571044ac5107d12448c228770fa338ea0761140cc7707522c610248fa0d424c1a84d0930fc7511d24e0ea0c4488b62b83a89309a1262b8a23889584903908b104288ea1070ce898f905a388958c223604e0c4670a60826581d51d1c4911bc0ae464198ea1b63784887d1e623c93023cb14ac24c911c46501982ba563e8750248fa4985e875126114910489262683a83a84e0ea098451220ea458de0ea0fa37838926116488ca2e84580d51b1961542e8478ca4885a8570960e2938911d449c8f8510491ac7d1a44ac0924986f06711e348fa1c46d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_60 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0152000100000000000) :=
(br 60
(k 7 13 0x1c4184368670512541252b07d2160d438a3648c19c389224986492b19e2c43042a90724424849a4625446c4a89311c6f0910530821f83786519c0de919960ce0ce3686a2524ac498671222485884b122478ea03f0da4992b083194062498fa2461b4838de2e8938c909a1bc498550ba09222c650338492c4498da1d469)
x88_h44_4_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_61 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0152000000000000000) :=
(br 44
(k 7 15 0x4a8499171ce23c7503a92a1ac5107508b2545704a8ea0e2498ba0710aa3a8269160ea2e80d4750ce368491bc4ac690750751bc1f85106f0ea2e8458751a411e3a92b24c7d02548b1aa3782487d12a4981450719623c7512b0fa0fc22c6f174790458de0de17c3387d24c39c498ba19623c6924406709223c4888a1d49301b0e22b81c48b0ea124338de0ae1c43e8750fc24c4887511e12a2b86d12c6112307d2564986908b1b409c2a8f224465)
x88_h44_4_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_62 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0052000000000000000) :=
(br 68
(k 6 11 0x458490a246c12a45845a0e14c1b422c650fa658648ce1240f204c22a0a254711bc0ca1f4bd10b47c39c838de2e80ae20c2ea3632c7e86f22c19c3885d09a11e2b86517c69)
x88_h44_4_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_63 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0050000000000000000) :=
(br 61
(k 7 13 0xd41e8be1241141e84d22495817c911122a82242708a1122c8ba0670620f42c912328188d1044a52124450d509c49c4892b0ca01c248b218e918f203508a1743287917c248d20491e46d1232260cc7d8510298512d436a5608a4a48a92205f2cc6886d0228a609c1582f07e12c591e475)
x88_h44_4_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_64 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0040000000000000000) :=
(br 64
(k 8 16 0x5e8478931d44ac3891b06a134d10370591942887945c1243d8c51aa3786083f2361d4114378550da0ea32a560929480d8331dc6106291e0da6591120e354194378e24581b51f0aa11432c610d21bc1bc7148431441c7503091e1ec5506906e154378ca4880f4269160346886508a1841d4628d50ae104268711bc2f42a8d22d83088b0ea0aa7384d06a1945d0d10ba1c41a85511b0560d46f2542546683509a0a20dc4a8710f615c5d03d88f3144a8aa07111e9083d08b1646503d1b489)
x88_h44_4_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_65 : ClosedState 87 238 (0x8020008000000000000000, 0x40000000000000007fd0000000000000000000) :=
(br 66
(k 7 16 0x12c2b83883b0489661c46781343c0e2244bd21606c1c448876154308be498368410a208a8782c82c891082949230891742442c8411ac5f1ec24c24d2312224833c24d170931c45f0923488992306a1a63f45508f0f632c690cf052144711d406a1a50903a88f1540d83505f1a4611a24081242f9260923484992712c44c7507514483)
x88_h44_4_64)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_66 : ClosedState 87 238 (0x8020050000000000000000, 0x40000000000000007fd4008000000000000000) :=
(br 69
(k 6 14 0x48c09a918492261746b02596644c5f09e15c17c4b8ed11a0710ba155150be8981911711a3c8390923186f84711a398919170b92345904b0572021b43308d1cc0984b88612e494908e518c69)
(k 8 24 0xcf22e09e268510570b317c6511502613c218c609348c249290250964a48f09318c6101581b17c2384b02f1ec1c8630860cc2446112315c248d209648c424bf0df08a238d30b31221a46502f08e23c391ac15c2184b0d31ac248471091fa4540984317c278da1de12c12c6b0c63883482ba464a42382385724a3a45f1cc12c34c494470a22f80dd2315c1147301b9e21cc631d415445c388570b2468d308d11c288651dc3f43f41886e04c1583184991748c4f0c709243c731e418c918771130962ec6787945c3a8319292462f43a8c202e7792e1e232415c8d05707e1ac4785f2fc9182fc2588d184218790570a2194630e62a8194550a2164910df05211417c610f20523192e21a1944887912e34a421e60ae8791f01b2448d92308d0f615c278630df12c3b82888d184370411545d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_67 : ClosedState 87 238 (0x8020050000000000000000, 0x40000000000000007fd0008000000000000000) :=
(br 74
(k 6 14 0x2783347922611c288308ca25c2189317c1e47702308624c5701b07e15c13833092398488d112e45c0342685d18463)
x88_h44_4_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_68 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a7f0000000000000) :=
(br 62
(k 6 11 0x2c89724203ba4a3d42d8e90ac6103503f454108c608d16c0ac6108e242184630ee06a2344844f08e16c3087725c06c178431445d00892225c4584303b88f0ac610720c20e42445714465)
(k 8 17 0xc50721fa4944784715445c1a83f0a223c2589a2f812c8d05a22e2344789a08e2348a8491545b02111e0964682588a11a2483d08f1541042882d08a25c2a8258920d45f12511a09c0d83309625c590290aa16e488ae3b84944788b0922a81543f09223c8d04784f0922f89a0aa0f29286a3182f83f1e605e2d84709e2521447712109a318430ae2e81642b91a0510b618c10a4a06311a8b91e0fc2489a0cf2347f92e17a1143523e0a23d41a8e508a1e87984684d1162448f15423c4582589a09a4b8350c60a218c77174610b70ba23c2c8630df2440fc478598e91e6158630b70ae18c5f25c0fc319211e425c3c84f0b622805c1a85d10c174478791341c8198590c61745722c09e25c5b01722c11a9291117c05c7706a1c61644684323c23c5118465))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_69 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a7e0000000000000) :=
(br 52
(k 6 13 0x3f0924941a8308ae0be0ac2a88f06a1251f1fe11a3151708a08618426875a3e3fc5d0df0f211e12c3c8910ba4584519415c218470ee1240ac610c612e42c8b88b16c7d)
x88_h44_4_68)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_70 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a7a0000000000000) :=
(br 54
(k 7 15 0x18c210b71161346d84f0c615c8f09280f16c1145709618c45c0845717d1b05f05e10417c4d12e12c3cc0b82115c3181a0c625c2f88f0728be0764b84311618d250d41341a88d0822484b85b91e11c11c570350ae2f84117424a15c2109104f07a2443ca461a897048a32478ca1ce25c39c4b86a1247d)
x88_h44_4_69)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_71 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a780000000000000) :=
(br 53
(k 7 14 0x1d208a05b0f26085692818c6d0ae1143291e0631e46981a06d23c5b82e0c647c0f23686548c350bd0fa1f823c2b0f21141e46d1242441945b08a22c3684888e8388b8698da2f48f8be0961b46987711323218c6106d48c5d)
x88_h44_4_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_72 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a700000000000000) :=
(br 55
(k 7 19 0x21e2684b87709612e6a8cd0922a84b85509215c278f32340561543b92e5e81248b89a0921344b8aa0f449420855092468b61214941a8970920420d43d1b425c2f85b0a224a2a8570bd1b49104907e04917c4d06a3181348f88d0da9282292e11a2a8c208a2445e82791a47c1e81a8aa2c86d829166104918350b316405c1a86618c122908bf0fc6505e85909a928450ca3146908389a2f4488488ca35846c450770ac1143507e1247d)
x88_h44_4_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_73 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a600000000000000) :=
(br 56
(k 6 10 0x19a194072134b32261ac4546a86548c8b01da561f4174248ae11a3284787d4849702d85122c4b84b8ca1f45502297e1f47386b0b634c2fc2d8be25c6d)
x88_h44_4_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_74 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a400000000000000) :=
(br 57
(k 8 19 0x3185506a0aa1e84905507a3883189283308e2f89a18e1541288e8551c4248ae09e0ee2a84709a1147912108e0721347921228841cbf1a63689286304a1c42481787e0c61c88a83e8561145716c1c4918492362f48f88987a1b43c8d60fa47c1e8790350922a8b204f22e11c2b91a47c0ae9186a1142a8698da3482f48d1fe1548b82aa3e1f4315071170262345102107a3692e035092128111210e40da9281703d2344d04d11c45c2685925c354248d712e1b4628ae3781143683503e9283f0510da4b8490aa3089285e84115c1c42f8970fc1a86109a1642f46b0fa1441f44b92111a0d42686118c5d)
x88_h44_4_73)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_75 : ClosedState 87 238 (0x8020010000000000000000, 0x40000000000000007fd616a000000000000000) :=
(br 58
(k 8 14 0x1bc3088c91619a2c47905d1cc11c3780d11e36815c4d1721dc3cc3187923c32c368bd1723784587712e3882b9110e207c1e48f0da2fa5610f20e478198630f28882b86b0be1a84908b0be15c25c63174910174730a201a36a462440f29592318c38a4a0c61043e88f0971c41e42ba4605507c8a8972451303781a4ac4881710f12e1582f8488ae1dc1b43c8d618c8f45c0d4488888560350ba2c86b0ee06e3e81a12412c2446b0ae12e34c328be4781bc8b1c51f)
x88_h44_4_74)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_76 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd433dc01100000000000) :=
(br 53
(k 6 11 0x122278130da1140723681308a2e80ba2f922318898930478c64888989713c490899262260f46312e38812e949150c41c4688df08e14c4889e09210c4889718c0268b82518e13c388be11469)
(k 8 16 0x1141144d0761441242a8410a22f82b82688f08f15c4b8c61de278e209a23c1c42483918c0e2298388be23c93123236144488ae1ec6502881324a24a2782b88a498209230620e47b07105124c2189118c1c4268390510e22791a09a24c218711762f8ce0ce25c3d8114498c619c3da4a14c48412c3382524c2081949319e278be05f09e4989206225c6d8c707619c4782f88f24c19c2449708631849071092278ae34815c15cf30711223391a0190721252318c2442445307212493091072124288f60ae13c3389108d06323c23a4a0bb3dc5f8be04c33c97092348da0721a42f82898a08224619c478ca4983285f09e0a2244631344542786511e314268ae2e8368510e203f0aa4987b1041544902887e3bc208490aa2b8338498714942483885315c69051126126268208ae1245d0918694848684d0860f624c6d19473))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_77 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd433d801100000000000) :=
(br 58
(k 7 14 0xda1040fc2a8270721b4229230268d6174468c64883186d124114368a206a45c314498a622e2f87f83505c314470911ac2cc6f8450ae23c411a44a4138570a625209c5f043122318131c409a2dc678632443481ad151c497)
x88_h44_4_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_78 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd433d001100000000000) :=
(br 59
(k 6 10 0x2883333c1242f89a0ce17c2a8651ec1c4898390923182484507208a318d60e224469869a3648c3585515c1ac1ac8989a1241045717412e488f30e248c25c2887115475)
x88_h44_4_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_79 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd433d000100000000000) :=
(br 48
(k 7 13 0x2888d0f61a425c3587b47c1042683511423c4b8470f30ae24c5f0d63684784b8be19c2b8798411a43b0cf08d22623c93049114334488da126288248ae1be1b42088f08a3489e1661448d86524625c3a8571dc3cc9184f08a09e268268571dc5d0450521342ec670e20da3a8148710ae4688b88d0523489284f0ce15c93046a023dc3a86923c03c868571dc63)
x88_h44_4_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_80 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd433d000000000000000) :=
(br 44
(k 8 19 0xae898f30ce0e219c8d0f71ec0ae9084d0d62e8228c612e4883392603318c2788f09a1441347b0ae08a11e348d63a41ac2b8ba11e15c3d91a0c61c4338488ca15c18c6b24d2501b08f24c2b82b8931ec174670498d212c2e85722e368710930f610425c4b0d23586385d0911ec250cf0691ac4f11504a04c9083592612c2e8c611e13c2b86d1342342a85d12e15c7717c18c4688f1260f608a4b8ef126235250a612e2345f1840c612c2b8450ba2446b0970fc25c53093093404268aa2481c4970d648c07c2584115411c2b8a61ee0c64783d88212e358368ae348ea08a0e206c2b86b0aa9283d82917e11c5f0921e61547511b0aa11c3892324c73)
x88_h44_4_79)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_81 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd433c000000000000000) :=
(br 60
(k 7 13 0x3081b83f0a618c3091a1d41ec349a204e1a40cc4f0ef22e23431027a4a48cd124c09c298468c60ec2f83184d1d43ba420821ea3883d8970ee13c3a85307311e2e89a22811c930f61944b82a8ed12e5b84908d17c14c45c5512e3a8b224a12c3d9070130b23a84707525c1ec938751140341e8451a46b)
x88_h44_4_80)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_82 : ClosedState 87 238 (0x8020040000000000000000, 0x40000000000000007fd423c000000000000000) :=
(br 68
(k 8 18 0xe46b053184114550530d62c81f85505909e358610e22f80cc498be1542683585f0aa2281304e0aa11c4b8531647505906e1cc13c2c8aa14c0c4228591844548f82c8451ac5f1ec1ec1ed1f09e0ea2c8960f61141ec590450f22786b1741641ec0dd250e61884305d13c3081d89709e388ae0510a61ac8f06b07e2384b0f608f4944f10b04223c5705109e12c2992e0761141ac5917e1042791d17c690570d21ec1382e8690ec1261889e0d21d4498260be1342e85711e2c8ce0530cc258390a202609c7b04f1742b848813cc91761ec35a4a17c6904ba4a0ec658491646506b0530ce25c7511d15c1c82b88a13c258f30e91b63485b8931746d)
x88_h44_4_81)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_83 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd005f500100000000000) :=
(br 68
(k 7 14 0x2282a85b2342e84989e25c06d24c5d0aa134248ce19e3984b04512211c8e91511d04e33847c369e633c9709521a19c8f85d17c6902f8971a433c8d09613c4584504709e2345d1840b613c8d0ed05222c228ba0b60fc2f8d20dc650628bd096134468551a410c4984d1941a47314422c2f8398ca1342885d0510ba4884904918a1443289e0923081a45f23e1142e88d1b46f)
(k 8 16 0x730ce16c488770c606f1260f4390520c4248339052340d44a84d0de18c911742442545d84d126818f30319220e4338488ba9184a8923682486f0da19e12c1244a92618e2546d04918c8d0178da13c4b82284d19c1146f244510928670ba4884909111a288aa12a46c1747704f1162441748d18c0be4a843246304670e611a1261445308d174248731b4434368731224b8c20cf2341221284d0723184884314448c248f31742443a4950ba1bc2446724c650cf0921747982688d12c124630bd0c61741749105d2545f0730aa184468258652446f11b06210c248910c63f41e8550fc0821748d1ce254234268963cc2346311c4142084884918c798ce0951bc338f308e498488cf25c69))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_84 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd005f400100000000000) :=
(br 56
(k 6 12 0xd723e19e4680fc8b0aa0ee308449223781bc8b0aa1b410c4f0c22444b0d701e8912f48ea3e34885819cbd47c2287d8da49824c3687a08447c8d09e2884689109a0d463)
x88_h44_4_83)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_85 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd005f000100000000000) :=
(br 58
(k 7 16 0x1c8410531243b84d0ba12a288258630a63483883f0ba1a42991224a4543b85111c2541f88906e0951dd2124e0d20e44488e0450a69387712a1445f16c22c2386906f0ba1f82492a3981144aa4a14c3182991612a2e83b8e230848c8d0e22245502e47318e354530921741a42a82e02c1544b1b421a38c329120820cc9524e12a2244b04b0ca8b82482106a1743087118c97)
x88_h44_4_84)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_86 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd005d000100000000000) :=
(br 61
(k 6 13 0x34c9191309222e0fc5511f174154898490c21746306314444c7e8410ca12619c4d0c64688f8631ae1544b8611c419e414318710ba488d20370ce8f8ed216448938970aa22475)
x88_h44_4_85)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_87 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd005c000100000000000) :=
(br 60
(k 6 11 0x8b8228350da5b80e50519e11c279262560c624c44a0a2e82a85d0da4ac510b70be3244990519e348174d10c62462250d11719e368f612a1fa1cc194448930dc3da4a19e1ec9711717c2244a89311c75)
x88_h44_4_86)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_88 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd005c000000000000000) :=
(br 44
(k 8 22 0x134b549c1e8632540ac2e81a83d46c1bc951250f60cc2f87e4884ac4892a2346d0488de0931b43d867494278a60ce1bc3b86d1240a24a8910511222346308d1b43b8b60630da1244692a0f4234531542342484d02692a1241088d06a11a298c61dc288234630a61dc5d0490ba3691606f0c64a83d06f46c234531843d42d84a8c6114738ca17e18c1a85d02d17231c950950821748d03f1946907684724c09c3686707e3d83d88a0ca3843684d174288f20c609c378ef0be11c3b84a8490fc1729287b1a42343c8aa3a84881a89e1e42a8278771742343b84f1b40942e8ea3882685d0d21e4154348ea144388e61222f43d81c84309a2e83d87914410c268d20961ec750e24b80ac3387531c044e303e0de4349285d0ce1d83a89209e1141f85b0ce328248750aa1a43384f0a2398194690911442e92e18e124328f60924343686523489)
x88_h44_4_87)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_89 : ClosedState 87 238 (0x8020020000000000000000, 0x40000000000000007fd0058000000000000000) :=
(br 62
(k 7 17 0x14c1fa4a19e0ea1a431a2a10c4721a126126798cb06a124388510f62784a8c107b454398ce19e24c338198e61241242887115418c228da3785a84918e1bc3382888d13c24c1f8650f2114288f90c6488488671ec11c3d867184124288cf1b41447316408a1441f82f0929282484311c368cf0450a22344f0ce2d8378e50ce13c8a87506f04f49c9582f07e19c2d09310c2483786719413c2a8f62e83083d86117412a458ef0f6348938711d497)
x88_h44_4_88)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_90 : ClosedState 87 238 (0x8024000000000000000000, 0x40000000000000007fd0079c30000000000000) :=
(br 56
(k 7 14 0x4b0ce16c17a1cc8b0f311a2dc5b1742cc2c8910b125c174730cd0922445b8b62b82b8530ce28822c488971146302886722416c488ae072308de0224610da468650a22b8368c614c15c3088916c164670de4982089708924c12e7491f15c4583988d17412c6f06a1162c8208550de25c5108b12e318378892445f)
(k 8 16 0x3185b23405a164530420be248ae0922880f42789116c3185f1742fc198d305f0b6449260820b64484b8571262c825c210a6104958da1441162d84592e2e88789705d22c288aa0ae0560844b86d0a24488891612622c5d1841b42a86122217408a888c10ba16c892446f02785b05517c1545709a2023a4612341820ac30a360c28882a87e14c6f11106a0aa1848d18c1d21bc8d17a2e82483f0aa37c0d5070560891340d46d0571851b12322a2e9263982d8570c61444989282b07e24c488530911746f013863234378930a6236164458ba398ca05711a628b30169261123b4298ae174730931624945b82d837234368de0da3189119c15c4b8730c116e318498da0634748691512e1cc5302883312e308631221b45b07c9221041b44b8a2378122898e322c318468b61cc1227c8de22a42c9317418c1648d0b11223785d19c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_91 : ClosedState 87 238 (0x8024000000000000000000, 0x40000000000000007fd0079830000000000000) :=
(br 58
(k 8 16 0x10f1446f02892e2445703d0921620c4970450561249116c0de1a8491b411615c3e83f16c378ba11a2fc2245b0de29815c4906a0fc104378a61722d81f897174731250733541444492e2441443786d1745f0e712e2469283988b12e2e86787314c610878974942e87e86114c6305b0e61642f82d88b0be1bc4897e25c0ac298f315c25c2486f144651251a234c1b46f0f30964b82289118c234378633741047d19c0e6908490da2243385124c1bc2445b0c20de298930c615c2f8498ce2421129292e16471)
x88_h44_4_90)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_92 : ClosedState 87 238 (0x8024000000000000000000, 0x40000000000000007fd0079820000000000000) :=
(br 52
(k 7 14 0x4b0ae4588d05d17c15c5b0f92462448a8ce21a33c2d82d8e91fa18c3391a22c6d1251160fc2489112e1fe15c1146319c750319fa1747302d8612242487304491a374670ea4983088d11611a4b87308912e2e89309319c19c911bc05b224458e50e69385e9220ea19c398571262344908b14425c2d86f0ae19c39893154710458c21bc2d8670931b48a87488d25c7d)
x88_h44_4_91)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_93 : ClosedState 87 238 (0x8024000000000000000000, 0x40000000000000007fd0078820000000000000) :=
(br 60
(k 7 15 0x818410e22f8258c21162984f0259d209c168ce16c0aa1f48d04689e3983e44f16c1042d84705a3392624a13c24c670be25c6306786d2242346584124607c368531343084687221e4749185924c6f04585b0c61848d19e0c69083786724c51097024a4a3f48d0de0923f43792616648c8a89719c6908b23a1249492108e16e338338be1221aa7986f0c69288883186f4944946725c1bc3392524c75)
x88_h44_4_92)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_94 : ClosedState 87 238 (0x8024000000000000000000, 0x40000000000000007fd0078800000000000000) :=
(br 53
(k 7 19 0x2440521644492e0560fc470a61c4338ea0aa16c1e4369121d4389260ea2444591b0911c4498ae0e21144987918c0f26f87e84d17a928e91120ae16c488931c4690790ce244448691842dc224690f20ce498388df0ce2447517c1226a88912619c368ba0f205a1d51707914449855117126174388c20972243c8b622e1c4910488e214c2e8ae3782f85b06611c278390ea25c1d4570d20be25c5d1cc05208e31a360d21d4490e21cc338938ba1847d)
x88_h44_4_93)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_95 : ClosedState 87 238 (0x8024000000000000000000, 0x40000000000000007fd0078000000000000000) :=
(br 59
(k 7 17 0x1b42d84d0a204309a1e44b03609c6708b1943891a0910aa1f44b88a1e41248d09112e2347118c16e0ad250dd19c234711a42f4348dd0ca0d41a45c86d2342f43688d0d2388ae16e0b69292b057072389231bc44491815a4a24a338350671c4750410e21544b8748ae24a3787987911a0cc510d208d1243883518c0d4388ea2f81cc1cc972f46a8b70f32342f86f0ca1d45d)
x88_h44_4_94)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_96 : ClosedState 87 238 (0x8020100000000000000000, 0x40000000000000007fd447a190402000000000) :=
(br 40
(k 7 14 0x4b92511f12e04e0c4571263984f08f0f22d83987908e13c550750b60b64984f0ae2c847c2c8ea15c2a83a89a24c5f0479263083a8570be24c24c2b89e11624c488b232824c4886204c8f82b87913c2c8ce11512e1e4b710719c3749291e24c6b)
(k 8 17 0x2444f1ac0fc1c84509a2d83585b0722a82d82d047072398628d62c80e41f8551cc488be0661146107312237c2d8908590aa4785f107122358ca0420e46703709106e2283902988a1241c88f17c338da1260924945b8931cc4ac498da0da2a81f458a4a11e498b211e24c5b04d07349423c9306d11e134590aa2f84982f0da3089589309a16c6506504e1f41543084d0fa2783b08f164494498da338ae0a60b2154084530d615c3b45f23c16e37c8f1fa2488687d11e15c0aa2983d11e1243c8d624c154478590fa2fc14c478da24c2b8e60f215c4983f04e1645f4940ae3cc6f88f0e69286a0a622c368398b216c14c5f4441b42c8650b617ccb0930f34a48f8128da06e2441386d15c6703590d23217cb70661960d4249110820fc47c368ce2b8cf25c75))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_97 : ClosedState 87 238 (0x8020100000000000000000, 0x40000000000000007fd447a190400000000000) :=
(br 37
(k 6 13 0xcd18a4983388b0ca0ce2d85f11f1162b8930260be15c458b23a86112b11d0b617c3292608e17c2b83d12e0d4751b40f4328550da24425c1a8ea24a1d45b8ae3a413c748591446b)
x88_h44_4_96)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_98 : ClosedState 87 238 (0x8020100000000000000000, 0x40000000000000007fd447a190000000000000) :=
(br 46
(k 7 13 0x47c3a8ce0820f2458a611f0ce3e89e12e11c1647515c1163a87916c0b615c1d8fa1d419c5924c2f824c7d1842c4498bd08a15c1d42b88b1222c8ca11f0be4582a8611262284b8911646b04b8792dc1d4ff04e25646c570b71ce1e44787524c6d)
x88_h44_4_97)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_99 : ClosedState 87 238 (0x8020100000000000000000, 0x40000000000000007fd447a180000000000000) :=
(br 52
(k 8 19 0x550da4781d49703223c25c6d03e10c23c5515c1d215c8f21a0970ac229162782451b0dd23c2e8d612e0f4174550861b41144f0d62581549722e31c1141f89e11c05c2389611e154570ea2d84782b8da0da0d4488aa0b62e92607a14c268430da16c2086b08f0a61344f04509a458228751ba15c1f92e1745f06b1161f417ce708f0da2b81708e1548282783524e1544587d25c1b4479263084b8750911ac1f85703d0ae4782885717c15c2585d16c4984792b1262a8ca0b617c0ac368930be9385d0ea11e17d1f08f1f46703511e11e17a27a2e07e11c3b0a20bf4946d0ae0750da47895a364988e88f19c73)
x88_h44_4_98)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_100 : ClosedState 87 238 (0x8020100000000000000000, 0x40000000000000007fd447a100000000000000) :=
(br 55
(k 8 20 0x12e0d40ac0921e43b1145304d0bd1b44f01d8b309e3c82b17a33849c298491145700983112e3a83d05a134228a204705a3387511d0ea369260350a66c91b04507a1f88d85309a3381592e2d81b4d90ea1261343f00f25c5904f0bd16c3385109316446c338971b49111b0ea1e60d42c92e23e298114970a62b84ba0a2362443a9262e83685107e1742681f88b1143a8128450ea4b84b84d0ba1d45917c0928f85a86d114268368bd07e4b88c84d1262881e8930b23381a82521e3fc498ba3085d90d05d47c9482888a05a2441149713c32c5904f1b42b82e91124c6511f03d09e25c5108e1d40ac1b8490910a6278790e62281e87508a0ea2ca261341345b0970ce16c278ff21e1e45d1263e81644888b0ac1744886d06a14c9288a1163281744506a1949392e24c19c4b9251844944b85d17c6909320e17c7482282492e1843ca4a07908a4b85b1222981a43085925c488cd1746b)
x88_h44_4_99)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_101 : ClosedState 87 238 (0x8020100000000000000000, 0x40000000000000007fd447a000000000000000) :=
(br 56
(k 7 13 0x2f43284acbd19a2e82d435a4e1746905125213c8592709a1946f03b21e174328ae24c0ba2b8478a21a44982e82d08a3782b86712632a3e16e1e44b883926097174498ae36819c49849a5209c310eb17e14c8b0260911544989711475)
x88_h44_4_100)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_102 : ClosedState 87 238 (0x8020000000100000000000, 0x40000000000000007fd437c005000000000000) :=
(br 58
(k 6 12 0x2fc2089311a09214c3d88f126368474178370de4987b0be04514c2f86b23c7900d4530aa1a48f1263981543491a2d8228770de49c468468e21e497)
(k 8 18 0x1548f1261dc1ec5d0da0b549c0f8291270522a86d07a11e2881e8471a6144368ee08a18c498de09a0f4368378ee23c6b03797a134368e20d615c0a81e8e211c378ba0c62cc348e31262d9220f91ec1ec910c608a0b4379260d66287e84996a8b83f43788f1224985882105a114478f60de2443d8c62a83781bc670a23d88f0670de23c931b424c378489de14c23c3f1747901e8450aa06a3b86f0ba16614c718da1c4910f24b807e3c8f603e0d46f0ae0f21442b8a60a6052488e207917c2b8470de3186901f06a1a42b8511dc1dc2b82f06a124108690e206e11c2b8a63680fc790da14c388690ae4783d86f0bf0f61bc388da2444946283d0a61bc7919c1dc2985f0ce18c2b8690b706a15c6d12509a19c248de1c49705b92e1bc2b83787e14c25c388911a45d01e8de1c43483c8a60e24b84986f13c2c44889709e1e46d16c8d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_103 : ClosedState 87 238 (0x8020000000100000000000, 0x40000000000000007fd4378005000000000000) :=
(br 62
(k 8 20 0x5623c3885305b8f623c388531c63683d02b0c61c44785307e488431271223bc1f8530d2198488730a62481f8532340de4892700b0663683786d11c5503da4a124670248de0f42984507e0de24c510710de11c1f88f1a415414d2107e468248ce07124c8886f2445b02a8291cc4682986911a0cc5b1d416c3382d0491bc1bc9302b11e14c3307e126494510c63c80e46f08d15c1e4388a20710ac088451a40cc7506d1ec8d82b86f244970290370c611c378f20fc4686708d24a4b84b8ee1a45d)
x88_h44_4_102)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_104 : ClosedState 87 238 (0x8020000000100000000000, 0x40000000000000007fd4378004000000000000) :=
(br 48
(k 7 12 0xb49318a45c790e707218c2287111e0ae23c772440f23182983715c1c8249263e84787b0730f615c479261bc6d07b0971f44983d87314c40c4b91e05a0dc4b8f23a81e8570a60a619c3887b25c17c2d86f12e3681f87d23c8d)
x88_h44_4_103)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_105 : ClosedState 87 238 (0x8020000000100000000000, 0x40000000000000007fd4178004000000000000) :=
(br 69
(k 7 13 0x3b43487104d0ae2e8c509145c1742b8691b40e223c1f8d215c244631271222e8fa09a2d438825c3785d0e2589ee24633d270b916a1b4898f206a1b5170fa3a80e2158490ba37c7e92e0ee1c425c3703e1e85c8d20971246d0a206a1443685714c8d)
x88_h44_4_104)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_106 : ClosedState 87 238 (0x8020000000100000000000, 0x40000000000000007fd4178000000000000000) :=
(br 50
(k 7 18 0xf61bc1f8450a2928e30ba0aa31892926126198498920420b40fc4b8f612e24c630ba3c8768378930ba19c248fa12e18c7711e4883e87b0e63484b84987b0c2928e31251b42491a0d90a624c478c208e1ac4b8e624e25c7907d12e2d8ea1221f44682e86d49c8b)
x88_h44_4_105)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_107 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd61781e0300000000000) :=
(br 58
(k 6 9 0x24a327981b8450720aa184531ec198174199221cc4586118c114398530411dc3d8d114423c23c610f60f64b83187b19c69)
(k 8 19 0xfc2988f24e23403455244208730410f608f24463047847244551dc1cc4905509108611a0d44f18c4841083d1cc3cc7b0a628815c7b11e11e11c1f8620a20fc8b01c8f61447707b07e0f64685113c2446318446c1c92111a14c47863047a4202a2985103e3b48b1a41141ec6111311a34c5b92207a2081e89208a2382483d11a348ce04513c2986706123c1f8488ae11a15c5104785324446c8b0723183988f0ce1147b0c911e348ca041092338650771443084682184d0ac088451a49700ec2788f1843b91a1943381442489e0fc298970ce3489584521a2340fc33922318f20ef20a0cc2f43d85311a8d847184248510468c61cc1987711e3447c8f206723c2987b1a41841c8410921441987908e234550c11da0f22983b8aa236154470570ee3491604d0ce10c188d2124288610f24b8208570f608e318d32445d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_108 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd61781e0100000000000) :=
(br 45
(k 6 15 0xd2158490f20fc2282b8492342342ea320ba0bc468572321342485142c0881241244b8c2799190220a4330693440ae42c198d20ae228510ba0fc410468f21843484782109e0f45118c07e1743388f18c91)
x88_h44_4_107)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_109 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd61780e0100000000000) :=
(br 56
(k 6 13 0xa60fc7b03f0a6398430370f20f28e8c624a0fc5b06303f0a20a4730b618402c3b0aa2b88c88a91946c1e85307e0f22a829a4e27833c8d0f61841ec7525c11e4b87b0b716c6905b97647c1d44508d1a467)
x88_h44_4_108)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_110 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd61780c0100000000000) :=
(br 53
(k 6 10 0x9115c8d83a8a207909e184b71223188d82d8974946e8d206136c19cff216244184488c62e85a8910d21d425c2b8ba3883b89112e0c62e81303712e2a8858ce07a3244889e1147b)
x88_h44_4_109)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_111 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd41780c0100000000000) :=
(br 73
(k 7 14 0x18c3281d84f0d616e0fc47843122318c20921843286b049144730108c616a0ec610ca2443581d84907e23c23c61091194531e42c418c278c224e1cc3d8a20611ec910f207618c35875079194530922a81cd2b0420d49385512511e3a48d1270821843f0551244ac2391f11a0d60fc4f121114531222d8909270e62441c8530eb06a244288f21ac234478d22e84882d8570f64681f88f06230811a2da4224423c790a22e84683f04e0bc2b8491cc71)
x88_h44_4_110)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_112 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd4178040100000000000) :=
(br 55
(k 7 14 0x4986509204f1266490b0c61c4305212441a224c3d8a20ea248e60d61d48d89092212238826871144970269aa4441a9250771242985b8630ee2e8908e22424943592e3c82882908211a1d4491271c43cc4987105115c86a560d615c498c10e2488598291e64b8b601108a0f43c92e23625c5b1a40ac8587906a06a1ec4507924467)
x88_h44_4_111)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_113 : ClosedState 87 238 (0x8020004000000000000000, 0x40000000000000007fd4178000100000000000) :=
(br 54
(k 7 18 0xce1c4598390f223e3642a8f60e21242a8ae1221446f039a36364779261620e42085112202a194288f603e144714ac244198490f40e2798910f2124288a60510e23d8570720a21e4388c6244498d600fa4a3e52b0630f62dc378db47c6904f07a0bc2388f04981a488771843cc1e8670a21c615c9103d11e19c6903d0ce1dc488931bc5b08d8c61dc18c5708f1a48b0910f649c97)
x88_h44_4_112)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_114 : ClosedState 87 238 (0x8020001000000000000000, 0x40000000000000007fde17e000100000000000) :=
(br 72
(k 7 18 0x9184d0ca42c3182b4941a4288631aa16c3786546c22c788920fc2d43a865444298468631741d42886923c0841bc530ba23c0ea90a0601c0f8371be0f41dc328089821347b89e4546d06d06d06c67037a3619c478d60de1ac71)
(k 8 19 0x7e14c388258da13c494258470471b45b04d07e3391a19a12c0f52b03d48c0ec238da0ce15415433a424341046d2346f0c50531160fc4844f11509e2d8672344783d09085b234478aa0820ce2988b11e2c46d0ca3480fc45a423444848f037a42368ba0a611c2883504705e1acb916a0b92ec3386b23c33c3386f23408e0de6291a06619c3591e368ea1210334348d046a2e19423c6d1a42d4938cd11a37823437a423e45d1dc0823783885a8d61f89188e0d62d44f0530e21bc1283506d45c104378ea468c62421743290f0750ba4781bc4105d1343891a3082dc1a91709a23c8d0388aa1343688d0a23781c82f0ce22c2348f0d61946906d18e3448a86b1d423c7987517422c2884689e1dc3a8c205d0da37869024a1a0fc8d18c5f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_115 : ClosedState 87 238 (0x8020001000000000000000, 0x40000000000000007fde17c000100000000000) :=
(br 61
(k 6 11 0x2d427831a4609e678468f90728592707519e1744692207609c3184689e1784682f12234445018a5208f1341e89e42c49c32837122318451ac23c4884f0cd122234670671bc6d)
x88_h44_4_114)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_116 : ClosedState 87 238 (0x8020001000000000000000, 0x40000000000000007fdc17c000100000000000) :=
(br 73
(k 8 19 0x4d2d42707e0ce378c504f11e328588da08f1343286d0e29589587106a11e2691a0c50d219423c588da9382691a11a31a2e0c64341a89389a16a19c6f0468a214c3786b1a439c19c691b51b05107a1b422e194b1172938308228e21b48d023a4e092468651a52506d04749c1043784d0e24683286d0de1986148411a1949089e0ca234248c6918208b911a48c49c1a88d18c368ea20a0654a48289224e2341a8c609e134298650de2384684d0323ac1a8510da47868a461d45d046a42364268f10ce0ce13c6d04f174910510821345c8b10b11b4314368714ac18c2684f19a1752306f11e31c268135250de23c4f03f0ce3186d0e24682a86d0e219c910b911e2c44886d1945b)
x88_h44_4_115)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_117 : ClosedState 87 238 (0x8020001000000000000000, 0x40000000000000007fd417c000100000000000) :=
(br 75
(k 7 14 0x6f1343285d0e21b41c43297218a4346d83510b19e2686d23419e468610d619e1ec3489a174124338da0da32a4619a21a0d48d0aa0ce23c3d8da1943aa2e10d1f21c48d04b0f61a43789a17432a360369721c41a91a3d4358598378ee6284d0ba19445c318651d448c858653b491)
x88_h44_4_116)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_118 : ClosedState 87 238 (0x8020000400000000000000, 0x40000000000000007fde17f001900000000000) :=
(br 57
(k 6 11 0xf308249c2388f08b2d404122c3786d2e48d09286f48c5101b0ae3488986906911e468660451242346908f1941c82486710463)
(k 8 19 0x4b0b64449281944b19c1ac33a4606a0960686b0ce3683392506d14c358c624608e1ac378c62e80ee798aa0fc3584320614c1046316a02b40c5985d24448c8183949c3ad1322c4ac08a2b8e70ca174034632440c64883908213455057039062318ce0410c6488da08a19c368924782083507208f0aa16c3b96e18c0f46f48c06f2e4530b619c4787745c15c3185333c22c2d8910ce08a3189a04b0a615c31922122338318b63291a24a14c2b8670670b62583b8451bc48c1bc410660da259160ae1ac2e83112322c3381948b0ba19c490670ae1ac208aa1b48f08b0a616c104570671341223388b1948d14423c091494478ae16a14c3f1fa07e469160450925b88f0470fc0fc531541dc7e88f08f11a298da0ae11c488b605723c208ce3485b8ff04e11419c2986b05d18c3792211e2445f8eb08d1448b03707a09119c458d23b815c1f86f1164687716c2c41ac338770de4881e8770ce1448f15471))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_119 : ClosedState 87 238 (0x8020000400000000000000, 0x40000000000000007fde17d001900000000000) :=
(br 61
(k 6 11 0x2c42881b8430cf1ee1a47704e06e22863244114328ce03d244938390922560842a8a21a46d047867124188410a21a473)
x88_h44_4_118)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_120 : ClosedState 87 238 (0x8020000400000000000000, 0x40000000000000007fd617d001900000000000) :=
(br 75
(k 5 9 0x958cf1347980de58a562342344886349419c28a4e388234690d90e62883192232832c2692244d17)
x88_h44_4_119)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_121 : ClosedState 87 238 (0x8020000400000000000000, 0x40000000000000007fd617d000900000000000) :=
(br 48
(k 6 13 0x3891a2c411e244650820d43888a06e23c1c85318c17a348174b90821c45507a3b83b88f0a636807c3692207e1c42a91a1a48b0115250921749111a1c43485316c0962446506a1c497)
x88_h44_4_120)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_122 : ClosedState 87 238 (0x8020000400000000000000, 0x40000000000000007fd617d000100000000000) :=
(br 47
(k 7 18 0x2887103891718c188450ca15c1ac2282523c114358a2488288311cc234478ce0820c644433922122478da10307e2286d1840524788d0ca1c40d24787111a3186d1e64b8308510e20da4883116c2441222a8671ec3186d17412245c69029082174388aa25c77)
x88_h44_4_121)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_123 : ClosedState 87 238 (0x8020000400000000000000, 0x40000000000000007fd417d000100000000000) :=
(br 73
(k 6 14 0x8d03da4a19c379150da18c9101340d0ce48a2614409c09c3191a38819c8d1223480d43888a20a1543485318c368c205111a1a527122073034630911b45f)
x88_h44_4_122)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_124 : ClosedState 87 238 (0x8020000000000000000000, 0x40000000000000007fd517d510100000000000) :=
(br 48
(k 6 13 0x10411e8b8cf12e15c6d1050970a4628e602917c2383b1bc0923787307618c4d03f06e11c4785b0aa0ec1341b8de0f64b87989313c650d722e1946702084d1cc45c318da1948b)
(k 8 17 0xd4b51da14c3141f85705f11c2cc531440f62982284115c2889a3981c8510268e625c5f02684106a398ae3b82b811c7312e288248511346304d12e09c1f8398770622b8ba24615448c2a8a611c37c2e88f0f60a214c7325c65041042194248248ba0922884b87212608a268510ba072124650a6398b603183f1cc3d87992313c2b8a207b13c2285d0e41ec798920ae0c44983919467023c5881a0ba958823648d8c104208611e0a42789745c084cf12111e084498ca043126328ce02712e2790107a0cc571441044986512e15c4908f1620841b81a86516c391b41441441a8ae0921340d4268a2324730918a60841a8da0a21b45b0db2160d4208ba0da0fc2985d09a318918411948b06d0ba1942462b82507b1341b4931231740ce26825126328920338da5d9130ba08a268958b61c848c9592e0f4124531046f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_125 : ClosedState 87 238 (0x8020000000000000000000, 0x40000000000000007fd517d500100000000000) :=
(br 52
(k 7 14 0x2421441a91625c478158c7022398219032420c623c570db0820d5171b418c478158e63081c8610ae1b42f88b16c46c9281a8411b49306d22e24c6706388b12e4545716e0fc328ba02b0928d81705f09a9283504112e1f83689714c1b4498d71741848b8530be2d82d84d19c6f)
x88_h44_4_124)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_126 : ClosedState 87 238 (0x8020000000000000000000, 0x40000000000000007fd417d500100000000000) :=
(br 72
(k 8 19 0x2211e228228958aa0924685118c11413c6104784a104550a22f84b82ba3e114858ba23e49c2e8d204522e2a91b11711a3481246911e07a0a42088d09a2a8c604111e2b86909e2882282287b07a3483d8aa0d4154490a24445f0228a20822345516c23e5a8bd184770278f6116318690c21ba1342f8a20622e8d610b11a1d8410be1ac18825c468aa1a42886b0c23b8ce05712511e908108c61ac434358d23b8ca09a19c2091305e09a188191ce3442342706711a2292601a91a22c31a4a0420d51b06d85b0c6468a61744782344ba4a3d83d8d611a08e14515236424478ce0db19e4684586b11e28863194314208350ba09a2dc7b0ce1ac931b411a928688410621147b07e11a22c490a624a1243d8c20ae1842286b1263283b8630820f6768a20ca348468650c218c5d01a48d11618d250bd46c2e8530f63681948d19c6f)
x88_h44_4_125)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_127 : ClosedState 87 238 (0x8020000000000000000000, 0x40000000000000007fd417d400100000000000) :=
(br 56
(k 8 17 0x1844b8e50da3d80f4328450d2484730aa16c114970c24783491f0de0de3191322c6984b82f99e12e094958391941943f06a1251cc33c3d92e3ec4d00a47312e928ae0514841043189a1b42b8b605f0f61cc2985b194678970cf0f6268c21211ca3087d92e08a1241a8fb1342b85302516c6f0630e31343085a86115c134308de3384b87308616e1bcbb19e1f2124571a48d033c4d0de7c85a834a1214c378ae0de3bc5f9761161dc318f90ae23c5e83d0a61b46108d05d47c25c630d21bd2106a85d0da3d8690de09a1bc631ac910688bd0c23987b0da0620ec318728c20a6368318ce0570de7b8d706a0c6338348ca1b45b23447c404339150c64682f86f1742a8650530aa3686b24493)
x88_h44_4_126)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_128 : ClosedState 87 238 (0x8008050000000000000000, 0x40000000000000007ff4000000000000000000) :=
(br 67
(k 5 7 0x17a0ce8e83484f1741844706d1c248c658471c403e18425a523f459)
(k 8 17 0x2084b09e0ec4a46103306a3383088618c1d4278910da26891848a520ae0dc278468c622c33a3a09610c2786323c650b305749c9488e8ed19c49c1f8512521d43191625212c1d46323c590ff0ea1644a4318458c23283286119c470338861261d84711613c0dc1d84701e08e23c6918c711290fb10c1941c8960650e29483886549c630610661240e87506a134590632563c9231dc24c3a8c50331262084689a0932e46282388d18d1d0cd23a0ac1d8468c61b4710388860cc244630961348f0bb16612c198338630aa1349309e9182ec630431220ec149260c634848896328468c509e0ec258498ca23c218c207e24c258498c6484590328c606c1982485912c770908bb08e06c3a8c60ec2344b1e40840d468a260bc27815c49a4e3445905912c8b17c0be918ff0930ea23c590760be23c2b8670f62089485f08613c3d8498c60c64788b1940369488f2462687f8410b20f618c651dc5d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_129 : ClosedState 87 238 (0x8008050000000000000000, 0x40000000000000007ff0000000000000000000) :=
(br 74
(k 5 9 0xbb09e3183843c99a08a1e44904717c4b06610c4741d83189a08a2e82306610c61)
x88_h44_4_128)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_130 : ClosedState 87 238 (0x8008090000000000000000, 0x40000000000000007ff1040000000000000000) :=
(br 45
(k 6 14 0xcb04d1e6444208592fc838268650b23a8224279062e8ef0651120b813c3a9063bc2305d0fa4944a8390951242c87621a22c498b90fa16424c651123bc47)
(k 8 21 0x1142582483507d1145703d0820960ec6d08e1c44f05709620c2789a04919c368aa07213c5105110f0462b81789e2062584984b11c6504f02109e0d46508607a338550922c80c42a86d0922385e91d19c24c218ae13c69022a5210c838228963782886d0ca19c278570de1e62189482c892258ea0711063386d1292562b8338490e22a8378a21261145904b1347307509a1442a843051072154278e20751c41084d07a0d41f8490aa2c82689305e15c258158350e2238ca4581b51d05109e134830b215432813432926238c62461b4494650820ca20c9588e1347908c92b11c0ac2482147c32c7505141c4742287d2fc950670421241a84303d08a2c822c4b06a02c6502497a434890491342f4950219263e84182488e2786f1840ac4a88907612a3183890905a2548f8bd4a42552703b24e1162386710612c1346319436c2383b1162185e8490492244a9251641949288913c5d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_131 : ClosedState 87 238 (0x8008090000000000000000, 0x40000000000000007ff0040000000000000000) :=
(br 72
(k 5 12 0x8e8330920633846f8670ea394950830ba4746508317a27812c2b3b405c1a8490ba2c86f)
x88_h44_4_130)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_132 : ClosedState 87 238 (0x8008110000000000000000, 0x40000000000000007ff40e0000000000000000) :=
(br 44
(k 6 12 0x2cc4584f1f623c2fa4a06a1344b07d0fc1160e83708b14457022a521dc2683b04b17c6f02b8ba0d23381985d2dc93)
(k 8 20 0x43c458ae13c2d8928c91e609a2a85b1cc1941f839a4a16c258be0ae3ec2285f0b613c6102888f08e10c1d83f09616c2b0248510aa9285b0962f8ce24a13c1a87306524e154571230fc0f41a85511e338d207e1169485d84f1169284583d09613c490ce368228158450ca8883b0490434945f1bc1543486711e17c2785b12511a23c1d84315c3346f1c41be929270df46c1b5070730be388698390ca324278ce498498f308a0ae1a41e84b0ce19437a5211a1341686507e45c148be10c0fc0f4490ce238cf0bf07619c8f4ac4640783307e09a11e4582306d16c1984315c0862b8f312c08a949271bc10c398bf49419c16d1b0e2498ea0fa434078658711bc1980d4158de03c138963b810c1988d1262b8618ed11a48c278961264948883b1162f812c2b0be09e4981e8ca3380e87d11a194958b61dc5d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_133 : ClosedState 87 238 (0x8008110000000000000000, 0x40000000000000007ff00e0000000000000000) :=
(br 74
(k 5 11 0x56338228de444278770be21234c0f8e60961cc3302ea322e47486183f11a378b605f48c17cbb06e14461)
x88_h44_4_132)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_134 : ClosedState 87 238 (0x8008110000000000000000, 0x40000000000000007ff00c0000000000000000) :=
(br 65
(k 7 16 0x510da1142484b09a13c3cc2184709e3082184f1541941b84b43c0740fc750aa1141146509a07e4a8be232154258ba1dc4341f80f06d02e1742485112c498b61ca3a42681092a0be3283f0650ce1b45a89547c6907312507a2883f12634c59)
x88_h44_4_133)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_135 : ClosedState 87 238 (0x800c010000000000000000, 0x40000000000000007ff01c0000000000000000) :=
(br 45
(k 6 15 0x5f176958d50b103615d1704b0dc02820d171441c86183913c0e41bc2b0223187708f0920922e89a0be1bc4683e91e308165250e64ac75)
(k 8 19 0x3b16a10c4689389610628810c3390623c468571a42cc0d22183b20c37c468ce3282584788a0cc6102a91e0d45b80f8390a20dc2b18c08e318468d710c258830451244f12907618c6f03384f10c234631c41244a5070663982183304320c4944f0ce1bc0ac630e63a88c82485103a939231dc0ac3386f041966046164328c6928d11e41bc2c80d07d11a218418392522484184913c464418631544a47304f0921dc51046a4a0fc7902a8494645a8632461444a47923c1f45e83f03f0a21bc2189a0344684187d0460ec2c8431243a42c91e1d20d4731842d45d85124424a608df09123c0ec711940e65c9210960ee1d45119c5f03b9060cc1241b8be0963a82587515c06c258ce166114388e60e612c338570ea2181e84906e2c89089e07a1449104f0e61146102687520c2086711a1441b86118c0e22344f0621221d84188619c0dc3d1945d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_136 : ClosedState 87 238 (0x8009010000000000000000, 0x40000000000000007ff41c0000000000000000) :=
(br 44
(k 6 14 0xbe2343ba524844308d06e17c3305f0de0d4248461a61d84782b06a1743d84912c1443088d0762d83e812a2e0e42681e8c241820c4f0690ce0d4288be4987685d0ca23463)
(k 8 18 0xbc208aa0b49384504b0c63a86d06f06f49c9483d8ae24e0ec368b60ea1842d91e04516c1d8930862343d84f0de288fa11a0f43e8510d222e0e43089201c4447507d0a2918ee07e10443c1e8b61141846309e144258790b508a1544920c3fc354349061dc3e88e24a23c3183c8ee12c4a4510930961e4831343b4468630de08624d1103b09616c3c87546c0ea148090f21a48f04b0f21d42888d19c650571061b424cc109311a2dd1b05e875494749110da20c2682d8831f43f06511a0845b82e07e18c8885b09620c2b09311a1969386a08a1544a47d0ee20c490750860d4258930c21446710b23c5f03543d88d0ae918e72e4464468471f41d81b88d1047a88c87910612c4d0b51ea3b4478ca24e1d23e83e86e12606c4517c5d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_137 : ClosedState 87 238 (0x8008010000200000000000, 0x40000000000000007ff51c0000000000000000) :=
(br 71
(k 6 15 0x17d231f6166288651e20e4248878551163182085f44c184268b217606c19457072184690831e648c7d1230ca1f4770b30c62dc8d)
(k 8 20 0xda3fc3a84d0521440bc0e84d1cc0ea1b8230aa1163681e85502b134498e63888d828a4e4a43783d8e60e21ec2788b1b47d0b106f0a41f44907108c2784d0721d8074269061f44112b0b108613c710fa2388d8510e60e4918ee0470ee918bb0760dc49c1e8a22c8588958750660fa1f83a87d24c7302a8e205c2483f09a2883e88a0e20e2164550ee1bc2287612b0721d43f01b1263888b1b45f02d0fa0ea1f47706e13424c470510da2580fc7d0921142686d17c1cc1c8b23082287b10607d15c368e20ec1b4470ee1642588d8be2520e4378a2338418450fa01d1f46d1291043982b87d11c24c3e8b207d1b45f1a43b4278118390f60bc278e207248c7708e0c21bc4984b07d19c5f0491340f41d8b246836813d2318620c368930a41c8d908a86e0ec5d81d1fe2c810c388ae0e44591b1a465))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_138 : ClosedState 87 238 (0x8008010000400000000000, 0x40000000000000007ff51c0000200000000000) :=
(br 71
(k 5 8 0x1dc3192547c11c388630aa1952b11908208a3b87b0ca938289290c61ec8d)
(k 8 20 0xea0cc7305512c0fa48c3d8331cc2589a0831cc1780e8710ac228862560b43e869082238208710b20563a87d07b48c770b524e0fa9289e0ea2320ec3d8fa1661d43d8e20e61ec1d8820f2268ae1252dc1989383723a1f43f01b1340d43983f0762184b0598e61c42187d0760921e44b15c5f0418860dc1543a89608a1c44702100a0cc3a85117c17c398750822c82284d13c1f4268711660f43c8ae4981350902e10c1ec288b213c8d03b08611c2784d0399263e83a8ee15c610552120430ea5a8c317c354770218930741b88d16413c6185f1c46304b0621ec2f86308d03b4944f0450c63b47924e04a0341884f0c620c430770f647c1d8570f46503087d37c1ec1ec7d0ee17c24c590930f63283a0660ca258930da7e83a87d0750fa32a320fa0d83b91d22217c8d0b10be1a4278aa338738ff02388309e628cb1c415c5f1660574a48e8289062346504107b08a328511f48b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_139 : ClosedState 87 238 (0x8008010000000000000000, 0x40000000000000007ff59e0000600000000000) :=
(br 47
(k 8 18 0x82468128aa1141544689a08a1545c82aa463780e84109a06a1351d07309622d231b4252134570de0fc690e708a2341a836a2e3384982b11b05e3983b11610c7982181b072338471f4124338310aa1b42c8378510364582a84f08a1b43e87608d15c1a8410aa13c430b31761f42b0b70ae0842c8450aa1f4731c418a2fc3e9262cc0e43b05612c1c48b2523281c84712909e0e42891a0590fc338aa0d42283141f0e61441a89a01a124468da1bc4a419c930760861a88b1946103f11d09a399210860420d43392606a24c1c82b1943883283906a258ea01583510c6f0b30e61981082b06a10c4b1dc18a0e42389622c1d88784904a0d42a8e61dc22c651e4124608e916e11a8d8650ee11a1643a86d1c463)
(k 8 21 0x11111a13437c3396619619c748f303087e19cb94a41d81843a8ae05511a5f89e19c3787306b8bf44413c368670e68ea4e23e4242181f8e608a3781542b08a33a520db4a43b1f44a40fc3a83d2cc4a43188b35c12c4587b0da65819d290c65f80b0058230862b86f0ce1ec7d02e03f1ec458630468961f42a8ce8e88e8ed0fa4a424d250ec6512325607e24c1a824c2b02e0d48b0ce18c6504f0ce194938fa2381cc498650b21d22b8370730d2164630ce0ce1ccb34741186a8de095927474bf0460581ec33a3a1bc1704306e0ac318930ae3a80ae1f87506e19d1d0bc4ac9486f08d1643e8760430761643e87515c0928e8c61263388e08e05e23423a4e0c62352b076278e21f61f428865a1e0841a81bc2886910c3183909a2488d86306a3a83a837a4e4a41bc631c4084318670f61f46110f24e01e4344903912c124331cc43c399292223c88d85148c77))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_140 : ClosedState 87 238 (0x8008010000000000000000, 0x40000000000000007ff59c0000600000000000) :=
(br 65
(k 8 19 0x6d0fa2384519c22c2184f154076338471642584d1250f62880d4458fa13445c1c84f2561346d0a22f82f81e9664ac228550da13412c8b1a44ac17d17069434268e60490ce3683506d134228551e41542292b07a1347701583f1f44985509203e1dc498b21c4278350a209a368ea0761142084b0860d40f85121a23a1dc5512713c2681d84f09622c6d0370ea13c228fa2364943b8be3280e44984b0a23280f8ea04a0e43b8751542681e467116124388da0ea3044f03f0420d4248be3182a8108ea0d42281d83906e0d4288ca21a19c24a4e096144108491b445c2a86d1340362f8931d23e87a8bd13c61)
x88_h44_4_139)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_141 : ClosedState 87 238 (0x8008010000000000000000, 0x40000000000000007ff51c0000600000000000) :=
(br 71
(k 8 18 0x2023a8770cd0ee3884d1640860dc258ea08a388ae0961342d4590771c41e43b89e0e21ec5715415c3e84509a23e15c551a40cc078750360f20ec5704510c0140e83508a258ce0c51e4228fb0d21f46103e81b2dc6d80d5191a20e41f44309a1043311612c1f43f1190aa1f41f84d15c1346917c19c3d83d91601f0a29489618620d270310c234c3e8863282687504d0ea2780f4268960b42b1c20a23288c8610922a83284906a1545f04d0aa348c60611161ed230570ea185271b41ec1e4268b20962f82f84b0862b83b8aa09e10c2c87b184424308c60b20e4650ce1a41841c8571b48d)
x88_h44_4_140)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_142 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3852003f00000000000) :=
(br 50
(k 6 15 0x550a21f8438a60dc0141c46f10c23810c7108e1d84f1291dc10c3a9030de258378388621243b85513414c178178761d41d44b15c1a4608490550da0c43a8c109212d2522c2c49084a86d49467)
(k 8 17 0x1121044a84d09512c2240f4b31ca2541144d1bc0723e8350431243a88d83e8560d4248de0de268ae0950ea086268490fa3789e1441271245a8e6254092929071bc5503992a08a1e4908a613c288398890a62b8da08a0794849503a8890f221c9512c484258c32322783c8da3382cc1cc950ce298470a20a219c4d0449ba1761cc3387510c0ec6f15c2544386702e095112378760821f4430ae27819d211c21cc888da388248cf04aa563383e8750e22783387113425412c3a9ea2883e84b06a254678aa0720f42284109a1f41d4198350922786d2221546f1dc1342087509212a1bc5512b17a2981a8550ea13c378ae0951246d0510da04510c4f087082378e245822c2986f0863e83e83508b07213c532540f2278570e60e4470752523b81c82389e2682b87306607213c530964480ee218de22c3543909e3883a84b0e60721bc27a4e338808891c208e258731b469))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_143 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3852003e00000000000) :=
(br 44
(k 7 13 0x21c6584582b9963c86508b1b421c750909963781e86d3f40ac3b81596e37c4583c87d1be1d436a4a49d1106507515c9386a07d14c15c8b0760ee2181d4570ca1bc3b88b12c4904a8de0bc21c5708611c22c378d213c3b8e206514c67)
x88_h44_4_142)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_144 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3850003e00000000000) :=
(br 61
(k 6 10 0x1bc28815a4e19c0de4586d1c4144388298510aa958ee1041dc4d0288711dc1383b0da20630d251b23289592508212c1f43b9e219459)
x88_h44_4_143)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_145 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3050003e00000000000) :=
(br 71
(k 7 14 0x14c09a6e8751a414c398da0751765e82d15c4045904f0e614c15c1984b12a1c4690751541cc448531b408612c4f0a62ca4a0a21542c8398da1d42547707312c2ec658ae9381143b8950251547309e0ee388571190ae3382b8530ce1dc594ac1c43683a8aa1f240c591ec09e388770ea1ec2c8891250ce3981c859092258530951a465)
x88_h44_4_144)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_146 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3050001e00000000000) :=
(br 49
(k 6 13 0x11b1be0ec1a92a1c445c1a8250551bc1c47512a3b81dc3d8821c4288691340a21a43a87b0ac8a84a8e20ea258451b64783886f07b0e21bd2b1940d44784904937c59)
x88_h44_4_145)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_147 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3050000e00000000000) :=
(br 48
(k 7 14 0x14c3c86f2543e87b05324e1bc9587b10410c8e84f02e11610e2187b1bc710950fa1ec22c598e208a2789a0e60670e61180d1bc2791204313c6e8730721ec8f0388ae0e23782491619c3d81b86d0a6478b20861ec6d86f0e216463070a323643d8430a61cc818390b21293046c8c522465)
x88_h44_4_146)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_148 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3050000600000000000) :=
(br 47
(k 8 18 0x1c92b09a2242b81e8de03f1140e86d0ee25447c4486d15c0e42488912a0ac6f05105a0e42b8db0ea1bc1b1cc03a224e51f21122284f0890e240c2492a2181683910b1443644a87e1c2379290ae1d80a4c30ae4040f43a8de0f21d8db08910c330e50752542548903d09237832d2915c228248410721a43c8da2581c8db0690921c41e8391bc2688d8650d21b42989606a14c258650da1f45722c2223f46f9160924448488b12c590390a21b44488183710c10c224388591bc3b0b30cc1a43884f0da2986581e87636c2886d1cc14c369163082b84d0650ae134410a21d42c8790e21a463)
x88_h44_4_147)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_149 : ClosedState 87 238 (0x8008400000000000000000, 0x40000000000000007ff3050000200000000000) :=
(br 46
(k 8 24 0xf41dc550da1861f42543f13c2c814c1e86d12a378470aa2522f88c83f13c2c87604d14c9086622207d1643b0590cc570389111122b86f0a22182b89621a25412c4d0ae0d212c4304312a378e609610c2c8ce1ce2cc6d8c306d1cc1e4398960a212c33886478398dd0860861a4398de3080de58a5610c1286105f0e22684f18c1bc2c8570770c612c39a560ce17c3784b0e6928ca0ee3b41046d0ae1641dc938c63d83283909e05c1942c86114c36c1d886182398630591122544b06d24e3d90e0b306a3884109a17c32877035444238718630ca2c80b8431f48b)
x88_h44_4_148)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_150 : ClosedState 87 238 (0x80080c0000000000000000, 0x40000000000000007ff0410000000000000000) :=
(br 44
(k 5 9 0x47c228e30359c61ec5d0ea0bd0ba134b90e30ea308cd22212d29)
(k 8 21 0x5119c3485d08e1163682b81a80981d116348410ae248088861261ec4b0350821d44512b1541245c8911741742285519c0ac22894863116404692546b0228c61242b8458511261d4cd09e116124339ba0ae18c499fa07622c288931b4710930138930961bd2b2c40da498110ae1acbd0720ae1ac690a20a20b8088951b60bc2b83909318c5d0d106e06e0941c8c612c15c8b0d6238ca09248c488379230da4a8588ca07522c228e21222887913410c2684b01783d1161443484b122498cb09a32824c0e9663440982a85d09a1a4488c61141a48b1ac15c1bc6b1c433c378671c61623e4348d61749514c15c24c490a21142385d8671741e4388670ae11d230c908615c4a89e0e41c44d1f41b410c498e20670961c4459263589387109222c530530e222c4d0148952f41c8470a2328678bb0ce3e824c4888b1ac3885106a134368651bc61))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_151 : ClosedState 87 238 (0x8008040000400000000000, 0x40000000000000007ff4c90010000000000000) :=
(br 72
(k 6 11 0x932cc1346089e0de1ec1584e1b61d8208470a6134451092421ac6d0670da1ac3d83d8962c8224590570de368be1840be135230b219463)
(k 8 20 0x1b43b05e0aa3381542907641824c890f212620c3d88b4949383907b106288fa2521ec3e92710444c8c8750554ac938ee12b20c3b87d0ae23824c6f08612c2b87b08913c2242084b22c1042589320c4d0790ae1f43d88e80509e0f43d88324c144448da1bc530248892f43a8918390da2244599a094224148490ae1344b1211168d8d606d17a19c35a4a1d43d84107d0f212c3d9262c83a83784d0d61d4b30ee0ee2284f0890ea1dc590590621d43b8b32423683b87d18639c2c879112458be0fa072154770760fa2083b88e24a11c4d0451ac4ac268a60bb0ae19c41a4a448298df1061140dc6b24c610770de11c5c8718931761ec2fcc548c12c9185f13424c0280f0962c8c61be4a4599151b612615c3d84106e12c5902f8831e4268590ae2785e8db18c0e4208510b21e47712722c65))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_152 : ClosedState 87 238 (0x8008040000400000000000, 0x40000000000000007ff4c90000000000000000) :=
(br 52
(k 6 12 0x1722fc418890d32cc0a61bc890fa104450390aa11c2989e12620c3d8531b420c3585303a10420c498ca4586e8650a64882b8531161ac304489261ec1f8b20da0da2285909e22c5f)
x88_h44_4_151)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_153 : ClosedState 87 238 (0x8008040000800000000000, 0x40000000000000007ff4c90000400000000000) :=
(br 51
(k 5 11 0x1d0b21143f06a45c1686503f1d424c6687520e2888c85309624c69)
(k 8 21 0x1d08a0d43e8830891b43f06611208a15426843484688958891b444c10926041114498290163583d1bc0aa1348903107e248410f21c4368ae16622c2246d08a13415c238f20da2ec3c8451dc4b0891aa0da2b8792523a84987509a1dc2247d12b09a1d44984b1162246f08b15c5107116a0d4708389231c29386686d25606a2484d11c3c85104906b1e4288961210ea378ee318388e71ba0ea2b87d87e1bc3e85e84f0d61d48903503a18c2b916348024109261261dc630960c61dc510571160fa498d21d4590450aa12c3882c87909622c570b707e2242b88b1a43a815c7d096134510330ae22c2a84d0e2378c21f61bc258499c60a21a43789206f0da5c8e34ac24d1b0630660fc258510ec2f4368ae4883e8410d11162b88b8c60571168f8ef12c18c0b84f12220c258a207a18c258911061f46908325612c7989108213c2450f24c65))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_154 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff5c92003d00000000000) :=
(br 50
(k 6 12 0x3f04b0b48e8ed03688b47c30c771bc25622cc502637c1041c87110c1ac3e88b0822242687111c378ae0771bc13c3892605c2b8a204f11603c2d0370d612c2788637c1ac1b84b11c69)
(k 8 15 0x450420b41144f1ac134368450e233806e8786d13411c1ac44843134671d411624c3e84307d07a1d46b0e22784981482d1ac3681d87119c3e89a3784184f0ce22c1123586709e4980d67e83e0d46f1543241e87103919c1f86d02a8411246f14c08a0f42cc7504f24c24c4d1ac1e4228930ee1d4448831543544986f0763380f4198de298498892463689616e2f414c4484b16e9585e92621e48c2a83c84d2243e8ce1121f4498da09e38814cbd0da3782182a8d6104388ea2b83b8710fa0e21f4224931bc13c258831b40923786d10629820c2d0aa354670891162b8a20ae11c0d43e90605120c2788610615c4b02391220c28855096338288470ce15c278e20892cc6f011c334a48a8248da0920fc168570964582a8470e2278a6116154298490cf2562b81f06a0aa25811cb50721c5271ac69))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_155 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff5c92003c00000000000) :=
(br 44
(k 6 11 0x4b0d607582747cbd0a20841c84524c053106448bb2f47689309309620c4701f1146912508612c0aa2481f0d23587711615c75)
x88_h44_4_154)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_156 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff5c90003c00000000000) :=
(br 61
(k 6 12 0x8d81c8b21443481ac6909a1443143e8450a224c5905920d2500c493086359131862263247704f09a1241ac6920c24c6285514d2b0490d21042c8ea1b63443788b0751061644582586b19426a4a14c79)
x88_h44_4_155)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_157 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff4c90003c00000000000) :=
(br 72
(k 7 14 0x374670aa1d20b46b0ca08a2c8710db08a1c4368590931945704b0ae13c38865256494368de0891bc510550a211c0a41a85919c278530ae0ae3286f1291ac388d21290963b82084b12635857077134388ea0da1dc9586908348c3584107d106268531251647b)
x88_h44_4_156)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_158 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff4c90001c00000000000) :=
(br 49
(k 8 17 0xda1143481b869122248550a223e1d40aa15d232165c82286949c1a8d623a07e2446d1c41220b5270ec4a4414378e206948c3886f1ac1a8a61190b42a8511222680d4830d624608c488ae0e22984d11c03a0d43a90606a1a46b07611c14c3a8911344b0379723a41446d8834a49388e8911c41d41585108a268351dc24612d2b01d8834acbd1c20e42885f85102a3488f8390a23b81b91f0a64944588e3281a87724e03396a938471a40785512212c59)
x88_h44_4_157)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_159 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff4c90000c00000000000) :=
(br 48
(k 7 18 0x4984b0a215c3787b0530ee12c288570c61bc134319266083b8711d4908670da244248268488aa1c43182251f0a241c338de0c611c4187d1a420c388ea9483583324638c5981986b0f6348750860da1c48684d18c1ae3586309e12c3387524c4881ecbd08e0bc288690ea41a4a0521943b824c650ae5e8328770e26e8358830389ba2f43b8830944881a4341142889a1ea0bc228df1b422c2183b093194358711bd2b)
x88_h44_4_158)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_160 : ClosedState 87 238 (0x8008040000000000000000, 0x40000000000000007ff4c90000400000000000) :=
(br 47
x88_h44_4_153
x88_h44_4_159)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_161 : ClosedState 87 238 (0x800c000000000000000000, 0x40000000000000007ff04d0001e00000000000) :=
(br 49
(k 7 17 0x2b08a23c1345508e1b4830de1e41b43c8e61c44a41c87924a1c47508f049154388510ea236938ee04524e134239061e43886f0ea2c83787706f0f28684d0e208e3a8dd0791b49102b0ee1e4368730911c4494368791d423c2987122c6901f01e11c2783485922c3786d0f21c43b8678471d46b)
(k 8 23 0x8306b2f47e8710da04f1e44887d0da1c432c718452241123586d2c41123589112323219c4896e1b52b15c0530ac6702aa3a40414c2a851112338470422560c45920c10c298fa05519c2489e0a649c3e8ee1b40ae5b8cb0ee1664187d1ac19c2987d2321dc710d51be1c47306da4a3c82dc1aa4a0fa1e43f0e714c0ca419010962487122c39440c9586b12c3b81ad2b1cc8f11d21a11e268448832f44a4958da1c4911a41441b47309e0fa3386b1190960fc8b06b1c406e1c4430f10e21dc8b1090da398258d69582b91904b1e215c5108b0d6328118f219c0ae2886b0ce21a4a062494124510f21ac278698391944ac5903507e23c6d20c7504504b41447c2c9160a63e81a83f1121f473029a4a414790cb1864886a84b0710d6938ee10522c1983387d1222181a86712c2443e84b1ac8f8771d46f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_162 : ClosedState 87 238 (0x800c000000000000000000, 0x40000000000000007ff04d0000e00000000000) :=
(br 48
(k 6 12 0x3f0a623c20c4588f4949385107211e22c3b8d20ce1c41d437a4a3c92b08f08f1222b8388ea0ce2441f88f1a418c4789114419c3a8911bc450228d214489)
x88_h44_4_161)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_163 : ClosedState 87 238 (0x800c000000000000000000, 0x40000000000000007ff04d0000600000000000) :=
(br 47
(k 7 14 0x710da1f41c45b8910ca1b52b0830ee1cc368710590ca1dc3997a0b2708458831221169387224a1dc4518c1ac418710fa0c30a61951f0e23187714411e5b81b07e056224570b3106238710790ee1c46307d11e1c43198616e1ac3183591e258478723484584887918c4ac4888906a3587307d0d6948de096122096184791b2928488670e29588912b1221ac6f0b20e475)
x88_h44_4_162)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_164 : ClosedState 87 238 (0x800c000000000000000000, 0x40000000000000007ff04d0000200000000000) :=
(br 46
(k 8 16 0x4f0a61b44888308b07d3d42683884b4ac8f96e2f41165e91f1cc11e1445ea563b81b88b25210616447843494388388ae3a86b8591161d41f4730ee3783887504907213c2a8228551842c8618f9244830489061cc378770ec134488610e21bc510da3180f51f0ea0ec398770e21bc17c48a320be1d43886f4942b84788b1123f43886f14465031a4a0ea1cc3183a0ee1cc488891541f46f19c1dc3e9210aa224368611c21c43987087123c1943385f0da4649112517e1f42b916116378d207d4941144b0660cf20c3b88f0e622c3e8d21222b8198571d41dc630590c62446f0b71c46b)
x88_h44_4_163)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_165 : ClosedState 87 238 (0x800c000000000000000000, 0x40000000000000007ff04d0000000000000000) :=
(br 45
(k 7 15 0x1c52b0e624a4ac18435889114014224530ac1c841877116224550e22e84487109623e1c41c84f174618571441441c9170451843b8458910ae388730da318458c307218437c4591211e22c6d0dd11e2f4550610721b4630891ac3f4185191f423c7307d116224711a41c42e88912206a14c9289117c4ac770e60d21dc7d1bc0b29292b11b0a21b4249fa0e44642286118a1f44703507e45834925072164b70390da3186c83b88917c218631c475)
x88_h44_4_164)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_166 : ClosedState 87 238 (0x800c000000000000000000, 0x40000000000000007ff0450000000000000000) :=
(br 67
(k 8 18 0x1ac278094731221ac5511b11214c1148f85320c20c228d63283986b164288268911f21b618c4584d1ac398ba0ba0841a83f1ba47406a3986b0891743283f114610d523a4345e822d251d21161aa0e0150a29281d116116268dd14c0ac2289224e13c458ba348288691b4122348510da47c2e8de20e3f49284f12b12249c92a3a23a6686d1c41943085910707e5e90d09e1b20fc4889a0a27e85d0da2521443499a0613542086d0461446f06f0861ac711d43542a907041086348510710d63a8358750ae1a45d02d0ba0de174291d20a2174831a60a27984889a17a1d42b85d0de348560910ca8684f07a1342e8288713f4134308751bc4519c164348711161ac1c42b02238c228758a648c7d0db0b21a43a84f0451841246185324a1ac378228c21f48ba4e0e90fc114378ce14d2b0590aa384229161b45b)
x88_h44_4_165)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_167 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff44f0001d00000000000) :=
(br 62
(k 6 16 0x928451ec05624d270f64941248c89e1c41ec8f08f19c1ac498ca3a8390930f61f88f87b02b0f224c1c89e07e1943b08a1b4570198770d63a87b126288908c90e219406c2b8754946f)
(k 8 20 0xa20db15c8f1263a83a82d81a368368f603da2e3a88910d1ba4989484496a3744b02a89e0ec5704497a2884d0752521ec790da35812c8d8350b62b82585b23c4a424c8914c3d89392903a358d208a0d43687502e07549c6b1bc1d43686b06d06d15c2d86b23c6e86e8d224c378e20de0f6368ef00ad171d41c46f49c9484483aa4e1b4948d21de0f41d84d1da288ee04f0c90660ec848da49c1b44d0aa4488c84d0963b8298a205e11c4985309a3481a8de1ec1921543c8ae144434931ac1d4358dd0de38812c358ea1a48f19c0ac3386b1da0d61b4389260f20ce3a88f0e22b8510750ee1c46f02b1261ac2986f1a41d41c45708a12c478690ee1b45b1941da0b46e83d1dc1543a86d1ac0aa1d4770751ac3689a1c41d46506904d1dc134750ca1c43586d23c63))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_168 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff44d0001d00000000000) :=
(br 65
(k 7 14 0x670920aa1f44d0ca1c40cc6d07124a1b4958790d60fa49c2a8ce3d80d422a4e08a8f85e89a1b4328d206b1260fc1c8aa134228710ca0421c46d0710ca1b44f0e108a0d23291e3189482a8894942283506d1343287d07e13c51)
x88_h44_4_167)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_169 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff44d0000d00000000000) :=
(br 48
(k 7 16 0x3a84924c24c3d8dd0c61bc710ee4ac0e2498510ae18c3684b0ee2982287113415c338530ee12c288388de32812c3686524c2886320c0a41a8b30ee1bc3a8d20e21bc1a87b0923581944523c1c412c1f88f1a416c570711bc89)
x88_h44_4_168)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_170 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff44d0000500000000000) :=
(br 47
(k 6 15 0x898390a21ac718670ca4984986704d0d6478ea0790ec228ae0d61dc3283291e24c1947518c1948087708f0ae4489308f19c6907500d15c11e928c63682b8690c63883e865162324938932562f46f)
x88_h44_4_169)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_171 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff44d0000100000000000) :=
(br 46
(k 8 20 0x2987920c1f46d8f61841ec4b0249062242cc1f86114c4f06a8f21843d8ae02b1f4258931d41d414c2587b0346d03d9ca1b46e8e20e2378128b31ac2f41d43086f0e212c4489e0e2224378760fa228258da2d81d4388620241f43b0711142783c8710ea1bc6d17c0ec37459a3e13c8a83d8830e22281d5291b48f06e83b0a64187106f1ac1c45f0309060ec3686b0ea478388751346305b0a620c228b30de04f3946d87124c3b49586f0ec1bc3a8c63283a86b1261668f8134478890f67289e0be1ac47847883112848da09a23c6319c0749486f0f61ac14c2f87b0d61144d0c116a1bc650e209a1c43291e0b612c0e8351b469)
x88_h44_4_170)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_172 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff44d0000000000000000) :=
(br 44
(k 7 17 0x1942d8610be19c2f42f8da1123587124c18a12c298450ca3c861029a4a23c6d07d19c3587115c0860ed250660da1ac4b0790e22b82f9ea0da1ac3887924c5d03f0a61dc3287907919c2e87118c0945f86b0be19c3b85a8510ca4187112610623c6d1a40fa9292b0da0d62b8de11e11e2e4b507a1e41b43e91d15c7b)
x88_h44_4_171)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_173 : ClosedState 87 238 (0x8009000000000000000000, 0x40000000000000007ff4450000000000000000) :=
(br 67
(k 8 17 0x450aa05120c6308916c20c448c208a1547b04d0aa348338690f62242282698a2c88f84d1ac3b4650ed21a1343282c8598530d21acbd4a46e8ba06909a9289291206a1743d8b2194358da2460d4238134bd0aa174368dd164358368ca2163846e85518a448448230d60d429a268e8108450610aa224670550ca348328c61061a45d09a0761247b08b9663ec768d10c635a4e02e1ac3285d0b2378368dd09e1bc7102d1c615c3689584d1ac16c498ca1c475)
x88_h44_4_172)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_174 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c71809f00000000000) :=
(br 58
(k 7 13 0x110823bc4981188b0141484d0658e61161b44b09e15c09e118511bc3f02387e46c8882e05107e3284f0ae0de13c2b8871344984207d13c1286d0d414432c498ca08732c570aa12636892829126378ef0931344906b09e15c71)
(k 8 18 0xf4298470861262781e8510fa04988e12c6590e0a2228ca03d08a288678451243e8a62361244584988715c21c531347304503d14c2782982289613c4905ba4a41c438a207d0a214c8711b0a62b84b126328d60e608a1f43284f08e4381f42f08e2b88588b0ca13c768fd12c2685115403d15c0b88b04702e2784b0351cc0450ac0683509e5b8cb02b086458d69282b8730968d85e88b0311ac27828a4e1080d4228a23ac0d49304f1be10c238391da3e84d0aa2980b8530570e61783e88a11c3f1a4222154451260888e61942107e24c571092422782dd2509325621c4907e2584984b11634824c5708b1a4531b41b434859a3e0690a28f84d24e24a0fc6d0fa0961188a20e2dc49c4506909213c328562983e8570a2194314531071246b02b07d1143689335c6f06516a3340e60ec6509222c3584f47421c2786f08a1e821d1d1fa08a2b84f15410c238f91341941f89309e14c124571b471))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_175 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c70809f00000000000) :=
(br 60
(k 7 13 0x710ca1341c45509e04514c2a87d09a1b41c44f21c314368b105a3cc2a87988b1261c46515c1543b4498ca1b424c6b12c09e5b8f30e22880f44f0ae1440e4530da1c40e43889a37813424817304334369960734942106a0fc75)
x88_h44_4_174)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_176 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c70801f00000000000) :=
(br 51
(k 7 12 0x12604e42414410c5709624c650693cc24c3c8de9482a8750de14c3e81c83d0aa7689e0621e4278768931d432c2586f12613c0b8ca04c10e3c8691f51f04d0aa0aa1346509e0d64ac298328862b81e8170ca3783f03c8ca1542684712c3b09303283b0d669a1214c5d9210621e46d)
x88_h44_4_175)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_177 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c70801b00000000000) :=
(br 46
(k 7 13 0xd21c413c870959160da1c43e88724c570570cc21c1c4570ca1f4430690aa0f4388388550ca1a48b03d15c438458da2984588708a15c15c750551a4368960c907a1d83308624a0e43886d14c6f01e8db1161b4b70251168d8cb08b086154368a608a1b4711ac2ec49859a3e07621c3e843096278248791b467)
x88_h44_4_176)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_178 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c70800b00000000000) :=
(br 48
(k 7 16 0xc42882704b0e62286d04513c07310e14cbd47c2786d06b0a6328670e2498648e508209214c4b0ce10e2784315c3b4398c50e23783e84d04e1b41a84505313c2a86f1a41ac4986f08e1c436812c790ce1c43787d0d61b5251741f41545d0d20f21262e8690a215c1c46f4948b)
x88_h44_4_177)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_179 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c70000b00000000000) :=
(br 59
(k 6 12 0x330420ac388351a44a4198ba11444c1143486d4ac134228510c21b424a4e378114608530563780f04e45c1a84d12c32c2582184b13475)
x88_h44_4_178)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_180 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c50000b00000000000) :=
(br 65
(k 8 16 0x17a0ca2784909a1b41c41c44d06d1543292609e1161246d01506a3380686d04a358650aa2e82e85509a09e3b4498ca288268530aa0aa398510510ba3288a0931163284389a1261b44f0ba1262a810835126174288d62589084b0d6026074bd0550ca1c4239a205d0ca1ac2b22c1945a85511412c458da348114439c60a21342a8e61160e421c4f08a248928710861162481e8491741c527194750268551d4198390750ca124888711141543685312c1541b44b174288f20454ac12d2704b1d477021c3997a8f8868511da3284989e1a461)
x88_h44_4_179)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_181 : ClosedState 87 238 (0x8008100000000000000000, 0x40000000000000007ff5c50000300000000000) :=
(br 47
(k 8 18 0x1be3288b0ba15c0ba928431163e81284b1ac15c278450a23882f44988b0b4958958d7116328458d11761142686b0a2258291bc0ce8f84d0de1f41f82188e18215c6b1a40fa1c42a8458ca0c43683324c1242a8d10e22b85e8c90a21f4898de0fa2288582f0ae1144d1cc0c40481303f02e1c44509e1b47503f0da1cc3a84984b0ba328328d21ae269060690e29385d0ea3b86888b22e1ac15c2e84b06d1d412c3a8de0ea27a4a3c81943b09e1a40e23786949c61)
x88_h44_4_180)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_182 : ClosedState 87 238 (0x8008000000000000000000, 0x40000000000000007ff5551000000000000000) :=
(br 58
(k 8 19 0x3984b0d64948991e1dc2e8650de02b4648286f0d2388bf025856114830770de1c45f1130de1c4870b70ca0490b25b91e17c1747105f0f63086f0c52320b21246d0e24183584b0de0964190e5a8358174590f30ba308410d24185f0e20690e61148311616c388510ae328358711ec4641347b21a2322b88c8731948f02909a1943887b18c134144650c63b88e9290a245c7984109a1c4870770e23781642691e2fc3286f0410de1742a8e20651ac5d8730da0d21c44d08a4185f08323644c7990e58a4e0771ec2786507b07c358358e31bc4382ec59072126208498390aa3081c8d25e82c92924a1e2308478d20650f68d83905f12620c478b21043ac2d8c21a4b547c7d)
(k 8 19 0x12610e0ec3d86b1061dccd16a3744d0458733344388a0a20fc2b8871262a8228dd0f623a20c630ee32822ce518a0d22c834873126358ba06124c3b84988b16c6d08b17c21c1e85d11610e7e8de07a1ec1f86905515c328228a20450345d23c22c36d0904621c1a42e9260b2278358930c23281a82b1263d82f8de0250ca3481c42e8be3782e8710650ac3790e0b2194934a41c8174898cb2dc144144590e20ae158cb1ec2161ed130ba49838c388b31262e85f0e30b23b8de05d85624c5d05111c7190e0358b31745f8470ac2fc2384d24c0e22881b07e2f81c8c20563b8d29380a28d9230b23ac30830916116184b717422e928611ec2420947b85623619c5f12511415c2987b194690431721720a4208310d2358250723780aa358570860e42b1291148703985d0a619451072164084298390ba1ec2a8c20654952324c1742c8390ae1a48f47c7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_183 : ClosedState 87 238 (0x8008000000000000000000, 0x40000000000000007ff5550000000000000000) :=
(br 60
(k 8 16 0xb21ec328c519e062418470651862e8678471c43640f42287520c3285f0d6308348630de3b8344268960b2194610e21743b91e09611c18c608f1184870450ca23e45c630aa0ce1246d0651742683b85d17c1ec2886310e388928450c21542e9260e21dc6f05523e0f4369165c8438768530ee2e9170591262a83509a16e18c3086b0ae0d2498ca0aa1a222c2aa563d80f606a2a3347b8da0b21ac3885f0c21dc1a83b8ba1b46f062838a1e1a44d02c86f0c6928ed1741ac350530ee1c45512b01222e1c4319061ac18c6919407b0d620c0d454668631ee368269170591541743523cb148c45c2c83986b0de24d1f0930d6116308590590d61bd232f40c43090b0e60ce23c2a97202e1bc3b8378932f5234a47d)
x88_h44_4_182)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_184 : ClosedState 87 238 (0x8004100000000000000000, 0x40000000000000007ffa090200000000000000) :=
(br 63
(k 7 14 0x7e09c2581f8bd16e9482c85b0430ca35cbd0420b42388c8720a64a44512320a2e8de06b03f0962ea5608e114214948ba378a224a1061590705b0962482d86a0b216c3087e0da1843285914c338218670a616c418de09620c2d8470b209a16d291748d1252520de314c316616c1221583507e124299160ce22c5d0db23457)
(k 8 19 0x1f9050591221d81b03704c158330d70ea218608b710a0bc4b02e87635c1e43a8850bc5711d1290ea4ac6f0ae2384887506d0ea1e448a4a11c530158411bc07e2282b0a6348590ca1843c8570ba0ba1c410c29a560ac7513c1b43c81f84d0ca1142c8511221846f1292561443a88d10c1bc22c3a86d4ac530610ba124368608750ba4582284d10c4b03b0ea1742888d0aa12c4f20c05724482a36334334368960e24684946904190a0ac1e44b0e214c6f11a145271dc22c1a4418574744687703b87507e1742c83522c6f16c0ac2392506d1d2124278459221d4830b611a22c288468691dc2ba4e2f89584684686f1229592908d0aa328790a2076144468d2418ce0650c21642e8de11c3044289e0a21a45f02b02b4446084910a14c2e8ae0611bc1bc5d0ce22a1d4338510911bc25a5649c0c22446f08e4342dc5f1a48303382886922d271dc6b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_185 : ClosedState 87 238 (0x8004100000000000000000, 0x40000000000000007ffa090000000000000000) :=
(br 57
(k 6 11 0x11c464948c120c20c658fe15c8d1160be08a0d48b1bc14c338258570b11bc8506a0ae388d208e20c3381584919604a298674a475)
x88_h44_4_184)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_186 : ClosedState 87 238 (0x8004100000000000000000, 0x40000000000000007ff8090000000000000000) :=
(br 73
(k 8 18 0x464018410418068d90706f0d611a5b90706b0ca958420550c21e5230be4143f06f16e12c2786910d1ac11c3791b15c2b06d0d21ac3506d04509620c8523a0da2b83c89e0da20c5f1241b42c8610d61a43788f92b17c5306b0de20c1ac8b0da2341ac1acd11061bc4682a8da948ba11a0922f88337c1bc698530530be11c8b0da1ac474378fd06d15c35a5238811c1f88f8be1ad2b1cc2cc06c830f114c144258f10e60b51f0bd1ac4a44286f11c20c468ba04722e37c46a4e2f8ce08e13c3c8378ce1b47506f0ba0be1ac710ce14419c2e83386f1c52924e37c5b)
x88_h44_4_185)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_187 : ClosedState 87 238 (0x8004100000000000000000, 0x40000000000000007ff8010000000000000000) :=
(br 67
(k 8 17 0xf8dd0ca1bc1942b8694742690d08311a09210cc70249621d49306a1c4348da20e106208490531d414c9585ea4e2443685e0830de1582a10609614d2723415c2483b0968e8ce09120c19c6b04711a388468de1b408a8f88d08d144349230ae938c20ce20c1442d0670c2468868590d6234451541ac4186d25219a4740ac3588e20c228921e61ac0f44188d4a50f0490cc1a441846a5248c751271bc730490a61b4468730aa0734448d83686b0e6248468ff1c42345349c7712904b4941990f16e0a211c368d60d62482383314c3842888d09611a298ce3f81fc298ca144468831091bc5d07508d0fc248531260221fc9091d1263381dc3589211a2986749c5b)
x88_h44_4_186)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_188 : ClosedState 87 238 (0x8004100000000000000000, 0x40000000000000007ff8000000000000000000) :=
(br 64
(k 8 17 0xb308e9391524c37821c2e8510be1581b20c1642885f4840ac2f87612c2f4418871ac33c258ee03a9829491d06a0674a4490e208220c358418b28883485f464498268338b217d210ee398258570921642f87109e05d21c258ce1960cc1f85f06a1243b5111cc3b8aa07e0931641e84f0ea4184983f1cc07e384730d21940dc6724e174870ed1ac21c6f0ee2d81a80e86b20c2d86f04521c21c7708303707e10c8708e15c2d8438d61bc4741f8871cd291840ec2582b08607e1c45b02d8e241c658571cc1c49388722e0ac6b05b0861cc358471bc7f)
x88_h44_4_187)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_189 : ClosedState 87 238 (0x8004010000000000000000, 0x40000000000000007ffa520280000000000000) :=
(br 63
(k 8 19 0x12c1f8c21142484d00d10a19c218428c62a85f84715c124268d608a15c268630aa0d630c2083906e15448886328135290962889481997e0c630c2188f1943583588e1445f05f092494948330bf18c12c248aa1a6218ba0110be3189185f0a23589288f10c258b203d11e3184b08e16610d291d4076238d30d63882d52924e1223c41b07607a244618aa16e0ec2a84b11417c0782323212c6116c2fc948b302a0a4698430761ac1981d8b30aa3281983b0962385105524e1441d8b6438288b90760a20d4338c60742446b0b707606c2a86b4a479)
(k 7 15 0x238510c216c1d8430434ac13c0cc3197e0860862b8610ce0ec2596a0c610c2b9291442f817c198960ce948f20729225a90f1a63a42f8b60bf12c1985b0c63291e05642c5d85112106e13c1a42b8c119e158c60434a4330488672fc3b0f305512238c198632fc4b06307e124158698e50963392716c870510b62324785c8790c63b8f50cf16610c23c631940864388f1a63c473a564a46b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_190 : ClosedState 87 238 (0x8004010000000000000000, 0x40000000000000007ffa520200000000000000) :=
(br 55
(k 6 8 0x1220f43a83085b04b19c4652706719618c2144b0aa9490e11d18c18c258860821343882b16c0f4258911ac7f)
x88_h44_4_189)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_191 : ClosedState 87 238 (0x8004010000000000000000, 0x40000000000000007ffa520000000000000000) :=
(br 57
(k 6 10 0x7a338570be0be2d88688e0d21547903f08a0642d8de07a0cc4a48c88e09a0d42c82188e3785b21c2fc878151a60a41981a88e0aa17c5b0751bc7f)
x88_h44_4_190)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_192 : ClosedState 87 238 (0x8004010000000000000000, 0x40000000000000007ff8520000000000000000) :=
(br 73
(k 8 20 0x13c0f42a81f08e1442788e92908e3c8c60fe16623c5708612c09c238b711e3184f1940922392507e11e11c1f83718c4742c84b15c2781a84d08f1948718406a5a8bf0c610a07c478331842881f84311e328be0b20520cc258821441a823c5503a3280e85511c194288be338474238ae18c1945f09e08e23c148ce1340d42685f184690d308e21a23c8a8471e4308258470be48c6709e358258351c42d434c788bf04f08e3c82f84719d271cc19c308ea08716a1d41e8c21cc288fa17e08613c3388e0c21fc958730f413c330eb0be13c218158431a46507ca4e288ba08a0fc3e84384391e0ac3384949c30c938960fe21c738bf07a1d412c671743042e8e611e2dc1f85d1845b)
x88_h44_4_191)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_193 : ClosedState 87 238 (0x8004010000000000000000, 0x40000000000000007ff8120000000000000000) :=
(br 70
(k 7 15 0x18c2ea4e0be3084f07905718417c3485712c3191e0ba0ae11c3ea5619617423a5239812c8f02f926958ce24e1cc770de0360ec1982b0490a248c630552321dc3186f10c25836cb5186464228258c22f81f84906a06a2e8e63f80fd2509e11c2f8670410ca02c0c83189310c7c8510be1a48f0ee06524e198f707a0c624c590361847f0de06613c378771cc5b)
x88_h44_4_192)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_194 : ClosedState 87 238 (0x8004010000000000000000, 0x40000000000000007ff8100000000000000000) :=
(br 65
(k 8 21 0x3e1a43106e19604e11d271e40ac068c20f23f4350d50cb06a1f4450591041e4470a208e1041a8510fa2f88e8610d61f49119c3f48a88603718406c1b8ce12219c1a85117c490188470841f80d4358ce1252713c2f42f84388a12c12d2908e2a87e88e8ce0921381e9aa1aa239151cc0fc1b84f22a1fa4941583f4a47511f08e1f2385271dc1342886908e09a2f87d0c61e40340e84d07a0ac134431843cc238631aa3387c833a56278258652522a91e04309e489210771cc33806c2192218421c7349c04c218734a40b44984325207c288aa2e894894a221661943584310e9380903e11e3c84b11508e1747307325249c2e80d01f124278c20a203630c6b07d474278be1f207e948ea09649c7710723a3549116c24e09c1786308e1bc6105f05f49c0d83319c4040d833096398478730ba37c9389e24e43c3084907a07e2787316c8d)
x88_h44_4_193)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_195 : ClosedState 87 238 (0x8005000000000000000000, 0x40000000000000007ff81b0080000000000000) :=
(br 53
(k 5 10 0x47a1a0fe1dd27252318948ea2564a44b12915c22c3a88f17422c2e88524e4a469)
(k 8 17 0x1942c86d03f0ee19436812c298790da45a523a84788b0da11e22c3c84f0451c52725231814436842a564788a88f0da41c389161fe1b4948c6348228750ca1a43886d0dd2561d48c84b0c218c328690da458ba2322561d41d44b23c1d42c8610ca1b48b04503d0ca458ba11e0ba458d2047a324846ea4e4a46315c1dc3286d0f21c411e9392918c1e40ac630da2881148b0ca2e84792b1a40da458ea2d84583b83ba4e4a46312507718c5107d1162e8458d21d45f08b04b16c8485f03f08e10c2da5216e1842ec22cb14943a85983916c5702f8590ca07a3aa560b74943a8ae28805f2dc2aa561dc2ba4a08f0ac3b87946423c658b747c194948770363a8c60860543288b04311e22c5b0bb06607a1948b08f16d290470e21842f8330ca9385c841096164748a20a2124328c62e8fe0750661a42b8a62522581fcb51ba0ee15c3486d1444a47918c1b42b83b8a21743487516c67))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_196 : ClosedState 87 238 (0x8005000000000000000000, 0x40000000000000007ff81b0000000000000000) :=
(br 55
(k 5 9 0xdc17c8b2320b28e81dc6306e2d8df0c305d06a0fc3891616c1c42e8d634d27)
x88_h44_4_195)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_197 : ClosedState 87 238 (0x8005000000000000000000, 0x40000000000000007ff8190000000000000000) :=
(br 65
(k 7 13 0x1843b85b09a0790be9388c8654943b4370790be344198452162387c90b19c374768ee318018e90c304e0fc19a4e0aa9483291f08e1ac368960da08e3086546412c2f88588e09c3746718c5d03388f02a9491f25641442c2c8be256288d206e4648e88b0c70be1148a86549c6f)
x88_h44_4_196)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_198 : ClosedState 87 238 (0x8005000000000000000000, 0x40000000000000007ff8110000000000000000) :=
(br 67
(k 8 18 0xee17e11e2888c88e3480cc2888b1a4550d321a3c46e8c61aa1d4348ae0754344788385310a348428530d28e8ca1130665a8bf0a211e328ce0aa4a45e88f07a1348688583b0d2328dd1ac1440ca3a86b0d218d291742fc2385111e34c6e8111b40c41f83586312c3487b90b1a6938de23a1944645d0b501611c3285d0da948e208f1aa41c690410de2a85106f174368478ca05318c8581b0430c2918ce1f20ac248111ac8305723e20c20c5d0d204920c3486d0a60a2194670531bc6ea562c80a48b0660ec0646b02910c3748e85d14c1c84905109a1942e8c60614a4591b22147f02b08a49c5b)
x88_h44_4_197)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_199 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff953c401700000000000) :=
(br 50
(k 7 15 0xe4288410bb1d64748688f1a412c288691bc14c259a609a1ac37825a022fc4983106607e208e60d20d2378330a21045506b09a24c2cc850aa3ac49c511241da1451512611c2c4288de3682485310a1c42583492309214c38a5245823c712462e42dc4108f14424c2288f12467)
(k 8 17 0xd34ac278570c603908a12c3988b18c2785f86f14c2b8e20310825882fc0508b10407c168de388aa09311c0a83d11613c49c3892907123c2b82b89613c48c532140e218c3580a1dc20833154491230ae1bc14c2085704b1bcb10aa268428258930d618c3b8aa13c3e4498cd09a3b46f1443741f85319e1760bc0bc6284f3344341c88f02c1290104924e10c2106b09e15c218530fc8510711e2fc198b50de398148510de458d2022a122fc6c8e20e22085f8010164ac698658931bc0a8d20b14ac1bc691341541e89208f1a45c8550de288ce03d02a0a4198d134c31c388390570c64997e1441265f815093116288d211c12c3184989a0ee288471bc6d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_200 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff953c400700000000000) :=
(br 48
(k 8 16 0x9383303107e18c0bc331a40848283307a3787983d14c1342089612b0460e44300f8de08a0e44712c11c5307a388728bb0514843783d091a56344298963586d10907a09a0d46f0da39823c3686b4ac1c437a3e0de0f43588a0da2881341a9052ec108d24980661144996a9381523a0f424c510710e60d4268de3381bc2b08a0e42886d06d1cc4a4330bf0e623c3685124c1cc5f8a60a21b4498d60de2fc671940921a4f11ba17e2586682b10a094248498da194124714a48b)
x88_h44_4_199)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_201 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff953c000700000000000) :=
(br 58
(k 6 8 0x34c848690690da2388c8691941b46f06f1a62221241e9161721a47302b0cd484458490471cc610930d61a4308471b529)
x88_h44_4_200)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_202 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff9538000700000000000) :=
(br 62
(k 6 15 0x3188b2fc478454ac3d24e07c38c7784507a1984992b08a2388984f10f2029392b05309e728a207a19c6f08da4e0f4808ee0e218413c5c86f4a475)
x88_h44_4_201)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_203 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff9538000600000000000) :=
(br 44
(k 6 11 0x19c369a61a43307319614c3587a17e1b42b86911c34c398550da22c650b909613c510730da24c1d4bf0d61a4458de06d11c3487586d0aa22c348152fc13c348671443281f86d0c219c398531bd2b)
x88_h44_4_202)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_204 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff9138000600000000000) :=
(br 70
(k 7 17 0x14c4586d0a21622684546d0c62c81244797e22c2390f01b1cc368c222214c368aa0da24611d2b1941c47983885349c69039a2a34c5f83b0a618c2a8144b92121843886949c6702b8530c23986d0e222c1cc1c4670da22d2b1d43348182686949c2a8318ce1b41641c8410d2918de08e14c2c8570ea022308308d90de2a8938ce3e8398550da384748298570691cc288550550a21a46d49c77)
x88_h44_4_203)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_205 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff9138000200000000000) :=
(br 46
(k 6 12 0x8d0672fc2483588e08e3688b0f311a46c458c21c43e85508b04d0d61d5150da0dc6f02987e1cc2886f0bb0d21cc458ca0e6184458e12342591d03491a11a2886519d27)
x88_h44_4_204)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_206 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff9138000000000000000) :=
(br 45
(k 6 12 0x930d23a45c8b70590d238c1f88f02746c7302b06b0fa8d8730de1a46104711a3687284b16a0921448d1823382c863096458184249ba0720c42486110c1a4510da0ca1b43085112c1443484919d27)
x88_h44_4_205)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_207 : ClosedState 87 238 (0x8004080000000000000000, 0x40000000000000007ff9130000000000000000) :=
(br 63
(k 8 22 0x1f41c8a615c7107d0ae19c3188a1242687684988e2883185312602a5e8238350a60f51f02ba4e1c82108a41c1f4238351446102105a11415c610c61043a45107219c248aa0a241c2b81e85108e958b205118c1988b00b0a22b83f1231a60cc531290661e61d88e08e2a8ca1a208e42c28a562d41543ea4e1946b0ef0bf0d63bc0a83d4ac354498a2126838471b41642186108212c1169582d2fc9381681511c1c82c8630a60e424c550590ce1541c8ca12630a3e20e4ac510591d212c3388a3788982ca3a15c9185f8652461bd271744ac41c298570c63086c8b90fa2484103ea221345108b0e91c2958b24686d91b062104248468494ac1bc46a4e0cc7305d8b211a2888d8f1042144610e20d33c47e8eb11a958ea024c0b19c1596211a1cc358a6124124610821941942a86149c5b)
x88_h44_4_206)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_208 : ClosedState 87 238 (0x8004020000400000000000, 0x40000000000000007ff9590000200000000000) :=
(br 50
(k 6 18 0x1090d648401f0843a8c60fc2c8330ee1ac2f8fe072074378e61822e4398490b24a43d08508f49c5302883a0e42288f0a62182c9160a21644f0510b217c67)
(k 8 22 0x1f238c248730104851d6124b109e2f8238d60be1246d0730fe12c248c20de3383586d092184258592dc13c2386b0ce1642589a0b10fe1cc6184b082959230258734ac8d8411642487c92318527035896104198588430fe114358611bc2aa5206f4a4958398d60aa4543988512c3c4398b23483683d0c24242485504713c3380fa1bd232e4248fe3182f49484f08e1ad190aa0e32260c4249621442c8be0960fc6906106610c1645f09e33c1f8e609e1fc238fa4585b83f88e1343189086304f185291d41cc4586f0960ea19c631050de2c45ea4e3b87c8730862e420658a46144248590b70fa12c398c20be4a4618d21d48f0148390311fc368674ac4ac5112b086214288921e22c83e84106749c9485518414c4786f0fa03d0923f8c61d40923f84303e23c6109e036184670d69182c8671a493))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_209 : ClosedState 87 238 (0x8004020000000000000000, 0x40000000000000007ffb590000600000000000) :=
(br 58
(k 7 12 0x398821443485904f0e624823c2b1c211e2f82586f11e22863184144248590d22383184d1dc0fc2680d06918c248da07e1243688f0e63582183784d0d23984b09e1761ac258da18611c398631e44442787f1241bc11c2488b0e61bc7f0491b41244f18529)
(k 8 16 0x2291f08216447c228c317a30808b2c4491a2304850372461f4611050921fc41061092368248410ee3282f8651652b03f86710430c7908f1641142488f1852901b44284586d2e4394ac1b42291f10d0fe328630aa1f441083a5223e044630d10e4228c225618c3083088a0da898b2378948328790d1202195274949582587308e17c590790ca4544340484d0c22f8d60aa1b43c85887909a184398ce17c3ba3a0b21ad1f03b84d2ec9590b1071ad190218651241a8530790fc7e9160c20841652b23c4a45881a8670d6308de348918cb09609a2383585f0ce11c690de1621946107f1161e637c4784948c18c8285f0de3083683691612411c8512c1847484910a348774ac51))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_210 : ClosedState 87 238 (0x8004020000000000000000, 0x40000000000000007ff9590000600000000000) :=
(br 73
(k 7 17 0x758490510b21948504f1e41d4288da0ca18c228750a22583a845184384188470de0de17c2382f88f12c8501c8fe13c1b84708a144144478be1bc0ec7d1844446d4ac42c5d825a5606f0da5a8f10f2168588f917a0e45f08a0661fc2f8550de1e42c88e9382c90b0721e423c2f8da154424928c235817c47a5649c2388e85f184378551a4354328410aa49c9583086d0ca164288be1764ac17c478b20d4308211a467)
x88_h44_4_209)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_211 : ClosedState 87 238 (0x8004020000000000000000, 0x40000000000000007ff9590000200000000000) :=
(br 46
x88_h44_4_208
x88_h44_4_210)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_212 : ClosedState 87 238 (0x8004020000000000000000, 0x40000000000000007ff9590000000000000000) :=
(br 45
(k 7 14 0x5d46c1443485d19c2485b863126368770961cc18c1f81d0ea0ea88824896174174730aa94895823c70a5646c930550d22cc6e86d18c2585d0479621641651b0f2278738c308a1946b49c1141a823c5907a318750960394ac24841174288fe11b0da2f45ba5649c0dc2f8d22321045d22c09200c068350da23c6307709e07a8d88f2462e88d821a521e45111b2124849385909e1d4368790d6498358371a461)
x88_h44_4_211)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_213 : ClosedState 87 238 (0x8004020000000000000000, 0x40000000000000007ff9190000000000000000) :=
(br 70
(k 8 19 0x16e0fc3786ca1630c12447896212318189260ea7c82086f0fa0886086d0640925c87f0a418c22c1f8930fa1bc4788224222c1246d2c4116209729483e817c458420cc41036a560cc4903113d2704b05d22c3285b0fe1b41b42a85b0be1bd270e4174478491260960964942984922c4982386711e31a5612612c1fc3388f18c2f86d04b126218bd0de938c21a613c908930651169180dc2585f1842685b06113c08c278471b43383f8770c6458258ea958a205d83b0b65c9010c222d271a41161fc368e74ac9486588f0ce0ce1341e8b61b43f4299165886907d18459)
x88_h44_4_212)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_214 : ClosedState 87 238 (0x8004040000000000000000, 0x40000000000000007ff91b8200100000000000) :=
(br 55
(k 6 12 0x2261ac2392725212c8b0791dc256144930d23289383888618c4a41083d24c3b92517c4944592909619c610930ce22c5d)
(k 8 17 0x478470ba24e16a1e45f91d24c1848c86d02d1c42586923c63012c3e9163483c83484b24c630aa0d212c5d0690961f21e48b1c43689e0630d24ac9391e1622380f43092622c4f06903d13c5d14c1b422c6903ca2a18c4985a91e11e1c44b49c570238a20cc1442487e1140ac238ba11e3184783d08e12c7111d0a216a12c2392623c690dd0710c64584711e368478b70c63c8be08f08e9392903d06623c2f84f08e4984542792623c690698710f24989616a12c23d2b15c34c5d1ac06d23c1b88b18c11e498198962781a48f06e0fc278a606923c22c859262f84784708f13c6b06b11e1261a491a4e2b83747885124c458ba32834834a5644c0f2194298412129190f0aa11e2f8478511ba349263383e8288531161f4238ba1162b82488f08e1446305703b0a612c5d03c98248c6349c77))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_215 : ClosedState 87 238 (0x8004040000000000000000, 0x40000000000000007ff91b8000100000000000) :=
(br 57
(k 6 12 0x24617c8f24208e4583c88b2f423c3887730c10c6086d0ce07a11c5f04709e1b42f86749c930959620e41988b08224c5d08f24e24c27824d1d11c23c838cb19c6909315c11617d2b11f0ba208790931a46f)
x88_h44_4_214)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_216 : ClosedState 87 238 (0x8004040000000000000000, 0x40000000000000007ff91b0000100000000000) :=
(br 63
(k 7 14 0x6984305f833184288530330962f8148330a2338198511949304796a0cc2fc0a8330e41e84911b1444ac8d83b8a2328c61720be124bf0e711c2d42f89314469833851232104498ca2e89289306109223d2b15c072958938e210424c510630d612c611bc0be1252b24e10417c710ae1bc73)
x88_h44_4_215)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_217 : ClosedState 87 238 (0x8004040000000000000000, 0x40000000000000007ff91b0000000000000000) :=
(br 44
(k 6 12 0x570fa4986909322c1cc3e88f0e21a40848b18c1a44591311e2e8358fe0fa13c7884b06918c2f83c91e1fc3587305d22d29)
x88_h44_4_216)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_218 : ClosedState 87 238 (0x8004008000000000000000, 0x40000000000000007ff95f1000d00000000000) :=
(br 45
(k 7 14 0x458b717a0e52b0e62521141c92709a0e233926038962958930d62881541a8a20e4248c600b0963883d08a3d4318410721346f0b90e60920924586f0a609628a560e4751230720ea23c9303912623c5703f11e318ca0b30722b83b0dd11e3183503b14435c479260821ac1a84d1bc61)
(k 8 15 0x3886d07e14c2688f8ca0e2104368ce1ae47c1f8330421662288f18416e3687304119c23c2283918424c710390460dc2a841194570108c217e11c7101c4bd042238bf0370e20c22982b1952b1d41f4194458610e21b4494458fa24612c0982b0861043e8ea9584584307611e928750ca2b83882391f184368168190823287524c510650a61ac49828a160ca0c48586149c5980fc614a44a44106b11624c18435a520a61ad271c406e24c7103d0ea0dc511091043a461072228de0ce14c478210350428f8150bf1d41d46f0550962283302186d236958720ca0cc308dd124226959270de11e1b46509306a0ac33886208368930c20fa228338550964787707709223c6514463))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_219 : ClosedState 87 238 (0x8004008000000000000000, 0x40000000000000007ff95f0000d00000000000) :=
(br 60
(k 5 8 0x5c83b0ae1946304b24c22c258de0450a6144931191bc32c08c32972082308ea0490a60846518d29)
x88_h44_4_218)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_220 : ClosedState 87 238 (0x8004008000000000000000, 0x40000000000000007ff91f0000d00000000000) :=
(br 70
(k 8 15 0x5b11e15c338478aa09a1543785303a8a618c2d82b116948f205311e22c23cb94ac3900686d46c0b4378930fc1a8268550fa0e4530390ca4781588f24e0e4791040b61b42a9160aa43c3c85b0fa9489223e3ac1d81b06a3c41b83190f0ca16c338320360d44112b12c32c1a86711e42c5503c8b611e318fa2881cc2da361e43a433a421d214c339260aa8c8249070ce8e80d91e0572fc878330b624d2512b0921c81042aa563284642aa564580851b20e0ca928671bc61)
x88_h44_4_219)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_221 : ClosedState 87 238 (0x8004008000000000000000, 0x40000000000000007ff91f0000500000000000) :=
(br 47
(k 7 16 0x4911e2dd2b0570661043091a04114c1982b8470621c52b1d40a62352b0ea1c83a82111a1041983910c30c4b0d91291842488a1ac1541c82a8791241a81c8a623c208c60d618c298771290ea268a211a0e21441448d0721b42fc1e8c29583a4510ce1041ca4e09219c0ec530a21c46524c1940e4610e207a0cc3c8612340e2948090723a84b0949b630c1c8931445b02106a1c46a88f06518c8b)
x88_h44_4_220)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_222 : ClosedState 87 238 (0x8004008000000000000000, 0x40000000000000007ff91f0000100000000000) :=
(br 46
(k 8 18 0x3e8bf08e1d41984785f86b4a43d06d0866989589283f096298330490ac0ac431230fa358a207510c2383305614c358de06e1542186f19c1d41147d0ce1240ac5106b1b463059a4e0ea2386f07514c11e2986f14493059a4a124198299291863a86f0410922c43085124c10c288c61341248f16c0663e84b08f24e4a44704b16c378308711548b03312b2d42383388f104388948a22f81f88f0571261bc4108b0a634c6102d88f2161bd2b0e42483bd2b1d234c18c338862891a03f08623c1ca561ae23c41092126464248370be2883985f1c465)
x88_h44_4_221)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_223 : ClosedState 87 238 (0x8004008000000000000000, 0x40000000000000007ff91f0000000000000000) :=
(br 44
(k 8 18 0x931163ac46c47a3a126618dd0b707e22c0ac930e71752705d06a1243381a8550ba18c8f2fc0d30d6588ed18c4ac6f0ea2561d43903888f4ac4b05f18623c6a8751440b09191d0be0ea308734a50703d0b61e41b41f84507249819c478c61142f8a241c4243c8711263a8788711a62fc1a8ba1781083511e41c1c84987e12c0d45107508e0d45d01fa5249c6f1041165a8dd06a0361e45f86f08a3e8958bf08a2a8370960ea398a61ce17c1f88f0470760fc4788b49c11e9597e2563543a9250711bc1c84785f1440b08b07509222c7d0961cc5303385d4ac17c2e86724c478822b82083c85d1261263185748c1bc551271cc650bb1261763e90f079246288678371840ba125293ac43c328b62461f4f103d0ba484478931041748b09617616c0d4298492e43c85c99622c308aa17c8d)
x88_h44_4_222)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_224 : ClosedState 87 238 (0x8004000200000000000000, 0x40000000000000007ff91f88a8100000000000) :=
(br 45
(k 6 11 0x45406c1980c8350da3185d0d247823847a5649846c93892126188790d21043889e17e11c304248710da948ae08f03f11e959261d45f)
(k 8 18 0x4582287904e1162a84714c4ac2a8be01b23c154178be30809c1fa523281d88b08f09e17c5508f07622c650f2109072478c231818c1391e0fc2792b24e3482a8690691e4092468610aa1a48b15c4a4348611aa10422c478be15c5d0410d21243082b82289e1a48b03485d0c21943191e15c3c4470610d2218188610ba2f815c3184e12c2e89e948ea049154328478571843485d06107a154328be11d15c2f8478ca1743086949c3a9260be08d17c630ae08223c5d0148474a47512918408e949271a41e60d41f86949c931b40be10c2984f08e1387487e06c1942385312c0064786d0be318468bf1a62e85708f08e15c6902184923c2b86d0be11c931c408624c2f86d4ac09e608930ba15c13c2e8470ae8d8820750be11d2b0c408a13c238c611607c5d0ae0da15c2f92638823c2ea4e24c4903a91e23a1584702211649c9311b17c6109318e13c455291e47d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_225 : ClosedState 87 238 (0x8004000200000000000000, 0x40000000000000007ff91f88a8000000000000) :=
(br 44
(k 5 10 0x348498458ba1a4328790ea4783488b06612c3884988f1744f05d08a0f43c87517c4a43a88b08e1e457)
x88_h44_4_224)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_226 : ClosedState 87 238 (0x8004000000000000000000, 0x40000000000000007ff91f9ea8000000000000) :=
(br 56
(k 7 12 0x2524682c8ba08e1545303f0aa43c238961861445b01f8961f40fc530b634867832a4e31811a178390c29583e84710c2c89e0d217417c949271840b4258630a215c2e86916c30c948da0ae1743486d1548f03f08e0fa3684585f08e2d88f047a3622c22c5f18417c11c2d86522c1f46d1212361b4614a493)
(k 8 14 0x11610d2707a46c24c2283d11c1b84585506e10c3f020a4e0df24c47823d2106e2c824c8f10c6108f0c234810c478c222c5d15c11e498234690c60762c8188611748b02e91e0fc238aa29818c234238513940ac478b20f48b0198391646113c0a2354479160660fc2888b0d207e1444586923c6117c0d41f81441d85324c458c224a0d42dc1a92623c6908f23622c5d0350a645c2a88d11608e1a48f17c5b05706131c095150c611c15c31813c2991a1f42ba4e47822c23c4688b1a45308b08b1a45710d07e13c4b1050ba23c23c6918c9308f0531160fc9308b0d42e8b61ba20e23c8b0630d223c7d17c6d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_227 : ClosedState 87 238 (0x8004000000000000000000, 0x40000000000000007ff91f9aa8000000000000) :=
(br 58
(k 6 11 0x4b4843183e91912318c1f85b0ae23c11c4785912c16c6922c0641e88f21e07a2b813c8b04589e1c4931842dc268710ba14c184288690e2498b618c2f82388f0c61164985f1b529)
x88_h44_4_226)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_228 : ClosedState 87 238 (0x8004000000000000000000, 0x40000000000000007ff91f8aa8000000000000) :=
(br 60
(k 7 14 0xb24681c8c61942786912507e0ec2d83505b12c278630510c22992605315c13c4b049144888498b622c8f08f16e1a45f0b90921b41c45b04714c15c14c61092278124298ae0dc124388b713c8b11501991a12c308b622c4844589e4782b8309211164784b0530ae2382b8930c2278a220248441c8b03091632c8f1a422c22c4f08f08e13c2c8a609e3081585716c7508d0b61a41a48b17c15c1b83a88d0922787118d29)
x88_h44_4_227)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_229 : ClosedState 87 238 (0x8004000000000000000000, 0x40000000000000007ff91f88a8000000000000) :=
(br 57
x88_h44_4_225
x88_h44_4_228)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_230 : ClosedState 87 238 (0x8004000000000000000000, 0x40000000000000007ff91f88a0000000000000) :=
(br 51
(k 6 13 0x6e85f0f21b4374878ea2523483a84689618c348e206911e43c790aa4ac3885f0b308e9187524c06523c2385f24c09212c3091a05923c2f926939290ae11a24c5d079126234690630650f2948931d4730878f21d525)
x88_h44_4_229)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_231 : ClosedState 87 238 (0x8004000000000000000000, 0x40000000000000007ff91f8880000000000000) :=
(br 53
(k 8 20 0x1342b8ea08e0290721584906a2461f45315c4943c87e0ae2282e52521a1c44f22c0a60f22d84f1f41cc3c8aa1163283987d1b439c918230fa13c1f84508e19c510e20a21c47524c236144930e20e60ca3aa564780a61c41b8354948a81f22c13c7308b0fc22c9384b08e1c43a87315c478d204722c13c1f89311e1c5270750e2948c603f0450e213c934944787308f0a2338c208b4ac948730ea0e223c690710ea1cc22c38a3e0ea22c4f24c1c43984597a1e4218c22f811c2a9161cc1cc5f0ce126368498e204b0ca22d2723c5d0328794942b85f05d0f21d4930ce0d224c3a87923c154698da0671a617c930ba15c23c691cc59)
x88_h44_4_230)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_232 : ClosedState 87 238 (0x20000000000000008002400000000000000000, 0x40000000000000007ffc120040100000000000) :=
(br 51
(k 5 8 0x570a611c268510e30f614c6504508f18c2dc8f9023885f)
(k 8 19 0x2d41f83d8fa22c2b84781f87311611c2785308f1022b8138fe3e847882122214238810961ec3989a30846c7d09221445c248138432048f12903a268c60f60b42382087d08e0f44083b0c220a0fa2a89a18c8f07908f184278a62d83c88a88b1f422c6304311e1e48108f1de46c7305303709e3e84110a3d82583e8b615c3187308f1ec4d1741743d8610fa10a18c2d85d23c21423c3d8c207e2e8398611162da4a0271022143191e8a83985111e11e2d8630511f44088e0e610c2d8530c2214571c42e4268611162fc2dc2b8e224a09a1844f10a1547b0b323e23c2144b2041c41f85518c11e8d88b1f406c2a87d1fc1fc3187b1ca0570c63f87b2149117c14c40c73042a3e3f84907f08e1f47d85315414c5b03f88f18e1ec2100a12c398c21021fc2f92210a23c30853102278ca02384909a15c2e8610dc8c8050463887d0571ea2f8245111946f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_233 : ClosedState 87 238 (0x20000000000000008002400000000000000000, 0x40000000000000007ffc120000100000000000) :=
(br 54
(k 5 7 0x670ae3885f84117c1142987f1021842dc3385324465)
x88_h44_4_232)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_234 : ClosedState 87 238 (0x20000000000000008002400000000000000000, 0x40000000000000007ffc100000100000000000) :=
(br 65
(k 6 14 0x9a3285d0e214c2f8598c21662286083f236318328488c611e3d89e0c61940f47b236134388b60721042f8490e2368188450911b40b4488c617c278ce2023d42385f09e39c3687a89119c81)
x88_h44_4_233)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_235 : ClosedState 87 238 (0x20000000000000008002400000000000000000, 0x40000000000000007ffc100000000000000000) :=
(br 44
(k 7 14 0x16e0812dc8f8fa16e47c248b30ca488478820650fe488960c201c1e8be0c616c2f87492507e3d867047a521ec1b8f21b4550318561242f85d0b71c48b05307e1842d85f0ba1943387e8912043689e0da354328710fa17c6f0d50e21ec1e81f91e20483)
x88_h44_4_234)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_236 : ClosedState 87 238 (0x20000000000000008002400000000000000000, 0x40000000000000007ffc000000000000000000) :=
(br 68
(k 6 14 0x5304f08a2e85905f062114278c11021947303d8e61641145d0ca2a80f42985523c2f8b620c1f23d48f10611c6790517a164670710b617c2b8530551063385d1b43046f)
x88_h44_4_235)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_237 : ClosedState 87 238 (0x20000000000000008002100000000000000000, 0x40000000000000007ffc630010000000000000) :=
(br 55
(k 6 14 0x17a3e4718410e603a3043d83917c082428428e61644905f1c40f48384516c074608da0b22e81484719c1c42390e2361243d8670ba30491)
(k 8 20 0x9a4288f15c2984289605515c478491ec4883284507909210412c7b8ca1148290a0ca1f49108508e114488aa09e478d621613c228278d62442a8be16e1ec154258911941e46b0be2c84287b07b23c0b22983d15c2145f0530ae3e83e845154358ba2362441e8328551e43f41f8510a61947d08f174358b61ee0aa13c6502585244c6b0b70a22382484716c1ee1f43d17e2f813c3c8f60c41e48508a2b88591509e2687b8b239812c2b8532140f28c85319414c3989a0a62e8450451543342485f16c71017cb1334214268888ca15c8f0ba2f423c5919c01e8e61e48f1946089104507a46c488d615c1f45b8b203d23c5b0478ca11e2685519c0a6328450451541144d1c48706b0ce15c1c44297e0ae13c4387916e0ca17c6734c2080f8aa10a13c299130863e8438b70ae17c2986724419c2f8b617e2442285b1746d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_238 : ClosedState 87 238 (0x20000000000000008002100000000000000000, 0x40000000000000007ffc630000000000000000) :=
(br 52
(k 6 14 0xbe4542784517e15c13c668f709a114878e604f0a611c47a2a0ec5508f0a61bd2907310e15c938b611e3383792223a19c2e88f0fa17c5902f90a0b61bc5d16e19c6d)
x88_h44_4_237)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_239 : ClosedState 87 238 (0x20000000000000008002100000000000000000, 0x40000000000000007ffc610000000000000000) :=
(br 65
(k 5 14 0x472420f64888507e1bc2184289210e2d84f0ce24a3fc6d0bd0b21b45f12507e13c13c388ce17ccd)
x88_h44_4_238)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_240 : ClosedState 87 238 (0x20000000000000008002100000000000000000, 0x40000000000000007ffc600000000000000000) :=
(br 64
(k 5 12 0x2b85f10e3285b08e0f4384438e604d10e3989205f11e3285d08e33869867192194438da0ce39c83)
x88_h44_4_239)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_241 : ClosedState 87 238 (0x20000000000000008002040000000000000000, 0x40000000000000007ffd732040000000000000) :=
(br 63
(k 6 15 0x4b0e21242a8570ba1bc4a45b8e3092288858b111c174478820ae1cc288c71c60a22e88f194124218a60dd0921f5290ae2f812c2985211c2886f03b194114598be3082382399a1441e8dd0ba1bc67)
(k 8 17 0x21c7308e1ae3040f47d10e0e21242385123c6306307d21c2184b09e2a83183d15c2e83988d82711e318278471442184b08f15c6907d04f0fa30c43a320fa1cc288470862a8218511a46508e8e21a4248570ba23a23c6501f1f45308f96223a23c948e20aa14c651290ae3481cc510e21a47d03d11e12c4f17c23c07623c630a610c278fa0a612c218e20f21445705703b1f42284f0571a45f05309617c2183b09e328c202689e11c7922621c3280f85d08211c308308e204f1f4208710ae23c318471a51b01b8730c4278278c22f8d617a1942e88286b1242880f435a0a4747286117c6f03d0aa1c4072114cd1e42882986b0be23c650d21a21e43488e0f223c5d05317211e2f8478d611e328c21bc67))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_242 : ClosedState 87 238 (0x20000000000000008002040000000000000000, 0x40000000000000007ffd712040000000000000) :=
(br 65
(k 7 14 0x6385f8630841c428a260fe7b82f8310fa1743782384b0de30a360de2786091b0f40f42784514c1f4479130e20fe11c2f88f18c23c3e87a3481f44f0a209a1944b08f14c790b508a1842791319c4943787123623c13c8484904f1845f06119c6b)
x88_h44_4_241)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_243 : ClosedState 87 238 (0x20000000000000008002040000000000000000, 0x40000000000000007ffd710040000000000000) :=
(br 61
(k 6 11 0x4941f86503f0ca1bc7d10f0d21f45311504b13c1782587e35813c550762f83c86b0fa0fa2985f15c2463585f0de3385b8ef0ca16e3e8390aa3081785f0a60ec7f)
x88_h44_4_242)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_244 : ClosedState 87 238 (0x20000000000000008002000000000000000000, 0x40000000000000007ffd750040000000000000) :=
(br 62
(k 8 19 0x532dc668f23cc14c2f8fe07f1942dc7d8b217c8f09496e33410c8f0be2d82d8f60e218c898cf2220b42381e9030f211e11c218791547f08f0be2dc5b0f6918494270e203c1081b09e0be1c83f04715c47410c5718c0e2158c121c0e223d2106e13c2d8f212523c828dd07e17c17c5710e288388478ae07214c6b85518c1f82390e0be154511fc4943d88f1a46103798211e20a0843596e2886e87e03c96e074511c40ca1442c91e0fc430be16e0e48785f1271447b06306247c3d82f8b2308e60a204a0c47f0791540c43c8b61cc1e4398c71ce49c358188631fc1f0790631552302784318c2686b1845d)
(k 8 19 0x9c2c8aa47c2881e8511340a48e8451941ee668e51841944184791f1842f86f19c47c3286716c0ec3341d8611541e8451fc15c1647f0b61842f8ba01d1141bc1b83f0f613c339151341ec5501d07a18a48c238ff1541244d23c4441344b0c23141ec3086f2e47105518a2d449c3584f0c2268184b90f4530710ff09a1c48f17415c4a41384913c1f8354b523c21e16c570760fc7b0b90a623c671942e41e8588e216a2982d4238aa1a46507b1722d45d1fc114938948691941c45504509e14c4d21c1720725a8c30a60a613c6119418438838896228618b509e23e2886917413c21c4796a1444d20c0b43083384f08e3984b04516c3788308f1252e47a83f08e06e2d86f0fe2a85c8b71fa3148716479))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_245 : ClosedState 87 238 (0x20000000000000008002000000000000000000, 0x40000000000000007ffd710040000000000000) :=
(br 66
x88_h44_4_243
x88_h44_4_244)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_246 : ClosedState 87 238 (0x20000000000000008002000000000000000000, 0x40000000000000007ffd710000000000000000) :=
(br 54
(k 7 14 0x3d85710619c19a1042f84920c464650629a62fc418e214c1ee19c8317e3590a0bf23e1947b057214298428570e209c1783f1cc0fc278c21bc1845f1f40e21040e8bf0de0f61bc650a642835c610be3e8fe06f2142c8830fa0510de1ac8509e3090e18a1643585f82686920c2c96a1f479)
x88_h44_4_245)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_247 : ClosedState 87 238 (0x20000000000000008002000000000000000000, 0x40000000000000007ffc710000000000000000) :=
(br 72
(k 8 16 0x450348dd0ce18c8508a4185505508a23e41927164214938551ac1065e8dd0dd0c6428be0860b41e8850be10a17c3c9ba3288e8670c623615c338f21a42c8428871ac2f47b06510a18c5f13443c2981e4b710a0de4447b48c15c928c210a46c5f1f41941ec590c61ac43c928550c63e83d83d10a464328550d62b83e8630ca1ac5f0bf0d620c6f0f50ca4140c42286320c1442b8be3f83583c86320c598ce0de348ba1c63e45b86f0be0de17c6518a1f46d)
x88_h44_4_246)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_248 : ClosedState 87 238 (0x8002400000000000000000, 0x60000000000000007ffc110010000000000000) :=
(br 62
(k 7 16 0x478590b63a8298430f60fc2488f1840fc124478ea24222c488c22780fc2988f0922446115c1d46f88f0b2318298510510a6308590cd09e2488f1162f84781f05b0822b85f1c4154388de2460be1ec8b0590fe2b8ca246164858ba0712cc6b81d86f0ae2985110b23c79)
(k 8 18 0xba2ec2a8311e40a41d9221241043c85b0ae1bc2444f1341fc510c20a21841549102a9762144582b915244b91641ce1046102d06e0aa3c8610822d83d8ba18c1546d05b0c20f22e8630da2b91e0821243085c96a214928c511e0c21042c85116c22c2e8550c21042445909a3f82c88f17e1046d0c62362447506110a378be09224439c6309a1221045f0369222c82687b0be16418c910411b45b11b1221645d06311e1042c8c204945c5b8410c23a8309230b2379060761243f414c3f0f69291503e11c164298490b61846f12522e1bc918ae1221b42d8be2323646183d23c10a3689108e1bc308488b6484831c40852e42c85148c2488f8c21ca1b42a9221c465))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_249 : ClosedState 87 238 (0x8002400000000000000000, 0x60000000000000007ffc110000000000000000) :=
(br 52
(k 7 17 0x3791b0be08f3042c82b863484808fe0592ec5509e11e17c6d0590ca172124328a618e2e83e91e2d83e84d0be308194850fa10a3786d42c1f4638850de0fa278158851643945f22c18c4785f05f22c2d8e20de23c22c7d08f134808f20853048086520c20c3886507f17c91)
x88_h44_4_248)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_250 : ClosedState 87 238 (0x8002400000000000000000, 0x60000000000000007ffc100000000000000000) :=
(br 64
(k 7 14 0x6e62830a4a3d42081784123c2dc478b20c223c0ec5908f1a4570ef0a2214470610b218c2f82f88f154244691343d4629210ae4541848f0cd122348ca0110b22d85d0da134328690c60be3084888e4183f48b0921b47105724a0fc2f83d086124494328c222c7d)
x88_h44_4_249)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_251 : ClosedState 87 238 (0x8002400000000000000000, 0x60000000000000007ffc000000000000000000) :=
(br 68
(k 6 11 0x12109e3081c43e86923c238570de3045b05308313c184570de0ea2ec5b1b42ec2d90b0551b414c3d85b1c479)
x88_h44_4_250)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_252 : ClosedState 87 238 (0x8002100000000000000000, 0x60000000000000007ffcc10000000000000000) :=
(br 62
(k 6 12 0x18a0458ae16c3798a0b6159be0b6184488ba18a1bc278611ec0ac2790a1ae0ec1f8458d60d64396e0ae1742283705d21c55)
(k 8 21 0x1543c8768570aa2441e47b17409e244258412142884510710a11c550ba3582e84509a144174488aa418298b70ba2143d83d8d62c8454868f61ac5b0168511fa09c418aa2263342889a19a434278550a24282697a0f22e80b4550ba1045919c214608929ce0f21642882a85910a2383f2dc2442e85b0b22682783c8c32dc268ce3a87786b09216c3a88306b0b62443a87b0fc2f48f85d0b233814c850ce238458671222b8ca0358830fd250ce17a1342446515c414471c410a0fd250b60aa278248c709616c670551221146511b0920fc2e8488ce0923882e8aa16c571b445c1143a91d1c41b84287111c6f0df0aa0b21843686b2dc1d42482100c0fc2482e06547c3a85616e37c378a60a6125070bd0b205a1d46d0de3383286f0ea19c2c86d1741b4788e51c48708e85b11c4841b84d13c434268fd09e1742c8ce0ba1c4488ae20e1c4870670c20ba2d8de0a631c1d85d236154174571b469))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_253 : ClosedState 87 238 (0x8002100000000000000000, 0x60000000000000007ffcc00000000000000000) :=
(br 64
(k 6 8 0x1fa4a21c0fc438c20e22382a92705d1941947519c15c2585b07e16e1ac418ca0aa12c328ce368608710f619c69)
x88_h44_4_252)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_254 : ClosedState 87 238 (0x8002100000000000000000, 0x60000000000000007ffc400000000000000000) :=
(br 71
(k 7 16 0x408791842b85d05516408221c4f18e0f22c8da0611f42e8450791541e86d16c0b2174368a6428908850f21845d83c8530c23d84d1943342a8e11ea144238650920523c82483112c1b42085916c194610652146705b0c21e4428e20b619469)
x88_h44_4_253)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_255 : ClosedState 87 238 (0x8002010000000000000000, 0x60000000000000007ffc500000000000000000) :=
(br 62
(k 6 12 0x15c0ac31a4e0510ca174870860f6194570be45817c2da3210423c651541243d90d1b423a2b83f2441161942b0c61d44647a88b15461)
(k 8 17 0x21c338470b517405a11c550ba5c845c208aa10e154208ba478238510c622c2e4478050b2244208aa2f82c8ef0a221c450248690c68b90f02fa463bc4397a3344d05d06e1ea1045508a1341142085509a164164268c24385120c2d47a8c522e0f222c3d89a04a9385888b1146b02b0570be10c4887f0c62e82f8938ae0ec358511ec2f41e8611221f82886119c2ec2885f07910e8f91e328338110820690a42091e1d2244208be11e2683384384b0c28f82107e244650c50c203c698631ac6d0b917e1443381445f10e082338430550a23191e2461ec34891052144198b21da22c2088e0fe2dc45c6710e10e19c610c622c238ca0790dc0b91510e10e3486712211c318d64283387f08a1b43282e8339062463297a23a0a40f8472147107c8e217c268e70710ce3587c82708617c2888f164154910c310416c4886b1061c44502b0428d6238430960fc3f87122c0ac3388f19475))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_256 : ClosedState 87 238 (0x8002040000000000000000, 0x60000000000000007ffd512000000000000000) :=
(br 63
(k 6 15 0x830de1540aa478830be1863e86504709a19437a163082f8870fa2c45c88212446c5901890617c2381e84518c3785d87634c0c84309217e104611b63481246f0521944183e83e11c1943791d18471)
(k 8 19 0x3783086f05d1547d022c450963c91310106f3242784b1846b0bf0f2124288c60760f205c278d614c378410f321648c471a4184208288330de3488584111c2a8be0b91e41f4278d21720fc630c217c3246b1641543c86f0511a22f4358490f28b8c708e08e1544f02f84941c5f8e318c17c2384f184831230830de0530de5990e18c690d60a2458348b222a09c0f8471e414c778511846511301843b46c89a4a3b40fa1a4419a214c5f86518c21cf31b41a42284704109a434830b217c3285c84108e14c2a8d6144194358da3381f86b24623a7086708e23a308708833f42587e91d0fa11c3783e20a22c8e87d08e184338be0963846d1c4104308510f204146c368491ac08e5d86920c21c3486308613c458531642f83791d1c47507c8551449182584d0ea1948e8238830ca338c21061f42a8b212448c4391d22e184144671a44642a86109617c134670d23881544f08e1a41946702b0aa298db1e48f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_257 : ClosedState 87 238 (0x8002040000000000000000, 0x60000000000000007ffd510000000000000000) :=
(br 61
(k 6 11 0xd3002144248410b20a28988591308a3489291523a19c378f220e1d48981b8f22a820851092194104248a61647f)
x88_h44_4_256)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_258 : ClosedState 87 238 (0x8002000000000000000000, 0x60000000000000007ffd510000000000000000) :=
(br 66
x88_h44_4_257
(k 8 15 0x2c8b90d208f3e43d8651441942c8c20d21643285122c0a22e42c8bd2cc1846510f23212c338f11ac42c2a8410b31842886d23c1343d86d0d6104309060ba1d4184b503d85d1aa15cb91641542687509219c1d47b1ac1d4348570ba41c650bd1c402b1543a9722c43286f8ba4181847507f1342e8164268411ec758aa47a463c83d82c87148c1643d85d11d04915c2f8248510aa4782e88f18c5b49c46c868348491ee4341a46349c6d08f10e18c21d210478aa18d2708721a474928388be8f8388da3080ae8c84147c1245108a17e47c5d04f2461bc690690c2328f2226144388248c20873dc0fc278ba17c86a4e02e0aa298430b60510924384f1ac2b83f0571ec3885f48c8b01d4530b617d1b0e223c1443685f0a60c41b46f46423c2087109268845024a3e0921642085a17a2d45308a0be2882c8c208a1645d15c3483dd1f0d22fc2fc4188f174651fc7d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_259 : ClosedState 87 238 (0x8002000000000000000000, 0x60000000000000007ffc510000000000000000) :=
(br 72
(k 8 16 0xbd1230822e88703f0fe3840b6648754742f48e8ba3881743a8fb0d21c51d1942cc218754340ca3f8670a21a43d87107f0ce1a43d8711745903d89a15438821cbd0ce434750ca0aa474318711746b0168690a22682a82d1fc228650710fe1545d20c24a8e90d07e16e0fc870410b22e82f0ce1062787c8ea368298550c623e44c288450c60d61247517e2786b8510ba2d49182f15c45441814cf74743f06303e1f6144418ba194868611fc7d041a1a47419c2986b44c14c4188a1443483891d08211c2690d1d4076358298b21945d06505d0d22c8328d62782c8530ca2fc388da23e2fc3f8491f4850288450ba1547b03705522c6b0ce21a348710bd0aa07a134850850c622c5d1fc3ec228510d20fe418ca23a0ec0081f066144418530ca3e8328da0961ec228490ca0ec348348d6144368b61d45f)
x88_h44_4_258)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_260 : ClosedState 87 238 (0x8000200000000000000000, 0x40000000000000007ffe080000100000000000) :=
(br 68
(k 6 15 0x1ec258bd08e3845f02a87f08e144770be124570d605507a3d8238ea2d81e8530b71543587f174174830c905320c2f85d1a422a16c29a36368158490f61741f87f0d611c6f)
(k 8 21 0x290f24787722e3fc2683942583d08e478868dd0f21ba2344d1dc570770821141dc4709a23461051192348630da02b0420563a85307e2b8468238f2318158c21b47d04d03e0f4238790d20c610c2382289e11a2b8fa4089181e84d0c90ae23c551ec3bc770f212c1f43c8c61a43686788f246408be1861863a88a8ef18c3486f91b2046b0410450aa1b41083f17c1546b1bc11a1243a8ee0610a40e86314c208478810de2385e83d17c358234938c61842a86b02b15c3a8fa3f807a3e84511a1242685118c1343b8c207e14c1dcc11b418a318511ac1341e86d1a40a40e83d1bc83020c369e60ec298ff104358278430fe0a611c2502a1142a84788203e11c7508f15c40c2a8811ec7d0830c62043486b047a4e1147d0530d63a89a2e80d2204609ca278190c50f48782688d10623c2e90f1845b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_261 : ClosedState 87 238 (0x8000200000000000000000, 0x40000000000000007ffe080000000000000000) :=
(br 44
(k 7 18 0x7a144268f6114206154298560fe2483f2340a61ec8d12c23c268790be2b81248d05507a2347b16c3582888d1b40f43f85316e0fe2d48d0f61b4358ba11a1141f8550da1746f02b96a3146902491a1141245509a0fc4787d06b1748102f91a12c368c20530f623c7d09a2343589286f17463)
x88_h44_4_260)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_262 : ClosedState 87 238 (0x8000200000000000000000, 0x40000000000000007ffe000000000000000000) :=
(br 67
(k 5 9 0x691860842a8530530aa258ee07e124298d611a12459)
x88_h44_4_261)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_263 : ClosedState 87 238 (0x8000008000000000000000, 0x40000000000000007ffe3a0000400000000000) :=
(br 47
(k 6 13 0x6b0f637416e5ca46028852749e602918c3382990a10c358fa10418c218691942e4688468ca104810238fa07a3284103a4781f43a85611a1d4f116a0fa4792116c1ec338f508a1540f43c91e12459)
(k 8 21 0x1788e9960c679832c3788a8d830831072338fa0a61841d82b84b0f62d8288ce03b08a0a47d05e3181d23c11a4046586f1f46e8820b50ae308bf06116c18c670de1110de3e83d0f60c62a82491a3c86586323c5908f11c05a23c6308e184208490b20c614c5502c91a1d4248550c22d83903c87514c478210922b82c8490aa2182a85b08a2582c87a8fa2346e8a23b8218c304e14c2283a88f0ce2b81543c82d08a3e8c605914c2185b0c6468298468c623c218a20b210c3183b1bc6503d1661141148f0ea08a2347708211c07711e31a1a4741d843194810490c523c23c5903f11e328471a40de328550fa358056114631021d42b8150a23b81491e10410c0881d86314c6506f11c1246b0228c614c358431c603b2c4571f485))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_264 : ClosedState 87 238 (0x8000008000000000000000, 0x40000000000000007ffe3a0000000000000000) :=
(br 46
(k 6 11 0x1042391e05311e318430e711e15c468b61147d0410c62f86b06f06f2e47788d0be1a46503ea4617a1f4318be23459)
x88_h44_4_263)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_265 : ClosedState 87 238 (0x8000008000000000000000, 0x40000000000000007ffe380000000000000000) :=
(br 65
(k 6 13 0x468c604e07418c8d0631645d07d0e44042c87e0ba0543283090a2880a88512c11a104630851442591d0723b81f82e8ca1f44505d0ca17c2c8151a4344234630b21146f)
x88_h44_4_264)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_266 : ClosedState 87 238 (0x8000000000000000000000, 0x40000000000000007ffeb88020000000000000) :=
(br 65
(k 8 18 0x4509e09e248c60f62e8178a20ee3041485116c2c4134678f611a318be16e06e818c109e17c6d08b81d1b4248510ba1146f12504309e0f4288451bc3044285317c14c4288e3e82785f0de1f43f0308451dc1f85d0208610fa8688e092278308268f60841f8490218fa104268ba1b4228be0c211c2584907a1141244f1bc8105d08a0dc3184f0468c607e2e8be24218c128de1ba18c3784514416c6090d0430ac17c7487e09e2e902328628e30861142d83916208a01c0882f11a0e46308aa32268288c206f0c68c82914c6703d85b0da2785308e1dc48c1f82908a3381f84f18c30c2286319408e2e83f1f428814c4096a0548b86517c790770294140a85f0851443782885f0c6328d223619c3b86f24247410c2d87906e13c0f4468f60723384904f0fa10c338ba40813c8107a1f8468c107e2983785f1a459)
(k 8 16 0x10d23a17a2984f0630a62f8248851022588d84917a4441244f0a62d8868328923485b8288fa0ae4682b869164324348860ae3cc228590a22d83b02a8be3184b02505211c2c84307604a3184b0920c62d8de09a0922d84509e10c1d90202a86f2c46307612c8549447418c1b8390761040a4469250ac638ee0c60c69083192943c09c1b8770760bc298634944942b06d01c0ee9290f07e1bc1d0cf1760ac751f405315c33a4a43c3791d03196a3b85a8f11240a29483b89a258918f22c81e8bd0b917e3a8708b70c62e85990a09e0b29291a11d2e4748591ba0aa2044d1230c6428ee16e18c7d17c7b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_267 : ClosedState 87 238 (0x8000000000000000000000, 0x40000000000000007ffeb88000000000000000) :=
(br 53
(k 6 10 0x1442b9131023bc3142f8ef01dc5503a18c750be3bd211ec0922781e84d092054428be07e2144705f0ba092408610a23380fc3d8851f42c8651bc83)
x88_h44_4_266)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_268 : ClosedState 87 238 (0x8000000000000000000000, 0x40000000000000007ffe388000000000000000) :=
(br 71
(k 8 21 0x238158c23a82285510a0f413d1f1ee3183a86112c1143b87d8451f44284715c24e3183d09e08e10c5720410418c750511021844d00f8ea184318811541e8f609e2043c41b8ae3c81342b84110a2983b0c60c62587384b07a3d8ba0a21f41488987d0163d83d0d31e45f0c508a21413c6303f0c613c3084b174248791170fa2145f20c14c408770269021dc630be08617c570470f2258298790962e8258718c614412c29843174831942041d88303e90613463096144154258ba1ca2b8ce0ea1541e8850ba0ea1744d04b0be20c651a409e1e43ba2612c10c3d8492041d88b8be10a194830651746b0770f224e268158aa0ce13c7d07a1021021ecbd0fa2e8258ca2d82dc7082e89a0c2134830d65a82285512c0d62b87b07d0a62e8551e449c1f45107a1e45f06b08620c3184b19459)
x88_h44_4_267)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4_269 : ClosedState 87 238 (0x8000000000000000000000, 0x40000000000000007ffe380000000000000000) :=
(br 63
x88_h44_4_265
x88_h44_4_268)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_4 : ClosedState 87 238 (0x8000000000000000000000, 0x400000000000000077d0000000000000000000) :=
(br 83
(br 77
x88_h44_4_4
(br 74
x88_h44_4_11
(br 72
(br 71
(k 7 14 0x20c5d1072322c43290211222c2f8618db0ba298648d63a8358810750ca2244d1ba1022e8960d61163a8810b21121746d15c0ba1b43e86523215c810408fa1743583d0ca1c43689e09a1b43e86508a15c550d11d4630890ba374690248d61e42d8650811d43487105b09e3183a9120ae2e83c8751b487)
x88_h44_4_20)
(br 63
x88_h44_4_23
(br 68
x88_h44_4_31
(br 70
x88_h44_4_39
(br 66
x88_h44_4_45
(br 64
x88_h44_4_53
x88_h44_4_58))))))))
(br 77
(br 63
x88_h44_4_65
(br 64
(br 66
x88_h44_4_67
(br 68
(k 8 21 0x2289e04a2c8690a2378430312123c4698eb0862b84704f12c34c2784317c25c174c502b1d43e83e99a0a26f8228f522a25d0322c0c4278cd0f522a9083d10708a1d41e8df25c4a8b612a17c2283e9162488d85d24c1a62788b0ae10c238238651762f81a91d0923781e84508b1949705f0b63a84b8f50ae22c4b04b0ea23c6b1b416c15c369194740fc2b85f1941743885a08b16c691230be2544704ba4a3a42b89313c23c23c5b0e213c2b8962a84949518a0172dc6b89506e3d52111d1b411e6681f0aa1b48b0451da4b8c212a06a3bcb71170ea2541a9be16e0d4f30fd12a83825cc106a2dce90210ea2541a9960520ea1f40f4440ea1149712a2484b925116388e604909a1742584309e368278b62542a86784f1842344a9151cc33c8f8d718a4b81b88d0c222c3688e0c20fc4685512e8b80dc950aa314468b20c21943788d0e6164510898710b6798f91c63a90612506f144730921947b)
(br 74
(k 8 18 0x8303d1aa8d83286f41c658491be0de18d1102b8511bc418418ca092348630750a2194378be06a1247704309e17c318771c49704886608d46c1e84b08e1f8490e22d81b85f0ee1a6124971222a8469260be0fa454570350921c4198ee0f4238468710561245b1061bc4b838a523982dc65a4a0560fd1106a0d60dc4910d3043a48880d0921449705512e398c211d24408a959210ae4b8918d307a3987789106e126288aa12e4243b8c22e88090708d08e1ac379fa0de16d1103087215425c3b91a908308931063cc2386b0c611a2c82386b0de25c488631d5251254a40dc3592912479)
(br 73
(k 7 16 0x358690c61943a83187b0ea1a4358188ae488188188751e448823c790ca15c4891a2d8228830df0fa4885c8791222d8aa03d12220c3182f06e4684b0ae0d46d0b70f22381147b06a154108490d522a1543f0350aa234228ed15c1783e88e1d47308d0da19a2a8910ea0ae154369ea30845c6d0aa11c2b8488ca39c3081550718a45c730ea2f82887911a1ec4843691e0aa1f820cc713c13c9111511e2383086d2422b87387517c5d)
(br 65
(k 8 22 0xfc0b8490e20b21e4258510c61bc3087148c752361be1848482c86146c28923174228458510de18c550f30e20ba1c5232362460c61e45d11c6d01087b1b42283d8aa8b82e85b05d1540d4750da1ec1cc3684f1c51f02699e0de8b85d0b222e12c5b0fd1441b4630590f633c612343141f8590712f43951703f06d45c8d0bd11a318d202d87125c2785f22c2282687506a1c46f06f08a134218da02e12c7983c8f60d4611940be5b84f0961bc678d505d0f65e83f0a223e0a41b8610de3184703f0920d42281a8490f62a85d0630ba328b24882786108e1bc4b89092212e1bc238da1447d)
(br 61
(k 7 16 0x4f08a23405a144770c61a4430aa17e8a82f8330de2582a8348634941c83290912210c2486906234c2b08a4b82791b12e0fa2344b8863080f44b891454228da0da0569583f25207e1bd2308d0e20b86487d11a1382f02888d12e388590491040942489a2b81685105111a2682917c730368c111a494279fa2441ad150d522a3987a86519a234971e419a0dc2489a0922443289703b11a368ae17a1443e85710c25c23c5504d2343b8c21ac5d)
x88_h44_4_75))))))
(br 66
(br 74
(k 7 13 0xf71ba23a1ac7e8673541850511f3842882388935c1242283b06b1de484388510c25e8918830b244c3c8390a235c9318c18c248318d622c3088a83b063194b711b1120bc1b86708917c931744943982492511c1381b4630d61cc4889e1c22f82f8ce0921ac22c3597a184971a40c65b8d506524c1cc498ba1a457)
(br 69
(k 8 17 0xd10a61b42686b0a21643082986b1e420c3585344c6a82a8510551c43097a0590a63a82c98a0be1f8650590e61d42984f0ca8b8608860ea2686d8f31848d0890288612dd1f0290b2134738ea1121451b11a2e82886109211e38923049246418308512f445c2686123412e23c710c23a846846a4642c1151b164630899234942244b8590a2184750390a21846303f0aa468ae09210c1784b88f14c10c4486d0ba2344b04912e278678be0f30868592111e2b84783688d12c23c570be13c610bb02206c128392421b6484278ae11e308c622e0f42b85d0fa3581244f12e2340945f0ae3282584307e2342f90611e11e4b8571d469)
(br 65
(k 7 18 0x6519c9321a17c6781649311a1a436a2e22e3b83b8720e249c2e89e19e09e8b8128ee0e46302a8b20e42489a19e1143384f0190e20bd1b05208e19c530aa0be348c20d24143b8348771541f8ea19e1344340d83909a318690ba0d2164388ea4b82787324219c4343a9a21dc7907b07e1142e82489e19e13c6304712e124691f4454858328611ec2f4688ba0334942f8d20da3cc138ea0be1d42487316489)
(br 62
(k 7 18 0x79144268650aa11c7303c8660e44f044a361542c8ae072359260788eb2f51f1ae3ec828d508997a0547705a0e41dc4b84f1447b06b0620ae2c87e05709e1ac9309324a2247b1141123d80d85516e1e52506b0e60ca2b88f24c5d1130ca144122498c20c50361552517e0cc5912707a1447100f90f24c7918c13c338970e20e225d2512712469)
x88_h44_4_82))))
(br 65
x88_h44_4_89
(br 74
x88_h44_4_95
(br 68
(br 61
(k 7 14 0x40c10c398670ca8f8760670ca2351f07942c310488670f218a2a0a21342981d8ce1543c82611e2521c51f13c0f40982a8670f21890b1ac1220dc3087609a27848862678128411220de2447911312640c550c22288487d18a07d0ae928490662982d51f24e1142a8d60ce1cc2b8a222a1543c8ca24a0e62f8571d459)
(br 70
(k 8 18 0x498e618e0ec6709283f19c2589713c25c12414d1309a398670760451cc4f15c0ec07a124730aa2284f17c1e41243c89319c1e42783d09219c5f16412c3a87d0931cc5b03f0b216c13c2985b1f42f8ba0760c4164970571540fa4946712e2785f08f0ce1747185f0ea2d81043104e24c2783b1cc69018a3e11e17c3385713c1cc4785f11425c14c3388f12e3c8b23082b84f0be23e24c278e616c25c3984518433824cc745416c2a8d20ce2c8ca05f23c2583708e11e2b85b05b0ae23c498ce0ae1cc9592e0920d441047a2e09c3383389609216c4b8ca15c4f0f30b623c5d09309314c2785f02716c790670ae16c29897256154591b411e1883b08a25c1344f0490960f42785304e15c6d0530ae2e8638970ae2d84986509711e1d84f1847106105f4943285e86204c1384b82507a1243085b1144a45d822a3e15c4f0930974a4364790970dc2d8da21a1a4328931646f)
x88_h44_4_101))
(br 44
x88_h44_4_106
(br 62
x88_h44_4_113
(br 60
x88_h44_4_117
(br 58
x88_h44_4_123
x88_h44_4_127))))))))))
(br 75
(br 64
(br 66
x88_h44_4_129
(br 67
x88_h44_4_131
(br 68
x88_h44_4_134
(br 74
x88_h44_4_135
(br 72
x88_h44_4_136
(br 45
x88_h44_4_137
(br 46
x88_h44_4_138
x88_h44_4_141)))))))
(br 70
(br 66
(k 8 20 0x48c4986f03792108a11c218c61263085110e19c19c298511b40ce7c89e15c710bd0b30e22782187504c0e81a8c518c1d4450ae0de1e46682f21e12c8b0c50ae1d4308da2f82f86321a374484218de33c1a8711dc1f211c4386709e3887721a15c1e45f1340be148090630ee2f4188178da949250530e4184258910e22489490d0ae3482444d0c63f419c488e2498ca122494324368910d209613c3184d2e52902ba1e2442783a8931a4711130c21e43a89117c32c770ca2c845c7704b17c2b8530ce19215c6d85d18c1842c8711942cc298da1a48f)
(br 72
(k 7 14 0x3680d41d9660ce16c3d89e374378630da3882f43186f9661bd230490ae388b20c61964446d0de1c218c710ea2f8928930c618a18c710de19c348958da3283d84701da361ec5710d1da0f6278470e2174328b60a646c2e8710b62f83d8ce20636c6f1f44a43383b03b0a6908e521a0d42886d0b21a477)
(br 73
(k 8 21 0xce12c6d0ba0e62a85105d0ce14c6104f1a4890f605b0de8d8df05135c1743497e0a209e3486114c778fa1290de4487b08b1f441013d251f48392911c0fa2a8511be0de2e89585b1163683987d184338288d22f817c730de0de308278d219c3d89a0c21b43386f8671a43787b1642cc378390f622e4a46d0350de2c8e22060e616c890e217c268591d41c41d43486d1161c4628be1646307d1161d4368809be18a1d4888b11c44446f8ba19c3d8ca2220a605a2b873494838378b117409e928ce1ec2cc3e8e20373049089a16479)
(br 45
(k 8 22 0x4587748c6d87509606a3b42b8f60861942e84d07449037a561ec3a8650e40fa2685d0ca1ec410950761041f44d0a60fa2e83a8be0f6398a20fa0ea658df09214c3287b0ee0ea1dc511644ac2987d0750de0e45f0b21ec0e42c87b1946106f07b0ba144770491942c8c60730fa2e8390aa0e61ec4d0770f62883b8b20e61ec610c61948f1230a2164458611b41944786c863484458950c90ea2b8458da1243ac8b8510da0f618c8f164710610532543283e8651648707e826892949270db23c2e82b86f1c4890550da1440b21c5270ee8891909510e4ac890650fa1441dc591ec1644a88f18c6712506546c1944907512a224248be19e22c5301711210c5d0ce12a6f81652919222c4a8e223c69)
x88_h44_4_149))))
(br 66
(br 67
x88_h44_4_150
(br 74
(k 8 18 0xca5e83d1fa1c436835821a262fc6591f03911612c6d87983f0a25ba562b844cf116a0b42887909619417c93847096184618cf1091863ba560e10be12d270368c807cbd1fa15c8e90d05509647a3e3182dc23c678962241f83386515d2b0670c21f41f45106b10612c458ca9281c8650922443088946406c4884f02208a308088391943b86b05f0721846d0ce318ba17a2c40365e85716e44861057032906318d64048380bc3ea4a8682f85d46411213d1f196678278b717a0ae3586d4ac1849588906117422c5930c0941c86123c1ac318571ba464258290ca17c2892234808c2f8770a64482f8531169584887d21a2184587208a1e41c8510671744d11115c0cc3389118417c114148630721a43c89622c1e8911ac6f)
(br 71
(k 8 16 0x6d86b0890da1843896e11212c3f0910d41ac3385f0da268259ce0f212c22c611220d61c4b10448d617c258610ca0ca5b8714ac1340e8350821c41984b1d4570430a620c2584584f0ee184418710da3a81043e87110c298ae288358308890ce948298670d615d2b02252515c2f8830c214c259160d614c4589113c368d20c94ac388511220e42cc4597206a48c470960d2122228c206a1347718c4840fc3184b4ac38c1d84f0c69281b0bb0ea1852707523e1840d86224a1f430863044a3e3484487d2444505e08b17c2287d0c62182252308247c488da17638c768db0da13c570db0c6134128651ac5d0430961ac17a22448a4a2e84a441a4a0e4358d20ae2888d91f1123a84891f22603c2586918c59)
(br 46
x88_h44_4_152
x88_h44_4_160))))
(br 74
x88_h44_4_166
(br 72
x88_h44_4_173
(br 68
(br 45
(k 7 18 0x1241f8511f424c388da08b1a44986a0a21f44d0398d20e4288771541bc22d2b24e144450cb06a124114770a20ee1b46712c0ce1ac389261a424c3888e114378ae12619c378830e20aa12c4900625610c3787115c49c731d41bc2687d9070ea1142aa5630c3e8ba0962c44981c46f09a958be17a24c3886f04949c6111d0aa1142385303d08a08e3a8554ac870349961263885d017086164498ce37c65012d2b1748f)
(br 71
(k 7 16 0x3f04f0d60d68680da320cc1cc6587e3a81c62881d1720e42f8610da458b30a621e4ac3a8d62b8114328610aa1d43e85149448435a562e83bc3586709a17c7508216e2b8208670d62e89609611c1f43086d14c2f8288d60da3981645306612c2e8714a415c338bf4ac69)
(br 44
(k 8 18 0xe61b45892b08b0fa13c2f839a360be1f84947d14c69011c2784b0be1f445a4a5b83f14414c3286d12b0da2b8770be2e83292722e3dc1242e8958a68f82f8771b41143ba160be174298ae37822c570ee17c37860835092398ea11617c6083f06a16e2483785f1743ec5324c0aa348328571441746f0790de1a4930fb0d224c5319c0fc258650ea24c2a87302d03e22c3987509624c328d208b1cc2685d0761ee3287914483049c1d4108ae0f436a4a5b81d43988a1951b0ef0da49c3511b19624822c178451265b8cb17445c2a85d0da1445305712617c2a86d0ba338d609e12c11c5309a154134198430ae3a83e88309e14c238ca2160d4114531cc14c6f0298830ea9486f1740fa8f90b252308474650fa1342e8350aa3381d81d90608c3982485d12c6d0d31c23488f85508a17424c6d0de08a174dd1ac87)
x88_h44_4_181)))
x88_h44_4_183))))))
(br 74
(br 68
x88_h44_4_188
(br 64
x88_h44_4_194
(br 72
x88_h44_4_198
(br 67
(br 65
(k 8 18 0xf52b06a14c468b21042e86888d1940340c8468623485102111e3643485d02c851494669261d623cc70ea0de23410822368909090da0564242e8214a43c52706d01a1741a85310c06224c2691e1741a85313c21e3048f06a144018111f208a144468ca338c21270da10c61045126126318ce2362789211a18447841182124948aa0da07e1142884944423813c47a361b46109623410c3686149c5b058a5602311a12c8f0450620cc1e84d19c1a8532363081a8fd1041344912324e3483a8ba0961a42486d24e0d45b0b23983486d06d1849082484109a0ba48c6149c77)
x88_h44_4_207)
(br 65
x88_h44_4_213
(br 66
x88_h44_4_217
(br 63
x88_h44_4_223
(br 59
(k 7 14 0x119092369230ce1a4484338691f43082e86306319c30812d210ce1cc318b6478374388a20e21cc470470e21f48d07116c0ac2e8de4586b87d0670691f4318614945f09288f4ac494690718f307610c298ae24a1984b14423c12c8b0692dc16c338ca2e8388c10fa17c328790c20e21443091e48c348c60da1e4308710710421748b1bc3041a45c85322c34c1043c8a64785d8570c622c510be05723c6d23527)
(br 55
(k 8 14 0x5f0590d2468da1e41b4468350ba2d8710710f23083c8ce1d449c0be184710d20d4d703f22617416c1585d0da9587a2260d523038a3644c1f9230ba4ac7511b0611c43a82124e4a41a89612b17e24c3488d0fc15817cf517e388350ba2c9160ce0821a42ca560a619c208590d20ce32c790590d22ea520410ea0ac2ca3637c0d2959270fc6582c92924e1a45d06a4583046586708b1752924e308e60369622e4510f50ca48c590f2056308350ba09608c0f85105a0fc2a8e20e20d6959291a525)
x88_h44_4_231)))))))))
(br 73
(br 149
(br 70
x88_h44_4_236
(br 69
(k 8 17 0x1847910e1b44741086d08e0aa1fc6106116c13c2b8e624203e16c3c9222e8fa0922443d47f1fa2f81f4450a220e268550791b43087492207a44c368f70c22985d1ac08a12c790c61cc3086b0b517c16c288da0f21f45d1640e61fc114610ba3c81b85f07d1fc3d03c9622386285223e2883e8610ba17c5b1ce07a0a42385b0ba408e20e21842445d0711343682e8911e61c4591bc3342f82f84d18a408158f21b4298388b20560a21845305f1ec3885d03e3e817d1d0ba134911a446c928b702f8fa0be2682d0aa3d81547b0420182284d0da0b8168560be41c378268f62dc4902d09e1142f8a61fa1a43e88e85f1ec378ba03f1742a8450da0bc2385f1c48910705a1141bc5d1ae0c61442a85d0ae3e86484b0f2154288798de38810e2a8e2174318448de238288248b90e21a51d0ae2f81f51d22a1442b83490e112238a62021bc1bcc91ae17c368d60d64081443c90e0fa2c44709e15c2f86f18485)
(br 68
x88_h44_4_240
(br 64
(k 8 17 0x3186104316a2e86704b082134308d21c62fc1a41191e11e1845f8b311c1fc1c8551041fc3b19448c4784503b11e2446502396a30c478ba2c81642a8670961e81f0e11941942a8b62122382d8ba3887a90108509a3185a9252fc5c85e8550ba3888f07488f0964284309e19c488ca0671942a84d16c5f04f07107e124b319e15c15c398ce23c0581cc3109e16c2e81f8c22f8428791ec0be8e9152446b03d08a154308470821a423c1d85722a33c058ca0fe15c248550ce12c710489c212c308b208a194268fd11e02c6b21c21c12c650d22441a4488be23219c258910be358da24e1b448817c9111e9181f84f0be1540fc2f8ca15c438c207e1c4470e60b61220f9230e616a308ba3e84392709610e3c85a8bd1ea11e1b8c223a1744902490e3688e92216a1143086d19c11e2e86109a1f44888e06e19c3f04d0ca174368490fa2786686706e10c2484f1250ce194610e90ca19c6d17c83)
x88_h44_4_247))))
(br 70
x88_h44_4_251
(br 68
x88_h44_4_254
(br 64
x88_h44_4_255
x88_h44_4_259))))
(br 69
x88_h44_4_262
(br 68
(k 8 18 0x2b85f0b20864645d0ca12c1746b06b0be15c690510ae2cc2c86c8960a611c691dc0aa0f41f8ae11e1442a8d60551ac7902317c47c4b01f07a4548f8d21de1f42f8b20fa2dc5d1ec1441447b07504e12c3485d0b2478ce0964848c91108f1ba2985c84b1ba3582683d06b0b21dc551ec1643286b0ee2490e08612c3143c83d1ec12c2986b21c6f05d0490560fc1b4670a64386f0750ba1543e8591ec778b60d21f42885d07d0761751f22a09c16c3285f0de4544502b87b0ba298b304610c2f8b20aa1948706910a3b8fe0b61643282d05f0b23d85b8ba01b0a62e87b04f2143f08a10a1943685d12c0ee6e83f1441243c82e8b2194258511ac0542890d0be0be328d20530f67b8f907a174798451bc1744286f1fc83)
(br 67
(k 8 21 0x468570a21720a42282d89e0a21a46303d0a21e41483a4783183489a48c3088d8d515c1144311b16c7f816cb909a1544b1dc12c6d88888d0f63b87607718423c550c608d1dc5b0ce208268550450ae1542d8ea1e43488e09a056308490a209a1440a82d19c3484520c1e43087b0ee31440c8d0ce1a423c5516422a0f4188ea19c124348412141d4478aa20c268d609a0ec2985b1060c6164cb1720aa14c4b1de1b612c2c87a0ae4748691a3282dc8307e1642384d0ce214358428671946d0c503a0a42348b8410921a4229060da0f4650b91061946b0670922c8de0821241142091e1ac418590f51a211c2c8aa18219c1f84f0de09c478ca21223c2184f0b61e86784307e2680fc23867194358da4082c83b0551ac18c468ca11c7f)
x88_h44_4_269))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have hfr : Fact 238 (cells c) true 0 0x8000000000000000000000 := by
    rw [show (0x8000000000000000000000 : Nat) = (Nat.shiftLeft 1 87) by decide]
    exact single_fact (decide_eq_true hr)
  have hfb : Fact 238 (cells c) false 0 0x400000000000000077d0000000000000000000 := by
    rw [show (0x400000000000000077d0000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 78)) (Nat.shiftLeft 1 76)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))) (single_fact (decide_eq_false (by rw [he1]; exact h01)))) (single_fact (decide_eq_false (by rw [he2]; exact h01)))) (single_fact (decide_eq_false (by rw [he3]; exact h01)))
  exact x88_h44_4 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4.result

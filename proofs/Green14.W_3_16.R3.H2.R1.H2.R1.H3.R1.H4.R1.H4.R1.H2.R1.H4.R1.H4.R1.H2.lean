import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2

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
private theorem x88_h44_2_0 : ClosedState 87 238 (0x8840000000000000000000, 0x400000000000000077a50d8880000000000000) :=
(br 58
(k 7 13 0x7b03487e09c2b91e0f223c348631943fc3286187b264738d60da264738cf1cc23c2646525c0823484906214413c611e23e818c8d0b636c2647b0d61861948f09925c7108d06547c2d90612323c2f87308d1543484c8691ac4b84b8831f459)
(k 8 16 0x3389085b0be19c30816c2f853444309123684842f8970674443191a0c625c1b8ba03f0ae1948f1be18c4b8d209e0922b8630be14c991e425c0d28b84d2164783c8348923288d92314c44c468be22643c668331a24342f9320651542f8878960b4208338d248c891ec23415c6d91e0821a47b03f19a0ca4786709e1e83d83d1e448c5f8c60c61a43d92e05f0f247897164710610ca0c21a49706126436817c3488e4441883391e25c1e8591e416c1ec991ce25c711ac0ca789010b611a3183c83322648c208308d63d82487111e2a81e4448f618c450650c61ac4b07b0821ac688ba14483025c5b0be0cc319320c919c4b8d220c30c30c991ac1b45c8390e219234820897264448f63e812c3c8631864c81e4332263d84c83d8971e45703191e09a1947b0e213225c791a423c358bf0bf2423c88317473))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_1 : ClosedState 87 238 (0x8840000000000000000000, 0x400000000000000077a50d8800000000000000) :=
(br 55
(k 6 13 0x11a1a44b87d3540cc3c86b1ec20c4687d8c21d444879174224234490c625c3a8790fa3884b88d0fa17c0c64685b0e225c550d60661ac7b05f1a41f4730ea1e499)
x88_h44_2_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_2 : ClosedState 87 238 (0x8840000000000000000000, 0x400000000000000077a50d8000000000000000) :=
(br 59
(k 6 16 0x18c590ca1b43e83a86f0f62645f8308664b866a0605f43c2587317e2983d9130ea20c410cd17e2a8648830ea15c4689e12e2244c84ca3a1ec5d8c91a40f4468891322e8859171fe3583486b1061bc79)
x88_h44_2_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_3 : ClosedState 87 238 (0x8840000000000000000000, 0x400000000000000077850d8000000000000000) :=
(br 77
(k 7 14 0x10b0c21e418c770e236c8d12307d44c1981f9120a60f4418f217c1b4228511ac7b0258831ec3142387d06a3383c8891c46f07d0e2224468ae0ee1ec3c88d1743f435c7b08d17436c3587d1c46903181b1b64686f06f12c20c510ae1741f4448d22c832ccf1ce1bc44c7b0fa3fc75)
x88_h44_2_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_4 : ClosedState 87 238 (0x8840000000000000000000, 0x400000000000000077850d0000000000000000) :=
(br 63
(k 7 16 0xde4482f8ca1b432c3d8391d419c6901a83d19c158f20630d2234cd07a1d4418920c61e4328690de20c48c208ea2345d0650f20ec368750d24d83347b1071bc0923d8c31a40c4750da3883683897e334898e61dc3543886f1f4136378378ea12c318b20470f45f8330ce13410c3b85f0f28b8788771f41e4711091bc99)
x88_h44_2_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_5 : ClosedState 87 238 (0x8840000000000000000000, 0x40000000000000007785090000000000000000) :=
(br 66
(k 8 21 0xf613c1444c84c91a1322b84f19c36c2483d92e2fc3387919419c4b87d1843880f47b0e215c1e41ec7d22e15c6709e348134448f61a40663d84f0ce328ba2521ec1983388614c13c80896378768ef0d21142e8268572646b0670ae194348268ba4781e4448f62343885107d092379060450cc1e82e8571ac278e604139c1f8570de106678418418c20ac711d40e2468730ca0f43c86b1dc0e46983585d1e41ec770791d42f4628d24d83c90121a15c4846d86b26412c2b89b174404868571d41c4448d22c826c5f81dccd4248d89920a398490860c47f)
x88_h44_2_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_6 : ClosedState 87 238 (0x8840000000000000000000, 0x40000000000000007785080000000000000000) :=
(br 64
(k 7 15 0x3d86304b0c60fa45c448e65f8d70398be07b44468a2635c410388990de909130288ce1c43689910a3984c8c6278338ba0c62ec17831a3a0f42c8f20c61c43e8890f63fc738cf0c91e49b0bf0a221a1f4e30921e4830c90c60fa4c8258710ce1f47385917c1dc491063583189b0ff0b2908bf10639c75)
x88_h44_2_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_7 : ClosedState 87 238 (0x8840000000000000000000, 0x40000000000000007781080000000000000000) :=
(br 74
(k 6 11 0x730ee12c4483f0c60f20d6349860562145d825919484898672042042c8618d219c5d04d8ce43c1986b0b20f46f0c32261441c4cf0b21843484d87306f12e5e91320475)
x88_h44_2_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_8 : ClosedState 87 238 (0x8840000000000000000000, 0x40000000000000007780080000000000000000) :=
(br 72
(k 7 18 0xa62543e81a8e204923418c258db264198fe26c0c64c8710c319c4d84d8a215c7506a8fe1842b86709e408388990ce2f81d8259020964c8298490e226c571fe1d4770cb0a623218c2b9320ae2545d0e23582484c88d0ea2044a85919c4d82e8d60fe26c710ee348408e71860ee16c2989b12a3a85f1b40fa6a8358692644643589b0ea2e84c8ce3788904088d1248302487530c6a90b1120da254318d236c8f)
x88_h44_2_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_9 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158003f00000000000) :=
(br 75
(k 7 16 0x21c218478f60f623c3e8ce08e0ec3d8198931f419c2391e368368aa0ce1ec368a60fa23424c790f62b83e83e8ae0fa4787b1a41f46f03b01d1b44447d06d1ec14c5107b1541f46911e16e45c328f21bc6b1191a640c3c8270621a60c46d1c408a8f83107604a0cc038310aa368358794a47303ea5213c368368d61c4750690da1c65c87106644c1ec698791bc77)
(k 8 18 0x298298f2234218da07d14c218ca12c124338430431b48708285509a248650ce3d83287911a12c4387b15c10c48c2591e11e0ca9187d1ec6902988a09c1884f0da11e1722b8670271947b1d419c7101342785723c7b23a49407512c199660ea1a41e9031ed2903d84d1a21f443a462dc388a63b80ea278670760c41d46d0671c48f0450621b4872521ea4941f44887b15c3ac3d90e3b8d60ee154092948f612203a0ec871ac6f07f90b0ea4783d87519423c948e211e2cc3a8d607908a9090f1f411a1948f0d64380cc3891e1d42986b0fa1ec6d0b52521b48883e8790d20cc2b8d63b8e608e48c488530530ae3c87b07b19c0f6328530fa3681e45307d1b44883e8f624236c488450961ec651a40ce4787d0db1221b4550530ce1ec651d43843e8870f60f6258310e11220c46d07d10e918d60ae0f23383c8d63888d83d0a61c411c6b0710ca1ac751bc1f43a8690751943683687d1ac0f4711cc93))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_10 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158001f00000000000) :=
(br 49
(k 7 15 0x43122368e523c3a8278430ce3d83a8790fa11c23c8d15c08e2448f1c40561b42290e086479291ac0fa3c8550ce0fa3683e8d205623c488d611e0ac3584b1d4389262421b446c3886b24c6f02186f0f63e82a8ca1a430c711cc11410e23c430f20dc6b1dc21c3a87906d23c2987b0b911e1ec6b08d0f21ec710711dc97)
x88_h44_2_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_11 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158000f00000000000) :=
(br 48
(k 6 13 0x3989702790e1e424c6f0e617e4b8ca09e15c404338690c6498e30e621c3691e0b31cc3781d86324c4b86d1c41da4387908f1c421c6f09311e3983987910e4b8d60410c6358cf1ae25c77)
x88_h44_2_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_12 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158000700000000000) :=
(br 47
(k 7 12 0x3682b8911c41b46303c8da0f2348368ea4b818c368ea4982186512625c338fa0ca14419491a3e0c647c228ae0ce498f608f1c40cc7508e1e43e83c87d25c23c6d1ac0fa4986d17e378189290761d24843d87518c25c3e88a17624c4f0930fa368e62520f21f4368e61ec77)
x88_h44_2_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_13 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158000300000000000) :=
(br 46
(k 7 14 0xec7908614c38823c790e210c23c5325c3d46883505f11e3892604b23c19c930a63a83a8651ac1e48984f0ca0cc3a85f0651ac1943c8970be498e60ea1e41d45308d17c358911bc13414c3983b194114328970623590e12623c2686708f1c42446b0de0f21c4498e60d6438c621224a23c858e6096438630971ac77)
x88_h44_2_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_14 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158000100000000000) :=
(br 45
(k 8 17 0x3e8730de1ec2e87187b1944b8488d624a3847184787d0cc23c4b08f17423c4719c24c488790ac1f4288550ba1bc3c8911241ac388670f60aa4b8358971bc298731d40ca244ed06f0ae3583e87325c770750ee14c438388338f61dc1dc870e632821c3d8a64791a1221ec4385b8490ca0cc8f08711e4682488f1041221e4478ca21c470971963e88b87d23a23c6b0388d61f46f1a40921b47191e09713c1d86d1942687706f0e20bc3b879122358c20e547c5e8e30ee1b438c368de0563988f08f10c23c6b11b24c5f)
x88_h44_2_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_15 : ClosedState 87 238 (0x8050000000000000000000, 0x40000000000000007f80158000000000000000) :=
(br 44
(k 8 20 0xb623c2b82583b08e15c0cc8f08614c2d8da10e184468ce06721c2b84683316c21c971a441c5989709314c6f02290e358378931c416c2986f0ae08a24c378571ac750439110123947d0570663a83e8bf1bc0a2194870c21bc488d60970d6478931c46306691310e1263391e2cc23c4b8cd0ce0cc7d02b1c415c338710da1d4598d639832c31a524442d8228e61a218c9708f0c62dc438d63b823c710931d424c7d07d1bc0fa4785b0d61d4731110e616c7717c11e388670de0a618c770911ac24c8a82488a0923b8328770d4870478650e425c710a61bc730931d45d)
x88_h44_2_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_16 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f9055ea30100000000000) :=
(br 50
(k 7 14 0xfb04f03519c5308f0450da2551f12c2543b08f08f494248b6092418758cf12a20c2084917424c1d85708e106258254670c2124531441748f90911f2363bc3696207624c418f214416c2988318497041a3e1442544511e12a2e8c622a13c228570a211e2589312e03a1142784b20c32c5b1d40ce5f89508e20c6f)
(k 8 18 0x2549104988a0741884f09325441814c3504920c5b1d40ea1222d8290420e49511e08a24c4901c84f23c258a23681262583107e4a81890609325443c4a906114670e524216c258da3084983b0b605212c2885b23c096254610a22442490609e298ba01a88f1246d02b89323c1a8a204920c478c212225447853174630910920922e8510c20911d43685d0c20ec2892a3781140981d19c3692106d13c12c298ba184104298b6246354208c321645c831e41742a85b0c21d42e42e86d0a21bc9525c48c2c42d92a13c2285706109e16c298831e41844a87918c378478951b4470488da184338478498da4a84886d0924181242e90614c5c8791bc4d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_17 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f9055ea30000000000000) :=
(br 44
(k 7 17 0xbf1221263685708e1062546f11d0de2984b02483520c258471e40de4a85507a14c3c8c20d52443c861043124630830ae4ac1c82388a144650390aa13c2185708e14c2588584b0a63082585512211c298ca18c8f08f0230ae4a9030aa0a21e44789314c7512109518c258258a62e84241243a8c24a8338720a6238630aa42c5b05f82f1de9183a89532c4443688e17420c3689518497)
x88_h44_2_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_18 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f9055aa30000000000000) :=
(br 62
(k 7 19 0x430aa124670a212105e10c510f2114208c611e11420c198790b428855086278084631262384a8671a2154530470471e42985f8c6196288b20f21448786d0922b82881789e15c3181d86311c650418b20741643109e10c318254931b46105905619c23cb70922d84a8498c20450a2238531642b84f0290621642486716c7505b12644c20c510590c213c4a8ea4b8298898fb1d42284189311c6f)
x88_h44_2_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_19 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f9055aa20000000000000) :=
(br 52
(k 6 12 0x23214c8089302b0da19d250920674940c4e904204a1844925405c8f02084716c218530fc23c3ac2b0920924b8ca05b1263286d11e10c5d09319e19c59)
x88_h44_2_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_20 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f9055a820000000000000) :=
(br 57
(k 6 16 0x1a20ea185072160ea9182a8691b408c1c8a24783a8550230823085d05d1a42c4478b24a84a89a12a43c4b84a90f12e2c8678b62981e4708310820e4308b10d249c2d92e1443688f19408a3a90f0299a22f4288971e483)
x88_h44_2_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_21 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f9055a800000000000000) :=
(br 53
(k 8 18 0x95092194104108290b9192248da0c31d408e1143f02e084478da02e32849144124328511741864a863216074228490b709a23c6d1841b41cc6985516e15c7512a16e34c858960ae2e82188f0da2546116448c3a8950c21be3ec818611941d44aa3615c6585d0650c22c4530670b2254288410aa1850b25c16e444658650a6288410ce1240c4318c23e8748630c20861442b0921961f49711d11e2e8d211f06a1445307e11c2484b8511d4124348970a22e8de04792a074368ea12491)
x88_h44_2_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_22 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f90558800000000000000) :=
(br 61
(k 7 15 0x2a85d0f28f85c8330b63682a8ae1141341352521e8b90b101236124368610aa1443483185348c8b83b19404447c768791947382485111e8883509a45c858668750a6919060c61041d8450451d40c4209231b41443684b1964880e83b08a34841848a220c4268691740ac228631846b02b0c21a47d87505e1147d)
x88_h44_2_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_23 : ClosedState 87 238 (0x8040080000000000000000, 0x40000000000000007f90558000000000000000) :=
(br 59
(k 7 19 0x3107b0aa9088192309404640c1983b1ec6505509a092244650d31b44b0410da2542982509112c2445516c0491a448a1e3d41284509a1844a82d8491223284b18c0da24824911244324328368923084103d86205c328d235814c6109a15432891092418348f22420a4878830f2056348550ca254368cd1cc40c348298d60d40d44188f24420c491641723a42a8c912a308688920e620c1e8531643c8248411a45d)
x88_h44_2_22)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_24 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007fb05d2bf4000000000000) :=
(br 49
(k 7 17 0x9116418839082124268338aa1261d81083108212426896091164188788721042484d02b0922547520c1641649112a0ce0884109212a124268722d80fa8884b244150750cc04d0822548f23e17c599220d40dc158fa24c0fa19d2512612a4783516411e4a896288244cb0960560e4299060960bc4189309523c298a20541984789116c5d04a88314c1b8db0c30821644b020c198a215c911b60d42b07616c79)
(k 8 15 0x11c2984b0b63c811c7d09325425809624c9119c248aa0a60e40e43c92a1245b1d41264a88304923c24c450790ea0ea2584192b12623c7d16c106338491545101247d122498790270390f224495033126188ea19611c450488510623a8450921e4268962f8122338488be49823c8302b1961244709310c0ac5f05516c298ea24e0ea0dc790be258b203c92a14c2682984d144670b70950fa2983309616c75093096424590948b30ac24c4917c5702b04e12a338138be0a624c4a87202b17c31020c498ea12223c5f254138158621144105f09620c4908308e0f424c5f0ea12c298b208f0b22592904709a20c4306610623c5304a91e244931441141f85906e15c2384d0c306e2f8531e41d41a89511e1042685316c5d))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_25 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007fb05d2bf0000000000000) :=
(br 50
(k 6 13 0xc306e0fa5b83a8ae06e14c5d03706a07906a16453072158298920a62e8c611932c511261ca2d4658510390a6318858630d430c1c85b0a62e81385306615c4723c186344cb056061845122889961a85b0930ec5f)
x88_h44_2_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_26 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007fb05d23f0000000000000) :=
(br 59
(k 6 17 0xb60cc048110b220c910720c42084909a05647c1a84924a328598d31063c80541b83318c34c4b049082164530550520c42483916c418ea2122b818d1d0750dc1245502b14c5d)
x88_h44_2_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_27 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007fb05d23e0000000000000) :=
(br 52
(k 6 10 0x10c8083b09105919c1083f09223c6302f8ce0ac0f4490e10be2e9261261dc4b04908f194144478b11f41d447048a4a12c3284917c1d4588911645b)
x88_h44_2_26)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_28 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007fb05d21e0000000000000) :=
(br 57
(k 6 12 0xb20b21885311e04c7504502a0cc288c608211e1881324c20c2f8511262e81dc630ba144651251aa0fc3285d1a40ea1c8950390a62085108f1f40842e8d2025a5642c590720ea2083a8651440cc693942b)
x88_h44_2_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_29 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007f905d21e0000000000000) :=
(br 77
(k 6 12 0x11e338730be19412a4983319e39c750d50ea09a254d11f6424298ba0430a62e85b09512209c5f09a0ea2c85512c24c10c8a84988f17c5d0ea2b819c478ea11e1d45d0ae24c511090a232c69)
x88_h44_2_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_30 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007f905d21c0000000000000) :=
(br 53
(k 6 11 0x6e3284d0671064a83f0338512541f84d12c5d06183f1961141b82c8510f22985d0ac0dc298451246303ba4a3a42321f5250be1587489217469)
x88_h44_2_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_31 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007f905d20c0000000000000) :=
(br 56
(k 8 18 0x20e1e4328950e416a0a4530290ee24c5502917c2c82f893136328194931ba2386983912614c24c9b0ee2d8ea0774ac1d8b308f0e44d8930d511c570bf0822546980d82906e14c6987924c0462545b0f211c5712c1360fc2d8b512a3a8930931360d88f83b12a258cb04992a1641d827096238478ef15c5104a86e0ac478ba0cf03a948590930ec25825a3e1dc1d49b1a41441361881d0b2348d60ba0b20a4289260263482f8563980ca1f5230620d49302b09a2e83e8b522a414188771d483)
x88_h44_2_30)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_32 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007f905d2080000000000000) :=
(br 54
(k 3 5 0x6c84319c24873)
x88_h44_2_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_33 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007f904d2080000000000000) :=
(br 68
(k 5 9 0x4783596e20c1c5251740fa788258771c4478e100e8e20846b1361c212c2d89b17469)
x88_h44_2_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_34 : ClosedState 87 238 (0x8040008000000000000000, 0x40000000000000007f904d2000000000000000) :=
(br 55
(k 8 23 0x4715c26c4988314420c4b018825076074710fa2984507d1360ec2585310624804e25491026338490fa2a84a89a0ce15c2885312a20c258258830a6838b71d40ea26c952521140ac3109b05624c418a21245d10716e2542589b1e41f41743c87d2dc6b02b1cc12a1c84983b0d64883584d1742483e86b1e4630499e234411c730a60e61d8499220ea4944b0d60ea19c8d8f326c5906c84319c248731b432838879096154488350451f41d44892a0ec1144d0490a21e42a8911ac0ac4a93649c0e4158e617e1ac4d8491645b0248270b68391211908e24c710b2244268891360490ba748d619469)
x88_h44_2_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_35 : ClosedState 87 238 (0x8040010000000000000000, 0x40000000000000007fb01ca800000000000000) :=
(br 75
(k 7 15 0xc64642a8698e616c15c5b83f1ce232054798791761449517c0761251921e4542882384b0c21442d8e60e62a90608317c3685b0c609e3082d8e62680ec258490ae18d0f01d072254730aa2c824cbf1ea1263d4688be24a28821a323e85a88308e15c6580e8511c216c730b109e15c3991a06e11c1f85f1260ec2885709e2e81b85b1d23183185b0e620c6d1c41f41d88d0350fa2f9071f611a388de23a1d2388468b212a4545f0da1f469)
(k 8 19 0x470de05d2fc5f05d25417c4a8671c43e821e144670490ce2b83f09e07e2d8632540fc2485b1f412a1f83507d1244d019c5108e2d4951743f44a83502892a1d4670bb0a21b45d17c1d42c83e8c619c18c510e111a2d82e83115c11a2f83f08e16c338e63892600e8722ec1a82085d0aa9088a8a23382342c89319c2e83b0470d4288c20390a23383f0be3181741f8be162248471b40a2308370370ce1446305f1b44f0228d90862442386119c2482b0950fc908de0b519c0a2258de11c278e207e0de2488c8ba24c13c238e23a84742b08a09c2784702d12a0de8e8be3982d43090d0821cc6707e0751ce8c84a8960fc318be06e1b44f1e4830fd03f37c43c2d89119c1644a8ba07a3883183f06707e18cb5096184388338ba11c1b43889e4188f8178750ce25419c1f85d0e29488317c1062f83e8ae11c278da398748611bc6b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_36 : ClosedState 87 238 (0x8040010000000000000000, 0x40000000000000007f901ca800000000000000) :=
(br 77
(k 8 15 0x5d0630b636824c630e516c4b8c222e0953a448428a4a25c610c62f812c468da17c2e86115c33c6a8310d512e4681f84d12a0d44b0318971be125251846f01f4491b41b4498ba0921c8d224a3a47e82e896358148410b21f437c6a87e12e3944699620e1644b8954440ac4b8c204b84a9286a07e15c114970971845d1cc11a2b84f0b71ce2542d8be11a4b84a8971bc710308764542783512109e16c6d0b3144498630d624216c731060761443992e3c88f87189610618ccb06d0ae0fd0d0330c624c7304992a20c3e85918475)
x88_h44_2_35)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_37 : ClosedState 87 238 (0x8040010000000000000000, 0x40000000000000007f901ca000000000000000) :=
(br 59
(k 6 11 0x1643b43786b18c4a8710b31961743382d8e20ae318689250f21ac734a40c6838370ba1ac6987126c19e1c44a8c61aa379060ff0e62586307d1bc97)
x88_h44_2_36)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_38 : ClosedState 87 238 (0x8040010000000000000000, 0x40000000000000007f901c8000000000000000) :=
(br 61
(k 7 14 0x1111190fa43c4884911725c1544889e0aa2443e8491bc8303c8512444647389120c0cc288731f40284f17c1e417c2e86341c3e8d32521b41c84892523e20c5126c39c2b81845f08a3e83509a1040f21a43e8912d47086145c2443091f08a1f46f05d26c6b03f09e0bc25c570be1a21ac2f89b1bc17c4b1c445c2088b89a06a3e83b1110d220c971070721ac8b93608313c1e8e222e10c3189b15c77)
x88_h44_2_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_39 : ClosedState 87 238 (0x8040010000000000000000, 0x40000000000000007f90188000000000000000) :=
(br 66
(k 7 16 0x198590ae05e12c2c8750ce2f84f04a84b17c12a2f8671641441f8570ce3884f25c11a388bf03f08e948e60ed24c0e2254c31da1849718c1ce24c348750931145f0750d22b86309709315c1442b89317c6109612e279360171cc1d8258ae19c8a8d610d24a318331a215c258ee12922617c9b09b1dc1e46b1ec2fc2387b0bf18a2547707b1ac6f)
x88_h44_2_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_40 : ClosedState 87 238 (0x8040010000000000000000, 0x40000000000000007f90088000000000000000) :=
(br 68
(k 7 14 0x2b84709e16c15c4b04b1a60ec5f08d20e3781983b0b612c7700b8211d25b81184f07233817c571d212c7107e398948e90e21bc6b09506b0e61f42282481917cb70730da6f82585b44416c358ba0be6585e85e8de16c358e24d87391904512c1cc5b01b0961bc1583f0922f81f84b0de3583882ea3e4d9061ca15c15ccd028a422348ca260ce2089289e242144698ba0be2d4288d60ce0cc4686f36c4186286b26c7b)
x88_h44_2_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_41 : ClosedState 87 238 (0x8040100000000000000000, 0x40000000000000007f900ba000000000000000) :=
(br 55
(k 7 15 0x40c1e89208e3e89504e4d81d8d10450fa47c3a45f26c0c4289664b89091920e26c2446914c07125c3b87d2dc6b0711a26183b827092468338468bf1222483e86912229825c9b0e21dc5d16c0be1ad210e20e23b8f12140fa16c9b12e12e144348a621473)
(k 8 16 0x9b09711e15c3886d0570ce0ae4b96e11e19c1b42b86b25c26c478478da1c426c2883f1acb74945d07d08e0822f80ec4f0ce11c2f8530590ae19c4b23c15c3646703114c0c45f06d1843892e11e0fc718710be2d88291505723c2f46491f25c164c31ac6904784897a3240ac6b1a44944b8388d22e8ee0f2484708650d21b6298908f12220cc0925b93609e2582c84f13623c5319c05610c8a89726c788ae0790da3cc9b09614c5f0710be1b412e368270761646716c09c6783b0cb14c12c5b0ae3b91a0e21254a41947091e1844942b8951c42d88f85712a35823cb71922549b1091922543092e3487881383307e15c9b09b19c158338771e21d8768f10e236c6112e08215429a2224a2585b23412e26c8d09b10a2345714473))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_42 : ClosedState 87 238 (0x8040100000000000000000, 0x40000000000000007f900b8000000000000000) :=
(br 61
(k 8 19 0xbe0fc10c16c3486523c1f82351f17c2344885b0be2782f84f1e5170761de2ec85805034976908cf0690e46701f8690b60bc1da5209123c33a3e0c44147d88a07a278a22524946789101511a1950d0621142d8ae08896e9282283102a1445703106e15c1d8ca0fc6b0491231222d8271bc1244782786f0628f82f04f0623582291504e13c5719e4d845c3383a0ec0ec4104e0c409c450410b62788785b15c730c905a0b61bc4510b05e17c5106111e26c648d23e88486f07d136898878e10de324791ae1b6135210232520cc298d339485)
x88_h44_2_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_43 : ClosedState 87 238 (0x8040100000000000000000, 0x40000000000000007f90098000000000000000) :=
(br 65
(k 6 12 0xcf0661ac4d817c48a4226c2484b0d60962143597a3782091107626c2585b0de4685d82682da423b85f0491bc278450860ca1bd1f10b09e4d8379131ac7b)
x88_h44_2_42)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_44 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007fb01baea0000000000000) :=
(br 49
(k 7 11 0x258550950f23484a83d08e1445304a8d22f86506108e1442f8651f41a4278670860d22c8348c20a2234308951c424838853092164348ca4781a88f0be13419c258a60d2484258b217646c908298f2328184bb2360c24a83b1c497)
(k 8 18 0x1642a84b8c2194254330270e42f42c91a0410b2498430763483244b9260ec3e88d1142dc3484992e23c5105992625c1d84512a2581444a8590fa0cc3383388d12e164610330ce2546524c0b2468861262344501942392a1142c92625c218d212e0ca498950b2258be04904b0861a4fd23c7286712e278338710c20b213c1691a06708e4989704e34825c478d22f87d87d08d23c234970cc2361c49306923c3f08d0be11a2c88a03d0b24989508f1a41a44a8be1c44b03307907a1643386923c24c3487125c5114c12632895123164144338790950ca10c8f04d0ca1649317c23c7286712e27808c6509733c268a62e825c1a4e10dd1840e24b91a0fa1d835049144254248710d21645f24c0e21644685d0ce4783b03e9262383886907a1645f10c1f62f8960591a41242f9261f62549592e12e1644a8ba2343886714c57))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_45 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f901baea0000000000000) :=
(br 77
(k 7 14 0x7d8590c2114930710f21848d07d0c23483c8710ce252164198490f225c8d0d2174530e512e19c4f01c8410a23387112a0923485d0590d21f46515c0e4288650950a23c8298e20c2348450511f4630510b204e2542b8631c43c85d8450b224c4a8d21ea3cc2888d1945f)
x88_h44_2_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_46 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f901baca0000000000000) :=
(br 57
(k 7 14 0x3b16613c3c82c8951a43f4928a206943c630b7174374678510950b22f87d8db15417c67086424114154950760d21e46343c144fd1be4982f8790a611a11c1e8c60a611e9191b1a4234450d10b21e4510530ca254478671752903d0aa04e0f42a91a07a14c4a8ba12a43c5703d18c33c598951a49b)
x88_h44_2_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_47 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f9019aca0000000000000) :=
(br 65
(k 7 14 0x238ce1441c4530aa0e21f4610471361f45f0ca498218490aa1142383989e0aa2c8328be20216453033a3235c2a8c24683089508a07226c790bd07e0cc468e621224c6889b1945d1090c31363c8710e62583087d0d311a0c4288610610a23e96232445c2989b1e40d4258611364b88a8971c463)
x88_h44_2_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_48 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f9019a8a0000000000000) :=
(br 58
(k 7 14 0x971c422825c7118c4a43184983f04e388f31ce2f824c8f12e27812c5d91e2b8208670be3981987912e2222f82f8e613c2b8b219e15c5309486225247c3c88a08a14c6304e12e4a43c8bb19e4545926c33c4682785f12e0e89b0c20d483)
x88_h44_2_47)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_49 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f9019a880000000000000) :=
(br 53
(k 7 16 0x670fc07e23831114278971843989582148c07a958450c21c44b0e712a23a0b21c45f0a61949306518e478238790e21849718c1c41c44b03d0e21848f03307a2547307d0c24b8d20951ca12d2303617a0fc2588e1cc5708489210424c590731a40f42388310c4848892e10625c611742fc24c6387a0cc0a4238e211e338e705d15c39c2e92e3a88f84b1ae08f184258731a412c571230c22e89183517a0d2308450ba3183c8711d49b)
x88_h44_2_48)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_50 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f9019a080000000000000) :=
(br 59
(k 7 14 0x1e60e425c3309604906e1c43092a2347681e4370361143092e0c21c43c87d12a2983087909547c958d631812e67a1a03c26c4789709c9286f8791a21ac650410e61849517412e0f42999e0d65b8ff1d41364a83d0a60821243c8d61d457)
x88_h44_2_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_51 : ClosedState 87 238 (0x8040040000000000000000, 0x40000000000000007f9019a000000000000000) :=
(br 55
(k 7 16 0x24d2106e10724c4185143c248b70830e61062986b1d4106878b70664a83486b1da3082885d8950260f43a9260a24186117c92848c4a8be16613c4a8ca1343e80d8751ac2c43484a8961ac468a64b80f4248510a4118470510f21a45f083194268530d60be4a9250530d62cc971744a44a44a87914c4843e92e2564844b8611ac77)
x88_h44_2_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_52 : ClosedState 87 238 (0x8040020000000000000000, 0x40000000000000007f905dac80000000000000) :=
(br 37
(k 6 13 0x184358910da14c0fc710ca49814c2a92e0fc194298be0e61943889e0e2478ba12637c23c2f81f8f225d1908a08e0fc3704711e25c5304722a24c710368794648f84712e7e8498bd26c0dc2389718463)
(k 8 19 0x4b85f20e2d447c108660ca17c5a8490e40cc2f88f1221a83e8590ca2561f83309c2549185a0b611e2c8550da25c3288a0ce26c5104a91e41c3588e12a1041087d092072478c201f8974446a81a91e91861062389260414343588f0e711c2981f86b11e3884b88f08e1c4bd04a9861943586190908e1c4b147c39c1a84f0b223c2f8710d60a61ac3889a1940be368550ca4a86c86d0ca1e43592e072244278c2498499362e82322452b0551221849308a232154488ba33819c088794644989585a1042a8838652444f06d0951263386e23232d15038926238588c90494ac498be2560c21c49312a12a0d83b0b21b42d86b23c41c8b88b87124c0821e42886108a3385f0a623c2392a1951f02085b0da0dcb12021542c87988f0a2164651071e424c6b049a4216c358e20aa3092e12e45c2d43e92612a5e88c8930aa13c6126c63))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_53 : ClosedState 87 238 (0x8040020000000000000000, 0x40000000000000007f905d8c80000000000000) :=
(br 61
(k 7 15 0xa243c0931842e8ce1b419c1d19e10825c6106a12c3d07122e03c47833833a1e3284d0fa0c61342587e35826c6724448c868228c616c2a85d0a219c3c8388790c26689e12e23c208910f20f2138370910a21f84d83c99a1f44889e1982782883923c168631da1da3384988a1da1b45d1240d424c4b09324418d130650821f43c8610cc0d43e85109a15423c790621744f0790fa0c6248e906a1746b03f3f45f)
x88_h44_2_52)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_54 : ClosedState 87 238 (0x8040020000000000000000, 0x40000000000000007f905d8880000000000000) :=
(br 58
(k 7 16 0x478ca1f44a8930610ba838c707d20a1ec3592108693824c950fa18c3d83c8ca8a818c950f61f43289306a2f83191509e1263e85f11c1e6184950510c2328930b21261ec24c3d9923647d25c0931861ec7d03a478fd23a0d44b8498d11947107b0e20e224c7d12e08e17c2b0d921211c4916c0f21c47992e24c1f8328be4d83fd0704e0724b85508e26c73)
x88_h44_2_53)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_55 : ClosedState 87 238 (0x8040020000000000000000, 0x40000000000000007f905d8080000000000000) :=
(br 59
(k 6 12 0xcf47c8588b82706a12e2681a84d1c40f4651ec0710ca3d85f17a4b832a060ba2443085914c0ba1947b15432c9518c1fa0d46e87b33c434651fe25475)
x88_h44_2_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_56 : ClosedState 87 238 (0x8040020000000000000000, 0x40000000000000007f905d8000000000000000) :=
(br 55
(k 7 16 0x910488be36826c391230c62549117424409c1e8be2c84d04d8ba2442a8921443a43182a83d12a26c670ba124610d91860fc0fc6305912424c2451514c710ca1132fc3a4248be144228fa0f63f4288288e21842443d8921746b1210590a2298908e2404174388fd26c1541f89512c31c6b1d41743384d07a14c0fa26cb10e41883a8c214473)
x88_h44_2_55)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_57 : ClosedState 87 238 (0x8040020000000000000000, 0x40000000000000007f901d8000000000000000) :=
(br 70
(k 8 21 0x42c16c2986345c8f0510921143680c83716439cbf0494148982a86d0921982c87b0a2668ce1da1b42d8750c62384785b0ea2423381d05b0e22689e1220aa114278911ec244630911243a8488b222e368be06d39c208630630a62c8478e20e2164318531345d05b0ba17c3187502716413c710930c68b93611e17c164388f519c610308ce22e478478be13c650ed1be26c3284b06a1340be1247b0c68b8ee0c51363d85e8630c21641a8ce1c41e8268650b21c4531072362e8de05f39c618611920cc3783b86f12c73)
x88_h44_2_56)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_58 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f981fcc30000000000000) :=
(br 55
(k 5 9 0x14c4885d0e7124139361292564d8b92462f8314598be07a1d8248a607e14c9b1c42342285f0ba48465)
(k 8 17 0x24c2e8730c216c24c7903ca4a3e41e41b8410aa24807e2884f0aa3687909a3980fc910491e4268550da2d8134491742e4668ed07a14c14c9109116c234768aa3083686108a1746323c17431836c6d0ba0fc2583687907e288368aa06a1b4630c24788f86d19c1e49289116e3342dc490630da1840b0910cc4f0148ba1cc318478c20a63682e86d0c29384882a082124478a22b93607a0ba16c2a91e48c47c5d85111a2462b8930ba0a21744b2440a62e8910a2062114288ae1e49b08592211e2b8688d724c4d8c22f85c8b10c206748c930e90f24241e43999a0922d85505b0aa3091e0410aa1e48f22e1e84781c85124c368cf1230a61b4288ae4d8ca0a63944942984205c0821340e4650aa4787a02a0841c83f11a174179220cd0621e81c88d244318be10b0da4785302f07e2b8488be07a2445526c37c158848cd12416c3c88d1222f8fd1230aa2449b13c71))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_59 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f981f8c30000000000000) :=
(br 62
(k 6 13 0x3541c82d07e02a0a61245b0661948f0b30c60da2b8158ce13c2f0178932560c6588330824782d09e1bc5106521a1cc3788a16631c2289289e18c5f)
x88_h44_2_58)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_60 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f981f8c20000000000000) :=
(br 52
(k 6 15 0x498d922a47c43426a264242883d03d0a62d91e05313c47c8f0491041f82e8de4d85f02f92609e2441e91e0624d8e2252454318498be0fc1b86f1941ae498cf09b0de228478c217c7d)
x88_h44_2_59)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_61 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f981f8820000000000000) :=
(br 58
(k 6 12 0x488790b50f25c8d123c07e5c8d106a0a22b8be09323c1b83f0ce15c6509304e0bc2186319e2522786784515c808fa1ea48c7380982712618c650cf1f49b08f09317c1783f01315c1384f1250ca15c2d88f18c71)
x88_h44_2_60)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_62 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f981f8800000000000000) :=
(br 53
(k 7 21 0x498c900fc268c21b43885d24c0fc1a85709a4881104891e24c5321e2888982a06d2443a8410ba184330278a20cc0cc5f08a0547d07107d454478670f40c22441e96a0a4114368310ba2882f8610cc8993608a08a1743a82f24c1448f03f06223c9b08f0da114611940748582f0ca0f4298930e117213c3186d26c4542f867104488f206323c11e9289e0bc1f88f8be0ba2289105f11e498d209b1261f41f43b17c1f44509b1746f)
x88_h44_2_61)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_63 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f901f8800000000000000) :=
(br 75
(k 7 17 0x3a0d41d91e0731e4308691030d21e428936136918ca0391943081d8f28b83183107613c3084501951f2562481d0ea3688205a144228690ba41c3789a04a1441d84507a05c1987689e172318a624c1b43a8631c40ea898cb08a1a47d0310761141365e83ca2208c26831126368368aa1b61145d1050ba1d4710499be3943c8c207926c918650aa318228de0ea1147d08f1a46b)
x88_h44_2_62)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_64 : ClosedState 87 238 (0x8040002000000000000000, 0x40000000000000007f901f8000000000000000) :=
(br 59
(k 7 21 0x1729582f88f0f31d4198198da0d41545b09a48815d231e61d4268650c43d4198910ed1365c82f8b62083284d09b1743a86d1224a4490911841843d08b84d2345a8248b633c5311306d26c1e847819076328d216a45c3283d1ac0da0f4b5192256104248450720923485f1941143a8652262d8fa09112413921039092244898651f41222a82916c6f09587d1242087ca460c433c690c24b88188188d23c908911360f4298691050420f43a92e0ec71)
x88_h44_2_63)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_65 : ClosedState 87 238 (0x8040400000000000000000, 0x40000000000000007f901faa80000000000000) :=
(br 75
(k 7 15 0x1b613c0ce4784b1260f22f83c8ae3685b0ea11e09b17c478da1d417c4d8ae16c24c4d8ce2c819c2f8570b63683685b13615c4f12122214c2d89b1647105984f1c46c8750b23281c44d8530ce6f9212361e46106511e26c2d8310c20be1944d8ea0b63887918c4041646d09b11e3c84d8591c469)
(k 8 16 0x8b84b09a1d445c269360270268f83b09b1b47103886926c1983b11e2c81263687523e4d82a91e0ec24c591944941e42e8309211b43283f23c11e5e8498911b40f2918bf06643c2a86916467059a461946d87111c530430760fc2c42592606a1949b09309b19c26c530da3c80e42e84b2061a48f0a638823c930e23a89e0308e2194931030e20f49b04984d96e136248471b4388a61362cc7515c0b21584902e86123c2384f06115c7109b1b423c328478b233807e928470ae4d8ea2d816c4d97a15c7c86689124c2985f88b93623c454571b40ce4984991e1262c8571ce3a83a88b93607e498551841d47e85b0532360fc2a9360da478ca02703a13c750da348178571e45f0710da154268388a617c14c6503f0ea1e41222986107e1e46926c464338550531b41c46923c63))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_66 : ClosedState 87 238 (0x8040400000000000000000, 0x40000000000000007f901faa00000000000000) :=
(br 55
(k 5 12 0x1252dc0ac248a60928385d12707e15c711aa19c328838b71d49b02f83b06a1742c936194598318591c497)
x88_h44_2_65)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_67 : ClosedState 87 238 (0x8040400000000000000000, 0x40000000000000007f901fa800000000000000) :=
(br 57
(k 8 19 0x2e82886104606a3c81d0524784982f0ce23c2d91b07e09e0bc33a320c20a45a84f0f41b4971c41c41a83085611e338760b342c1d84511e18c4d0d50ce1840fc8f0971263882084d1547688e0790a23182703a0aa25c4509e1b41b44987612e0ac5b17c1341883902904523cb10c21363c81586712e1b47106d0c20da3885717c5304f1ae17c26c5c92e3240a47522e08f2dc6b8971842dc4711f19c65023c790ce1749b0a61263884991b194690610721a40ac5f2521946f)
x88_h44_2_66)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_68 : ClosedState 87 238 (0x8040400000000000000000, 0x40000000000000007f901fa000000000000000) :=
(br 59
(k 7 17 0x1ea52027494124388de2361c45726c1bc1e82b8590da1e49b2422583484302296e45c859364848f09b0ce1981343287126c3b10904509a092378554a4478a6136136928750aa484768b608f2dc328271368883792e1231364b84b91e31825c3b0320d44782f10511e26c6d06319e2c84d8530b62b8ba19e16c368ed04b25c1e8148cf21a12c2b89714c2a88d8711a473)
x88_h44_2_67)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_69 : ClosedState 87 238 (0x8040000800000000000000, 0x40000000000000007f905fa000000000000000) :=
(br 46
(k 6 10 0x5b8350e23cc268758b70ce15c6506718c3cc6a8572161bc1c4b70ca0c66792a06933c1a8650f319e4a87503b1bc97)
(k 8 17 0x5323e45c3696e3fc358435290764843592206b23c6787325412c3089119e0e61c43292a4d81369296e06c1986b1f412c1992e0b608f1141c52b113096349762cc4ac5e89107d1a40da4787d14c6b0e603e96e0d42f8561222487126c0ac2485311e1cc9515c1c4308588090661044788985b154909220332443092b0611a42d8fa12216423c610911946b04b0e21a43282586523c950450721843e8370491ac9b0950d21cc2549b2523c83fc0e84d1a4328590f21843892e3189290d06b12c056928358690a648c4b23c1ac26ccf1f40fa798cf0cc035a4a5b91b06a158490a61c4570338fa40c48823c4d8fa164550590e2298328208fa2446b18c3c45f83303116c23c650673849507d0950e26792e3a834871063244908490c90b2194248fa0c63c81a46a8494940ac950f30563e87126c1252906a87d1243883e8a60e21d86d25c6f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_70 : ClosedState 87 238 (0x8040000200000000000000, 0x40000000000000007f905fa9d0000000000000) :=
(br 53
(k 6 15 0x23c3280c48f07925c750510b625c19c8785b08e25c610331943e87524c1644992a07d0be2543292612a24c278ea1f80aa3a91e0b24989512c1443c85512a0f22c87515c12a4b8b309517c5d)
(k 8 18 0x1c84512e06a19c4b8b212a2f81e42b16c2a82dc8f1be308238550fa24c2f84f0a60c23f419c478be13c2992a12a0ac1a83e8a62c8158b60f21543092e3a80e4308fa0f22f84b8b20ea4a83e8a62b8308930720ce0ce498550ae4a82b89714c0a64789509513c24c971644b05512e16c0aa478970863e824c7d0f21261f49717c13c1f45f0ce2b88584511e2682b89714c25c25c6705714c5903e9260763085726c5108f0820310b6478932c42c41e87506616c590550861645102885b23c11c1f926308308510b212a3a93625217c4d826c670f479026c671e4268510aa1849718c1363381383f09a478484752540ce2c88f0be0be2889724c1e4478b62e817c8f13625c2d84785f12e0721362c8ce49823cb722e25423c9708e3181545b9260fa4b8499360be11c631441e42546707613623c4a92609724c5117465))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_71 : ClosedState 87 238 (0x8040000200000000000000, 0x40000000000000007f905fa950000000000000) :=
(br 55
(k 6 11 0x24c1341261f88e1642e92a1261d84b8a60ba07e1d4309261e4298be12e16c4987e8931364943f11319c7d0309261f465)
x88_h44_2_70)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_72 : ClosedState 87 238 (0x8040000200000000000000, 0x40000000000000007f905fa910000000000000) :=
(br 54
(k 5 9 0x378170420fc4b8fa0ba1646491e11e46c3e93607e23c09e478970de11e1f8a217493)
x88_h44_2_71)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_73 : ClosedState 87 238 (0x8040000200000000000000, 0x40000000000000007f905fa900000000000000) :=
(br 52
(k 6 12 0xb8570d619c7e8d50930933549501e8670b26e8338fd07a194270320ca28824c318562545b0c91b48f04a8e10d64789304a8ce3c92e0a61ac2c84991e2545d)
x88_h44_2_72)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_74 : ClosedState 87 238 (0x8040000200000000000000, 0x40000000000000007f905fa800000000000000) :=
(br 56
(k 6 13 0x23c4b83f0961744a82e8ae03691e26c3c92a0f21e89718c2543181b1a447419c3c851484178fd0790a21f85b0ae0a218c4a86507a16c5f08f23a02c1485b0b23686790b25c93)
x88_h44_2_73)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_75 : ClosedState 87 238 (0x8040000000000000000000, 0x40000000000000007f985feaa0000000000000) :=
(br 58
(k 8 15 0x1145709e32c1a44a8570b70e23f44f12c1942c92309636c0a82c8651a41f8a61a61543486d8a61983382389112c1982289514c5f1150620ac0a8950be15c104450b20b2254330390d2328c603f14c48c430c61646d11b1d636c318338632540490f2918550d2318b216c23c6508f06519c5f11502e0b42184f12219412a3389117c2c8a60ca16419c5f1190c64a8ba0be19c19c348a206a2d8e24982285f92a08a2545302708a08e1449517c23c4a8ae0372543c82f09514c254798be2d82543c85316c24c5f0ae2c82284a8c212215c5311e0822a8c608a04c478138950b233c5309316c23c2d8ae11e1442b89317c11c1c8530be15c478c63283285305725412c3091e12217c5108f1e4498d209119c154370ae1262f88f1b49b)
(k 8 17 0x762e42784703908e2582b84f1846908c8922dc258a202b8569284916c344888230664643285305316c5d08792a11e328591222560e4488d22460d22585d05d1845705912a11e1a8490ba2d82383485d0da4789109107e48c348ca1644a8918490ba0d45b08f0b6308a61be36c5d86d0b62446689e4981143685924c4889506d12a2981e89513c08a1743392612c13c5107e0ce4a8b612623c2c4678a611e278498b716c6926c0c2254531660a22585b0390a62e84a9362f8238ef1661b22542542711509e1841b87a05311c1f82f0be349363182d8958ae1742440d44883108f17457125092092488b60f20fc530668df1e42d8c22520ec368950b20ba488be4984780ce9284916c1e4650be4981748f0a62545102e91e1444a8ae4d84842d89b03622a38c2c89524c8f1a425409e19c488b50ba1b51901508e3081b0d224c8f0950f21a49b18c71))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_76 : ClosedState 87 238 (0x8040000000000000000000, 0x40000000000000007f985faaa0000000000000) :=
(br 62
(k 8 15 0x5d8b30a60ae2d81c84106514417c718e20c4368610431221842d8670ae2c8c60b11e2194238a60c22d8330c6348308690ca1b40da4783f04348c494610610d4248ae07908e9586517e3181f82b0921841d4488950d45b0611220d423c4917c0f21942da4612a444610593f423c1f8421222481584911c1e50d0790d4530510d206148c1a8ae18c0fc5304712a122248be389260610ca1c49303687124c1c45709311e0fc6116c338499130ce318498b70610ac338498921c4690388ce24c12a338c62262d8288530ae18c591d49b)
x88_h44_2_75)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_77 : ClosedState 87 238 (0x8040000000000000000000, 0x40000000000000007f985faa80000000000000) :=
(br 53
(k 8 20 0x4a84a8590ae34c3280b0662fc878910b903a1045523c9481b48f0570ce4a84a8b22449b04da4616423c9517c0621044891e4a42544893631848c4a91e4a4498d217e15c0a85b0f91862882885f0b63485d04708f0f42892624e06923c488b61449b09b08e1440a8c63889588e8951223a83a8961943ec8a8611a42445c813c4a91e12438a460b62443508f0e23f4278961e21c42785b1849301082d0ea1c47e92619a1045105f07e23c690389263189126c790f122206a244710791e216c278a63f40c25b93632c7d)
x88_h44_2_76)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_78 : ClosedState 87 238 (0x8040000000000000000000, 0x40000000000000007f905faa80000000000000) :=
(br 75
(k 8 16 0x6b030a4a24c748f315c08f2c52b20e24c510370be3ec5d0650b217c3586118c4a49085f0530940ac318931943583092a3482988f0ba0c25b86926c0a21a42e83b0c624c4a8ce6c91503585f0a649824d2108614c4d86f84f184324498d6348fa0ba1e4124174794943e81847924c13616c3586123c498c606b0ae2548f0c624c691c434423c1a8ce0472544d8ae0611ea4d8c616c1b20d42e92a12a1847917c1ea0fc5f0c64042d8571640be15c9509626c23c630b63282b84d8f52dc738d624c3246583508f06a288610931647d09292a4a43589309316424c631c475)
x88_h44_2_77)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2_79 : ClosedState 87 238 (0x8040000000000000000000, 0x40000000000000007f905faa00000000000000) :=
(br 55
(k 7 19 0x4709514c3588d85f1f40d47e8e10c238838848a0e3a8248630d621a3d41ac249220544a83486b12a2d8f20a205624c368610aa3641e88e02b0ba4a89317c24c6b0f314c24c710fd0b63180ac3092a24c650610ae2c8ea0494343cc388ea3e93607106a1ac2c86125426c2c86b0be0b21ac170560b21f82c8ba0d626c4a8a60b219c711e41262f8451f497)
x88_h44_2_78)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_2 : ClosedState 87 238 (0x8040000000000000000000, 0x40000000000000007780000000000000000000) :=
(br 83
(br 67
(k 8 21 0x208690f220e4c82c8690ba218208691ec0ac1851b07e6e81645503d1ac2683f0d420c8d83504e0ec0dc2d8f6134490db20639468841a1609220c4508313c2c8a211b1aa1444c8911245703488a1e4444418611246d0630d6174308208d21b41250b09a132124418ca2061a4268b2478368650d20d214c369320da4784c8ba05e0fc7b22409e8f84504911e2c89085b1b43b82d8f606d3b48f87717475028a021b4248590c21a42fc8c8831e4264771123e81444c8d60b42a87b21e3343a83a8d23981e4448990ac0cc268920621142c86d09a2e8fe0920442c86908a1cc6885107318414c399124a8689210861ac1644a8891243a83320423e1148584f0ee4c84a86b11e308510b212a3481f8f220485)
x88_h44_2_8)
(br 76
(br 64
(k 8 17 0x4704f0f63986f0368e613c1cc258ae12e378378f64484984491f10a24c730931d45903a8ae13c3787b1c415c928871130ae21c731dc0961e4b31a20b21444888521c3d84384b0f63b84487d0ea3784386d126398d60970de12c2384f0ae19c3d91207b224268591ac21c398ee3083e8870de1cc4b87b09a17e1bc710ee31810c891261ac3983186b23a224710711dc5d0970e608e3e824c2187325c7104b0e615c890731dc1dc6f06f06f4a43b8931ec5f0890750c22c87104b07e24c5f0971a2494770970ee3d8438771cc1f4448d10891cc6f0670e64943b8370e21bc6b16c3246a8498be0714741e5191ac12c318731dc7f)
(br 63
(k 8 19 0x19c3c8690530da074b9216344208718790da268238288c632c1b4731f419c368e22223b8318cb0a64381587907d1142a8d603e99630d110a61cc8c87b07b24c1cc3d919126388be09a1262f87707711e318158e611e2987103896e3582290e2e80c47d0d617c318358ee0764042b87b05518c8f05f0d61dc4503d06a12c4882b24c938748870ea398b603d0b61c412c8d444334748871cc06e24d110e63181dc5b0de35848a122c8888888e610c1cc5b0590de359090f60ce0da358e24481f4448771cc248498860c485)
(br 68
(k 8 17 0x11c3480ad2123212c670948ce2785711910e298248b60ae25c5f05f2144a4278570cb0b62ec5910e0be3686683342c73022a3a4946e836861076479291091ba15c9710a0d20fc2b89e21e1942b86910e0dc114550a62c821c970b2154428ba17c6b08708714c1242f8b610e3486b1bc3848484102f10e888611e211e21c5b10f12e1bc6b1dc12e11e1e8e611e278530ae17c09c2b8ee02923c4b8d61bc2d8e225211e1883b03b21c098379294541383487d1141249088f10e2785a8450d63b8249212147b)
(br 66
(k 7 15 0x10e498bb17e2cc32c718c609212c318de1cc3d81f83b0860ce278630de12618c2188e25224c3184f1cc7d05e86325c3983e8f624c530218611f64983e8571ec24c7317c12c0f43487d09a3184f0ae10e2987888d19c21c730972222f8b212e15c728cb0351962382b87b12c25c8e8c21ca1ec238de24632c258310c24382b8ba0320cc731ac25218c3d92e35c928ed10e1da1ec948531ac77)
x88_h44_2_15))))
(br 67
(br 63
(k 8 20 0x530823a86d07212424c510b90922e82443d83b18c0ac7307b16c4986787b092144531940aa348411221242885d08a092368248912546b0d51262382e8fb1230da3489a0ce1ac10c228270b61ec0ea2a42c19c2ea3e1b48910b1120a6618d30532461949306703d0ca17448a2235848a12026398b21963547d05f8c5112328471091648d03687b112328930891643e8f203b22420812c2e8da1446b08e24c269020650b21ac730920b22043e8860c485)
(br 66
(k 7 15 0x23e4542a86905713c1a4632160c308e424690531bc3992a12a15c678190bf0d40d25f8cb0960d23192e0921cc5119425c1e8390a225423c6911f14c5902785724c298610861921e4348c63e8424950731922a8ee03386a758190410d26e8848478dd3c47f886093124208898b2184348d325c6b07d03b08a0c4308691ac154771ec11c498730de34c12c318ee1ac81)
(br 64
(k 7 15 0x23224c0bc5908209618c4988e08c1d86f05d19a32c1583507e1243a87920c19c868b70510b26584b88e0ae18c33843106308fa24a0fc2485d13419c8d8ff0292261061f4491b46b02f08a10c49c4b0b60ae13c348430b62e8470cb0ba4441783f1ac1ac349c24480c61a8258591cd0722a1be494890c917477)
(br 70
(k 7 19 0x3f0da40c2a8690c20670a68884103b38411c2b8530de1ec450a208a09c188c213c2d9120ba2243c8132061a415c368aa056908ee0453cc3b8ea0761b4298730b64b89092211219c08c730961041ec7282b124198258a20ee1d82b8a60561246905324423c6585716c2e44b86f18c3bc2686f11e3081cce50ee4342b8ba3282ec339214448483b88f16c1942e86711e318b20a2224488488cb18a0da5c88946440448a3a1644783186d48483)
(br 68
(k 7 16 0x8983b0ba144951130a22a9030618861cc488d21c223c530b609530c5d8670da0da3985b46417e14c33a220767085b0a21761cc610531f6688472124b80acb7051124324168450a20563491e0fc3ec228510b2298858950ae47c5d06d12a1442c8ce3582985b0d61447d0511920922e9060620ce8f88f88a0ec16c898ee04e0ec5d04920c1243b85713c7b)
x88_h44_2_23)))))
(br 63
(br 64
(k 8 16 0x24c2d41267884b1448c82589323215c2d8f208e3792a0c645c2d8751660cb0ce5f81d4a41443c84704916c144632545f0498850f618d291343541c8850963b83381a96e1ec658248432142881451908212c6d1ac07a8e9272122122382b8d316c494258de1190ae4a85917e1ac668a238824c928e223a24c388be18a3445f8ee0da358499011e63a49508521a395191cc0514a41252b344229170470e60d4388de4d8138410b611a12c2d89206612c2d909174425111360330de9289b1ec89)
(br 70
(k 8 21 0xe42886a9190b0370d28b89180e8450da3a43ca2e15c858be0be2dc0e4369e608f1443386d45c530630da09c23c948be07e2988a8ae208444658d34a4848ee10724c3b85b11c23a3c4708be1dc0774a431922298512022682f80506208c1b8550c70ee16c318932440ee9489310445c8886711e2882d8d232823c630cb11e2989308f1d218c5c8960721442989316c5904987b10c6991b0624281ec651bc0b21948591723c8383284d19e46c3789320e2e88086f3541242190a4180e48f0cb1dc194830410625c84041e97212c418a21a47305b11d0b6425110cf09a15ce102ba522085f8a220c89)
(br 66
(k 7 19 0x1c41143b8822260f43a8a20520e28491b0de114358d20d62c8208930b21445d0570de24c9505721234c8d85111e1bc8905103b0968486b2361d4830711120ea8491b0d24d8e61241c43a8b11920841c4390711a41a4290e61261d42b88e0cc2fc2e89514424c2c86b1941d44990610644825873112378318f621831)
(br 61
(k 8 19 0xf21d42b05b124268208450411441d45507609a348248751b49b05b0a212c48c5d0ea0a20e41b8f21a40767a8c509a1222b84526c5f0370aa0cc1e87524a24c24c248be0a21e42086923c17c351290c62e8918390da4d8ca06e1b416c4914c2c41443a8650ac16c491c40c40fc189251e42e82e84d03a3182485d1541442a89b0f21046501d1a4228338491b40be134288911e4938e23581c4358350c40481d04e1b41d83589b134328358651146f06308a082098311361c43683a8710ca158e60b31b631c5ea5247c3942d8790c413809c2089b0cc3785b11489)
x88_h44_2_34))))
(br 64
x88_h44_2_40
(br 68
x88_h44_2_43
(br 66
(br 61
(k 7 18 0x3d06612c1bc5d09e0de13c208aa1243a88583524608c2b84d09345c5f01d8311661e42100a0cc20c3d1941ae1883a9960c20d8268570de1145d1ac35c2784192e15c531252360e42092304f1841d52926c414918530c90ea4d8d205e05e0fc2b8d60d62683b08309e2981ac468832e4628be1b620c4b86b0ba3284518c26c3144d8ca252298e609b35c4545f0c60bc7d01c9621921d4418920de4844183506225c9483b18477)
x88_h44_2_51)
(br 65
x88_h44_2_57
(br 61
x88_h44_2_64
(br 70
x88_h44_2_68
(br 59
x88_h44_2_69
(br 57
x88_h44_2_74
x88_h44_2_79))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ ⟨he1, he2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x8040000000000000000000 := by
    rw [show (0x8040000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 78)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true he2))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000007780000000000000000000 := by
    rw [show (0x40000000000000007780000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 86)) (Nat.shiftLeft 1 84)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))) (single_fact (decide_eq_false (by rw [he1]; exact h01)))
  exact x88_h44_2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2.result

import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3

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
private theorem x87_h44_3_0 : ClosedState 86 238 (0x4040020000000000000000, 0x80000000000000003fb035cf82000000000000) :=
(br 46
(k 7 13 0xc30ae0be30c2ba3e1c86286b04a85f0d6314c34644b88f035a3216c8889711e104551ec1041244a8ce1944641484f1441949104d1841546b033122369260a21141884112243c6684908e0a2244244491548704385637c478439051ec53)
(k 8 16 0x9210e488438491e408619c2a893202248da0491b44882483112218e344278f21548704782d07e3c8451ec5f0188911262f88c8871e42483689310e1245516c0822f84908e09117c249261ec44c550f2358478314c9162438228f60490f6228a60922a825c2483321c498f90e46503305a0e447c1882d17c2c417c3919c0ac1c8551144b8678390b30b4931840561ac2d9220d62a82a8be1171246d08f09109e23c17c4a8ce1b4930f23088d88f1942441483708a3b42987684512e23c610b60621144a8911da2f82f8431943683585f08f12e308478ca1b44884888e2a8f62888989711305a2f8124488ca1841685524c11c1c8368f21942a90e10e0b421c551143443588f08e10e2a8a22583d83d8ce1ac2d82f91f0b6328930d90b610e3c8498ca2886a8aa05f11e3d8790ca11e1885b18457))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_1 : ClosedState 86 238 (0x4040020000000000000000, 0x80000000000000003fb035cf80000000000000) :=
(br 49
(k 7 14 0x1260e44392212b20e23c498451242c4208951222f8da1261262c4390269228c81c88722e2284888714c5d06792219e2a83509618614c5d1441542885a91908a1443905f0dc1441c8490ba298ca10e1228c83d0da07e2989712a196358f225a3348c90f092096354910b124c08e25d1b0cc3c8c20ca1342382486b12a1ec7904918457)
x87_h44_3_0)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_2 : ClosedState 86 238 (0x4040020000000000000000, 0x80000000000000003fb034cf80000000000000) :=
(br 64
(k 7 16 0x2d84308a14c14c2884512a0ac610ba3380ba9695e1f88282f05a1744f10922e37c2088e08e0fc27896047334248ae0d10ba7387383a03a11c1f8ae134344951860f62451704a9922445117c0ac3685d18a16c1243c820891126368be09117c248d611c8701d22e0961b8254e71fe1342e9171228c88a83712a4742b84a8ce3086788714c63)
x87_h44_3_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_3 : ClosedState 86 238 (0x4040020000000000000000, 0x80000000000000003fb034cb80000000000000) :=
(br 58
(k 8 19 0x1ec6184b12708e1141b89e08f12a2583b0862160cc4718409e0c41f84907610c3c8722e86182389611e3081788f07e2e82790e29846c43882242248510c22a84782a9b22b84386187b07e0b43902f07e8c82b83f06a1b81f82d14c0bc1b8470ae2a8b609518441c2483516c204531230c22a8618551749302e8570491548719a4b811d2304f0740748f08f0d44a82a8ae25c6301d06a21c155230ae2541e47488712623c2186312c15c6105710e48c4088e12a464318d324e23c5d0b10c624c9703512e1022542883103a4385508e2d8be01e1262544b8870e431c4382b0ae2982b89706e318ca02b032084248810621022386e11e15c4b88707448c328950c68c8249231546b)
x87_h44_3_2)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_4 : ClosedState 86 238 (0x4040020000000000000000, 0x80000000000000003fb034c380000000000000) :=
(br 59
(k 7 16 0x870912541245885317410e8b8b51a21a22587b1b40a60e42a8f619e4980f12d1221984505312a154570af07a318c20490e41ec370930aa308ca1f212445c4a8be21c14c5a84712c3190216a0744a82486114c2a8408c63a818c21c4b2041e89507e3c83689501905a2e84b0aa06e1546512b236194630ea1e497)
x87_h44_3_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_5 : ClosedState 86 238 (0x4040020000000000000000, 0x80000000000000003fb0348380000000000000) :=
(br 62
(k 8 19 0x410920e43081943691e17c7b03109e0e43643b05f12e1f8ea0f60763a84e07616c13c4b84917c4ac530b40ec8d8910cc08e6787687508c0fcd904f06e0fc2385f0244444786604f17c3d1441944787516205625c7b08e228958498ea1542382a86512e13c368720922444506d19e1ec1983d1444b0490be1141d85b0ea2b81f87283117c2382d87515c810910910e40884105f11e11c510e50da24c238c20be0fc2390221a2043084715c631230412ec1c8430b60c41022d8924381243905a16c1387287e0f616c5708a18c238ce09710e0d4338550c65f8170310aa32c5f1230922047504f0be21c2a8962222287188112e238238ae3581240c45f05f16c8705f18c23c4b08715c79)
x87_h44_3_4)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_6 : ClosedState 86 238 (0x4040040000000000000000, 0x80000000000000003fa02a2e00080000000000) :=
(br 45
(k 7 17 0x5f1fc17c9706512c6d8c305909e2542681946907e164e50650e26782c86a1e21c81a49509e1643287112c0cc2684b072114348c24981d8932040fc2789711e17c12e3e8c22045106912e1943f8c318c48c8989709617c6f07f19e30c8905107e12c79)
(k 8 18 0x5f12e19c2391e1c419c678c9025cbb0cc2984f12119c8f1a40fa1c4259660a21c49506512a09c268c203a154451290e20661c4951a406e10c258d22c85882d0a225c228590dd17e348a60410a21245f03d14c194590971844f06483f194288970971a46724c0b22548f05f89741444c7d22e0621948f08f18a3492635814c2fa561548d8cb09616433807e598c70b20761f4451ac30424926112218fb08f1ca258d23f85b8b10960962f8298ca23a0540f81f45f02a3284b8690970d232895144930690961442f85b8931948f08f1260a63c8ce0660f43289530c25c164478ca3ec7f18c0c69081992e0462541586323c36c4a83185f384238860ce16618d211ca258628670973447289514c3dc0ec3189508a448e508e3588e84488a11c7f01b85f0d6248510cf172348338b308e144318c2498de0471843387119e0ce2984b09e2123182fc6106a12c6b05f05e4743842585311c7f07f1bc81))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_7 : ClosedState 86 238 (0x4040040000000000000000, 0x80000000000000003fa02a2e00000000000000) :=
(br 43
(k 7 13 0x25c47c8e8c50311442c92621217e4988114c0a24b8b61a60a6474309263184b82f12614c6701bcb948c7b8e50962246b04a82c8ca19c9310914c348498960ca1f4630670ca1f43484f0c62d8588691ac8f085881236499091f612c1245b0d314c7f)
x87_h44_3_6)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_8 : ClosedState 86 238 (0x4040040000000000000000, 0x80000000000000003fa02a2c00000000000000) :=
(br 57
(k 8 14 0x12c09c2081f966968238fe23a1145989284b4a40ce254cd1be4785b06e07a12c204591fc6912d24a0ca2781983d0ca2f83712a102238188c512a2248f08f06e338c609621a348868c633c19c5b86906e2188e853204510890d61f42982f8471fc5708122e0b43e8278811441c42c8650fa3184081e8592dcc512a0d60d24a8db09516c024138b28288986519c48c3886b0fa2b9260c91292043388a1e42542b8791122688f0aa194204298430ae1fc328d224c484258630862242b8931446f)
x87_h44_3_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_9 : ClosedState 86 238 (0x4040040000000000000000, 0x80000000000000003fa02a2800000000000000) :=
(br 58
(k 7 13 0x630ce15c2585b02b07611c2582c8b63f818cb719e14413c11cff04e0fc348be04716c278631649309704719c30c5f09e15c3191e05723c388931020b61547f12e37811c4985123c1263385f1bc3f8348810be1445714c07c1983110b16e0540f9261263781892e358319050ce1bc2f8810b70ae2c89688f06e0b68c85b9263582b87f14c73)
x87_h44_3_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_10 : ClosedState 86 238 (0x4040040000000000000000, 0x80000000000000003fa02a2000000000000000) :=
(br 59
(k 6 13 0x650f237c3096e01906e12c3e9620b41c81c889114648de07e16e3184b016a52324258de4084783c8814842c4730fe2b80cc4b8b34442b8f90b30c6908188591ac75)
x87_h44_3_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_11 : ClosedState 86 238 (0x4040040000000000000000, 0x80000000000000003fa02a0000000000000000) :=
(br 61
(k 8 18 0x4a87d4141783e8bb1661bc4988e13444c268470de384450e108a18c13c1483788a1a47d04f0c64489517c24c3785b14c2541983e86312a2f81d895414238ca0d214440833a3e1bc6288486f2541bc2d91212a1a4778631943dc238a6081384930450de0bc7d4a413445c318be0623280c43188117c691131147f01786545c2284704502a19411a0a08e1e4848654a43f86b86f24c0bc1e86518c6b0c91da1e43283e8952128292e02da462f82383112e358ea04089a154308de11c0cc3587d0620e4650c91124a45b03925c77)
x87_h44_3_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_12 : ClosedState 86 238 (0x4040280000000000000000, 0x80000000000000003fa0070000000000000000) :=
(br 62
(k 6 12 0x1441ec818620a410c4911d0a624c2f8b203f1442d831082125270430a27d89184109216447105216258288bb0fe07e14c590d68880b42189216477)
(k 8 17 0x621cc338410ae3a81445b0721bc4b8911b418c238671240d4238491541245d0411921444c81709508e2481789912a132238de1ce3b4108e12443b4888911fc1444889508e2e8ca0b61543184d11d1261046503f22a08c378651442322882d1fa19c7092209708a32932092064108311221445d09709737c24c3f15c6b04c8911943a82a8920ca2885d14c1ac2d8358911323186f0da0b60fc7504a8ea13c31a2205a1143a8e612c2e82489511c1142e8499321de2384c84b0c619c2297e328328290a2298b212a1322a84c86712a11c258b20aa3782451d12a2e80a84705207e264148310b22d86f1aa2444b8da0721742089108a1444c84c8da132378ca2f80c45b09e15c1ec1c8eb0911322f8ca09116c328919321142b83289217c6d0368922a81c8550931322489a1921ec7487317442c2b86d03508a4c8c503a45c0fc2e8531322385516477))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_13 : ClosedState 86 238 (0x4040200000000000000000, 0x80000000000000003fa01f4ba0000000000000) :=
(br 63
(k 7 13 0x3384784888f0521341c8ce2e84a85a8820c414c491323a83a8eb0110421249518c0a40a833092096238991b411e2e86d0ae1221542486d18c4449917c0bc0a449847132368958be0f449c1e8c60520f42b89313211c670258551323a87189918c5b1640821244985918c0c6918491d465)
(k 8 18 0x15423c5d0c219c0fc12c670ba08e2d8218ae0a2254338610ae1148f03f0350ae0fc8f12a12c5308f0aa16c338470a6088ea0298f61843045b08a12a2885d23c16c3f08f19c14c0cc4d08f0a62884b15c11e1ec950a64b88284112212c471b41b6368750860da2b8d90960971b44983d9d60826184b2546302982212c23c4b8c615c1785f89306e0fc2e88f09307e264670ae368b21322541f8570ba23c25c630910ba26423c611ec5f03711e06e264264671ec0f61846711e12c7509504b1d44705302f12e23c268991ec510970da0da339260ce23c4f04d11e1263687515c1b41ed2307b11e4c8478b23184c8498511323d8be1860dc24c630f617c5d1050951ec2e8630370b215c2786112e3a8b60332644986324465))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_14 : ClosedState 86 238 (0x4040200000000000000000, 0x80000000000000003fa01f4aa0000000000000) :=
(br 56
(k 7 14 0x11106619c3085b0498ce16c2785f26408e5b85f1ec13c3d83f09917c2c84c88e25849c991111ec254471262522581b82305a17c258b22884c83f09e2dc4b84c8be2e819c4b8d71321384a8220bc7504707e186244670268b22889389e25c2544744b8b22f8c60f920a1ec9084f2640962384f12e0dc7502f8971ec2549314413c2389712a3185b89709e2e8ca03f0f613c17cb1264194238951d407c669111740aa4c87512c7f)
x87_h44_3_13)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_15 : ClosedState 86 238 (0x4040200000000000000000, 0x80000000000000003fa01f4a80000000000000) :=
(br 53
(k 8 15 0x6c81a86706106a1b43288a4983087112212e11d2b1f60c22544509708f12e328472641225a8eb0ca4984887112a11c5f18c24c3884d0da1140f45f063184264470fc1341a8b70351222a8888932543ec650be25c5d02a8710da2442446524c25c990930ca17c3508f12e17c6304a926264268630ca308938710ca35c208990be2384883f0ce11c4b85f17451023c2396e2fd2304a88f48c1885d4641741a8e106439c0e8aa3a848851095122938fb091264154208991d447c1b85519417c208931222643288e17457)
x87_h44_3_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_16 : ClosedState 86 238 (0x4040200000000000000000, 0x80000000000000003fa01f4880000000000000) :=
(br 57
(k 7 16 0x2443084f0ce0822a85f0ca0f64142282d07e45c9306b0aa13c298188ca3a80f44b8c22441489317423c188650be318444531ea24c2f85885d1b61046b09a288318d50ba20a24c13c4b8d6288e2051042498198931d41d4450960970c4498230931345d04b92a17c4782e8e224425c478ca318b212607e2446b0310a22445f0b214c1ec4992323e268ae12e1be35c4b92616e8882305f32c99)
x87_h44_3_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_17 : ClosedState 86 238 (0x4040200000000000000000, 0x80000000000000003fa01f4080000000000000) :=
(br 59
(k 8 15 0x11720a0b40b45902d1842e46685b8931540ca498b20cc750750911b42444d0ca20a2442f8c23d84b8124750f61840f07b0a41ec7588e17c3f02d8ea17c24c4887b1b424c650b22582585f0471543282488f164194478c224608e2a8ea0aa1944886116c5705521e17c248ba0d615c0dc6d1221848b85d09309615c590570f62f824c259220da2f8371949901b8551d41f8328751ec2f84983d0ca2585d1620ca3342f9323882282d07e07124c7984b093164369321262644a8ba0aa1742c89515c73)
x87_h44_3_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_18 : ClosedState 86 238 (0x4040200000000000000000, 0x80000000000000003fa01f0080000000000000) :=
(br 62
(k 8 18 0x270fe0bc218451761041fc4902f16414c328610d70ca3b86708e13c2f8b71ec22612c1947324e3b82d8650ee3f83b86e0b61843288e0fe2782983f0f61fc5f24c0960cc3284f08e04e3a83724c3f8e34941942d84702a0fc35c779070be37c3f9262b817c9303707e16c2785f1640fc478da1262b8a203a99640c49a4e4741269388e0cc1643089116c3642442ca0609e15c5b1262887185f11e328c608212416610c490623a89104f0be288958cb0ea104308c604924c208ae3582583f07202f1642086504b0e6308ea1723d83d8a203f0a24987b0ea2b92e06621249c238971d41d44b8f61f22585f8c707e19c2d85f18c25c9387308e0fc6c91114471)
x87_h44_3_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_19 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0377e80000000000000) :=
(br 53
(k 7 14 0xc44984700c4b117c2388f08a4446d0490da17c7092206224c708c90bf144494470f3126478658950a224c451941fc2551109112a1144b16442c74860897194108311220971240c9261143241e897164104228310ca16457174122368d11b61642e84792516e0cc6526409247cc711d02a1fc1785f11e24c630c51322c87483312618c1943d09325c2c88a12618c8c85925469)
(k 8 16 0xda278470349262b84886d06d0860ec4f08e06d24c5723c0ae11c950430ae11c8f1640da498fe05713211c264278571a44786724c650658470ce3288f12c126768328950b23388882b097126244651a45309902992a11e2c82c88e3484982c91d0662546909319c4c84c91e3282c88f13211c1642388f4946d16c16c0ec2792606716c1a4932540b63391e0d22184b06511e298889210a612c590150a225c2585b08e368ba1320d42280f44b8b219c3492a0d2478254671740a22289711e24c0ba658fe3288885d1aa122478da3184c86704997e2442386592e2640861c81d12a2d8da12a23c338aa1222889188f12a12c2645317446412c4c8c31b43f81747f0962984c8451861345b1940f40a83312e12a2446512313212c1c8911b4478c605216c24c5308e47414c2d91e08e18c488171943ac4892a24210c5d1a45f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_20 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0375e80000000000000) :=
(br 61
(k 7 14 0x410ba4780eced08a0510d21d9111741b42d89923c6508f12a1a8478990953342085e0ca11423c5d1340da155031321323188e09707e23c5108212a36c691222646b0588511944c8068d21542e88f14c0760c42b85119430c551321da2546912309e18c4a88f1745f)
x87_h44_3_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_21 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0371e80000000000000) :=
(br 62
(k 7 15 0x2b84f19413c2b8d20b411e2785708e2c92609e1644304317632c2386591320a23c5d8291943389609e12e3485908619c530c908e0d216423c290ca11d2502c8ca1a4278922d84ac4c8da01e0a4450860da4ac2889e0b91ca4985b08612c5917c0c41d84509e1b439433a4a1a42f8f60da0c46d82f8f6114638d60ed1b234829a461261c8478218673b4258b22643b48e89945463)
x87_h44_3_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_22 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0371a80000000000000) :=
(br 58
(k 8 17 0x2e8570d21d84b12616c044118411265f82f11509e3e82582592a48c0a44b85b24c2e8b224e44405a2284316c3d84b12a0b20e45d17c0dc0e85512316c2587b11c13c1042487b0d24a83d8be09e4985914c19c1241fcc30ce1ec531760720c414c5916c9084b84f0b611c4b04a91d494339263281c85524643413c2a88e0ca3d88587b17411c2a8961e236c8487b14c8f01a8472463692103a0c40ec930209a231c450d2246174590c908e16c4b8932546b)
x87_h44_3_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_23 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0371280000000000000) :=
(br 59
(k 7 19 0xea07a3285d0d21641a42c922056254551110921641a4912422785f8590dc9303a85f0ba194279264442c8963a42c4648908951a47b0910da1a41221a49317c2c8860690b20d2489263a47887b14c0e4488590922d80f4651220fa2a89582306e14c590391740f61e89109210c498d23182489103f122124218d203e0f42d8531262c8d6048a0646c879263c4758368f61a41ec630a616c7484987b1ac99)
x87_h44_3_22)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_24 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0370280000000000000) :=
(br 60
(k 7 15 0x7b09903a2d82d84d15c10c2d89e12c2462d8368ae12c2786319412c2185b09e18c0e8be05f1ec31a2e0fd40c2186311c3943181d00d1ec658a601882209c5b0a62422784305b12c0bc218572421fc631f416c318bb2423b88c8530531861445b06508e14c1f4488be1dc631640965d8630a61ec97)
x87_h44_3_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_25 : ClosedState 86 238 (0x4040080000000000000000, 0x80000000000000003fa0270280000000000000) :=
(br 68
(k 8 19 0x24430c2a8869083687712a1541642e85f4444b0fb0d21f449c288488e12543c9960a2054489270f26183b93223c6308f07918625c3e8774446d89914c3243f8670f208a23c238990a22543b8c609e18c3b89517c09e18c298f20c62545108e4245d1ec12a1fc3b8920550a26386d12a2643b8be2d817c7b12a36c5701f91d0ee384298d24141ec470ba056474828a206e6482e8690a24149505d0a22541e8ce0be2d81b8531641242f8ae0b24843d93213236c6585925c6b)
x87_h44_3_24)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_26 : ClosedState 86 238 (0x4040100000000000000000, 0x80000000000000003fa0ae2000000000000000) :=
(br 57
(k 7 14 0xff0470b60cc1384b1647489687f13c0b68f9090770b41ac4a88603e11c2d8b22441646492e3481dc1883f09a16c811290ee34812d2506a0fc298fe25c570590b30b2278911441e40f230c279669489380102a16c7f12e3186d87d09a2bc4b92d0fe16c488de0450c64b85ba223c415c218ee1e23f8335294840cc0a81f0a211c2f8d616c99)
(k 8 17 0x660963486e843192166408991dc30c8c89911112c7f0618432520cc7f0c916e2647717425c1fc9907711c2e8790a22984b42084b1fc4c86907d19233c9716c30c2d8810970ee10c9909914c288218970a62e8be04b46c298990c91324b8248530f22447715c4847c8470794a40f107c1997e13c2e89111d2542d8488f23f82f8510f24b8c607e12c324770e705ba4a12c298ee1c24b83f1b6348708c912e1e4630a212e0fc3b8db0c62e80e25b92e2b81384b07e2442d81f0c61e4c30dd0be2d45b85119236c164278fe22625c748ee4c8d612214c2d8c903f0a22444a8be1ac2ec5988989616c204648d63b83585309616c244631fc324678510b915e17c610e2354970530be25c3b87f09718c12e1184b0fa0fe3481507e1dc1a43e85f16c6b2646f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_27 : ClosedState 86 238 (0x4040100000000000000000, 0x80000000000000003fa02e2000000000000000) :=
(br 71
(k 7 16 0x1c84b0ce0ce278590b617c3b80a81f07e16c6b04d0b61dc610168591cc488728770fe258530b61e630c4883f1ac690b308614c2d8348d6184619111222e80e4358690be48901042264308de0911bc5b80b8411a41a4488d613c244379211640ce2c84f17451037a521ac2d89915c12c8882b07616c2e84886f132358610a22fc63)
x87_h44_3_26)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_28 : ClosedState 86 238 (0x4040100000000000000000, 0x80000000000000003fa02e0000000000000000) :=
(br 61
(k 8 20 0x4789501f2d411e5a80a85f34c23c1f49c02b2bc1886909a2545f07e0bc4a41f92115e4b4408ce19206224434a4e0fc4f11e28823d2711c09e2045f06e11c47a120fa11e298950ce11c13c3384712a7c83f89517c5b06c84d4949684c9920b61f5291251323f81d84523c6f08f16a1922544ca4e01a264138de11c2545b1dc06f0b4510318951222881505a2f8470648564785786f25a1c85983f89e0fe318ba3c831c4c87086b2052d06205d23c4c9b20f21f8648e112a2644d0b60811f41783791e11c3185b1dc57)
x87_h44_3_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_29 : ClosedState 86 238 (0x4040010000000000000000, 0x80000000000000003fa03ea880000000000000) :=
(br 73
(k 8 18 0x4f02f24e11c570ea05e11c1f84f06e2645b04f12c45c0e8c623e34c1180fc4c8fa0d43907d216074910820da19c39a2e13c5f0610ce12c2e84f04317c07c308e116c0dc708c60d49504c82b1f40ba1984704f1442589517c07e2646106a17c1d84b0ba2b81c83d11d1440e8c612a1cc12c630c22645b0ce2c81445992a4a43186d13411c2fc788fa0372442184f17c338338ea25449c308cf16c5306982b07d184338920646e81b8670e64c80f8671228c89292d0ce2782383d4244243992a0ba0ce2883d1641323081f16c6b08885d4ac288d307310c23a0f4238e616c5905912c7100b8be19c2584f21a1cc33c338b61ba16c5305707a19c1987309616c590430ce0f42d8e20e617c4a8ff09516c6302e87117c8d8631ac69)
(k 6 13 0x5b08e19c1f8338d20f22b88481f9e610c15c3482f0ce2c8232bc1f245c710d604e11c2b86724e2dc5f0ea0463e85a85708e16c9505f10416e1f44a89934c748c31171862f8232cd2d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_30 : ClosedState 86 238 (0x4040010000000000000000, 0x80000000000000003fa03ea080000000000000) :=
(br 59
(k 8 20 0x9309e2441142784b2fc0a4c90358490e6498134910fa1cc630931c42586911c494768530d621e0944a8c612c198498e21e81ac3392689818c2690b4a4790248370fa12cb118e0964883547412c3983e91d18c38a5a0950532fc649260cc3c83f0961c41e48b8c62f8298710710d28a84989e34c5d11d22603896e928ed0f40bc0ac430a612c470d10a60dc7907f9220e68e85f0960663489084b0663e9262c81241e85324c398148530e61983906b89524c690f21252dc8d8390d6174298b220e1742987312c49c238e224a0e40e47d0f214c388c62b81344a8c600c258712162d812c35a4e3ac1e9130f20c61c41c8530f29285b90b16c4443589347499)
x87_h44_3_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_31 : ClosedState 86 238 (0x4040010000000000000000, 0x80000000000000003fa03e8080000000000000) :=
(br 61
(k 8 18 0x5883304145706e0fcd708a0520ec2583906607e12c690f90662884517c238fa04f05e1f42b85f49c17d0908e0be4845b1c4176638b70571e45311308e2262d8738e1056184b31dc15c0a8370f202a1e42389e0bc0f83f05a86607c64815091144238be3583585f0b611c598bb0ee0b61cd292420452dc5d8ce23e11c2d87715c951290a61dc1a49519234c10c2444f0ce2387087105f1f4238a22161342989516c930470630b6388570630ae13c2d8ee134298738470b61e45f0771ac99)
x87_h44_3_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_32 : ClosedState 86 238 (0x4040010000000000000000, 0x80000000000000003fa03e0080000000000000) :=
(br 63
(k 8 17 0x1e42781b8c619c4a47083187945c7710904603a4644a83707c1dc238721045901d0f306211c391291c24a87982b0f61b81e51d0b2254198c62f8338231224940541b84b1228e84a8770cc19c3b84b12a498590930591264a88210f1e45a8291261261984a8b62f8a61090b649c3ca5204717c0f8150691743ba2e0ee70846c3709630c2486704b12229a3a05e1743b9270a616a8e8c63586783b83987b0d69691908e474f70b224c1787d8961f224c671c41cc888698470f616c498e212245c3d91117c474648770f6359320d203e054238d61c49486710914c6d02e86306e3b879052212474148b21264c81984b1322383987604b0e618c950da2081f84712616c3384908213c2c8e223212c2d8730f22984c84703512a2c84f17c2541cc5f0e216c2987715c75)
x87_h44_3_31)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_33 : ClosedState 86 238 (0x4040010000000000000000, 0x80000000000000003fa03e0000000000000000) :=
(br 55
(k 7 13 0x5909a0d211c268f90fa254af07d12a26408a11c7d09925242c8b8be24a3582f8238963883985b0d64a95e9683e82f12a0951cc258610d62f84704b0be388f611d0a64a87102b0961ec4702488e358fe001a52598bb0961c40e43c8c91f22646302da5245c3e8951ec77)
x87_h44_3_32)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_34 : ClosedState 86 238 (0x4040000000080000000000, 0x80000000000000003fb03fa002800000000000) :=
(br 58
(k 6 13 0x7e1b20541f8a60cc1d84b0310ba3581983b0d63491e12a3ec5d84aa4211e1a4388d608e3e85b25c25473035a420d6478950e212a1c4308a616c77)
(k 8 21 0x248d90962443243284b1a40a83484b13412c5b01308a11c2c82a8131940ca4986f1091ea1942386f0ce928761ae3ec3308606524c4b0368590c2498a607612c2187084b076298671a40ca4982892d0463784b0d24b82282f0451241143492e2d8fa0b30da498298471bc0ba499222547109507685d12a2983486610c258348b60b22546f23c12c94812c6f14c971e41a4228950e21b41b40de1a52306211c971e42cc7d1ac07e0e41d86d12208e0ec690aa0561743d03b13c2492607d09e4983b0cc0aa499290de0f4122484b3126348960921643881a4689261381e86f1144302486924c95048a3e1f40de4987909c1642e88a25647c7d89a254530d316607a9489516c0931b44889217423c4a8d211e2c8488f2092114348fa358ee18a0fc8b91f0b2071494510771251342986b2444ac488432120822281787713c24c488de0ee14c288c10de0a4591f40ee3e8f22541c43e8530d206e3c89525c73))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_35 : ClosedState 86 238 (0x4040000000080000000000, 0x80000000000000003fb03f2002800000000000) :=
(br 63
(k 6 12 0x1d8450861d4b306707d07d4942485612a1b4328760ca388910964984983e8750ee194188411144944d16c1bc1265883b85d0de4888a134530950821f42543b92908e2c8499221621a4710b10de1d43884d14c73)
x87_h44_3_34)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_36 : ClosedState 86 238 (0x4040000000080000000000, 0x80000000000000003fb03f2000800000000000) :=
(br 49
(k 7 17 0x1789106a0ec4b86d08e1de0dc7511d05e0ec1cc9308e3e86a8ed0f225c3a8e21340fa3f87514c24c24d1d1c21265f8fb19425c398950ea0a63f8b21261f46b0938d21222a8591620fe0e4650e205616c1d8fa1221246b0711e43ec9507f0e23a8ee122194108310921643b86911b12216c7d0c21b40c42c8610ee1a41d8ea1ac8f)
x87_h44_3_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_37 : ClosedState 86 238 (0x4040000000080000000000, 0x80000000000000003fa03f2000800000000000) :=
(br 76
(k 7 20 0x12604724a1d8490560cc2181b49312c12e4986907e298fa12e38823c6f04d0e2258f206f4841b42c86f14c750489263f81788f0970ea1fc450971345b0238fa1c43c87f18c0fa11cd1122394244710d11e46b04707f1262c8710461861a4488d60fe0fc531cc244598430c60924985b06d1ac7584991b24a398ee0de1c43b87f09120a1dc4b92614c23cd30750ee35819d250661d43f8771cc5d)
x87_h44_3_36)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_38 : ClosedState 86 238 (0x4040000000080000000000, 0x80000000000000003fa03f0000800000000000) :=
(br 61
(k 8 17 0x3b43b20a0bc24c4719a05e0de25c3b03c8760e44b88e144710450ba1443c8cd16e4944b8a60e21b41c4970f22446b0598d505a6b82086b0a22285309311c7d0611b209708a1bc308551221343e96e0842b0933048f13203b1f43f8970d923c1f4470510622646b0990fa23c530f50fe0964c8971c47509386f0f2948238711261950505e16e24c3b0a60e21e4488d61b24787387325c95092872093354228ed09a4882446f07a16c328c21c44c8328310e23a89187125477)
x87_h44_3_37)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_39 : ClosedState 86 238 (0x4040000000080000000000, 0x80000000000000003fa03f0000000000000000) :=
(br 47
(k 8 21 0x3ac25c3b0498b3484948ee1e40fc330770fa2186b88d86f1f44b0770610a21244b8691f4530498471f43b84b1c41dc2a879097484298ea0c90fa4b8931ac1c4184388fa1763c83a92a0952ec758ee3982c4768ee072378510791a43886b0530e21bc732440ac1d82487114c14c750961a47f0770ea1e43f83f85312c1bc399220ea358ba0971f44a4710ea1dc45c530fe0ee1fc4b8931cc126598750fa359321d61cc368710f21643a8499320e624c348990b2144388fa0750ac4992e1260fc3882886a0c44b89908e1d8348471c21cc910d63182e8551221e40fe728b22424a84d04d1263282c8d20951bc0a85312e0a42386902b1946d0d908a0c41f8691d41643a8910d21b46303798624c34849a161b46b23c0c21e43996609c638949220c4174328611141f46301f0aa24c3988f06e4a8308551d41222a83d091184770388912cc0ad2b0710f21d43b00d14c24d131fc06e1cc3796631c318772647b)
x87_h44_3_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_40 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fb03f25c0080000000000) :=
(br 52
(k 7 15 0x918598822521f81b8b2358598cb00a0841e88d8971646307d8c60a42085910c17c2c91d0971dc478962020fc9185f0ca0cc2dc2f8b212c1943e8c62d8578c530c4743287709630c5892203d096958eb2361822c8218491dc1dc5a89744c1dc9124c1e44885f0910b28c82585b24c808ce22e24c4946698607624c3b86e11e0968d8aa12e0e8318268fb0350f0770cc73)
(k 8 16 0x494478138430d68e89484307e3389712525607a19c5b1290a623c7085b24406e2442b1cc1642084912e0cc6b2dc14c2284109124a104478331941041983f072194254671541042289a0aa19c4907707209c1f80e4b124423c338531940e4951642fc7881f8ca2d41cc9711e0e62d8ba4980f491082124054198410922e830c5887a2c81a8410ee1222a85916c072928fa07d164208391940fa889011f61222d83b0d63c8474bf04a9861e80dc358822444787703b17c6503d1923e8074b70922d86185d09117c794ac2446681052511e3285d0590420e42492a1222d84a8410923392607a46c7d92e3183985509a095154268c60d614c1ac2f8932445d05d1041043b85f0aa1f44904a8b625c17c1487712e4981b8ba07d24c471640b2254631e44b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_41 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fb03f21c0080000000000) :=
(br 58
(k 7 16 0x11e0ba23c158cb23604e1262544b11c4ac8e85312a126278b62c82382903e2c43101b8ca0cc2d8b508407c1982b08e0a624c5b11b20e23c0a84713c490651d60ac318248860a418c3b0660c62583183314c410c706e0e41262381f0522c81d84b23c23c158be06e3280f8470ca0cc258ee06611c2585b13c690d10534744790b04b0a6208b11190c6104671e4216194930960ca24c6307d16c9702a92303a254298b20460cc498821a473)
x87_h44_3_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_42 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fb03f01c0080000000000) :=
(br 61
(k 7 13 0x9511e12246c338aa0723a84782685315414c75104254338f21de18c228971a42d41e89108e0c4478588310823c8208671d444c1881c89125455031a464a4228d22f85c9290410c60c52304146c4244b8411e423c578931a4650690623c44a8911620a623c4104119c6b)
x87_h44_3_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_43 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fb03f0180080000000000) :=
(br 54
(k 7 15 0x254531960660a4188e60d64643a8c302b14c054198e62e83281503e0cc249260494745a83303f1042c87987d0d63c84712c0543ec358f2194630269260920540f82906611c278fa23c13c5f01f2222c8e91a40a4198650330f2208470d23d80c614c3d8f21cc0d05612497)
x87_h44_3_42)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_44 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fb03f0080080000000000) :=
(br 56
(k 7 13 0x16e25216630c278b60cc1d81dcb7186398244b318e1646b1a44244a4198ca06e1cc970911d60ec6909519e4a41f8b649831c1d89709e7b8910911e40ec3692a122358f605b24c7d81f8d219e238678b21ac7986783f12611c2c86b1744b0498ee31c1d8b303e89311c148b213c2dc5d0c30f609c148330b60bc950950f60889385f25c75)
x87_h44_3_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_45 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fb03f0000080000000000) :=
(br 55
(k 8 20 0x4744a43d84709613cd51c416613c7102b14c238ba0b11c4088210f23584500e84f1c42e8920a612a1c4488b60e2358470962a81e84906b0c66c8af07e4b42282992611c7d0091220fc318ca04916c1586b09611c06a358ba24c590ef1221220e84891b05612c591ca24c6903892641c358950451f49709307d12a338e90961263481d8931646d01342d8930d28d8350ba14c591f61ec1f44a92239809e248fa1e42983c8760f22386504b05316c498b207612c2d8b31c475)
x87_h44_3_44)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_46 : ClosedState 86 238 (0x4040008000000000000000, 0x80000000000000003fa03f0000080000000000) :=
(br 76
(k 8 21 0x3b82c4248ee1343a8711a21543384883b0e22c81d4ff24e2792622213c0ac4885924cc30278e21ca3e4338b21862f84d0ee23c124188911545b04f0b21343886e8972560ec9321234c530588491223c45f0aa11e16c5d09a0ea1e43b8a61623344b8b20ee32c7d18c1f21e44b8ee1140cc4892712e3180a85b12211c3b89e1f23442d84f1646b03b84712e24cb11d212e3584986b44c4648086319c3c4248930522c8da09e1b40d21586d23c1543486d1ac298968630e22f8f621a1d47482f8470b619623cf71d63c42b01d0e221a1ec971864640d1cc0e24984b0c61cc3d8318591ac6f)
x87_h44_3_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_47 : ClosedState 86 238 (0x4040002000000000000000, 0x80000000000000003fac3f9420080000000000) :=
(br 59
(k 7 14 0x26411c671f42681f90f24e05237899184122308488aa1341889917c0452444c8fa0e4268078991845b12108626449c678290fa49847093132268d20de23c5d0370721d20c41c91e0661741e84787d184931323283e8690ca2642e8c61232c40de929222260fc6906912218861132368378930ca126194990b61262642785b17c71)
(k 8 18 0x3383f1aa0bcd70de05b8733251312516c3788a0398d22644884d16c1a42a84d1bc0f4288c604a0bc6b8144b722e208da08a49c2d9170de308288912120541345b0690fa1983d03d0661f46f0ac1bc2d863127122368613048f03f1261ae0bc278fa264478a605b0ce18c7d12907a23c530511041442d8670de228258671222a8478da1741a44889a2383381786f06f1444508e0d21b42d8348563048f03f17248c19c19d251443492612b08a1448991e0bc3e9051844c8ca04f07618c198a20a21343982888e12c9109111e2e81543908a2442e8620931744108f1221f4318d20694a44a41787609c188488410aa2284f1840de104648470d2228c70620ec318ca11f2cc1384788a0ec2d42d88f13c319322f81f44f12625247c4c84992213c318be0ba0bc2389089117c1744f1bc2447686f2dc71))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_48 : ClosedState 86 238 (0x4040002000000000000000, 0x80000000000000003fa43f9420080000000000) :=
(br 75
(k 7 18 0x338478771841842d851132328228e704306e328d207624c228630ee2a83b86111e2e8479051c611e2d43b0520d43382305e0cc3b8da03e8a21846d0d20fa1543108a18c7304f1230fa228631261b4410928cd06e264650498ca23c5107d0ee36855123052144478ba2383b8e313401a05c1e8ca1f48888f14c1ca8282f1ee0da1dc4ca422421b45ba4e1cc71)
x87_h44_3_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_49 : ClosedState 86 238 (0x4040002000000000000000, 0x80000000000000003fa43f9400080000000000) :=
(br 53
(k 8 19 0x2289e11c3ac9311e10c6902f09e1bc4784983e308178470861721a48f08f154278a207d144238822440d2288310821624882443b04e0c42288f1841a43e89e11e2445517c0912d5270f509e1745108e3182881f08e2446d03f05e11c104288610de478931941263087d0f32461f4410c92422886d8771a49704b9723242e84b8820ca1b44b8a20be488ce0ee4b44b84f07d1221946f11e2bc39c2386f17c9904f1321bc1785d1220a224c908911322f82789925c71)
x87_h44_3_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_50 : ClosedState 86 238 (0x4040002000000000000000, 0x80000000000000003fa43f9000080000000000) :=
(br 58
(k 8 15 0x5e1662784987e04e13c1d89719c38c1986718c2163cc970690cc5a92707d0aa1a45123c0763382f12e07218c3991e0dc65125126264478a60a211e25c7d08f14c24c1c837194470238510ca0484787d1143b4990c60bc5f05a92e1f69383193211c2d44c85f24a2d81b8ca3b82d87705e1261f84988e0dc05c4f0861263448586325c7c8e212e0fa24c4f11e0931c41888f08e2a86d02308e2081f4430e213c25c478aa28825c4f0aa1b49905119c6b)
x87_h44_3_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_51 : ClosedState 86 238 (0x4040002000000000000000, 0x80000000000000003fa03f9000080000000000) :=
(br 74
(k 8 20 0x1190720b6499210a623c24c4785f0ce18c2d8aa10d494478478b60fc2445f02b13c338478c62881544792636c208498b619c6909307e16c338338a20be1dc6320a3282089304713c24c5b0ce3a836c8f0be19c730470910a22d819c1c96a30c2aa4e19484a521190e61a44891e11c414498911dc33864851122278f11b431c1dc5f0470461dcb71c40a623c510da19c9703383f14410c6901e8a20c44f0971c4488188691222f8d61223c423c4984f0b625c5109119c2cc4b8911c46f)
x87_h44_3_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_52 : ClosedState 86 238 (0x4040002000000000000000, 0x80000000000000003fa03f8000080000000000) :=
(br 60
(k 7 13 0xe217c3588a8530ce0962f86b26431c1386705e0dc1f87389e4a81cc308650da2547b84709516c348564781589522e0529187189a0c22640e8c51ac2981686b1323892e11e3e42449500d14c1744888e1322445f04c8762cc278951ac6f)
x87_h44_3_51)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_53 : ClosedState 86 238 (0x4040000800000000000000, 0x80000000000000003fb03fa500080000000000) :=
(br 46
(k 6 14 0x6612cb10490730b614c35a4642c1ac590660aa2591e02907a25c2d873154298392540f223cb118c4a4478951bc0de788788be09e2582f84b1948284b8651cc13c3286f25493)
(k 8 20 0x4aa4a0cc48c1487e1f62d42a8370a61d23e89616e3244b81984b0d61548f16425c3e82c8b60da0962c8588d21840fc7904797648a4216e1842c8971922446b12a3788d9250491b409e12425a1a35c478c505a05a918d20da091114138d21241e89590b134530369221a4248aa16a45c1c81984b12e2984502b3b44845886d06608e488971a4590b50aa06a1983389120a4a42a88a1a21c80483923c0aa2287d1621f8c20c21642489111b12225c691ac4948b8550960aa4789587211e4946919405a348550ca1640ec6103d0ca488349131ac6f0928d2344494610ca11e2a92a4982c82c8391f424c748338fa23c198d211f2dc378669263084884d0c2154478488b658848834926122478348b23583787490d06e348fb23e23c6512106b2441f8f20ca1fe24c2f8d20e42c4610f24a8258498ca2543c8610b6066358fb25c63))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_54 : ClosedState 86 238 (0x4040000800000000000000, 0x80000000000000003fa03fa500080000000000) :=
(br 76
(k 7 16 0x431c207a1d90b0560fa164c902b1949309110b12219c2e865072498499961be0dc1c86f0fc0dc378d22589187d0471943683689e17c2c8f30329ae25c4b0ba24612e2c8d23982444b1f60ec244732163ac530910c21e42c825a521cc25c5d0de2d819493062126228f90931cc630258632e44986f09312e1251309107e12c478930c6268198430ca1bd250931741bc5b0f51e23e4478931646b)
x87_h44_3_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_55 : ClosedState 86 238 (0x4040000800000000000000, 0x80000000000000003fa03fa400080000000000) :=
(br 56
(k 5 8 0x1bc2dc3c8ba12e12e4a8c601a0be948e11f24c825c25c591cc3786583b1322443984b19493)
x87_h44_3_54)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_56 : ClosedState 86 238 (0x4040000800000000000000, 0x80000000000000003fa03fa000080000000000) :=
(br 58
(k 7 18 0x2588f12e2652905f1ae4941f86912e0dc4941d0de154930d11f615459a4201f06611c7d06f24c4c85f14c24c2483791e09311c6702a0cc328498862644b8c60f94946889906325c5b04b8931242dc4992303b13c990931322c87f8370aa10c4b8d2358478348d30de928fb2540ba254971f224c71)
x87_h44_3_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_57 : ClosedState 86 238 (0x4040000200000000000000, 0x80000000000000003fb13fb900080000000000) :=
(br 62
(k 6 13 0xa20c42787b8b225c750430270ea2c92b0c2256169260cc06d24c13833052288198931d42c411867114411230fc23c1f84789e19c4b89612623c16c958b23784a447893164484218931442085890918463)
(k 8 16 0xdb2dc938611a60c311e2c8e10471fa3086183f11e2092a2560be23c3e4750751945902083f2545503a97e0822d8971b423c5b89708f1b40fc4792a309260108d61944a9260fc0b22545b19a37c3691e06b0da478950a61263292e348349171b61b42dc3486d1d412e328b20322d41e89e0c247c2f87505f12e0fc6503707e25c6d0750aa11c2f83488f1941946d13c9314424610c08c278b249929075126478ba03d20e45c8c92723c0ea348372541b41d41f8372546109313406212a3491e24c9708f0264841e84d14406e4982f04a9623fc3291e2c83a89505d164288be3181f893093144104288c60c6093194118821845d04b9262c81643191e4a423c950a6348ce07e24c2684a91e12b24c2984992e2c81642d86d126478d224618c2c81d48b91e174931446f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_58 : ClosedState 86 238 (0x4040000200000000000000, 0x80000000000000003fb13fa900080000000000) :=
(br 60
(k 5 10 0x1d45886921e16c2c43a83a99a1a41b92e1f43181649711e3783f4751921bc95)
x87_h44_3_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_59 : ClosedState 86 238 (0x4040000200000000000000, 0x80000000000000003fb03fa900080000000000) :=
(br 72
(k 6 9 0xd21740307e12c4342f8c60da254288618d21741a41443485b18d1f23c13c2f83507e41c2e8328ce4981a8470be01c0a82307e24c6f)
x87_h44_3_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_60 : ClosedState 86 238 (0x4040000200000000000000, 0x80000000000000003fb03fa800080000000000) :=
(br 56
(k 6 12 0x122174288af0d20fa9680bc2f8630665f83d0d316c08c510ce07618c4a86708e329261aa4743687d0d225497)
x87_h44_3_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_61 : ClosedState 86 238 (0x4040000200000000000000, 0x80000000000000003fa03fa800080000000000) :=
(br 76
(k 7 18 0x2dc3d19e08c3183323c0ac3dc318fa9682bc3191e4a47504502f08e244590760fa1a4488da11e3192621e0cc668750da2444f03286124c388479221f40d24787d1d4670710c616438c8f0fa4b85983b07d12e09c591221221f44f0330aa2446d09107d1222c8971d23187517c242498af1ea2441642584f0a6348de0763443945986883f1ac4f0c63c84884986f0ea5884984312e1b4690a611e1a4618f22e84b8f31862dc5b)
x87_h44_3_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_62 : ClosedState 86 238 (0x4040000080000000000000, 0x80000000000000003fa03faa00080000000000) :=
(br 60
(k 6 11 0xbe0b618c359220d214c990472543081f8c317607e0a84d0d212c47c348951ac1a44885d16c8f019cb12421c52310117497)
(k 8 21 0xa225c07236c108d90fc0a82303b04e1148f81f8da18c32811853174510118370be368651348f12b0750ce0ca4787206523c5111b174144958da49824614c9309625c7d0470ca06e19c930471b424c5d09a478b20168370aa49c8f12e498c20860a24984b1c211c0c24982f86d14c2591e34843c3692603b17e0ac930460cc218fa0590be1849306704e478ea12c2424987d18c0864984b07e15e11c2583f1f4086498ea299320b208a0fc1945113218431c690991262c91e13224c4b84b1f46b06712e194288498498be11c7084b1f4710cf0c20b524c44c971c212c7d06308a26448c6d0d20c6258590c24783588f09a2e8b60a21844982a85f0ac6084b0e11822d86b05f09712c1d8fb0b6126358ea4a88c8490b60643e86b0d904b0ca17c6302a242194690d60c61ac5b1324782f8530d60c641c7124c91))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_63 : ClosedState 86 238 (0x4040000000000000000000, 0x80000000000000003fa03fbaa0080000000000) :=
(br 58
(k 8 15 0xc208e1949689e22212c5906e15410c950d31b40fc11c5906e17c3e81c92a02f0be4c8ca13c5b11f05a1642f81142c88e0bc2f8ca13c530370e213c2989501f0e20044a81517c14c278ca3181445f12a16c388388ca3384983b0862542544505e0ca24c8e89519c1642884f06e1940e4279262545b0650654740dc3092a3192e0860ec6c84b05524c3483485904149c1f40a83308e12cb51a607e1a46511d0ca1a43e83b12a288328ba29834c328970ac25c3b0660762981c896278338410da194158db0330ca25c350ba03e1a4158971841d83281f0d225c4a8963184983f0560cc126228950d22585d893194174531861d61b46317c8f)
(k 8 21 0x4ca4a3148f8f517c3384c85d0d22d82c8238591321b83f05e13c4942483f0ca0bc11c4f16c099194308391ae4983f0650c22d8368990b11322c8328b62784b0b70b20fc498370c213c33c2386114c1143289312c6923c0bb0c210c9314c0712d4768651a412c1b9322d92e05e1142980a8690e2628648651660482c84309e1683f01716e0c43291106a14c1f871071164178a20cd0da4141985924c1b42c8331a48f03f0721448586508f07e3492e0710492dc1a83f0a646c930b512e4789605a10c4b88f08e12e23c4f03d12e23c5907112e259322f8258691010431a49719c12c1a86905b33c3682d8670da8684305e26438c2f82f1640962792d05e0dc1f83885125a2f88f121474298258aa07e1a4650691320d232a2e498c63e895))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_64 : ClosedState 86 238 (0x4040000000000000000000, 0x80000000000000003fa03faaa0080000000000) :=
(br 60
(k 7 12 0x1183f14c198ea16614c5d1190ba0fc0ec5f0ce2882543689103317c33a42444690298ba2640cc510ea05d4842708606d086908530fc4f03912219c1b84f03914c238961b60d214c990d70a62e8b61da0330962f86726406612c5f04b19c5d0bb1a63ec0cc4c8be19c6905f04b19c7501b9622549083889518410c9918c97)
x87_h44_3_63)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_65 : ClosedState 86 238 (0x4040000000000000000000, 0x80000000000000003fa03faa80080000000000) :=
(br 53
(k 7 18 0x2706618c0a24c8750531a4790450be066132258ea08a348fa0238db0462891305122625c1f89e0da12c4502f0be4c8fa1743388f8d90ce4248a89709713c2dc4c8710ba3e4591d41322c42291d1f40540f8ea25c630150ea3284b8b308a1d616c388ea244728d22549306d9321323484b04a9860dc008254b90ba2982791918c4b81d0ff154188698b713225c691d48f)
x87_h44_3_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3_66 : ClosedState 86 238 (0x4040000000000000000000, 0x80000000000000003fa03faa00080000000000) :=
(br 55
x87_h44_3_62
x87_h44_3_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_3 : ClosedState 86 238 (0x4040000000000000000000, 0x80000000000000003fa0000000000000000000) :=
(br 65
(br 66
(k 7 18 0xb42f87d2c46485989608f04917cb10c90c2498c61fa09e254c915c0971943883b12a19c9305f11e11c448c615c5104b88e1922bc168e717c7b0190fa0ae2545f05f092648de0491ac3f86f06f1441ac5b11218430c3f8ce12c11c4b8c608e224570f62286f8c31a212e308350de15c750d11be22e378ee08e03908a6186518c12e648ae1861bc510511d48b06f07514473)
(br 68
(k 8 20 0x3a4270720b42283f0660666681983f17c3041c88b16611c6282f85347c6f0270ff0fc09c3903f4344a4330e70ee1cc6f2641240b4209024144c813c810de2f8791741bc1fc3b93211c2643f8d61744b0459f209e1cc2583f0be10c9905f0e6378a21b21dc4c824a5216c2641bd2922c17c25879174571220ba07e8f8618ff1bc4087f86f06e4c8408961fe49c1bc9917c2648a83708e2443386f1443c8c60e6444658d925c05117cc505f0ce1bc3908e05f44c5f8aa18a2446305f08a7e89081cc811ac86932086484770c90ba3c84b89907612c2d8ae4381383718e17c238570ed0aa1741483706322e3089919c3641f90113247c6f0ed1323b84c84d0a23346585f21c7b)
(br 69
(k 8 15 0x710c212c2b85f86712e12c6526418625c258c213225c710991946301f9b612c2b8328c630c0fc238971b66585f83f09e25c5b1d439c25c2a8710fa194738c608e1cc570ea2881f85f0990ea6184b0f515c0fe8f9ce1220721242886b0c2618750911c44c8c62e808c279ce1341f84887d16c0d4f511708218c3e8be4448102e87e054478488612c4648478463643a8399020e6184408d91344c8de1221940d4238971d439c1f9020ea25811c4b89617c4887317423c5103f1ce0923f84d1bc6d01f9e639c354488991bc2ec2a87515c77)
(br 63
(k 8 17 0x5305347c0fa254550391b44ac489171749305884d0ca0a62e9221221dc311190ba2482f8930fa2087918c19c3e8491171e6488c911423c0fa3252b20e3180c661a3214c5d12c1922a84909a1e43e84b0ba16c5712b04b85723c24c470fa2088385d07214c7912b1247505f19a0cc1cc2b8450c63a8848c50a645c358ba09148c4909a1a21142787d1549907313219413c244338ba3dc238731321583e89912c46c108991ac6f0970ee0620ec298771d44ac5709e21a3342b8ba08e258910f21de31c4993209613c6f0991ac71)
(br 76
(k 8 20 0x2289711e10c49194484314238fa13431c2288712e2885512112e1546517c0f4268ed0ae25c25c79027a3215c4b8ca14c17c4b8651b62a8c221612c1222485f0a63285517414c1842e89747c7282e85312e184329260be0d43083315c630738fa1e45a84d0aa05f1228b8d105f15465091126238588d105a10c4889324209e2a85b17408c328e70763085719c0cc2582b8c221c3943085d05611c670fa16c10c2389117c4742e85f05d19c630c71ec8111d0ce1744785501f85713c188450c6204490610ba244244e51021ec39c4087b11e278be0aa688d61aa174238930278a21743188108e24d0f0ae16c7104f10211e25c40a1e12e32c5f0b63987b90718e11c1ac5f0ae0623641192e1ba10c9303f09e17c2b8b63a81849304647c1e8f504e03d10e3d43887e9087a8e70223582783f14c1cc810651021844d1bc03e1cc9707a4348a8ed0814740927684d0521e41f90e23a4148a89314c77)
(br 56
(k 7 16 0x4712e0b41941c8ee22e41c4b8650ee4984990510d43c248390662b816893162162328c60772c46a89606d09e3d888926126238328c609e31c4b0e62886884f02f0ae22e2792908e1447b1261b4598498971ac45c268c62e83b8368410ba8491925206307e16d2705a1dc0b43b896249020931dc5883e8961841f46885724224c35a461442cc358ba3782384f0ca0fc41c2383f126378570cf1fe24c7703725c75)
(br 55
(k 7 15 0x168650ed154368498d917446c6c81905f096488488861c848c8f0471ec6783f0a619c11e2443519e2e84b0e62880ca498af09a1d81941fa463dc2385611e19c511130fa1143a8510650ea278d62362444b1240ea9682552919e1d43292622e08e39855134134258c619a1942a85f12a478c20732bc7a84387b11c0e6578960e611819c3da5a3084d1ce4080da1943b124194910652520f44a8c206618c488872042444388112c77)
(br 57
(k 6 15 0xda1ac2f81f84714c30c670ee0aa07487023c4b1ac2f865033096308698a64641042984b0ca1842b0b6154750438ea07e4087e8df14c17c3c8ce2881dc6188747c570c510e09e2a82b84b18a21c2a8a63bc5d)
x87_h44_3_5))))))))
(br 66
(br 69
(k 8 21 0x17c268358aa0e22c83585308e3084f0b619c2242245b09a14c19c4b8c20fa184228be3d813c238c214c3387b0e24083d81e9022fc1ec3307b114730710fa12a4a4448f62044b0891021123887312923a224670be16c25c40889164510448d60ec298470be144570891921f41440a83d1cc14c4b12e07a2f8c60be44c39851035a26448de07b0ce4a85c9110e6358958390a2204530208d61bc3387d12a204288be08a2c82f85308e2b83586f0e64990e1260870e431a3a0721243882a4142f81a9130e212c3983188716415c498c2288ca05108e3885c8490621bc4b8471ac24c158510ae2c8ea0390b24387b096072194670ea226384571dc0ca12414839112144358de07d30c2f8650e6318750c30ca1442585f15c8f)
(br 67
(k 8 21 0x15c08e0762b8ca0fe15c6909713c076348b20721642889719c9302392a23c3e88616239c4b10f03a0cc1445f0d11242c8708498ca348a604aa4a14c248d208e1541384d17c1242f8ca2d80bc9509a1942388f0df17c3c44b8a60693647d04a8d21641c8ce318208310a63f43f8631ca0a6888348b208a258349030920923188e3583244905223e13c4a8d212612a708630962881c85111c6f0930b618c3386f0c108612c6b04b08e24c5f09317e299020be0963582886f23c36c4088e0d616c2c8a63a84842597621a13c4084716c2983785308e204631963c86288f12a1342782a87f08130c5909514c254288ca102318e60cb484124408d610c298928b60921643c88118c154228950b23142b8e63b812a11423a0a6b8cb0a6062358750ee0a20c43c84117c0e42887915c7b)
x87_h44_3_11))
(br 69
(br 64
(k 8 21 0x4ac3d83e88e2442281f47d89149c5301f847224948671741ec2989a0a627812c4707e0e23383389e288174891261f45701f84f1f4298498991042b8471ce134448b62221741a84b06722412c448b62c845c85a4e1441c48b87d11c8888e8990a22e8258990f61f41f8572245f00fcb50ba2483e8d322424c0c88917c16c1e8330a22451911506a6489385b02a0f42889e0890cc1e82f8410e22245108907e24c488b62c86f8b72646b04b07e0fa2b81f8930fa3383e86b08e1442589e062126238be308494339264441ec5f03113c2b83f09322e268e622215c33829a2e0671f44482f4740b40fc338fa2240fc338ba15c5902097e3f80a22ca3a2f82e84709145c8e85f1ac630471c21ac4881ac4c9123842386117c398de06e18c2385709e0ba0d4398991ac0ba93849896388848470a22081485b0a22981752706a12c308731641fc278e74447503522245c15c318670da3e81f5270594442385d17c87)
(br 67
x87_h44_3_12
(br 55
(k 8 20 0x488488ba1840469384b1c40934a43188f254388a20c21c4628511f618c478ca0b109638829071194488510c209623c470710921444888f1745f12306117c124550710c2488488110c2064108ca2420742384512a0e2498611446b091a4e11e0e4308931542588e8931940c225c1b92a154228931447500c84b12430823c9506e1545112211c494478ca17e2445f1b40ee8985f10f0be4993204a9263d45f0511223288f09a3981444a9f23243082f8ba0b60fc4b88a0be184488731b417c1b92308a2446b0972648906388f12e254b509313213244d23096938498650a21322f82f11c0a21b44989917c0d4498992445d03389924c73064a26264891641b44a439091096248610ea12a1ac4784d1441d4478b20ee1242e8611222d8244930a21cc9902692e0543b8270ea23c650992245708907149c898350761222388e82f07611c590c31323583d8931947f)
(br 68
(k 7 14 0x2d8e90b212c1f91503f13c10c3f87208e3246987d0450e68986121216c7b09707f07e19c4786b30c164749320b63d84c8971cc07c2389717c6307307b4347c85b0be19c2c89502f89711e244631ac2dc3d8630d6388a212e23c8f8368710ee12c4b93218c23c7b0670d64842c8a20f62f8ba20a20a4c84c8c617457)
x87_h44_3_18))))
(br 67
(br 64
(k 8 27 0x731742585103b0ba2b85b03b18c3787d8d703b0de2282785b0862e90522406f1242b85b07a174399123fc3fc4503b1041242e86a0b612c1e8630ba1bd1b08914416c488da082254931ac4141483b0ff0de359320990f46481e8661121cc498a20a41245b0de2c84982484112a1a46b112238218c70a218c0f4288570ba18c3784b0b611c890490ba1bc4c8951ac4989a0460c41f84489a23a2d8848d217e8889314c04d12a3483924c2980dc298d2174248c61122c8c902784324c991dc1bc2184b07624c2d82f119126358770da1921cc4707714c750f207617411c2e8c612c1e4530de041244068230863a41144d0b21bc6b0932540725d8cb09e44824d212220f22785b1dc5f01584724c218cb03f08e8884c896086298298770694ac218590de13c5b02106a14c33839093164618189323186391303b1b41bc5f1963586386f36c7d)
(br 55
(k 8 19 0x7085f0ba03687d0ea1d89208f0ec590a20ee3549108f18219c6924c23c3b81f8863240762c89124c24c694842d41643e8772ec6d81252b0460241083924c630962160fc3490912611e6d84b14c16424c8f17e0b223c6d8a613410c4884884e1345f0ba1dc1226192a2d8618db19244823c2fa423441342c8890be2d84b0a61dc990588d20440c82105f2444485f847a26288318771f41a4288910b625c2e9260c61dc991ac0da0ea1449323c2449509113212e348ca09323c3ec368ca2544709a12a1a44888f14c14c4789922473)
(br 57
(k 8 22 0x12620869069126238ca12c0762546908223c5b01d8d22984a89a12a2a834923174288194690620ca2d8328a612a2a85d0a2278444498ca23c8f84a8ba1ac9109508e12a2985b09a154289120693bc3f86286b1121b8358890341481188908e1ac244068970ce175250ea228950971961445307512a11cfd16412a0dc690951943cc188aa174288329231264888918c484288b11220d20b29184d0d62252512a11e48c288691d46d08881588f18c690952241a4748930aa1750f1170aa14c591dc0ce2243289e0521124b8471644847707718c7908ba3e1b42986b0c6224494478931dc990590d61dc2984b87911214429a1e1d457)
x87_h44_3_25)))
(br 68
x87_h44_3_28
(br 64
x87_h44_3_33
(br 43
x87_h44_3_39
(br 63
x87_h44_3_46
(br 61
x87_h44_3_52
(br 59
x87_h44_3_56
(br 57
x87_h44_3_61
x87_h44_3_66)))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ ⟨he1, he2, he3⟩ h3 h16
  have hxq : x = 86 + 1 := by omega
  rcases hxq with rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal 86 238 (cells c) := by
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
  have hfr : Fact 238 (cells c) true 0 0x4040000000000000000000 := by
    rw [show (0x4040000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 78)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true he3))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000003fa0000000000000000000 := by
    rw [show (0x80000000000000003fa0000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 83)) (Nat.shiftLeft 1 77)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))) (single_fact (decide_eq_false (by rw [he1]; exact h01)))) (single_fact (decide_eq_false (by rw [he2]; exact h01)))
  exact x87_h44_3 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3.result

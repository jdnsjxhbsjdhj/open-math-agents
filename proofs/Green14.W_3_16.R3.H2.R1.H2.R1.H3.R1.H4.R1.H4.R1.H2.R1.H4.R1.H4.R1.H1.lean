import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1` (outer symmetry below x = 88).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1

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
private theorem x88_h44_1_0 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f9d260c00000000000000) :=
(br 47
(k 6 13 0x33c23c6a89a06d3146f0ae0d47286a8571ca1e82b8930de2e81a8ce0e224c448790931bc550bf1624e83989d0e21fc478890d51e465)
(k 8 17 0x491b42f44983d859454175052240ce4e8511cc224368c220a126358478891263683993a3281343387a09e1122b8671262884988f1947109190f0ce49824c3f0ce3d8498a218c7904987b124718d213a1e4328248f61070ba828570ce448448671c46f06303d0663d82a8530d611e319050ce2e83d84909e19c388d20e61ec4e82b89d43c248671bc7d03507a0da4986a88907a2885d05d15c0922e86d05a0f4198de1340891146f0ba1442b822445184498498f2328124198671bc0e4368ae3e8958890f61e40f624c5306e3287d0de4e8248d21647f03d0e50cc2b91506b1be1843e8551ee238228930fe288650de08f06a3683d08f1342e89d069154354651e48104784483f0de4089320a1266a82e0fa414448930fe138204fd0dc0924986911c414570348fe1c43e889126114670379261143c8339122a84983309615c348811945b))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_1 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f9d260800000000000000) :=
(br 58
(k 7 15 0x3f0d4268630931946708e2040a216c3509a194228ae02d0ca1cc4991220424c6d0ae3780d4590ae12619c8b8291bc268298ca1a2388fe0493cc339170711ec7d0650ae1bc678f31021f49d07f07e24c3383c8f61021fc3c8ca1261bc67912126388be0f60fe628590931023283d8e21f461)
x88_h44_1_0)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_2 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f9d260000000000000000) :=
(br 59
(k 5 10 0x3383a8651ec3243a98e0fa23c5e8c94544087b88117c1b43a9c21021bc790348960cc17c571021d47f)
x88_h44_1_1)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_3 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f99260000000000000000) :=
(br 74
(k 6 15 0x2f8630fa9583586d0e21cc3283987916c9301f8530ce3c8650fa13a5f8ea0a60a6144750f2084278670670ba14c7307513a15c710fa1dc3745f90f1fc4147b8ff1946f02d86f1c469)
x88_h44_1_2)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_4 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f91260000000000000000) :=
(br 75
(k 7 16 0xba18c3b86d028a56388790630ee1f4bd0770450a21542e93a0fc3c8228fa067274758350aa3283589d1c47b08f88a1622f8ae2261c44487d0ee1e42f8de22a1dc4a8228fa1e4478550591946907d0b91143c81944b05e2f9020cf18c8688b8950ba2244b0ae21a3788b8711ec75)
x88_h44_1_3)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_5 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f91240000000000000000) :=
(br 65
(k 8 19 0x2243689d09a1e42a87124c0e24984d1d448c8d8ff07e2241cc950890921dc9d0ce0ce1dc711bc13a628248da1e4388751ec0ea498bd0491bc4a8d21231124984e84912c2543a8d22d846c338de1343d8c20d21bc3d8bd0490f63a81a87b1843681a84d1c43cc8b8470b20fc9d18c0c21c47b0ea06a288bd09a0ea3492e09d0e23781c8c60a62588b8ea1a41dc7b12606612c498c223e2f49719418a1341fa2e424308650771bc810630ce2f46486f0611ec7d)
x88_h44_1_4)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_6 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f90240000000000000000) :=
(br 72
(k 7 15 0xee18c3e91117a1a40ba658671bc33c750690de2547104903f0ae25c7505d0aa0f4378be3d80fc7511e1c42c9aa05918c378690ca12c830750f61b4106728432420fc0d0920fa2e90207b11e068430ce3f8068490a619c034338fe1c4194378ba1b493)
x88_h44_1_5)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_7 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006f90200000000000000000) :=
(br 66
(k 6 14 0xfe728f615c3f46304f20a15c691020ee09873124374698bf10207a11c6b0d5096144349061e45f0408510da1cd171e60c624c3f8470ee2c82c87e1c420c4d10d09a4485f8ae3a8249051a61e495)
x88_h44_1_6)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_8 : ClosedState 87 238 (0x9020000000000000000000, 0x40000000000000006790200000000000000000) :=
(br 83
(k 8 19 0x328f61bc06f06a2485f1ec1248309d0be0cc7f1a408a248f91c617c1ec4e8fe3682887f09a1dc2d8329061a417c6f1c4124348378e219c0dc5d09d06e3d8308d63e8228ff24645c6785f20418c2e87d1061c49187f1170fa48c7b03f204750650e60ba144318753347e80f4138f608c9d1023c84ac5d0651bc0bc228711ec334751024480b81301713c16c470860ea1f82683d03f0b41d41704303c0b01f85d0a6168170ec4341f8570dc1b43c8810ea124231071aa09a7e866072144368750bc17c2a86d0ea1392606e0d41e4930460be378298b11263a92a04907e1751105f19c298d5095126389220920f21260985d17c2b82f84920424c5e8831d485)
x88_h44_1_7)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_9 : ClosedState 87 238 (0x9008000000000000000000, 0x40000000000000006fb3492080000000000000) :=
(br 56
(k 6 15 0x771741444796e0d616c2e82e9629282f91925604d0b21948b0160ec2d86d12a3987905b1dc630370fa0c2224452320d615c318be3a822c7d08b16415c2d89d23c2c4648751ac69)
(k 8 16 0x950c21b423c7908327417c478330a61840cc6b02f9623b87d06d12a398338c10660ec790770be1cc308650f2458ba16614c2d80b65ba4a3e8948511ac274368951cc154328b12560aa2e8371e45706d03909a1b44e9061742dc2e91613a0e61644a8ae184790951161e46b09d0b218419c791dc630228790da4780d47917c32812c650aa254770770aa27412c6512a0f24783b88f0a2398d62020841f88f0450f414c2d8ce3e80e43091e0c28f81f8fa06a12c6b20c23c3e88305e1342b83988b1ac4e8b23488a8d3035096278799061060864a85717c144698830f20e4650288ae1064e81a8491942e8b20950666d91709612a318c504b1946b0391e60cc618591f446443c828fb18a0b68c8ca38c2f44a8ae1cc22d0d22413a1a8210ce0421249505f17419c631dc75))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_10 : ClosedState 87 238 (0x9008000000000000000000, 0x40000000000000006fb3492000000000000000) :=
(br 55
(k 7 13 0x2084a92b0d22c84a8a61ae14c829120792544e86904d0f22743988b2245f05989d224318731c24042548b1943542087489d224298448ca1a46b0331191741d42e82146c2984a8d23b81142f91218417c348ee274274358f23883b82990d0ea1acc1082404388228951a47d)
x88_h44_1_9)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_11 : ClosedState 87 238 (0x9008000000000000000000, 0x400000000000000067b3492000000000000000) :=
(br 83
(k 6 13 0x4ac6309581518c2583307e0ce8c8d205f0f23492b15c04e15d1f2322e8144359820d61b4df07d1a62543585119c1ac710c506a1545d0d12243cc830490ce1741f8712747505d0691dc228790e20c2448798711f46f)
x88_h44_1_10)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_12 : ClosedState 87 238 (0x9008000000000000000000, 0x400000000000000067b3490000000000000000) :=
(br 61
(k 7 18 0x13a1546d83f0e614c4784e84110623c6902f0ae0e40e42893a0b412c418d223c650831f43084e87d06120c208530611941843687d1ac4508f0d6114710511962fc8c87318a3a81cc750731b43483d1170ea2887116448c2d8770e21f44788e8710fa228ba06b082164672363ac1b8f223e164358cd0ba1bc19c1e85506e184790611b41147d1130fa4647106d06e1ac2b8551d41e4228171a20e23e861274a7)
x88_h44_1_11)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_13 : ClosedState 87 238 (0x9008000000000000000000, 0x400000000000000067b3480000000000000000) :=
(br 64
(k 7 18 0xf523210444884889045274155230720dc0e44b07a4184582287b06613c831441620bc4186709e0d51919a14415c3e8ba2f81b84b08a1823f41a85d19a2f8ca0731148c86682f17c710830be09620c651a43843087503908a1843a8ca0da2745f1d60dc7907107b2fc5883306317c2084f05f0f62e8791dc1443c83c8d20ca2f91e07a13c4585f07d0cc2e82f97e1c23f4628ea1d60dc79079274a7)
x88_h44_1_12)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_14 : ClosedState 87 238 (0x9008000000000000000000, 0x400000000000000067b3080000000000000000) :=
(br 70
(k 8 19 0xf2308be0da2b82692316c17c630550be18c6705f0ae134738ea0f213c698670864a81d45f08b09e4a8811a415c3a85311618c3c8670d22c81642d87515c16c5d1010ea2f84f11119c7d0bf0450be15c7d09e0a23a83392a27405c1a84b09214c2b83b0c63688689d1a46501c8be1f44489522a1947303392a1042c85986313a328890fa3784644a98642c204458661bc304631dc23a328228771f41a8411ba1722c8f616616c8086d8e60a214c4b0450f2404288f60c219c348770e62046323c4442d812c6d0c614c4508e1f43088b0a209617447867204464258610fa0fa378551eca7)
x88_h44_1_13)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_15 : ClosedState 87 238 (0x9008000000000000000000, 0x400000000000000067b3000000000000000000) :=
(br 67
(k 7 16 0x3c8590ea9483d85308a1843c8fa05113a3086d06a24e0f41aa463ec0b23a85509a2741d86d1cc1e4268610da2743e88e0f21d44b20c1648a82c91540c2688188a08a45c4e8b620e0d44185d0a63492a09613a2e81a8d208a3686686f0e612c9509d0fa2546104512a174631ac14c4ac8591b13a4187d8e608a2d8838530ba1bc608951ac12c4d2242241bc3e88a1e47111d24640c3a8228fa08a3ec890451c481)
x88_h44_1_14)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_16 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fbad70000000000000000) :=
(br 44
(k 6 17 0x768fe8d90d0e615c334511d41e82488e8e60aa3088a07b324768390ea1141e4571f4494438388922681fd1b0761245d02e8cb0a2928ca0e20fe8d8d20ba14c1e51102fa561cc7110e494950194e512491)
(k 8 19 0x8a0b42f8350aa0be1ec2a84384b21e18c288124f71bc2388a388228610ee17c0922d84f0aa0f23090e04948c21c4706616c5705b236318fa11b0be1cc6f10e1243e8570c62683e87710e46c2a817ce50fe1144917408a3e83502888a3882e44905746c6b07d8922e42b8ee3a81c87704923604e0cc3d86a1cc750711c60e46306309e258510490a21c46f0ae0fe46c248ba0c61e42b86f17c0e41cc7505312c2885718423e3d83305a0e4114888ea18c0c43a9250822e8fa3282491b0820d40f68d83d8451247d0d604f4944d1aa41c1241145b0a2236378be0923248d83f8f617c0f62491b1bc650e509208716c0ca36298208378be0d41bc4d0410f60f4258ca2e80c4398510de1743e88a20a2f8e23481ba414438331922cc2886f2020aa2581344f0d617c378ca728924881bc6a86519a8d83988707f0ee6083f0fa3883503288a1e5250790d2124cb07914c1e424a2208a17c1bcdd17495))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_17 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fb8d70000000000000000) :=
(br 73
(k 5 10 0x1e42c84a4c10aa124710531343d4174691222f8388590ba184488691ac328388668350e28d85309217495)
x88_h44_1_16)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_18 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fb8c70000000000000000) :=
(br 68
(k 7 14 0xa23742d87905a0d43144505f18a328f60922b82d89508a17c3c841c7b16e254651741142881503a08a49c0e89208a1ec2d04507b17c6509a0ca2545d1bc1945e8570ba3343b82489e1541250d05b1f41b8ea0cd4948285d0f60f214c2f85b43493)
x88_h44_1_17)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_19 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fb8c30000000000000000) :=
(br 66
(k 8 22 0x38c0a4ff06a11c17c5106b0d21ec3b01c84d3dc358ca15c1d4590470de3942e91d18c15c2f82b9ba0be1483307511c14c2f8a20d61dc2e42686b0ee7b8de22e0e42686b1941b8923043988986508e1bc3a8261e41cc1f45d8ba1a43788e8be0571ec348b20d217c2b8d60de3183e8e20de1a47503d0f21342b86b1951b03ba3a0fc2684f0922f43587111d1f43042887307611c268de4382e8570fa1d43d81090b09a248378470ae1f43a87b04f0ae1bc268927b8c107504c0ba1dc790de15c2386546c890dd0521443486e8290a21a4e508e124328130f20de8d92605108e2487d1ba21a48c3285d0fa126249ee304194130f20c621c4986f46c9505f0ca1bc4984988e0bc2b83b8d60de438258ba0ae3a88903d8be1c43e82f87d15c328328710fa318379260be2c85d05f1ac1bc8706b0e21f4438d20de3a87a84927)
x88_h44_1_18)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_20 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fb8c20000000000000000) :=
(br 64
(k 6 11 0xc506a1743243790a08a1747f0930ba388410510511bc7385b04d05a0fc1a85d1e45f04399206e2d8fa0964840643f8f700e0f51b037214488ca07f1268c84b0e61bc1943785117c89)
x88_h44_1_19)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_21 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fb8c00000000000000000) :=
(br 65
(k 7 14 0x8512a06e0643987d0aa2141e51907f0922144b1d408e384851121c43a41c4d507e2283a8b725408e114851aa2545f1bc488124c30714642582543f0421c46f06f0be428d216e1d4114e524e0fc1a81952512c1246108e13c1148d8de2362f8c60de0fc2387d09e17c81)
x88_h44_1_20)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_22 : ClosedState 87 238 (0x9000200000000000000000, 0x40000000000000006fb8800000000000000000) :=
(br 70
(k 7 14 0x1ce10e1ec1841d4cd46c2a84383d85d114491f405315c1a8922c88884d17232c5f85fa460928e8204451f4650d50fa2f81a85d0f60ae1d41ea360b41fc2a8439c217c4905b0ba134650cd09e398ee0ca14c1246086f0ca928958650de8882484341c0cc2d86f1749503c83708e3b8498631940d42887b16415c4984986e04c5f21416e144490b70928d83186a0c62983185f3542565d8b109a1d42c86521483)
x88_h44_1_21)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_23 : ClosedState 87 238 (0x9010000000000000000000, 0x400000000000000067a8218200000000000000) :=
(br 83
(k 8 17 0x11a16c7084b0c20be3ec1991921416c9305b0391f44292113a0a63c8931bc13a2a83088d1a4104298f205a1244e8de1f63ac7d21c1942b81a86121c1942485f2143e8d60fb17c1982a8b60aa378690a619a214368d60923341985b1f40c48690e06f1242f88d21e4e8f61aa1943d8e30670f64e8e20fa0cc2d89d10a0da15c6f0570da3583685706a3d8329263a84391b18214c2344387b1a44e8d9206186358348eb10e43c951dc21c16c790d60b63887b0630e21ec7d07d10e1991e1260ca1d4388de1ac3b88711e0ee23c3686b1f43946a90a37491)
(k 8 19 0x690b20a610c1984a85d16c318fa25214c198f20ce38811c950670630ce4a84a8a61942741885d0ca2d8f20be12c1885d0310ba3c8911c41c47524c0be16d2923a0534a4bf02aa1e0b62f82a9221a48f04b1260961948f1641d44683aa4223c2145f1f422a23c0d1c47b08d0b21ea0a46881a85b0d22685908d12c2e86123c0c64042d8692342382d8ba3e82e8930c618424c218330763488d8e316c9507b09615c7121c2547e87b02e9ba3246991e1f62fc870930ca2541c48718417c499223583586113a21a2352107d2024383287124c1ac2cc871d632c9504913a928de09d12c0f2258714a4118871170fa1c4530762124784388f0e21bc7b07911e3588892908606e12c468d223c358b21ea1943a8b60674549104ea2214c0de3d8910b6948be05f1ec218530d6274928870f223c610710be0e22442d85f4a44e88f0f631821c5b0791ac2986325477))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_24 : ClosedState 87 238 (0x9010000000000000000000, 0x400000000000000067a8218000000000000000) :=
(br 57
(k 7 14 0x374688378ca1642da520d23348785b0664784788510e358878690b6498478339ce43c11c870d216c7108d0824a4478690ca0ca2d8ee05211a668330ca252378470b60b2344478631dc16c3693a3e81e44711e0cc878771260ee2d86510f0821a4870cb1bc9503689511c194fb0bd12a3c84a8650ba1985b0691261743c88712a3783290a0da2147d06f0f21944a8ea12a3243287d0b63b82d86d274a7)
x88_h44_1_23)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_25 : ClosedState 87 238 (0x9010000000000000000000, 0x400000000000000067a8208000000000000000) :=
(br 64
(k 6 14 0x791222f82086517e9481c4b31c64380d68c98612c328410c61c43d8ee06f1f4388e60d62448785f24c0b61f4c91a62fc8f08689a194378910e90c63e8bf0821c4a7)
x88_h44_1_24)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_26 : ClosedState 87 238 (0x9010000000000000000000, 0x400000000000000067a8200000000000000000) :=
(br 63
(k 7 17 0x6f12c298330860621743b88f18c11e374838f21fe2285f1aa11e1dc9d16c2fc1dc7d07d0ba0fc208b61bc1e46e88f1a46b04711a1441989089d16c3486f1cc0de4a86b0a61643987121c43c3886907116c3792606d11a4787106710e358f612623c188430ce4885f88f0ee39c810bf08614c1983c8de0fa4645b0630661bc3c8d60e23981a8410d23d88c90517e104951111d64e81a88d13a4383990a2043544088f244a7)
x88_h44_1_25)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_27 : ClosedState 87 238 (0x9001000000000000000000, 0x40000000000000006fba600000000000000000) :=
(br 64
(k 6 10 0x2cc7703f20c0ec2d8c923c1dc4b07511e1241f8d60ee0d44281984b23c650f50da0821945117c12c2f8651741aa1bc0d08619c7f)
(k 8 18 0x3d1ba0fc12c8907614c2886e85b1c42c80ca42a421921941d8334547702d8530da2e84b05d04b16e32a560aa8f8228f60a60cc2d82e8f63491e0ae1a42982b84b4a44a41e8f60960ca1b4570a20523d8258951a48f17c17c2c82f85b0ca3248f1150be3b8c61ba04b11e9290f07e1242c81e84917c7b0dd0331544a83f09e09e254478be3182c86507e18c2586108e3490606720c0ea8a8f617c0be418690ba8e81ed150ae17c3191e3580cc1d86b19412c3588e232288349060c4218671fc3949085b22a1541d41a85512a1346f8ce0a216c5d04488a3686a90717a1f8418e70660f4238510b62788e84f21410a2990304d1a42a85f92a0f40c20d847112368898ba478688b91662fc238590b62244aa1a08619c7f21c17c1643286310d1ed251aa1760fa1ec7122612a319060a245420c6d20e12a868839124384343d889034218671fc6f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_28 : ClosedState 87 238 (0x9001000000000000000000, 0x40000000000000006fba200000000000000000) :=
(br 70
(k 6 14 0x6a0ec2c86a8a617c0c230c3d8fa464268631230861846f0b909a18c651ba418168830760ce3283d9020de1f43198e0c616c5f1dc1aa1dc0d08619c7f0591061dc87)
x88_h44_1_27)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_29 : ClosedState 87 238 (0x9001000000000000000000, 0x40000000000000006fb8200000000000000000) :=
(br 73
(k 6 14 0x6e84f10e418278dd164868598fb1ba20c20c690da1d4650871ac3740ec278474345b91203da461ac1d97215c2344908319419c8117c106248750be194358de0830be068430ce3f81ac4197a1b471)
x88_h44_1_28)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_30 : ClosedState 87 238 (0x9001000000000000000000, 0x400000000000000067b8200000000000000000) :=
(br 83
(k 7 19 0x1b43487124c3182721e23a0a62543e8650e218c6f0b608d2143287124c750551241c40446f09519c5f03aa2a17c1bc3192a1a47706f0c91f46b0750920921d45d0e2438318928350ba19c750df196174118510ce2f84920419c8e8810de43c2784689241814c2e9070e2068430ce3f8174690be2c48f)
x88_h44_1_29)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_31 : ClosedState 87 238 (0x9800000000000000000000, 0x400000000000000067bfe00000000000000000) :=
(br 78
(k 7 14 0x698470319921dc6786483d1ec378fa0f647c1c8450a21d48390617a08a1f47b22444c318e10961ec2085d0230ee3fc6b07b0c218c792040f6144318810dc6a8730389131250f23631c8a8eb1fc20c298708790d20160447502e3d82184f0e61fc2490a08a6a86f8e517487)
(k 8 19 0xe31d4154378732141a45d0a20ea2142a823859174fb0da1c40ba7e84f0de0de1cc751141b44285506e16c7e83f1e41243083d90a174174388852423c8451f40768e90d1fa0761c4248de4ac0fc378d60a2259020851a4288610ea1741443587d0c2174fb03787a0d48283711448c7903d09a2d81a8790d2408fe04b0e6588168330c210c258de0ce2d81842985d1bc3392b17c2141a8551dc34c228470ca05a1dc338a61cc1bc338b60cc750e51b240c2983d07e0b41a807861154228078451d41142d8fa2147b0144248ca0d47b0bd1bc1246d0650de3a90609a1d4278450aa0ea16c6d0530f616c1e4bd1ca2e87d21c2f46e8cd06a0f4268168da10a3e82687d08612c2d86f17446c3e90e3f87383e84b0ce3286f1a6028a4a5e9061061cc7520489))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_32 : ClosedState 87 238 (0x9800000000000000000000, 0x400000000000000067bfa00000000000000000) :=
(br 70
(k 7 17 0xb6249070ba3541b46c8612424541545b1ec07a3d85d843464134630a605a1544b0b6338378d203f1023d84f0b608a338691e41be3cc6703f1ec348ea08119c224878450be3d93a0eb1ca2a8d903509219c28863204348ee04b082378198631f43b86907d0fc1ec6509a2222745b1fc01a37c7909d1148702290b0a63ad211291121f42c8f612c2d9061a620c8487f04d0be1644510111c85)
x88_h44_1_31)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_33 : ClosedState 87 238 (0x9800000000000000000000, 0x400000000000000067bf200000000000000000) :=
(br 71
(k 7 20 0x1623184d0c21743285f0ce0ba3242388d1a41a42e8570f636820c3f8d23582e86509a0f6368e606613c348328b20da1e8c91f411a2290e1920451cc2a9060d22390f05f0f42d87a85b1947104191a1ec438c927407f1c41e8f60fc1a45707f1740fc3490e0cc0f60687f07e1a48d07f2747909091a47c1cc4b0374ac43c3285b1ec39c398468b634c8722415c2e8828692346983c86b21c850c910e1e481)
x88_h44_1_32)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_34 : ClosedState 87 238 (0x9800000000000000000000, 0x400000000000000067bb200000000000000000) :=
(br 74
(k 7 12 0x3b8d218c1a43587330c33443c16a363ac2f86b1bc17c668494ac30c3583385d0e21ac6f05f0ca3b8378e713a3f8ea06a08c2e8184bf1148c90f21c1bc2f85d8530b63384b2020960c41f84d0b62247f0ee4684040491a2c48f)
x88_h44_1_33)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_35 : ClosedState 87 238 (0x9800000000000000000000, 0x400000000000000067b9200000000000000000) :=
(br 73
(k 8 18 0x1344386f08f15421c5d11f08f99a354550831942e8e20be1c4418da09e16c198370ce3c83c82f0ca1244ac5f21421c3685d0831243c89599a17c1750f1ae448388530b618c338690d621c17c428331bc3c92a11e05e1ac2c8670d23c82385d1c43282284d2244286d10505e3dc3585917c1e43792a09e05c5b1cc4448688517a194348358bd0ce4347b0331741ec6d1d40d21e43a88936c1a44186742c2886109616c0aa2d91506119c7b2341cc2a86911a0e619c490be1d481)
x88_h44_1_34)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_36 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9718600000000000000) :=
(br 56
(k 6 13 0x17a10c248853dc0ca66a460310f6194cd23c46c2f88e0a20963c88510611c4789a1b40b211e3486b48c1bc472742463c86f17411e2f49d12a19421c478da17461)
(k 8 17 0x5f1aa13c3d90d03685520c9512521e3342745b09d08a2b83392a0b63dc2b8aa0aa2744a8c61b47902c8f216c2f8951740a617c7b0b209a20a418551e44a82547911e274298c612a2e84784a90e1743d8da3085c8238f217a17c3689d20c2743691e328478e5079066918fb07b0ca18c194319ee0f218c3289613a919060f2194471250be15c3d8491548508505b0a621c9504a885494590c10b619c2691e17c20e16c7919417c6783d0ca23c298f61230b611e258350f61e92704b1ba3444d0951848304a86a1843684b15c690d321e48c2a85b0dd08234c1a92308e4286d0ba0f216c278c205b0aa9291511e3ec368ca06e1e42782785d0be2692708715c23c7b1a410648c439a20bc8c8530ca08a1743484d41c951ac22e2f86d0c20d62743086d1741641ed2307b1ac184831a41244186d13a16620c691943ac154278d61841d85b254254878591e46f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_37 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9710600000000000000) :=
(br 63
(k 8 20 0x921b453095134258959251ea124378851642542286d1440963c8850da2b83685109a0de4284518c04912a4286d09a418e717c17c214630da4782682284b19a3c83d16c2145c85f1ec0b23c88512a2e84a86d0be12a4784a8ba308214f708e1741142f84110a1bd0723e1b46502686d20c314590330a211c8b84d0da478378ba256328d221e3243781a8ca0ca2146904d0ca2d8189060f21bc5d06f0ca11e1945b106308e20ae1a42d87b0fb4341b4e10650de20c310790ca11e348710b62382d86517420c3888f12c17c2e86d3ac9d)
x88_h44_1_36)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_38 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9710400000000000000) :=
(br 57
(k 6 16 0xaa08c2686710a0aa4e85b0d21b44947a86d1848f0898c90524784e88e13a1fc5b1c449c428510de2f81d8510d23ec388ca10f1e4288470791a42d8478ca358328790d635c95)
x88_h44_1_37)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_39 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9710000000000000000) :=
(br 58
(k 7 15 0x6884d0b24185f0c11a22d8db0d61a61bc9509510e174710918e209a4183c883254c308d84916414c950be0d4389ce05b48c4186b07f1c47b02d87948c4186b07b13a38838867254691071a2254598378ba27420d1f09514465)
x88_h44_1_38)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_40 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9310000000000000000) :=
(br 70
(k 7 15 0xe72161e642cb901a85f2cd230df03a1b60d42c92314c21434a120a61046123c0be948f30e710a36c8f2162680be23c2a9ea7382c8f548c0c623ce73741f8918de216268c320c33c2b829a460661341486120c478e9194022368bb0831941345b08319c20c6b8c20fe0da3086718c6d83184f0ce14c1645b05a3c8808d21bc184228c31cc36c8d85f0ce14c2d8831d495)
x88_h44_1_39)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_41 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9300000000000000000) :=
(br 64
(k 7 11 0x2883d8c911a11a3482f04143c8f04b05d13a2385c85d0e62d8e20820824782f88711e3485b20e3586f81998a23c3a47d8d611a5c8478c23283d92306219c334470c20ce23c8d0490da1944687513c13c3a86b0a22f83088d27483)
x88_h44_1_40)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_42 : ClosedState 87 238 (0x9002000000000000000000, 0x40000000000000006fb9200000000000000000) :=
(br 68
(k 8 21 0x49234268950b209a0a20f42288d1ec5f0791740ce2e85f1541642f88515c1ec2b8b604b19c8a8470ae17c0b44aa1a2322542a8f23280ae1e8334142f82085d12a8c819c590662a82f8b63682546709513c2b83c8ca17c3690518420a2482da1e21a2f83d8c23782485d0b618e3388503ca4a3d91b0670b62f8838de2428688c84b0be328ea12a1d41e4590aa15c2d85d0c20450ea418da20a16c6f21c0765e85108a1d42680dc790aa16c5d02290634c2d8da0a246c5f1c408e38443a560b67d8438760460ec511cc07a1e4370e610a2f44a85d0da1cc6704513c2388283f0b62b8870791940dc5f0610f213c2d8de3583585d0e70522f8730ca0521943d91a0ba1b43588d414144870730ca4250f00f0523b4308aa1821c44388e0ca2c42e8ed11a2d91e11920c15c2788f2342f8468660ea2385103d02e0cc2e86b1940ba6288f0ca1543a8b61cc81)
x88_h44_1_41)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_43 : ClosedState 87 238 (0x9000800000000000000000, 0x40000000000000006fbb750000000000000000) :=
(br 67
(k 7 17 0x1146d0a615c2544f0ce08a248368710960e2164248d6268368951441147d03307a11423851154144238ba04d0aa4185d12a14434c4518408e0cc5f88a12a13c2a8a23481842588a2d84183d08e16c228eb0a208a8e90927416c7481f8691ec11c5f85b1cc12d0109d0fa16c41a1e0cc79)
(k 8 18 0x5506517c3e84e8950fa164b10530d60be5ba562b80ae1fc790e69181cd1b0a63e83d04543c1f43c8be0e616c3e84182707a3c8510da2a83e86e8aa0b61f4730a20720cc2b8be3282f8510ca1cc9d06522a3b8f608a09d06a1147b0ae3c82b8710a23284ac778451ec2b8c22564349512c344258b30860963991107916c1fc3987d0f216c32a3e0ae0a22d8430a608e25a5610b0ae4e86d00d1c46b04e8920347b1744142e8c90550ce5881442ea4a44c950d92060fc4a86b1c4114611050be3686e8c90f61cc3585f27463092a423e44183083b0fc0fc15c6116c17a908830fe25819c3f85b4a47c8c602f0fe1343285312c7383f0c6184731250ae1b2318d11ac0a21e4328e608a1062a8c21741741e8790ca39c4b0ee3d83087d05b1743b8670da8488483da4218c388ff0711ac1ec6127417c258730ca1ba1e4b725469))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_44 : ClosedState 87 238 (0x9000800000000000000000, 0x40000000000000006fbb710000000000000000) :=
(br 66
(k 6 11 0x5502596e4ac5700d8e60ec2b8530571ac0cc238963488483308e09615c1d85305f1ac691741cc1d85503b0ba2f8228e712c2c4691230aa17c6b18c1143c8f9049066738d304542487)
x88_h44_1_43)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_45 : ClosedState 87 238 (0x9000800000000000000000, 0x40000000000000006fbb310000000000000000) :=
(br 70
(k 8 20 0x114530570861fc4842893a36814c7d0f612c4383e8e62e82740e42689d10e3986d1145b02485b0ae3e84313a0263982d84d1fc40439851254368be0f609d1cc1e86d1141cc6d86d17c20c7f07f0aa258c219242c4a83d9b61742585b18c1ec4a80fa6d8951142f8a60f62c88304f0cc2121b50118c1ec3988327411c4b0450be064268b609616c3d8530a22e8ca0e616c258830c612a12a718510924382c84b0fa17c6119c0ca12c3098234814d210392169580cc7d0f614c7f03fa524842d89a04e21c1f8692743d4398690a60b213c3992a01a2a8c23c86083ea423a48487b222254770df083242299110590da1950109d42485)
x88_h44_1_44)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_46 : ClosedState 87 238 (0x9000800000000000000000, 0x40000000000000006fbb210000000000000000) :=
(br 68
(k 8 18 0x860ec258531741dc2587919c0a22e86710e2a84386702914c1e42289607d234470490f6288e610e2d86e84b0b619c3987b10e2c81ec2d08611c2585b0e62f8289071ce36c1146d8f51ca21c8d18414c218888291cc21c5b1b417a2c43c87b4948392b0960b6288871ac0861ac2d8ba0ae2582d8a217e0cc2d8f63f83747b05b0f614c8d04512c1cc510511742682b84b0ba144298be3280f6068ba2f41ec4502b84b2c45e8450f62881843d05211c2890e3882c45d05714485)
x88_h44_1_45)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_47 : ClosedState 87 238 (0x9000800000000000000000, 0x40000000000000006fbb200000000000000000) :=
(br 64
(k 6 11 0x7d08522a11418cdb0d24682281143b86e3247d0630f6348ca11a2581dd2321e21a2144109609a234328c221e20c2d8aa3c8878651230823c8418a22f8198430db0763184b0bf0ee224918d616c16c198831e487)
x88_h44_1_46)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_48 : ClosedState 87 238 (0x9004000000000000000000, 0x40000000000000006fbba00000000000000000) :=
(br 70
(k 7 19 0xda15c278670a612c10c298d204f1b43e8278c214c2a8278ca1a40b20ec8719c13c4b20c36c3e82ea2a14c21c451cc21c3483988a2d81f4259064342c86717c10e2285f18c3049082185309620c8c87d4440dc4d03208a17c8d88921e2d8fe05306612c3185b1fc7911104d09618c2d8fe07e2dc3390621c1141d83f84219c2e85b106308de1760dc3c86305d0a646c398b605d4547085321c77)
(k 8 18 0x5d0961441442e84b16e958598168b610c7505d05b0521452b0670ba3a828a321ac6307092306a46413c3384713a3091318c2246183f1e60928c8270661723188885312c7520c0f219c7507918c2e85b03289d1d42fc631fc418e602f8ba0e52b05f0f21441cc7f0c320c630790630a23f8ae0834141b9190be106328ea3b81c433a521f41250a63685510a19d210761cc3b84b0b60723086b20c6905f02f90a618b703608e13c4b01b1d41d60ec830a612c8c88c8c63f81143c99606c25841867184730430c6274274831dc0b214c33844a3a4944e8fe1dc5b04490a1543089d04b0fa4647f09d1dc6b1bc2143b84b07a11c4e8174398531343b86909d0921dc852fc21e26833a060fc2281a8fa13c8e8448610961ac9d05318a11c1a8ee0ce3490623612c1842a8d63782484289a1bc7f0d50e61744e8670d31122291916c87))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_49 : ClosedState 87 238 (0x9000400000000000000000, 0x40000000000000006fbfae0000000000000000) :=
(br 63
(k 7 15 0x20a096729152244a49184b1643484108e1150ce4485913406a888318d21345f11f07e21e48d1d0160cc238b90eb13a3781bc39a220ec190821a4650198634346e85706a1940cd250350ea18c531dc4a4318390391cc2181a8450591d419c3785d18c104448e611c19c6514c7d07d08a24a2985912517c0e4298ca2245b)
(k 8 17 0x9291122416c8d9111f4114650cb17c32c798ba0450354541cc8c83f21a3a9120ea1142d89d0f20961d52917c4a4448b90be2c89488904b1641982991b0be0fc17c369028e8588bf1d465017c278672241782f8c206d2502f912044218394540fc1b83089e4547508117248c2f8530722b8fa3d80c69083b0a610c728aa0329fa44c2687d0a69286319c1023e81c8431023784d0ca1022b89e01b086134e10be2245b09185f494015290f508222455021a4a4841c8571946d0c71020a612c14c2b8c6948f222609a2d813c53186948e60c90a64442da4a07b2e52122609e16c7089a0b60a2948be09232c0c421a4a378ea2424444086f2521ec0a8908371944847527477))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_50 : ClosedState 87 238 (0x9000400000000000000000, 0x40000000000000006fbfa60000000000000000) :=
(br 67
(k 6 14 0x47408a12c8183f4948e85d0764482cc9183d164494894a44a41a85c9122381cc258530b63ec890492cc4d05b0530ce3183b053404324919290763d8fa0bb2e44485d1920922e47d16605305c2485d1bc2dc1a85d13477)
x88_h44_1_49)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_51 : ClosedState 87 238 (0x9000400000000000000000, 0x40000000000000006fbfa40000000000000000) :=
(br 65
(k 8 20 0x1210860a24390b08703090e8f82a9661bc19c709ae06613c1bc870764942588e4482f86f0a61ea1f8820da1443385537414c278550be1a82a8350a61ea308670ea2685c85d8b109e14c3086f1ec8583b0810cc1bc411f442c618d70612222a83d17214c590130391121d47b12510c12c929191843b84d19406c2f84b1a41ec9091107b0de21c611024e807e109021d41e9050ce21c278278871345b0b91ba0ea2d8330590fa6187083b24208a888de082258fe0421021f85306a0b21f4670f50c22746e8f62322e44e84b21c63)
x88_h44_1_50)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_52 : ClosedState 87 238 (0x9000400000000000000000, 0x40000000000000006fbfa00000000000000000) :=
(br 66
(k 7 14 0x4d0439251d22690b0821ec6e85c8471fc7708724613a124770ae19c1dc631211fc590728734a42fc7f17c4a42c8179210721342b89d1dc3f8378e63284acbb1621fc42c1a93a1346182787b066328751210964943d87516483)
x88_h44_1_51)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_53 : ClosedState 87 238 (0x9000100000000000000000, 0x40000000000000006fbfe88000000000000000) :=
(br 57
(k 6 11 0x28a522b8168430a2096418ea0e119a3c87091d194198768a23d848426a2a17c1ec790531141b4228c2378388290a224a269021061ec278b60b61b49d)
(k 8 19 0x430a62041242b88108614d2903b87137422a2e8278e21842c83f0ae19c5101705e1a6598bf07614c6505309e1541f8f23d81f8670328a2124298590c20d42285509e3d83681f8aa1643284f1d410c2783b847464259024183ec9187d21e3d8831192049d03a83c8451ed290f510212c8304f0ae328b608519c2c8770671023e8530430a60ca1e42c84b1ed2503a98e2e47383f1c620a09a288ca0f62284b08e86d09a3281b84d144239024183ec3e8f62042b93a2f81e8790ed0963383f0bd0fa0922743ca522b82889e0fa13a908be10a0f23385f09e0fc0741a8278ca3a8338328450e28a905144830dd0b61e40f41a8a20b63a8ee1a606e11c2785f13a0fc830ee12c811ac0ce2cc38a2a1141142e8f206d454258358f23b88783887b0a61ac27a2a4142584520c494484369061243084317c1e43e83087917c738b216c1c4408408451842885d2746f))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_54 : ClosedState 87 238 (0x9000100000000000000000, 0x40000000000000006fbfe80000000000000000) :=
(br 63
(k 7 17 0xb605a17c512c52b01983b4848c85b1191ac8882d0722424642185b07d1ad1f04516630c658228d6418228470d6288de06b1ae11c6f0ae2583c83309616c378ba24612c168410530662f82f8b617e3744e8e60b6878f617e3ec1945b1ce12c81)
x88_h44_1_53)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_55 : ClosedState 87 238 (0x9000100000000000000000, 0x40000000000000006fbfe00000000000000000) :=
(br 67
(k 7 18 0x248530f620e1441a86d49438c3a87d06d0fa5c96e2421c8239250f26d83b0b90a62683a8510d60f6928e211b17641819c830ec0a4730660e620c470d308e358512041ce11c3f05e1022789607943c1ed1f07e11c268511740da114830961746d83e8761022685516c1060ce398774842983b04512c2d82d8d63781e51f1ea39c11c289021742d84d1fc494289070e12042fc2885b1743782487b20c9d)
x88_h44_1_54)

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1_56 : ClosedState 87 238 (0x9000000000000000000000, 0x40000000000000006fbfe00000000000000000) :=
(br 68
x88_h44_1_55
(k 8 21 0x484888339212141c4810750c61bc248850712052907704b1c42c43b913242428668370370520cc2d8ea0b4228658810de2f8fa3d8338851cc0a6378750ae1a4198430962523d8428e60f20f41ac6f4641a4388753ac0fc3d8530ee1c45b0c90661ac2385107716c378711741442385b17c0ec2585b03d0f23587b062104288eb18c2cc214730430fa1dd250e70730d61ec310469482183b0f616c378e208a758ca0ff1ac1c45f0ee408fe04922a1dc40c0c8770660f45f1ec0fe3b83b8c211c631211211dc154358c21cc6f07d07b184258470ee1cc8120c0a618c3085b0f63e81f43307a0da238510b60a2378d60b20c42582d879344398ee0ee0929183509611c19c7320c87))

set_option maxHeartbeats 8000000 in
private theorem x88_h44_1 : ClosedState 87 238 (0x9000000000000000000000, 0x40000000000000006780000000000000000000) :=
(br 77
(br 76
(k 8 19 0x5f0c2194338878650be16c710710491943685b0ce3e8368650670b63e82d8e2538198711261ec690450da1c43e8d60a71ec3e8de0ce16c3792a0b623c878e30ce1aa2f84a87d0ca538f20f223c6d8dd22e1221a43686f40410c488674542681143b20223c611fc09524c4711e43c198510b61bc13c2f86711e3c8378fe02e1b4194378f60de3f87d0f2538e606a15424c690de1263cc328f206a1a47f1170c61bc7d07114e154108691ec7505f06d1c40e43694e1bc1a47b0d643433c3586d2547706b08f34c2d8650f21d43b86f17e0710ca8c8e929c8102b8a70fe1dc2687312424c7d8be1e63a90a0aa1342e8358710e61e4950d512a2b8198630e23a46e8951943a81c8ee0be1a42b8772148b)
(br 69
(k 7 19 0x2591f06636c05a1147104212e0ca2547102e0851b0551240ec248650f22545d0491cc488de04a9629587684a87125c6f14423a1944888a17c4b87912a31808a4b9122444a8ae10b23c3883888f1944a85d1a408a248ea0d507a1951b0d51121d4490ba2023883f20405c1f51f0d2092174389021d4a703197a026408318571d485)
x88_h44_1_8))
(br 75
(br 76
(k 8 19 0x2fc08a2748f0a63d82748f09d194790ea21c0e4438470a616c16c5d1f40963c82d8fa404458be0aa1940a42b8650c23c8328f622e3a89110e10e2e87d1ac42c8b83586d1221f4274c932c2f84d1dc1164782f8651dc3583686b1f47309d0ca0f62347d0e913a3b83e8771ac6f07513a4982d86b1260ee338fd06a3881a8730390a22f81c8b30a23281a8e20723b88f06524c810288531e414c478331ec1946b0dd0ca1ac478e60da134358931d42343c84d1bc23c3d8e21a23a4770d30771ac608fa11a48874891204a7)
(br 73
(k 8 16 0x2043a8be48c18c3a8590671e41d4690491021ec6d0750da309061061063486d06f1162f8a61070aa274790731b42c85d06d1ec2e4690ea3588b8398791ac1242285f20c651050ce36c1e82a9ae16e0a50f0b20871b43081e8d61e4268550ca4185b8ea44819c748652043d86f05911a144690670ba0dc7908b0f23582d86b0f6224308da0d61647308d1121947529c374868530d62245384485e17c2783286b112379221fa0bc1f8892461d43086b86127471)
(br 72
(k 8 21 0x1f4228510aa3d88904a8ce13c3d85f1d41241f42d8ce13c2985f0f62e82285f15c2242585f1bc1142f85d0de3882f8ee08f324258770ea1bc8c83b8750e22f8c60961d4598d605b11e1ac4196230c39c388de03a5b8ca22a1142f8510dd1946908f0a21943b85f2043b48e85d0448ce2542e8830c61a4530e21ec1f84f21a0d63790e07117419c6907118c378870f60ce288b20248671147d0b21b61745f05f1dc2dc6523410637c490be0e21ac2e83f1d4a7)
x88_h44_1_15)))
(br 69
(br 76
(k 7 18 0x1e41a5191ba21c3f81e87516c878258630823792a23221c6e82492a0aa2143b08715c6b0790472142fc6f0dd126358be17e1ac2b82b8be2c8198fb0551e43d8750fb1262446f0d63282142c9f615c2144a8f21942f82f8651ec770e21f61a48786f0379ca2784a99a3981ac3888a1e42f85f87b1a443c7323c122328350821c481)
(br 71
(k 6 12 0x228531620f217d2b03e9ba1cc648790ca3d84a92b09a194428a205f1241f48521e2e80fa6e8e720a12c4888a08e144418be0be428c60452dc738828e71922582f8c60be1e43b8f6172174a71223482f87909119481)
(br 83
(k 8 19 0x1442385b0c60aa3487909a0f23745d03f0d60d68d817c77082248fa2361241a45d07f1c46506521a1821ec5704909e398ea06505a0d42282a8fa3d82486517413c5711b0ca4147522418c348750630d22590603287904d1d0794340f23d84b0a215c1f46917c8504387e05e09d1d03c97a1347f07917c2e90d2040e717c228922464143481321448c20833096408832341e4348738ea1944288108513405c2d8ba0ea3648283f0ca1a44091a4980fa728924881c4429260fe3a8bf10e23495)
x88_h44_1_22)))
(br 76
x88_h44_1_26
(br 72
x88_h44_1_30
(br 83
x88_h44_1_35
(br 73
x88_h44_1_42
(br 71
x88_h44_1_47
(br 74
x88_h44_1_48
(br 70
x88_h44_1_52
x88_h44_1_56))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ he1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x9000000000000000000000 := by
    rw [show (0x9000000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 87) (Nat.shiftLeft 1 84)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true he1))
  have hfb : Fact 238 (cells c) false 0 0x40000000000000006780000000000000000000 := by
    rw [show (0x40000000000000006780000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 150) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 86)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 87 + 1 = 239 - (87 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))
  exact x88_h44_1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1.result

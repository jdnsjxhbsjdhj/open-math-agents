import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2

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
private theorem x87_h44_2_0 : ClosedState 86 238 (0x4030000000080000000000, 0x80000000000000003f802a0000c00000000000) :=
(br 63
(k 6 17 0x1983a8820924a8208950aa16c1983d0ec1c84d12708a0f51709e0da2548984109e3083881d1dc48c5a86108a338248d222619c2091e06613c91)
(k 8 22 0x6f2545883e8b50521441e8410661ac4a84a8710da3b8389170ee498368408a624c4a8de398268711620a48981b8730da35841244494144490660921c4489211bc4f0898e60521447107d0e61b44a8de1d41ac8f1542042683d1221f420438a3e0ee2546f07d2561dc488751ac12a5787e092278838e70aa478b60de10418c378710821ac910fb0f61f4358398de278358b60471cc3a8630d609e3784b1548d0408530de1c4358372443686189316c1b44785b0e21ec551941626b881077102279130661043fc7d86f11a4a8254730f623c4983f14c254551841ec0f4268278aa14c4a8de0e2234488531cc16c3288d1ac3683784b1f42443687d23c11a254af0de0de4785b1d4670278d906f1841bc552343e88f04924c1d43e88f16c1ac2686d09e4882a85b1a23882a85b19469))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_1 : ClosedState 86 238 (0x4030000000080000000000, 0x80000000000000003f802a0000800000000000) :=
(br 46
(k 6 15 0xea2ec1a87f0e62120d4610b31541386e823012488468b715e1fd150750aa0f42783a87f126308160e21cc3f88d0fa254858ff1263741fc390a62183f87110223c488da22a1b477)
x87_h44_2_0)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_2 : ClosedState 86 238 (0x4030000000080000000000, 0x80000000000000003f800a0000800000000000) :=
(br 69
(k 6 16 0xf43985b0ea1741d4478c21223187d8411223281f89514c2a82544d01a074168488ee174468d611e3383585512a368244d704d154148951bc16c2a8910de1344a8fe20e1ac3a86d0ba10481)
x87_h44_2_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_3 : ClosedState 86 238 (0x4030000000080000000000, 0x80000000000000003f80020000800000000000) :=
(br 67
(k 5 8 0xfa254490da07a0cc238fe1f645822c7f0da234478b612611c2345d0961c455)
x87_h44_2_2)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_4 : ClosedState 86 238 (0x4030000000080000000000, 0x80000000000000003f80020000000000000000) :=
(br 47
(k 6 11 0x2546107306e0f49107307a1044a886102254348da0821744a8921ce4742082085d2440d8691fc1cc3687111a12a3f875154174798950822448b07f1163c487)
x87_h44_2_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_5 : ClosedState 86 238 (0x4030008000000000000000, 0x80000000000000003f80024000080000000000) :=
(br 67
(k 6 15 0x458be14c3585b0951343385504f1162e82385b1a40f43485d0da0e4268de0421042a86949c4541283909a388388690b2096338f605d1028786908215479)
(k 8 20 0x8e24c5512a0c909e2c8648aa0aa3a8dd17c3947a8e70dd0ea17c0fc9509a2382044703e1b83318425413c59093154164268951d4084278c22d812c498ea09c11c5f17422e308550b217407c950450aa1342e83316c6b0458ea16412c951151743743d8c222e174478ff0f46712116a3a40cc6b0b63480a84b0550d217409c5900a13c2d4738d608a23c7b11c198290ff09519c3d1b40be2543d23a0a42d8331c422e0941a97a4743684d1aa0b42e81685d18416c3889e0b23444a85b116184751bc48c49c1983e0a41e8648aa1a424c5b02e85b0aa3a92b0c213c6f02906616c7103d0ba488e612a0741d4478da13c09619c378691b4358378a611630a5a22a19c3688f48422c368714ac79048a5a1d69182f86d03e0963ca4e06a134358b61a477))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_6 : ClosedState 86 238 (0x4030008000000000000000, 0x80000000000000003f80020000080000000000) :=
(br 62
(k 5 9 0x4707a0cc2d8790751bc45c37875444454138671c412c87)
x87_h44_2_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_7 : ClosedState 86 238 (0x4030000000000000000000, 0x80000000000000003f800bf500080000000000) :=
(br 55
(k 7 16 0x24c4782c82e91e24c0d42e88f244d70308a21161940f45d0b21848f08b0ca174308e61b42d8aa0731226b82cc1a87a09c552342c46789325417619c8d1221b4164368911cc2689505b24c5308d12a1b64881242d91a23c488c2122278d208b4847e89109511a2781848b11a2d8931ac1ac1e8359220d63084f12a16c3684888f1a477)
(k 8 18 0x4888b847174468670468550c25b9171944949692a12a235070411222f82d85f08608b0860d81108b086128ca05a144458330c63086b88b1742c8308650ba1649308b11a1d23291311312618c468c21262e8aa0cf1441685d07e298308478ca2442c83303f174498d60c21740be3085d0aa35c931164a8e602b08b3141441448b0ba30a3e42c6c86b83f33c0e62c8268c2174329260ca24c0d4610ba244244968cd1346b02e9ea2347085b19a4a8ee03711e839270ca0ca2f89521e1162543fc32895066498590632442884888f174730488d63342585d09124c0b6668db0ca4a8ee12a24431c4a916338da07f8c648c2c89506108e4981849307e244671cc1d224c51073122358308732540e86d1dc69))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_8 : ClosedState 86 238 (0x4030000000000000000000, 0x80000000000000003f800bf400080000000000) :=
(br 56
(k 7 19 0x7e2548b12205b2543689109109e2a85310c0884585b0942c48685e0e41223386309e16c154468de2680f4458ce11610c4a8c60661944f0b61bc2442c88b17c368c233c19416c8d1fe254678299223983183b0ca1cc9310724e1be4689112639c6b0310d605e10c3592224c6909110f24c5885b1161ae254610911a477)
x87_h44_2_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_9 : ClosedState 86 238 (0x4030000000000000000000, 0x80000000000000003f800be400080000000000) :=
(br 60
(k 8 18 0x530c616c1383f2340bc1f84f11e2a86505b0a613c3087711e2688b8bb1c60a61dc4789a1845d09488b40c5d83d0a623c5f02385b10c1782a8650ee16c4d073184950278be35c3983b8ca23c2999e1964942e85f08584309a289092542546f83a09a33c531a42ec8584887333c42c298630e623d2112a11e308de05f1847c83ba1a4ac178430430ee8589089a0de244cf1c41c436c3885f41c5b9170471941541688d2544947310b0be13c8f1ac12a3d46785b0d23b91d12712a2382a8690962445f06912a3783791e1746d)
x87_h44_2_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_10 : ClosedState 86 238 (0x4030000000000000000000, 0x80000000000000003f800be000080000000000) :=
(br 58
(k 8 19 0x468950e63fc10c718718371e410c8d0951c63646b007c63184368730aa4995e0a61942c85b9161e418c610da12c2c44684d0d608e2e8791548f03f0551ae0fc4a8e612a0fc5333c18c4585b12a11c22c3189507e2998e0793d42687311612a2d8930bc12a49429837184368254af1be2345b0cf1545f046976206858450d61b44589684b15e4a8148ff0ca4986c8af1261945b19c0f21f82f04705e3982a86d0f24784b08f0aa358368b524c04e4a83c88612c3688f126338908be15e2d8d211619c3089306d08b3341585b0931849502608b11a138611542546b08f06d11e3982b19a298de0960d62685d12a0de3683483292a24c610950be24c368ce19a43c7a86f16c7701bc8b2d4668950d70a6308930950c21ac498b615471)
x87_h44_2_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_11 : ClosedState 86 238 (0x4030000000000000000000, 0x80000000000000003f800bc000080000000000) :=
(br 61
(k 7 15 0xc70f206e19c2686b0861543c9c60e26689102a8861bc498498551c43684985e1350f04786d43c164e30de06d43c770e30761942c86b03a1dc468ce3086386d0ee18e3392a11e254164298e61843b8478771b43241c84b2261c4550af0d61b44a8ce3a80dc3b86b2bc18c4a8f20d22781b89509e2a8968358f23386a92303a144298e609a24c1b8cf0b214c07c6b2445f)
x87_h44_2_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_12 : ClosedState 86 238 (0x4020030000000000000000, 0x80000000000000003f90480100000000000000) :=
(br 55
(k 6 11 0x6a1dd1f1d21241944f04d18a39818d170ca2546105109a0942586119a124458ea09a11c738f50961dc9d0c119a0f42484f13a12c7d)
(k 8 20 0x6112613c4e87701c8be1a42992a0410722f87719411c3681e44ea2e2f82289d0d23b87f84f1743298a0c508e0bc1b84f1b41942285d18413c2b93a06e14c733a42544e84e98a3a40906505788b45cc50733a41b03906e17c7490d12a1682788b0c51cc1a4328791162d8491221f82984f12231408e2f8151b47485d09a2424a8134610a622c9d18c314748f10df122194610e61d224822c5f09e368630d409e3fc868951dc228244c521a1944e8be13a238a207b24413a3b86313c2185b04309e2741e83509a06a4a8531843489282683517c2782f8d2368299230d23986185319445a3e1231e41e42d85108a174298e621624c43039a460628f8c71b411c14d2b12431c5b8530ba06e14c3686347c6f8c21e633c2b87727441c758fd13a4584a877126168ea0ff19e1cc4e82f1ce2b8af25a11613a368450e604e10c3689d16c4707e13c7d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_13 : ClosedState 86 238 (0x4020030000000000000000, 0x80000000000000003f90480000000000000000) :=
(br 56
(k 5 13 0x2742b84f09a1b439a3e0b42dc278ba23e3b845045a3e1bc6509d03707e1dc5b09210c75)
x87_h44_2_12)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_14 : ClosedState 86 238 (0x4020020000000000000000, 0x80000000000000003f90497080000000000000) :=
(br 58
(k 8 15 0x4b86221e28a562540a625c288b61fc490aa0950ae1282289602c3f822822a5a22c651840fe0fc4ba4e2541843f8921546903107f184248128a21a40588a92712c6d03b87f47c2b89707f12e12e308254ac710bb19a34c3b87f0610da1243ba4e1c49308c8930a26682b91d0be25ce904a0970fc0b8250961fc410530d224d052141fc45445a4e0d24280d8da0cc184208692547304702b4ac188210531163a4238920e42542b8298ca3082b8971262886187f1260ee1fd1f1c49d)
(k 8 18 0x126919721341fc490e603909216c930ef09347c208c61cc5509523e1342488f83f0ae134248ee12a338124630ce16c2f90a1de1c648885154214731441624ac3f8ae07219c228570a24984b03905a32c07625c248ee4a85e84b244214488e324c228c6308244868511624ac5704509109a4ac248b6318214630a225815521192122338428c61222d9263282c45e885092092184c318c1042884887718424926368458328730da15c309d20c215c20a3e4941442486111c4989086d18c2f446484a3e488ba24e1de25d0d0631b60cd1f0ba04225c9682a8610732451f0610e68689310d1449504924a11418c5f214690428c624c2a8214930cf0da318b147c4ac2683f12e1dc0e4853ec1fc2b89325605e25c3f9f62e81143b92b1e621431a3e34815c3387712e13d2b144710c50670ee1b4268910e21941249306730c630184b14ac498ae0b11c615d171441dc4aa0a1621d28b9051749d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_15 : ClosedState 86 238 (0x4020020000000000000000, 0x80000000000000003f90495080000000000000) :=
(br 61
(k 7 15 0x1141448503185f254429130912742144115439c208e918a3ec5d0511220624e82689e1c6318451d23082284d13a3682e84509721a1b495113214748d21171841f8ea1f624c9587524e2747104ba562542a8670da21417c3a84327465)
x87_h44_2_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_16 : ClosedState 86 238 (0x4020020000000000000000, 0x80000000000000003f90495000000000000000) :=
(br 55
(k 7 15 0x2160fc7d81d8731b445c630821242ec1b8a21743282446d08a1941042686547c748278a208a3092a07219e24c610921449d0d20ee13a11630a3e3889582912a0e42884907115430830833246144730950c21cc3f88b27475)
x87_h44_2_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_17 : ClosedState 86 238 (0x4020020000000000000000, 0x80000000000000003f90494000000000000000) :=
(br 60
(k 6 12 0x328970fe8b8cf04e8c66290d03186d21a0f51712a4146902f8470da2744ba1a3ec2e8f605e25c2544720a1161f82586320e1ec410cf0f62681883b0460d4458ca1c61943983b06918d170f12140fe25d0d27475)
x87_h44_2_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_18 : ClosedState 86 238 (0x4020020000000000000000, 0x80000000000000003f90490000000000000000) :=
(br 62
(k 8 18 0xe42283f8e21243083083f1942c449867897184248498e22b8968208790c22383f0af13c46c3886115c3382d85510a1c49318c3046784f06131c2142a8910ca1c43089315c4b8a204910a1fc5725a0fc3389392e05c31c4291b12e1e44708a3480912f45705a3e43686547c0b84888e1147b0f909241c8a82483b1aa2383f89e18e2dc248ae1f23d8608ce1c61222b87f0d24b88a85b042126278631945d10702f1263184988a09e25c5104715c9d04583315c1e45d1cc03a4ac6108b0861cc7f87b04e938389271542486393a18c7505d9c635441c38a361240cc730932746f)
x87_h44_2_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_19 : ClosedState 86 238 (0x4020080000000000000000, 0x80000000000000003f94472100080000000000) :=
(br 60
(k 7 14 0x2187f05542c9488b0470be25c2a8da20610c630470fa1f60fc188960d40c45d196938878cf0d902a3681fd1111e2ea460624541046d06d08c278188188fa08c590cf18c1f93a07f22c11e9183509632c6d09e08f48c2a8b22744d013a4e0da0442ea4604e4e8458430b21fc4e89a0860e44e8c62d89582f87f0ce3bd2722e07e4e8d220610c0fa3686510b0da47a4e0ba1941284d48c2e42a8b21721b43487d27477)
(k 8 17 0xc4670250b2458248411fc3242592e0458a21246704709a4b8530be1fc0e4248b693848c2891605122c0e98e0d6188918f31262282d85f1dc24c208971649d03647c8b622c4b86b14446c288920cb0961dc3793a47c4b8671647d08b0b203d1641c8498921447d08f8410624581c84918c30447a2a2c40e4770751161143b8b24e8ca13a16c298670d61bc23827449896164868ea11e2c42882f8b12746508b0379163a89d1dc550b924621644c345271f40a29185ca1644c208918970822c93a2e819d230aa0671441444b8820961fc4b8921652b1030290ee2d8470551bc0ba888b148c344972740724ac7c8291442484b8b23e8da22a1242784309d2360fc798e91fc0ea2747d0750862892e0b1274478aa11e11e17c9d1d211e25c7519c46c6389711e19c1142782c8c64e8338590fe2747516c1fc3e81fc338752d42d8dd274174971b469))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_20 : ClosedState 86 238 (0x4020080000000000000000, 0x80000000000000003f94462100080000000000) :=
(br 64
(k 7 15 0x560dc43c5b0410fa1e83122c45c6a82d0823c83c90f0fa0f22e8920d139c48cdd08f0ba2d8210ca47c43c6f0fa1046d0511261f40a2458791bc43c2087d1b44f01e46d1269183685d092878d505a1047f02087d324288dd20a43c3c86f27407a1e47f0b61f43046d05308a4342e87727469)
x87_h44_2_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_21 : ClosedState 86 238 (0x4020080000000000000000, 0x80000000000000003f94422100080000000000) :=
(br 66
(k 8 18 0xea12c10c4704b1442089316411e5d91f07224c23c5919c1e411e4e8ce24c1c84d0bd1163a8b621a19c550790411262c88384f0b222c510c61245f0c10a21760e4238bd1640d8cf0f2328208258b235811ccb17219c0d44b87d03c1d81e44e8ea2f8dd02d0920ec3187d13a2183e8db44c3fc4e9263481052321e39c104238a208224c6511718e349020b246c6090f19a1e49182d1020fa288b90aa3b8498248811ce2f824c5f09e124690411543e86b0930fa1ac3a8b60920821a45f1940ea348590ca0a41883919c7f01d4239ce408410458ea2c89183908a2044910f08225c3e8a208e1442d8971a46d)
x87_h44_2_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_22 : ClosedState 86 238 (0x4020080000000000000000, 0x80000000000000003f94420100080000000000) :=
(br 61
(k 7 14 0x4143f8d20be2c8410a20c4852561d41f43244b85d1a42c8510390a21646519c10428828a460822e83f8d24e83e83a8692144b84b93a12e164651b432c0ea0ba4a0ea08e5c92509e4e88f09d17c45c4285f12c1fc3a8e30b22682ca2617479)
x87_h44_2_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_23 : ClosedState 86 238 (0x4020080000000000000000, 0x80000000000000003f90420100080000000000) :=
(br 74
(k 8 18 0x811441bc9319412e3286f14c104428510c6204378be0971bc4985f1022c8208650c61bc288aa0aa0c44086089719424c2a8de14446c4b8c62d822c6f0aa1022f8ba0ca1022e8498b2154288d60970971bc5905913a46c5d049a3e05c2e85f162328428a23381026a85124619c4993a08240c6f8920ce1450f1d425c25c510ca0621445b10312e16c6f05d1542c8da0621440c433a3612e1b4428b23d82182890a1542d8970b30b23684e92609d2dc4b8ff062338d21aa274498690511542d8918691b477)
x87_h44_2_22)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_24 : ClosedState 86 238 (0x4020080000000000000000, 0x80000000000000003f90420000080000000000) :=
(br 56
(k 8 19 0x2e40982f05a17422c408951d40cc3e82085d12a4b8150de8982e82e9f60c41bc4b0a40ec7582d07f2041d4850e4394268950b932c708fb06d0fa2044289512c188920fe1bc1e8510aa2543386d09525c5903109a0d64286f0ce1242c89718c0de25d130a217436a46212052174c112b0721343a87f19c1882e8510528d8338aa3486484d0bb0fe134491110ce2143f87212a0c42548b1d41046919412a378510da085394188ca154930738951b42a8931dc2149584287e0c41b477036a222144d1e41b43f8eb0621e47b)
x87_h44_2_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_25 : ClosedState 86 238 (0x4020440000000000000000, 0x80000000000000003f900a2000000000000000) :=
(br 53
(k 6 18 0x3cc6184b83988f1e4319b60bc1a505023897414410961b607c590ea2027482785b06e11c6b88f24c90812c4b8be488388551a62444b847896338458930ce3280b5230661dc0b45b08e24457)
(k 8 18 0x1c43b809a278091dc1a48f16414c1d44b1543a42784984a10c24c4d0ea2d8478118431dc3882781f06210c728931643a8118330862443a8b62b81344f01b85b1d4498813a45f0e906212436c188431a41242f90224417c3889e31833c5f05f1543884f0bb05e3184304108e10c5b1e408e0ec2045909a24c6304f0ea18c8f0811d22445f08688f24c288b615c6105111e2e417c91212076114278811222989183315c15c3b8531540b4488b612648c5c85b0aa2444702788f24c0d84305315c690512521e4319151d4730bb2163148082984f0ee17c40a2e1b613c2f8971346c80e84d1841544089715c8b0e904d1d218c8289e24410c7919c10c9081b0722ec06c268e6176204630be19c48c268630c22b8318530ae19c93049a4212c13c408c219c8291e0c60c6968e50ae23c338b20661045b0e90860b62b90522c65))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_26 : ClosedState 86 238 (0x4020440000000000000000, 0x80000000000000003f900a0000000000000000) :=
(br 61
(k 6 13 0x184451021284b0c66d8090cf0b21d44986608a2046d86305e4144f0820aa0aa105251221d42f8d607542c0d82f08620479)
x87_h44_2_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_27 : ClosedState 86 238 (0x4020400000000000000000, 0x80000000000000003f908e74bc000000000000) :=
(br 48
(k 7 15 0x16e25c06e4b8d312207c178e605e12c29902126278014248411223988e12e05e398810811222384b89e4581cd1f07e0e646c2a88b102648d909124c570498e21441222387105a3985716c18c25c7307316c0dc2792619224c2483915c5d0970ae24c1d88b0971c42dc810812545f)
(k 8 16 0x911b611c408a20971cc2583989e24c05e13c1f84d1cc498a63881dc2392207109a5791615e2783885c89a4b8c60e620e1342986323648846c839223844f0b90663883892e2b86784312643c03e248310a22b8114490623bc12418916082288248a6398aa0a615e2b84107112a37c8b08384906a3b8531262782547125c494498aa2c84a81c8811220a29682b12a09e2c8551dc1042183317613c4a8b10563881344705e398244770951cc798258491c42a8ae02aa36434288e614c15c488e2498b609709a22c408c61dc2b8550770714842b8f916c2440d82485e10c2e42d89115c730488e614c318770aa0e62d9262e8084450df0b6288108290a22682884d11625c490aa0aa1049511712225c4a8ba0e91441c88101489a144910950a24b85d08b12e2c84b8aa25a2d8ee0e60e62c4910aa13c4b8c609e22c4a85b12e24425c488b2122094571c45f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_28 : ClosedState 86 238 (0x4020400000000000000000, 0x80000000000000003f908e74b8000000000000) :=
(br 50
(k 7 16 0x5c8591dc2987c8e20dc14c6b89209e09e24c770e21245f2443141c84a89a15c6c9161720c41682789307e14c1b9221261341288e398458630530c6398fd1542443181c84312a3b81f85f0ee388088631cc0e6154b724c0e422c810e224c5716c1cc4085b0ae081244208be122458e10aa3086d88d91107e3b85b85719e3884b0b24b81583704a004188458e21dc2449707706224c5b09212a16c218971cc5d)
x87_h44_2_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_29 : ClosedState 86 238 (0x4020400000000000000000, 0x80000000000000003f908e7438000000000000) :=
(br 55
(k 8 16 0xae0ac1c45f01e8e24b89100d8391c44883889115c4f09709115c25c4f1641341c88119e12e6a84b88b1044882444f12b25c571241e20e46283b102968408168971c4488ae2d8488488821640cc5889206a46c2444915c5503891613c2a85905712449c6b8b612e464239222e8164910af122122318aa2361c4488b64986792d1661246088122e1ae498498b306e3245718425a08a279021742a81583f0ba3082e89305304e22c550c225c4902f1261343088e3981c4910e61aa1044911b12e164488aa07e2ec3883906e3085d86124c65)
x87_h44_2_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_30 : ClosedState 86 238 (0x4020400000000000000000, 0x80000000000000003f908e3438000000000000) :=
(br 62
(k 8 18 0x941c89108a01b0663988b09607724c2281b08622c4f1943cc4984f092298278730861224981cc931c6248ba0ee24c3784f1641221483988e122484648ca12c1cc2180d8431944f09114c2dc8b08b08624c591544942486f0e624c24c1d8ba1263284316c036148e30811221781dc2910c2c89318c41c2084884107a154290410241542184089313c391211d22887484b1260722e8921220a45915c22c1784f08e1261645705708e0a2278b60ae14c278c70b2318c206e1bc1bd2d18e0de4b48389e1264742e8330de13c2d84b15c7105b0ca14c16d11077164244888c246c46c4f11b1740fc378cf1c497)
x87_h44_2_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_31 : ClosedState 86 238 (0x4020400000000000000000, 0x80000000000000003f908e3430000000000000) :=
(br 51
(k 7 15 0x1263844a8bd09e20a2f4498551dc0f4828e60772161cc49a0a3842e92217a3843504989e1744a83d0e6239170951f60930a2278ee3a42e8b22461240b84f0b22446305889511f0ae2544f1c44885d0aa2261544a8911941c818c9705a194610b2378218c909142c178450910b22d82586f08615c710e618c7d)
x87_h44_2_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_32 : ClosedState 86 238 (0x4020040000080000000000, 0x80000000000000003f906a0000000000000000) :=
(br 51
(k 5 12 0xca708ed1ec4985111e2f416c1e8311221446309320e23c591230621447507512623c69)
(k 8 20 0x7b02a2f41ec4509209a49811c8103709a488268921447302d20e2441344908a3585a8970a23882487f10208e1c4298e622e13c3e8d616e1c4931a416a9391d1920a22044888e0f62449703509a20429871122248c60c62d40fa8992e1142884718417a8f84703909a1ac4b86109e9284b8af09e2487f16448c1c8590f6204318511dc0c248481126494248218410c211c3589112a348b603324c3187b102102184470710f62045112e0d6314208591a45f05b0a225c25c3b9d2030a46898660864244b8d310416c25d2119a35845c229922f4318aa3a83683f8610a24084b86108e1442c8ea18c348348631b61b4930610c61a42889e1b2324298630d2066498d60da1a43584f0c62d91e0b21847082f87708e4081c8611ec16c2388f0fa348408a218e454318288472040c4238d608e3b8ea4e84091319225c24c4891e11e2687109316c14c3085127465))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_33 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003fd06a7400280000000000) :=
(br 52
(k 7 15 0x10c1782883b05e928218920b747c1689708a24a238d603b1247f04522e3ac1d83a0fe0cc239260dd06a8989692123a24c6b01f076144951230762542881f16425c4117c18a184318931ac2784120a2260a42389109e4145923c09e24c0f8952dc1687f0c517c478ce1b619c2384b8be23c4984992a3682389104308e36c11c6b49436c3189312473)
(k 8 15 0xd312293824445072082124388730843d0521220be1344785941c33047867164298610911ac47089a46244338ca1ba0c26482d07219222825445052398aa0da08f1ca24c3334c172308710fe1ce05c138660f412c2987f3d4c903091e17d090199221223587f21e14c2f88f07f0be208ca0be12c2785906e14c3b86588f05e1248f8c208f122308531944720419c4a8331261265a839c4896a9383b86b16a2447388e9022385d8cf071122204430810e20d82a8911ac4982188f0b212439194630d90e247c8c85e8591943983b91909e3a42f87320417c1242f8332442a9262887786d0ce0954948c8432f497))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_34 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003fd06a7400080000000000) :=
(br 45
(k 7 17 0x3ac2281f84711e1a440865045076204ef04a0b21242089113c1c82388f1de35c6124c09c278e906624e498950e91a46d06d04f19a2442189524c2a8c61021943f83f89e1262046d12c1de0a41c9261a4358ce102242255290e612a4985509319c51)
x87_h44_2_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_35 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003f906a7400080000000000) :=
(br 78
(k 6 11 0x1921942a82289516c3241e81e9ce0a61fc3b85f11c39c5b2044940a82d05b1262488991e2422f8d20c30a63489308a20424c308b63180bc278c616c4b88f0be19c3986c8951a451)
x87_h44_2_34)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_36 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003f906a7000080000000000) :=
(br 58
(k 7 13 0x24c3384987f04123a0f96a12606d47c7d99a05c4707704717c478348e608e1846687119c510cd0e244c0b82c84a4b88384707708e25c25c3f47c330908370ee1988987125c238d607311e24c5107125c148814141dc3986b03e19c6990903b25c8e83387314424c472740cc0b8cd07f24c2884b8690863684e8711ac1c42886919c5b)
x87_h44_2_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_37 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003f906a5000080000000000) :=
(br 61
(k 8 22 0x23823a4a2461ac4082389709319c35a4a2c84110308619c3f86b0622284d06719a2885311319a2a828a1e12e0a44a42084d22e24482a4a43c668268a23080f8b90472041685107607a11c2892a2f8218250a24141986b03b1024a85f19a3184082f87f0ce648ca03912a0c44d0b910217c450aa17218c4b8c214414415448a4a17c590dd0a23846ca523b86d8cd12a18c254470911146d0910823141b4628cf0d21784312612a24c2889a0821644885111473047226114104328610a22f8408ee10218434a0a4e81ad1320a14475)
x87_h44_2_36)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_38 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003f906a4000080000000000) :=
(br 60
(k 7 16 0xa21761ac61a4a0b417c2987711e02689d17c8ea5a738578770e613c29a4634c34c1985908612c298198e62090908f13a494470eb0762d90208e0b40e84b84f07a2481793a0360b41f8510c62f84e91320a4782f90133c6912d10210d11e9693a49c16c399271441d8188ce06898a2f91512e1ac3387307607631a2e3a86b8471130c62f88b8610be2886786b1d47b)
x87_h44_2_37)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_39 : ClosedState 86 238 (0x4020040000000000000000, 0x80000000000000003f906a0000080000000000) :=
(br 62
(k 7 13 0x198e61fc590288711cc550c206611c5306d08e1845b04f08a358488470b6274478ca1de09d1446483949410c3586147c0861ad1f04f144710b50ca1641645b24c228c60ce1e42d86b0670b61e435a4a414748929270e211e2789309d16c491a40e61942384524c1042508620a0b43b8c208e1dc8293a066334208911ac7b)
x87_h44_2_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_40 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003fd0ee47d4000400000000) :=
(br 46
(k 7 18 0x1dc3d82f07e11c24c11c6324419a2e47708e036968430960f64983f122308848911262544f06314c1220dc6115e2b81483d04f1e42e4169231a63b85300b0f614c1a8c23f81e44712a0f21b8410c306e3b85316c4b4218370d307911c4a8fe12a4889289112a278be0961fc2446106116c6b)
(k 8 20 0x530fe3086307f1ac2f83c8ee0921dc3c8910c418c4103186b0c41642981f0d63c83584312a0d62382385e0fc2f81f1841842586e0ee18c14c3585f1844908c8930d618c9511f0145b0d719645c6f83f0a61ec7f11707925435c3586311c4f13414c25447c6109e1e46303085709e8f8791ac3f83d43f9ce1261ec2787f2545901d8511842787f0d62d80dc30a3e02f0b63092a3b87a09518c2f86b04d0c63c84a91f0c62d84a8790372444f05f0f614c1dc590d63f82a07a3f44882f8570d61dc4a83d1221e4184488794941f8420fe1e4074770961be0fe0e8511223083b8470e44902e0d619213c610ee1e4254488360ee1d8560f20961dc3f89a12a1e8f6128358590288532545f09509a2d91705b0f20f4610b41241ac3b8b218c1fc5709517c45c4a83c84d1fc1ec9118435))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_41 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003fd0ee47d4000000000000) :=
(br 34
(k 6 13 0xf60dc17c2d87b1fc218491050a215c4889e12a1242c84a8b612c254288be15c3d87f09325a1fc3d83d06e2e8498330a2278c205112616c610fe13c6b)
x87_h44_2_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_42 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003fd0ee47d0000000000000) :=
(br 50
(k 7 15 0x4742380d8930d618c2b85f2443f839c488fe0e44504a8471e45306186339c7884104511c370229220c63c84108e2183d91d06a2e40f887a360be07c1f87748c0ee918661728f83f87903f48c8792a18e0b23f81b88a2381f853244610531be32417c7f06312a3c81b8821142389e20a33c14c1f8b212c0dc570611222bc2992618c5b)
x87_h44_2_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_43 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003fd0ee47c0000000000000) :=
(br 52
(k 6 11 0x1a613c9104d0ba09e31c0f92a3c83d0278652443c88605d2443c89206618e13c4703e0f4174778631e46101d92a2d82448f8be1247f)
x87_h44_2_42)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_44 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003fd0ee45c0000000000000) :=
(br 57
(k 7 12 0x12108e12a6485109516c6e80e84a89a3c816c2907f18a3083c86e0f216c2883f0fe1ec531743242885b0f2095074490510f216c488ba1281dc5d07a47c4a85a24624424c4705a12214c410910f23486a0950f4254698dd11c13c348b614445)
x87_h44_2_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_45 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003f90ee45c0000000000000) :=
(br 78
(k 8 16 0x158b21340bc1f84716c17434c590a23982e84b07f1cc690590f21745303705d1642885313c34c2986906a12c570350921741244b1ac0f42285b0ae174348228b23b812c949171e43487707716c174648b212a24c730258e70cc0f85b1ac238488a22f8488af07f9261647709305e1442687716c2588b85107e1741b8d603e0bc1f8a61261ac1689113c45c6184b1261445f12b0771261a51b0b6124571840491dc1683f12a0a21e5170ba0d46105f4643c45318c0e635c1785d1e48482285311c2163c8411447b)
x87_h44_2_44)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_46 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003f90ee4540000000000000) :=
(br 55
(k 7 13 0xd70ee15c2463983150f0a62d89a0ee16c3c92a09a05615c7e92a0e6628c210f0f62687f87b0a24a89e06119a4a8c51aa3f88b89504a0f42487f01706e4146103707a1242d8951dc1840983709e0f4470d62281ac3192201f4a48c891192308184c52363547f19412c244048e64940f88782b09e4847e8ee0951cc254471849d)
x87_h44_2_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_47 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003f90ee4440000000000000) :=
(br 56
(k 6 12 0xd31ba1bc2683f82592a09426846c18a3e35c1286b1745b01985134c5b8531cc0c41e81a4df1da0dc298b63284145b06b374334168411442986f27421a2d8510de1ae328590d62744f)
x87_h44_2_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_48 : ClosedState 86 238 (0x4020010000000000000000, 0x80000000000000003f906e4440000000000000) :=
(br 71
(k 6 11 0x144238370c21bc1bc2444d47c35c498308922e8305191de1260d42585d13c1e4530b612224c2d8c21bc650d30ba1241944f0c21bc45)
x87_h44_2_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_49 : ClosedState 86 238 (0x4020004000000000000000, 0x80000000000000003f924f2003400000000000) :=
(br 52
(k 7 17 0x3e1bc790fe07f0721449d23e248430274770fe1581c81c8de1fc4907e0791dc8f13c23c1884314c49c238b707f13a1784316c31c1a91b11e2743f84319c12c3b87f05b0f21fd1324a3584952b1b608e23c9d07f0868f8da24a1e4275131b64b82744f0861051245b12e16210c3f8ce3884783f8ee14c0cc5b0d624a1fc478ce3a81fc4f0ce06f13c1d8b62743684e8cb24a2482489d1c457)
(k 8 21 0x3f11e5b8ff0ee3b4388748cb0961643883684b122164288712dc324388388332c52515c1223382b06e0f4248270491642444f0fe1b44ac2589132c5a82c86d09e145270179b60cc124591cc4b41c4e10e62bc9d04b0e632c808451012741144f0791222743b11c0f22883d04f11c228228970963688f0aa04a1ac5b0b2072248488488921645712527477113092244324450451922446706723c23c9d1946f09d07622c4948984b0de958510970ee1fc39865a560ee1cd2704ba2612c6593a1aa1444e8251bc198b213a4346781b24e2d432c4b06207f035111c475))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_50 : ClosedState 86 238 (0x4020004000000000000000, 0x80000000000000003f924f0003400000000000) :=
(br 61
(k 7 13 0x2a83789e082368670e60a52b05146c49436c748da04b2d48a88f12e1144f07513a338368863486586d0de4441b52b07349c1d8b22521442b8670d608e14c288e62261ad190cb1649111f08a0942182289115c1789d05a1d471)
x87_h44_2_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_51 : ClosedState 86 238 (0x4020004000000000000000, 0x80000000000000003f924f0001400000000000) :=
(br 49
(k 8 19 0x342c4648c14ac0da5d8430b63483340e8b724a094358734ac790cb0794ac938b20330d613c2d8a206b4ac790b21a465a360860278f2068670da958722360f4368730f21d80842987b1441442923224e2c8658b623232829832a4a0ca8c8f248832416a5638c228510cb0e432c5903f0d63c82288f0ee348082958592c4658391d49d0b5192194274592022442bc790ea4589282a84f0f21b52b0472740bc658b63bc39c5a9221d44b07ca5604419d21027a561c86b0ea20e1d43b83b2746f0510331221e81b83f0ce3c83c8e60524642c86916c444488961bc71)
x87_h44_2_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_52 : ClosedState 86 238 (0x4020004000000000000000, 0x80000000000000003f924f0000400000000000) :=
(br 48
(k 8 16 0x12c1443689d07113a588414945706499623c8089286d1447191f1252f41ac368478a22588f8791c46303987f0ee15c3388f13a8984ba4a0ce25c3f863116258339de19e02c198971c47507f23607f3cc490cb08e1ac3187f0d41f8358a619c2743a8674941fc8f03903614c1a92e3484b9010c60cc2882919605a1d43183d0a2938358750650525983d0a29588f10505a1d49d02907a1b41980e84f0da4b8d216a25c2c9220b21b44b03307a25c4882d1c47b)
x87_h44_2_51)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_53 : ClosedState 86 238 (0x4020004000000000000000, 0x80000000000000003f924f0000000000000000) :=
(br 46
(k 8 21 0x8987109e32c7d83f9ca0691969392e0d61fc3a83108212e3486a0860fe15a220fe0fe0fc3784f06a9386b22e0483385b07610c3886b0668d88c83fa5625864879066398388e50e5384888cb06a12c8b1250f20fe9591907f1bc359220e212c1fc6f11e1240fe3788f13c32c2591623210c3f8ce0861fc3a8e62c82c8958970940160cc4b86f1c41c8aa1a412c2c9220ea3244915c07f1e52b23e0e43545904906219c6901b0720bc358731441d4971dc062338898aa1620c44f03b0b20bc2284f10c14c288711cc4888f1ec0730cc2383f0ce1ec1ec9089e07e1c48b47c9581d88f0e61881c51f0f24ac430330963f89392b0f62b88c87b2440c40488b03a1dc3f8d63083d8908430f618435a3623c47c2445919c63)
x87_h44_2_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_54 : ClosedState 86 238 (0x4020004000000000000000, 0x80000000000000003f904f0000000000000000) :=
(br 73
(k 8 19 0xa212449c1987f16401612c510491646d0648d30248f80b06611c09e0483323e274511840663084508e03a2c81f8aa16a11c148ae11e3645b8a2124730148da1845b0b108a16c6485787740c1cd1304708a4e83309214411c2d85308a488ca0d91d22880b8210a6488411920e40a22f46482d072958cb13a0a68f8c20a62445b8251646306d0f6104668510b213a248de1ce09e16c30a4a124198d208224a0e4610d2124488d613a42c8986109d1a47502b2160a28d89110b0762485784f24e2c8691743245b8330630d609c488b616e1f8398ae16e288244d71bc71)
x87_h44_2_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_55 : ClosedState 86 238 (0x4022000000000000000000, 0x80000000000000003f90cf4540000000000000) :=
(br 52
(k 6 11 0x3b13a2542744a8ce18424e1bc2a8652444343791327411c4a8ce3b85b02b86513a2f8491fc314288db07718c074910492541dc488951ac73)
(k 8 18 0x82124144188f618c274770d61cc06a16c248fe2461040cc5b05a154730c60f63386b1640bc3f84f0c508e1440d4248b22f836c248a20fe2c8ce0b207b114148be0dc299070ce2b85b05118c14413a3b87b164318de0e717c2742a8df02e3fc771ac35c3784d0b50de2c8e64885984f0ae08a13c9d06b8552742887f89d2547709d0aa2547309d12a0732544e8ee3181142887b1924e8399223380fc888672546f02293a12a3b8488e63582f4888e12547f1841bc4e8950950951bc278b61842e42cc228412744a8310c23d8630670de24e0a41986f274770950ee16c6b09109d16c6e8e62e82f8490e61dc1cc288530fe4e83992212a12a2443f8e61dc590910532262285107213a258ce13a2b83b89d1223784e8911742744a8488e6358338288450ba2c49d1ec65))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_56 : ClosedState 86 238 (0x4022000000000000000000, 0x80000000000000003f90cf4500000000000000) :=
(br 54
(k 6 12 0x4e84849d19a254770951ec1fc4a86319c748244668488aa3b85b1ac1ec2f8358ee2c83b89093a244348ae21e24473)
x87_h44_2_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_57 : ClosedState 86 238 (0x4022000000000000000000, 0x80000000000000003f90cf4400000000000000) :=
(br 56
(k 6 11 0x254339921222742e8610c63781fc7b12218c650a21ae4342c8328e72445b06f0da19c6487f1a6144770511220da47c5b0ca1ac73)
x87_h44_2_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_58 : ClosedState 86 238 (0x4022000000000000000000, 0x80000000000000003f904f4400000000000000) :=
(br 71
(k 4 5 0xde184328648650de3486d)
x87_h44_2_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_59 : ClosedState 86 238 (0x4022000000000000000000, 0x80000000000000003f904f4000000000000000) :=
(br 58
(k 7 14 0x6303186f19c1587f1040820c42385b0da9388983127459027478972918920da4842a89d0d64144a8a20b216c3789d07f13a4a86d033a46318c20fe3244e8950951cc18c611a63483081881f07618c4a93a3881143793a0d21452704a93a49c6110b0d23683785115477)
x87_h44_2_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_60 : ClosedState 86 238 (0x4020000000080000000000, 0x80000000000000003fd24f4110000000000000) :=
(br 50
(k 7 13 0x208de1648b0da1161fc368551dc1dc6107b18c1fc23c6f11618c9103108f08f4b4611161161b8430950c21bc4588f19c4b8ea09107223c770fe1d45b03d8b2104378770ea2441c8ba0aa1bc4b88b0c20c23a84587f2445f)
(k 8 19 0x3048d846c770ce1bc3d8730510e61888b0822a86c8490c605120e5ca561cc1cc4b8f636822c7f07b46c1ec6d16405225c4a8ce0f623c4a84a92e16c648620841fc878ff12a49c2547702386f4ac8f1242543d85b0e625c11e5c8331d2458a20da1ec4781f87f08e25c1fc5f49c4a8b23a80c4278ee1246c84b8e606e25c2988b11e2f85b11f1ac4a46702d07a2543b88f0f63783d8230862546c8f907717c3186b07f22c1fc5b0b50360c46703ba3e0f42788b12a0b46f1541543589512e1dc848849161a63986c8951bc6d0950fe1cc458771090e623c168de12a22c398da11e2f8b20b911e3d8f912309e1644a8de07e2f8458d61723685c8590b6398ba4883d8410921743389704b8f61dd2703f9b21dc5c92a22e2543b8590924882886f12e1741dd2706f0ee1b49123c61))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_61 : ClosedState 86 238 (0x4020000000080000000000, 0x80000000000000003fd24f4100000000000000) :=
(br 52
(k 5 9 0x12a49c2d8ea1bc11e3b8530ba1cc23c4a8b219c910751d21b47f)
x87_h44_2_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_62 : ClosedState 86 238 (0x4020000000080000000000, 0x80000000000000003f924f4100000000000000) :=
(br 78
(k 8 18 0x910921346f11f05e1fc478da08b1bc338b202c916244478951bc0c4248911b45d0488590ba458d60da2dc3785107f1162c8e607f12a3684acb10de2e81bc910ba23c6487f1647703f89712a2482107f12a2085c91312e0de4a8188762c8478a23a8494248db1bc938530e62542d42c8911dc49c3f8ea348848210e6072104108aa1b41887501b4fb2e4511ec0fe2e8750a211623c590750b223c6d07f0ea164770750e61447b08f1a423c23cb72445f095236236368478de0b23b8848c907e0c4228f63081444b8610aa3d88b0511ac2c86904aa461843484589723c750590aa1a47718c2361842f8f60b22442a819895184770d60ee2445d0d20fe3fc478de0c223c3b86f0b61fc7506f22c65)
x87_h44_2_61)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_63 : ClosedState 86 238 (0x4020000000080000000000, 0x80000000000000003f924f4000000000000000) :=
(br 56
(k 7 19 0x2560a43689509e1447b0ce04f4ac4a8331fc398970750971ec28a1a0972dc3d86923e2f4910910e63586989112e0cc288b21090523d897097254348268691fc9d075091172938d303b42c2446116c2cc278970b21ec4a84e8950ea308911bc3d41985b0de2e42e49112d076144398d21222e43493a0fe44c1985116477)
x87_h44_2_62)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_64 : ClosedState 86 238 (0x4020002000000000000000, 0x80000000000000003f924f4500080000000000) :=
(br 74
(k 7 14 0x3c8590d20b24885f05d18e17c730219220a64b8c10311cc3c8554741742f83c8ca13a3483c8b21221e50d09d0f2318820f20f22c84d0d618c1e46509417210c3c8690824b91509e288274411660c47487901f1a43a43c8431440c43c8d60fe1e44b8b220610c398550f21042c8c6338288ef0ba368244670a21b477)
(k 8 20 0x678aa06613c690398d2928cd05103b1a445c6b17c11e8f92708f1bc2a82aa4a1ac23c1d87317c5921e17a2cc8682f0d623c47c278fe11e1cc4503511e2c8c20720242c43f85f16417c6905f1ac1ac6117413c3185903124e24e25c1a89e05e11c478b22682382c86349c8785f2262a831c7f0861847188f1747902584f19c2981892917c3183c81350b0c61c82104d09e25c290820a6188ba04d3e43f81d0a64346902e8760d21fc3589e3781883f8d2398378971b62360c45d11417c3386307904f3e45d0d22440c43384f1223584514448c6484d0d20622445f09718c550488d20c42e8391dc11e1dc2a85106a8684306205a228c24e816431a4e48c1dc728228d618e3f93a3283784b9b63348785d0450de23c610d60693ec0a88b8430fe444478ba3c83a48f08e12c25c450ee06a2e8108db0521443082f1220963c8de18e25c672746d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_65 : ClosedState 86 238 (0x4020002000000000000000, 0x80000000000000003f924f4400080000000000) :=
(br 56
(k 7 18 0x43c3c8858310f238c3f8ba0fe1e44b89a06b1741e84a0b41bc3f88a19a4747883c8821445503108a3283c82f8794040be159aa10c3585125406f12e928b70fe0a22fa4e2545905d04a1342286512a318828f10973841fc4a8820fc3843791f09513c510c60de1fd290970b4178288411ac2445f2742544445d09147c228da0ba3340de489b62542744a8da14477)
x87_h44_2_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_66 : ClosedState 86 238 (0x4020002000000000000000, 0x80000000000000003f924f4000080000000000) :=
(br 58
(k 7 15 0x1543695e11c2f8369170e649c108fe0f21642181e4510822a83c8c21b42b06d07f4ac9385f0341b4185271dc3b414430a4e4b800c1783c8c21342b174086368451c61ac3f91f04712e1cc3c8ba0fe328ce09743c0dc4b8771b425c730238820c4348970a23392a1a60c44a8e20da184388950c308a1842b01a05625c398610822884b8208f21cc2886119c9d)
x87_h44_2_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_67 : ClosedState 86 238 (0x4020000000100000000000, 0x80000000000000003f92cf6001880000000000) :=
(br 46
(k 7 14 0x12e12c1b4718f91fc3489506f0863883f8a60bd0d21bc7f1ac0692dc249221fc7308c83506f2547f0791cc258368d63a80fe958ea0e60c4248752542bc3386f1b413c3f86f1c41bc9112b24a12c9d22c2443a8490ce12e4e84b8e322c2448388b1cc6305b93a1163886d04e9ea2e4378ea1a477)
(k 8 17 0x8b08b1dc0da458970b923247c06c1787f0f2399221161cc950951ac08a488ca0fe22c0bc4727406a124910d5274770911162741d84e92a388de03e0ec1a86f1231441bc578da1071e408e378823f91f00f83b1fc10c28916096188378458a63681bc6d0a20b45b06f1ac950cf06605a1043692a2dc731270560d48f8790790da4a82487e4b81b8970fe0fe4583f8a60663984a87f1bc494298d64e89387f12a12a4e83f92e3885783f0250d64b87f0663b8ea06704d19e399220ea3f8398910de1fc9d07512219c6d03f0de1c43f8970ea19c3681f8710ce4e8ee34819c288f214c3487104d1ac208730750ee4b82d80ec4b8ea0b47912206a398510e219c950918ea0ea1bc398672541443392219419c7107108a1bc9d22c63))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_68 : ClosedState 86 238 (0x4020000000100000000000, 0x80000000000000003f92cf6001080000000000) :=
(br 47
(k 6 13 0x1b44b89d1e4144910911c422c2892a3780f237916254488ba07125c4a86a8412744643889122c6304b1fc0ee1449d0da254690209030da4a8970238732543f93a12a0ac5d0e21dc75)
x87_h44_2_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_69 : ClosedState 86 238 (0x4020000000100000000000, 0x80000000000000003f92cf6000080000000000) :=
(br 48
(k 6 11 0x1d9220e60ac3c92a1c4304488ce2742546d09723e2740ec4e92a09214c1bc8b0fe3683f87117c1fc1986d1dc7500ec4b89d1d49509d22c12a458e61dc22c399221221c44589d19c63)
x87_h44_2_68)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_70 : ClosedState 86 238 (0x4020000000100000000000, 0x80000000000000003f924f6000080000000000) :=
(br 71
(k 7 15 0x928c60be0ec338de1fc09a0ec338de3c82382906608e3ac790552744b86f01bc3f0624e8ef09a1d84844b856288ea0de07913a7592d1d4610ef0f218c488ca13a244208918058970ca1e4eb13a0ec491190ca338ba0a20de4e8288ea0ec338d209d0ea0ec1e45f1bc0d4378ba1a46d)
x87_h44_2_69)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_71 : ClosedState 86 238 (0x4020000400000000000000, 0x80000000000000003f92cf6900580000000000) :=
(br 63
(k 6 11 0x208390c207e37c838614ac4441f8f20b61b42f8612540721846f07906a25836a321a23743092a3384a92306508e1050709519c4904103509233820a220e4308a604111c8386a8ce1a49d)
(k 8 17 0x43d232162568f8288308514ac6700dc8b95e0ec6303f1aa0ec288b604e31c7302d96e3fc1d82d87918c6703b06a11c3387308608e1cc5b0530ce1046117c950630e612c18c7911305f0e622c328f216c6483285b14412c1c8791849505149c9703185b12e1442f83c8df12e07e25c610e612c6725469025c8f8af0a21052b24619c8b015867124951ac43c3382dc630471ac398348b609c3546707917c950878cf0c24a92725c4ad1f1b414417a94a3e0bc85822c790ce16c3985108b0e64a42f8c24a8398308510ca4a92725c1721948b12a14c6b0b91aa1cc334398512541e4970c247c6d1bc0472543c82f16c0971b42092a3184b84a8c216c288551cc0964a8ff19c2dc1f81787307e19c9514c1b44ac288410791849517c07616c2887f83b0a6338730be4a8d20510ce484950970ce458f919424a12c3992a1fa4942091614c6b02386b1244a8790950a6288611bc9d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_72 : ClosedState 86 238 (0x4020000400000000000000, 0x80000000000000003f92cf6800580000000000) :=
(br 56
(k 5 10 0x8f87f0cd0dd23212c7f49c828384612541bc3389491617c4a47f2740ce17c2d8492543f84a8c24b86b)
x87_h44_2_71)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_73 : ClosedState 86 238 (0x4020000400000000000000, 0x80000000000000003f92cf6800180000000000) :=
(br 46
(k 6 12 0x7917610c358288319960da25a4e2561449d22c0ca274790721247f04e84322c3f8c205f08e36a460da11625c4912316c124310560de39822c378da19c3f8970e64540bc9d1849507f08b0ac71)
x87_h44_2_72)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_74 : ClosedState 86 238 (0x4020000400000000000000, 0x80000000000000003f92cf6000180000000000) :=
(br 59
(k 7 14 0x23e1bc096588d91d24b87f07f1741c2174388f92bc8382586308e16c4b8ce4a8388248ba12e2a85f0c612e578f104a8921c43189719c25c612742e48c80f92e1fc30a4e02a1fc1989d0763146909712a18c109230d20e46b09709749c2c49d1232541fc4b8c21a46d)
x87_h44_2_73)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_75 : ClosedState 86 238 (0x4020000000000000000000, 0x80000000000000003f92cf6410580000000000) :=
(br 55
(k 8 19 0x398510350410be9082f03a3444b86c8cf04a0bc951291c645c4b82f1aa3f89587f05a2381347f12e2546b1e41041e82f85316a0f2238aa0ec2541044a9162881548b0c624841c510a612437c5f1ac1e44a8e64884b82f0fe11c0f28382f0be4a8731070be4884523e36842c1ac951e40723c45507a0ec12c5108a2e41541a8d64884889212e33c488951b47707f12e11722c3c8510ee0ac3983c8ce4a8398f106b17c249221221243f8da3083f9130ce18a1ac9119407617c238da0d6288358950911b4770970aa254730229161dc2445f0723280da4b8951dc4943389522c6106305e4a46786b1e41b43c84d0ca3f93a0678794ac9723e25422c4a8e1096358328951841168382f0338974ac450d504e8f8fe0fe1841d92211647c708910911ac0b47f27471)
(k 8 15 0x7e13c7904b0c21b41b49706112e4a8ee1cc48c1cc3b8e20e21b4951e6458458770f22f81c4770f21cc5b09283f0ce1244a8551cc12e22c238da2542bc278971547908c9161e46106a89712a3c84a91922c8f8ca0678ef154268450ca47c910488792dc6d83c8ce4a80f225cdb2540fc33922308ee0b71223982384a8be3c8588971dc9d0970ee0228c21b42f9161dc9d07907917a5786d079184951070a6488d60d623e3e43c833a321843592225c25c2445f2743ec1e44f07919c4b84e8af0ce25c5b2541e419c9524625c771c463))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_76 : ClosedState 86 238 (0x4020000000000000000000, 0x80000000000000003f92cf6410180000000000) :=
(br 46
(k 8 16 0x1f25e8b70b92123fc3186f1cc1c21cc3792a0d4384658350e64881a87312e10c0fc6b2742584e83792a2442388b847122278c206a104244730d60d647c6119c12a1044b93a244338488d6329160d614c2085f09a0732c412c672541bc8c84b1c40924a82492e3081bc951223284b8618731bc9d1fc2740a24e8de13a3083585f12e05f0de1c916024399221623545e8711fc6d0378970fe599050c60490c27482884b8c21c51f0610be1b5250c61bc9503b0da05e1c83108b0d6308710fe4e8ee12212e9290b0971167184b8911b43f8178f907f45c828911bc79)
x87_h44_2_75)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2_77 : ClosedState 86 238 (0x4020000000000000000000, 0x80000000000000003f92cf6400180000000000) :=
(br 52
(k 7 16 0xde0762d8671130ce2f81bc9506f0be4e84d0ce1ac0ed172444b84b8ba0a61ac4b49509525c6503c92a2440c64949112a1746495e12a28825c951b23384b8648ce4e82f86f314770054630524884892a12e12e3193a1047304705f2442e82f92e0dd0de1e49112a0664e8ee04f0ba254911cc6d030c4893a1e44911312247c4e8be3f8808c30ce1bc1d82a83392225c4e8ee0be1dc4b8671fc71)
x87_h44_2_76)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_2 : ClosedState 86 238 (0x4020000000000000000000, 0x80000000000000003f80000000000000000000) :=
(br 76
(br 65
(k 8 21 0x18c298510770e22b84d0b718e1dc4a84f0a615c8b0f21d424c1e4630f61bc1e43891611c3a8aa0921d43e8710f20fa2884a86f0fa1d4551cc0aa3a84506f124268138d51c43b8791fc14c18c37916052254730630ea2a91a0660ea0cc7f07f1543ac3d8f220a1e44a8e63482543492747c6e86c85504d2543491a0aa1f42888d11c22838869093144770550d21dc4a8e63383b88708b47c1c44391a11419c3c8fa0f23a8ca06a11625443043194374730350f222c8103318e21ceb0790aa10239893122288ba0790ee6783488612a2b81d4550fe1bc730cf0860bc2286a1261161e4950261862a8248910de34832895234298a21d64941a84320443c3a8811ec6108b08b0a22a8254511e42542a819841204730370ee3c47e8ff24422c3c8450450722a85d0ea3f83f4218c22441e47f1a4374238ce2f82391f1be0fc3f84f0910a2338498f30932045f11f0fe37c771ce026a4224c672361543c85721c5b)
(br 43
x87_h44_2_4
(br 63
x87_h44_2_6
(br 62
(k 8 18 0x3b8034631a608d18c2881b1263281584909e378378a61ae0fc710d648812c510ee11c23c439210930d61dc911942046f1b418c2588f10e0c69286789e14c11c258530c63286b0f911e1b4838de0ca8988684b0d6388f209e3943248d0930c41a83c86d11c5511311e0ca498408931dc38824a4a24206c3a8931bc1946d04f0ee358e60921ac2343b86b44c1cc710de0e69288a88f1b46703188d0de1ac910e31e41ac3188710c1d45d86b19c2345502f0861d48a8eb0d624c731740925b88787515e2380882f126278838de03e1b42586f19c1d4218ee2560a40884323c0442186b21c5b)
(br 67
(k 8 15 0x1bc0de5d86b1c42c83881b8d632887847174124810592461028782e8590968488b0ca1bc348da0810ba1948b24221e39c5a86918e368bb16c0e24685e87a21e2885912311a3288f88d0ba34837c1d88f1941ac5d0d22d8234d70a61a46f04996a0c4248349b2334950278a20f43486510f0d22d86f096368ce0d612a3782588d17433c4985d096368238ca0ba12c7108d1a445423c5d0962d8aa1021741c4fb03f1543cc328b61dc378378d232c7902f8630d23c83c8ce16a1943c88f1b47b)
(br 64
(k 8 20 0x722ec11c911160ba2547918c0f44a82383b1d40fc1785109a0dc610f223c5b03a91616c0f44a8f229823c3189a1742d8450cf2542c89e0c60d42783184f25445c4a8931742280cc610b63a8be04f01a318930a607e478488be08222c4887911e2d8ca15e0dc23c650f20ba2d85b88e06a1443c8911be2f88b89113c6b0450be0ba3c88b8470f21744a8930ea308488ca0ea2d8668950b6278ee11e09c2f84f07911c14c2f98e06a8a88e86b0f23289085f1d46d03a9160ea3084f0490c20f45b12208e4946a8611b41b4908ca0c24a8de05e0fc2f88786b16c17c6d06b13c710330c62dc918ff23e0630de3a82f086184950ff1144242f9261743fc6d0d3122358498ee3980f4910f21944a8488e61b47b)
x87_h44_2_11))))))
(br 65
(br 67
(k 8 15 0x950be0e2328690ea0391268d83a9d61021888d8eb1a4218da2360c4208511d60be0c46d0864e8288690e20820e4188fa3ac0a22e8650fa4e8ce12a1f44e8410e22a8288550721a40421746d12a408258ea04717c0e93a0620da348fa2d811c9509d2263a86925606a408fb0e209d4547186712e1b47d1241f43a8310bb08c25c9d07e05a1544e8ee20432c6c89a21648c2084b02513a318b622e25c691e40e46c8510921a40923391b1822d8248511548d)
(br 70
(k 8 19 0xf61a4338550b6256134731050de15c4f12520a4589589518c08a48a2e0451ec388950d219c610408632445a8550c249832855192464348510523b8218530950e22885708b1340f4338ba09e22c2684319433c4906f184044328431221842b8670612545b3ec1346782896e07b0ce2898e49c2045d06708616c69063a2e33c3d84505230816d1b07e14c338450ba1ec6531416c298248ae17c204289171cc16c690c208236c3087717a2a82f8571941cc3092a0aa3da1a18e0bc2384f06918224c570c11bc154308f60de44c31a0e06a10c3d8ce092678fa06a10c288f104a8922d45b04a8d2398759190d2308348aa3a88b8931190aa868209f60ae0dc499b631424c4705713c85)
(br 64
x87_h44_2_13
x87_h44_2_18)))
(br 67
(br 70
(k 8 18 0x268591ac2e85f0491941042c8de0923a81c8490390820c4650b218c1042c8de0a240c2981284d1942c89e0a2194208be1748b0458fa0ac25c5715412a18c918920921c813c45a0632c2b89514440c2a8b23383e82110b0ce48c318a21642088d85d11e1247984115c5b0158150466c82c8530ba1d431a220c61743106f12e1d4cb03785512e2c84f1340863e8590561045b03e976074188590aa3b83e83e996104cf1e412e45c2082b1e41d43c8390762d84303b22e1e83c89e1541e42a92712e46c1644a8a2338d207e10c8f86706211637c4d0d21dc1bc4b9110863c84f1c40ea1ac3485945c18c258d121a1645110b0d60ac0a8ce2360c4248510b203614c6915c85)
(br 43
(k 8 16 0x2080682512a3a83912b2363e83e89512412e3e88b12a2c847c49892164208ba08b2543a88f041174328aa24609e25c5109516425c154750fa248da24643c3683689e4080a4671231943ac1887d25c1443f8971240a225d0f092278648931547107511630c199091b20ea204230860762984089518c36c279264283e83e8c617c2142385f1263280e42c8ce2045d03f0a225c7f84288117c6b09524611c2045d1b43a47a8e70590922e8218472147504910218c9182907208e2c8ee0623d8248d90a21648586d23c9d03e84925c25c3d09510a2781d44a8853fc8f85d11e3385a81d08e19c288971b43043381d0da2543a8b60ce46c6288f10a2a8478478ce1744285327469)
x87_h44_2_24))
(br 70
(br 66
x87_h44_2_26
(br 71
(k 8 19 0x490491742985f0c60ba0c62b8728630de2c8248be4b8124268c60a22985f0ba39836c3e89208a2885d0ae17c2e43d8c61723782f86f12e2c8aa01e0cc0e4288ae0aa144798e60731245d02d0ba1dc0e4408ae3785f06f0b22043e8c62d86386390217c12c2c9090ba3a47b04918c0841d85518e25c730d90b615c498de30825c2b0b10631cc288920c6308ea1e22428d85922620413437873126308498b6328324188770ea4242c92e0ca3982e8510ca164408b60821942c8c2358358408471bc2a81bc4b81d066158b20661bc1684b16c2e83784086f16c06c178b210c4904d0b242c218be1661541d84f0b23086886f1d4790498920961544b8611d43c8288611cc0c42885918c25c570fa0f21842c8de0962f8ce03b07e11c2586f12e3c82486512e278148e60de2a83e86f0ea1e46706318e2d88b85707a1ac498551741e45f05518469)
(br 61
(k 8 19 0xfa0e20a69290f0a21261bc570931743585885d09313c358be4881c46b05115c0f4488b21dc1ac3b8ba0ba15c2c871134970b50051c4628b30910d61642086f25a2284b8dd0a20ec4d1844b41ac5896642c2d44512508a1648a8c207e1343b92e2a83789704512e1481e8970621840f06f06e1c4488970b4268471cc0aa374970310de1542089709a3992a0e62d41883d0aa184488968950aa2f85901a318084288310d62a88a83706625c318c23a80c4730aa22a25c611941dc358950358953f489a160b2254858511221341b85e2262e82444d0e60c42886106e228188511222546319c0d62886f02f0d61bc5312712a2682992e0fc2182f8d90821444711512225c4b09e09a254818aa05e13c12e1583d13409c4b84115418843164314218ba12e1042a86f097164218c209e11c4b81d0663182f90315e4541b8971d4364968af19c79)
(br 58
(k 8 21 0x630de1642b8950630ae1892711503414c2b84a0ae164188951441f4430d912a0961dc318924b85a88486f0760b23e892066254970ae12a2884a8622d816e3cc1b8fa0ac5b0d915c25c8188e1fe378238970de3185889517c610e90661bc3a4184330fc928378630be2082105607622c531543a41887101f3448990502e3e40aa2889708690818c4587d124188510c22b825c612546704924e2164b86704708217c1d86318419c551a4124348710510e22d81b86722a30819867154930588b912a14c108920522546c89306618c610631264844a862246444308cb12628819861206414318d23981bc8b0b610c41c7303919c1269281c8ce2a8711ac12e3986b05e10c2bc4b88e12c11c1783f16c2546389718c1048885324a378128950862f88586f0764542546319c4842186718479)
(br 53
(k 8 21 0x1b212c970488611028f83102a2385b89e12e13c4942e88e2683f04f07147c6708f84b25c40c551222f8458610f2244818388c106a4b8de06112e5e87918c19c1543097a0ac9504712e17444c238fa1441f85f0c319c1c44b8de2d84b84b89e12e22c6c85b1222f83891f19c378b20c512a809171170b607816c7312a1c42585f14425c1f84b89e3e8d204b0c68d92502e0ac3385d08b0fc06a6183f0961646d89e10722c9285d1bc770710de13c338b50ee2dc9300d04a0c446c1883d18e4582e83f0e22d83e8ce22e19c1988b09a24c9111f09e1bc1185b0d20f44892e02e19c2e8aa07e2443489317c57)
(br 52
(k 8 21 0xee1bc330ba07612c07c6f0a63c88b83b12a14c14c3789203610c5d10d24c288e60390de07c298f224c134730862383fc4a8271341c85108624c14c2185111c14c0f8470b21c4379222781246f0e6144178931540bc2889318e0a61042887113c10c4988e2d846c2985d0e227895093124218898b62f81f81d8471bc0ec288b61022549309517c6101795e1dc464308531242546391513c2f8c608603610c498911cc06c2189e0de2a81c87316c6508f89e4740b8930e20f21cc950b20922e47f8de1c22e8ce0530de18c91063184244318ce15446c4a85d0ce1c4244530911bc7301e9de2cc3782086513c6386116c570730a20ba0ac288ee0a616c2ba1a1e4144710ce1b619c2b8c60861941c8571649705718e10c16c3181103610c790319210f29685b0ca2780c449a4e45c318c206a10c6703525c7d)
(br 60
(k 8 17 0x21a398a61dc2dc218c704f08e10c77164314244e303542c2189519e1220b42084316440c1284312a3642088e2f82784d03f1dc2f8168f31cc5508103b95e4448b0a601e3986287717c218cb1744b4278678511222f82787e0b2174168410fa2387989603f1f4288411541049516c45c2c8cf0350b23e8cb0810913542087d12445c5d0a60fc17d1109507e33c488e23788291709e0fa1bc59086254670330e22ec218950550be85890a5203f0de888670e22c8cf25c13c2a89509712a11c1d81f89709a2a8e60aa25c4a85919e2f88b85d09e1c42c83b12a3788684305a204288b612a338c21960260945d8ee0fa25c310770fc8884a8cf10c0de2544b916308628cf08625422c6116c63)
x87_h44_2_31)))))))
(br 66
(br 69
(k 7 13 0x4788386d30c1943988f2f40c28f90748c4e85e85106742c0bc6d086062104388d60c214438a3e1924e85b1d414c2585b04e0bc23c3a88e0b61b87a8470fc4e82d89e09618c5f204082084750c609d1d4590721440ea649091844242485920457)
(br 43
x87_h44_2_32
x87_h44_2_39))
(br 64
(br 69
(k 8 21 0x488630fe1cc3786120a0f22e41e45ca461ac7282f83f8ae16c2c88e22e3981589605e0fc2787f11e35c1a88b8de3086313408223d171140c61bd1717a18a2386b10d4a40923785b47c1bc1b05b89a104511b40b21a81a89118416c4b1740de1842d8470826f90f11e1b4669211110e611c30a460921851f20a0de16c358730960922e82187f14d131231de23c591d40c21743989a0d42581a8c642c2083986f0ae07a0cc5d0a22c93a0ea44417c3f8da2741881f8e61741043686f12c7108e89d324699091f44144787521a41c8c89189113c2e8488591ac39c868631e44341887544c44c3a90547c65)
(br 62
(k 8 19 0x738f11a61ac14c6587b0d612c6d0788d31443a429839194348c207711e3288c8930722882886515c430489ce1944788e3241740747709623e35c328910d2308488a62d84885b09615c2985d8d31923b811d1f1b4490c916e1dc6989113c0d6184258530f62382f09e08e2b8648ee4e81dc370f61742bc5b10d07711c2993a24a0cc2d89d05311c610860ee0dc1d88f0a61744907b0ee16c4e89113c5902d84889e1247713a11c6f0d31920f62981789d04a0d42284ea0e378e612614c35814c1f84b08e4e8250ba05e0fc3b8621245b0928510ae4e85311e308788e30de398431d415c5785d01985115c178e60620f43f09e1bc71)
(br 58
(k 8 25 0x4ac1745784786f2063f99a02f0661343288f0fe208370720ec2883787f09a16c3f09511c0ac478ba18e2588a80d0260dc208a618c0b4268d63c8094cd0f22181e4208cb06a678168951dc2585d1242bc4944a81f85d2ed2d22a24a1744785321e12c318f231c23c4a8fe25a1442b87f1bc6102f84b0a21ac3187f48c198288288c28f82e86384d14c0745716c212588e919a378288908de0563c882368248318f208e174430da1fc3d42b11f0661e4288c2093334d30820f214c28a1e03311c0f84b05a3793a0678934248e88e09334c5792d16c0fc2989307c2543086614443c678f210947c1fc95025092208de0de16c9d0930b473)
(br 54
(k 8 15 0x39c1e8790dc0f4328908731445709e0c51aa8f8de0f107a8f85e06b2447482f0f212c4705309e0ca2b87b0de1220bc1cc6f06e13c510cd0a612c3d84f11c374698330923588a0e925211c358c50cb0d2318f21943546f17c0bc1c44f06e17c3f81e84b12223845c3186917c298471e45d03c92d0dc2f8128e70a63784f0530ba2382385d122184378ae31c1a411c299e61443588a17a18c6516c06e13c510488ba3c9090cf0ba0bc2785f16c0d64888e1bc0822e85f08a3746927404e1a48685d06a3c82e8a218e174308b61944249085b1bc8f)
x87_h44_2_48))))
(br 62
x87_h44_2_54
(br 73
x87_h44_2_59
(br 43
x87_h44_2_63
(br 61
x87_h44_2_66
(br 44
x87_h44_2_70
(br 71
(k 8 18 0xaa274218359221b619c2a8c613a0bc218858f21dc0a2458911ac5d09d23e2f47f02f0721ac2f80d8a243c1ac5d10b1a2174358f20770d63c8288ba4e8de024a4a4645d07318c2442289d1bc6103f8730de2482908b07318c2886f0fe4e8791940d64885d0f20c20e41743b93a2323c8de3683c88b8450e61fc4b8d72740ee4e87915409219c9d0822e8244670823784749d06b2442886f1942442444f1211746d1a415412c790c20c612c2886149c0f222c258aa0ca1545308b096308560661fc2583984b0762e8650c218c2dc2683b14c3fc51124256318ce1760c625d2b23e34847c25a5648c228958c60f22f8d60ce1ac3f80d84d0c69391f1b414c308670d21b4318dd04712e9285d08b0ce8983f8270da1ac318be0a219c2088b1949d0238971441c8610971a40ce12c490721843286944c1b44b869134771130c20230ee5a8614ac33c1786b1e40ac5f0510f21849d1bc75)
(br 58
x87_h44_2_74
x87_h44_2_77)))))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ ⟨he1, he2⟩ h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x4020000000000000000000 := by
    rw [show (0x4020000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 77)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true he2))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000003f80000000000000000000 := by
    rw [show (0x80000000000000003f80000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 83)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))) (single_fact (decide_eq_false (by rw [he1]; exact h01)))
  exact x87_h44_2 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2.result

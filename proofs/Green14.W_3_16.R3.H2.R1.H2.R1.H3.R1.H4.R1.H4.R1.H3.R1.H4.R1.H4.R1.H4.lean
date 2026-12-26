import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H4` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4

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
private theorem x87_h44_4_0 : ClosedState 86 238 (0x4010220000000000000000, 0x80000000000000003fe8000004000000000000) :=
(br 47
(k 6 14 0x5107a154394610ba05a10c3792a08430c1f84b05d18c450550950ba588ae14c6a84a837857184254510ba3b86585b0554443b84a8551cc891171ee36c8d)
(k 8 20 0xc4ef11e0ea3c8451220961dc378911345707911a4647683b92a11e1e43f8770c41bc3f89a10c6104307f1842cc6f0468de1e4350d51cc5503985509e23c468c211a2b86f144124288550ea298364188951541d45708a1240c4228c21ca28813c3787f15466841122268d607307610c610770fe1cc4f09622a1bc550a61447101e8710aa5b830c750c21042a92a0ea2284a84d0aa1c4510960a21843a8ae06b1342a8510c21c42b91a12a1a8b60b615c298610d90d61cc5503b9861843787f1341341351f0f41ac1cc3ba1e254512241be3a8350b60ea4a44d08a4081151f1b20c2224550478aa1243092a0a24681508d186124770770c22246189a0ae30c5b19c2465c8e10de33414444849154258289220aa1842891e3183b825a2e3ac1a8398eb1c40d4759e61e6218758c30c64644542786f154950f311a244510fb2245d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_1 : ClosedState 86 238 (0x4010220000000000000000, 0x80000000000000003fe0000004000000000000) :=
(br 75
(k 6 10 0xae3a91f0731e40f44784d18404a1e51f1441d44483c996134398aa0c6388258570711cc31877174174184630e21d45b)
x87_h44_4_0)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_2 : ClosedState 86 238 (0x4010220000000000000000, 0x80000000000000003fe0000000000000000000) :=
(br 50
(k 6 12 0x1ee42d1105f0ce13c3789a0ae17c33a3e09e17c3386316c24e4a91923e3b82b8670be1223788d1741c22444d02a16c8f00f84b09e17c5d09a408858f305d18c97)
x87_h44_4_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_3 : ClosedState 86 238 (0x4010420000000000000000, 0x80000000000000003fe0300000000000000000) :=
(br 46
(k 7 15 0xce21a1bc4386343c9282a819073184f512912a1bc4383e8430de184319ea3644909124a19c2588713409c1d8950920fe2586b1a47381fcc709e1bc770660aa12a3987f09e18c3b8d917c3744383f09e23c23c671251fc1fc490872445b)
(k 8 19 0x1ac6f8fd04a07c2180d0561240e22b84b0ca1441243283b1662f5150530ca1c51f0f70ca15c450530d21c4438ee0d623c378530ae4a8e60de0de1ac9101b04a15c358751cc550490aa1d44f0b50aa0aa4948786b48c43c928b54ac10c3da4e24439c6c8331246704f0a60a61bc7d0d607613c8f8aa242244358d224e12c4d1fc4944384f0ee1342b88787b23c0d6918950f623c6707d24a43c7f04d0ae1fc338921b621c1ac951a4064268571d45b0551760bc0ce5d87f0ae2487518c4040cc411ce36c19c4d02209109a208db1944a41d84f08a0c4268960de15c338431c41d47b0c72361ec3f8b60ce1ec2a8330ea318c204907a0c62a9220920642a8911fc2781e82309a2545b0910f630828861236104488e61b23843089119c5f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_4 : ClosedState 86 238 (0x4010020000400000000000, 0x80000000000000003fe4708002000000000000) :=
(br 48
(k 6 16 0x19c8c8971ca1ac47c7b83a0ec49c09026246134798330e212e8a88f07618810c6708e15c450510f230c4f0970e61a4388570b6114770230e61dc8b84d0960d48112720a0f42884b24c30c3b85b1261e475)
(k 8 22 0x1f8d21f44786b0c404e3788f0ae39809815c2703a3983125c42c848d30ec03a05e1ac0e872188b30910ec48c948663383984885612e06c1984319c4504b9b20561f80d8571a4378670f4364358598ef18e3984386b0de4883b12e2480e89118615c3284b8d91242989e12225c7385e82d12e13c488ce0f413c1e8de14c398689210861ac6915405615c711ca0cc908d109642c790124c522a3d4671150963c84d09e1cc8103384711e12d2b12b11e25c23d2500e21c570d61244ac728070921c83586713415c4f16c1023981183f1e43642a89e096268970cb0ae2d8ea0960b4348678248ae3983d07516c11c2587125c0741c85b19c771270ee12443821cb309a0ec910911542cc5e84388a2043b8ce0ee25c1d85513c21c5b0964989580918e24c1881485108224d290b718a11c244551141cc4884d20425c498310aa3a84f0391dc5f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_5 : ClosedState 86 238 (0x4010020000400000000000, 0x80000000000000003fe4708000000000000000) :=
(br 49
(k 5 9 0x10e16c4b824497092728598971e449c3c84b1223083742686f21c208499221f4670490be25c55)
x87_h44_4_4)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_6 : ClosedState 86 238 (0x4010020000000000000000, 0x80000000000000003fe4708003e00000000000) :=
(br 51
(k 7 17 0x4942784b8a61ce15c4907a0660b44b8570971f439891154268288530aa0ec9284909a3281d8248ae0e62887b11425c1e8450aa1344703d0f2134124651dc122204328923340a84d17a4781021fa3e39c15c551ea1346f03d09a09a3892707711e21c650aa4983b84d04d12607c4788a09211c1e8791f41343b85705a0f43b00e86f12e8787d1ec06c2682f15469)
(k 8 15 0x6f8370690fa1c43599a09a1c50f03708619810d1b06e9288f8810a21343e86b0c44942585309a0961ac388a21dc4243b8431d42441e9251949701d88112c4945704d0e22880f41a8d2238194690ae1447702b14c12c30c5708e14c7503b06212e1a44889a0d21f4488ae09a49c4887d11c288d63c83a87109a14c3b8650750a63c86f1222784a44b87707611425c4b1a425c1d84089a0f2278451ac09c4b83b08a2444987707d10c0ec228d6328498771bc4904503f0ae13c379220ea1c43e8690711443284f25c08e25c25a524941d8f212e0ea3587d0de2463486523c09e0ec790ae09e3284b9091ac49c4989703a114690de438aa10213c0e2115250921d4570de11e08a21c4798628812c1e87530c208aa2520ea0cc4f17a0ec2291f19409c0481d07603a2a8310ea24a12c4388a3481d42b092298938350570e28f8651dc73))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_7 : ClosedState 86 238 (0x4010020000000000000000, 0x80000000000000003fe4708003c00000000000) :=
(br 45
(k 8 20 0xf432a4a7685515c15c4707e13c114288811dc1943b87125c06e204278771e44d0194bb4844089207e13c2b8730ee25c7505711f0fa0ec9708e0fc278d623e10c2887d10215c3585521c334928570922dc2ec488ca12e13c7510e1221d42687d08e3592604e47c0bc3117a2041d8451270f2238228811243b8ce25242c1d44504547c2fc1f8871ac0ca928490ea2b84385704e1941947524c2e41a8763483483f0f61024383986712e09e328694ac2441e5251be19c3d84915c3582489a24c8f)
x87_h44_4_6)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_8 : ClosedState 86 238 (0x4010020000000000000000, 0x80000000000000003fe4708001c00000000000) :=
(br 49
(k 6 13 0x4b24e21c348478ca4883a8350ca4b84b9170ca13c3e8491027283e84b06a12e358638650f63a8f20930d21243d05717e23c451021e43e8ce1d61443d87d12306a348970f21d4244650973cc24c4b0911bc55)
x87_h44_4_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_9 : ClosedState 86 238 (0x4010020000000000000000, 0x80000000000000003fe4708000c00000000000) :=
(br 48
(k 8 19 0x2385712e0c43b82f52922a13c1044b8762a825c3507615c4509707709e15c90897114510530f6244388eb1860aa2887a1341224643589709a248ca07601a25c550c712e2680e84905a134510570f630c3d04912e3283719c12c2a92708212e1dc350ca09e0ec328d63c80f68b8651141783509a09a2490204e0c44084f09309a2283d84b126244651171ce1e50f23c10224c3d08a1443c83c86a09a114338570de2a84089323c6307904b19425c4508f12e1a80983108a2a86b0352047301544b996889210621dc1dc228d209e0ca5d89724c7504b86a1043888107517e124650791341023290f23c23c1b8571221cc2687a12e1443d8a60ca13413c4788a24c288d60372dc478571a45b)
x87_h44_4_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_10 : ClosedState 86 238 (0x4010020000000000000000, 0x80000000000000003fe4708000400000000000) :=
(br 47
(k 8 18 0xdc218730184fd05310c1b8f219c4d0790e61849487a0624a45503c90209c188ea0d6122408308510aa204e508124e122478ce1221842a8e62281382105a0cc2588c8c21222a8731270821348111710e204510930c21ac408ea2780d41e83e10c1b82889e0a22046712721e2281a8791cc3a8ee0432442447308713c2446719a3e8728550fa43c1d42a84d1023c91b11b1e2204910351841f46e8ce0fa1e42084d1440fc730190ce1344091e2d815427a4e2421548d8b60aa0ac9105b1b21e44885519c13c8f84524e2443b8e63280a67280f04719c1543a87d0e44506202410c4883107445c4f1171dc971070920f43288106509a1149103c8ca0ca268450ea4b84886515463)
x87_h44_4_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_11 : ClosedState 86 238 (0x4018004000000000000000, 0x80000000000000003fe00a8000100000000000) :=
(br 45
(k 6 12 0xda122858530248ae08c3383107a0921cc2b92246823d210d624c234754944049287b222244470571260ec178430d62243a8aa2161b42ec3586d13c71)
(k 8 19 0x8e1b448c238d60d61ec4b03d8d61544687113c2cc1d84f0f6298178d5246096298e611a3548282f04b0f6298918d6378298468d61b48082b8e22e40fc6f19c0869482f0ae24c389151a40ce1cd290359969182484f0d63789319413c12433873126948ea0d61bc3a8498498921d5290490f6445231dc0a61dc3a85744c5c84b0de47819c37893104398298930421cd2d246044188511210961b42b8533c42341bd2325a3591206d12412c8886915c3888092119c48c678651ac1b41d92911e444348de2221c4731110d61c4930c70ca1bc7549411a808f10720c42888086d1ac908928390570d6469220ac3244788e2020e43788d09e1d4448650ce10c550e22f8484b301fa52258234b317a35873044856298008310a23b81144b08d494969231940dc488e70e21222b926092104188711a45d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_12 : ClosedState 86 238 (0x4018004000000000000000, 0x80000000000000003fe00a8000000000000000) :=
(br 44
(k 6 16 0x1761ec3981280748412c3d8730762b8430b31b61cc3683b0724543d9262120dc928ea05e1742388d0be14c3d89e0ea3b8788530ee16c168949960ec2f91223e0c41f87b12116c3b8ce08a1943b8751a42248f)
x87_h44_4_11)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_13 : ClosedState 86 238 (0x4018004000000000000000, 0x80000000000000003fe0028000000000000000) :=
(br 67
(k 5 10 0x890220c4108511211ea40c5b0550ae7881b84f07a09e2a86d1c443c7b0eb1c608c1583308614c79)
x87_h44_4_12)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_14 : ClosedState 86 238 (0x4018000000000000000000, 0x80000000000000003fe002ff16000000000000) :=
(br 55
(k 8 17 0x468ba16c2b85102b83b06a0b48901ea520924481d8ae08c8d08b1262e8b202d1540bc59122144234488871746b0bd05a174468168438ba2345908d1ac4d0288551ea1f8e70d608c0b42589a0a21342a8910331162c86d16c8f05d1090d61542685d23c4485e8e50bb164358912345301e9121ac9485d11e1120f51702491e21d2502c91e21c551220b22448d17c2342e48909188922c048130762f82340983b17c3f08d1122d8234bd1342246d11524602608c571644989111e3080ae9496608c1d8458b20b20f43685504b1348f0591221545308b23467)
(k 8 17 0x498db17a4488b11a0aa1144688b1641262a80dc43a4e17e838ff08747c8908707611610c238aa18448c4f23408d154289124783084b1262688b85b0760891542b91621c2d421c5124c10c8d17449c2684391a23c22c469271745908d0a2174911ac12c4742383b1263845704b18422c4488fa2637c3080285111c23e4483116224c5d1ac12c5e9050490d60ac1d83f0962e82588e2c80ec2386b0c24489e08e0c42a8224871ac2c8449262d82d81646b0660ec2d91247822c8709624c0141285522422c5904d23c6702309607e134498aa05549415912298911b42242c88d08909a21c224590890891545d0bd0b213c2191a05d2244691e0ce488d601e0ac2a85708e21c458911b45f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_15 : ClosedState 86 238 (0x4018000000000000000000, 0x80000000000000003fe002ff14000000000000) :=
(br 49
(k 7 13 0x2288d1221742348f8d712224c4588908b22e2443088923c244478a63780784b0891541b89312221c6d05907a1544689124209322c478911b45f06d08a12c0d4890891543788f08b11e2e84489311e1745902a85d21c9111f122224188e72346b)
x87_h44_4_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_16 : ClosedState 86 238 (0x4018000000000000000000, 0x80000000000000003fe002ff10000000000000) :=
(br 50
(k 6 11 0x24c24c530761162345f02ca5a1f62a8659250761748f84d21c6b047030a3e24c2f9162446d03b0a61742f81185308618c8d1050ba21c8591611a10c488c224221c9303091a2442445d1ac6f01f85f0ae1346f05f2348f)
x87_h44_4_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_17 : ClosedState 86 238 (0x4018000000000000000000, 0x80000000000000003fe002ff00000000000000) :=
(br 52
(k 7 14 0x6e1261ac570b60aa3385984d14c1269388d1fe31811c450621642d8630ae2f811c5b0c61544982e81d0aa06e1544d08a3581a84d0aa2342e8a604e174498ca08e2345f0f507a114328551648705306618c1182d8be48416c154590c617c871b41b44985b22208c2cc278271ac1ac2e893164224468a60592249489310e2f865122378258b30b61220cc2585b0d61646f0da18c8f)
x87_h44_4_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_18 : ClosedState 86 238 (0x4018000000000000000000, 0x80000000000000003fe002fe00000000000000) :=
(br 56
(k 8 19 0x1442a85d03091a0bc2e8b237822c8711c48c2a88715c0ac7b8cf1050ba378218b215c4f0b308d23a4a4bb116154670bb0ae48842c8d09e0c4488468551222c8b60b90c24684592113422c5d0891a62a8910450ae1444889e05e174591ac4841889111a1642b88917c1541844489a1749308d0b60ae1040280f0461ac4d0d511217c6f0470be1ac2692224c24c488458910ac5d18c15c4388d09110c14c3b0be11a3182f8b61ee1bc229161163dc9319401303a19cb34a421c1e85f0ce244450890d624c310299122344885b0d6278268570d64ac498b21fe2341389318c690158911ac298298c207614c4f0b621e4584885b12622c670910b62bc4988918c15c278ff1222f87f8931946d)
x87_h44_4_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_19 : ClosedState 86 238 (0x4018000000000000000000, 0x80000000000000003fe002fc00000000000000) :=
(br 57
(k 8 20 0x8c1d89303507611c610451262485891105216c1d8da1541443185b0c224c2a86d08d15c2e8d51c40aa4485d0e20361848d1131d21c42e8ae071224948448c2368be08208e0ec1b45f0aa448b20e216407c5506a20e24c8f8da0aa0d422c6d17c2e80f85f2346b0890890da3182e8610da3785908933c7f8369aa478378930d60b23888f0870d60c2174cb0be9485e0e215c2346b06f1642f9221620d46a822c891243085904b07e1bc550910c223c2d8258d63685d08f87111c178458be1745704b07616c4584590d15c22c388d6468a607e23c4385b0e224c21c478d61262f88688722e0bc3086b2346503d0b20d6224f70e10d66688d12211a2447108911e2351106124c69)
x87_h44_4_18)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_20 : ClosedState 86 238 (0x4012000000080000000000, 0x80000000000000003fe8020018000000000000) :=
(br 45
(k 6 15 0x4509a23c2a8d60de4a8730730d62e81ad2d1221f4398da0fa23c3d83e9221b4650368ca11c6109511e3187106b0e21bc3687d0e64483e86d0ba0da328730911ac87)
(k 8 20 0x22c2a8408f62243e83e85907d14c4a87b116116448da0aa0da1f4df1ac1b40cc238fe0fe218e216a1642543d1120a61fc4a8da0da1643f8923789687d0a20bc4389e16a02c828c91130cc3e82907a07d1121acf5226288dd08912a0bc6f1cc0fa3983789e2264747f1dc1242687b0aa1bc2ec37831077144358810f63683587b13c8f0870b50d62a86d0661bc1b43d06f1cc0f44f06f22c5d0bf07612c4388b1ba07612c0f43e8be21c268ee0962046d07d1cc1fc3988b0662e8278270aa3586f8de052389220ee17c488590de14411c224511141684486d24e1043d07384a0cc278890821a87091d0660ee2882f8de22c95095116224398aa07f11c1988b0e60f43b8890de2e83d8368a21dc3791e308738bf0c21b42085507a0e63e8939220c246c4588e3183d87702b0861b48b08b0e22a8458330de2787b8b712a1c43b8c206a1dc5b84087713c379220912d46484f21c1543082b23c65))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_21 : ClosedState 86 238 (0x4012000000080000000000, 0x80000000000000003fe8020010000000000000) :=
(br 51
(k 6 11 0x6f1f21944a8388590ca0ca2e8458de598438910e61c42f03985e3b42e8d617a1223784505e298288650660721545b0de1843682a86d1fc8f03d0b623c63)
x87_h44_4_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_22 : ClosedState 86 238 (0x4012000000080000000000, 0x80000000000000003fe8020000000000000000) :=
(br 52
(k 6 13 0x23c6d06f13c2ec4a84b19c1124386516c3086b0af1f43887702f9de1dc7f0711121dc4a8671cc37c2685d1fe1b491)
x87_h44_4_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_23 : ClosedState 86 238 (0x4012000000100000000000, 0x80000000000000003fe9024800480000000000) :=
(br 50
(k 6 14 0xaa09e0de908fd18421c3d05510c0bc4388f08e398908871241ec3a88716c23c3d8da1ee13c4386d22c0e66f8c60f622c4382a91e3382a83d8870f469)
(k 8 20 0x4722c2492109505e1fc28843a4610e2a8e602f1cc298470be21c3f8d207f1241d85309e1ec458730399124a43d0a2368288d304911c0b46919c2d4144368e61be458d607a144908731c407a254278870d42883b0da3fc6a8154369160822f8511cc3843f88b0730fe22c6d1246f0449161fc2181883b1162a86d0371cc1cc908923a83f8710762043988b0d50761cc8908710222c3f84f07a2687512102f91221c2587320449038a0e1cc4583b1b45b02a8e622a2d8918690aa3385a8811fc09e8d8da4783985a84911c1c43d87a09e1fc2f8731b42042786b07622c388730ea1b417c8916c0f43988112a3fc3687523c0be9384492a07623c4d0da1d46f1842422047f06907a1c44087512a21c5b0871022242386f19c11c2d8e624e4582d83d18463))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_24 : ClosedState 86 238 (0x4012000000100000000000, 0x80000000000000003fe9024800080000000000) :=
(br 46
(k 4 7 0x22c3784f0e61ac1c43f9ca0e623c6d)
x87_h44_4_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_25 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe902ca03780000000000) :=
(br 39
(k 6 11 0x7b0de1d421c6d86f0ea57823c3d85f0891ac3a84790257a5a0bf1a69386a8ca21c21c328de4582a88f02a9123586904788e0cc750751163286f19c0f43a8330ca1123783588f1ec1ec5108f2046d)
(k 8 16 0x2b23a3d8690ca1bc4384786b1121ecaf0710d61243487510e0e2378379010f6384b54b4055474239091c41545a8510923783885f1341ec530448aa1346b03d8a63a8438938d62261d490893892378388470820e21e81f0861245f1941943a86b0a6409160950e24482988912a3a8490ca1121543291e05a124478d216a3f4388d62421246f03d96a19412c288650f448449204144388651c22c4408d10d612c8704909a1d4288550ca0ca1246f22c6701ac4d0a2194bf1ce07e29839d2d06e12c670578530f69683723c1ed0f0711160721d4458711025f86517c0f61b8448ce12a224328a617c2ec3285123c5508b08921e3388e8330ce2f82489512c870870aa1242f83d88f194288531bc12c2f88f07514c23c7b1a46d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_26 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe902c803780000000000) :=
(br 57
(k 7 12 0x17c2d4324951541542f89211217c2a8ea1b407b49c8f9121b4510751020ea918550da116204368a235810923066092238511942d46e80cc4f03e09c1784710e3286b1a41622a8890650d21b4448920472244a89e2561043a89517c1a42786d1446f0c910e17c1483d0ca11c71)
x87_h44_4_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_27 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe902c801780000000000) :=
(br 49
(k 7 12 0x1b96a22439c2251d0ff0f42886508f10e2542a8de1a46d0b92363541aa5f90f1b40d4368891d440817c4397e1bc368358aa329161161944383a8da2044846f13c08a4485892a1c44782386f0ea328388d23984a88f0ea0ea348378512240f42286911c2544789a1c467)
x87_h44_4_26)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_28 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe902c800780000000000) :=
(br 48
(k 7 17 0x10c448be11e2785311d0a20cc1e85309a3d80b44a84723e5a8d60d62548b0c62421ec4588f19417c2243709e06e17c8f1b436c5d8430d60da3d8d20ce11c478478be2541980f8471ac1ec651cc49c22c2988e0a6198908530e622c651d43dc2385f0aa1ac328950951cc254670ea0761b48f08f162318de11f0ea918cf22a22a3683291f1cc71)
x87_h44_4_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_29 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe9024800780000000000) :=
(br 63
(k 7 16 0x2041883d0da124204bf0478da1d4550550da2786f06e86d17c1548f19c0543a8438754741e86f18c1d41d4630f61bc0c4378da29822c3d8be1021b48f08111c4d01e86d17e478d20d219c2e423a3a44c38c6f1c44740ea2f85506a2044588e0be1ec3d0661161ec1e89a07a0cc3d8a61921d44a8e21bc61)
x87_h44_4_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_30 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe9024800380000000000) :=
(br 46
(k 7 14 0xd21ac0ea10cb54b4388890b5242194358d91121122546f19c25610d1d0ca12a379160670d6408690e20ce14c751160ea2546f184224378b108f1a44f014a3a0f42883308f0be14c6f08f1a46d1230da20423d1d0550d213cbf05f0862383d0de3f81943886b1a473)
x87_h44_4_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_31 : ClosedState 86 238 (0x4012000000000000000000, 0x80000000000000003fe9024800180000000000) :=
(br 45
(k 8 21 0x4a9020aa1347b0550921144784d19c1023d8a208914c1d85b89a1022786703b1122f87f06a3a83a84d11e2246b03d88f2545b87f1a424e22c4083e0ec1a8690811ac2044f0750f63388f1941141d83d09a14c23c2384f1944584a8811123582084d0a617c7b0d20a62547508f0a610414c4d1fc610510953842548f85f0d60d41d84091e4482543711e1a4610e906a258da0950a24484a8d21b43f875017c893dc611bc22a5c88111211239c37876144368d51c41a41d43388f4b48c8338af374254448af11e1b83d0de1021b43888b1442584088f1945d08f12317c2082f03711c1840284106a358769121c44ac3a8610e23281784109e0ec6f1cc12a134810de1b448c288e606d49c3983519436c6904f1741542e86d0e61022389607311c1581c8aa4490e0ea1fc368890670c21a44486d23c2bc178de11239823d270da2541d82f14423c4d1271161d48e8ca06d2bc288731c463)
x87_h44_4_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_32 : ClosedState 86 238 (0x4010300000000000000000, 0x80000000000000003fea020220000000000000) :=
(br 55
(k 6 11 0x1e61e61b81192748c168578371044b45e85e8da1dc4b0570ba12c16a261ae41416c2ba2617a1dc4b25412a389250ba096318a21be45c1382d1021b4318710ba2545f)
(k 8 23 0x1589603908a1243f92a0fc1a87b10205e2047516c1b41d45b15412a2d89e14407b134888cb0b63a87f06388f16c6d0cb1dc590238da16c408510b21ec531130a21648488104d0ea2d8078371b41ec47851154570b70a60771442989a08e2fc55023a4e279090b63882984f11e15c14c2d84b1b413c2985b1c443c0c82d1dc0ac3b8a22e82184b43b98636c9507f0951ec1ec771342f42d83d89a258f30710ee8b85717c15c3d83304b0668491d02b0aa1ec5111d11c0d42b8b63082187b06607c10c17c1f21e0549180149c48c2a90f1442fc4a88f0a230c5b0b901e0da258370be238c610911e1ed0303d92a17436a3e21214c478470a26c85b05f0ea0641b84b05a1ec2885b1dc4242a91d0952fc1ec7582d11e2885b13447c2a8ae16467))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_33 : ClosedState 86 238 (0x4010300000000000000000, 0x80000000000000003fea020020000000000000) :=
(br 57
(k 6 11 0x1ea4e0cc1481850911c49c5108f1540fc9387512d07e3691112a08c658de06a254298510ea1b41b8630aa2b81183108e1dc59)
x87_h44_4_32)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_34 : ClosedState 86 238 (0x4010300000000000000000, 0x80000000000000003fea020000000000000000) :=
(br 53
(k 6 16 0x3303911c3185703e16c6d05a03a09c2b88a45c11c2d8510ae2a82d81695e23c378ea06d2dc7b92a12a1dc1bc4941c068578c30be3ac5d)
x87_h44_4_33)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_35 : ClosedState 86 238 (0x4010200000100000000000, 0x80000000000000003fea120800000000000000) :=
(br 45
(k 6 13 0x4a95e43c8e92d02a1ee4945b8070d600d3ac371d42544704715e2281b86d0ce2f814c750c217c318670d60d63283f86b1bc184358e24684086f0f61b48586523c0fe4741684508e4a8650be1ac87)
(k 8 17 0x2aa5217c7091d0fe1ac4a81c4950da1d43288706615c3d83085f10e2442a91a658788cd10f1840760f42e8470864a8fe07218c1788715444c318ea05e1ac6d03f9220d6308178871548d06f12a434184368ae4944387b0e207a1741986521615c4687b18c194752bd110659112dc1984b0f612a0bc8707122e3181985111a19c6b0368511ac488ae0ae2545f0c410e658278af3f41581b8951d411a1d81f06a1446f0c706e2544684718c3380f83d12a2342386718418c338248de2e81e8450aa01a1a89517c0dc338d605e1ac968da0410be425231222b87e09e0c41b85507f15c204630be11a3085980b0be1446f0ce0911ba948408a210c710bf0ce3585788882f1d46581b89114442c2f8de1c46d07511a1bc238570ce3d82a819cbf2544742f8da45c1548d08d1bc871342dc3289504a8550ea194378568884a830891056888af1348f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_36 : ClosedState 86 238 (0x4010200000100000000000, 0x80000000000000003fea120000000000000000) :=
(br 59
(k 6 15 0x6b8531da0f445c468350b63f8488870de2b8588ed07108616c7f1341fc5788a11a45c368d61ee43c1f86f23c0ac248cd05a0d6378ba09215c398be06f0941a83790f1d48b84889a308368430d632867)
x87_h44_4_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_37 : ClosedState 86 238 (0x4010200040000000000000, 0x80000000000000003fea120c00100000000000) :=
(br 57
(k 5 11 0xb7087194184178430aa15c2e92a0f61944a8a61862f81c4af12a17c6b06105e10c8f)
(k 8 21 0x5f89a0747b09610e2e85b12319a16c8789118c578b70470238f60dc4d0aa17407e8e85d08e3746300d16c950470491de2fc178960723185b023976218ca07b10c2681b92a0fc5303f10f1221548711d0862442a89a24630c218ca0ca4a8be05e1940fc530530c64a85f1840471252d0474941c4918191221223285521c0e25f8af17c4a8d601b04a0bc952460722446b1150862444d0319a24641987b194122268650be16c6123c36426821c710551951f0871227781ca1e055096244b721618c5312a1862545f06523c6701192a23c0543ca1e12b0f414a460714747982f07614c3c88f0cc43c2985f11e2544706734c2e49381505f0f623c2909510e238aa3f84789088f1345d8b1095102244478c209518c308be1fc6f05b2460aa4a82a83723c09a329220de1540c89117c2441f84d12a42c530870aa41c4885f12a3586c89519c57))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_38 : ClosedState 86 238 (0x4010200000000000000000, 0x80000000000000003fea920e60900000000000) :=
(br 50
(k 8 17 0x8d1042483705e2581ec4089a2382543d89a2d83d88110c0962487b14c1444a8430f22044f03310e24411c1584f48c245170470b63c81d85305e11c2d84d1ec1ec9511a2b80b64389611c1c8430a613c2b8ba04d2d40c87e8b504f10e2544d0f410c8b88982f15c2682388d21c5502a89a4b4491223781c82f0b615c3d86f0bf11a16c4882388d12213c710439f21446f0f6268ce1021249184f1f638407a438471ec3c85b0951bc09a908e91541442192223e2446f88d15c630388aa2044a82382705e258888ae14c1025d8951da2786702f0ce31c7b0471e4226254e516c61)
(k 8 15 0x861fc4b22615c79051046a2a0fe918aa0aa144571bc0d42383c8a21341e46f0ae3182882342589a11c378aa3381fc6f0c62e848c6f07916c1bc1e45b12c10c3f8ae36c1e4208c619c610610ba18c338d712a10e0c23f85d08a35c4688982f1d61e45504386f11a8a8eb254c7011c4d0723181184705e254670471fc41c3d8c21e211c5d02f12919c6a89116c1f08704f05e19c2544b15408c2387e1b22d8589211bc3540a8250251144d1442445c85111a0aa2786c84719c19c4885516c1144681d12a35461037a2a3ac5d0ec49c258670b613c1346303f85610c2584f0b62e90238821c1d8330a23742b0491e41345e85b0390962a88d087144670ae0f23cc07cdb0ae3088a8e31222546306104509a389021ec53))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_39 : ClosedState 86 238 (0x4010200000000000000000, 0x80000000000000003fea920e60100000000000) :=
(br 47
(k 8 17 0x11c3f8124470963c83647b0f20f24744711d18c8d08e83d08e3f84a8720bc08e4383f10c7104d03e0ec2a87c81f1c4249220721e42384d05e244218ca24636c8b81b0862461944d2043cc4086524645c1c83d91d1e648c3288d1342f49692a37830c408551fc1783f07208d09e4387f0871544d19c1028b83f0de06a1143d8550fe2682a87f2342443d849194338378db0ce1fc951843941fc870ce1224086512a12a378ba12a0d49181ed2d1ca3f48d12206a308670e21944083088d0e2254408de0654744a84321c5b0134288310c23d88148c48c3292222e2540844d1bc57)
x87_h44_4_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_40 : ClosedState 86 238 (0x4010200000000000000000, 0x80000000000000003fea120e60100000000000) :=
(br 71
(k 7 11 0xfe14c2b82544916c3d83c8550b60f24885d17c49c268950951544444a8ba3783c87b02b4442d8104258f21fc3d89a1bc6104d1222542e8288951842542e84d0c2378c606f12a2e8510aa1346c86119c0ac11c4885b1e43782586345c3388585b1ec65)
x87_h44_4_39)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_41 : ClosedState 86 238 (0x4010200000000000000000, 0x80000000000000003fea120c60100000000000) :=
(br 57
(k 7 14 0x11c3384518421843d0910e334199230430c22383386110e4882386505e13c4385d15471011c5515c328088ba0de0cc338210c63082e8864a89189505e246254488ae1228b84312912a45c6117c47c21c258e20fc2f86501fa522b8950f62982bc650aa174218255111848f)
x87_h44_4_40)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_42 : ClosedState 86 238 (0x4010200000000000000000, 0x80000000000000003fea120c40100000000000) :=
(br 53
(k 8 21 0x24621c09111c510de1fc1444f0a64685791f11a13c2dc238fe11a1e46f05111a4389a11a0e44384888d10e1245108d0ec5505110245c2484f09a1544503710e0ec75875819076144491023745d02a846a226d8f322e11a9189108109a1c42e88d1bc5f05d1aa0820ec288aa2346109389113447c268aa1146f85d12323a468c61ee37c2f8af10e1c4334898391bc268378ba11a1d62883b154950611e630c244631be0b61242a90e06e468144c311a2783189509a42c6f19421c4085512a05121c618ca13410e2451f17a254818ba0a230c8d19c1a6254489861941982a8331229185e8410be2441b06542c2d42d8611bc2dc6323c0aa2044890e49430c67067102278154872542bc5f09523c2445d1cc06e3287912a1341cc198ba1544689111f19c19c4689e08d2445f0488ca16c3c85512a1222e88d09a3784a8d10f21942e8110824784888f18c57)
x87_h44_4_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_43 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22f970000000000000) :=
(br 50
(k 7 14 0x2f03615c268318531bc910af0b22441781782205e0d8e60de4841783909a248488468c614c1583309a25606c731542423983516c05e23c4a85511a244730174b34a44784d11a08c4b056122122268e70ec2442683d23e234530fb09649c468b63383844089119c5f)
(k 8 18 0x4a84489107312a13c449023182082f0760494844890212a244510168330e64a8510912341282888a2c810c2488f18c1d88d08d16448848896268ce12a424134469860b2234234511cc09a254468ce318a609a234204e30a21cc2782240f83d08a144408ce13c4907307318c9115c07a2c85d89a234102448590a61344905909a288911bc2520ec9511e1344a41d8b212c44c5312221e19a238468a61647306783f09a4a86d8bb23c23453122378aa0890a2164094550ae3984a84487a11e2544d11a0b22a8de11e234268552440551041d88d22423c1d84791a2c8478b11e211e2c891134298ce2d84784f02f23208c208478b20c64482b0961f64a8ce07a2544885309e3784a84112211e378aa11202691e08d150722446709509a14c6f16c2542b8591cc5d02d8891bc12c12c40a524641985308112a2d89119c5f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_44 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22f870000000000000) :=
(br 56
(k 6 10 0x12721e12a09a5d8430f40c817863102188ce03e0bc1280da4213418c430ae4887d80703a07a878cd06621e238911cc10c2988a82d0ae448288890ae2581785d1cc55)
x87_h44_4_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_45 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22f830000000000000) :=
(br 54
(k 8 17 0x664640cc2189e1221223284311e2464a8551123180ec0c85521e908331220ac688ce121124570910494a4888488c60c62444712c08c2a80b0521941d82a91e11e3541d92a1d2254154488962388e823076112238b22d8318258630b61548902b1c42385f92a09613c590ae2e8278470632442185b02184b2c42d89119c5f04089118c17c2682f8c60ed210331544a8318671be2ec4889612a17c2c84d0721545b1bc2ec11c47a1e244178570860c4194af10f15473)
x87_h44_4_44)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_46 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22f030000000000000) :=
(br 59
(k 6 11 0x15c630a64883112b04a06c17857057244731290570b23985310c2442684484f15c218920360e4268969220922b8310862d82447300d12c1884311916c6d)
x87_h44_4_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_47 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22f010000000000000) :=
(br 53
(k 7 14 0x1b84315e0e2174918cd1220dc7303891f12a1981501f0561cc218a22121cc6502f0e6238838652446d0150a211c49c2e9221223985a8911944a89204a0a2228288ba0a20544d12a1221246c8ca0b22548d19c254254eb19e15c234678ca12a1bc8f0cf11a15c4791223e234478e62a82e8550ca05611c2a8da1643b43b92a06d49c7d85d0952246702389548c2c82d082154730772442248d05a88f11a2446717c5b)
x87_h44_4_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_48 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22f000000000000000) :=
(br 52
(k 8 18 0x3342c8311cc21a1781b06315e3584d2442449690915e1e82788d0d62e4928950911bc5b8270411744301d8ca23c448430d61741ac6f04499a2442b04888918c358730345501b022134358430d111e11a318aa248358af046a420842c8450ba0f48908915417c4316c0ec478950378951cc1d91204412a398361340de1c5211c23444308d09a0de2a8a608a0542688d0aa3184785f09a4884791d08214c2f8b633823c730b100e044178760e64845909a0561122a88604722413c951223182a89511e11c154590862d8338be3680bc359223641bc4303d05e10c490731b47705f09e1a2484358920ba254398670da2d8738510661242687115418c3883324457)
x87_h44_4_47)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_49 : ClosedState 86 238 (0x4010080000000000000000, 0x80000000000000003fea22d000000000000000) :=
(br 61
(k 7 15 0x9e2f92211a164234488a2194730731221b8888af25a0be648150723b4488388962a82c86909a25412c478630722a8860a21644a86512712a10c6908f12a2a91b04108e164328531cc1549116c05e0ec94851254224228950460bc5908909a104288690b22445f0ca3381542286512a3392d15e3581c49506a05647847055122358650390e23b82a86516423c158650ee11c1c8b615c6d)
x87_h44_4_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_50 : ClosedState 86 238 (0x4010000000080000000000, 0x80000000000000003feaba0820000000000000) :=
(br 61
(k 7 15 0x12125a2423a83a8ca0ea2c8530208471e42046107a2520c41d84108a18c1e8aa2f82f8908e604e2045b09e1b47d0610612bc14c790da8e82c8ce0f20946c8670aa1b43bc369760790ce5f84f0be0e619c278550be59a424a816c3c86f1c411a3a8b21044b413c591341d8470a60f21c44a84100d154238be3f8048468820e21547f0811e491)
(k 8 15 0x1210a64a41e43e8951d44941c43e82c8710da25a4205919c1c436a42298619212547f0791f62044885981b01d08a13c208fe12c7d07d0cb0d2204af1220fa234348af4b40cc238fe388698510661bc1788288e14c488691643e4298468811a21e52907f484951cc05e11c730d208a13c7f0c91023c41fc8d1d416e3f8b300e0cc3983fa4a3884b4730dd0860d47f2540fa3f8ce09506a3f929134328b60ea0d21f40ec48a420cc218fe0fe4a40cc168951643884107f11a1b44a8aa2447317c18e3fcb30710d21644089112a12a08e4695e9481d8370e6104234398fa24e0f44687912a2445f0a61342c44742985f254591fc63))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_51 : ClosedState 86 238 (0x4010000000080000000000, 0x80000000000000003feaba0800000000000000) :=
(br 53
(k 5 9 0x1d87d1220de1543684f08d0a21e46708d0fa154911ec17c3387512a2044884a8812bc12a204b34b473)
x87_h44_4_50)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_52 : ClosedState 86 238 (0x4010000000080000000000, 0x80000000000000003feaba0000000000000000) :=
(br 59
(k 7 12 0x3ca5a2cc9281a47908d13c4086104089648a5207e204488690e106a092278694b40d25987d2222dd251cc474308790da494254732522d81e45b0621243089109103508a5b8af0fe3a44a8e63183484b0591b41e43e8b604a95e968790da2784087912a164730492446b05b1220be2442d84885b0da0f4b34b47b)
x87_h44_4_51)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_53 : ClosedState 86 238 (0x4010000000080000000000, 0x80000000000000003fea3a0000000000000000) :=
(br 71
(k 8 18 0x254750ee0961043d8f20f60663a8248ba2783c90903313c298d20691e46b0bd07b0e410c1989513c6d0368752e41ec3692a2a81443ca524240a4288820ec198198511ac670238331e41342587d19c368551941e4908de09604948c7f83b1ac1487b2441bc9087d06612a2047f04a8f610c198aa16645c910911ac368be0510de5c82284f0de2083a85f0aa1bc474278550de2442b1ec6104105212c8587b0aa1943483d8430664a83c8910aa1a43086d12a378134b91a20cc6b16c1fc298888c206f484671290ea0cc2783b1b44881886104f0da158911ec244278d62c84a87f1620da5f8910591ac63)
x87_h44_4_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_54 : ClosedState 86 238 (0x4010000000080000000000, 0x80000000000000003fea2a0000000000000000) :=
(br 68
(k 7 20 0x24a1e218424a520fb08e02c0d82b12a9481a5111dc7087f12d06211c1b4770d2258e604b12a3987f14c0460bc7319c0923987f0ce2d83b8c609216c1442485b4b408e3684f0b63b8d601847707619cb34a406d102254b34a43f8e614c0494b4af0fe1a4398b61ac6f04542da5a3a8f90fe17c7b03d8631fc1fc670b10d61ec5504916c2225a87f1b42d43684f1848f)
x87_h44_4_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_55 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2b1981680000000000) :=
(br 49
(k 6 11 0x1642497212c478890088954b43388916a0f89081d4d92422f8908f610c39a4e1fe1f43d06611e2fc19819cb90663e88a8370623145a895474124478731a48d)
(k 8 17 0x890f6254069211540a41ec471641642583312449c6680a81f1543e847047076114278591246b04707a07a2342783909510c238aa03b0861cc2902a0f42388d0722c82187308f2341c86b0961647d17c3144a84b0a610c13c1d83308e40c6b13408e0cc6b03307a11c3984f0fc2981e8150950cc1b84488e1f44b07d03b05e11c550a613c2686a8ff17c4048f11435c1b8471ec6d01503e11c3984307616a0ec7b0d10da05e398410590ec2187b0430e6238aa0d107e12c5908a0ec1645d92a1ec5304706627848c968f610c3444b0a626811c2c87331c0644692a0520cc238da2f8ea24211c17c2487a0cc4b42387307610c3591a06610c2d47b08a0f636a3a0e648488a4a3481e84b2320aa1d42086d08a0bc1d84681507a268471230be254591ec164208228594641d425a42298430450b21042484d01f1543e82a84d1b2468471ac67))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_56 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2b0981680000000000) :=
(br 60
(k 6 12 0x1342783a92a12a12c1d83317c23c4a8ce1f42184a8c625618c3d8a62561348b89509e18c6b0530c610c1246b22225525)
x87_h44_4_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_57 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2a0981680000000000) :=
(br 64
(k 7 12 0xd642423c7908917e12c4788e12a12a318890228f606d0f08939d271130661d42383109a04617c6d07a19218c7348c0861cd2721202c1e8330f29282484489511c2245f06b1643a82683114c484198490620963387918d1d)
x87_h44_4_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_58 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2a0181680000000000) :=
(br 59
(k 6 12 0x368690794443384303ca5a49c3e8478d209a44c4689548c334279270f2928d60f234c3ac2681f8da2043e8d62981483a8330529691b0ce0d61f48d24e0f43c8c60531b4248810be18c3d4318b21a473)
x87_h44_4_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_59 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2a0180680000000000) :=
(br 48
(k 7 12 0x12a9181c8450f61042597e47418c3987187b4243d06b06b44c3183185e0c61cc9288a19812a3a85f1122583304b23a3585309a2380f6478ea0f423c5502a8961041d92a0960cc1d89a18c33c3d8a60c63b8f20a623c7586b00d1cc17c3581f0668e83591d0c60cc6906b11c8d)
x87_h44_4_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_60 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2a0180480000000000) :=
(br 45
(k 8 18 0xf623a0bc3508e0ec0e70aa11a460463741d8732542083d88e0421e41d84f0d45f03a86109e18c1d8432544846284a8ea11a1ec6117c1542583911a0f43516416e918351de3b83982045f06a618698661ec5309091a15409c198392546b0b71ce1144683d8c21a438c550951643191e06a0760d49501c91e11c1d8671641782288d1ac2987e00d84908a618e7254858138950d4258738c64483b84a85f09e1dc5907b0ee40831d1911a3083b8f20f61141984b0c612a12c6708e4486b06111a2243d8a612a3bc4484b0c62a818c3d92a42c17c278771647511e2681985504e09219c358730ee228198891a409c2c8331d41f89187711e354928c612c7d)
x87_h44_4_59)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_61 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003feb2a0180080000000000) :=
(br 46
(k 7 17 0x1090922044782488111e4a82d0250921b44a84716423c4f08986618617c8d08211a2a81508d16a348471ac1622ec728410ac530198471ac298862462044789191502a23c18481086938308332341e8c60660a44683d0d31a47302796a1cc698c908f0cc10c471d4344318771ca0e61481f12311e1983588e3e84785308618c790028c905248c4a83b91a0d62544d07214c12c8f3ac0a65e8e90d67c8358630a62187390b11e0cc3184b2245b)
x87_h44_4_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_62 : ClosedState 86 238 (0x4010008000000000000000, 0x80000000000000003fea2a0180080000000000) :=
(br 72
(k 7 18 0x8223a49c5909e2042a84089235810c3d8f23fc4688f18c4941c87d23a08e1e48f06610c11c4b07b14c154629171ac3b8be0720f44084509a0fa2985507b0be1f45908d1023583e8631021343b91e2d89088f24a12c23d1d1da0861dc5f1a41a62046b1c60ec0642f8a610c2d83c8c61ec6704787a0962386708f1541ac330b62343641d85925a1dc338be3082d85322a18c18c298be1ac5d0470b601a69806a1210c73)
x87_h44_4_61)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_63 : ClosedState 86 238 (0x4010000800000000000000, 0x80000000000000003fef2aa000080000000000) :=
(br 45
(k 7 16 0x224491ca0f423c4086b0de5a82686b0de0de2dc4795e9381bc258fa06606c3791e3685b88906a12c478e606b1243783904b0861bc6d0521c40dc2589a204790e71120752bc3684b1f4468388f21ce4784688f096268ce1190a69582f0ea2041d44d0af05e4481f51f1e61bc6b1741c4038391020bc26875059234448be09a2241bc8f06b1023c8c223e10c4087d06e112204730811e4630af0962043c84087318c1ac3991e23465)
(k 8 15 0xcf1021123587d0639e21e20a64487d0b51b247a521020f4468311b20460dc3488d1246312702252713c3296a358ce028871102218c34a42322883711e2044b12914c2c46307d0d213c7e84d0cd0d20ec26a5a07d145250690de478d63c8043404688f12cd2903e9664448c8960f221617c3e84b4a4530b115e08c4783ea3e0f223c2889e11e364651ac6d0219121ac17c1947d1110e244a5219e06c2185a8cd1ad2507125a4944946b1e40e21e51f18e1f4219020861624483522e0d2328eb0b10d21f52323c318e603796a358430a61cc0dc398c601b05e3983b0a618c404430670de359120351741e81982f07610c3889a194790731620e4408630d610c4483586d086278650de478c20490621ac6d0224f1062318248a610c3346b19c19c1b89486306e4482186323c2f8c21a648c3e83e91e1a4238651cc59))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_64 : ClosedState 86 238 (0x4010000800000000000000, 0x80000000000000003feb2aa000080000000000) :=
(br 74
(k 6 10 0x6686f0f216c3886686b0c61e43796e0f21621d4318ce23232c2184486d1ac319112bd2506b0e616c3191123c1b43c8670670ea4b44488f16d1d)
x87_h44_4_63)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_65 : ClosedState 86 238 (0x4010000800000000000000, 0x80000000000000003fea2aa000080000000000) :=
(br 72
(k 8 19 0x2284908e2343485103911a21966948338390e21a43686d84d1021c40bc1c986948960ec1c4368348430da2046da52298898450e216e9482592323c178e605a2343688f2223b41d8628651346b07b86d4ac40c4088606c0968188123c1789686f11e3583284b1021144d16c0941785b086086598af0b123c12c2189a11e0e43288d1ac5907308611e628ed1b209a2346b18c0a219461a5204d1246b0760d6298205291aa23c5b08f0ce07c7302389a16c3586f18c6106908610206c378b601c86d2cd2912c08d0e212cb34a45303096e3981cc5918c5f)
x87_h44_4_64)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_66 : ClosedState 86 238 (0x4010000800000000000000, 0x80000000000000003fea2a8000080000000000) :=
(br 61
(k 6 10 0x11a1bc25a2f90f24442c3187d1664a4670b50ea0ca39c3789549c204948ce09a488b60e23b41d46312919c6101783909a1848f1660861842d8951d46d)
x87_h44_4_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_67 : ClosedState 86 238 (0x4010000200000000000000, 0x80000000000000003feb3aa800080000000000) :=
(br 74
(k 7 13 0xcc2582f0d6478af047a5a3a82e84b07a19423c8d0ea618f302191e2bc11e368251d423c611bc0861b48f08f1bc1bc4f02f0862f86718c17610d210c30aa0fc3786344411e908c207e18c7108f25a358f20ea13c3186f1f24a481)
(k 8 17 0x2f0531742182582589e0cc318ca0691942e8431443089582f21a33c218611640bc308da04547c278650da164308d606618c18d2316c3e4128af0af4a43bc2f81b05e4783e43684a06c35a4a3e83786786b08f0d68f84e0241ee12c8f15e3644505f12923e968588d923c1d03651f096478710c4104358760860cc2082f0ca1c5150ed16216c0d83e8860bc3589e17638c4784318c0de17d2911e1ac318c24682383497244c3792b0b30ce3e81143191e1ac9485323418c2c86d17c1b208c8f0591f43186d494750378671212bc3dc8f028966174714a41ac2da3e25223c1983b07423c310089863cc198798d619a16c378478821f44b02d8af4a47113c47c631e41aa598094f94a481))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_68 : ClosedState 86 238 (0x4010000200000000000000, 0x80000000000000003feb2aa800080000000000) :=
(br 68
(k 7 12 0x14c2281d8e20e22044705312a2d83788d17c3fc2f8951ac0fc384ff20a4440fc6b0ce08e254408de598238810e212a1d46704705e13c0bc2391a1a43381248d1bcaf4a40769081582f4440d8199c20667d8219210c625819cbb086288610b60da0cc2c85b1ac8f)
x87_h44_4_67)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_69 : ClosedState 86 238 (0x4010000200000000000000, 0x80000000000000003fea2aa800080000000000) :=
(br 72
(k 5 10 0x6b096338469031de2785f0c609225610cb906d44c178dd0be0b21b46b0671848f)
x87_h44_4_68)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_70 : ClosedState 86 238 (0x4010000200000000000000, 0x80000000000000003fea2a8800080000000000) :=
(br 61
(k 8 22 0x3a82087904b08a1442b2264780d21591e0944705e0dc1d40685313c48c409761029082a83b1021f43284719c11e0ec5109e154298651bc4b41784711e1d4298651b40f24786508f104298711841d45d83185505610c8f242040966948ce4a82982f02f2cc5d8348ce11c0f40f44a8560cc2391e2c83291f0ea14c1784711e2d8958d9206434178c508f2249684a8631763a8948388b22046117c23c1d4b506f0f41882386f0be14c478f204e11c908671544844790d1848d02f83785645c8f2420cc91)
x87_h44_4_69)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_71 : ClosedState 86 238 (0x4010002000000000000000, 0x80000000000000003fee3a8a80080000000000) :=
(br 44
(k 7 13 0x2442444f05e05313c178b607520a2782f1b43bc1c9130450ca4085b0d22462d44d19c0044888e0aa11c778911021948985b12d04d16c138910da11c2b23c1020ec479220f423c3104d0b64b4468ce2f80765784f4b48291505e4740f42d8710762345f04d1762bc670650b62348f18449c2045b12211e2f8488af1842381d84d19c63)
(k 8 18 0x14c3283287103a0f4358be07a1686589a0be12c298631d44544785f0862383e8530ca0dc0ac3c91e11c1ac0d92907625a228370c62f8aa08f2bc1020cc2895e0f52d08e0be1543185305f0ea3581d8e20aa258811e44f03591d0a61f89692106b1ba0ec7117c1541547915e1a40ec228810c60be2883d0ca1591e0d60711e45f0408f21d40591e05517c358a2278c20530fa1f81541c8610ac2686523c238878688ea2780e52d11e23a23c8117c5b03705e0fa19409c1b8c70ac8f03287923c4707505e14c4f1b40da4781842991e8784f04d0551841d89387d0763588105e14c11c3887d0aa8e8be4882785f10d07e3452d0d70ca1ac2d85503d22a16c968430aa1591e0751221ba424680ec7501e8750c29492d01b0722a88d0814745f0510c21543c82fa5a0fa9082a82d0763a8d605e1843e86b1042382884711a11a1d42a84f17c4d01d8ea0aa0ec5f19467))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_72 : ClosedState 86 238 (0x4010002000000000000000, 0x80000000000000003fee2a8a80080000000000) :=
(br 68
(k 6 11 0x468710b504749c5501b84d4b41783a89e11c2f81342b23c5b11d12722e02c0f85111a4784784d0aa2f8c22462ec1b83b0be16c16c2fa4218c2f43083f0b69483a8b513467)
x87_h44_4_71)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_73 : ClosedState 86 238 (0x4010002000000000000000, 0x80000000000000003fea2a8a80080000000000) :=
(br 74
(k 5 7 0x2f84f06309e2420d6478f29388e89186923c5b05f1661ac1552919c2464788689e19c6d)
x87_h44_4_72)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_74 : ClosedState 86 238 (0x4010000000000000000000, 0x80000000000000003fea2aaa80180000000000) :=
(br 45
(k 6 10 0x1b07e12a39c331e42024952b06610c7d03f20411a1acdb22402613c790fa2044b0950890ce254e31b623463)
(k 8 17 0xf207e1d4468451941a206c268f2244691122044349091f17a244268268ca10c448da17412a36c750da224408c20721d44482051908d0f22042088909c47c5e86906c1f4448810da2443314c1e44682345306c0f21b4488a6198762524844307d0ea2241e44487d0ca13519242258ce1fe174918411b60db2ec368fa20406c8907e0c219c3a895091112368810ec14c4a8811f61987f8410662180cc790331d42447d1022589e09a2563a8610da20444891075072184368811122443b06503e2444b075186198408245290a4448862f81f41c8890ca368258b50432041b47d11a2246702f086254550219020f4468891841943e869244630dd0862244684a8758612042348919c1a614421846064328370be3680a88d0a21b43289e06322436895154464468bf1a610436c550be3c86284d0ca1e4959220951e41e45506112a278911a46b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_75 : ClosedState 86 238 (0x4010000000000000000000, 0x80000000000000003fea2aaa80080000000000) :=
(br 44
(k 6 12 0x5d81942f8fa134349220fa1a448865154464268ce09e15e134810a619c610218891f4348611b619c5b06111a1d42a85b0ce2446b02886513c3386b0be16c6d)
x87_h44_4_74)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_76 : ClosedState 86 238 (0x4010000000000000000000, 0x80000000000000003fea2a8a80080000000000) :=
(br 61
x87_h44_4_73
x87_h44_4_75)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_77 : ClosedState 86 238 (0x4010000000000000000000, 0x80000000000000003fea2a8a00080000000000) :=
(br 55
(k 8 14 0x2549583a8951e41d47d0810b50aa254790fa3584091d184348908328c24682052903b0d210d2103b4441244089614c0ba3084908e359120db4842586b10f18e4840ea1052309626890833096348ce0261645a9270951023c91b08d0460dc2587d0d2338b60fa10c268750bd17c1b83c8d236812c4a8f218c2d4318b60c61446d1010c6144258ce2a8158631848f08f12d17c23c690a61ac17c7786b25216a478aa04e09a4085912a2d84f00c84f0f2948ce17a1ac40835a5223c610611b40dc1385782711e2a83291511e0ca408c213c09c278f21b405e448650fa33a423d8068c705f01d8c218c359152bd2d02da023142184b0d6454308630430a61847b23c91)
x87_h44_4_76)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_78 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a47515000000000000) :=
(br 40
(k 6 12 0x134670c61242f80a65888908a3181249509a15c672440ee244448c602d0ae4884f19c550891fa2446b02912a2442985f0d62e8228870452242a8e60ee0a62fc3b92a24c6d)
(k 8 15 0x892bc5b03919c2c44a8be0b62443388a1123144f036a4a38c2245b0410da2f4228ce17c5502d8d9224224551de2483b8670d520e36819c43a4e0961240ac531b4072368770ce2a85a8b6449260b110421c490ee0ee1c89085302488a358148ce16c3b87f08717c8902b0d61fc2c47307f0921cc5f01b08a339220d619c0894a4670a6488ed0fe498ba0ba0b10821c809052368770310ba1fe2444908215449c148be4482a83687247c0729591b122224438ba4a81249112a228c60be1540ba16c6b0be47c174932240d69391b2541122a8c60ba0ba4a814849244228ce2b84482c46d09119c244490a616c112338be1ac870398470be1fc8915c0ae4488a0872242b85512c08a14c7f829224630531190c621c2992a2321fc891744d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_79 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a47514000000000000) :=
(br 48
(k 6 9 0x39028a4a4644483587f0e6488ba04a12c368368552243f9261221cc49824473192338ae0920fe488af028922224498963ac63)
x87_h44_4_78)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_80 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a47510000000000000) :=
(br 50
(k 6 12 0x1248d82121c2b81685f0871262687708a2885d0c604f47c1685f092114488248450450e41f8248a6318298871740ce6884506e0da244530c22885f8450be14c2445d15c95)
x87_h44_4_79)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_81 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a47500000000000000) :=
(br 52
(k 8 16 0x1a81f85306a2282281313411427061026074138ba1821846306310e07294821c4d0ca1180e81ad2718c2280a0929681a8450ca0ca318be0ca289220a647c6f8448b10d60aa184bf2f44946f8448d618c451a216e1841c9aa1ba1cc43a0e10e47c2a84511c0741b82485514c688630b40a4298610894645d0510c621c5f2543445a8df05f06a1548912a3b89085b0c21cc238cf21a21a11c2892a04617c288cf2441128f835092254868c60490e418c5521c6d)
x87_h44_4_80)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_82 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a46500000000000000) :=
(br 60
(k 7 16 0xa633c968352524941686892a19e2381b8d60fc23e0c4b717a2361ac6907e14c2244a82d0950f41a8ce3188b8bd0654ac9483f0890ca2543183d19c5708c83348c33c5b9120622584483909e3080cc2f8361844885318c5d11712a0aa1b44a858a361242ea4a28819c268572449187d8d14641b50b06909a1cc328570dc0f42686514c87)
x87_h44_4_81)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_83 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a46400000000000000) :=
(br 56
(k 7 14 0x1f83905a0d62444d0530da3284f07312509e438b70ee2e80e42d83f1b42685d0ee194930499660ba238498891ac450730872243c8910910874a4c702290e278931a22b821e9187712695824d172245103285d3641844492608a1743f0871122444d032a562245b0ee3181dc188ba2521dc3d09a194228938c71a23588688908a11c2d86b18c69)
x87_h44_4_82)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_84 : ClosedState 86 238 (0x4008020000000000000000, 0x80000000000000003ff0a46000000000000000) :=
(br 58
(k 8 20 0x9581691211216c3584f09a0930dc9580a144cd0198450b62486516218428896044a4e708248892561944b1041843884908a25a42489154226308291620e44485117c3243285f12b1b624c44a5a1128c82f863126878d2096124288108491046782901d0fc1a8144348962686506d1620cd171cc1821951d1620714ac610662e88c8730eb22e1cd2b1fc0e21843718a19e1fc87a4e0291cc2285109617c8915c0ec2283105d0ae17c4302316c2881a52715449c95892162194708ef08a2788a83b0921446d055035a2a638d104513c710cf06211432834a3e1747321c0ca2c466a3643c1c86903f0ba13c2d8a21120dc22429089114491250d212412c31873174611110b632c0b8da182194308fe0fe3b92a25a089134678330ac224170571b645c438420fc3bc1489217479)
x87_h44_4_83)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_85 : ClosedState 86 238 (0x4008200000080000000000, 0x80000000000000003ff0020000000000000000) :=
(br 68
(k 6 14 0x9306d0fa1344a97a8f81843696e1bc8f0bd1442bc8f83b21e24a3e87491e3842a8ea11e3181bc47a461d44504787d1d41cc63126238698e11740962c52d21218c5f)
(k 8 17 0x2344108524624821c8d0e41046483d8720ea174428924a81242a8ea06216c338392148f0198430de1ec9510a10a0dc3391e2881c8918a212a23c491b412a1444787b2142143d91a1745307b1290871ac8d10f11a3a88585305e3687d8752164783a88f0ce13c851641ac10e8588d0a62484108d1443248888f1647d00e48511a1d46b05523c1ec478a608e1cc3a8b212a368c60b20b24282e92a1d42162c83917a4688d88f1446502e86d23c48c591231ac3282e8fa1110d62c83d88514c8d0468470cc718430a61cc9506b0b21cc328c63c82585d06f0721442c8870f24a8930f712647c6288705d0723591a11a23c630da0f23282c4248591ac4a88d0c60c64786d0ca4248505d11a1442c8fa2f85c8378850da1ec8f1291921042e8fa1cc11a4a8f20fa2e4470ca0790fa948b90e62f84a8650da2142e88d14c16638d291290cc218468a60fa3c8731640b42a87318c0fa2f8530b21943686324c61))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_86 : ClosedState 86 238 (0x4008200100000000000000, 0x80000000000000003ff0125000280000000000) :=
(br 46
(k 5 9 0x3251721a11c434f307311a24c438951ac0ee3784f16407c3b8550c23a911)
(k 8 21 0x218930931942a83a84697e22249c468b21262a8d608a1b44292711710e468a60ca1549509588509a14c3290e05a114cd08221e4a8750aa338498168950b21546708512a298918950361546b14404e438b707611a08d21c2aa521985b83b0e41143f08d20a11c7386b1444f00691a1b44a86509a1d41d4550950aa278511150aa0b47584692a2c8f60ce1641f8d912621424c358852343a84692a3181648d10a10a8281648715e37c6b08d10a658114870ca1446aa4608d1ac1ac590ea4a8428950aa888de02708a4389322e0fc318238931ec4a4438298d646809c870c64a8e60550da144498f60ea1542884e1941981083b09e1f885059126144328551bc11c951dc03c1d51924610a5c85c88215e24c428aa2541ac498951cc6102d02290e1f82348707e1c82c48511a22e2c8468590ee4a8de11a2545108d08d1642547318c5f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_87 : ClosedState 86 238 (0x4008200100000000000000, 0x80000000000000003ff0125000080000000000) :=
(br 45
(k 5 11 0x768c90ba1ec498630da9589190b0ee0a6238918d617c8d1030f644c3192a08d24c5f8950931b485)
x87_h44_4_86)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_88 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0125145480000000000) :=
(br 42
(k 6 12 0x11e1047b0391bc248398c60762e43981acb112691821c6b0be1bc3386316419c3186f1248d03583b86f4b41bcfd124188918378921c82346b0ee18c338b24281d8490061cc478ea03d8ce17c318770de4a87508f21451)
(k 8 15 0x4f0b617c3187b1041ac2985f0ce1ec438720be16c318670de2481ec4108d0f61c824d2306f0d623c2345f0f6208358622285c88f12911a378771248506b0870e624c24c2686b1dc16c278670ee12c951241263588207318c2584f04112a3391e3a88d81dc6f11a12a3583589316c7507b0ea1dc8511f1c60ce2d8630be24c254498d6918a210a08224c10a258874543c42484b05e4a8ea0ea00e1443d92a11a248de12a1bc6304686f05e2143d92a3380dc298870c64a8e60210724280c9151d6468234df15e4a8468850421444f1ac2342586f06710a4a8630e62f84692b1261d40183d84b044168468921cc770391c217c238670e62221dc3984a88e3a88506b10a1d46323c59))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_89 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0125145080000000000) :=
(br 46
(k 6 12 0x2420d41490d06210435835a4e08206f4a41e8391440e4818620d621c398924a84a8630f646c8981bd171c211c438924681ad271ce24c07e23c278ea1bc358870f60d62992a0c61ac7088723459)
x87_h44_4_88)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_90 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0125144080000000000) :=
(br 48
(k 6 12 0x228339260ee288630f607322e19c5f0a60ce2c87b2340d42085907706a0ec208470b24289311a3a80e4af1c2918428e306b0ce949190ee1d41bc248631cc2143987516495)
x87_h44_4_89)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_91 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0125140080000000000) :=
(br 50
(k 6 11 0x4947c168390410b21240e4358c61749502586707241418a4607210c498b246849c498b23a8469230b22e46c88514423224c8d07211424c510f61d461)
x87_h44_4_90)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_92 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0125100080000000000) :=
(br 54
(k 7 12 0x6f0c61ec4a84a8730390ee254b94ac4ac4783a8930961f612d09176484850b12544904a9920530d658a4a3ec5105111e1743783b87b0762540e693895124478ea087324708930a2428b222a2544984a89311e1cc7507510a1c86888e24612c3989318c61)
x87_h44_4_91)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_93 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0125000080000000000) :=
(br 56
x87_h44_4_87
x87_h44_4_92)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_94 : ClosedState 86 238 (0x4008200000000000000000, 0x80000000000000003ff0124000080000000000) :=
(br 60
(k 8 16 0xd6154368650730da1c44a8f601b32c5c8050e63783f03d92a42c1d52b0da2587d8ed2561c45110d06512c3981683d1846301f8c21443183788b89e18c711050e63587386b0c62988586b0c636c5f2341cc3584291f2161b46f0a2254770710da2345d07584b0e6468288951ec42c3691f0a2254358de04e4943784b12a3186548c42c2191712b1b41781bd171ac2dc950430c61d41786b0e716e4a821892468b20ba1cc468879170da10c5912321a29815438a56174468be19487)
x87_h44_4_93)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_95 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0226400780000000000) :=
(br 52
(k 7 19 0x6b47c2587321e918029111ba44c9101cc492f45b9252540aa11427895096358470fe14c318278a219c850630e636807a134bd2bc12c318734742086d01e19c0fc268a244812c3590a25436992056112214488490d62886d089256338de09e17e9484a81b07218431a5a10a1dc3986b0c6288318ce4684486306341c224358a20951e43f88911a268670631b45f)
(k 8 16 0x12c4a8aa36c03e3983910a0f210c4f07910a298c20891248783319c1b60cc4a8e61fc428670962f8258531940894944b0421c61c8070951140e812d252022f8331ac1243b8268ce2022446b0b11aa19c3b873154494358770732dc610719622f4398ca0921342a86108219c359120672f44a8da0fe2564281e8aa2242246704b194224612346307308514c12c488d61944a87706508517c3383b8d6468338770e6244358c61b419c358770550a617c33877234319122880f4218411e4318490d70e62682284d19c2421ac890890ee4283b88a2883c81d0ee2a85c8730ee308848ca07618c308731b42022281d0ee0ec258588db18c3686b24407211420a0e144368672546f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_96 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0226400380000000000) :=
(br 46
(k 6 18 0x6d8430960d61a43b91a1942343f92a0fe4884a84317a1e49084f0fe0fe1145f0ca1841fc910de1a43683f87707711436855224244378650d2358920e1254234790ca0c6448910da0e60cc2189511a3782588d1a467)
x87_h44_4_95)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_97 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0226000380000000000) :=
(br 58
(k 7 15 0x1b4338cd0aa0960e4288612162f8691d605f0de19c430f30821244483912c12c692ec1fc3683c8694948985d0de2548d83306d2240743485112c730610954949581bcdb06612c731121d84283f89546c4488588d1a42149388d0761bc4a86d1846306905509e1944486e49c1d84d0318894948084b17c2e84488a0e61e4950551bc6b)
x87_h44_4_96)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_98 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0224000380000000000) :=
(br 61
(k 6 16 0x4a8f20f4228911ac298630950951cc488468c61dc378aa0910f23585304d1bc3b8468c62885d11b184184468ca0530c28e82451f09a194511a424e158da03086e254858554ac3d48d0c949c75)
x87_h44_4_97)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_99 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0220000380000000000) :=
(br 62
(k 7 12 0x398c219c2f86506104b19c1944f04b2242a85f1d41cc30843076244298ba0ee17c12c1d8ea174298430da288468911aa42c0fc3b88a0761cc6d1bc12c308750fe23446cb31c63ac698d20530ba488154750360e4218a21843486287748c7b)
x87_h44_4_98)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_100 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0220000180000000000) :=
(br 45
(k 7 16 0x248670f61bc2543d86c91a3083d89492a16e1ac3d922288254730fe1223182885d1ec3789a0de1443b87b03d9d217c948670d61dc9111a2a81042987f17419c818de1ec10c5102791a308fa1941cc4a86f11a11a28867022a46234328fa3481bc671b417c3988d1b61e612c5d0a21223a4630cd12218c6f22443c788890c91121a51b08d0d63384688914412c8084318c17c5c88915485)
x87_h44_4_99)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_101 : ClosedState 86 238 (0x4008800000000000000000, 0x80000000000000003ff0220000080000000000) :=
(br 44
(k 8 21 0xce1dc3e8298670ee1fc8c9120610723e85d1ec0723e83c89109a338de07b1741846f0910e46d0790ee1f40ac1f5251bc1bc199120de368a206a1bc338510e61541bc910fa3481fc430ee0ac198938961ac3983b86b2241241986b0f62e8290761340ec1986b09a378ea0f61443c8750d21847083d8de4a83e8690f21bc1981344b0860cc3383e8de5d81e44a8563d85d87b14c1bc1bc4d0d219c5b0671ac1243a83903a0dc298c24681f416c890d6378858db0d61cc368359123a83f07d12c0ea448950fa1145103a8a21f4368671a40725986b2345f06b1b619c3f81f8330963a82d84b0952ec358d211a36c512141dc448690de21436c3fa323c4174449190e63a8249191b62148d08d1ac2344a8f63183484a8a20d63186f0950d618c378ea1ec1d47911a19c65)
x87_h44_4_100)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_102 : ClosedState 86 238 (0x4008004000080000000000, 0x80000000000000003ff0ae2000000000000000) :=
(br 68
(k 6 12 0x10c0f2888e62221cc4b073082298788eb0bd1047783f24c1cc4984116c3ac4681318e1e4368111ac3a42109316e488510f111f0ba4989104916c61)
(k 8 18 0x420b41c8510de0c70a61cc7102307614c6f0ce0de0f4278550ce3591a0c712913c8d18410c3b43c86d0c22345303898e358468963480aa4686f1ac3988f8731141d8468860732344b1d408a3786b0820e61bc510d21b41d83bc690de1044f024a3e13c6124c24c3786909311c22875048c3b4a429843024a2625893234590358921042f4368d218e10c510c22462342089e2d802c8e84710c398105110e22ec468a623648c3087124c1d8235111263044b01308a0ec4684f16c14c468d62e8948ed0a612646d210930ba2587691d16c1bc468d648806f04c218932cd2907607610c24c348961cc590d50761a46d0cd11403a5983b049114368d603908a1744b2421cc2346b2445f014c35a522e48d0ed0d60e4450ed24228816c910721643c91f17411a138590370d6278d206b42c2c8b71e63a87491f24c65))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_103 : ClosedState 86 238 (0x4008004000080000000000, 0x80000000000000003ff0ae0000000000000000) :=
(br 61
(k 5 10 0xc90bd0a207436a2e0ec3583582f13c184390c70e234475)
x87_h44_4_102)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_104 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0aeb410380000000000) :=
(br 55
(k 7 16 0x1683906e1a21c42e4288c90e21cd2935424c24c5142c1082582784b0d61541ca524b48d08d09e12c338510930762e88205a2440586b11a12c530ca12242c008110420a44a4688921447703d0a21c446c218230e21cd290ce2282343b17a4a4228228d60d61c44f0b91b525)
(k 8 17 0x248211142243f06a0d63443b8721c42445f8471251122f87114424a2887107e0ee1c8c20e2244308511b4122598db11f17c3984307e1dc0c41f8610e45502283917c218470ee1cc488ca1091ac3986503b0ca124288be2444b0e70662442886a8d60ee144248da1843289e1230610ca1ca3e44c44c4b0ff1221c42184f0ca1dc450450ca1c43f0b30760e4448248be1c4328a22982440dc6504b05e10c498aa39812c448e61dc5308d84a0e6198430a607a124228962f846c5f0a627812c3b8a6484670c722a0e43281884b49c1844880f03e9481a8530ce278288211120e42584517c3b8d609211c3585112931c2f84f1c48d08d0622522281ac848c70ca4691f17a3983984311a11a3583117c2344f1191dc47c1d8c911a11a278651220861c8ce0a20e444837028a523b8758b914c398228371ac2cc7124c5d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_105 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0aeb400380000000000) :=
(br 52
(k 7 16 0x4746f81d0c90e403c6d8332340d8d600e89213c468d60ba19424886046228511bc0a23584307e2f8228468ba1dc0fc5f1120360e42188908a3789622a0923b86f0370de10c890be2981bc468962423445319c0c43781844f0627985f0ee166225290651121bc5124c1bc41c5f0d119c498da09e09c0fd2912611471)
x87_h44_4_104)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_106 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0aeb000380000000000) :=
(br 58
(k 7 15 0x611290462a84f0ba1263283b06900f0e22a84707122e4444f03b0ee0c41b8711262e8278ca066224431ac0d61841583303e8382d0890ec2181d8ca2f81241a85d1ac0ec5f12c05a3584b07619436c448863381c8450d11240d6448670ca1542488208a2887104b4946f05f0aa0de1951b20623a8983786514447c4991318473)
x87_h44_4_105)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_107 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0aea000380000000000) :=
(br 60
(k 6 14 0x3307e3987703907e11c5508612c27812d251ac11c2587714c338398389194a414c25a4a076338ba24a0b41484b01e08413c2187309619c288531042350b0ee37814c5f04b19c378328d610c69)
x87_h44_4_106)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_108 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0ae2000380000000000) :=
(br 63
(k 7 14 0xe48f8090730ca5e8c90208491224983085333c2443f23417a1383c87104c1887704911a278ba0c224417436a4a2581ad290e22282345304891a2784897a12c328278530ca2e8451bc4941ac388cb0ee24c2f83f4a42582f838a52218d209246c938498414940cc258d21c47504f07e12c1ac530ee17c0cc2189102d1222984b1bc2e82586b1a489)
x87_h44_4_107)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_109 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0ae0000380000000000) :=
(br 61
(k 7 17 0x390860c41b83d1220431441e8de1a2114710b724a0969186887711a288c20e517a308228e222e378771541c4228228aa3985f8771150ee1cd1f08a3685e8db0760c43882989e1dc228ba1b61843b8d10e2348308410771a4398ce0722343482886924a3452106e3283241d8c21a2234510d21c475)
x87_h44_4_108)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_110 : ClosedState 86 238 (0x4008004000000000000000, 0x80000000000000003ff0ae0000180000000000) :=
(br 45
(k 8 19 0x42029a5242c2d2340924441d80d0420d4610e23a8108750b30ea13c8d0fc216244490551c41088586d104148de0de13c084910821d44501248d126084368c20c42089112c24c4882d0de11a2183787513c510c717a0461ad1505f2163781bd1f08a2084f07596602c1f8a612636c5e8ca19e24c1884f1b642c8d1a409c098910620ec2f46f11a0db2444512908e4444f0370a6104358ca1270e26a91d0a61b624c651a45d0468ba1840cc2592204311a244490521d46f073144770910750a21a41d449a527688f84309613c8d09324e238468aa0961747f22449411c498a6144348288690ea2347107712224c550933447b)
x87_h44_4_109)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_111 : ClosedState 86 238 (0x4008100000080000000000, 0x80000000000000003ff0a24400e00000000000) :=
(br 44
(k 6 11 0x4a4888429261ac1fc4297e09337c1cc4986b47d1d0378d612c2987310e06a214930bc1b4318790c22381a5111261bc3186b0ce4683788d0c22144386b08518c45)
(k 8 18 0x2444384a8551da09a3bc3697a092178138950621682482f10e2544503d0ce0bc0d8db1d64689287116a0953f4490660a42288e3988987910e0da2f41b48712a1b88f8de0de0d43391a08d44c451ac21c3784a86d0ce0c4428d61d82dc66a5616e9283784d0fe1e43985a0d23ec358672341243388d066438960e21a41a85511a02711a9481e88e0c4228e62188887f09a3bc4281d8853b40e65e82d10e17821436a3e3581e8850da2384a8710d21bc1bc6b0ce4681c428a262444514c3143580e84d47c1c4470910122288f86b0aa19c3491a06f0d22785a05e1cc3886d08a11c870b50a6234428670e21f81d8850de1c4358a24981082551f19c4284712610e2288d18c1bc19c19d2512a2447308511a2587b8671222983791f24c1442989218c61))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_112 : ClosedState 86 238 (0x4008100000080000000000, 0x80000000000000003ff0a24400c00000000000) :=
(br 45
(k 5 11 0x438931f618438c198853b410a5f97a12a4a4358920694a42f03f0e219c3591a08d1243888e0de1ac45)
x87_h44_4_111)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_113 : ClosedState 86 238 (0x4008100000080000000000, 0x80000000000000003ff0a24400800000000000) :=
(br 46
(k 5 10 0x2444383683710e2d82d89634c8487084a88a16c468d60d62987f83709621c93)
x87_h44_4_112)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_114 : ClosedState 86 238 (0x4008100000080000000000, 0x80000000000000003ff0a24400000000000000) :=
(br 47
(k 6 13 0x931b41884512a11a628699d21d22c88981905e114388d6162245250910421644687318c05614c388e628887)
x87_h44_4_113)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_115 : ClosedState 86 238 (0x4008100000080000000000, 0x80000000000000003ff0a24000000000000000) :=
(br 58
(k 6 14 0x4c1882f86f1642e84391a2546b01b0521143789523639817c438d624a398da03110a3587624e1e42a83f04512a384438e62182287925644c3788711a0621a42688d1cc4a8960de3342a87310e2d89289505223463)
x87_h44_4_114)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_116 : ClosedState 86 238 (0x4008000000080000000000, 0x80000000000000003ff0b25600c00000000000) :=
(br 44
(k 7 14 0x3f8690d61b43782f06f1ec2543584397e10e8e86f05e48835831a3a2fc850e2166254194948954b47b87f06339414c498ce0f618449891092378438d62520d2298430f624c3186b1c48d0710c61ac1842090a0c21c4168f61fc214598960e2214870fb1c63d4911142561fc49a3e1c41ec3f8871144683888d0b447)
(k 8 18 0x1c83104b1240e4288872342144687b2446b11b0948530f61ac391264683190d09e0c4498498fe126438450ce1bc9108708724c9486f1446502447f1943d8c223e23a2f42788e8bd1ac850468d60c624c6509e4384d0fe34814485025892244288d64a46d0378932145989109119e24c690f618a4345c8868d2468668b303a0cc4684921c2124882105e216438488761142446d11c24c368439661ec2390d1442443d8338932343643d8851260e43b08e3183189104921c4987b12712623821c85114288438912346b1c4214808308cb1fc48c298851c619c6512110e234690512521343488d02d08a4284f1ac3543f8da0722441ac4888711a2882588714c7b043a52364710610d62143d8911bc95))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_117 : ClosedState 86 238 (0x4008000000080000000000, 0x80000000000000003ff0b25400c00000000000) :=
(br 57
(k 6 10 0x4891a0450c6468499221b411c551c408a1a45e91a09a23436922358125271c2244234690da1223083d8531bc9503d86b08a4882f12725459)
x87_h44_4_116)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_118 : ClosedState 86 238 (0x4008000000080000000000, 0x80000000000000003ff0b25400800000000000) :=
(br 46
(k 7 14 0x3d83483912221c8d08a1b40dc3783387b0d6468b2048966948450489662c89310e222278158da3881cc3591a0911bc9310e1ec0912cc63a4e0d46902b1b45304887f06e21c8d02706211416c4f1c46506f0ce1a4358330da1223887310e124950730de122388930a61ec61)
x87_h44_4_117)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_119 : ClosedState 86 238 (0x4008000000080000000000, 0x80000000000000003ff0b25400000000000000) :=
(br 47
(k 8 18 0x11a062114318d11221245e8952140930c62084907206a18c469222a84a83511a2c82089510e268fe06303a16485122254690598930d2214628911fc61053092214748511bc0c61a45e83b2142286f0910fe1a4428632341bc9509110a1443490e3284284712a1843143591a11a2544986f1640247f08d126254911c40c20c68f90a10e4a83892216612c298d209624c6f1b40d62f43191a1643681b86b0a61bc3892225a4a8e608612c298328730d61bc910e218a4381cc388912cc4386b2345d)
x87_h44_4_118)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_120 : ClosedState 86 238 (0x4008000000080000000000, 0x80000000000000003ff0b25000000000000000) :=
(br 58
(k 7 14 0x21c4908d14411a888d210a49c6c9290f62343bc3d85d21c0cc358d219a318e20e218437835a4e04b1ac3187b2144a43d8630d6468b207610c258938291fc0e2898690c61648d04b0433cc2e91321c5f01ecd91c43083d8a21641fc6921218c6510b1c208a1a42486d49438c398c203e1443686b1bc95)
x87_h44_4_119)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_121 : ClosedState 86 238 (0x4008000000080000000000, 0x80000000000000003ff0b24000000000000000) :=
(br 60
(k 8 20 0xdc688468de2441bc239292541a4398368d62541a4bf0b322e468ef14c48c4a88d08d0de2584a8420962484302112a398398218952cc628511d22983486f0aa2341d8952441f8be06e0ec2781d0a611c1686884f1342446d0911544a8358de3888e82d08e0de1b42882d09a2f8378ea2540661ec6f06e12a35853234590888e20e29481c42b0f6298ba1de1ec14c8d21a1c42c89506d21a1d44688e0b22547318c11a1cc7106f08e10c9506f1d412c298430e62f8258370a62e42f83d0e62c8c20ed42c1b84685d1de42c5321c1bc2983184f1c418c5e8be06b4949503709618c298950fb0c6145251648506910e1d4028630f60d2918410ed2141d4950531ac21c9103b12a0c43686317c65)
x87_h44_4_120)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_122 : ClosedState 86 238 (0x4008002000000000000000, 0x80000000000000003ff4a24800080000000000) :=
(br 56
(k 7 17 0x360861342a85d04d1b409c470d624627a561a21ac3485509e18c368330632dc9112b24e0741989116e30895879016a2e2a83c8438a62e8eb0911cc2445b8da2c8398630cf08e958b60ba0b4228de0270c6638d104888748c4f2160d60bc218e31648d0c521a1b41ac468a249813c2c91a49c3289308d18c75)
(k 8 20 0x10a19c1c87f03f91a114268de125214488c61cc0bc128f20f20fe488730762e8428e316e3083f8d207f0c28f8ef0ba38c398da0e64982582d07214c2681c8da0f42a80e87f0c60e4451091040e40ec4388a24c591091b224a2685d0a218419c590a618c444c905524c0e82e8510aa184332344ac4b49288d4741843783b03e918f201103e0b44990a3486c8930a21643488712b0ec168ea0c6488d603948c48d1b0c21440e47685116424c9182722234814c31a4634c1446c85524c3080c8d91648d06b05347c0a69297a0e40a61351d222348958ba3c81c88d182144308888d20d2498791d465))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_123 : ClosedState 86 238 (0x4008002000000000000000, 0x80000000000000003ff4a24000080000000000) :=
(br 59
(k 4 7 0x324498e90d21a26681692725a0ec498ea0ea24433)
x87_h44_4_122)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_124 : ClosedState 86 238 (0x4008002000000000000000, 0x80000000000000003ff0a24000080000000000) :=
(br 74
(k 7 22 0x71037052114298ba1bc2786b0da05d2442089a0531743886d03b1bc510d219a40c208710d234c650310871a42886f19c0820c52b0871c42891a0fe1741286b0d21bc3986709e1b43ba461090da35838a3a1dc8b8d103d0da2443b8a6318148451d410c318211b20a48c83919214419c690a64243790a0de1948e8531e411439c398e20e48b88e83314c1142a8650a621c8d0530da35c6f1641fc14c238774ac11c298634944943791a1d45b)
x87_h44_4_123)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_125 : ClosedState 86 238 (0x4008001000000000000000, 0x80000000000000003ff0aee000580000000000) :=
(br 58
(k 6 12 0x20e1b44b09285f2546304112a17c168ce0960c64a85f0923784692b2421b43b05f10c254254688be39812c198630dc0b4468de19c6b0378962163584a8760be1ac430d10d63989a0ce1cc358370374ac65)
(k 8 16 0x610a612c3683584b0aa0a444438839066154358a613c1cc2984b0371ac5f06d853096254730170a62f8c20e64b44a86b09549413c4a8963391a0a219c3b839cb72541a80a62497a2dc5506712a224188711b424a084bd1941c41dc4a8921121ac5f0a612d124672346304a91a1440c6338530e29587e01e8c60460f44f12908618c610ce0960a4530911ac8d02709e1dc0c8530e22a82181303a09c344770761ac2882d0b30762589a06618c928671b4222184b30c616618c530251223592a03197a1848d1a22542545503b12a0cc4d1cc6f07d82f09a184198d11dc1dc4a82f1cc4741cc510822183783b8a6234670770da104238950860a619c3687231825446a522f806c1b8e613c06c218c61042f85f8eb14c6510711a06e0d42989a1fe48c208de0a241c3792a216104651ac69))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_126 : ClosedState 86 238 (0x4008001000000000000000, 0x80000000000000003ff0ae6000580000000000) :=
(br 63
(k 6 9 0x4883584b17c3084684698a474208c60e22521343898a05a208de1231ac2f8410652021246aa3a348348da0be19475)
x87_h44_4_125)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_127 : ClosedState 86 238 (0x4008001000000000000000, 0x80000000000000003ff0ae6000180000000000) :=
(br 46
(k 6 14 0x7f0e61948c8588770be0e43492d0664a4398520961cc328770dc09a4443b8710ac530928770f40c83306d19c1cc2987f13418c3b8e20746f0630960ec388730a61dc61)
x87_h44_4_126)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_128 : ClosedState 86 238 (0x4008001000000000000000, 0x80000000000000003ff0ae6000080000000000) :=
(br 44
(k 7 15 0x8f86d0421341689508b83f09225833086222298158531ac494672340de0dc3387606e0ec5305f12c2182991d1cc5d03d053174378378da25414c8d1440cc3f85f05103e398258951ac750550ea0ba0f42a875494468c60ea18c65)
x87_h44_4_127)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_129 : ClosedState 86 238 (0x4008001000000000000000, 0x80000000000000003ff0a66000080000000000) :=
(br 67
(k 7 14 0x4640d51bc85a521d83783712923a2241b8b20751bc5f08e1340dc6512c3442248e8712ec430eb22a3dc2c84b06532c530298510aa4490d0e2344474198b21620842e86905e1d4651cc0e41190308915e0ca5da3e364188678651cc234298731a463)
x87_h44_4_128)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_130 : ClosedState 86 238 (0x4008001000000000000000, 0x80000000000000003ff0a26000080000000000) :=
(br 66
(k 7 16 0x770921542c84f0be0fc0cc530770d62183585f12c2f42f91f0120620d6968420b42581b8168c29283905f092468c60b11121dcbb23e05a8581d12a11a13c4a88203e0ec1c89505a234671bc12a0e4808c612a1dc2f87612a2583b8de10c234378a62881b86f12a0d62991d0a219c0fc288358c62f89288089518c2f8ca348868430960762f8378d60be2c8ea0a22341bc5f0962521c48586314c2689284b1944742585316487)
x87_h44_4_129)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_131 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0e27c40b80000000000) :=
(br 53
(k 7 14 0x5a1951f1ae1623242a84d06f0962483921c134168bf08e17a2250704922a2251f02d0661c8c602d072598d109e04742c1c8c60761842a97a0922985e84217e0b4488ca0872f476a3a4986c8390920492f4689261261244a8de0aa12c8903710e3049084b07a1fc1a8c6228259110308894a46486303921caf12636c2cc3286347469)
(k 8 16 0x24c1121c44909a07124c2088a2546f0115251261241d8198431c44a8de308092134891ce2546f0e2278228298de0e24988915412a298930930931122984709e388a20511224484984d12a3f84710b10e4a42984487612a2391d1c46308907f10c224931191262783f89602d254244448e23184391d04f0c6498638a2298d200d8d10660ac1f1ba1447104984b0de598691b61221a45d92909610c6317a4482886f10e1e22e428a3a11c2581f0a64a8438bd09610e1687d86108e228390ec670470968951bc288a608e1bc299260a624c4f05112a24c1d91d19c0923787f07f0a61f83910c1de5884912c3848e8bf11d1268f824d1d23e238e718c23a3188e8410a62187f0960c613c931a465))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_132 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0e27c00b80000000000) :=
(br 54
(k 7 15 0xb11c206e21c448c624c21c3787212621c510348de18c0bc1d8ca0510c612c348922983089110e3597a03b096378630e20fe18c5307f21c18c6b1140fc21c9188918c2883f8d28e8488370960960962446321c3f8438d21444706f0c624c328438930d212a1ac298930ca69a1249c5a90f0620c624ccd17648467)
x87_h44_4_131)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_133 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0a27c00b80000000000) :=
(br 70
(k 7 12 0x24c610ce0920cc6309e01204c21c7f0db0de1346307113c3384b19410e2f52912310e1bc388c60c61c43309e298195291e24044388e09338c6386703102613c31a2a08e0c4488610721d8330690220e821d2906403c2781b0661a41f0670d46b)
x87_h44_4_132)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_134 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0a27c00380000000000) :=
(br 47
(k 8 17 0x3884b1121d641c258da09a0cc258891ac162115291121668f8114530460ac1983b096368951bc0b148c858920761b4910310491b44704b1222ec3586b8eb1222285522408e228291220c41e82d1c46303d0188d61bc3188a1343685512909a2490e112126388a205a2f48f86082d20e3183187e1d61b487047096224511a42521b44a8de0bd4ac6310e12c0c61a853096288238bd23e21c258d23284990702590e1a41f05a1440fc258511941d8ce0714a444c930a612c0fe948930e2278488bf18c21c670244710c29491f09e18c24c691ac8d)
x87_h44_4_133)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_135 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0a27800380000000000) :=
(br 58
(k 6 13 0x10c1983b09e23a0ec630668550d211c630de1242183b11b12c890368930ec0ec8917c03e24c1d8e21040d42089323a3483907124e11c258922160dc2282719e448248891bc6b)
x87_h44_4_134)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_136 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0a27000380000000000) :=
(br 59
(k 7 15 0x76254b10660662981983b0d62248088a09114c198da17a1720ec1a81a8aa2244903a17c134388661146303b1210fe2483f8be4682345f0af11a1544906625840463086112134368710de248225012264442686f1ac1d8798cf11a45c4b1d40da3788d1920da2583186f25451)
x87_h44_4_135)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_137 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0a27000180000000000) :=
(br 45
(k 6 11 0x930934949482088912a24d0f1e20644885f8651292322243b063144234931d68d88e92919e24c2248689311a1dc839721720b44388d044384358392521d84684b19467)
x87_h44_4_136)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_138 : ClosedState 86 238 (0x4008040000000000000000, 0x80000000000000003ff0a27000080000000000) :=
(br 44
(k 7 18 0xe10ce17c238358358a611c2783587f17c2d82d85319c8d01d8491ac1f84709e16c2f8ea0921b40ec7f91a4981f80f0723283287f2461344b05f12619c14c651440be4947511f0a2234670fe1ac1c84b1260d61c4530b91262346518c04424d110a64740f824d2317c14c4691d126358318390b61fc498ca3481f83309611a288ee16e17c07c691260ec2881983b0a217c632240b61123385f1a412c1c8870d23187186514495)
x87_h44_4_137)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_139 : ClosedState 86 238 (0x4008000400000000000000, 0x80000000000000003ff0b67000080000000000) :=
(br 74
(k 7 15 0x430960ec2cc258fe0762ec5f0308714945b0db10e174234598614842d8ce0921a411a24a4209417c3703a0e21d8908371841c8c61190d2384870d310e384309aa0c20f8185290741b8e60721a442c3889212c194468b20e2318678871c2398d60330c617c2d8d20671242f85b44c2bc3f86318416c308470ce2881d85b0d618c4f12b2260a4308b2368128cd18207630851058a523382bc610c616c288da378378379034b477)
(k 8 15 0x2587f0d21cd2b05923424c3f8144368b618c2e8874543981fc2d89341c5982d0e62fa520961bc2f85b0c619c12c1d8590d216c8703b0494740ed171fc22e1652724c650e711a11a3286c9090592342e84692604234a3a0c9144234590928b81648d4446b0908670fe2183306f0be0ec3f8332ec06e17c8d16c4ac2c84384f06e0a23485f2346b0c60923443185924c7108d0c249c6581952724c8883b0b11be3444d127222096468330d624c1da2609341c0e4288ca0ec5f05f0b21841fd271740ca9388d10b0762483905f04d49c498a23782c84d2563682345b0560cc1d8468c60fe2e8931c477))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_140 : ClosedState 86 238 (0x4008000400000000000000, 0x80000000000000003ff0a67000080000000000) :=
(br 68
(k 8 16 0x76949210332ec6582e8960494848c80d97632c670d719a1542586911a47c630cb0c6154218be0c62f41783108743421c450b22545b02c96a38403c1990d0490e24a827114174388360410ba2348701e09c1986e2221a44b05d12a318d60662ec3184b0871ac2bc258b60872f449087114454358b217c6f02d8872cc869030c11da5e8db0cd10e378949151c62c80ec2fa1e1a4828c649841cd503e1c607c9312507e174338c60cc0ac338d60ce2d8cf07612a24c3788706e1262585515e2492d1b424c3f4709290b26f8b50930c6938370350420fc36c49892228889f60cf09617c318591141b8431269280a43f2564942543185909a24c491b417c608512024442c82f126378e60930ac1c44988e18c164358631265a8218631261488ba4e19e1c4318931143345788d1bc77)
x87_h44_4_139)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_141 : ClosedState 86 238 (0x4008000100000000000000, 0x80000000000000003ff2a6f400380000000000) :=
(br 59
(k 6 9 0xa61cc09e2485f2343483308d12a3148382b1bc1a4378cd0be0cc5d0bb11a242134228d207a2446f0e625463)
(k 8 17 0x20a244124cb222026966218330cb14c8888e08d454218950490664889e1220b414c450450660b49512109510e2991a08614c4a8a2053224468911a4670951124841964388d2445f0491760ac1980f4248a619c8d04a8a611489019c6b91a2cc44976166298184b32543b0468a6254911bc08e4489109217c2682281d04e2441d8de25a44426831174224510639120ba1bc910a23482fc4887604c0e83102d1141a42e8450a63785f23408a1a48d1291444f0490c217c488438690ba578510511223392a35808c9511225a488310910fc468818d91122444d0650911344688382d08a2446705f08a234951a463022a524544a83309489514c0bc6522a03a0ec4d03315487072a520c48a809c3390e4a8d208d112949150d62884a41883b22a254254828ca468ba12a38c6306b10e18c4746912a07618c4a8ba488e612a0e6648d50230920cc450871123180ac2f84f21c5886317408c1f8951446d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_142 : ClosedState 86 238 (0x4008000100000000000000, 0x80000000000000003ff0a6f400380000000000) :=
(br 73
(k 7 16 0x1cc688b3092228288730a61d83122a1221bc632342cc1d8468c6344398398870c61ac91134114550b3087114288730d10de1cc3b08d18c650610a61441f86709117c224488c6122398651b43342f82f8494a4868ee1e6194488628870d62446f0914945d)
x87_h44_4_141)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_143 : ClosedState 86 238 (0x4008000100000000000000, 0x80000000000000003ff0a67400380000000000) :=
(br 63
(k 6 11 0x6540c4243103101c1f84d1070da14d1112517422e1b41c85d4ac9302790e0cc2a83ba3a24c6905d08a24c6f)
x87_h44_4_142)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_144 : ClosedState 86 238 (0x4008000100000000000000, 0x80000000000000003ff0a67400180000000000) :=
(br 45
(k 7 19 0x4889690b19e104288630e6082358318ce1a218c9308e468448c706211a2246306f19e278771741ac3783586f17418c730a211a1cc9311226812439a4e2a833c3491a0532343b8ba0e63180187324c65030926112318510ee368448cf1263f81786b0a21a43187311224495)
x87_h44_4_143)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_145 : ClosedState 86 238 (0x4008000100000000000000, 0x80000000000000003ff0a67400080000000000) :=
(br 44
(k 6 15 0x4a82f05511c3685f08a0fe378588ba144244630870fe3481142e90e244730ee2524842787706709e1dcbb0a612a39c5b0c60ce3581f85344410c0387705e2491a1220060b42491a1b493)
x87_h44_4_144)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_146 : ClosedState 86 238 (0x4008000010000000000000, 0x80000000000000003ff0a67540180000000000) :=
(br 45
(k 6 13 0xaa1141a89488208c3342f0e611c0a221c4491a4ac488d6112234531070920b41a89117c0143588d2463283788890e2dc1bc3391a112318468511ac21c488631cc95)
(k 8 16 0x11a0de4545d88608d1440744d0aa3983f8960b34a42183108d12c670910ce11a2582b18c0ce1bc8721a144398438c64980f42b06a0844a4138ba0e63342492212906213c3185617413c2106a468d611a1246684490f0a2268248cd0a23784685d01c2449483a3b8248870868770c6499120ee2f48e84f0c621c8d12908d2242248708a0d46704488708a338411cc0c43088d12224c2244690e1bc5114c0cc6784306106e114278530a212c6b10f19a14c198ee0ce1446f0430e1092299212220a236c6b21c2446684b11243c198438923981587704508e1ac298551224388d0e63192a0c62543b8bd05309618c3591a12a122358488a6053254468c64387f0730de21c87837877234931941ac3783b8449071bc224488d68f83288d04f05d1148908914c8706b08d0d6438a22521b6468489123181142990e1bc318772545f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_147 : ClosedState 86 238 (0x4008000010000000000000, 0x80000000000000003ff0a67540080000000000) :=
(br 44
(k 7 13 0xbf0330331cc379120ee1fc358532341741e8db0870fe468820de122358731441fc3b88911a1e60d48d8a24984684308d24c228ce0ee2342246708d24c630be0e318e4682d122194398b60be18c4386f087144224670871cc95)
x87_h44_4_146)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_148 : ClosedState 86 238 (0x4008000000000000000000, 0x80000000000000003ff4a67555190000000000) :=
(br 59
(k 7 11 0x19c9085b23418c358531141e84a42783b0b62483f83917c17c498948ed076318450630fe299122680c68e9292343ac399261b618c2284887e2f8aa0920e46e8c703185b09624cdf1da46489174354468b106686308a2bc891341240e8aa08a3b41ac8d1746f)
(k 8 17 0x1261342e92212411a2e84889a154890dd0761fe1342e91a06218c2685b2245f11708a16c2fc9304525209c1d8c50a62e8154871070762e9171241742a8c601383b21c550b304e0ec5d0891ba1122f8c6488108530431261a84384f494488438be0b64441886310e10c488931748d091126268d61260d41d86303d2342286a83d0fe24c6c88708a02407a448228931ac2491a10e1123588d2440f44689117c5d02f82946c248498498a603a13c1d8b60763180e8be11a24c2f8871740c62344f06e16c450fe4489a0d621c09c39092244551bc1742345e814c1c88d2244d11d1ce114468ba05a0ec4488d0891345521c07a0870e41d82d0872344d1130c621c468ba448de33819c8d07a20e2d8378870c60bc4503b12207624c672220fe234258451262d89a0920822448d11235812c2446b0910fe4489a11a2e8a603b2242e844844922318be08a09c4384d0a618c2483107b90e24c1145b09a18c8915473))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_149 : ClosedState 86 238 (0x4008000000000000000000, 0x80000000000000003ff0a67555190000000000) :=
(br 74
(k 7 15 0x8d1222a8770889122c42245b1221dc0dc3f8922e83f89a358208bb0708ba2341c8911ac3b8be0332262a88486b062468438411222e8ce0d614c124550870872222a84d2342443f85f06621c5d1cc23429845122174154268910ba3f82245509a174488e611a3b83f88d112358c60d5076448551220320f41d84387f2445d08908a2442e88d19c6f)
x87_h44_4_148)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_150 : ClosedState 86 238 (0x4008000000000000000000, 0x80000000000000003ff0a67555180000000000) :=
(br 40
(k 7 15 0x37c2520c46708a15441c5b1cc24c438d90720c621c18c49a16114890fd2442e8d60e60271ac09c730b61141d84d22411a438c60d62e8a612622e18c0ec3191207e1ac911cc2442346b0ba438be0bf06613c0f4228498aa12c8906b0b60ec910ba3244919a08d1128b8448550fc5f1dc05b2246b03591a1742d8468c63b92a03d08a3b87305d05a1ca26845126448488772546f)
x87_h44_4_149)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_151 : ClosedState 86 238 (0x4008000000000000000000, 0x80000000000000003ff0a67554180000000000) :=
(br 48
(k 7 16 0x4942f91a0ba3b82542481f89517c8d0dd224488e601347c2789108924e174772562341dc488e6498124770490aa38c198b72241cc8d18c1243982e8730c64488d03b8ba1444692a3384a48b8df0c6172135252249581246b82f0761ac891fe3842a891234244730df22e0ec488930721541ac1d91a2f88c8358630ce468488e61dc951bc4944483982e85312c1f8cf2340ba224468964841e8c61ae3842a87312a1346f1262447f)
x87_h44_4_150)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_152 : ClosedState 86 238 (0x4008000000000000000000, 0x80000000000000003ff0a67554080000000000) :=
(br 44
(k 8 18 0xee08a43824c77076378438931ac2881047f0ee318154870a21bc670450de0d41dc298351441e8331cc1dc07a4749307e938358332168f81ac828772520fc9306b0be4387f24e1544508708a12c4d02a96e37c1dc3783b1341f85307710e338c606a10e1dc4d08a2891204917c4544552512637837c43a4a14c6b06b18c17c3588919c3b91a08d18c75818cbb05f24c3f88d1223781b85312249c468d60451264386b19c1bc7308d16a3b8ba0492363185d0e703b2244886585d1a6468511bc03d174319122344885308d1447387f1ac11a4386f23a338229090aa1bc22e588c908a3185d1cc95)
x87_h44_4_151)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_153 : ClosedState 86 238 (0x4008000000000000000000, 0x80000000000000003ff0a67550080000000000) :=
(br 50
(k 8 16 0x14422849a3a0db37c2683f09624c1b82f0cf09624c5b2342349508284b234488c609304b0b224c278671248888f8be468308b525417c4a8ba3b8094248611ae268671b20631dc359220672343b86b0a24a8de04107e4684684108d1646302448d24c318411142543903191a24c488ba0e60d6488951bc7f0530923147885b08202d244288b112b2060bc8d0910911242889a1252344a84905e228e622e2444a8510563782681c8910b2468950e91446b10b0310a246825826a124642d8732441740bc8d0722c8ce0ba4348c92b24c87)
x87_h44_4_152)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_154 : ClosedState 86 238 (0x4003080000000000000000, 0x80000000000000003ff8000000280000000000) :=
(br 46
(k 6 10 0x8904f0fe10c390831c41c4448aa0861c42786514c1fc368710ca1648b1291161543f83903b1c422c6309a96873)
(k 8 20 0x1023585f0288d624812d251be2142f86b13418a2dc6d10a278124268d620c5304910a1b414442a5a3782f8ff07638c1684910a092378aa02b06a214510921aa204530490a62144f0ff0ee0b4248aa1346903d10645410a2986d0aa13434a5a388348770d6134428e60521343581b4450e21241ac4d0aa4182a86d05e2145112b0e2378ce0620ec17c388690de5d8eb04911412c2a82b0d617c6d04705e17c4f1be0be05c178ce08e398771941b4148890922143883b87140c1dc2690210a1c4408a61ba1bc5501695e32c6f8d610610a14d2b25a374398d202e144178ce0e2124348530d61546518c09a3586708a1c43b86f0aa14419c3892d0de328608f937c1443792b1b4399160710de2989483d0e22f8690710962a8102238550928e82f0be22e22869194268fe06605310a8b86d1443742911f10a1342a88b11c3dc4286d194154328288351129686d1bc59))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_155 : ClosedState 86 238 (0x4003080000000000000000, 0x80000000000000003ff8000000080000000000) :=
(br 45
(k 4 9 0x48c134830ca22419c31859102102938650da41d2d)
x87_h44_4_154)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_156 : ClosedState 86 238 (0x4003080000000000000000, 0x80000000000000003ff8000000000000000000) :=
(br 43
(k 6 11 0x721548ba4e3143885311b20e12429836871102969fa05618c3887f37c08e739051ba1dc2d86522c0dc228530454b485)
x87_h44_4_155)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_157 : ClosedState 86 238 (0x4003000000100000000000, 0x80000000000000003ff8180030000000000000) :=
(br 50
(k 5 12 0x3f8810ce22c428788ee1b405c2e87748414c0b83f06f0ee2488506f174630630bc2dc3388520e2d8df)
(k 8 20 0x511fe0924845982d1021fc2041c89a9481fc4d1fa0dc670771b422c1d87d25a37873027a4a30c908738fe0ce1bc8d1be0bc0bc1f8730ce1bc450731341b8ba1270a65e90523a1bc1f44707b2523b86d07d234610770ce1fc11c468eb07a968e224e1cc1d86f1be06e1249183b0e63e82286f0d41241d8730f41dc4587f0ce1242044f0e62687191f0922a8398da1be1fc19c390e21b45d08116637c388338771341b84907607a19c512345f0030c20ec378730030761444506a06e168829070f42043989a0ce1ec550731b44143386f234388b607a10c2782787f4ac1240f47b03f0f63e81c8ee2f83f823a5a3886f0e60f61cc3886f0730fe1bc4f1741bc408e30e61748b07e96e0d46f8711841c41988d19c1bc1e8730ba368ae0f91c42284f0339020762d83883b0f64681f83308a16c3e8929490a0e71b62d52b02e1110be3e494a562083987f08e2343787117463))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_158 : ClosedState 86 238 (0x4003000000100000000000, 0x80000000000000003ff8080030000000000000) :=
(br 68
(k 5 13 0x378470a216c9492d1fe06e1d81cd1f1fe1743d8851341ec39a4e0a20fc1552d17c30863)
x87_h44_4_157)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_159 : ClosedState 86 238 (0x4003000000100000000000, 0x80000000000000003ff8080020000000000000) :=
(br 52
(k 6 15 0x4482b8be13c0dc3387305a0f41984f45c0b6448630f61fc3b8aa2521c41b8530662e8198510a61dc650730b61ec6d0de1ee3fc8386f0e2468318368ff4a485)
x87_h44_4_158)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_160 : ClosedState 86 238 (0x4003000000100000000000, 0x80000000000000003ff8080000000000000000) :=
(br 53
(k 6 14 0x1dc6986f0e60921c46f8560e28488d01d84f0ba154328df0ac8486d22c4a44690a2124481c8f509a16c6f87111a308214b50c20dc3788d1be22c63)
x87_h44_4_159)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_161 : ClosedState 86 238 (0x4003000000200000000000, 0x80000000000000003ff8180000100000000000) :=
(br 51
(k 6 12 0xdb2161b60da1ec3f89a106234491162f84086d11a2144586f14c1169184d216358214918f90da598db1163280d259a5222c710af11a1c463)
(k 8 20 0x1247183106b20436880a0607f0d21cc8e88a18a104299021ac36a560388923e411c3f88504cb307b0ba1a44503f08e1fc298690d64086d4a41544687106220cdb0690da1bc1ec7e8df17c238710fd0ba214378d61c8958398ba1b41b4551291b24048d0358830fa9590a11a1b4428721d81ec208470ba1b434a520ba1444086d20c074468390de3589e0811ec3685d0e609e358711343740923e8550a21ec1f48117c11a3e8ba1b43781f42a88d17c9184f0de1346b0e24581b52903b4ac4ac278391b64184d12b11a0e44184d1ac36c1b86f1c4570570fe48c6b8bf23a08a234368068f60ec1a83f0e60fa0741e88d124428be23a1ec6e92314c4ac9485310a2388e923134388208df0ba358938431ca2147b83709e0962344287f11c2b9063083ac2888d24e15c830e231813c23a1a07615c9585a06c0a42487e02e1062e82f08e3182a88d1ac65))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_162 : ClosedState 86 238 (0x4003000000200000000000, 0x80000000000000003ff8080000100000000000) :=
(br 68
(k 4 8 0x1c43687d0511541c422c670aa9486325607e13cdf)
x87_h44_4_161)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_163 : ClosedState 86 238 (0x4003000000000000000000, 0x80000000000000003ff818000f780000000000) :=
(br 52
(k 7 15 0x3788a09e12c40a5204745c468598db0ee2a81bd171fe1b44684308e2881fc4512c11c1788d0861022587f1348303b86a0964285511a0f6268d60961fc1dc2a8850fe948e209e11a6a8490e206213c6b102298468c509a06c7c81f21a2521c4d70430da4b4958770ec0d40e8850e22342689210a234268ff1442142688d1ac5f)
(k 8 18 0x198472043648507f1f24188a1020f44103f0724a420c7f1242144d03707a21406e928471f46f8a217200c1d86e89e252144851f222c418491540dc09e3e8553d41f4145293141f46290621a728628e521410c288811623142484d4948d05107a0a62482889a102258550ff07d2041c8748920aa2344d4ac7703b91a3c42fc5f0aa20c0962383f0fe20c12c5f04b15420c2a89a968e20770a41986081f8770320ec1c89a14c2a84f20c12c278770f44b41f87708313c511b41f42482488517c2a88b03b1162886d08313c1aa1b4770fa1ea2fa563780fa14422a423d41144d17c2fc1e8da3983684b0aa1441781d91f0a6154bf0af1be0fa4ac370e21cc5f0490da1547a8df13c3782f8370e213c3989a0fa30c13c2aa523b81c4af1ee33c09e11d1709a9486f0374ac830d308e1dc958732340bc1f8388f31341c43e88d17e2045303311a0bc5503f0a22f81f4510821342a88113c1446f22c6b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_164 : ClosedState 86 238 (0x4003000000000000000000, 0x80000000000000003ff8180007780000000000) :=
(br 51
(k 7 17 0xa617d1710a0ee0a61bc4188a2145108205123e2286f1244145e807c450721448513447c7f81789a1dc6f86f154102418510de3681dc8325a39c378e21cc0a21243685520c0e8418a602f2042487b10a07c5f06d0a21ec3989a1c4690710450e22f84b0a61042483489a17a104551fc1444082588a4b43891a22e14443c36a521c48b)
x87_h44_4_163)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_165 : ClosedState 86 238 (0x4003000000000000000000, 0x80000000000000003ff8180003780000000000) :=
(br 50
(k 8 18 0x2560ee41c210770541681f4b30da1cc3b8d512c4b43312b0ee0b46f0d50a61fc1f88a03f17c2084d08e12c278770a640837c5f0de05c1787708e07e11c398771345102f08e0e2968730ee868138e51aa4543b92506f84d0e61f45f05e0fc3b8a207312c8587d11c1dd0d23437c2782f0ee3582784685117c2986f0e60a60bc3790625a388770e3134124698771be1cc278d63481c4cb0961be2792d2561340bc388aa1c211c468a60661444088d1ac6703b86d11a2886a86d12c0ec4507d0fe1dc2d0511c240809c258512341e86f0d61344086d4b48b)
x87_h44_4_164)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_166 : ClosedState 86 238 (0x4003000000000000000000, 0x80000000000000003ff8180001780000000000) :=
(br 49
(k 8 19 0xbe0e6228410ee3e8490771542686d073106288418bd0da2046a8714b40aa4184d0da1c414c8105107a3b83888e9485a90b08e1443785321441c1f8530e22141f43888533c0e42892b1bc3b83b9be3581781084917c20c278a20ee2384d085102298214af0ee37c6b0e23483987f028906428810ff10a0bc2086f1543684ac7708314c4d0e2338628e520e05c1683888e0bc3b8378510a62283345f08e05c1787709e0ee358d23282bc250af0e61342f92736c0b8838470fe20836c4195e19c3f89e0de5886b02a84f2ccdf2341ac45c3e86b4b48b)
x87_h44_4_165)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_167 : ClosedState 86 238 (0x4003000000000000000000, 0x80000000000000003ff8180000780000000000) :=
(br 48
(k 8 24 0x1f05309a12c1a8432044742887d1241025b8d70ec04e3e81d90212c4541d8454ac3705306a1042281f45f0a61d84d08112c3f01b84d0fa12c299022382f440a5a20c4f0e51a61548a8810ff1021552b1dc3981ecb71061dc2cc2283b106968731c448c46891a561cc3b8de07d1062f83f08112c2786f02b14c388770e636806e234278be3d84902f8472cc4684d214388279be35835c5f0e613c3782a8ee08317c218730de1a84688511c2045307710a0744684d1ac690298271022f82d06f09e0d62391a24a2287719435c0b83708e0d2234270260742284f0b504f07e328532042a8771fc0e6938e70e724e3b8468aa1061543488a3180de469ca3d41fce71291021ccb706b0fa1c4471ae0de35d0507d0fe13c73a4a20a374378731dc1fc2f92d0ee3291608148c2888d01ca521547704109a4189485511a298948e111a3283287b0651542688d10a3583288d1c467)
x87_h44_4_166)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_168 : ClosedState 86 238 (0x4002060000000000000000, 0x80000000000000003ff9104000280000000000) :=
(br 48
(k 6 13 0xd67b91502aa461b42486517c0a618d1504d08a729251fc2785b8d11b61b40b8269ca4781a86f09209223d2b0dc06e5b88f25409e2f84511a08a4048f12a3381d48f84d42c18c478d223447)
(k 8 22 0x5787508e1fc16610c2384b12a3485986f1045f12b22e1fc3a8a620212c1bc5f12b14c4906f13c1042489a02f11e12c691171bc1c8471441a44752915414c0e42088a144278550411346704509a1540aa6082b1a4404491ac0ec2481d84b072288da0aa14c2f8670d21240d24783b09214c2a8a244c8d04b07f0aa1152904b09a1fc29a5611c2346703b1b47102388d1041485c8eb05a348168f11c6288f608612c248510261ac3884691f08f254188132cc3dc47a2e0921c42984b1b41bcdb0298fe0bc3787609623412c468a21c42489a11e2349191313c650690e21441e85882f0a62dc2706909617c1c424a52038378490d217c3f846a5a1b83487f0be4a4170510420a43492a0e2134248510d22342988e1d61342a8370e22bc4684f0a23381c824a4642c23c2f8d21441a47119463))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_169 : ClosedState 86 238 (0x4002060000000000000000, 0x80000000000000003ff9104000080000000000) :=
(br 45
(k 7 15 0x4a8db07f1142a84d0630aa1fc490a20a22342682286309a13d2912a11c61095082124268479230e4308ca12a0642085119c2543285507e1142682792b12a308491ac0ec328da0ce0ce9582f06e11c710cf08e13c7b07106a13475)
x87_h44_4_168)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_170 : ClosedState 86 238 (0x4002060000000000000000, 0x80000000000000003ff9100000080000000000) :=
(br 62
(k 6 14 0x450a210c238490960922785504b09e1246b10d11e46c288c609e11c478c204f1842888f0920c2348be21a1247103897225636c27a5223c5b)
x87_h44_4_169)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_171 : ClosedState 86 238 (0x4002060000000000000000, 0x80000000000000003ff9100000000000000000) :=
(br 43
(k 4 7 0x821243482f90f0fa14c3482f8491bd2b)
x87_h44_4_170)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_172 : ClosedState 86 238 (0x4002020000000000000000, 0x80000000000000003ff9140000680000000000) :=
(br 48
(k 8 17 0x4511e1b42781b4b54a407b0da958ed2521380907f0a60dc23a3e24e37c238d63e82284d0da0760be9586e23c3287509e16a14c3a88e4082042788f49c6f8969271025d86785b8531947f2340864ac810ca1fc368ee0472dc378771c43d47384b0b71ce10c5f08d0ea3f82348a9ce14c4f0de0a22343a88f0dc212234810ea11a2786b08f1bc2c4228e711a3f88e1dc950e71271ce1a43689523c2786f09504f204370370de1e83e8b70de2888d0391021d4298710fa13c4686f11c06a938511dc6301aa4e2342a8968b503308a408690522342892a11a3281952b1c467)
(k 8 21 0x5c83908d0c62884907504918c1e9021021f4208d61023283e8958720fa1143284d10446c958920c611406424a5207a958d20a61f4268751c47f1230ca1f42541d52312425439031182348510e22a82c4958820a42542287d1241c80f92b07603e1245892a23c6903b92a23c511131d60ca18c2685309e0c613c5f4ac4442884d46c2bc6f89640813c3190206414818c810ea305110ee8f84452b25a388da0a20a21dc6d041041072278630a611e228578920920b4208630a214ccf17248c1860dc20a4e2e4050fd0da18c0c83605e23c3186209214477017c951242085111c8104d0811942891a0492545506d0411243185308e1624041dc4d254468d22360f4114969022343687f1c467))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_173 : ClosedState 86 238 (0x4002020000000000000000, 0x80000000000000003ff9140000600000000000) :=
(br 43
(k 6 12 0xaa0e41884d0d21241f4711fc11e2e48109a1444685508d1a4388e519c0e2168691021440e43f82491a0a219c810811a438a5223e4a83488d0e21f41a85118c61)
x87_h44_4_172)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_174 : ClosedState 86 238 (0x4002020000000000000000, 0x80000000000000003ff9140000200000000000) :=
(br 46
(k 8 16 0x8c258950ea1f4490490ea1880c83d0921f4410450ee348710952362520c4c10d2144388aa12b12a2483925a15411c511022782187b09e0c6938c30e70a214c810810a209e18d2d1d41bc8d81f06210c348551150aa6092a0f615c278961c415c3f84f0de18c8d18420413c378920641483911b23e4ac5104f0de1dc6104385f204690e23680144383d2041942186f124134408820e4364510951840f44689510e34824873902368ce15e1c41c44a8da11a45c670710fa2543686f1846b)
x87_h44_4_173)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_175 : ClosedState 86 238 (0x4002020000000000000000, 0x80000000000000003ff9140000000000000000) :=
(br 45
(k 8 18 0xa42486b06b09211a3385b96611a2cc1c8c64080c839102268908671442345501ed2b1b64a47d11a1546911b1e6104288468510829681243e91a0fa29a560e42683e88113c5d12909e1242b88f0531fc39c7a8470ae09e15c5d07a1142690201da2634c248691f40285b8691040644d2346104111a0e42484788118423c1382f05a15c3f88d0c6348ca0eb11c1f9210c20ca1342a8ce1a219c7f1c41660d23ea4e1c404a114810ca1c46102f9023543284f12c0d212c811746d1270a206a194610da08e4083e8408710fe8788d0510c22044f16e0fa2e85a86d1ad2d1d412c3286911a1b4424298e924a958469b60da1d8238810ba1be4689a0f61943689e11e1b45101b05d11a3f8690ca1b41b4511840ba1b52b04a37c6d84089a0e4288690510da308c605111a1852d1d43ac7e8070df13c4786d0df11e308d64a83e85d09a1442a820495092328958db0720724a8d20692d48685d1b40a21f52d1d487)
x87_h44_4_174)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_176 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff912000e780000000000) :=
(br 52
(k 7 12 0x3344904314c11c3785f1441243789e4282047681e8494a45f09a3f84288f0ea39814c8509a1dc5502147d11e278478731442a84d0810810de958be3689491b0be1a21144084d1fc3981dd2b2522a8e20494a48a8530161cc1bc398da10a0c43989e0de4ac8987115495)
(k 8 14 0x1042682684921414421881081072958fa2523a87701144589e134411292562480e44589508e4283b89e288de1cc2147884904590a10a1ea5603307a1d84714c0bc4086784b2145109a1cc7101bc0e4850ee1f4b14ac3a84a87f0e610a1a88204f0ee22c6f0e60458fa958be25451075a2210a258770e6388aa23a2d41e8290661bc1bc3e8921041243889a0920ee23c950e21d45507a8960cc428730de134478951444ac8988104786f1f4738331022545113c6d07507d0821bc1e8378924287103e83d0711bc204368714ac4a9162f80be1d41f02a0cc4a8851b44b0bf1cc49c3e87512a1bc5112b092104288711022682152b0ea1c411c458711041c4398751441c4951546b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_177 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120006780000000000) :=
(br 51
(k 6 11 0x3e1ac810aa0524289519212a214204429ba1c43d04f09a22c368390531c4248de1024ac4a85508b214510490aa17c1543a8811c4268188491022988786f25469)
x87_h44_4_176)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_178 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120002780000000000) :=
(br 50
(k 8 19 0x3985f90f09617c2a92a3883983885f0aa4a8751243e82f8868731e23882a8950fa22c8e8150be2490a0e21161141f84d08e12a248751fc0ec7c90a1543903983b12437c250620f4278550378470e65f8b52143e8820ea22c4ac4904590a1d45312a10a10a8c82712a278458731c6254551443340d41d8510960622390a1162781fc470a61141d87709613c3d2041042487112b0de4a82584d09e408378851446d0248510fa45811c2590212428a5a4ac2a8730ea0491025a92a358358530be0de1247f12b09a1443b8e60ee204268450f444417c850a62782ed29154690298e20be1ac410721d439c378921c217c510e7116408ce0721f44a8810920ce2043e84f0aa09e1ac3b8731b45112d1a48f)
x87_h44_4_177)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_179 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120000780000000000) :=
(br 49
(k 7 14 0x2485121e06f1242890a10f2543587386f0e6478da1021020da8e90a1022889a08b20409a12c8512a22c39095104254490850de288ca024a56428aa0ce1cc17c2986b11e11e1ac392142ec3985509e19c9509509a368d206508a9182786540c1442786520420816865086214691f425a0fa1b4349928e82388525a848204bf21e1a46511b0a222c254671bc71)
x87_h44_4_178)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_180 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120000680000000000) :=
(br 44
(k 7 17 0x378bf06e10c950732564084a8f11ce1e8378920ee1cc3789e06f0be1ac9515417e4a8811942046902908e1a40ea1d80322c2a85107f25a398e20de1543486519c0411bc3492a3688e8530a21941a42391d4a48508f8298c63f87886522c32c0d8311ee12c6d0f12147d)
x87_h44_4_179)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_181 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120000280000000000) :=
(br 46
(k 7 14 0x5202c0a83d0b511c2548f84f0de248390951a242c4083588f1b44109511613c2a8730810d6368a21021b45908b09e164204670e6124204511944b44842a8732546912d0e63883287f0aa13c9181c875116204278554b47d)
x87_h44_4_180)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_182 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120000080000000000) :=
(br 45
(k 7 18 0x2e84509a4785e80d09e3e87507505347c918ca06f08a0ec7d1021643286d11e358148630721442384d0a604f144188fa1c646c810ce1643982fc2690a1f42a8510b23584283519410c1f51b1a41f45a8da9589387511b11e175230f11f23f4410511021690f02e8da144550db0ea3482885d1bc0d22052706e1141ac3aa321027e86f1cc95)
x87_h44_4_181)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_183 : ClosedState 86 238 (0x4002080000000000000000, 0x80000000000000003ff9120000000000000000) :=
(br 43
(k 8 15 0x1ce9390f22e11e3684789a0ee2781e84924e1643683186d1162d92a0a20724587f082164248124478da18c4f0b63e8208490238a2104951542d4218490ce08e968bf05525411c7d0b62e8288410b21d61641a8fe0a22044f0ce154062408950a21646d07d0820d45b19407a334248fe25449c7303d0a23384a92716c2a83e88f12a1dc398da348228238fa1443280f45f0ca0d42886d4ac938248593c436c6c86304f0aa2691e4280f8878eb0921cc4705f1441b43305f19471)
x87_h44_4_182)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_184 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff98a000b780000000000) :=
(br 52
(k 6 9 0x9512c2883784308e2983143a8961bc288e61820ea3985303a8e610c6090a0e62345a8a22781d44f06b4b41b85a84d11a238178370ee288aa10a0842687307d05e1dc1b8960420ac3788513c2a86a88114c6d)
(k 8 19 0xfc468470e20f6104239131fa0f42484d0e29686b86f0ea4a8238708710770e4491021343e9160e2104268750920ec12c11c208de1ec268714ac35c2392a4282584710a0ee398204248714b4428950e110a1f4239162f8888de2883e83987d082248510ea0a24a8949112140424083d25607b47c3a92a12a2482485109a1d48517c4f01445f08e1f48b08184312a378078be0dc3a84f08e428a603f1f46286b82f0ee2ec268e608e0dc3985f1d436c20a520520964243d066212238258770e6288e22a83985983f12c0746f0810821f42481f8760e24584b11f07e07e3ea562545f07d1ea1bc388a60be1dc1f4530de2544f0dd0e1066218151546d0510661dc4686f023a4a23607c1e82a892959ce03784a49c4684b2d413c1e8da9489281608414c738550960fc0961d5252129686e11617837827892144408750e61b42343b8aa4a86c8130da07e1bc2f8730a2969291c46b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_185 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff98a0003780000000000) :=
(br 51
(k 8 20 0x1250e21d40f4350848ea0d44701a89213c168390a63781bc2984f25211c750810de1c43d1042e4238f50de2882587b0ea07c03a0e42302e1d42782f0a6378248730d41bc5102796a2389a16244c8484f08e0f61d4511541c42a8751a60e21cc1cc810ea2383a8710a61cc6f0e109617c2a86f1449504d0de09a2984f01f0e6238510c91a62a90a0c110a5a8c90330720fc2587a1aa378da071066248310710e42149388205f06e248730e22143d0aa1a63688f88b1446b08785207c0bc3b87a0cc238678a209e0b4288951bc6907b0a611c3582545f20a05c6b8470a6968029131ee25435a560814b49586b13c8d)
x87_h44_4_184)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_186 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff98a0001780000000000) :=
(br 49
(k 6 11 0x4b252054484258772542d4670771d41161f8370ee8e80852b09e1d49486711c1f40bc3a8210823688b1271cc254671bc22c3384289e1161ac310671541547314419c1c433a564a48d)
x87_h44_4_185)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_187 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff98a0000780000000000) :=
(br 48
(k 7 17 0x2145a820439a4a1540fc710bd10233a5a0710aa3b83f4a44b4599291bc24a96929069214470010161da1e85512d2522144703f0663886b8951bc6b12d08e24a19c850850ce2a8731440960ce4aa4e3188482506a1143884d0aa24e4741f86f4a47b0828514946185508642447c3d8554a47d0338771c41585508e01e847114108e230c408510aa9691609e20a384408490530f63ea5a0de1ac738474a48d)
x87_h44_4_186)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_188 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff98a0000700000000000) :=
(br 43
(k 8 17 0x4941f87b0e21241883f48109a3952d12a0811f41a8450532341f85104b4a40e68f86f2546105aa5a1c43b87307e22a1cc510431f42546115412a3983b82f1541543e8d212a3089e23a0ec358530e207a2d4378530e295860a522541c43f1b40523987706611c1cc5511f1441248d8de1ae3083789507e35c6d0228da1842f8470a21dc7d02a8510fa5785f1ae1dc378d64586302f16a0cc898c907306b4940e8331161245100e89a124388390d21b4168950a23784a8170e60bc3591a338628e107e0cc238114fd09a44c388474ac1bc6686b1c20f42392a0e63fc4a8a218c85)
x87_h44_4_187)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_189 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff90a0000700000000000) :=
(br 71
(k 8 19 0x42c5f0bb1b42a81e88d17642c238531a408e198390d22346705d8da13c3485500b19d290278e50922f8530ee0771cc5504d1a4318318318921042a8390d233a560d218c2985f06306913c672162582482f8730c64284f04310a2a82f8690ea1dcbb0630d28583483b84e39c378ce28817d0b0a206218d2b1ac1cc278770be19c4692936c3943986b0da0ee18c1a4670da11a37a523081ad2b0d218c1a43187715418c3b89e1841a43581d06218c670da2b8234235090d2338218da184810570d20d23983bc4689e1143b8aa24e1f4468771847b)
x87_h44_4_188)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_190 : ClosedState 86 238 (0x4002100000000000000000, 0x80000000000000003ff90a0000300000000000) :=
(br 46
(k 6 9 0x9288d0de968c20f514410c8d01d12a378ce0de19c30819caf0de2889e0de23a1bc1bc5f4b49485122c25a464458c31bc6d)
x87_h44_4_189)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_191 : ClosedState 86 238 (0x4002040000000000000000, 0x80000000000000003ff99a000f380000000000) :=
(br 52
(k 7 19 0x370620661e83b0ea1020a40f88d12c2cc410169822880988d1245f03d06e1f42a8f60948711141788117c3d8861820ac2488d13c1722f85509e07107694892378730218be25238c1884f0fa248810e6238205090920ac1243789e1cc1ec948730922a8d6242124234431022982386f02f1541b85f07313c8082f86f14495)
(k 8 17 0x3d1c43d87503f86d03506611c7508d08e0cc4d204494238370b31344103d0662342386f1c40c4388389160821c4470de06611c3789a4a88e87107a11c3f8388de0e22042591a248be045a522f8950952fc07306c6987517c36a3a0763c4248731bc5112317209a1242886f0da4a89e0a21243a8410398be0a23792a23a08a3988e9160962880f8de3881045f0721d41fc398e2268aa0821023f8750921443685f83305f234288951c423878838892378958378e211a248aa2980fc1983b08612c238311c4248258470de1d60b43988b17c5106f0be22c618238f6474550710a21b41d84914c17c248378a20761246d13c7d0392360640dc5c84d05342c411232042d41983d08e1bc2044d1240f432c918de0cc0f4471c40f41d45f09e0e223864a56398248d30de1fa1245525417c3d9292346b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_192 : ClosedState 86 238 (0x4002040000000000000000, 0x80000000000000003ff99a0007380000000000) :=
(br 51
(k 6 12 0x1161542e41e8b10d22352305111711a969290de22e1bc551c403222d2925a2982981888a1c4368510aa21a3486f0711023f92a06f2523888786f14c148950721444d0b11021c4104389a606e1c4550552346b)
x87_h44_4_191)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_193 : ClosedState 86 238 (0x4002040000000000000000, 0x80000000000000003ff99a0003380000000000) :=
(br 50
(k 8 17 0xd107b0de9182f2260f614c3a52109a5c8c90098950e62f82f11313c3782588e28824837a5614c2682f0e41ca1f8390760cc2582f08e14c1442f8de3882f83b08e12c278430a64084082b04e1cc278c905e0923783784f0e62044d1ac0961cc4725a13c0b82f04f25645c5f1210861cc1382f05f13c511a445c8a8f70510e21ac379ca08617c2582f09e1ad2501b0de14c472340be238144388be968708512541c4468b90e63784f22c14c2bc5f1230a21c42f08b15e2381f8430810e2238411fc2dc3f8471162a86f06b23467)
x87_h44_4_192)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_194 : ClosedState 86 238 (0x4002040000000000000000, 0x80000000000000003ff99a0001380000000000) :=
(br 49
(k 8 16 0x2f8750bf1ac2687d49c0921b50b0e60bc1c8291bc1f2389270f91241c88a0e21f42681c8311143e44911c0de1250b0aa3e45105508a1b4288210ea172054148510de4447106d0423e8388511024a8968b504909a4086d1ad1d0710b51241e81a8722043383788e17e2045114c0bc7c82bc3f84e8591d02e0260841e84b11c6507ca4e0761f43687347417c6f82f06e474278d614c1fc2784703d1242187319410c2483709e1b42f823a3a4a88e83e88e254511a409c1b8750bf0be3885c8a61346b81245f0a635c4704720e394650d619c8d)
x87_h44_4_193)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_195 : ClosedState 86 238 (0x4002040000000000000000, 0x80000000000000003ff99a0000380000000000) :=
(br 48
(k 8 21 0x42446828a0a2d44243aa4e1fe1341387104b0a23e8948430fa32a4a05f0a60d4269ee35c17c7111611a1c4b709607117c258fa17e17c468d61f8728550920aa124650e20be2687d0e514c258fe0fe37c2683a96e05c4f0918df414938e50ca1c449c6b1bc4744081f50110213d2b0dc2043dc0984b1943e84086514c084258d60d21fc358811140fa958810dc234408450a2268188450761940ed2b2522347111c22a878550d21343780fc2785508e2f85309a115230c308a0cc2388d1c41546b19c12c3782583317c19c450471441141985108e40820a0a20a1bd1d01d8be1bc278670470de358d24a842cb517e13c3783f8d219c216578370961a45f87d0a62388e84f0ce1bc5106723463)
x87_h44_4_194)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_196 : ClosedState 86 238 (0x4002000000080000000000, 0x80000000000000003ff91e0155000000000000) :=
(br 46
(k 7 13 0x3219c4584f0e612a2d82988b0e60fc3d0bf12a0e61343b91a1bc4904591a3841090b0e449c4a83d12b15425449236208468950950a41e83306b0e622c5b0c42345f8470de22c3983789e19c5903988b204204918922560e44106f0e62042788b1647d)
(k 8 18 0x8d88d87712412a3387b06b08e2346304314c2f87688b0c41a89483708625210c2792a19c49c1e8d614c3b83388d16a10c1e87709e47834427a4e1f88a09508a17c1cc2f85211d270961dc16c8d06a2482588b0d61dc0f42492d0ee3981ad2d0ee278468370962d89a40816c3386308e1cc410f112408b4acb10721243d8620d60d623cb90209629191b1231248d1541ec1dc46c8d1021023191608122c4f12912a134478ce11a11a4086316c378408e628808a5ca561ae02422c3f0860e42782d8770e613c4520449c258550b722c1ec4f0fe1cc378820aa0f64ac7306e10c08e2048d2264587e88f0d911a9281f88d22c5b1443447e8458b623c1ac3b90b246948923e80a8938151f44a89191a11c2347b0de04a86a2f815840a4634c6b07d11a0d4630de45847445a5a0f449c22d2d0923e85f92a3983984091625422c3b8731bc4f0950f61cc378d319c59))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_197 : ClosedState 86 238 (0x4002000000080000000000, 0x80000000000000003ff91e0154000000000000) :=
(br 48
(k 7 19 0x1a40a5606611c0cc2385b09c0cc239021743da3e07b2042e87e0b42d419847024072138810660f60484f1444742387718c7d03907607e2051309203e0dc248be4688d9110b906a408730ce1dc3792a09209c0486310217e4a84087b1742044a91a29808b4143b87a474199271f42285a8bf1160cc9511b0a62386f1151ba1ec3785f2345901683f1f42285503f2344a8468670de1f41f45b1440ee1fc3d0b22342046718c8f)
x87_h44_4_196)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_198 : ClosedState 86 238 (0x4002000000080000000000, 0x80000000000000003ff91e0150000000000000) :=
(br 50
(k 7 15 0x46408b90fa11a1f441127062234591fc3241c88f08d0a20c5232262a82dc3d85309c1f80911e1dc49c3b87f0a6408478510ee4a86f88f0de1ec8d1840ba12c8108f0d64a84091a11a2546116c3342d84b0ba0f61bc9511a3384089512d18425440863164454409131448b)
x87_h44_4_197)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_199 : ClosedState 86 238 (0x4002000000080000000000, 0x80000000000000003ff91e0140000000000000) :=
(br 52
(k 7 14 0xf42d8398430c23742786707a16c5d06285d11e3f85b19413c4d02483d0aa3f86106516c164298654b43991a0b322e01a234631fc2c48484f18409e8d8218814a44905988d0ca4084089e1fc3083b1a208e234308c62d8fa03188f19c2783386116c810e61dc95)
x87_h44_4_198)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_200 : ClosedState 86 238 (0x4002000000080000000000, 0x80000000000000003ff91e0100000000000000) :=
(br 54
(k 7 20 0x1d60848d91722212c458958ee1cc5900b1444b4958d20460bc1cc351111ac49c5f0761340cc1e89614c810490e6144348770d64a83e84d0692545b06b06b2045d0948352041f44a9050aa288590d24780cc2da3e0240b635c048b30f63e8532044a84a87e23c16210c7d12a12a478a21146105f2221842984d0e6086040a561843d0a2658731f41a49518c1e208c8884b20401214c478fa254610648771f44a8a216465)
x87_h44_4_199)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_201 : ClosedState 86 238 (0x4002000000080000000000, 0x80000000000000003ff91e0000000000000000) :=
(br 56
(k 7 16 0x2f42482e91320411c3792a0de2c84b1fc204288ce2462042544b0620ca2e8b60ba0c46d01145108e16c14a56398144238490ca1bd2b1dc11c788c90da2421fc238490da2d84b12b166174258aa0814ac098271cc7d04512a1b42d8670731443287718c1f45d8c10d219c4143382f08e1cc358b64682a85d0da1cc47c2a8fa0e64a82f87322a4684687718c61)
x87_h44_4_200)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_202 : ClosedState 86 238 (0x4002000000200000000000, 0x80000000000000003ffd1e0107080000000000) :=
(br 54
(k 6 13 0x8105a8820d4188398290aa288398961aa0ec258d23e820486a4e174530811340e69392b0060ec5904d07533c1d4730ba3584083909a4a48f)
(k 8 19 0x49c258ce0f62284d04509a358958e621e46c0c83584f11e1e86284520222c9489207a1621ed2b0c42042d41aa564a4410470030760dc5f12b11e36c730b308236c6f1162c8fa0920c40922f88f0ce14c810810be14c188398671244d03103907a2f8478de19c590670e604d0fa1048b4a46b2344ac1785305323c4589583a09213c2b0b11ac3789386b09a06610435a524083d8670d60960b4358e6468a20e61242085985323c0f69586211e46c510db1162360c4458390a23d822c2c81e0b46f12319c4ac7308f1ac8d1540923e91d01707e124339020ce0e43785909e3586084908e0a24682687d09640a523a800a05c3988b07e13c179020c44ac410350820bc5104f0ec7d0618fa23c5309a0b10a23e86711e204398d60a22043d8598fa0fa2986b2345d09188a1ac0c43d84e1fc1d85912911e278db0779290963e89384f0a62e8392042a820460840a5a598391b64689386b0350b2948d11d469))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_203 : ClosedState 86 238 (0x4002000000200000000000, 0x80000000000000003ffd1e0007080000000000) :=
(br 56
(k 6 12 0x4142986b1ca0f647c1b43a9029481448d8fa0e70d25c8aa0ce2686d08e9589484087f0aa1b52b1740ec6d88ea563984ac5509a1b441c5d12c4544082d05f0de1d86702f08e17c338921cc8d)
x87_h44_4_202)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_204 : ClosedState 86 238 (0x4002000000200000000000, 0x80000000000000003ff91e0007080000000000) :=
(br 74
(k 8 18 0x47c3388d88b1542688d8351441440e42ca5a0c4750b505246c3a8511bc0fd4ac8991b1d6458751ac1bc691270761bc3a8da0763547084b1c44ac1290309a1bc3a8e60060ec3984583b0e62a8258e21d40e42089a3f8468730fe0e42343986b1240e4208620f61bc2786711a1ac5102f0d60e4710731a45d0511720fe4ac358672061a48d0e61e63840d82d07e1441f0760761282c83d0e42787501f08e1744d0964081c853092154268848531ec234408ce1743486b0da256398938511bc8f)
x87_h44_4_203)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_205 : ClosedState 86 238 (0x4002000000200000000000, 0x80000000000000003ff91e0006080000000000) :=
(br 48
(k 8 17 0xea4088d1251162341041d85f11a1f81d88d10b23a958730dc11a94881076278074270ba3f8fa03f0be3e87f1020563689491a2984088d0b909e4ac7d05d0922988e0814a49189a07507a4084d03b0a600c398fa234368b20fa0fa2347b92746c6f85308d1a41f45d02f8fa13c6d1ac2e41ac3684d0ec0ec7508d0ea4a4490e63888d82e8de0c311a458d61a43883482588d0d2948ea06a1a4730718920ac6f80301a0fc134358ba14c810751b4950f51c21cc3586f0fa204348f70e11b61ac378e7254254738371b48f)
x87_h44_4_204)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_206 : ClosedState 86 238 (0x4002000000200000000000, 0x80000000000000003ff91e0004080000000000) :=
(br 49
(k 8 17 0x820b43484b24e023c310da11cb12529582388f11d4b49490223a4a4478c22121bc3a8760b94944586f1442fc479071ae348fa0e60e62e8750720e622c550391b42888480106e40819c811be23c3986d1a49508f04305e1444091b06a4a88d84911c0bc1f87306e13c2387f17411c4d08f19c8d094a4a4744581290708b1f4269021d40ec478811161bc238478e61d49508112a3484091a2c8968610e60dc1783f0de19c3a88d0f10761cc4086925471)
x87_h44_4_205)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_207 : ClosedState 86 238 (0x4002000000200000000000, 0x80000000000000003ff91e0000080000000000) :=
(br 50
(k 8 19 0x48c898291f41721750f08e9290ea0f8030765a83103b0f4810751c222c398398d64a81d4e30f70ec1ec7306a2c81d8190920f44ac0f5270a641c810e61d44a8d203387b49c189022546d0b318a0ec47c8112a1d4710d90e708e19c4908b0ce2a91a1021c4468e50fa07111a7e87e2522783a92a0a63f82488e3081743384b11a2548109225636c4684f1643448582106a254278c211a3484a8da47822c6fa4a0d47e84911a25422c3988d1740bc7102b0921cc4686923c63)
x87_h44_4_206)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_208 : ClosedState 86 238 (0x4002000000400000000000, 0x80000000000000003ff91e001c280000000000) :=
(br 70
(k 7 15 0x16a10d270320a2204250620721643d0bf0320a48787d0bf08e2c85a8820fa0a46f12b0e47f07f11e002958950de3983d88f1020e623c510721bc22c4083d1644f0708410fa1bc408fe2d49385884f0fa1bc730e70de1648b1241822c4458458951fc410730d622c510720e617c3187d0721bc4915423c4583986f07b09e1fc398fa14c3888f0a438c478953642046e87311e0c84587f11e1c8458630e61042686f12461)
(k 8 19 0x408951230594742542797e03a8b21a22484139c5f88e1ea19823c40a4e1e82384109211e124290663e83e92b12a378fe0491f44784106311e2c86b0228fa23d2b0bf0de4a8e607d4a42fc738be1ac16a9383307a0fa23892102188390e70be2082fd2706611c590770ea1cc1d43187739c9501f84f0ee17d292562545102c8512546f22c12925a2c4458a211c1cc6f0920e6124411f41fc288770c61bc358378e60fe4592a2a83b84106a09e1ec2917e47423c3981f84f4a4958a20ee1983d0de0751fc1dc630960ea2786f11c2689692b1021ec478a60631f4378d60ee0fc2782044923c0647f07509e2583f86e1042a86b0e60ea3792a05111c378358770e61bc9522c61014c4797e39c810630c20b27392a0c61cc204e71444ac5506b8351d21642a92a23c6f1b401f02a11cbf0668e8758730bf0da2a8a203b0e62a92a22e1dc0ea3f8fa2541e8611bc71))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_209 : ClosedState 86 238 (0x4002000000400000000000, 0x80000000000000003ff91e0018280000000000) :=
(br 50
(k 6 12 0x1f420856124474590de0623948d08f2540ac710235230de4a8711cc2043782b0921648b04911a1442e47086f1644583788b2544f)
x87_h44_4_208)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_210 : ClosedState 86 238 (0x4002000000400000000000, 0x80000000000000003ff91e0010280000000000) :=
(br 51
(k 6 13 0x1231230ff1ea0f447a1e11e208652040743287087711e7392a0e112a13d2321e468468590732546f0b509e374398458f61bc1ac8d06f1d45506f0e72546d)
x87_h44_4_209)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_211 : ClosedState 86 238 (0x4002000000400000000000, 0x80000000000000003ff91e0000280000000000) :=
(br 52
(k 6 13 0x14c4783b8fe1cc3284792d13c49c1e88f19c09e1dc7f07f18446d2d23411c258450bf0fe2346106113c184431f40620f47f0ce1cc5906f0e60e62783788d19c2ec378aa4a81bc308732541e8da0aa23471)
x87_h44_4_210)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_212 : ClosedState 86 238 (0x4002000000100000000000, 0x80000000000000003ff99e001e680000000000) :=
(br 70
(k 7 15 0xc4218370298470fa1dc2fa52434718920920ec3d03f08e0dc8100c83d0f62f87708e0823fc6f1fc0424583a862116208510492044f03ba560845883f8e10020848b12b2262083a8622a81d82d06f0be2485787f1a64088989522c61)
(k 8 16 0x920a437a5a1440ea8a8030a20be1d43b0923e80d42687b07a3f9020411f40fa2f87f07a11c8109a1ac17c11c81092958e601ec3fa365a8490511ac1e84d2042a83989692b1440a4238278a22f8fa45834c7d0ea0fa1dc3303907706e408450f40ea0f42687d2043b83f09214c470de308408310470de2483d09a08e34c6486f1fc22c00c7d15407a3e8330de308238128a20fa1fc2582705111d2d1cc710398f109200c1d8fa1d46d04716a49c1e81e8be04b1fc1f8370be368368368f60cc550b507a4080f43a8fe0ea3685513c1d4278de02a48c278470661bc3a8e60df0e62292b0e10de1c83f0df1443a82d11b1348b0369161ec2a8711021cc6b03a88e0fc0f4368be17e1d45302913c3886b04b0661d4730290660fc3a91607e1c46f18495))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_213 : ClosedState 86 238 (0x4002000000100000000000, 0x80000000000000003ff91e001e680000000000) :=
(br 71
(k 7 16 0x1d4238fe0722a8531c21ac3792a0564683a8411d60be1bc5511f1cc7d0730ee11c2985f0d61f43789208d1d416a3e8be1ac3982986b1c24a89e0750520247d07525411c3591a12a1dc6f1842540cc7d127144378da09388e0f44a88d1843043b89e10c81)
x87_h44_4_212)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_214 : ClosedState 86 238 (0x4002000000100000000000, 0x80000000000000003ff91e001c680000000000) :=
(br 49
(k 7 13 0x17e3e87502a1bc17c40840a5a3982c46d8411f45511b11e0f44745884511c378c20c21bc710490aa1843891a17e48c4686f0290960dc4788d0d61c4378c217e1bc358aa2123992a1270f40a8388de2362387d0712341f4468811448b)
x87_h44_4_213)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_215 : ClosedState 86 238 (0x4002000000100000000000, 0x80000000000000003ff91e0018680000000000) :=
(br 50
(k 7 17 0x8b0e62560ea124398410731440903b0a21b42705e1144ad1f02589e1cc3d83f08e1dc611f42463f87b0961543986b05e0e62786f04508e1d48b2540d9484888fe07e1bc238c20610628990322c8d0358470a61dc610410a61e8239164080aa9283f0a63e84907308e4a88d10225a458c623a02c4081852d0e6238330aa1bc8f)
x87_h44_4_214)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_216 : ClosedState 86 238 (0x4002000000100000000000, 0x80000000000000003ff91e0010680000000000) :=
(br 51
(k 5 13 0x24e0cc239092044684688f19408d48c228551fc3888b0f60aa3992a08b1a638484847254410490e23786d)
x87_h44_4_215)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_217 : ClosedState 86 238 (0x4002000000100000000000, 0x80000000000000003ff91e0000680000000000) :=
(br 52
(k 6 15 0x1088f1f43884d0ca1d4468608370860c4410711541f42a88d1022782a8650ea3981d47308113c9502986f2542f87f0ee1f41d88f1b404f49c8111a1021ec950da1bc67)
x87_h44_4_216)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_218 : ClosedState 86 238 (0x4002000001000000000000, 0x80000000000000003ff9de0150780000000000) :=
(br 74
(k 7 20 0x650391252360f45f1fc218228210723b8330771441243f07710229829829a521dc750299021d43284d12c484238948ea1dc2589e23a07e1fc8e85300a03c810ea0ea1b84f0ee09e1545118c4a4708770ea3380b82b09e19c19c239a648c3b8551ac0ea0ad1b1fa19c6f12706e17c0843a8de1943b8671cc0e61dc3786b0a28d8328750d61dd251be23a1ac3b8a619c8b)
(k 8 18 0x144218470a60bf0e648c6b0352462f85349c1ae8789a24a4348a8470ee212338e90d6328598310af1442783b03f0d610c2384f20417c0e42184b08e1b85783b0be2983f0bd1660fc7f09e24e46c238730ca3b81944307a0fc2385320407a11d1b0e617c6b4ac1dc3d83b87249447c3b8aa04f47c0e4271fd2902907a11c0d45103b1540ee8f8ca4588e8278a201a0a69688e318fa09e11c7387f0c617a0c44084f0ce2f80fc3f8471f4408671941bc194770f617c0fe1c80103622c22c338a640818c1c8551dc5787386313c4945f02d1fc7d4a475))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_219 : ClosedState 86 238 (0x4002000001000000000000, 0x80000000000000003ff9de0140780000000000) :=
(br 52
(k 6 13 0xf61042184b07f13c48c32d1b2220d4631f40f636c048fa0471f4199022f85509a01f0663e88114c16a11c278fa1342a8d60be18c278530ee1d42c4670e61bc95)
x87_h44_4_218)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_220 : ClosedState 86 238 (0x4002000001000000000000, 0x80000000000000003ff9de0100780000000000) :=
(br 54
(k 6 13 0xe60492704309e14c1f87b0a21cd1f04b07a4141b8198be3581d8c60198be1143596e39c278371ae4083b8ea075024268690771bc28863053222458348e61ac95)
x87_h44_4_219)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_221 : ClosedState 86 238 (0x4002000001000000000000, 0x80000000000000003ff9de0000780000000000) :=
(br 56
(k 6 13 0xd70ce22c0fc77032a3e1347b0d70ca2cc6f0b311c47c730b31b435c630d60bf44c8e8470663e8218650e61fc39c3f86347c3b87503b1bc95)
x87_h44_4_220)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_222 : ClosedState 86 238 (0x4002000001000000000000, 0x80000000000000003ff99e0000780000000000) :=
(br 70
(k 7 17 0x1f89384902508a408be05a124408a611c2686503a8fa134630651bc46c6b0378631241686522a3883483a8be09e3186b03b0ca3792a06b2546707d0ca0be1ac32a5606f3048a92a19c730258fa17c2083f0951243d8929110f63286711b0ce2384a9291344942486510219c4a8470f6298fe0674540fcdf05f12a194238671023f83f86f0e62043e85f1248b)
x87_h44_4_221)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_223 : ClosedState 86 238 (0x4002000001000000000000, 0x80000000000000003ff91e0000780000000000) :=
(br 71
(k 8 19 0xee3441dc6f4a407e19d2b1c60ea3986b0751bc9512703509a1481685306e12c3d11d1a62883b8ca12a0d41e84d0ca0ee13c4511c43c672041fc3a83f98614c4245f08e3840ea598db12a2a86d8e60561246507319c358238671bc19c239024681cc951021340de25440a521cc8d1a42046d040966344154278774a4166344408770ad2b0250ea05217c5104f11c3b8958aa8d82787b102918344b71ce11c8d1f42045c82d0af05a0783a92b07a2083fc9524e144358961cc3484d0690ea2a8204bf0a21a47d10909e1bc6d0348921fc14c6723463)
x87_h44_4_222)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_224 : ClosedState 86 238 (0x4002000002000000000000, 0x80000000000000003ff91e0001780000000000) :=
(br 69
(k 7 13 0x11c148450821447d06f1c4358289d207112c358212424686707107d1441d46d12b0aa1b46b03d08e1c4289020a6124388ca11709a149230960e22982488e1948d4b42462a86d0ca1ae434710531d41d4368711ac1c43786d14495)
(k 8 18 0x7d07a0ea1141143a8151042486f1fc0823e840a5a39834429902268474408f91cc3b8a20811fc3984112307a1c8510923284084711e04b08a10c7d102134478218451021243a8ca3f8731a40923943b8ca2520d441039092268124810ea3983f87309a0e44f0a208f1cc6925407246c398411f40e61ac490824a82c47d144348aa0ee10923c3485320412c3984107311e348752542546f0811441dc2887f1291d45519c07a23c298298ca408148090d30e47d0530150520ec7d0e61d4478d22561a495034a4a2043386f12a288da21e0dc128510fa0f41f44084d07a1944aa5a0de338878bf07e1441789686e19c4a8da3880d2938772d47290f0690f41aa19440895104348fe08e0b507a9687f1a4408478a22787c90f0ee1d4310328690770ca2881d8691c4408e62562047f1241ae2541b8821621dc490950e63483e8a22a814c491021443483986900a1d47119c8d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_225 : ClosedState 86 238 (0x4002000000000000000000, 0x80000000000000003ff91e007f780000000000) :=
(br 56
(k 7 16 0x17212c468770772544b42f82f07e1dc238eb14c05e0dc2385f1242185f85609417c3b87a2545109511a1443a8de0751442386f13407a1f4b71a63243249589507d08e2546f14c268fe0770a211c8b0fd08e0f47f00307607c258fa0961dc950b90963a8aa0960fc47c5f05f08e1dc5109a11a0841f81f87a08d17c238a21544a84d4b473)
(k 8 19 0x4a40e5232560c4032094188fe1f43983707310c2783b87307311c490731164a43d8824083984f1161241cc470771020fe2491a26811c46826902104958e60ed08e3e84d07e458a216a1041984303308e3982389e1441cc218350721041dc3989a1448d2541041041344787b0623989188d13d2d12d0e64a847c188374b4511d45f0b104922c1244791a09208b2e52d1d41241887d041092968e607b23422c23d2d1d40420fc3d8fa192968e6288198391160723d8770a211e08e2086988b1247325455058a461d4254748298ea2361ec3989a24e4787d1044a44785305d8b10fe94a360aa13c29a562481cc1dc4f1f4458951446f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_226 : ClosedState 86 238 (0x4002000000000000000000, 0x80000000000000003ff91e003f780000000000) :=
(br 54
(k 7 11 0x44c0de05f0f439962958491f402a2fc198be14c11e3e89e408598598e94ac2492a0de13c3948f12710206f0f63e8410aa47a520e61bd2b077232076258478aa0de4592a2884081497e0ee0be5f896a121e81f82f0ee2882f839077144950950cc71)
x87_h44_4_225)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_227 : ClosedState 86 238 (0x4002000000000000000000, 0x80000000000000003ff91e001f780000000000) :=
(br 53
(k 8 17 0x411f448c8112a0711241886f11a0f40bc0c83110227811c3b83107a13c7d10207a07a9591a288278410814ac1252d0e22984d0b50e22042086e86f4b4750b506e3ac248752548b08108211c3a84d11e10209a2883e8820f4478494ac1d447840a464a81f84711f0961352d12a388e60af03b092458731f40e69591a1161244787b0e64a83d81b8470de3e87512a388aa05309e1348101f0662481d43e83e0cc3903310438802c7d0f512c0c8478e611e13c410178fa1c45514405e0dc479020be3887a0e20a20ccd32546d)
x87_h44_4_226)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_228 : ClosedState 86 238 (0x4002000000000000000000, 0x80000000000000003ff91e000f780000000000) :=
(br 52
(k 7 15 0x208fa1d44a82089520408a3e88d0f605a83b1f43da56278968960278814a48d08a4ac4912924e2680c84925a3a8268751c47f038a562344787508f0de1dc27875254730948730d64692b0b30a23883b8732545501da560290662f84d0a60f4810ea23c23c23c4f0be1dc0dc2785f066258732546d)
x87_h44_4_227)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_229 : ClosedState 86 238 (0x4002000000000000000000, 0x80000000000000003ff91e0007780000000000) :=
(br 51
(k 8 17 0x4242384b07225a3144f0a615e35809e5aa4e0cc4a447124254258530952e45100e92a1ac4a4288a6208918248814a40a41884925438412440a462884a8de3a839d091920cc3a9130951021d4218a21bc1cc3789a3882386f07b1661c4188e90d608e2483b8a24a83d86f0a21dc751541dc1dc1dc1aa4e1c41e9021d41dc2886f0e21cc3a85a892154951a4252408710a20cc1542f83b8d2144950951bc6d0550771f24a8124810521d43484a8a22f81dc490d20d22889a0861443785f08e25425423a5a3882a8288690ea204950be1c42588b14c0810e27a84d06e958d64681c82c42544f1142484a847104810950e6102918e70de288188510ee1823a89a11a0ee1443792a2a83a86f11a348938950a21a449c6f1b48f)
x87_h44_4_228)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_230 : ClosedState 86 238 (0x40000000000000004000900000000000000000, 0x80000000000000003ffa050000000000000000) :=
(br 67
(k 7 14 0x104288750fa1b42c81dc369761ec7d9720d2244368368d607a2c8494941ec390430b61cc3d8570a41b43387d82b1cc1983b0a616c3d89a0ea42c16c2488a1c22a9ba0b615c358670b21541cc7512c2ec8c8c30a616c2446b2221ec5d)
(k 8 18 0x1f42a8b60aa0e4268be1dc2981f41d0a62c8610b10821b412c278770b62487b1741ec0fc258aa0961243d8ba07e1343e8b605612c928b20761fc8d85917c394612341242d82e8fb1764689083906e1f41d8531ec450590b617c3e82345f0591cc2a85b0c21584845d0c216c1f45f1245108b0490a63c81748b2523b8948390a22c85b05317c1746d0770fa1142c85d1ec1ec8d05111a308ae11b17622c550258922e82788b0960822a8288e614c5905917c11c2785f0e610c6d07908612c2988b19a1b4571d40c21442c8f616a1242781f0f23a8288dd02a16c4501f0f236816c491742d42d86d0be2b8d60d61ea44c1ac2b8a223523192338849211820660ec238590a6114468e60761641b83f0ba15c298da0af2ec9583107b1cc2889e17e234288aa19c2345f07b16c1ec908e511a15c6106d0ba17c9105103e0f42d85d1ac69))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_231 : ClosedState 86 238 (0x40000000000000004000900000000000000000, 0x80000000000000003ffa040000000000000000) :=
(br 64
(k 7 14 0xba1241a44b0770962c85f07522c49c2e8159ee17c348b60ae2d4458b713c13422c5f0ae13c2d8da19e0cc2d81d52915c6706d0ea49c728d608d0ba3d8dd07b3a411c2d9e610c16c3589e0d62c82c84f0d41a44505b22c6102d90908e3681d8ce13c87)
x87_h44_4_230)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_232 : ClosedState 86 238 (0x40000000000000004000900000000000000000, 0x80000000000000003ffa000000000000000000) :=
(br 66
(k 6 11 0x3592b0421040cc238da06610c23a3a31433810c7c91614c17c6b15c13c358610a617c338470960a62b8d20470a6104750ae0e6024338571a451)
x87_h44_4_231)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_233 : ClosedState 86 238 (0x4000900000000000000000, 0x80000000000000003ffa000000000000000000) :=
(br 150
x87_h44_4_232
(k 6 13 0x16a1ec39c6987f17c1fc6b0fb0fe2d8288b205211c2d85f0b21ac57015c791247b86b0f62e88c8df1a611c6f12717207d49c6f0b6174630850be47c2a84d0ba348439130c61a43783f8ba17c67))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_234 : ClosedState 86 238 (0x4000c00000000000000000, 0x80000000000000003ffe1c0000000000000000) :=
(br 52
(k 6 15 0x928391720f21cc30925172298630960961cc298ba17c3046886320c12c338830c218c810d90c62c81fc490aa328908570c61845b)
(k 8 19 0x1042684500304e2883f0961ec0ac248510b920225210c3d8a60f2258ea2a8268b30f60722a85109208e13c1243c8963a8ae0fe0fe8981e42b2ec0f2158f62c81542c87906e2580fc7311c5b03c8a612c2185b05121e0cc730770794ac7d87d0b22487b17414c3983d8aa0cc4a4470510b28c85d0278820e4248590f2258be09217c1742484f15c2183d85f12c15c3c8a203d0fa1584916411c5b2040722f8248ba2040fa46c918e6204510f61821342987f07f12c5b0aa41849c738371ec17c7b83d0ea2182487508e2042f8961b22b83f8a61a236c7283e9024180ec2583707214c2b0922c8268e10fa2045b0db1cc610490a209a0c43e8512e42c808c7f2042e44b0490e62e8550550a22048304709a15c5b10110614c2044d184630c10e50b23f87303184b304490aa1761fc2983f90645409c7304f0b2248c20323e42c8b63282042998648c418f50ae0751f4028550961cc718c616467))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_235 : ClosedState 86 238 (0x4000c00000000000000000, 0x80000000000000003ffe180000000000000000) :=
(br 66
(k 6 11 0xfc1383a87f17c464708aa1ea3385708107f0ce1d4bb16415413415c3fa46248810811442c8c61b60fe208258bb0a62c8418c63083183300a48c148410b23481fd191c21062986d8c20dc65)
x87_h44_4_234)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_236 : ClosedState 86 238 (0x4000c00000000000000000, 0x80000000000000003ffe100000000000000000) :=
(br 67
(k 6 12 0xca0c6398550b209215c398551e40f62686508615c128b60b21442a8570c6194850750ca2142c8722263383983b23609a0d85d9060e42b81c8b63485d)
x87_h44_4_235)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_237 : ClosedState 86 238 (0x4000c00000000000000000, 0x80000000000000003ffa100000000000000000) :=
(br 74
(k 8 21 0x2091924e1ac10c41833174378690418ca1ac124631fc0651241c86b0c62048320e1a41fc410a22782c4390db0a64ac3285d0830fe3189208318c37882144348aa092144348ce10610c0fe3284113c09a3f8811b22986710f0a23182e84b1cc3486b0d90d2378278830de1a4858ea308304208fe19c10c338aa23214c358691846c86d86b1cc5f0db09e20c288f607f0ea8c8358670be36424a4e0aa49c3f85f0de9489386b0861e69486f184790708831fc46c348aa12442c358f225a1ac670631c636434879184378ae0110822041ec3c8a219c31a4e15e1fc349c20411542883f8921ac450db07e0cc3d8a608206c318db18419c6f16c0961ad2706e1142c43d8a63840a2938451c22d8670690d61ec2086715419c6f04088608e258530de16c358c218c59)
x87_h44_4_236)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_238 : ClosedState 86 238 (0x4000880000000000000000, 0x80000000000000003ffa500002e80000000000) :=
(br 50
(k 6 12 0x3e8671d41ec390da21412c810690da0964089a0812143d8d604f0ce154bb0e61640a2428288aa13c6904f0ce1cc2aa360661dc0d84b1a22492a0db1a21042c84b4ac968888811ac314138814a41781984b13491)
(k 8 18 0x17620c248790e607d9623843da5a2541d4510810852543c8de298134408398923c82990a0620a60bc8525405e2987b0a20920f44d2440ea18a2044d4b44a89e34810d1b03904a2884d0408a21348504309a2486283908e42c9109102b06611c3d88314410c268921222792a3684a86f0fa0952441e43910a044178d20d21221bc951b41b4348770863a8aa1221221cc1e8a6040a5a4289113428808642a5a144408709222480e420c514b4488da0e6214368751546b05504d0851e41ac810731d4204450791761ec3686b2441ac4887b14c14c6f8431f52d11d05211c1e81c8471443792a2c81c8550310531e40a44d07a114248358a21540e4268531a40ec218da072134830550a63e83584b17233c1890209a10c1c84b0510da3588109248a5a0ea3bc7087081e066104348aa4a81acfb06f1540e83916467))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_239 : ClosedState 86 238 (0x4000880000000000000000, 0x80000000000000003ffa500000e80000000000) :=
(br 49
(k 7 14 0x4a867144910e612a3488f86c92a2c83989104d0de2c84a8d62481bc4a8490e6488ca12206a134810ca278248b501506b1440941786b194379222a85c8170910ca13c1286b1b24a8248511bc2044a9291b21d81c86f08a12a928490b212a35833134850831221cc42c6c92a368128430672047d)
x87_h44_4_238)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_240 : ClosedState 86 238 (0x4000880000000000000000, 0x80000000000000003ffa500000680000000000) :=
(br 47
(k 5 10 0x948630861ac19c4d0830b21943485106b0864282980103a338428510ce164550691b495)
x87_h44_4_239)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_241 : ClosedState 86 238 (0x4000880000000000000000, 0x80000000000000003ffa500000280000000000) :=
(br 46
(k 5 9 0x1e43e85504f0aa1cc3c8921c2154318ce22a0941c86b0c64883984849109e154244730962482a8e119c95)
x87_h44_4_240)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_242 : ClosedState 86 238 (0x4000880000000000000000, 0x80000000000000003ffa500000080000000000) :=
(br 45
(k 7 15 0x3f04a1140ee4a8451242684a84a9c242c590708ef0c64a8a20b518a0d43987712a968da24e14420c6c9222a80ee4083912218d2d1742443692d0b2328254910360d62444aa5a3481a85503901b0a626a5a3c81a412c950f29590a1de2047c90308110c7d)
x87_h44_4_241)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_243 : ClosedState 86 238 (0x4000880000000000000000, 0x80000000000000003ffa500000000000000000) :=
(br 43
(k 7 16 0x3142046305f1ec20cf924209a0f41042c83d0923e81985108e3a83a8590923681c8471741f43685b1942a82d8408ee1ec9185307b17414c2a8963c814c7709e0ec258c50c64283c83c9760f42485509e1b414c3190a3482c87b172102314630ba48a5a08e1c23181d0248ce2145305d1c212c5505b3bc95)
x87_h44_4_242)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_244 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa5c001b080000000000) :=
(br 47
(k 6 11 0x1c87904509a408208ba0fc0f42284d0ba2884b0450731f41ac551d436813c398ea1742586f03d8b61bc8102d1441bc6d2541a222d2d0811f43786d0b114491)
(k 8 17 0x2881f47f072154b90550f21d8938e10d62048c8de24a2044589a12522612c7b04f0fe14c4587b17437c2285a84f0f6298239161161c85784108e0dc258731fc1b6458b5154750218f622622c7504308e3f8458720fc228ef0330921ec5d1f40cc1fe248ba0a61ac7b09608b1f4510da3281b84b00f06e3c82e86b0ca4581b8920ca1345b04b0f620810c5b1f40f63e8b908212c3289e4080ed251723740d6248ba0f616c3587f1162043689a48a5a09e0ec3584643287914c358ea1cc3b40d8010a63d83a83d8a61c81c8ef08e384510208911fc398550a22281f8510620e61fc2a89a258488551291b4358de0d61b4248ba2560b444c1886508e1cc750752561ac5106b0e60f62688a09213c3987b1741442e86512c1141786b1bc8b08b0a606b2dc3d9021c2288328731141cc4b026a561ac6f16c95))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_245 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa5c001a080000000000) :=
(br 48
(k 6 14 0x3d84d0ca0fa1b44842183d8a60aa3988b1d41f410c6509a1d48105b0be10432896065204914b417c12c2987900202c0f8731160a4328ea4a8204194950ee3a87b1141861ac4592a1dc6f)
x87_h44_4_244)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_246 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa58001a080000000000) :=
(br 66
(k 5 8 0x22c6da4a464258cf05309e16c3592a08a184298239160e414c258fe15475)
x87_h44_4_245)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_247 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa58001a000000000000) :=
(br 43
(k 7 14 0x17210c9083b0d60764581883f17c1ec4d0bb03f1021b63a9161161341c8470ea1982e8850da1d8328850ea2582ec328911fc708390a21b47b1291160d43d8a61023846b4b41ac1944286d0d61c89287906d1ec2e87522c298368750f21fc3704b0a63086f2542dc3c83696616e458408751ac22c3c8531ed0b)
x87_h44_4_246)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_248 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa580018000000000000) :=
(br 49
(k 7 15 0xcd0359865c85d0760de2f82e89a0fa1ac0948503522c2082148b12c2145501d8fa1341c8550962d8838b910a144458e60fa2e8408ca1b61dc5c8329ca0cc1ec458d6174914b449c17439a5a10a244378760e62142d88e1441ac2485310a2b92a0d61bc268408298fa1024287f9221162da5a0821d42445725461)
x87_h44_4_247)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_249 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa580010000000000000) :=
(br 51
(k 5 9 0x6183311925a2e85104289109a3fd2d08b254630458fe3841c82452905a1f4458c62b86f)
x87_h44_4_248)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_250 : ClosedState 86 238 (0x4000800000100000000000, 0x80000000000000003ffa580000000000000000) :=
(br 52
(k 6 16 0x760fe1ed2d2442083d88125412a1bc359222884087f13c2546703f9222543986f16c4b45f09107a2543786709e2b8968ea07325a4a8770ea36842c2981c8ca9690a07614c3d86d0ce16c7d)
x87_h44_4_249)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_251 : ClosedState 86 238 (0x4000800000200000000000, 0x80000000000000003ffa5c0008100000000000) :=
(br 74
(k 8 20 0x7b0ee0cc24902256288450958411ec5507b102102268961cc1245d05d1b4244398450ba1e41544089a0ec368de0228f6408458f20ee2483d8771341ec550ba2523786d15c0fc6d83c87f12c4ac408ae1161cc6f18410636c570491741ec3985d12c0f69287f1f6408ca0aa0f60cc811160c22886f07915e0fe2686f12c5f0811b603f1245d08b1b62b8330de358124288aa244378610da1623b43086f2043283b8e612249c3785112c630249e6104378378ae0ba258398c61ec69)
(k 8 21 0x6b1240f25b83f096134810790721842a85d1ec1e43e85a9051dc1b8610d62b87283d07b1541f8571442020a42f81d1542e83b1021141e8de096328690730ca144630878f61740f4228ee1ac1342e8f207a1042285d07b0369083d8860821e47f1f40ba104248fa1e433c6d89a1820f45105d0f2358ae12110612c2e8f22a83d83d0d607a1fc770f20d42044d03d1542581ac491747b90703e8f61e41ec5509a1ac2e8ae4882e82690212708e1dc811f4258249220fa2b8c20c21e41245d0ae0d4488551a424e0cc1f9021a65b81c85707e3485d1b42c415c510c20cd08c49c218fa09a418410964083e83b05220c2e85786d11c3b84b2442446b84b1a46301c84507e3d87c8ae0f244c1c8490cc258948f9092488248ba06b2043e89109615c690910da318ca0fe094248610bb0d63c8691cd2d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_252 : ClosedState 86 238 (0x4000800000200000000000, 0x80000000000000003ffa580008100000000000) :=
(br 66
(k 5 9 0x678cd1b63185b8a212437869057019a4a4086907309631818c918c21b42b86b1bc95)
x87_h44_4_251)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_253 : ClosedState 86 238 (0x4000800000200000000000, 0x80000000000000003ffa580000100000000000) :=
(br 51
(k 6 10 0x826790225415c2545d2440665888114410a1f43f9622044b049c811229688f8812546304092a3783184b12225469)
x87_h44_4_252)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_254 : ClosedState 86 238 (0x4000840000000000000000, 0x80000000000000003ffa580000b80000000000) :=
(br 49
(k 8 19 0x16a0f410c6f0a20de3580860f52b21612c490550961c8298c111c0e43e80f0aa09e2590608e12c690c509a2883491d04749c258512043345a8772442d41983d07607212c4888113403c2a869122418d6968278730fe20c33c5886b1142041229283346c4d0bf10c36839839154288358830a21b4178d24a88c8491010860e52d07309e0da2187f254254510950fe3481c84896e1241989a3281a4830910ce12c09c1c87520d2d034906004058292540866484b0d21d4470de05e10c4084a892288c22362043d41484b184184408a2194124288612548b)
(k 8 16 0x1143283583b13406b4b51907e218471160d61944b0488d622c4f06108e22c2182588a116278ce0610ca13c1d92a2983586708e10c278c3116368408f104e10c2483285301b0660f2258811343586184b0363083092b0da4892a3781942a83092225412212cc31dc3c86703712206c248de9583686703b8c21e427867254379022884ac9489506c19c2784883314c3904b07a1e41252d1ac1780ec1484b0ce104228474b4278fe08e3e80a41ca5a05e06c1c92a1040bc3589632837837a4202719c3790612a2984109507e1bc6b12303a07c2882905e11c298411061f44b184690830470a62a86909e2023386104589e074228d609214c3384f0a21840cc418d2368648330a212c3088609613c810bb0160ac408408963f81841c972334258551dc75))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_255 : ClosedState 86 238 (0x4000840000000000000000, 0x80000000000000003ffa580000380000000000) :=
(br 47
(k 7 14 0x1981b4b44a86b0de0b5066358430de08e1d8532040fe3486f0692444b0489620941bc4d0d2288465251ea0cc1f8408963a81fcb10399623343a84309a96833069102144398430da4a81983d12a1bc1bc911ac6309125a09624423865204378258531443a8c208118c288308512548b)
x87_h44_4_254)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_256 : ClosedState 86 238 (0x4000840000000000000000, 0x80000000000000003ffa580000300000000000) :=
(br 43
(k 7 16 0x1760b904c2e4330aa1048b21214c1d84b10908a06624839062212208651ac1d41e8cd06119c6303b09614c7908b09614c358879062463186f0da4a80de9587d0ca41820d2b25a434630258654ac4a8811ac18509244076424358534b469)
x87_h44_4_255)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_257 : ClosedState 86 238 (0x4000800000080000000000, 0x80000000000000003ffe5c0008300000000000) :=
(br 150
(k 8 17 0x410470663a87d07d08e17c4909a0512042687a9130a20cc750350a23d46322c0663a84907a18c0a23a86322c4f09191b1d455015109204198d606a1340650b23a0292041983d0fa13c4911f0860f42044f04a288391b409a1dc8108b0961ac1e8922e89391d07507214c4587d11c1e812837092288128da3083a48484f2045885511b1b43a41c8f90aa288611940c6076408750963f85d84f0ee1d46d12b0a21b4610aa348124e902b1ec2046496a03b0d6348810ca3b84088b0820f6918348ee1885e9290ca238248530f62e81fcb11e60f42a86512c1b29586521222c298c23c822c7d03d08a22c5109a08e2a8588792041442488107a0fa2283e86a0a22683d8aa3b822c259024ac6503e9021143287718407a10d1b1b41fe194770c22f4630458922e8319171a442448c631ac91)
(k 6 11 0xd43283d10c1b9210430451bc728aa0ee114308408fa18c6289e08117c348630ca3f83e8831021022f8918810ee3c81e87d12c8b0458f209a1ac348921945d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_258 : ClosedState 86 238 (0x4000800000080000000000, 0x80000000000000003ffa5c0008300000000000) :=
(br 74
(k 8 17 0x910fe1e4204490790661fc4d03719a1de278ea1291e43a8811bc484488d61e61e40cc6b1061bc3f8aa0460dc4886f1b42441e448a4213c691290550da144379ca0f20b41e8451231541044d07f20436a4e07e1343486f0d41d4458350c405a3c8690ea0f4458962f89588b06d0ee21883029102278458832443c8488d21bc610248751fc1444189e09e2a86d06d0ea458778510da22c430dd0a222c418c23183b4b51ee1dc278e10831841e43487f0f62a83a87b0c6184489161b43946f19420c458650fe1b411c4580b05212c198831245d)
x87_h44_4_257)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_259 : ClosedState 86 238 (0x4000800000080000000000, 0x80000000000000003ffa5c0000300000000000) :=
(br 51
(k 6 11 0x3e88309622c3583e8812562522e81b4751022442e8d6102484848531a52d04181e0743588b0b306a20c1b45d1fc2a92a0810da918690621842882a8510d21b43a88b2544b48492243463)
x87_h44_4_258)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_260 : ClosedState 86 238 (0x4000800000800000000000, 0x80000000000000003ffa5c0002380000000000) :=
(br 72
(k 7 14 0x8083f0ca4080aa8f8451020582085320c2e8f608a1022686512c0a4258d224a37c2883f09622c19c358731167c85b84339c39c7488308214c7b01286b2f41183f1bc34a561290e61bc4588e1141a43787b0ac45cb70e10de2a84584b1061ec7f11724210c0d83d89a1063fa4a4a8254269032042886f0951a461)
(k 8 21 0x588307a3d83f8530e60ec458330f62e83586d0fc0f21cc2e8a21247d02a8470fe0e42897a1b219c1d1214a41f45e89e0511ec198830c4228430790723686d809026074368451ac7503f8ba0f41fc218671d44b09387d0aa38c228f61b63a86d1841e41f475067174174458721242882284f1163086d1940d61e8d912b1341f44904b19c114278c21b46903284320c0da19c6a86520c1da32404202104288363588091602b0f24187f06710c1d86b0cc3a43f083066104919011d210c4b02687d0ac1fcc10e91e63dc610c90a21e48b1ec810d91021ec1ec1ec4106a3c83d0351021ec4941e8822783a83a88111c2589a144248730de06f1446d8aa0de1246d07f0da1cc28893847216144368811245d0790da34810c398ba12c2886919c204378691ca0de3985d0cd12c1ec158670da1443784104d12d271941e43783d8ca1b48b0430a61cc0581f0ca20c134810a21bc1bc6918495))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_261 : ClosedState 86 238 (0x4000800000800000000000, 0x80000000000000003ffa5c0000380000000000) :=
(br 49
(k 7 14 0x19e1ac3f9250588730da9381591b1f41fc1b4278ca0da2182685d0ca4590216e2485106d1a411c5a8248ba1164044b24a48a5a11b2063f81245d0d21bc328512441ac268510f4218418510de2a84886f1b41bc3a87b122194730c322c95)
x87_h44_4_260)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_262 : ClosedState 86 238 (0x4000800001000000000000, 0x80000000000000003ffa5c0002b80000000000) :=
(br 74
(k 7 15 0x10614c3b80a1ba0fc3c846125232248731740a61ac811061b43c8a21021ac3987912c1e42783b07e1dc1044187910c474418a618e258731d40760ad0307e1dc358830231cc06c1d86b0e6268de0830ee1cc3786d1021e42b0830a61ac1d44b0e6248d20690a21dc810d30e63a86f19c0834442687720439c3b8ea1042bc1f84d12c378ca014865106618410e63a9250f20ea1743c8961bc8b)
(k 8 15 0x831030961348101f9022dc3984585508a258ba104116158f604d20c4087b1a41142a8651bc16244c1e8f6174232155210861fc7d08303f1061dd2301887709c048451fc7501ba4e17410c7507519e0f44b0450ea0d43f06189e0fc238431f423a11c41a2e2680d84f0d620c672040771ec3a84f4ac2282384309e14408c4d2040f64087e1023dc398470821544b19409a0ee3e9623cc2284f0750fe3946884509a9186b0d506a114811a402346c0fc49032a36269021023a8918530e61d4691b41ec0ee3e83d0da06545c3689a4082a86d0e40f61e83509a1943687e06b0fe248670f62e84087b0ba1b43288a0550ac248670d6102328960ba1b4692452d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_263 : ClosedState 86 238 (0x4000800001000000000000, 0x80000000000000003ffa5c0000b80000000000) :=
(br 49
(k 7 15 0x16a34c0f86c86920c174268d61bc2883684182a85d1fc218fa15e30c3045a8771f43480f07f08e2590201f0a21142a856124910810861141742892233843c3f9021b47389122d2d11d0910822386d03686900a03c2088e3a86086d20c0fc888771bc4443582a8721143d0910fe19c2784312c2883383d08e1a43b8e622c95)
x87_h44_4_262)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_264 : ClosedState 86 238 (0x4000800000000000000000, 0x80000000000000003ffa5c001fb80000000000) :=
(br 53
(k 7 17 0x1e8550da5b8cd1ec0f222c5124e0a2918350771621b4278830962483c8831041c83d84b06620c55212114750e11720f44183f88207e1044f07508a2585c91d08212c5120449c124811744ac4087b0de1d42785107b1b42c420c510de2a82892d0ea1bc790248ba1543c86f22c95020c26877124459020951061343f8922e81542585d4ac6f05d1ec91)
(k 8 18 0x47c1e86188b096134919130f21164a8ea1ec1023c811c27a5609e0cc458fa0ea1fc790418f21fc814b41d4950750720fe4088b1dc22c2782587f1e422c1d8ee0fe3981fc7707f1cc9504d1060fe9680fe58a563992207220c1d8431f4491741e42082387f03f9111e46d8b11043e8390623a8588ba0ee0c42283c9161f40fe3c87d1744909083f0961ec418ea10c1e4770722881245d0f24a8248950f6488aa0721443d814c288830f63a83f8ba0f613d271e43e8418510491741ec268861f206c1c8750862790204303d2051b2443643b8848288288a6948ea0751245d2546d04507a07a1ec218a620212c458431540a69183b1062483c9020921f45d0810f21d41cc3a8a611b4a4298911b44ac2883c9221221cc3c8962a85d2546f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_265 : ClosedState 86 238 (0x4000800000000000000000, 0x80000000000000003ffa5c000fb80000000000) :=
(br 52
(k 8 15 0xe61fc1885507f0531d43588887b07509a1ec8304d4652b1e4072238530f61d41d44f1f406e124238831342581e8490f23583d91b06212c4f20431c9490f1290923983992b0d61ec2889e0a220c550770a613c1c9290de1ec6d25414c2587b06b1440cc1d84b1141e81d86b03f0f62984b1340a21ac2592a374550198950a6968da0961e41e8de04d07a9586d1cc0e6288530470f62688b895062259060730961bc278921b45d08f8248aa1752d1fc91)
x87_h44_4_264)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_266 : ClosedState 86 238 (0x4000800000000000000000, 0x80000000000000003ffa5c0007b80000000000) :=
(br 51
(k 7 14 0x20c5e881174116588a21a41a4738de04b0662483984b08e3c8390490623e8410750661043684183b0e63c83a8962e82392707523e3c8a20fa20c690830861ac48c3484112c8102186b0964081d88309a2e83f83909a14c692452d06d867a562e8750662042042043b09e1544b0e11a42c424439886096268751bc95)
x87_h44_4_265)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_267 : ClosedState 86 238 (0x4000800000000000000000, 0x80000000000000003ffa5c0003b80000000000) :=
(br 50
(k 8 23 0x4ac12c410410fe13c339621e40e614c790fa0fa608f609207f0dc298f22e8608d11441742383d84b08e458358b108a12c4589e08e1747f0ce4081ac259021f43a8358470f63f83589e1cc2a8d20430fe19c1f84f08e408da0750023c87f0720dc1d43988e0f62986d09e1542c44507f0e61ec2a84f1041dc4906d1440e611c790aa1042485109e258368de12b0de1ec730791541cc4f1a41049390b1c23381fc4906f102338ba0f21442485d22c9504706b4441ac770a603609c198358ee2683f04089a4445d06b06b25439c358734ac2e8a20470aa2883f0470aa2689605107e4ac408d64a42384f08114c3980d86b0a631420c5512c6912b1bc91)
x87_h44_4_266)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_268 : ClosedState 86 238 (0x4000800000000000000000, 0x80000000000000003ffa5c0001b80000000000) :=
(br 49
(k 8 16 0xb90764042386d8de0a24184909a33c1fc650d2106194378b52041062486717404e418b90ee0ec6b01c8470ca8d8588430820c4238651069581fd2308b0721ccb123610410c511f411c0863e80f0824587f0491740ca2c47d0822787704309e0a2139070ee11c4b1270a24744184183b104258ce4081fc24a4612c204770aa102338731a44ac2687f16a1021a4328960a249c6d83e9623b81fc490ce2e833d2305507a3b83284d12c2e8d648a5a09212c1ec4123607f1242681e8d90762e9220922447308e83d0de9583f87746c09c378772445508112212211c3d85520c4f0a20920861bd1b1221446d0418aa10c278510da35813c910911cc368d212d1628f86d01d2043782184d1cc1cc7504d0ea1fc4b19c0b42081fc530864883d86f0d220c5509e1441446d0e63282187b0da0ba1943687218210c3d86d2441d42e891083154328921a637c5122c95)
x87_h44_4_267)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_269 : ClosedState 86 238 (0x40040a0000000000000000, 0x80000000000000003ffa800000000000000000) :=
(br 45
(k 6 19 0xe303f072104358452243546d06b1442a81c8430e6224224470aa348208890aa3846711909a06c2084b1944ac0d84d1123185d0b703908e1b52d1de3a8299271ec1545712725a08c0c84d07a1c23386b2341545f)
(k 8 18 0x6b04d0ee328890a214c2e81452506a0fc6f8328a61b83587708e2483b92109a15c358890c441c2b85f2361bc4303325217c0882985d1a4188510329221444106b2422481dc9115e1742f85785f1ac8915417c3484d08a1244b45112909a224248ba1123b4969290922a82a85d08a144268690923183ec2496e3842b90b19447c228fd1c21346b19c1222bc4d0de0ee07e23849144258948aa19c32c488551ac1bc4886918c0c43b83f0962e82a8630ce1bc3b8ca17c6d0630ca05318c2f8652443bc708510ca3382445d0a646c46c288ce2a81dcef02b11c2a8631b44f08905607410c368cf01e15c2e9de1120949386d0927e82784b0a615c13c348da238378411547305d2363f44481cc890921a4288aa055224348630a21246703b0563ec124288ce2791a11b24432c6d01888947c288958410a22683f0190621b4488d23646702ea4e1dc9586d13c7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_270 : ClosedState 86 238 (0x4004020000200000000000, 0x80000000000000003ffac80000000000000000) :=
(br 66
(k 5 11 0xbf08e13c3b83c8ce1fc630f606147c7483398e17e318d212c4a451)
(k 8 18 0x11d24a09c178458b711c4b41cc3f08e25a2784b2040fc1784709e3181f86b09e0bc5103192d0fc1b86b08e3481e425a4a0d62480d06a2b8928949022561b4408c6102228408891c20d4510d2338258e90ea1441d444844a42318ee1210ee4082246708a1dc630408ce15c3b8a20ce2dc690d64883c8224550821249584509a194788c609211c751fc30c0923f9ce0fc20809ce707e4484b06709122c5711907f12c2b89a112144278910fe166248750910fe32827902318ba1120fc748df0350960e41f8531123a86184b14449c258891a45f05324a1240d82041b05f06a2282707912c7511f24e1cc618751744941c87911200c0684906a2b82782f0be15c5103a86e17c2b8248350d6288d224e2241dc2b86a0f43c860849102224510da318c223e1d2828bd044a522441b0e923e1da115290b42fc3f12917a0d4510670570ce1e4b71ce1dc630791d47b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_271 : ClosedState 86 238 (0x4004020000200000000000, 0x80000000000000003ffa880000000000000000) :=
(br 70
(k 6 14 0x8f8fb08e252738b71b60ee19c3f85a0c28283f0db11215c268ea0ea3d83487b069184338a208e1dc2e87b0ce3186181111236c6b)
x87_h44_4_270)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_272 : ClosedState 86 238 (0x4004020000400000000000, 0x80000000000000003ffa880014200000000000) :=
(br 49
(k 6 12 0x1fc0f83b102308288891541fc4904707f112308552440fe248110bb11c0f8da08e4142a8238c21b43f89e09205e2246d0491fc1341f8230a23749119c1222482d0da2248b)
(k 8 21 0x24e0c44483d04d05e0ea2045a88e10c0bc531290430fe268de0463b8c20ea0ea3087f05a12c4f04308212c10c7f07e0fe12c4f12423632c6f0a21dc248aa1ec0fc25810c258c20c4248ea074234331cc09e12c7f0de1ec268732444ac08c3f81703e09c1784f07e1dc750920ee0bd2502ec2301e1042a84b4b48d92512223813a4e2220c47b1b44b4124238270960cc7f0610320f42a82311a3782486d0e61f81f8471346b0b90413844a4269221cc8682f41f8890f6208491543843991a256064448610921346b125092288ce07f0e69384484908d18485a361722343986b19c0fc6c8732445712b08222437c228530de4883f89e09e248248411021bc730d90ee1ac6d07709222455045036134448ce0d6468be1660be4484487f30c1cc224610ee8f88c8494940642a86d122186244448c2378688d61c21ac1984b1440a4898390a20e6248890963a8709171192120e424847184358512348b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_273 : ClosedState 86 238 (0x4004020000400000000000, 0x80000000000000003ffa880010200000000000) :=
(br 50
(k 5 12 0xae3f83d0ce1c21cc4687f1041c8511020e61fc4f11623214c4586f0c6488468e90ea0e44581f8671ac49)
x87_h44_4_272)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_274 : ClosedState 86 238 (0x4004020000400000000000, 0x80000000000000003ffa880000200000000000) :=
(br 52
(k 6 10 0x4883b8910ae7483b85f43424439a3e0aa1cc2485a0490da8487e056124124550ce2382b85f0de09215c550c21cc6b)
x87_h44_4_273)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_275 : ClosedState 86 238 (0x4004020000000000000000, 0x80000000000000003ffae8000f680000000000) :=
(br 52
(k 7 14 0x49c378da1cc31c0f8732441b83c83708a1cc4303b8471e40ac7306d0e64884887310c4d11f05e1bc49c470753a41b8398862445303f06e1ac1cc3b86d11c4909082b1b40fc3787708e4888a9211245103705e1dc7f80d0a632c12c4911f1ac5508389606e2485312511c0bc3784308e2890a25a4844b49102d03e2441b8472142444910b0922187501ca1a3f4244471b45f)
(k 8 17 0xfc4d07e8371341cc3b879124228410b11121dc4317c4541e8a607917c3b89e07f08e092398410f210c0dc2689e0924b42687914c6d03c86a05c1b84311b13c0c4168350821b42b11b1cc43c3c87e14c5f02583908a4080904f1241181689a358ea1541ac46c5f01911229814c6d08a1344289e2462a88104708113c0f4428a617c2a8e60be204368410aa1ac911bc1e42284286b0861bc4d05f06f4a4550ea06f08e1dc4d0a60ee2444f0aa368f609110a1243a85509e0aa13c4284d11c5f04490a2446f07705e0dc0a44f0191223781ec378460242688e0cb06e3a8923681552d06f24413c6d1ac51))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_276 : ClosedState 86 238 (0x4004020000000000000000, 0x80000000000000003ffae80007680000000000) :=
(br 51
(k 6 11 0x1884549c9587e82088e114278532040dc0e8178aa0861341048911c05e2985508e1342184147c6912b0272044843d9291a23481b8531245108507f1126983f8891d23ec289220a215440a3608a10c268551cc6f)
x87_h44_4_275)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_277 : ClosedState 86 238 (0x4004020000000000000000, 0x80000000000000003ffae80003680000000000) :=
(br 50
(k 7 16 0xfc1dc390a60dc1dc3c84b09e0e48101c8812cc6f0370de3d84886f0560bc1f83709213c2a8a20f20e4638b706e1dc7508515e1143783b885154214530771cc14c4289e8f82bc3705e122378378e110a1544f1ac06e1bc1c8411d47f0078391a413c811d209e154510f62361cc7517c1ec2a86f08a0aa1bc510fe38467)
x87_h44_4_276)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_278 : ClosedState 86 238 (0x4004020000000000000000, 0x80000000000000003ffac80003680000000000) :=
(br 69
(k 6 12 0x1944d08a208910aa1223682f8b30aa1b4488fb0e4214448d60721bc1bc6b06f13c2580ad2d1941cc531d417c3581583f0891ac328531d42141e8551e21b4338911bc51065122154368488891ad27)
x87_h44_4_277)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_279 : ClosedState 86 238 (0x4004020000000000000000, 0x80000000000000003ffac80001680000000000) :=
(br 49
(k 8 23 0x1fc12d3e43f90b1861ec911122a82a8370910ee1e8a2104268428e31de1544ac2a9251140ac23837112288921d41228f87b0a21d47912d0fe0921d426a0a2d41e42487b0de2389e0411222250d1660441bc1d84f0be2380fc268ea32442892162288da09147c3a82684908a3f87d8510fe3682486d0421d42880e0750e4088890a21e417c3f8921ec4f04906a1b42685508a24428a423583b8d90aa08e10a2f8da0b74b42f87701c6912b07a1b40bc5109a124448288f2162224268d20a2134448291bc6707f07f1ce0bd2520a13c368929050be1d40702a8fe4847712525a08c1986e3289680f8178770f4248372442444f02f1123390216a2f430436889494124758ce1128283508e0650e42a84511212411c48a5a1121352b0da3583c8891d48b)
x87_h44_4_278)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_280 : ClosedState 86 238 (0x4004020000000000000000, 0x80000000000000003ffac80000680000000000) :=
(br 48
(k 8 17 0x9685f1628c83b8db1228f85f8450732452b0df23e1346b02387709e8d85312508a09c258530ce9583b81f24e888688df24a1782785f034434048b70961220d8924088f8670674a41ac238674ac48c338110770be19c4922a3485885e2888592904292b30c938810be1cc0cc672cc2042045f0371cc4505786a494429270ce0822786b1340be2c51b0ce1dc3d03708a1022682f1446f0b3216114218790730a61443788e95e32d1f0790470de3f82706e8881787f0de08cd903984b4ac2786205e3488d8310d94942986917c0534b4bb1a23b8ea1ce2248287a9052fc8e84905103e0d41551b1123b8145231120d62488a2162c46183c8d21dc7518c0672cd291a20861240b82109e14c1b8ea09a17c3384f0a64082f9110ce1244512108a0bc13c2a88b17c1b86714465)
x87_h44_4_279)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_281 : ClosedState 86 238 (0x4004200000100000000000, 0x80000000000000003ffa860008000000000000) :=
(br 70
(k 6 17 0xd90321ec1d411d230064241b85d8a23c83d85116c16c530791842f81ecb11c61e4630ba23a424638f11a61440c82d06611c2d8e20f60641a85f1bc1249685d0f63286d84385f15c6b)
(k 8 23 0x388030420332c48705a06c0b4db1863a82d84710e13c2fc3fa563d84390505a1d43886b0ca1c83f84707306a14c870e21ec4506d08e1fc444388ea4343d8790fc13c1fa4e0221146c89283507e1ec4d0d63781e4388de1d41ec3290e07910e1c46d16c1ec2383f0fe21c4d12c05e3a87b04f0fc0ec3288e25a4a48702f0d64a46f1441d4379130f24ac3d8e11fa1fc1943787b0e62289587f10e238ae07e2dc1782987311c3d83d83908a0b4358de1c21fc2387b15c0de8d8530f6258278b10f60fc2b86f08e1ac5122415c21c110e10360fc4388a0ae3986f0ea04b0e63a8fb0de21c4d0278ea1ec2886f0964486592d1ac5d08708745c9683b0da1441ec5706b10e2e8be1620fc1bc2d83f0220bc750890f22b8c205a1242d8650ae1e44ac7312b05a2447111909a1746b1250ca378398790ca08e0942b80d0c21bd2b1d40fc3f82f83f4ac2b8f60ba06a134488550de16d2b21c63))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_282 : ClosedState 86 238 (0x4004200000100000000000, 0x80000000000000003ffa860000000000000000) :=
(br 51
(k 5 11 0xf90d61448b8d911a03f21c2b8510871741943d8891bc2685b0be94927)
x87_h44_4_281)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_283 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa86000fd80000000000) :=
(br 53
(k 6 12 0xa61cc1e4df05a1b44381a8392342bc368aa15e1862787f07e2444d07507121c2682a87110e4686d1441be1c4750aa2344b40c82d11a154438a22283c8d50390ea2783a8391340f48f8a208d05a638b91546f)
(k 8 16 0x410e31e43d81d84b10e104711221ae0823a9120f20f21c8209122688281f8f20d42685e8f6114248248710621dc448388290b91240f6119121e41b88e3a83a8d708e1347d8960820bc2383b06a0f42281f87f0ee11c490170621041d83b8922691a0ea1044890e2d81d81984721c1ec388b610e0728a92305a3781ec3886f1120cd110923983883b112258aa0911123d813c751241ec3f10e0ea1e47c91a07b2520fc30c473d48e80e83d0ea2588719a3883d83b88708e224711542244387509a378a20e60b63848d0238e216c8704487116c3c8448791cc7503a90d1c42a89605e0dc438350871c45114c0fe258370ee11c3981f9250421046f0b90822448701d88e0d47b03c8471dc550d91122523d83d8351d42442090e2d84383d89a0563a84387b12c0ac6f01d89a238a207b0e63a85114c6d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_284 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa860007d80000000000) :=
(br 51
(k 6 11 0x244358750f60731d44d10d02d8820cc871540ea4381b066368154871121d44b036847096448910910524a4550471c46f1270a60ea3bc4b0de21c510269f21ac2881885149c8d)
x87_h44_4_283)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_285 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa860003d80000000000) :=
(br 50
(k 7 15 0x1047f09a2441982085a05a1246b01705a1b4390b90ce124388198c30e2968ea1220ec3582186b0e22384d06088e0ac218721222a8de12721c1fc6f0df05619c5b8822283891b0aa0a608410d2908e4152d2341bc2187505b0921e43a87211a29896024a5212c438ea1bc2444d0712342e4088331ac5106d06d1443381e47f49c7b)
x87_h44_4_284)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_286 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa860001d80000000000) :=
(br 49
(k 8 20 0x2884f0fe1ec36871048a564481bd111341a8388890f22f4708a60bc1e43d8710714b50504b05a0441343687b1cc248b911c06a658390a61c415e1ec3688e1bc38a563a83683909a48c1c4488922221c45121c154448378ea0aa1e4448a21342443f8da3582684910e1b44887103d08e1d428a563383587f0390a61fc3586d0a2968ca2564643d91f20a2560e4750550fe4383a8870fe2486516c1943a8969271c4108790338714748281a8a611c490470ca19c3c86b1448d)
x87_h44_4_285)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_287 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa860000d80000000000) :=
(br 48
(k 7 13 0x210410e22243297a2c4618448c30f20847312918612d0fe1dcc34644a46180f1e436c1783f0ce398ea202464124808b930c6d8331122885f8290ca16c3c89682289a09a2d8de0921e41f8530ce2245112c0468c90901e1040942d87f12c4a45506f1cc0fc238848ea19c3f8731242991a17208a358730b911a464248468d60ce39a5622463)
x87_h44_4_286)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_288 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa860000580000000000) :=
(br 47
(k 7 15 0x25216c0f87909a1543288386b23247c6f0710ca0e2368d921c134194871191bc4b0710360841f8b3055122358354b43843584906f48c6d8871441cc2bd1b04b1222247104d21c1f853028a563d8c60a236c1781443586f46c1f9070a67b83f83944c2591a1031b216c870a223467)
x87_h44_4_287)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_289 : ClosedState 86 238 (0x4004200000000000000000, 0x80000000000000003ffa860000180000000000) :=
(br 46
(k 8 21 0x1ec448e117a0f61b4708730ee1e83311f1f61b41f8e10ee238488e11441ec368734a42cc208218730fe1e889891112288de11930c7088484712c398ea0aa4245783f0e62443b83a8de35825873049154188510511121cc9119c1fc708fb23e2262443386d0f612d2906a1c21dc3f83f11c2dc3386f1223588c84f1d45b0209090fe488711920c41483582909a288390d10962490e10e06c1f8390390aa948948920ce1dc510d646828828a1a1c27380b03e0a2224470d621c1c4438aa0822446f17c3ec4892d0914a41bc3386b2342245503f852124448961861dc731841c41ac4387107c0887c8dd09a11c490e321a1687b1121cc630948471c4188608920621245100d84d21c3186f24465)
x87_h44_4_288)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_290 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffae2000af80000000000) :=
(br 52
(k 7 15 0x9a2384108a328530f609a10c3d85324414c8509110a1ec4f0299224844844f0f62881c4910ef0760cc730a62482ec2987b4746d8244428860444487b144550490aa1d62ec4f0a20e6155210bf2443d8da0a6134248550491446b)
(k 8 16 0x3b4a4b3122086024886428e21d4198a22522440de949110ee484510378860ec8c8bb13c6d0b307f0762ed291941bc0ee11c1b8da1c45106f1340dc378cb10a124278ca258278278760cc3286d0511dc4a46f06d0fe1dc0cc238ca2244b1542042a85110a24a32c2fc4909e214198e21d41d4428370472441e811c850fe2485989e17e11c551945306509e2241887c83308e2081b44f04111c75102041194408851140dc238278da2483f84d1c22580b42284b194198e21c6124388890ea298208330de2a8e61221222781b52924e1dc5506d10a2445107514c1c41c85508206e154158a2328f616a0922043a8a61341dc968fb07f2446506f853244510910ca134288de0de224578db0488de2886d1546b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_291 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffae20002f80000000000) :=
(br 51
(k 7 15 0x918b34742a8e106f0510921983b08a49c5da520e20760bc4f09a1247781986f154730190ea32c248bb0ef0763992124616a3ec3f9122581c4288890ea7d82d0511025f8188491122a85884b48c4243307309a2241a9222982584f0aa0cc1e8650621447b032a5a4a4938511ac166908731c21b60c4530f60362241787315469)
x87_h44_4_290)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_292 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffae20002e80000000000) :=
(br 44
(k 7 16 0x1d81f0521947f0299292fc648e603f0a6328dd0a22787d91b07312c488de06603612c488411bc550c91e23d810c118fe24414c4f06625a1544b1291ec398e21860a40a43285111c1b8258de3689492104606c3d83b0a63846702987b0343843987b19c6908e8b708e948fd2143ec348511221bc6b)
x87_h44_4_291)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_293 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffaa20002e80000000000) :=
(br 70
(k 6 12 0x2c81d8531943581984b08e0ec378448490e22986b071092348e60e214c0ec650b21a43d85113c164328690310de1641cc690b11952d0730f60ec410a22a8224388e61ec384188710a22582f0a61ac67)
x87_h44_4_292)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_294 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffaa20000e80000000000) :=
(br 49
(k 8 20 0x910e60a612c1c8ca0e2194450391222684111d05a1bc3ac379222881dc3282f0720ee4886f144208731540861541c90a08e488779191cc1dc4089a248388810ca10a1c4299e208e4b45113c4747884503d124204411fc0e48281504288e134511b41142a82ec9108a2043887f4b4758510910aa1fc490da3583f89105a11c3b91d0da0ec289121221760ac490e6104288888910f63683d89e3481021a8530e21042488909a10277a3a1de1f22986f0b42144481e86f1c43497a0711bc0f83d0fe8f8348bf02a0e23783d0a2228ce0730cc1483d11d02e0bc6507310a124470c31bc2141e8a224a14c4887b1043240f8291ba1bc288ce06f12295851224590690e20b2224550fe0b10ee1a438a5a2483b0a204d2bc4f02b02a2bc3484d19c8d)
x87_h44_4_293)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_295 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffaa20000680000000000) :=
(br 47
(k 7 17 0x2383d0de0511869082286f4a43b0410410b2428670d20a22a8119220f47b09117208e1fc350cc11c1983d0a21bc4b07b0fe2440cc550ce2984882d0de1d4268268aa1a46b02b0dd0de488428fe13c1c4108391b42142886f0ee1345518c0bc2686a8fe07612c3b86f1b41bc238aa06612c298ce06618c2992232833833a3e44841c208fe19c8d)
x87_h44_4_294)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_296 : ClosedState 86 238 (0x4004080000000000000000, 0x80000000000000003ffaa20000280000000000) :=
(br 46
(k 7 20 0x15448c2885519c368731ac2521cc6b0bc0161452922a1bc4304109e4947f1290223180ac9106f0c63381889e1cc4d05b96a2521fc3d09e1c87081581d84b1b412c5509e19c3fa5a4481d91d04d49c9488592711c4902986b06b19c39a5a0c47501909e19c2a86d0510620a226a4e3d81352717c13415439a5a3b817c249111fc1fc2483b0822a8348ce1cc8d)
x87_h44_4_295)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_297 : ClosedState 86 238 (0x4004002000000000000000, 0x80000000000000003ffaaa8000000000000000) :=
(br 148
(k 8 19 0x318411444f0278a2164208aa0821fa3c86384f2441e8208911545f04710108109a2884117c278b60631e41224087908a2d8228aa2b82ec2b83a0510ac2085f0ae2a84519c15c34c7785119c1e4279090a215cb71bc15c6d88505519c6b01f84707a5d85b0ce3282682307e2222d85111d12212c8290a2121bc2a8671a46d04f0ae1bc12244cb519212c6702b07e15c550691222ec5b2242323c83c85b2443681545f0d20ae4886d2ec13c3685f2dc710c722a13c3385f042a3a03a11c670aa1b46f06d0e22b819463a3a15c2f84f0ce1b4bb1cc1fa3c8698e619c668238b70964446d1d41cc4882fc2796a938338c11bc228532322e81285f03b1cc0ec5507316c8d)
(k 8 16 0xb32361bc368ce19e3bc8505b0de4883b84f0510b217c3490a02215c298632440e25d8690a22444280f8590ca318b61923e4188488d2338358710850d2598bb1b410c6382b9222561dc5b0910be3384f2040ae1bc8086709e598811760d6319151e41642f85708a13410c910f213c15c2787918c17c550b50521bc672240f22d86723527014cb73c45d91d07e1dc1668b84516a30c5703b96a4243584519c35c3b8bf1b406e338731230ae134850510b21c41e8da0da2cc410671a42dc1e85119a18c08c3986317c914ad21))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_298 : ClosedState 86 238 (0x4004002000000000000000, 0x80000000000000003ffaaa0000000000000000) :=
(br 63
(k 7 15 0x2385b0ea1ce3f414c5b03d0b6234298c62c8390470b63885986f06a11c410730310b62f90207a11c378630b619c9102f9022442090a05510a5b8cd03a10a2f82d8c64482c45e82e84d0b25c8890910b24282185518d1d025a3a11c2f8ce21e1cc6d49c19a1da0ac850f21541743885b0e648a3a0aa0f23943984a0ec570c90aa17c67079032104388551b529)
x87_h44_4_297)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_299 : ClosedState 86 238 (0x4004000800000000000000, 0x80000000000000003ffaaa2000000000000000) :=
(br 146
(k 7 15 0xb62043096a0b618c5c86919c484358da0de1121ac36a4e3c82982186b2042581946b2323486c8310661948c8531741ac299191bc154338610d60c21ac3c8de3188a86f0c2172968ea5788c84306623e2b8199191741121ad210420bc3382e87912c6311d0b63a8fe0861ac2b8510de0fe2582a8248710f21448d8672bc4487f03b0f22244b0be3190a0a220405c0d82b0b68f8d724416c3c8332323241e45a87514c8d)
(k 8 16 0x4342a98611434c358de0a61861cc298921c4338d20de0de328ba0790861ac2d86347c8681246b144810ea0321143cc790de13c3385b05f1541bc75234172224570510b61c47d9021721944884b07917c184488aa318288710f2194318308791ac690650e21545d0b118642c448de06f096144550d219c8d0cd0de1243685b11a3a96e0732f417a0e4791d61141e8ff0451942d8c60921e45c8190491122a85b2344347486b0c60c647465174234328430b63a84651d08e19417c4483b096468228860ba2043a8b608916c7f86511a3182586311a3582442d8be074248e695814c3384320414c5d033a424644491d0d63182a90f0be19c8d49c7f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_300 : ClosedState 86 238 (0x4004000200000000000000, 0x80000000000000003ffaaaa800000000000000) :=
(br 150
(k 8 17 0x3a42a8b906f1e408a309020de18c6b89a0550c2468810de2b81d8530e23485f846a42444349120891a46b08910234c3c86f22220e1a5190d63a82184d09e1ac3e4630de22430c378d24280ec2991a1d44286b0db0e2348ca102354378571121a43a86b1644ac358570711a40ac3783f2040ec11c5307517c8d16c12433c359021d45d06f2320de1d4318f21c41d48c8298de4483885b05f0ae9086b0de408238239021de4646309e1bc11c378be4281942fa3a1a42a9090531bc4086d83f08e15c5b234b3)
(k 7 21 0x2323482b8ea33c0542f8790ae16c810751742fc278779192142f8c60b222440840a361023c85d0cd096428de22215c2982f8ba1c48d02b85307e17c7109a1543086f1721a412419c6517e11c378250c21647502f847234318690de3c8468750de0a6124388be2d817c8d0ce2e88e8470ce0b216c468be1bc810570531bc1bc3b07119c8902b8ea2042e8d606f1863a8210e2174318da18617c37847214af))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_301 : ClosedState 86 238 (0x4004000200000000000000, 0x80000000000000003ffaaa2800000000000000) :=
(br 63
(k 7 13 0x5d19e25a4ac618412341244b061a524b4570571d445c1b82d8ae1946305b1a218c2241d4591f60ea3083a9020ea2ba523781983f0962240cc6304d0c64b46f12d0c61d457057057154409090820ae3183a8de4682b9229181743a98633c15c8d0308ea0746f0660e24ac4b02c8ae31a3a112364308431221b42a87105706b0b64686d17d27)
x87_h44_4_300)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_302 : ClosedState 86 238 (0x4004008000000000000000, 0x80000000000000003ffaea2e00080000000000) :=
(br 46
(k 7 15 0xc63c40530d663a2a0d44485641c18c670631b40564745307110c318318961123583181f19c464318da9288e9130d62521ac651240aa2183306b12c0b40f8a618c30c6517c1c4185250921941ac258ce0ce244928de06a2246316c14c36814c6d09e2cc10c894942482486518c4645f04712c59)
(k 8 22 0x1a8370722c84908a13408e124268d64a43b026a521984f06183307e3284909e1e44304912c298184530968e816891092134328610f213c4a43b16c1942585b1041641984108a11c2984303316c258ce0c31ac2184b0a62ec2681ac7916a02c23865066122298c2066464258b613c5f0490860cc2083588a11c2684f0960c22985b0430a60cc2d8be4482384909e14c2585f21e07e12c5b0fb0b612c411c413c0c2076368650aa19a154670b259a5223e2442283c8410aa2452514c1d20b44098614c4b0af16649c3c8cd12d1121150f07da5219879843494354448af056104c316c08e8b8968913546b1bc47c7392b07217a0cc8590206e194450bd1c22f8408b10c2114248591120b2124448b605e329e205e24a0bc1f06a06a05c890968e81843283d4ac4088d8c11641a8821920bc108da1620de1682f0bf2042c4308dd03e2251f0410c21244519c63))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_303 : ClosedState 86 238 (0x4004008000000000000000, 0x80000000000000003ffaea2a00080000000000) :=
(br 58
(k 7 14 0x823086509e19c1045c8769481c433a5a0dc168648f1104530c30ce0dc092968a60a6168298b7104431110cb4ac4b01d84d4944a4078451623381f06604a1e46518c02f1b4328a60da124328c61e22186983312c5d0430cf0ca2e42e8a62561d84b05d2360cc6317c0c20b42ea5211c30c1383f1640d45f0960b32bc1684b18619c2e8de03619c2e83518c5b)
x87_h44_4_302)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_304 : ClosedState 86 238 (0x4004008000000000000000, 0x80000000000000003ffaaa2a00080000000000) :=
(br 70
(k 7 15 0x1552925a1943091d06b19c1941644706f24e278198c218c33a1e0de0a647d2924e0a61e4258674b435c258670d626a4a04b0a63086b0ce18c1d0238ca18c3386112410c3083f09e14c14c4b0c60963382588e3a8598531d61ac5f00f24a12418c4b06e17c7d8888aa0631341885306312c1f9111041ac671740de5785f0aa2242244b0820823cc630eb30c5b)
x87_h44_4_303)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_305 : ClosedState 86 238 (0x4004008000000000000000, 0x80000000000000003ffaaa2a00000000000000) :=
(br 43
(k 7 16 0x9585da520f224436836986218234918460b41b8910821221052504117c2482486d08d0f2308710be3a8a60d909a948660ea2340c21e4b703a102668754444b04d1120e21944484d4a412c489e60d42241a87e09a7087e8e10c21141848d0ec124470b711a12c7516c184448ed0c9112164328794740b28e8530b4164428611120f43288a1c248c48c811122f8298e11d4184248590f22245c85b23463)
x87_h44_4_304)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_306 : ClosedState 86 238 (0x4004000000000000000000, 0x80000000000000003ffaaa2a00000000000000) :=
(br 63
x87_h44_4_305
(k 7 17 0x45224b31d205f2246b0d724424429a3e1821c4308ea06b0c23a83d10a2fc278e9115244810750f223e3a41e9021022241e8d60c6488b608916c15c448a618c3546b1641ac164910f20d6408388b63483589483f2241ac750630d62c8ba1b21ac3a8ca08509a1d4630911121d45308916c670c30760ce154cb23618c0be2586916c8d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_307 : ClosedState 86 238 (0x40000000000000004000200000000000000000, 0x80000000000000003ffe900000000000000000) :=
(br 65
(k 7 17 0x1942985f03f0fe2d85b8c309647c3c84d0ca1c48592511a2e8124fb18a3a46f06f1aa1944504706b0fc2f84f06d2161943581908a3790208d23e1dcaf07e17c7786f08d1945107788e0fc2044f0510da378588be0b61146a8fe23463)
(k 8 21 0x3b0722e87f08d0ba2b82b84f0571fc610290f202c6304086d45c2385d0d11bc2a86304b0c23dc3187d08e0f65f86f18e4682e8f30f61f4b10f517a3f8be0a21241245b07b1742b89484b0ba1ec610c60f6368a621c13c238510ae1bc2285b0fe1843183c85b10e9485882791a1bc5f08d08a1e42d85705b184318fa05f0c21fc8d0c621c378aa04f0763e8ba04746c2e85f1b45907f03308a4381284310e4684689614412c368c208d46c438350a617c5707f0f221c2b8ba08d4447c85f18c0f43648d0ba1242c8b90c6378ca02c86548c8884d21c0ec6f04396a288268ae23e1346310b1e61bc5d0b117c6b05109216c16c2a8531b436c288b117c094650b71b63041485507a172298ae08d31c328490ae2c8268390a230c6b0510ae4a4610b72223f8ee07248403e0ec2b0921944307b0c61747189a2321142e8631840ba4386307e3580f42e8de1ec438fe0f6234628630fe2d86d8e316471))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_308 : ClosedState 86 238 (0x40000000000000004000200000000000000000, 0x80000000000000003ffe800000000000000000) :=
(br 68
(k 6 9 0xc21642d8738f70761245d0830c20b29380e88a0b23046d0ba3784951f24e11c2a85f1443e49184d0be1b457)
x87_h44_4_307)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_309 : ClosedState 86 238 (0x40000000000000004000080000000000000000, 0x80000000000000003ffeb10000000000000000) :=
(br 66
(k 6 15 0x53092388510110960ec3d8ce0f62b80ec4d02215c2987f1942f4248711ac2342c83b08e14c328888d61c41c44f0fe318359c60e2494358dd1a409618c470ca1a4288da05886311a619724246f)
(k 8 17 0x2a8b623411c4684d0923188e84706d114510510923782184d1740748b8ff09a0d4690451a211c144418aa08a1542888d16c20c198490a209a468d20f21542888d0923183485511a41c3d8ae02e0942184906a378ee0269062d84685109a3183d8d21742b8a60da1748183d0454a43483d83704906e2286f1dc40c430c706e1bc218690ba2984685309a1242e8c609a20614c2184d1dc5b1641343192108606e12c1d8b719a10c268692ec6c8570923885d85d0cf13433c5d86f07a5881c48d0ba1340880e0511344502885d094590450a2368570210ba858ca03511a45c8684320c2c82189a15c106628e218a15c6519c1743885524e1b20a6334770622382e8710f63187f8770de1583887709a248d618a0942683382e8671643484d4a41742a8490d20ba3183b09a3586685d0621140e8491c40ec2c83108a16c234631947f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_310 : ClosedState 86 238 (0x40000000000000004000080000000000000000, 0x80000000000000003ffeb00000000000000000) :=
(br 64
(k 6 11 0x96948430b609212c2885b0ba4186a91d08e1743f8ca10a1942e8c60ba124888d623a2142e89a0b21147781589a0f40f42688519477)
x87_h44_4_309)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_311 : ClosedState 86 238 (0x40000000000000004000020000000000000000, 0x80000000000000003ffeb89100200000000000) :=
(br 49
(k 7 16 0x248b11021741c84d0ca17a06c2885d07211c308fa1170fa3084d0729488583909a3381bcc708e0fc3945f06e3589085f2160e46d05502a19c2885f05f194690bd0a215e908472160963490a04f07e1bc3ba424682f80b0f623e2883f0d21b445)
(k 8 19 0x11c25a2e48d2b0861041a42e82191a3280f612a5610c7d04709e1dc2e83b0a21b4348c222e0741f87d0691546b0770431741f80ec610ca3481e87d0da1747b1170671a41f87720417c0fc671ad0b12903b0be308c504913c45c2a81d8363ba4207e1ac1bc2aa4212c598512521622ec308390d6348160c20d65992105f1b44a44686f32c19c311290fc2cc1c8d204e314088390350de194611dc0306b2421dc1ac209761a61584f0ce0ee204393f407a1442a8670942146c8860e441c2f85122a2cc610250c21942581f8651a46b0bb0d20961a432a4a17c6d0c50fa2cc1c8061b87886d0ca1849487b0360e42489487d1961dc1890214c1841e8aa21645c2483683d0ba408651a41f88a1c22341ac59853242348390f90761ac908a20512cc908ba07e0dc17d0b18e484468278371940dc328511dc8102785f0ba4085312907e194691144d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_312 : ClosedState 86 238 (0x40000000000000004000020000000000000000, 0x80000000000000003ffeb81100200000000000) :=
(br 63
(k 6 11 0x8219c2984918c1243f0960494847484b06b18c6909083909c1881388d08d1949286718c5d0410d606218c5d1341dc125170f911a3e81986f19445)
x87_h44_4_311)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_313 : ClosedState 86 238 (0x40000000000000004000020000000000000000, 0x80000000000000003ffeb81000200000000000) :=
(br 56
(k 5 10 0xde0a41f9190aa09e3d85e83f0f63580e8451fc11a638bf0fe2dc5d08fa3a09218c6b11a17469)
x87_h44_4_312)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_314 : ClosedState 86 238 (0x40000000000000004000020000000000000000, 0x80000000000000003ffeb80000200000000000) :=
(br 60
(k 6 15 0x14c3d84ac9096e0e43585f1b49383485107e2a83d88106211c1dc5113431c2a8350510a6269071741ac2c4358c61341342f8d21746500e8631741f8691fc18c1f83d8631747108683f0c63945d0631447d)
x87_h44_4_313)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_315 : ClosedState 86 238 (0x40000000000000004000020000000000000000, 0x80000000000000003ffeb80000000000000000) :=
(br 45
(k 6 13 0x6d20e1dc1143d09a0e21f4368f602a1c4690771440fa2283e8fe1346302583f49c7b86707641c2dc6786718c5d0bb07a2a87b8ef0ee18c838ca07e0dc3f85f0ce1dc1dc550370fe19c3b8ca13c8d)
x87_h44_4_314)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_316 : ClosedState 86 238 (0x40000000000000004000000000000000000000, 0x80000000000000003ffeba802a200000000000) :=
(br 59
(k 8 17 0x2c4468468360e41ec4d12910c2c44689610b0962a83d0920963c81c8431446f0908390863781bc5308613c3c83b066288378963680f42287d1ec4942143687d1bc1248d48412c948f21720cc4d15c11a464bb18a0f62181c89613411a124c1052154571c403e21810c490962681b0720da48457076232084389762420e4218f63484682583b11415c1d8a2162134288468860ac1d8d20da15c3319409c0d8570949662586f12508617c2b8f60ae1347284f0f219806c5108a0e43484311a1242b8a62c8588450760861948c8de252288948ae25205c6918404a948690de0dc8c84f0090361ec288860cc3c85982786f214288960ec81)
(k 8 19 0x11a1d81b4bb07d10c1c8570572143c8a60e28c88c86512c0c213c2284303714c1f84092519a2b8379190660dc5d1f40ec1e80584f2522a8450d918a0d83904509613c3e85d0a24084680ac289020ece92120e4298d90d22e46103d0f202c258290aa06e1e48e8532345717c05d11a2580b17c410408299210622b8d117c4d0610761e44a44f07e03511a1843e88509e4083c8762f817c08c611d21e4208432042983f15c5903b0a63342463082507215c4a44117c1a4b71c47b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_317 : ClosedState 86 238 (0x40000000000000004000000000000000000000, 0x80000000000000003ffeba802a000000000000) :=
(br 45
(k 7 11 0x9288d17c0fc9386d11a2c82a88d0863e8370b91c4494468710461345701f0fa04417c2483b0ca4682583b2040e42185909a1845108d08e0e4388ae3b82b88d04b11a3b83685511a2f8918390f62987990311911a308b21c46f)
x87_h44_4_316)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_318 : ClosedState 86 238 (0x40000000000000004000000000000000000000, 0x80000000000000003ffeba8028000000000000) :=
(br 49
(k 7 13 0x3f08d09a02c348be06917c5906e04d11a638b71c42b81e87911f0b2288ff0b11343fc6991916a3e8588bb23410c0884d0ae11a388ca08e1443c83d0ca09a249023b8088610860be0da13c4682e88d06cbb02210c1dc2e8720ee3095e3783ac2686511a1841e8ee0590e2184af1bc5b01991a14417c2b8510fa3284685f09e3d8888b11bc85)
x87_h44_4_317)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_319 : ClosedState 86 238 (0x40000000000000004000000000000000000000, 0x80000000000000003ffeba8020000000000000) :=
(br 51
(k 6 12 0x1170fa1942c80ecb724a02e08c8e8b21621721a4610721345f1ec0c6588288370e22343187b10c8b87c8511341c84083b0a618c3285118477)
x87_h44_4_318)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_320 : ClosedState 86 238 (0x40000000000000004000000000000000000000, 0x80000000000000003ffeba0020000000000000) :=
(br 63
(k 8 20 0x11a3185d0ce1141bc4a4670ba0ba318431f40fc1c84509618c3382346307e15c258f216e12c318ba1c24746f16418c7c81da524081e8188ae1664680ec1c8f62c84508d0cc49c810861742d4408450163d4630408330f63d42901642847030a462144b17c1c212c5f0b2114104248ba18c0921045f2044d05707924e2c4468c610c2343308d4442281e46306610c8109382907a318810ae258ee08d07e4a43b05614c204858861020cc2c88a08a2046f05317406e154428ee17c4683788a20e2345d18c650b722216612c4310208d0ec0f85709218c5f05f0ba18c590430c60cc651a403a164138de0f20f21e84509a3d83d84316e41c258ba0ba348e205d11a599030c20720f4308551dc0742a92720e1841c8b223e1544d0468b21743b84d14c2342a85319447c3e8650d22f81d8771c45b)
x87_h44_4_319)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_321 : ClosedState 86 238 (0x40000000000000004000000000000000000000, 0x80000000000000003ffeba0000000000000000) :=
(br 53
(k 7 16 0x48c4f0760ca1f4810550ca1743c8c60710c60f22fd0b23a104588be3d81889385d22e134329020622588c8492523488f85d0761342f8c63f81541e85d17c18c4083509a0e41f84b0d2174328fe07a0fe2a8650710c62e8de2c81bc3483b1fc5b0258b9036408248d20aa194268ff18c2b8888de1ec7700d8fe0fc0b22f8391ec0cc3284718c2bc570492321c42bc5f1bc0762047b1a485)
x87_h44_4_320)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_322 : ClosedState 86 238 (0x4000200000000000000000, 0xc0000000000000003ffe800000000000000000) :=
(br 67
(k 6 11 0x22e1243686706d11a9482b86d0a211a4a46717c1442682a86d45c1a8e70520922c8571dc0ae1fc4b0f618c15c5914c0fe918590c630c6b)
(k 8 19 0x4188e13c2f8268731860fa39c410b716416e3c85f1e61ac891741ac0fe3c86b1641ac5b0be0d61f4610f30be39861906468184b71861ce17c4103f0762c9020ba17c2bc2d85f164408298e6106134398590fa3089601f09e0fc7304183b4346b0fe0fa1cc590b61ba2342c8c20fe4845f15c4543f845c270a24188f87f22411c398ae0aa234590d62422f8c608a3d42e8418ae2f430c738a21861648d08d0b611c3985118c670450fa12c4192505f0962a8258790aa1fc2f85b0d609217c6e8671648d0b71ba1064683c84d0fa1644b0be2b8ee0792dc7982c8670be2e88122e0ba2042f8ae0961cc5785f18c6d0830be112628591f635c0f29388d0ba0be2a8d617a1e412c30a2e234368590d63b8de0571cc3385d0be0b23091f1120b22247f05f0fa4086d02b8fa1642685f0b511a3b82e8510aa1fc8948414c2f8f21ce3cc2b88916c48c8b88918c7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_323 : ClosedState 86 238 (0x4000080000000000000000, 0xc0000000000000003ffea22000000000000000) :=
(br 54
(k 6 11 0xbe1dc1bc2f8fd46c204224b70d61122f8561191121582588911c688450d441c8485f0fc1143586306511c2f90a0b60ec3186b19c0de11c890731642685f0b618c69)
(k 8 18 0x7911a1542b81446f0b615c338552240de0d42d83988a8f82b83f0de19c8d0aa2c820444a3e49c2a8850590de11c8d18c2142244905b23e2344288a2422b88b889072204630b21121642b8aa3b86f8fd0ae2142a813c89062114670338b612c218731640e62c8532041642485510a11c4688118c4d06707a096408cf06710a1687784519e2fc1b03b1fc48c208590a612c0d87f11c088570cf47410a1383f0a61443384913413c3187784f1cc6787f0de09a338572342e48c84b0223141245900e134214571dc6507ca424a41584b16642416c430890b62985b8c62f82183b0731642685f0338e610c10c6f22410a6284d0432242b8a60ca2d82c8531120ae2f8c63482387f8593347c8408921344849488917c1644085f1bc17c2984d18c6b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_324 : ClosedState 86 238 (0x4000080000000000000000, 0xc0000000000000003ffea20000000000000000) :=
(br 61
(k 6 11 0x55224428468351642240d921035164218571344a42b82b8a6112318be1720e42244d2320aa224630b20aa348ee01b0c62f8d60d64646d)
x87_h44_4_323)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_325 : ClosedState 86 238 (0x4000080000000000000000, 0xc0000000000000003ffea00000000000000000) :=
(br 65
(k 7 15 0x1e84511a15c15c5304d0822042288d19c288778e10a2234228be09e1242988884906c0884d08212c2b8ca1de3140dc4705f1146d05107a2343146d17a47c408de0ca0be158470652342046f1ac46c929071a214c2481a84d19c0f4448351ec6902f8ca0a21942f89a0be1bc6d02b0922289384523463)
x87_h44_4_324)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_326 : ClosedState 86 238 (0x4000008000000000000000, 0xc0000000000000003ffea80000000000000000) :=
(br 65
(k 7 13 0xce1e40ec188772dc194278570ce1ac12c612342240a83504f1945d08d0ba19c450bd1da1240f48d0ca1142d4468ba11a208c608a18c688de0ca2240a86f17a4945b8d204296e234570ba194224450d224a114668ed18c5f)
(k 8 21 0xec2181f8ca19c3581f8e607e12c5b03986b1642484f08d16c3388506710410c3581b0b60fc652042523b8948ce1b2204428ca16c0f4248e62b8409290571cc1f4670430e60ae29837194450888fa1ac328de0850aa0f4bd0ca049072204790ca16c770588ee3844083d1da1042986515c19a2c84107614c378651141dc3587d0e34a48d18c02a3b83d0d62144840ec450f216c318ca3483b92707a1942d84505305b214570c61a4194228de0531f4248850d30b63286b2342cc3586308a2a82984b0d6338c209603509c1c8650cf114259020a62ec2c83b88d1cc258ae2424a43288d18c18c328d22f85b82c8550b62d46301e86717e3343582a08c2f8d20fa0e65e8ef1bc8901d24611c18c398b21231f42c8a61ac4941ad150ce328918ed16e4482986b096224318670ca2f8ba0f20f42a85d03191a1743ca4607a16c318470ba1e489042a524945b8a60ba3580f4b506a0c2428768aa16c0dc6717c7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_327 : ClosedState 86 238 (0x4000000000000000000000, 0xc0000000000000003ffea8a0a2000000000000) :=
(br 47
(k 7 16 0xa22cc15c218bf0961943488d08d0ca2da520650770ca1343096e11c258e1204224778d217a194428ae08a2dc3485317404e0fc25902174214571f4474428770ce46906030a4636c8b8f320407e418772342e81b91708e07e4688515c73)
(k 8 17 0x15c2284b0ba17e4083f0812141342b91a1211da2b91106705610c258d20ce15c2c90123414c219020258a6154218ae0f21441144b0431946905d8ae096328218b24682984309640a523b82684307e12411c3283f14c4844f11f046134278c20f21f419c610ca0821944d10a2b80ee5980308a484b11441b44285112c18612c4f07e4749287085315c1341343919c5d05d077194278670c215c09e5d8d136c194214610ee258428610ce1b91a0ae3fc1e8450ba1943084d0430a615cf31b60ae0a89084308a14c2382b86717489096073134308430ae11c258229211be448a234906023a4a13c0f44283c8d22b9060b22243980e43996e2b82b84b2041e412d2904b20c8d1dc2246d89188909636c7719c5b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_328 : ClosedState 86 238 (0x4000000000000000000000, 0xc0000000000000003ffea8a0a0000000000000) :=
(br 49
(k 6 11 0xf22bc8a88e19e37c4f0ae0fc8308116633c5782a8408650a63c8890d29480dc6516a0921940e91a1e4831dc0550d2948ee06911215c268854943b9062f83c82885b4a44684a45b1a200c229061cc67)
x87_h44_4_327)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_329 : ClosedState 86 238 (0x4000000000000000000000, 0xc0000000000000003ffea8a080000000000000) :=
(br 53
(k 5 10 0x2345787344c2e8b907617c17c2482385f1740e4238ae07e2144b0a20c20dc2f8d222a3189191723483)
x87_h44_4_328)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_330 : ClosedState 86 238 (0x4000000000000000000000, 0xc0000000000000003ffea8a000000000000000) :=
(br 55
(k 6 13 0x7914c2d84b0c60f20ac2585b0c6578448908610ba5d84498a1a22ecfb07e1128985111305f0861b44088a0642883f1f4114578df08213c07e90867174630631ac83)
x87_h44_4_329)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_331 : ClosedState 86 238 (0x4000000000000000000000, 0xc0000000000000003ffea88000000000000000) :=
(br 61
(k 8 14 0xa20a414c2a8be0ba2043087323423415c7d05109e134770a62521a45f03707a30a4a06e464358358fa11a3081b88d15c8305da4a09a174830d64483f41d11b1065b85b8aa0810821a46f1061442a90a0ae13c2c86b03e0fc13c2c8de0b21f43584d1dc8d4844942a89488903b144591250ba2986b02aa422349485317c1a43586d05d49c1b85320c790088430ae204148fa0474946683f0ce2c82784d07d2042150f19a3b88904d0c22241c85511a2f82c9030e60c20e45f0a65b85c92710201a2145708d06e338768350da3b9062d82e88d05d0e6234b30238ba234791290794947e8be0472cc6708d0670a2598ee04111a3e84d0b22242347716c63)
x87_h44_4_330)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4_332 : ClosedState 86 238 (0x4000000000000000000000, 0xc0000000000000003ffea80000000000000000) :=
(br 63
x87_h44_4_326
x87_h44_4_331)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_4 : ClosedState 86 238 (0x4000000000000000000000, 0x80000000000000003fe0000000000000000000) :=
(br 76
(br 65
(br 69
x87_h44_4_2
(br 68
(k 8 18 0x10e0f45706b13c2983648d08a2887b8b524e15c3b81dd0f0ae1d47316c0de7b84f0b634c468431ca08e13cbb05708611c378e6308358638430de234268c221246c5b1241442486107b0812ec2482486921c288c30f431c288708371243086923409e25424a423844086b1cc2422485713467038a4e08e13c611764544741ec8d09311c670450452541684304b13c7315415c3b87109e124288530cf0e62a84d0870aa124268b60a21cc610f704a154268ce0ce1546325c2ec668438b61fa184668e623618c3b84d25c07a144248cd0e64a84d11a338218730c62a8be034a426386c8128ce154970970963082343097625c358920ee1c43386111a2784b84b10e2543a8b62e8124218554040e62a84d44432c3984aa023082685d0aa3886685f16c2e4868768e69081242e92a3dc728970f7114278631ac7f)
(br 70
x87_h44_4_3
(br 74
(k 8 18 0x1ec3b84b03f0ee3283b8350962f84f0a20ee12c5707b14c3ac348df1ac2049084d0810ae1ec258f21762883c8531a43a823a362d830c3587746c49c17c47911104790b50be1e42ba423088086509a1e424e3c86517c2385a8d2384474498ee0e717c0746906e308ce03e15c2785f0de05f0f62082f91e212248ce032a3649c3796a2ec6108f08e0fc278218be15c17c4787b1ac790bb0f20f22886b16c550338792369484785545403d2104b0ee21c748334441a4408cf0ea0cc25a323982f92511b0921e4751261d60f42f8790ce3081a8611e210c2f8ed09e2a8fe1761fc3d85b0dd1d61ec7901f11e1ec5886f0fe3746718c0cc3189317631c19c5b11b21219c2085f1fc1fc2b89e0321a42582087a144338c203a1bc2987710e398338c70de23c1ac3fa4a1242f8630e606621c691545d)
(br 63
(k 8 22 0x23e1343a82f84d03e87147c2698e3942707d0e61d43b03a07d0ba1c41998e1341f4809ca1d4450638ea13430c268ba2443889e07d46c338478671743a8c603312e24cbd0eb0e622833a2a04c0e83b06718c464938550be2d44f1840e61d81d09e18c6e8de23e13c728d10c6134115171ac0ec49818a3e3940e83a8490e6278d12160be228888e50c21d46315c0be14c97126124114610938930c62e83d08a7282e89109a8d84323a34c124398388869280f83b19c770710970962e82f87a1d40743187749430c21a4e07613c318714847903b8431d613c5d06a0f4208450921340c45511b0863c88385512e4883991e0730ec228d21221e43484d17c1221c8530e2134611270aa25c758c61ba10c3e8228be3387283f1ac5b)
(br 46
x87_h44_4_5
x87_h44_4_10))))))
(br 75
(br 63
(k 8 18 0x2221b43a8498531ca1f52308886d0b215448a464745f1230be4946a8e20da2220e62c8911a6918ee0924ac1dc648bf08e17c438b548c4ac9283523416436877222184731ac48c8591d0fa1ac1e8ff0430c624c5f05521c1ac9191a3483586324a1f4790bb0330963980885906948c6b02496e15c738b618c8f06b19a0da155230ea3d82d85317a34448c5e86b13c1381d08a1a23dc2e8b20b23183c8da9081b4318be1c4358269171dc12c3b87547409e2343a86d0ac8f06b0be1dc9149c1dc1cccb1c62ec1d8330a624621c5b0c61ca07c1891d0590de888d610c38c1e8bb424434318aa22e3fc198430570b23987734c89)
(br 62
x87_h44_4_13
(br 60
(k 8 23 0x369fe1344580742583b1161446f0ea1a42785703d19c3683d92108e0c43689a4783989103107613c7511f22e2444d04f1160ec5511111e368d602985709e488371162bc8d1071b415c288e605a2a8e211e4b43a8cb1164a41d84d04b23222c2786d4941cc3d88b1c46508d0d219c888c902d06a0f4368de116388651dc1c43b9250e6318328370ee18c1c4968652520680ee3287511a8191b19c6112502b3949086b08e18c3a81b8ca11606627863154368188e22f88e8e70e711a23c8e8be05629822c2b1c44740781f1ce34c1c83719447c188f71dc23c8e8771a41c44784d0ca2b8868390ae1dc3a88f1b45d02e88d0aa3882a83511a2f86587119487)
(br 59
(k 8 19 0x6b0c61121b44b0d20ca1a4308738f3116358632e4092358651161b4cb0670611ac46a260d22f43686317c1b4288368ca1a41341d86d25210c318c23784586f0c63886584b0ca1c4798631cc1ea224318d617c3890d0de0de0ec358da3a8308530c61443486d0751161b46503686122d230690da1846f06d19e388f60961cc184238632f414c398cf0c21c4319ca01c0e6678e70c6228310470de36836927076178698c50c6234378d62e81c42e87539c2688585d0ea2246f0731ac1c20ac6f0d60d47383a8f619c6d08b0ea1ac6516c22c0747507545c0863a8c50922683d87107b0fc3186f0a63083487325a474269111ac2f4318430be448b206e0641684b04b1ae9183290717c144328d219e45c448e60e61b45924c1441a44685143c12c234db1241943683b17c17c2485111a194748de0be16c1d8e20e209c8888d0c612c730369260f63086b16491)
(br 58
(k 8 19 0x11e0ec11e378630b617c16c1585f1c52107111e16cd10cf05a1bc1a84683e0ec44c4691e0621344b08917c6b06b09e868134888714948985d02a91a2246f08b0b61344b06f23c2f8ae0b219e358358be398378d306e4241c82b84503742c8b06f0c61cc2f91e11a358ca05f11e1bc1d0b311616c31a4221208c1c86509e11a218d63381785719615e4786b0888551964584f0660ec2d86b0462c82dc8911e3985f1b412c6d83986b1960b68086d8964488f1a42243987991749c1ac398890ca929290310e22244d0890722e8448610be3692603711e3283186d1ac7b)
(br 61
(k 6 14 0x91234168d517e02c8e82f09311c116308910d21541442a86d1161591e24218449847049a460b48a8570e6388268268561848f1641261bc3888f22c650a608d21c2086106e1a411e938453346b)
x87_h44_4_19))))))
(br 73
(br 43
x87_h44_4_22
(br 62
(k 7 14 0x11c4484785513c1bc9588d96e43c2ec6686f17c9281e8510de1ec3b89e3682986b0c617c1ac3b8631940ee18cb91aa3792205309e1ac3b8da0ca34c17c6b2443bc1e8de24844887089102578728310e5092878fd4b4204378bf24417c6d08111e258b60a21dc648650ed0aa378e608f2c42087112234c0a8c903e2563fc4711b16c45c3a8871bc7f0378871fc3285f91520a1bc910e60961cc4386f16c5d)
(br 72
(k 8 19 0x560f41dc1a822cb50f62883b83d16421c5517c1ec2a8268811dc298198771646102c8f607b17c2c8c221c5b0ba0be204298da03d0da16c1f1aa4541683b1c413c8b8530be3fc3681783f0a617c710cf03e1b4771944a43287f0e51dc3687118c17c3f88716a34c388dd02aa4642c388b61021c42a853194670770fe0ee8e81d8e20f61c45305f10e1442984f0ee328d210e0f621c550da3742682a8ba10e2043683b0e21345b11d03b21c5f83f09e19c3b8ff09a3281c46d067194d31ac17419c3f9a616c6e87f8ca3983b8438510be2a8918770f41686d0458be1643586d1740f45c8530da328195231cc6f)
(br 59
(k 6 11 0x1ec3485146c4548d8590de1943d8c223a34c43d270a21fa184878de07a49c308ca4588c90f032a3a3d48706517c378691b44740a92703e0f43345c88e1a47f05aa4e44c2886906919473)
(br 44
x87_h44_4_24
x87_h44_4_31)))))
(br 69
(br 68
x87_h44_4_34
(br 44
x87_h44_4_36
(br 59
(k 8 22 0x1b43c8cd1b224401a4a83d09507a1fc4908a1b41a8b603b0ac254730b61b60fc6d14c0fe0d45b0a6278388ed2164043c87f18a13c124531342e41b4910f22b8668870e643c0c82d17448c2484d0ba1b63681d86d0921cc910ae2f81a9170350fc0fe2f89113441c918732542e8571841442783689a1741221380f0360fc6106112a0b42e84b0f22b91e1da09a2e86d03d12a23c6105f05a244148ae3784884a9b218462837a3e1b46501a8a203916c298571b42284892712a2682291f12a3286182d00a03c0c873122308168ba35812c950d61223683085d1226d825a1622e1842e86d0ca618ce11a1441b44d06d1941bc1e88f09a0bc328ed086308328ed09a0fc244610a62b821cb11b215c951ec11a9683d8460b423c4b1150c247416a460ba19c35a4e0d6384308ca1860c21b4b919a12c5b0258611a65c8ae12a4541b4cd1bc75)
(br 58
(k 8 17 0x19c2b86305e03516c2b86713415c258760ce15c3184313c17212c318c23343683689a16c6f0351d60ec5991517415c258631cc35c3988d0f23d82081587b44436c85a060ce15c3185536418c278570ce17448c198311543789a4780c62482722e478570e10e612c950950f2174468430f62683f09507e1ec2a8b62982bd2d05a06308c8187336415c4784f44418c3c8df32c09e2486711e1ec3c82a12a114908630f60bc2183c8ae2044d095222378578630f630c228b618615c398ba328618571250ce30c3185711e9583906322e2786d89510c11e168630863282552d2460862485b0aa378d61660bc298378aa3744a810c3d84a0340c84a8621841f04a8b61942386f0ec71)
(br 54
x87_h44_4_37
x87_h44_4_42)))))
(br 67
(br 60
(k 8 18 0x488378711225d8474a41982308e8810d211e5987d484430b30762222f86583319449c4112911c1b43f88113445c1a8651f43b85d91e16619c2f8772344b0cf1021e2134409862985e82f07105e17c0da4206211c3b8862043f83f8ba3182082044b14c07c19847194154218911c47307107232c0ec168350aa2f8650a63d87d83d0911740cc3889a2123e46505a092208488331a442c3288e07a1743488d11e2a8198430a612c2e8fa0a618c208770e217cf315c12c4683b20e0f60d43991e0360e4478731942683d8dd1022383e8a619611e2388d17c10c2b8811dc5b)
(br 63
(k 8 17 0xba88890a3a0ba0f61bd1d1da4a81e85b0de20423418c5d48c11a1bd1d0764a8b203b2244a87b104104718ed24a178318670b21bc348378920e62a84485516c112378150b62e82a8891b218c8d1ac112398430690ba2d87b0891ac470888c610c444318960aa04611c890891645b0211e21047b06324418c4a8d60da1ac811341cc16437a5a4240b22046b12a3387585518c3d8a61121a42c8238da2044843d9222540b28f86d1022546717c0be1e81d8430e61ac1f1920541cc3305f11c378e20d63ac718368960cc6185308604e47c1884503d1642790316c07a5c88d03d11a658468f923a2d85f18c7d)
(br 62
(k 7 13 0x966c92105f0340d61ec5108e1882b04b42412c3b84710c6d08d19a07c1e81e8ca0da378ce06610c2585302d0de3589221a1ac2b88f0ba11c4484901f0660f43782f8ca23c6706503e1442586f06f11c6d15425a424bb00e0440d818c890364246d06d15c224898211ac2184482191e3e42b8aa0c6102195192120ca3587b19c5b)
x87_h44_4_49)))
(br 43
x87_h44_4_54
(br 63
(br 55
(k 7 13 0x7325414c891f20e61d45d8fa0952f46a85d0531d47103b12a18c2e8d60d30f62c81d06b2041d42c8c60f64a8318bb1b42fc898590da1844a9128e80dc7a80b2243e82f044a2a1ec530f908918c2a8d603b2243e83688114c6704d1d42d43a8e2908124cb0c61ac5d80e84689e164319121121c43589520410c2583b12a4446d1111cd25)
(br 56
(k 7 15 0xbd0be0d21d45e8770b633812cb722208e1f82703d02a0a42d8472241e417c5b1f444c4d0790b608e2a92a0a60ac2d86b0fa5f8268f69680342251912c298788d50fa2d89188916a2046b0ff09a3da3a0d30761cc3d87a4741486184b1121ec268b61aa434794842ec398308774b41dd1d02b174358638b748491)
x87_h44_4_62))
(br 59
x87_h44_4_66
(br 57
x87_h44_4_70
x87_h44_4_77)))))))))
(br 75
(br 65
(br 69
(k 8 15 0x8e3b44a83c82d8712c46a8134550b64482886d89a16c3b8da1010ca5b87d066228448510791542783e8b61c43f01b0661cc9502d11e1950b0bd09516c1942d89a1dc1950b10a258ea0c212c398428950e63c8168452241cc4496221e184778950730f25ba561de43c3e8651d45703e8333cc738790b70fa3885785f224258398750fa1943c88915c5d04b0be1940da1242a8650a29182e9c64a88286b1e4388255270521e48904b15e0f2224410661122a8651d463)
(br 62
(k 8 19 0x5c89104f06d1228f8651de44c7381b8c915c930c90ca0e41e84109231c6886897a0c211c298da3485e8d50e20e4348f61721243487b0ae2281224987b44c1c89486d1a42289617212417c32a1639c08e14c25893494689291da1c46903b0694a41b87315c1a46884b0e23d8a20930ca92830a521cc1243484f1e644c85a4e3a82580e4388d21d43d84e1261e41308f22a1883b06513c1c41f88a2e831c6909109e2b87b1230da2584509109e288278650f631c5d0ea09e1ec4986d47c0c23d8338ba12415c510d247849c328551221c428a3619c8516c03a348b92460e42485103da460b4218e234448c388d11e487)
(br 71
(k 8 16 0x951842285d12b1241241747b0ae2682542e8f60b617c308ae2a81245d11b15c650248ba3681e4b12564288f8950f60922e82e8911ac328248da2141e4898850ca0dc571440d6228390491b41245d085134214550850da288488b12321ec610950492dc368bd0f6328c61ca43412a1b83289514c22a5605e1ac3298e1221c84d0c20b61ac2b85321a11c06c2b8c212c851de12a184630631b4690af0c21740ec188451cc2c4208510f21848592a0820dc398cd49c12c850aa16242c5f0851a475068a5618c17cbd10b1a467)
(br 61
(k 7 17 0x2785b03107a2985503b0ae0b41a83d144938298ba1142686102d22a3480f426922184208390a238c168178d20aa1343688e1f62290a05a11431c358ba1a44988986908e24c35a563881481344298e1b51f08e0bc18429829174790770d54541d8718a219e214790690e218410c2285b0c2938411942142585515c750470790d23582e84718c3a8488c116e10c8d8674ac0841483949c95)
(br 66
(k 8 19 0x1921125e8db09e3440ec248da0c22cc8288a1224645b8bd10b23a2249304503c1dc550448c21b41c84908a0a42a86e0ee24c3d0491220e46502488924c5f18c0aa5e832449a4a178358551141143f86111c42c2286317c570650951e609214c6d0d68e82d8550a618414c6d2f40d41f8530b61ac5e8c611c0c65e8612522f85e86303e124451a41123182285f0c22b82285f1a4114530ca1dc4b0390e20ca17c258c60924543683b0ca4982488919e0d4258651a47d82f82fa4a2b8a215e04f0e27088244c0c69685b0ae43c8c8d208944c4b4318d22a85889606315c5b89317c0441d84b12633c7181a4df21e248571447502d0be47c838391f60d60be0dd2b15c3442a8370a63482b8960cf23e124630ae1a4298a20894743490b1d479)
x87_h44_4_84)))))
(br 69
(br 43
x87_h44_4_85
(br 68
(k 8 19 0x24a2d41983385906617d1711711c3348285a2523848b82d1548481b4590731542785b0c20fa2f8850ce25816d0d2320730da19c2296e92819a0208609c4d07e32c19c6d85b25410c2c85b0aa214849262264041cc55126256268950b6258ea05916e16c798ea1be4941ac530ce4981f4930b62144a8aa0b27d8a204f0fa19cb704d36c0fa8992d0db0d61644a8a21e4750590da258258eb0b6498ba1260ba3587908f17a11e2685b0962146d02285f4ac7d8951cc24c5d8850da16c478ce3188b81d2121b61483924a12a24cd50330be1682685910a2541686b8390ee368960b21b43585f20a3185b8952461cc3188a378268d50b10d6378878af0d63a85b88a0de43c4a83f1442146d0cd0aa17c5b8ba0d617c239050390a214c6718c71)
(br 62
(k 8 20 0x3542c84304714c2787724c1b610c2c91a19810c2c833234154248498ca5e84684235487065077184278388aa0662c8ea03592610e9291a10e9385a0b21c40b41c90e0a613c2a867234218610710ce13c2c8ea1f824c1c87148c6d8410b22286c8430c207e124109260670be898ef21c22824c8d1d40b21849314c4b07982d0b2194930f31d40b42189321c510590b71920fc4391a0cc24d1f08a2e8218750750710ea1cc550ca1751107605e11a2c831086104531231841c8918611440e21852305a1dc1d91713c7b07523e48c2288e8771442e892835887444415292345b08723a12c2887b0ee4288585d0f207e17c5c84b0ba93830a462148f)
x87_h44_4_94)))
(br 71
(br 43
(k 8 22 0x1541e42144f12a244248c20922e82347919c0611ec9110a234338c60f21ec8488508518c2888d19407613c2a8f21142144d031254494490a21743283d922091214468c6358428910b62544684287f13c3186b1a41442684a8ba0f22e4550c21942546904512a488de0bd1e43f8850631a4254488de368328db12a3341e50f0962121bc550370d63bc2a8d23a80821743c8912cd29076048a52598b60a21044888a0d23b412c8896608d2cc5b13c1846d0d11ec7d07510a11312259a520f249c3085d1720a41e4308951041846911a298228860368792cd2911a14c2186612a114104188490c2244122948ca1a43e9662584883aa02424428c60aa1142544d0a218c18c750ba1a44886d11a358be07287f0da185291b22222d83e89110c8496616a0dc378450da3585310918c890532264441b8390a21b44ac378690ea1b21e48d2ec0cc448531ac364748531ec1d44288918c59)
x87_h44_4_101)
(br 62
(br 67
(k 8 20 0x5209e249822e51b2160e41822d8430a61ac688931a42dc2e91b1212345105d0492345905306b0432cc198cb21614c8d1263881bc248590aa1742f9261e24843b0c110c1244b0c10862984683684f126938b61d64545e82d85509219c6d1ac1242e92111a28912044876948948511122583f8b60fe224598a607a16c278450b21742cc448d249809c6f21247c224450650a2368d605e1bc4991d1c5230590921c43ac6d81102609c6909e1141c8849b20be0c46784b08e2890a01982487f0be5d8769481fccb14c1120c52510a258431e438c288298b222a0e4388d21721443885348c7b047c32966948248510d23686887108d08e1752d16422817cb322e1d82c83b2144443d8850e41544687107627821821a5a16cef1131de174258ea11b304288f122457)
(br 66
(k 7 18 0x892f41f83910b1bc09e0f46b0448de184530ce16419c5b04910c3b4930bd11c2f4448be0fe1f8d20d239c4b0598be10c4b45309e1fc2d86d01f06a0a616c890be3489100905a1dc6f0690fe1f84b1141261146f21a0c43084709e08924c648448a62dc2384b17c2d87714414431c278d211d1b42283b0b213c4846124c2f42786d08a0962f8488ca378ae07705a308411221141141c8b207e348928771447b)
(br 43
x87_h44_4_103
(br 44
(k 8 22 0x49812c1d8de11c2185309e16c0ec298ca1dc8d03792601c088251290e61dc2f0770e64484686611a1245b83312c2d032877234198720ee0ee16c399260461c46f039a5216814d290fc4507706f12c2785b0e610c0fc8914416c1984307611c1fc4b0cb11a3b84689e1cc7505307508a1945b0fe05e1fc3688912c2184487524c6904b08d1dc144448710a6498f10450932341d8de0de13c1d84b244398ba16e0e4378498390fe10c2d88a0762581d8a222424c690ea23a144378711cc0bc1c8492345f0e70ea0e416c2785f23411a12410926448c205b2340ec468ba1a46703a8231c61cc2080b44417864a3a0ec2384983b09e298770cb0ba488178430ea24c718652347b)
x87_h44_4_110))))
(br 43
(br 68
x87_h44_4_115
x87_h44_4_121)
(br 61
x87_h44_4_124
(br 60
x87_h44_4_130
(br 66
x87_h44_4_138
(br 58
x87_h44_4_140
(br 56
x87_h44_4_145
(br 54
(k 8 21 0x6591103b17c1f81f91718a16445c849111ac930d203e3541d8488ba154248348be1ac5303084924c5d92504914c3541d8451ae14c24896378968b51f62d82f8148ba0763789306f124670848610a61749307e0c412c4d0ce1543485b122318488950a612434c3385512a2d45d0a21be244689260aa2547d8d23b8658db0b62443285d0ee01fa5632c7d8532240b64482f0c2134910b23484886518c4a43286b0ee2881129285d244931cc1244881544b0660fc3485b0c68e8718d70aa16d110761c61244506709616c318ba09e18c2ea0a044a3a968cb2220961cc31839174951271121121b8451ac1742884f0550a22585b0910ba3188886b08a1a465851134470ef17e2542245d0d112a238b20190521649117a3289081f2120c42e8670b61242a83282585b0c624c450d21749112a2f90e0630ba448130622420ba4aa1249c7f)
(br 52
x87_h44_4_147
x87_h44_4_153))))))))))))
(br 73
(br 72
(br 67
x87_h44_4_156
(br 44
x87_h44_4_160
(br 45
x87_h44_4_162
(br 46
(k 8 23 0x11a37c689050e22529287301f51d4b43886e0d61b43882f89614c3987e03a114114408761c44707b0d61781ad2b1bc1f4368730de17c2984706e278218370e20a6278731340ac3587b0e620c20c4f0de308598d10120744084086213c7f1050d64b411420c810a61ad2b1b61c41886d03e85f0d64686f1061d8358711060c41d89a0821c46f8c213c5708108a0ec39c7b85717c1f4530e21ee15c6b22c30c9487d11949422c551be4481bce720e3744685b9060dc20c468371140b813d1b16e0e4448408922385a8371ba2345518c0f41029688b0ae1588c83f0e6144490490561cc6b1940e4318d109a03a1b41b8391162f8378630a244895889116358358ca3380e83681d17c328530e21ae11c379122561c4448731ac69)
(br 68
(k 8 17 0x7708a3d422c12c7b4b417c2584f0a63689589183b4a40c91305e3581b4f524217a22c14c6d0a2968de0530f69692903b144168d521a0ee1546b1a40d23782688e1a6948e20d21ac0fc4287b17c268e60398d2354b504289a1544711f1be124398a21bc6712119a1ac1ac25a523185e84b0d208b1dc258af0630aa2786708e1a52918417c9481c4fd1be6b8130d71820f45512b1161f86b0368770f41443f0630e22386f0d6298368770a21ac178631a45706d0ae17c04c6906709a8c88f87705a29855038a3e1f834a1a072154268df1442c43b88e18c1c4278631ac83)
(br 43
(k 8 24 0x7885509613c1243e85516a13d2b0510821241e84d08e0fa1c81147b0ee37c5517c1f43b84083709e7a83b9be1346b0948ee0d4258811b40fa958de0454b4188771c411c268770d6398288288be1ac3883786b08a959060771c208a45c2490207a1247d17c3886f0e63f83d85509a1022586b04f0fe1bc35a564b437c188371c41147300707a37c398be46836c278810da13435a5a428414918772dc3947108212414c4685f1061c4fd1be214610830a61344286d0c21cc3883884f0da10a3595e1f2204234418a63f82f9be04909a1442aa563b8c624a21409d2d2521c41f82283f1021e81f88114c18c3b84d1ac650711ae106298398850e2234418d602e0bc6519c12c4692b0df10a2f83b8a608e2342986f0ee328968310e63884684720c1dc2783b8c6358d204b07e1fd290288610aa3d83f8731022483f17c0922e46a8ee18c338610da2986f88d0da1346b033a5232837c6b91a11c698651f48b)
x87_h44_4_167))))))
(br 65
(br 68
(k 8 17 0x1bc7b09237c0c411c2b8d224e46c3888212a0dc3886310e1ac2544086a248510d50ae11c4d19c12a1242d1ba10c5502f84f2048a818c814a43543b86709e2ec204434ac4a82587707546c1f8530e21ac3b04091b0568486989510c2783a8de248da2120ae2051f086092278598951bc2386c86d1ac1044685a1762886318419c628570be47c1242b8671440ae8f869184318750278c218c28849434238948491a618c6b0fd252404318e20923690a0ce1544846c85546c0940c85510c0e42a89221e1b44f06f09e308ba12d0fc8a82f10f03e19e1b4810d6334234490ba3389686110a23837d2d21e12c4f0ae0ea1446290d17c2f42544321c5b)
(br 66
x87_h44_4_171
x87_h44_4_175))
(br 67
(br 68
(k 8 16 0x12d2d25649c1482f8710ee1e8174478723142f82b0c63781e9090820b2174318de0de348332541ac254690228294ac630a20662c83a8490a223c6f1cc1a42e8e110918a1bc318da0de1a47313c05a124268752d40741c84104d18c0ac9510505a1d4711bc0321cc6f07a3846906f0d2288ce1620b46e8590b51c60b44f1090b2338848dd08f13c731540391c61340b89537c8486b0a69692b047a4e1cc470e311e17c1f43a8921cc550c62d88e9270661fe454168af0db11e218aa23e164848ce1921444f0690ba18c3386d16c49c878331cc57)
x87_h44_4_183)
(br 68
(br 44
(k 8 17 0xf64083e86908e4782e86f15c1ac3789211e4844683487b0d65783486b08e2d52d15425411c608d222e2542488f0d62a86f19c14c358670ef0a611d290530ce4a84a8de3083a91d07d08e0fc1a8248de1352904d2121f43785f4ac46c2987b2546082986b0de1ec610690954a46716c4748488f8392560fc2e82b87711e3487a0d60f41982a0be1d40e8391bc23c1d8b63684ac9688e03a4b43a8950d23782f837a5a2880d8450cc1243d84711e2d8610ee0330de8b8ed19c7303903f1543b86305b0fa1cc11c530f615caf03f37c1783a8df17e19c2e87713c0e61e8470b61445f04a8e61d42483b0751342e86d0390d6144571bc8b02883b1e238d2d25225249c8f12920a2385b03d08b11c2d89203311e11d2d15c85)
(br 45
(k 8 20 0xe239c39c8392712b12a1444917c12a8386b0a61c43f05e23614c388678e623837c4906a0fc2989e1663141043985f1243581a4df14c33c358e23785e9291150ea4a82583f0a29589487206a1d44a8861720a2208370d2378ce0420ea388951ec1241583f0a61ec2bc17837154238948de3e80f41a8550fc22c398a205e0ec7d07d1142386b15c15c1f86f12a1ac2384f0f619c37d292562e8378370e611c2b8108530921c45f09508e1ac6723417c5e9150ae0fc14c2e89e1bc3d85118449c1485106f234630268690a27b83786d39c2343e8e711c08a2886d0c62a9070c10c21b4570690da1bc848ce4781ad2b20e12a9383710d13c238570ce0961f49587323c85)
x87_h44_4_190))
(br 66
(br 43
(k 8 20 0xed0950de104e9049314308be2160e42085b0b9072968950bd12a308ca18a2382f849134116064650921b4308248de29819446a5611a1bc2398a3883152d1641042482106e1343885b0de06f09e22c2aa3e968951ac0725e84f0763bc4584504f08a46c458b94ac7d11d2562542d86f046a5a2a8731440f42986b05f2fc5b81085907a1443c46503295e46a5a17e1542885b23a4a88d87d0c21647f0da3182488103311a35825855082328510b216c0bc2f8590aa3187d07d0a21fc168631843686f23c08c7686f0fe1da3e48490123c1789588b0c643c378a6338124c508e3a495895020a5a2c87d11e0e30c223c4aa5a4ac5108f1b469)
(br 44
(k 8 18 0x24634c2886507b0ce2e48e82184917d2903d05234c8e8510ca4a869810c5f09e19d290cc2fc69837104314948951a40a48e86511a1c40a4468654a4550788494a43883707b12a2344d11c0821541e84d0da37c2584091a948b609e104338278370829687092a42449c4a88e0474b4398aa0470ce948b64584a8d32460531fc278671941fc4688e123082948b630819c2f92a36c2884702392a1451d11a11a3584085514c234238ca3182a82f8f60ca3481d8b703b1fc1a44f092948fa25248c2d85509511c3e83a9291a48f)
(br 45
(k 8 18 0x3888106f2e40ac3fa4e09e23c2f85139430c478b724e144610f716e1042a8278d24683884109a0fa4789606a49c4704688b48c12439a3a1660d4208de0731144684b0f61bc2889a1720ec3991d1f40be1fc40a164742587305f2347106f09e11c3f88114c2fc1a8138451026786d04f2341c4398210c23e81a83b11a378d60b307644c3d06b0e62692704d13c46c2190247a560390921452709617e1b429a5636c494358b31b61ec4d0e50491022689e06e0fc4790500a12c1a4511841c43086d06d1ac8b2540ec3981b84b1c40842591e4a47c88e8f904b0e64784503709e3492a23463031a161ac3d88104f22c2dc678408fe18c3587d11f07e2f84f01310247a5612947c2048f0c61ac951940aa22c5f0a61042384d0378a69589512b12a358678ca0de1348586523c2e42a85123467)
(br 71
(k 8 18 0x1cc5f0490721045507313417c2a89e0aa14c511020c911a2f82483111a204530e6256278d224e0f4278168cd23a958d622e09e14d291b410c2384501b873124348414ac368391bc0922f8390a6204358510491b413c3584b0e6348208511bc9502f8471443f81445f0de11c5309613c0f42391d15414c288470961fc278d23e81a83d162104104390da1441d4369292563488489a252104348aa0821a49581d0da3786e86f1a64a8ce08209a14c2582988e10c8104b0de2480cc7d23a154378a2256348ca10b49c2d4238550fa1cd1d0de20a46811c7d1c21542686f12a2883592b1a41a41c86f0a23386d82f84b204858691946306f16e23412c908254542dc3584104e082268510fa0d613c258ca92848c879ee12ce50e501607c2887d0de2d4370144053dc1084b25436c2984a8de12c3188e1b6204358d111a1a40d88786913c234550632562546f19c61)
x87_h44_4_195))))
(br 43
x87_h44_4_201
(br 45
x87_h44_4_207
(br 46
x87_h44_4_211
(br 44
x87_h44_4_217
(br 48
x87_h44_4_223
(br 49
x87_h44_4_224
(br 50
(k 8 21 0x8c2f817c298434ac13423a5a0f4810811d44687488d10424845c3b84d2043a88d0923480f86f0ee14c0c41183911c1d45c871064268468921043345f25406a1dc810d22342491e0860fc298490821dc7d05c8588412352b0ea0821249512d2561dc690270764ac3b8a223e03412862a5a388e60249629584688225a08f1fd2b1a42561cc37a5a2888106f0410923f8730961ac9513c2c4248478772461248d1230924a85c88d12a2881cc951a409c1d8950ee388aa0fe1cc3b8510920a21dc9507b0a21342785312b17c2590203d1fc1786284b17c3b8e23689681243b87f062919130df0de2892a0ee0ee1cc951c40ee144951b40f10825a87f0029383105f09e14d0f04a17212c3d0da408248510aa1bc8f02d0621544786587b1029691a3382481c45997a1d4868e10d64a83884925a468238670e22087d0710921b49681c51f21a11c3a86b254510198411fc238670d60431fc2f86b09e9688d2048b)
x87_h44_4_229))))))))))))
(br 71
(br 68
x87_h44_4_233
(br 70
x87_h44_4_237
(br 67
x87_h44_4_243
(br 44
x87_h44_4_250
(br 45
x87_h44_4_253
(br 66
x87_h44_4_256
(br 43
x87_h44_4_259
(br 47
x87_h44_4_261
(br 48
x87_h44_4_263
x87_h44_4_268)))))))))
(br 74
(br 65
(br 67
x87_h44_4_269
(br 45
x87_h44_4_271
(br 46
x87_h44_4_274
(br 70
(k 8 18 0x134248810730de2984087f1ac2881f8470ae1bc690398d20e62b86f069252358aa02ba360fc7506b1342885509214c4f02f0fe15c3782a8810d21442b8e10de448d10d606c198ce04b46c3780d84b0ac0b83f09e082398530731160e622d0d124338ca0920ae4a45503d0aa1242891607f46c4f0810921a46718c19c14c339f60de4a41786706c0881351b0a619c2481205e8688f8690a619c2488e1c619c398690663589482f06713c5101185605c248530d23a81bd1901a05c848530ce1248b0eb0de0ec6312915c610550d2494158210b714c1021a432a1a2483f0a21823181a4611d44943f8d6112338be0ce4a47b)
(br 43
(k 7 14 0x2486f0e62041229288146c45c7d86308e1ac3b8f20792ec11c2a8e62362443189e9482446f0c6958398850aa1241dc510f218c3a9161024a4958408e61a44a41e8de14422c3b8c61d46105508b07a308308c61244a4248851343c8459291d47f0ef0721bc2a8630fe1ac7f92917e4ac6509496e45c0d29483a2522a81f8bd1fc288154349962d44486118c0633c464a3a22c7687f0d44948986f3841546f8ff1ac67)
x87_h44_4_280)))))
(br 69
(br 66
(k 8 14 0x6704117c268650b220a0fc6d03b03331c3592906747c364358ca3782085f10f0da4142f8f60c22246f0b22881682a85f48c08817cb91f22483592d0f6328c61b2224164388793bc5787788918c4b0e30220d48b83308e1ac2983685f11219c630f6164570df1862cc164388511625d83685b092144329c624e2b8389b203148c2a8590da3590e0da19c358550b21c410c268891ec21c1e52d0f61649585f1121b4338c60f248c618871bc112378960f210e3186f15c73)
(br 44
x87_h44_4_282
(br 43
(k 8 21 0x6386f0f612c1e80d43d8de16c052468471cc4104d0e6188208178270961042d87b1e43909207b16c45c6f0e61ac248aa05a1d41b81bd290a62087086b0661bc5514423610c2987b12c2880f0e61242a8da15e12c384238ea0ea3988f8d637c3f83a8b60821343a86b0a23788d839125072378da4482a87907b0aa2d82a87b1bc3983787b1b4359220411d42a8910750aa1ac510551223690e25638c898490f90921ac3992225a448ba0aa1b40f6948870ee14c5111225a468908891745f07f0da0da1c87903f2e42e41a85d1cc2488908d14c610718aa0be368610ea0fe1d48d08d25a48c758f20c22443c8e62246302385519a3c80b85d0f6208648a206f4a4610d924414c21d2711a1ec631941b430821c469621ac7c8c90c2918e30f92440a628a2606a1ac468551240da948f907514c3585d22467)
x87_h44_4_289)))
(br 67
(br 43
(k 8 17 0x174708750b225a1ec398aa21e49c918551b41b49689e05d0ea248390820f6124648750da1ac5116c3843b4bf1f609e2887107510419839a1e1c62a8918b6338298710e62161c4938590a6968858370a6338d203e2561943a8592e4668330fd11c2a89383916c4a42a9c242c7f12712924e1742f8298ca0be318fe19a3386905116c0bc3b89e40837d270630f6858370e11141cc248a610211c3d83b0b614c319fa448358470720723d83587b1543bc6f86718c1cc908e22421742f8650b60b6194448c61cc7f2441f647c1b8c60e42a8470e204749c8892d1fc1242f88a0630be11cfd1c22981ad150861ec318d942c85)
(br 45
(k 8 20 0x670d2194368908690a64643699611d07614c670d211c4246d04f1952d0690ca1b43785f08e938db0c715e36c1d82ca2a224368d60ef0fe9692723609649c4482688e154490490fe224531cc1a48c8449be1fa1125f91921e0b214c358de1a430c378731fd2d1d416a4941985604a12c3986a07211c1445508a2480b8a63b82886d17e1fc298228650da0e419c690a211d271ec12c8c82444d1b60e5271c22e8054671b61040ac298a2468154368e64141cc9104a0aa1b43d0551221041e8fe23a3e44084908a2244b0288690761a8e119c1248d87b1b21fc650ba05a1bc22823a5a2c83285d8431442c84d0d22248d18c18c3d8349d61042886706f1b41042886d1c62ec3f86749c85)
x87_h44_4_296))
(br 61
x87_h44_4_298
(br 59
x87_h44_4_299
(br 57
x87_h44_4_301
x87_h44_4_306))))))
(br 150
(br 69
x87_h44_4_308
(br 68
(k 8 17 0x14c4f07b89e12c2984304e5b8cd07e17217a298be1fe1641e45d05f1342d82a84d1c45702f8430b61c4358f615c15c3d8b218a1444b0228b20ae3fc4b04707a388d23b8298bd0f61dc2587904b494618470590f68483b83b87a0742e8e23780b25b85b0de0e47b0ee09a288389190b63485986d174670270621140f23d9290b6114570ba0763784b05f08e3fc2586f1643b85a86f1ba19c089150ae16c691fc13c3385b0d617c1ec6187f212494338ba20a3e42f8d20e20fe8f83f1d23782e83f0b619c358690de2890617a1dc418790d21341341347749c0ee8fa2e07745c550570b21a41068f9270e23788a05b1062281b06e30c1642d8de0fc338da04f47c1d8c30da4948486f17487)
(br 67
x87_h44_4_310
(br 65
x87_h44_4_315
x87_h44_4_321))))
(br 69
x87_h44_4_322
(br 67
x87_h44_4_325
x87_h44_4_332))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have hfr : Fact 238 (cells c) true 0 0x4000000000000000000000 := by
    rw [show (0x4000000000000000000000 : Nat) = (Nat.shiftLeft 1 86) by decide]
    exact single_fact (decide_eq_true hr)
  have hfb : Fact 238 (cells c) false 0 0x80000000000000003fe0000000000000000000 := by
    rw [show (0x80000000000000003fe0000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) (Nat.shiftLeft 1 83)) (Nat.shiftLeft 1 77)) (Nat.shiftLeft 1 78)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))) (single_fact (decide_eq_false (by rw [he1]; exact h01)))) (single_fact (decide_eq_false (by rw [he2]; exact h01)))) (single_fact (decide_eq_false (by rw [he3]; exact h01)))
  exact x87_h44_4 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H4.result

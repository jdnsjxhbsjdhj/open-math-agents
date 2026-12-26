import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1` (outer symmetry below x = 87).
Uses the lane-parallel `foldM` + `reject3` unit propagation checker on `Nat` bitmasks.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1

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
private theorem x87_h44_1_0 : ClosedState 86 238 (0x4840000000000000000000, 0x800000000000000037a8a62380000000000000) :=
(br 53
(k 8 21 0x23a4a0d22f81d89212c810a21b61045507f0b6244590c30a611c610348131fc650490b224412c810fe36821d1d12230c3484301517c368ba0761441745b0da1949906d0c21c23489113217477099102338348871132042e4770772647d061863204928408fa059484488ee1a21dc992022b84386318e1b430c23902174164348ee2647506311d2161949907e102244690770a23e8750911322b8f218621c8987f0ee16e30c2f8911e41743a8da19c95)
(k 8 18 0x2c96e0fc2b89904108e2446d0c91321322b831859174448f204b1a4209020cb16c16c258631a47d029a5a16c3491f05b09614c951d404492a2642c8d21042e82f9251323c87502e8992e42c88912a368b61760fc2e8990da0be3e87910c1321f440a424444b04c8d21943a8a60a63bc6d84905b08e2249912a1120dc2184f1324084484c97640c618db1b43ec650531120d2328f21024847d18c8701e8165110763c8908751222646518c0a41983d12c07921c2ea224a44c84a8ea2d84a91f1021d44389914c254f91dc04390132c790ca0f4630870b71a418c3c82f0ce4c8278ea2521a421c990871323a8ba12244c338590ea4a8b6063264330c70ee32c21ce51220c6408408910ba21cd105910e4a89605d4943383193216e18c438ea12211c8114c7f))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_1 : ClosedState 86 238 (0x4840000000000000000000, 0x800000000000000037a8a62180000000000000) :=
(br 57
(k 8 24 0x6920444819831a361082b0590d42d811c2d8d22980a4238b214c278630b64c8408531322880acef1a22a82c84b0a222412c448d20f54941589918c9104d08214c918771322e84c8550a22442445d17c0ba408911841a618c9906a05c2042b1f41a24387d0c63e41f44c8ee10e3f82f8d10c61dc5d194186608d1081484488ce08e2fc9085c8590d2264510521323289089916c204238990510b65b85f2446d04b123226244870332642881b4c30ee2e83f8911a46b0659023443f86d06521c348ea09a21c3e84393222434c358da0870b6908ee244570cb0ce37c17c5d0330b64c83e9190ae358f210e30c2e8570d210e2981d8ea19c95)
x87_h44_1_0)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_2 : ClosedState 86 238 (0x4840000000000000000000, 0x800000000000000037a8a62100000000000000) :=
(br 55
(k 7 17 0x84288910c220433447c3e8694846883b8692440bc5b07f1221f46b46c21c2044385e43c17c3b87d10d070810fc36c3584b14c2bc12c8f82f0f22d84d12105516c298d209e184348d61dc9912d0be246224870ee1d43c8438770be4c8ba059112618e31b61f43a83a8f208e408719323388d83c9ea13410e264bb0963ec690870f22245d86116c488e60da1ac9482c86b30c7183f0a619c95)
x87_h44_1_1)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_3 : ClosedState 86 238 (0x4840000000000000000000, 0x800000000000000037a8a62000000000000000) :=
(br 56
(k 7 14 0xb6164264630d2112404908ae2543b8318691121e44a8e625a32c15c731f44a43282e9961cc7f02f8512644a8d61121e43b87f0fa0c64c83c87f1ac6f06f0a61dc3f86b1d411c2884c8d61fc2245f8e60ce10c3f8491bc81)
x87_h44_1_2)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_4 : ClosedState 86 238 (0x4840000000000000000000, 0x800000000000000037a0a62000000000000000) :=
(br 75
(k 6 12 0x10b1fe174678678711bc3981c4990de18c6d0991dc0de6485d1fc03340438857264869191f40ae1a4992223c87389521619e3b8730fe1e475)
x87_h44_1_3)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_5 : ClosedState 86 238 (0x4840000000000000000000, 0x800000000000000037a0a60000000000000000) :=
(br 61
(k 8 17 0x7119a44c31847c690691743a8348f210487022869334878328730f2318388650e63a92e0690e231c9704b8ea17c650733240e64b8fb0d211c2d8f21c2334438c64c8104871320ea4b8551b40372bcc71ca18c368388990fc1ac438be3e81ac9723e2643e84c8971b46f05b24e44c1146f0631e48901b4870fa348610e20da1d4388650d61bc3093219a174379123b83781d8821b64b87f06f12e3686725406216c890c212a3987906d1f41e4970750be4c8ae0661bc076348991ac2085d0672541bc4c8471e481)
x87_h44_1_4)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_6 : ClosedState 86 238 (0x4840000000000000000000, 0x80000000000000003780a60000000000000000) :=
(br 77
(k 7 14 0x349190f244c6183c8770e64a8970fe1221fc1fc710e61e46f0289221a4739050c61bc8103902e9c2339050a61b40c46c8791ac408f60db0da1dc690a21bc1dc318730da3d8648510de408fa03b0a24a8208570aa184368310563d84b8ee1fc3e83787d204750810822e446c3d84309e348510750ee1b43fa460fa0ec4a86d0a248c650b20a236c3e83b1e487)
x87_h44_1_5)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_7 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037ca9a24c0000000000000) :=
(br 64
(k 6 13 0x630be0521441e8911ba3983ac910e61244f05f0ee4744d8f20950f23581e8911cc2583b8ae0924d84a8c618e2443b8ba3082544d08a0f448884891174254471fc0c42489108a17610c298ca0f44a8218fa33871)
(k 8 16 0x910aa1f42542d9150c63c82f86785f1f46e85110d1e40a615c198630b611c7919e4a8ce0620f42d814425871194229220d215c7904b0ae18c3c9031541861a44d8f20f21221989b1942883c8b62e88b8651221142c8c20c64a8e60469761a8451f211a1e42683d0663181e83308e1d83e8308b21c42685f16c0f21a85d89117c34c2d8762982985b10c374228c90c6398648791ba4d86383b1aa41c398ff2547f0dd1fe0920ec2885f0aa3ac468f21c4244570471221e4328611cc4843f8710e60f22d92a19a2f47d1ac23a3184303b14c398278671441f45b89107d1221d8350631cc5b0c30a618c1445b0723c810c318732441cc3d09119c3c8ca09116c708c209a334234b90a21941fc5b1c219a1cc488fa1a49b04907911a1d8328910f2398468911446b03599a3848e85b84b0c62d81785b1c23092a0f20f426c910c20f22445b15c77))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_8 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037ca9a2480000000000000) :=
(br 54
(k 6 13 0x23a4087d03f1fc3882f86308119c3d0278911ac3383187115c398a21361cc290910761cc2446b1363283e87f07a3b84742b8d61dc3383b8ca05d0c6879363c8238358630ce3c87725408a0fc348571f44a8630351e45b)
x87_h44_1_7)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_9 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037ca9a2400000000000000) :=
(br 55
(k 7 18 0x352443384f0c20ce324178fa04e4b4648dd1fc1fc2786126c1f29082f1221a4108e60be3e42683306314c6789b0631363984f1e418c1d84f0b21343085d06709a3744d85f2344887316c1e41e45b0c22447108d0f20c21e4488763746b07d0e22342a8610f20f22445b15c4841fc6109a16c6d07d23e0c6328178c209e1e46d204454278c70e61b42d92a09b2442783589b12a2d8488c21b477)
x87_h44_1_8)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_10 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037ca9a2000000000000000) :=
(br 58
(k 7 14 0x4f09a0ec0ce3184b0c2102368de0da1543084a85f031102268c60ec7f0a62361c42f8670dd0c21543685f1bc1bc9516c2342352d0fa04d0d41385f0da3f8d2066324378af0ca06e14c7900e08c19c3f8d216c730908f219c2d8688550fa3982d8da3583688111a1543086586d09a3c8718b60f2184338550da17c690ff0be0961e46d1d63f82a8fa4d81fccd0c21b477)
x87_h44_1_9)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_11 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037ca922000000000000000) :=
(br 67
(k 7 16 0xd42481aa5a46c7f0cf0be10c3583288d0d46e82184f1441890905f15c9103888108a244470bb12213c510c90a44146492d1944848489b122378da05a15c7587f15412435421922122324468621aa26c2f87a38c0de2c85f0d21743e8fe09b1346c8b11223685516c0da758f91021fc5d85524a45c6285d8910631b41a8ca374790eb0a61941945b082344288811220ae2452b04a9f28188487945c0f27d92321e0f22d8911dc73)
x87_h44_1_10)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_12 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037ca920000000000000000) :=
(br 61
(k 8 14 0xf42a86f1fc19a1f43d0c91542886f0623982391d0de0a2188651b42543586d10d4740ec194950e62a8438db0ea16818c2a81a348358531761363684a8e6378f207a0be2a8730620aa3c81a8650aa368328ea0020c4398551f43648d0790de1549516c2341890b19222a1952112106218c7307509a11c328f20ca1cc2f04d0de2d81dd0f1ba1a4258732543948119c0ea2a8368b606d454398ce0e63ec378f22b826c878a20f44686686622a0dc3f8821ee1d4468aa05f0fc3886d0ee1346f03516c1e41785b1a461)
x87_h44_1_11)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_13 : ClosedState 86 238 (0x4810000000000000000000, 0x800000000000000037c8920000000000000000) :=
(br 73
(k 7 15 0x10f1a6144328490de1d47302908e43c828dd10f0a213c3983307a2e8158490e613c6507110e3792209110e1dc6512a1ec3885d3640e22043d87a474328510af122378da0dd0ea398910731221746f04b0ba368b60470a23983b8ca1bc3a81ccc909a3d85f86f0ae3883d87512a2d8c20a221e648651a64243683a8b61221ec2d86d1bc67)
x87_h44_1_12)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_14 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d74d0055000000000000) :=
(br 62
(k 7 15 0x5b07e12c3787a1542285d2244243905a8aa0de1ec3d1040ba1bd1505d0e61b8198571122d82f85d0de4b8258730de1e8a20ce0ec4184f08917416c1183f15c3789209e067174458574ac17c2da4a23e378f207b0c6578bd0f20de18c5b0790fc59)
(k 8 16 0x41c3f8d518c11418c5517c2e83d87316c2b85d81d8e60761142e8b6378074288de1fc6702986b12e2483d8721443346087f04d19c0841483122d2b03b25a14415e1cc288923391204906211d2b07212e0a4199121a60cc41873144551d41b620c550411b62f8268ce2163580cc1082d0722c45503116c298f610622e4b44189207613c670f62e84184111213c0860ec4917444c3a91f0862f82484f1ac298938b61f806c4b8ba24a1547503709c16c2986b0be1f81e85d0b614c4b8f62881343b03a1040ec671bc0c4288bb12e17c1444f04492e14c5d0bd1341e86d8bd154571e41cc7d8e112e19c2d81f84d0b63785510f066144134970de0de25c551d436c4b8758531ec16c510de1742b8671e459))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_15 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d74d0054000000000000) :=
(br 48
(k 6 10 0xba3ec22c1ec5b09639c7d05d2241163e8a207d0b61748b1a22b8448de0233d448ce70458fa0971245d0fc75)
x87_h44_1_14)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_16 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d74d0050000000000000) :=
(br 50
(k 5 9 0x2a85909218409749c3388b304848611d40ba9387d0610b625c2a85f15c79)
x87_h44_1_15)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_17 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d74d0040000000000000) :=
(br 52
(k 6 12 0xae0ea0b42786118e0f6268350571543643a8570ce958f20f216c4b82305b09618c6707a1847d0450670f419c2b8aa18489)
x87_h44_1_16)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_18 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d74d0000000000000000) :=
(br 54
(k 6 9 0x1231131ec348349230c22b8888731bc1f40d4690de3c82884109e0f61ac3088b49c750318470de0c634a3636c15c2e8631163083786316c89)
x87_h44_1_17)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_19 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d74c0000000000000000) :=
(br 64
(k 7 16 0xac1e8310860750ba194208620ac1e8691fc22c2bc2e8620f44f08586322c3f8691240f43e8bd06247c8186919c40c1944189a1f445c148d23081183187b1041b85f03188313c209051f40f6418471a411c651b434c7d84d0fb1068484185a02a47c328d21a222c3d8823c85a86d04d07a1b47906d1846f)
x87_h44_1_18)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_20 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d7480000000000000000) :=
(br 66
(k 8 19 0x19816c8910611c1a87a12c3385a8790d613c25886883154348670291062683307f08e13c368690964b8828f512e2f822c5306e1fc2785f07619c22c4b1840cc4b8b23a89581188488e054198971061062a8ea1a41643688b17c4946515c1e42a85f0ca1cc0cc278791a44842185b1062b8738d30e61b4751441f433821a224041248302d8430e61da4a05a10c308d14640a2308470861cc4510f0c20741384d1d43844ba3e0430b68d8db1b46f02188b42415ce104b0d6348698e11bc81)
x87_h44_1_19)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_21 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d7080000000000000000) :=
(br 70
(k 8 16 0x831ca424248fe0c61d41e85d8de1f43d92e0be6c89582f87b0c6448b10b10f64b8318651062883e86f12e2c8aa0f612e1fc630631541ec5f055194378b61ca1943e82386f204318c705b0fa20c7f0630f64b84087b0de448c212e0ae1bd211a217a2583f87d16c67025883066908552220aa1845b1a41fc328591021842b88c87f0aa1582d897106338d60a610c3d8db06916c1a46b1e408631c4b8d61a212c408c21441e46908315c25c3586108e2c83486116c3dc5f0c309633820cd116230c650db18e114728811bc85)
x87_h44_1_20)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_22 : ClosedState 86 238 (0x4800800000000000000000, 0x800000000000000037d7000000000000000000) :=
(br 67
(k 7 17 0x1a40ec288188ea1747311a04115c2c85f0511bc3484085a0922e83d05d11a1a8f20c61bc3481447b09218c398692241342c8f20891245d16c11a948451b613c318398b21b615c2f8752242e8468d20a218c4186916c5500ed1b1b616c319121e4224410a2082408da0f21a4248550b61b4468ca1212220ec3d8da07a2c4768b61b60e43a8921da3c8318b10b22a8fa02491a6185a8510f23984b0c30e61b4328d61d63ec1c84d0a2194590db16c85)
x87_h44_1_21)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_23 : ClosedState 86 238 (0x4801080000000000000000, 0x800000000000000037d0900000000000000000) :=
(br 65
(k 6 16 0x490f23188d83707a13c1985319446c551070a61945704d174434710351a43446b06924a1266682321e11c358da07a1542786d10237873)
(k 8 20 0x6b0aa1c43282d84f0e2918490fb1ba154328b244c194c30ff1aa0ec24c770934a42049387717c690dd2542543b8458ca1fc3486a05906e13c248ca15422c328530c62f85b12912a3484982a86546c249071ac5101c8551dc22c2c8d618c24c490a60ee4288986517c214690490c61ac7115c1343887f0d61a4458ba0e22fc174498ca30c0ba6083548c1743299e0ba6e8938f710a43c278a205d10a348d706a13c5705d10a1345b0410ae16c951cc11c6a86e9021162e83b85b1a4828318690693742585917e288458459ba148398dd25424c458388932fc8c9050b2328da0a20a249835020a36144498350863985c8490ca2f84a8811aa3dc5c8da37814c19a461a4898571ba09e318c32342043983b21e3ac2e41a8331448b83d03b0b61a4288731022687105b11618c2a8da03b204168350e61a4650510da2e83485515c79))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_24 : ClosedState 86 238 (0x4801080000000000000000, 0x800000000000000037d0800000000000000000) :=
(br 68
(k 6 15 0x710a60d27d8ff0ee1bc951ca0ee2681a4951541141685518c0e4318550e2368278c107a0ac168491742e48889517c25457)
x87_h44_1_23)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_25 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b893c0000000000000) :=
(br 65
(k 7 15 0x4919c2584682a83911a3e84518c16c4d06708d18c3e8a20ce0aa2347715c12612c138760ee19c5106a0ee2b8c2126144234630ae06e18c3e8ce0ee2344d20436484819c8d1261343189210a0fc298670244ac2088509e03824d070a44943319437c11a758c110a1944098a3483443392616c268d905b126134650931a45d02d89242c6b)
(k 8 18 0x811b63349312e31824c778631363e8b60fd10a144811231ba14c6512e26c5f0468fa0921544b88d0a62884d10206625c09e25c9304918c4d91a08a0d41ca22126408be0c318c5b0c50760d418c511263288082b07616c4d89318413c2a83712b10224c35035126268b23b82342689308a09e6281f8351647710a081304468d70b225c5f0b634826c498510b22680b06e0550b2144269263b87d09711a26c1449308d1f4630468c60dc5d0948ee3481dc279260ec218530c6408ce0d21442e80d4810810ec2045109315e134690ba0352047d1244682485908d05d0ec608512043e8be3583e89312e1262142688d19c04d0ba1f44683717c2790216c6b12908111a154631860b2214531361ea2346b12613430c358b60c6154808590d224c611dc57))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_26 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b89380000000000000) :=
(br 54
(k 6 16 0x6b0be1dc0c21dc3d0a21343285b24c20417c6b081206498c616e18c4089315c24c3b8d204b1a41343586915c0bc2d9261062046319c0ae194930d24b82f8359062e88484f19e4343e82f8d64d8348428ae17459)
x87_h44_1_25)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_27 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b89300000000000000) :=
(br 55
(k 7 16 0x1021ac3b88d85f0ce8586385111b44c688308be1b52102e85510613cc1121106114118a209c468204510762184084911a2f86d18c164298fb1e632c11a698d62ec3e92e0971aa234630610ce8592608d18c7a824a421f40f48126c464248930ae2345b)
x87_h44_1_26)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_28 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b89100000000000000) :=
(br 57
(k 7 15 0x1341984b204484688de0270960cc4188a0bc378ba06208c4087709a2b8178288960cc114591a43442692606b0da13c8a88124c9192104d1644847a8450cc9b0229261bc3492e24213c1b46908a18617c6f12e1f63fc650490b21a41086726c630570d230c678618690b21f4630591ca1b46f06d24c5b)
x87_h44_1_27)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_29 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b81100000000000000) :=
(br 63
(k 7 13 0xd4cd21e0e61f43286687d0d6958c603543c4b8c72343143983f1f61ac3742d85912e318338e92344911b11a4a42183e84b1cd250970860d46f0530ce18c218298430c69282386b0de26c39892408258e911a1022346317c0ca6391b0650c63981a88d16441c8e90206a234408ce1f45d)
x87_h44_1_28)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_30 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b80100000000000000) :=
(br 60
(k 8 19 0x1d86917c3287d03198a43418c7d0691947701d8921f44685f1ac2042983f0d24187d90d0d61f49b08111a0ac2985f0831a4358a208d32c96869051134328ce07d20c1d82686919c2989b1742349704096239c2049b0d2174618da0b9076124328c62343383f0d213619c5d16c06a468928268be4081d86605e26c2d85a1b40bc2d82d14426c4b8ba2c82046308614c2d83e88d1ac338971062b88c81da22204469250691023689708d24a2e8671bc1343287d19e19c7982496e0fa6185b8cf16c73)
x87_h44_1_29)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_31 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4b80000000000000000) :=
(br 56
(k 6 13 0x492346084986904902a1a51546c0d626c4191a1bc3486312616411a868691261647715c15c2e83b85d30c2fc2f86324c730d51251746d)
x87_h44_1_30)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_32 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4980000000000000000) :=
(br 69
(k 8 16 0x1cc5ba563840c66e8388670c68a85f04b0c63291a0b207d2c52b1e60c217c328670d60fa318832346d8a201b106318591070ce20c1da162261242c8964080e43291a494248810b21b62dc791741f40f4248d60c62681f46b0c62a8408b20550fa2f8591aa3b85c8c21023387102f0e23983985f05e1c42d8da0e61f4408530b21b41c8ba06b0ba868b91aa329260fa124798468d60c62c8358ba1ba1945f04984f20461113126174288610ca368368ce0aa454278c11e44ac14c8d0d61647487904d24c7702f09e2047308d20c57)
x87_h44_1_31)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_33 : ClosedState 86 238 (0x4801000000000000000000, 0x800000000000000037d4880000000000000000) :=
(br 68
(k 7 12 0x16c0b61847d1ae07e3685924c1f6928930b722c5712721e2560fc339072323e8930da3182f8711071fc18c6706320c4b8318510e235c3388324c5d04f0da1dc318338970ee18c59126348484258731f413cd707d11c498498e918c0ba318931646f)
x87_h44_1_32)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_34 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d9849280000000000000) :=
(br 54
(k 7 18 0x14c2d8750238ae17e3184b063126414238590762d82d8472c48708790e11c3e42b8b2458438bf0820b62a8471c411c4983d0d70ea2d85517c3a43a9361ce26c8b8350b63b811c5b0570a218c239161dc6506311626c0a42d8ea1dc6702d8ee21c308711163584981aa1e08e3482383b1543286b85916c7b)
(k 8 18 0x9b10f17e18c438cd06616423814d131263a91610e26c22c4d869126388aa21221c810318532043a8710930ea1c49b02388d1c48b18421c3842c8d71f618c7104910e17c318931361847516c4842d83112609343c4589b1f638822ccd1820a22344f1be46c750891361d4458be08d1c411c288931d4610238591a42f902033062968fb1361546519c0d3092164811843a8670248ea2d85501a89223423459072458116238fb1542d90e3582a80b4408c614c198ce23a49c28828936194610e116c31c818d30d5112299160874341a8348ce1163085524c4643085b0723a46b1dc1ea0dc6682c8891548b02385943c4d84d8d233844c449162ec3383a9261aa1945916c7b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_35 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d9841280000000000000) :=
(br 63
(k 7 14 0x4685d1021948e84488d41c4742d8408961ed1502a8490cc1e82904911c2d86a20e12c1842f87b164410448be1ac2d865063112308438631022583185f0d61ec328b21d88a8dd1020ec374408be1ec9b03f1d218c7d8ce0350962242e90e3a443c2e8f618c6d0cd0e219c8e8610761b475)
x87_h44_1_34)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_36 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d9841200000000000000) :=
(br 55
(k 6 9 0x11504309e0f47f12700207a3f8b61261442d8571541368790323616c18c498aa3388d8870390a23184b05916c1dc3a9361ec6d09b0a20a24986d0d616c61)
x87_h44_1_35)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_37 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d9840200000000000000) :=
(br 60
(k 7 16 0x318aa17c4544491d0da1941d8fe03b0da1645506d4641641a8b63d81a8d20631ec3f8e20c633c3d83d8b221a3a83a8ca4d87c83a8414748485b0630f64d86586108e348ce23217c4d8948470f63485b1ac16c3584690d0ae46c608c62dc4742f86d1a47711f0b63ec4d82b8b21ec358de0460ce18c3d91d1a4474378be0f62086986f26c81)
x87_h44_1_36)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_38 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d9800200000000000000) :=
(br 66
(k 7 15 0x7110e1264580cc2390e11615c931943c84988716c22c5f8e70f21021a49b09b12612c238ca2f824c651210962f82f8691641e4448b63d82b89318634c24c650b6358958411f626c1ac3d8b63383d8570650b64383387b12616c238498c22886b1b414c2d86b0ae1ec4982f8ca37814c45a3a3344387b0b610212c6f1dc124438838de17c368890871ec7f)
x87_h44_1_37)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_39 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d9800000000000000000) :=
(br 57
(k 8 18 0x1782d09620424c4396a03d24c8381e8da0fe1b51d3241c44085710e1a40a4318710da4997e11223a154870c608e3484490d05a35c69926198124870fe17c11c8b04724c24c331943ec1b4630631142243088524c0d44286d0a64381b08708a14c3182f0ce1d8448850fe2583688126c6f0891d63ec082368cd1bc8991d17e0cc3288e8330de308ea0e22041e9270524740cc651dc102324630411124742b8ea1a43ec4d8751bc7900a4bf16a1943ca3a19c0aa8e8671bc498378550d2368f605947c3a87b0da0ea092164e31aa224224570f60822c4448da4380d4870921a44491f0c61c435875089184930930ec0624386b1dc3c83187526c5b05f0330921942d8ea22c1c42c86921c5d)
x87_h44_1_38)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_40 : ClosedState 86 238 (0x4804000000000000000000, 0x800000000000000037d1800000000000000000) :=
(br 75
(k 8 18 0x3f87708a11222c3f8650e65e83c8710791ac8d08d0e22143c8ae1d22343886b0ce1b4398468fe2e8234770ca1c4368850f22888f85b11a18c388fb0d605a31c3186511a3b86d0e6232234791a426c638e30b61ac3186785a1121d8718e90c62b81b86b1cc38c188610e6328608610da2e8590eb1b626c1688d0ca2f8898731fc750511b210433c5e8f20a2388328b20f21d4318550ca348c90371cc7b07911a0e63ed0f0fe1921eccd0d60fe3a86d0b61fe15c328b20e61b42d86b17c6f)
x87_h44_1_39)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_41 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037ddee9100000000000000) :=
(br 57
(k 8 17 0xda25a2d43d8cd3240150fa204ef18e1b4c944c41c249110bc3743782f0f65d81e87b0a60a41bc14a360bc0a2218929081d4b51b23943e83a82908e368238350fa278330331244502908e06a1142692723e1d47b22241c5b06d0491ea5d84085e0a61243188a1261bc8f86d16c5f07b07b2fc1ed1d1d220414c3d8550c60481785b05c47c3e8550921985e84b0b6384411840f632c2f0690ea1343d8550310d231a420c6498ce03505a134510660bc0bc2907a05e2b8958b61141023e85512c0bc1a8451a444c669261b477)
(k 8 16 0x24c0de13c430c1102498498ae0721dc4989614c47c2c44081524c630b111c6d04307a14c31811c2c84549c969262a8938631ec02b81a6583ea360d47b20e1110f63e8591bc01a658350de1f81b51b20e49c5a92612411c5306f12630c2884b1745b0630a60cc2d80c660a3614c930638aa0a23185b1ec4246484d0c60ec35c3189624c2d87b1bc1ec44c330c60c63784707b16c591841c23183b09605e2982a8350ba1d40f43a8de1b49304092906e18cc905e3d80d26188623a0cc378c607d0ee5f86f0922585302b0aa3da420314841ec3b8c22689383d0ba1b4498750de1a41d41d8490661741b8fa0d20d4378050821f40d43e8591261b87e0de2585716c0521443685544c0bc4d04709a1545b17c67))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_42 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037ddce9100000000000000) :=
(br 69
(k 7 16 0xaf09616c7d0630967384d05d07d17e3086d0af1cc1b44085d0f41b43a8b61387585124e1741d44095e23811c4985b0ba1843695e204570ce0fa24c3a82687d2042b85e24e0ce2582c85b0ba1843e95e47c3187e08a1343a8148ae0c62a83d08e0e6298590ba16c2046107d23e0fc6d89309a3389e05d0f6818b506614c0f62a8b63043ec2e87a3b88483241b83f1f455022a4e0aa1b51d0f60fa1b44718c5f)
x87_h44_1_41)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_43 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037ddce9000000000000000) :=
(br 56
(k 7 17 0xbe184278770ce24c3486f0db1ae4352702f0ce10218c4f0b622c1884907b1263089a1140e641c7709e1146b90d1262a82d8378c22e824cbf0b6368608868aa0ac2786f0930ce0cc3789216c7504d08a1242d85d0aa18424c6b8631b45701883d22c2a8938551242d8730c205612c2a85b1b447)
x87_h44_1_42)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_44 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037ddcc9000000000000000) :=
(br 65
(k 7 18 0x668750ba3680e43182b1b51f0553ec3ec36831a3e0aa18c350a23081a42ba3e1d45b02d066114258fb0aa14412c570d217a154348531d42d8e60318b64b51f1f63d8930610b605e15c278aa0aa368734340d214c228711cc2e86105d1262a85b05b1b43d88e0e90b6938350aa41c268268c30c61445d02f0e218c2d8e51b447c2b8550d21c47319c21e2bd2705744c2fc4b0e61548b)
x87_h44_1_43)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_45 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037ddc89000000000000000) :=
(br 66
(k 8 18 0xe60aa0a24183b0770aa1243686714c0bc228e63a83988b0730861b83d09a0a2298ae04914c1d8168e605147c6b8862022387d1bc1d411c168490fa3785712c0a2418570830e22584303b0da298388571cc2783984306e13c3e88a3489090b0de0bc268f60ea0de3882b8670d28584d0fa4980ee61a320da1dc730960a22184716c09c2784b0a616c1443e8450d24982586715c3b82685b0e23782a8f63088f85106d0ee22c7c8e2116848398670f61d43b8aa3a43a48485b11c5f05b09238c11c3b0ae13459)
x87_h44_1_44)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_46 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037ddc81000000000000000) :=
(br 63
(k 7 15 0x198fb04f0b68f81e8671ae3ec7090206122c268ff0b63d86b8ba04f2f4168278730814a51f1bc1b41d8198ce20c630948834b41e86a1f623e2d8830fc47c7d8e111c06619c6302f0b63783f0691144585d1f42d42387d0ba0fc318268b605a0441387b0760fc248811bc59)
x87_h44_1_45)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_47 : ClosedState 86 238 (0x4800100000000000000000, 0x800000000000000037d5c81000000000000000) :=
(br 75
(k 7 14 0x1843687703f19c2a8268e2144930c90fa24c6910f06a1548f86d18c1a44987d09318c678bd15c2c41b43e84d0060bc2d9260a41e8498a205e1c45f1744a4398d309a4240ec368fe0b60d4228c60e624c2685b08a0ec31857164388de22a33c49822d0d18e1681a86f0fa0a42884b1241d8748cf05120c3786315c014288671cc75)
x87_h44_1_46)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_48 : ClosedState 86 238 (0x4802000000000000000000, 0x800000000000000037d5950000000000000000) :=
(br 54
(k 5 10 0x2fc4186512e1620ca1cc5109221225c2d8b207347c248e21ca0922888b184348fa18232475)
(k 8 19 0x2891617e1241e8e619c1741e85525c0ba1443892e0ba18c3884b8a24583886f13620c4909486322c9389587b25c288aa0e218c378b6212344168510aa3391a05715411a7e92321e0b21445722c2e42c8713ac0e22a8410b22d41e831212304970c112448c148490b22d80dc2d8b2104248208a21c40c4249231dc730318711cc2d9363e8668b524e1d24b8670e63488a8dd06f19c2b8690d61b613c15c5906924615c630ee0f64b8fa0fa2341c86b1c439837c7d11a11a248388b6458c20468730fa969152bc0f61c48d0fa4b8398c212e5a86707d0ce21c8b1132461a44ba4e3280ca1c51519a0c42791605a3fc1d8aa11a2d81441c8410771a48da4e338328388fa2344583e88b11a248468b63086b8690aa1843e8e60a20e4468490b208d144610d21c4970278732d4878610b625c0c4278730c216c7d17412e8d8870ca3fc474328fa234830610612bc2d87326c75))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_49 : ClosedState 86 238 (0x4802000000000000000000, 0x800000000000000037d5940000000000000000) :=
(br 64
(k 7 12 0x454b510510e1f43d0860dc2487e8370b509211c3aa4e0661e8e61fa1742d43a8bf1cc3f4188490ea4589e02d20c399230770c62346919c0fa1742287546c2bd270921fe18c2891f0ea3987e8ce0922348b1841be2d43384120c8e85aa12106184690e62561948f87324e20cd311722c6d)
x87_h44_1_48)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_50 : ClosedState 86 238 (0x4802000000000000000000, 0x800000000000000037d5900000000000000000) :=
(br 66
(k 8 20 0x268468e204510e1d83508d15c6b0df09a16411a458d11c43d92e11a37c2a85934c0f4408590960bc1ac2489a1c40bc3892e3283d83582148c2c91b0a20ae388b60811d21d91b0450d446c1d87116c2b8511840dc1444d04d08a0dc5706b0721445b19c1be21d090b636c144438920e2218611a41a61a87106988e8d8510870ec14c388871240e42c8610e21441d8b60764b8ea0521941e85112e07a1444b8d216c6d02c86d1be0dcbf1a60f61644d087144388651232361442c87116c7308703b06a0e4108870e25c88a871124288248ca0923682687115c398de0450e25f8d30de25c3d83488b0160ec358348511845b0ca3e83d83b0a215c3986d2362362345b0ca4d8344711be134178688b60a22285e8491d437c1784d13c36c7284f3e41243a8691b483)
x87_h44_1_49)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_51 : ClosedState 86 238 (0x4808000000000000000000, 0x800000000000000037d7900000000000000000) :=
(br 70
(k 7 20 0xb216a0f42a8511ec3247d07b1fc22c248ca0fa3082189b0b614c690279163581943b8590b61a83b0d21448508aa2218c308f2192344288610d21e47501ea1e1d4248248752146f0630a23881a8dd1c60c21643c87d0ec00c378ca0f626cff19c10a1f4351ba47c3a8510470fa328be2460ca2c82c8921e4308690e22e83883e9c60c20c43a85544c04c390460ea1bc388921fe2c82586b0ce3484303b0d22989187518c214888491e457)
(k 8 15 0xe64587708b0b23d82c8d21bc6787986b0b217c4586926c3f8268650ae1cc2c8268c90d21947b04123e1ec1b4610d24183586d1dc3f81d8570e61291241d8651dc17458871136418648f60ee2c81a8650ae1ec738db1a41b47f4ac7507b0ce0b146c6586f1c40f620c2686747c8b8588770c63684583f1942c4268ae0f61a44d8650aa17c5d0711bd231e41d49182a84713619226c8b8c20e42086d8b23d8710f21921ec3a8e71b63481651f2460e22e42c8f62b81944d8a20e4208648b20f6348710f2378fa03b31c7182d06d1243647191906140c2c88889b0723c8f60be12c4a41d8ea1ec51071a2a1241ec5107b1944ac798da3482f52b21a33c1e48f92b1d40463c84306b14c2c8f62b85e87b19a2c46d8751bc85))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_52 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df9e8430000000000000) :=
(br 51
(k 7 15 0xfc3b91518a4086107d1c42884086f34418cb10311020f4484318aa144308f60fa1c43b8b126c1c62e428a4234403c1b85f1ec1d83e9363c8388390a226c1c4b10f2072124288ba2d8204350a222638c2f8288b63d84b07b1c62b83d87118c8b)
(k 8 17 0x8102306e2983e8e721e204198860ec2422183d1bc17c0784305a1041b8f60860865c9090ee1bc18c7d26c0d71ec3b85f0770e25d96a37c4243e8770f40f47e8371e41e50308787918c2b8770ba1951501f8be1dc2b8630ca1c43e83e88e249160f20ca4583b8c726c1dc218760650ee458ae0791024583c9363183e8810b2174328408ee18c5108191626c3e8be27812c248de0ec1dc378458920ec630790351dc458ba194116194258ee11c510630ba1dc378ae08618c3441c8654341bc590fa2f8939150621041e4511ec0f2318470ca15c2f85d02b851124770791bc9b1544543287112720622c8a8f60631f48487f86508e2a85707b1022f93622a15c3c8de3081ec1f47908216822c510921844b07d0a20ec590571c41e4470908aa116248611940ec3e8350a21c45f03d8711f4808570763786f8531fa17422c6520a0ca3886f26c5b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_53 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df9e8420000000000000) :=
(br 52
(k 6 11 0x3d26c1d84b0c64844742186f06f0be4d8f20592e41e46f07926c5503793614c3e8c20f20e2378b607d136218d109b0d42f83c8b614467)
x87_h44_1_52)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_54 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df9e8400000000000000) :=
(br 53
(k 6 13 0x1d9d61948a85a8be0f48391606f26c8c8638d222a3e83b1e42463c81e4df06e2ec8a9160de4544f15c0f22883b1841441d8570ca2d89391511608b44c4d85315c67)
x87_h44_1_53)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_55 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df9e8000000000000000) :=
(br 58
(k 7 11 0x37c0c45b05f07b1ac6f81d83119c4540982b26c7903ca2a49c5d8798a22420c4571540a2164550271e48b0138aa22c0ee3482711614c9b0791bc1c4671240d6288270be2781c8510a60a64581f87b19c348578690b64d81f85b1bc61)
x87_h44_1_54)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_56 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df9a8000000000000000) :=
(br 66
(k 7 16 0x1c42c82c8511dc0762c8511ec1161a82584f4546b0710d61ec3b93606b0f69190f1361545703b0a215c4d8b6076096458750bf1ec3581b84915c4d8be08b4542049b0b615c6107103889a1643c85705e5c90908e072184288aa0dc144388b63380d61a98e38c13d290be34809c2da5210c0d47b0be0b62483d8ae3781447705122c7183b0ae1162d85f1210aa0dc6703b0ae3582385b26c65)
x87_h44_1_55)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_57 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df928000000000000000) :=
(br 67
(k 7 13 0x5a8df20604338c38c188a206e2b90a0f91161683b0ae0f6918f20850d27183c8ae3543d87a1621c41f48b0510ae26c851241f41d8578851361a85712310a26c318a2278818dd154434218dd0be2143d83d88514410a918492261a43c8ae2d82483d0860dc1c48b09e1544343d86916c5d)
x87_h44_1_56)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_58 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df920000000000000000) :=
(br 63
(k 8 19 0x169ba03b8691543507a1161d4273ac0560cc2986a09c258239162484545509219c650eb092408318270960924086b1168386586708118c164339167c8338650d60f21ac2c8c61a41a47d081114438860b910e0dc3185308710c21c471e42083d06207a454208aa3d80ec2783d9f23c81d87a07613c550f311c248be06b0d4218408f63e41245f2140d23283b2460ac18c410c31f45b0790b241c348490ca06a40819c3548c2f82a8870823d8ba0ce06b0ca3785b1ec1eceb20e17c61)
x87_h44_1_57)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_59 : ClosedState 86 238 (0x4800400000000000000000, 0x800000000000000037df900000000000000000) :=
(br 65
(k 7 14 0xfa72813a12364358b522c116248390d21445511f18a1621e81e8fa0a22a84d89221a1448b08b0a2358ce0d21ac45858a4a1441447107114c1a45d0f60921541e8458511ac6716c22c7183b06715c288c20aa14430919038a4634c6b0430a23490a1131a41f4490c210c7f)
x87_h44_1_58)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_60 : ClosedState 86 238 (0x4800040000000000000000, 0x800000000000000037ffd20000000000000000) :=
(br 69
(k 8 17 0x1b63cc3a8408870711e6398a620e12c438aa0a21f44084d0a60a21ec770730f61dc0d4288a6124752122b81d4398f62045907d24634c3887503b0ea1445716c09c3d8248790b210e2690211434c2d89614412c4081516a1445717c0921643c9021d48a83a88a06a2b80f42d90e10e2b8be3583d4470471441483d1ce02a0a5090510b21c45b1b408c4085f0f612c288571841ec1e8810be12c288288b60a22b8ce0b71ce1cc7090e0f23d8218660e42884089615c65)
(k 8 18 0x662d41823ac408d61cc1342c87110c39c4b0b914c0c4918390da1647b11c0a68487b0542d42a85209e0821ed03052066188390920760cc709c60821ec298730621c42488e1642fc1d85909e17c3f8d23283985905640c1a47106610c2583d86914c510e30e61641dcbf0920ac2082084915c1a4208591b4288b60b92461d89186a144043304bb2063685b0920a612c6502697246c328e637813c1b91114c1546782706a144730eb0ac908348731a21643a8349b63d81cc530460ac198e20e6378759270f62188f84d0731dc288288b22d8f203b17e1942d9860cc36ce30bb1e47d))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_61 : ClosedState 86 238 (0x4800040000000000000000, 0x800000000000000037dfd20000000000000000) :=
(br 77
(k 6 11 0x2d8b718617c17c2d8da1cc690410921b4288590d21e48704920a484919020b506e5c90d0b61440d48a8511e42043c83c99e398ea0f21cc618510ca48c7b)
x87_h44_1_60)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_62 : ClosedState 86 238 (0x4800040000000000000000, 0x800000000000000037dfd00000000000000000) :=
(br 65
(k 5 8 0xc11d42d4328ae12c1a40d4288690da1e4750751ec9b)
x87_h44_1_61)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_63 : ClosedState 86 238 (0x4800200000000000000000, 0x800000000000000037dfd50000000000000000) :=
(br 60
(k 8 17 0xf41a80a82107236821a2983f24a46d2303509a1544da561ce26c1d8da3a8208390761540c6918710aa588f90ca0cc0aa6e8651d63e50b00f0764d90e03518c4744d8531e606a308ea06a1363a90e2883886316e09a1941f88316e938ba05e0761445506a0f42e8650c70731341683b0821947503a89a11c3284106a1546d05d0420f42087545c7b04d86518c3ac7c90e1062dc5d1f41cc2e8650860a21343685d0ca298271820924ac2e8aa0f41541e8fa0a21b42f8d62b89587d82d18c2885d0b115c1342d8cb1d4154144b71e61d46d8c91ec59)
(k 8 19 0xcd0d63181e90721c0f48b92908e3d84ac8f9230520e4154959251446301c87148c6a8e30820822490e10e18c4b0e905221c248390822b891818829154798390823d8fa04d10e2885b0520da134c705a21611421c5b1362481245108e0a42d8ae071324144490388922d83d8670e215c248520da26d094ac0cc698570920e27989b1f41b4188710721244d8c60fa0c43cc298a212431c369363988e90b0c726c2688585716e2d82b87107149c7720c7501cd271760e4439231ec2589185518c35c438ae06a4a4868510550560c42d8f60a6304771d40a41e85501c8f6114258871f43a85b01f85b1f43a82d144710870108f61441f84b08715c7d02f0b60b6958ea368b21621f41cc818e225621c5917417420c0a4730da0da4d81487b1442d8591d40e63183a8631444d84b0ba0c62b87b1f46104513618c2b87b0438920e420819c3da462c83d820a3e12c611f465))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_64 : ClosedState 86 238 (0x4800200000000000000000, 0x800000000000000037dfd40000000000000000) :=
(br 64
(k 8 24 0x1050ea0bc3388e0f406a1782184d09e318110e219c738ca0870d613d231ce288738520871b41e84916e208918660ca0e214c871230923187d12c066919171ce2562c40b8331f40f4411ec07a2584d09285813c268e70a2104438ea0a29383d06b0a636811c870c639c3d8ca3c82684f0a619c0bc278671943881182d45c858730df0fa1cc368964183e9030e634c438398f22e845c3e8c60cc0bc33a161cc39c790730fe1e47a8f6308318b90821ce3881b87d0621847b0410ba3382387d0a2258be0e606e1cc6b20a0cc2085d02b0623f41b8df07a124870f508221c790830fa1782484b08221c7383713c37c2684916a1743e8370da2f8ae0330c6738411a61f48592326c40c6583d03f1743287d22213459)
x87_h44_1_63)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_65 : ClosedState 86 238 (0x4800080000000000000000, 0x800000000000000037dff44000000000000000) :=
(br 60
(k 8 22 0x490620d45f0b21043b8da0762682d07a03b0562682d06a39813c1e82788e164630a610c45c288531cc5d04905109e1dc36a4e2a81a82a8da1745b05b04e02c6782aa1a0d41041a8be11116c6d1941241e82d0860cc298728e6388298888d10a2399210662362d8ea1f62e40f4328e649c0c52302e88e18c1e84d06a17c328d20b420875836a4e2a8330eb06a1b47b8318a21d45b1ec05c0f42085546c1083507e14c248df0fb0a22e8399fa0a2154398e21be0fc3985d0a61247e9024182692702a0d41683d0ba15449c418ca1d49b05f1061ec204530750f62681d8430f63682d07a07b0a616c398ea09e8b8ba0c620c2d87b0be0f4368ca15457)
(k 8 16 0x21e2dc3d9231cc20c4903d0da3f8398aa08309a1e83505a062134450ba06a05640c650ba1340ec3d1fc06a174268311cc3f89e0e21ac30cb902b0861ac2fa1209e5d91d0510961345d8650be378830b110417c418d236812c14871082368268fe1744920416a334731270fd2041582c86948408e288290d2164204411cc204738620591cc4186b4246d0810e21bc0c4b519a0341742f8590960a46d1fc09e09c2c83b23e3989083905612c20c6b1b43f8920ae1ac3d84b0a61cc4741d84d0e215d2b1540da1cd0f04939c3f8368368d21252716c75013c6d2042a8408ea16c9b))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_66 : ClosedState 86 238 (0x4800080000000000000000, 0x800000000000000037dff40000000000000000) :=
(br 62
(k 7 18 0xc107a1fa0dc12c3186f1062783d8590591c5212120e42c4628590c40c4771b40a23a8ed0cd0b25884116c0cc348590e20f4368fe0da16c3f8921061442483b15405a1946308603f0d26092120c4848882b07e1242e8b63c83687f0651543c88126c0f417c6d12b0421045b0aa0561c42a8770771747903912457)
x87_h44_1_65)

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1_67 : ClosedState 86 238 (0x4800000000000000000000, 0x800000000000000037dff40000000000000000) :=
(br 67
x87_h44_1_66
(k 8 15 0x418bb0920fe0a46107f1cc1fc898e30a217c0aa398cd1ec1ec7706690619c17c3d86d1fc1ec734ac7505d19e1fc37845416a4e48c7b1170fe32843c7b1b42bc1ec830fe256368591d47912b2263242086089209216c18c6706313c0bc2285b1b4690670fe18c3686aa4e4ac398e20648692f51f1150e63183b12105e16c4f115086144398ee0921c46d0390a21b4178f630818c63a564347902d87f0921851b21a0f22887b0710b63683d9c62c8fa03d0661bc47c831cc39c2386f1a606a1cd1f2563681a4358594ac790248ba114328698da05e3247d1151d4611130f20663482d08234c304308d30f2378751fc0da8b91f48c81))

set_option maxHeartbeats 8000000 in
private theorem x87_h44_1 : ClosedState 86 238 (0x4800000000000000000000, 0x80000000000000003780000000000000000000) :=
(br 78
(br 71
(k 8 21 0xb60b63384b87f1222f8650c209713c6d0d620c20c3e8db0d6318224730fa1063685f08312242c6506d1ac870511a20a41c8411120da1f42a8970ac2243e9821847b09110622420c6d041892438730f62e81542e8611ec338488590c63587d1011b4570c709718c488818631222c84b8da3483243308733c3484c8310d22b89691f19c7501d98e1ec33c3d88709e1321d4573441843385b0ba21c2785705b224db0c90ea1a46d03b0d615c591e40f28183990e2020fa1447b0c24489109123e3643e85916c1844d0e10c2244690632646f0348f60f63583d8691cc25c348ea0d21cc3d8f219c144338de4a8819130311c60a41c84124640c308f61d48b06706921c2b88306912a21c418de19e2dc438ea25c85)
(br 66
(k 8 18 0x7f0ce1843988f8950c25b8688c70a20ce144950b61147b07924219c17c338a22fc8102c8b712a3488112c172164408760d4288408e61023c90e25c4647092d0ca25a2887d89617c438810d112a16c731bc0a63f83f8b61c44b8298ce0d214c288be18e0d46b06b0be14c6f08126c398ea0f625c2046f0ea3b8144308f61d421c8122c1f41cc6185b12e1ec690de4483485310e0d2398810690b625c2988119c0f24244088708c398330a61447515c19e434750ae1bc83)
(br 69
(k 7 15 0x7786b0610e61c444a3e0412dc8582c8712163588b85f13c8107d2261dc2a86e8b20a21643e8be0a217c1d8ca2062ec2182b2263687321c0da9287d0ee0b24381646b09e21c8115c22424473873106408871742e46983303344c848810c612a398831d44b80721c5231021cc719de08748c8187e0a41844a88144c4482546718a3f87a88117c7b)
(br 65
(k 7 16 0xda1943c85321c338368650fa144298de1f210e41c6306614c1f48f8ce408168810f21447102446330c1e4870e30da2443c8332045d12307238c898411020da3c8f60821846c8390f24b87e85d23616c0c4308791c63d8771d41a66c9320de19c21c868ba2042389908719a134578771ec890c31321d47f)
x87_h44_1_6))))
(br 76
(br 75
(k 8 21 0x2285502f855092244bb04912231818d0b16c6582f8491ac498de23e1142e8124b119473069121224244c71210b623c4f08f45c7d02891a1143488b9111f414c3187e1fa3a44d0490c21345d03d1223288a8cd09a1246f1dc47c3e86511a1842a8f61e60fc3190b09a0461346f08d1ec1842f8730920d63e8468ba8b8fe0c611c3082d89107231c1d8930d63e8488631cc3d8498ee0a611c3486523c3f8da0cd0aa1b81d0551ac8486d06d184750450aa0a21cc690ca1d412c318fe1262f47d04b0ee2e9060cd0aa288611221263dc8391222e174488770d22247304d0ca368368ae20c1b47d0fe3884541d8490d4728571d60fa398208570d21ec8591e0be2a815c318be1f46508d0aa17c398691d479)
(br 65
(k 7 16 0x46c0983719a494198491250d2124bb02e8653646680d0d108a348188ee124731191021365d88c86b062398338771a46106501b89b09221d212ec3b81242a8ae26c388e60d2308b607e3dc8f87303f1742685b0d22321d4878731841a8808811dc4d8f206a0ea1e46a83537413c430351dc124838dd0e6448fe08a154328cd023174910f70570a23387b8b634c93)
(br 68
(k 8 16 0x550d921e0b26691b00d1547f01e852212378471b40fa1e88108e07a0cc238fe2bc4912d0fe1c411e1e8713940f4d909505912a8785f1542bc4985f0c624837863126368b611e14c10d011c224c47c4686f1ec30c2347b07b1c44986d16c6112105716c334248930b62546f0cd0621844a8f620411e8791f11a3481e8610922042a88f2463f82a81d86316c348fa236044188811b46703e86d44c8482908e3fc6e8968230d2254888930c2378118870e215c5b1cc126338238da19a2782389521a204198e60931b42a84f0e62d83788d15e1261cc5b1247506706f1b419c5b06d1cc34c3188d1fc2043d84518477)
(br 71
(k 7 16 0x3d0a20cc731091b23383487d19a3f819c8d0e61a6234338ca1445502e83487d2347284b0f41a43e85508c1ac4d0ae19c5b0811aa15c16c8d0ea07a1d44687f1a42347b18412a668238330f63484110919a104550431f41343385710e2d8f21a611c3c86506116c6d09309312436c498aa18415c348930f6368148410cd1ec791bc1863c8511a61bc3284d0b63646a83186d1a41242f8d615c91)
x87_h44_1_13))))
(br 71
(br 72
(k 8 18 0x1c21ac1c8218893ec2c50710308a2c422c3c85f09e1b43ea221ee2541d86d1342c47090a35481022c3e83d2029596220451095881124338ba0852042143c92a36c1946d08121e2e8ae08930c5b830842896174810550ca1cc6306516418c3983b0b636811c810f21cc5892a348970254c343c368390a21a41cc3d0952c42142485a1f419c5d0852046f04186f2042d8378731444486185b1122544d06f1540d4448d20aa3c818ce70811bc448791b436c3688315c45c6d8331940f2889292321941b46f16440c2986317c20c6b88117487)
(br 74
(k 8 17 0x18c490de4b8870aa2043842382b8811263a8218971bc6109716c19a0c4498ea0d23785b0d633816d1b1ec1d44081d85d11a19cd305530c3d8fe08e25c12c690931ac25c5906b16c0fc288c2126378878691f63387f21411c2d8970550ca1d51b1763ec2141ea0e12633c378590d23381a84b8d2308e60750753246c86146c6d87b0d23683a84b0f642c8d83aa261842c87322c2046687b03517c15c378aa1a41acc31161944281c83f0ae1bc4082d86b1a46106d0ce2050d07b1cc79)
(br 73
(k 8 17 0x6c81d06a0f4758098830d61943043a86b0de8a8cd1ca0561342ba120de194408863648507d0d610a2887b0de174214590ca1a4214890bd09e3a8aa16a49c378850d611a3286916c124448168891442146b082134224550811642045d04d0a21742c8551bc214468ca11a16c318891a4304358ea3383e8650d21b613c7507d0d2204890751b61a44090a08d214448691022d413c7519c6102f8592143a8448a212c2d86b0f60ea2a8428e31da3485d0ca1f4308e607d0813acc10411ac2c8690811444485b0811ec1a43a86b1846d)
x87_h44_1_22)))
(br 72
(br 67
x87_h44_1_24
(br 74
(k 7 13 0x1861e4398298730890e6318948650b614cb71869583190d0ba14434a4a0494b45f9010b71b51906789217c8a83584b0e626c3ba0e1361cc5708247426c510cb19c810d518e3048a8570ca09614c4d9020f216c7304b8c616c5905f1ac6f)
x87_h44_1_33))
(br 74
x87_h44_1_40
(br 68
(br 67
(k 8 18 0x2ec1e89311a08e0ac3048324212c18220c2385d2ec818c608309660911056484318e2368818310ee2041c48482b0c60a4238da1ee1e8d706308e1a82d0248da0cc45036a1a3a8e6083256368570751cc1684903b0928188d15415e8d8718f60ac13c5706d1828383a8552223986a9070fc1cc490a606d13c5d16c3041687d0521d41f45a8153dc0da1584f0fc1a83d04114c0ea2485721a0b41d4731540e6728cd1c47904702908e268148470d41983d08a15412c278490be0f42a8691f41343887b0a617c2a8f217e2042383d17418c2784516c11c2685b09e0f459018a22084208b12347f)
(br 70
(k 7 16 0x1440ec7709e0de2e85707d18c2f8f20f20ee2c8570ba1a42f86315406609217434902908b10f2126288588e212c67034a2211c5b0378f614c2b85d8ce17c2d8931840c6838888ba08e3892e0de25c3e82996e1748392505b19c35c7b08e3f86c85b12d0b6868510ea11c83)
(br 60
(k 7 14 0x10d0c1494570610721444641c92b15410c6d06a3182144f0ee1b43183191107e3e81a8b20ee18c711bc20c1847b9ea1bc20c3392b0c61bc2c87d0541a8588b7154928ba06330410a9285d07e4182d8de04720c16a3215e20c1d8410a22982c8be1a60a42a88b04e14c73073062104289212023381983b0c61cc971d42f447c8b04e04e0c4e90270623a8458761fe1448f8288671741a8c623a154168511647b)
x87_h44_1_47)))
(br 73
x87_h44_1_50
(br 75
x87_h44_1_51
(br 70
x87_h44_1_59
(br 66
x87_h44_1_62
(br 69
x87_h44_1_64
x87_h44_1_67)))))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c x y hlo hhi _ _ hr hb _ hs ⟨hc1, hc2, hc3⟩ ⟨hd1, hd2, hd3⟩ he1 h3 h16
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
  have hfr : Fact 238 (cells c) true 0 0x4800000000000000000000 := by
    rw [show (0x4800000000000000000000 : Nat) = (Nat.lor (Nat.shiftLeft 1 86) (Nat.shiftLeft 1 83)) by decide]
    exact fact_lor0 (single_fact (decide_eq_true hr)) (single_fact (decide_eq_true he1))
  have hfb : Fact 238 (cells c) false 0 0x80000000000000003780000000000000000000 := by
    rw [show (0x80000000000000003780000000000000000000 : Nat) = (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 151) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 80)) (Nat.shiftLeft 1 81)) (Nat.shiftLeft 1 79)) (Nat.shiftLeft 1 82)) (Nat.shiftLeft 1 85)) by decide]
    exact fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (fact_lor0 (single_fact (decide_eq_false (by rw [show 237 - 86 + 1 = 239 - (86 + 1) by omega, hb]; exact h01))) (single_fact (decide_eq_false (by rw [hc1]; exact h01)))) (single_fact (decide_eq_false (by rw [hc2]; exact h01)))) (single_fact (decide_eq_false (by rw [hc3]; exact h01)))) (single_fact (decide_eq_false (by rw [hd1]; exact h01)))) (single_fact (decide_eq_false (by rw [hd2]; exact h01)))) (single_fact (decide_eq_false (by rw [hd3]; exact h01)))
  exact x87_h44_1 (cells c) hn hfr hfb

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1.result

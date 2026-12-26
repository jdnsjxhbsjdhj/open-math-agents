import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H2.R1.H2` (i=4, w=3, fixed=[(128, False), (129, False), (130, False)], or=(131,132)).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2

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



private lemma bool_ne_eq_not {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem use_word {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (havoid : ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · have ha : a < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      have hd238 : d < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      exact havoid b ⟨a, ha⟩ ⟨d, hd238⟩ hd hbd fun t ht =>
        hap ⟨t, by cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at ht <;> omega⟩ ht
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

private lemma k_a_0 : ClosedState 0 238 (0x83000c000000800002002000000000000, 0x7c8070000000000000000000000000000) := k 9 15 0x4d8a527413a29511334c90952be49c07747c73a1212a8e90e14726e8e812a9e9331dc73a762766c9361094847d0544510c27393b334a901388899a1f4c904749b19a6491208e93623d3b0328d21f49f0cd33c6a95213b24e4d8c18791468482229191b3246799a4e83549b21213d4d41a8888ea669321b2112365210408611b29088227254c11a22c5f111224224595642764251115313b1ea8888208958426d552a630a7a3c89989c8620891552a62489d8d90d56118413b48d5f444cd294c7099099a424f82a445a42045514e933c10b1fc51a42274c90f51851ea3083d4a396f4cc4ed094449085cd352421332124c89a992a3828e9aa6667888a16b0899827535212266a88c2a4822295822a92a8a1a668d52e407726c52a4e0fe8e822c311534ec4385bd531cc54c192a4845aaa91a3615f4444acf52accd0458f208d22c3fa3a21e7a8cd32c2a41d41d4653341e4f533c0ea668c92e4b1045ac61164384597207921c3e84b972b684185c84628e2469e94121c4253b0354654248e8919eab682e8c9624a90c3a7610e06718e4fa46b18b287a89190e11652a7a24694abe0a50da6387a952b5a4e03c91625ca514709f22cb942cbd
private lemma k_a_1 : ClosedState 0 238 (0x83000c00000080000a000000000000000, 0x7c8070000000000000002000000000000) := k 8 15 0x39ca93346386613312c04a64801e2e86754474c17284b76af8961724ac3758c2ae57cc749c0b158d8b010da713362cb5ac613805f2a5633161390e04d0b20da1a44b0c94dc1ac3b58c3253327c61c4440990fd1161d630ad89615f18488ac604b57d2760cc70ab172458460c918e28e18eb685c88754431d0b4b40f2638b942442d3358c31c07e1d4a510e4fa4e19a4600edab57c9f0b939c3341566493e12768c265630b1abe27dbb31d23058c9f48c85a660336cc4d8a8830e5bd6308d5f48c2750b54c7302e4c94aca3
private lemma k_a_2 : ClosedState 0 238 (0x83000c000000800002000000000000000, 0x7c8070000000000008002000000000000) := k 9 16 0xbd18e0e620d270638e69d94a25a08356d2712b5140c74b46d564b91590ee0b14ad2d0588b94ad2105b49ccd02d52d0c949c31d45294192558c7073096324b133419e9584f8c707c19a95883031c7d16464aa21884f93a5c87219e09511e669922421274ec739ea192668af0cc2f46a81628d90d4743d01e8d21440ec5d0ad96b49c5b27c21cc914704a88158c9999216357c6702d90e4f86617a31c42447484aa602149c7718e64857da30d54ac1122756331c6710d2304f87748c2e49189f0690cd14439c6108c2f46a86eb185e81286d13a648908b90e4870bd16b39caf20c0bd19a9d821c5f19a31d1d0f406e5e80190e4180831046d334c928c13b3d45f0c9116579265484dc4a86601ba1e19992043c85a5a494c74ec2c457a562ba25417c139920ba4f866125252af84a55f2a29b9276ed631872be06957d2703489f67d4701f93e0f20226693d4ac194152248650fd4758c2c69591b54c8318f06a97f49d3b17f42c0c910c25afe4dd530648420a94ac4f93b5440cd0b51cb7a6618e028a7621d2b18e64821c4320ca30990af3245a9264d85781369580898e6785787739c55aa20ee938a2858cc754423ea89274ec136254790ce858ab0cc13a6488e8548e73240b643aa61383385b04b0b627633b066382c85e8cb1d48b066ac604e27aa2a3a18e18e2f51d05799a2f52b1640b957c3f0af2f40d44a90e648b1857a561dc6710c1e445845b661728582653904caa2998f10440a9324770750ce45ab613d4740112948b16433a8a1624a8669180dc15c1ba4e918cf04395219a5786686a9722f5450b92ad2b04397a17a31d5b1dc830bd086878810d5f425232f466a560fa0ae4c8669926394619207d2f45791617a2a47724c8d
private lemma k_a_3 : ClosedState 0 238 (0x83000c000001000002000000000800000, 0x7c8070000000800000000000000000000) := k 8 17 0x39ca30cf04248919e4f81f46b28c4b97a0fa32cb104f94a5a84609128c19e498ab069d0b51ca367c5f03395625c0af9a73760399e2ac8f01325d53085a4228e8e90d27c2661332f43d4b1192d3817ab18c60f93e2ac231670dc07a8a5194cb19e49809d53106558bea7816318c4999633cb101563191211f42c932947a833c89093625092f433c294849334942ac6aa3e4acc908913a5ca760bd2669d812e48820c93156d387ea9814c070ee0a13243c45540706e48aa60c900e298934ec23669ad66788d82249aa429989339caf03b82706315f1dc37a765181ac4497a2e41725188357c2e50b27d27
private lemma k_a_4 : ClosedState 0 238 (0x83000c000001000002000000040000000, 0x7c8070000000800000000000000800000) := k 8 15 0x7f07f22c2947a93e658cf02425289153c9306b0b1126478488872245093e11f24c0a51949308953d210912c4cb06c90651821c34a126797a0948be19d4f02c4653d45299633c216668d328c23a6681d87732c970a504899a6791e17a33c9f2d4122294cb11b2124748f0e71331264788e8a532c5093e12a5199208d87621a249121224748f0d32661260a6a885051b0ce6991205a5099e23a20ccd09a86a2a65289989a83f48c7d09d284c9006e488ba214f121a6595e0cf0811ac4e8fa19e24e9180f25287d48c2322449c9190619e19e42c6310b4cc0bd60c219122752309d20c8f10b25c1f424442c2721681b4eca5224a331c10cb791b11b02196223667a3a24453058a360bd22c8d84618c0c623cc90b14744348c15e6686381f84488ec18858660fa254632442bc670449ea2bc9f4cc0f5224c717a518085122a09332f4244c722431c9d20cab
private lemma k_a_5 : ClosedState 0 238 (0x83000c000001000002008000000000000, 0x7c8070000000800000000000040800000) := k 7 16 0x7233c9f01c99e5782e4ab0e719e5784eca387e4d88609d07d27c4ec9b31c5c8bd09f19204727c4b97a0238792243e93e63ac63180e4266239121dc9f15621c17c3b831d210508ba0fe909b214f2950b13a4f81243593e4384f8b922c2303595621c4301f45093e2bc459b219a4609d2ac6390605127c678658cf2d427c294652f45792612611b2bccf0b542cd3
private lemma k_a_6 : ClosedState 0 238 (0x83000c000001000022000000000000000, 0x7c8070000000800000008000040800000) := k 7 14 0xcb33418e558658c7624938388390ab1452665e8558af32c69a422ce156658c74f451a520bd17c4387742c8909f19a2d410e1c85799a49cc90a31272bcbd1270cd13e9198e6c855855ac219a39c424184af10a5589f3242ac4f98e18e5c93a1320528aa10b34c2949f4854f2f427cc9001d1b23e48cbd2bc93
private lemma k_a_7 : ClosedState 0 238 (0x83000c000001000002000000000000000, 0x7c8070000000800020008000040800000) := k 9 18 0x3348eaa611b2a66c828423ab1a76a98a60d93353326c2124749b24c01c86814ccf2741b22481493a3e89a80b62983b54ca50279262291e02990e4e9425784ec16290a3629810d532569188d84281f5350dc4795e1bc3fa6655836458936284a306680dc3e86933c85aa60fe9191e12523a9d93663857996064aa21c83245ea765885790f21a0fe9a99e1121fc136a58d624e5889b85ca160b953ccf4845302161c56729e63a7613b31c5e94a17a7a8b9042c6c98e2c55903e98e2e411c4b85e8b95f42e54714c3f8ba07931c5e8b12940d62c49b19664ac63180c41d80e11c11e5e8c9172938238023916af95167d4701c2e5334ec2165e8b921c2f421421c11cb11125e8c71f414a2bc890239623e8038d66582883f2845c84607f16c1e249c270588fa0f83b95e1723f84f52742d6301fccb17a5880af5841b2c5aeac1a9e90a6605c9125290b61c530cb14207d2f46596219a460b11544eca515e0c490949427658a3a4854b60c4344ec67a6a13685a660b60cb22d9f0af4cd2324c12911ca50439620472242046b31c7d1725193e15631c32c0aa638bd172c482f53b49c890a3057aa205f17a2bd5334d3324c1023c4cb015657ad2209793243d43b99a011e2aa7abca422b211e4853d494bd2c44e44848791b4d414b23c55a3e32c23a4f84f91626d63266318224bd0908b94dc1dd1b2bc013604af26cd30bd15e2d49333c24649d450155234cc2c5274d405caea9d95909b5c4550638c915469a4e928638b905ea4e2e5750b922c69a428584cc8f0a531c3c499857a8a18e2f5271ea9282bd450af4950d36491
private lemma k_a_8 : ClosedState 0 238 (0x83000c000400000002000000000000000, 0x7c8070000001800000000000000000000) := k 8 15 0x9e8f12c433e519b22242bc51c1e22a95e6c8cf024d3d48478962b682bc04131c458f208e4293e11655a5208f11d245230f50c606b48d3d090a469993e13d266919560a494d4a48f8fa284a32c40da11e58c831463584953302c49f1223e9469d807d15b1dc8312ab19460439e228a868d61229993e08912420cf12bd233652702924f56327d230a2a1a48491092a66051c7562d112520ab4452b4b448409a4f8c736402c93e28d55154935140ae5189f07d03290621ab192b27c558c71d40472c64ac9f156319129394a13e2644b41469692149c4354f1d422c439122224b4929625c89289e94148c5152b027c6515403b51c9713b10d51c6358c31d234b418e2c63183c9064f8ab49cd742c12e22d2d11211b4a41227aa6610f17446c9ba421ea07657a6613716a8e8d72c55324c49c49410d35d2d52c9992e090a966b92614724ccb42c3d45a84dc8d922046c0754c3b24caf05c4912848f33cd3
private lemma k_a_9 : ClosedState 0 238 (0x83000c000002000002000000000000000, 0x7c8070000401800000000000000000000) := k 9 20 0x638730c94ec2e42e4474c91c44ed275442341aa344b916aa88264c716a93a520b516431c9f018e969334d42e55148c0c94844154c73a3e3f87482e5290b5484868860b936a4f52124a28a8682e52121a4a5511542e4638b54b412214a5198e4581f44d99a35422c19a3a44d10a2a8132e41361f4cd146638334910cd49c07313415c8554433a426482852d1e2658ea092a423446a97225615928a5c8969369999a0cd32495a4e3f83065cd331462a821cb518e96866819ad9ace093b4266ae699aa235a162562443c4484915441b5290910458be04d2229a8f516421c6554425688a161222349383a80aa578f55f4328b20eb8be2b8c608b17c8154425688a163e81161fc5548c46c2984444d15e91aa20a7a6aa9a664781332bc6d0912055326ccd047d531cc3347aa6665849c8da6a44426c3e8950da9c81d47f15e15e3681d436a6a4dc1f44a91248a420b20c64cc90a226699202a29a8aa8e8f52d44442568891b1641641354e4968b2918918b78594b48da3aa8896a16669a2588188418aa0554ec46c969ea04ac751aea890b1f44d99a5888f891a76088891ac29aa7653d390ae8fa24647ca8843aba3353524a14942d0d49c16293a361274f5093244cc09691210923ec18fa9d9ea1121f48528c20c46c46d394cc8599a3a4c7013e59c7d2bc7a9a231cb527410a4d51b11b60c46c63046c9111f31c12a6486edb88d85e15111d44492b0e0a68f91b5cc7312b20c102b3847cb90b395748412238a3e7a88892953d8f0b392144427288ab221a4854f60c9d8bf815402a9c8c974cd1aa60aa2a62a6a788e12121aa7936c79730cc4848f86cc830d99a315426c46b2a53cf52b2c788fa7604e88e302515b51555359c2565c854c1224dace55d812b27a85c8af24210d5552d53c23e88a76c1a6a18e242668428495751544ad2d2e50b4cccf
private lemma k_a_10 : ClosedState 0 238 (0x83000c000008000002000000000000000, 0x7c8070000403800000000000000000000) := k 9 16 0x1c404e00ed33164a51628d93734cb5135026ad384e3c8ea64823620c0726c1060ea3d40710e3888d5442564184e9269a817c5909d09d088ac6dba6e1354dd1b1dcd308d8da1093d44a51f0534ac8d91a09107901c590ee0913d43a8e226d51092aba46c23eae82991f46c7108303e8ee3449d07d24c5503a841a8a369369a8a78c08ee21aae817c590390ba3ba6e0ee04f1b57f29e8d9a6a98076a88e223444412269a429b91b1292c695ad600531554f1ddb35442ba2c87a8ee6984e42459d21227266aa64cc33428219aa64cd6f15107734d4f46c04b56359c8326c2e23889b5442ae29a6a95b1e67866864828c772941cc1f45c9462b69996210e0fa4e89133c324934d42521628891d28a2a83c5550244cf47c8eaea3a896895a2247c24a88896a3a2668fb6609d28c2b4d4036ac29c8a3335271c417232c710751324783244c82b54c24ac588e9291734d4b6aa659c4f2562c8222789096cc9391606605cc554d4b6aa6298ee4685c89a99e19e4f822267a663b9369d860c9f0cd19e24c4ac6d11646831e2988f05c84ed982b164266b8813cd10c927d8312b5ac1220913444591220ccf0cd0418aa67972325b30669b233c2b1c458c9b5441a23349d08894559c6cd7333d3539c3346482d4a319a0f14dc0d87889f09111ec18ea0a89a222c7d0b923d290688cb56c872c449a6a01f466962245551543644b48eb6610d6cc3242b5d41222488f554750b904fab62b648414d336cc55c90856588934d432413ccd49c7105911608309323c6d0871dcc904e99a35cb90b111203ccb23523
private lemma k_a_11 : ClosedState 0 238 (0x83000c000010000002000000000000000, 0x7c807000040b800000000000000000000) := k 9 15 0x3ba6e48824a6ca4e2e49d044ac23c9921352761d86c8c624621694a6616b1c44a5352169688ea726880c61dc9b172284c90b504ec9d4d533043d3b2ae388a387aa529a82e4a542d2d09493a2348ea7268824e9b8b94ec1214443109d1dd0b02f8620fa6ca466694605c8ea51851808e4592e28d4721c0948be1dd532d49334c23a484252d9a36a98264265513341d4f54cc1b43b86687f17454485839ac634d1101b2668f23183baa611b3349da6664807e8e8f52543f9220278da1dd3312c9b042d8311c2e4488b509b2562528792154433021ea8a8e7a8256879253d422d1d58c63013d9f2c69d8e64f99e0ee1534ec9b09d9025183189d09292b4e49092726c49c4e490ac24f9921111fc4889d84b547444094a125c4a40b6a5aa3a22189465c9ae02f96a2447d03c49d9234e490aa61dcd70485535449a9ea0734a4a51350930498fa36891474484879ea1226691600ca3c9ea2a84b56335c7f0a522c3c49127ccb
private lemma k_a_12 : ClosedState 0 238 (0x83000c000000000002000000000000000, 0x7c807000041b800000000000000000000) := k 9 16 0x871925184c80b2429321ae5292e0c71b44893e12131c9b09b28d0b0484c706394a324a30788a331c6893e858ea0c727c5281fc9f28c484610a3214132484c70a5192518888f127d0b0528179a2324a347c89023cc931c1ce7a92709f51433e9d83353b57403f8ca6493e31c3b106ad9460d3444e9051a5a3c410a5193218e4f8335333250b0a393229451c39c9f14ab386b8688d359c871d29481a2ad9468f93a125063031a5a6688751c11b2128e99a21c990132848f08512b0ba06e27a420910dc7399a04301c0e64888313c20c06e85a66958da13a4444a44455121410a8d99a1062b27a92d484c702a8be23c2740c21290a6482564cca289e42810e1ca8a4e9060e75149118c9b1291224b404d51c8587318c4190e15124441a424f99e08594a68848c0d62387f4b493932075264529b26682525285c8fe1462e50b344274d527c0751741fc991aa4782450b26c42c9f31c33421c4a89d07a92a4faa257c08f2544eaa20a8a3a4f89d4d45504388f2e50b33c0767a812aa786e3b83a45904a99e294f501e49533d1d24c216529462524d9a60d92941fc25d1d14a4988732cb5
private lemma k_a_13 : ClosedState 0 238 (0x83100c080000000080000000000000000, 0x7c8070000000000002000000000000000) := k 7 13 0xb18a615720c2ee54d1f53c129544a5a3e0e288a765785490f21613e50c9592559c908222b394b4b490a9e17512d59475147215590530af13e45a765c80498ba235472524489b2a44e81a6928852a44e8d12bc5b424c5d95210d2a4579a65e84ac9291b34c4182ec290bb51d672e509
private lemma k_a_14 : ClosedState 0 238 (0x183000c080000000080000000000000000, 0x7c9070000000000002000000000000000) := k 8 13 0x9e86314c27abe92606326c09d54453ca924c419920e26595a031a96256494d513d13624d292b40ee448239362e615a23d8908f5b49312512b4b4d32a409318ca29361265493a2be11226d4727cbb04e95a0d38be34c632a451c04ea38a39454acd305b13a4193613620c9f09592558c4b404308c9b4acd30b8a5613a96906a584689111b34c28a54aa6908a38a493628e4352d09b4eccd2e415334d6715355c044ab690a82252a781bcd35fd1b09304f5511c454aa660d1f08b08b126a8a765782bc8308357c09f2a6319160d5624932a405d2ec46c8f2a4508af34cbd
private lemma k_a_15 : ClosedState 0 238 (0x83000c080000000080000000000000000, 0x17c9070000000000002000000000000000) := k 9 17 0x3d413a5d8b551c0cb4d4af1369da4a14911ea89291732ca2969e894a9e0bb1cc2d494a1ab383981e47359494abea18548bd81daae67c8f01d8552d455ca94354747416a8ea2219a4a51f1390b951c2e5430544b3a56ac82e50d23aa3a8a08697240826c74818c9f13623a3a47d474a413609b59429c858da2a5592e4d50d30444b923ad3ac617228a8e90b50c1362bd67069afe1c300c9b08327d474ac24c5cd352168f85c8b510b51494a76cf8444930bb9674754305c885a8ab3a5614956c95a3ec9827420ca715e23cb905c94e147276a8a3a495450d328651d0d55c2b253c2d44447f6d418c08f44492a8e42cd3286cc9720284f5216698a949451d1d5154b4b412d204b90a89720bb59c2c4124a70632ed5f0a742cd30514b3b264d8af54d2b054c8f0e71cd3d16717a12d604a2b265ed290890f215a5e822c9b176588284d32d4f505690229c34c8f3342ec08526c4face55d2b09f12d2ec4b49b2b4ae972a18664b905cafe17215e2f4f55049e853a56a9a3e9088e8b104e8a65c85a9060ad18c3d40e68e9622e48b14709692951c95972092589a6538474530cd2b44ac4754712b276949722a60ea698632c49b14704da5a4d55912d13915f306a88c1a7a9591f3d434cb98a2a8652c8fa3a5d8484484d31212ec5e9ea05151c0992d5451294346504c96a29c734749343c176bb8908a0b1e252a9a9e25a25612d51d2515b4d42ec17611a8e7489aa42a2972054b024885e8cb2c42c4a585855314952d350911ce0b91624d8af5fc16d474ac15e588a9a969caa209c84e4a85889aa723c88509309912a04e589a65aaca1471d2588378a795324d214a51d0254538e65781dcb51350a98b61ccb516253847535153256bf94f2bcd30650a625608512d2d2e4548214950a8877254632b49b3351b
private lemma k_a_16 : ClosedState 0 238 (0x83008c000000000080000000000000000, 0x7c8070080000000002000000000000000) := k 9 16 0x11c9093f08d08d892348418e2a28236a0923514a51250851511c5290a18fe2424b49b2950905489d18c2a48312611d102434a915a13547cb928c20c2463f9464f844447d2153c27a90854a3e0a1aba43541272919254240832a453a360918ca3f9724f48fa3a5d811a5388948c2464e89e84e8b223a5497636483109054a129f92324c4749193f28caf3244fc364588c60ad91a2a4b901dd51144ad20c2b48b0a9011aa25884252308128a909b205484616cb947ca3009a90895a22a89620298fa23cb11722b51f2ac274256909230ab116a89620e608daa69f92320c11a2c9466c95e668434b51622a61395cd5147c0b948c8e95a20c2c45aa7223e9f8558b9424a305c8b14a46c93e1112c4162a88e2579a21760ab42424c2b50923a8d8aba46a881261231fd1f2b42365697608b13266962a88e20f519a9f93b07a9620f256ada2364442ad1d09096266aa246811b544b10b1052a365d8f21b4f509197647d1d0a991b0a7a7225aaaaa24f4b13353532c1461c86c8bb3242b29089ea12b682c4a31561ea5d8365750bb12327d0905ca429f91b2340f24f8194a728c12125a6c9294244a4f52ec6350c21a14110458ada0551c5894b423c2869186f4a427e7aa3e14a6ca42123252a291d46c3d40d214a1a9062b4bb0a5225092a4bd
private lemma k_a_17 : ClosedState 0 238 (0x283100c000000000080000000000000000, 0x7c80f0080000000002000000000000000) := k 7 12 0xd10a30a327cbd16208b28c498a71210714b4122418a72f41129092936425a959aa5d84848697a354b551448c8692d09d8ea2c4bd0a2a5a1625152b34cb902524193e26a519a22c41466897213e25a514a509eac69197a93890852cb53549b
private lemma k_a_18 : ClosedState 0 238 (0x100283000c000000000080000000000000000, 0x7c90f0080000000002000000000000000) := k 8 15 0xb4812525d9ae11625c55422d53204cd03089134c66972048ccb1a6a2aaa0a99026696204ad61204d7048d9b194948d085b579342d38afa524095d514bb0cd06b9769495a0969026997252839824475112a192308b24604709512239aae59d2b2ec24404d1fc214752044895a0be1d41347f2e44ac8f88f89a5899a0cd4fc9199655859d2d16d14127e9397601242b3266ba466593e0b8912a280653659b03387d53c126a791e4a555256a294a25a28a5b59312912d66d9f02ed4327aba8aba5a91824c4f91e2e54b057d9f5b52b35c5145c85c8558d917f5f55f13d4a4a50a7a8a4f52349cbd
private lemma k_a_19 : ClosedState 0 238 (0x283000c000000000080000000000000000, 0x10007c90f0080000000002000000000000000) := k 9 17 0x17209d94e2ad533345342aa9a9411725284f5633351102c4cd5349e82d2ac9723350d4ac2f25049a89582565d8ab59d41514a50b3a8a5ca520b509f142028d632b55b2aa6584281255b27cd14a46a82ada102d455882c0902081152698929b22ac0ca208851525ea82a294a25209592928d8b3446a813aa094a0b8a4a4a567354224bd5141761d4444408da17620ca935468ab25c858c0a50ec8359c4355725c16325c8327c116368852ac50c0294834356751ca192b58c0d339639a5650c91aae052ace86a965d82748894a2c434c4592e01f20c9f0ab8a1b3e369565c88683b8b18b1a8e4fa460c69d9966b89190d1470a74ac6b9722b41a2958538d72e4246c595a32cab08896a2b4a501341fb165596266a5a0b113f2d4369a23342941a22f4a5664b90b515929a5d8ac95a6a8b994931a2ce1a6b9a56a286989684b5631cc294589a6364bb0ac8e6052699720d0abe1b2a093b294bd49434c2fa40abe48c1454b52b13e5c89f89689fac64f92b2f452c53496a7e2b217ac6a8a0bd5152b2ed0d05296a1465e820c5096a12d60c7497a2e416a2e4d100f906146ad97ab193e14648c14a9694d5fc17230a5eab617a4f8a758cad05058329417a3455f48c3165ed6727e57d9b0d194648d7f02489f1aae48688feb19769485885f4cd1aa5682ac589a225a6a823c3a89d21a688c19aacd9760d10b994e6983459328dcb0bf94e28dbf10d0a33346a8519a6b38354734ed2b4d527
private lemma k_a_20 : ClosedState 0 238 (0x200083000c020000000080000000000000000, 0x27c80f0080000000002000000000000000) := k 8 13 0xfab29b208e9623ea8e9c87a9094a415967d391933c53d0ad1560b54b49ea3a25215f28e4f8932c45d9ae08b4b49c99aa881eaad9554e419f4e478b629e8264d90554789b24f8c92b45d84e51b1554a4b104493e55aa23880ca2ac910f29c84a458a9e55d210af3c428a30ac9a7a0ca156cf9574e415556c94a724951b094a7278abe1294e44f494a421322c4264d73c5512340789022ad512c48f813e2c51d27a1ea94a423c59315f07a9760b16cd5f1295dd5b46d35
private lemma k_a_21 : ClosedState 0 238 (0x200083000c040000000080000000000000000, 0x27c80f00a0000000002000000000000000) := k 6 8 0x16310c4f14a162458318568af29418c5c8318a9324529065382bd6121a1722d49909d2942742744795e5894619727424e2186b08b25a4444d08f15a9e9622562b65f53904e58b67d2d47cab
private lemma k_a_22 : ClosedState 0 238 (0x200083000c100000000080000000000000000, 0x27c80f00e0000000002000000000000000) := k 7 14 0x24e9a91d4e42e52d05d8ab4b41ac3b89515693b061291729684d53b23a9c83882a21691acf9630220308792c45a8ae47c17a3188d6742357114c26a0ee27d2921a93814c4f1511dc7108489e46ab61434acab60ca310d09586ca4e2a85181d849c3b0cc9f192cd81272444a9b251c9f15a319760478f29c92d2c44b42c55147d59
private lemma k_a_23 : ClosedState 0 238 (0x200083000c000000000080000000000000000, 0x27c80f01e0000000002000000000000000) := k 9 16 0x1620692543d44495227213d18c8d08323600daee31a8a0408c641a12a183386308da8a3d4890ada364a952053a5246d3903c8a2b023b86320d272941433d4ad2c40760fec083c4790bdac6af97f18d391574b44f43c92d4844d476c9291d03b8d967cbdabe1e2275572fe9c89e81b25688f50c9c8f2908a79632ae969622b619956c9eabe55c5444e44455167c215574acab35cbb0a8a6a43456c2c55f079027a3697628d271ae4e82eca92ad61024ca7475534e415a15d272a39512ec6c81065d8d958414ea0a1ac194614e2ac4756105da8286ab284826ab097611d2aaa18172269629aaa216123c2bcab4f52104194e17750c4d44f2ec55a366487885c87922c614af0f10c919c25684ab25d8b104ad59424908a292546d5f1291571774b4789461574844b42104f0ad22d9b0925d85d92d27c15b2525d9ea2e47884752114611e54d9b0f51f5090ae95a0a38464588329c2ecab46c8d06ca12252909470a30485090ecbb67c08484e56916173346459768d8c6a1828d2913d28e09e88ec789f53c8d9760613d44ec7a96a5381ae96a8e0aa9e96213e1812bac79732ec23a9083659312946d4502ed1b56d755dc1768da8e0bb212a38d955d4301764f5835d5210a71812ed0905d8ab50c92a36af89481eabba424754300c6538d96dc17132a28bb8f14f57b2a44848e89691d29c11d3d52125a0baa42a293d25aad9760ab20c234242418a32a4a70a1a8229e286cd8a0afe90976276292c695b2c52907895a1f40a707c58c3b3c429c6520c0ec08d29d2923624828231b064f4652ecd949cbd
private lemma k_a_24 : ClosedState 0 238 (0x200000083000c000000000080000000000000000, 0x20027c80f0080000000002000000000000000) := k 8 17 0x2c52d2128e84a56749d4310c27ead83255b11c5389391d50c1274ad1f5cc730a995a06d2ac5783981ad6127c559a25881566696219a539720492bc0a65581d53f2bcb1069d632a63194e5e91602d49f1ad430ab03345a896324a70cd35d4310c14e588538d503656329c6b9520a713eb0962648204a72e46326c21e448b101945702729390f27436a522c836436a525696202c5351549f2d4d112528e12d1e2238de44410c0b25689391ec28b536408aa181e952234a72f42c40752bcb12ac1d443d2b07714e8eac2172a299a23e23a5c84fc3644ea4ead83063b93d28e588d910c51cad97129d61324a308891f1c45a8122a8a720b14e48494e1462a49aa3e15611f4e535494c90968014a367c63094a1e25243d1d03b09e296d98518c6c4830a865497a498928588ab11f54447488ada9c8579e22da1120ab47cad11d2c421247cd911d2c4af5447111f06693947c27e8faa21e2e49620ad18ca74d4cb
private lemma k_a_25 : ClosedState 0 238 (0x8000000083000c000400000080000000000000000, 0x20020027c80f0080000000002000000000000000) := k 8 15 0x14e24424a4a56318c424a30365091e2948518419762c52b23ab684b4bb13e2120baa1a4a5091ae968435092369584b50947463055d094ac9491aa18284478ad0e427a8491d24c458c184258300c0e41670ed633060d90614a0763c4ad14e01188e1e48914eb182246715a418c611d60c0e219d7362425a94a864997621a0bb126cfa1228a8e83e97251858892886a5a424d725c01fb4eb19062ec14e36483176c185180e483176c18060833c4488224bb09920c23087a5a4957318c9f2a40dab388f087ad24fc2940112a435a1235d67146cc9261251aa1aa4182791e5481222b86520c18432c18c471248910f23a4a94a5d88e8d72c4d3
private lemma k_a_26 : ClosedState 0 238 (0x8000000083000c000001000080000000000000000, 0x20020027c80f0080400000002000000000000000) := k 7 13 0x46c28c3d1ae588318448834942c44f9ea018d2d1264189b294d301b49b4944b4948968319069291d294d7049a4a46c0fe43d2d08347d090610862940fc1388da9e499ea21a494d7354bb139236083126284a714627d09021a565393652523a6b88f99a64827cf505d94a2c4d306c94607a5399a1766a96a1760f52ecd309b08f97641811241a5a495590bb52cd50d527cb9
private lemma k_a_27 : ClosedState 0 238 (0x8000000083000c000000000080000000000000000, 0x20020027c80f0080401000002000000000000000) := k 9 20 0x9f25a84828c990b3a5a848c202327c698d72744ac9a8514e9042ab2529a6034a3610d46c525094ac0f50d4634b49933410a96925354a703548d20c2649a9468f844840820444a5a3697202486722412447922344f512535c9d026c6d4b48789d109254a712d04da5a4a50d08313692896a3a12d2564291108d9114fc958b20460460ca239722f61ea2f62d84630652c9320c1093d44929c6305914e07e07962c4b26c8b10f2364a9a611b0614a5090146af936928afa36a281853d0495812451b3d4d916307905b2044a836009215c470ced991616c3308b102259a60b222c933543169c858c6346c08318d1b57c1e4489a61229a996528a7818c4e55f494958a8a3e8484949ea1210d09e468950f207f434914e51d32401a44759c233446c88e8c91b2065344424d908c0ca4b51d32d630c91b20e2659464f9761764b425a4d84984f8fa126359963252510f034cb194e65a360c68f99a0cd43c0d124c790bb01db366588f245390658cd46d2d47409688e69a2204d8ca13e3aa5a47c4d0f1284b906589b18c43c4a51b50c222a8832c790fe5d8d124cf52c44742b24d94e0d709658976162334172119360d708c2126c94a5d825ccd17609692946d1d19a6582ec669b24dac609b29c46c1ea474b114a45996a98c6014a488c66694e12e65806c5d0631aa32ca52ec830a10d716211d35c588cb4a45c94a1962e49f05c93a649460424631366c86b8d12c40a18763889b4246b9aa5d85399207aa3647d5132c932b41968e8cd019ad5b361a23643328c4983d49308d92d1ea3343b2c4cb1fc20403f0d6498cb474b10a988da564fc81294204d534c1ac4c8588d51b43549f26cb5
private lemma k_a_28 : ClosedState 0 238 (0x83000c000000000080000000000000000, 0x820020027c80f0080000000002000000000000000) := k 9 17 0x66a4e1181ea95ae63980fd2b09aafa3446a9ea242172648325731cc850cf8444bd4fd210d517a8d8b9a4ead9760be992354bb1270568520cd1558f0cd68d2b28c4242f42f4424c92ec53a42a1a7a0492ec08d7b035c35d9356d3f023b3e2124fc2b42368d2b28c2ec424d108914a5e83688321a4f4d550d2911d007c0daf658d2953c2ec2ec3443446cb6619ae61923546c88b0b909e9aa4a42726495908cb997622d6318c08f4f48509a9512525d83b9626885a85499214523c449766c8076479765e9460a297a272649b20a32f53d20d27090aa22c456c494bb09098b0c92aa0d8288aead94b64c0bb1952113549d7328c2129e88896527a928bea52b1a7e19234421421423a84a22648888b18e66a97605193a64833e358c628cbb4f41ae17ac194614a316c1ac694a560bd0b0ab66c864a7a9085d8a50a506309b364bb1729085ca1a9485e8bea528ea864f86488e890a7e2ae9594e2424ac4853f0475112362b2908e60860cb2345714d512c4184a7821858916c980b26584e8d85682f55b35d3f0bfb2695a5215e0ad00a2499a2d417a5491229c2d416abdaa20928aaa6a4f5211e2bd8335352928d9620e1a369593a29865824489044ab24687f5443c44855523a9a8e68f8099162949a6354b5018cb110c09ea868e96247cab0a093547c53d3f2bc23c2b447a125399206ba6a03b87e589a690869a4a05a9a64d5291b28d82b50947ccb022ca718c4a44846c9294fc0acaf25d44d4fc87a7a063c6d0f2dc8b54a48eada029d1b212cca52a19520b3a360ae9f853d0f03307910cd756c2ce8d90f60d2934cbd24d53
private lemma k_a_29 : ClosedState 0 238 (0x83000c000008002000000000000000000, 0x7c8070000000000082000000000000000) := k 9 18 0x6904a9b24c82828d9291b49d33c6486b8cf0388298fa20cab018aa609c9f91e5e836823e485551d48f13a6491a0e235c22423a4ec8911637817456912244710951e4cf08904ecd91bc3caa607667823d3b0530831bc3caa608915a1d99ed9815a3787954c23e1d99ecb97a08d24623a1285549420ca532402e87613d53276004c2e8da1e5770dea993b6cc0278762e90d54d972f41542763c81e9164a99e14a64ada548076739b20ad129274710448e21e41744285d867254538ad6cc28a4751b23ecb95213a2ac4740eaa984e0e62744f2544f9366781569091d21407523c8d1641cc9f3241921d89193e09533c3d4b1192d984dc9499e2c464b2e68aa201f4419290ec7904592a26ca90732b41e49d33c0ab2444ea7207515521047a76106559520e61ae48c9d27c2a24e8b264848c9f0b119e13a33c648722edb302c4393d48eb2e68a6a09c93ab381644c8399625a82443b11b1370ecb513a6781068d82fa6e1d835d3323cbd54cd3
private lemma k_a_30 : ClosedState 0 238 (0x83000c000040002000000000000000000, 0x7c8070000008000082000000000000000) := k 8 13 0x4b56712552c4d40cabc8508a94a45d0156aaa165e882908908d33a41548581e5b30791290e454a165e8d11aa9d94a14e0cb2a469a5247c33c27c4c8f205509caa28d90f32c5e96226e14b46c91aa290922067aa26586fc9a9620862969691b344678fe1472c4679a63e802f896329622955326d1d01e5db10f154cf1a226616211d2422a99e39d8309099619e19ed98e6a9aa206514717c338a38908b14a45dada0212c455aa2658948790ee23643d8900852120c44a865e95214229414a43cbd13299801faa69b94e9088791d254cf05eaea07912d4b51cd30d326cf5
private lemma k_a_31 : ClosedState 0 238 (0x83000c000010002000000000000000000, 0x7c8070000048000082000000000000000) := k 9 17 0xab1231232a69c81e4731252466c848d294b4cb04e53528c4b4d9344a51511431962f4908da032a72688c91e454427c5384e490aa627a9b9962ed3509e8bb26a9ca4a488658790194cb0652465d9520cb176319229c894a42528276a8850cbb14ea39924da3a0d94cc26a9da72063156a9a421532ad230a301e48f4e4879528e86c86c8fe2a23c86c86c8fe055294929520770ae5187f1e46504886e10c0a94b4a8a464856d04cd2327651aee12aac9e202983b9521fc554a40772a4430652664a47f0fc16128c698aa1b46320406fc3f1dcd30a7a424a53354c7305f0218be5489185728cab32c08f4e44cca5a4a0c688a8e17749449494a5a2ce1590d53329690a162521431474cda318d232ec10f154791651944849695609f0c18e2234a91548f2f4d712908f08b11e236949251fc4a4928e2a3831848c998e21fd471566b85bc52d3727e9088e8328a9a7e4dd2109693f17d1b0194714b403fae2328e290925624a908d9213640de2e8f2099af21843ca422426c91a088a6e46d5309151c7f017c2a8e23288d2a55105da520ee2464f90f4b40408862f83c8aa3288d14a54846d510ab484914d4cb08d84fa5a4e8d934427e2a82de185231e448a8623a01c56d32c53aa626e50d23484a92f4f5
private lemma k_a_32 : ClosedState 0 238 (0x83000c000200002000000000000000000, 0x7c8070000058000082000000000000000) := k 9 18 0x28e0968ca548ad33c6989a8a28ab4e450c08b194a951521019291a42a894746c910a19111c414718cc91a69c82ad3d4844cc6585488d9b234d471432662864cc6301054f48429e909b2355230a31d2a3a520194891c4419521331dc19c3b90608315c8542c1dc1dc650229197a2360be5e956a294a13d5dc13abb86e09f156ba8d553c0cb4854506a8c64a9520104298c63384f86c87123c4b04a9923545f5dc28e648d91aaa7a8634c51c0e232850a3603b85f2a450a3617a558820ca1428d89e90832423050a96258f214717ca324446c918236c99231c408793e2756d1dc8d1a6a784f85585189d1122857717c47a861ce9f8e62424f42b4509b214b0d34f4790c90d51a69691b2554714b21e08db063ca8e6793608f8c6648739962f40c69c95b27a05f106918e736408317c4f8c65e8d550c1163f9a652a1214a2f417a3084da9611f355591e43545286a8bd46c8e83689d47c950a109b09493a2f53d0a15647909d050a1e9691d25418f1ccad484cf0a51aa34417a355432662f8528bd05e8d950c1c53317c1e42f52112d770949960a532c6893e13d1e44a9aa1292a44848da865ea9e9182123c93a2b40208be32952294cb39c0be5e817d6f2660a184a2f9160550e61d45f59c95146559ea2520252208ca90a160bea395207723ca11211294cc2f54b0a311d25427e5e8b7886a7e318ae25212a2b4631fd4710b0a1899a8ed18c69194a21a50c24a4a5674cc24a9692951c4cc55c7748cd504353f4b4332135514b792a908b3859d2d2553342c52405f67d7750d232acd7
private lemma k_a_33 : ClosedState 0 238 (0x83000c000000002000000000000000000, 0x7c8070000258000082000000000000000) := k 9 16 0x7638841038946319221ae09f9ae99a7a0d74cc266cf82f87f11d0672447105f2254f13f35d2110420414a488d71c41771943586d17c8928c20c42835c851063792a5481b49902c8410c49112a68812a548a335c5294205510f544a399e47c3645484089995648821e9099e2647312912112ab68d27a81529e8ba25410b48491a664a4ab123266135194a91213c49f35c12e85818d211b2488852943d4264950678e72446bb1205d54ca58950911ae1296cc1312a388264a592235ca9545092b433c13f2728f81022f94e2758318c26c3499e848928478918919253658318cd701aa6ba669a90909e9595842664e49b212358a349411e67a3a0f23551f4ec0a933d1d0236a18b2284d919e06b33c5393614e0feb68d28489d86b2462a69091d35c0478b26c94606ca6e5190a5295a14a07d0692a51f04133d0906b15348c12aa1842c91ab22eabba66909ae074aa659ccf14e8e9566481c469a5a156908b681466c851a52a18c634d0905481d8359aa678d94249103b88f4a447c2528792518d8909f15627e9492523e85843c85a5aa18122aa90f18c0ba4f80ec4f8ba07732ca34a49995202150f174a3a526989280e22d89727c21427e9092353c831212455542d450968a9a429491f4742ac13ea1a520ab47c242518518ab4a41e4a750c63051a8e69a1252854cd3054a4a21a24a4453d12a9685484f441020a9e999232ac34c4f91e90a160a921a3282a43b12123c9f36412d152508ba0a91846b028a2093ea182a4d312e04ba8643c8b0528ca548821e553032820cab184a948d214a4d700389122848b12e9493350c0794cca519e69a420911a2b684b8a30104915b48d18c142a38cf34d0906b9234844f4061584194cb54c0415fc712ad214a428d1f18929ca93d4bd
private lemma k_a_34 : ClosedState 0 238 (0x83000c0000000a0000000000000000000, 0x7c8070000000002082000000000000000) := k 9 17 0x3545c8b54ac8eabe1112b29b99e11d32427a9580fcc947494abe07e07e9499eb586385ca5609e27a35a4e85804f594c70b13245c94e07e59c5c8c942c3240af3c51123a969250408ba9499e9d81529ba3a1620470f2528a936412a2955f354bb0b10b119424e5da1a1092ecd532436467809a448d942c424cf2a425242d3b24e0650920491a5591e47487e0f21d29d93f19ca701e5590e449c8e9920348f2af94a5d98e1e232422c469d25c8c616a02accf14e849922e45aa560d90c717253abe93824e648b552d0b0ad15e15e216a58638af4f4790a70af33c649d215e4aac64180c7214cf0fc0d65383d52121a6782140f2c7a721ea2e52125a67b66198162a699205d8c74853d1994a55f0338638a2134a72ac21e5885890f1721f99eb5849c172e08425388e99e9d8648d90528d75ac19ea28d759d2d0c74fd0b09090f3d403e19ca90692ac589922161ea67848486a1633ca9006916c41294230912421f81e4a91322794e0e65598e08e992294c705498e11222c43cf523ab88220651b2354214c700654a8a0a54346a92a5d84684a4cf192908b12e46310b06ba1633cc7093ac20a539c859b2050a4227a8eabe63825a54a3a67884927354bb09090b33c4dcc92c433c64819442c6d33c64a42192589722163646a96a042a42434cf14f42cab14c14eaf8428559ea678568ab15264833c64a425c8b520d4302ac0aa244395dcc1a424354f02ac7359c15a638b115ebb82ce4dc5795a2c52160cf511124a15d1929a89682788f5dc53ca1b1eac8369ea909720b18a61cc06b14d7f2ce0f2b198e29e0851b2c18c664a4e0c653c648938cf1929097201f2ac58c318319522865598e6ba160a49712c631ace1615d457a6a13d0b942c9aa222a287a5a2ee162b385c81a47932266d630b92bd25272939294ec1ea8890d0b11729683c85c9629292951d33
private lemma k_a_35 : ClosedState 0 238 (0x83000c000000080020000000000000000, 0x7c8070000000022082000000000000000) := k 9 16 0x2849915205714a2a8692b448caf0294711e42e82382146d116208528691942ba423a4bd0f50234a917a6b8820992ac568d2638194638d760c2f463a425c8038b06689722724244292331ca30b1946172a385c9ce998224551929e93a1291631292829394335cc704e44fc550791a4f531c2428799656815cb1a4e23456cb28fa12760c03e58d271acd7057294bd07a9a25a81f45198e1ea31c6495a0c71a431cd704b5270e4a52f41920f95e0a52f4b548c10950cbd1522d54708f05e8ad424c939cd9015a038fe001d5f69c23235470ad0d38464687f4ac0ad1fc5aa3a49408c212b395e9582b46b12d17425a1ec183894510f3d45c856812121acc872a79452bc53c649729aa6616a01cd212b45e98e2d4f5022c6d484b950ccf0c9045896a18b182e59d07911634863a8a918ab49c242af87493d58c0f51f43998e18e5ca4e3f818e3f85d1a42869193307aa460412f4ab49d2102e59922ce923404d1e47d17213d5ec0f2348b958c27a7a86386489e1247d0bd2e52349ca929c0a758cbd02c8252969e223c3909a05d1d2bc8428f15041f5611d415c8914e5e82b463325270bd24e29e29e5e8c94842f4a32e412324e484c92a41e4435270285294f41c449d4552d2d03a8ae07608513c1ac1719455b3e28a26a425e82523f8891b4b935d0b
private lemma k_a_36 : ClosedState 0 238 (0x83000c020000080000000000000000000, 0x7c80700000000220a2000000000000000) := k 9 18 0xa395232885a2218e868036a3b120f21e29e84ed3d1391e2a395227a2129b8feaf90b49409e99e15258a6e434650a731d1d01fd672a4248f108790b2c41166b88e5953d4a40c1a9e5d89635c0468895647912c26e53d8316c05b60c1e58b53c6b8fe07153c2d8c613b13c8b08c1165886ba16298294282b5876a784a54f03c0152b58760797642d4f26e2d89b9160549b242d2d12d1ac15a6c8bb06ca5a4e53d1e4085952bfab61ea17619c3f8ad9169e81056b06756d4553c57c6ca6e908458bb2c4230158072a406b2a48b3640a51c54f0548e21d97619b3e06b896af80821c44a8ce5da9e10929d3b007c6b03c47f0ce09896af813d26aaf9763386b8194f51ae908f11fd4f0a74ec230908f12c42becb8948f142c130b629b260a915e9e896962091194294c70569ae27a2c4a90c397f35d0b4b415aa39e21591e50918c0fe0feb89494b414726ecf98f4e4968d60f14b49c8424c71e2ac8f20948ca9c8f12c42358d2303f86b35c2fead83fa9e9a81fc359ae85848488aa215234535042cc706b2aca902795210207d2a5291fcb10a38268aa8597a6b89b94f26a0ce678222a89569d95e0770a925d83294530af0d9156085154a910f2227a854859c6f0ee6c9aea8848c8d10233c538244b10af2ec6b06b9522bc770a912237a6a19a6615f1ac8582a4b10b136406b2a4b106f00ca27952588d91acf52123e81627aa4a21e8e92218e12511a6c95a0b6a52969392c45e94a9d856816cc71565481fd2907f10452820857c6b0b6638c92a4d91770a90e29d95f07107a912264489523583c48e9671f42a4891223180c43c47d0aa918fe589ae0558aa588789b209b9871c4d90712c5232bca3
private lemma k_a_37 : ClosedState 0 238 (0x83000c000000280200000000000000000, 0x7c80700200000220a2000000000000000) := k 6 10 0x34414a3d4055644f514a4e8565371e4d12c41121f49d0550751125295a1120b6859726382353b0d615c2763889ea4e2a4b1049c752e41d4a542cbd
private lemma k_a_38 : ClosedState 0 238 (0x83000c000000080200000000000000000, 0x7c80700200002220a2000000000000000) := k 9 24 0x3a8b10dd83e846234bd1720380f4a505e9625ca1601106d011ae208922448b92ec14aac80fcc727a2e82f4753a42e4b129c364588a705ea123d42301948914e4884247497a2c47d1740a9224911bc6b0264134892f53d35c27642ca5055079294ad15614717437812135d0b19e448a70942124eca512135cd92f45c41f44897a33cb1094a4212117a31ca73a4b900f2dd83e25821242ca38ba075044b194a448b908c04b08d5f21653808c2a8ba35976a185d869058a220750a21949114aa58174910ca279120748d65e8b11f433c4ec688cf2c4b903e8aa3440b151c5d14a0da19e3e8558678c642c890940ba529b25e852c3f024407d4f11c139121565084649cbb01872be20a166b81046d33d2109099e7497209092908d5f061d2135d0b31d4314c0aa9d81ae1981d8578d69d863544711270d70a51722a833cb10adb30a71762e56542c174358d72342b4244529762bc0f2364d113b33cb11d205c97642cc74857305650914aaf90b0174d92b45582946329cc707a9a21ea679620cf3a419e35d99484b950c7312d02a89d14a9e811ca905d0da50857ca5152539b20b11e4d12ec1b41f44f0368711091f452b3e2388f0474f514a9e90b49c67c13ca74ec2a4224bb0a542c15a1f44b0ce121224528858fa03545d0e21b49115e448448b11f45689603a8748fa2e876338568579122db3e112162484748fa2b44f11c3c41f4488338a183e0381d84e9386ca762bc6b0f511d1f45294e1181548f0af4a41acd904891e284bb07d29c331210c62341b2448b11ac858a65e88e94302e86ca122428e94e42d5f26e05e91207f224a50fa1181123885d8ad1fc858461d85686323d9f12105097629c9104e53d29c24e27aaf94e5d94a1998e0969212ecc7029d290a19452ec9498e9088212d2f4b12e523
private lemma k_a_39 : ClosedState 0 238 (0x83000c000000280000000000000000000, 0x7c80700200000222a2000000000000000) := k 9 18 0x11c6311e2d82a29a8af0c4b113a12922403118d830318e21cc06231873094276388738febaa6642c9d03bb060f50e42e45110299812d0358b294b067a8af49cd901024ea7652a165a82b87d0772041dc194294222578a54d44b457a9a3e8814ec25a99808f0853b49d513d49d09694a03e9634a5273d4d902a9ea2bc05560cf515e9b8f2589a230a10d35c24a9da4e99854849c49d3b4e41dca94cc09d4d4550488b94d46554439d472c423c09da1239a6e568478ad2a42244695e6c8938911728599212232412211d3b0f51ac10a3e8de4e8224429b20f23641c53b02246b11e6c89d35c5508902d8b21e4379b25281acd91ccad02e8318fa2b4d903782446305a3e8ad3643901045b14a9d92313b2466c852a1644952060d3b3d403688e9d8b685912044a667a93a5c98e08f1c41f41f45c91e245270488fa548178288d61d418e2be8684cc7d4952724403ba4e2e89d8c61c80f2afa4e2b94a06f011d371ad2349caf3640710f29d89d8174530238c6cf87212d49c57364a50478ea5ca165e83247f0d6051042cb82457526a4e5490122c399f16c6cc2458709167c3b1dc234514911ac3fab62a20c611d9b07a8aa2453950c09c2f43b18eb189a854a4608f31c0ca2aa8a48831c8929431cb957c18e4482ce868ee08e0ac8f2445ca169381e25292a0a62122949511e648ac846811a558e23585c84e017a4e318eeaf85ca166883447108f2e4c71ccbb
private lemma k_a_40 : ClosedState 0 238 (0x83000c000200080000200000000000000, 0x7c80700200002222a2000000000000000) := k 8 15 0x18e9688d01ea4aa224744a48d0feaf85ca169583b82543b07f09d2523bb7606627ab58d6afa4e1354841672ac1aa7a8b957d5121695806b5456b2ac2844a8515491424886c831d514d48e9ea2425cabe938145b315624249d514fd7303489491d57c73a121ce31c64848836902748689625c80e22599e11d4d42b69091d5655f07392a11a1aa1e42a81f91a4a8d611d57c8f5acf506a92a10f0630feddabe39ca70a652a860fe0f230e57c7f0c6538424a11724780eca516202a87e19c235bb57c85828a7aabe49c6b2842123f94e6c8a0809a2494e23cc715f156b090d32417542403f1c40347f5655b25425a4449511e9e9aa048abe03b18c95162ac9a29185c8908a7a52c78678d939c03b15ea8a9e0ea4a52748c24e528b983f8272c4b942d33
private lemma k_a_41 : ClosedState 0 238 (0x83000c000200080000002000000000000, 0x7c80700200002222a2200000000000000) := k 9 16 0x2f4235ed21212af8a292d21204497a908255414259f53c0209561fb3e055b3e1f95d60ccd861cd513d07c3060f91234477010b5159926ab597367c3b08eae64d41d2a29355841242f4e92b2a48468a29220d92947a9122d62d63b92a9eabe9383a4638e712d04f51d242d99af59c2124e46707ecf8760388412f46a8c92944849111c890710e912919e638e72244749092a05c8e2488484910710f25286922411d2421f9221aa5292a2384a8d9a9612a2424880bc239122543f9eacf87607819c1a4128c198707c470cdace10921e5eb3e1d912036956238348765c8949230348912245ca4214b2252d5dc4b08eaa20aa948156238ac95165cc3b064740b5876a7a52cda4693a861721eaa885c8545672867aaee0a1951224484953d404f03d212e54f19f2fe2b219b0ed4f085585730cd92b2245385e9222e50b49d3302669192967c4b45306487e2391204680613d6643b48c8e92a14a0f21a48d01fa464749102895227424684884a3a488272af9ea51451c18e2447f1e5092940bd57c6b1a4891232160248f248869224389a208912d1fcb12e42311d0d20850ec770858ee11c246474910a3a8642ca50d21d84248ea8642c1f224122077174a54f4a70389625c8962660d51b20f81413659729cc760c4ccbd044a7a3a52901fcc7112ae89caa227a5252903f89c8692243898e6cabe0954342244a94a2e50b49d63
private lemma k_a_42 : ClosedState 0 238 (0x83000c000200080000000000000000000, 0x7c80700200002222a2202000000000000) := k 9 16 0xae15e05523d7719c3f81ad2124a7384a49a896a3806487e5c8e20b62be4a8b949c3b09609602483c92a528b949c3b19c0fe938434a2a4e488af1ac1c45482f42b85b49c2665e8d53d4550570748ba2d97247a460588e70ec7f1471ac134388a10528b910b6ec470548720692f4216018ea238b600fca921652855172cf8764481e4470964682241122ea8a093b8609d8300c04ec18ae2d829c9100c4a79520d293912cf8763b8099aee5fc0707c710939a23243446c9ea2a82d8d205b1dc0d1124891422a800e44892389221ea1543327aa66468d6007911c3f0d2cf8761dc89056cc197b57cc70ab3246aa4e05d35eaf84715f2b6064abe1f9122e43b58c7f48c2301541b11203c25a9e49c08103c690691120fe5c88217a06d204b93a421a49c0f2546704349092d60c2581e49c8f027a12009ead95522447a7a254f515457c7392235821e2a8693d42a2a78672bc1ea4fc0af5dcb98cea7a42494e7015923c3bb0693922031c649029091e5ca160953d40f508c7f2e5474cc53
private lemma k_a_43 : ClosedState 0 238 (0x83000c000000080000000000000000000, 0x7c80700202002222a2000000000000000) := k 8 13 0x10a7aa423064fc9397b0ac2520bd1629485ea7a11ad605c9ce9099e318648d1057c688c92e52b0648c72445ca4e8589299e03a87f1a4738c6192858678d510b31c33cb11093246b05706896231c648d6298488c918e6ba863981273249129c0892a4484912f42441ac88992345512c431c10a5e8b92244e868962948504c902a83e242648c735c4943f82f5211047497285a461220d25e8c90d714e1ae4ecc71929e84890b0ad0b500433c33c530b91ae318d214e2bd3948441047b061a12f4688d60bd3d41fcb90c935c630bd12124a6784082f46b0c6939114ec3304e8b520402e319221fc732c43245e8aca4626a9d8344b117a7a82c4679a22f4af04289d324d725533
private lemma k_a_44 : ClosedState 0 238 (0x83000c000002000008000000100000000, 0x7c8070000000082082000000000000000) := k 8 17 0x93922424ad1332a4c71962126485483182187350c25aac8468a13d53302ed43266cf9065c8204912d42444487d13608d1164080aa24a124482128f8f5234912b41767a9092844749396a04604b29c2245f18ca531c1090fc26c674440ce4888947cc9048abe544112204ad1527a88d923474cb48426a958958c90e754c50c99a6a9091d07aa6688832c50d4f28a90895891895a86b6a5a25a93a161492124e523095a12a989182e4569ce48cf524e99a3e11d2aa638ad0d3a3e4ccb905692322c911925399a2563c4a782368ea723c4730b90cd3d473a8605086211133c64ab25c888856d3504366cc19ce12b54454aa67a9274cc4740994b4889ea668c948cb1023a9091b50c53ca2a665c88f89091f53c4851d08fa4229e99972091164b533426c5689b93311133c34e91a3e6698e122474244cd324e901784750c57c33464b16958630859a232527057032d8915d2317ca3
private lemma k_a_45 : ClosedState 0 238 (0x83000c000002800000000000100000000, 0x7c807000000008208a000000000000000) := k 8 15 0x4185f0cd0cd1723a8811cc04497295812222485056398399069f83e0e9294668ce1c8116265775149d8a297705f1095dd4927634814a458974a49997a39c14357c7385b4cd0cf27246d1d15f23e7ab663981e23388fa364885685899e2e666916073334995dc0fa25a4599a0314cc9f9229da6a2561764194309e92950c99a760575ec45a46045a469e95157d270908788915149d94a0a9a3e32d3513b4449699a0811cc4b8668cf22cb942c6300fc6918b062a98c61d206d18cbd19a918122188c611133439cf54cc18d231ac1ac244308c60851161783f12c0dc5081f86b2f466a4e4184ed430e721615112c2453b54c4ed4318c972342444b85bc6ab6e066958e60811ac33885864a5619c730338971a4334e718d4303f0c7972ac892a7649d33043133032521194308661b83f20c9b
private lemma k_a_46 : ClosedState 0 238 (0x83000c000002000100000000100000000, 0x7c807000000088208a000000000000000) := k 9 21 0x85943106c1828667c8b18c0d25d85d82a89163c0f09b33c831432663581a44095a324734840a557c8515f3d4a304da3a74817260c4289a858b108b0d72129184c87116b49d1f0ad1ae2950b31c23aa184b4f5172dd807c8360ccf15c0622355d0911d4052188da0b11c41722c4268e718c46a8623e50c47d3b0c748d270b9122858e606d0999670fc299225d8bd00c918cbb17a1f89967c93a5614359d3f0cf93f015837244630fc1226392b14c1ae5289290818eaba46518e920c4e48d86aa4e18e242858bb1626b848451a8609d88e5483886d1529e94964427a27ae0890b3aa18a359c2ec58891946b99ea28615228521146848d6172216638d50913249b09096f42c5489e8528b112ac880c2c48922659d50c18e2f521162b98256858cf50c07e01a10c712f52367c519162f82c4710bb0831165e8c949c0b885e88e228e24186b2a40b11b45499e3249b2bc16a1d215cc71aaa880bd4843f35c28cb942c085a669697a58831c5c9029492e0bd47c2bccf05caa60a92a2a995f4a46dc35c93b3a8584d85790618ccf4842f452885a76474e909112e0da2a23c49112e398548865889d94515f063086a98286514d724ecea161920c6a999e09faa631a3e9082bccf25425a2a46d15127248962dd8bd885a6648c35c12e5e8cb4a48f8cf4844744d9d212225cb11ac6f
private lemma k_a_47 : ClosedState 0 238 (0x83000c000012000000000000100000000, 0x7c807000000088218a000000000000000) := k 8 15 0x2446312a398488d602a82f54c731166781541f8a60c21444449183a88d6245508b0fc1642f1cc0752444d8fa3595e09b0732647d0549362548104da3613635817a158a318c1ae57951564668e91f415219aa894640854431236399220118aa164cd17a0ec8b1bc0650c40e750c6346c1362a84d8d63a9220d626c1423589b1b406b1d4cd122398368e24682e418a760e6b58398a612a248254508e61ac1274accd1924db1e08d124712041bc3882bc7a92a284cf0af344093a569a972669162f8408236c790224417c3186b8454d40e61c52b3d4b915a6680760fc7111a22ccd16a6883a88d2f497
private lemma k_a_48 : ClosedState 0 238 (0x83000c000002000000000000100000000, 0x7c807000001088218a000000000000000) := k 9 18 0xb50b52b42d4638318418814b49fada23e9d9273340374cccb03b20c0c715a20c310aa9992d334909ae27602b4c716aa88676853326c2d40bd28d2d29417a192908952944da4e0b54840d290832c994b56d096a5647d3b08f89a21527334334938284c70c69225e8584673252104accd2652d35c48422c354851423781022699a106518be5c8ea0834740e2688a92bc1544196a3244e41cc41a660be26642483116958445394740ea39c5f1910999722b4631cc26add8de0be45a3613209b26454aa2056aa2aa82d45f4ac814b4cd03787347c8885148ea6a4a51b07309933454a5a0cd46c31c56a3a9c9d214f2b6638afa562de64c1cd3716b0555594d57b47c136318a08e68daa6030a52544b9045a5a39ccd0568a131c2348e92b2e45a9eaa183a84a84d4b924411a5c8af20c17c57936a784882453520c2ce568de7aa669086682bd2b20c12d236ca86690d5acc71921225aa863599e18e08e0be5c92208d0e4a106a81735c1d4408ce01fa561090fc631024887517c284af254244e90530a935c1c4328046638cf15c1645f18c1945110248819c1b4691025494212b2f42b42b45731c8d027a1f9226b82b828565094308ce025039544910da16718c2187316b49d2b1434fc5f12311a2a4af25419231c91054a8a509d2418b9923018cd148d59048a469e84a419d9f0a542c204cf50c142cf89e89492b157504122d0a860c69eb3e5ea4690850ccf18e749160812a405698e35d510c2418a10324630a24182f4572b53d0af3a49102b4c70ad1429e8ae468d609110a5680550b2d2abe4690606350cad82c8188c6af86b842850a8655c830c61061542143981890624815a3892231abe42cc715c2440c614318c750e6488638244c755c8348c5f28cbb
private lemma k_a_49 : ClosedState 0 238 (0x200083000c000002000000020000000000000, 0x7c8070000000082082000000100000000) := k 8 15 0x17635c5f04ea9293ae60b1042dc7124a70dc5242753d49c42c324544bb15c379aeaf81768491b05e8be1bc235dd4310917a9b822417c3f9220448be5d87f12c214d703383486f2a43705691d2f52706719217a19c2b9766b9062e61221226b83785d94e1e2274d399f01dc72e6af8cb99f50c9b8c61512ec1625d8c956c1541c41b8188aa5d8649124785a82d4f50c42c4bd17c3f946bd87615f4f42ec335115442de55c9b95257811f55caf3441ae5799223e66a7207365c26aa8b261575444f46aa3eb58a895750c9da5a15735cf116f13b47c2ed294252b
private lemma k_a_50 : ClosedState 0 238 (0x83000c000002000000020000000000000, 0x20007c8070000000082082000000100000000) := k 9 20 0x9e85387f08d7b57d2701889eaae16b4f40ccbb012a7a2ec5716b09aad646d8f11d5f49c212ab8cf47cc70334cf2bc17a8f89491b05da3ab391f2bc0969e82b53d33468a4eb585eabe958668d70968d742c12e3ea6a2a83387d05da3e4884a88f80d7244bb19a4a84493b3452b08f922638ae1444caa206701a215c9513aa8a56b597631d2709699a19249cd742c7104896231c25456833d1f24a638cb19c1421692b0c70c70542ec4e84e9a82c52b27e888ae19a0ae8f90b25c8d1cc15aaf82526b92757c2c4e74fc2f41cd5f4dc25242d2712512e1ae49d5f2169faf60ad56c789091294fd3b10b4ac2ec38846856aa2bd80e42398e26a4f494af64ad2711f0204c74a49d1629d849ccd42c73b060ae0574d52712712715c73aa224e24e56c7880c46307d1223784443123d5f1cea89620495273c53b47d7328c25a67840a5227627a0cf215514749112b0c70853251d24e4d831d2d0bb05a8aa0852b45aaa210a2d52d33c2c4bd48423a2ed6b49c0448bd4852957d1b3d41212b46494e23a11d5ac9daa25884b51d04314d545210214c947456d3546ccf02a240a5a9592142ccd06494e1ce0b5a42acab64f4bb0518484891bcc705f2420894844b2f52942543111058a4a19a15e4e8b147d350929355fc112334c74e4043274c735d27058a560c71929d93625a04d15a325594ac215273342a42144789d9271a455c831542424291154433431c390c74d488a5a0ad3346493a6ba1603b5442d4d117a0479623887f11b1214e42c42c45f4ad3511b50ccd13504e99a16234535154af39d33
private lemma k_a_51 : ClosedState 0 238 (0x83000c000002804000000000000000000, 0x7c8070000000082082020000100000000) := k 7 13 0x9d1cc196398560be0c20f510a0a869124204348863993608b27617c0da958ce2191a06e1762f46711e25c0bb2b4648d20bb1493246913b32d731cc17a4b88b00b23eb6e02a32db31cc33465a769a86493642d5305d8a49923483e97aa18458324691cc1a468c0b83f19c47b7612719d8348c63
private lemma k_a_52 : ClosedState 0 238 (0x83000c000002004000400000000000000, 0x7c8070000000882082020000100000000) := k 7 12 0x1286d0cd1a2578cb1921220471cc35c570be3184fc8f1163881a4369423448d2ec4ac9682bc3ea423084584dab27883a411244b10148689ea0a86909988628c710150ad1a4630578ad33c649364e805e8ce0992226d2712d2a26b81944309095a32c693350b04908e962192908f12123680923185346c15c9724489
private lemma k_a_53 : ClosedState 0 238 (0x83000c000002004000000000000000000, 0x7c8070000000882082420000100000000) := k 9 20 0xe61f93d244c916a8e89a81c4850d26484896a6683c52b0e626c16a338ad085325b509da6623aa9a3e0e626c2ce3789b2144188b5940da3e88b03243f0992bccd07d2a478aa20882a4af1920a89926695a9e88605209091f2bc56aea2a92d0648b53342d4f50548de234af54439039883334106b389984b455236a89654d420d112bc658c20690da4185790a2040d23980d23388518c859061a23a48b0941026b8af21207315c1cc1c439ae61480251c4470cf22c15c911cc3f0cf205a103188595b35c504d51a291b1a308194830a923440817c3f15e218234711062b832817c1222fa562b88d1cc0550b21c40fc2c8e64888117c630e407e688d7047c730fcd5185510468e204888d50c73018c91164830910338af094830888bd48c8b67c3f0489062142ce246da98928420c429526b8cf154244ad4f4bb00650e45523c5f06d05ea86116918be06d1f404aa1b763788619e06f12e999530fc22c378712f4244cb18c0de5784b90205da6a7891a17632c07e31a364883e85d99e458e607d23c4d84580e69985924454803d2bc488de3e88b11a1282045f116218378aeeb82e11e26d8314cb10bb047006e1682b46c47072348a11cc06f0298de26d3933caf0a13245a8fa02895e2d5330d11925d821264942033976334512bc550152b4830cd0b53d40ce16a998630470e239ace3a4690c92848108121219a5786a9762126490a0690911d21545f0a1b762b9762c48b2743d4039b1e6488e6b80a85a8d2031b3e36818cbb0689768d9220424490da10914a248648da0a835c6d122328c65d8b51cc4440bd14aa19762c59f22c2d49b0fc1840fc7313640867867822cd11ae5d8b50913243f1545f01149911a3986d0919762d44d8d25785e84da222049704306d0860b118c730fc4c8324430c915e3988e19e418578c926c17a9988d85ea861922f53318c0c61f82bdb711c4d8e60d754c2f54320d671bc89
private lemma k_a_54 : ClosedState 0 238 (0x83000c000002200000000000000000000, 0x7c8070000000086082020000100000000) := k 9 15 0x7f11e10a5288486d0c62142b86f16a1252226484dd2524e63a7a4e88e83445ca4e7a88e99622206232c5e8aa1ae334ad4f40ad5f46f0b91329aa5258829457018c5708e9092935c15135c731510a64780e22398e27214a2453d252bd97360d270d713d2528491d50c214568428e62520e64f4c91fd2b2ec266a88638cb16a94820c3794214a428378c715e66847c550e618cc916a4e81c4a88aa0cd1ea2f43118c15c17c578e617a37a5608f0af544272aba3e668909272f48b2c415f50c570a108511c2f98e2be15757c510194910a135cc715c142638244c755c5f20c0ad214570189121275ec572de9982b4d708eaf8c60710da2b8368be4797608f9ea0a821450af6648cb1fd2302d4d1192938a90c716a32c60c74a460c61cc814a41bc1bcad09f836ab62b81d41882a038885334472b46305688e3798e08918cc916a4e82226691624a9493d04953924ec58f147c157246b09294d4525274cc15c17c2b8c6c19629d811cc70c7284324bd02448531c5e86487888131c4782f52d2663a81893a9d80aa2f8ea0224ad11cc719242a4e5280be3a97a242649721620c61bc20c7509588e3f90a12d12d48c750fe6599a8581f48f9112c44e8448b519a0b2444b13446581c4b12f4e7
private lemma k_a_55 : ClosedState 0 238 (0x200083000c000012000000000000000000000, 0x7c8070000000286082020000100000000) := k 7 13 0x4086684e0d123448a560bb234236189223181545f14e0be2bccd05f3448b0cb0c915c7f010239af69091b0158de0de1fc4304e88e29c7304c10c0ae2bcbb12d334648969a2398668fe95849d0b07a86211a0ae568711347301548d8564891e19232c7f18dbb09b8c784619a0492f4235dc5f05d88b11c23444822c4e9ea284710248524c8be3981844b02b03a80e4888b18c8f01199a32c32d5f1fd9f1210bd83e48832c631fd83
private lemma k_a_56 : ClosedState 0 238 (0x83000c000012000000000000000000000, 0x20007c8070000000286082020000100000000) := k 9 17 0x46d1f21607d07d17c1222a8ea478068a6a2a8ea1b4af0ae458660959362f83a8810268fa0fa32819a3e89b1547504c8f60c13b4e52b054a424953f02f53d47c4ed8712117a9f9161ea29e9a8f11214dc19a35dbb4fd7b0669ce1220ad3d48e862bb89ca9e8d8c61114e44a49c8a7a7eb7835dbb08932424246d1d1391e29d8d76c44e5851442569c89a93946c11a23e1f8533340408562c922234cb192908e91f426e9089ba722222161ae10b334648669aa429fab2045a6a1214d46302e4cd1964892123426a908e2a883346b9211e295850a4e8582d45f0a982f12d2724fd2b17c0de3e8a666a3e14f4e49683c48ea6a4e51f27667ae6398678d10cd1a29593f09d0cd1a29588b3d41766b8d12840713352139c19e9683252b01cd8f4ac0e6c798333cafb3e02715322ccf1292f54f04baa66ba420c94accf867a9e8d853c1bcd719a9085ca5285866c0fe9ea56b5a4e21836833d874842424f4cd1351353348e99e13a689ea12723a9e90b2f427a19a3d4cf17a909ce31818c8f12e06488101f55733c5e9161022449b17c3789775c1702042b23c0ea47916198a6a18c78488929ae5484848fa9e13f3345783259b2d2909255642d26688da427aa6a2b20484888e61fccd4ac6b9eaa8808889a95ab266855d5112124abb890a9e6b92742c2564d45504d15e3a842d2b13525a3a9252e40c45d89a92209a99b23c3989a0fccd15ea78968122568b212d544814844ac4ad83444929ea67888833c648b949455478a3e9a82e52509b1614d52942c525274ec22446846831902668bd08108923412266848aaa08d9ea66a569a9431cc0650be15c3354c184488a918c8f0cf19a13559c258733d47f39d33
private lemma k_a_57 : ClosedState 0 238 (0x83000c000002000000000000000000000, 0x7c8070000010286082020000100000000) := k 9 16 0xa511f08f8de528af0a515e0491210a2e43e94e02154520c4594a5d8222a888ea361432152d07525210a4d54f0a190aa2a425c82e4591525799e14f484042a2290a9e26647c95a764746310223a5e9920a91922422b4549220c229c4886795a2a49b474c70938ae0ad0ad5653339c26ad386f48c4f432495a121511553354c0aa9186584d55554445a4225627ab69454b42424291f49d0b09c95126a9181eaa8a66a9827a91a66246057376aca7e0d293a6a27e11625c4d022c2495a2e557214091136648b553caca229090d0638e21845542b52b20420c4ac4311626cb94b50b1d413693841a461234cc10691a3e9c84288d899a3e378998e604e54f47c4d11121483136648bc89983f8974ac6baa223e1028d811f204f513473aa226647d694d411c20c48a664f5392125680551cc37aa2998649060714cc235512a4039a72998fa6895e4e83489109d11a2641535e5990c24898e09d444c909132c22214d4fc9aab20cb2154548414488822d2b2e52d12349d0b0730488e61584f52125a177236a993f063a7e9da6a49c6300650c4915452b09911d244c7196468398e71fd1f0b907342c514514e71fc1329583a84187f24420c512b449cc918c15c0fe3188360c3d48f893a164ec3331c1365151b1b53329c14f4d4c71351395ec4b56b2be95814e9c82a90b4b51f2363988e8288859029684584788b4b4564f504ad512e4e748425690864a3a2ca9aa36a1804c8912e45a9ea8890d4ac1d4428a88af53c102245353d52104858f0710e623d8b54409d0e67aafa9aa3e29a8da660d24340e28e91f4240c722d4313547c95a422568d8204488be0c60b917c0b51d48114c2b1512362191e2422ba2b4c905f2048312b1fd8311d04187347d330b5aa290ace11b08b484610248ea2349108daa21529084e0b9484958555214d43909b11b244c90cd5333ccd
private lemma k_a_58 : ClosedState 0 238 (0x83000c080000000200000000000000000, 0x7c8070000002082082000000000000000) := k 9 16 0x10b21e21615e3885791a9d82b6d98668d81369585ca8ed9826c1f3362590b0910235771ce9b826c378ba8d86615e15e4688e823aa8a5a4947526d3b2163981392444e97658866825851d711bc279621b751ca585f2ec9b03a84e2da2f851c9596231c9b2165383468e99629c2c42e4a7058a3a658be1764d95231ac612119a5c83c44684a89e378172278de9595e2f41220ba538c758c03d23cb115207d015922479620b11724885c8b253819a588b9244a96ec244102588bd29c4f17c2540fc0946f11e3a8848850afa5651c83109244b918e4d8c605d0f532c4d96204e1bcaf03185646f11a4a8ac826d591bd712c4136379352e407526c6f2bdbb057ab20572c4538588b90546dc1321e853cb11723aaf60af3c57309d3504d8cb2c41367395e378663981369a8ea05891a13623c754d41505096209b0fcaf1522e807392a2a415234254548ba578958af26c4f14d530a28e92044682044689e06d13a3482044b214e91210c38961d52d3349b12123c1ea8e91b0488be0388e84e0a209a3788f11b0f504d1445084e02214c1712c3649126c284a72c411a668a10a1017dbb1bc9a9d225a484cd2e4c707a9421721427a91e04b2e4a72f41524d84084f013c9b152409d21425897214718cf52ed430879421ea4748d0ea0bb2042865384a46526c4f0a109baee96839a1e7488688492113409a3a94e23a4848f334b91210e64742e46687e1241cc564b911d22266936007e4946d2855905f53cb92ecb10066849422c4bb2f4d3
private lemma k_a_59 : ClosedState 0 238 (0x83000c280000020000000000000000000, 0x7c8070000002082282000000000000000) := k 7 11 0x9d12a7a84e8ea0d60f2484a12040f23a89911a11b1e44ac6f0772349d02642d1dca111b0de5495e1590138ee2052b0491112041fc771d41dc9133412d1dc57a3612d1dc888ca06639a3a5884b48511121a46c0e686a5a668999294845881fd3513a12d46c8ea8a07f0b60fe1ba5628e8e99a0814b46696206150c2ceac94f4cd211b44844886f2a4b9
private lemma k_a_60 : ClosedState 0 238 (0x20000083000c080000020000000000000000000, 0x7c8070200002082282000000000000000) := k 8 15 0x5f0751fc5349a8ba18f31ca989091b216bc89a822748b112d12d14206f4b45d096aee4dc4f4840da5d8912c55904b54746c85a8a0534b144486ac651429c18c1029588f12c18c832e41d4b115a96886828e6ca7228e96ac614e2e54546c4b44b54f484cd02c42e5b354d350cdb1e0c6a3a5a1592aad984b49b96f5649ab0607511a5daee2f64d55348407f334334909620ea5da56889253d408db661984358154c9511b21a548a990d0a98e69092b03d5530b9565211214448d8da07d0f219952bd810636aa629e3d49528a9a95e0ba22243d2d0ad4a53b
private lemma k_a_61 : ClosedState 0 238 (0x2000000083000c080000020000000000000000000, 0x2000007c8070200002082282000000000000000) := k 7 12 0x10b03f8a91bc40a4210b3a490a9e10b4855909c8a39454d51b0c7aa2137544d948453c21a408a92e413a1cc6315258815a908ea204c74b4cd1210d2066a36b292d21425a9580f86f06692146c969720ea5d8ad18ce74742d651c9aa5a0751026382981e55521e408952c42a6505510ad4a4b90319621d4bb48418c2c4bc95a2425ca3a7a89b84b4a8b1e9581227aa1e4b51d12b42d3b
private lemma k_a_62 : ClosedState 0 238 (0x83000c080000020000000000000000000, 0x202000007c8070200002082282000000000000000) := k 9 20 0xea969250b14a53b11b0545a31dc2765398e9e821292abeaca6e22212531d1b032abe878788d382e437046cbb0350dc3f17c19aa88eecfad60461ea05c950f53642185c82724887e5d84317c53b0610b13c13c0b117d9f01381086910c5f09ec190b71c070b2b4e73afe17215a07d1ce038861383346495a2a40d28491d2ec2ec371dc01f5c72c40707c6f01f33e282c583d58b0a61a42313d5f0db8d910d23a5d89693917c122a889ec1878a16b3a5615a13a21e4248e95a2a4c705ad0f3d4b11729b89685da521521ea24a8492d2ec3f094aa21521229cada378544f51c318b3061183e2781f8b699f0dc252a8804240a5a4a56d17c23a2da96866a360f8ded1813c4a5090494e51d04f46c2128e82542f83e8d9cebda8e0bb12d2527390b09ba3a11171c075ec638be1295ac9b90b1dd4f18c0d38be5d8ad18c5eca3852d090af03a95ec9ace57c1f0a58a5a725d896972d3a5642c18321e9e8172568bb57c5445458359c1f0af85f0fe5d894972d3a560c917209e5d8c6a3859c78a5685ac64184240a256a3a4953b1b70af1620986dcad09a95a244131b43b89089cade24ab1826a568911b40ad15ec08424a82605784e568eedd815a2e55f2eedd8afb2e27a3609158c42461477144ac86c4514853709b94e0738de205452e41ea4a96206f11b19a739520c384e6696213546c215092e4c902c68d9ce3d48e96202f84a738f52e4750484c912b334d9048ae212143c5892a7a8929ce568c608e99a31cad0cd2425c85946d06f11d25436ace579060fe2144683687f2c446caf12105f0331fcb10368be57b0608f07d0721fc6f162548b915e14212523a9d8a12a4564b915e2781a4a902f9524a82bc4f0214692a4284b115e2f8644a91724784e02a51b13c2318d8332425421e959472e48314d53
private lemma k_a_63 : ClosedState 0 238 (0x83000c080200000000000000000000000, 0x7c80700000020a2282000000000000000) := k 8 12 0x10a25446860c34d6b09c04ea66699122144b1dc2b41b20ba9086b2b48d05e95e2b49503a81191a638a29212e458c0be9590f34d0909991a2566995e5083d4848ea2049d20c2340be408408b18a61d241ab21d2a794215106351d1b28a0ad48458972488508a784854f0e65691a0630c25c9627a817251c8dac64684695207511a69942848fe13a1ea50c85a422668f80951d458a72a391f4741023a45d03aa8647cf52121333d45c84ccf52123a8bd102568a9079274c7060d333d446d091dc8f
private lemma k_a_64 : ClosedState 0 238 (0x83000c080000000000000000000000000, 0x7c80700002020a2282000000000000000) := k 9 16 0x468a992a2983d4bd84682a49513d5314c6f026a4c8e24a8b386d095132132198ee468e607654c0f15ac6b0a69584883b0a69980cd8f019a6e13a46d8f60c30619854d9d0911529c83b2243c4a116c5dca5826a168669b82d644896958d63b81d41caa61dc2d40da8e83799a2d5b70a793747454d392644ea36399a61220921ea2790d23405a274550ad0b212108e7a9451546f1673660f54848689e46a6a01e122275b509d122ae88687e6983789a8e204f54c8d0d30b92441bc9d065d5339c8d05c3b813a489351c40a13c56b06f0ea2a9a613360c4f4a884ea52a991ab380da4686908692a4846f05d14213c2381ea9afe9581594cc78aa63781bc9d09d0789331646f4d47112902e44f4849ca6a252a891a8f90603a8c709611a8626a066066bf87747c04d55c8faa69582eea989e47c1222bd3d11d3356308c8d1590b53350b0a38c619a14951c0ed435dc4b0525472c63188319c1d440821e148ea2053708146c730508ee19a2846b15326e398668b913a3a895809c7712b20c5b234af0999ea19a3a96a08eaa609112a248669329b9431cc1222353714317b4dc94a3a3596269812c7700ad2457b1ac33ac6318122568c6399965381471749123a5484c87d0811327a822239932204cd2d424447403d47050a9e56c5d02f8c614c093a40e625a538a947409903c5b51ccd2e431c0f2484ad1422e818c2f07114e0f8c18b6bb83181f0b60cd2b44849482b52150c6987618302baee57d7b30e56823e4887f1742d4cd04c1daa630600e9a81729ab0619369d5347c67c29815a9091d71c0750cc753c0f03a4a108f99a4e972266242a784e8a18fe6396a2f82e54f09099abb80cd2e57b0ec0312d69095a29cc750c2664255347c7320c8f
private lemma k_a_65 : ClosedState 0 238 (0x83008c000000000000000000000000000, 0x7c8070080002082082000000000000000) := k 9 19 0xe20d93345e88603791a152648bd3642e46485c8c91bc9d20c1622e4648864d80b112c6d0b909682746cb118c1623a8e66684082a4790492740ca58c3f0a9254370a9172172a98b63185349e9620b92c4578923999208d01fc4d84631846c84a8e4cc8d2e40a24c95a668848cd09599a1355dd1f048431565332e4164af0652a4c90790a190a46810c6907491a2643f03718ca92f483006912c494856d0631062b4a900ea1e91e2e291818c5d1ccb13348b29c09f9322c4b90a52d4d105683615e2b4750449b2091a8e5391f2e413a3895e4c858c75023c45ada564aa9354e496a460888e24d5511528f8488244590911d56d0aa8ea7aa425881388889aa722da0ea7aa4247cb1234cd09199a23a4d828e3a94e47cb900734fd594849199a23e9d96208e936318b0a765489e82144786f09c198b223a6895e64818c7d15e24211a8489095e6c8494f515e5897a51817d2902a51f224ad0488ea1220c6569ea0ee5296203a9ea334b1090a6e15a244f514a3782c48fac63f94602f4a94a48925c1ea588135244569ea588fe091045a36668a52c45e91a1621622b44a477064ac63f8c6063244a30518c62462f8b65494e65809486e329527a82a48911a1292660c6918fe8d96215f0fca5047ca8a4204daa29091f53cb907f14127a90813a48aa22a51f1412729184f55f495090a393d0fc2a22e48d095aa240824229c3b93646846d2b2058318c05c94e24a518c61dc8d5351d3244243b86712113f2456d06711603b82b08c234835b40ed5f0fc01c4235b52322c3303485f3d4488c654809fa9e118ce17c83146a197a07e25207323452a8a57826ca108d14346c8699209b1d4a50690538d22bc8d2f509364bb
private lemma k_a_66 : ClosedState 0 238 (0x283000c000000000000080000000000000, 0x7c80f0080002082082000000000000000) := k 7 15 0x528cd28c1fc2769992135c9b3240909ae4d9921022940669e835c478c612127648d2d27e1983a946528939aa4598e23e29407515ca528ccb2b40ea6b4990d70d534c9703a87f34c63820c750852749910d324a30c926cb90d30909a66689381b2928aca42998b0a4e649362763241d44b49d33419a284312e4a30a532cb1
private lemma k_a_67 : ClosedState 0 238 (0x283000c000000000000000002000000000, 0x7c80f0080002082082080000000000000) := k 9 16 0x7d1420a52c623811ca98ea3982c69ea4e9195a19a5c81983c46382e0bd4849386646847c9085c9e2a98c613b5dc334638563986680c64c99a354b916a0392145297a418073164a51aa5a8748039a563fa22588d55642564c99a5c9a628a0ad244246639322425899a6594e0ad1742f414a5e8d520ca723c2e45689995306612154c833346a8242568a70b906712729c5caeeb18c609fa762ce2195a0270d21985363c03329cc90348c656aee9998e0811dc274c90909921670948c6bba666395a6b93624a0ea17c63aee0d90c6648b14cc332174d51620d51e458a4a18e9082754b43491011226d5531a908821a67481027485d19c39855c5e8d548cb191616357c7f0530c7266319369394a14225218ca51211620c72f46a95a1624e91e16705319ca38479623553326c1425294322cd702044129422c1a2ac8d71fc0b26b8d123cb10909a6749725d84a52d0b947c1a6398b916a588d517a023a5a668d70731722d4b10959ae5e82e9aac7878894a5a26692834cb148414e41819a958832e45e9a60864db1e0781a632c3b59caa85ea1a26605899a3194e0a2a666b9a695834c65ac60f22c53349410653a3ea38748296eba8a4eca50568ea21a14e9591f264cd15c97
private lemma k_a_68 : ClosedState 0 238 (0x283000c000000000000000080000000000, 0x7c80f0080002082082080002000000000) := k 9 16 0x21a3a94603a82e475484cd28cad012222475334c70910e628cb929c2b2638b92ec1221064b4cd19656821a5199a5a8c1824e6391629c24e2d88528ccd0a307334ce92e49905184b4a311653820ca7224b9047824e2e88d2ec8b2844c9ae5e81d48b04ed5501e9b2238b688f9254ec0bcbfa4e35c8b31c276518a732c242af8478ea6495a0f225c25a9393b28c25a5183a4a31969d8459ae3a8890a191624e4194e5e85149daf25240731d4a7af20f120c20c915149daaa08328d2b2d40772ee2f94f2f42569093d4a457c26ab090d1d40c66397a08b2f463a521a610d60c3652918c142638d91a63a820c45a52434bd6341b23246317a95a4e1270a2b52d18ee24212ad18c62420c74858312d1d420446a523f8318a1a4249c8b35cbb0831761061ae1a65d8a722c4b88217a17a9d8948ada5a93842ab2518908bd26a7497252829413a96822c4795a275271e435c5292a5d811a568fe0792946b9166382d4a525cd5
private lemma k_a_69 : ClosedState 0 238 (0x8000000283000c000000000000000000000000000, 0x7c80f0080002082082080082000000000) := k 6 12 0x6b9b25152505ea8a95804d9351d425c4d90a669724c84a93b01e4a5254d71725e82763689d2e4b14b42768881a65ca564352d05ca224d51f4fc51417a34ca32e4f1
private lemma k_a_70 : ClosedState 0 238 (0x8000000000283000c000000000000000000000000000, 0x800000007c80f0080002082082080082000000000) := k 7 11 0x2520529762f55d29a0a517a5da8a0a74ec1460ba5ead2548a09b25152512b25286a4e2c606694e19d114ac5142f42ed455ad294fc26c5184d831c9b146568bb3646585c831c6695a28649ca29766c8919965285d8cd13d444659623021760ee0a2b8e03b025cd2729428cb906391623cd72f521
private lemma k_a_71 : ClosedState 0 238 (0x283000c000000000000000000000000000, 0x800800000007c80f0080002082082080082000000000) := k 9 18 0x2395a172264698c725c3541924188b2a41222e47f2c4bb0908b12e4324cd29c2e42c4d7092854a66638a194e9d8568324b135c324bb3649b02395a0669622a4d318e4b8418d503b8d51924188b2a41723f9625d8929271110ad1dccd08113224e494ad1726386b83b82f9021d4d51925d9360cd4ac4ad3b066866866b1a7e47ca769c19224e5d83243bace6b93609b61c5ad3f29c3f853d332421210b58313524a9d84ac9b19634826cad14e2ec75051a4e47c9289182753524a9392160c8106497604d49cb9055096aea3a854c81554cd0cd19223cd72c42b42ec58a4e1626b8b9034cbb49c1a636465976a284d88f35d290a314e2e41dc2c65d93607758ca311e9380f2999366bb060ea11f5e49495a0c928cb90d72a53b294116214a3017c3b90a518bf8a308917c4eca722c0ea518a723ca51ae5e814a5d8bd5d42ec2a6638c926d3d09b52cd569c2709ea221229a8b186c8a70ad31c5c9360b926c5397614a2e4a349426a588e94a427a63886983019433b466b93628c2941ae5d8c726c5249294e0a52eca358cb98a685da92b7a6614a35c5552321aa182ed0d0a297292a961354a426c6ba229da5a07714e31d8d04944594e1251dca32b41a44d906b1829420c9b0c599b1dca359c08114a2e5494b454533031c9b4b492a7ab18c68528b117c33a965d813326d3b2929a852533434c949c2ec5c80d92b4549366386b9761ae5cb060d724e5d8b94a429c26c810d72e41ae2f9765882245f05f20c0312948b31c49ca314e5e82eaaea662229e811f0c583445353252100832f4bb5140be152638b128d3b29413224e5298e4d8569210d32c4b93c577
private lemma k_a_72 : ClosedState 0 238 (0x83000c000000000800002000000000000, 0x27c80f0080002082082000000000000000) := k 6 10 0x4889a4c8d52b45e83322c09e4889e85b49c13417cbd02c51d49cb786619a359165384845397a1112c413a4285b3243c45397abd857c890a70a7274c903687d2e4bd31ca3
private lemma k_a_73 : ClosedState 0 238 (0x83000c000000200000002000000000000, 0x27c80f0080002082882000000000000000) := k 8 14 0x4286ca4e14342493abe11d42499a7610209d3346b95a1225d84889290a5c8ea1522b42b57b06684e35cc72340851dc4498e18e47c49c18e2ba866c87f2b405b254449ae32412a2f82b47935c64af604689115cad11d08e4498e14949cb7893ac61ae32435cb197331d5f1dcbb0c71921fc0d160d2923e448214c72744597252826631d271dc2545f031d09244176938a9294d902f9160fa4a94e5e82746c94e11f6443346b84e98e12d33468a56c182c696927334e92e45e93215208eac693a92196266bbaa213b4e493861d3b24ee59161110a88625c85e9e29686480893c55f2ecd719a9c8b7a4295888892814e2f8d771c070cd47cd902fa4249cbd5ecb1
private lemma k_a_74 : ClosedState 0 238 (0x83000c000000800000002000000000000, 0x27c80f0080002282882000000000000000) := k 8 15 0x9d80f246c9091a5298e1220ad3d4849524d47708d896066a72a988d83b15a19a63932325631fc5dc6b0d923a11a25412a49c7f0ee4886c8e6848b9084a2247c17494834633aee8483384aa123d55f12149cd901852117447414957c770a4abe3fa4e3c98e08d19ccb2941ea4885d11f11f5d44453d254d503391224207919c3ba124697a5d89a84d4732b42427a8cd32c5c84844844aa123487a8fa03ebae0b9725e82b41f92a1f412a3c85c8fa0463f91a0fa4ec938b60963289a96f00fa11abe46ac60c72ba9ea4e1994a01ac3a8a558ca19762f53d3548b011a3489214a234675ec11a13d534cc2e46389484888b1a4132638bd5148d0948372e44848d97aa18960638ad4e48dabe0ba0329926399a3a48d1090892f46a84684497a0ad00c9908ca958c0fc0d93245761cbb82ed830364a517a5db4627a1492645e846bdabe18e13d1a57758c4353349c83
private lemma k_a_75 : ClosedState 0 238 (0x83000c000000000000002000000000000, 0x27c80f0080002a82882000000000000000) := k 9 18 0x8499a8f932066aca4c84486c89d2646a88e568bd0b109e54c2a4a98294dbb3eb7866a3eb18474b117c0b117d9f0f147d3b32c2940ea2863994a212174bd94f3544707311232c344b104494a9480b432912091224a91625e8be24e2042f48d01e88e286448b92944e98e0911d2346112338c700c224392f40358d22045f18e4899202d97150c79095042842b06a18f2d1810a1db3e03b2f52704a4d950c999ae0690c40c48512a02eb064489507c2baf622c958ce08509981f5ecd1aee34614f6249ab4e1f9522364ac48429e908f23a42350c0fd2717c4a449d3d26624e4cca7b6e0af952b1a563b94a0673640ec4f40f4231dc2ee4898e5e8119aa568528c9274830468813542044695a0d72241b2168a92341e48d8b924446c952c41b2a19330a4849d3d1e495ac653da703c88b53c9581713658729ea193375c0951066ca864cdbf15c2a40b908c832e26482c69695250cd751c12a1e418eb583cb46cf87613d1b24891120c2140f24488567c12131c8935c27a36491222418460f522442858d55292514d906bcc70dd98eb19a34e46e5214f47757ca51fcbb
private lemma k_a_76 : ClosedState 0 238 (0x83000c000000000000000000000000000, 0x27c80f0080002082082002000000000000) := k 7 12 0x7f57cad0d9015b6e3585684b5572c4330568b11b71ad6308c2c45f32c2a4448044d70911322496229447c56c0471543347c0cb0cc491acb10ad066962a89b245824e6c97a4195e0fe2bc54808d15cad1526c87f29424ec88908528f54ec8e99607d15abd83889b95a4599a04e8e249cd12e4b108d10913d20c4f4ad49c3d41244f12124e458911325897a5180cd22cb128c8f
private theorem closed_a : ClosedState 0 238 (0x83000c000000000000000000000000000, 0x7c8070000000000000000000000000000) :=
  (br 61 (br 83 (br 49 k_a_0 (br 63 k_a_1 k_a_2)) (br 84 (br 23 k_a_3 (br 30 k_a_4 (br 51 k_a_5 (br 65 k_a_6 k_a_7)))) (br 94 k_a_8 (br 85 k_a_9 (br 87 k_a_10 (br 88 k_a_11 k_a_12)))))) (br 67 (br 103 (br 120 k_a_13 (br 132 k_a_14 k_a_15)) (br 115 k_a_16 (br 133 (br 120 k_a_17 (br 144 k_a_18 k_a_19)) (br 145 (br 101 k_a_20 (br 102 k_a_21 (br 104 k_a_22 k_a_23))) (br 157 k_a_24 (br 163 (br 94 k_a_25 (br 84 k_a_26 k_a_27)) k_a_28)))))) (br 73 (br 87 k_a_29 (br 90 k_a_30 (br 88 k_a_31 (br 93 k_a_32 k_a_33)))) (br 79 (br 77 k_a_34 (br 65 k_a_35 (br 101 k_a_36 (br 69 (br 81 k_a_37 k_a_38) (br 81 k_a_39 (br 93 (br 57 k_a_40 (br 49 k_a_41 k_a_42)) k_a_43)))))) (br 85 (br 32 (br 63 k_a_44 (br 83 k_a_45 (br 68 k_a_46 (br 88 k_a_47 k_a_48)))) (br 53 (br 145 k_a_49 k_a_50) (br 74 (br 83 k_a_51 (br 58 k_a_52 k_a_53)) (br 81 k_a_54 (br 88 (br 145 k_a_55 k_a_56) k_a_57))))) (br 103 (br 69 k_a_58 (br 77 (br 105 k_a_59 (br 153 k_a_60 (br 161 k_a_61 k_a_62))) (br 93 k_a_63 k_a_64))) (br 115 k_a_65 (br 133 (br 55 k_a_66 (br 37 k_a_67 (br 43 k_a_68 (br 163 k_a_69 (br 175 k_a_70 k_a_71))))) (br 49 (br 71 k_a_72 (br 81 k_a_73 (br 83 k_a_74 k_a_75))) k_a_76)))))))))

private lemma k_b_0 : ClosedState 0 238 (0x103000c040000240000000000000000000, 0xfc8070000000000000000000000000000) := k 7 14 0x2564c4598ad04dc5122468821cd14b405695641ac2a1a4e0af3444ca220b709c94961537254306558c7594132498215510a214a68b0a9e8558598ca141292c290a12652aba04ed31272b28fa15a499ea14128e9382c96e96a3e0833242ac26420cab4ac6495e0ab1c4ad06f102599b20b20ae906648c72ac4b4b904a95656a160f50440ea4285b8c959447cf51840f62a26a4850eab2895144a7
private lemma k_b_1 : ClosedState 0 238 (0x8000103000c000000240000000000000000000, 0xfc8070040000000000000000000000000) := k 7 11 0x49c468d5129136528a083aa4a282494811a21b214220c7f12742cab07727a47caf3244ac4ac8111210b1e4418ee24c13d4450b08314e4683b9366483b849c771264389b3440a88e21645710e559ae5d8438af0788611dc49821c790a5136428f52240b243851204649aa10a09351cbb02ac951ea938c1a4a9e858422440b0612d52c993d43d4af4a4d72dc27c0832152923e5288590d05949421612a8a648948bb35cb9
private lemma k_b_2 : ClosedState 0 238 (0x103000c000000240000000000000000000, 0x80000fc8070040000000000000000000000000) := k 9 19 0x26c25a4352727c07156c9ba4e2346a84d94a9491f14124a1270c66c848a165581dcd92bcc907b08d39c39d2907d075294d909d87a94d50c86a4e1429b82952702f8a55740e235d435152309f4b4d907aa7639c7788d47c091224389b28595603a8ee6a95a0ca07d1dc991aa5398e10e0e22352312306ba4a95abe09127c0ee528f531c0790d6a48572142923c8ee6a873848942648d749c252a390b43cbb050449d434a4889ea129095450254f10423b8930438f22be28a5289b2142ec309ea44843851204d50af8a221c5799207921449c49d512ec14d604a109592757c9b9ea2bd2935cb705783927c17c47c470ca52827c150288919069485ba3e738a131c24a176738af1442b65d90b50cc902dcaf4a45d9ae5c86a84f8d52b439c10210e1bc7712685814440889215473540934b494a1628e4f9a235cbb00fa3790b1761c93e25247ca509493e27647ce7142638d72e41ea94851d294ac4a527011cf10c23b8930318871e413e2890a3d48904adad21c2ec63204d5085a8a6396e029d3b06ca8a8593757c57a4a13b36485a4e09da724455b073906a692547cc903c96e0e74a45d9a213b39c5b98e14a13e689b259ace050a4a568142d0844492ac25155f1066484a50b13e14727d833546b97609b6b429a3e89b1e41442143bb064482ec9b0bb254c91470b59474dc24a7a96928e9590f4a4d72dc1065289285097647cc90a11766b9720792dc1ce948bb34424e4f9b259a9602893e6884e51f24a2162169588599112292b0a10b16549d6150cc905108521c57828e95a522520c290a3d541252b584a88551d2721e6b96e16e0558a736491165284250264a513638816e52b0e88855942968a394d0a0aca3d56107a8a549c85a520b3b4250a4a25a87a866382dd2d09f11a688bb2cd3d
private lemma k_b_3 : ClosedState 0 238 (0x103400c040000040000000000000000000, 0xfc8070000000200000000000000000000) := k 7 13 0x12b00aa8e418ad15e0ad1fc344c70939062565784198e2b4d909da4e4440a2939112cc49caf4f4ab0992825949689893714488815d144378c63f818c991525582647f24c59a3e11225e93897844a3e445974f4b70ad0568b91fc11a4198e8f855851c672dc57a7a7383063f83ca72978a896f0830792cd6527a9585b80c6598b95245255d27a9782dd6527a9592d43c15a638370ab16624cb704e4675b48d47ccf
private lemma k_b_4 : ClosedState 0 238 (0x103000c040000040000000000000000000, 0xfcc070000000200000000000000000000) := k 9 15 0x5b43bc878691d49685585985b8ab55c156409b28f91b21ea689584452b2bc1029693d2b4087a223c8894f415d0b2dc25a4f4ad39c05ba2228a7a434c96544f42ac8f8bc98114468a9a0890b1a3e42d3d21aa88ab8ab86e16603e5ec13544b08c20679361dcb715a2cc811a2c290a21a11f32486a8215e25643d1f2169682569390f58452403aae9790442ba3c8e2888598af3453d0d914e434276344d923e4353102dd4721eae9494b421e49d61024d0f584710b315e6880350e2558a7106318b311c2bc734453d69415e2c89e90d1841b2598c72058529428e878548388d154c26c0ce3c8992dd1104b21e1562a4c942d2b1411a214a2a69894155c12a2ccb74444453947c39c2cc2ae248c71842a44c8e2a08639614ec85a4e11f2ac6782468584b02ba2287aa610a21e35c575bcb70204ab1c40833645495633c6505989951c3a90f294c7026432a8e7384c839214b9053c64d57124444d94ac48cd72bd2d0288c62a41923d8444d91a2558a931c20c2a4cf2cc01c18e1089a5c814e638b351c04b1ecc71668781563196641807411324a512d085a622629192d4440af47cd1051325391d40af1c400bc271e4b743c2106304264a221274f5c51430289929894967485574124184390878d72dc5c8af6a4156598af0841dcaf84187d2ac0ee2795e2e4c90185311a23e85588d95e148678a70611a2428af2e4750d923e0931363c88590227a0498a22ba3e6496e16e598af25433c14e739722cc11f2229e992558caa68438e714125a288558d102bd232ac64a62524d900ea145914c52b12b4b4cf43565
private lemma k_b_5 : ClosedState 0 238 (0x8000103000c000000044000000000000000000, 0xfc8070040000200000000000000000000) := k 7 10 0x21a7a21e0869eb2a042a8a21ea6a164f4370859562164d9aa09127c24c9182568590d514ab35c09343c48a9a0b748c48c24d0f42ca3a8a6a97611f4e457c24443a3e42d3d055ad25c41762dd1b5354510b1760bb29c8fa9a6a9920a92ecb3
private lemma k_b_6 : ClosedState 0 238 (0x8000103000c000000040000020000000000000, 0xfc8070040000204000000000000000000) := k 7 14 0x5249f09b1430a748c69096a8a43c851231dcd50428af2acd715d10b4f450c2b5a10558bb0ad5cc73246af8be90d20c2a4af494584074568859562225daba176a69aa17642c216558af176128879254f5453241ec5d89e90b24c216508e750c0c64d8bb03890b26c930ab176919aa0f62ec42c949266b96e13e05d84aa2820c59494c90bb35cb9
private lemma k_b_7 : ClosedState 0 238 (0x8000103000c000000040000000000000000000, 0xfc8070040000204000020000000000000) := k 9 15 0x4d81b9061b426c22224a7a47cab026c3a869494a11025684f41eccf2a420c8d2bcc90309061dc9e8134890448ce10d26c85144250c91022161a212a8a24818c3b8a721419e35d4912456a1e085846216234830d51a2318920d4912ec13618c26c1a4bb50c8910206d6b415432652d453d529059152204bb35c09b65c371766481ec630810c91f4568a124ccf2dc1b427c579a20a393642c830a39ea07224a6483d96e12aa6678419ae5c8444f50d502724a56d2a2ae92d3541295b48d1367a99e5984d8136418a7144494812a420cad3240fe92885808a498da929ae216021574a68fa07f47cb310b26cd50691920b343c6488a07d2cc4d9aa6796e0d121434487086a560e481064a4a05b42d4e4a4aba494d52442924b45290a054aba5355b2566aa1e5d8f2018c5996e2e50f33c46cae887a7a6482aecba166b8624b712957c17241a161060ad29c55aae0539062ad570dc0925d84f4938ee578b924414241847d971cea99231fcc904d8ab1b40af20c3daae6483d9722ecd7014d27a42d970dcab15e649b2928544cf06903c8fa4983c9660f22d249c4a55d25a369365b89f885ac20929562dd0b23eae94d3240224591023481b8eeae842d1f53491131256879766a84984689b11f06ca52b693d25a689660a94a42e60d894aa62cccf07b35cb709491128e679727a84195d2a2062d8320d4733c176688cf1ae9481c4bb0bb74c06eab92d65d0b0af1666c839d1b064af629646ccf0931b34b473976a38224b707aa564c4cf0d996615e499a225a6ba520cf65c1526a8cf2ec284ab93b324324b942c2bc599b21285b825a678d72ec68a1e0af34498a520570bc1c4c4859861685614953d5144f
private lemma k_b_8 : ClosedState 0 238 (0x400000103000c000000040000000000000000000, 0x80000fc8070040000200000000000000000000) := k 9 16 0x14e1342156712723e10624956125284ad04444454723e87888a1614718d2b33c18c49db7011c3b90a9592757c47c833246b97609221650c531060348c621e4189223cbb04d8739061450d4448c612558c97184a90912b4c70109120532246109b2841632246312667894892a164acd7008e4d8c6429925b849c24d670926485499e19e5b95e1522cc324bb04390f0925d8b309b2bc751511322d2525c512911f142b49511d421e3451f252a681aeab86e0af9925d86496e00e8d21cccf2cd0f1b2b290a05309b2164996e0438c64f98e18e057859575910c6926b0a22244c94944dc9584f81d49b11a6796611f15311111aa3a1e678d72ec15246847cb314e6783193e639ea008c630c3abe5d9120692dc7396611157c9b31c0f62ec5794e2a641992528f21292be1ea58c9f3440ad42c88a560959562b50b15f4ec30649a6e928498429255f49ba3e6488780f55acab49c87ac6038952bd83a87a8258d255892992b18c60a9093ad64e4ab1ce378c950cc706d06914c1a46308f90a14244525324494d72dc6b02223a93e6888791f2a651409b4ad110439de8f9272ac08362451d39144a915a64821824e9882169892b595111441a4439426496e2cc95
private lemma k_b_9 : ClosedState 0 238 (0x20000000103000c000000040000000000000000000, 0x4080000fc8070040000200000000000000000000) := k 9 17 0x5d85b833cb9026c7b116678d52dc5dac6318488a908799e354b71922bc930528b1a8e33cbb0a12e4579060cf2a43241ea3199e35cb9022d6310f24ccf10f10f4a4d71925b849c54cf521a87812463126489761061524995ec88508a9046d4718c1162693e5c85141dc34aa650c6310b0650630ca26a8e4188590f122499762560429722256311f21e4999e07b136449aa324b70831265784a29a236535650d129429a5b8bb35411b57496a9e43419e35cb71922bd8314f64c9302e43d1aec181a8c9172b190607f4a443d0b50dad027cd909b11a11f354b2aba09b594ae9ea4b4cf2cc33c11a6c8cf2bc26cad32442c2724992d0789661372523e9268f84da166a8958d509b10f24d0b35c12b1a56514d1574b4d533cb718312b6cc6b815d535310770d26a8d749428e6a8e73d40ee418c929491064aca3544c55d0c943433c529ea879763c84b423ea688da8a4b4d5046c93abe20d4d21a648939ae5d82ed4d21a0c624c1ea51c8f90e28e4d97625a49d0b35443c5d9ae5b8b325410b27cd109b15e648089136b292d4a48f9aa35cb706496e10c35446cc91410d14a54318c354832ec6b
private lemma k_b_10 : ClosedState 0 238 (0x103000c000000040000000000000000000, 0x204080000fc8070040000200000000000000000000) := k 8 15 0x24e0c624cd5047c810ea4199235cbb05dabe11b07f47c633546b96e11f2dcb305b85b89e538878e70a746d4302a45698e2dc6d0b73c56312d2561728d82dc670b71b478ac618e18e5b8c950c431470879ea638d7024ec19122e4c71a2a48f11250e74e4a0818e8da724b5490913c412531d47031d1b4a42150b57c78a861e2b18c60c609421456a1e06a488e65d829cad052a1628e268e72ec49c354ad04d1ce5498e1ce5c847ca914114e28e5499210f12d42c771ce5d8739720cf1243395ec183b81343b9762e45789224a4b4ad132a98568c917215a294324e72ed4320c12946cd51ae21601a9066a8d743c489761066483451f2765792607a02351d1b10d14f6dc33c538b75240765c932b1818e8da8e42c12770cc98860a751d1b60c2a45cac641829c5781349f58c095532e4731ec87
private lemma k_b_11 : ClosedState 0 238 (0x103008c000200800000000000000000000, 0xfc8070000000040000000000000000000) := k 7 13 0x50c6348c4121c468a1848d431fc03f57d1b26ca502147350c1ac8d28412a43827e4daa29080b76e5532864185489b28c09c1b25445445d54c7f1cd2f15113108756c6ca5e1731954748c2045ca3e648ba852aee4fc25448c8703090e468a916e9782422486b25443810ea196d1a45791a2dc484a946c0d217cb71528f97a03992a284c90a32b411212321cad192a18c60d20d25e89f2a4cb
private lemma k_b_12 : ClosedState 0 238 (0x103000c000202800000002000000000000, 0xfc80f0000000040000000000000000000) := k 7 12 0x216bb84fc20d1b216bb8b757c18ea9a3e112112568b94bc122568b908905e892364ad1723252110404a4581a4490690afa866c8249224582be0543297a3d4492247304f4bd3243d4911d40d224867204950648b907f0fc20c4095a4881fc1d1846b
private lemma k_b_13 : ClosedState 0 238 (0x103000c000200800000002000000000000, 0xfc80f0000002040000000000000000000) := k 9 17 0x5b2543282d8d917416ca303248d1241947a8f2089174830d65e81381d8651e4418a193d0811e2ac8922b4a50250309b24a8105471940b62e84481dc4d174569b208150ccb17a528574a6aa24a4d54bc0bc9464880caafa8a4349536412a6ca8e47c02e8a2a49122b4012875195212241655144112728a43551086aeaa392aa1841847c791123646901a449146a190e4681a465061494a92f421c5656304a5552566c8c72342be0e61e41cc4592abb8248ad21cd915f4a54309795951c94a4e528286ba8869753065185ed5d4bd512526aa46063890a463983990e248348c70909651d41751d4ad4b492a460732241e23992a888f20ca5484f5250488ea0d246a220494f40821e48d12a3497a0e617754c9132cc904488d18409a32d5f2445249680768886112263830a529e9210cb17a978f204d174145244730a2922408978f26584f4978f25e90e2424bcba825648d7528639865902a98f1254a50514772944fd7d0408912944b4ad56458caf943040a924b488ab225ab392a06714529239ae62924455f05e896a1eb3a864fd2f04387714d1d421c7f5d425a4a87f49c4bc2f55f2862b9466aa1615a23e0512545691206921c47c9501051f21c5d2a4d5007a2d86111c8704702e8c24191202867885a1248702d224a503b94a35c951e4bd04b4952a40f244881294d308f822c4921c4d92a6496e1b242c2e29792b57c13d57d270871474f41a55942d63021cbd1b2355430cd89ea8e2dd4304c54d68cbf89e89551c5bac693aee092048912638f11e43240e63381b87eaf83ca4e1aa0fe122225451b2ce8a392760d5925428a5e8529b20ee574d54bc0b94bd4314357c256afa7e90a460ce17b59d2f07f0a51e5472cc9f
private lemma k_b_14 : ClosedState 0 238 (0x103000c000202800000000000000000000, 0xfc80f0000000040000002000000000000) := k 8 13 0xfe2143082a13914357c9391d2a243850d5f1554fd2103f8760fe35a5e24811a458d21fd8115b086a4e21c8d1452dc1aa35812a3488121c1948f1842be11a918d21948b04690233a862189582309faf663d2301d444916244410988d215c9511f21d0b00ca348311242f4850ce858721723645e84a83a97a2945c89201e11cad3bc15a294d904895a1acc70d93247f1cc08586ebbabe47c1cc2f4d74bc1cc2f4d70a2abe4fc1b2af891a4e4bd4304f497abe25ea1a4ec181faa6908822be0d72460693654357c5ba420c92442f4a14bc6b05c8c20b20e47321c83
private lemma k_b_15 : ClosedState 0 238 (0x103000c000200880000000000000000000, 0xfc80f0000002040000002000000000000) := k 8 14 0x1270bd12731d0b01047f08698f66c1b4bc2c6638c942d4312716e0a21d4910bd0f21963287521c1929797228e0b224ece8761ac3d42b622c35ac63c82250d21d5906057757c50d27484584208018092b0a8656c3b03b12c894bc2303c97a31c10e0921aa42b66af82488549c7f1cd230870a38369390d04910a0ba0e61d4872440b2194872040cb0c5291e2434792941e40590ec268ce22ca50f121a48842867019a7a24eadabe1634ac93a16399420338ba1e485097936244650959ea46952698ac83f88f25424e3387303387f49c39ab64ad2f12f02397a3552748cb3
private lemma k_b_16 : ClosedState 0 238 (0x103000c000200800000000000000000000, 0xfc80f00000020c0000002000000000000) := k 9 18 0x50d230408e66489f8649aa2462f52113c32c4b4d51922522f464a420b214a2f4734f45d041a5e03b2049515a0248ea888cb3240e63081cd111e41ccc92f45140c2508914f4514ac9494bc06c3a8214458e65e8f205097a3992a528ae067d5343cafa560861021384a916a3810a2c8951241941945912a13a5e0e651c0763f88d48cd90249120f20e40ca1c8e634d0b32c1d411c7304711a30848451a4601d84f574a6a864b41d42523988f214448a511c11241856858929592347903b1233d40421d90a5482420ec46a46239b25e84d82c813c690d6548a534c1a41523487520c69ab207506c2a43328c23649cd32544941cc2f94a2a41023f82f45d14a418214b914a69ace0ee1025c88f95a2f4a30938b6122204732550b042a5a1525e91f078a5a5242a4bd59c254528194370a234c890ad20434c469722481248909612a2b4815352f3540c26c82088face4f48310f03611a1d43328c041041175531cc146248611224689b057ace54a5e0f20d9b0a3292b1fc0612f54323454a466490e043204788066408fe10a419421ea5681e21d90e2364288d0850491e23485684590648ca51ae3c83b82b82b8f11a46b9065080ba07705d20c611a433a361d819c3b067246218924497a087017c5d2545111a3b82946106234820d2f19c0953d48d0518ee1fc8708712a3495200d619d4757c950fc12a28810c770d64190e409aa04311644835c5d0348875948501a43590e6a9ea54824e3381b9066b82e8951a4a103ca520c21e487294d308106a91b47c09246a224389b324b7
private lemma k_b_17 : ClosedState 0 238 (0x103000c080001800000000000000000000, 0xfc8070000200040000000000000000000) := k 8 13 0xc71752c2348cd4f41741322785c8c91752f175093175215142cc11a9593919c0872bc599a642c9109e8c66480f821d0d2361d8584890d32ce439212e44f4c70940d324c10b0fc65a8a55c4f0ba97827cb8af2225211952505146b20405b0d63687d59c870439721722d88b2dc57817c204872dc5e817d1d2bc93065009a1a4931952f13c02f194478d22bc792cc850f112b2dc12c13b1b4409a65c84997ab3821c409a609489e1742b48724cb703d2f4214b34bcd5
private lemma k_b_18 : ClosedState 0 238 (0x103000c080000800000000000000000000, 0xfc8070000201040000000000000000000) := k 9 19 0x1b909782e46d5044888228430aea0c217718c31c5f10ea28ca2a64bc1664f52b0934dd21040ab212f4849c9268f807857926949ea3540be458ab0a29162ad630ad15e2ac9303c99a264b308f864d2f256a995e15a2bc8720d51021c8b156b18438c1a5e10e87906af87388e83d4ad1722d8368ad15673aa610f23a978878368814bc4f494a6ea9894ac639851c475534bc8790615a1325792626e4ac1ce5c84b95a12255aa6088a6e9d82e881192a988dae6398a982f65ca8e4fd2b21e418568af24d51039cb9514156b7808a8e0ad18c39818c3288e1842e8822364bc3f0992b225aea132b28ea0732bc4bc4446312d20cb9031a6e639ea09110e5c9aab6815abe8ba0558ca6c9920568ab5bcc92b225643ccd58c073892488ad3244bc8111123a43c0ba24a43d31292b793d4bc26297a36b980ad264c74f44448d99ab18e60a3af60b969d632a69584f494aa697906af9360da1121e4bd19217226425625b0658c0438364095a26493017d2f13c3c9664282e44c8da0ab20c4990a6696e05e8cd69d5f23e03112b594751aa9f88785c8cd0875c51f11f2529faa6088a1e05cb0e878729d82e426cad59d2f027d2d44449494a7612956c9f93b47d630aaa421921212ad594ec2fa2e85c9028faa639827a25aae2ee1224389b4bc2f6b3a5602e4ad17a39a3e13695aa618527aa98525a956c15a8781a46b19a258874ac2b45c8398872f53f58c8342c2364c81ac4190a50813c21479284669661112364c83388d8ee0ea2c843421c46afa2e83ca22959425782223aa7615e06d21457a8a95851c5b8da10a1cc02704c850e6d690212231825648902252368444910e6318ba07559c24457a5605d2446321c0811b50f14710b65c4b49da524289595e27a5e0da44456c5d52f21410a4388d194444f53342763a8276888ea2dc3b095abe2a24a52f19c0da408a14b5212e4d3
private lemma k_b_19 : ClosedState 0 238 (0x103000d000000800000000000000000000, 0xfc8070080200040000000000000000000) := k 9 18 0x1266b8a51ce0592940730771a444b4a52829479022c65294594c4310991232ac412b40f60ca2144aa4e5296605924c4f83346509f1e436a6208f1e43681cc6509d92321c4f8f21b52108407313146d4d059554950da2084a8730328e620421c3f11e488908470bba428d83984a81e1631cc474ec4ac34e4aa76048c411cc9550c6322c122294651fcab0910591222842508d08d1de2c877294af32411b21a3d84392320c518f20b605b094570ca03b0fa448a501953143c4193202f082398ce0fc93125095a4a06252a425640793241e4ad1049522c0449ae2946524c7392e0991cc3e946a181d81b44909f1e427c890ab10e3091604c8f223c730fa5189709f0511ec294831230a18e6059575232ac2464f8ab20c06711e4f87b1a4399664283989192f21ca315e9388e0831cc24c7d15a0f621c3e8ad0940c208712619aa63991b29421a07e3183924c4b41cc411ec95016430a7a88817575061421444410a2a8806e1282c88908430a22d2849883098a4a104288b212621c610d21c8418529560e90a1ae0a98e695a760a997319456a5e2768792606ba22434952ac97020c8751ca30158931669d95e7784284f443b5221a4a89583e8ca255451841891a5e82647f11a012157ca517add8e68780363994a64a761322345980ca2c83d2944ca1e03c9365285291a648648a1946146b280f21183291a0313354322c5994a07f1e52548c6306d0e60da1249b92757c0fe1cc4f0829080f60ca45992528f5334ab02502c8f50955f07b17424e4dc6310f24eaf8128634ec136528f5564790a5022ca550d5f2469093e6384bc9b95631c2cc15a428558ca91855aa6a88123104872b408c4a4732ad5f0568b34bc13227cad0652ad5f08d9223340f25280f20753b2952105e49eabe5289924427a4a882027c5d09525084ad15114a1225580890c4792949f31d4318ccb
private lemma k_b_20 : ClosedState 0 238 (0x303000c008000800000000000000000000, 0xfc8071080200040000000000000000000) := k 9 17 0x16c2be9084f44846957ca3b3e2429f91613f26c26c3db861215fc0d188e1a488abe9d804e2fb4e8f94767c1115dcbfb769f91609eb4e12d1f252bdaa61252946483683a87f22c224cb0a51922a47b0690990bd35c04908e88862528f614a65803111ca51a43b9363c82447504fb3e6dd251ad3d003665d75444234c91563a834a9886211f4f461294cd58c5a4047294648c609223c8b0222188328c29d927294294891ec0d215c4ec7b294cb04894a14a4c83242b0c64582b46326c1e47b1740f25681594235a7a2820792940ac4d88f10f24a4c46332424eaf9569d8284ab0792951f055b1608791626cc9079294104ab4ec144c5a7ea981a449067092af93f05eae25548b0bd32c4b49b50d210648ea0991128f850d0f08b32521294cd1cc1d427e524928c6528c902ad7150c9889686484595aaa8ea0f252a4214a2244c83248b112ae8112658eaaa99a918225750d50c91d45eae20891e403f22c4799207d22c4b97a01047522448aea4cae20884ecc9122a281161161588d1d4329920b92b63a9320990eeba856899244d515c03f2464c8bd1d426cc91eca3
private lemma k_b_21 : ClosedState 0 238 (0x303000c000001800000000000000000000, 0xfc8071088200040000000000000000000) := k 8 15 0x27ccb020c7b0812ea12d51c49496902b390e1a751c5148111a979aa5c86b89581464bd9f51c9184a5c81453d24207d0d2a293d3c41b41ec5d2e48508528a242928252209260878616a5452529e84784a49310430a426b818d2f2423e80d641a7a484691940c641841830ace4385c9466a97a0872f44ac1470dcbd1a612821cd30494411b43e97a4297225a24aa1810f65d6118450cf15141452aaa39435d53135428e9593104990a6b82aaa2b066a9025b81a824a9eaa609348c2629192b5d415f5d4631742c290848af292a8a328494a28ca4082769592351428d25354c9
private lemma k_b_22 : ClosedState 0 238 (0x303000c000400800000000000000000000, 0xfc8071088201040000000000000000000) := k 9 15 0x2ca4c84c8a117414735c348ea252528f21421aa172132398c21245d04b4a53c4794bc5d41e46505d2952109683c94a3992a0b202b8ea568991e4184a10968f212b164419320410aca10318c91e4ad1cc4b420c791423e81ec418ca30a087494a2a563e8929420da569725189491108d1943b8788328518834ac4711aa289494926296834849a522953d0470722baa8821c43c5718490a521464bc50c498358931cc1cc694f455d2d3c41062ca32aea21e0f16ad474f48f1e411c9186b9212ac1841cc265233069790601d106328ad12b4b40e45ba4a12b1641ec83514a32e40794f48315107603caba398f60ae1741743ca5e0e6909062383d81b8672c64182acd724cb7035c3eaa22885e4aeb922ea2555133e908724490a1720f20c65c88760c0c6308968f23245192a03eabe248a188225a28651401f11c850c233b4a15b514aeaa2448049194615149299205a4570f60ae1ec2b19718d531cc948f201f55f1843685650a4211a1531d4308495430ac2be328295212b4631462486d03092115c24815b0c4570a521c2542b10f18d531cc21cf111e3c85d42116118409212735c34b3e90b4a2ae24c4ac939aea891200852512a398a30aca14f48b
private lemma k_b_23 : ClosedState 0 238 (0x303000c000000800000000000000000000, 0xfc8071088601040000000000000000000) := k 9 15 0x2aa4892a0fe508cd13d13d1cc1048b07506a815d970dd2f13c14327e1ba5e0ca5f53d1ac54c1aa1faaa514952440ca1d4910670651114f4aa8e61fccd2941844887f284c9041a3e05b07e2487922c2c23994607320424c390128e61020562c8204732462395626491058d2304e318096c7a864bc731fc1563992e28ccb01d4458da1fcc9024c693240894843109919220aa63999a56812463092a560e6215672424384ac8514a050a564a54529a978428958ae222319464c8242368fe2442144b8214750a1205212ac252328a294d4bc9935c11134c750810812658304c5110fc4089918c21400c9912b0c6c1851c94a5618d671ec2041f85b0308b60da42aea11112236828d1f10a1348107f0b631ace438ab9270408592154525a0d6902a3a9a979aa02043f1d4a30a30a34eca1a4a14a0a34ec5b514c9015c2c90aaa896a220b611207318d654b40b630aaa096a8eaa94d214991926697204090a498a104848520cb906109394609a9790a093a562ce9780d6e5816a390a254a105b116529a609790a28c6d1161475541b4b90852944a4ad2240fc2e44a82b41f60c28da721c813541165599207f0da4c82a2a093155417c164614b4b9334b7
private lemma k_b_24 : ClosedState 0 238 (0x80103000c000000800000000000000000000, 0x2fc8071080200040000000000000000000) := k 9 18 0x4ec7b0c1a8e0a9146a3ace43828c870a891a55a5e08125414a254891723f82e81e87b0468b628215d5049caf636906438338931664a95212b2e42c9465b84381231fc6320c9908d0a891a8895613212f07615c8304187649a360fe23a369561554ac044aca3688b504a69373d4b92dc44410a5c8a92dc5296615611216e2a5310c41264c8a904596e075264ab5049088256844803c93264af3341fc46c8b01f8ef4ecab0a90738b74842b49505b8ba3f9162ad530bd92b59cad82a46690ea3814ae69852b409655a7a27a95aa60ad1527381fd252dc55ac641824a548b721c2bc48a6e091354b928c0458da568af3bc23a2b49508d09119525098aba2f6929aa5481045692a07721c519aa5b926272334ac8c284bd412725686557404a0e49514a8e825ec495292a46648222369ea2541f4a307aa5e21c4995e0f528e1892e0af10eba8d51eaa880fa3186b21c73809a3186121c73b4e27a2e8129311e2b2818c27a7a8369aa4390605688311c18c4f21ca306b09f8c611b51d6721c11e9195e49af62ea252262504a3242ae93d23aa8851824d213d41a404721c6d0d2968f53556d2a410e3189e84948d8767a81b4873548305ec6d0f24392613d20c5984188703c9062cc3713124233af61291f443aa242851d0f05d12c04a96334ea988e3192321c8b01107901121c5c8b2324a32dc23a978931560f614a8786d04ed5328e8781cc7b1247901e4730d29e8952244bcb921410e419520a895b044870ad90e24d2f04387d164b728c4b40f624a76579de14613d1a42145192a11b20c06d60c8316645846cb1906548a35dcb702e5651123d811c8b2ad3b49cbd0bd14a132668a303e88d28c1f41e42707d1720fa2e5892a408e348535bf56d2712127a77a763d8208cd02b44904109e48a423353b2465598e044956264ad19215a0ca4c81f4653241a4bd2a4cb
private lemma k_b_25 : ClosedState 0 238 (0x1000103000c000000800000000000000000000, 0x802fc8071080200040000000000000000000) := k 9 18 0x26e2a53b2f493058c959ae9b9272dc1714dcbd39c2a4598075362b092548c7b2e42a45c82e52318c499321320fa2821d449d7f24a918f615e4997a0592e42e42f97a34c2ca5081b440952284f535cb7051d3b2f4e760c1526b8d50b713b34c6b9720355512be95a8e29a87830a4e5e8cb0959272a44ac939a635c2822085188318410a0a08c23685935452a8e2dcd310f35cb908d90f24c04944151cb2a5643cd520c4ec9390f28c01a9321e4590ea51887926428498e72bcbd06323665ace4383d40ce24817c4287915ca11526996e09393b1b4f50792942a6b28499474ec51d2750c10f594855346940da9593b285252f418c7383fa6e26e8799624a2be21e0f21746351c9f15663a7a14a13c286498a304082b849902508a53d4d30a18309313d4a9354b704286d2640850fea39ea5b8a395b028e36a822084ac87184f52766a8508af35cb919114a21c20c598932645340ca2d8c24c47904f04718489020c7d11a308f107309591d21c398b216e4193203d9320412dc85184b901a96e3bca128c07b1f406d11c872b4a307a90e39c5dc0633541a8b64b473ace1f4b720c2a650cd703c59b06d6643b06d0770f41b4833548724ca908d028d9d31ea193b236498e71564b85488d2bcbd02cc93102548d301ccad166408fe65a5e13e1422a4b704dc9791b3d4b734c2940692a43f93e5682847f2ac579961521510425490a06105b90a3c8c48bad294a13f02a6b0b0236a6e15235d5b5b49e9ea5e8204f503d89f1e4a531d21
private lemma k_b_26 : ClosedState 0 238 (0x400000903000c000000800000000000000000000, 0x10802fc8071080200040000000000000000000) := k 8 12 0x11a49cbd1370e659818c6508d1320c215f6ec73294c70889733bc11aa9888ac63182f9465e828cbd14a59a760ca0da2426682a52f32cad02b897aa66b89d812e97a86318e61de5297a0658ca9d9664982c6638c949c9585e8c38ca24e57c242c3ade4784456f2c69b81a5630c663a7610a1a450c2b634906638319921a659a8e0b3152328568489111942ba6e3c52f27c2b410a3983288f51407b1e48512f28c549e25e90e00d21401f1e4851a42842b48535c35c0934bd7b0d754d3715cb7
private lemma k_b_27 : ClosedState 0 238 (0x400800103000c000000800000000000000000000, 0x1080afc8071080200040000000000000000000) := k 7 14 0xb326e2b66392f01e220d5f276458418418d25497a2b623a1ac2eac61833463d86b93650c0723c85d06b35c4fc2e93641a8e4ecc701c8f214a699664f81ad610908e6c585ea5e0c90d6b18b190604a9924589d8d23d46357cab0548ab23c10a558f12f41564799a4382243f8a52ac1a64282f49518c10a348549ae34c1526b8d3764793c4b7
private lemma k_b_28 : ClosedState 0 238 (0x400000103000c000000800000000000000000000, 0x1880afc8071080200040000000000000000000) := k 9 16 0x1842ac78878aa656cd7056aa61922dcab06b96e78b1a0a69ae78a8e1a609cafa2e87954c51d7b097b5625eab8192ad9636ac4bd572856104b4d72dcf14dc284598152b08c25e8308ab2dd2b05905988e0af5e4c915a248234c918423c1165e8c7234699429d8a38b6aa61671e413e2ad790b7585632b69287782e6638bd57ca3ac618e34d57147026c3194aaf8d358caba4a1a696a7611a1fc25acc9854dc2f4f106a4d764c2f25b4571569b82bd8d1570ab17ac69ae1669c8e60bd284f154c16e7883d4d704c99a19248a7255ae631a9da5e1574bc4382f47b16e9b86681fd632ae648ab97a2ccab01063c9de5e9e295a2215608894a55aae0ad0bd124ab009c6118cb757c3c5470e70332625c536a5e8b3185610971662bc2f55105e8ad24c2cc578f6a98e605b84f214bd0cb264648659225586b8cb04d1511e45497a78a5e12f24c092ab951065a8a545731455540e649ad2b0855c930979261455ccaaac2308a204958c325512442bebc98903d98e06357cab58c2f466aa288a7617955cb485ed571894ed2506b146a28a993b03284698ecf89758c58d394442a4569e29ba3a2be0c722255cc9831aa6af8c99de02b4731564d847952af8399dec69921610d2b78a198905d54318c69b3e1430c726c730488892ac4f8c6b7abe023d7930a32aea59c6f423d752ce2585dc6156f1255f2d2ab83c82bd45324e747415d25a928a892d4440ab6a4d723aabaa6059d892a449488b1a648af8bc844ac2a29534753b11d05584954d575ed3715709f0b704aa22648910295113244889255abe15e166528a285e8e6073294ab3253b4ad21
private lemma k_b_29 : ClosedState 0 238 (0x103000c000000800001000000000000000, 0x4010802fc8071080200040000000000000000000) := k 8 13 0x989ce6481251944a9260ca7399254878892942063224a50f11021e206a409522b4d704912d14a14a8d82624a8a2868ae6680b425165254c92dc5643189795920c3d44dcd724c256868104448b643c9309f0512a45b8778a90b71de2b8654bc8321424c9705f08516c43c868f10a923d5922c59407507505f25e1390aba9e20928c22852b4348728cbd03387f0408ea5293e0b756425e348a5214518972f421416e9594a6696602688923454a4624e2cc5245999a28c2f40f64494a13203d22c5994a6685e946918c604dd7722c2a47b58c0ea93906034ac24583e87520d2327cc7
private lemma k_b_30 : ClosedState 0 238 (0x103000c000000800080000000000000000, 0x4010802fc8071080200040001000000000000000) := k 8 15 0x12664813634843cd524a4984a942649520ba106204a914208507a4084c8630931469192b2a4509ae0ad14a4089291b10f0b389ac195f66c1068d90f604a93542340815cc4595a49830942648498850444510ec0896ac6d1251b334b7091895864a764b45b0d5215550c625610a264d30c08b610d1843a90a6a856992ba821e968a2a5651807f54d2d4ac35452a1e256928888a2a4a8d9a609916e5187b35c4ac9d992b385180581fc4289a4c817321454b5a269aa0631fca534c1222145b1466b84943ea2264a5e0423d418425a4452b2927a96e324cd2e418c0fa2d8354411b40ec7a8d54bc2e404d1b43d8966aace4183581d80dc3d06320d9b14324ab38354415646d24c2e44c82b4b913224820c470d524a9584c87d194610d52a4a30c1946192ac9162ea27ea88498c202c8ca5188b2e401f56159425104a9214bd
private lemma k_b_31 : ClosedState 0 238 (0x103000c000000800000000000000000000, 0x4010802fc8071080200040081000000000000000) := k 9 15 0x7f0692a408e0dca935c6a85ecd32e4144488a93242641b401bb2e1da4650c830f65488692e5e8264b706996e5c83e8891725e827cd3023483112b88a20429a65b9320b909f35c832f4a904f9aa34c7f07f1724889e10a152294d31aa09f20c6b82157734cb90418932144b97a0fe2a4c91742e42463d831c750ce2464bc7b083136739720ea01fc49adaa08ea2095a4c857cb901ac1d1b42c9320bda4643c4b41854949cb91390994451b3d4b70a905547d2e4104ad1d4c907b15a15a4c889294cd02f4850844742f46486e9185c82cc9905b3253b5542f431c6485c97a9d81d4888b603a98e2d9320ba91623cb92f52318c048c6335c66992548bd24c2a41b43e8c21722f41ac30b2e11231869aaa1280d6cb86e06d0b65c8a9554d504ca3a1ae08118435b2e1b85343f0549ae4caaa4296e0992e45685c828a8e9522b46503f9432e45ba4a64832820ca916e5c97a73946192028839c7b126b284a11d39c498726495214a2462a4509ae10d06715c1da822364349903b2a4cd08503706b0ceaf87e03f136518470d70a30dc51224144a9354284092519362b4c92dc22428407512489142ac91625c5197a19a1220855d466a6217aad9ea0cd62c2dd270cd4ed2b2cc95
private lemma k_b_32 : ClosedState 0 238 (0x400303000c000200000000000000000000000, 0xfc8070000000840000000000000000000) := k 9 15 0xca5e854d310c74f40a9225715647906305098e3654d0912f4a312d12d59c9e86a8528a9224478ad2f40bd58d675c41465e8b9534870bd19209f65c30e43b46b1816161cbb90e98afe19b19b2fe409596841b22f4c7325431530a9ad2485432929580a34c49e9432f49584e13127a50cbd25621a8e12b21c0bd9b2ba983514a348d5f061cb7b06af86b94b15951c21d5f0aea8e57c4f0529970a38becf90e1266b8c6bd8cd8a294d5c453428ea2959174564795bc2f451420d7760c07662c935cd7b0cc90e1ae278a2849849946c59831dd9359c52417ab8a8a159515214ac3241d87703b3260ee59d8721c0d965c1751c5b93e97857d3100bd60ca34ac98abe58d490a6a6217296a9612f1e42f6a592f21c2b2d1946a38a38b99632ac28cc74f52702458d2c6a99590a515a15ab881e43398e23cbd51c15a5d44106cca3b46b195320d4b0509221465c81fca112f28c5588214758ca9906a6896828da92242853d5251f07316520c0ba9794223c1743c85194a0ee398912f450c8f88f92f1dc2042863c91ea39b210211e25e5083c95a5e82b45484f104ab35c27a3c8d19461222342942f4912240e64494223d4309107954d1f31cef
private lemma k_b_33 : ClosedState 0 238 (0x4000303000c000200000000000000000000000, 0x4000fc8070000000840000000000000000000) := k 9 18 0x478a30a31e427c8905e8ab2241041947924c47828e1c4409aa1aa2a8bd2243c48f0bd20c8702f43285647834c9311e418d212b08149cd519e4d9520e209b2dc7904fcd92ac282534d90208b214d23c791125e8cf5d47508904490e28ca907309fa3e4ac873c45741d56d183554793542ac196908a361423c55aea4295a156112204d5022891b061948931c25e3b9961060ca5497a0e217a3647702a5553c434c638e215527a31a224481d81e9aa2f46c95a05510a6a8d926c25e408d932c87054ca4b4e4392904bd9521c94b8a27a21e11878872c18444d54ac1cc3c55d03995d4f4b4a22214bd1e409b1fc4498e2563bc5252f24e318879270f10f1242ba8046ebaaa4f51125ed390e10627a56810865224bd0aaa422aa78a522e94a1ae19e1cc6bb0a15627c07327c5e8f228d651d4104154286a696e0451a4cf17400d184552f54507515d0892b4bd020c731e25e89787792f50c8fa522e94a508398658ae08f1cc7895a1e25182b877088b521e49b03d2b417421c932a4d50770ae07724ec18146308ee19cbd18c306408baa8a0c26a848d453c4872943440a5594790c22a4d51113c4b70a28d21115348700ae39a564bcef35c58d272ac2243c4d10938e65080aa2ea8a5293e4a847c5d031c31db32956729643808916c5248549c2a4873541522d821c5b294c728c19430885484b9
private lemma k_b_34 : ClosedState 0 238 (0x400000303000c000200000000000000000000000, 0x44000fc8070000000840000000000000000000) := k 8 15 0x9f9560ce0ab4fca59269882b4544951735152f43c0ab16eb9b3e0508d71cc0a2ba94d5cd530cf810cbd6dd730bd196af94d50d0f0cb0c74453f0bb91ea5a420cb294254285671dc51c8f0284950ca5e8cf3c418d2f4872ac18c58d3f0b199f1fd5331d1f0b28172f43255300a94c5652f4a4a8a32827c51c9528a5e82e99e788444bd02851157cd70a9a3e5b956958b28518a792f29ac5828d6327eb095618558c57c21d6318c5198e938142c294a13e10f1dc4394a10f1dc6bb1e6581124f8ab2142141a46bad6127215612a40ea3c8b594d174a10bd18e0a11122e8215311e56b127584a559417a32c8303f8e60851e4958d2b592f47d29
private lemma k_b_35 : ClosedState 0 238 (0x4000000303000c000200000000000000000000000, 0x4044000fc8070000000840000000000000000000) := k 8 15 0x35d676754316713ea482848d0ca01dd4f28e5eb3a16ea48ba16559c08518c5baceb5828e5297a09b35d491429786c81954718c13e5eaceba92a13613f21eb38ee51ca31750ae10633a488ce818567584892f41566ba9243a5618e1b232ca502f4a51521920a2428d906a94a2ac24ca918c294cb53c21c2e231a62afaea4a850c9fabe12b5d54728c0a1294648585310584ab13ea8a56031b72c3a9e5e814a1dd8753c98996ce810ecd83bb1abb84acab35d490b0a56b9a5e91819d1b2a795f59d430b3a564c418eaf93f50ca69460a104495208a5097a0a32845e9b2cea5e9480d24f9520ee6480fcaea9e07e95835c910ca122324854c4bd0208a793f2ac5197a0e635ca104a8852842565589f2f45acba94adc9b21422ac2f45b82e8872940bd35d2f2ac4daea12350c48c136294d950c6505b52f634c1a9eaf84c52f09b4ad8b5cd21
private lemma k_b_36 : ClosedState 0 238 (0x303000c000200000000000000000000000, 0x44044000fc8070000000840000000000000000000) := k 9 15 0x16122217a48434d294bca389786155315325eb99672daa0848d4151d1f1232821361a61e2ca847d7f2226a88f8635d48701a6caa52204a51e54b0910a88ea558a593f091b3643c8719728ca509b17321c519aa97815a2be4790aa88a54853104d9aa13e0478e64289128cbd0a592f18c0ca4484489b18c5e94610208149c9791225e3b89b21ca50c710a50a920f12625052317505595a2444289892f1e56f08702decfa9e91aeaa9a42a185288892952c4a44a54b08f94a27ea0ab243852c5d5314440b7524989aa17b504989923652b1411512c6ba98348c52d2928c17152d311590afaea98a220528ad326b193f50418d4906cabe98a56141262b193f48c950910164389b25595a01056f245112e432c2ac5b95a122648b92142569486c91f1fc2dc439565281aeb79560d9196568c9152a992a90aaa1212f449c22449d7525e5e88f9aa4a89097223e0872144897a2622ac3992a09490a6a9725184a84844288d23c122a79492244a97a2e49f0524d525424e33c852e49b093a3e0ee2964bd1f24e9880b7075412141043647501d48550493b0a0ea255315d423e4fd41262aaa4214326216e12110451a8221e97b0a4281e4bd355292b4444518518948242208a3075411a6c290a05bb165588892154c952854d
private lemma k_b_37 : ClosedState 0 238 (0x903000c000200000000080000000000000, 0x2fc8070000000840000000000000000000) := k 8 14 0xad14624e4748d89e95a28cbd0086139122e44710626ca5043047ae65199204daea3a850a8a15a12928c44b0a04194228d751d410a548a1514bd03b96626c0cb15c830fe2e820cbd1965184d8a393d17c192b38ee4394a0224872a40ae4888728cbd2226aa5e14225a23e9eaa60439061dca934c51425e95a7a27a4ad1f64c0892f4a50832845188611210c518165b80ba1d82143b0d61387749c49c63abe0ad8f22d6d99a62b62daa689b50d470a32dc9f021d3906caaa9e91a11214c02e97a4391269845966548568968a28eeb3809eb390e0ca9ea8e46c9b0b3020c5d54d3d09e94554d21284cf13909e97a026c654f49cace43a860375dc43a3e0a90a51aacc8c959c2a44d84f4a911abb8ee0a91425e9ae97803b0dcb388754d1f33c1772a44d85489b54c1525ea8634c8751c93
private lemma k_b_38 : ClosedState 0 238 (0x903000c000200000080000000000000000, 0x2fc8070000000840000080000000000000) := k 9 16 0x8217a09c8906488f9aa4a838912a988d8b725a2f43d45eabe17a8e9a608f1542f48904a8760989aa4ab422084bc770cf1aa449e249812d54c978aa498255812dc0f24997a4182e8938f551c286319260468ba418968236b387623d4724c4b52f3540c64481a55301e81a44311d5318c16c8325407a20cd517a4980a91a45b20c8d2dc05d1523887f24411c244830e64681043b1064999e56850c6325e0652549301e48117418c4995a08b34cb9192678408968f52b4124469925b93606353c8d8a18d359c2c246cd35dc0bd25aa9a5218954d1f2dc07418caa9122e4013846a18c61726988e0c615318cc726c1e46c8c1846d4f34c6caee41a8e05d12646c631362720c6a3832a7a2f84f5671dd2f2940bd54494abe04e51f59da30750e209c2ce8ea8ab989c85c90d1aa9692750c23eb38c756d47078a7a56c29686800c7756c2f52b60c3061aa3189359c95a862560f150d3d2b6c9a5e51812d5f0c60660d551c97af650c08e19a566980d10cda356c06d4305e9a223c0fcb957c1dd2f28c9f
private lemma k_b_39 : ClosedState 0 238 (0x903000c000200000000000000000000000, 0x2fc8070000000840080080000000000000) := k 9 18 0xa9a3e1421665485982f9422b44f49c8235450ea97840a964dace23e638ee0694f44189c81a49b4f45f01663f8ea2349b11d470c7050aea1ad1b0d50ee0fe4680d64191a1a64a95209e98e2541854520c2347f2846911f000f54c5322c0bc0b41e21687e27a2ba9e418f2008c938f22b9063480ae46d4f4a49e8ee5e8086a393d20c3f9a60ee1124598e5288883c86a81dc2718c4095217a56aa21aa949ae0cf46c9486482b55333c8102359913c0711845145d28456ada638889e24d96e071c550ec272be05d12aa392f14c3181434f45d12a238ad96b02bab64ad5f03b4bd270632dc16eb58b5a9e25244431a563b9a61511e4958048ab6258631e4774bc14a35424ed9983127252bd95b1e44751cb315f12b09893953494b4617a2945ca8e0591cc358c18ee9785296e939464f83c85292a06923c3bc5f5dc31ea580ca4da962a247c8db1ea984682843a99e3249b4bc46c4c494a96064b660731225e8a553c0c912db352d3d00a13bc732f46aa9e96aa6039ada468a589114a54a5ebb8ee17a3541744482842f0dc3242a4d553c6904099e4d96e05715228d2f09e89ea86484534a5a52508a90399422a52f2f42965b4d503892a07704120c79063254a90a928c4daa202852f08cf14f4b735c93
private lemma k_b_40 : ClosedState 0 238 (0x120103000c000200000000000000000000000, 0xafc8070000000840000000000000000000) := k 8 16 0x1062463781d87324c12f234ad0af2a45099e08d364a506711a2e464808e89a174890ecbd1925484982be4bc3b2a44697a56847c630d91929188ea5e5283365497a324ab21c0b79b2336a8a6219e4a54154c2a66ca861ea17a2a64a54529aa18af8d90a95455524a9f8545451515352f0b69520f52a55147ce70c7aa60a51524385dd5118d230b333c53456c1b2a79554a492a8a0aa952a9a820d0a8a5a5290ab56d4357c1ce2ad532461772867381154548c833169f8a98a9a824fd1f31c50c928a28770398ee498be90e23e474a293f2942b649826d512b643992978508152d0a864fd2924a4bce759c24c31c09e698cf2a42b45481123b87953c9895e5e82549b3255118108e97a4285281da9e142514bd04497150cc73d5291750184428765e8c720c3249347cb7
private lemma k_b_41 : ClosedState 0 238 (0x20103000c000200000000000000000000000, 0x100afc8070000000840000000000000000000) := k 9 15 0x528fecda8e47c28ea283fa7229a9396e39c4c44e495a8e2463441129192b5440c29c92b51c370b70aa28a51c6a8d329456c7309309351c9b1fc39c50d232566c851c5f0ee26217a939ce0bd0be23d272ac915d4282a38a8832c612243706494a063354a91363f8246a1891abe17a2ad4f54423a5e8a5152a3865a3e488505233644a48f853d3911d49c57c0930f5bd50c57d454a48f96e1aa2f410c194631aa0f119c5c49120c2dc66cb4a861d81e2cda862f94a0c910231d25052912325392564d8a18c912b24417a7a895acaa2831844820c61494bd08347cc72a54703f820c57aa6ada72143093185a12fa948548a547ce759c8708fa8e15f27e98858c6349ce707f12b24ea3810a9387f125512dc0cea38262a893614212692850a1a6c82f9962f4e713105488ea382849339ccf0950a919f494528fe5b8f201022ea4e4a8284b48d23f809b0fcf551c77a8a5b83249b39c6b0631470b2a8e364c925428a318812e404734c93a8e11f3545e96e39ca5032c7f16e1e84e4251aa0fe256c285b9aab181c45b87a49873a8631851c9120c0826c8865686984792657859d9f0c90cf192cf8c60c918c1c41ce9494718d4509447423a282cfaa21eaa38c64895243a962c21b2a593f0a516916927e938ef6343bd752daa486355b28ea08354baab614156ca38fe9c84c58d13121a2724c58d2d24885690d2826c84980ab1cd312b58d069b1a0ef24ca39b20a113664922ba81a6c68fec292a1491fc21c5a4ad136489aa098abeba8c18a08a090d5d46ab36325692154d0a392a29424c4a8a514908754494b3e14ac68fe25651c0a90931d442a9ebaaa248a3a0911e4444294930ee14129acc8c9244d501d4913540418929494921ca55a55d050ada2a653c2d6b38e75240af2f4b74ad51059c17ac999b13c43b3aa7853c6c97a95a520d92f461ca7826ce75b45ba1a4ad475152f
private lemma k_b_42 : ClosedState 0 238 (0x880103000c000200000000000000000000000, 0x20afc8070000000840000000000000000000) := k 7 9 0x1465e828d63534c707a94d2f52902956318c1fca30cd9a731c17758ca34a4e721c12a51863d630a6ac60c6b9a8e17ab598e0a305298e9e96758d292dc4e49f84ac9f8beb589f9461461752f4639ce0a69514f4ac94629a2725358b2556b58cab
private lemma k_b_43 : ClosedState 0 238 (0x80103080c000200000000000000000000000, 0x820afc8070000000840000000000000000000) := k 5 8 0x12f1dc9304197a10618e568a114a348af2dc0be9f9531532dcab
private lemma k_b_44 : ClosedState 0 238 (0x80103000c000280000000000000000000000, 0x820afc8870000000840000000000000000000) := k 8 17 0x5189510428c1fcab18eba83545e9521565090619f2f64481508502ac9535463aea2082545e8c72a4509062f831c3f890af60aaa89120fe3249502c6319230238c620d9706390611d7b224459521aa4a89187724cad0498bd093106cfaa6246b19560832a420cbd28c8703f90608931cad09098e3c4a104389567cb795608323414c9301fc3395a4682492a0c9484932ac094829b822091a22c830c9254a902a4ab3d492942bd846831ca13d4324955b46908902a28e53d7b0318891065185588704bc8757424644a72bda826a821cc70638f2106548a15ec18e3c8a9624bd2940b67882f408a2085e8c92da3487154d212acaf
private lemma k_b_45 : ClosedState 0 238 (0x80103000c000200000000000000000000000, 0x820afc8870000080840000000000000000000) := k 9 16 0x32c6390e12f54c919aa12335473946091b0e438e72ac254b30504d521c54c6a8679ce498504d52545dc33ce7064922639560ad39c64946126598244c92bc710648aa1422425eaea0e70a1172678246da9421e4bd090a9a6caea3a833c4a4d92b4154b95540954e575292048a823a8b3a52ae82acc7534d516327208e14c4104e4a14f4a59060822720cf62c4109e93933caf6340d020c9112129650a7a4e5753d408727a63812b56487122ba8909ea5e81556d04855954c5caea02a8cebeaaa6783c88904396d5747a95550410e448790aa949aa568919770cf17a73811c3595a15a224bd31cab06397d2ac78818cc710e6a89328c1dc1cc5dd2321caf5448d0d51961312726a8cb67c5e49e85bd3912b58c9fb1a27e272b389c89792361c4fd7721c73b624885584f45d08f594bd19232ca3023463139564870aa93f4e42aab9a8e518a99734f4c713f0ba8c6a4aa9a7a9080f25e8de33c0d249890a5e1921922da8e3387882a6498a351c5752f35420c479922a60d5224569266790e15608b54c1122f92606924cb333c204cb1927380c6a39534f4246a08d195329e9e9315742ac21c67a8e56c15b2255948d390b59254f420c51ace9f98ebd83092b1674fc4b44a496acea3830a960af6241944a8e219e56824d672966aad60d5192a38cf2b24f4a5a72131139262c6896af23085e8954f575008294aba6aa5eb682ea6157f2c6428518614ce912a08bea621394a4870c8a824c4b93541ce33d4112951c28d2355419e4bc9caea5551d03190e2bd3d02e48d13921ce70b3a526a8ae8d50d55ac4c5752f4f5544a9
private lemma k_b_46 : ClosedState 0 238 (0x1200103000c000200000000000000000000000, 0xa0afc8070000000840000000000000000000) := k 7 10 0x28aa183b8a2a72272a19ae05eb8e238528be35d470a3ab616143496a869382da2ead649c5040855454f55496a861893d464c1756f06256d64c1056f50c2a2b799f0a8ade67c5d5ad4f5144b42341412e23b8bab5a8a05ac8353d451450b6a8aa9a5aa192b4fd21
private lemma k_b_47 : ClosedState 0 238 (0x8000200103000c000200000000000000000000000, 0x10a0afc8070000000840000000000000000000) := k 9 16 0x244256418ad0448b918c3c463b36d390e1ae0a19522ddb90a1af661d5118c67cb1b02b889c8a908f12b67c6cb02af867c6382e31e05b5ecb1b8e5fc471751aa9384184490e10e5c852838a8a488be35d8302f94a12b2dcd70c90d51844281522b5a721c286469272f59b08715213e13e0b4bd15220854853c9599235c5ea8a3282223c97a788c60bd3c46ab02ba92a09224c1222950d05edb30b4c71e23189381259f078b0218d7b16c1275d4ae965224474ad31c24c27cc7364bd01193e1bc0de5689f12431c788c6af834849802e35db30b4c71e231ae20d527c434788c61e223d7103d46914a338a08b724eba91115150cbd07f0244d50490cc3b27c3c46357c950639122b458c17a294631262f9272440515ecb735ca30889612041545298e3c41465b8a509501d97a364891a28680ec2f91220c5698e011254529e23180c70dc8929424a5e95a17a0470c65e9124f8920a30a935c6396e32407a4980c64f8a543463b3a53cbd09515a0c6d382f88331d8366c8756432422224813d9b09f1247502ba528be6c8d718d8308312523429414a5b810e44ae654a8a4fc0d121c674b50d0d70d26a80c6418ad21c339e25e811a358a31542cc610868418ad3c4bd1a2364635c52f
private lemma k_b_48 : ClosedState 0 238 (0x200103000c000200000000000000000000000, 0x80010a0afc8070000000840000000000000000000) := k 9 17 0x326a793f50c0f52baa4a864b4524a0ab29384853f0fe28a050a8a4b48348461c254908e202d9069091aa78292cd971514515614bc4844853f57d4314305590aa4a4ebc8174aa84987f39d435bc50c2ac7883c4bd19630e0c74856f1e2a7890a4ea19395d429ea1939594194548b085e8925584ad6b12b5c59f09113e2bc2f45c882b7827cc4a861522f4262c3848ade31817a4fa864c4cb5d4950bd035c8d06b2dcbd12132d9d0cfa9e54c2dc36e959aeb59610b95c5490a91462bce74bc5d41b2a7815627c496bc17764cb593ea7a9297abe10618d326b596153c958b08ce8e750c235494bcaca7ea2824251abe35e978614908cda629793f50c4bc988215614854f08110a0851225e8b928d49574584514272c194612b4c44453f4855f14533e5bc33eba96f12b2beb0a42a7aaa0244bd5d51d26204ac13ea1922364bd131355752554f095a8a9fa1aa887a84381c4cf90e65a8a0689564382f6559aeaa814a1f996a2a7214528c515214c428c5ec524a34e5250575514c45ec11c16c359464f84b498a1a0a327cd566c6ba860a195160d5d1493d53949c514a892d24e19f24e988cfa82908a0ab2a78a48092db8ee14a4e4b317310d5d40f11dd751d421c5194a07f1ac35ca33559f0214ab1aa6baf61ceb7aba0a149d2d09892d50d254bd5b
private lemma k_b_49 : ClosedState 0 238 (0x400800103000c000200000000000000000000000, 0x2a0afc8070000000840000000000000000000) := k 8 14 0x34ac6af81fc00d5b51c870790c21527a8a514704f83ab18318c7997585431fc05cac85197d5355b39c29a7a8418fe5b858ca314f21c58c294259ce2ea5355f66411a27c6b08915a5182882b54125ea1832471564490509ea5954d58418e58c8302be488a11bd6302824497a2b56318c398d6090aa25356b2b6052892534831420d9294ad58c22450ae651afa08b095b064180252922f94ab98e64a82829592f5acad8a682aa3ab184bc5f12f18c37ae651b165584f8ad14247435c6980e6af8e727c11a214572dc5594208d0352a561067534bd3d423a428215632725082f4698ca31ca9594087504d90611425e81ea594795a4d32952904a4d3063aca18ea6a8e4f81ac1ad610a35cd6b2ac8f
private lemma k_b_50 : ClosedState 0 238 (0x800103000c000200000000000000000000000, 0x4002a0afc8070000000840000000000000000000) := k 9 17 0x2d6ba8224b985ba96b2ac2a18baa72086ac6988868952425a4c382b4870f55acb716139d4353407041a97abaa860892f49fa9a4e50d5640de5595f17504aaea448b953c2dd4350450c50ca5aba12a8ea5e0a32f42e463829451a1a31cbd0692d2096b2e428bd28c699aa0a32e4b08518a52f4c921c0b3434790d606a96634c790d6ac83446490a2f4a301ac91091294bd0f510a02990a5d59b0890eac18361222956b3549510d1aa17277a5e4f8428a104d94634cd514909b50c0444494686817a5481a5431063c8a3564c72dc1942249106904958326c52a1a1465c9922be10d286bfb3a1615647931ce751c4c412a48450d835acab02eaea0989222556b2f44c49c99273829a27e96ad65584084b50d2f425a5298e73ab207f32428cc7059ab21ac39c2249114a5186a92a4f84184704fad210a518830cc2590ea38ac931040892b080e6b99612ac2faa48e72e4524d55742b2649610e70154755cd6d2c29882bc73ae69c82f4870a792255a928683449f1562f65745759d2f42f4e753414668a5a97ab612f28c28ea5818b60cbd1cea596b4bd6109696eb38978a6a7229a3065192f51c1ce16127219b4651a7ead85090d14b4b4296508b905942b54d21ac19461ea90b6e2b828c8508514ac296d1412ca2952d0c290aa682dca5946484f520c0612f5650b097a34ca547543085034c10a968af2dc73b0a978ba12d52c90817ac2a5e4f8e71e45349c82f496b0a9785e9ce51c8753c2941eaa6852abaa5a62948435250bd08129412528cbd0810811466394aa390e21a4a42b2408438244a14950d028da1564c70a54a5470125565a358460cc728d5f27c4944c44888d09f165254bd04f88d534a143414725a92ab2484c70854a4e70585432824b55904184ad4160ca315d085535215ac5044ad590a0ae690abe09faf260ca319b50d2f2acd9
private lemma k_b_51 : ClosedState 0 238 (0x2000103000c000200000000000000000000000, 0xaa0afc8070000000840000000000000000000) := k 9 16 0xa51aa23a2d6948a899d364252a1abe4f853c5d094ad65785f33c0f228d2f00c95ac9b64c0f259ade978de013c23b6672c9b54c2524db3e14b1043ca9e0792ccc9a5e4fccf1dc1464f814ace97a9784a49f0514494752f5441112f468a5e02f5c72ad5f0a18be1dd2f1253d1290c1aa2594272cf824ad9aa6a5abe4fccf06751d11d4f40de2959d4a4bd4bd6721c43417a0c9a864e56721d534a4222ac8224a913643894a426786988eaa22224953d0d110d27a145242a7951674bd4a52f03bade04aaaa88855a3aa885e85e8d32141465283d1395b4f507f494aaa522c611c17a2b4490ae94a7aaf853c08962c5f29457a520a10aa9491134422ca89927796e1421bc14217a5296ec5810a254b32864f83650d0ca12a1acd506506b354cf11c54c1922d86489212a6a8be5b9360a8886ab23c85b50d2224a9660319363061454bd8720c5f2dc5ec0b344486ab23c99ea782385499e20c0128bebd99f0152bdb8e2f83600c8300309f1aa32432409c3288e20c0371ca360c1241fc2224349b11d2b56928acf84d824a7ab3e41a96a981e2568a992a0a517c832f4474254bd2226484b49b19f54ccf04715227cd318c8751c112a985690e14721cd50a3054a3a4448121a0ee081174a10a12f425e2995a948a98252449522845f51c15d3d2dc222b78514aaa420548bd225450bd50ca4a3a43551023a20abea185b92127e518087105432f457a5e9484882a46522450848434912284b70d9035b06448a14453d2acd7
private lemma k_b_52 : ClosedState 0 238 (0x503000c000200000000000000000000000, 0x2aa0afc8070000000840000000000000000000) := k 7 14 0x15315359ca48524285535b4a18344630a366d871734fca5a8e18b1844287f19329651ab617a6c86352d031278a8a2eae615314c12639cc919e35c9b0bd224064af2a2ae654d6151c27ebd8b39a60acb2e44a86ad84d856c750ba508112bc9de5e9b29284384912d0beac2187185852f46594a2ba2c29f8a3a969289f85733a2d25b469a5a6aa5205d514b489c8bd82de498a35ccbd1cea2839d6d52d4700f252ac2b49394a51d
private lemma k_b_53 : ClosedState 0 238 (0x1103000c000200000000000000000000000, 0x2aa0efc8070000000840000000000000000000) := k 7 15 0x2b60adae6b09494fc3bd4713116151d4b05b4d55ec9084182ac891665e860c83324a5aa20a114ac899b0491a63bd4106aaee10a354b9192a88bba42ad8296b095b51c9fa4a0cf2a257a920d356c6ca62ae852d2514b19327e77ab69685c85e8b954433d490a3a9692a3a14221c738278508b71ce0a85e8c91a22484fc468b72f4528c6558488468ba8ea254a13c53d
private lemma k_b_54 : ClosedState 0 238 (0x40103000c000200000000000000000000000, 0x2aa1efc8070000000840000000000000000000) := k 8 14 0x17a78816668af2585450e705a4bd1cebdb3a1120b3926114a92042f4a516924242b0a9482be90b3e0cf17a32d9d5ec60c59cc7b261ce33aa28f10bd2ad7b296baaa213e17b17b61cc8b3a0733c58f2f41565e8cb39c296b0844867585034d4f5e4712a45ca8a05ea5aa294a94896a8ea18c78294c1b56bd9730cf1561965682a8372689e2ba92a2953902ad8724c30e5e82b427c5e92ac79e22ad75544194548174ac95205ea86cf809ecb99561d67050d996257b584306789a2b9a8a9e827a5592a0e60954f4ab2f42a2a297227a52a9215319ea685257b4f40194c91a60892f4658c29e9475cd61065ae678a8a02fb6ab981222eade6792952d25
private lemma k_b_55 : ClosedState 0 238 (0x103000c000200000000000000000000000, 0x2ae1efc8070000000840000000000000000000) := k 9 17 0x1fd4f12d50c32c4e44fc5763c1a6c799d09e97134a6158f0bd2b651c9fb3a3c8a35742a4698d905197a32d8513d6952d2944b4032b3a1eb0a25a68b3629639d71038952234112a697a33a13e2945487397212820cbd1722090e0a9b727392d12d61439d790c9ace0d959d6b0a509b04c12650c4510a308af5ed9d1754f0e70bd1960b727e2e8a35aca1b3a98851d2d0dc94273a7aa2878834879112a689f85a55b29eae851d7b2864c54567403c906b494550d2d3542be54d290b999e4a54d0d70832ac78a7a1a62dc24c528bd95b5f4295a1185490d0a625bcad854d290989a6ad82a6399294c4d953433e1e2bbb1a35d3d026c813641924d9cea3812246b1a4c54957451c0d6b7ace2cc6349893d0c6a7a19d6352959c34c3645d5bc59caca8ebd83657329205c57b51c6cae61b2a489e1ce09e99e51cf12e2b986353d1b2a48baa989493d50d450b38935ec21c2a49b0c49520be7792627a56c735cc36439ca3ae6a989489495b66c6ba869f813cb799368451c2b6b395d5e451d493c44fc59d4715b3c5714b43643545b9ae02093617c77ae64b42dce751d4b4941566b815d4525abc8cd8ba8ea1412aca996153417a738d95155112d05e47366c35d85515290528bd51421433c968b38e75e4b683362eb260830b390e39c4510acdaf617b66d43675454a44a464c19d66d6733eb580e72046cb36ceaf6a2aa2a782bc6781426ca8653cab5d417acb81fc7315617abc9b206dcb328654ce71b2cd832afaa8a8a03f8e66c854d9b31aa8a9a9882acd90a7aea428505772942824fd670ba9566ba5a0d36154d56c13650c142558a18a2a7ecd98d5e4d90a5aee35d5b49521
private lemma k_b_56 : ClosedState 0 238 (0x103000c080000000000020008100000000, 0xfc8070000200840000000000000000000) := k 7 14 0x234ab0ad4f4136568f20c908d334979562bd7308fa6e0ad4dc51c8f98e9e82399a1774dd4b18c22c23e5588b15ec190605e9221b9510bd86e1923b952087815e9493d12d375ec8daee5b84bd7b26c09d9222bc672a446c8796e26d730244578ce5481aabb8962bcb70b726d8324c2f407b58cbb94217712c992dc4ac4ad2f0590931d5372bcd3
private lemma k_b_57 : ClosedState 0 238 (0x103000c080000000000000008100000000, 0xfc8070000200840000020000000000000) := k 9 17 0x24c9b8252af8d30944342f5251144a41b51123e7a821aab91a34c752bc564564af17209b2ccb704f485b2e2682dd851aa9482dcb33450f04d96605f26c4996e2f54704c88d2e456a3a4285995307527a2b215e498815442ac4fabe4689b8325374f4a393642c9107b07b14c1425b83c4bd192488af0c926c93055b0a09b65c94a8a10a1c4d52cc1415844d0ada5a4ed2906365cd32a42ac2dc9305f36659873873b160649562cd8b1cc1b2cb936a985b9a63f85b8739560ab3245e8ca04d9522acc917a2dd93097885a3e4ad8320c0b721454a5e046b32bd81ba96bb93b14b2b60a2af69b8468a956c0c54b5dc52ce71514edb309316e14b18c2a5555442a55b23ec19660b90ad0b72e4648aa15a2e47555410a9885d5574f4aaa8a2be2ce5d53d23e09b65d0b4942842b4509264b4f554c1665484ac8e9525c83a854a1e27ca134d21026c45a9a1128e81a939234550458c606ecb83f9ce000c1d8de3994726434c9355426449aca3a84b49b0b715e4c81a4932b44690a1260b74448f932234f533424c0e66993e04b1064d84193e5c8214a11365b84984990a106638499225684884588323414cb705089957cd32bc23e6384daa605fcad26c3248b54c530b9a5e43c1aa448ad2f4648af24c51c2bc3d0ce0b617c4d83e21ea99a65490e1a604487620cd311a4f827c4997a136639521221322457b04d8935b48d09b0d917a4caa210626c0fa5e93210a509a60fe07f5ec698d226c669525980e24193e0d531c649360fe33447c2ea468851bc20c4b56411a4d88e93e20d472ccad0958920ae1212529b91f1ccf505691a3a95e22215202f124b309b24c850949522b4d52dc79
private lemma k_b_58 : ClosedState 0 238 (0x103000c080000000000000400100000000, 0xfc8070000200840000000008000000000) := k 9 16 0x5707d34c26c0bc0da2a90619c810b24b84198e5084288782490a6693212207d334991121e201b47b2dc4daa62983c40856f2529582ca72699425782249f15314c398204a68ea11b26e7383689158c630205534bc908e64d819c122439aa958524a2a5627d2f10b4b425c51d6704b8992dc5449b15e9784b99a12d0ed2154c033ace5090e13666ac64184c84bc929213d41694a46d0b25089925c28a48825c4ca56244592bc2aaa3841a5221a10e958272049b34cb901b466aa6298578e610e43c21cd531612b69c0da1fcb718e94ac630a102ac8439aa03182bc6d0c611ada4da5aa990612e3345792616d3d41293d5511fc0591cc9742ccb2b40a796312c8325c27a4f8994446484882d65652b0439720ea78a8e4b9420911f40aa1b4971225086a83554f0154dca392e4493e12f3d45c49f025e358832249702243e92e1bc6b106488994acaf34c10a28a07a9a6958ad4848925c4c4990126cba8a3d42a92e5096e5e80fe4487d1ec28a969361166584bce70770972f47b11632d53023e3d88b5648719a21e0aa6482049b2b55314c10e44821cb719a5684854524a1122b4872f407caf24c2ae44807c870d25084b8b706a9221f48904524a5097a11a11a4382243d97a2849704382712c489365c819c450b9214af34ca9
private lemma k_b_59 : ClosedState 0 238 (0x103000c080000000000020000100000000, 0xfc8070000200840000000408000000000) := k 9 14 0x26cad025cc713e9e95611b26c558872e42b447c0bd3f2ac57ae60972a44f821c4b9520b908c9f1ec364216639522dc444b926c25c46842c8f98e1125ba7a5584889f116658c607107c2642ad9f17c2164b856d1f31c8712b0ab12e22cb72bc0ad03e018568b751d0f0a112e13d42c2969c863a7a5bb3209721ca5a528f80968592e13e018ab4ad6320c0ab5dc730bd5440912bc55aa238857825c438760d24f95a1925085dc9132ca907395e4d804b0bd6b0a915ebd8770ec4596e03696e088334ad05b2dc8104d95a17a548ca16e6a8ab60c16e49459d1d1670beb785e8b751cada5e1520ce5b8578b704396e2bdc33c409fa8266aaa4951b47c1925684389b2dd0f059d892a53b5cc930970a396325ca102590e11c17a22c9903397a548a125cb908504192b2243c97a2340592343e8fe1024287928411a5e80965e972334890692843e952026a224a4f504b10e429325b81d44e4914dc4bc8d87615f4bcab8222434850791d55101d85eb0a5ba5225825ab793d44421436a5225e5551b5ad2b2bcd3
private lemma k_b_60 : ClosedState 0 238 (0x103000c080000000001000000100000000, 0xfc8070000200840000020408000000000) := k 8 14 0x12e6981e231d3d0f15356308e96d544264830a69ea12421497224509a61a611c8d27c1941124387d2f40c64d98e5481d46a93228412f3646a9322457b09109f132b691a0bd24c4d83880e64690a6a8bd2655101d48511a2449f12f14b27a5e9321ea214a134c11a3b87f045af634c6901ec5f0fa1944b26c669525982f42f56327c10b12d5125c1bc2aa3a8d531c0655d4753249b07313e0a688e6c8e70751aab693609f1c41cc0b64293e1bc9b01b9ea3faa2136549660762cc1ea9493e6595a09d93e2482ca24a7a4b52b0375544f425885042aea5e8cd0d90923c49b04d95a0ae23639aea468ea0de0de066a224a4d34dc57088a6e47c733d4af08907d2a4568548a114d2aa408698ae132132c28924284b82aa44a52548ad354b7
private lemma k_b_61 : ClosedState 0 238 (0x103000c080000000080000000100000000, 0xfc8070000200840001020408000000000) := k 8 14 0x9334c4680e411c41a8e1aa889a64f82149701948325c9908d0351122346d0a3a5a308408752149b026d6758c9f2e40591f409229831c6d20c4991204da5e08eb39aa1021d9724b80aa5e92e1fc429420852f45c9325b838810b6655331c6d03487f10aa98a608d47c1aa9590b04b05e8da124b758c51c1542496ea992e18e4890603692e214b705510a5e9262160e24989f32cad0b913209720c0da1d9265b825c5311620c8d0590ee0770a6448832f42a2959726995e1ce1923d88b07395a07a3d88b54c18e23e3d88b5640892dc3d01a4c71925693619245aa62980a6a393e08526cb9026a1e2361aa9591d12c14c672dc05a2987b2bcd308915a05522425e43c3b2b4b7056876648af24ca9
private lemma k_b_62 : ClosedState 0 238 (0x103000c080000000000000000100000000, 0xfc8070000200840081020408000000000) := k 9 15 0x5e9522b42dc810890cb1923195605323415a5499203729e3489b2dc10a5b4494912a4cb64c17a9791f05791a2842826395a2f42a23392d2e58320c1368d83f89b95626c81048902364ad07b16d26c1069496e5081a8235551540e423ac29554a49e90a5482848d2f422c4683793627c2144895a13610a5b94206a08d5545504687217226d2927a429520a89224697ac98468850349022846c95a11a2140aaa28ca54854426c3911a1f82d62aaa2134812e41724697ac18184122568bd5444daf61452aa468aa854af64d88e08d096568bd1cc10a54996d196623a4f4b088589b14d5ac738ea0af16e568ca9692e42b41ce94972324550398af2b45c8eaaa843d751575b4215312aaa285853d055a3e85840855d6f15264abe16947cab96e928204ab0b70b92344895a04895a4697a0a786a57c8d12b21e5b9427aaa615e20c15e27c972242a20765b92e26cb903884d8aa1154505c91226d252a408142c94a5628a3d50f284d3024c459662e4a903ea9a2724680e4a91928e8aa15e0991fc4995a172106569122a24f4a691a0d911a638468992bc1024d8932b411b242434af634485512e41365688d2cd5504d8398b92ac5793217244aca3a85552103a84a4d89715107f15e4d8972b426c1551644590624cb715e4c82049eaaa4690a04093d272b09314bc9684b84991a2b5210ad049aa24684984491a264083166cda825c96e8f84b85c8b7265113d4cd
private lemma k_b_63 : ClosedState 0 238 (0x103000c080000000000000408000000000, 0xfc8070000200840000000000100000000) := k 8 14 0x26409162d5312928e2382388d98e668638850fe43896a424d803e63891296b193e1221061eaa88498909293d56d2342640f620d5f0774dca117269806e11d5127a9b9365788f8c596327c234af09109a041a427a8af5444953d057aa69493619a4982a6498fe6595a04695a3249b08d0af2b45092604299a4c842879284d301b4ad1124d8c65b82b4931420af2645088884a55b296978494894ec1f444a6e4f9a608b28409fafab390e31c9f42cbd08711625a4d865842936b1821d5919a08e87a4485794206684721c3f95a18e649360af1366491632d5314c10f21c8904396e334ad00ec891424397a0765792608927c0a643812c3390e4482582f1f4b70234872dcb913b25624a2152f09f4dcaf34ca9
private lemma k_b_64 : ClosedState 0 238 (0x103000c080000000000020008000000000, 0xfc8070000200840000000400100000000) := k 8 14 0x4597213655823a6495619256a7a09b2b47906484699a4bcab15eb9847d3709b31c0c94dcab1160912ac5485595a3484dcc716e4d8f54f41365ba9616e11ccd18c22c08d47c9595622c57b06418156d98e615a2ad510bd86e09152c9d8ee5481112524f44b4dc2a440a960ad4dd1b5dcb702dd2f5ec9b055ada09d9222bc672a446c8796e26d730a12a213b12c244578ce5488d833aee2ee258af2dc2dc9b60c9302f17a17207b58cbb94217712c992dc4ac0f65ba5e090b6a4489b0755440f65ba5256d372bcd3
private lemma k_b_65 : ClosedState 0 238 (0x103000c080000000001000008000000000, 0xfc8070000200840000020400100000000) := k 7 13 0x1a601947d1121d88334c4693e06526c3e834c9f1265e814c9b31ca9099142122bd84884d899126b691a13625e3645e932a884189b0852840d21ccbd1424c9a60fe07f5ec1ecd31a406543c958964d8cd2a4b304193e0d531c4ecc926c4ac6684188e8721bd5900e4178b618c9b09b1fc41a8e5995a16512415c2529b91f1ccf50ad04997a284d31d4af09b11a24c0d28786990230a24857214112548ad354b7
private lemma k_b_66 : ClosedState 0 238 (0x103000c080000000080000008000000000, 0xfc8070000200840001020400100000000) := k 7 12 0x498468399a64f84c831859c1f0c62588326c09159d6327cb90d306710a508649365b81c51f13e0c60cd18c6d0811fc9b0b70fe498cb2b40ad54c8308308b106af8398a9906a88e20a65b82844cabe6995e16e26c26d630c70252bf95a4d864916a98a613906c2bc2f457af62dc890ad26c509260be26c28e2586746c43d5334ca9
private lemma k_b_67 : ClosedState 0 238 (0x103000c080000000000000008000000000, 0xfc8070000200840081020400100000000) := k 9 18 0x24c9b8468a105ca6e08d4f494abe2525b84a13207d3244f51d544948af8b7494450d90934a41f51123e7a83d439c7aaa257c8d1a63a95e1662e40964d8772dc1b226826c4d06ecb85c849b0a35529026cb72ccd143c11c132a88d32cc24c2b49b2dc5ea8e0611ce4c82dc9911a5c8ad4742e63984685c8ab60c8304191a499924282ac83034475132ba96626e256b895b15347c1c42ae9eaea8e859a1e1aa1aaae80ee49a6e4ad450b343c27acba3e4756d0ab13eaf91a059a6e2382bd671dc9b2164883d80bc7b04726c530bd9961425b83c4bd077324910892bc3249b24c0488ca4292610a3d89b2cc136268c28a5a5a4ed2906365cd32a42ac32417cb724c11c25652dad17c26db32cc5ec7398b0324ab166c58e60b965c9b54c2dcd31fc2b42dcab0b72044ec1365485b90a3684dc9da7a16eaaa3ac984bc42d1f256c190605b90a2a52f0b0846b32bd825a96bb8a8a7623e52c0ad4a57b08d27d37059d9718c24d294bc4bca59ce2a29db6605095631d5905e8ca498b760cb30968e72145d41361a91a1262346495a15f2b412226cab2a416654972428568eaaa87389e92b55c0f441a5a4ed4502b057ab61929eabe42c42cb749411a26cad17a081156568a124c969eaa9827c9309b2a421e474a92e41d41fc54a1e27ca134d210459522241522e49b12603b8932dc4595226c8906106a4e48d15424c22c6303765c1c43f9ce0ad24c1cca389326555055932b28ea12616e51c6309914718c24c3765c4c496b020af544e704b4ad1124d89302715908161cab02924c8d0b715e4caaa0859722249b1260b72e457932c284482dcb915e4caca4284c48104f57b2b6cba5e4ac15624c8d0932b52109b0af265110499512351f3d4cd
private lemma k_b_68 : ClosedState 0 238 (0x103000c080001000000000400000000000, 0xfc8070000200840000000008100000000) := k 8 14 0x89145043c0e59f27c5ba8a4482244f8b721c7d1ec18e10e5ca8a4d81f49f32c2e43885690e1bc3244883d1ec3245b91611e65aa60c726c26d5905533421e1e80fa4691e6481bcb90638b921c4095a0c743cc89924d809b094430c26491612e65aa62985b4338d201eaae4391209890e5b8cd2b4112a29250568da264872f408a44809f474489e24483e5792612219c10e2589126c145114a125c4ac0da4852b12c354910870f11f4434a127c2442429d90b27c8f00966a912489265e807c8702586721c8908911a1422348708e89619c972e421a2e41689614743c2d8ce3e96e03da361d89597207d16c4b82ce129121f43b0b2a56244b94940a15142512f2e4852bcd3
private lemma k_b_69 : ClosedState 0 238 (0x103000c080400000000000400000000000, 0xfc8070000201840000000008100000000) := k 8 14 0x752fa4b906568788b90398879069e83c48352d6327c20c12e3c4830aca104ac6b1064b88d82e5672a60960da418369162ce35a560753c41acb958c97047a8e4994205709a4c8222878f212f0ec911f40774dc868ae0aa789422be31ea389093d4dc8591e2160d29b92f097a1e4a5472249f07a876044a5e4ed7127c21c418222ab92f2243e865d4f13d55c830369121e45325c20c9f0948d64ca56579a60f2005e41a564285144bd311847d2e45149e8a284bc831a6a88c24481147a906015c4b14c41a56699424b84a48da560ee2d88b01f5292147a9064c84b82649715e1d8f124cb7
private lemma k_b_70 : ClosedState 0 238 (0x103000c080000000000000400000000000, 0xfc8070000601840000000008100000000) := k 9 17 0x24c8906491a4d83d4928a2a522a8096178831a44d8da1643c82b82a80f90e1f4d32140b61788331ca102ba1e10242807716c3e9a6428429ea5093209b3244481f41249b3349902562db067887881e23d96e26d5314c0358832dc4c92e26c2dc3c48685a18112c571dc28a7890d27c1a4564ab8a620c594ac55c1dc5b4e4d3284494908059494d3284f12364895e13e02dc5925c47aa62987304ba8a10a59c8719a10a25e48842992a9825c51c669211d42bcc954c530488c95bc1023a842992668b784082f8c6a9a5e399360a5a8e43c85a5a05b26c2bc9f4bc17d5454b16e59c4bc27d7b0aa9125454b51d2b02d92e2bc1aa4b82da8eb381fc9b0a391f2dc26d5125c0722c8d12bd2f0969360224b88f33416e96a42a9828487042d2d26ccd58c8304b88f26412e9581cc7509c9b08528426c2d826c4baaab38aa84a52f19aa982609955448466aa65ec3b12d089514171302e49125955505b8af25c4c82049713650a52958da06b2dc20c3987a96e4b83589492e2aa544912bc252b49422c84088518cd32e407116424a4a47342c9713e04e25e2564bcf503904696aa612e0138630e4328f21026683f8231b55314c31c1940b65c922a9866ac63993612f25a5c82dd1f31c17b51d0f08d1710b942c970ab98e12e6696e8f85c818c3f96e94a56b184a5710b91fc5449482bd5f4948ea5e2da2a238814d6d0cd4bc07121c9711ab896e8f821c1cc1525c4789b42c0da1fcb711f31c66a1ea99061531fc0c61cc3faa26684b86a8fe5b8af24cad
private lemma k_b_71 : ClosedState 0 238 (0x103000c080000000000020000000000000, 0xfc8070000200840000000408100000000) := k 9 16 0xc926cad015a4888911a63815a9b98e4fa7a5584dc9f9362ac4397209d99a4d8ad0236cb85e9f95613657ae603e84625ca911127c10e25ca910f0ee04ba965c8464f8f60cd0b73d43352d2b42e26687a89b95f5154b2e410b31c5ca5a5493611a01fa6e47cc709b2dd3d2ac2444dc8593e22ccb18c07c26425655cab67c5f05097218e5680196e4382ac4b88b2dcaf0968b2a529f84b8ab13223427e4b88b42c12e234c702f98eab94b2dd1f0a106390e28e4f95a18e5ba1e009947c4b42c9707c4f4ab4ad6320c0555dc730bd00d15a4f8ab54404c8e63c4af0591020ecab54471065087aee59c21e9e90d6841b23e1216ec25edd83615527a474912428faa2065c7712c2b54b03b8968daee2bd6d02bc3b0ce1b815a1d83643af6548334ad0e72bc9b0b580dca908d8f5114af5ec3b8762ee4596e0b70a92f41106595a1165b9020892a42b4b7354136568658c917a548ca2ad830a917a28e67c348d997a2bcf11561361456240ce8eaf6548625670a910a10a2bd1f222bd96e978a58c8888a969f92f46c19a32cad0871365ba1e06aa3e28e5dd892a53b5cc9302987d25c46c8591e1470f158c9711e50812c8708e07b2f426e11243a5622c9908890e1eca104b26c9710b23cb9021c892f43344757710e5c821c6691204b12b19cbd10a5c9520a95ac1725487f15419c1643e86d1fc4ba4a0fe7a82b8451024294217712c43858c4b10e4282684dcb94a4879ea4c96e16b0961221cda336e9b8122adabe2f697822a361d8b795f2ae15133674c59c9bb66af8508a94bc4b04b8b9026475164f144428a4c87a97a25e42a5212f5151b5ad2b2bcd3
private lemma k_b_72 : ClosedState 0 238 (0x103000c080000000001000000000000000, 0xfc8070000200840000020408100000000) := k 9 16 0x222ba8479ea6983b88b08891d2429d8484f51aa9b84397101c9061f4694ac30e4484487610e41a5e698258188f111e428ba8ea8593e09b58c13623d5314c4749306991e28424c6a90e0f12147d2f423c0d21786326cc72a40ca4c81d4d11424883a81f4d926450ada1322440dc4d89f0d52656d23404b2445e926015a1e08e1551d2449b14d27a4bc3884292f3545e932a880691aa1c87521448851c392349f12f046d114bcbd2641d426c85284d306f11a23a1612146aaf60353556d1a42142ca87842a3a2593611d154cd2a4b303992e1021c41d44081c88111d58c630e663810e31abe07314d3b11b39cc926c31c2164f86393610b12c9758c17a1c84d992a99060aa0d2154c712210f16c34846c8f0fe1591d06510f07162c244990ac8eada4d842843c5b0564749b04d88611a1bc391c4154488b186e1b24d8fea884749b19a549665682aaa98e60a90ae0f86e0995a42ae5e9a62d2b28920e63c414d15d110891225e8cd34c1bc27c7305a0ae24246c448e6ba91a3a85ac6f06f00f6508cd444949a69b8ae1212229b91f1ccf52bc16c26d0f050aca04eaa90210f34c318ae13226c25c4cb0a2485e8a10ae13725a1382484990e26c66a5e1a58506491a1121f4a908d0ae56aaa2a808e3e83e88520c9704b44b224a908725a4a4ad354b7
private lemma k_b_73 : ClosedState 0 238 (0x103000c080000000080000000000000000, 0xfc8070000200840001020408100000000) := k 9 16 0x8f09311e6990b0958c742c0e411650823922a386a88591e889a64f834c9718e03e9064b8418cd31c9911d0f521e16528e958da12e459a611601442751c6d116698ea0249122046d20c214289924d818c12e4189b59d6327cb906d10a2244681647d031c6d20c499120184832f42691206d3547d10a5c811c592349710f02a97a4b83e8fe214a103089a08899a409ea214992dc19a3683490a0b718e3346d06d25d5309707f12ea98a60730735449732c51c51c4b8355472dd1f03892e2450b02441f42d2b0730c72440aa354b725d5306d0389aa23e6392e2458320c14b32c648e208520425cd52dc17b1b43f99a0da5b9364995a11619215aa990610611625641abe03ea5e4acf50831263a865893215511c41ec4ac234184a154c830368764996e0a627c256168ee0770a6448832f466820d2b2e4d32bc2245c82b52d1ce4d84d91612d2b40fa1e83e88f3247b116a984b84f83d1ec19a3e8b922c43c2bcc90cd03fabe474ad26c2dc2dd1d08f3247b54c5302f48947410f0ec2996e3345795a01b06a478813240aa134bd15e48811e3386d0ee5e81b45e87a12e204ad1425b8c915eb981d84daca1212528d81da5e09b6253b53c07a15551037876bd912c9817c6d1e23558324c10a4d89710b078872112a393e0a64b83387724cbd03ba1e0449aa9591d12c10f69c5319cb70958a61dcaf34ca9
private lemma k_b_74 : ClosedState 0 238 (0x103000c080000000000000000000000000, 0xfc8070000200840081020408100000000) := k 9 15 0x12e2690209312b26cc909593d474b31725488905589b2042421841a81a4e48d090ac20fa0d4210c910238864a725482dc970288e25491207124c1c95a2a80735bc0f008a221797206d0ee4d95e0af1664e42cc311c43091a15e4482c825c49aba0fe8e8e25681924681cc9b1124c95e08104d264469361ce5582691e5c823c830188392041349926c39c4856d081544932b416440840972234b35542bc03f8321b49b2041a6a78639364c97209912b26cb9225651d41923648d0698ea15625c478ce5c8578b922416425c0c66488924c712b40ea0c624cc91c424c8100935ed51184811b24684d8d309b09b2341fc670faa8896af25c8a881fd512dc5793206d0c65c84995a44aaa0559061f4b715504d8eab7847ab612118440aa25c815e309324481642e431093205212b58501b47d2dc1362d88e842d4118440ad20e205e5baae10b4ac7f2e40b918499225652145640c24f49cac24c52f04c856b0240a5a04d8e2408aa92d2140930dc95ada0754dc214aba56aa91a0835441b23888126c24c9713723cad4841265683886105c9562cd512341412048d09711a5c822c83264b747c0ae5b84588f04a1364089591f264b9444f5
private lemma k_b_75 : ClosedState 0 238 (0x103000d000020000000000000000000000, 0xfc8070080200840000000000000000000) := k 8 17 0x9315628e156338e734439cc705593215a6881cc953356d099087922688cd03a8792642ac0ea1cc650128ae4a932658d112b09e9554c49095a668e21a20668731d4388912b4ab1fd5106f09139c15a518508911e49f15609089e4284c851c9f43415d372363c8a389525e5181ce25e52b062b8d882bc790823a84d0c22b214a3a86109a0d855886ad83c83c94a2454711c28c1bc1059525413728c4aa7a528aa5e8518ad851ce715d48c792945598e09b2b412b214ab0ab0795642ac91b0aae8344ad4b4a53352708792125e3d8930910590c203086e2090a0ae1848694524427caf2541294ec7b0ad02ba6e4a53b1252eaa393e048a5eb884bc5751c931e407d1bc3da5e5197a0792944ecab31cef
private lemma k_b_76 : ClosedState 0 238 (0x103000d000400000400000000000000000, 0xfc8070080220840000000000000000000) := k 6 10 0x1a411f25e888584314855d21a11e11e51828c832ac5690a08895628c6125575013c832142483245f21a08520c4aa464a4909460920ee4289527c256324452bd45
private lemma k_b_77 : ClosedState 0 238 (0x103080d000400000000000000000000000, 0xfc8070080220840400000000000000000) := k 8 16 0x5d15c3ca4e07943d5f27c12b6bc9f42c02d24495b260488be1cd0b18c1228580b21e4390eaa8a8e438418868b2244216478730e408e9b92f2163593e51828c9108729428c21c9106b2148306b8de06358c12e27c218c6b5892abe4bc6b1271ae23e49d5925e439120e613c07a4484489223c970418ea164a30358610aa889220aa1222223084a4292a04a8855044100d8634570728fa7a494912b4ab06521609110a4a9562bc122294ab15e27c830310990ac23863b0664c28a958fa0864a827d711dca30694890fa4381640d49110a4a86b90e558078ab2bd531ec01f47712a39a5e26e9d89290f50c04d8327c1ae428972ac4ec9b95e24a5182364895625a46c4953b2bc0e69d90b27c10e979460782144b9560bb8e6a193e2ce11161ccfa5e4dca318c21425a3c89127c1dca315493
private lemma k_b_78 : ClosedState 0 238 (0x103000d000400000000000000000000000, 0xfc8870080220840400000000000000000) := k 9 16 0xde27ca303994655827a419560ab1cca36544f44f44f4a30c18ae4fb0a4282ac6380de1cca3156689216941462acd16153d29427c14a42865d431cc10a448ad48cab08f05711e3c8ac8b184f58357c9190a558c195e24a6390607d4ec06f2556356c435470e705d0de27c2444bd3d2c20d91f56ca38720ad02544969d3d0655749294a2bc3e88612f65c65da30418f21dc32b060871e439a862b84949109b92a578731aca311c0d70d6b1831c790da4193e09e95a4a84a84888f1ac8518e5584884fd7315c0be4a8244951a23b8254a50fa2185449e92235b0604ad9f694a50274954704a88f2ad1f28c21c0e64984387505290e4598e5689186388f51c51c5713704ac573240bca557c48523095ab2a39160399ae9786945711e9d81da464993e08b18e4484f046ca504908d90a489922b89325425c03e25c9525e488d65583c89b89b8762c8530d603b0a211c9f0991262f8871f428a4349f0be4a861d3b14749c8f28d4318c10f0ac3e9211ec10f2b61094a1471266b92e5680c1abe4fcc712ea1a420c718c31d231ec01ca9ea28e623c83090a8a4b404aa5ea28e623c3907311e48c6324c9f0568f20a520c4a8978958ee09da5e95921254418e60489929291ea289082084c4a690a688b22563080ac83265290488fa0731e4528b0a4a5698e5183584f9060ca1570c757c592b421c835d41574b44454d5d49504589500c5284a8638d2144c90670d72546115d28a0631d45284ba8a4b59f2252114d0428b210a48aea29410aa294d25412a1443a92225c25d9f2252f2ad0b
private lemma k_b_79 : ClosedState 0 238 (0x103000d000008000000000000000000000, 0xfc8070080620840000000000000000000) := k 8 15 0x242aa8484713d41751c47511121a0e69792310d49cd707508325a889234ac95006115c8d11e558078610be499ae0e2568988d70889363bd2d1235544c50d1d4236469273d49909192a106049a364349b11a3aaaa73895810656a4e23847d3b3bca505d028d5f0fc8d12112f46c2769092357412298a1a1111c44d8989212b42360eea894144409c30a424348d5544c5651d404a3e8458771d43bc4d83b8591d42e9422be10e27cef24e56a4a02c83f20c3babe10628c2ad2711c0498e69d8ab1644f8773bca53240725585682b8462425193e0ae90d48c8fa624a4750ab3d4cb
private lemma k_b_80 : ClosedState 0 238 (0x103000d020004000000000000000000000, 0xfc8070080628840000000000000000000) := k 8 13 0x2ac4dd5509192955427cf54c40488725589947d3d0f548404521c2b926091a424a55512f12d2529191b6542529191b1d4ab02d04a5713069190f1d41ea638ba4f8c950c4840f297ada2624884bc2b9260ce21ca501049514a458a33241ae28c5708331cab035c1ba6e2b89198e18e0e2429564fa863182a8aea461312522c8504750ba90e3888f91b244392ac1c4c904f4412549902543b24c25e498a332448c9791b2ac48c9793ea18438c907311b11b0e49112328c4c95626e12f60d2321e4fabe3f82389912124c50421d3108702b88716436aae25e6ba4228210e98898aaa27e96a461574ec55cb7a8692956043a463a8a194d4940ea1e4870438ab4848912523e4894a09092321c3fabe43c9f0cd264c712125e24221c554d727c087574aa9a2528994a50b
private lemma k_b_81 : ClosedState 0 238 (0x103000d008004000000000000000000000, 0xfc80700a0628840000000000000000000) := k 9 15 0xc8a4a24e47c0a68f92709285a91ab243827813e2986b1cc47c9721c11a294378e64480ec648a550ca98fe9084b84b90e66824e9295521c11a3a8710909275b4790939ae0f2439124f8234710870468c63882b86b8ea39a4610e379560aa8e61dc3103a8774840771d444a42108329a22c815c730591bc91029a1649c1221684888e1dd5f1e4a506504fa4249d5f063093a4a4c47121c0629092713d5648d324a30348c91323189283ca364a4e706b08db221cc7f1225580a550c4353c8703f81255edcb02c6302514a39a864f93615749447c21ebfa5a0e22452521c4b494923010c8748c0a542d2d47d7504ed4147c92ab251809b1047511a858aaa4615b1250c450a1615554d23294056298d704503d459112a08651d4411465581d446b365b408d6840108c9f4840a51d4505554c450d2d03890b4c4a0a3e0674c51b03a956021164a5484cd08d0379561fca511f4953d22c2629084c52323eae891a5a0458e25588d098a4647cc90a1a4647c23c1e43690e21e3989e0908495852355c755540e753421c9ea8e9391f2469282d69380e56b47cab3d483
private lemma k_b_82 : ClosedState 0 238 (0x103000d000004000000000000000000000, 0xfc80700a8628840000000000000000000) := k 8 16 0x23c8929426cd70528c608518c2106309561425449a822088f825ca54b4d1042c7522c35a3a84510430a554750d20471162150b08749c2108b0c52104394a1b4d11641d4ae8ac821d0b1369f9435542463d55d17d123083116255b9091a16b88eaaaa6207ab3e5c42b26e555484754b424e8f9214f4710114630da3a80830c46312a06b18c4aa823a882006722c311d5551553d53127a3893255806f18d531cc0ac8f09312a2aa24c418871cc0da21810b35c43882908ea0ea08e242af9de42c59043a624947114245812626c751041643694209b554711fc0556d45906b02aac206b5844908706323c594842113d08749471214ab0319260ae13b58c9b12109e498e604a8ae1fc8505722cab12124a24c8f27c00e8790ca24a4210835c5724e30a194208928e22856101090a24a38afa558a0898a4647c50c10a2c89f56c1fd3d14324e6b89b1312952504855f2a23f89b6153728cc9
private lemma k_b_83 : ClosedState 0 238 (0x103000d000000000000000000000000000, 0xfc807008062c840000000000000000000) := k 9 16 0x22c6510a2c8690a30329462c8669164789b013e428a54f4ba94614641844424c6ba5e359364880aa9285928c4882c88b0810859ae1cd210374bc4f013d5f4dc6b10e4284f4851b45294204382d4c471111071554a690d1cc06c9797507313d04106bb2a168e23194d15c27a3481cc690da1a8222aa9950b4711ac08e1a84ed1126256555131434752442447141230408e6909aeca82a27e42c26238aeab2a8a11f1c450a7a1222054d21412b35c1c48710c1044dcef16f0d75150b15c1de42c4124c8b0d712312323ea88e221a9390b28c95091009c75012465324cd2942aa3a9322449b03299216311f246aa99a468208aa8fe2463988f9464c90607312c236b18d751410b14c38b3606f58c6494624a908ea2943246d2841a41463a86d28420c3069192735c990398ea216244a32948931c11135c054514911466489e9a24a8890aa8ea2549909192935c64812aa293148c9091b04a9323245082a12335c6488aca8435312523a82ae4fca348c8dacaa184fd230c91329b8c712f09909f28c46c914dc2645298ea18c6142075324689220ea1b4990368518ea4c84394224a46c9150c0ca6488904190a4caa23f813c75192050946418910cd122284106aa94ac38092284a320c48c92922ab90e13227e47c928a32441b49f31c112909250851220ca2255f09153d230cd4bcd704a99a2949742ccb
private lemma k_b_84 : ClosedState 0 238 (0x303000c000100000000400000000000000, 0xfc8071080200840000000000000000000) := k 8 14 0x518b18990c728c4da220c71368889a10e10e9589892314127e90a221468f8b62820a1aae6ba4212155c3348728c4d90a14a0ba9162952125e428a107f12b51c19aa08f10bd19a3545715b09d270194f12525e84ad113546690e518ba85194a264c70294294ad28cbd02485528cc727c08892751c8728c0aa5289931c0ab11c993349b4b41922525e8a157c56d2f04d85558b5d427d8328c2a655d6125a908a1a5e9d809f17acc9615d4a31614bd470bd05a5272ae2b8594bd044a226a90e5189b52d25049d0f23e9881f89b13e2f52509891f26421c31ca327c10e9d93f2ad1104b45708f2f46a946073146639360bd28c9f5ad4d
private lemma k_b_85 : ClosedState 0 238 (0x303000c000400000000400000000000000, 0xfc8071080300840000000000000000000) := k 9 17 0x14627c4bc88851a862ea614b6a3ea08bf92f0b0a7e4ec2854156c4fc97a9e9483c89109f1560ad10655aea3552f0ba93e28d4b4c44c4a1856d3b286d28b082460c4ad1e423c910ad13b584896d41616b4895e5754845e41422a8910c71e451aba03c8aaaeb0a02e942245790498f208b12451c87146bc96909415448823e2b98e4a47909128d5d6940f2b08af883694624a086888f992bc81e22c93e3243cad211e156398875458521432c1164488f31c1431e4c719656836811a878f20ee489e231c9f013c2090a1b48906b082648d12ac0a23984683c48505d2b47314a3c80e88891f32c9128d7505295607893e3398549c24c2156b2c2948ab851aea8faca11602b91662cab1e2d28222789532442b42b4f11e5752553d1612ca0938f218e5093e11e6489156c36a90aa612f0449223257957428d651634a543022cab1420ced49921422768896158c156a9a569e8478d552c52c5180cacf946638d551d250a109f0a35d44a493b0a2e8595290339968f827c9109f43c21cad1732ca6bb664988f97511f4c431d2551c47c9f84c5252424f82c6398911e4a30d2a4a50a22a6847815a158d313e0e66bbae0aaa092e0e60aa4394610e6382144a93e0c713e458cb2b40cb126eb92e50848cad10a0956e42b495ad604a8ca78b0a39841895294a31e444427c55a4215d2cac8835c9f5c4791a517903daba9094162c49027d210e46d2252d
private lemma k_b_86 : ClosedState 0 238 (0x303000c000000000000400000000000000, 0xfc8071080700840000000000000000000) := k 9 15 0x13d0662944a89219a12f4441f493244509ae2c205190a528a157414a9da4a9382782544f32414251955092aa648825a8892554c78b0e2a60aa9714fd4148c92aae4382464949132448ccd35c444554a525ccb0489122be0e69f93623e4a44f49b0529222648914d1f4690990054a30a303b21c710faaa94a6581ac6d1e24945294263821cab043c5b1e49f03108727c126345872ac7f09921e21e9492525c2ac1e41e481294a308703128c27609d9e251af2968344a54f583027c795d56d14308708728d2d12512724acca7a1792aa52a42ab84381255d31ac28154294312244caea23e48415420824902265b9555410908909256d40a55d5314f47902c23c871574a524a248ca6380d66aada12728d4105458521413b6d4315d52101889550447d2155407328c5512f1464286384d94611f102188f2da8518aba76c6a4a18e23c1516e5a51255744906b0f2428638730d236a7a64824ccb018a82282aa98e19605b0ee4580324388b204a31366394a15528c1364598e64848ccb12624210a24d3d03890aaa99228225a91826d5514a428aa9264080671c42ca3e49d3d344ab334ad
private lemma k_b_87 : ClosedState 0 238 (0x303000c000001000000020000000000000, 0xfc8071080200840000400000000000000) := k 9 15 0x26219212356c8fa8217a17a8fa52c285e898956ba90a25e1221929784a43152d313540c91544aa462a24fd2b14723e2ea95a620278450e4ab0c7154196428955bc32465848d571962aac290827c5b8aa11f2be5c8c7355295540b70f54313b27e06491e9d93f50caa82fa5ea5e25e52d734c5210d7025e4390a6a8d72e41856743f14766cbe9732f427c5b8d73252b0b719612b35c5185e8d71f465aae262b2a460a359413eaf93f50c03d544aeb3a97a52a2835c2be4ed210518ee95992a289491f17a3245b95608fa8e2b4bd09da8a06957cb5ac247cc923c106084256a290e10a4897a156244cb3c448423eaa8aa2ca3298e9e8334ab09f03726225e909ae04f8d75ac97156348c29911f4bd0970971366a8ab0bd27cb90d51ae33450c3349312934c3dade17a2aa116429720d21295c4712626a8810ec1634ac830ce5596e08604391226c4fac63185689f28cc74b435c2244f4d71225e8a386aa8a5c8bd84da866386b996051a8e48cbd16e050946b398e13e65b6e0585792f4b9032e1ba5ea2864a765582444d946638638b90289ae04b184b917106a214912f401297aa392713c9f0b92dc6d08f11611e28e4bc6310e5e83bc5527c5b85611226c32c584250aa6381c5652e459465105750850a32f4a292904397a10e5583b992dd8514c91aa0911ae648cb18edd83613b286638770cf94648d7d06705193e638459923e89b1272e44f00949f2f4658d2af86a8d3015456a5a47cd51a65b84b813e1e92e28c3906104389f0ecb90610a25596e03288751cd324c9197a0692dc20424c9f1566b99204f89112e97a8a50ccb20d25
private lemma k_b_88 : ClosedState 0 238 (0x303000c000002000000020000000000000, 0xfc8071080201840000400000000000000) := k 9 18 0x49cd713c49c95abe23e24e27aae0bd11a28427e3689593f55d55011e24aae57cd710ea29252142142141f03552f2eaa29252f435cc92443247f48c4fc55406e979ae4281ae9793d2f4649224981d8a10a132c63848ccb1453240dc2f46492225d7525448c93848d5529a988a6a224b4cd0ba9854ac9281bc3390a19232c9115f1fc8312b0a198eaf93f06f49c634f5630d527a5145d48886a9555f417a95a8aa888112b0da18c12241831857214bd06aa5a07eaa9a216e6497217204b90a5688d5f4132418ad584cd024eb1a565b85c84498e25c910d11724f8fa5189793f09398e25ca308f9116b40c94ac4ad1f4457505e8c7185325114f4102638929963255958c196aa81b955494102438974ac94a860cd098abe10e15d574ac4f9720514928cece92228cbd0a094535cc948c15c19c19c9119abd825a6692f2e424a48848a225e82b9929588f92731d731cc0b25e8668bd15f1461ccc704498e25c63042aaa9f95a09b31cc9036a5618f4ac2ae57d2b25eb98e60a292a23c8548cd70b702f56349d2b1274fc8310c214aa82a81bc9111a4287f48c151324850ad25c9302f46baf6919060cb44464832d1107f3256305698e2f4648c61ae0b70de4285b8feb190632649a7a0319aea2829acb86e9282dcc915f0745a936ecb86e6b90a13b24c970fe9784ecd527a51414d3540dd555f4a2aa22040c642825c852f4688c92e415958cb706f12e4886893e3e8142638c9564ba82b69f93b31c4fb2648c7328c1235bcad1420a6a5a4f5111265e81c44bc9135cc9097035d552144bac610a55d2f2dc9504297211a27e9689593f262aa856a9ab783242e46d10242ac206490a5684fd552e57d33413
private lemma k_b_89 : ClosedState 0 238 (0x303000c000000000000020000000000000, 0xfc8071080203840000400000000000000) := k 9 15 0x324570658c624c5145146114518e9ead629a51463aa2488514d09512447d04498e4a403b18c49049224648648458a326444aca12122446a4a3284ec911540493c4730cb1464887892e4a93e0211b4438458d2242246534210959296245d1541a4252398c709525048d3f11e3989e9e24a9420c725c20c1474b4a2a564a4d326434c0fa3782b8978de1fc810891220fc0dea287f2147b35410a20c5d13b0279061a2488be31c7b09118cbd06512b584988408a38ae31d4509105721555324a307319a09935431cc928c9b00fa5e8c626c6d0892441214443109a0bd4b451d3b514146638c9494550248f14b416c11628d2b25248cbd51406b86231a220631b4bd4946527cb909f0448d160c83087ae609c9305e8cd2645189755c17768ca32e6a382648b05e93227c2249720c28eb894528d6308511633543021e4589714c9b019a4587735c9912e6981444c902354930a113e91ade1921a632485024c210a112f2e4d30b935c2e4cd2144a93206d2e414243858c832e4bd00dc832e4d319a4b81548b12e4f8760a112e2585f06890a28c25634c6690a4c89f49c0852e49935c5708793614324e878154b927ca331cb706390e23e948658b705c8e22245d11a4f85c9920c701fd8357ccb27c1244c412cc72521283c8ca5e8204490aa64a4a01e4970911dcbd19251859c6d14b22c3f96e12522c5d44889b28cc73542f6688d70d10b71467882dcf1172ba85c929494bd0136a8aaa5c99242809f23e4ad3d2f4f11550b74b4d5254ad
private lemma k_b_90 : ClosedState 0 238 (0x303000c000000000008000000000000000, 0xfc8071080200840000420000000000000) := k 9 15 0xf64c82564a485264529a64b8282aa99a02f106879aa04190a1794a0ae28692945324a302a8f14b41ec15417483116909ae2226493e13e13e208cd049d2d27c4c8f624e4d98e0b917c06216cb912a4f820c9713e1a934c639420932840d24189325c0c262d6328c3f09f085284515341740be4294627c214a10c70894f452d2f0c71e434406c8528ca54a40f12845c9a60b213155496902668c726422c4982c8528a109716425a1e19c530668a99a6958be102264d721cb70691460d520c518ee068902354b71924984189308b1266a8459ae02693e28cd11ae5c8cd14324e12950c918ab85e4871944d0ee4598e96854c530348ee498668c920c334a30630cd48cc747c1430c748c8702594f50cd727c6499616e16e32525087294a12b44ac648284c918e908958c904f525142638c9484410ad30e09b0765689f31c5c82b43b2dc8715703f1aa5c84f5273240509a2959065b94617210a1a25b8cb20c21420ca532423e2e44090a27a5295a6695606b89932cad0a10ee22c2ac20c690ad21c0f2419ae6a8cd2dc12528ab090235424a478d50a313eaf8a20d732c5949f18c0a157492a4e2dcab3242dc28e5551f0429464bd2d354669720b947c0d23e8a12ac57c2c6afa4647ccb1650534b49b31ca9
private lemma k_b_91 : ClosedState 0 238 (0x303000c000001000100000000000000000, 0xfc8071080200840008420000000000000) := k 8 16 0x318ce0bd0f0a324403c92118c29abe276879961965182d8968a64d93e06721c3d8568488c61eca3354c7034c97007c2459d16c8728cd508302cac3a5a2d98e4f97210605317453ca38c621cd30879aa1aa23cd324c24a1281e84995f2148f0511949f00a45d0f2908528ca6584849f09f1ecc72f43345c86a824a6a8c750d9d19a0c7504256b3a8e041a5649cd31aaa78408b9335a706a80c21584359c771de4183b8f605369ca360c0d561477087834c71494d524d7121c21c5c824c8714a6a86a9ae31d2908703085d1ec17c298da5c8c72f4b7055d4325e5b89597a32c5149e842aa226c9108505b8de26c5145fc854844f0bd142438428cb254d70328f61bc2422088714c1942f48513c04135c3e9962e45527cab
private lemma k_b_92 : ClosedState 0 238 (0x303000c000000000100000000000000000, 0xfc8071080201840008420000000000000) := k 9 16 0x5745f11e8783182e816c631de4382491e3d98e32c06925c8501c90a294490d108503390a0248ba1092e90a8a3281e53d0429ae9091e0c61230a88c6aeabe276879961234848b31c9f030a8a18e1284584990e0a3af25748724434c778f25294208f0d10c63d81b41b51106d16c8321ca305f0418961166b8a325c4d8c726428e638068946adaf2968638bd51428e49cc74946505198e3445527c0ae0be4189681c45b31c9f28ca52e426410a28cd11a65282f405d20cbd1a4850851a6344a515c2aa688cd1ae2aa17aa285ea4a3680bca31f408e428f614a379721062541b41e421c2e8c25e83492a4b84189526c0ba68887294d502858314506d524aa9a635466946043aaa2a8508b934c6a92e14a2648b2044b4939290a1087294d1095354f1007a1d8f69184b44b494aa6298a19270570bca343c076a390f27cc72dc13e5e8cd0398b919aa98218b88d718c3798e1aa12a6b8cd0cd2e4b70484bd2dc9f22c2aa0a6bf94a2643342949124c4b819c0442d8f26389727ccb021d1f0864982b81c4973546696e1964f90602532c0e294818c5b04b55515c298ee63804a2d98e6694a0b625a4a4c7354a32b428408890a6b883254569aa1466882145506b92a2ae4b8a30a88724895a09121ca5043906244d132c0611cc9701b84135c3e90a04121444495244574a284a848cd713c06e4196e13e4790a0a289e2552122c18c9767c12a4281cd3d1241242464a90a22d45614bd0a10bd10425c2459d0119220a16747348429414d834f48707314a11f24ecf92227ca331c2f40561f9221222780e4851450b0a8acf97a9081f81f885354a32e4ab
private lemma k_b_93 : ClosedState 0 238 (0x303000c000000000000000000000000000, 0xfc8071080200840108420000000000000) := k 9 16 0x55c9f88f06d0ca3546309f03f2ae2eed189299627c774ec28423c7d0ab82548548492a864bcd705481c4a51a2aa92232450c18d2f35ccb2ac24255809eaaeaa9751c42469f9530e43195607324425c488e22a49904110235c5293e6582a2b88c624206f15d572acc92b42440ee2b52912f21e106929aa548b59420971228781cc912b41aea28912840410f2329ae09e489526586b82089110e41851cd723c1cc4bd45090a1e4bcd728e50853c6511124aa394a6981a23bae200723b8f2265931cc1e2354791422c83b922878284730ee194ad03ba8a6494614a1dc164c90771920aa244a11cc2424ec410209211e40c4529523281e49715d29087ace276a39e22463bc2466b87d51c8f27c0909061f571244514ab814220952245430a14bcd70178be12512a209ae649565e821e5e8fa0a11e4d713112553424a52c9087e0ba25a505a721c0664a932a981dc509ae325450509ae345292042a42549487e12e35cbd1432624bc69c0972f4d3aa6eb892afa2e90e6a84584947d55c246ab89084f3862424a48b53d431530aaaa6064a82aa93d1b54f47c5c40761b99235d2f2ac34425221e2b4bd0a1344698ba4389b3c4b7
private lemma k_b_94 : ClosedState 0 238 (0x80103000c000000000008000000000000000, 0x2fc8071080200840000000000000000000) := k 9 15 0x6314612323c2946a90e6382946a99211e10e15954418d2739c8b31c192498990cd02b9264a84a454d1b18e439ce3255132cad0918c6026aa639c9090e3d87390614a01fa8e439233542a23bc99334544c928cb907b10e0d222c4995a28c204a90870772b44b84a8348979725483482e9725683c4632948301442f0830ec890a51ea3b94612a2a2448f66a852814a31b123d85684bb0649810a5c8b21726494668812c939320438a615a49aa64082145f0510ec09918ca69ea0c64290606b1067a9165c99a0ad2a607d14c1d87a0a63c94a2340a13d53d0f533419f53d53484830a512e3d98e5b82b2534cd49c20c438568cb28d5b04113d0504c71969088212b5048899a4182f83bd2760ca307308893223423aa786f18c2aaa88e66682f873a4e55c33464a5651ac6b5865818cb71ce4182f85ed572b6d1946978398a9172324152658c74841cc548b919206595a2a4c71929088202f8e615a65aa202320c2f96e0c720ca93340ec6582dc3b196cd8238e643aa60c91962f818eaaab243854804a418b9594b71372c6634aa91d544cd011c338be21d9f13762d2f48cab03199a344344639aa0b21e4204388528f2106519aa056906a9818ca51e4c704aa9e079254498a229e1f8568b90b918ec18c66696e0508ea15a2a55331c2783a8a501f8b24685688d2042142aaa092d3d4b904588f19c31c832a4cd2acb3
private lemma k_b_95 : ClosedState 0 238 (0x880103000c000000000100000000000000000, 0x2fc8071080200840008000000000000000) := k 7 12 0xab1472d6638cd05f09090a22cb715e0b596353cad9ce51cc702e4b7504cd60c095a425b97a09917cc708706b0bd0be4187b2dc0c74f46b2ad6318c294178d10559aa5c8738528992e43027395a1ea0810ea3594215b60cb19ce2b22b418d4e57f60c2fe9b97358d3b2ac27e58c2ad5b39c5331c1727382996e6694602f887116215632ac2ac688d52e4078922b1811d635acab0b19562e4e731c73
private lemma k_b_96 : ClosedState 0 238 (0x80103080c000000000100000000000000000, 0x8002fc8071080200840008000000000000000) := k 7 12 0x15602c9465281e92a5b80572455324c0570ec8305724cb70730a4a3a0d608758d830428d618a7a276929220b1a7a358871b4ab2f427621c5295e25e11b15c4092a10628ca52dccd08b0730a5132a390e0e60a317d6b13d54cab14710e28e54ca52dcc7
private lemma k_b_97 : ClosedState 0 238 (0x80103000c000000000100000000000000000, 0x8002fc8871080200840008000000000000000) := k 9 17 0xb930611628d2b05590f0f428c428a51655709314a13224c4b0214b920c1b4ab25c0ab54c830ad24caf0af1a215e34411d54caf7040122cbd04c91b15c4084b84854146c4bcb920c18c9091628ccd04194a09586e0238764380441090e2e58d1b40c624c3743c8304b2ac9702c86e519aa0a608d11c2646720c12558c11a2ac4354c9190628e5190e17124617154c870bd58c830dcc705289920c2649311d09520c4995e27a1574f541057a42d29160da12a498850af156458958a528cd105089920c4f48b0a108714a2645928cc705287a906519aa1162b451825624628da7051856c1a821469090612a4990e055c955549ea824c99abd8242419722ac21c05521c4a87615321c2c6438b96346d14b43c83156106519aa0b90b881b92ea392321c830239065598e025541242418a30408b920c49b064399a0aea824a4a312f0f14a4236aaa824e4b70931160a0972354830b922cb7029885244909565e8358558b18e700e46a8da2353927eac93d21c83087004f0be2083b1b43cb02439061ce56946638528930479ce5599615e010a82484831465b8519ce0932dc73b0616e28c31c2e4b714ac18c666af654863815a4398e334e704749e95e2ac851ea5e8155504a32e41569c92931cd507d024c97184549ea15e21c9509513908325c5686e12e2a50f04a906519aa0a32e40f495344504146d9851ae20be559ea15228cd531c0b955d4d1326696e0548a3354b704b96e2425797a08321c2b4a303995a10e548992ac0ad1cc549561398e07aa9a5b8993348d0548f53543d443cb7042a526897212133aba83d4ab0873555d0a3242aa82a4ab4f4c70474870870e6558992b408e8ea489566899627a141654e705b0c715e2e475264cd1c551
private lemma k_b_98 : ClosedState 0 238 (0x80103000c000000000000000000000000000, 0x2fc8071080200840108000000000000000) := k 9 16 0x2bd1109e94d3d46a9221565097a32424425447822c7d2cc5782b89e81a10f2140ab15c596d5751aa488598488ad28cd12f466851992a882accd06499612233424428ccd2b4244c92ac334b30850c93345995ea88e20429e241866cad23c03b9aa488872b4a3047a3a558121624a52cc23c4c8369565799a24612214f66c4121c1229b8ab28c2ac0dc2991e2b4af32406720cab16608eaf2c2839c670be156324555541562f5894949100dd3d25439c39c675ec6904c9ce0dc0a4478558a612232b12529965481acad0ab2a445854c811564387d08d10a5782148312a1e22ac8707703ba364dc571563e828ca1057264f52f409517c5b429e00c6706ebd8d20631ac3b818d8306d54c8312d254872a42a41a42f4411eaa790a0fa519aa10a2bc05eab8b61925184a84a91616642864946bd829825442aae03e87657872368a365c27ac985b146a89a207d264534554a69328d80f49509946c3b03d57b4bc1ea215b312aa993720412a648a918d2ae0ccaaa4a8f55b40be21d530ce05714c8b5ec6d1465599a5b819c5692a0f20d1474590750b22a4ad07d27610e5582ba788ab4bca394609e8a63c9664882c8a4815d3d26eab92d4743c45ba8e368ad8b316e8797a15e0792cca509b8ae15321c812dccd02baa612f26e2b8812dc554a98a992f55c07e3696e21cab324ef
private lemma k_b_99 : ClosedState 0 238 (0x103000c008000000100000000000000000, 0x802fc8071080200840000000000000000000) := k 8 15 0x21e022d589b90f51c1ec0d64f87b2a41411ac9f2b55b06102045d0eaa18738f51549f02a8b65284681f4551ea4f83182f294a904e4594dc9390f2dc27632c4b493893abe7a93e0f52e4469ce5682a2585430f51ceada4e0a8ac657c1ec250d7104430811ad372ad8305f02f8b657d230b2a860a615a3bab69389da1e0a914128c65a863bc53c9c841a8603099d2f48351c50c9f9ce8d89da4e12d51d0f59c871630584bd58ca2a863bc2fa5e416e548bd1ac3c8c60ad0940b70bc9f15a5492d28c2dc554a68c616e3caa69b8594bc81cc870f2b18a32941834e4a12827aa4e16e2a42a456ac25350f4f41520b74b4ad1544f44ec2dc4958412315440b0a5694a2aa4f4f50528e229a308a951521
private lemma k_b_100 : ClosedState 0 238 (0x103000c000000000100000000000000000, 0x802fc8071088200840000000000000000000) := k 9 17 0x12122c3f8154309460c2579420e215a409527a81541c88d1b40945d04ac3b2bc850990af0aa05728c184af3d45d05acf515c4091a21a15c2562b9ea4294209f0bc2f8a388e2341e210a3d44951c8d8ba25618c870491422bc79294d30610f20e21060fe33e4293e78a5a0c27a810ea79262ca10e7882e87915d24643cd715d21d974b4184043aaa5946d14ab88e27a95208724a3883f8a08e29695a6a80fe24a7a13e0af60c590938494b47a9061065588d28c1fc5790e02b8c2154f50a68ba428a5284d10a387f21c0fe3d946026a8e3886f0a1851a8e4bc87025d6721c6f18425e3d90a4c80d6b290a0c6046a381fc14d8f4ac4b06306d11a12b0dc9382a215ab046419ea1214ac0360a6258834ac6d2bcb7051420d9d2dc558e20a50f51759d29a308515b10ba2a8518418518ba5b90a68813ea090e14634c2b60ea26551286518d34ec5b09696e16520c3a94625a9790a1452dc2dc13625cd313eb390e1361712d64189b2dc55809711d8320c9f4bc13e2aa36882246309467a9aa01ec418aa1b49f05b8975044d15e969ae5c85084dc938da09346c95a8a35818c51c834ac51c8d93b51425d0f02090603084a4188da8a5b83546d0f22764983c93e69843c5b8d720c514d325c2563089d92b344af59c870f51471ea14b614d315f0d7614b8a9ea285b8b390d4ac52c959ae21e0ce906958b8a86a291d5441b56118420c25cd30ab2a4a102793e0935ecaf12e68a5e0b60b65846101e4399262dcd30d325c08a479525081247516505d0d6d290a534d14f40ba42834a96af205d11429ebc8a7aba42b3aa289e9ea9097a0146389ae1f465055214a907d26452807515425b06aa826eaa85188515c5593e2054300e29090a05b27c43946a18c612321e4f8ab11616b4dc2ad1b246a187a8855447f15256858c850329ae0d63e8a52a41ae548a5042aba4f9a65e8124751ea2640fa558a52a42940a515d5d27cd32bccb
private lemma k_b_101 : ClosedState 0 238 (0x103000c000000000000000000000000000, 0x802fc8071080200840100000000000000000) := k 9 22 0x1d9470f54bc8781a425cf51740ae7a91a5080e46d10f1dc49428c28d2f2467a9421233d49295a6b82055507f0ae272369426883f84bc918da6883d52f24625e1e43d44b4210211b48720c1c47a95a549aa07313121c23c28d6d1b4189e218403b2dc7d21421e208328da23450ca381854704127c0da3088d06106b9aa2146d10435c3504114a32b3a06a96a5e14a8792320c05505787620c2bc6b8d6438da05321c851044c95a15e1e21c83593d0c48f2a412f25c5b95227c0c26a8544d51e22086b8ca2145285b90f264830af1460428ae2349f18c0c24bc908ae5b8978a33bc7d078a964848f1e42c2a794d14a12e0a29ea2a87a90e6983d4970f25b8a351c0ba1e4f507a82e82084d64c7334c54a5e48cd7053406a5a12e28c4551452a1e5085351d03111d1843685290a2c8518ad284d12f42840831a4204419ae328a52a40479ae32952a88398f50551fc23a4285550c0d24f8992a4ad021d7128c42821c8f0ee0d62852f097942a99a60129326b83094a5497a6581ce549960ab1a4508bd0a916e3445ea5e27835412e3e8af2347797a0e72a4cb1e4b3
private theorem closed_b : ClosedState 0 238 (0x103000c000000000000000000000000000, 0xfc8070000000000000000000000000000) :=
  (br 78 (br 81 (br 102 k_b_0 (br 151 k_b_1 k_b_2)) (br 102 (br 122 k_b_3 k_b_4) (br 151 (br 74 k_b_5 (br 53 k_b_6 k_b_7)) (br 158 k_b_8 (br 165 k_b_9 k_b_10))))) (br 83 (br 93 (br 115 k_b_11 (br 49 (br 85 k_b_12 k_b_13) (br 85 k_b_14 (br 79 k_b_15 k_b_16)))) (br 103 (br 84 k_b_17 k_b_18) (br 108 k_b_19 (br 133 (br 99 k_b_20 (br 84 k_b_21 (br 94 k_b_22 k_b_23))) (br 143 k_b_24 (br 148 k_b_25 (br 158 (br 135 k_b_26 (br 147 k_b_27 k_b_28)) (br 60 k_b_29 (br 67 k_b_30 k_b_31))))))))) (br 93 (br 133 (br 146 k_b_32 (br 150 k_b_33 (br 158 k_b_34 (br 162 k_b_35 k_b_36)))) (br 135 (br 55 k_b_37 (br 67 k_b_38 k_b_39)) (br 141 (br 144 k_b_40 k_b_41) (br 143 (br 147 k_b_42 (br 119 k_b_43 (br 91 k_b_44 k_b_45))) (br 145 (br 148 k_b_46 (br 163 k_b_47 k_b_48)) (br 147 (br 158 k_b_49 k_b_50) (br 149 k_b_51 (br 134 k_b_52 (br 136 k_b_53 (br 142 k_b_54 k_b_55)))))))))) (br 103 (br 32 (br 39 (br 53 k_b_56 k_b_57) (br 46 k_b_58 (br 53 k_b_59 (br 60 k_b_60 (br 67 k_b_61 k_b_62))))) (br 39 (br 46 k_b_63 (br 53 k_b_64 (br 60 k_b_65 (br 67 k_b_66 k_b_67)))) (br 46 (br 84 k_b_68 (br 94 k_b_69 k_b_70)) (br 53 k_b_71 (br 60 k_b_72 (br 67 k_b_73 k_b_74)))))) (br 108 (br 89 k_b_75 (br 94 (br 70 k_b_76 (br 119 k_b_77 k_b_78)) (br 87 k_b_79 (br 86 (br 101 k_b_80 (br 99 k_b_81 k_b_82)) k_b_83)))) (br 133 (br 58 (br 92 k_b_84 (br 94 k_b_85 k_b_86)) (br 53 (br 84 k_b_87 (br 85 k_b_88 k_b_89)) (br 63 k_b_90 (br 68 (br 84 k_b_91 k_b_92) k_b_93)))) (br 143 (br 63 k_b_94 (br 68 (br 147 k_b_95 (br 119 k_b_96 k_b_97)) k_b_98)) (br 68 (br 99 k_b_99 k_b_100) k_b_101))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro c hcent he0 he1 he2 hdisj havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  rcases hdisj with hA | ⟨hA, hB⟩
  · refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, false), (129, false), (130, false), (131, true)] closed_a (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1, he2, hA]
  · refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, false), (129, false), (130, false), (131, false), (132, true)] closed_b (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1, he2, hA, hB]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2.result

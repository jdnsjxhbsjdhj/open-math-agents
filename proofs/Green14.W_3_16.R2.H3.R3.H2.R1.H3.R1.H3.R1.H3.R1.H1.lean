import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H3.R1.H1` (i=4, w=5, fixed=[], or=(97,99)).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1_H1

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

private lemma k_a_0 : ClosedState 0 238 (0x50014002010001008000000000000000, 0xa8068000000000000000000000000000) := k 8 14 0x351d404796a16a5a2e84b92d1541330d45d043d3524a1a8491d42069a83ea5a2aab20751e2274b30899251444d4246478ce078832168b604723c571d412723d211547713f24e3724cc93a3e10347d3502ea8a035605354346542bc2bc9d6e53d2544942aa8f90d0e74953f03508fb325a8d313a9a829c738ee998fa1e256af209a92d46c819ce36c45c679a61ce5d8af3a41172065a89554c12a2e84d51f24a5a85a8ad2ec47c9e99a09c93547c9296a20657839976b794523c089aa29f84fd4d4ad2100ee5a9ce8f92b4d44d4574a2ae207d15a3baf292a361251740498de0a83d1f45503cda94e4959252d4f101b647af29a89543459
private lemma k_a_1 : ClosedState 0 238 (0x50014402000001008000000000000000, 0xa8068000010000000000000000000000) := k 7 13 0x4850309092729c5da1614e24e4b5472468b809d594cf2165a84f97617e55a2606b05ad3d1acd106b1764795e12e06543c4b91e5a84f95607127c4f4a704851b254af06517e5a82d453274f31ae01393454711d03254cb47c4b4998cb12a2650d
private lemma k_a_2 : ClosedState 0 238 (0x50014002000001008000000000000000, 0xa8068400010000000000000000000000) := k 9 17 0x1342886784fa1e699764d83b2b3a56256246c58e628a34c086959ce36d0d1170754ac17e85a7a7886988fa0636c8f29c13e22667a0609f09f57d1f3cc6d96606a0220d44d04f46f594828ca102429560bf1a633d0b1ce17636c7984942645921449aca03299e9a93940d1305790b24c5da5609719415e2c846c5b254bf02691e22e17946d351494249512e2ace712b08f1212bc4fa6a2929693940d1f0d3012e2554747c5d9ce34c6da360e747cab3a4b504f8bf2cc36ca70f32065586784f4f31b65386785384293329679a1a4f8ab2ec23e4f50319e57826cbb12b29c21a4f840d4529c57a2e2fcd33440b2408990064592042c69a85a8f85d8b544c23c1e8899762bc48c1a29a93947c2052b16424827247c92a923480d53502d83d215250bb414590e2b2846c81a6a0d62165a8f1495790e409985aa16c8a4abe80692ec590e20aa0a28247c564a4a6a10b645251254156513501110a10947c898720b4bb08d90939cb5042a3657aa210f3348485449a85a90812c9a8aa16a34885b2256525081a6a74af2268898668668f129c57a0608fa0645cbb35c2fc55a169e95a09c8514675f443d711c448414d2a281a4246c84822345911051b6a4a6601346710540c79a4e45ca70110a715a939ae858678d70ca95326a90853a468184d4d72167988192d03d88140c499662bc13659c33d5b40c14ea49aeb7835cad15ea9a2e9e849c9f09f15e8b90f23615a0631ac5995e16f1c41563e8b31ac9f0194ad11eb78bf9275f4a740c4b42987b12706a10e24d6f04988ea995a15a132be94e6b82ac53a5611b52443c84af2569ce8f80e2858f335c21c4a94e2bc55a1a055cd719e5986796ab28121644ad35c0f12ccd74f424e45cb311e67a060b327c0e24fa0635d1f44c9d
private lemma k_a_3 : ClosedState 0 238 (0x50014202000004008000000000000000, 0xa8068000000001000000000000000000) := k 7 10 0x11b43c2fc6ba564f445c45db90b14ac989131dc44c5b82752b29c850878db2d44ac8d94627c2562528b94e09d4ac8696e1d25a90a12b2528b851a363ba9222e04b0e695a1e36caf043ccd0450f24e94e047a266796a02a8e20e49d2c503
private lemma k_a_4 : ClosedState 0 238 (0x50014002000044008000000000000000, 0xa8068200000001000000000000000000) := k 9 15 0xda04602b17c6d67443c10f22e9ca0633caf1810fa0f63a81b59d10315eb08c29a29c962288032118de0a36542cc5b4206a8a6a4a4ad146ce8568a352439025c6a8a63783786355940c23011d3d2b4e70598de13c13c2d88e05b08c738be10a298720298de1ad590d70d747c5b04f02dab22386b39c2905f02b46b13c2f9ce02e0f62380b8d62d8222280b60881903ccb71662f89b0543ab1a288a4816a2984706417c11634552042624358d0a09454c4868720d44f498817853634256a086556d2ea9e8721750af6a42f0d5210d71ce8488f9051020ae35c2bc5b0a305e2386a20611f44cb09454e451026a128511d4b3195b901196611e04b35c4e4932b402b8ca6ba3e02184693a065982d82385b0543695e11311ca30e409b0ac218ae146278258958161466888e1662d86a0d505409b5d5211d4226ac889889ac2c284a52b515391459d035c0966b9261cafa0908ae39c5128c5790a388344298ea1460f347c5303785b40c9b1141612da9c86a272128a20b781e228ca12129c6d8cf10f19ea78d7087845d612a2be9454cc94a5615925679856d591940233cca73451f043ca30fc147272518b540d330b547d1367479
private lemma k_a_5 : ClosedState 0 238 (0x50014002000004008000000000000000, 0xa8068200000041000000000000000000) := k 9 19 0x6781953f07c08711e8f9ce8490208a07a102c6aa64c8408e256879822e9e91333d031b659808a8488490d2644b825d170cb43c869e68f96e047c8483e309ce13307d0304fc1f1840c60e5451e4651031b64794e0790c22364a44d442d2912154d7d2aa2d83092127242a3e08d90f4ad29043c734acb106b11e4c42fe958f34a403715a2cafa12b1654d018439102be8308795352902f86e17708d6f4d417c79a428d856a122128ba3e73825c738c204ba3e4796281826c2fd2b226878b736c0ca9a93910f20639d3133cb509891f43c8485a81dcb11a28183ba4e8d833c750e22c50d15311f46c0ad91632d532368f8a740c738db23c0f31ce08f97e2e8534ac03d174afa069e8b207a674412c402515c10311d2b1546741cedc8ba24c3d2c4668ad1c405f16c81a3e05387a2d58d4ac991cc24e1963880f45b264539e612605914cad80723887951ccb2368fa066a95e15a0712b45a9ce36c03895a6ba1e19673a6615a13525249d3113509713c2b53123689a1e11b2b45a9ce26226225c2d64cc8111ea3842a4e26a49c4c48143d1340ccf04107a0c2668939093443ccd529c36c67812e29d3143c6799619e29d0342ca3
private lemma k_a_6 : ClosedState 0 238 (0x50014002000010008000000000000000, 0xa8068000000005000000000000000000) := k 9 22 0x4cc28c2c8814f44b41d4f1131256a2a165381d4ad19a0748ee5c8828568d614c9d19a4f834425b1a14e9184795657a3e0af14916a11657a3e9688fa72042c5327c9d0458f257a7a8b8478a392324e24ea794e27225a24cad0478a714d4f47c16a35804e18946334a70a72bd2b09333a28e9893544d0f10b09d2168b848ca7056ca74f50b51c0a619a538af1d44fa3e63843489a8e25a8580d69e93a04e84789d75c2d5890b56e40daa28b5594450515396e40975144516ab88ba15e5ba8e5882d45389751d0b45c2164792b03ba2e89a4e12d53c24e46d4f4c489a1e10e3541741a151c5d1d4b104954f44c18cbf2d4262a9885956434cd027a6a4e485855875079226af9694f45893a8f9e60ee1252d421e156c699a2bd2b046d4727a5797e58811e9191733456c22e668ad164af29c0812b4538ea2628285c4b4a5a4e415a0ea2b55329ac68a6a624951b08d95a2fd0904255328e56a1e5a82123ba4663a3e21a1052b51f07905b8c62058d4ac9d39c226588d1056c5f84e89707ca742c24653a0602fd255e4859628da4e0174291034d42bc7516aa883ea66588a792b42d0f09e8a612729ccd16a639b62364141623a88d9e6858a7053a4a05b8ee5889d4ac31e256a394e12b51cbf42c42c2ae858ee8983a52d23681a2e20614753c5bcbf4b44fc42d4f46c24c0855aca71361174b49c9316349fa6614529c5fa169591343c42c42c53a8e45cc734c2628184fd0b29e4d8928a312d26287843c0188789696a165f88d84f81065aa4a6990f21428e50419a2d4ad29e9a9390d34f53f40d1333c2265181252062e8959250942561e8832150b0818ba214a734c29c0ba9ea1663895887926519720428d617ca71720da1ac29c5c88e25c2f0a702694e2e52b0450a717226a7a2993a073a3e13d26a8fa0642d052b4d7
private lemma k_a_7 : ClosedState 0 238 (0x20050014002000040008000000000000000, 0xa8068000000015000000000000000000) := k 8 13 0x17d4850b034a666a40678e282a4e0b7156869054cd4102b4558e2055ace388a09176b5614cd395940974f43553335c0172198cab088b93f4f5330238330f29990b4acd70b336d6524c21e4f81c4b31354ac1ac4c45b0bfa6a4c4652b4d703c83495a0d207b0e4288ca5c8095472be519ae1ae0974cc939662e5174f443c42855a661660711726b862d48046389663a82f845cb30da38813c5f2045c95a15b1ec8d8a605945f4cd392626899e10f23c23ccf2c50308792e0d614c9f18e12e16f2b4558b327c43cad815a360564596e7985982a63280e4072a5ae2328f65ca7a0da1c43483881c869102be8459722d824ea39395f44e56f1bcad35d1f
private lemma k_a_8 : ClosedState 0 238 (0x4050014002000040008000000000000000, 0x200a8068000000015000000000000000000) := k 8 12 0x47c5352b0c28d296aca0128d24280a46911545047c5388f2dc558d23281b69396e2ac2041e6538d211b13c1cec09931cc39c43cdb49c3108da1e3ccf14d45340ab5041ac29ca5ad23e8b91a40450d4a720565215a911b09b1061b833cb1146878f302bd2d43cdb0538b336c1b69a8124714b4b109b03512d1447116251aca13f0715654f0588a71468788d9ce3cd3512d4c429c29c69525751d40a34fc57d330518e22e52d02ac711a541069172a4aca0b1136968a48522664fc25628e52d6d0497047105296851a82525651d58d
private lemma k_a_9 : ClosedState 0 238 (0x800050014002000040008000000000000000, 0x240a8068000000015000000000000000000) := k 9 20 0x429054ac4e409f1023596e99a2e0692140ca389662e413e2cc6b21e0490ac8b2b50b1330999475352b04fa962c401f4691ac3cada2dac0a962c57114d2da9082bcce99153d590ac90ea4a5a0f21591e462c2bcc70568f6b7aea3a814d2c6b89592a2188795bca9a0a1662acd54f42bc15a91858a16b791b10b05cadea782e4d713e151292b795a4ad7d087a9ea6848ca6ade54d3d4141ec5696a9882cc7111e13e2ea565310a711e1889e853485a90d710e1ae0ca204388b15bc0f0b14b4ad4d42bc0f22c57f09aa565ad275f407b1e4438ea35cc70d13553940c22e5685110f10356c858f206b0794b50306b0794b42ad6942d3d12b10b25629827a43852027852968d209f13c712b52105950f1d4b13cc4140510e2368fa20d2b052c6b1622424f50502147d1062fa362668ba560585583c8c622c41484a7a07d11e34871614650828ca0d645c691620390390aa389621625c8828d2368368358b10ea389162361ac812b4e7
private lemma k_a_10 : ClosedState 0 238 (0x50014002000040008000000000000000, 0x8240a8068000000015000000000000000000) := k 9 14 0x39c63b16478348790690f2c581341ce568d21e58b1aca702bcad40c1e656a2e59822e819ce09a0ca3c88189f1a424e31d031ce34c470738d21a23c91e5384e503033cad40c6da4e59ace15a0f636c6994e063a4681852d0345c24e5389742c8f091a0616b216818db49c22e8199e59a9e12655c29cb4a4e0ba8db49c85a0690810e1c8ca1261e65b8d20d51ac439020a716e32813ed494e148f28b8515170a715a85a126b8818046879a624220a56891a1e31d0329c12314542ca740c1b62063ccb105152340d0b23c2660f29183da4e818f329d0f042c8f40ccf01c5232368198ea7814e2d52340c9f82464b4a701a440a46484a71d50349c42ccf56c24e8180a0aea58d0528a8194949c94a1629e0ad14e8593349c24d2943cd74c440c848485030b914540c99aae03790a5388195aa3a1614d27a8190901bd032cc1bcb90afaae06919c0d2e18066d828d2d3cc33637a0653a1646d27099a0a14eb380483593e2bcdb10b082a1653814e518d62c4af40c29c10235810223a6a518519b699815a3688b24d2935d0f10b01663c90524c42aca0d60a25ba926b85153d09a2bc429e68b838826c7d2c420c879171050d635d3310320a9e819c7d13609621c6b2c46d045c6b2b41569694e408162879171ac6339d2b
private lemma k_a_11 : ClosedState 0 238 (0x50014002004000008000000000000000, 0xa8068000000055000000000000000000) := k 9 16 0xc62c8252a88b218cbb0cf25211e3196a5c82c89f05913eb280e729c8711e2c86583350b5949f4a4690499762bc13e2488508b892154bb1290f30cf2ec3d91e6681649313e5a8d219e19e4780f11dc4926c4799a10e104a32c4750948410714cb26a4388a1e82582588a072082968a603788a1c87a08a5590a1e60ca6b82584d149092a52c28969295946501903924c5b0299463790a10e22c2124d88b1bc2d89203588a1c808a0690929c870cf08503309593519c87194d70ee498499161e9761360678a60a64f8722d81643388f8b61bc9f11e24894823d0f02186703d034d44510f0cb42c3c53d033d3d1034c5751d46502d8ea0e74a49887208f47c0b63aaaa0a90a66828d0b08f93e11e5b9e600e4438be4983591e8f9ce07a07a256b781e4b447c33c7392627c518ea8196a40807a21d1f0810899022088735c2068999e49813156c4939c21e9892b35c9b01690504989f414150811162287a19e162458930cb21c55040825ab29021c87a19e5590a51842447c8193d262409ce08126c54c399266799a0cf24c4f95e38823e7383286901ce9e86610465204d70409ae67926098a362a21471bd7f4ace707135c9b0471e62166788190b35c8f021c470872ac08821cab0f6228e210321e678e708990f0f4d720406b90a23c392ecb90659ce5894608f4f42053108fa5210211e4e4788ea9eaca0959ce33d0f0e70114810e2b781e24d034d40cb42c739560d247a0a6681ce4789f1a40e4712bc6d
private lemma k_a_12 : ClosedState 0 238 (0x50014002100000008000000000000000, 0xa8068000004055000000000000000000) := k 9 17 0x1542c88f0298aa164971365d8a30154971165d8a31b4082a6649cbb59425c498a31849486983296a043c3d35c7397642ca3043c8b9a628c870de538539561c80a88708194e1a65b92e12903297620c3109e6383085db52369362ac690858331a434c870690de21640c7396a1a65b92e03b84a0640410cc418d21ec311840824987b1349b0bc87220639c6b8c2518ba428018a924d9132ed0b019c6527c0188c21b54731c0d414c44c8587a3285527c2143294e23e55976053cbb25c612d413163408e9aaa28794681823e4b893032832a5636824aa38ca16c8526cbb059c8529ca305312e639ce09310311e53814c6527cc71290550a392621c3d12e5d8a728cd7019435c8521c2ec9729c1492150f28c43c43cbb26c559a64084b84fa1608b19e418498a743c899a612b28c4b8498cf44c31d0b042c9f14e63a2e6b88f8214a316a95831d1f0b51462c89591f555350a30d143c53c9f09f4ad3108985e23e4c4770b54ad2140c14e518c739c7d
private lemma k_a_13 : ClosedState 0 238 (0x50014002000000008000000000000000, 0xa8068000104055000000000000000000) := k 9 16 0x12e14647844cc70ee4d85f90f1ce1ce99817e31c930c66d9031e68583cc9747c49c0b281a6a04b9265f94f4c4cf1f422631d031b61b621653d2d147067832a787997e8d88d90b03ea9e3cc73a3e1554849aa262a92e034c5924cbf28c1215b425cdb1e6858738c72ec9b1d40db0d32ec18e209263387b26c41885804e8d86117424cb725c2dc9f1563e809e128be12b23e4f84251325c830818d331c43cdb26c851a409b39c6da520db2064d85f9460ce4fa162061664987993e8f824c51a0614627d3133c79019e5d8ee0ee0ba228ab82f1d4290ca4b8a30c700ee1e839104958ea498798cf10347c9f156599022720cb11e9093d5541710928693d10b00d18425c3d1174e5c504b6544509b12608339c2061390e15c450aa9a85f89b0922269ca4a0ae0d124c4b8e606e5314ac6710655a0a368228176a391e2a8498af08181e51a6a047a72484555f42ec28a3083d11412e398494af146478aa96844c8f08ba7aa2825c8f0418ae13d21aa391ea288a139155256e45d0d30de1470a9ab22e81451f0474f50300c90d43cdb1ce5791e1031a24781ce2c91e5a85f81491e1ecf108f8ee39ccd08b8ee6992e22643c33c5a8e904b8cf1dc4104b9a638a5a07724a1181257f4ac1843b86d334256148149165a9ce21e659360658a22d48f0369ce0821b4cf26ca31d41167380158e6958b222ce710f36c93156040c5751ce719e05739c4792609591626ce72ac26c4794e66823c5ba1e089a0643ccb33c1369883a8a38cf0c50d39ca304d855c5d24cbf09b33c28cb734c7d03b92e0cd26d2910f05a8af24c196389468d8ae0b2082a061485911424e0c845d3d23e818ba073a4a1a34c49a9251142a8ba1d4a3012c291d415415c2e88a1b659b720451d59d3340a42fc590ee5a91e051887136818928871065786a03a8629e85784789b0c52503505191e26c31133675a90a424e818538934ac89925164f11e4b1
private lemma k_a_14 : ClosedState 0 238 (0x50014022000002000000000000000000, 0xa8068000000000008000000000000000) := k 8 15 0x16614e10f4cc5395a06d9165f96248813e999ae0ad46ce70489aa35c43426256a36738db4fc12c0d4910210720f10ce99895a5211b0eccf1c40864a88504f13e2884a88e408d12b41cc56c21a42c730aeb78de5088687305505694e21d6f1bcb141c08e678959ae11b216178238821cc5fca19070d74ac898e2244ad05e439089a6a26a4e507083a36738db1d53308f033ac610751ca28e20fa11e4aa9ac1815d2b52d29216508434e711e58a1e5180e6308278f253829c5189e5f817ea0a1a4849109f17e568b103c81a43ca1e3984c50f28c4d92a1090ee9991b0ae917212438694a4ad086a3603ca1e27819c51a362b8731b445962738518b136ccd
private lemma k_a_15 : ClosedState 0 238 (0x5001400a000012000000000000000000, 0xa8068020000000008000000000000000) := k 8 14 0x8f0355391d42cc8348c4e496a2e1420b941d2312345c13d48d0321ea394e0f2050a1e9a93d4147481e42d88b48c1dd1b39c17445c16c3daaa15e29d471d487a060094650c22b93a28421c3d84fd0721e9d817a260e91ed032e41723d94e6ba3e12545c8d82d51f054d8d47c898578a351c47c89a723a814610a2633a0611f11f554750b520d0708da0e69826289ae641d0f33c1a60cd47c6d8d329c5185985b4538a30fd3f04c4b314e81a3eaa8ea04b9aa2744140571958f2d61f81e85e5c807d3d29d1f35c0a75cd3143d0b
private lemma k_a_16 : ClosedState 0 238 (0x5001400a000042000000000000000000, 0xa8068020000010008000000000000000) := k 9 17 0x1ae1aa1474ed0348440c82a4625a48429e818d773c40c6b856d2d242da82a25d1709d84853b45c859722165988286b8b353c1a23c85a8b352c90a5a2420d6bfa720af1d44385987e176c8a7a81823d0333c0bb45c87a8646ce747c06989e5c8b752c0d72e45ba96358859292362bcdb08f28d0d11f01414f48f33d2110f0ca16a2cd3927a8f833d351352ed1b40c0831425d8b347c28c3549aa7a909ae14327611e909766da2607b4a48984193948406a2163e8a101aeb28f2478a14fc1c43e8a14ed2924646ca313b12e1174144a52113c0711841c8514a4859465c80f2429062724795e23e27cb741c19e34d0f09091b53c8f867a1e81835cbb36c2145d8b306f0af0378620d48f0e23a85150521440a0608f40ccf10f34c29e5d8af36c1513b00d218ae6194bb032aea9ea261472ec59a1628e19161d1f12d23e87a060e223c1764da1e678859a604d842205470329766b9b6a681b5031b611f40c698db76c03104a3a96a2b25853521ade8fa06905a90635c598c21084287b0d70db20cbb1662dc3925d31
private lemma k_a_17 : ClosedState 0 238 (0x5001400a000002000000000000000000, 0xa8068020000050008000000000000000) := k 9 17 0x174551d40841c8948aa21e8d843c534fc7d08f0670c4011c5d56c1d23c770650ea2521884f2140ea1ce29a523e9360b2021aaa818e71d4b3030a1613e94812e838354a4309060578a61ec831d40a642813d070e747c40d0b19e4b8818838e74a49b1f4690530ea05533c6d9061060aa0a63391e4f80ac198831d4b320420c0e90d52926c20cb30418a657804254d08d614a49b07388259867841a0e57b36042c272068389b27c164b31f4791072261b65a8b3046d073a46d89f8a483aa7283841d0f35ca30d30d32368396e1ae59a520591e41740ba8992e22cd71ce29605b53d0313941cb516e8f8055236898a63a83a87102a91351c6f23c04f47c23e47a4622637a8e3b823e0e4551a41548102ee3387323c22e1fa3e43c5510f0f47503392d23c8f811a1e369ae11e53c0530ee3691e0a64fa8e1ae43489a1e6d825274a36043c551b51f20c4d9ce5d851806713c2d872164a30a30f423c03716d072169e80dc530b6518971e47510706a11f4f46d8ea1b63489e807e2d86e3a8f22e94e508418598aa2261694d42c8c228a01c56947d3d24ab287a3283381845d25c5996a0591065a843d291032ec40d0b26c2528386b88348442c67a0a538858d71765190a11340c494116238535fcb1a0e08b27c538539466b88384f92e29c51a1e0174550e41842a8420f4971071ae16e4b90a418fa047d694f4550739760aa8f8e220404d47c2d29aa522a89287a3e842c5d0748bb19c46c968ba34835913204b5284b9
private lemma k_a_18 : ClosedState 0 238 (0x50016002000002000000000000000000, 0xa8068028000000008000000000000000) := k 9 17 0x1a4af2b424a2b96215a34c5aa160b13c513013a2c5474b425d2953c4a4bf84782b9470b115a5f89b4a41762c4ca8c296a9e9882c5350bb4c499a2609497eaba568782525094e0ba02e9222b89591b1ccbf14e58811e948a720448805343c750fa0a214c5144ed3f21e2a87923c0f4974a40f29492b29ca11a202f8da5081f45523c094a72c4a3043c694a49084ac1a51b2429490b21c4f809e508a62524842393e0951350e443c754a49091e51805513c4aa524848f2c49d00de43a369084a89b042aae142b281a4ad0cebe819b715651a450a8243c870a321e4f819c6925d290a10948ae1351ec732fcb12d50710f1130aaaa8a701bd4f28e8591312b26287976099a5614b1c52943c9294621225602547115c0ac874ac98a528789589592924a859132065d89585da26789421130da14d0f0712841bc4a489837aae2982f12d10b20690885a523691e03aa7a8189492142c06f4f50317689841d2902b82a10e398368ce9591343cad107015d334ac0ae19da712b21d2943ca313d15742cb3274d7
private lemma k_a_19 : ClosedState 0 238 (0x50014282000002000000000000000000, 0xa806a028000000008000000000000000) := k 6 10 0x99a2ea1814696a8698857820c8792a10223ca30832bcb508d92128c5793a04eac64190f2e507051c8d91e98814e3a89156c8b91b41d03
private lemma k_a_20 : ClosedState 0 238 (0x50014882000002000000000000000000, 0xa806a228000000008000000000000000) := k 7 13 0x4b889844ca32645c9aa09487a0ea4290224406f23c6912204291e348494852e4488b211719c4790204a21c772ecad07d11e10f0e62181cc5f1c422e83890a2610e8f8da05b21c8108994611716d4b27cad04d90e0690cc11f40c8ba265684390626c6d1165d819840d0522cb908b8aba3e04846752d1744d032cc9d
private lemma k_a_21 : ClosedState 0 238 (0x50014082000002000000000000000000, 0xa806aa28000000008000000000000000) := k 9 16 0x2364b5431291351364b5434c429c4ec4ed350d54e496a8612a0a1aa65690e08b2d4bf46c99a3e03ea3629827d1f00ed3f14d1b65c00c2085a82f14c23e8d97e046c99b1e27a7647c4709da6215a4351b19d470568b51768f90e8981cc17ea38504590ee5689546c2365f91343cb502158d22c68820d3321e5a816d1b11f43cad2740a611d4304153326a8d9291f44780474d53324a8984ed0f13e4a82362c8c2264bf11e5a83983b13e027aa69d91b20411c08e2c86b54c912b413b5251b24a689462b608e1ec5b116023aaa272b190f47c8b858ca34953b01cd0f25405b13c472b51b2bd0713b22e09d91b4854f4c40be568b30b490f4d413a3c89556425c65cc28ee040a6a45d872b52108b95a2ca11eaca9ea596a04712e27c7711e5d83985f16629caf13100d64a90e1dcad15ea999a8f847c47c5311e56847d4b2cc28e43d6115a13f4c42cd330ad46d3504b84a8ee2b5474842742648f4e4b50b909d0a602b51c6f21e5684e92e27cbb1171532c2408be94746ccd0038afa2990223d3115b2428d93351c10298a1e51a2622647c09d5d49502785b2d413a23946898a3a369a88fa7a17d2b446ca382b51f254478de05604cc8f89ead91b1ec4702395a29c5b61d2141d030274bb41409d136419768b852d1f22e8790704e8a71669e82425c8f612127466a0a4251f07b07d13a45a0e02d95a8f90743d3309b09101b45b47c9899a08506d1dd1f2ec5795a2620bb2b44a89747c17528c90aee4244856d41cb509b0ad12e5a972013cad17d1f0605754d49092941c9d46c12d53d1714f4c446d0740ce7
private lemma k_a_22 : ClosedState 0 238 (0x50014202000002000000000000000000, 0xa806a0a8000000008000000000000000) := k 9 18 0x27c9b4f42d40929292144caae19d4f29c09153d1b12b2521715fcada5a0cd4ad654fcbf42c48445ca101e8ba5c85f840cabab626d230954848ba8e0731f404ca562c8e64a83996a26a4944943b03e8aa7885185d2e54708b06a1e236828a958b24aa7a5882c5570a108b8ba5885a8a15049ea4a0790fc42858ca2a7e43892878ae60c2b297e9588689292b55d2342c2c45c89292301e43b87e488488a090b4ad632b29f80f22793f49491a9e538b70434d116a8d813c9516a6a95e998a185f89093d53c11e2143496a2547511b2d633a8e08529c5b80b2b790e3785887505885185256d67c9e8c22ca278b2b78f12fc2540ec0e6748b25a95e95822e749212d458a7294803986a0fc868d64a95e2721b44381ac9512923caf16a3a84b8af153272479062449d41c14e53d3305fa9e948859730a3a064cc4ed2909b1169189fa36a78a882dac1a8e4cd2d236a1a620af2ec4d48b85790d102c899f33413ab28a685914d26a5bad654d0502e50519a5386a97e8580351b45a895644b114f26266a5202c85b92ac8962a8a562860a787a4184a96e998544b11435149ca4632220a99a56039b2258839891b3e60cbf4a50743c11e4384a50f06b0256caa664f573255172dc21e8394601f93a8b90f02c2859171d53d073254a705d2ec21e839465088584850510f1949d04ca662ec851331f420e5184aca712e42843d2b24a4c8a116428425251a1e23c8110b01cc9942c5d8ba194772e4d7
private lemma k_a_23 : ClosedState 0 238 (0x50014802000042000000000000000000, 0xa806a2a8000000008000000000000000) := k 9 18 0x26a184084194692551f09f8a218447c7d01849522c1cd2943d2b0610fa13616c0c24a9168780f2358fa39a660d20d4128859071ac08fa6a2a8391a41c439852c78a260d290a7a22e8582f86f47c6d00ac730392546927c08e16c9f039afa8f9028180a2a58d605e43816c216358e68f80caa58d6999291b403da6a2a8218a2348048e24aa1e04f419c471ac1504a12a088a200951f54c510910e2328851340cc16ea99611ac3103a8e22845522cad083a062f24c42549fa568984ad1320e098a828990d4fc0725682624341f144388b082a86111d3514954d2b06d4b50f4cc42439d210a28254568d6bba5610d4ec2b45dc5bae60a2aee23a7695b0687a5251847c0723caae858e7042c9f55c2565bd2111727d4f0b78b625d1f40c42c2540ad4b15740c4ba3e45966086069414518e60a247883029689a6a328198a31c450832833a0a09aa3e4f5050940ec2690e1ac6902528f88f9136c5651942623298d41451007c1ac0d02a2681a438a3e128ca25c9922c0bea583da0625cb32e42440ca568328711a405119487084b903328403da3e45d7928442c4f51f22e4840e25688f1068986609a0be5688f08318420c9121c12b2665088f43ca31b41068f80ea2895a06a4190e0a11c4a3204bb
private lemma k_a_24 : ClosedState 0 238 (0x50014802000002000000000000000000, 0xa806a2a8000040008000000000000000) := k 8 17 0x27d3b14e5c8a100ca1546b2b459a664885689f12b24a242568b94fc21ac186557703884c59513f1cc9c87a3c4a11512b41f4b960c2545c97e95a1e05c8ad41c818be16160c245131532de0a985e508b90a103d1425ca9a58d8314d44d2b0ac8da96a1e2261e220e4095a01ea563e9724fa6602b55128a9585352b25a99a1e5394610f2141d406601c929714870663791e36847d0f0328da15529094a1e788e21252422c85188b0ee389721751296547501983390e3688519405f1946d0b92145b01b85e26a4a50f0f481089821e3990e8faa64895a08b85f0a31dc398aa0338ee22c551a4164914f41dc390399221c44095a08989e8e9174208a315407c3d20402daea89905154591d42a65147302f0be40833885a5a4788990f3c46d284bb
private lemma k_a_25 : ClosedState 0 238 (0x50094002000202000000000000000000, 0xa806aaa8000000008000000000000000) := k 6 11 0x2065385082c48f14e8683a4bf46c81a8e09e48c48503016c45ac608e81811c578de99a4613f4cd2556c51c16a2747506356f13c4295a9481bc4f0af11d3346d0708687626623c9192d50d0f
private lemma k_a_26 : ClosedState 0 238 (0x50094002000002000000000000000000, 0xa806aaa8000200008000000000000000) := k 9 16 0x47c99004d1b00da3616c4f11b22d1f08d8da09509546c8511640a5256817c4da361362b87308fa0a0fa2a8ee0fa4596220609583e3983a8f24a94e13343c0da09e4aa1e178508ce26620a4a507042a3606a1bc21d0f13c2dc8b47c13c04a8eab696348d034f4ad067041a8a8784da06083a6abc93d41441c0b6415911ac550830ad16e278388e64a86cd0708f90f2068388e21e0378620dd3f41c8f8d64596223e52c2429ea0608b4f4972cc5c93a021e4352b23634a524cc9500f21c5350d45901c51b2fc6d12b0958e61e81cd2b1549519a5880b283a6613508f0ae2c84282788515c4792a34a525684188f015aad8d646d07045c3521a35a564a8819664e95e2422464b50f12b1228d88190f01daee58d1b1072754713922e41c98857857a0e2964c50f4ac0a09691d433a8e43d0702b4cd2fc83a5626d1b01ec5b08f16440a36a1a5227e43c11604f2544590e1bd0f4ac1220eec394b33442812a83a1e0856552b1cc0b222cbf0ad17c5b04fd6d2623e8b925d1b026a4c4950872047306b22d0f48d1f081a7e0a6aee879171ac04743cb708d9091bc5b8be15329a8d9171dd1f03995e2524e42544ba421811ccb11644084b81a44baa60091615a21e5b8670952bc47052413a3e53ce907d2c44a8ee1622545687d04e8fa21e4a8ad5dc848d68388b88ba0659a665a8206568a113c0adade8d88119402a636962be90546c3b05d204a10a10811428d9728f823643c810692740ba4087509ca563781a439aa65b81336cd5328e8d8ee5084384ad1b1641428d8ee5ca3e2f809751d0d43c10e2dd0f0a7876164af4ac0ec15a378872742744b8b720406d122508b1644770a11622ca3e418438206a78de02b286868296caa5295a1e3687726cbb
private lemma k_a_27 : ClosedState 0 238 (0x50014002000002000000000000000000, 0xa80eaaa8000000008000000000000000) := k 9 17 0x15e53825d2d246a7a7a1611772dea593e14b27d2144c1725a89d08b83b9aa1025c96a1aa0aeb782cc56815cb3176bf8960d65cafa09e1e52d10b22e8293a3349f09515a236598b78d502b88727439a4635801eada464795e15e53a3e14e21c5882eca390b23c57a4613525a5a8a7047b7616a2bc2d45791e29c5353c10e29c6b2b51f002716440ad6266b79463345794e958a789723e4ac1463e89f0971332ed1f2569a847d4705902758351cbb23e478974c51343c1629182c21462d4f127d1322e15e91a6647c16946c2464ac55544b10518254472bd230a117206b2745193e89a660a72c46a89c82c48713ebb9812d423c25c95a1e29227258afa4ea3e9a84acad0bca8e5882b45395e03eb025a8ad55448d4f1410de95a6612a0e656853535272272b48a988f554b509f15a4ea3e9082c4910b18e629c99848c952c424247c95354af01d48703a92a47a460af021d2322e36ade3c4ad5049d12b05895e23d23113484a34f507
private lemma k_a_28 : ClosedState 0 238 (0xa50014002000040000000000000000000, 0xa8068000000002008000000000000000) := k 9 16 0x4ac47d7d08990f5342b28f9475f49512313314947d7d00a258942c283787d30aa4a9a5a860c584be8dec380518b11f453ac2aca4e0879471f44dac289a660f28f8b0a56b2822eb3a6606f59c8b99ea28354f109510e0f12b45c9ae958b19751aa0751aaac93b61c524047254ab162a684aab2af86a8354f16f41c430aeaa0a4e047b2a0a8062062bc9512b5751d40d633848b2aa284a8ab355230e713348d1709c92a12a2acd50b795a03f254509562e55f47d3d0a89620ad07e6b9411a32c41563e84a81bc6b0b943c28d411f49f027c5b142518b935c10f5844f8ab1f4cf4cd1317330e04728c569ae21e05b28cd75945ad6f00f687ab23e828c5e49f11325c7d11c2bc1496747d27c6b02b69d8b6284a335d33149161292c881e26b8b0a56d2835d615d55f1bd5053d49c022c475ad792725885880a70edbb1ec6aad6ac81651b5792725893d03e956acabe15925415322c8f0a658ae60b5842a489c962bea3e045a1eac8a993900dab799711c3ca1e4e5512c422c0378ea1e447254af0a3051ab24a94e9993d48c2823e8ad0afac24acb104b2be8fa369a829a2a8b68da4880671a54d4e428eac94167415757da11395353d095a82b685209195a29c6a8ea05381d04b2b4755d54115328e9a80ad89e46c56d9d5049ea8e9a96d24406329c5aa8e0478a23a87b35c610545350754f5470478136dca7a288ea56962bc89c84e44e49e896a692a05593ea6867811edcaf206b2b451a829e9591d5750ad0518ad44c27abc8ad15ea7a8e29a9ca6a13d11e579aa3884383e8f611621c5b12e0368aaba93d51c5a8852e521
private lemma k_a_29 : ClosedState 0 238 (0x850016002000040000000000000000000, 0x2a8068000000002008000000000000000) := k 8 18 0xe2948b094e2d4181194302076be8c24aa5208d8736052927a56813528624b7a26a42d814a4b503789749c9594ea4842ca9a5246c05385e518a195a2d52909393e9ea762d85bca482056f2922b6a789e26a0252c29a93b5a42450516f5046f49c918588c284796e2c450cad4d40d749c49ca2ade236a1a6a1a814943c4b1ae5b81a9392c45392a023c2988694e2b458ad2212b9a8609d94629d691f565086a860a75a47d4d47504a8811ec4d8c2848d5b13c1590e31c4b96a9488d93f04395a938b1a460a31bd2b42c4a402b4a53923c21e94843c691aeb781c52925c4f51ca110d09f15b71427c3a91e0964d8b997d21a03512e848a1851ab693aca5141a627c4b254a700d2a991b43c4f8965b8c2834821c6b14e93841a36b295a9482924f8a626c48c18e4f92b4a451505242538292b2a52484ad42c85
private lemma k_a_30 : ClosedState 0 238 (0x850014202000040000000000000000000, 0x2a806a000000002008000000000000000) := k 8 14 0x5588f1729491705bace4a89a8a71568288d8b3a5214142d2b00a3156b0a728991b4cc42c5050527295851a52b282166b956ab90a0c79814ac5592a0e241843c0fd2b1176049514e095a1e45c48c8bb025249510f22e41ace0e220d791ac20c106b3a5610a87a1a2520f69191b23caf11b0b789e25d3310b06312a10b4ac87b2258820c6303106318e428f128c21c1e46d2c412cab8b99575a49559d2912b2261572d29493345c91a7a1674a451d1709eace9189993d44d390b4a1e0a22564a8b14cc58d0b434a1
private lemma k_a_31 : ClosedState 0 238 (0x85001400a000040000000000000000000, 0x2a806a200000002008000000000000000) := k 7 12 0x9d89f0a70af56d390972a648c8da0a0b49062d86b0f246d2104f8d749c1568f917055a3e1ae9dad2142a0a861428989ca469e8ad93d04184193e939171e406929c79146a1842a2646ccf0538af4ec28648ca716e3c84d53b23610f28457ace2469e9462862828da4294829d1f0538b51a455a4e2420ce5388f86949d6306b01f46f13cb935d0b
private lemma k_a_32 : ClosedState 0 238 (0x850014082000040000000000000000000, 0x2a806a208000002008000000000000000) := k 8 16 0x254252be855a8a0458de82879594a490a0631ec12a5584a90623c8b09e8fa4e09b4842ca93921214a305649516287887a5202056129d591351352728f839a522d20d2a0a7a4a81bd6525215b27ac397716c5794607e2bcb149c8ba76085132418d710d2721494e484afa414731671095f48295e1164ed0f02ad6756ca182728f96210a4a85a8f24184357b0672764f94e03995628c950f26ba4e15b26aac8564a889e5c83894d2a215628cd715ac8839d592a22b25457d26abc878a7a90826c1ec5f52721a4a8b159c535214a413b20c4fab21722c48b10d2bd174cc1462bc47043837a8623823c6f634bf95a0de424524a290920a9988f93b28a9a92943c26a5180c27385b4d575094b0a2fa4d5794854746c48445c908e60d215a2ac85047c8310eb1808e4a9562e4d71cc16a278559ae45a4e1212b51b04789f214a342c1351f45b0828379334e56521513
private lemma k_a_33 : ClosedState 0 238 (0x850014802000040000000000000000000, 0x2a806a288000002008000000000000000) := k 8 17 0x830408e22424292a0fa11f0fc02e958de27c9509f09f10a3e8831ad271cc25242c276a1a3e3780ac4a49da8657c6f20a12847c7d12a9f838a664584851f08faae4384281f4850f63481c84a557266378e210a1ec812544d92e0214952ac42cb98128428d605cab11e938e613b47c9481021791c4408de2424fafa8f93d25293844c6b12a99916116084afa45a3e25694a1e5680fa3892e01547c2568f90b12c2669a89e9354142d24151f4844f04b8de4391621e26a11f43c87242278da5c89392102d89e22614295a1e089a762d93e9989f93d095895ace87942027e4089e2ba6673a525185092122e21e94815f1bd2721e45a3e1461211f41acad0a98ae33e3492a4582148b21e4da660848a12153344cb7
private lemma k_a_34 : ClosedState 0 238 (0x850014002000040000000000000000000, 0x2a806aa88000002008000000000000000) := k 9 16 0x6f28c28c7b24418411b28d810a35d4750af20d471331534ec28e9a8848b116e8f8524a8a6a4253346c4ec8485656f4d5230c896205182f5bcc9a36b3a5287846c7b0a70a12bcd290a95809195ead828c4746d6f13cad0869620b143d1f22e48c48448d0f27e1232848f8de09e1562f92e2dd331470c0a6a4fd1f08308e99858a528d843d39021d1f46d814ac8b09aa464845c846d452b6a382c456a1e20a254af04a94226a3e8be21e11b2568794f1bc1d41283886f0e6b395e13913c6711c09e1ccaf0ce35a6606f056b024ed1b16f12e8793f4d4256a89354844d4bea728f804910f5a4a8a6ac89620fa0fa51853d3528a438a096d1514d446c8b8055149559c90a5208baca415394f46d0a321e21e0ab22cada3e27290825a2e9989a86053547c0589061d569282a38a9828d6751d0f014647ade2795a9485780deb789e1223988e0ad59cb08be99a3627e46c5152902b50f2668f825d0f15a8da6a10f47d594ec28a21e484b7082a1e9aa7203788746c8b1332c657b02958c606f28c29d5b0b193f4a48b82548fa1e9989a92110f1069491f46c6052b6a4028d1b11c53ade2795a0992de11b43c8fa6a4354924481
private lemma k_a_35 : ClosedState 0 238 (0x4050014002000040000000000000000000, 0x8a8068000000002008000000000000000) := k 9 15 0x29e11e2151f0b145cbb01a4950750961c8b19022986527c16226828d2d22e4d82fa3e0518999311bd3b23ea688fa6a89810e3da864eca743c236a7838a2e31c53c6391744c16728a438b12ec25a45d65045c7526d6f33c4ac1235bca329c8ba66095162a7858a5694a1e698458d302dc651595842dc5daeaa58d616e4a806552c6b1469984cc8523e9585c8950408b651a76878134b317212d564870ab2550b13312707d4ad4d00e46516c34a7609f8ab176b98ca0b30bb5cc654d51f44cd713304a4b722c144a351ca7812a2c48f14ea782c54f4b423d1b058a6289a1e10a05e27653d7525459cb488791b44c5e4ac92a9a84fc87ace94814e688b121d2d47c5a4b28ad9750b2ab2438b14b416617f4b49490e44d6550442c0d642a6614726668a5aa2a2e7984184188f18c598538588b62764b8af2541e62bc53872033a464185f2ec870545431e6968a88a3a5210f50ca7976252204a748c17691a2e0a393f185350b148c43c0a20a23884728cbb091ae2544b150d1b26c0632144c90e29a05b81645a520d65da9617628ab8811467132a883a87116e949629583485b8ab47c5d8538166a7a3e46d4d0565272cc538b74d414e67a8a4a84a8309762ac87194e708518e35c24649ca3057c6f06727d2729c28e4780ce37a4e53ca71666ba1605da8e63a36029a9e4784b47b06112247aa205e0918d25b8bb23c2dc57a5616e28cd74a40952bd2b07d35c0a9896348a12dc9b4cc12257828e4a42f23c4da9e44cb143cdb
private lemma k_a_36 : ClosedState 0 238 (0x20050014002000040040000000000000000, 0x48a8068000000002008000000000000000) := k 8 14 0x10b2664acd70d733c42c26438b225e416142d2710b4ac33c5ba66b2a0a02a0fa2ec56833c150ea16f0cc4acdb2ec4aca3047c51564ab1c40d71bd33285650999aa06d97693816b49d4122ed680cf12c510830e4710a31e5594cd6558408195a0798561997638a3e03931638836cbb14747d27256b2847c47c9597628c71535854e413949ca39ae27e43c5fc27e828d55ccd71e68f8518ad01c8710f2aca0a8189386b9562dc1a62586c44d0698663897628c34cb73540212e4650254cf63c2ac51ad60558a36ac710f2ac8962dd055353105598d1713553109384d9760d25c8a31c58506150b0d52ecd71b61ae11e614bb19e8181762b57314d1f5f521
private lemma k_a_37 : ClosedState 0 238 (0x820050014002000040000000000000000000, 0x48a8068000000002048000000000000000) := k 9 15 0xa5afe5d8974c42b25d8974f43442d4531060f617629816c26ae641a620bb15a29a6a878328d516a28e1323544a8961bd85062d65564a3b3a0a606d2ec8f032af256411eb98acb460e8b933c0e249c4387e23c9f053cb514c1c42cc8f194c74d45bc15314c9702d48f0f23298eb983a9a29882acd53161721662ecd5016c390fd6f27c0ab2043cae652cc7017c7107523d8b25d3d05ad3d29a05d846c8abe5f4cf05304382e5693e1aa0564798e90a060bb4d42c53913f17d0bb1729a93143c9708b0558b91c42992e03f0e21a48f1725d93e087ad623c0fcb322c06522c4391e284bb2dcf316502cc2114d28e93854cb743d790ab17638a6a0835f425441aea04f88b084b917602b09a4596e9a820c3e9562dd395cc0ab20d3503e8832ac5bae6298418c58960965bcc58f604d22cb704187e17625c7b057d312cc5c9322dc1d01d445af20c2205312cc0128f6dd8ca5c85e07b2ec2ec5b94229a7a03dab64381d54b27c0e227882827a4e2681444844d0b6be95340c154a122c1722448704889a2848b01ec3508a9a9025d8408b704c46d2ec8701c44d2869a93922d0f2b4d7
private lemma k_a_38 : ClosedState 0 238 (0x20050014002000040000000000000000000, 0x8048a8068000000002048000000000000000) := k 9 17 0xf62c23e89b0d310224422c2987989e1ac43c1948b0a66d91e5d86ac9f0710711bc8b0d719e3d846d3523cb910f09e0811ec1b48f2ecad015a37aae6b95621e31c0ea4d53113134c8599e07115b2b53527a16d43c50d4727e0812b4418b30dc1462b4951062cdbd4c430e4cd470cf4fd210564814851735c1666b85a98e6d8f316c2cc0458464a9462e52b04093e090abe339165689f84b11e12121c1d44fc5b0de408991225683681ac1522c3d9720de0de27d572cd3d010eaf8de5684155703547555d2106d49c8f2ec27a3546355f2969091b021d5b4c4176118a781caa61f91e2824e4b304f59115f14625d6b0a311ead8f61531b4bb35d270cba621276448f13512728c5c9ae9f82426b84385308735dab09421c4c45312135d7751ccf0a98d728e4788107528e0a351d2103cae6505274f41769381f45311ea399e63867851d7d01f44dab251d65585330d74ac54c272b981899d5854715113967416a32af21ae1ae3289b584a7a66051a666ba569a868c9584785348f116bc9a351cbb0a58be0be2ea9d93f544a399e20a2d4a3827ca30338ca665590674ed7509b535334c50f031aacab65ed3d0bb4e41029e83d89f4e533012a8e02551c4b018aea5b49e90290a2e8180298ea479272ec5a98e12e11b2669a93151d0f08598e1624cd0f34c4c44cc17c4cd4743c97075037a620de4797663a0617625c45cb73cc07c49c6f0478a64249aa8e06a1d40de3380591695a6603a1344a8998b784ac0b0a6c883f49ca3abe13328e45d5f17c51c21c4d03525410e298ad17c1e43f4fc29aab850c1d15a9391723d3d093a0a127256afa7a4c50b35ca1
private lemma k_a_39 : ClosedState 0 238 (0x800050014082000040000000000000000000, 0x248a8068000000002008000000000000000) := k 9 17 0x9485985e45a86121172aca6613915c1222b8af1ec0f62b9161bc18e9c80468d90e45cad005698afaa588b27c1165c8712ec5f09f10506556ca5afa03291627d0509e5c8102399660b62e49f2b40f622cb92ecd701d455262bf84e4bb02ec48b9ead8989395f42e58b12c176bfa6aac88d95b06aab646d5f1bc09708cb151c8f03c8955ac1e41ec8292156c5b09115a5594e8182ec53cc195b23d31063a7a4fd8b020c3f0b123d315f410a3485992a1e458ad61060835f43c93e08f20a544a7a6250c04fc63415754c43544ba7a4ed8b002b23d035fd315f5590e44141436d4d5236af93b08b1060f26a85c90a10656ad624e0b5b36288d54c4252568a74fd7d019438a62484b90bfa62beab23781a47312e25a62c6382d4ad5f4870a716a3c8c78558a73444f2050b033061176172b98ca10e14c4a95a096ab24d457004e5da361315f50b286568d121c1a24390531c5f10328613f2860b825a40ab24145342c9d94e05c8a75cc650a710b21cad35d0f1050388854148787e06515abe8414252e47b17d1215642a69e9214141065d86543d4304f04a8ca879174ec15a3281025d85b2b45f46ce7
private lemma k_a_40 : ClosedState 0 238 (0x800050014802000040000000000000000000, 0x248a8068080000002008000000000000000) := k 9 19 0x4ed2727e29649c1ed432569e921029a761275352b018440976a88a78a7a9a5252702ad835f4b7a96988a38b7a960908d6b9ab296807410e58cc712149db53542ed8b4f40ad4f56b4a50b0850811ec4840d69393e0ca214955f40a64287b31c0e20f682a624e422c20ab58769a82d81e44a84a902378571cc0de9594b27c25a8592e6a89a84f49f3cc3cc1bc731312d63cc5b1ed6f07b05b25cc72cc10b4c49c8a22be4d426237a16b782962f916a995a08b10256898935284bb02643da7a52c6b13103dab22580b8458971ec5647d4d505026a368f62143921cb940c27a3d89098b0a24f89092d1654e439087032a7a4c82994312c10a16d4b49eaca43850cc720c3951c1763885d46a8ea2553d252408458ac835b02998f32dd170b70ad16e9a8568b70910818da12442972438194a71e5590b2a9e42c9d84ac5692a355310bb16e9ca9627616b42c1bc81ab2be85f4b912a31d4d05d91608b14e2b56b0a98f65da0618e29ea996f4ec5241b41b44588e32232ad295a6a82a1e1532b453866d054ac9985642ed4750c0b752c8b17695a2e03f26408e14cd5105264a70938de204ab081106284bb09ea0a0e24a95a858b280747b01ec732cc368ca2b54339d09
private lemma k_a_41 : ClosedState 0 238 (0x800050094002000040000000000000000000, 0x248a8068880000002008000000000000000) := k 8 16 0x5344aa960712a2534952c408f1bcb1022c9daa65bd752ce043b3aa9ab24a82d2ba92a34a6a0b10b15c42712329634a7212321c0de2d4272c52d05d8ad5ac2ec4ba864ac1bd3b032ad60a766cbb2c621e2b466ca49512d2b79534ec2ec1762789d8c62764aa1e4fd4318121e15349d694ad35024438b2295a428284858f13313318c4b49093d0e41e6969212055904aa7a4e52345c2cc2ed43266176176a185da660e894856482a8648d850bb0c2af2645432669e8ca10516c12d52d2322c1c450c9d8c60d64097656a1201c4bb0632c46f4ac20425216221c631025d88b1bcad0830388de2dd2b0bb0a99021bc8716e568be0962d422cad23d1b
private lemma k_a_42 : ClosedState 0 238 (0x800250014002000040000000000000000000, 0x248a80e8880000002008000000000000000) := k 9 15 0x254488ae45c2be7984cd2b55c1382543caae3993e0570750fc2d93e2bc9718e04d1bc0e8968ca0098f2ac9a210e26a43c1357d026afa43c131767983c80fc43872b78ea3d81a418c8111c1a44289a10a1a41cc91194ad09196721c4c429295a6a829320976640098f2aca624e430a1da6abe8a65382389ca960a71d40f20593e8589c976162262b9813cc756c15e638b962c2ec5caa604f8722c53114b4e57d12c56c0f657822c335cc8dabe1e622c8db0621e31d534d403f09e4397606d1a2438178bb17263a1e082816858bb29c0438863697657a4610b2b648d7d058898a16b9a1e1764f8de15e1623c811658976262a5a1e0530c68594ea391e10b096a16218bb21c13c5704f4484d512b5f54d02cc3cade9eab227aa4a4e1276140fa5a9aa2e547053056a7e25a2e4f815624243c4fb2a4cd2722e2b81e4488de07506f2445349c470378064395e07e2b2042a9a5656b1bc0fa11e3783d90293a6a13d5449fa46b7829a48d6f4c4242c2a7220a13f49d6f4d57d0150cca8e48c272e4a70538b551c04b23c43abe2acbb0a708f0fab985382bc8f14eb98a625a4c4d143c0bb57ca591e4f98e358296a6a5600a872a88ac9492d40852a291ade072aca0a0a71141ec4c96a09712d0553414c5683d82395a5aada087a9663852d230ab8dea6ade0751940654f0638ea68ab2baa622420afa8e5652113c4acac94b1e425c51c91ace0de2bea3a4226217652d4f564874b416b2042b52362c12a23caf18ea983cd8f5bc14e5684fae23cca3a9e2fe156798bb0abafe25a798bb62c31d535642ac5c85acaca465356f2a698a7a3161764ad6f047976a991b0299995643cd210a7abe9eb5216f03cad4d417652d8b043b165589e89eada6042ac5db1604b6159935425c53825c950d62581aa4288b25412c795fd7d4e45f
private lemma k_a_43 : ClosedState 0 238 (0x800050014002000040000000000000000000, 0x24aa80e8880000002008000000000000000) := k 8 13 0xfcb324e16325a4f44b49eb2a938e606f21cbb03887925c5d827e4f5951163982f92e2ec6f17516a4093e14e2fa25c538c61d456c3904795e0994f44b5593024fc9751c4e4b68290438795946510a2f24a96e056ab2908485694a42546aa7a40a2e0a72e2328968d52fa2988582ec4c50b09d5921c01c9221c5350d54c59d0a7216b386757d098a7622d355d4950535292724a8752c50f05f06312a2c48f04190e32a24e418b34ac0b4931255674a496a9e5785686501b4af57c4b8be25a4d4b32dd1b
private lemma k_a_44 : ClosedState 0 238 (0x20000050014002000040000000000000000000, 0x8248a8068000000002008000000000000000) := k 9 17 0x8506910a338a342c0ce28d0b3cc2442ce378d646c1e2a693d0b30828de9f84145353d0b29d0305784389490b28ca759c037afe4284f94e99a0a15a09a3589984aaa25782462ba520bb8c61ec4f07d19d33057ae6524145674a1057a9a4a5314cc27e2baa23596e6d828d0b10e013966545355274ccaf0239460a320a98843a5a85828d351350634156b12d1671bd0b4cca740d0f0ab8d527629a56c4155729e37828cd551d0306b01ac8b10eaf8de2864f8558870a8a424f494abe10e08748482abe2f829cd31050568a29ea064faae15624265413d4849892a1e4f30a69412cd6b57c0863782cc510f215a14c6f156398329164fa4e0598d311c4f06da620b3514a0a0a2ae908dea7a1612d272429030a4a624b416e2ec9b010217ac25094612a53a6a13605f284a354d33093881afa0428de5d8a75150505690e96a160ad36c9d82040ce40ae610222c0ae29c2f0beb993b60ca30b4a6a07315cb752c0f60e64394626a568bb36ca14a50f007c730bb13d55c6f49c1362c20be429469990b1452ca948a4a0a87a126b8a0814e57afa2e4242a789e9394fd2340c13959c871352725882c48294d4e4292be858ac25453525a9984e5670bb8d626a14f1ec4596e6ba9694a1e0bb4a44a53f0670379768785095e41a367385390f0a7057a5226696843a7a5b896902798a29290694f416152d3305954b2852905f4f4b706b1162ed4735c04aafaa5a524f40caafab3a524f52339d17
private lemma k_a_45 : ClosedState 0 238 (0x100000050014002000040000000000000000000, 0x208248a8068000000002008000000000000000) := k 9 17 0x16627a076204bb15b51ca70ad97616f2ec11e5d84788129c5a8eaa398e09535c2de96817d4f33c1e2ba9ae9d89e86789e9331ec55b0e13d5e453c0230d4a70ac94e3aa8ebaae615abea4e03109e478b50bb15e0a3a7aba93529d2748d2109d8a499935d4f13f0276349035d54735c0d71a69690351cc7484166478c71490a13cc2b258450453cb39e231c755d4a2a0633ca7051d752b20ca2157d0950d6a0a060638ea0f22d8695d4a6a5a0db14d4935d27127013c2ec8f40d2729d2342c14e81832815ecaafa15ebaab299881829a81ace538515032926ba161e601891d573564b091e818db53d471470535031e6a39761472c425d3326c10b34c81ace5389d94708314526ccf1e6a18a681b6b78eaba8d535d2d08599e2e67982c24789b3cc15a3489d91e6da9e1514d43483c9426ba5202f2dc12c42d952fe478a78b394e25a4d9a615116201d41965d7528a8591e06726a1e45cab20a39511d57559ca740d2343c15e36c79a4e16624e2b50b33c1292166d8f323c26a67a8687a360cf40c40c40c41a6619e4cd210ba829cdb53429c35cb35ac06529c518f22e55940d0b49c11e2bc2669c81d97653a0627610b266a7a0636d0f48d05
private lemma k_a_46 : ClosedState 0 238 (0x50014002000040000000000000000000, 0x1208248a8068000000002008000000000000000) := k 9 18 0x7906f1acb30a129e59c4e4b329c2b41463794705daea5fd4f26c28c15a3a92a5385bcad2cce7023cbb49c29e26c8f51cc71350d502c48f166a799e29e738354810d0aea4d42907b2e4d74ec29e3065bc2f35453c9cb0a6242cc2bed08710a45caea1ae06396f5d475504504a7a6abca4e0d51d49d89a8478af0a79475bca75d5270b339d2348416b40d4f02ac29354d7038b1627e6a98e13f33c36c29e5154b276ab9ae948598c70b308f0db0cf23d5b166d7803a379421613c42ec96a8a81819c188de27cdb16333d6729c18e2ccd517329ea286384a4a7176b282923088aa281bc6b3540ec2acd52541d06916140c1ac3ca5a328ad35d2701e281a4e53a468584b812a28959127246162d5816a791e09d8762ec8f009511c32a46d791e0ea1eca156c0761c8d10b0a464a85154f2056729c12c244504a795b2bc63a46204b303129d99e938176a597333c14c9f68425a4a59b04188766d9303484e07914e05a0647849ca150d47014aca2ce939335641169996e6b8133252149451946a89a0a59336a4291a41ec25835d2d242a389395924240a0629e14e9392916e25a4cc5f07e50853c8f166579e602794e2ecd5127242c496503c89533c4fb421e602591ecd9ae02535c13e6b95b29d2d171013cbb355754854710305b49c11e1c4c49575152d5650b0938c625a254195650e453c1e6598ad17c2540ce598f26790209e16f12d5b46b2b49ca4673a2e0391ec2cc26c4b40c1e4a281ecd70e45ba4e0b0a0614e0de6ba7693a160514b349c15a0f66d8b349ca711731d0348d051290a125a9980e23da6602fac25653327640856856ab61ae9986b85991e4fd4349ce704092729c4b40de3381a40763a9762b44b23ca135c14e35c6906716ccf42d09
private lemma k_a_47 : ClosedState 0 238 (0x50014002000804000000000000000000, 0xa8068000000042008000000000000000) := k 9 17 0x2148f9231ce23e859960614ec0ca3c8910911291bc479ce0ca8599610a244cf13c08f8deaa97341c0868399e25208ba7e0fa0e424e712903ca5283826a86a3e0f20f2184334a4e7030a5245ccf43c7303da1e23e45c47c949214cc1e50b32c45c07c6911f08a3c9ce034a0e949b64b89884f49aa4645c7301c8f20f239821e939171510f2b78722644323c10a2a24d421d3d244432ad0310913b42c2ce4287943c20e2fd0b0d509d9aa334850215290ac589428784a50f27686a56091212a382e8204d5244184850f2998b988790b55ca4a528b868841c879421dc3d19a21a047a7a81a0e07e8b8bf24436c8185b9a220e43ca11e40b20de48a0e0c2252ca885afe8790a91820e5599a0838f355c773552134c12c4c83cca10508991cc378b24381cc34c799aa5083547326475006a03512e2799634d0721e3a843409e1aa0e3a8ee6a80745d0d2246484484088688d50e411c3513c7523c9101e88f0b23a84381d8320cb434251a4cd021c21e6a8ad1a5790e428a2426a8ad1a5292140531bc5908f1d443c0a6215291cc479420b08ea479a23c95e19a3cc8586590308513520a3a8355835453343c21a6981e53140c2441e4488ea1351844899a0658d6a89a22b50703aa8e4f421a4c861334204ad39c34cbf48c35c5f886ade4fc1421aa488ea4f4af2120c210b1e635d3d2847949c26a4c44350743c14518ccb1a69580a87d0b225641c8490b1e427e50d6910721a9a83ca8a1e9421390f44ec6135432a1e95a9484a461094902568d5484a3
private lemma k_a_48 : ClosedState 0 238 (0x50014002000900040000000000000000, 0xa8068000000046008000000000000000) := k 8 14 0x10b04143c3cc8483a8cb206878d74ac9283a8958d11642b63b8ba8688381745707314c35a1e06b0ba2991e02541c03e19635d0f1cc43c7b4ac5906ba4e4b4c702b8b268b062160350823a8ae17450c196afa562c8d109487990f42ca310f10b35cd308f869a8e2c8d12bd6721c1ae3a8869a621640cbb091894a2e858e72063b82168b9a64f80b694a0e11f4b50331ce9073a6610705335d0b31c424bb0819961dc8f95e828434a304256950c15c479460b663a522864340de5d8a318e9384f89f94634d070379766ba1640cdb
private lemma k_a_49 : ClosedState 0 238 (0x50014002000900000000000000000000, 0xa8068000000046048000000000000000) := k 9 18 0xde014a291e03117637820a9e8b2a284f4d109e8b2a28e61a81e6578a34f4d5069031c8140c588584811229286a09103ccaf1a440a2e32685a7a6a87a00d4940e60e65784798e069b0639d610c75c525023c2940c82a6a9e86a13212e09908713292a7aa28e6128f2073020e339022449286a06759cd50f404304086a178c60c604086a31a7e2787a1e4410ba5182084a46709928c6d87a10604a4c8f2638494351aa06a3553312542cd31f41ec0d4268518af13c2169e8e647820634ca313c09e35ca319c8105b0e6418929391356544a56909292942c10313c9990218d0708145d3d059028ec18a60781c819d61087a62788a6379020299028591e264a3013c871067888f2bc17442c6d90220e43c830030c62163380d31ae398278330b53d42c6d90203913c072278a60d6168378e647806e16d4341c8366c47c1ae36c5190223d0b21eb398e06b85a1a449457c8fa7a53c4120e8592e3c80034f50b1b663836c20e43c630eea385a53f21e859463e84f48f95e3d8b4828c2d06da1640cc71aa3b87b01050b31c7925c34c7386b8d3042c7950d0701e45db3ea3a2e4253d11f3a409e859b64183388398e34c0d6398638f20f20c719c4ba9e0e625d3f13c1ae40cc747d3d0c705d25cdb0c785e42c27e9580ae174410fa1781960c0410bd475d50f28c810408e607909e40817c4f1dca30771665790e1e89283181cd8f4f42f051b6a4382168390f34c57843c13c29a0e31883857ae21e9468688592d07719635d251650d7a0e9ea920f22069ea72065a0e40d3d5e4f10519e622e43cd30a335cd524475
private lemma k_a_50 : ClosedState 0 238 (0x50014002100800000000000000000000, 0xa8068000000146008000000000000000) := k 8 14 0x3586790e698e603d31c5f92e0870770f4308e60771cc21e838d720cc704b8ee518ba2b412c494590c623c20cc706788311e638ce0e91241e8348590ee698249e24b81643549906f25c3d03190e23c6128c7d021caaa6a1a886887aaa25621a21a40d554d44504b9a628cd51741ac6505d10e0691743292e05d1cc0d22e92e27cbb01dc5d25c4c98e08a1742b48705d264a30f481079820621a3e1035445d1032167490525c39c6b89881f0de21e40d510d74b44321c43c9b2ec5442043906ba5a0811a287a6221e21e1983d43409e8ba4ab3835c671760d7206a790716441c773a455435d2b1172f2a2925414d30838de25c33c9b098a0641ce90d30ce8298e0ba104246a888786b9034cc858724a53f059083a46738869e6218408096279021c820e409ce31c6f0c40958de1f53b13125696a1e3ccd328c85
private lemma k_a_51 : ClosedState 0 238 (0x50014002004800000000000000000000, 0xa8068000100146008000000000000000) := k 8 13 0x57857af24782c819c1d27c478af036c87164bb4a469085019e668622381d29199ab0811e24976335291a416c10e20ccd1ccb11d403218c108ca24a28e4390a05d8d2067164318de0f32ec475bc8f0cd0cd1a419a328c65592212d5241240be1a46f0ca42814740c430d74248521c096a3e39d03212558f12444d97603902983e10710c3911413c818948f114c4121426a22820e07d654a4851221e84728c8105910724a78840ccd1cc07b1d4f12bc99
private lemma k_a_52 : ClosedState 0 238 (0x50014002010800000000000000000000, 0xa8068000104146008000000000000000) := k 8 14 0x4347709720c450590a326a0db2bc6688a478f20de51428c49483434910478912bc04388f4d43500eec7a0e2e2a290520c23c591147900508f8112f2485350d4913344d041c7928c48811e66823ebc99a3c491023c438763187728c3509199a23c206668f20762644789b28c454d428c33448956828fa00188a68820e92a8e248a304c44748ccd01ac39a063c89713d11726236cd10008f225d0733440c1ad0728d6f1552865647488f8a8895857a3eaa88fa8e838258d143d350e7057a464b5754c436656caf05d0350c6578319a648a4a8681391e5272429e92b0ac896054af00790e65832d071e60cb41c79ab606f12e8392b40c770af25a21621e678d310b20e4ad031bc63093a166d9e220e1bc6d88f836d2121a2a258474a720b295a0e43d35020e42d8d6cc790e708f106578d356d254a475
private lemma k_a_53 : ClosedState 0 238 (0x50014002000800000000000000000000, 0xa8068000114146008000000000000000) := k 9 15 0x4b51f27a0859aa2e81bc5d0010724f52d21cf31b610723c0ce1744d10d18465096a1a21a2690a09290a868ea6981e48691e35405a34c6da1a19e6a8ea06b0a63a90a5782c82112320a4ac24ab791e06aa5a4d4614345d28c48c41c42c8ba562161a52362c24e3385c5432568293919427a39c0e4870611a523027d3f40d27090a061ce8f8e906b41d6f23c2fca280c47512b514a4a0e22e4ac4d45907518ce709da5648cd302150b41cdb43440c9093909fa6653440c752720111d53541c216838cb1b68689089392341c48402d5e4671950b4f4f10d312715113510d1f40c41423e8193e103194d141c739566680ea47a0636c10f1b61b6a38caa28ab34c0ba67816f5549c8f23aa0611f41c21e3aa068298e0e618e2e9461a608342c20e42ca0b1e0781dc4197e28d4724625881043895834a0e4889734c12c3098e3282d8488a302587a828ea1347d0810958ea24e4ac4b0958cf42c79ace5188788f81e1a691a0a429aa2a20670671e53d091b8a9889a03d15109423e4355117426a0e0ba0f226a1e9a806651a4647c23e83917212b2840c2eb1a514123514670298ce2d8ab4348489a08590f59d5504ac6720c2da1a2822ad091848513509a88a8389e85e09da6a8390309893d40c01289eaa80283a4620636c43d6f49c40c40d4745cc713510721626a8f91733c174e71b686843555031c4b59441c86a6a9384c4790b24d52310721a8b9e23a898891907256a28a892305d08f4d5031ce8f834cab4cd0533499
private lemma k_a_54 : ClosedState 0 238 (0x50014022010000000000000000000000, 0xa8068000000842008000000000000000) := k 9 15 0x1210da04535033ae210e1663e8ad1644f422c79a4abc8aa0458ceb888989e8f3495791d41e626a818f200f45522c418f25084782c86a4880a28390621a36c4c415424a3e8191e02dae235824a168ee1074949a89abc9223a80e683847c9e8e64348b2840ec21c868d61564192236813c868ae0711640194d49cb3a2081dc1fb3a1c8e613f1dc419560f31642061d8878f31cc8b0a10410a22b8ea0958f32fc7320c3d0f30ee22c22c43a3e0e29e84388f2840f322c47a3e0ee83b022a840d1b08fa0636c8f1564892a5781b61e636c7103ca0636c752bc8f0b71ce041a8a33847a1e40c7908d93f39c839164d81135e53513406721c73a6a1a92266834421a68a8e4782265bd6719c44c46d4740c08691633a8e8799e0da1231d43c8d60753c41d91603889e4585583c86a1d49133c02157c9187209c48c55813557c592b4731bc8741c4fc0751228692551c494ad46c21c46c9999e1bd07008c8b11e9884589141d0f39ca3
private lemma k_a_55 : ClosedState 0 238 (0x50016002010000000000000000000000, 0xa8068020000842008000000000000000) := k 7 11 0x9895e12d1244b4f10a114746cb712920657a4e0750750e6b39552bc28e5448f03a87b2bcbf53c2465783348f17ea7a6204b88f28481a8e09b25d3344c03d8d629a949425b82446b2bd2b43c23c25d5708d92e02b8f21dc9703a8791548f28c15c08da9a2ba525b96a50848426a9192128c8f40d07
private lemma k_a_56 : ClosedState 0 238 (0x2050014082010000000000000000000000, 0xa806a020000842008000000000000000) := k 9 16 0x13f1310fd1f10312109147c8187e28887103048a3e40c3f0911062540735e4911062543f0955ad9505447c8188f881b1e23e40c40d8f11f206cd87e23e4b447c81b1e23e40d9b09b12a10847c7709140c4b48191f63c0365415040d9b534630f121a3a843d2d20647c17e4889b12a2884b499a363c47510f23e40c635ac4b09390f4b43351f206047a4a3a89109b1221881d49712228d2d0bb0f12444d56412a8f9035f45d08f9571dc47d030269031312422889288a12d46c868f10fc12a1222483b46c788420fa1468d8f112126228843d1b12d4347887e11f5549288ac4816c26aaa2d40ee1355516a01812a8d8e623c484f10fc434398f1085710568ee16c1e23b90300c14c3b90308425aba9250fdad1d447c878254770ce41d7107d25a1358907509158c87b5a2ea760928aa9690323e103244878ba1211544aa9a13f5bc24e9284ba5a868909e23aab216621e9684aa3e40d6b0544a6a6216a9fa3e0794c5035f46f
private lemma k_a_57 : ClosedState 0 238 (0x50014082010000000000000000000000, 0x20a806a020000842008000000000000000) := k 9 14 0x1561334348da9e236a385ca2e3b85f93108d97e091334ad47c1064b85aa3e89a1e12723c0489e23353b22e2cc8f48416612e25459a4247a6209946c55825c488ee12e056abe9a92212e244a98ea4797612a29e12212e5daa62ac8f2d40ee4a95e8f80761dd474d4988484b789088648851c432d411b5755f0ad164bb0188b25191e0ee0ee9f84786b49cab17289a0610612245848a3611619a2451b0909174cc8d9a6ab87892709091b51c87a6a0ada4e4cd67090a2645d8b4e444c9388bad224e78a7a8184c81ec9910e38843c731564a80ba789220ba4a9065781740ea2293223c73049c832640fa3a9224583b81cc25448a362e8488ab15420c8d85906f0ba1ec951561591605450f4d4948e62796a0368e24c843c731564a84589101cc5d25448a764195e8fa0e041c8b17495083a0645c8f020e458872451b2fc26426507045a0e4ec2654320c0ea4b88392208da8e2e9324780b29a9225688b80ea45ab68d94326ccd02b4911168f8879365d88d80c6a1a8e43c9b0ad8cd12923c29a3611e9092541ca308b0418e62ac952bce7
private lemma k_a_58 : ClosedState 0 238 (0x50014202010000000000000000000000, 0xa806a0a0000842008000000000000000) := k 8 12 0x2852b20c19c5d8a8843a523595e017d131dd5903b9e65781e644c9912a9596e8b83c88312a1161ec17c8783aaca25242d812842429a93909591b4d490aa213f13c37a7a8190e0e91bc5545f09a8ea0b96054705d22e44d392844850325c22e12e1e49910e3b8438972841e25088d92e4181d23b87146c1a31744caa21174ad3d1cc5592a57a0e03c45ca8e9fa26078a4a4f494a2e12202551d1742c0875bc85a5616d0f4b428e8d846d4745c2440ba3992a2364ba0e12a2650f2bcbf
private lemma k_a_59 : ClosedState 0 238 (0x50094002010000000000000000000000, 0xa806a2a0000842008000000000000000) := k 9 16 0x12201743a8b23982688d8764593228a1b40f47525c20a1a9224182a8710ea0ba1161743a88a41499087a6a4e451d0721a4889a95647808c6f21e0921b4034971472446311709146c4b8ee09a26446c9e8e24d411b08c8f1d446d0522c9b04c90e1321351b4ab07523c8b02ca6a4895a11f12123e9f91624a4b89092d10724a4b5711071d207525c13456c5922c91092a0e33a8e0b20fa52c9391619a39a5625647cf346c13698848c2cebba369a809e4792a94a0e03e8792844a49522c4da5687812141c8f51d03039a3e0954a499a468b96a21e06d122a78ee0ce25c4880ea3694206a48a564181063892e02983520a369060b48aa38916508414832451f0ad94729e37895a1e4d97608785e3887911611621c1cc9502ac3b1334142e875284174910298e64a9069580b29992e2440ea08b106a9a6624645d3d1cc5594207117412c7512327628e8d8b223610c0ea38813d0301d470d64591e0369068d82782446b1548f0948d611620d331cc434ab255070ad8b2039aae8390d22c49d2b04888354413c20c03a4ea3a360be8b22551b22e7997e57803aa1a488ae37836a860c651c15a4f45950c8f0878a882ce27b025157951d35266087a8e26a56a3627686a5209e12946c8f08f26c5ca421160ee12c56c8b5444e53d1350878b2a1845a7abc848a6691812ea393308760c4f1472452541ca3
private lemma k_a_60 : ClosedState 0 238 (0x50014002010000000000000000000000, 0xa80ea2a0000842008000000000000000) := k 9 14 0xacae6a3866a464b54f4c417349cbb19a8f823ebca3623e87845c8f96a28d3911f0a788994f165474d493a4227249c9089c83a82455124ebca46484a30b895a03784757c5951ccd4f50702d49192753d310bb47c23e2b658447d7929ea3a6a16a28d3908f0ad1366685947714251a7a8390e22623e4781146d08f1423a811b23d351541146d09391e284753c423e11328e9a93966c3b2d5070b512d1741644b4b08ea23e5d8485073c54745c970398d61dc09a93146c55a3e3b80251cd1f28e9a82e8754f50728409a93146d1f1dc2d29a822c3bb1621ea991b1cc1c4ab41c9512305da8e9382ed2305da8e2420a21e52354c0f691ade8ba7a0752ec56c0b23a976a981989746c55a3e11b11f43d35053d3551d211351351d406b604552544848f96a9ca0e4795e23e4fc6045d1130b547d4711f04120c0b6a19368783d84b43f1742068f94351c47c16a8fab203928447d0351d0f23c17627a4354745c4350f07b02a8ea3b845881917090aea368911dc9500a2cb8ee8d90f13345c83098a9a04f25424aa9817ade2e8af896ac80e25daa64348da8e47a3e08b10e3b821a8f9171dc9500ed1f46c8b9069595e02d44d1a296844cb51765084181991e57a2e08329e5a92504795e16a668bb45c2d45da264351f047a621060bb0e48f47c21a8fa268796e07725c025d212444c8b20b64aa3e5a8958a382e94747d1b11f03b0b6a3a2e22e23e4c51b43caf2fcf3
private lemma k_a_61 : ClosedState 0 238 (0x50014002300000000000000000000000, 0xa8068000010842008000000000000000) := k 9 16 0x9092d13111310e8590f33c738299e610f35c738f328c025124308ba19e11b21e98898a8e18e2e92318419e3cc8b18e948d21ce216678c64d83b83ba162169381340ee1c92e23c6f045afa06f55c8fab2899ae08f8ee4b9ce55802e3880ca8f8de899ae0898d66791e1a91140a638805b4cca4872208ee42839c2999e2266b839c2999e2ae21c899ae1e8ca1060ee8f92506110b21e678f344c17c872d49701ac3890a21d0f043d1340c7991e51819436a161aa1310f4651131545aa0608f45c23c1aa3e7993e00cf34d554d44517416c3284ad8501506aaa828eb4a5a485a91843a49583a486a9e4ada94a485103040d9f23c86a9e2424ec42a264ac6d26c810a307207714c3d8d21294d4116168350940154f5250574b4a52168814d4551b428c6344d1650a306d0b2c0a524082689292d6c41c42a882b320c89492d5a43921420a4283d88691ec680664774943121434af21c841445c0a5551134d5691e22a85a43d8ee12a7a2e9421ae10f35c8704285b42c0da4384390a06790e1bc6d204e726c35c0473cc81a1e33d3501dc6f206678898368de6b90a021857544f3035a066783483790a6b9024788181bd1f02586f47d1300923b88a3688523cd722cad
private lemma k_a_62 : ClosedState 0 238 (0x50014002200100000000000000000000, 0xa8068000110842008000000000000000) := k 9 18 0x10d0e257817d5f1dc3a40630da57a3611b15699a0a1174153d4ac83002eb198149c9991b4140a62a9052367484ac04ac288304154c16314c1905ea4a3674899892a36828ee06147715a8d9d207b52c99a0a2f829a8294b4242d61f91635a3e0a1ace48c6f14743c9b08118e0a3b12494958aaa2824ea28aa0ce15645a4a06d005293a44942be23c6f49c2ad1f41413d0ab42d5f1bc4948f03c55f1bc2969291ea385585587b5bc1611dc56a8e42c2e62a8914f48f49c029afa3784286d1dcab04188b4f4c747d1312b098a4e0e68fa0a0814cd1343c47c1568fa0a43ce709291e03508591e47c550ea9e8ba16e82a2e6b82d4850b54b444c099b62a686298a0a0d223e0a689a6a04587b6046d0535310c48541579055531414968245351450621a5055e43906b9364ac5249892b41431c8581895b49a9495a52d2728f840a567485e5350d728e33838a36898ea2462262de8fa6a1232269a86a08b85e478c74140af10d1f22623e48c0a2378810816441163b84aaa822c7707712322ed5816a28aa04592247a0a2e81271dc6923c216478f135c7395a0aa03200b5a455057ade4891e0ae816b490228e226639e23aa7a81829a37a262bc10b1bd1308583683a4868ee8da9e4788d85f0770a64782993e89a8e63823d4724e10208157c8315f22c2869291323d0b02aa26819ae06d1ae9881cc35a6642d2b14d29e08f0b61d847adea3a26879b6024a9e8ba8b91e0b2a4a8b90f44c23c3589395709f22c2dd1b44d1f3cc14749408153c6d4a4e921208128623c5f12551d1300cc9f44c35a2e06b4ac51d1343cd3
private lemma k_a_63 : ClosedState 0 238 (0x50014002204000000000000000000000, 0xa8068000110942008000000000000000) := k 9 16 0x47c7106f1132128f842d1f204d70b70f1043a52738cf1c41b4418750cf0678a489215c6d0e24383cc63215291a412322e738b73341d449021e358ae23643859c87a36379ce21e39cb704335c6d00ea7499e0be878a22ca0040191041aafa948ca42835c1f0d753c8b2049b11f24a10b33c578ea2141310e505024a6215e9e8ea21451036d4f1541646d8e600c5c51245119c0879ae6d86788e20d7510323625247c89a1e9a8438db11b1143aa4a0cf46c57a0a3682c8db0571b6165650db19e948678198db144752146910f19e19e1184d50311719e23e87a5a26846c8708da6a228d21833cc6d84b50333c08746d4925a36cb710935c8500a80cc510de819ae43c8b021d1340c276ab84a55724e85890a060ca8b9ae339024789a8490aa06f2d44e403d351543285a12d194810e715e0850daa482a9a28f89a93944c22e738af13947c23673a4a44d6500aa4391e9a839c6b90e92af21c85049084cd914957d12111324aa0a0a1d210f564a4a6a2825c4aca4a415650679ae26c1255f5591591034d52147c4d4e95e40ab35c39caf4ac40c10235862d1b1dce708735d1f226a889a08f40c0810d2008551641168991f40c23d172166b840c8f91e57a7a48843c678e721c0c6678e72141dc42444ccf1ce4287387399e4d88981ae42a4e67898a1e479020aa11e10f545132561c867a7a48843ccf344a3
private lemma k_a_64 : ClosedState 0 238 (0x50014002200000000000000000000000, 0xa8068000114942008000000000000000) := k 8 15 0x8f849c6522c6993e28c13e25d17046d0d1bce70828e746d0f26c33c33c9b20c27a13d3547704f49c88e8f91e818db03a8d62263b886834a860de33d1f23c9f027cf32068b844c3ba166793607111e8794611e047a06678859e69395668821e898204102c28ca8f9310439aa24aa191342ccf25c0b218e076a38ee4b80de818f325c5590a1460cf4d4988a7a3e1184b8115a9097069a62b996107412c5914c0dc14c2592e13e25da9194850518518ea818d31dc81033d1b40c226879e60f319e8f81cc65043027134775bc7893e19e559224784b5031a61e60c634c7986a94839cc70c63088789f0738ee11b40cc71847511706f39c9126cb5
private lemma k_a_65 : ClosedState 0 238 (0x50014082004000000000000000000000, 0xa8068000210842008000000000000000) := k 9 16 0x12a1072063388184a45f43c9f0b290f16c9b1552548105b12a38855840c4f25420a3791e10f2064f8206a38ce4790210e26c710188472043d840c87a6a2282792a4c8da0438ab46d03046d0713d0ec5e45140c43055a0626a8d8b6044d6f49cab13546c6724446c4d447c94810c951325585593e99a0e23645c5985591b47d0304890e083a524093e878e604b4a40938e68588fa1e949021d42041ec43a3624e10e8d8ce041c5b2043d99a21c73264083044810b346c0f620cb3102559221ce41c42c41c85b8a8d839dc501c9020724885540c431031cc8f04090313c01a8debe82280d57d1a4814a473254b506d0478da2145109a8350b24381ce6b8a8a362784325426c47813c9b0839ce47a6a03940c3508f10e08732c10ebaa062884d88716c751b408a4d84c42869a90941d1b24e7383389a92141d0333444c0041a7105076641ac7b4a40e441c5904841f554928a211e14c6f1d485004f03c8512a35840d4723d0710b1211ac2148f44cb520425407a4a9020e708c0250f42a85e0e4cb21c2ac1280de485075052921406454c850811071754c4cd0aa8d8ea3880b4590aa10946c2fa42a4a09aa3683aa21c8968838ab32c485034f49128c0541c43481650720610e1bc490ae4885993201c876839468d841c7392a20e10e4a81cd0728c714a4af
private lemma k_a_66 : ClosedState 0 238 (0x50014082100000000000000000000000, 0xa8068000214842008000000000000000) := k 8 13 0x20613541c819aa10e41c6708591621c4198e4f8034a3e8797e2168996a2ac9702521a8da018a7a388838ce3293e10f1b49b0a79170ce43c970838ce23c9f2d40da4d8ab34c8104b42f1b4174868c206711721e32916010d03106898ce4b9a613e09712519c5d023d4719c6d11413492847c938f14f56509a92544c748da04b84a8989210f4d461194c70bc88d91f5451301e8b20ce2e88f91b09443c6110f13531043c5d63419420c5d47d2d0a48ca9296a4c814d0f0a4a4a02c92e22d3154408b12e3288988db2e3b94f4c40b663a1a3082d474869a6243487134990832ac31c34c31c4b18419444cd30c725d0f26c85
private lemma k_a_67 : ClosedState 0 238 (0x50014082040000000000000000000000, 0xa8068000314842008000000000000000) := k 9 17 0x478a78a7a420671a52742c1e2a48938d328641a1e21650d1b097045ac641825c55a421aa9692208f2049f09113e18e19a52c9912e2ac8f02f88f1aa4f8971f4139244612550309712a0ab23c99a1207717e48a367384189492a10625c4a49504f89920c4a4955cc650d504c9aaa180fc9746cbf43d1f04789521ebb812a99b425e44cc8daa2236b4a3e276938488156c094f5547890612a0ab63c5e412ac78de258bca8e488bc8d2a084584aaee282a78bc8a1aee53d554d4216a0a4e9081470ac5257d2149509db0a24e12a23ccd17eb0809c9f16479034d0f25443823c9f08f28c46c85b521475b43d33451d2120428c614a4099a52bd84ed2723ec78de0991564a51f02da7640d2706125290a6a045a2e43cf111723d474e413e03f27d214cc1321da760a34ec6991e2fd0941c49c20c41d274e445c082a682ac7723c3544f9060591849534c4c42c29890a878aaa169d81e5270b306b27243d2715b46d3502f24c91e2557304b8eab0a62051ab6048af22ca8e47853d552cd2140c26407b14c971061f8b9a624e45cc1222364caf2685351474841e53940c85a3e8981063e8b608f594850d308544c4384889923c28c7d17e8384f84f84b8ea40846c97156488638812650b099a3e2868b90703e8bf51d1b39d25
private lemma k_a_68 : ClosedState 0 238 (0x50014082000000000000000000000000, 0xa8068000354842008000000000000000) := k 9 16 0x25a0388b18aac89aa9ea3e22e2ac8da0e0d541d0f1132161790e449c6141c46c1969aa268794611e06107397e1c8da23e8284849ca0e42893945145414652ac40c1f45fa4e13539c21e9a92141d1b0369362ca42824e8391e81a265183b88f822e9e8ce4fa065999a13f2ac2269d825d0f09ea266b9961271ae89a065180ea9c85e4394d415f32c914f51f0ab0ea07219d484751e41631cc831a42aa9084848ba824153d081822a89228382c2299960ea83a1e5781a62984289720417d554b1a424d441d392440aa8c2429164195612941c4341854d4ec26a8d81074d54746c75043494a3683a1e73839d0740ca31030850e20751cc7941caf00fc8f0f6819666689a907065a6646d13083a069381229a93947c1560ea988398914f51f40c46c26a1a4731d5072bcd1254030bae229462bc15e838638a344c28c57a1e9a80ce0fad09462283e8819562cc57835d130639562bd070af43c3f4d41505fa1e15e8391310f0af41c16681a26c7887857a0e0b340d13046cab15e83851a261462bd0f53444d4108794685ad6113206518af51c4b103095136519020bf01f45b10f43484a0e2fd1b02624da762d83ea068994614d12c07a4f92a1062295604b40c26a398ab41caf33413940cb302046d0ba2d831d47214a304f443a3e8182556741caf34499
private lemma k_a_69 : ClosedState 0 238 (0x50014002000000000000000000000000, 0xa8068080210842008000000000000000) := k 9 16 0x254cb3340184774fccb2fc25c699032645044f499065a0e27c5f92a66848c6d90351c21c48c9491e04f0e615c8718123cdb13327644c46c9f90e658c741c4ad0f284a3047cd73541250724089380f2afaae8fad66b94221a13e2fc95334b309296320448555006957d492869492141c12b1a427c4ba4e0674a507524bf0bf09913e95a1e6d8928c710620e1d20f91e1252124793217e18e0f93e0ee05749490a0e43ca334c47c2368fa5a23692892a5279807751c95a3e96823d0f05991e214c74c5032d40f12049493e1965f84f8bf08393e1325f9b613e8196a09515c09536d07204509465684b4ad09f24224e27c5fa5207322e43c9f17e7989880b923c55a3e96849d1f4c49f40cb502569697e25a20eb791e10f35c16c4597e5c93208391e5a942091922438d72acd30b50db1e202c902789292b41cc839560cb09112a1c8659028b9664f8bf3342d448c949421968782550727c0ee69824a688cd244cb2fca30839362ac34c818214db12541c8196a2ac599421a635cb931c6b
private theorem closed_a : ClosedState 0 238 (0x50014002000000000000000000000000, 0xa8068000000000000000000000000000) :=
  (br 63 (br 72 (br 88 k_a_0 (br 106 k_a_1 k_a_2)) (br 74 (br 105 k_a_3 (br 78 k_a_4 k_a_5)) (br 76 k_a_6 (br 78 (br 137 k_a_7 (br 134 k_a_8 (br 143 k_a_9 k_a_10))) (br 86 k_a_11 (br 92 k_a_12 k_a_13)))))) (br 73 (br 101 k_a_14 (br 99 (br 76 k_a_15 (br 78 k_a_16 k_a_17)) (br 109 k_a_18 (br 103 (br 105 k_a_19 (br 107 k_a_20 k_a_21)) (br 105 k_a_22 (br 107 (br 78 k_a_23 k_a_24) (br 115 (br 81 k_a_25 k_a_26) k_a_27))))))) (br 78 (br 131 (br 129 k_a_28 (br 109 k_a_29 (br 105 k_a_30 (br 99 k_a_31 (br 103 k_a_32 (br 107 k_a_33 k_a_34)))))) (br 134 k_a_35 (br 137 (br 66 k_a_36 (br 143 k_a_37 k_a_38)) (br 143 (br 103 k_a_39 (br 107 k_a_40 (br 115 k_a_41 (br 129 k_a_42 k_a_43)))) (br 149 k_a_44 (br 152 k_a_45 k_a_46)))))) (br 83 (br 74 k_a_47 (br 80 (br 66 k_a_48 k_a_49) (br 92 k_a_50 (br 86 k_a_51 (br 88 k_a_52 k_a_53))))) (br 88 (br 101 k_a_54 (br 109 k_a_55 (br 103 (br 133 k_a_56 k_a_57) (br 105 k_a_58 (br 115 k_a_59 k_a_60))))) (br 93 (br 92 k_a_61 (br 80 k_a_62 (br 86 k_a_63 k_a_64))) (br 103 (br 86 k_a_65 (br 92 k_a_66 (br 90 k_a_67 k_a_68))) k_a_69)))))))

private lemma k_b_0 : ClosedState 0 238 (0x50094008000040000000000000000000, 0xa8068002000000000000000000000000) := k 8 14 0x10d21223e0f28ba7228c23e748a7850c831bc45a1a018c575150d42410643a2e20a10f33c55822d2722e5988b9368685fc6b1061431ad1708ba1282a7a24204499f08376c7b424166a5a2e35822c7705cb8a32a0a10d20a459d28fa765d89784a496936a180eaad93611721e21e21297ab64d976868458149414831428483b8a12d4bb47c9ba36051d21236a19d2047adea19370a093b286d393753c0b1a865d9475046103f01d25d9664dd4f1bc2cc9b9329183381acb31ec14f1d4419662bc5da7227d174f503
private lemma k_b_1 : ClosedState 0 238 (0x50014088000040000000000000000000, 0xa80e8002000000000000000000000000) := k 9 16 0x4189f4ec22ea183a54320c1951f0a303ea8e5942927493708b4c55b2864da361320bb47c2d4a6a5e9c81aab59261726885b83e9265aa6205a92629a6a89829c751050949722b6538b76941d56f21429c16eed85b90a0960cad645d3934d0f02a63d96a3e89b05d8a62824849304dad24dc2d52f2629da260ee0ee3e84bc50c4349892624289a9e5d91e8d9b61462b625e4b54320c13b4b4a5a9e9091b0aca6a1a958d2d08352c2d453a4203d96a29c8307102f8ea20d392cc7907702d96a2bc8303087b20c47823c2fa5a4e4d12ec8702aca74d403c88154493ae653a6282a3e0b19475952702593256407ea391e1765983e85da5e47c16a5da3610847807ea391e5a8b31d53505d85d8d1594ada4e2ca4d43321c84f614b6a3e0bb51ca8a5e9c85cd35014d734d5790b991e5a82d45da8ea08598b53453104796a0bcaeaa3853c61545410c28cabea428985d8b91050a95052702cd412652f057aca0712ecd5054ad6166a58199564c81e47b31653a3e14720c5d89c859a968f8829414bc1263ca5a8b829811e50da757c07e5d82da8ea08de29d214f50302a44736c20623a2611744c81afe22640c204096909092d434c1544f2e440caf58c830549b640c5bcada5e20a2a24253b26a8d82a4db2369491f43c0a71d51721e10929c20c4b10f26cdb0ab11724c45d3b44c45c23eb985205498924c791b61fa069ca0e10714c36ca7051ab205a9a628d590e41c43e829d0516ad48752042a4539b6bf88f829c558720b54bcdb19412cd15c411e10307cb315144d2f04c5032cd270388278f627c43ab208286613c16a4787721d590e40773444f2051f2ec24e14624e3aab650ca70a31360ea3ba6e05f2ed1f43d0b
private lemma k_b_2 : ClosedState 0 238 (0x50014208000040000000000000000000, 0xa80e8082000000000000000000000000) := k 8 16 0x27c8f4842069780bc14a178c698a468782429d89ba0643ce945c14e1bd0304912d25e4c82bc491ec0f21eccb8ea26e6b81aeb5a5a0d71ed3725e578528e929c2426b9728185c8578b74e50745c0a11d46ba2e1ae55823cd72e45ba261034140a540ca751d234f416b54ca59ae1172149c82425a8af4e4750ab11754cd741c29c276a485e35c08f0bc4f96a276538b713c2e40de9d94e06d88f14ea78de45d9315b26ed290a14f54c54cc3a0e9ca1e9489b84a4b509e94ea38ea11322c4841ec4290e10e49a2e0898ca468a508d1023d8992cc13143c45d0d2144794e05283f05b1bd2f504ab35c35c23c4c414c3f85f4dc8529c29cb527d0b
private lemma k_b_3 : ClosedState 0 238 (0x850014008000040000000000000000000, 0xa80e8282000000000000000000000000) := k 8 15 0x20487843c3aae60a75cc134e4a3007e529ae2764fa824240961f424c9b1ec20c672d40b98264788553c849520670f62953913e538ad8a98919421789f2dcdb00bca916a6d8a30a307493628d6320d1b1450a157ca0851820d5b2865384c8a12a45ba4e484163504a5a860ab26435d4106d8a327d3749c04994ab6a4211a24d3745d0306b07136c9792112122e2824dd031174eca904d89e28cb916e898538670af27241a469e88d8a99230790b1a5e49d2114b4f40f68b94f4e483053a7213e3595681a3e0e25cc4f5130ab28c1f411cb91212d453ac62422de358126528528ce215411325484ed1f11722cb935d0b
private lemma k_b_4 : ClosedState 0 238 (0x50014808000040000000000000000000, 0x8a80e8282000000000000000000000000) := k 9 16 0xa71163d845926049a9e1069392f56c1160ee0ee3888943422d312ec54a526d89089692111f41435a7a0d686a2e0a526c11e9e83da3e5d84597211f424ab00eaaba429685588b47c1b694855a129b890a62a182ec55a1250417612113cab4242ed1750c4302501ac7b45d4b2ae0ab1bc14c0995cc53414072828ca8f89a1310d69383c93207b26293a8214927a8fa123b8408408e211f22e8284f354a12cc0b94151f03597223e599162420d55644153d2528f8598a94dd09036d574a490a8220a25a1722a53723ec0814cb91f51724d0b098859a7aa089884189397612d4ec9b95e2cd3d03b8690be14f23c0fc478be5d8b313b13b5bc6a8de9e8b6a6ea0811e11e9e833a626d94a10b294262ab89ea4e4dcdb1ec26e4f450c2162daae13d16d4f1a43e9b64f94e908166ac90542c0a726c59a8a52c4e40bc27c491ac43a5a08d1ec4c83d81893241823c330ad8de359769381482a6cd8f619ca504ec9b0a4d54853d008d49c90aea5981522e52d594651274153d3a51712d0db2a249d3112d26285a1e09928e4f832890a7a4b5170990969171f40ca9e818a0a0f6749325c8af24c0aca7a5252d0834e5172ec0b5a628293202620425a4e4650ac94b5b53d1ac82a2e59a3e8184c4930212b9a5ea09562e41fc4bc772cc09927c4b10e0269329891724c212478419326d89f80995bd571dc132aba7697850a4e484ab06f0258a555d2f2cc0939530cc25e198cab593224e13c4846711e8b9729e803a0f21ac4b10e418299424980621dc9924c5ac0ca1dd6b22e499165c80cc9f010aa60890cc74ad64c821ab28ca355092ac0fc20a38b0a0990fc5e44c84d59f20a38b0a3281848b03a8ca2d23b883264264d54f4b347c47c2968f9274f40caac93d4840ee1aa19c8347c20a9e9428486d86d8b628e0929e90613d55c55d2122e49d7f0214508deab8272468a55ed3b4bd412ed13
private lemma k_b_5 : ClosedState 0 238 (0x2250014008000040000000000000000000, 0x8a80e8a82000000000000000000000000) := k 7 11 0x9094329c22e4d9611d423c0a349d672cc17545d2150cbb13e0b348c9089f0a706895b29d2351c13628d43053a8e146a1a5a03aab64da468780492ed6716653a4e9882ec59ae60498eaba9a206b2b24981182d48f0119a23b90e5d8b34b420a1a2439760ab126c593e9e813c4bd052eca3a428f8a088f91729c25a5a8ea1275fc9f0b6a5e47c12c0eab797b2d4538a94b44c50543d37
private lemma k_b_6 : ClosedState 0 238 (0x800250014008000040000000000000000000, 0x28a80e8a82000000000000000000000000) := k 9 15 0x19ca700fc2329e9781ac4b45c7b07b02a8c247823c4b455cb1866af89751c919a200fabe5c81c8afa8e48c8f45c8708f0a60b6075112baa8e45ca727c04b13c1989e9390af23453a2e3189c88d1020a741429c790b515e27a4612129c235391768b8f60fa19153cb5016c115792e49906b047872a196aa385485c9322d52309c92f09c4e54345c87071009d7320acc82a4990652d55f22e02bc333a435abe4bd6b1ec18b1f4a916aa593e4180b65a8a911ac7821cbe96a5d896a1e07d12d2840cac394f23c6a96a0652b62d896a364c85787517668a8e1521f45a82585d90e0a9564790310fa8291e0b52ec7748c06b11abe85a8bf9a2b2a72020dbd14c4c9522ec57a7a15e0d61fa5a8b92606b5ac18412c9914eb18077354d114e9c8ce0c20ee1acd1063c3f2462f94e5d85384bce90d6b584cabe4f956046a5e48c7b1261372c630814e52b4e3553d0ab5fc6714311a0aa0670ee0f84f1ec45c9358c8311712f06b45c7b2ecb3
private lemma k_b_7 : ClosedState 0 238 (0x250014008000040000000000000000000, 0x8028a80e8a82000000000000000000000000) := k 9 17 0x9c91712122ea184f84686f0a79b64fa420ac91a2949b16707553cdb0de91a6214613920a33847830a82ab2544670ea909b69b84b497a1e0525474e4a8a5a18551d21236a18878a6818411e20c751c453d795d54127629e28ca688b850afa5352711729a90a7211e15b21c49af23320b08eabaa823780438c23aaea4796a9a816149c97aea236b2a8282a8e13520a97837a42a8a2615914f1bd23009ea791e14a53a4611e6da1e049a9e4785d4a291a0ce5294e33251423c23c871b69385381244d90e24c8f48c97a1e1062e65e4a794e11e5aa4215b1bc1240caba91e5a8d144d4713b14f48c89814a53a4644d0f09aa9e1453450f20a97aa29897606f14121d471b60d119c3a8176a78de2657320a06b13e4189383389958ca90ab0478a169c6f1a25d805569cbb1bcb35052f04c9522e45cc316b1a829782657318d505274c415959c1b65da9e5385389915912420c414bb1bc559662822a22a2a0ace16b5642722ed5159ca704382a218d455c5892ed4f4bc53c17151493a9e478282d383aac64e5672b62ce14523d4f36c0ae5d8831bca751c5142f66a8a74e43aa6e9180af4ec6723c1454dc968ce4d869c23d4549c9690615e07b5ac48d4b2cc07f5acb3057af652c9b19c25a358a7b1241a720b7a8257c6f15714f57c82a5e06f1aca7a5a2b69197628257c4152f25a0a0a8644d2725a4189b9264fa2e14f4d42ec166918418b199b2ed411bc1125d851b1653aea53408f31e60c29ec79836d4c6aea5d8a184180660257523c419762bd4f1bc13ea192314316329e6d8a7a46b794ea3830aa3af20dea8a6e27216f1bcbb13e0092c691e1bcbb0af27d751d415e3884780c2478832ec598e2ba80c2548b344d79355174853d
private lemma k_b_8 : ClosedState 0 238 (0x50014008000040000000000000000000, 0xaa80e8a82000000000000000000000000) := k 8 13 0x831c43384984bc8306f27c8f04253b23c992a45b84e49e91e106909311091514ec1bc5aaae9782a84291207104b56c6f285272ec21a10d1021fad6424a708504849344ca91232d467024d132a45393e04851314ea091e06912959ca72269785089e90d29d272ed0b037a6221a4c52d093a724c42d449c86a12a3891aa2898868ca88b4c42d45785a88b4c486a9e09301d55b2ec57a1a1521bc45a62a791e27629614c548fa1631f40bc3d86726cb54dd2903b8a94dd0b43c2260931317251343c0b384b10ea791e868286278aa07e23c9721e89a8e42cbb09315e50c23d314a51b
private lemma k_b_9 : ClosedState 0 238 (0x8000250014008000800000000000000000000, 0xa8068002000040000000000000000000) := k 8 14 0x27a14210f2644504f8992a4654d41fc07b234612eca510704f96a2840b6b493241854946142598a390b07b16a0812a46893209913e3a9420f62848920c22e4c8a12cd6309aa6228e50db50a914ab28678a52c2484896647909f04fa8e74937075019452a8a3c56b1a29e93742c20c14aac9474f474a3e28e09aac8a383aa62564a2a7a9180ea5148302945d0f4bb4f5174b445c4c82947b0528f64c88f4e433ca307b0a333c8314709e9122152136caf
private lemma k_b_10 : ClosedState 0 238 (0x8250014008000800000000000000000000, 0x80000a8068002000040000000000000000000) := k 8 16 0x14aadaa206599a2eac397918c32c2c6184cd142468419322946f126a385c97641c4dc41d350810b7aeac383084f8cf5e5730418ee2c668813219c630f6858bb26d67026d5d28a85a6e988a8a7297804ea7a4616350ccf08294a2e424d6315b26a53d6f4c40a151c29454ab23ca728f83a82aac38ea5184983c93e31204087718c4f9369785a43ab0e51a169b80b626c9324609b9312a45c90a2d58704989f50ca4ad6a39d209f126a38a381ec89044996528b55647947d2d0979050748f228a82823ce94b5474dd17
private lemma k_b_11 : ClosedState 0 238 (0x80250014008000800000000000000000000, 0x80080a8068002000040000000000000000000) := k 9 16 0x24c1f12f42c2a42a45aa8e07b53c9ba5e8f8332b4937292a39d200f6ccaaaa7816a69d692aaa3a5a8f8a182c63a92632c9da8e9b867a0e90800929454aca1062ed2f05d96a295210b514274a3e1211e42423ca3e04ec8511e4996a284e951d3901e8a91740b948c9795e46847cd7121090aba176abb4e514670891020a79762cc811121e82ea6b8f619c25c5989315c35c991e52d0b4820af6083832ae9575bc2463ca8a3381bc3ca9e242ab8ba048c791ae33a764c9a60d603599624d4719c1241bc5149ca6e3c9ae5794a11f272688188a0aea19ab28392249121710b47914924240ada34218b5c4d0aea0794b5654ec1b1594654491e419623d2d205592940b41fcca8b4aeab6820d694ec5a4ca975091aba55d3b0ba85aa78f2508578668a11214ed75234750ab94a26451428269d5728a528cd19c05d5143d0890811121e8ba8571323c94a14f0a4228132208f2b29529686b83981e54526e3381e54f2ae2e899294d31953d0a7853c9d95e91a7a0ea42c03c9aea28595cf4e53d2bd3712147d05
private lemma k_b_12 : ClosedState 0 238 (0x800250014008000800000000000000000000, 0x80880a8068002000040000000000000000000) := k 9 15 0x4982aca5172023c630c57556411a2e85a902aa8548b55352f032ca516aa394d05ac7b20c17427d632ec13cab4bc2a212f50c9bada25ec894a0ca548b548421424c5596a74a5a147594528a904b57b1ec4182344fac65d8ab4bc2842acb53a41941d4b50978c252a429c829450a163162f8af15728629a2e6ab92f62c78ad608954490af217228613762c42cd715ec397929420a32952ac824c449522164c84c842c3d049a8e48d752847509305d0d61e81699a0c624c28e338af4dc48d6f61c08132c4cb16b594ab1827c630bb0f14bc678f605448d10231a4665a9e9e8b982256b2043c86795207d2a41f42244fad6249720975ccb5089169284264264a5184194a90993345cc18c3d8ab4bc2e45499e0811764f8cf51d870285d10a1ad248d8b1435bd3d02da8ec2ad6009c9f20d732d56304f89351c294ab0a91326683b8a3ae682b0217624c16b20c5d8f69782a45c8f667820449aaa91a9e9a83d86796613e5d81ecb31562c65d8ee0418723382ec5594a2e5511945442deb1a5e1552b278a8e25eab82de4e5550cd14aa8a5e04c8a11ccab25eab85b4f151d6b016b160ea176528ee1320ae528cabca7a0748f624d2309f1391062ec7b4bc16a3d99ea7851c6701ed2355410519acc96f554ba92632c7503d9022acbb34531
private lemma k_b_13 : ClosedState 0 238 (0x250014008000800000000000000000000, 0x88880a8068002000040000000000000000000) := k 9 18 0x2820b9234a7aa25d861c8d1020a55e42d496a82b3824cb383a8836bcaf56c4b414131a3aaea515632f2a7a8e2b217b58da703aac62da58d511395646fcac819a4c8a11d58b5556705155520c20c1735c58969c78976a782bd6f16327604c8eaae93923457496836c658c614119c9b69ca515d2056716f15957463d2d05c5b90755057525eb1a9e0b0b1e578a2898aeaa7ab6a3a7a14a28459c5656319c19517934499079285551d42a2136126c18e95142a267497a8a8282c257a8a58d3d0578c614a6d8cb4e46705555d4f45b53908d0b55b5311d54715109ea5eaa81b61b88f51c6742d3701944558c0932c2ae84699aaa8ea0a158d3941c1741051845d20427c858fa09b93151c8592607a184829024281348503383aaaa262828c2021608b3a338924499a4681ec40807919c931743e86a09dad20d2baa7a1060ba1f4675e4654d43a48384bc83b1a5e44d1076148505d85d46718531414a905a4a0a9e9d85d54f14f50c9d848d4f024d875a4aea76d3a8e29e4d49d86843c5b55d432cbc8046b56318bb19d7553d231792a24f50b049afe48c5d5a74ed47009b1b6188cebaa8e0baa86b9a1697a6201e444b0a4d4d74ec9182c63083f9122e413b5fcc99ae0a6a1b0e2d207d36cd753d850850339b6308b95e42faa89394c5474dc8394a1060555874dc98a8e2ec25e2aa5748506123d311d241db51d40a64f8126308ea0c2529a62bd792d521
private lemma k_b_14 : ClosedState 0 238 (0x2850014008000800000000000000000000, 0x2a8068002000040000000000000000000) := k 6 10 0x1469e848d3d0d33446693207949434d2311720a36d5727e508979372ae093505212d422c47d430b511f2849308fa8613d48492926b884d847c9d99622c6313f07b16c5f9261cd630cb1160f22422945490a19c935fc9f
private lemma k_b_15 : ClosedState 0 238 (0x2050014088000800000000000000000000, 0xaa8068002000040000000000000000000) := k 6 10 0x45c6f0d126423e458972d41211a442a5e49c25ab1886a7e45d43069aaa9b8132409568f93e0b55241f49d81672149928d2d56ca1805d5cc7326c05b05e0f4a9054a5a4c90a51a6e47d0f
private lemma k_b_16 : ClosedState 0 238 (0x2050014028000800000000000000000000, 0xaa8068082000040000000000000000000) := k 9 17 0x25290a3e02aa3aaa21881f4bf123344671840ea919291e53108f91712322eaa8ea0c222a7a0228c66b82242314308f90f58d2318c0d6a294633812359cbfa8e33a7e0ca1f42344d88f1e423c04b0be9e91a22442a8e33822e278ca1464284488d10a339092ec4a44a53123e8790201f47c23ea38ce1232529891f43c93046a3e2864a41f5310a18829ba1e3d850c6311f1932869b8b18de4993e5481375743d02ca6e47ccd19c07c850cd1cc19c3983386d92e27c3d03920a36c8520421421a2988ba8a33812155c8babe10a8f8ce11e4b9ae28e1454f4988de08503e3d86347c1d4a39172fcbb12910947c1769191f4c50f18405f6948514533418423ec3a7a3a833408f862668971056b2ba9893743c0ce25c6f21e47cd701085724c3193e3c94a0964a49684c4410879234dc929020ce46ace1ae0b09526a9020d608f9022245d1461e810435c732044f8f23a82e86b89f1e4a506a95246a7a05f1d427a929ae6d861d252460ce2144f47955c48d45414a1
private lemma k_b_17 : ClosedState 0 238 (0x2050014008000800000000000000000000, 0xaa80680a2000040000000000000000000) := k 9 17 0x494b5009891aee9b84b28456c07a9290d62c49423c4fc4688162d2317c93859d2526e1362121e52521a0b693932050a4624d891741948f29448ccd0928ba5aa8e08b2d4093604126bb9522d52505f17e90810254a5a91a8e33848c51ace0a158d4312512350c0bf1dc3f8ba214a5050a4a4848d51c1bb4b56749cbb13f1362c64993e0852ac4d84983387a2150508faae0ba36d8712f12f0930e6e5816b184d849465020ab236c8524c24cb31e41942cc4d0878ca24236c8524c1944293e9684c89e92524c0b2a7a328ab91a498bb47d092a41e496810d124890f2b18c608243c1e443d5d0f40793020fa3e23c6124c23e9693124a1171362985650f13e3c8302bf83e4486d9324990a52808947c2052f4f45d1250ba6d89284ec1d9320059329e92624a6d8ea2d213d5a441059a4e2e8672943e8f20ba13d0d5252a436c24e1e45325e3990a50821493176023c854849302e87a5da5a0824144147b11e459726b89e923091a6287809692826a6242845c87a0a399a21121ae0f21cd5b4ec0670f49910f1843c9260790ab8354dd7314c21a36c61224852941d44f8928949091292469e81b6278a326449a4a4347504f06b19c13cd52941091d4971743d051c251f425212f45d554f424d251d40d728e9e8ce08b9ae9e932528f208206b59c4b04957314c44a5e0ea6d90a5080ea5289f51c574969092529b820449a1e11e2149f4c4b505244b4a403128c48d932153104b87f1744784952f214d72e4d3
private lemma k_b_18 : ClosedState 0 238 (0x50014008000800000000000000000000, 0x22a8068002000040000000000000000000) := k 9 15 0x19c4284f91606711f60d3f0795ec4dc23e9e9294fca91252520d34a48fa7a509960f224a4dc6703c84bd5d25a3394a2e56f12107e20a0ba9e93729450a8e0793a40ba1ea7a47c24a29ec99a60820d31bc478ce2bd6f0c19a650d4723e52824cbda7a47ca932c2b6978184a51522d8548204a970c832ed3b13d1090c24f5251630508a958c8315d29e142929274e52916521a2829e867a421260a924249cb520c2be84842a429ca52a1808d1d441a729389ca4a24a10a9399e142126294508ea0e92d4508a184989b2d40ba40942b190694ab61294fc45c42424c9f4a48fa766581263084a4412842529b94a9286785314a9089792105289e942849210b5022e498c25a8a158c834a54334c2724180fd3932c1172355d02e946b185182ba6691a0935c4a15547505087501bc8d32caf23ec7a729e8378811b61a91e4508a28508b21d43f08b02ac61294584a10932a4131210fd730a10a16755d4e52948d070969170a10a79d24c52d22ea39a6142334284b1a3e0749425187b00f9268f9ae05c9d29682d52f33c2842845a9d21832252f4a4d30528f645cbb4ec2ba5453b28a0cd17e949960a1ae25ec4ec658de2de31a620524c4515074a4d348d0f
private lemma k_b_19 : ClosedState 0 238 (0x50014008240000000000000000000000, 0xa8068002000840000000000000000000) := k 8 14 0x11320c44c7720420c7525c4f80c22e90222c09640837823c530ee409724b844c8f27d0b043a4a04147d090a1021c3290a2dd3126d0f03581ad1f2b692a2e43d3b07714202969194d43c97a624955b26c21c0c23a9362a4bf46ce711b01269091b26d4750c0843480d2ada36bc824c42902136348a11d410f246ba8aa0cf1ceada3630a6210e106126438b60b324c610285634d41751857d4c51b1552b20690a3b2e3a8eec385cc0b4771d452af21261d48d87b1d2988aa0e92141ec23c5990203b926749423a834875167139564875952d47c24c18418453087847a4e47c2b5e5750b991e98823d3101d5794d41d5390438834e49a9aa10674ac6218013630a86baaf2a3a820ea07514241af228e2f28faca9a88fa628da2681851d1b08110a0ba08151ca91564988b44c0b749c53d2f16110f0690eaa783486b5cc530498ea3ba8e42d132840c21a46501ec7725c2623d89f1a4752fcdb
private lemma k_b_20 : ClosedState 0 238 (0x50014008300000000000000000000000, 0xa8068002040840000000000000000000) := k 8 17 0x8988d91326c5482cc9d81b52f21e4088726c0ca4088d27c44c2b29691b494a942c22c0410ba4994a12623ca91428b808faa6ab811f29451ac62a850916a3926045886a392f21d2504594723e92861c674f51744c47c5f82e8810ab902498165184248ca2521248d1ec28a308491c40208aa1c8ee4294a2c607f58c531165081bd2d2a52504994a14221810a3d94a2848b0509262952d45d0b35c2c68b88b8c207b45c45c2a451a86418de0338c225217ea78de8682d61ba5a21ab1a2e918418cf021845021d2756c1151f2fca508b8ad8969452fd471949b16125211abc94292a367384984294625e4c4899360a486e9682f6a78d714503d2942a86e3452d4f44851345d03
private lemma k_b_21 : ClosedState 0 238 (0x50014008200100000000000000000000, 0xa8068002140840000000000000000000) := k 9 17 0x4f45d2260822361263688550402c89a2e24a13141489b325a4d112514d4709e8a600941455d133451f21e0174e90de49a7608f89e8ba49a9614316d0dc45a7a2728fa768b825ecf8ee2244c40831563388f1bd2f12545c45d274f42e645c6f01162aafe9291724d4710904254722e2988491649a3e8980fe2a91a2ac0854147f06720447c9492603f926b192d4940a92045d4245300aa215614152505045d09e2a8a94f424a4c5a144c6f041023c550da9e8ba0621094f45502989a42a0a45a166b88791f029a0a23e4a51721ea58848869092cc1d245a3e0b34f48fa2e09b1c50f4ec1023a48312532c24a65a5215f0de43ccb02988b1b4204a926d5b08324a01ca4e928a625e84a3e8d847d2f1090dc09e4ed870869d228ccb0498418a361c552cc6f00aa2e92674916919ce03f8ababe4bd2535c2040de38a62098a5248d4f23d0f147087874a8ea791e8d89281546f212978a78712ae938928298bb9231bd270550a627684a5e2724c50f56c1540ba2d87f0370b61fc5515284824d4d22d4709e92542449c8b42d1336c0ce0a517435a5a9e84b51f047d7515414a2e86b4b53d14c21e749131351393a498a8e07534e9782357126291a7a28e0629e809f665474bc36ca3a4e89844d4746c23698a16a084141455d52f25a2a8a94f5171bc06f0410f408345c5d0ea2aa7ab48190ba8ea08990b4bc8fa7a0ea988aa0ea4291a1051b493047c67234ab34503
private lemma k_b_22 : ClosedState 0 238 (0x50016008200400000000000000000000, 0xa8068002140940000000000000000000) := k 7 9 0x40c42d0d12708d92640db903121ea8e4bd25215130595cf4341275046166c55c49484a824d56710b24e48443c89849d0b0ab8fe89a823083f85946110285a4a6b8ee0148aa1c446c25d491847700dc551c40aba4238a8e43c6124cbf
private lemma k_b_23 : ClosedState 0 238 (0x50014008200400000000000000000000, 0xa806a002140940000000000000000000) := k 9 16 0x11b17e0b24346f0b396f1bc0de27c592240ca308892fc1d44f9369282c87113611237846d432fd171290531669692106104381e8c214d6306551c89166928498c3abe19d0f5494251f09da3e87847c23ec3a7a10f24c1ac24c458ce59a960b332c0c6448b31ec27a4346326c20a2e9269da2e24e4f4868ab83b9574a4938c20391944280a63a8aa0ee428e216612e298452040e24989b0438ee1c417e498cb5d4551210710eeab92f19c614942529092d0710549265983f8bf26d250308a924c65a7a0a39265f92f43517047d2117416649847ca3b763b8c22048b42c48419642c710672257515713b4bc28e4997e3081d4439260f11040a63880e2ae93d55ca08c2ba8aa02357542d5725e33a4a24a0b614d1f163078a3e32c610de4387f45c06510a3b88f9663085591245a266b88281a319cb31395b51f2b68b90f121067092aa68490d47c1177447143d430234379669e81cc8906108489e469668f821245d3d23444a4e43d3b0530ee0a62f80e286a1e0894951f32c0611aca30869464482e6328c213118451ac649805918454a862190e5f821222d472a28685143fa2e0612fd474949b46c1dc2ce9784ec23146ad8cb26c4241d43889eae251c611525f886917030a1a45d712cc25a515250b881946f2cd3d23e8b90f0a8a628daea919ce22607f19411a598e222644a7a15b077166408ea08d1265980875bce72cc6ba429e84849aaea89a9e05448d0c4b303895f10c18a420ee11b234499669884d57544c29e216598cb48c8d810b13c4309b0c521026c315d5234f449c2cc44a5e89a823084bc205494b49c88f89092312147d7501ec23edc90e24cb3061225751541664083585d011882194812a40e2658aa96a7a0b60a6242378ce02cd695d53d1551345d03
private lemma k_b_24 : ClosedState 0 238 (0x50014008201000040000000000000000, 0xa8068002140d40000000000000000000) := k 7 11 0x12f12146c286514cf08f36d0b1ae08311e8d8658db42c42cd71144b49291312509313e33827c894b453048c8fb2e11226d6314f4b4670dd1704e46d8d723c1048961c20c43408285a4a4c41f027d8d134948629686d86d88d146a1849996096083036d135e5a90e41d006467062bc89a4783d8418cb1048946c6f
private lemma k_b_25 : ClosedState 0 238 (0x50014008201000000000000000000000, 0xa8068002140d40040000000000000000) := k 9 15 0x44c8484989e91f42413622a4a2d81dc930f406f13c32d8142c28237845c45d034f5450db4944508599e0de11f44c8705b204d711306f0a2b7233a7a1175048fa5a819aa448354d7045c408ce9e824d1313d57d7923c1262053d26c6908f08f53c4f51711308f961594a2a7a8481bc3d8be26c0ce2f889884a4e3984354114110d45c849aa1b69285206f17c0902ad3d21a3785587b114616a40de1fc07e16d091ec5f0f48908909f12127a848372ba92d06b59482a7a8b88989e89e93b33c6ba1622646cdb495a92046506507712c20c4490e1a41aa44836d251141068988990b504225171840ca4181cc652246f58c1944480dc65029090b7232a7a3784781ec378960476a47319421a6a91230aea0e74f40ca9e8de17106b12c651123084188907712c34b0e065020a4aa3996123082a7aa08de45d0311739c1068190b36d6310c27a11e2cd3b42c03d882418894ece7032a3e23e899ae047a269d9b6848979310db19c2781b6258695e4610195791844844391202a364686d81ec2110285820423cd719e8582d9b622839c8712d23647840c7390e2dc8904ed0b4948291a11f40c40c40d6310c08f4f4831123391b14c40c918818d719eb18448bf1251aa9681a096a7a44d0309335c20c449ce3386e8b82188f04f4893a54504b043236a2896aca328679aa0671132628d92340c46c869ce11e85a8206b91e2246705f8ca86833a268b88d808d12d4732c67a1611e234d74946f09304c50344c8590d50406a19425a1692826d790e72251710310d089a6a4c50309aa264c4db216a0832c6da1692833d0d45d1b1846d
private lemma k_b_26 : ClosedState 0 238 (0x50014008200000000000000000000000, 0xa8068002141d40000000000000000000) := k 7 12 0x28c612aa4283a849d8d414858db5049c8166378e215626c09b32c67a1636d410931bc6100942a885b420c18b297aa23087540cd14c409f1b633d2f44c0d128c558c29184989093e18d2e28193621251825e8992727c504a311324619624645d035049b5d4751172ba6e445c655153d08319e2628183385d47510a3295727c0d140c932cd1f
private lemma k_b_27 : ClosedState 0 238 (0x50014088001000000000000000000000, 0xa8068002200840000000000000000000) := k 8 12 0x8981ad13015a86478b924d031030276c397323c5b44cdb042424c9da2640cdb23c0fa819669c828c4a4db42441c40c1324290344ca31f45c84b51b1b621210ab293b13c17482ada25a4c412d21ab282146c85a6e10d2628d92f44c4b26d0f04bc9b1268783e847823c44a424b51724c0be44c838fa55a060fa22444c09a429024d810a2985f1f421428c7d112409568585586b20e0e944c8590726c42c4951310948441d2923c10b494530851f48936c9f
private lemma k_b_28 : ClosedState 0 238 (0x50014088000000000000000000000000, 0xa8068002201840000000000000000000) := k 9 16 0x3e8226839b640c831550aa26c4195e0aa8ea81966036a6a2162784144c20ca30aa8b627208719c5447947c1069e8d4a7289a0602987a1856b42cb308f96657809e1f87a11319c5183369c8ea20c7907511320c4940c44c20e41a0642cab10705589347c83a06578898898899368796e688878db08d9031d4890b190610320c11336c834349c90a55843d35107026a1a6d90a5b99a4c845822e4c8ab24c13227d3143c2bc1d409ab28f22049f11f098ac62188fa5a4c810d1f08f8ea2a92e81821440c990691324f8a39211474949344c0f20f22047b27c0b1a26b2a4a49c9941cdb043d072264c82064c89890a8993e6990612609684a4a4850438a63380e45310f2522a88b11320e338849aa4089a9290318be0724190a19c791133449f0106818ab47c42c3ba6e262898d20db2064187720442c44c430ab4fc1b687a363092e3e814d0311324a3a820d031cea3820d03040c7344cd34e40ce16c6b10e08319424c45a0e3c851c4d0d31d4991a24f84192e4780c24c81e4478991855540c1ec22e81932024a2eae69791326447c73926aa8ea03a88f8f24984d41ba3e45c9940c73a725996a0899a639c990132aaa7608b26c4949941cd302d81845aa6a4f51312d45c9915e0b324c4b86051f08b9a689932aa82585aa3e0865988b81948116a1fcb311f2bc9358d0320c11b24c4bcd30699d22265cc771a298885a5a4349908992622c13144c931165a8b725c26e3444590a09690d55485047194990931a60d32153121a21634d3722617897844c9922e699064da1e08ba964990f096a2e2d41123d87113241a0609622d0b27cb9
private lemma k_b_29 : ClosedState 0 238 (0x2050014008000000000400000000000000, 0xa8068082200840000000000000000000) := k 9 14 0x44c2468991b51c33499045d4132c4c93e03f9326d8d323e24a2263f805d4725c12c8789f34c0c63081ac3d1e40b60b827cd4a6e43c7b25cd70252308fe25cd741c9307f047a8e0c20c24c92e19cdb1dc47c0f29b93f5fc10e23c6111208f184449461e404e3092ea384c48b8fa8799652810e3451f1dc59443c2954310f2365e5374c49b09b8ee0cba6e3b8fa04b8994c46905d0f64981ed950691329b9254b4bf0a5a464bc92825e4b45143d371491794c42654717f27c6526cdb04f8990509a22fc8f0ee9b85044ed2f49490a2669844c1f0a092f25c4d8a093b26e92aaa8396a04112c40c6f00f47b13626824ec4a7a524775ac4340fd1f24c0c2498870b79491840810f4771264c86590e25e5742493633812d2644124c24a439963c824e308ee4594a0ba126338408e613d21c7f1610811263383782925c1bc20446ad6398aa087072494848a622e15c6f034c0de2085d63c731269e89b2647928424c51851a0604f53748c8fa0606f0bf2aeb581855724cd7117226699aa4c84dc8baae117424969ae0ce81897844d89204469a609e45c8f80a6c38ce10e849ae0ce8183f92f34c3d0cb1ae11f24a6b90355c22e44d3d34c7928424a4249904dc9091f6d53140cb5554b3
private lemma k_b_30 : ClosedState 0 238 (0x2050014008000000008000000000000000, 0xa8068082200840000400000000000000) := k 9 17 0xee34c26c46c0d6194bf2342ea9292665859ccb0204cb48d1336ca91130a51426996a022c811266a8aa23413d0fa818f209b9175fc8f9261dc6114b08b49c8b83ba3ec681c84388b0a58ce1757f0a5a2e2a645a3e9e87a5280a628e12ea58e20a4a82308fa0f201c8570ec5243152c908c2d48184650f49316323e12d51cdb1663b94a5f83c88b9aa10e33844c8f15721c5f9b60ca0ca478a10ee49852d17061054d875fc5311740d4708b92510422e494416a53726c48425c4789b4944244dc610de4980de928f24699654812112d4dca58a643841c851429294a13745c1dc50a4a4c80ba2143908225a188969290eca50432a42624b49e8969296a41743d29450a4a14a0ba0c25287a2149924c4b404b45502c931743da4a5981321e84c8c2a5816ca51052852722cb935c1a63382fe92a0e508485072064d81ac7d05b28427e4848f92544c819961ae05b32c6da26096a6e8ba064d836c0b64085114c9b24ca9024c4da0a12807144d4b22cd709b40cb901f4448d65480d683a2634c34d550cb1a6b1902008eaba0e34d9344c6f2ac9f
private lemma k_b_31 : ClosedState 0 238 (0x2050014008000000100000000000000000, 0xa8068082200840008400000000000000) := k 8 17 0x9909927c0be1968493e19636c8f861c93028d870f4cb27c1268b9ae3c80f44fd63028a13a823081e8faa388491f43ccb0ee3394a05324c17e5285283724c17c4993623ccb096a2e8184949090a13649806f09d2503785361d3d07d28d4701e83284914ca501f2157f01090aaa99622e0898c6658931bc58caa8fa83815707951ca54f51740c9f05ec44d6f18c8f11724214a358358f24f82069e90745c0a5015834a486936067504849b611301e839294398ca8b94124cd7045d2908b828d814b49499684a6e879520da24c4c81b4711320a92fc51ac683847c21454a2e498214b594a17e4c9166b805e40c6ba6e96a1e5c80a31f44d99640ca91320515091944a4d510a5484a4908fa116a094a0898931bcd50852949935cab
private lemma k_b_32 : ClosedState 0 238 (0x2050014008000000000020000000000000, 0xa8068082200840108400000000000000) := k 9 14 0xa332c32cd32944b410e26c8f24c0965189b92665823c6513120aa0a065488985f94a1366d96a0ce0fa09f9268993723c3d9520a5152a197e14a252019d3f47c93484b504d88f24c6d8a32a428c22649481554b89568380f22948d2fc1bc494a322611f20e4089358c22e504654fc17c226bc8cab79526584980a69ea2e548ab0988f65aa064f832c6d94a20a22e4b49499636ca9019d6d24e9481dca134c8196a1a65c832ca50d32e44b44982fc4d8f66d8529a65a8658b52a53105f9968fa1e0930b63083887b1e433845c1f44124c4d847c871263388b2cc0e41dc44cd318440892889869a4a25ea08c20b34948119c26c25ea0925184972ac5141e41669b9476644f02ccaca4e2b296aca16319d7919412d1948f129085194279362cc0821347922607914c378ca49a2e0a29aa039b3227a4a3680e63687924c27ad49023284a51f2350909793b58c1952d1f42c63381953d25296909504a907104dc8f92622c4294a1164f8499529280a64294a07122c9f0932a5172e4d7
private lemma k_b_33 : ClosedState 0 238 (0x2050014008000000000000000000000000, 0xa8068082200840108420000000000000) := k 9 16 0x4391e26c5d426d1703f0dea09960438855e4b091e6d95206510e1e4a5142061264242242c3a4a4b8852e42841943bb0e54810525286161105372ac1543380c2339aa4c8354992ac03d1cc42932284b90284530eeab85994b194a903c8ab8aa5084f48187a5281050f4d5264154a12ac0969323981949922c3d10a5c8338790ee166298372a42f01e4650770f222ca50970a51e42a94206552c4b9525984b973096ae632822c994f4b91251325583e8f825a19d3d24225a2ae849b6125142ab8988ca3c844cac8861254244d0a2b788b8368613323c80fc5d0f296afe5491e01e51f194b3010565574132137575b95cc2ba94951594610610991e41e42a8e20610f22c8fa1dc9729418447c8285d12d0f497061055494a52e4bf35c033afe45c850f62988484287b14c044c1d504db1a46f23c5082269f889a6e4d82846713f1415e52111f16336d2941c22e4da0634cb5004e35c7d1e4a503e8a51ecb52fc1165f85f8278328948fa5f8f623c1a23e946839032e49f04a4b91526b9030848264d71964b94a28c2b25f81dc4da5a6d9032d435c6997225a4a422e46d451534a5af2a53708f8a31055e499048ca51163e828c250a5146309325f846c612a411b2e6ae97e2d64a46552d36c47c48c9b40cb54c50f
private lemma k_b_34 : ClosedState 0 238 (0x800050014008000000000000000000000000, 0x20a8068082200840000000000000000000) := k 9 20 0x8a1753502112ea790e27c10e5483d95e8b81d487051d2d40ca511a11718c7385295e0419ce4092e051c392121b84dd0314d3d27ca909e95228446ce72dc294295072fccb0509ce15226555073a1228440c9927c14a4590920e6b95610646c0c1ac65b8ab28413f4954b236549961170ae10e2347b4e411e11e2bd1718c16a3e81e4a916aa593e418009697aaeb58b558c9c9324183e8419324f95609f2a40ab21ca1344cb40c2964f8528a104e4a523450a0659840c44d472a4cb35c08496e508a932ce71fc13d52c3d0c390552ca5020c1f18424a7489e8a62da14f19c2383e30a961d211208e0f8c29d95243c18422e3391603283152c4b05905a4989250bc3d1940bc8522c9908b27a5084493e029a965552513214b2aa9289951c0f204cbaeb28ca4953d13d2251708b8c22653b2a411c4dcad81cc4734e1385e1320ce5087e15209729414ca90bc2845287ea9832834ebaa965456b4ecab00f20f87f184a50612a406b69c6704c90e1162b87f54c06752d6b4ec52d174f42ac9d8ee59814716c7912e52851c9f01e9164c9725fa2609903d9326b896a1e5c83d82658f2aa4183a52d43cb50195352624185e4a790623c992a419c07c879061dc1422d858c831ae27abc820c5b53c991a25c830ea7ab62961971dd6b1a2358968969371d51b2d457a8e1432b6ac81522da8e1891ed370ddaea0e92e42e454aa6b5a9696828653d6b1ec0341e4969662a54b4e40670dc8305992ea587b4f5170548b35ac152ab85a91e2cc28403e4c8b52a4284548b523c106a7966a58b61056042c61fb363da4609920cab40c18318358cb70246b18f21ccbf2943264ec91a2e26a24aa591b14c2f21f82090627a448c25499614f2b29a8a79174f445d3940d0709915913945c20d0d2cc27c0821ccbf1565284154f02986e1743e96e2aca103709f52c9181941ba8648d092a4cb39c93
private lemma k_b_35 : ClosedState 0 238 (0x50014008000000000000000000000000, 0x8020a8068082200840000000000000000000) := k 9 14 0x3094a2d4bf04c4c290a5c82854913b4dcb53a4054b969c94b45c2845488794627259a4605087556c10f56c9b196a49433a406910a1e43e8cb26d0f4c51b39c2a415e1422cab617e0a8a76c1aba878518b7152658ab48c22ca79351210a15753902aca14e40a11367496a4250f54c4e54334c0af3a45f9362b601bd45214b916a748295532fd0f46d070a917e4ec2a49d93e1732d45482853f0a2ae6a1a121530a9382ad94292a7214f2620ba12e3e83593102f2849b4dc61c4dc0a650a9ead93b41cb50988f22a44795e0a994b1e44b8fa0ad8863e83d84b89f1f4690e91e4b52fd0f0a902d4bf4c41425a8bf41d0f0a1025c835f4a5a4aa3a366d81e4578a936c658184a90a1018a7e5f813b49435174529526d828422cb954cd341c2965483c8af057ad65c9a68b9ae06d0879b639c8713e10905248c8da0e06f0aa879b6136212659ce5b835d0711b39cab2840ce06729e9ba1e6d84f80f2ae8fa27c9341c126699ae022aa69b81bcd319627d07032c7b06e4ecd335c21a879b657811e29e9ba1e6d836c9185e27d072dc11693869a1a5594a0bf1b42862d88519c9f85747d43c48c08a6d81ad0932c2f0499b628c3d1090851aab19060de07d4ecdb27d07052a0e14b45c36c0853743ccb35c7395221e39c4340fa87a0e07d43c73a365184986ba0e09aa468693743cd32e489
private theorem closed_b : ClosedState 0 238 (0x50014008000000000000000000000000, 0xa8068002000000000000000000000000) :=
  (br 78 (br 115 k_b_0 (br 103 k_b_1 (br 105 k_b_2 (br 131 k_b_3 (br 107 k_b_4 (br 129 (br 133 k_b_5 (br 143 k_b_6 k_b_7)) k_b_8)))))) (br 83 (br 129 (br 147 k_b_9 (br 135 k_b_10 (br 139 k_b_11 (br 143 k_b_12 k_b_13)))) (br 133 (br 131 k_b_14 (br 103 k_b_15 (br 101 k_b_16 k_b_17))) k_b_18)) (br 93 (br 90 k_b_19 (br 92 k_b_20 (br 80 k_b_21 (br 82 (br 109 k_b_22 k_b_23) (br 84 (br 66 k_b_24 k_b_25) k_b_26))))) (br 103 (br 84 k_b_27 k_b_28) (br 133 (br 58 k_b_29 (br 63 k_b_30 (br 68 k_b_31 (br 53 k_b_32 k_b_33)))) (br 143 k_b_34 k_b_35))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hcent hdisj havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  rcases hdisj with hA | ⟨hA, hB⟩
  · refine use_word [(114, false), (123, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false), (113, false), (124, true), (97, true)] closed_a (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hA]
  · refine use_word [(114, false), (123, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false), (113, false), (124, true), (97, false), (99, true)] closed_b (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hA, hB]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1_H1.result

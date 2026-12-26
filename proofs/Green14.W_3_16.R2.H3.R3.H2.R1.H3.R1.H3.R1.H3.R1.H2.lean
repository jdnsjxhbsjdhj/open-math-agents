import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H3.R1.H2` (i=4, w=5, extras=[(97, False), (99, False)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1_H2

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

private lemma k_H2_0 : ClosedState 0 238 (0x50094020000200000000000000000000, 0xa806800a000000000000000000000000) := k 8 14 0x58c2b95a94a6e09114a4984949f96351c949620a2ae650d6f29604697eb18929415bd672ec59a1a19e0b287aa396709309133c0349421215c1d99e9b898848486a8e4a47d0b1a6e10698a6605715433c9104ed5d28a4da8e929621d21252b4930ad33cbf030a1a0bf56cc5a4a14a18474828ec093b5bd25212b38a18142b38fe2fd250998b8a4a29a62af9760bf58c2129b867801b1a9295a20cab46c23667803d20448840806998424cf52d2503f893224164cf46c14e10eb78fe9195a0cf14760d4b1472528d81cd8110558c2ea39860c392ad2501bd772c6b783e99e8d9234cc4cc9194e5884982a4890a933d1b11b152a597e8384a453a9212325a4a5094340a51dc46c94ac299a6214526a8689887d0b0a6a4c53346c26a09eb395b4cc9890d4a414e869314b4b102da2082d13b15d5b29294846c570208a54cc104a7205312b50f
private lemma k_H2_1 : ClosedState 0 238 (0x50014020800200000000000000000000, 0xa80e800a000000000000000000000000) := k 8 11 0x9514a31a4694a1e1372628d85491b4b49499e095b0e1fc25424ca53540ea3089092968c5d43723c0dc5dc772ad3f096a562464a44b0a8a564c51309f1235542ac6aa569f856a369b86a8f112308d126538469a298846d431930a51834a451d1b62c4b4dc23ce943d0b01ac54c5912a308a38f2528235790930ab48c698d614a3e9122522824dd811255140ae529a612606b2944f8f10b56311b0908be55a7e8588487106f24414752d2525214709c378ab46ca904d4929228d9a267816886a4615a498cf29d07
private lemma k_H2_2 : ClosedState 0 238 (0x50014820000200000000000000000000, 0xa80e800a800000000000000000000000) := k 7 14 0x12649454d0904ed8f4a4126909122660674cca933cab0892bc1e227e2993b156568098921564255354fc8395255827e51d3314c15620eaca668495a6784943092621cbb44c0d54cccf021cbb51c9ba4281822636c9308104d43d0aa9d92694814d3325a4a4cf2b41092a4cf2ed0f
private lemma k_H2_3 : ClosedState 0 238 (0x850014020000200000000000000000000, 0xa80e880a800000000000000000000000) := k 9 18 0xaaa164881fd0b21c0a959c3453f42c9f09291b24442419c2f92227ca933c266358290345474cc9302aa89a661e2b18de8580e20dea39534cc9309f8de8592e2121424981cc40ac61411bd1b42c8709090205946c89040ac61222a541023825b1e4ec4f4cc6f02392604f156aa9671bc4942904298f204454241351ad1b24a6899e26610ea390b062d250484935b551042c6d86db5244a4a48d7916440c082d487f494918d69b809090a2087a408034891652929cad04a4f158c9f8c3894ace4fc4dc0d41f4753c458d0d51c4953b4cc01e9563e8ad4ac929a203ea6a4488d10d036b02565210154ab0e648a264a5330418622960ce27d632361183f822587144418448836bc4f0999351123e81f4f11561a8552452533c6c454485a5602510d0ec06d0e44f8fe2ba8e0a384ea591333c25239a1609b0ec234ab05515c4fc28e33c8d14aa282b83b1fc27cab19c0e6b18d30b1aca9f856030b72d599d03b0ae3a8a503b1f45314503b0e6b183782b8ab57cd327e0bb121234a40f11f46887615d4711333c034948712504a43d11aa38918d61d899824a3aa46698082468de33d3707511a868ae0a3a8a228a39351f448c949251d41d4ad3c40940ea9fa1624a678e65396202ca4a438ab03695627c2caa994513b4f427d3300891b041a464683191b174f151d25015691a8a4946d0ba689622361392369d8225252364a5331a2588438688e65699e03b4ac2669292133c2340488ea0b2168c6468873c52329caf
private lemma k_H2_4 : ClosedState 0 238 (0x50014020000200000000000000000000, 0x8a80e880a800000000000000000000000) := k 8 16 0x84a0a0de0964f85e5090a92624f51321aaaa6612a2364883a9620de2d61a2378e60ea4095a9f8aa84a4ad4fc10e98891011c7310520411c1bc688ae2057f2b5370b11372b54746cdb06f0971332b458a260989332ec58a2646d4740c20414e27d2d04089329c4fa5212927c4a4a74c403188e0e64146f2044694e95a1612b08b4a49f36c14e9492d10905713307542c9a8e64ed2d09b0ae21239a529b89989aa368999e0914dc11a688ae28644c1cc9491359c6701a29a86a3e83e8a50b4036c7724c3fa663788b15c2263a9e24f82466d90b1f41474d4db03921a9182a87d4b4d123c1a640d231330631266990b4a44d448c858ea9694e58848cb108d16209491a2c4a705894e37a46698528234570790fe224d1116589b615a2c4224988449622452d018c574dd1b33caf0204a74c444ca393e08f08d92d25d3314e98809b59c6f0848e6509022344fa568585684888d88e09f11d3351ccf2ed0f
private lemma k_H2_5 : ClosedState 0 238 (0x50014020003000000000000000000000, 0xa806800a000200000000000000000000) := k 9 18 0x27e838d742c36c9491b33c0b12bc2da0e2dc35c25c5644489347c58a0e0b593e8fa0642d3d00ce57a068f8d712c04b07a1449513648809e39a1644cd733c41c03917c5952b47c7f0218968e66b83f89727c10a1a839244cf0430738968d9122361226783f93e588fa1221b65b882841874a568d9ce0575a94849c92267810c3f049a7620e858ce2a62864f49b90742c7335c61042d3f10c24c39ccf19c10510c8916211308d5d42b9ae678e60498ce25ce719e8d848420ac5a7a1351f01ed350de3682289a5884f8d733c6d8f32bc534cc4dc8985f833caf0972269fa7223e33c1622995e25c91044847c6d2c4af20c1fc1bcaf27d070a288d8ce8384ba3e8582dc2fd1f434859e604fc9744c1d2ab8565331cd0b33c11f0fc4d87718419c358b325c9335d2505709353419433c49ab20328a68faa64b86b89f039ad60e61048147c15e1cd1f1fc2d62dcd70771124b92606b88299837a3667a0e25205f4cc12127a40a663989084aa7a13e83813c2091233c3fa9612a9f92e8f826eb19228d9ce0ca0fe27e4dc9133c4dc05308a2048906524d5725cd707f2fd0b0085554cf4fd1308d91233d0736d090838971fc8d80eeb78c2086af24c46109714d3f10712e37a6608da7e398133424d713e8386d88346d292240651fd3f09707f27d0706f025284912ab92e6ba162060838fe40c7d10b4249f090a6626e0b9a7e41d331cd13037aae0ac8de998e6859ae0ce25409a908c22261ae928fa0194d72aa378614849291b2249133d41
private lemma k_H2_6 : ClosedState 0 238 (0x51014020005000000000000000000000, 0xa806800a002200000000000000000000) := k 7 12 0xd706f47c96822c36c45104811222524b408387b1148948498aaa2364a56521405b882a381051f24c066499766b8db009a1448d0da12aba04104987358c898d646a7a09354d5541c28283a36928aa822a7a044885145954a495
private lemma k_H2_7 : ClosedState 0 238 (0x200050014020005000000000000000000000, 0xa906800a002200000000000000000000) := k 8 16 0x450488488fe214cf1bc19433c4b8de49807f234bf09faba83810a4699e6da4a0691220d4934d44d025c6f24c408499850679260454cc6f06522d350459b69289a18736c0ee6d424c8503783921465505050956509b0669ce25c9311a019a484971ce4989b1a4468ca09336c8514103b8ae1041dc0ee0a8ae288d226a3292a37837842d25234450499ce36c8b4a412e8992b0a093556c21e36ccf2169b85041fd4741c6da4a18b33d131ac4d44a56547c09a04d0a2928e61288528489
private lemma k_H2_8 : ClosedState 0 238 (0x50014020005000000000000000000000, 0x2000a906800a002200000000000000000000) := k 9 17 0xcf1353324a1b144c624d29b14ac045a966ba2642c44c8b91a929354f42264580e4d708b45d250cd11622644a6a2281352521423e838db0932121032ec0932354b47c8b35c1266b93310b2ec8199e0112458fe8fa0a73aa608ba4a2144505784990a195250d70a12dc49841c2591a083a961b926bc84581f91a0cf36c4984a024a2088a5788b2345b82dc8b24c856344d07f15f47c47d570cf11f06e49a2e11f06e49a0e19e8588390b36c23440a069e82480dc8d49417645816e4088d1ac3cc85a3e92840a0a22815c3196e05f094932144a912a98e61b63cc1b48911a2ae08206d0371a5790452250925a998fe08fa6a4c4848ce4b50f0448854cc45c35c5343caf05090a0210d24988b921085a662bd2526abc89a1b625a6b84281443724c254a74cc22e6b8f32068f88482084925c53a1644842c8d0468a20a236a0a069092168b0a4a0fe20644a6a22823449a0a1a822ead820ac23492a9e8e625a4944d49287226a041c5388e16da926c454f40f34846b8de0fe14435c288e65b9124085fc391254fc1261c88188624a9f92d6a42340da4f88d47c0da9c80e440aca6155910322eb486d8e75b44100f8408ceb29355853d09f2660fe21e53840c8794e1fd8719c45c0ee53a6a4953f10724227a82a12bc8ca9b87381449535c2544cc6f0cf29d37059c9519a5385f9168f816d63561255311792820954cc0e6204891269f833d5b2ae08d33c44892578de04f55b4944a9121b614f4d52124c8b0410918db1a5790b4a768f94e83822832aca0fe0de1fc4ed0f17633809f53c9fa663f82097621ac628296a160691940d74f4a58d692850434afa4a8b292553c1956d45c24c3283589521441d2542529
private lemma k_H2_9 : ClosedState 0 238 (0x50014020009000000000000000000000, 0xa806800a006200000000000000000000) := k 9 17 0x1d299847c8d13e0234d54f4bb04dc530412cc6f29d3306f2be23e2ec8913d29d2b45c2b6434989631cc57445859494a1a4c5734ec0b11bd1b13925a46c94a6e0b125474a1a1622364a53102256712d3723e39845c7904690a0724a9d223e828a69981bc9491f4cc0ba0e6112244a712a26cd98de12a5b89f4cd1735ccf1530de5bc0734a4890832c4b700f9064f819a3da5210610f47c7b13f45cb10338e667819c7329d3b0b10b109f08f962678760b50d0418908cd2248d0224671bc5899e21e0892c4832dc22e112678ce3d8e60832dc4a44f49533c19e378338f6539aa998588bb84484a9624196e21e244cf46c21e1062546f0f646822c832dc0229064689112409a418468ba03d174953c4b102985bc6718c8d04ad6f19c7b29c03794a2dc6b4a42c420cb73c48948d070b10a708b1ec1627883f9aa37a3e29e1625386f0f68781aa9e84dc5729c2463129ba7a4848923435c4f4bb29415c18c2ba8e03b8c61ec8f03c8ce39a7a05723c39a3e0e6839628b81a811c5d25445c6d0f109a9e246d4f046d412669093941c0953551704a9e28fa7a11b2544ba623783b8a703988b14e1189117447c46d411223791a21e0911ac599aa3c47b33c1fc224b108297633cd51e24fa0623e0fe6b8a08468b114ea3858a520969452daa39332c414a589768684e4bf03988f4fc999128f84a87b18f2c41cc894ad170b1060c8b2c52925a116162538bb4341292354f17e8fa1e1ae25a4d425a788d553d1f0468d547d2b40cf304dcbf19e8d8a788d99e12d252998de2525742364aa6626611a45962988508b14ad0f10f3ccdb
private lemma k_H2_10 : ClosedState 0 238 (0x50014020011004000000000000000000, 0xa806800a00e200000000000000000000) := k 9 15 0x15728ae1ac61212ea2b83b1fc1cc43415d3161d0f03e94e23d0319c02d8670a428a6248428a20a522e84a50d0738a74cc20eb1a523982285123c610104570ba989391f48b1310989291754546c04b4a44f4910844cc48c8d8baac28693d0a44e40764888926c1bc4b1442aa9083392125226648c94a7abc846d790cf0a740d393a46104d8a60510c2258910b7126998de0932363085745c6d0398fe4cc9c9291f5b9039a6611e26a6780f41cc5d0c253847c8ba8e33d8743c0f1044114730feb183e8510cf02886a0a50f0a740c5761d3319c0b0a6a434290f44d474889039a9a0bf1f44d83d4d4908522e821a999295e4434e91840f40949b1448b1292420a223e4582448b1666780523e84b15cb74cc0ba185452428ba36c0819e33a6a2361c8088585350a41c87a131236b6889811307c6743c8dac29a8822725140fe22c5706706f29c678e699898855c5761c4348b43c20a4354517129e98a3630815515c9b18426c1e9120152ea55535272488a21031bc4c43382b96e1224da6621a15d171b59d
private lemma k_H2_11 : ClosedState 0 238 (0x450014020011000000000000000000000, 0xa806800a00e204000000000000000000) := k 7 11 0x15c3d0e71847902f23386a2aa4e59d0622882283102f84a148c206a0291cc2588a184792340fe225870ce15d4d492a3614d15d4d492a361d858c8d8ce08b11a8d90639821e26c67106228738cf053a621ce33d390b46123c7d06709b09b2244684847f07f0cf1f49b0b724c468761251b0108106109212244688a0551b1cc6d
private lemma k_H2_12 : ClosedState 0 238 (0x50014020011000000000000000000000, 0x4a806800a00e204000000000000000000) := k 9 17 0x4d1e40411b43ca662980ec18c3587a1b47f03687609a0ce208ae4d827c3d87648818c2b89a20629c5d23c7d10b09304197e8590719c0838ae125871315d4670f217e36c28e4c49497e27d0d078af20cedca0e9f85f90b14541d1b1fc45c23436a165da4a03c8c615c7d015c4b1f49b1262260678ee5da1623e1372fc8fa1a08d22d172167990749425025843da108b625310a426247843d712c26689a27a44858440c4d48c19c41a2e2362464ac4d4c443c24645c4d585392524684b48307f12d2249b11a3685f851c9b97e33d1b08f97e1168b9e60bb2fc53a1607d2365f8116106ab97e29c8d03e97e4d8ce83a4a0110e605b90620819c3d0a45702082907c5d1f40823f80a719c258ae1cc410523e820c731e49b08785210f1bc2e89a11321e5f8fa4782ec6f06f0024572dc5db523f87493604b43c5d8ba0ae073a7e0b711e3f89b1e48da1e258fa44a6a22802f23c730a42083585b81bc9b2fc570878524791211e4884684d82da9e8785843f0521290c41c826084f301883909c6704789617e07990624a5c561044128e61884487202608f0e6b08961488a0ce22c5983b8419165b82246705743cbf1040f620c16e8d9162b87a3e82423e82663b8e65b88322449802f15d5b28a7384596e2e84d85f9ce0418e64596e2281268d8585074a4570f47906f08f0a401d87a5b91623402da9e8789619c8f1f405210d39c5bb3a988f22446108d87390708445c0451cc216e53d06b4940458425b8e71cc22c8791eac8ad86749f17e1e98d4a4342b695908589611f4b56d30ac0a4244861124a5
private lemma k_H2_13 : ClosedState 0 238 (0x50014020021000000000000000000000, 0xa806800a01e200000000000000000000) := k 8 16 0x9123e2b245c8129c13344d212362421754cc96a7a8b82ec671228f99e126097176ab82448140c102234bb12e8f94e11e1022349133d0b0a592611e1768f94e2dcf303f99e126ab8bc80dc8b0d506f61c22c1583554c5b92633d3d47c0de9b8a784084a86524c05361dab235371fc53c17c3787f03c8ca4988d55c9711313b5ec08124c6753c19d572ed0b04080b47c02e9022b8ca0794f4748826782969e85bae6678a74cc08f91acb83e08129c22c4241954b4f43544aae667a6639844c908821ac2261ad3d242b78116678cea59768b84848102048b142379760488ce40822ebaa7a46a1606707d0fc9508f91640829c308f24699e8181021fd0347c20446890a06859e66b84cc194bb47c2664084b9260204d752d3d022cd7122998e66781029e8ba5da2e12e2ed0d053a6628a4acbb0bb47d0539c33c22685824d3703c8fe55c1cd3742d3335cdb
private lemma k_H2_14 : ClosedState 0 238 (0x50014020081000000000000000000000, 0xa806800a03e200000000000000000000) := k 9 17 0x11f09591f534e94cc02e8955dc931769485356b47d4b094886845a5249849809e9e91e20d210d65da9607347c0328de4488b1cc8794e1161cc9304593d1ac9097699a2e11608b1ac094954f406ea984cd3d26a3f812c7f27c8904a91643c5dc2543b8fe1e22041dc6906e458734cc930a992b55c2ee879174cc1fc45a3e04848911e2294d22d472ed13052d314a416551533079018a6666a52958b58434a79161291cc4985daa684a9603fa129ba668f84e51f053a6247d0f037435231090534a9a668f91202253347c6124c4cc8f8424890ee909768d9ce0a791229d290a71760b6b8a02a524b531023c7919aac83f87d2fd1f099926096ab28794e06b2ec53a4a024d3f1cc47854d59302cb94f2245fa3e13322d2b45c4cc0d71fc4b8a622c01b8a6bb93152d2923e4988794e2ed0d10f053d3f12e3f8a79760f14fc9b9128fa267988787b1212a646c8b04189f4cc8d92e10f22c29428252a421ae4aa6609720d1b24694854c034510ba9992310f0954cc91841a361e8246298918c61e809c45a9e1cc0ca458971a406e878c626646c6f20c0a608114d3f21ea5822c6b0a12053335c4cc9f47c7f035d2124a12e22d3d090a129593952c8d92306a8734240821062f8fe25c5301944285e6b89f22c2426b88318533029e6ba6646d214a49301a4431fc958112949234cc95a1e53a0e0328ce08a3991609b94e1dc890328954f48f9161161dcbb4cc1653569f8fe1172124488f2ed1313504b2fc4a49b83ea62a584dd2d0258e616c12a3ba6243573086a2e46d614cc2241263b84aac22c244a6627284a268783f80cc06e8b9331cc0161b926a591621a5e44344109503722620844c931a43d11f2526ba1e8399e01e44b51c4aa2635c1f4328989160532c29992a87844c6705e53546d0f0a68214214dd0f10913e25648d0f41c41c95a369491229cdb
private lemma k_H2_15 : ClosedState 0 238 (0x50014020201000000000000000000000, 0xa806800a0be200000000000000000000) := k 9 21 0x2244f04fac624aa397e02e90227c4b4908ce1aa84ac65380de328112408ca5289e083294bd97e26653a2e2aa4c44244f88d2fc74a1e0448bf59c6706f08f5dcab8ee30e03323c6f17b2fd17050c8f19d1f0126bba363b84c47722c8491743ccf03fab611a5f90900892047f54d090328a72fd0d47c13521244a3e4c443454ca2854c890ee498830fe9980891954724c52a827489585d53547d0506f11a5fa3617e29655c194528ba1454cd052429e894a3e1291950d45c256a281148b08292d4cd1b3a50f39c42c8b88788f88fa2e4094e2662664b53d045d5f1ac17ce947c28e45a1e4f80ba8f8ce09111c77113045d3d226a78ba47844c8da820de8b8d667a0621620655c8b8ce42413d1d2229122444f408b8ba819094f4749121a4650e92148b0fe05d45c87936010c9b11e2d88a13608933c318a20f4d5027a338824584242064d86914c1e2208ce4580b2a66b09590a430a7a48489089a424948f6a408b564e92446508f020a120928620f48b6344d21408f6a4671b48106710a20406f4850b06f09e112114338d68b9060328d60ae0d644c6f1141aa4a46511290a2e4594a040906859171090408ca2947714289885819436912285130cc42c14519452a2e06ab0e37a169e84781dc530c240845a8e898ba14744c23e33a1608f93b0bc8b43ce924c12623c22e42c930c622623e8baea0a742c81ac69e8ba1ac06f4f4678d607724d1322c8d35c067494bf06720621a5f94e047d1313c3593e2fd1708d23e45ce708b43cf3
private lemma k_H2_16 : ClosedState 0 238 (0x50014020001000000000000000000000, 0xa806800a2be200000000000000000000) := k 8 14 0x51cbca4224a0b4448ca48846c236738ca48a7e13706518485a1e12e09492d08d6316311750c6d8e614c89a1e678f61062364b8494f31ce24a06aa38505075c412c18dab0d5a82378328fa9f90f42c7f0909e610f2aa3f846c878964ba164a489033885a463f819d0b20e8789729c29c1162e802718c298463485f51c44d3919c045a0e928ca4899e4688f83299e0fa36c39c654fc1365384a44ad4d0b446825894a1636c79aca08b33d351942250543c43c04b4fd0b0654a4890db045c654dd1333c9727c0868582480723287316c4520c19c8f084a8a03d1f5290949074251f43c3cc1b64184189f43d29023d4746c4243a51743d0b1aca5
private lemma k_H2_17 : ClosedState 0 238 (0x50016020008000000000000000000000, 0xa806800a001200000000000000000000) := k 7 12 0x1210a385281b9629f97e1620874fc2c63784a8a69b846a4a5699e8d81423784a8a14252b06f4dc2624dd5111b11b4dc86839a56998236d58965fc23c48c8d92a27d510a290d48c8da8e6889688dac255440d3122cb106d162244244244d113526e56a362622c52933d0f10313143cf3
private lemma k_H2_18 : ClosedState 0 238 (0x52014020008000000000000000000000, 0xa806a00a001200000000000000000000) := k 9 15 0x6a83884a8fe0afa8e3f856912789331bc1cc234588438d753cf122c10e14726a439421231d4b13c4a747c16729c14a2c4a72fd1f05292a6ba1a00c8ea4886a88f00c6298594a44921a3c94a24a4ac1291056725423c3c83d07907511e48aee07ab6a7a5084395a16d4f412a2aa3e51447c23eb48e614548c574a40195ccad89192140c0a7114635bd3d04f41d5bd1f23c4a44953f15d51408a4a4cd51d0d2c44e41c4bd97e1331ccad05291f1242e2a99451cc2c45091e0e26aa7a0a14b451ca4a521472c5334341a4528479620ba5081654723e16229453ca154cb5af60ee294509a69297605682c94a0a11644a8a622d1f54c4f45257d28211a2c421c46a46142be8ae0a290e95829446ab68f8d71252905bd4527e588a11030a29622948b0da9e822d3f0b114a96a3e479128b8354a716214e2c5290b11aa968246ae89f89992d515172c42c656d47276162285230a2a668b92d29d0d01476ec7f112a78de0272fc14c076138964a84a8788d553c568c65384a8948892c48b47d0f
private lemma k_H2_19 : ClosedState 0 238 (0x250014020008000000000000000000000, 0xaa06a00a001200000000000000000000) := k 9 19 0x6f0489aa68823c4e4a115a4689c84e475254d548c22c15c4cc6f16b22d5f27c1423795610e0590571e4a55643454914f06f58c246528d1016488b194f5242be4154f54414a2342d5653d14704791a2b4cd045c5913e2489685a52a420de22d3522421c1bc22cf148c8d823c570254f11bc68a9e11e12225426aa791678a4611615c11678abe4f84ac670950cd4cc6f2ad1f08fa8e08b51c8f8ae9353c52343c04aa722b811463013622b0607a11e3c86d67474a7207523c44a5a25a908ae2428da8e9b819c3ab1206327d9306713e9c8234490f20228ce22c630358ce2ba8e07b0dc9123c26e4cd59137514734f409521c4fa8e090a6ea393923c39a3e8b962047a629183384688f08f01d8de22d4f51c87022cf157c9f47c10e968d503587e14515453ca28e252815b09d5f48c2345890e0b11429192115c8f4f51713d35cbb12d1174f40892ad1f236068a7214f1bd3547c0f22451f00de1f922a7a429e9aa4a88381548b3c426a1d84e50727a2361e8551cc0baa7847d4f1bcf12544f82546f2acb1090824a3e4c51b2b4cf01e45703188b61ca79e28f81d44a962234098ace5b48756426ea893f5bc0675444f5394dc570531474f413f1647515910753cbca7a4382553d272469e28f80674c48d3c50f48c0564a28f29c94a12a43cb14dc24228410a1e809512e9eb569c99d1e464c8929411a2546703391a2553921e58814a9c92d1d4874dc570429420571e4b10909370bc8d027a7a0a11223c88d4dc8723d17051c9aa3e484f133ca7
private lemma k_H2_20 : ClosedState 0 238 (0x850014020008000000000000000000000, 0x2aa06a00a001200000000000000000000) := k 9 15 0x25c1d96e043aaa415531cc0da688a52ac2341169e9252b4509e203d21c4b89f0552345cc10e2da908b222c4901652b45c9d8e62aca504389604a034528751bc0e65288d5e40b38b22487329407637843b164a8d60879231644f94a0220ec3992a0de46a3e6689e9429481cc9508d2b44f4a10a99a242421e5b88289111a55a66055a725084a99a1393c4ad48c49421c4a96e2ad1b47c7f03b0920911252316e0760ee1b4491290ea2361d81bc8708b90e23459124a503689a8ea8693e11a5599a043834d59224a51365b83a8b084ed93302508c092a1424da568b812c47c92ad64ed2b2ac7304582ca4a5289b09b06f17320a52a2e10614a3c96e39811a9285dc95345230998a60da9292154cab4e42c69191b0b1a46b584f490ac62420b226a0884948c9da9e37801148c552845589b0830b22f24e49113627c750919222845d494f12c44942521429e9a68b8468668960e608d12cd5254096868ee0490e6528469212c46a8f69983986307301246a8b21dc8d27a998f69d848842942012a2d8328b8b212a3b91a00c91a2245912a5280d41f014c8d1122c8d1124b10a102d091124b109529433a1422b51f3c46691a3181dc8b1360ad3c48d049294284d51ec2c45688f929095aae0b22523a92b58d0d1248748ca70488ad0568b151c254b758c6304695a39827223e3450f2c41631bc4692a568e60244b14948fac643c834ec23e46c01cb263c86d1cc429aa4a855412aaa8ea0956050f1cc0752544d8e623e55a7258846c4904489e11282803a448de234951ccad4cccf
private lemma k_H2_21 : ClosedState 0 238 (0x50014020008000000000000000000000, 0xaaa06a00a001200000000000000000000) := k 8 12 0xd104a9a212a2b5731cc3442244a89b2c45683a8d109513129cb115ab988b88bb0658c834ec04a4395cc5309886aa728f917344951290330e69b826c4a8e62ed0d0399a28f96222e46c47c952b53304689603b2544699a2842342764ac988e21d24494a284bb0490494c419c13e2483b4c495a6613e254d10a2a522724a537057d4527e99a1a8b96215d09c1fc3ca624ac2ce5fd0d2563780a52b0a4a1a4ac0ee4689b9122ba66046a669ba8e8b94e69874847c9502b92a5ba6612a11a14e528ad1ed3b04f53333c1bc15c34d2b0574cc790712ec19d1644aa6e1334a44911e4494a13d4a42663a82b859a7608b15d332942148d29c08d14a9e8ba5d9420950cf4244dc38806f33c8fa6e448aeaca664ecad45cd7
private lemma k_H2_22 : ClosedState 0 238 (0x50014020200000400000000000000000, 0xa806800a009200000000000000000000) := k 9 19 0x19e05686879a8a4f83cd0d22e21a8794e0819a68b886a1e4d80973c5312aa1941d40869289284a1d4630ee4480dc538c6348209022482c847c26afa5547106b0484316344d2040971ce92a360739a746d854a4692144a40971250b1ce9289c83b0870d63b82368b86e318d219e688aa24a0e74943983f902a98f1244ad0970d51171cedc8438bf4a44908307706f0228288222606f4f4411244290202d052a884a46318d0340083182420682547d8d0330830445919c398924482049710b089a16415570d345c09706d0b113206a38338d345d6f061c9e90e85a9e6b82cc40ade73822c868de0ca4383d88b0890e2059166b78f622c6f10d10d19445cd521cd70458d64b8858859aa434a747c41489a1e11721e7988f90f42c43c0f61bd1721e858ba90f22e7988691b39c592fc610e721a05a092a481240cc2d7640f61689082abc80cb1a2c85e42d090b1a248e230840cd50a5a920d31163283535425d5345c0653546f35d3d244a509d93e0788d11bc9f0f129d0b04f4f129d03089890a0a1335153d06994a94a1616628a28a4f84849f0aa5fa7a1392a647a267984fa068b828a4a53d23e8b84c4a546ce7094894a6244cd30970d31ce4da368799a10345c13e738d352c0551bc538378a593335c53a2e40d3d1740d757d251394f449447c4c52528acc93955c2041042e9ce27d2b0478ea2246d073a4a5741cc4948fa1635c1ce35c3104a0e60cb1a0d7494aa8ea2690a82806633834c798660951706b43c9f0a3815c8b54c9308f45c10237a166ba265086889313622e037aa246d1f21e8584587990b0f32264d89e9220b252a2e6997e22e22e43d45105020ca50ea99a62147266ae9452c292a3623e23e8d89189191f5ac9291614a4951743446c165454a4e70e706f0271343c4592441240922451b1bcad33cb1
private lemma k_H2_23 : ClosedState 0 238 (0x50014020200001000000000000000000, 0xa806800a009200400000000000000000) := k 9 20 0x434908ca7384b89a9ce40821cf321612b133514d345c11710d0d39c44c21a99a2e8793e1ce34c2168f88592b1168b92127ca7027c6545cb310d0a1a1204390218cd529c4fa1640c0d51ac439210484d54f49993e03293e2053d25c1213553d12d1643b97e7985f84f87a17e27c2ae969416cc5302f2be94110243a4a4f486a8a8586a84b44b4d527c53a7a44d0345c12e2d85f83a45b29cd30e91aa81896a1687821d1f08145c1949590f212a2841821c5950c10e379472669284ec494998ca24a248b22051f045aa24d406444a4a74a3622e0b210f65c772e6a480dc3920d0d39c4944f51721e0a608b4849a8b20755315104f46f45c87a8a32848421c908b22051f09091f42c2be4b46f23e8ba7a116899aa0e94cc5450f23e869ae528076368de166041a1a1683b1b52501ac8722c0f622cbf13e2980ec17ea19354949eaf21514d44950d3a43504cd512727483a26a4f447c9a9255e423d59224750630e904791614c4d051224750878bf19e788da2a82168b8b2090a3624821d1f266399ce03585a2c93e529620810752fc1d44099e8b83348143c21a44d0f04953d2668b83ba1e79825d1f33c0968568ba1a8593e12d21c0c41d40652052d21cd542c818069231a61a63550b2068b82164f97e8794e14e10e11e4b86990b27d1719e599a209335c44cf30459ae33c8111313523e15310956c6790e929ce04399e2fd2542c12144ccf40d1b0a3a261ae29d1f21e7895a22e06643c0b21a8e66b8e703b0e65281d43a48523c1d4f127ca1
private lemma k_H2_24 : ClosedState 0 238 (0x50014020200100000000000000000000, 0xa806800a009201400000000000000000) := k 9 15 0x4faae8984b4849020868f158d5725a4fa1608f20409a90b4f4753c49f40c09e12544c6f0524082ae8f8a64984144f1624f81e94e11320415c9311f12d23cb70369621ac9f14e7982d240a7a13947d1340c2042564084089e2c49f34d170948ce07f14c45a3611f03aa3e4954b1ad090b12a61750d07490205e4483880e91c49714c810812245d07307f12e3880ce2990220cb31d415cad1540e68b81027491f4d42a60ca4a4c51b11f4346d02c94a20423e869d207345c494a2a368290a73836809291e368690bd3d17428e24a8f9e223d130478e611e2a85342c47ce70a4a4a07a1b47510305f14c550959331d442525049a8e47d3126a898b0949029284a7a14c5d08f0a63a8aa19910485414414524948625a4e920441441517024d6320458c6d44cb7009e209d21060ce458aa08242902529ae0a52141022a8434e92264280b720c3f8aa2d88b01341ad691042e9022dc855fc1f0b11d204087a3a84788116e16e588da11e2d84090abf81b4b11d2b486a09ca9e37834c3d29c1ae8f93344c147212b091b1541ce8d8da82823c7390b1bcb112d0f
private lemma k_H2_25 : ClosedState 0 238 (0x50014020210000000000000000000000, 0xa806800a009301400000000000000000) := k 8 14 0x8f05524c1060cc61046ce711e2a9262e839c932b4077184184871368b80ce3b88324c45c8739c4f94a04a26a4a44a49f15412906360445124076459262e87395a0670879e60ce85a5224834cb7029a36738e65291201255b21c449ce0c210b1251702d9060e206f1c4438923348b01fc6119a958ee73842d8310b073a3644c493a4cf26c4d4302928738d34d44902f99e1e80d6818f347c879e20de06acea524f867845846037a163cc6727c8f1d42163ccbf1ce12b1250ece71e65686987305539c710e719e08b45c2a28685c5250438ae0b55b2a28d9ce10b60c43ce933c750830e70e746ce9224116106a288a3893603a1644d4490e20aa1031e68f90f1d4f127c6d
private lemma k_H2_26 : ClosedState 0 238 (0x50014020200400000001000000000000, 0xa806800a019301400000000000000000) := k 8 16 0x29c0a73cd252262c84f46b10b5bca785155f0a2a7a434f320653827aa29e65b8de0388c61dcf30869131643ba165f80b22cd5708910ab194e08967407633a3287a14c592fc090a5a5f4d529c1cc4e4d512111694a2e17154d13065434f32068f818c25286a2e538b705fa524b429d0d23e262899e60d5085136b394e17e988224a712e8fa1640d0f0650998ce12d4ac99ade0d32769e92b53c6f096af609321c5ba9612699a3e05ed1f62411753c0360ac63066b78deb390e030a37abe9e91f4a421c4b893355210814150b11f011625644a7a4c55f1bc8f9aa0de86a2624247c1aa9591f42c0438893546f4f410e6aa3e8ba0620a44d0f35c21c8b90906b043a3e8b88f9834248104b499a2e21e9581dc59a7a4252519408b5246f0b240a8a05950c2aea09510cd4cd3106f0329535e5471214cd2502ca4487124c4b8b21652248b47d1b0bf0bf59c8782363799a2fd4709199a19a87ab61491051f434e7
private lemma k_H2_27 : ClosedState 0 238 (0x50014020200400000000000000000000, 0xa806800a019301400001000000000000) := k 9 16 0x3cc0de2794e1e60870dc538ca1bc9f04fa1640d1f09489210629c590ee6b8e7084887a8a46c650d502f194551291aa1aa4a41ae39c6f106bf83e11f2dd531241ce3299a45821684a2e35c27d290a1a2e35c12b42c879ae1a61e65f80f9ae2c843d4527d2912442434c9f1ae084b8a028848b22063cc9f124d516c07a7383cc27d0b4a4491aa42887843cb70ad29cf310f34c1dc092a364159d0f55339c7306709750c2be04387a9e90d3cc8194e2dc6f05153d2667984485b12e0de1662999a21d0b0484d54f50327c0de292584a9a7a4cd1704356f1bd2303b87a1332a24186517d1b39c42c12b4a4d32428b842c8183e0438850ed0b206ab8256208ce8b88582a83d88719c42a2e1aa81ade1252562527486aa428584f49590e8ba9e37824a8590355c12515442aae06710aaba1628e81abe2f9ae09088b4a51721a2124cc16f56c8712ea990d39c0de0de2489487a5388693e858868928928a755c0c45aca78dea8a1624a8981162146710ea58baa668b9ae09735c0ce37822e33abe6b8973548da068f894826c5b03788a45afe14e26c0ea4d92e13e0922149b16c3989606b0f40b217c390e91d4970410d62624147487a0891045519a2d85381e91226c731dc0de2521e90a1aa1e408252dc91203645c4982285f8de11711435c5f8dedc90e2246707708710b3a52904723e4a427c0f62049f0ee8b8e76e53d25c39c7309b0e70f62249f01d229abe4f80b4532044188b8450b79b935c5f8de438ce016b45c73b729eabe3d80874a46f12127a228756348108b90954c5925c3989211f45c25c23e2390e2564347710273820c45040a662983b8631bcd706f03314c9f2143cc05914d0b1e68b827add8a651412e26c428a6514810a392e21c5939c1e63b846c87164bf33471
private lemma k_H2_28 : ClosedState 0 238 (0x50014020200000000000000000000000, 0xa806800a019701400000000000000000) := k 8 14 0x6907139c1fc3a88733c1a419e1a451214b708722e2268789883303687f0d48719a738398124cf4c4b704ad61414439ae4088f884a2610e41407a1b847d5303d0662990211f22c4c4908e2224f144c10482a1e6b810921c7119447c9881d83686714c1b4428de3488946c16e8f8a991b4141040f48722c8139c22687822d2945cf30878e223e3c46d1090199022986f35d0b24c10e37875045882212438cf1c4164691312260760571643b8d210e0d232a3e0e2989ce11f24c67a16012d131bc29e2c90e67a068d835c9309316e449e24b8448448f121c25242850cb3a5210e248de1ae0e70e735c0aa7a2084589290b212948819e24383988b2243d204a7
private lemma k_H2_29 : ClosedState 0 238 (0x50014060020000000000000000000000, 0xa806800a209200000000000000000000) := k 6 11 0x2a24f41d53148c244ab40c3cc0fa2052126a1220de408fe27a3ca064f834d372dc0122afaae2f9a60ca434908a28f24f817c9103a922aa8ad25d0b08d1221224fa0609094b24c973cd17
private lemma k_H2_30 : ClosedState 0 238 (0x50014060080000000000000000000000, 0xa806800a229200000000000000000000) := k 9 14 0xd105106da7220e36d291a48503281945339c932041215f51f26a12155420e8f86b5948508d9ce36d052240e925c4dafa2a203425c4da9aca88390f4d40a24588788990f3cc4cd0725c094a9a9e92e4fa3e10f2124f8ad0689e608790d154f304b41c9f10f08141c212409ce56a3e3f843d29027a1e45d330ab026c15424a0a521092b455a6673843c9f34c930958722664287909490f48c04f43c850fe22d3341c0790fe87a4603c8ae87a66738db29c9508b03b8820b611c592144a813e9992b41c4ace71b63c822d47021282839a422ca6e9989b82ca9b92b45cf310f36c34c1cc45af211613ec59671ad074a443c1cc459ce06e2a646c7341d1f224a500f4128925285512126a0de0f40f4550ba5290522c07a23c551fc13622834d351452b211b39c69a0a0284384194727a4d88a268a2820d29041a526991b1241ac1145913607a448871cc174178831162b94a0e71e6498aa8930d301e52b722a8f20ae21e45c9308794e1ce07f15c9f15413e0547f0d53504fa6e21e13e8f93339c69a0a3e83f8f121a01e85115c399ce3cc930451074149b1b4b1
private lemma k_H2_31 : ClosedState 0 238 (0x50014060002000000000000000000000, 0xa806800a2a9200000000000000000000) := k 7 12 0x23c244951a281886829c4b8fe8581bc7f16b29d0327c1332c440d1f1fc10347c7f08d2c48701cd1f1fc9706507307312e9492a2341791ad2113347c345232440914d47d2c45541cc1fc67122958c253a0e14e027d07212998fe06d24c1a4a725d1f03385692e49a3623e799ce0931ac2aa468911fcbf
private lemma k_H2_32 : ClosedState 0 238 (0x50014060004000000000000000000000, 0xa806800a2ab200000000000000000000) := k 8 17 0x12904aa521a243d1f1fc212ab8ab91213750404386d47d531cd3d2528b90f25c1374cc730918971fd1f0588b20d26552943ca707890e1e24b84b89146c4a50f2fc4842163592208fa525391211f2fc3f81bc971368588594e4380b24489b1bc122458a721cb1075051d1f4f48901d0ea25415c2491211258a5216212e1fd334dc9f044899a164f902838212b08a61168f82569992608b4d4b146c22440842822c93136408b15941fc43d072369aa520ce024ac62585551f20e9f8fe9b9ce0bf27c1fc5fa1604b8e608725c73aa69e92945c27e1dd3104f8de2ce4c48fa7e94a1e79812258916037902121224859e28f8b127c41c0ea1951f4f49889089e90519442c734dca740c1bc44c9493e08925c4dca741cdb
private lemma k_H2_33 : ClosedState 0 238 (0x50014060000000000000000000000000, 0xa806800a2af200000000000000000000) := k 9 17 0xed0b0930ea878f208590712c419124b8948930339121e41f49742c8d05050d2568b92113d0e724c25d0b47c910e721e08f45c22e838879e63ca520371e40e625d173cc8f9261414349082568b90934c2128ba1e3c84a4b288492123e3889145c9742ca5024232a1669824232a1639c9308b1230868ca859a643848c7f085a0e6980e6879a639c9304850b34c072878f24f92a10d11712909f12a9e8616e4188f285894829e4fd291e50b20e8783c92e52821641c792944ac1fc4ba6e10716452a5232805934d231234dc7915c8d29c0ce3681fc7d53c0b25289122c09e8ea78a060fe0fe22d33082921252858674630b59a318c7906322c48a4669891891a3e81a0e098a0a858859074a48f82c84a48d107216318d11e41e23192291a1e1162520868f224523256839a60869a63c89f8d321e39a160e681a2e5381f4751e616509ea8e9a9e28182424347d04942d33078a964cc8b12b24229e09ea6a8fa8e78a068381a61a87b03c4910d43c47b1bc68a661b642d2b0f31e24351f026a8a1351d47f4a50f0d30338438f29b8ae28a86a2e4f81174e498a8e4a50f12126e47c4dc2623c88b47c9f01363ca624d54743d0301e4488faa39b64782988392224c41c13e83a663f8838229451290b439a1a27e5ac11e9e92945c4350720aa580de8b9051cd3322c47c04f19916d4f22e3c89187d1fd290248f212639a668784c49baba0ee13f1dc8b4cd1b39cb1
private lemma k_H2_34 : ClosedState 0 238 (0x50014220020000000000000000000000, 0xa806804a209200000000000000000000) := k 7 11 0x2547f09f0a293729d0303a881824495aaeaf8be5384841422c55d0f47912e4fa168b80328959029e895a52b78f222d1707511717c51420486aba27a26e185291d4358f285817d1707d048a7a298204398f2244a71131fd0b284d7
private lemma k_H2_35 : ClosedState 0 238 (0x50014220010000000000000000000000, 0xa806804a229200000000000000000000) := k 9 15 0x5f41c41d0f06b21e41c4905746129c4f81850f20e94852d07025a4a58129c6143d51434147126438bf16e839e204d9120fa9f97e1368380ea8794e0b713e999515141ea1a043c2f1b44597e0892dc2728b82352918cbf29413913d29021d071d4f129c02d13c216a2a52528528ea4f89209f1e65f82fc4f9e613e81a2e053abe2f8129494632944aca72fd070528932dc4a49f04988b4eca743c5701ad710378b215425a8a49841d4526c10d0ae7990345c05f2353908919c22c448ea8384d87d43ca708b9e612622c3d27c3b1e45bc2ad3f07d12b42c1e69e89fa168b88581244f4a50f29c1841e421c6129417c839134f410f2244394aa896e11711c2964ac96a8a4dcf322609bb1615d1712b23683829cf323687a5216e21e79aa25f8e621a055a7e1f8aa81987e2c6358de8385450d43c06a16403584b07ca71262c8891bc4f4a88be8390e21643c9f10d053a1a1d87304b4614344b4f142c06124c3b11310b4dc21c85a0e78a8e03b9e68b91313720e14e859e29e97e4889184383693e0764aa2606892a0de4da260a389624d8f42c08d03a8924394e24414e1d92a8582447d44d372fc05d1f43c92629e434950a890b1f44348b2fc4c416357d5104b0de99a1a2563994e04ac7d4dc5704f4349f43c23607b49445aa642c93049091495230f10b203389153cf121a3180ea1bcf10e62583998118d0b0318fa5594e05908b23415c858fa0ab4ac6d49421651d2b34408b1367883ea790e00d55128e3e87924c538164f1254b741c7f
private lemma k_H2_36 : ClosedState 0 238 (0x50014220000000000000000000000000, 0xa806804a239200000000000000000000) := k 8 14 0x2261e606f25c23c4490210224442a6e8594a12542c29ca10a70428894ac812942444b8438538e612129c9109112e528d11bc9541c34448820e07f4a50f216309aa0c08c286826a2ca6ea393d042d47086a5648c7513e6a92a4894e09b45c083165071e40651e439a2e1531840b2358f225d070308f2879260650634f40a61cc4baae94a2e061062c2b3cc918f294a1e05905912a3ca468394e09089692160424d6f1646101648718415c868ad86a87a01ab1e4989e2c84dc5727d5d1e41291644aa6e4fc25a46c909131644fa8e4ba165297e11729c20c4cc1a448c7f105214a743c899aa0318f22e88510722e02a8ae3547910725d3324c08145cd704b41c1d24aa1e539420594ac49421d670831ac509e61210f28b9ae43c1e442827aa28f22153312921a0f2215332568784a50f10f4cc0bf4a4a38b243d2b41c252988928112dca7a0c622d4f2b23c8850e68b90d3cca7294b7
private lemma k_H2_37 : ClosedState 0 238 (0x50014020000000000000000000000000, 0xa806824a209200000000000000000000) := k 9 15 0x6f10f252075154215654cc930878de85849847d3d24a3a844c2d10722622844c8d10e3a89203cd1f4944513d08193e24c4f22c550929b608389615cab1143a90a4484381546f42c1548992125244828a28a2090a129216378c25588f966044a668396e6a92a04f8aa8f82c88581087524c438aa11327c4390a56821a929e62520f347c7f1bcb728420e5388d83589a9129981cd0729cab036d1321e6b8878d7027ab28ca45a0e24a091a0e44d3d1bc0bf41c89a7a458fe12621c8947c09717e9e92d1bd0b0a3a3e09351c91a0e27a4b50b21e5395a0a39231fd0709086d16535191043d4d6147d0ba008a0e20e44c7f13543c7d06d91621cad55448d45044c1642f09a06333d8122c33c554a2b023fa0e928aa026a90a0e8f99e1790841e85e4510542068f833c5d4849c82aa6a37840c0f4594849c8faa784d50723e0cab3e9091b33d330484cf0670d40c8b22e22fabc8c25392a15d4340ce0fe1aa8e07f51d5541c28e8f805b27c190a2338fe11611640c210322682fd1f3724aa7a15d43406aa395541c0d40ce3792a9e847d3510b4b449442d2d5c441c24683a4abcb220882461d822c3d0453d224752c441c3d88704688747cd704f88741c6b9560a747cb328491
private lemma k_H2_38 : ClosedState 0 238 (0x250094080000000000000000000000000, 0xa806802a000000000000000000000000) := k 8 14 0x9d28c0af2753345c28c14128c15eba926a3a369a8519170ab50ca786696729e57829ea391e1224a96a26a5ca420b791e0a9176998b52e54f0b90bb0b935d270834bd0f23698813a2a4bb05c93a13a579062c229e5d8ad8a7b1a05ed49ae2c29c9661495ac20eb08599071c427cb08f61755919b0398b92a55502cc58b7a4ea96a28634b302eb0e504d749d330549662ec19422a8a54d2d05c89d20c11a408a19065da5e8b814e9a97207513e53835c2ed4125a4e8deb782ec8b08f45d534853d
private lemma k_H2_39 : ClosedState 0 238 (0x200050094080000000000000000000000000, 0x2a806802a000000000000000000000000) := k 9 14 0xa385882c4bd8c656a862521163e81023386f1f447a8e0a61330ec51c6b1f44796216a023a8e6689d224af04688a0dcbd8578b511c18c8f2b50709bac62c666824e4783b3345aa8e1270ec2b95a5f8234116119625188695e0e6135242669461d241ca3892ae2588af2442742120dc6f098ab64dc5b0e925ccd049485152ad835a6e5784e9625684253b26a12916c26266886907214af03789128cb10992e55b04b4e92c45ca868793621a0c602147568c635054721e28604ea8296935434988588568930b1116bfa8e92ab62920ad1b426c8b4941263a87104d89322c8d4c424c4bd730498da22e54a868697e0be0970e924d731dc0531dc971051092662f9520c611621c5f2748906305a85354c930f612e0a9a66828e924c54c4990e3b89281b88d093a8e4baa63595a1260f61351cc8b2a4152459625fa3e5d84d4484cd1625f847d3f0b524d71031a9609aaa23392a11e2d44c88488f8da1325a89116c47c9733423c5f94612a2c49d2b41cc116b1a6a24c18c2f82f9522c424c16314c931dc54c6b2b40c22d4770d65c84d49892522c4a5092fd1f2ecab
private lemma k_H2_40 : ClosedState 0 238 (0x50094080000000000000000000000000, 0x2002a806802a000000000000000000000000) := k 9 14 0x12112704ea4e4b4e943c49d1715b17b4f4292252989d28780ca548ba2b51735c15925ec595615a25e9eaa61262b227a4958d224184b909d15615654c890610de5c8ee04586627a2793a2c41143795a41a0a20a1751549a92d2e47355343c1cc2e44f5531dc2a4569ae8ba3e0b911693813a41ad60e923e6ba662d50f0b504e9ae9e825d5347c86893849c4d9060ba6ba7a4948fad612f24eb19251a54f4116a990d47d5945c3348b82984e8298ee1ac8904095a2748347d094ec2e69e8a9a3e092ae64b5274341362446b0a9174296b7965035c8119c9396f2ae9e858a1a47d6b02e8b149456c58a1a47d5945c1462b42b45cb1a9280e49e921274274a99768f81e4b9afa1cc15aa99760bda7a828518234711028295a13d414a90204a34948f96a93a1204a56525a4ea921162861ae3988b27406f0eed7ab60deb382e9ae5d826418c1d0832b49d02a91a274b92bd3d0bb1168f812c2bcb394b1ec734dd174ccb3
private lemma k_H2_41 : ClosedState 0 238 (0x52094000800000000000000000000000, 0xa80680aa000000000000000000000000) := k 8 13 0x3345482c8b10538b31640b2aba7a495292bc52c9482b6578b21212bc96aae25aa5a7a0734b44849cac68f97614a0578a5564b14b42c42243f80c84688a2e8a32ed230a74ac15d494af0651230412964fd95254a904d493254cd0448ae91a9297294822429ca50af2c466a46a88294252a78de14929454a5a5da3e8685c822e548af6052b03ea560ad4fd3124c136a38a39512bc1294ad6d2d4b10470308735e423b02162094b3e35b0236859d474342be92a625d8968cd0b489ba424b47309113212224c5912926a4aac65a84d4c08ee2d52547d1b
private lemma k_H2_42 : ClosedState 0 238 (0x50094000800000000000000000000000, 0xaa0680aa000000000000000000000000) := k 9 18 0x49cb1093822d272a51f054a3e86827e459521572c4af41cab029a39a3e27a56d2549c13eb093109390613528eb591605d544a747d0d08fafa16b2a48d15b2944149312d21a1770a95147314915e5ca7a054c89059295492c25cab608d5145aa522e89482f69e91f6d455127296358e21160388aa4997256a2e5d857886962252157296ada4a0871725284b42b046a8a4a47b5ec67d4b4f41724a54b2728f83a88f90e29455c55c244194a5545450064a51252c5474bc5d009e2c87729466aa24a47b01514acb12349b14f04551c8f94a33a1a029cad4a52503b8448ce1eca519a86a125d894852a4a15222c14a24d472ec11a548b94a50d02a45cac6a3823449ac694a0e51a460cd2542bc5c8a9224147254b508312d2520fa265810338920ed63099515472a4b108d0d204b10e45812c711cd1f08487f1628f95208b2a25895e55814c651361562bc8d03892624426c2e87123428e4d8ea5880925889123420cab0558a24995a12615a26c912d40448aa2e8b524c029a3ea38a4a62248438a391a4880de32a3e45c932b420c3a4959260871265a9095440d69281848711a98ab6093524a384996a28e49d0947ca5029838a6a4584694a2a64ac932ac77042489294468235310e94ad5b046a8608d1a5314a41351622356b22c84a3e548668ad05589b23419c1549312226cb109312256ad612224c0e2a2965015d7912d4c57f2e2ad80e22f8c217915c24b0249d4716547cb10b39365ca4a0ab92624a4895a12921ca950424a9580931c4b115a92ab68b8da0748ad2c4579220ba1c425251d49036a869582446547c47d312b42b45c95e49821c5aa6207b24443474a824255102d4e921a4988351c4251f294592ec2d456851d0724a4484953507112222428e4347492228e28e868e9224771525288491a24cbb28d1b
private lemma k_H2_43 : ClosedState 0 238 (0x50094040000800000000000000000000, 0xa80680aa800000000000000000000000) := k 7 11 0x13321a20e27641486a7e8f89882bc7341c13916454a6e84824c9505d1291d4b116e86946052a8a9590d0a197b034a1245d634ec0c284a668f84ad45212061131164a54352308d1124250f2ec1622bd370468912ec5a9560e609e92a4d80b23a8ae51a6e0225512b53d0578ad5749892151c8f48c09b4dd3d20a8b8246122999622ed4543d03
private lemma k_H2_44 : ClosedState 0 238 (0x50094040000000000000000000000000, 0xa80680aa800800000000000000000000) := k 9 16 0x20e056d0f2c50746c05aa5649856883023256a384ac4ac7d2d5292c51b26c0fe94858a462528f826a1330fd5f03f5f48b47c2563b9291350a692abe89fa6e8f92609888aa289496a58a360b14c41941ac9311b1cd1f43cf3046a362364d81064aa1a4f4f306b0675174ac0954349b11e798a34a49304cca341c1167991e11e12f09e8392b40c519060ba13e28c8d843481a9e79806f20c451b445c5191b1e63a8b55b42305ad5128e8d9034ac9b2c4af09996e2d47980ce41898a7e8d80d69fa364253304592a1352528d9092b40ce1223e815117d774d49495a23d1b2d51f24c58c23eb190626a56882838a6a0931c41f420e82898a36569162656b03ea365aa5613d4848da0609096a8d90d3ccb12ac2441167490d29410d45c5327c0b222ca508b8a64f8d601241d84616cb125c2043f88b2944f80ec0ec2492e244b107f10e03d11ac58e626a4251b135434a510d27c77040890a362928694a06f14c4148b2c45f47c11652891022c4892f17d1b21e3b82148104908d8922ac630531b49705aa6a48840916094a3632810aa994a2448105cd352528d838a12558ee055a668482d424ea493120424a6a4a44a50946c2669a9314145f47cad02c94a2c4102266588de185311333a44253d054553294434b108b0ad08694a2adaf0ad08694a11655b5e27a129d89d832ac629a58ca987e17c252568205492950946c07f1958b02ddc35f50519704ba5e1950921ea980ee25c914d44d4a6a424c51b4cd1f0911332ac03ba3643c8192650d3314c14a2ad6b048ad6122d88a211a2946722d2b20c24245c84a7a10f10281a6212286825e8d85aa1e98846c8b8462361311d4811165289a89a9022464992286822d172129eab60de2d42044f8a5162868a086116a7488b9094f5430a791621a4a4514a5a7a8b81fc5d0428ee308912d52b26cbb
private lemma k_H2_45 : ClosedState 0 238 (0x50094000000000000000000000000000, 0xa80680ea800000000000000000000000) := k 9 15 0x10d3cc3a4798748c60879d2484530de2a83d4cc930434492342149329c0a5a4245d3324c4848685391740cf310d10d29cb315654843c53a062cca307307607319c578d60650731ad17121032a2e9ea0a9588f827c7315e8b9e6087a5a26a90a6613b29e4183092616624d3713b0d69992720e04b8c252a429ea064e82282e53d2cc9085bc9094e2964852547c1732042955108b52d1f43425eac8274a714f106459020d6116ad85450d23e4e94a8784e51f1051270ce1945d4f44344e51f0b928a5753d56425e9e83d82a5594851f2045bc8689ca3e0b249c2bd830a1a8a584670b917456a7a52a2e04d56947c92a4e2b6049c773a48b14e8fa1a06b19c9690d08290254c49cb3126ad8a194b0b349d3d097a8a0d651492a9694a2e14e0e922c21ca75441533a4a791629d1f03a42b24d5b43d2b00c62046b2b52501223595a2925090204f442a5e3595a284ab0812751f08b051a5a5c88f853a724b49d038a6242481051a624ac8d0958a994d4b4949d249a1e06b0e620c274a74bc1dd210b90528d608b69c4f65ca18154731522e42e4a517409d204468d656a7a13d1ad2b45d3310515b4c42e428614d4c4a1a66499d29684ece904ea9a4155b266958a795304ea0a1ac09456c6b0ba528379029380fe5c8811753345c17c4f4a50bca8e4cc0670691ec6f0932bd6f4f49593a26a0c412e2253d256528930a794a24c530a510e539172e52140cbb0b99214f48f813a53a3e1460b60aa295493a413a74a3e8797609995e83847c9d41409693a25aa99293a48292f43c2043a4a914a8697623e23e829669581fca901fc9d52d2b3ccb7
private lemma k_H2_46 : ClosedState 0 238 (0x50014280100000000000000000000000, 0xa80e802a000000000000000000000000) := k 9 18 0x1214f409907d6b09293224d1b2968381714951b1031ac2d93289849815517262908484266b5806f17430856b389d92153d5745c9794e030ad69293285840c4954f12545c9907726d130978a9a520b29d21266aa52868579034842d626d3325e92a0e24a2664ec9794e85881a26b184bc3b8a19174f5210770a740c57826abe97354ca5a4a04c94f22c4b092aca2bc9b45d07014d2644e83b62c9711e9d82649740d1351c830a1a4a05b1b445c770266b996951c7712145c9b0379362aa28edb9624b8ab4ec1662268b821c8f08544d4f27455a16024d4f22e45a4208114f22d214c489a065d84c4102458895ac9984dd0b0b126e9da5208d4dd1702e90a21c21c449029794e2524b40f60821ec438ba428ee12912c13f11c850ca309020b8a8a4d53310d45c6d26c41c50d2d22e0694e905c8504740c42c0b714e1c8216948520625812961482b4a4285e2265d8ee0055146d27441c8d91309b8ee2045cc2ca5e20689a6210e08759c5bd2f4dc151554853a52d2650f
private lemma k_H2_47 : ClosedState 0 238 (0x50014680000000000000000000000000, 0xa80e802a100000000000000000000000) := k 8 13 0x8b81dd0344c85842d3d03791740c0c245c4f4ed132ec43c8395e04e44b1f50f2dc12f29c28c4f97e8785b822d43216538164832bc55a0e25e0c224246d352724e8ab04893e0291dc9d1469d827c55a7242a2610608b29c4984e8c223640a1e1410663ba269896a09d1268791303494e2660d68da0e12145d032bc1dc43c932fc0a629e9081fc2344d032cc95081a5e09f25e4c51322e4182628791310704b43c1fd172262c88b2d424483842c839228794e27cbf02592d40c45c26e2d88ba069da2646cb310312d20e8b90f2bc99
private lemma k_H2_48 : ClosedState 0 238 (0x50014280000040000000000000000000, 0xa80e842a100000000000000000000000) := k 8 14 0x898ee4f8a308b91307440c40d1327c5190621e0ee0ee22d0f10f36d3b26c12e298558f60f601c8a606e8993e388ee4a81dd0f10f2528581d51b2724a423c23d034850709f09943d310238a607327c558ee13e34834a1fa8e11e4f8ab40d132d42ce12a9d94e04b09f0964a8a71dc0ea24c950da4da6e08313c43c20d0d2142655310f46d07026c7743cdb206578378a790f1ec26a9d90314c2f88b8db13d40c1ec22eb0a760ee42a264188988d81b681a8289a8e0434988de8d9b613d4850312144d4f23c0691dd3b0651132144cce943c9b2ec13d59c17613e86aae5254f26e3b825a485174f50304344b55753cbb09b8ee859b608b8b622e3ba768996604348991e8d9b609e0a62263b92a29c07d1123b8a76948507709c8ee41d33226258bb43cb7
private lemma k_H2_49 : ClosedState 0 238 (0x50014280010000000000000000000000, 0xa80e842a100040000000000000000000) := k 9 14 0x10622e1222657710e5fa162b614e26d3726287809eabaaaa6e51d1310d09b4dc89a1e04345913e5388ba26aca169d84880e62453721a5f88943c22c19c4c8538ba1bd6b10f14e4dcdb42c26e4c50f0830bbad61bcbf42c28e8989b91343c85a762d89a2ce17613e2642d53c25245d3308ba7a9f94e2aa9b81d5250168b986aa7a6626e8d9b60912fc08b14e3992a27d2922e8780e922d33082a664dd0b29d070236a79174342553713f2ad1310d1174dc1364aa268785391309b94f4949082346f072ce845d730c55942d3b091027d0d27a8b8435554dd0b04f8ea1671fca2a6e13298a1e968ee1454bc0831743d90b276a79174844848da62051cf10ba9090f29d0704492e2ec4bc245072ad1340c29c8688b84d8951dc4eca74dc252248ab04888bb02358228992240491dc4a8ea4d82542ca8b93622906a98245470912541d4258258ee2549b46d0701329b8ee879b61174f41ec132978488a75e4c58d611d0740caf
private lemma k_H2_50 : ClosedState 0 238 (0x50014280000000000000000000000000, 0xa80e842a110040000000000000000000) := k 9 15 0x36c41c87a9224c26e29c3b117014c6f0ed3307554d0709092f41d0311b36caf0771265f807308d1340cb308f042a264d8ab13110926646d070a740c46cdb2bc27cab9031b608b8b61dd3b44cb30a48ee22e46c932fc8d0479122264d8ab045c3713629c77055a26819660ee24cbf2442668b884884a1e8d88b93510f2264a826812845d07524a0a124c4852dc2923b8932fc99096827c36c6b4a48d92a25205911b1dc6b2644f8a32fc14302a25a7653a1e22e21e45d4905f8a743c8da5a17e94a1629216525e39a720a892a28d530478f619cab484242c28a38ce22e10b254a197958c173614594e4834a426aa9825449aa60f699a5287825499a421322bc28c578ce15e48a8e07d4d42552943d1b41c1494a50b05fa5e13e36c42ca70952fd2943c0438c21260e6b792a28cbf43d1b4c42ec28c1b64f8d217e29c559220b3106b58419b64ca160b210b2143a94e2ac156498d21064c814e358b222c9141d25028c7d1069293903788351c114b38ce45c13ea391716c0a64f8bb1a42364784793e2ac4a8ee9d84784793211e4f8989652ad0344cb5
private lemma k_H2_51 : ClosedState 0 238 (0x50014880080040000000000000000000, 0xa80e822a000000000000000000000000) := k 7 12 0x8c10a93a920d20a609ba5a49d6b26452486a12a981ccbc932ada1e07912a598514e914603e936262b99374b456d2725e6da1e41d3314127205c4251141aac20a92243b86d8bb5350d0a088a145394cc8b80e6558bb4cc4cc8bae649893893893019a66558e610f1dcbb47d13
private lemma k_H2_52 : ClosedState 0 238 (0x50014880000040000000000000000000, 0xa80e822a080000000000000000000000) := k 9 18 0x8b88b8733a413450c7b10eac85ac971bc11f1c447c8b8f62350514f029e8f8ca4b89643a0606f12c13e235050414710f64f8a713c1b48740c8302389a00346522c3ba3ea780ca1dd4f0fa8f9174142763b81943322e54a264984bd0903b9d29d84a5490650a49261d52d08549c1d52f43415924c3aa5a49d3116547d3308507720aa484589da9e4bc415272429e836c8792952421e27a76988515730a28c20998c29793b55c93a5a0ee94a1a13103984a024e908753c8b10510e84a3e858514db1710db141216438de0f136c4391690820cdb099a4e8787893348531012c3b8ca0775649e8de43898a0a8fa0609e88536d27093a8e4bc6110f0db50c47c67051ac20de24c8693d59421eb08331b624e338498972b424c369469a809e409066a8a614b2b6a0881824cdb1dd7318533014699aca42820c4f13921e4cc771528fa128989e83da2627a0415bd4f4908da8986600a61fa26388de0de1d46d04a50b47c4a4551224081bc771452047b1160810de6a90d26c4f45cbb03f81205b05c7508f8e60e6408f22545d83c89daae49c14e78899a9e49d3101f92a20a4cc7945c1721722443309e8285f48b13503789f14440afa354230488f61f92a0aca624e57d0293547947d0308484189a09a27a998e614b0fc3d84f04a5da3e26a4cc13d1ed4109ea824ca4e27a1054f52723e0de90a2e818484a097d4cc19c212199768f93724d1304dd090988f213c670199065d8279161271e4194db4b44d037ade22604a22c3faea0fe15ab28ca22ea2a663b82ce53c7b01955b414278460298ae8289a9389681e43109a939214f414b4153112d35413cb947d0342cb313302893b254748bb2cc4cc24eb584a49687e12f5cc9b8a61224ca6626649d0936d0f12726643c0dea7837a4e29e99813d2d04148349c908f620a5da2e9e84144f09a84a098afa598931e4278f68fa0610645c28c7b41caf
private lemma k_H2_53 : ClosedState 0 238 (0x50014880001000000000000000000000, 0xa80e822a000040000000000000000000) := k 9 20 0x204468d629e4384f827c5311e4083546511e37a162960de99839a2e0651842769090f29c10a8f832a42458908a28ca8ba06498748850851213a5330188e6047d331949724e33a265580ba49a3e43423c2422e9269d81cc1124587f57c1f08f16c049194214890ee4588b93615750c8f1bc22c8d05108b1bc47c978e623e16c6321c1aa2789292111f214e92ad0b121023cd517415f53c998de29e1aa329169080de968ba11635a2e9e82245c9211741741bd2122c0773546f21d1f40c24c51810e8f91a24c5188191f0209261fd1761c14121a4491a1b411a24d3d0812246513d0d57519c045d4122493925594850ab1268fa128983791706501b8531942146f0328be4991222e4d8438ee4584e5134250f2ec05b174569022340b69e8026458bb1949305d88b4f49ca3e2122b2378934b53304941954b22c22caf97610e0ba3c8910fa9689a0654cc7742c4840d6188c389a1415d459c24c3bb0e99848a5a8b84a8409aa2e5214f40ca3382553d4d44b51701dc6524c1bc9511a6a80ba49887204469728fa060ca1331cc0372049311a5da3e0674cc28d270af94b3551f40c0489021dd3d30e33a768996606f4cc05d3541bc954ccb31330ad0214534cd3736d0f04d12743c2661cc6f099afe90a7a09ead64980ba2156b0ac8b13d2ed1f40c0951123790f22d072bc4dc838434890459261168f9660af4dc032a9a869122b4bb43c83a6627e0ca2b53309b8ca8b82ac5da6645d7304a9310dc26428c25028eb090d49d09225652140ab2644cc931cc1dc424892ed1f44cb70450938de10d1342da8a2ca928ca1321bc2341f52703e83f2cd4b494076458ab2551f0ab08d1225da2609b89a16d0b36cbf
private lemma k_H2_54 : ClosedState 0 238 (0x50014880000000000000000000000000, 0xa80e822a001040000000000000000000) := k 8 17 0x11740cb32bc16e2fca3022d2111703a92290a7a47d032bc950371660ce08a11ab08b792723d4725e081424494212a99021dcab47c1a44084689b08d0db1a41048149453099a4a11a8f92d4240ab50c9da4a0874952908d12217e47a4e04689b4952911ea7894a3e37a1610542c4ec13d334f403686647a7689894a3e8b8b0844d531cc94a1e036a2623451ac211701a5214f489ade3791e8197624a0bb2cc2ed0f15c10f2ec81a6604b5534dc1274dc989d299a1e6d8e65795a07147c5389911f0ce11f1dd330e924e1024b88d04588f20446a4a8584285512522e478328811120a61643190a071164318aa49810f24c46a662988990f1bc972b42262a88b913204b32ec1260e94cd0f2ec08b4c51f08304c86d1ac2250547c83a7a0930f64484b88f90724c85485032bcb9
private lemma k_H2_55 : ClosedState 0 238 (0x20050016080000000000000000000000000, 0xa80e8a2a000000000000000000000000) := k 9 14 0x41c2b44c8598ea9b82d4215853500f9092725a826aa79472b412ea39a25d8b34cc2fa266aa96a15a2a416a568a951cbb494075265311314cc27e879250339091dc29a6609ba6256825456a6a87a365a84b925015aa9a6ab7a365f813346d771dc2ee4ba9e08f03d472ed73020c3ea4a5a8bb13304cc6f50505042486a4e4cc9908911e54812c282869391dd3324e4e96e0849055042b5394cc1121222ce448834154108315a9ca4e08d88a44823632a8e49cad494bb0584ad1560d620c9713e265250939331cd392d56521429e0ee998de18311b266278ea0591cc952642624cd0f0054ad46c0ce13d3143c930bfa365589883ea3607d4253301d57f12151d1b12f13146d0f1ac4192e5a84789d13e59c274086348ee20c9716f05bcab5dc7713d019ae657d6f2664ba5e0d616f4c424c4faee3ba1e1315bc57d1b049a3687a8e5d84bcad922236b684889793f09793f1ac2ac775dc9705305da1a1ea8e09711e8da6e2d9620b608d8bb5dc774bc9b9669d824c6f03aa7a0e21d423c454d499051c8f4d41316549517912153c07d584534cd352741324cd352a4b10ad00aa2448312f23c9d173051d3520abc91254a8230827a5689e906a089a82244711e4e8b102f90e54a9e43c6f0a9a7a46c1652153912f21e9893a2ac589a25d81f4ad94f49c2b43ea364cc25c4bc7b0a39064c81246658d1d41dc4193a56a620830ee2b44c93a2ad3904c49d2b5212d503
private lemma k_H2_56 : ClosedState 0 238 (0x250016080000000000000000000000000, 0x200a80e8a2a000000000000000000000000) := k 7 10 0x1169da8614329d2702e9621bc12ea180ea789624591e11e3c4a753d210458b5484176a7822d4f4848f0ad04ea4e0b516256a860aa96a78a9e9094e98843d3504794e9080a357d3d26a93822c53a6a90827d2743cb102b56549c24e878a3a369a853c302a19555bc2755b2b409354d5b20d212d507
private lemma k_H2_57 : ClosedState 0 238 (0x2050016080000000000000000000000000, 0x202a80e8a2a000000000000000000000000) := k 7 13 0x49425d1b098a6e8796a2cc2ce5988da9e43cbb0a706a10d25c23c9d0a7334b108393e29cb5056a365980dea79665daae0a72d45d820e4f825c4aa524948497e1074a49294e5a84783a8928b52b44f97e5da923484c44dcb51e25f84c4bf2ec2742a4b109b9525f827d3126e5a83392721e5d89a0a0a1a4952f10d04396a87a6e3b80732c45faaa9b8b69689b812e29c774dc0594a4a494629d072d421aa7815c2748353c8f2ec85
private lemma k_H2_58 : ClosedState 0 238 (0x8050016080000000000000000000000000, 0x222a80e8a2a000000000000000000000000) := k 8 15 0x86857a62133274434af1629682dc58821434515314a405d15a4982c64a80d294927254f12d454ab604bd6f0934a4735cd1b4c40bb25cb1434bf0398a913b344af054c9d9a215929a3da66578b14b42c6255334a41670bcad93b02ea7654c7d04e8d25696a15e2cab19314cc25c4ccb704c95a03c8e6b5939344af1670971f410c4e4730c66896a96851457468aa20b125c5bade3982a23995e24d630255ad53482a668d816caf046ccd2b6544990970971f411b5bcadae65696a3982d4af051caf58d1b18d2f1dc12210e10e4a8948ad13e498e601cd6f4c51b0948e6a992e5a84c9525fa6e13a51c8282d4934d49d8498a4aa616352424c58d4956c2b62e96754d470b515a9d817956dad2d5374a4153524690424a32d420cb7215270b104f8e616aa982b48528d494bd07
private lemma k_H2_59 : ClosedState 0 238 (0x50016080000000000000000000000000, 0x2a2a80e8a2a000000000000000000000000) := k 9 20 0xa3a4a0832d45892104bcb54240b220c4bc20d5d2964096a2c525242b194605853903eaca4f8a72d408358c5696a275491a414320c4a81cca358c5696a2b652c20c20d53296b296e42a4e13b41c50c4143189301b89e01b8b6278ca16216f1e24e8b116c2d44e95e3b9660a92cc2a4732fd370b516283ac601d9631dc25cbf4dc09d24cb5162838478bf1460fa12e25a4c97e5a8254632bc750bf19d4714f0ab95e14116e4a5734bc9396604bc755bc691525f802aae257a9e5980650eab29325a97e9285b809a5a8d63983182546b1cc4e95e26a0329322d5356b48282923b86f0aa2d8a795e15e51ade0a20731641642ab2e1ac3d54420aa0a66598244731525f8a093114916b4c4c093b4d45050505985989316c4b8a34d4345055441661081262d8af2641d4b54d45044fd61495651210829311dd414cd7f05b91e14f25c5497ea3a6e03596a49812166c9350c6704a57952424c54a4a39808110aa188e5a8b128d070b30af0b317ea0853cb34cc6f02c4754b49a9327495a0ee10d0614c49d15249825855cc38de4982b458a4aa3a8605d03f8de5784c5a30468aa275b302bc550c237aee3b806d412a612612256b0e0deab90ea782bd4f49cb3054a862ae1574a450d53594022d5f10d6309353d4351c50c0d2a1aca93a4a03badeb985455753c93a62434bf2ed1b
private lemma k_H2_60 : ClosedState 0 238 (0x20850014080000000000000000000000000, 0xa80eaa2a000000000000000000000000) := k 8 15 0x4cd3509a91b43cb701f4470ee2aa3f89aa1e998928ae8ee8d96a0b1a4a46cb510f2dca30a301cc7d15a9a846c4f9469289a83e8ab0ce3ba6645cb5046c9a939494a32fc10f46d352e57304cc371cc2364cd251174e4b51721272d414613a999172dc156999172d539023ca31332acb54956521428c46d3527211b1cc15a8d89a91b43c931251332362d842525214a32d40e613a8d9254d49e97211b1cc0ba0a93658a762a21469e828c6f4840952748f03393a04ea7299a6a5580238fa4ea669a80da99a6a11946588aa94d0d52aa4cc2f255493146a3a8249c09d0793553312f51c9f09da8e5540812747d14723c5686216143caa846518a386a83e93a9991b24c55a6a16123c2c256c951a214701c43b5626a45c4bcd16649d2c69c96a04eafa9980610fa279264e8499529a93d2e503
private lemma k_H2_61 : ClosedState 0 238 (0xa50014080000000000000000000000000, 0x200a80eaa2a000000000000000000000000) := k 9 16 0x50c0af1ed335642b4a30cd1775a4ac81c35ad772b2bf84592f51d510f12ee0552bc56aaa998a193306b60415e4a9262a604fb22589770b95656b22d0f47c4ec14d316588b91f56107b16b22d1f49c24c5a8302515792825182d54b24d4746c2ac2744982449522c06f70d6b0ad1ec459061272363788e0de5595e106045aaa20823c8b155105a11d4030afaa095d2141aa29c8311e0168aaaa95d1343092211e073554690a3946308eabc804f244115341aaad834a8ea093a5a8bc8ac94d4bc535270ad0a791628d474d4b10a89062b25753315949c11620d474d4b948424e55883010c45a9e5b5432660a73c411e29cf122c55a3e2c693841a2e58858d47153175020d6b22d632a2788588a9156b4a3e04aaaa41a2e15a9395e1262ac0aa4f809e3293e29c8314b24c9d1692bcb94f449c90861d272421885351f11e28c0aac296d1c467c0c4458ab1548bac24e822c55917584a91220c3aa64789082f82445f0b64f8774d41a2c79211bc0f64a89a8908861fc8312628dab0879a2cc93a23e2861e2ad8b8a660f11d44eb566652122c29c0111052124d632d449c8b843d550a359d5308b90629c08b1a47512203d8d23a81ec428b248906254b53c427a2ce23a4e2668f95604cc6f49cab07b47c9d2bd39
private lemma k_H2_62 : ClosedState 0 238 (0x850014080000000000000000000000000, 0x202a80eaa2a000000000000000000000000) := k 8 14 0x1f42046695a1091bc15a21287aa65a82396e428488274688b543c4892a13751c2c41455343c8900ec5911c3595a578224ad0ad2bc5b82b4d105495a2524250f2d41b35bc732fc4a4b754c13a8789122c930a326a0cd2bd470af03e96e0af264cd09d2e42bcb143c4b0828548d51acaf17e488114850b91091291dccd524252668b14ec01511473016c28869524878de7495e569362660b10be2fd8f1bc484578b524c090926a996a3341266884e8cd1dc504636340631bce90498ce8fafe569560671bc121554b88e6037906428771fd33018c6f2b51b11b08f10d5649e94347c13308ba66a190a47d2104f827d634cc834a4b50b513d2868f97e04e8964f97245813a5c8b14cc2422e45895a8d936037a4a5a8524302a4837aca929212d48528d0b
private lemma k_H2_63 : ClosedState 0 238 (0x20250014080100000000000000000000000, 0x8a80eaa2a000000000000000000000000) := k 7 13 0x2ea0c1943336a393b14c6897631a2ba3085d561274b513305316aba9520558ce9989383e92e23c0530e428a66264931664e8bc824cb193e20c7d00e49f19924c598ca041af2ba8c24e81c9025a8bc80464ba865545303903d8ca4e96a5da6a14b1aaa782aa5f54724e5d8a914c26210642af20614d49d2d42baa39332768ba420118ca0484ad25c47b5ea988bac2418b306a99b49c046b0e33a0a68825c4e8ce8b97601b9262cd172a53d
private lemma k_H2_64 : ClosedState 0 238 (0x20250014080040000000000000000000000, 0x8a80eaa2a100000000000000000000000) := k 8 15 0x5e42ecd51735bc07710ebc85dc77565630554972ad3f47c2f28f84bafe15f23c15a25575132498b0946a3a3602eaee3b84e84a8ee20c974cc03109d5d48f2ec0ec830bb0b0a9e504b311f2c255ac60bb54ca6a1e9382750f1350ad5f487a4e11b2c6a684d4a99269f94b47c4fc9d887aee08143c9f90e2e643d275bc13f154ab01ed59282ba94d27533027ac20d111c176cc95a2649d05da4e4fc8f51d31004d595851655b51f25e6a88f94715403ab0eb091e126024d1f266ad93b16c20c478f6c384cd65664d51e41a24b89796526ac38b0812c5d8ee21dab2c64f8b282cd8711c2fa52d8b0ac512742aa4ca7e9c828e9aaf20af841a8e8fa6a4ec17645c8f9062cd971dc13a24c8f05d9aa46cb309d13e17647ca3aa641a9e0432045049d2b521
private lemma k_H2_65 : ClosedState 0 238 (0x20250014080000000000000000000000000, 0x8a80eaa2a140000000000000000000000) := k 9 15 0x1320218dea38ee2a68b92608a27e31a938de5580e2339331bca301454f03f25412c4392e2c24f93a00fc6749c5cc8286889947c9f8ee4e858d35334ab09e868a628281812255d1f427429a669a94658849cab11f22e3984a8f208ba423087d24420a9794f00714120a9794f5dc4cc5b52f29e242266272bea3e1aa97ace33812abea7214b2829e8b09594e5330be8de9092f45c19c0488ca388989322386a8a08b60afad63d84633ac616b1ec07b145871335f5052829ca4e4e836a309aa2620de9a80ce1fd4f23e378b7a2e3288d2b412146d79244a909e81ac310b69ca4e5196608127458808e4e9aa4480eebe93a56819ab990604eaf29a9120bca36448b3044ac610621c46a8e24c9d051843244cd5046102a89127458855850ca3afa5bc9d2b414c1062393a4480f6c6a4e5989993b16301993a205330b0a8e938afa429a85f49d1aa9c89d857c9d3553d53c2be1634142c2c7a72b282a4d50d563d3d49c1aa1d8478ad08f2a4330484152be47857c8f72c4b090a360471dc9d01991e548a324d475046f1271462cc5845853d018a0a5591b2b45d449c999aa03da6647d651332a63a8599aa9c8288614c49d1052c4d106f1432c29392f04f9aa2ca0311aa19afa4149d4e42b42b449ca908f1aac38ce153133272c3a0a4ea7a08f19c0d50cd412752145cbb
private lemma k_H2_66 : ClosedState 0 238 (0x1000800250014080000000000000000000000000, 0x208a80eaa2a000000000000000000000000) := k 8 12 0x3b82ecd15649a80ee9a8932d44bcaf62c1dc2d49502c56b1dc2d48357ca5868849d852bc344598af2541a451cac8a2484b50a69629aafa4e801ec67614291e44a93a02f23c52c13c7b0d65980d6c296d564909262acb5041ad616b05956cb305913a418f605f254419565780c2968ea0773449112104691e20c8727407b234b32a4bb35406b2bc950114831ec254ac8615594d4b304f2ec9d12f0a39632e6c39331dc6341764393aa796a04b16d2d49a81bcb502d585565356a4592c4f1
private lemma k_H2_67 : ClosedState 0 238 (0x4000800250014080000000000000000000000000, 0x10000208a80eaa2a000000000000000000000000) := k 8 15 0x1632bc1a2488b92ec15e274d105acaf1ec1522e976a796d5c44b429e37abe90820c5595e2cc4cc4e83b8ab08d2e44e9a220a8b976d380710c49d1520d12b44797682822c4cac69a805d8eeb58d122c7104313a29cad04a86558c52d31264ab03595e0530ab345052be5d9aac58498ab04591e2acb102990622c5595e13a13a2a4ad2e40975ac9991615929e489573441212664195e8b976a9811e6689d1d44a813e0384f92725c4e8a395359427c29d6b4d4750a5a8e4a91613e2c69a95616b22c5584592a1164184188b29caf1c309f42c1ec2c64185385327d6b4d4b315704785988f2a4588cd53c6f09708753c999165d82746502753515464421d651948b026535194a72e4f1
private lemma k_H2_68 : ClosedState 0 238 (0x1800250014080000000000000000000000000, 0x50000208a80eaa2a000000000000000000000000) := k 9 14 0x16a10623d2d25ea384b8ac9470bb554b54d451c97856d4d2aa16951c185552d45acad94e9ab0a0bb12d2d5470a396a9a841824ebe94e45cb308b91e2d251c26a48ab2bc96ac28ca048a6a49c8b9160f151c15245a9a578b1045a8e13322d4d14d0f151caf0555352b2a394b2e414d4d497a8e52cb16a44b407167424c1dca90aa9689aa4eb5916cb9120a399a1e48f12a11e29cb10a39313c4af09723627cb9010c7b0870cc9d053b1e16315445af20792c63d8d5274b505c55925a788b92c42e42beb58b5ae21aa2e5551ecaf20c22c5484f898af20794b49d2d420caf24c10c0b10ec971dc116af84b87510a3b91212d2c42a4588a396a24e45abe478578489620b521c9d20cbb04e9061065d857caab32176d39aa0ccaaa5c5591554d4f123659a9e1335f4b6850c14ea194f58c24c2d4bb51d754d458c0af16a26b325c88b83a96aa9aaa2a609aa0a998de15e334a754414f09d2ec2d4931d55301a4752d51b4b4ad
private lemma k_H2_69 : ClosedState 0 238 (0x40800250014080000000000000000000000000, 0x50010208a80eaa2a000000000000000000000000) := k 8 11 0x2a422e25d5309746cb50489e259842cf116a2a609d20c4595e2cd591e463c14724c4596a2cd4b05d85345d66429c16a41872d38f61a2176dd85db4e47ab243819925cd5053d7525d532d426a5ac7b2bc5ac6891715909f5dc2744fac62782bc9707b2a45d0ca9875d412e6a953344872ec2ec5b413aac84eaa2cc9aa46cb3068ab22ee58d350af16a1495dcb3ad635956978a98ac8b4b3a4c5751910acb3a08b08abfb22a88c8ad29a82ec5591e1f40ee0e83b83c9a235847931145532d4b1
private lemma k_H2_70 : ClosedState 0 238 (0x800250014080000000000000000000000000, 0x50410208a80eaa2a000000000000000000000000) := k 9 18 0x5ad7f5cd9130a05b43c14d15eb9b226157f2aac082e55553c0b2a795533ab1827c4cca7a0a4bcb117210f20a5882655f4bcaf08b2665d88d8ab33418749d5b2c629e0c19163545951cbfabe09390624e194bb51d7319914e16b58d8115349d0f5d40998eebb9275ac2363556b2b6a3899afea68545051334bd551270e62be5cd1b15f16a558286b194757c1341aafa13a87962b2af215e2cc2bc2d4f1093afa166afa360811dcab3340912bcad043c7b11624cb90892665d8b32741225699a8285ad5126653d2f52455c55c9f93e2d61ac0ca50cab84ccb514eb58f64185cc0f6205052e4194f15ac8b0389162664182c48b224bb43c61caf821cd5179174b514eb186656327eaaab215a1b42cca90ab3342c45483d95e2ae66ad61523342c4668335571dc2ca548cab591630a15ab28a487505599ab28c2962c381c83093207b27c7d0732363aaf207b15ab1b2a5a820c265995cc08f11419c3d9162cd733c41025a8972aca75a42cc2ed050a69663c8ac93513509522c5596a08316aa39532ec534b35e4021274b3172a8826a789532d4274af09d19a12e27cb502c4752544195e458274479065d8a894d2cc5313517d5ac55c33eab85ca8eb5916153524564a9a7e047aae5da8e5a85ac7b21614e23c1622e49715ecb90b22c15e565550a69622d45793e5584e8458b52e447976157266a894d2cd731dc0ea5a8af02bd551d41724782994e4f91613a3c43a966097aaeb1807d634f12d45caaa116a390613a1622ae5a88b23c19a7889d2cc1e222c871625c976a782924096a037902a896d6c429c15571d3528ebe84ca36338b69550a88c69a84e9530956654724c2342742aac6aa60ca9a9262cca92b443c4142aa3a9162cc5595e0b916a4085790a1d4bb01ec5696abe81763d8ad2d44bc755d49d34531
private lemma k_H2_71 : ClosedState 0 238 (0x250014080000000000000000000000000, 0x8208a80eaa2a000000000000000000000000) := k 9 16 0x172b194e2d62ac4142442e42309a6883543112f0835ac235cca7976598a282e458a9e478a295914556c5142ec5d162a7854a965982c48f0a3aea2d2505432ec11e5885c93a2bc8304e80b23d85b5ccd55ac23c5ad6115916b2b2ad94f2ec5cc4e9594e58d2cd2702ec4727420c4994e13a1065c83864194b59cada8a25a0de6ec470b78de2aa505871650c38ceb5a96b3a7603ab42b282b573282c6a4e59a6605893a29e579060cd5a4122578bb020d8b3542742da8a2582a5692056b053564b34bd170a992a15b2ce598a74ec5a4b382c6408de1aa2d23544d56cb3045d6b5a40deb1a82a1a4e16928230a106d0a7604e83e3548358d4351c03f25cb115a0b12749f02e89d1625d84995a03a9353c4b1172458554baa8e8b91e09393b1bc5d5175ac2c65548b15f27637a6a59815e4b8588af20c599e2166b794ea7a420a08b55d4bb04ea9a53c5044e89f5cc13d2756b25e56966106081634ad29c4d42b483025a3595aa193329c172c3854d7d2b52702e4831552b4a728697837817278aea4589308596a1bc0338c622c9d1765c8274b53c54320c15e16cf10b51991e25c9061332765c9265380832045d0e2c5849ca59061552968595b56424e9ea6a78814e4f8ad61d6f2cd4f48449c2161262165ab1a5fcbb53c58c61d4f25e21603a892baa9e10b1bc56d6349cad2cd1b0a312626656c15a8584e84089d2d4568b156c2b54328d27056a8697815a51a160b928a859474bc96828ab594749d5b05d96b4cc2d4564b085d83ebaa8e53416a2e4a2a160bb1e25ca8e9792d50c8343d31
private lemma k_H2_72 : ClosedState 0 238 (0x2050014080000000010000000000000000, 0xaa80eaa2a000000000000000000000000) := k 9 16 0x1331cd3b07f1360fe998992ac4244294609086929c47a6213e14f484a711e8f81168f91358c1a208aaa06b1cc2624f899334264412b414e35816c6b23c9111f0ad03dac634a4e4195601274fd3729c8995a429465a84cc1d20b8ad122a48aca764d88b813aa4887a5a3484351712e4293601d08b90f6853b25a34906a1844821c9d087244ad0a909d13e688234ab0f6568ee16a2b4066c531cd1716a27887274154129335732865a92e4182a45d04321c8f47c24a9982a6bea9653413a6aa7a50c97a3e13d4bc485170b512f23eb385553d2428bab215d09d0ea9ea424c58f4ed132ec47c485290928d61062095611e1370bc05b1047312d1fcad032a5a4f9360e611e4f9165480daa493b26c23421c2155526c47a8616309f1cc77021c5d0f64b88b20c25c2191e8f854425c8311e8f85d4554ed132ecb9061d1702ea2eab97646c0bc3984c4270ad13e439172ec12254826c5d04fa3e09f47d5921cbb13a9689a054a5e22e44d3755422e9b89baae4b47f04eb1a8d88b88d13a08753c55d1f1bcbb1dcb3
private lemma k_H2_73 : ClosedState 0 238 (0x400000000000002050014080000000000080000000000000, 0xaa80eaa2a000000010000000000000000) := k 7 11 0x141266a7a4a4dc43c4153309d2cd4902d4730bf176a182ed054cd491a415622c690949762525a8a208bab25a847976a482d45c95610d50c50c832ed5721420c5f8970bf04a4950ee5a84899a568832ac055a9a5255f08353d3115711b22e92a865d83985489893a5d9272cd1f
private lemma k_H2_74 : ClosedState 0 238 (0x2050014080000000000080000000000000, 0x400000000000000aa80eaa2a000000010000000000000000) := k 9 19 0x26e53ca1a3e01d47c93a921469285189b97e96843d2d24ea2819aa79272ec13a8d96f2b48784d8a315a1365c8aa9452ec2aa8f96646809db513d13d25a3b8898b6ba896aaa494750b197b2ec22c1523b88b2ed4f09115a9f896a1eb882865d92747c8793705da3e4dc8791a04b9768f884a1e4dc5d68408547cbb15a43c05b2c49108da9e49cbb12d43c5d0899760ee59809e9892d2ec4585a89d146598aa11c1063b84d26c756245249e845821eba8ea5d8971dc25a16844d751d4928b630a16a9290ad6a7608b2d42cc9d17615624e5d88b47c48428c4596a1565c8dd820c21ace1397642843cbb1163b8054495652b44180ed2721e5d823c7322c6957c19a568bf121226a7859823c59b1a5d96349c22613146c92afe56a6ea082b6b89622fc11316cb10a913a5ca765242862fd0d2262c68f97623e4cc13a588bb16a4187322c0bb4f45f91f1342de5d8ee59a2e24e28c3342d4ab14613d2541c4b313628d8d05b0b31fc51afe56850d0d08ba7a2d286857cc68a674a9e07758c8da3e23e2cd272ec4c433451a6e47d0f4a42365f80ad24419f0fcb1274830ee8f8488a92fcbb0bb09911b08d2ed1f13429e5d8ee5980925c8b3274176274b917e348244879522745da5a4d85389b97e0d12d45d90a51ad6098b32434bb04793a2ac8b00a232871274569765984585693a21e5484f51f1272fcbb4b41621e49d1522ec15a4b89389892d2e44b50d09da867897612d2ec2748309697620d0d1433c48b1668f87e058946938266518ab2c45ca6e12726e5197e04a0d12c4568ea13728c5594e1464782428b97689a7612d21a3c4bb1168f8b603d0a7a4a2769693345c156b1a3e5d814e98a5a47d0f02ca664b8ee05694622cb517228612150c83086a8212145d3b44c4b44c4969721522ad0d47cbb21559
private lemma k_H2_75 : ClosedState 0 238 (0x2050014080000000000000400000000000, 0xaa80eaa2a000000010080000000000000) := k 9 14 0x2ccdd94e458bb1dc2d45d84d84d8f62646902547b0bf1d4b51dd490a9051ab64dc5b02508b2d44d131053ace4dd8905b6b443c9396357c2cc545ad0a94a4511ec4348b9630a2a4a4f491051a628793204897628cb1049d894c49b96a3aa5a11b19c0a6244a909714e5881f50f1292365f83d94e5a8489664580772245f8f62cca90750bf1065892e5da3e0bb2a44d82eca947c11225cbb05db361452d16c22c5d8ee0912ec5c90a08f14625cbb11602525a1b44b9763b8113224a92ec094b5214268f6066a76172548a32ec14e2551f2cc08716622ca914e8f97e46822c518972d44a8ea155244244128b54b40945a84b8a90830bb1cc4b50d1213c48b0bb2cd1f0fc4f453852c8b136b982a48b0a728d5b0a34dc15b13ca304b44794ead9162ed3b0f121a06325c549768f8b616a0aa4b821ac092e29c4a91607512a9d9362cc772c5590bb1371dc1363485d90a0952d45385c90a1dc870952354908d8e612914e0f65a8b143c2365a93f2448b13116a021c275652508d11698952244bb47d7d
private lemma k_H2_76 : ClosedState 0 238 (0x2050014080000000000000000010000000, 0xaa80eaa2a000000010080400000000000) := k 7 14 0x9682149f12e8f8b32ec214a3085044c9113a97ac611f2265a8b903eae60ee588b94cc7311325a17e44d3f2663f816aaa93e13a5692e08328647843850c530871cc8f12d07304f91229ac643c7709d11e09118cb520d1f09f14b14b4bc98a3e2c620c29a5a5f861c1dd674bc24a3aa2e25e4c51f44cbb01061886752c1064e89a5d82b55705cd2f5c4730a4ade55cbb1dcb302d55b29c2d5370a709744d3b0899762d48528d59
private lemma k_H2_77 : ClosedState 0 238 (0x10000000002050014080000000000000000000000000, 0xaa80eaa2a000000010080400010000000) := k 9 18 0x1170a912aab885093a624dd1f08ba964cc1368b91f58c87842b1ab2813a5da3e17642a0a0b31363b85c8bb21413c5188b16c47c2cc51b120b6d682d8b3957715710598ee1462d85389ad985c8bb16a9d822c8504f16d830cc1663b84e89aaf899813a5d89b45c93ac643c2158d5945242ec8523e828420e213416c22c774cc1354b0224a9053274bb13628d630b91762d50f0b41dc22d1f11f4b4013a3e268138ee328488ad214424b559424a8b859aae1222b45a90a11624e5da3ebe82ec45a3e1222b48541413d2fc59a5a1168f88991f0b316a3984da6e0bb19c388760418eebc8598b5274a893d05416c2ec4d8ee215d707710aafa9a09d07d2e4568ca2144948496ab282ec7723e8284221a1ec4794d08b47c09d931674979762cd1f0fc2269d81ccbb47c5b04481293a5d8b31dc2d27c0d1274bb0952cc14e25c910f25a82cc9d0a30b5555372b4750b31060d12ec45a3e13620c8f8b615b28a2b65158306b66d6509b1344e90a1572ec878ee05aa5a2d85690a1163b8ea13759413a45a3e23e2d823cbb16a42853cbb1163b8a243822c5daaa0b51d413a2aa9a96820d5503a82aca94d0d108314e0e6b986049714ea191611659a3e1f85a8458ea53405183ec3ab616b2da51a6e968092419168f8b605120c99899847a5e47c8797609d1d40974bc7512a9d9361134ccb31dcb1
private lemma k_H2_78 : ClosedState 0 238 (0x2050014080000000000000000000000000, 0x10000000000aa80eaa2a000000010080400010000000) := k 8 15 0xe68f8748b523e16a14cbf22c1161169689a1dcb304704e8a92e45f92e4d8a309114617e5684948b2d41223492d09d15a4d91f2ec1163b9663a81e245a3e036a7a5f86b4b44dc26c7723e2154d0bf09a16626c770a90489762cc6547c2d45d90ab285f829c4b4bf07c29c7322c2fc5d9363485981652924aa485d88b47c2cc45d490bb47c1768f835a5aca82a0530bb1a46510a2265a813a108ad1944dc8996a1762d4856f41161b85988b45c3bb261469faca2881b4bf0989651ec4d09b1663b82865f85f2ec59a3e1693e21e1723f84b847d1710f14c4197e04b4bf20d312d48b0938e61335548b2cc1522d45b28c99053ab61369b8398879162ec4d89a1521ccb180ea539162ed571dc2446885392708314e12d20d732861f80ea1f9062d87722c49cb347cb1
private lemma k_H2_79 : ClosedState 0 238 (0x20050014080000000000000000000000000, 0x2aa80eaa2a000000000000000000000000) := k 9 16 0x965b8b14cc9b0264b724ca90b71625184e84085e4b0a124484f89b2e41949d16299976109354274132254413549302d458ab25347302b25457d26ece8ac93b5856529a4e82d45bac26aa660b290a5da4e4bd390b0a8e1763b82ec7746c4ec595790fa0a89655e5732864c830e298bf8feb085b856b0228ece83bb0eb9817286ae615151d554ed3324c1bc1124e8aa95a298ce86743d07b14c7709a5a8236489870f41ec5334413ab583593f1952d6a8813cbf17201d0ca254bf172ba8835e49c96a02b5512b2bb8ee0a62dc974cc9347d350b91620775fc07713c5893a6884b83b93a5a9760472d45d85d8b65185c8b598716b266b084e95a5a81dd332ec0460ad12ad088216351c9d9065a84e8b51762dc12ebb84aa6ea685da8e4ed3318f051d8f19c1ac65db725c770a88ca9f932b992617527415b00c771bc31e2983097220d730b90772744f96a09d2d4a39051515d425c3da6a6883b854af21761595cc1ec5d97ebc8565356541aa338975acb51752aa4ec2c6c78bdab24ed734cc9347d31
private lemma k_H2_80 : ClosedState 0 238 (0x50014080000000000000000000000000, 0x22aa80eaa2a000000000000000000000000) := k 9 15 0x1160ee45d0d1d222ea1809b21449a1a3a54320c224b58d10b521241806b5cd6b49c5f09aad21065cd391dd1f09d0328ee09e8ba1a25a988414e91474b48ba862520ca868569d224e28a49d0d0a3a5a98a8641804e3789749c5b84e886aca13a2ee9a90941416e2a63187356cb108915a668ee27602eb5813ab58c61cd67031b0e2723482a48b13e1b84888917250c2749c5f47d330a9069126988134b13a42d43782b4b521c22c292d4a660935d407a9a9314cc4a5092b44cc5a9720914d4589a23b83b82b45488d5dc28e5892926a31825d7714d53286358438732fd1f05c85756328aad85c8ad4b482a9225a4bc13a234bb0748965c8b150c0baa9251517095535331494bd5b4342da116a2821d8f02f5dd4d0af4bd5b18f50d310532b602444f0fa49a6a4254b0a686b5149aa0a15e054adeb98e697a6e4d822d6b011698ac65b89724c1372c45ba5a02f02f4349b96e2b65d90a017a1a5b9372bc9b28d1b
private lemma k_H2_81 : ClosedState 0 238 (0x50014a00100040000000000000000000, 0xa80e80aa000000000000000000000000) := k 8 16 0x24213b43c21c3a52942c908de05d90a1c50521a43c24c5ba5a093195292428b83880c2b58d610d226b2827a8a9596e2353316b2560934b51710f22e99803089a0952b4149342c9904850b22e74845c6521c0de8b852a424344f08686210a1ecbb2068789691e022a7a8b9130948d224c2dc4c88a22632a6a03ea0624c6105b224a512141444c9690ad489e91313d16d0c298a5604a10b52c9e8d628d2d04994a90ae212d5940552244502dc6f12d1ac850a716c4905f0331ac2146f1211f46129427a95898a4282b1a22645c9084a5170b748486a9e24226620e9496e2ec2428585d8b745c86a9e37828d330932ec22e85a06878424589782346b03da8a0ee328614f40531bc5b8d699a2e04f1dc468a542c0e213d45c898f65289940cb304f4b745c4cd1301841e2168ae1a5332525b8879329a8124451321171944f421c39115715146d
private lemma k_H2_82 : ClosedState 0 238 (0x50014a00100000000000000000000000, 0xa80e80aa000040000000000000000000) := k 9 17 0x2e8a11020528ca2348b0de2a82e83894a3084ac28e51a4a14a0c240a428381fca51422bd1704c8a52144a4a343d3305290d41c2144c8af45c8782e6999434d44d422c29699a6a79a1a14a2bd0f0529268ba524484c82984cc772264c8b325c23c12ea4a5e5581843885d16424a4b47d06118c8508790a4581948b12e0ba25c458c20989174150f2149906f2ac0fa2a94249898812c770612152501252068282a308ba045d4f11c4b8b220c8524c145494252fc082a0e319262fca503d0928324b94205708b0c4a5142598fe08b24c1fc2a29590f24c4b93203792f25c0cc8b4ccab2250b0248ba2040928f646a7603787f10e958524614950b085a1a4951722642816431a9e51c1bc00bd6f5ad2b1bc631168b8184a88b2879261134840308ca234311ec3388522d0329444c2529284187f45c4947b0550e2214a500ba2aa7a8b9022989489492542c0aa408a544c8b28402e8a60c649a2e40c8d2bc25c928484e901b48514a4ba4aab81161dd25022c5288237a66aba265597626611a1341022245d0ca1e8498c20534ec4f42deb0818ae2a2a5609089eaea86a389681321887a1853d242998408a506514a1ea528b825c398ba12f1cc9904c521087132928ba0174632245b294328c201748911a3188b16c268921173a407d2caa7a4a20a09e2ed2f4ac59082a564090a8581f428e4ec6120404522c8f0871fca548408b29474a5a25a1ad3745d03074a5a4a4958a8897a6620a859291642624352b22e4a42524990318420a959172148143ca7
private lemma k_H2_83 : ClosedState 0 238 (0x50014a00000040000000000000000000, 0xa80e80aa100000000000000000000000) := k 9 17 0x79a1a1261542ca4352d29244814924d4b5f4950372851708b08b88b3a52b43c15e4989f92902154b4ac1a52d3cd0d04b56b1ac958a487494b2561f85049514a94b0212a4bd4512156517011200a1454d4356521450a26086862d883a4898ee0611dc4a9169c84bc1171854925ab58a2a5635ade87a660af053c6109924c6520a3b83b8af25450a2e44d3d04a8b59169983482556b1ac0c22845b05b0a64f88110522d2b45c25a285173cca710b049a1e226a08c210509442c89a8e09355c8990f4cc2428584a424d2b3a50f53c6f03786922426c999292342a65b87b21c49a2e22610b2ac0438568591355c8b8ee20c6f007621c7742ce911721627a9e14f266098a92b59334ac077194b710e969d22b645d052268788f22c0a42f8830e225681844d3d2428288508796e0f68281c5032945249890ad489481dc29019a16298908e2748851d410f524909d24890204ad293a50f00788f3a54f069d0f3a42428581d4e943d4f1bc0811143a9d20e289874a169989e9131291dc5081bc3492d15e448a12dc38a2e3697604cc253a44ac90a9e3b8949422925044dc74a720a516e35a5a26e9084cd6100e8ae1bc491451674dc969211ec1dc5096e20a04d3a41d0ca4ca7a0a60de27c710a1040ad6a99431ec284b74a42924b47714285a2e12b0eaab85442423da7a4cd3b16c1f44594289807b55d1302657f4dc90a2e9e84dcaba564850b40cb3
private lemma k_H2_84 : ClosedState 0 238 (0x50014a00000000000000000000000000, 0xa80e80aa100040000000000000000000) := k 9 19 0x2589a8da07345c2125182b8f29992622e2568794e08145c0555248142c45c85808b1552b09d91a92a16103205174f45d0570573c40571553d26a4082e836885584b71568989692912505d06294a1644ce92ec05d0750f448a7a0f294a2e02a8ba8b83d9025d84f82342f8e62e827a848ea14e0c7b125953d1d47905d0fe2123a8aa40a1659826e1d92b03d25650d9313740c1029e92d0508ce3a45b15e998959434a5171170c992d45d3711712d22e9b8460f225605749494aba53817f0f4534dc2ae5249887a408fe50a16102214112b78de16752c958fe041926998aba762be2524854b0934ac7f09494227a9e0c604857b18c409122453b12b2140ce4a4a72852f12b03b24240a8e1e242c185290f12521452969493319c4bc438e22152b0811874a410516c811ec126489291753d12f12d29694859d2f4cd0d45c0610a118c45a5226a40a5612d42c97a62044b4a11229c590428b640a5e2a643a1a87844802c8de468891ec15c834ec5b04c4810b2299428988b845d452040830e2a3a4245cf140cbb03ca2e0b227caf08914208522450a2e083215132ec2145084cc85142958414bb03c90a99a1e21a7994e5b84ac2ca8e44c878117164af22406238806b41c87aa63cc6312a3084aca1879ac68b8de49a5210e0c23f8bb03e8c21e44b8bb0572ca13715c329220f65d83292e2c83c89727c1e49524d0b2fca5
private lemma k_H2_85 : ClosedState 0 238 (0x250014200008000000000000000000000, 0xa80e88aa000000000000000000000000) := k 8 12 0x9329cb504ac7517251ca709ca8e58a461474d51b02d4b105d9e20b25c94ea384d4b3a5612125ab3819c9b14e9896213726c8386889b0790354dcdb29c20a95976a38258b30b9095936689620b12542e46b03a99a6d94e15309b16637823452ade53ace5da7a9185352b0cd1a2a889584c4958dea89768da5e12f2e46684c814e989054bc9592d3444c40db26d374bc41d2351cb10a28a3810a4394e26d5b48c97a6224614e345514acbb43c05ca5a4e4b14dc485070830b5a7259819c79972334b112f13f1ac2e466936538048ade9d837ad6979232cc13a598a753cbb4f517
private lemma k_H2_86 : ClosedState 0 238 (0x50016200008000000000000000000000, 0x2a80e88aa000000000000000000000000) := k 7 12 0x14ca529c294bf19a0958ee5880b63b89351c137544a39629f97e1d20b34a49d02cd5128e9593121a5d8262a89292fcb14bd1b056d2f2369b84bc2569690d6047304ea562569ba72a8802f3a469049849b763c83992a5884d8c98e64e96a05f91295a129481624499a0cd2c44ea6e12d2dc6682d45ba7212666a563580934e4192d421a5889492666936998274869a216e13314c212c29123ba5608690e488434a5424bf2ed0f
private lemma k_H2_87 : ClosedState 0 238 (0x52014200008000000000000000000000, 0x2a80ea8aa000000000000000000000000) := k 7 11 0x9589285d8a70b492d63c6f4a42ec2e49b4cd2f098a522524c44cd0d4bd1b0a51420b189b59ca717ea3812e9992359c4d80a6588b39762c97e9e84e4a70a720c29c948e604996a538495712c555053a720b929c58aaa1a8949250b113a5a814c772dca14ac2ec3345ca56024d4f2ecbf03697e25aa79364ad2943517029d5b2ec12f2fd1705daba53a5201b45d2ec66936998334990cd172a788f0918ee0b921cbb29c29cbf4c50f
private lemma k_H2_88 : ClosedState 0 238 (0x850014200008000000000000000000000, 0x2aa0ea8aa000000000000000000000000) := k 9 17 0xee1255fcb190f56c2744d89caa2588a282c96306f26d470630b11dd0f4a411209e49a520aa0da1dc9b1565881bc9509504f56c5b29d8f14702d47756d2914eab82644b16e06aaaa5f8b90164bf3543541aa5f8cd62c6b0b92854729c48c9782cea2a2e0591cc1dc2c9722dc66b1e05c8568baae9e84e89283b1172fc18ccd3c5472c404a9263c82c9125282546306314528e8b8de29cb109314a2741174e44b21e4a845c8904b2c4a103991224c832dc0d29c82c44b1cc1263495605b92a34834942074a6e4fc731174e4b106f29c770a707324c592d416e448a733419c22405914c5bb120a620c550630fd932de398869670933a4852e5294ac2dc4ac9192109ca466884e5232641325f82fc6304196e2fc591ac344254b727426cb951c2ae1722fd2511455c2e5252464ca7a58812a2596e07b45c370bf11416e2e4830b212b18c2e5251141e44a96a588959090398d22c406b43c9cab61d2958b25a9260550d21854e4398ee5a93a94aa61261234e42469c8324e82e88d02c8d12144c92622e5bc498259324e812651a1a4497214a2e41125c8ab24c0b390a958964e96e252256338750d11724b821eb093a05f0de0d62793a2acb509d2dd392c42542944906b04194a14aa2935434559620868928b8868de5399a9984148789616145c5b8992e45a84a89d0428b2344b916a4984843029aaa6958910224c0882a8a66a562453306b06b0832dc438498875dc21c414b393725d454d4302bc850ac29289a86b485472c42ac8b812a2848716e8b8ab2242d45b93a0b53a4930cd0372dc2fc33a4616ea08124872465a4b10bf06e085164b524c48c5b8b5275470178b21bc1b82dd330b7133335090a64485a9622750f4a51b
private lemma k_H2_89 : ClosedState 0 238 (0x50014200008000000000000000000000, 0xaaa0ea8aa000000000000000000000000) := k 9 14 0x4bc54d2d02290a514c084288d08d604690a72852911728a8282c44da5e05897e10e538ee162085544bb4b5230ae849a7e53851c9b14ea7a7614753c48ca74cd3112d0cea5aa38b582c4bf19a228348b90952c41cc9d2d423c44a1294810945d4729c29c24cb517294a7609b4e459cad86693622e53a524b5330930a3a6a4b4b146d3709d13116b16a2d6969396047316929206929c21c399a29c8274a71a2988284731aa8489193b12d3441746a94e14a84aa25d81363b9762dc12a1e45c9d20cd2723c8952c40a63993a5a81756d05cace37829e5153155cc7a461429d94e09b9394bca1139292b28a4afa0528d60379762fd1b6746058559d4545c17e12a2d46694e0248e252976b38a14252909f0a9961514a480fc631812c6a483359d109585452aab5a2e0922e42743a4dd8960492a6dd9763b83f88ba0a0834e4e919a3596e99a560b3a462464ed2b04d8de10e2fcd14b44b4688418848ee958958a2a465389b56cbb13527e1d22465390922e958ad94f0b133429cb94ec2941576accd1761b85d8cd425534a453c61c1763786359ca794e08b9625d88b853962254cd4ac2dc1493359d45d374cd0d
private lemma k_H2_90 : ClosedState 0 238 (0x40000050014200800000000000000000000000, 0xa80e88aa008000000000000000000000) := k 9 15 0x1f4d1a9ea3a6e28e4bc0ba588174b105144d2c45ac1ccb1176c9b16358b192b13612b2aa7885947d46cb113d2ed472528b805b184a54a50d3cc53c2441acf34dc7482363f8b54dc98828686ad62a65a807a9a94d4ac29ece89aaaa9b81fd3543461001c5b1fc16a74922056075654b51a23981ccb502c83d1fd4f13d6f0734e5512c459c29ce9262032a1a0ba1367496a2c4910b122452aa22864c5472ec026c49b028baa636d370518b12240b63094a86a5287859c6b1a21415fd0d1214c429ca086dade9581091348b12eb98a3afe04b82ab9852aa60a69fa1a10e1672ed53026acea5a4a09928267c3f0a2822c3f322a99673c45db265ed2b45c2aa14e869293cc3263c4614ac64c1323fa2e22e4c446d8118451c7985c8ee1a49712c43414e869293cc2452b02e9552c40c229c932945cb16045ca503b2c4f307f4ac930d2cf8be053a8e294611293c42a23094b2441e64992e1d7184b521d3702d54721c9b90d0538995dc43492ac62689b82949114678829d732ec5b4bc2ec0a5184c89672e46aa5605890e018c6b0f6b38fe06e292eb96a28d811853743d0b
private lemma k_H2_91 : ClosedState 0 238 (0x50014200800002000000000000000000, 0x400000a80e88aa008000000000000000000000) := k 9 17 0x13713704ba524dd1b13d011a8e5882c4790da2d52945cf300ed414949492b0a78ae94b4a452d1707746cf3084a2ea383cd6d28a4252b4dd0b13107330e42cb109f2ec1b6a79470f316a4253709b96a1b698a5615322d0d4a414d21285a6e8d82169b92b4a51743c45c25821a9585ba42a896212b06e12c28230892aa645c7314625ca513903a95b1644a8c207529c692d425643c6d0544a9a562cb16588083194a511a2c8632e52909293724451c2f9061293c52b42d0704dca51072d50b01840c23a8793a5372d50f10d14128a4dc5bd3f42c0b53a5292161aa5da1e95834453d4b42c36c4fc9c93d2c427aa5a1625694a0e9287990b12b25287817c3b13512b4a45909296236a0e21a51c30292a169ba362560368b52645ba8e5880b25289b1c44e47b4a41621624c85396e92829d3724a9e81644f94a0da58826c6116a3d84496e949e609cb6e94a1e14503c84e3189f2941729b88da4a4c84f425c4fa5221e9b8963da168baca22e22e43d4708793121a9b82d44b02c9e64249945c0b9184789460b9184994ac01dbb225a9e17246c990a2ac617d074950b04a88d60411e28c26c752d41d442c8782559b0e41891e0f31647b2946106692a0e65291201847b194a511a5ca521e643cbb5244dc4dc1629ba5612b1292c53f46c4a41ed0d0b104aa86949214f5173cc07b12316e2652b021ad3ade30a36a896209896a4a83083c8b5164a501fa564f83352b1e653a520448ba1c4b1059294bb43c32aa1850c1e439ab60f2a28b20611cc3c92a5288b9251254a4a3891822d5322e48d2927a51c5d11b2462362e54727a4c84190f153246a8892a7a3d9621620592945892225c45c25251d174ac434929b6116918ba1212464ad47354a741d57
private lemma k_H2_92 : ClosedState 0 238 (0x50014200800000000000000000000000, 0x400000a80e88aa008002000000000000000000) := k 8 12 0x48c0a61ccb14fd1b09492b4f486a2e7981165389948c8d84f84d49caa25884a82c94e94a56053a561228d96213529c4aa5286895853a529ba1e11727c4e408716c45a8e4f53f14745c14d2b2afaa29b96289812a2e464c6b29c29cbb45c8d83cca71768785382593211a08312c991465c82584c53f1bcb513122e494d142c08d9322545da1e5a9b6a4836c116878db4a4a70971e643cbb05b92e27c45c8390f109139094a8683a2e1313cd0f51ca704a49f05329d0f1b65d84c44b09911a26e4ac949aa344a703e90e24a04f1ad092644a96a26e21e4dcd127d0b52469
private lemma k_H2_93 : ClosedState 0 238 (0x850014200080000000000000000000000, 0xa80e88aa808000000000000000000000) := k 8 15 0x2545093314727e48456d33246538b985947912a509621420cd4a4a3836d65302508a290909794255517524a704aae24e4b1016c948b15bc5f0a296d5ad3f24d2b0792260b152c9314e010d5fc631fd332745ac9488ba8e53821529266052d3d28eaf8fe09d44ca2a7eb28296a3894abe3fb025084942663fa2e53817c54c4295f1fc97a2e4ea920214730fd6b09f8ee3f92695896066a564bc46c9192612b4e410d214a1113594a485e4ea6614a28425e9592329c28412a1dc6110aa485094912c9d028ead89e26e5ac4b0b2749269484347d1514ac94803d3307746c95ae602ba729981e8b285d12a5aa52509628783554905286d45c45c532842844b8236554a3a9e3f88d96343d3324c2c648547036ca14a4a3a56043d6b22ed388783eb1a665382f83c86d16ab28979171634a4a382e46d0390b2528b55944e454c8ba660571fd47604a12c483
private lemma k_H2_94 : ClosedState 0 238 (0x850014200000000000000000000000000, 0xa80e88aa888000000000000000000000) := k 9 17 0x121135242118da4d88b935067484a709093621e53812108a258db22e2e89929c0ce53956ab8ee21609d51c859262a25583983c89190b1cc67039a6e2e815c5d28ca7045d394cc20a8d89d51c9734404b14c4e8fe1122147703e8fe274a108b8ca0328b222ca513a285290a513a5882f88342c9309305084b22c5196211712c9d26c162259561161292668b92f081a424944850b51c83050a5e41425e3c47310ab183c4735b4242afb0218b28445d4321a2c825e8b92150c25e58a1a338206a296d4bc3f90695825242a46252252a390e0949031050f54526a919268794e10e24c29c6f25e29e12526458a2e24c24a4a42cacda0a5a410e25abea789e216979064b84d5232360a705e94824c5d05193a4391320c136448a719d4723cb90919260771164d82849d28d470a114926c5588492103092a20ce904d50f36c0ba6d8e9604a10509461066d91759403963446c673a451a9249826c308791dc154952c52912524225626e92841a52498339568583a883084ae610958c8350c1b624c8514216542490a869583b86d887b0250a46015c851426d94a091a120ee909b61bc81036d630db24640d4f13c26c6f094a468792624a48410f284210dea1845d9f242958ba82045d1d2aba4613a4d41722ea428190ea38204528de0878960ee4da8e0de8b9262464244ac48aee55a6602447f12b5f4ccaae3b84ac9b8ab604b1a4a1422824cc9792b20d2942c42c24c43d472662b8286508d6043aee3c86115c24a520c2559625384385b1161362ae43c3a41d250a72a9848c5251b3a455d2151c9310901daae9194e948498242c091350497a4a4a50b23cb5
private lemma k_H2_95 : ClosedState 0 238 (0x8050014200080000000000000000000000, 0x8a80e88aa808000000000000000000000) := k 9 17 0x29e2627988d8278e94ac5cc10d4ac8d82d52b5bc7309aa5648d3955c7703e96a017ac63e88901787f2d47707327241a5612b1f44494e96822e46c774dc27250a26a39620588ee54c29db309d12355ca9874b8e2a6c590e07748d4f4ac2ae42a260aa1311313a52d2364e807755d3148ca70930b12842844990620a4bca704e83b942bb8d69581844493a1312d4a144d5b13113926289a8e5d81d296a9e0fe19a4996304e9d20bbb4e45c9313ab184631625854c931762a619154cafb6e0449764eaee02842b2045c9262756308c1054e49d12c77029e1ac2758c93176418258c58375ac2ca82a2e53a5621210958c4b06d94212d21a95895917334ac92625a2562ee969b61390bce92747710d25a4aca74dc4e4336a683b85c9065884342d6a3a7207eb98964e94289a661d222c24686879a62ad808936d0d02d553524989d2a791e16a26612a56ccd0890a61425a9b63b856c6b1e653a6e1630e9524930b290a24c8908714616a14d3704eac61794214928a8b9332e4142448b1025837644a991724c8304992a04a96a1bd912c405aadec094205a9422556f55c30a5085a88484e0a605abe48dad05096a1bd9136c5cc27c654a292aab824c95524019d772d649a9a5a942748ee04989f8ee3c8890b56b4cd08504b2e6524a14bca74ad29
private lemma k_H2_96 : ClosedState 0 238 (0x8050014200000000800000000000000000, 0x8a80e88aa888000000000000000000000) := k 8 14 0x1d8c20931844ed3109fab615b24d5302b92629d3b4dd2906108da9e98849809f15cd14c52f16710313e9786894696821c2a8ae09318450a9294a6e85805e4e93605d0b228cb524c3cc0b62c88b4ec12310aad88b4c4164e951ca7059074a3648d4f12904bcd156ca7a6212f2522ca6e5387484a4870b29b9468597202d5472a29692953c2041794e1a20d121d5b04081446121cd11164d8ad8335751b68186da761d23346da521592742e41846a93aa384289d5452d040885171274508ee8da9e02793a4384b4d129c4b5472a2a1a6209d172a7853a4613a8d80bba5a6d8eea782348726c5081a22ba462ce9794ead85384e80ec4d8531bc848ee29d4f4a50d05a93a1b65082d49b08711b53c9d5440ae919351794c54744cbb
private lemma k_H2_97 : ClosedState 0 238 (0x8050014200000800000000000000000000, 0x8a80e88aa888000800000000000000000) := k 9 17 0x2a23983a81dd2325aa8a1a2520794a5310518ae1cd37055c2e8f21d529434cd010a28d0b020545295334a482a921332c40a2b0250ace94828a5350b09990342d512d2b3a5a09d42c9aa0a95829a525852140a6ae857485524590ee03e8d6ac8e916d14f544588b204b1fc3983f8a30f421629529214810853452d1470b38c294a6a9b8a1828d4724c16b565372ce858468286bd96721421c49a06a38574a7a769990b48c48c09db1a9fa0a0e658a1629a99a562164ac132235471626884d81cd0342c814bc0f49d86a8c210a204214102164850f56f545294c408d4ed2325a06107a498ad93b3cc4bc8ba5615d1bc5449d8ae91a5210a274146408771bc252518b13cc214214a324d33434b912304293a2852d01da5210a96a920c196b56ca3aae4ec13a26d5103448554485ace1235ed5b4bc14a428cd0cd56c1021dace94813aa790e96a620f353c25ea284a4855244bd4329e9983a466a462ae292b3a5ead82ce7990ea8a1a01ac8145c4f8ae0910d4358de13152421648c1725eab94321c15c2446f0398ae2163188b2942162b90225e28a0472143ba46ab92d21c5d04910225a4388292f27425e4294a6aa565d89689682caa7a164cd2952421c21c8b0934ec81824820451d4f21c28eb79465c8439aa968266159263542c54f10b246b3a52246206b3854547162a1a5e98839894850898a524b50b09690305c33a4626650d1759c29a428949421aa29a949065252f06b0b68c22c5313352b09f09b1f442c8710210951c9983ba160f83a5472662660f8b28025086503b849a9e858498f34ed29084a5a0f3524a7a524e5172560b112c214408ae1853124089f5252f13b0748a6858f30499463a52d0858f34a51702da94a16b3a560b98a626da14bc1504da8e42414924d470a79492ae428ab8ee1d249a163cd2910b4ad7d4dcb5
private lemma k_H2_98 : ClosedState 0 238 (0x8050014200000000000000000000000000, 0x8a80e88aa888800800000000000000000) := k 7 13 0x1132563b806e948ce2649b0898de4187d0968b62263b88689d4cc1dc2ba8e42cd112b12b45c07546725441a563b8348a126d2901dd390644ac41a524e80653303baa251d3712b09b1e4154954a4b108513a25a10a1495f4950258e650a52019dd728529074d592ce3e8a14b5371dd0b2d41422b85f13110b05374c0a15ac2b0a114c894ac771470d116a42832858a6628a1e6a7a523889492b11351c5326cbb
private lemma k_H2_99 : ClosedState 0 238 (0x80250014200000000000000000000000000, 0x88a80e88aa808000000000000000000000) := k 8 13 0x9691312d2e45d9620f32e44dc4dc90a8e0531369b836a5a68860d392ccb109d1620b353c89b7214a166a286a8bfa8a136a79130fc554295452852f01bd4f2cd2d2ed3d014f0fd2f03f4853d26e59a160b51765881cc1ec242b897f14c4c93a5980b153c2c46f2cc4da5e484bb4f414f4f42fe9ea6e59a164f8a484f896a7628e0b367421d555644bd4942d3706707334426e102274751244dc438528de2e84a814d0b27c2ce4dd3b15c6714509f4ec992cc13c0baaa9060a2a16979e65c8a1825e5cace12d246a2a9e2e82cd3b242276b38554969235154f19cbb4f4a7
private lemma k_H2_100 : ClosedState 0 238 (0xa0050014200000000000000000000000000, 0x8aa80e88aa808000000000000000000000) := k 8 13 0x1551dd0b026450aaa859722722824f46f0a510e9284e8a10814ed2f0468ee9097613f14c0688a6929211bd5703fa660b34dc5bd2f4f451c9ea4a509621392744f41fc9d83f9428596624214292851ca5ac25542fe9c813ca543482a824853304ec8914226649477166a092142c09d1aa9d8b626650a7a5d814c6f0334531bd570334531bc1e24346f05a88e15ca54ec5b014cbb16a529425893e0a113e258a095f07727d33050850bb2a08274a14e42ca42884942a3850a7a5d849490a8e4f44ac9c83989d4f4a12c4b7
private lemma k_H2_101 : ClosedState 0 238 (0x80050014200000000000000000000000000, 0x28aa80e88aa808000000000000000000000) := k 9 15 0x5885ac204588aa1e55512207f18c16d53cbb1bc772cc1091095fc425472d40218ce214892ec0863385256b4a44a49d2d52b1dc21c3442045bd6718b5cc204524379675acaca9eab92d0485bb5653b1dc2ec5ac02c21d552fe3f8bb204259425993e0e624212b27aab8ce264cd05252925a958969294dc55c9ba4a5a84bd5528e09d929605251214f54f09790a35408b55c9990a3545f039831a8a97b261aa10529ea28afa5a4cd71145266948b214f10a3542720d2b2e414155d2f12112155d3d05292e928242468871743380b8174439069784899a868134508ba04f284674f56704889794124ab3a0a10d294cd0319020a14bc8d0514850eeab90e2e8164a78de0528b2aba5e6a82663186f5dc674acbb181086a76256a2858b025083f8ee1e20fe252a784f5894ac07a4f86f5cc7712f092a9e0ba2552f12c0ae0a64084b19c07a399324f853d830f14ac872855704ac39aae2e89904c93e0d514c7f28427c3f8eec99665383352912520c26c1650fc933440ce4d99a588b1886886b5ea19760f21cc0774f4858e614f59c216868434814a52f2142869294515713d57c5f22cb90b904f8428d562c9b2169b80d42f88559c4e52f4acb501748751c0ba43a520ee21648d4f2869e853d0b0a1a6642d2f434bb29c28e6884fc9b12f097a4a4f56729c2364bc9b09e9214fc774dcb909994326cbb25c1622747f13346c0de5d848c8713d21a45a9e099abe5bc7f4dca7028a35ade32655c2c44990629d4f4a40d659c9501bc6b4b5454f404b1fd814cd2b2dcf3
private lemma k_H2_102 : ClosedState 0 238 (0x50014200000000000000000000000000, 0x888a80e88aa808000000000000000000000) := k 7 11 0x2944e9760528fe1f4b10532ec1ac9e82045d336a683c4530a6a662f9622757328421a55ca108689d2265d8a38b105248353d294ad1b36c0734acb107707754412c12a3e828547246588931dd330a08298a696224c7712329a53a660b3a6648ca74a50d3cc0ee0ee10a27aa69474ac4b4cc0f64f8a8a9a48c135135262e38cea3814c35b8e1453d284b144d37
private lemma k_H2_103 : ClosedState 0 238 (0x50014800800000000000000000000000, 0xa80e82aa000000000000000000000000) := k 9 15 0x41c0372c68b9e636caf0ab28c29483824d091b6558578255412561528ba1a79912083916124ab113035a2e25cf31fc2263cc7f029493156898499e64880ad24c8b44c973c424c4e4b30990b924c3f825e5ec7b58d173ccaf47c15a4984c4549166d82720714e496ad621e42458c4a50f5ac6324cad047c610b6218488892bc2ceb5a5a52843811231857294438ba54a2e2620b6262458a914aa089c93d04395a2954749412522eb2849495b02125262a192b36c22d5355cad11714724a45c610910b245c6f2949314b0a51aa9c92f04b822d5308b45c9311a0ee26a54c8b2acad08b9e23362c62a8671dca50558ce54a4a15a84a3e8997621e09a4c82d94a12e1160db1949914a2ad2713743c6b08b24e43c890ab08b0929162ad2721e35821e4689922c49cb31fd1f074833814d4925a2a8491a44883682292e0e249827a495551548d2e44b413d1952547c1bd2f2ac1b4092a5909495292b40248de4489718c04dac63083d18c184db4b408d49d2522e092a4e43c5512728ab195152428e3084b8914948ba5a3b820c5311203ba4a2983b8de4880e2928a61221fc6f1542e405358c430a98c6968e20b206a23e2c832966c08f63546124ca50650a288a43816c5d29412208b52c8491a928a384489116ca547ca92ed0b
private lemma k_H2_104 : ClosedState 0 238 (0x850014800080000000000000000000000, 0xa80e82aa800000000000000000000000) := k 7 10 0x594854cc45c05e458a10652ca22e4fc731651fc9d09a89f09d59450aee51a664984e810a3995e13328c57a520e628c2a45c95e49884845889a82015255094f428a9fa521095bc4fcb984a4955f56b14b15ea9a664ea56558284a3051a921271dc09554d0928529274db
private lemma k_H2_105 : ClosedState 0 238 (0x52014800080000000000000000000000, 0x8a80e82aa800000000000000000000000) := k 8 15 0x9d05484593aa592629c035aca42828d5f2bc9d05156528c93055c7d52c9b8579522945ca5205d44b08a2623c8194291a4db12b1512254b274106a5952968518a914e92a660999694d4a913f5651f090a66099ab296839a524483f845a5207e12a4847f116999261214cca709e827a52d6506547c6b044a5a27a663981e53313d2520348b61446b4cc4f5271cc598fe12914e8682252d4f412ab5857c6b4cd1f22c9d08312922426c9d04e8b64995e8b81021ac7f49c2d6002d3527232ad645a4e13227e4584d45ac8b47c50a4e28d3d27513
private lemma k_H2_106 : ClosedState 0 238 (0x20050014800280000000000000000000000, 0x8aa0e82aa800000000000000000000000) := k 8 15 0x20a4356522c0264083284d437134429168f847c8b1262ae22c42854c4708747c9318402908e558098504a8b86018de2591226621228ed48de408ee0ca1bc194690852248f01046910a3284292628c4d428e37817437a9a869212144991206922c4e81246508490e22c9d1128f83a46d0ba10f54c558c21124592623e06b274448de428ee08522c55c93a8e1269e91e54808b12c43ab211f10a258de1162893a10a4781dc51156498085212a893d1bc22e8f8a24e855c8523c23e2f81e8ab0dc1251046510a459264082149d0338a6498d21652140531941eaca49844865117145531253c4a92b420410e9293304488b4ccb3aae3b886925082a8214704c218ee20c56aae097a66aba3e4294a13a1745944f51f0a391f54c2a440ac28486e2ae4248b88492551c00692a3e0a52ac2c6339e20aa4ea66298ab89a93a12722ead84085593a9984283f90223d47584494f11bca1
private lemma k_H2_107 : ClosedState 0 238 (0x20050014800080000000000000000000000, 0x8aa0e82aaa00000000000000000000000) := k 9 18 0xfa07a0ba0f50f5cc07ab989584087a2ac9535443c5cc15aee12b12d472840a51dc429160a584087d5ac4d22cb302a651d4d52c8b10d084932bb86648b212b5a1e04e45d65c9ba3e2aa1375e4b0a1a4c42553d53429a87a6a5044fc2242e84a93204346b5946a8ca2144a916a6810439916ac8212b29574fd415dc2ca2847f1650ca39a2e14609589622d6504f8830cd571fd474cc932a4156938194b905127e3f82644fae65192605324c1cc1bcb315693824e1fae65194209508c398179560d22fa04536210ac24481790957f2242245ca9a86845c690fa9caca1160652cc459b605f0e63388b2ac1912241343286d8a35350d272b290a3b829a45c731469f84ac0b14b065534ac8338178ca45aee87839605a1e0a6b4a9f84d49c8d687aee1461fd4709e939195175941cc4dc7f55c9306d28204d6a49e9393541349c90a03e8db1d25581b9263983545321251ae60e6093534a38feab81bd27212056a4e4255f1fd812853307304c8e61fd270938ca082a9632857d271bc4d22c0258471ac9908b8d6998e607b12c7f02144d2b429845d330084670bc3f8178660611443483ea589980cc670feb595343c650772b60954f54b11c8b24c0a12cd6b1530775ac57d090328ee09a95909418b32358e94cc73157032a9a03336eb996b16633a6627a4e41183a5774cc08e28ad60f8af804c954cc6f22cab47c9d
private lemma k_H2_108 : ClosedState 0 238 (0x50014800080000000000000000000000, 0x208aa0e82aa800000000000000000000000) := k 9 17 0x1942f11f1fc939160991cc4580a5a42bc8d60d62d82d9162851f1fc0791947f24d3304a58906e0563fa3e0328fe22d2d1429383b81024a87916c1e41bc4d05b07e8f8771ac7f03e8d55cc2044c8d63a47306f0650fe1bc6b06f2548b4cc9d14b0c213957c9094b1ac352448ba14a016c61102528a91ac2ea8a49c84a7a0fe1272944ea5e8689488f8ad82743347d4b1cc1ac2244595228447d4b14b24e2986354c18147d4b24c29635a669597609890d5ac8b10d4244c40ae51a564bc1e44295e25215e272534854ad65074ab64ac989374b407d0fe9a9296b4c88a28a53a5494cc1514d484a564bc2841dc5093a12a0a65295e25654a524484594b1493a42a625e4493a8689492d0142ae9495cd29050a9a96a621492246341943a46f1024493a1d228c5149a894a9a1164e9121d23b89694e54a1a04b49caca329d28fa661290948ba8491229c04d22c6104a45b6a48106f07b10511c3286f18403a0a453da916c811523b834834882b1a288348ca0db4cc6f22422ca727408b274650732144a44e8d210a23e9a93125240822836c42a664e9125683785347301b4730ee518e92753323e04ea8a2aa525083a48b0db10d25274a6609b184a32952b2ed0f
private lemma k_H2_109 : ClosedState 0 238 (0x50014800100008000000000000000000, 0xa80e82aa880000000000000000000000) := k 9 16 0x9988712f23e94925067266077264f30094212649080e24faae01995a28c9f0fea38ab4cc9301946715a4987f12113f13b4cc930fe78808a93849d35262bc93202384a1321534f5575ac8b2664983593b013c652653d2cc9d47c12157c6f0770b8b4211f156c38ce15f55c939169e845a8e9289d91f0112ba8ce2752f1bc16f1bd3b24d332ed13045abe0991764ea6214b4c451c02591624c534d49893a4fa66055c6927d3302a451a964ed3324c14c4f44988722cbb0a50af24ca748405ac8b07c2d6458a755c1707e0af26402e2f8af22c3eaa64980183e810c0944b14b08c9d22c1943887f2cd5f27c5f41eca704f019d6b1ac2e9e22bd3d10e79a3e8184ec13a9a8654cc9304b5514c41ed1f2262a611a204498de9997604c53344c47c89aa649a06878174651470359262cc0d4cc2069e94e0d6065484d5046a6243429ce91e62988f15a4584a489a6621e49420405d1dca5156998c211f2cc568156aaa2643d330614946f5d421a5289306f03894a30a4a01a53a5a1562d6112908529d2dd91311f01dd57294204a71844490a0ad16652414a2ac61494065294e95ad1f09694a8792610223414e8f956348b49424582cd5102951f10420424c6f3a4439160c229611eaf80ac0baae1ed1f22c2bec2a5a928865d82651f03b9663cc08493098a3e44c0f6828661312528f8514a549c49d133a4037194f30a6359160a92344c94eb5852ca525e0a18a60b612d0322c0654f42153147c0e442a424982a96674854c9892f47c24d2921e4384c52723e17d2c298887a8aba84c51f24ec3a0aa781263786908a3284c8528991bc4f89e0552942946f0cba520de899267480c23b94a19a664ea1603169a93d4ec55a664985651f13b49c12649d1308b47d35027c8b27454c93485030129330e927c54849ce90242cda86ab92753c13d3322c9d42d07
private lemma k_H2_110 : ClosedState 0 238 (0x50014800100040000000000000000000, 0xa80e82aa880008000000000000000000) := k 9 18 0x17110d2e235a8a07b13d45c8b41411700ca76188e2378114328de5480612240e22a906278448d68b8f614f14f4ec7b0770ce2151722ca501cc134854cce916b117045c6721e99a26198066308ca057194508d2294e922c1bc45c05343c8b3a4251dc930a1a162161471943ba064582189312d12947c4841ed4b4f452d0d42c2429ea0627a89a2e4380fa0cc74a060f602e419761c8458458458d68f842019d1f16c4189201f467084490330e46506f0bb45c0fe20ce90d6998e20f60f614c8b0458d6498c252821645aea14b24e3da7a27a194176988e252806f42c86a56b8a8a4682d2328938c28b84b479a0649d1f04307714540c17d4b22c39a162e60570de328451ac27a664c96609604e4380c46506b21406540c5b08e30818505224a507b02b1f411408187e358922646506b184a50450ca469660978291ad4504d5031140d25d88b214872a4a710b02958d49cb308fa4e11749cb31263989f93d09a8550cc194ad4cc1a402b3a4931060a783e4986945c24c194e95ad4b06b4cd0b0938d62262d89393f47c12952d3f24cf322c07b11c51c5b4d412c12d3d28a06615a2653d0334cc0d64c87151c48483a769a8ca2261352628f93d12c2bea784e8281482d89202112420e248f63294a13527a27a8584c84cb4ea3a3e01947d1ec47c7153c99a4228e4f4135484988e299a2609623e5282a84b02f89e528621dd1720c0f6298352298fe3289088fa6a3e85291a5981fd3d00fe198b638a662424d47d0250713362d82880947b1a44cc858e2a591649813f2b28f9174f429652a423580f62653522e8f832a16439e68193e0598e24188901549ba8a3a44f01bca293f45c83a7a4c5052340e259874952498234b31264c95e22616b4f48b04710322c03894a90a061311c419d51d032769aa264f80a295a1a79a6629ca3
private lemma k_H2_111 : ClosedState 0 238 (0x50014800100200000000000000000000, 0xa80e82aa880048000000000000000000) := k 6 12 0x4ccf30f3028e41c395fd2110d12b086aca2847f51d131560b2a56869e69992608110e8190f29c12625e92a260f610314c1774ac5354d3343cbb
private lemma k_H2_112 : ClosedState 0 238 (0x50014800101000000000000000000000, 0xa80e82aa880248000000000000000000) := k 9 18 0x1942b8408934cc8791611a04850b15c8104521c8b05552121447c1753d1949340c42c48533024c2148707c47a42819e608704951721d4347c08310ea1850a4a8584854345c6f08503592115c319020d64684282082b8214171bd1303280b90a268613a48113d2350b0650ad1aa298494412149302b05689a17d4321c8b0194428d22250b2062060531a46504a46910a859034845d1d211724a8590321c0fe21c428ba1121166a8ca52a5a157057d251bd2f44c43448496a3e02f09e1261fc5d11f21d87043a0696a7a049a964cd2b4a51719cbb08708124c1f4117226d483f94a3292605d204a119c1fca7885835a2e6a8f30bb11713d352408ca1f46706513d2344922c033a2e40c9319421c7d4b4b30968f320c14c3987f24c29c0fe2b51f40c0e914c568ca0460531945b2950b01880b9023281a4568d614e748a6499164f883812c4f45d2ec81a2e21a7983545d01744740c83a42006223a062690a7492627caf006722d1f24c47c4bd33057c6f55c4cd1f22cbb44c23e2a69992644d070094852ec3584b47309f22d3342cab
private lemma k_H2_113 : ClosedState 0 238 (0x50014800300000000000000000000000, 0xa80e82aa881248000000000000000000) := k 9 17 0x3782c80ca284e910e459269582848305929c29c47c204e922c7b0544550c2749269d8294610528931855b0909062d24b52706f5bc23d4b4f44851f04791f4bd0d02ba4e27a16f24c17458c9305994a13d414935bd87514968de07f24c0ce15ca103724c20410a1e88d29450b021240b0a107f24c1f52c126ada1e95822ca70a107710a3788692d2fa3194a21a4f48d05d24d3345c10a5288f04295a0931dc1bc850b6528a158c1262846f02948511e7484f5443104948d1129982942791a23c6f09292623c610ad030a4a45c7704183b94a2e9051bd63029485049a9e379d2a88aa0a715610a5288224a0de27a8f90f1ec568af824c3d07f14e3da3e1982f84c485098afa6647b47c4c50f09422e3d88f13d050a10a114e23c810498ca214a50bc800c8149499aae559d208510415a49817d2b2155709292624215aab90f50c2b0a51ec8722c11e97844899925484410448524894f4615212945d0850ad45c019184a5051c8518585494874b50b021a3e1ec1872952d42c0f621d2101ed5b4ed0f08711f61c11f3a5310a51276646aa42a782f80f11f5dc49c8fa7a10f4ac8fa0ab5a1645887814c8348449c0934c52b3a41512b24594a24d2142d33090a5a08f1420a115c2948707c23abe0a14b40ba468a12bc834f51740c27aab84f5574c49382b84688309894a26250a1637803e0b3195a747caba760532de3fa8e49857c6701055f55c8f8de0ee9795699885821c4294a2851f11f1431bc28e498fe10223c2aebc9714f5751541dc10a234ab12699855d3b0f120a97a7a3383f82c254d0b13b21699aae51d5f019d971dc19d3d47c8b49412623c8b0430574a51848b0ce92823452893142c380f626649ade3558719d3d45d13
private lemma k_H2_114 : ClosedState 0 238 (0x50014800100000000000000000000000, 0xa80e82aaa81248000000000000000000) := k 6 10 0x8d0711272352b04f91611651c1169e92145c7f12112d43c25a4591728e8f926082a2e4681e8268748b24292653a0605d47c1325382e9268b82e889434f3038823471112459263ccab
private lemma k_H2_115 : ClosedState 0 238 (0x20050014800000040000000000000000000, 0xa80e82aa980000000000000000000000) := k 8 13 0x870ce8f88f92b1d449c49d790ad0ce8f850d1f24d050a5a0a1569392f12f47d392424345ec418b3045a3e2ae1168fabe2ce979560bfa9aaf8204b2abeab85285bd731e2558b34bc879b621e1d217714c1b6298a35fd0f2ae9d94724c2e62624f55f1bc97a1699828eb694347c59533081a4e27249d6901bd0349c2b235a66af8b784490e23d4b4f449c52c2d28fabe9e86aa7290a2e13329493843a8e0b694a9093102ad755cc4f49aa66262ab842a12b08559aa3786d821ca91b62d821ca911641856d5701d57555d2122e49d7f0aba4249c8babe47899837a3b93b1bc27a6a8c2ab8a14bd41
private lemma k_H2_116 : ClosedState 0 238 (0x80050014800000040000000000000000000, 0x200a80e82aa980000000000000000000000) := k 8 15 0x598669389689e04d20c3d86f1ac01f1bc3dabe08d23c3d85848d1022be358251bd050a795321d2d029054d795d4a1a8224e21d5f48503090a0652c20c8194b13c07b11a3543349d0542c1062bc49ca292d2822b46f1ad3305ad3d4b42be358874e41023552104187715aa48329124390542c2b2908279654e53b0564ad8d637a668f89496d27a1391b454c7714e0de1611ecc092650837912015d49424a29020f615c3392619828a408f62863789e828294b30af15c2b422c49daf2cc6f1ac26c4484f4811cc4990e9580ee5e430ae5a764aca510297842c3a8810da8ee204a54bc4f04bd4b1634b50b21d0d
private lemma k_H2_117 : ClosedState 0 238 (0x250014800000040000000000000000000, 0xa00a80e82aa980000000000000000000000) := k 8 14 0x6f41411623d054f410207753c2f94a988205454f4e9014153c6f4c4e90938a0abe37a0a9585cd6f2a614150c9984985bcdb126a182047b1b63a53b53c15a2f2a7a864ed4706dade93a7a09da5a10236d7353c16f5d4a54cd31028237ade8593b4ad210204e90a6ab615a999b69888586d90b5bc262a789894924c439d296811629c7b56c21c5150525a85a56878828019aee4b91674aa628e4382a25f53141424ea9a9e1514144f54f1bc564185512c6484a742d1f
private lemma k_H2_118 : ClosedState 0 238 (0x50014800000040000000000000000000, 0xa02a80e82aa980000000000000000000000) := k 9 17 0x9691f3a429a868de1021028480eea69160a628d3324d2b086a660409d24581288129c7b08f894b0606520a30812116199d2252519269d84a424d4f22c0c29492d4cc1272664ec770ca12621d3514a94829874849d4907b10e748c22764cc711dc56c9d91e9689482884b8ee99a5e8689d929149252058539292a992f56c948ee16756ca1424234149322bb83b8ad64c5324c142398408ee51a669589489497324c24cb59160a50b58a6748499463b8ad4cd3136c07747c4aca5a9e4ccd508114f2823b94a1631bca58468184772954110d4cc23e6aa12978252b28ea2ca1295947528a0b8256b28ea2783080a60aad62a830843dd31d5650a78de43d2b0989531d521050ad609a53c6f47c9308107106f04522c4f06f0247704928a28249c8fa1a4848505314f03784a3b8e22a49329448457c6f1334bc8f9567482583789e81ba524ad651dc256c290a5140c21c52d038a22a924b477142a2829d651d41bc7490d2147b04859b2123089988f1331874ac90a9e3789482b81d5651dc2663795a95a1e498005095454ac2ae37a4e46812b55d4f1dc0531dd3343ca536c12c57ca18a61aa0a149d3128ab58298988988a2a1e9584f42957d4c51f5ac8b14924e16903d881614a2892a49214ac0ad54d1f24e9ea1210907b28a93a56485414141344983b86712610f24c42a86378214a90ee0d21062289592f1dc548c21221dc1dc2184f53c8b5041470851254925a95856473077112a488347d0910912d20ca721d0b
private lemma k_H2_119 : ClosedState 0 238 (0x250014800000100000000000000000000, 0xa80e82aa980040000000000000000000) := k 6 11 0x43c06f4f498a4e46845c6f24c01ea4e2a43129211349c8fad29e89e81bc311d5310459269a9020a3916898a3a3e45cf1
private lemma k_H2_120 : ClosedState 0 238 (0x50014800000100000000000000000000, 0x2a80e82aa980040000000000000000000) := k 9 17 0x94822d5b36c4b53352425222d5b0aea6a25a4a55b4ec24e6da6698805e1b88b54c20a525092047888488b4a40af14c849b699a5612b27649a3e02e9023a80ba398672345508d2a41d233894a5a05509319c3a4398feb180f6479b696a4a21e1452668782047349cdb25e0bda9e49cdb25e9289592924a9e820aa99022ad1f424531270949693a4810e92ac0f69480f6219b60fe82902125414ab58c4bc43ca38a792736c2dab9a5e9589284ac94ae62a8a94f42ad1f42424c0aa5289e25655c3d9b6968de24a063204214ab0f45480825285d0f442b0e01d45d0f4494a290a408ab4241ec55a5a5381cc0ec31857204498aa2941041029391f1540488aa9e82554c53d454940a6104a50125174810d22a8408dac0802949d20a28aaa78a382148111ea7a4a29e65d2721e6d80aa515734f42a640840a1e9592501ec4245f12e408ab54d1f4148b42c0eeb1804a0e4772ac498ce05fc931d41dd6315403904a3b95623e498ce9282ac78ac61563c46707886d8ea1563c5631544bc0408ea52aae49d8713d5d4674942ad411bc43c42d27013155d6157cab0553c53307f0b0aca2164f55728eaf8558f147d250215b142c9985588f55ca3a82458a3851c755945551f04152f5cc23403d1ecbca96a9a3e9e823455a4e4bd4109327a27a4789e9569ca128982e82e80858bab5a929ea8a12510b4f45d4a47313d1253028991e06f4bcf104789d9536853d0a28ce1d4494a48da8289d93d161414410830ea08f1d5a1022c671550502da7a8989e09b4244584f5490b49494f53b15c4ac418550ce07a538c606720a1a8f62e9020ba0f425e0ce2a89e4089282a84952b13c0e21d44f0ba3b892902979e252823e256aa8aa053605250cc4e40e63781791e9e8ba0aa09e86eb78e60a586eb7a4a47d0524d17
private lemma k_H2_121 : ClosedState 0 238 (0x250014800000400000000000000000000, 0xa80e82aa980140000000000000000000) := k 8 13 0x1dc4589ea5685893a2e12136c26c18c5689b0c48b0aca424f51754c10626c310611dc4ac27a9388794f4ad0b037a4e28e96a2ea28ca1471b69990f08b8bca8e9084cd4721e98a2609321c0c29ca2e8f82263dab611321d474acf110b24207749c21616c590968b241841824ea78ee308a919442c189029081415d4b48ba9380b23b865102dca42032b36a3a5a8ba7a25649c22e378938fe9e88b85e5470328596e53d1dc072af9069093944c03f1dc1748951c13957d3d45c45d3347cd5
private lemma k_H2_122 : ClosedState 0 238 (0x2050014800000400000000000000000000, 0x2a80e82aa980140000000000000000000) := k 9 16 0x44c90a2e0590c69495a14b45c8314e08985e13c7b0491bc1bc2351709e4081c4122a18f617826d6f0249362ad632663784f18c106339529d82788703d9221121d4610e23183085d2a421cdb4b40ea3381743d8a6046b1a208e20a79b62a8a7a62328751840131bc652a4296869220ba44c0de1c5331b6328ab22428e10d51d2522e2981e855063152488388fe379062b40a6328598c24d92606711221c8112d32a0fe25a4b8874a419c19c3725202c8a61144f1b64b8872040ab22d5122455022c4988212517c871ec023024410930e4228ce067226208db06d97519c2829092f4b49700cade438339363880b6949513545591210e0209263387b1940e219d65038876caa1a3a83d86720461027a4188b1bc06a408f6278978388c222c870531166d9220c208119c650290ce13d22c651122e9523b81ad634b28ea92822d25242a9820a3b872a280fe2982e88b49cb78ee26c53853c5307f06a07f58c7117d25a488a91dc4d8a70ec47c23e45ac65444900e57d2d23b8a72050d12112f2262e81dc6121cd507710513b23eb192d4bc21c4951f07c1c41dc6119d2246f2ac85
private lemma k_H2_123 : ClosedState 0 238 (0x50014800000400000000000000000000, 0x22a80e82aa980140000000000000000000) := k 9 14 0xa2a1a37829e2988b24d2b0590298f64589987b126d2a760b5a7653d2903ba5293824d0d05452d4349582b2238e20362d8a622c7709593114cad4ccdb12116f0f1102b1ab625e2421062b87b35440a7a139484a5a3e06b08313c8fa5e8684bc78a7243421a41423aa61271bc2396624d5b047d4b21c58d2f4a41695141952d5bc116244b349c1263fa969e829893286a3a5627225a1123385792d15f25a3781bc5b15cd51029e85c4aea5e868b089e8d695a668b84888f821c48a3e1f8565250ea429020ca0b20b22a4531164886d8e20f611422e14c19c6f47c3f2048304ac8f9269a847c5b1269e8a1855116055a3ebc88faa29e9416e44848522406f23448a7602a8de22e4389147c3f0999e255c066929172a68f92659858c7890207b58d170336b18728f85dcaf9029e857d5703b1473c49312f23e55a660f615d1714c0e21ed1f09ca3e2aeba8aa19c25e1fd5724ea0817443d0d36c4bc8f95699851d1f2768b8c212114725eb188614755c1e2308788eaba9511546f01490d00042f1ec65047082428c20f614c9104506aabe43c2f2248b1dd13
private lemma k_H2_124 : ClosedState 0 238 (0x8050014800001000000000000000000000, 0xa80e82aa980540000000000000000000) := k 6 10 0x1b642c8b044a5610d262978ba5780ca2e83795a9584ac9690a74814c8b44c14ca324c1121122e9aa0949122445d0105651348507c4e496885a3e84839853aae4590e25e514948126a29351942622e88d3545948522c81
private lemma k_H2_125 : ClosedState 0 238 (0x50014800001000000000000000000000, 0x80a80e82aa980540000000000000000000) := k 9 16 0x4f447c9e8de12f4f45708f1160ee20c630f11455546f2042422e92612f1ac2bc3786317415c27a358de408a389486310a8f92d21c1254f45d24d2b13d06b25e3789d8ae06d19c2d82786b1bc2b9020ba49a660960ce08b0ae2e8d21dd3b06a9121531348b47c1253a409586314c1f22d8d1348503b11f1bc4c57311f52c0de4ccd51412f292a7a06f35420455419d332126a92948441095aca23e428204428ce22d253a42424784846524aab80829292b5944a57353cdb24c5e4928a78251bc4948f88a0770672126aa3e14511445cd54b45d11f04a5681dc39028ae0a5a20839837926c688488f8a2245791348521c23e4484ad5723e7488704191606f4bc4f14b0ee1214955725e748ca04391e245251b4ab0ab89a0498ca1dc53a7a2e8db0db0d221c0dc3988758c4948baea2620d45686d8e621d7701b8ca0d41069783b91747d6311f22c2719c4a44a51f4248d42c0d51753d05655f2d29e902022c5d3553d4ac0d553d0b028e9aa7a3a54310b4ac8713314151c2164cd47032a7a3a5c320c9348429c0449aa37a8e498484d542d1f040823411a9392d175451940afac25a52723e2e82e90e08f11aba899916409aa9ea2e81845c214174612445190e23e4981845d1020ca10a1dd572064688b91f24c51842d252561254f499aae2069385688591724c44a3ec380348691214122e3086f1743685948108b9021024986a91a9e84991232814c30a7a1aaea33828e6aaae16155c8b8ce28e21619c811562f8484aba060a9aae49899a06bf8fe0ca0f117456883032a965555926a928498ab4cd1f10b24e24a49c65045c428ca349032048f22c042c6f2ac2054722eb290a0ab49413969c67286a58998d524aaa82248b0651042ac6b5cd1f42513
private lemma k_H2_126 : ClosedState 0 238 (0x50014800000000000000000000000000, 0xa80e82aa981540000000000000000000) := k 9 16 0x9692952423c388a89029883c473135212408910811e2ad836d354a412607124c5336d334ac2042564cd5324d1f05310f24c1ec3981260b455494f11641210848b3a424e8282ea4689208489aaa8aa23e24ea0a0a9e8266aa90a90823e5589322d3522447c07722c4ccc6aaa3a9210554e4094262554b0b423a847c93595253c40af8deab92f4cc1dc26aaf95322d1f2ac710b08498ce298428789a74cc8b0931331212c29e8ce0aca3e268262a5a3e4991692857c49412448a7aa9a3e849020ab17d2a65852514c2ac0aa5588f49419c40a66378878a9a3e848d289808b24d531cc24249d3d12124e8991e06d10411f1250914e828552ac0c614c8d1360ee19c84844d095bc0ca25d2554c8f00deb790e92a5223e1bcab1a421422c9313603784983a43a4a9481bc8988225e50ca590e558e212524c0529291e0928ca1449322c4f429c75109116828921160848820dc45a0a4987a16319c10484aa209b1272be0f90f54c484929562682d8ea429020871023784f4a0a0a0810cc048a60e61b62680a80cc5302a4092645aa608f0a712e8f92f0cc4ac0fc6508b55c9790e559228584a46f0478e64a50b08f44c57c5ac2528f9131c42122129e9131248912c24a789291bc8d073024ab29e289882052d1f50c8b21c0f44146d073104438d201ea12398f12240cc9124c0330968f8fe43c4842ca3faa6058d4b14c7f1e28f89a24a4284f51312525246804110ee785ea59261631bca719c10a5f4a9a5611a52c94a3e849028b845c5304690f1fc09307c0321c8b10f04963444d511174f410f24d134d56112722e12110b53c538de043a5a49d3d45d6f0510879b63d91754c8f0890e213944c28e9ea3e4b46503d86208f916baa6206296828e8fa7a4848911f1554c405205b574495d521204753c503
private lemma k_H2_127 : ClosedState 0 238 (0x8050016000200000000000000000000000, 0xa80e8aaa000000000000000000000000) := k 9 16 0x2dc818a612924c6f135149027c9d22c68a8e048c7b12630851274114b15452d1650a60de424a10750de58a5229228e96a368684d5232360a48eaad82ae8193a0aa1d55b21691885a3628a948de0962745680b1054118ee1845103ba46ac8aa123252d58ca45a6204b89f1d45296a0ea0ee154b11520498c23a827c751a4b51a298857827d5104522cb10488ba52a1a5f808e99a4e14a16c37851084ab625a999420a6568ee13a109274266579524485347f0f650816a408852740de4e81e94a4485a825edbb0a948288534814b5332847706f2121422955b0a3544832dc16e9984cc530de05792d14c49a66508ee4f83d8448498c20a449c5d0e25281dcad90b244122568b124c4f96a344bf4ac0ecaa855056d652149d16213a11e2fd2309f08e53d2712308b2dc5fab60ee4ec2fd2b0d14bd5104b84b9423449d4cd3914d27614a1051d4d101849d1dcb554416a5e4d151c14725c5b94208d8ee17c972b5334c45842b44193a262458d107705aa364ac93206a884e8868f62360710f64e85849346c77049a362f92e2dd334d513
private lemma k_H2_128 : ClosedState 0 238 (0x50016000200000000000000000000000, 0x80a80e8aaa000000000000000000000000) := k 9 19 0x848568ab46c30e29eb394746c27213e8688f0c2839ac62a8674f42ea2aab60494f498aa289812e23c23d794c49a929544a3a36ab8ee1222c4948294589221d49e92542c14a42d0d46d2d06f21a0de544a3a56091962a8a62053a46494162ae9574a40a1294a751c29533434f311b0a383c5674f52329d032bc344988528a30b50284811065aada06f285454a4a3a5609d23c10a5289f09d13ec284e89f564770530368855e420442a9a0de4eae650a265b846cb31310bea624f49d0409d220a0bf8ca4e8ab5bd6729e0752de9e8d1a9e0218de4eab698a4603e06920410ebf96302984b122408870ec2b8de0a61ec3a48527c9d12542410ac383789f274848b0860d5f5240851bc4f93aa782d53127aa6b1a01f20c08ec5b0e48d630948fe27c27c21ab19234bcb5876cdace04e828c53106b290a4b58701bd7d2755f4ad0b0585674f4909e653819d472b614925c1d422c52c9755d310a908b1520972440996a4382261d8418ca3b94a2c212212c5789258a8e8d85a820d1b2b410e56814e2956311b54c830c6328a783386358c3b1dc4342361d88684891b58c6559d2d42cbf02f9060282af8d6448a3906b289994713d13d5644f58555c7714727a02fabe2683f8d21b4a904354d2822889284f952a3837ab6c0829aae50a2614744cf32dd27
private lemma k_H2_129 : ClosedState 0 238 (0x50016000800000000000000000000000, 0xa80e8aaa200000000000000000000000) := k 9 17 0x2368689ba5a8584844ad2d42cad024e08ad696811b43495aae3b92d51c12685a7a5882821dc43c9351d0b14e24a43c46c4989393122645a16099124a72b421a4951b086b2285824e8980b210f68c5b51c4b26453aae3b842d3f21e499624b81364887995b75d3709112725e2da360910c69b93112512b26ea892946c4bc9b84a53104baa29ba1e05b3c44c490aa289aae3b87982b8f117412d46c3b2640574dc5343a4b1aa695a1e12b0f639a261131734c53510f4b41ed2146d5112104aade0ea2b42862c8955bcaeada16d2622e8ad4fd1b0730308ba14d3f02e8fa838b292d0c20c22c47d0f21372563c94a7481746108db06ab855c7312eb9a628780ca2e8fa0ba3ca12949260b30c69390f021c611a2989291d43f824e9290946c0f6b28fa24426498825c7b09f3a5291d405a418fe3481f42983a8d21e52924a2620b28ea254694a49592552412e87ae64989882d2594751263291b4dc94a5a85812920d49049d491a44a52d4fd0b024e495494a46941ca72d40990c626d472c421a52815c54c692d493091a1a4dc4dc2b69b90d4b41e25a8d14ac0e68692b48d5104584d88b1d44a96a94962878097b6e4ba1e9882d47302b9121dd574ac43c95a6e0b0a4e86937256a389289288a0f65689892b2c424aa9895a1e49a528d95e05d4ac4c4949623cc1141095e44b4944ac0ce9292b51cb146c5b42dab48824a487826434ace4ac3523382090e27c08754c531062d812e22c87132208d23584945a8b658a1606311625c0f627c650653c52742ca74b4a9
private lemma k_H2_130 : ClosedState 0 238 (0x50016000000000000000000000000000, 0xa80e8aaaa00000000000000000000000) := k 9 16 0x81825c7b07727d0f081884840a4a83a8e5384dc8393e14d24abf90729d0b03093603b8ce8393e20e5380b51dc9701e62a89e9789aa3626c8f43c48c24d3507743446c8680da2f9261dd2510f21abca8e42d0728c44c51844c7727c1475153702289e25a12d4cc7b25c9b09593325a2d844d5725a3b93e8793a25649c14e27aa3a5e46d031590d60958ea0d47b26c11e98811e3c8994b41dd1b4dc0ce4da56a8826c8f21a0771461ca6ea3a1e5796209d2563cca72cc3cc43c1368791b1dc20e9283d83c88351c9e8ba1f4a111b039a1e1168da6623608b55c77544b50ac86b13608f1e4448955444dd4743caf2c4b70449620990434891a23ba3604da8e9ba0658a5e12b2621351ec42d2b03ba62949264f84789b05a889829a569992626e4c50b27cad09491e048c4f51c8f26c0ee4c5130f149c2564993b4cc0271dc4da6e0c38ee3ea5694824d2942c9f2c44344346b23608f1ac04126c4792a2947904ac6d0d24a9529488d81bd370848a695a524489b868848c7b26d3303a96a9496257a1e0854a427c2f24848542cad10f24e27a4dd2105e4994d414a4da424783f88193628c55c48493a064f82264faae4b8ee58a0e03d8f287851c5d10f1e48f04ca1e46c22643c7f01fc73106229320f21f48f116ab8ee14a0aa09f155571dc2541654243ea560fa9ba1e46c215074a4892dc4dc5a85a82c93309f2cd571dc4dc0569e2b3a7a0660ae4d87b4dd231670a7a8e98899a6e26e90812222c909313c4ad16a85a4e81812e2ca32830956a18a1af29480c242a528584f50304d52306551d034841031ad370338d22a52949c10a94a16568ab853c9aa460a554423d47485032c4252959492dd0729ccd
private lemma k_H2_131 : ClosedState 0 238 (0x20050014000800000000000000000000000, 0xa80eaaaa000000000000000000000000) := k 8 13 0x9112e788908179165ab08b8c23458b4f43453121a9790f2ec25c4e42ae9092551cb50a38868295474855745cbb117092a2e4ad6542c9302ad3f1fc8d84c4b5925264554aba2e4b850c242a693546c2650f24c2645e4909261cc89056ca51569f8971fccd046c7f1550ad8fe46d7524d3f11b27e02c92e3351b24d3524a0f69c96a14d2628d81b51b02e879094308ee4b828e9a92f2628d846c830e68788d8555252ad3f1fc4944d41654d51b49579125484892a44e44e4baaae236a38468ababe122558b31626880ca1ec3f92e21d3503288f185392d416319d211472628da4a2d20b12e2498911aa9c8554978244f14e56310d172ed1f
private lemma k_H2_132 : ClosedState 0 238 (0x2050014000800000000000000000000000, 0x200a80eaaaa000000000000000000000000) := k 9 17 0xb903691a06d124ad125244bb05ca2e4a4b517708ba1a4881b80168db162f94604ba369292f0a743cbb1dc19a5050d14529a8d833e9f94b4dc9ea521461768ba4a4ac25c5a80fa949634fc879461632369290f2ed4909703712e8b80fa98a5287ae64988d84dc9304ca6e8d92e0a08b64d89f92e2824344c53710d4bd1b0aa8a705b0d24da6e8795222e04bb3e52c9310f2364d88d9669b92b2d406e26d3712e09b4dc4b912052aee9b8971d427e46d3721e4981b826e8db162f8ee5188d82a452a1a4f55314504b8b628e3b82444d0eebf94343458d3d4bc87976968bd814a4494e49563050d1758c4304a4b51a22d8930a4a5212f59d3d262b180c21d4b54a56f5440d21d438a8e54c1d44486e2ee09a08c2943b51c870a70a70f648893001a3fb164a4890a3a2e14e27c770f648807f7041551c9308c29c8b86e0a51949781a87625e50d871a319c8758c0ea5a86892f094926a194d21d6f4b412221a5ac972640499665aada24a9890e0bb59c17696a8eb185d8535294bc1c52ed674c54f46c09920c9b8bb5443356300b23092620cb514917551c1aac0a865da5a13729c4dcb54a50f07f11704ba2e4883c56d0796440c60ec7f05325d210974b4b50c98d1ac63f897334934fd1f
private lemma k_H2_133 : ClosedState 0 238 (0x200050014000800000000000000000000000, 0x220a80eaaaa000000000000000000000000) := k 9 17 0x15ea2821c1b95e8b8334514af45c1251bcaf4fd2b05aa2e02cc5b33457a2e95828c57a7e9892614a4d426a4c92e13512e2ccd1135264cd05b018467c594fca3a5225296ada53cb505a85aa524d5570cd0b21b5472bc10e4c80e4ad2445e451d25026b1214d4c4979660b63da9e548a6817d655b34fc97a524b405b18434a524b4870548c212d67c97a524954f08709bade3083daa6b196a06720c2944a4f10439e24c8a78732d5572bc7f16d052a4a4882549714a2b4cd036a92021cf120c3da9e3782c8931564c95e25a25241826ab1929595252a48947c14d4dc94b02095906a39220a516c08a9690612b25a3ba5205b1323e854d654951f2a44c41153f15109351c991250a788f49495a8e8b95e13747c92847d2924aa78a8845d2b05947d2d024c5906129a4a87547d295b4b52c4028add8eea79674bc4b51751c0b694aa3a5214a9684382448711eb385908704387e3a84bca490e489665a89a9a28f83a86f02a2b395753c6f08d3452f1230ea87a622de51c292a3a5a0baa8eb1a6a03094a2b5494c428a53d4114f4b414aa484389088f24d410afb3a0909221543f2cd2d56c0ad1dc59a9214523caf4a517494bb
private lemma k_H2_134 : ClosedState 0 238 (0x4050014000800000000000000000000000, 0x2220a80eaaaa000000000000000000000000) := k 8 15 0x1220a529d230a795e15ea2887a5a4acb10519364ac1065484989792d14f2e6bd92b26caf2c409122453a5a0a2a4a43caf054c6329458a5a978504a4a4a2f608743cb1a9e96a2e5da8e0a315e0fe2bc891629f8224a50972a44b4bb15d04fc969361ed632a6a784dae657a2e1362a4ae8528589522bc5da2e14f26e4d8a3a460772a45dad653a1e11258ca180ea23489162bd8bb296a382ec77067089176b99532bca54bc28c1bc4bc9faae544af4ad2903f94a27e25e43c7b25c0a9a2e2a6264ab4fc7f0398d6879520930971fd3506b524cd0aba5a14e9a94900a54f22eab93f4ac5595e0b4aca9a8468b19435f419d734a4918ac8488338c25283289a94756494952026ab24a54728658a5a05d22426a5243f15e5282bca50308892945ca9e37850d2d0914d4d154427c0eeb594329d0f2ed1f
private lemma k_H2_135 : ClosedState 0 238 (0x50014000800000000000000000000000, 0x2260a80eaaaa000000000000000000000000) := k 9 17 0x9a12609aa896a58a5a07524c08d1632ee5a94f4fcce9262247d0518b209356c6b0350c62a4152348931f49b29d2909b15b057af2a394e1320bb55c772c414e51c5496204d95e53976918548a394e14e5da5a0cd29e4982945685daae3b89317b0972ec4d95e53a529880b25a8d11cc1cc9301fcb514e3982d47320d6b0a38588fa09112d554ba9324987356c5b0c79835649181ccb515e96853ca69572d5290af4c414e24cb50692a40790e64394e02f164b52bd7b1ec1220911621cab24f82ce27c431dc0448ba1a4770c6a384a55b21caf0d54b4a71570b90871d448aa22a65d454d594b4b52ed1f05792620c53853caf25a09350d6329625a02d4910f652851c472fe499e251563056843821c5888a579523448f5ed5b2ec25c16a218d20b525c5d92612609b16c5d91e57a520530fe4984984d9621530a756c7b55caf01658f2bc1620b25691e968a98978b4a5257856cb34b5571230ad2b696a965da7a08936e11ab581e25a80f952ad8b6398348870a99591cd3f25c4bc12129d395ec252a48235391734f57b55c2729789793d55c4bc9083552d14725e94aae0960ad5b4ac8e69fab62d95e27a0e248d3915315951c18b5c5532469e81aa48ad69ca5a097a522aa54d3d16b4e4af04e4f12c412c1aaa494754c974b55712f165292218b4959017aea5654925e96867c6b096a52565474842d42941623a87121c382308588ee489e20194a513e438935b4b2a529cac65da3e03989b5ac6b0bba52a5811f2d45b1290f116b1ad1f1cc4da7e3f81365aa5a0972245e49301a4a72d52d4a50f4dc2ee5b46aa7223e2c53d13d14e11a24c2b4a390e8f82d87f2cd294ad17
private lemma k_H2_136 : ClosedState 0 238 (0x50014400000000000000000000000000, 0xa80eaaaa800000000000000000000000) := k 9 17 0x11a8b94e02eaae45c8594e548a3095a2e0fe0792743f82429393a24c9f40c2721ac9d45c89a3e1294dc1211352729d0b2d425a4e51f0af91744c45c9710b29c9d0a6949284a334405ca9e59a5e42c0de2744fa8625225aac813a3b82e95eb39434bc5194e8784a49f0286c79411bd2f29c10e2341741342090e5485394a9795e14713ea18262acab625a97807a3bab65194e87a1a07707759ca7a1609f059d271dca71365284386b2740b3124af2e5174f42ee8b82445ca1604894e224a51728b8ba06527c20653d471434d41dd3926287896a1621e0379522453528e96a1a096096a78989356444c49cafa2622b69ca1e2622a433aaab3885814e5289d4b5174f48717712312355c29454a5a1e259cbd82157b4b413c0348755d0b057ca51bc40a2e53825c4f10e25a4cd0d0bb95f2951727c29c9e82e48d11ea78918a50a38ee5c8ba17213a968f121caf4bc0652d49f025caf8ce4b425c46882b58b185d5e50b0528b94f51723690a3e13516a4e8a304bd5724e17349cab8ce26a4c4ab93904486d2e4528194b32d46712f2ae49c4358c0d63b84887123c5988793d2249d47c9f44cbb
private lemma k_H2_137 : ClosedState 0 238 (0x50014040000000000000000000000000, 0xa80eaeaa800000000000000000000000) := k 9 20 0x85849d3d40c0102558b63f8cea681dc6742c2d48ba068f8ab85150b13710d4a45892612642d1f45c970a28f220605714c4108b22e388469528f80c48aa3c8a945c86a3e3f95e15a28c1a22d43b22e8d82623a9794d48680a612a3e8d84a50d0ba8ce27245a3e11f4e423d754f51725c28aba8949334341e285a261561173c416c21a1a08b0de5288d19c244852240ec19406f1942c94a408ce59849d4f14f44c8b90d23d1f10d43c9f023d5b26206d22438a3e4982251707504b912aba3e4c48d012c971dc48411a8ba9e478868530710eaa79365888693d0788ee13e22c3c42fa5cc5d0e21d8258e63b91201241d90e2354f1bcb347ca52bcbb049a560fe4ac5742a458aca99a5227e4cc544bc84ab0209555d594d42ae4fd4f4a51f025cad14a0955340258761ac4192ac09274d428e4188b4a44d50d2240baaae4189a9292ac26a4a4ab56d7d022d7712e9493113f32a9aae6498484b52c51f012a48d0d2429f89a94747c931212c53746c13324d370478953c44cd3747c4fc9c85a5812ca33aa2857ada9581631cd3f1fc4ba6e9488f933147095162498bb5143022ec9350426e9f95d040889294654956045045296553d2943406b4dc7313609495947dab22c11f5bc8f11f54d750448e611f1362d89723caf4f42c4112ac93913f272b681f4b11520c227e4dc895f45f5955551f1274f52145c24c20cbfae629212a4a491ab64d89493304f2daad891816d29176a791e8685182b6478d69369492612658a6e0ca56c2d84a51b22458823c4cab621a5ac4a51b22426e4fc27c4b8aab58ad8b63f8e610601e16c4fc5a8995ac6b04a5c118426a94b2a8d92615a0932b4588ee0ca11e8d8d65da3e878908ab8aa0a555c770aba2e28e8797621e07343d6b0850aa25c2653f2ac1dc2a632a4e4581fc45a7e28e8d90f24c29446c22d3d21abc826ab59169091226a45c12e689172b45a9760fa0f2528b52c51f44cb7
private lemma k_H2_138 : ClosedState 0 238 (0x50014000000000000000000000000000, 0xa80eaeea800000000000000000000000) := k 9 16 0x53a5a096a0653819c85a4e4fa3e05507719d3d04dcab19c1341346742d1f026e2da4e8980445c88a2ca3a91f45c9704ba7a02347909e2f8b940d1f00be3aa7a81898a169394e4e85241dd2542ca3086a5e26246c4e54744c2a63589a93944c4c4b147c44c2cc89a7a0754f42065555927a5252d17d4e51f11f4cd1708f8d620428e139622761022c52d0a39029a83a8ba93550c13a284551031232b44d90ea7a620adab256825a4c59957cb147d0f23c1023a82a93a10225a278b142c9981564090e13a2e51704958b5644d453c44a5a2e299a5e2c50d07703b93a2846709113527aa895757d1347c11e9884b4a190e8f84c55f0afa3e4bd5144d0f27c4f42ce9293d42c0a62e4ab0ab13a4385d052455a5a4e559011e408ab5bd2d2729784ea7a818ac85a5350c58569689a9714cd2f4351f0810228752041d49f1ac1ac2444f569292408b491a97823c570b18862746f21d17040a4612304a42a8a28615c2044393a2852d08184f8d64e85c89d21c56ca34c40561055947d0f29cbb1170478aa1b45d08f88da4a8990a11f22e438494a1125215132b41b43096216204d8f21f4b14b458d3511f04b88f47c23e4989b4dd2d0a5a5a162a385da3e92a2e30a27c4188b91f49407d12a32a3e9aa262260fe22c5da3e2264dd39004e398610fa58a3e96a1e5a82ed1312d12614224c53a1a44d370a113125a58848d5b29d0f28cb7
private theorem closed_H2 : ClosedState 0 238 (0x50014000000000000000000000000000, 0xa806800a000000000000000000000000) :=
  (br 101 (br 81 (br 115 k_H2_0 (br 95 k_H2_1 (br 107 k_H2_2 (br 131 k_H2_3 k_H2_4)))) (br 84 (br 85 k_H2_5 (br 86 (br 120 k_H2_6 (br 141 k_H2_7 k_H2_8)) (br 87 k_H2_9 (br 88 (br 74 k_H2_10 (br 130 k_H2_11 k_H2_12)) (br 89 k_H2_13 (br 91 k_H2_14 (br 93 k_H2_15 k_H2_16))))))) (br 87 (br 109 k_H2_17 (br 121 k_H2_18 (br 129 k_H2_19 (br 131 k_H2_20 k_H2_21)))) (br 93 (br 70 k_H2_22 (br 72 k_H2_23 (br 80 k_H2_24 (br 88 k_H2_25 (br 82 (br 48 k_H2_26 k_H2_27) k_H2_28))))) (br 102 (br 89 k_H2_29 (br 91 k_H2_30 (br 85 k_H2_31 (br 86 k_H2_32 k_H2_33)))) (br 105 (br 89 k_H2_34 (br 88 k_H2_35 k_H2_36)) k_H2_37)))))) (br 115 (br 103 (br 129 k_H2_38 (br 141 k_H2_39 k_H2_40)) (br 95 (br 121 k_H2_41 k_H2_42) (br 102 (br 83 k_H2_43 k_H2_44) k_H2_45))) (br 103 (br 105 (br 92 k_H2_46 (br 106 k_H2_47 (br 78 k_H2_48 (br 88 k_H2_49 k_H2_50)))) (br 107 (br 78 (br 91 k_H2_51 k_H2_52) (br 84 k_H2_53 k_H2_54)) (br 109 (br 137 k_H2_55 (br 129 k_H2_56 (br 133 k_H2_57 (br 135 k_H2_58 k_H2_59)))) (br 131 (br 137 k_H2_60 (br 129 k_H2_61 k_H2_62)) (br 129 (br 137 (br 92 k_H2_63 (br 90 k_H2_64 k_H2_65)) (br 143 (br 156 k_H2_66 (br 158 k_H2_67 (br 144 k_H2_68 (br 150 k_H2_69 k_H2_70)))) k_H2_71)) (br 133 (br 64 k_H2_72 (br 55 (br 190 k_H2_73 k_H2_74) (br 46 k_H2_75 (br 28 k_H2_76 (br 172 k_H2_77 k_H2_78))))) (br 137 k_H2_79 k_H2_80))))))) (br 105 (br 107 (br 92 (br 78 k_H2_81 k_H2_82) (br 78 k_H2_83 k_H2_84)) (br 87 (br 129 k_H2_85 (br 109 k_H2_86 (br 121 k_H2_87 (br 131 k_H2_88 k_H2_89)))) (br 95 (br 150 k_H2_90 (br 73 k_H2_91 k_H2_92)) (br 131 (br 91 k_H2_93 k_H2_94) (br 135 (br 91 k_H2_95 (br 71 k_H2_96 (br 83 k_H2_97 k_H2_98))) (br 139 (br 129 k_H2_99 (br 137 k_H2_100 k_H2_101)) k_H2_102)))))) (br 107 (br 95 k_H2_103 (br 91 (br 131 k_H2_104 (br 121 k_H2_105 (br 137 (br 93 k_H2_106 k_H2_107) k_H2_108))) (br 92 (br 75 k_H2_109 (br 78 k_H2_110 (br 81 k_H2_111 (br 84 k_H2_112 (br 93 k_H2_113 k_H2_114))))) (br 78 (br 137 k_H2_115 (br 139 k_H2_116 (br 129 k_H2_117 k_H2_118))) (br 80 (br 129 k_H2_119 k_H2_120) (br 82 (br 129 k_H2_121 (br 133 k_H2_122 k_H2_123)) (br 84 (br 135 k_H2_124 k_H2_125) k_H2_126))))))) (br 109 (br 93 (br 135 k_H2_127 k_H2_128) (br 95 k_H2_129 k_H2_130)) (br 95 (br 137 k_H2_131 (br 133 k_H2_132 (br 141 k_H2_133 (br 134 k_H2_134 k_H2_135)))) (br 106 k_H2_136 (br 102 k_H2_137 k_H2_138)))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c hcent he0 he1 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false), (113, false), (124, true), (97, false), (99, false)] closed_H2 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H3_R1_H2.result

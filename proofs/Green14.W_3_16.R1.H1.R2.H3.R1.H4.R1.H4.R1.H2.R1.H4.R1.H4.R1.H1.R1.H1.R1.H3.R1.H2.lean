import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xede9e8e7e5dfdddcb4aeaca1948e8c8a88868482807f7e7c7b7a787674726f6e6c6864614e47372f2115130b0905020100ebe30703110f0d0c19d1ecdbd506ead3e60a04e108d92bcd2dd71dde2523173327e2bbe0cfbf0ec51f16c91abd181bc3e4cbc1d8c7d62910281e203512c8144131a5b1da2a39d4ad3f3bd23d22984c321c242ece2c66b726b8b9ca6058d0385c75a04bcc469cbe43c03a9196a63cafc4b59348c6b6b33445694dc2529f9790b2a9a395999d6b304f65a4365073a24471a8598fab5456bc49673e5d5f518540778757aaa75a92ba9b795355b05e4a6d709a635b9e8b428981628d836a7d

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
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
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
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
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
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
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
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
    (hk : reject3 e 238 g 4 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000400000400008004010000000000000000000000001, 0x400110400101455d5549041000000000000000000000000) :=
(br 72
(k 8 17 0x132de3cb65e99decc15bc196e930d87903f795fae55103d3a2b24f0436ce122b89456070bf9bc4512ffaec853d96c20849ecb68f9300b08b7c264fcc5ff1f04c9a852a42736df174126d5bc896f2e214252e47f103027d88edecc6b208447cfe0440c5b1cb48da8201aef740701dbb3916453d01e03a913412036700a4bcb03ff23836099c67090bb14076e45add060302dcc034188ef8e7030281c45b156f82091a80c22ce7f0b8fa88667509a670251edcb7dd0508cb8f639addba12351ba3)
(br 198
(k 9 24 0x124d5b8b763854ce05000ae48d6e26dfed3384e2807e80f6fda1da0f6e7a0f91c283b4e8540b8a3ffae84706fa6f884fb5e2d4d613ca5788d6e1301a010aa8c260576abe14420d91f2214717e6766c2db81a05417d3b4ceb7c5bb16eaf05ff762b8533976af07fe7ff5bef8df7d23046faa36eadc1405c51f42dc14d2fa6785728f58b964d1fd826a30cc26bd119a4af098aa3c9a09e2848471f0985d3323c26d72e83f4a35b8fedf4460cdb707029dcccaa3ed788c9a360dabc5f30a0481234804270afa7a004fac5092bca35b8519a697d111460e2362dbb3817cbeabe0ecc0340a125d856286e27fccb09f6e88ffec518a12104245f269028548c571047c10adc4c54d27afa6584ebc1ac25f796a4df068fa1d050a803c561506092382fd690d0e306c10491e71330a82b746e84b142a224a049e95e0eebe158a56a204905ba051da00ac4ed1fdc284df57ac11e612025f55e3fbe0e79b7cac209477cf402842c5410abedd812dd0284506054038a5191d0ac509d9a6df48c15f3a9b4b8ec045aab8f5be220edd02b3cf9be01aa2b30b10976cf5ef631c1159c28688783f44c13395b37666057d10abb7d5eabc053eabd46dc09812664702beaf48c579442c8f289721d092a9a4b622016703)
(br 156
(k 8 20 0x2452ebb23d9be94603099beae80202bd46d9d7a91b307d33dfb6b2c9abdbb176760aa59056219d76761507e8987b05070a08dbb5eb7f956e1e00d229049596b1bb05ff4516682b13587bc795f44204feaffdf53e4765ac5ba1e365d82ec0504d21ef17d02cd382cf0a06c3cfa913944c213eeb8825ffa90671b6baedbe1e9a120856d5dc1f287d47e65482fd014164f658d84cdac18502cfa3e998142620d183c11b704c074d79efa4425445100d02c047c0a00a659d76d70f518d81667df00bdf098757a3e2142b9bd82884b3839089b9041ffbb1e2ce6d28e0a45464d04c66016091d364ddf0da1ef1b703)
(br 144
(br 88
(k 6 10 0x5887a47672d48eb10901a0c41518547a19c8e8328c5ff5da9071d40aa3035dcf806832fc1f1a80c22cf469151)
(br 84
(k 7 15 0x244241d6ea163a8684952e51326cae03489e4094db7c2c37f6fc34396f9199c58060342a07279a4aee5418d43c4c00dce470f51a9884fe0278e0b06d4b4a4424441ae0e030d05c591c3619c268edc1c56e15038789822715b91ca9a3728480f130348e1109ed73)
(br 218
(k 6 11 0x146c548eaae916e50901846034f4d8ba09602ba91048d45d85e5831e3ca1f6f83e471470adf1aa4794cc234894766e6139f)
(br 60
(k 7 13 0x2442a1b2388b27b39aa0c3902806ec354884f8b4b8543c5ff20eed743e0316227f55c3e0e924e63f80a08e66f8062f8c1c0a3d28c3e0fe8f576519181ea30fd98a87502b148d0a67030901ccff17fc351c844021f0e4ae4b1d60c3e7646aecbb049e87c540d1c99c0c3d5da78a56d050f13)
(br 48
(k 9 17 0x2b706e494b5a802462b85c23a5ad6fc4fbbb589da741100aec45d98367abbbf175764dacd633a91134f0048e1b05275a40f6c44ba24ebd436ba0dc4e3c12808351c47230c202132edd8ea14dd776252789ab8a801339b9242e9d95f8cbb18e5d4e86d488c542db3881572d9c82cea0ae37cd98f425ed8548869fcb705072bb33398440e06c3423529102f2da96a2b96f8c015df484a495c802b9e35d87eca3078346e8b08f8c2aab5dae9ae0fdd8a084976e3229fcd21327413ed7454167f01f6a5118041423f1370164eab8782610b1cd3610d1501a13072db480f43c56dc16d4028baec0b070841216c0f7ebb2e87f48232e80bf97626825c86e3de30dc2ed72d8f5762a8d0d82337175db7fe29e6a0eda2a3b33a402460982676232ebc5466a9709423e320848fe1e54a720d039cd74518d6651e1fd245524bca2d407713b4b83fea304ddc18b70821a0b02d987a0c399cb670aa9bf4d8113988c251eb7184d3669b1303)
(k 8 17 0x38140fd815ce4ff0be408808340b5202c8e881fb0bec3ff84ab13583e5b1585488028b41d1d72d469453d0820bb3016a4111eb38193a113384a4708d4a2c6691df39ce71ea46d48b00a09cf63766b85f2736f8e6ea0500e07d83f6828b1e9140402eb8f6ec8c3331c0922819a49e07ec55031601c066e5b0b8549e31c1a76694196c46bbc1d5d2e07ec549f1622019141f1b93d064180c9e158b113907c12c5ac42482832dda41e9aa353cab229045404391b855064f05130d4de1a84c17160501c3501fb0bea0144c36978f0ec36973fe6808256a85f26e2085f3de22c6c2f96f0902415b51086a1d9a40b7e0917ca389e1983454123493c122f9110dc0a4f41a5c12208208483e285c5f24602a4f358d4281b20c28d4279609bb5d))))))
(k 8 17 0x3da2dba1ef12e837d9bc6af10d2111d16dd510150fc84abb210249a1fdaa4090fcde86e158a1f05fed50f9e80c073c8243b40828440d05b989a0b0f82504361751b701b1ea59056e976d018473e510f43e971aa683907019ac2b0e4f439209a61406461c9fc6cdd1e946dc259c1aa3e7241511348273b7c11448ef31ca9d17e5cded160741aa275058f439333389b6e121456e3d0fd4888ce19934036751c1df)))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000100400008004010000000000000000000000001, 0x104000101455d5549000000000000000000000000000) :=
(br 98
(k 8 15 0x1ac16068168d12b18f4d6a23eda81eaf0680c3e24816dea2820dcec163cceca85a92a343c722b83d2ab55c8a26ed2030aa38c50388d221e1a48c693540d192a03edcea2473e9ce252db481ebca3ed0b643238b6479528818b607693ab389f5a91ab454441ffc955e952556a5b1156b1651e30952a5b0bf516d206d765b8b12a08e61b15ead036114c54e4931a8475a671108cfccc4d4880edc7f129643d46a55a451410a86e088d6b32a067182cd2370171a6b71a88bb0b41af27)
(br 92
(k 6 12 0x472545a34cb3d3e84c9d299fce24ecd86c62be899a859017b19ef64f5b8459c0e5cc02198066d5eb23e89857d18041eca9a1f4fd9c0c91578053ec183)
(br 88
(k 8 18 0x9e1ce7a54a2c307d2c83b34565a9133a981d4fcca3995590b70c1ed1db87e3b0b464b7a34d3e84d08805860ece0601c2d27d49536f3a03b3c325171013df476199d38f883f693a3f6730c5303d18c30c83f68a91954c8e064f61b3889a9ec2744f90cd9c1c5a11c318722a912c7527d6a4d520e1593d865afa0d23e8399d7a8e0337a893e8c1d8b4e300492d22d07595180367248b546547c0923f1647a320af41b939cd472a9f1f53c1ca79473e0c831443a638cc2d95278f817060239c86e53da0d45cc670fa0c9c0715b0c48859cd02f65c82239e90a8180e9f83471472a6323ab4facf9af0d225e9378dc2a7b8f6b245409f4271f114765b710b002079d2d9c834b8c1c04724f4919ec3ed57a4cbf91117f)
(br 178
(k 8 17 0x8c360751488ee3f917e46a16036bd521503bc8a6a97509b1ca98d41cb10f968c83e3fb0c8a151b82a1f19cf04a175eb2099d47527c8043f0683fa3751c89112d7a8c2d02a2158ea0d05946c3472303872219a42c021ac3f28fda5191d340ba444a1605835cec78faf1f00baf67a89660dcc1fdc45c7a250b386a33f002161d3a83902720a8533c858e5035e4094e8d34590966c2789e3f9e0254a68c87eb109f4a9641f3c660c9c0b20c3fc340968e40b275a42b461f86156858047eb232662d9d403d7a39a459330e73a808b2664dad004f47cc31967)
(br 164
(k 5 11 0x79530b00e6a190119abc3b031f801037287e3229d1b3ccd2c96ebd342293)
(br 156
(k 7 13 0x659b01cb6234702cee19a74dff4781796a2814d13a0fd27522fa261042d02b23e91e7d7304a170b3ea04cc2c859380e223e2087fa4085fa8b511043eb240898344ea884c4e021d835e4fa54807db9cdc0fc8a542a7ff0f03cb4440c06691014d01a2c22a29d09d115126d22fa265983)
(br 151
(k 7 19 0x389dd6d5a491dce245250f9e4534e8650f5896c3e4f20a54b43b35071c80e06b20b406465b0560e39cf4d33c9ac32b8eca20c9c89803a04b44c44038a2350cbdc0413c32d3e8fa3503e251fd92c351278607ed569351c2c06b2663a8c35918667a55864ab2322c9f60c38e1b3cfa07350b0882d1113102b2cf3927)
(k 9 20 0xd27e070a8ec28b89dc9f283054760701e6d076e5a16e15190788c9e0e3494c4f95faa40a622336572cd80de6d8d949e5fb1918a350704411ef378724e463efa9302e1c7b4221e19c31c4c2373189c089b9a466717a88c6a197d14536197b8cedd8a0e0b8c21a388341c1bed9a696188c447106838786427db1c0f0f8a823110ce1e286e51144540c88e1dba9968010793c357d078300d09e0544333603c4f52bf0b4532d89c446736fa062616e3229bac660ca78541e5a93070cc690aa0edc0313a0c474893c0b1a51c4e5ae541eca8d1a688637638059d43cb5e6e63dc2c72660100427cb2c435b0b351ace2394e9da1a01129e54c068ffa537d3c9d47230c9f24aa6a38b93720914de1bb083b19229bde42578c1eae25464dc8a921e44c1675618929e4a020c9f437011cc0b1b8e65546820be47a9ec333d2ac325270023f4e968d4f307f3a5a27c8d5f4cc1c53036fac34e8380e63619296c11808079d389a802cf1e8947c2308cc676813a93e49ae606a020e191c998c61996d159e1b27150e47e5b03832350e9d4330c8396dc42d0fa1f391907e5a830c83a06747d0ca480b7d4a8f43e2543e02b5618ca0c010fa0c9c95a41da8c9cfa38a74954d33255464d08b2a4e074e26195333f1ac3a3b01254726b0087e010fa387d3f03a04324f9c30359))))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000400008004010000010000000000000000001, 0x104001101455d5549000000000000000000000000000) :=
(br 86
(k 7 16 0x656b8f85c0614432265d02da68282cc60682e04ba327b5917243590f822b528bf8051c8446c132c9d9441d9c097bcbe191b3183f7ad52f576bf3c07c6e0336acd7cf83ac34065d1587c8c375e2eb3855994f8070287d9f3ccf3727c0d668ce95e82217cf83)
(br 82
(k 8 18 0x191460907fc3faa2210797403fed5250b80dcea217ed340fd108ae029ec64423da7cda910d0432ba8a5cbe0913068891ca882732a97455576784695211059e5d1f5925eecc6108946d0980a2bb36a8dfa0d21f9048c8442646a20681408dc2a24a5b15c020e32126542d0495128adde6e2ea04239ebb31de82142af97a0b20fc96deb646fd07f41ff048c83dab2a1f022120f510032f81d76da2fac83fa090d1e4be219e4be162988aa8e6952c83dd40cb681ffa8ae424b20a20aed18a2430581ede03ec0459afcfb7)
(br 92
(k 8 21 0x2c59c8509a5957af8d80b83966dcfe0410b93f434022ff319ec260d82e2dbff73422cb5e0b6173db40fc9ed265d3184cb23de780e6781ff84c4fd4cb3c1d5eda460b9fcb2af1b5f2bccf02abd66056ece168e94b459ce2e7395d048d6e2cabc2ab75f212dcae7f0d8136d1739c3b67cf029e8073fabc63db9ec365d2c96e59416d31b28bece33adc845bb3cceda173da30f19d46119fed4246525cb27b74b68721113132935785dec147a4bac4175f1d8b5fc32b682333ac80f95bec89fe0ca6eb53b74b687ec27e40f9654703ec1c07a092546132a2a8343f7516413b284ebc3283f2b21308b39b86504b3da8ce615f03)
(br 72
(k 9 19 0x39cef3d9b586132c875b91dabc3d433487ec1b42d5e9f57348bf4595793b2836211f89b11b9e65529f108f59c338d8847ef66c9ce57c9b2372be5ce76cfb09cd27f81164d25a119fa6a3b3c1956552cf671659e174faa48e9b6210d947a1b10c06d7d98f53410b29a40fb7b01f6cf30c4c672686c0fb7b37e82e1ec2651256c84bde3d0fd8339f9443f6960fd0ae3711b299d46194475e691f9682d6a99ebc12ebd86cad508d86ce1f97b0843592b38b5de4d59470f0dc55430b2cec32703ec670b9349bec8f565868e130308c3481cfd9d5e2055c6c09ac43f07739fd5e975716ae777abb482e0fb15c2ec3195aa4a8e1e239640d7c55bf98415b941ff475119c3249069453e0fea08338647aae276d4f81e4717cac80a2083fa9faf03c8e1585675073f8bfd3ece1451cda9f4d01d185b1e86d5c4ebe1204da6b25f6786d592891c0ca32f934a2030919e1295d5fa5fcac9b442147bcb6125fafbd)
(br 102
(k 8 16 0x2f8160fd98c7daa0f5184d73408073f9d82cb5ca1da0a0b40975863e32b2118cc1f2f9e43409868ec86220f43432aa06944320b0264a150b8660fb2e98404de3707214232d2f965c2510ce1db813a90b61f07d4952b74d87f69a0ec30163b0702c98792d86f250096d72320a14c944e375c8ec1d64b90944e431f05a4c0056586be4bc983bd9260581c051f078cd050081ded72b2a30720ebe4628805c607944324a12dabfb380a90c010c90e7c7dc25f1398daa363283fa512189c2b028070c57cde80a90c7d34c6c3d97b00a8f9ad970c1fd0be57aba0ca36630142a11251f07b0c650be57aa22616227d8cc020a56866012315547721a320f8640a895023e0f0d2d59af)
(br 150
(k 8 18 0x18c1cfe5d4982463845e4aa2b04fd03409396d0d91a881a6317af00c2e93384aa510ba680d510914c2e0b6e08886721bc8e1202996dc0384d486d44b717671561a032aa5c6b2acf9d564751d54a4f8cc0f9070b828ae1739054feaf1b03fa6b078120f6f043289748c120e3606cc7de0fe8161fb1c486194783892391bf2ef1c9642a0ef35e1a042b7ef0da7cda32159555c0575b905c06b939d3e0f0480c34af069581a6b7501c560b568208c0bfc8da2e71286d7ab2b704edad94d0b58d94270d97fa9f5e98c0fca7ca28fc22e8366d06d854b9edb217c86c8d94435e0769ae16d10db9443b28b39643c0bf60b4d6d5b99c1e630337)
(br 60
(k 8 22 0x10c00fddca8815b32b42b0a3e3717ef64121e0ee164c5169b280b175f17c13f286571bb297f6412322f8244c054821a3e3c8ac0a0085bd8dc122b844a27b93145a6ca17ec3e06805ec64be048991d7bb433b641b13230512f80816671ffa642bcea5c03910d898648ebf0cb12f8241e30c9c0fbab0856a8e03dec124d0c986be0a8d64d3387ec76b55bef03e0fc30841e0baf152320f4d01f5e07edde656a8b7c22f8ce18259c1cc308f865f04b381ac820b3841853d854060aa5c32be27230646c5737af28b68fe59358543e2b83ed570995643786513d084267b3297c1943f282b237bd)
(br 156
(k 9 20 0x14da2dd743676e90992892ef2384d62ae210c636135b9b556211518c911d81a05108226710a4cecf64617cc286d0a8685f206ac80691a595c84b4692bb9dc36e0458c86366e134462e372c40fb17edb42f90050108c28b43ec60356e1154822c70a1f72aedc886152b8856e120b9ac06bc99c12aeb71de3e6d03ecc6360f8b4961b4282486630b412ac068cbd83ee50c83e193b8b85a560f90a1e27f8388e4307f4072a81f392b195c2259183fa1bb2f601af6ca26360780147f81f605c34022b2d0c8f802e107edb9b4275e81667f83fe2104456efb730c9b941e12a201a462a132886c11fe9b5d318882cb2172ba1a17c91c564208a88170a944361a55ae48e1b11158f9685a1099cc6ca17c8677781cc6ca2d1f2e8c80941facecab13187f840284c7fe19308ce631584e640b0f984040b02e64c2e6f7865b86c21174421b15172cc1e3dce6229915836e101068648d6f86be077dec617cadcb2471b4264b0aa1611e902e5d6e6e431d2674bb28aa19594984f0cc35103)
(k 8 17 0x3f073f84c5cd2b525108b14badc1cfeae2d42eef1f9541a3ad5db91c542bd589fe630d91d64265d422930c84d7c16dd502f64083e6b751e878059ed6c0fb23d238b4ba13190fd02570cafac956ef08e1f10ad48d36930f14c05d96cc424612e88983796dde3ebab203d757c917983e26932f9640edc0283e472610d25b5a8320f3f85817020a2b4860fec96437b0b75099d205409d4fe6435bd98404612a83e16750ae4a13588843e5b19332e4b625c1f2160102cfc0c333f861013a8acfc3300a643300a648d6a720b63679018991c3fb115f67c30d507fc421b132351)))))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000100000400008004010000000000000000000000001, 0x104101101455d5549040000010000000000000000000) :=
(br 139
(k 9 20 0x2eaf2f86e1705d0a09e9250dfe47fa4827d87ff5e130957ca2352d424ec091c23eb15a95e95252898c4d5c090dc5f9513431d64ad69fd5d6c5d2f8d44a83ecc65b09a32641bad15c3631ae8c61f4a84d1945d41a9b85ca21d4fa7f3b1f946d45b578588385d7df4558f43d8c36510c89a785f31ad52235548ecaa47951e85a8fec8fb6301f1a47d91e553e73ae4eaa24f8e20fb7d090ba1f04c686e17630be40490f1cb6fa4a9f43b319f53af2234faf898192ef71a86c37f94cfe070d87c04aa0fbe8235faf0943e171b80f947807c51f1e53a06218049fb2b85b9b0daf9193f45b2bc5b5f0188a972d836fb8a3e4e1913c306f2e5100cba0f4068a66121f80711be98d2a3d0908b2a7d09d56b96ffb0d7c320318c250958b0c32b626124b6235f752e46e99288c65b09a3032a618efc26062517d6d55a40995cfe5f2dda89ff10914943f1f1156a09a8c864a7a2fa8c5f5196ea65436154d64712afb142741f3d2b5588dca22d8fc8a119f55ca23e265784f2f0c229458661af87a7646468f422caaeb2ea42884be8fa1d97cfaf261ad801c77bd48981825e70dc4abac30ae095f15efaa98501899625b5569930bf2a5c96c8aaa5189c8eea57a8972517d1448a1d138087a16d0aa9a3750a913ca8181c04fad229b14357d49abf0cc35196b56bb4fc1)
(br 167
(k 9 21 0x3e9643cfe711f4b271608180e25cdcb66f2e8197c71498b13c9caf4ba8c714a97d46973ba7c0d021fc93c61b81a389c242382655464f19122b2c33e9ecfe3dd644fb3ea8c6c0745a489256a3bb95ae2ea09f328f250d97cf2030b25b992f9efdc4caca8d5e8b3cceaa986f5308aa47619ff445df9f5e47d2cbb83c83b0c743b77209846c2f83986744e956127b0711856d2e272176a34d619b4fac60da45c4af1f0b21766928ac51b0c948c1779190ca95e50adf40c1f058329940aee55ec05ff5e2d95564364b83ec646327d01d12d1b1ab41d0c95564e2062a81632f64e0a1189111a88ec3b5fd83e53ec1014f25b0b88c641fe8480a17f8ffa530395e428384be882208cac87fd01755ca8143fd0f20d782085c2c735e322bc94b247d9dcab41094526c8e7d2fec32591651412d27b07f12859d514b63b0e85b37a09a42e72ac86087e6ac2e8a24e74de3b0b83d7818e2bf0987c130f975835e5f816b271030e4161d3abde18298189d0da4aacfe6901838e5868a0eb8c2f3ebe3e80609af1d54cbec20222904fa27654fb321f44e262295838022b02b452312b04394ea642607599537b480b0ff4362b1c9f5154c0a3a82dee7d1ca740a2b25dee4358a74fa394997c568e07437d26f01c313b0a03513f)
(br 188
(k 9 18 0x7cd44ad30273b712a80402f2bf81ff13031fcd2130288a061e0084fbd3568168be5098c8c6c70f82cb607735728216d94640ff45486c3de41c0a1906c1605f58503e369f7b06fb128ae55a47f4eb1c4104a285c0b9d9fc8abb16f043b56ce838183e1c41cb625691a4140fb94da327796d764fc107e5405875de0e5b0baa4167c064e16d54122b3052a09349392a451383c5d80e95542e66bc38f194c392b098450b9fc3c044e314163f0f4f25416126bc1e71455cb481f8648ab9255d8088109ba486713f27035f0ac26598ec269b06d523e0d9a5ec05190260e2b2b58c2409b185f20602048640fc997bc2e03271a412b48f8e7010302e0a885b34944a6aa0301ca66b309fc164e9f9a43b0314d3a2a81aecd50cabd82c65b1c82803594a85cd24f2527a3)
(br 62
(k 9 17 0x1b944fa17177261f2e8795e8fb3d8b26a2fd82095118c42512c4a2630cf19b97e2e28864121f032b13722acca85931beba8399628a7dec2bac8f8b26a0e9bc6e25c1c305c96b92578c450b95f0d7c1728804289f48c28d94be27d9fc0251219183f184a1707aea12e640e8625b78941f959164be930caeb2c058fd0caf8386619c6c30712a8a4a2a8045c6185c1d7c0515c966bef129b22e3e09af2715c07f654a20207209019513ae84fb430ba43299d9d40be4975d3a9287c3663288087c581630f780f04aacc27d1256586559241e960e228722c97484e38609fbe557c040fcad160bef9925c125130a041398ca2e2212b9c9541f9849ca2867a048fc7d1b97c1f3d864be0f901256901e9502c4f269f09f057c1dcca4df43f0089c2477b0cc33f8380d798624c7de26b1d8749c7d57a548a1d00f99561808580a3f8ec041c9d00a5cea713f5903)
(br 125
(k 9 20 0xdd76e51a83fb0781e3e3a9a841228df6ca05048c8383e2c87f91e9591e261e9b1189d933a84c118787fa9d09274d415a743c7c1df454a4c6d223e8981b1cbc9d84a490b3ca0fd19a515c9b89c1ddc94494b7c60e82c6e55388c6b1e10fec6d13e456d3ff9c63d042407f6b395235896c123256a6c854784974324aac8f8a22c9153e17c86c3c22a096c0a9f1f0140f0071fe87865140a9f2302cbfb5930c7bdd7819170231704a76144e98dd24b7222a3d2c3d7c1ffd045c81c0aaf59191057651352fbf807386bc1f21141f21b114c6b2f6298148a0140e26b2116bdec853d8394f915eebc27378e41c1f23e1ac0f947ac9a825e9378842e27d7f635a29c85fd9148cfd7f0c01674e38607112d49523fbaf410915ea21c5655f863e254a20a2da08ce08b2c33d8b930bf88c1e01216197a86ff57af2ca48248ff4afdaf77618fe391fddc92960e03abcc21d1f8121f1a8643fd571dfd4ac71428135e950c964e907cb0c94308d70c611f92c8fb5ca28957da424c1faa90fec1d8fef040960b182ee260e18ba5b1d9fc1ebc3f02c77264aae4257c3b1fc1c0a26608ea130e80bf103e412e91d8ff6ac2a89d15524a0381d0b1fed78fe6b5caf80f91fbbd73860fe468a613781456918cb0c263b9d04f2a3f85824763f715903)
(k 9 16 0x5c557b6082ca20b96c5682130fd5e7d29412529c42c7e761bfca63b75024422b13072ed1a9f1ea5463c12c9742fa8c24a35d2cba86f7790e74ea7e063892c0661690b251c35497cd212aed52aa3b13b2a75289f47d08d7c6c767e12aecfa07c06b386305d54a5b3f9867d0c83b6503593506922874172a375dacaa82882c31bfd1e30c853a7d3f16456710ec6ec60a0e2a9fc06018dd823f0b944b60b4627b1c1212aed56bc0396cf23f2b30cfa0a529a55412720b67fccaac92a0b8cd79f41740c3f2b466187d82713d8e2b22caa4fa5103350a237031c45d5576186366d389aabc1f278fe46af22d2c1943591bd868fc105d54559312c3252816bca2f6348485952af039567f308c861b18f81d6c718dd8c1fb2aa280e2fb0d15c44583848c2d2724fb27))))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000010000400008004010000000000000000000000001, 0x105001101455d5549040010010000000000000000000) :=
(br 96
(k 9 17 0x9108ff39d5586c23da028c821154b86c75488d4570a1e02a146b40d6a447c911a8dc03ac4bb0a03f4ba3e02190a23e19111307e4c06034d413e43de24da98ca27cbc50a46021b83705c54164f90f470468e3223ba52e208588e32062b8517499b346e02261742c0b3980de4fb261a96c8e1294404bf1cda62a17f4e61fcc780c324b834e60b24c26024f92304c027147826f333026babd0ae679b36a6225a011150da548d361e26c052e9d0c8970aa14048c5ca5c04326fad4884a0b0b854428e00a14aa912381aed7803ec9fa224b86c320d251acaab12387cb5358bf454789c4943e6b37bccfd7c058dc7a15768280a7e17cdfeb14985ff2d0d01d5a4baf8b479af1957a0ff6cc0c04012b84e8082aac327d168197c050e80403e43abaedc51d6b41cd42a8680e57254de1e031e4dc044c012b894f2039159)
(br 168
(k 9 21 0x865b3e9a8973b009983235130423fc94cd4267d0eabe93569346ec50868a371c4d4347e1b80e98780b8b02c666e49064b60205805d4013e89a089a098ea1a3f1d4cc27c99f66b2a7d2d0c50f4d8642c2ea2aed4c05839060f255d9b8b44303b1907824dc861d0f85b060e17a8e321f114d6b90e8085b064a0fad8320f049eaee54255a6079b190483e8c147d519362d3a998d37d0104cfca3168281f34df546555d0b5465f332184d4c540f9f4b4124d01966faceb7a7d1907cfa6a175f53a710f168392a8b04a8c41458ca0d6c3b8d47e0592434ab6a53004012aa9a65157da40f858820953aaa750cc1c1f2090c76a6160fa449a192188e550f9221326865142a8c806e4950604c9a37c8c9b828f4b3bb951d4de0706f2a8305a30ccea137d0307c0600a0e25518cd5a321987d065a031e606ab2a3340e2ff0f069038c96cad038ccb5772a035e43f4c0391af)
(br 156
(br 84
(k 8 17 0x77c88c92ad954713fc17d81b056b01f61dcab5c0415730164a2b93cb3e8ad4d48c186905a3b5c410bec9607602470891ab654fb9607f55603904fa171e5c49723568250e9c6963c148f4888c342134ab46d0d0395c1968026f08c9a0b5341fd6d07d818037100b4700868ac41851b1f0471556b64da259b51a1b0fcb286b829a40e5b064a8192a3e323e8f20ec8de6e207d68280c41078ad260d60a76194d488954d030d08d7a071109)
(k 9 22 0x1fee44758382e074108c16554641ae43345c8e0a20c8c343f1e6f023128c87c772a025a1a48c2a7d56a6d7cb34881842c7c18ab1f23b280d8b064761fb01c4b34929066e039da740505cb808325f1ba3ca81d854340a478fa310b065f34b7f9841589aa0ae76d6c85d07008edb0a8d253b5d0da58255d6b02c1a050dacc5d8dc2a0b2a0c3e11c163765030140e71176cb253599a37e83804471bf486370a0680fcb6a2d040a2af880ebd54984b464094ae830b071f06c32174950619455f22d720ca043e5a11ab614975f2db487156c287dd20fd481ca81f5d5d83b3ac340e1185c14652f2a5c875020b0f85c3c0387fe179500b87b2ca972170f839d83ff0bb84321f028ac2d1a6825a551cde25ab4042d56828787c4287cfa4a06109f47d830f816be039704b490f1f4f21a551f41ffb66143e0a2b7e34c8b4a86d46f207602ba950d8bfc9165be91647210f12aba3e02aba95009d86cd9e1109f5222e904363e838501db2aeca9f40c0d41884079a4061510aea2afc985d00b1c55221d818760c91a441527cc78f505a0d22025717e025717021234883b0d96a44ae0553602533495efe143c3203370a64a0a9bc79993a19348a38515551107d250d0287d0f80c3d065735aec193e9b4147d78a54f21901450fabd0f51a5442194103b07b6d4aedc2210c9b8558b1a61a19abf0a6623ee451448bea54dc5b231109))
(br 101
(k 8 15 0x1ea677248b424eb82853c72485a9b9d02feae96998359deb15a090f4983fdeb8ae3715b34dfa838510f0f81e260ae75365a07b0a9309a443c24ed1925174dab6145b43e0937f426063e81e1a5b2a81222cdb2a0f0640515725521c1805f4a04ab6a778f41e07bea2ab9d2490e81a1626c12dafa035b42fd95034922255255f117064320416195f9f526067bc19070f8de061a7501c92230284a88490d007020721925d4095b0240e43409254406838f55d14074590d04190fa125d750297a01c362d4401c64a2053a8ffe54dc732d94cbe1155a3)
(br 91
(k 8 14 0x758122685025d73a6987ccc0ffc7e3a984ffe1e130761e9d2d350bf606a1fdabb0b574846d036099687865742d43db4328e2cc3c242dbb37050a2093fd81e6507f47a61bb0317403478bb0f572a51e5a2604cb4cc135d87c660cc3d766a19144b4040f0184a984a268b95c12c1d74dc3e29a081e8a1cc2e2204818fdd4190f875070480c3cfa2391e6e570487c2e226654aa82eaecdc063d20b687c145532c3c6d238c87d468c252a466085b4753b87869847f6a1b7adee571700d255d01eba2eb5030040aa0d250f5d519345d4c0f021473b2481a28cec0fb331d676497525074c8096987c02810d064fa660cc35540d6b53455f)
(k 9 20 0x422982434665295836859bd537e0975038af485d2bada958302627c834edd21b044bab10dda8da2d159d41a0dc92ba1f2752c496589f236e90103fa966aeaec0d1f0eed5bc94369da7406ead24c2ae9d4ec043aca637851a9db7c1805fd38abfc7fa7521325097d0a6761b1f8346880b2292674a61a3f3b4d035bc2e62c94268c6d0480b17e9d41316430fc3334c262d5a757d0da83258fe2e8c1fecb5760d1f8244d5c4de88b47a090d8236ba3844ea8ba35101e333b07626faa30588a1a430081a79058213c86416bb2a02e1486fa22d183b109f4128a17378760266008fc12264a04838a9a743635748243d7438969990c269bc12190da3370167dad0041a248fc4a17c132a831291b6c59520fe8844cb6ae2a46a2d130481195fbc347f46a3c63287ca2092e83b58a4c27ae0907ff2989b848e098f0f1c404a99f40e3d515c82fda5d777a6e172ed960914412e21f9512a710f0ca0d74b6254320941a2972049a242e2d73712b06e1516da3051769d4b92914125caed064322de8227a16c94128300b6502c653aba45a18b8223d2153207118c80f2e8a1eddca8115d0340b72095d8958f419ac11368144a12029565d168c0903c3e6b049fec30da83fa3dbb7d12685048799409bb0ffe26b288c34c5a9b2a3204bed19b88b089d4aa0fb0f8240a36825f5440c0d1d66e33010655c6a2e9c6741a87848fc3535cdce9bb0496c1d5c96cd6370105012515d86818aa1b57412510d073491b864341c7e03eca25d1eaecaa5b05a341))))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000001000000400008004010000000000000000000000001, 0x105101101455d5549000000010000000000000000000) :=
(br 102
(k 7 14 0x6184c9e41d34b45b3573014026107f6053ab34d5fd4602c08c6f1254c60a3d2e8ba2a0b92e899d4041c0f93994da0a09814353c318026d072fd80f898141a0e0082dfd3c4f118f454b5863202834ba0089f6a34a97fc71868144fe6ad01fb56804145cf1a54afb13ed4aa328d73dec30d2302ff0287404662a4643e0640434664613004610d01f1d34b41cc023246817baf)
(br 156
(k 9 20 0xe4f1be47fd234885985a61d02caa067b3ac9aa315a3934caa8d1e0502fac1c555281cd2061a40a83066730b3fe874072a4a320193e4d1f0ba4f0107f2eb06814b46f118b4064304a550600a0c947c2c0e56c2a370d808021a094cc490d218860366aaca8b627d2b321b4612a7cb60a325884ce6f20583a5b5d829541d79099384a8c87404aa3c86aed5d041d864aa02408ec344ebcc7c4c1f0501aeb3ac8c71d3028c8f665788fcf8190da3b901fea3ca634a3c823bc149654641e08c65ec2aaec2c720601bc8080120882b6320f12a152092b28bb458ffa16130e819984fa540e324ac082871298943632953b2940f9309e41f2bce894363b010993a2902731d8b307ece62763bd85b4c323da44aa3902c721973698698ef500d415b1dc88b6322301619372d33204e66506a645a271321014271299838d69398ccfd27ec7169869183e1918d55ec1f0c819273bc048c1f12c886632858190b2b868e6428e132d08c321303c3)
(br 144
(k 9 19 0x1180c24b9b481cfe1391406be38a04e6399c40c6a5d924e2351520cde7124b49f8770c8e51ec717d461935388167102a87de3923070db6a0f058dda429e18375a0d96a44b31a42c058b4eec729a1924765fd277ac8dcc349d0d894a5218f2a64bb4a8c3b3799075c71ce992ca7020a3f80e3f826ec1bec7fa5a6a07f0fb3298a75a6a01c3fd3c87969187f13cfe6902838952e6e18d94425b05fe0d253ac1d0432a7dc2466945190cd75c34b82c31eb446ea0d1fcd47f69455f0542d97c8f0d7261a085fd4bb4b8808a6cd13e4073f03c3e25ae5b425a9a0435cc3718aad66b1c1cd2c318c248c1917c3f959d6a453c29928bf65b2f87c0e5a021c5cc0c370530c2303f6acc0a72019533aa941c9e0dc3da45fc30281ec31f019b00e2329a5cfc011b828beb5229c98604828e40c9c4c6d2f8644caf96c0ed2008280cc74c834e601598164c299338f369d019689e21619c4a359b344fb6192819633a8ec0d5192804011b5f19a5f1fe9d4e20600b0c2f815661e1203931c40227d864b74c1ff89f69d038df63faecbecd1fe9a87f3559a6c354e93a7113a710b1c818562c3f733b1d6321d88ad33b8a8fcd434354b8e43b9fecd373a49050fe3f4b9cc7fa490d5373a0852e327504a4c7f271010867587fa6fff78023fc338ce969181e59bcc3cc8a16fe99355b66837861ff48c054cbcd9a232d9133)
(k 8 17 0x750e9284a5b270824a373307c12034663e09e30280406da8c6491e23d4fd84808cc573199fa8e5fb004f6630f0e613252bea8710284cec7597ec268048c261a05190c61d19792d070e604c1bda5a7b3a9181a3902ad81a0102a040b408e6f25a3abdf78ea4b38984160e0021093c3e4775237b14ce2814d8475ded1e96878821d19fa2187c3c5a7490d6c8cd41f09acc0291ccba609968cb66463386042b50f075c84601dd4f202551a84da386be01c07ca66a7b0b0397f0c5b12b0caa128dc14530fe4f2133a984751f0583ca808ea550287a7b04864f2251d954090c8ec1654be4e17c2c7600e02270b1d8070b09d760a2f91fd8eaafb33004ea050645a014880a1535c347014e5fc7303b248e48c121a0e273f80d04b4c1c327f33a3))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000400008004010000001000000000000000001, 0x115101101455d5549000000010000000000000000000) :=
(br 156
(br 92
(k 4 7 0xa9723918223b035892e3b08824be6321)
(br 88
(k 7 15 0xc80c0337e9ce01814f25b1d81c1f67789406d2021a40e32510bf606e601c0aef128c83aa24e1dedb96030c8480a6900a0eef190cd7c068e7396c8601f22f96a8bec1d954943a4313c6a8c97008647740874324778d4afda47b5197c3200866a41c7c971a47c0086954becf04806050481d1c0c809cc4e3f52c35d)
(k 9 20 0x430496c34260348c361304998a20920c125d2d859849608c646665370106676130dc3e17308644a022186b981f57008450d0098c94a20901a326e8e024ecda1d868465f0b667c9085f2331825b44c440ec2f0a6e25024850484c4d09e38bf5441b1f0102436218ecae3706d8cf6ca128f81a330880442a28e1e12c6d2206cc64a5b2d06ca25d190487c0ca2822c28583a510f8c85d193287de49415897bd720ca2b580b359e494566e20d443e0ff4ac45c0419918321f631c96c9c143f8ceac863f9383a27515c81d22999521fdfb8ac00aa4657fbc614082c3a11cbad80ce584cda168644525d24a088cca21d0a21608c2ca2320754432224a6ed205d62510486cd62b1290c34535faa812b61306cba1941846126622c3a0e9b9ac3e4a2b0752eb61230a2d510c87c5c0406d3af201390242c177581c640b5faa8168304846431c42e3933758c86b9805588ccaa32510f93a09062735aacc60040d089aee48e4a273b03e52ee9134122ec78a681550470490404cc3b3591c27ca290c2d23e8d34348c6411b1a0caa31a0c1f13aff6534237398cda120683187c04e75223251b5ce094187c0fd1103f929888ee744d441101aba4ae30762e973494407da29ac2b270123b28181327d84402128040cb2938842267c81a8f66198ac020c75aa502ae8c82ff2f80cf60b11c04332e4602804221189df8f6131bc3)))
(k 6 12 0x1e2ba13598c8d4098f8141e0796a4f3c8b00825010f0884e0f89d743213c35f209442887864828b17e6e8c2f84c6a090130c824e47518e4c3117f))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000001000400008004010000000000000000000000001, 0x115101101455d5549000000011000000000000000000) :=
(br 102
(k 8 18 0x43fd0327204cba6e1f0dd2c4a17010dc761d8dd7202178be3034850c88363308ac1c25f083c3ef612d8c3eba02174361b160f98c2351134f003162a97c4c0380916530d196530d098d918a8194f3bc57043906a043386174ec3c80e7901c3c3a028b4d1b5e8194f0ae0b0c3894c83930100cb8809c8761f0d5d2333304531d2285c142b6084c41a8c4ac60942ef21fb050394d190da780e3582944038607f0d822a4e3186c855486c32c147af83b0684efd521b2d3dd529d5511)
(br 96
(k 8 16 0x1ee32b165b04261b0d1ecf2723c9bc391ec1c358ffdbe743f9dcaa53429e6e4946f0561522288548dc4257083a0b3cbd8e212cccf24a5a6e075ec965f1b010631300d26510c918849fa0b6691089b190cae5503ee90697d2e55b91e42e85370d8083f5c2c1110f601150d8154b919ed8c7b51016ba320c6ba4606008f89d4b86442babe18c2c432234eff051c23318650fe98dc21187e47c018c8843eba16e5b04510f898011691a6c47150465c36195f27)
(br 88
(k 8 15 0x3ea443469010893eaa002ef56a680eca320480ccabb2ea7df40381464120b5fd19b92215c7f91d97a05a903cf8c906fa00d52327d5f07316113e8047d1401bc4797af2af40e0163cab5232bf0090d1680d8d3e5d7d04e3cd48cd1a08e7138349bcdf23b0107dcc2c6fd9dc340c2502f780a0d2b3ac4fd84e0647518b4cc0a8305fa3e190ec122b02a1838770d1d814d62abd80f060cc0a0e3e1be483224080a76577a7d51)
(br 56
(k 8 18 0x1d8762881c51410b1c80e5602086451ba8decba289df1832bf4f0ee32d23ac5151a68ca09c6533d8ee7b730ecf25710cc8a8682fa99d8023a1d908980f513d865511906576971d0511f3e0e68d343912627d95e3c34560ca3876197348c2906650f8050682a8b652887864dc0571a4442825a1d8657c1da14325d1087c2c3b159c8020a12662985a190254404079443e2a910c8688a20d44da5a2f84898881116aad621e5f419edaa212880d548ff5c6210e1230f17fb55079603814240520bbc28d59ac3c7c0a996143e0dcf23a810b52222a2211363)
(br 84
(k 9 20 0x2575e581f97b1680a2c2e471542e199ec0385cb4f61a55d92b44c7c35b29b255278f8c8024713c0e551f2b04c0fd23b4c3e0285c092b917d0121b0f8280c3592cfaca1d647cb02dec5a779ec4fd4f1b0f00a1e9f11c3fa6d09014d204be9041f0603014c8d6410e4adcc22008644170e58062b0a8ec830df20aa3038ac2d3b4d6d4990a037d28cae4703ec02ea9261fd36be849988e0580447cb4d0640b0cb9a2dec418cc063241c88edb4fa1a3d80cd527968853e6503cda088340c07f64c25f4362646329b49e3ac0546550fe9f447008050bf404e7aa39817eb54040d73232d005ce4f7b088794d1683ff1d841d51e43fd6a91b5d34f625cf23fd2d3e8081fe96b98472c3c05a2c8b23d502d4607241010e42fd20c5b693db3aa6c95fa8b0f4d017e87e5c98182fd7380b0d0e8ac8fd739697e0628c8c640691b9dec7c3c8fabf3c86c7c06248e808f2070d9f41ae6168d2a942878280e3786dde8d328f8849c0f3489cda009540f0d0dc9c0dca1b11132ac0280c0fd0bf75426095563fb03f5f456abf41fb0dcde0107ecd7af16358de6b17eb98443c00c83aa133e841d5099f796adb47383f7aae922c3fb1a03c22411fa30963)
(br 150
(k 7 12 0x118c82c17f72980c91bd97412f206caef2f70b94c54340d2b0e2720b0ed2e5d630d846630908c2341a458c230d8b80b0b91884dd1ccc2b96cf2462d03fd534985c34aa2203763052787c062b230a62d828ac3617239f27)
(br 81
(k 8 16 0x3581a1606c64ca1f0bcf84ea445ae27f0ff5f463358065b710b08c365b2a9dcc633d6244130a1f4f9221304be89f03a6aecae1942c8c2e7d155c63cf34f934360919330e4c6171181b8504be8a54ef49542c32a6098fa1c456fa1b390c8eee9298dc2c04aa0c95456131542c711082c1ccc1506412fa3c9dc13235d8d94c1b3e8644886c8dc4041b0c974210f8a8fa12661a04812390d3281a1f5881f2970d87b1c58130b8640363ab4831994cc3d6550b010ccf2210c9542672174672202d346c46151f47d33758c869c62507c0c0142816064b7d637300fdf785d62bb1b3289f093287c5a037d27)
(k 9 19 0x10d064f2b9ac34aa00e76192506c0601cec9454d614de4c2ae0209442917d0d8797d0d86954441d86e143e090749941e4a9e695d2752e26719a5220f097d632ec56244beda34c94d69d3ac565a91418785f8d1f5d02a054d0c8d80615006915d74b84aebb27a0c3c129ad061e2d0fbe86c8c5d8028e51d76834d05436ca91850be8e6f27a0d22fa1f0f630910f87a3e44e1b0461ba931a0c8448d8a7436c21986c1da45f4461b0d004154caa2606cc6850982c1c0a038146379408a82a0f1cc4e373ef62e25d3a26bf1a416e54287562bff118c8e854884891098e456fa7b122fa7b26886c4089184c714f0289d33022da9e052d109d80b0293df65c028053a463580a0681442665afa7913c260261a052d7d109d83f901aba9323108131198df4b4aa222a1ef2c426d3e8f65a5da2c0a9a3600e198458cd60cc56c60535c291b95f4243c2303605588022a966b851360c3e8160c267c1b0a846910d8261558b4d22477d00a761b09a4614f6c64f017c86d3c8c1da4435960abe89feba9605cba9e056b65022c6154884cca044ca46bf044110f130ac25f4025f4ca473e061f5b49fb489949a1b049ec1ff168c9b81708c3663d9098fab14b8287827fdf4368f90c94c541fd7df432d203054be01808794e84a2afa01da42ac61b132a888550d9c80e792a88cc8011592a0c3fa39a644151b071a69d824361f8507fa495dbea458c150e4c67d0d15812190503c5315018ca1505865a4048ccc3180d7603aeaf814098f8143203650723b230714723155d91f61b9f2745))))))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000400008004010000000000000000000000001, 0x115111101455d5549000000011000000000000000000) :=
(br 144
(br 92
(k 8 17 0x498248a3a8340e143a43d833a3f1d9a6410928c0d19cc8b40cfe6a1ac88142e96875159141c2b2981c28073a8ac021e278860c1fc04561ebac11fc244299816ea02dd49f22b0335bf039f68ff5663d0f4f96a5f208358d6583b17d87e2b351bf522cb6d27c83f0702c1ae8370acea3db520838ea1b9d6cc220600c825677050144f98c8e5f6d03fbc0f3d330021e5f3515092306e1e090d4186ccfcb4734c8e2453f1e84a1263230b51b894c61e0ff994be461cadb66232d15071146e24dd21e4600d2541b68f43d3f6606218e61a39410790fe6cddab10d8388c069e0513)
(br 88
(k 6 12 0x12d6a4f2f867c4914ba356606a752ebf86510d4248304986b513e49e0ff47e11279a835c31f41826fcd3a95d09c22089a94722050ac2708af8e62d089a86a1291ed63)
(br 98
(k 9 16 0x7f6902d1878ba0898d3fe2511fc111982609e29bd567ff072ac421b1fde7bc010686e5d35d99583fb689e8e6c61e03444e6a301185d1b303352a49d0c809cc056d27f01519d7adc4074fe02a32b089a9223513004061302c98e22b13eda6930ad32158e5c432d205845fc3f878a8320ca39de0b27053309d730c9a9c42639878321317f85286405c46a0147fa1c8d4bf29966998feefa61a5c4028ecccf346014943c27220281fd1e87f6479f930e2058bfa052287a986407770260e0535c5ed04207130ca8c560c8ac05b98d602110f3504c5605771cc013ab48392b3b8288e37151ccea06676646349fc128d5744e634f81d6cc3ba925147daae6307094d663530f3fe980c0b0084a5aab87972111d42766060b62227133a8a6635c808a82ae30182b26b57f0cc5683088fe634520caf721984402250f69235f)
(br 198
(k 8 16 0x2b2cc0422460bfa77235fa6cc6050443b61aeb9ca21dfb566d203b18141fa2632c3fd235fbb45aa3015b98ec221a460551bbc280d0291803cd96b840ab0cd2226337bb8c70384605edc554bc898f8068151c22511dd670a464da144e0c23868146f27fd6613e4e299399e5064e26ceeb3ad119e4444c0c0e33a771c4ee0fb13ec1da441faba1e07d987c8c31a8c8e378fa0c0151c3f2c7915a46cc8c631a70ca218c1c0a1e265ae506f4b9b20d362b23033304591494c676e90f08f0ce313871073f8787c5422ea92e2b7487b0da42106c0f1100822108095cc62a1d8549c1c70b0c43eb233a665a41103135f)
(br 158
(br 176
(k 8 16 0x1451a8b31b28b9654f97ec15c34dc920701ced660dd8e539d25c84d5361e028e4760703cc7c3064e80e03791c55203eb03419a94881e1f41f6a9b99d60ffb0d3e1a42a6365e118c7fd1e552691a96a6c3cc33143c91651c5525a3e02d4f34b683c18a6b314d661e2d0311076038b2a4fc0a4eb1d06031a88cc876010710761b280cdc749fb7817228187902d9969a53f060f85113ec2232ca83392730cd2e1418765307034e2394e94cae22278541100f490c724e0342336a9995f)
(k 9 18 0xbeed0f18fd65f19cd85feb0cd48094e31e510d865b57fda9e17ec1ebf0ec6e21976fc1fac50116ff88411c7eb004ce6cb4bf354010d9b26c26c7c1fbda0112541d69dae87828df8780f06ca2db53da9e1c805043d0738a3ee5168d4be2f86f1bac4043c333786067b4ba277b4bb56175ae1e6e03c3fdaae07c44be3f8f2ac360d846a4d4554c58b684e8f0dc47d683808e64b2fb7902991ba75866a0fd0fd2e5a894549901c4b36a91f0fd2f06bad206e3bad353b4221fc8046ec7791e5dcc71a9e4cecc9b0dcb40c49488d4f56900e1e6e064753a3f0b53ef2a62e86fc3060d7b4ba174b4cad11f019625d4fc193828759e4a99b014c834ee0e3946a654f1875bda2d0acaff1c4935a568d53c3527cd481a2b41d3a19069c4066d4c1a9b49ee606778920e72108f5491ff53a1903a993a3903bc8d4eb2980ef26e0a13c8ac365018ca28b0c1fa32b78f8caba01ea536990292c07064e14c42713b9689f201c3da43f62b94532d1ae185dad76817c32dcda78f3660425a73139e41c0dcba1e1fad3ca98011db0c3ecc540f968a9598783fa6a06227fb022730f1383fe2fa7a447148864916d32caf96ba2c5fb065b53fb408d68076507fcbf6c3044a6991f8a6c39119825532d94a0d4583869532d9bc0edac52d0f005d203f7aaa202e2916ca40844a69d62a7ec3f52834dee162878f80e3480e02db0613fe224c8a622052d0301ccd0ba2c4b08a2a99329d3325c224ff9bc0d7c029b482012d2f85ade01995c26e2d57c5a0583279b63))
(k 9 21 0x3493ec42b2104715b103c28050d93c42d1b11e9a8ae010338b5f1a8153c3a8091c668515dce47279aa8c1fa1e2f8824f350d4279a9dac43551d1830acf2042ea057712e3b0506959a9fec13a662b069cd948c22067eb6997b42b51804ca4f9234f1698a3b8bf22feab453c59d02c7fa00888fc320560385d3cddb6a4028daac028daac1fa61a3b14237e0ceac7e110fc2a4f2ac1fa5ab0d1cad11230ac17ca7a0423524f9350fe9e1fe6d7f868b4b89b070b04f25b683d481a0a8ead316c330d1c2b27b55f02b011dc6669039f81ab91cc5612b7ae5b4ec069d63306ae4b602e23b9c552e62a4602804661fe747e0e5b159a86c004660b25172290c4f1b748fcd27f3594a088045c0106a2800c28d4428e1b27998a86649089161169045fed57c011d403a61bfe2fb0d9ac9ec310c366b450f11761929ac08a38ac2a9839808aa5c366a9117d2e912d8ada40da5cd5460457cedfc0b7e1e17c042227f88401139bc2722c5b280a6f2e4d64f37817748381586021527c8780f618380a0ffc7e0e6a03c6a0e0548d18645a05834220523c51f064549aa913b2086536692441ffb3019b89d8fc1c324f9235f8660cc1c8c33bfa306305078fc5c191083c7e0e39c2e214fef350389d8fc3235118b9141c8b695f6d06e1b8ef8f541183a44d21eb36be973fa440b7e1e9f47835d))))))
(k 7 15 0x51ed4c0381405dc0649c2a0a0f279ccd6a40f0c873072c63ab9a2c3c1cfef74607c7323844658aba0107e180e7f9318a0f91a8343217ec5ac32e80d3a865cc4e051fcf130ea073f8ac3c24010ad46cf3302e630f4f93d9eea3a8ac02cf4f82239157f09946cf0984ed76799827364d5307d8ae107ba65cdecfc7211b3c35f))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000010000400008004001000000000000000000000001, 0x100000101455d5549010000000000000000000000000) :=
(br 156
(br 84
(k 7 12 0x17e2305642dfa44b754b315d427d5896e5856070023a295d0d8f8cb936083c425e59b245e9be102a2b231bc02d5558ac1dd1fa026f1591a44212f5d0876517eb57040c4886ab43a0508c445e0e8455b2642aec5e23cf09)
(br 102
(k 6 10 0x1be40e2515d6c1b0a8f82f85bb11044522b0ebc85e2daec46041b308bcae068bc09851119)
(br 92
(k 7 14 0x61090d8d31b6580d7e5a9b508037940b280607899d12d3cc52037947a069c150e82fb0fcb84244b80a3d7614090290d02968269c360a4374e918d1265d015f01be85e035906c2f0a50a77650b0020fd8a4b5e40bd95220f2d42c08b2851d214eeeb48be8bfc2f068429f43d4c332da0486e2018bcdc54198bc051e032f824faee5511)
(k 9 24 0xba172d83fc96554fa53059bc34592042e1f0ab9c064856436f21a06c2e4a210506ee72b868142d1fa708433293082e091517a3e8607de4fa09e90523e216582414aa8201f29687588144b4bac42af8ac5050e1621cf2e70b5054eb10d028bae81e87048212504d8c6a3806290d96c6176874bcd1aba5919448b242870df38ba590383cbf6216562bb826a83d625d0902d8e5d2302c32d3065658243854d60b5d04a0807f31e2d038c8241feed0d83646f21a01fb0a230241f2daac3f6522105dd16c0e16cb415825701cb61b90c0ec2160156d9b022250e97165042c0c06bb93f2a519232211182cde065f6b0c215029bfc16b13757e00c0e32ba09413b8b8468f2cb04163a5e12a1fd111975228e3b6044679dd0f21085e9d1d020a2f0e958c2309ba94aa0b666c2032512e892ea1c0dac5e217440f04b0b05f417f8c20303e4aa163a0fa134a1d02c821d770614386c7874545c15c8ddb4e094eb04b20ba75d2067d0ebc80842b10f88d0edd17846791796c790b83fd4997d3ab853153084a1545066a62f30f482a973bc2e5a2f069b8f23b97b58081a2f508b49b7700c164eb0825613b996061280c5e2b4fe71e05c15f70c99aa60a87fb3a6637f89b5d2fc785b50e680c0d29a04571d542530834533880c2e0710e3e2537358a8023a068c85e69770901247f13b837f81b1de2aa3740cb60651fc40e76bb9783e0906954c9031791c15dd01c111))))
(br 162
(k 8 14 0xaa871286b33dd22fd150420887bc47a3ff3e83494551eaea7d12b5a28086921834b178bb50aaa4a258e255b52c5030e4315470440af7034ea976f25cd4c4009d5ee97550a462d24b81c1a812b4449740acb0803e41a19f75d4b908ae08835eeaa03fdeed218ad487041fe880e256c97f20ff6782a43378aa0d0b8784a936cb440cd7315d9bdd0141a0b9d43a110b63d54f73280e47d083fc5ac20660fc84b0afcba2e80d039e81f97129848bfb5370a009142b06b081f92e91c47588491aad31ed7dbb)
(br 102
(k 6 13 0x222f0248d5a146855b762b59a850ffc6d12258bcef3a17a14bf20085e038e8a72c2f0d8135ac3eece01d9c4736179940b40cd865641137eb4015b2d)
(br 164
(k 7 15 0x1d17e4a64501149bcb3470d82207844020e984426527404224f90dae9a86b0d6c2351b1e83dd72101238f8cd03808444708d381bc42963d528fd74a202471fc11ea0515c9aec1f111ab04a2060743c6b0f9e80c00c2a45260f5d0221e2ff80d44d15380c910223b420393bb0903689a72d84d1e8121c36c1358cc874ba18580a81609f824c51131)
(br 92
(k 9 17 0x11e794e86fdcf72e946044385ea25f90d83623218a5cc870d85ea229f50771eb9818a5eb3a811ad0e232b8a4a728a0cb8585d098c4369df74ba0414751d4bca2a137c468f179be7517b2f442f510b3f06226052ab7d22013a8263a05fce3cf302c4c75319724c1628c881fe4b9afa801288c42d9aa646a15960b94d74a303360584c7e110382247196472d052741c3c0b32826228f0d51c0c448fc074780c41a732ec83fe261681ffe6d33106e0e12088343f01c0406110976acd3161a11943629238bf2e8086c8e0dc02160d239a87853838148e1e12048884729c04261f420981c1b0e8af1405838148f2eb4c6a97220681a6a130d837e75a4b8743609c8d098f6be82febdc5ec2792a831008248afa3a94d5c5fda9b32cae0d4138e9d1694c080669aa84c6e2f0c47dc517f6a6c2d10462aa3729c785a16aa94c2d7181050d40257028741c09a98bce22d3f01e4711df6cc148f40e010f007b4a69b350020e986ce4c065e2d0b59)
(br 84
(k 8 17 0x69a14351f23b7c9d1a9e4462b0a8fc5a8ef3783f63c2a060bf20b216ca147727c87808438940c9fa191109f21b475d08ccb0f80c03ef2600c4708864064f90bf21fcaac561f355d49d69ae15568163f2744a0a02018065c9865d62cd27e86444151bf43e03dd130cb2368b7c13e48577dc1590c087a3fccb855f7058f3f7171582f021f92f0d40f1f87c1fffa8091d220b91348818091ef40054c4c8fbe199b184331b81d22021286d75262c4521b49e982fd0f0d4851aab74f04263e1e4021e070901f0a910c8758f4043c4d26039b7d)
(k 9 17 0x5d0e373d494cd2dbea4c6b0b82ca15b02c2e2fd015212d0440af149ad81c7c2c94cb40e6a3344cb2d31a90a350705a7d42a9d688c3c5c8a8172e05855d2f7f50154c358aa82250b0eac818080a435686e9520ad87a411709447c832011f9f4742d1134c5d9fa65f1499aed16596a2a41015640c5996a4cb2c51a88c59031ce5a2e1e8e3a83b5a21df461f3599656c4614c4c0ff02d0e3f7d171e9e2bd68ae4b2060f65ca68129c1e03593507e817b9f4b40eb3499647b83c07ce410d094b6190b9652669be82a388243904b2061f118420b018bb7988c2159f902c16995408aa84de4b62b0bfa27c8265df70d2905c7a21334f22a310ab32068a86c15618503db23fc8163f0aa260b0d790161fb0da256c1ff42068814c8584433194baa85d1b438ccea130aa135d2fca5e3c970c8321b0d6f1eeaf95081fef54b80818cd110c87e2fc86400aebb8b96c06f9c094a3f308581613972f1a58e348358fee008349d04c1a86370db9826358dc620f906fa85819058ffe5c8cc9488890366ab4039729899926689a44a10c94c5c08e882c03ff44c56e34cd19a4403f3006ba5b16c1fecd13212464e6c2f01b442a94814660c96c17e62f1740ddba6688c4f20c82c0e0cbc83fd26c501908320f668320c8a46242b60dcde0ff2e8041e0e1052a160523865078c74c26215d039b59dd)))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000100400008004001000000000000000000000001, 0x100100101455d5549010000000000000000000000000) :=
(br 156
(k 9 18 0xc3921b0b1c9e61b06de60fd118c6f34687c37c222489647204636a21581c2a171f05c3e15a70106cd50d85c0f366707f39219ca20fd56993c212038aa69e11f15abb6711b242b4e22f62466c4b9d044a4b216c5b0b80888a82e3e5a051ad11c911a440082201870f34654ad009cd8c29954c22212808791125896020b4466c46c60fd130243f4e00ac81807cc38771b05c008885d9dc2651d03af6a3620e8f6090e8d93a3d8246eec372b6b004c20d8e812a24a0886b4394c464c2988a3dec0bbd834b6bb81048a81279d686c0c5ca04e41ab25e1443ef50b1c85c5aa711aa70490c2c94bb0b89472d62f0ad7d409c9640c129ac0cf6129486d4e0d8363e0f96a9d2c5e22008e23d89406a62200c865b117921cbc2e55f6225b8115270a54a02c6d3611770374e590f94e148fbda5825c6aec3f2f13e87c3d97a8d891a1b2885d4e7d0482e2d28964123e2a33b44ca1f2c81a3806b10367d0a87c245aa701a38ce1b074d6034ac6b648715824568eaf7254451152f007514f92c068e2f088025b1527c1)
(k 9 19 0x1e3e0790256b142c7ef6004264fd0bf48e4a5acf053235693802448e27e4e5a0607b29119f86c23011ec2615272396836508acb5aa1ed622e936a8981ff16a4cf7821a89fbc1071f02e3a1b08b059e5e2b4a17b608bc5fa1f1380e610ebea3427b4117b82c0b2b58411150f8223f030fc110f0f938987e0b23e08110f2fb3026a10d87fa8f616982c1217e409c7478fe2fce682f14018c4163f0030f1882d2cf44c1246ad061131aab43b1b225088e4ca72391403cb046a131018bf4c16d912c121e53a943a40848bcd6431fd422f0d4123aaa0a41a010f4b034aa621546272063f09c0e01188bcf5933b84f5a05bfb09eac8ca9300c7e0b11ca5cc288585406660a42c2a03270fcbc0b0102c1aa10187e1fa844cc48e1842c9c5e7a059f5e6811b2d0fc062a8fc3f01628ea0495728582585a04f405808748e81a70ca3a062ff0ff6010f7ea812c862a6290b164167e5a07404a39e2888cddd8088e86c088c41e033d3548848051a9b06a27110ac22070103501938fc03ae471f198e9475387f3e63822590c7f792d8e4610d96c4fb311e42b8f7ae36c1070d54c060200ab4b639074127aa755a1fcbd8380ccc6b2e4b63a0741c6d82032f03f97ba7406660ff53acd1280cbc5729009f8c2291159a3a008fa8a296b27452ae138d4fe3ca98bc2c0751c86293d074941856a02393d4b070187b52978a4027f76b207207ff0eb51109448043ea702c723328b08a4f45102212a75894543aead1b1383f36144bc4ea7c11821b0b59cf67))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000001000400008004001000000000000000000000001, 0x104505101455d5549050014000000000000000000000) :=
(br 84
(k 9 18 0x26710723a1509985ec613d968c22d11ae8c2120783a0fd338ce09e13bca641f51e42520b395818e3ef0b80c4b0af08f82e9b0daec0999caa650b7b1687b1b1f184244b23ecca454d8040c018cd320fd1580400818852c520044cf62a050727344aa237081d1fcbd4aa135e808d5132ab1813ef0b8f83a150041ce500f6313ab7a9f41fae1030cc250d88927058040c559390de44c030361ff83e44c8cb401478aec26b14846676481a3424013088436008199f2e104868897e1184621c907eb84e1384037af50367256f61589cba0bf44f8e098381a06c389602110049c1fa42f0818061b3d8360314a58367b15017ebd97596c42b2af08f8251d08b8c2e1af1d3ee30346848c90087c36fa555e95c5511158cb09818441e1a5ae6004ffb87318aa3084d587ccb1505536bab1174851c550889416308085a2fe4ff61fec01230887f40107eec8aa010888c150087e47c2b8454b1e07fb118b9bd56391587818c90f6111e390f2102703efbcf6370f15130ac07ef1284f8addc8d920639c860d1584cff6c213ba25c7200895dded4a04402ce5504593622606ecc990b1dc44a50dc8c4c84448885c42109ba275d8843c4c01114964c542307ec09abfc6c1b1dc04572e3a2cc843aba00a4abb6b0903a67e92e81c2364b2c242621032f)
(br 76
(k 9 21 0x961be55441331b868361f4380c1272051ec4b138bc12a5393a42f049cb094a06ce0ab0a4725259041be45cb64e6f1b8413fa1c5c5dfa9050cde7aa5cdc0c1f21f1ce6128143f607290dd4a43066370d8bfa80ff09bf92d84952985c3e02eab32062f30d5858522f016520a4aa0d0b99d50041a19c124337cb1d84534a03e5a17338da5ab80a034c8177f2187f1b4b8a45fe31a3cdf32165701636290d790ee1a27028cc430068627349854c2c29258365e0254c5e552dccabc0840bccb21a890581402ee03e412992a9dc4782c5d021a409c8188fd13ece652d504e2f0bc1a77730b4082e72c2d66495a171f184961ec6c7c9909c7178e777872b62e55c6e5382667542777aec2e96366f905c970dcc894c24b12c4a090117838ba093241c0c2f069320106918872ddda2402371b7711034a67b099040709b080205791746e23fd1f2891555c3c89c0eb63e04c5cae0f9be54c3d96c5ddc445704cf62f04caa6f93b8882e572c868160440868140687f486552ed74443ed62a3595c132a8881e722da5c4395c1fb8e018fe162b0283d280a0d098bc13158bcce060cc152e09a7c441a912301a5eb2ee03f426e5058b21a098344433052ea58f60d0340b023d8e41af21be42e1f0bd26135b111521)
(br 146
(k 9 16 0x9d588959c5c072dac40b8de1ddc4427e44404dd8aeac4e2b92c0817086166f2a1b1c8161b4100f8e5b1c938c61b20809570b86c1b574a06a05dd84039280f0e0d9387f92081c2c11139c86e1fb0b9670583972611596f1c15e3c0d281b9282e725b67068251b8104a17890686c6e22ee4208444eea5024ee27e54e377607ec360da7402ee891715b5992971086c022e6b4b939cbb18363bcb975049f40a5c727305825ac08ae59ce71b8841e9f03f6aff1b1fed2f0e2d80439b95915a23159af1cbb59891d09d0e5b2544a63770241184a26942c5d098b8c65d6b0370a421acbbe22103e4837d59120fb6325dac632ea5e1c7403fdbfa50b3b804010858d763ab206208eb1986e4872071d027e91c1f6c62105c129729a748639870246c5b271101a1d8f1157289115eb5809d68aa53250388403b288674b622308b9655c1fe4b4f6034aec6088e61f2453108d81ab1478e436bb2ce35ac6b278115)
(br 178
(k 8 13 0x252a81cc24e9652e4b210b8e255098d85430954b6162b9912dea1c87133bbb2439c7104fe55749ad7f73e3a0240fb2583c2616c20e4bfb308e8a8085b3c81cee59384567717390b636251480f0f83f44ca5eb3b858561307867c899dc2c85cc6364824794381215433483f93186c124e0fd3858e09b9c13bb0f83f4b6aa06c4a961b8a63907e8e807e898a8090e6b128d2150d8057626477711)
(br 186
(k 8 17 0x1f20216c909ca40d61003a6c911861270a93a02271a00966c40b0149c840b204290b2706c561758974047c0d858f20b8942c044e0606679019858c4caa2195674230277e238d5887c0649fb9e4bf749addc36020844bd10098c4c1b552043f900954549c440283456790582125bb83f60b27cc6afc1190b54232ecb0be43646836eef16880da357e5d0d11bbbc4869c77104f24281175120d0361c36165f9f436069181fe22063448564210dc2201a71f47)
(k 9 19 0x17442bf0f80d2302d64fa670301a0f99eb754ee610a84807cdf846b33ea9c6d226109831b08c23b621dd922e570d87494c90da943ad601d84821b439ac542438496f5e7378585495208b8de198b8547f1d8701faf5709043a8f1740fb438b823eb2c8ade444a752e0f97ab3b58180481fa13851d00b9332a0a1c8a060d874170e83f5ac0e85cfa0fd238a86eba3e02599f51a4aaec467d1f6446b0bb08a7cc9702c8c3dce6442a89094422607c7512039247851bcf210acc3f92183f9550b3b81c7d1f4ccaa390d158e26f1acde1fc85816071702c0b1342bc8081a010b81fc8587e450a8e06e60182c330b8840da598412160fd13302677883f62942e4a4b10aec2d54528d8540e030106b030b81ce4ac12c2a263e204fa368d09052721c6e2702a4ec6090a6c6090ad0b8858c4a66795b0250cd200c1204d6ea88496152707e87f90e9c4090182a1b27f70cfb66c286d4c036685e740e818ff2ceaa2243678b1c032df08a92f2434677aa3c1b0e9ac35ac42f922a33bb84827fe499c271283f5c20b9fdd30e04b24baf50a955ac0c6b25d38081503a035b34b18843601854421737132a8e30a95a97aa1b1082eaa4e3c50e37153582e1bb106cce961d010c70b8abc4242ffab59f847c5d06ddc96554706705887c43a1c98c1fa060e84a1d0dbb8f5776b258a61315010031200ab4262a7b88f4e5d850d2311))))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000001400008004001000000000000000000000001, 0x100111101455d5549010000000000000000000000000) :=
(br 92
(br 164
(k 8 20 0x708368504cc8fc063303c528d0cc0c4c0a10c2c660918e059bec0f8f1569d128786c16509becad8fe54b6684e8f31819a28d0daf8996a408074b43a944a265d8f31829894a0486c1b31018cc2c1398c0c972c88cc4e55d066315949af82a38628903d7c5ae88c436121880cee08cc58a093d0dc798c44930fe54a668e8b6336101cfe18874946a1fd0ba83aa5318fe96039fd2ec20e86e357c3f984747e1b0c41e7fa116d7dc4041d318f25a9acc44e720d4f43a61012b)
(k 9 20 0xe61f94c660d029685a40bac375a0ccf2ae55b7df988244713804c5149acc5960543a090f024c4527a4612e34145849c3a15130f4274a61d2e2596cf44c366203fc3096c3cf4d61207aca1b130480444d43d0fc02474684c3c22488343f0d968734bc68747a0684c1e5a0ff0248cc68418b2d56270a878bfe4f4f82314816eae7329381412c3d4ce2613104ebd7287a4c241882c34309889c26b66a25b34e20212cc51cf5640b89871039944cc5960c4123f08e691431558acea0d1d6d4750132d1d8475659748647184252f8e713d5f06286ab07a0b1a8d8942a4e0fc6299cd0bfe86668549dacc61d42c1985b349c1a0511f20f43c0ff3f448b22fef49881513bf83ae202960a66a26010c41246a11107b560b9fd5631748dd043086c2c3d0102a588d01a131a3d386a372b90b4e63048096c87a9c67c8dfea6050257c152f8e47f42020d4b25a1b84a3846c41d148e62a39834022204c56720186814223b91e387719a045601350fc1a0981c066201594886a910096856fe04d2ee623804cc0f310744684270fe7a770a9ac009eaff94376a1584d152ebec20f4bb6a118069ab947e053d58ac9751a1e5897405185d4ff6abe0dc14c20d030041f89dd402730fa70fc02b1c3d9a622d4fc0a4e1855c071b9863c444c0697c1e5d53a381a2f9ce3c8e220886cc23729dac07bc010043c476ca34365d0884d7c068a962c8067512918a433529651a0a44a8d0e988444ef239844635a260d4461a8199bf80e4702806114b9d436593988cdc11b98440ad67f770bb3))
(br 88
(k 7 14 0x11da669508f8910500cbe351993e0f80d1c660a4e1a9261b048fab48512885d4e52dab50a2571010e43952a5c9c19734d526108f809587e9101e96d74d53e0ff160415432e0e814ea0dd1c7f3acfd68586f2192d76d4c4531167)
(br 164
(br 155
(k 7 12 0x149ac4a19a366a23ae98c27320d884e4124e8721c90f1879389c8e80a3f88c754a216b128b6f55294af53761010747100474c30a1c8488e06660d814120420387134f8242913ae87879ad1aa74ba028e4370e09b507fe9f2e84c03639731)
(br 90
(k 8 18 0x748e6b0f93281308d4cd4bafafe4050096d1e3d25cbf008be43f33e0d8df3e4087159058385c38b8ed416b73600e1e961105d99a2290d8453e8105a5eb4810521d871b8f4c60b4b0845f24321d2eab1e9be7f14468f51e9f29a06b4b2a106f8703ee3c0fe83fec63d0447e439fc50321c0e2fc93aad08e245f99703b0e1b15cdfa2970fdab357c4c02c6d2cde6b1280b77db84de7a1dc6cb26a098d40c710296a355901a385b7f028962501857e96ed496250fe81b8196c2e3aa525b183a290da789c692e2188206de0181543573f4e628b6a72125cb514894fc9601f2263502a5cea16a0f9134b8d57c975b3d6061e34350890c962516a7e25473d02e7e59668dce53a96e5d857417cd404bf910767c1f5d09)
(k 9 17 0xfc3eb10da34a2ae23c12721483ca3d30e47825a404e685c066e2892c09871ba194e8d25b18530581dd40fe4b2935051c8d8a53184c148414829c442396b17c1609250720e293f8d4bec269afc3531ac84c0ca5218f2cd35318c6217f4084c3a84c6c7509c485843a510dd4210186ff515a91604fc3a9f848e664612586c692dc69443902d4d3a9766c784a4b6318f3207118e424449c3f0744d3e1c8fc3a1f875d41ea28a6cd1d3096c46fe122b5d79a073c94cea6a2c81d2203ba90875289a84c851a824ea3a8d8fe8f5b0bb08260dafcd4847c596683a21230243e61a1710e4d62d95cd4174683935e6a5d5c7437bf82ed62981c4c84b50e84c940dab5fc7e3909a292e1335b0af80802a70a2455395c04f4462e8ba771e94d847c0761c3e631b86e143086cf49c251fc266f0d8e809d4244e8fc9c8109829d40c994e8bf49a3829d4210d89f63917e267f4b0e8fec20201dfc1275235f33)))
(k 9 17 0x3763688f4de4e0742e6b010a49c136394f157c23068a60107ecc6138845d2203a6b8737ae4057c01046a101139b8b7730a0fd001b313802635f0238f0a261bc50f0a513273785fa698b4210bec3c045f3587ec3785c363d088149c1a389fc041317e807153f87ef147c3881d2e6e233f8443210c4c9e9c4b02c3a9a51f22ec6086840b8aba52e267385cb6e22d51acd210882d2f1e02a1d198d63370a486de07fcc60b4b9bc0ff93fa11bd01d320a98d6a0b0d02c1a21379d52eee4cbfa04f117fccabf1b0e62008342fb1fc115b0b83cb25a050b6070bec8437d92eb6070045e8406f9918f4210696c4690876844673a84467b6a6220bcd2221308b4b20a85c3a2119828c8219eb54942a630023a170bec4200bac42938d0f0eff128f5cf9a0949cc72e3d42fb0500835e36a62be8e00e0226a10d8f405d4c4e3d1348968260848f0f1e899381b84110086c2051f23737eaa7d620075563920440c3c36263e0e8c27e75038ac1a0724256b0898ac0a4e13646274d4f44c043550a38bf355082e1e08807140b8dcbf61d50be436263e03c8e3a79b088709404c2270f3d09ed51))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000000400008004001000000000000000000000001, 0x100111111455d5549010000000000000000000000000) :=
(br 162
(k 9 20 0x34c268116cb2110e918d31102955038a25dd59200ff972e8bdd4320f5ed02192a8f95ecc04b2e5b750fcde2e3aa5bd80a3f4ca5c57119b0c91ee83a6b12b844485cd49c228c85d9e0c9ac2e053ccc83d0eaca4c126b0bb04bce4f513af65d7b852b97b93aa85e179549cd46b25a5562ae2287cb63aa1c3eae0e25ed53a87cf42e4eb50907fe9d178ba5b1793e08576ba3f40f915e3c5525a3c0f4bf44421f5727131116c2f67b84130fe8ab9ee4ffc7829270908f113097864567213829991e796b87bca994652783fad58d5715d5ae58f18496211f2051a9947bdc144c0fb5aacb50ea1cd61f55888491b82621ac2ede12c799e1eb585ce4ae1385f1e3dcbcea5b56ab95404eb55cab0222099ec7540a585e72a52cb0ee85ecd5a85edd5a81f23109cb1d72e909c4274b07515bcf58f04c3a223aa94c223cc4ea962c58a5e0bf55a08c091e66409389c684340899d7748dc123cad5c15dea2b89979eb143a17eea942f315637e790991ec15a80f248d239925c0e7194c0ec23c84e64538131093f09c08abbf84a666f1c856e919989ac1feb1c252ba99fc96a503b0897271886b1d75a97d4052b21cea53573507e27129ac6bad3d25a94f1049ad5d14059c0560102854110e8c5baca1ef6850142f8112e550f228e87eaeb3662bbdcd6359f8140f1705dd4050fc0b965d04862267a0d5ee31111f9744a3a1fc0a7a023a831133d0e838092e83c747f449e9c8e2751884c06962180c010383e5ae09a567bb)
(br 186
(k 6 10 0x16cad102f4c629fc846a136eaee6c32008bc6a7f022f6270cca6c908834bc2f35511ba37628bc0f0190ae800fb9cc320f97bb323)
(br 168
(k 9 20 0x18a7725874ea0989435813a938068162a9c3a8e1bc2301a1b58947383c6a4b31178e8521f15494b7020eb5c5e03e44e356b190f53d0fe5345129bd740ce568a595c7f40954d63054d2a350a74482964e160708fe5fc6e4b2112d5c04160e23f4ae4b6b88f2a8048231e923e5820c81c623e0a23e4aa439056a6f2b808355d409385a39d22118572010ead81c7906e6b0e82fb82f0707d6c2729b508f565d2a9e514640110955c5027201606ba03804f299d10b92113295d4065e1785e07614c85e03fb4e2f75d740bd9fb3b645b0cfdcd4b818b66233c9bdd9e0df32331886631b305068c84a37184fc1a0317229671c83465ac750fcc209670cab8139e96dec1ee6cce7a0fc95dc06d61e00c622f0f4359a7b1c8fc3906bcb5864af020f87b69928d647c91d98aa5b670940a556093249a05dc323d67078de6e060095c03559b8de575514ce702960fe556c12b912c10395d1f28e17ba1499a97179f9141a3b984358fe5fd2e0fedc45d2783c9c4132a3833f391e644133104de1220995ef741317fcca22b3a98556f1847f23f730b0557b1bba82c66828e416fe0784c5fe008d59c0287e2671314b12c0b1ca0a3805aa8cc5e071fc9d5ea059fb98e88a2f068fce6184cc55730b0960a3f0e4bce6471d8129cca16a967e090f42c29f29ab385fa6af7601b2426d107d92132b84fb4095cc43f35834014c80dca0927d541a163dc08bcaf67ba1d1ba62472783c7b2b81e2ff3dbb0ee1dc521a1)
(k 7 12 0x2f4d824713f874ea38874a27200944221e84cee714a838e7d4118e7d45e5f90ae021ff8f71e17b8401089e5d4277f09e5829ad1e89587dc076b9caea8502c390082cae277f05e220b5389c4d142f138ffc07615367))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000100400008004000100000000000000000000001, 0x100000101455d5549011000000000000000000000000) :=
(br 88
(k 8 18 0x6fd0fc86f2f654195a0185a6e0bb33387eaf06a68af068fcce0f59c445a061ad1daebd1e8b76d953e2bc3fe9f0915e0ff904c60a42c4db52080cb5b60df42d0747a21c6e9a910da98b512caaf1940304abcdc540545aa18b2b8fc3b6667035391f8350687258f737bc8a0b006cb5e8250abc390750e4b1100a28d6829f4634ce4ce339f8d6228dcd62fd23ee8c67af03aa3af110fc498e406ce5ea114c066523eebc5a520e40c5a08a3a6b03a30ce0689af1795e128219db62f65168ca41448b6bc12b6c0e8d3e54268bc5fb1aa9d3c1125a8c7fb15cf)
(br 164
(k 8 15 0x2890c94222c8255e57bdd28b27b4b1a8aeb13b8947a1b0a6ad493d8e25b52bbd7978049e8fcbc274bce4f6530cc5e3a4baf164dea17d290bcd6090e8d64b0fc94c262258d4520c4d4123349d0be8121d25876290486c974f5e82124ed5e5108afa951f43a3d4a84888074d538cc620ed0c662f149d564fc0c0fca2492750e8451f8e9d4c4a10a4d406074ee6aad117d12a651108a921b1c5dc511d2f01d7a787a091a80126874120e48888195e3d018727e820c5346b4218831c51994d5eb2114fa307ab2af14a4b04d8879160f046bcb252b7cf)
(br 156
(k 8 20 0x86cf095a72f6b1d2720d4086c0c0da34a62e0781b3c544186f941b0f4a80c790b8ed131a069025e03402553b4081b2d981b07326d8a7af482150fc89eda06c8d0d9dec44a161e817b0a42a1d0d804da5e13c4a410b1c89902295281c3a2f01f961f9068b4020689afc0d790300c0b1c998161480c5f2e60185cf20d13408be0c731ca0c06134f84a880389a8afc41a8afdeae504d2342062b5674e5e03c5e9e07149eae11783c2250c46e10fc9b40f138d1508b43150e84d477a13fc0e2f368a65217cc18c71351b3e85ec0f09110020b8d01a4117d8d82e0bb68368d47a7234360e534275aa109af511bba84b40c0f08c9a2d0a21f2289278a65101a2456360c2941ff410a8446c0623097d)
(br 150
(k 8 18 0x492683b493790d9e4b4a26add365105ca2491cb096e3d25830b2a52bd98f44e24c394acf25419442712b3cfd2c1d128867d8306c0b1d0e2867e1ca8a5a0821d2e54627a4a8f44e6f4088a0c4f5f506cc07f66b3d0d91add221221831a1a50661eabfd4ab70f4b3b83d510bfdcb064888ca63a1cc08e6391f8ac66fa9a027dbacf5f47d1d3910cf2a104efa011d91874fd640c20a0f3408a349afa3e807cbbced34274304a095d12269ec5c3c092843ca96cf34f62e3e9bcf84e00cae890f0360f03ef4122cdc2eca01a24179bf71347fb35e787a0365bb21e6d1a89a7b13fd7a4936cf6db060bf4231d409f40d44541a8063507396843d50e282ecc00d0a0dec05c4e833980cfe3c3f1cbea04330b4d4f)
(br 102
(k 6 11 0x5b8bdb42dc3db45fe7ab12884c0bc3d3e7a5118c980a8085f24317b84f5640b1b4c41a048564c2c8b23a0f0ba04bc2983d7a5b6e0117f82693b14d)
(k 9 18 0x17fe635107a0f5e9042c0b1db32d542d741a1c5e00edcfe1faf482e22fd3318fe074e80e73335080ea101d42038d8f0be06cd340d984061d0ec3bae3780cbff46f982f0f93b3a700e2f2791225a7af5b545ec8110c923b4086896410d859fc3b0687a3f20a949e1681295fd341d8181caa61204fc161988c6aff662618e772d04f93fb0b1f34d439894dc17226281e1496836070aa783ff1d819a8c241378f6869c3f0382c39ce82dea792902c7fd3b9181501c6d0806b10760eb11c82c112912c069e199ccc2c7158d37130a44ee2816011996a4587cc284cce65b265fa44375f844623da111849023c9fc0725310660d035e40c33039893a33770761b31034479ccc44f8a2d03531300c1a0345a3f030e8c452966b07e062a0ef8aad1cc342fe9f818390312a78062a1f9cca4f48ce743804a246b684e1481dc4160d0a63f039698898031486a4c7e0b4fc027a47060e4cd7e05834e6a6310da441f878c48c2535f43910452c71b82dcc7f1199804150fc07c9942b166b2781825629f0e36a77378664508a4ec20799466720613c5fb2d184160d0f8310e7c0f093d00a689ed14f83a1b00c3cc209f6c207319f8040316a79e83415cea1de51a838de39069b83b3ad09fd54751fe05842f3fb323c3f06baa04773662b20be4a26b1c4b3131784a1a7a1f8ff62fa7012c2490bc4a820e994a43517a794e011f80e0ece49fed3078fcf40c371a8bc430e27e6b039b2246a090ec0c096b00c12016107e06091d3d688bfc0186a9ea107f8bc2f3443f37e7fb5995))))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000000400008004000100001000000000000000001, 0x100001101455d5549011000000000000000000000000) :=
(br 84
(k 5 13 0x1e17c8ab278845f2062ffc049acbaa50125a868c091790b2c0114846c6dc9b63)
(br 94
(k 9 18 0xeea50bf40e090034b3b04bc85e0d2781a3b3d826f4a504faaac2f068255c593995c1226550b034aa57178240704bb88922670ee5e1d3cac8258272478245ea512cee47968bedcaa0a049ed4a0bd1317d88ade640f90151c1a048aab27b4c8368c55028341be43b324b148881a1104addde4c5e0491cf60680ff9d1121edc17ce0b2d7c9f2fdba262906b989b42afc3cc6c11fc2346024066327c283d7ce6244703b99238492f740a4f0990f02a7d56128f2251c1d06959198c459ad0e06a641fe1d09b717009dd429ec4c4b0b22d07f9ec0f1300c8f7434475398d969f156061611d4676890d01aee121d330ed2e592ba3c5942a9c3d820305a1a05552140a136e4f87b04cc898ccc21da1d12090d730e54ed2a5c2c1a7733978962930874090262c1e0ecceb29bdd99285cc8f2f3941)
(k 9 17 0x17cb741263588f62f591629a0951db96e47de09ba6eb38257ad14fc80f05224650087af69d820bd9c790d02e0776942c9ec1deeb387a582e0f4f0dc74c5a1d124a006941f21d202432aa1d9d2c894b996ac0909946c149982bece558354a07c80d4ea3fd1207c8049504092aca555868ac7255650ab56f567373b11da265179540923b44c668a7e5dc4467008020d2a86e4b318048a5517b3b442d021b88b5818660ce85eba512c6f90499c14b10480cca6739899322533aa85892655699ec16eb582f04a2abc09e4090188c572a8352c44a404859ac9657088ccaa0d0da1610c2e94ee0824b030485809541ab26314a2f0685a04236ec25980ccaa74286519d545fb68818cb4e2f918c1bf41f2a11fd9b45f62a80b991481c0105a8c0ff2a92285a707fc0cf6052f93d9f04093585f204d885fe01ac4551165b71d)))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000010000400008004000100000000000000000000001, 0x100001101455d5549011000001000000000000000000) :=
(br 102
(k 5 9 0xae1a5f23cae1704b2c3fa17c82f0d0883c3b0882a076e85f2030aca51)
(br 90
(k 9 20 0x3c01c78bc078bfe96e2a20bc3a5589596cc656ec6805ada3cb56517d994d2e51d36d4d0162f02fcece9c2624895ba21e98c2051f86ecb66b2034eaa1118d1932c81d99468c9b6bb7462b2d9f081102b28241542d35ae5932eeaf99cb520c365fd228d40ed34be66eb308d4ea161d164e2093f0ee161ad98a34226110f47083fa3d0da9fd4a78a35671b5b2e92bf4926ca586f0986e2e3437929e8134e11b16594d832ac3a83024de4a0d825257c4540b38de298dd4e927383d1a831dbd050058144ced0e1b0f51b4c28868146d8d52c3d060f43ccb460aed4713448e61253781f61d228783d07a5a268db49d1a81c2fcdf89a68de3d0b60a9a479344d9c4714d7aa31ba6ac8187637069848637c18ce750b32d0f3381c4c09a6a9d4c1a89ab57e03edd22d81ce2456d09a6869640c418e8244b1b054105fd10d144b350d01416ea06ab40505a6f58ac21ecc0c92088f4ca862600d420a7515c9a261167297d)
(br 150
(k 8 20 0xc0300337c97f4cbdefaaf2bc076faaf4b3b8758a4d072c878de7332a3c7d0d088a6aa0604453af0f08422fa2a244423b0ed0e212485be8290e43beabcd6126e2981a21338180e033787f6590f01ada7510c421e36c18078d9342d9a67037d04e8dfa9a061b2d42884ba5900c361e4ecd657058680596bc2fe95e9706c7ff019b9543c25046719c3c65034021b90d2c09874191a4b1360d0e37050f21c7a69812834d50b6994ce11030244335b04140682fa01d7a2836115f61c4541066d31e825f534a726b28b8af1b21482bac50d33d2ebea68c71fecb5422e94c2f5f0619756a15d0360fe87756825350d789d4c83d3b8edb63dd612fccccce9afa0669a45428500d2210934060a417d0951)
(br 84
(k 9 16 0xd534220d01ff8fd4d35ea9101b161101a73628d53404ffe0e158d4a40d9b23d4181bd95e9ba69623d4787f6270a0a1e01306c591e146a3f0d59c221f4200a61cb3d6c90526830936c07d8ed6a0565048834b07452c70f4986b17e5268a1a0785c5817f42a1a2fd730444d0d8f51e0b088d4121e6567030cbbd05c923d1f87828d40b91617ea48f4c23f0f1c4c282469b46e2a0e22c8e1e5211c03b2364181a3b02a584b6f1ada8560501f6b565d304fcde8f76c23e46ff17d8f57e1be58786e2c33ec26070d1da1c56e6065a0e88b00c287f43b059f5622590441e158a68daf45e96ae87d0f02e4c0580af48eba2eb68bd2ee582ada029842a41012f4fa0adac1a55411843c5515ab08c38c78ac1a552858455154da52d83107a6499c4aa530a9045ffd888574bc25259dc5e871b42ea5a94da836f2840ec2b17969b1e2f0d0884d6d17aa8cb47d854d607d8d63b411b6ba6d531063a6f36dac1d1532c1f562be903b560e975ac6d308ab28081842bd03fb1a108761a5e8a4fa23266d09af)
(br 144
(br 164
(k 7 14 0x21f85d32a5a16991612d1406c44b3bb4c6c0394d322908a3fea9a674c6d3428414756a29089e8021b35104458706c4249b5090f2d4760fe86c8b4b89a0b088d9b89a358714c26974104835a71e9266b8f42c6a8e116503)
(br 106
(k 9 18 0x10aa7048d40d0586c0ecdc2d9a96b52fa381bd2f04420a0d3d00d3a8596a081200ff5f60859841397062740d91e4c1ff8e1fc94259091262c848b4de67a68f052ea0d350f114609674c0ff056504282835382422ceb3429054761a6a0903b2d2c85c7878985b3b3590c3b0da1d4c6b2197f42d0380e966e459ac12874502c8b12068ee795a90e6beb0b045458791e3c69ac86facdc4ea2a98284907299dc0f4581f60360f4b389694d0512389040e5fd13a0e8a1a22b44de259136a4ea2858c72ccc9141a6e22a9829988a114dc14c2560b60c0b378241a02ced0468859248a09370953a590526e450506b68590b730f134d11d1e6f3b91625825b582509d6330fe4165357f9d63a43cd6c14d1b41077851b41a1d15121b5e0520721a3c3c4cca3b19b0aadaf11)
(k 9 18 0x41a26806c427e54a36490ea34023d04402ab21d8a28ae0ee146a4357a29660c2483e46a093993facd10876221aa1c385f3302fe858fd0e2e454d0348a1d1d9a9d421010426e250baba58252290ddc7a3b8887ac22ca48421dd2494ae962cc9611135c524424330c1da88307fd150eb51b842ca27fdce0481c7601872c496ab218927e1f88ff238fd7c03068745092451153f31624894030e5784d8b008d886765903666533b8ee152cdc0b24486423fb50f05094b61243d1b422b80a5fd7681a1169bb43fe6b2100ff90b1c4906838420a1e96109ac0ec20050e7521358c235124420a11cd074458784886bc051acb9b8e261438c2ae3706ad32bc22a66187044c2ae66804761b3715eee3d090f358b84707fce3064b32c48a859154c9bc9a07a19ac15490ffa57868443aa143c14dc470157c09a18acd51432d3c49483f90ec3ca61bc044184c6a4d2d1843a3b094428e0ba58799421419850c2c39a18ecdf6a1f90d420d00a28383b1f884b405fe0d10d56153452e1534b2360b9f8843d4e0a05f62153878486f9069ac0f432900172e665375b6a6a9c868348878108280e0213497321a6629c6d82218f0428e0d2b2d14e210f09af41)))
(k 9 20 0x90890c0ea55dd0b5965c485c0530b28ba090172d4d6d6bc2809152192cde0ccaa3559148be6c3f890b908e203a052cee085134a1d1128707f5b4865d832f11f6292097c07e85e810197c9485548d41a1cba0907f44b208842d59033d14d37956242c59791644289811048f17aca24a5095700347854bfa2dabd1b57b0a2585421419301d642f964841fd093b0d05e825f4482e104be1741b6968244b01a0cc21d07f998f2ca1ba241dc8ff0fe94f7e4de13b02ca63b1ba1c0905b08b88f4904ab82e897906c76140485108345e034863b852aa28dc6398f363b5ec2884232997956fc37448743b2aaf4362f2109110de0d04908dc5f44934b2428860c9d0841d2c2c4904acd8e218f08a7f98108ae9c703912912e9660d0e411d0350604af8161d084dfe9d3290d050221525146eee041dd2109214bebd16a3847852c824431e760a234dd0e830141690858747682042769b855305ab29342b28960a8ec653088905c2c1a35345c9d2ca980d0b3c8ac021d749540b834b43a7682da1951a17d81da1d4f86145eda00d21414496ac8aa2f10c98d8bfebcce3d))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000100000400008004000100000000000000000000001, 0x100101101455d5549011000001000000000000000000) :=
(br 102
(k 4 5 0x125292f7439179eca4dd0e8f69e5fc1)
(br 150
(k 9 20 0x35c114ecea0eb2a11347a01e446d42fa04446dd1b0258799404161101e510108bb8c46c111f86df64c2091455ab001c51b0f4f9f42c2490d32367eb26e93a7e0102f1534a7508c444b1b44f4140c3b04a37d8054e2ff7742510b751c1c6c06e96771b1e83c98141d4d85122ee4ca077411af3e8f4650ae1c6308becfe087d4391c6c274393442173d30422af0d8195677076367f00916011d359c836609285f26b0b1fa08094821e0e493598c7a36623180c1f8966502363d2c8ee9931dd0900cba1343c0b0881856c27a0440f045d134f582114f00c005f5fc7e531cacb04a2366a0193c0089c238a8a170491eda019b4998f24e242eca2c93c593692c09dd0fd3c1c0662c10b2363f08d24421f8f4420a1e80fd93104a2422062c892210dc7b5d3c03c17d5f)
(br 162
(k 9 19 0x7c8d41fe433d09905038fc722113edba0108b8a58021e8049e3a215a8423d0e9f8e41becc6017b018bc440ffc149e290a6046a205d664008189c22fe171229a642b2916622fe070754a3d2f3845e1f92acb23b258f4e44b9d6955a2f088ec96024c8741103e56b564b0a4f5b514028e4c2451ac0c02b198734963796c3c232d81e8f4b318e99a4b23dae0ff4bafe56456ccb15261d1d47eb2266ba5da6264963d8911f6dfb20e89bd9ba2903fc0e98d4a4f92f3754a99178a48c241d87b74570ea1dbb9a049244496da6219ade29219e8de052d81c2902a19252c3f134ffe0e9241411294510c430510ca40da18952c10d34ffe92623a4871221a2899b5448c60a4e4b9fcea44874494505264fccc8927c4c441e98c923f8ac1f21eb29676411ff1a9a07b1e6f31b9c3eb53e2611310303a2e84c14421e31b2d3e47030847f45189123102514220624c260611293d2301b4687a58cd1d528f4062ac962901ac46c7ac18b450976a219263c066222d94631223c4626356088a7be87d8d318119925874c63608a48138e8d98cbc07c856fa47119484646878a4147dc106d821106c1c0c1b3689687588ca3617cc78aa6fc14f11facb07f5ae01b7436c61d83f60f27a6e7e26bc4780f947cca0413ba12c1c0a4c92c7f91eee93fc991eb341607d90e211a83e487178744f1eda6309fe0907aa525ee89c47e82b6988dd2292ce7118241103e4164b99294968a362289c74048ec091b6d210faf0447a4b248e51e272b874470061c14c6fa6e86a8f7d4f17)
(br 168
(k 8 18 0x3bc1238e711d29dd95047707606366d3d8781304cea66060ec9cd5f4133a89ce5639989a3fe8bd3a7f2d59af703a1ef727ecc89a3b7396d1e23e50e1d632a92e046f06e0f4f819051c6d8193ed4c6409263cc54f91be9887fd14924375e3f8c7753fcc8965b8107fe81af7b05314ae25ba9dcc205184921228216060e848455294c2ff1d874122f1b6e87d78710147f6230f7d0101402b51d852a70dbe83782c0836d3408a5f794dd0dd23eebc3cfbca9f091023a268772b84e6da61e2349876bcbc551d9f40e713539002a5178cd2f2980cd4614f02ba83a028a5d4aea58108a76570e898767502b8836291a81c2ff14c46a751d463131acc8cc0c14a291b4301f28d53c33237d3f)
(br 156
(k 9 21 0x43a1758942d703e49903e4841ccc8820f92383a0b009249edd17fa6b680a1111405ec410b87417991041fd0843aad1243a9a7201334a67b116d2f1ae3a449143ff7b930e72f11428552f428e91e010417b8f0fcbba969cdd2082c4a428ea945b0589c2736a28940b82c8a8e8203904743f2121bf57e0fe8d14d58e5a9c2aa6a64025087f442117b4b1264b0b088021110b74254e06708964ff094171b8e45f62ff074eeb376c989e208085c56f61305313050ba4cf6292081774889043c725e1564b012a8589c2213035102702904530a0a616c43c4291c440c4221ca24f3f87822510304e4b128780d042609c3cacc72389d4e0a294e2090f011b1271e6f11d35431afa108520926fd0fad2f03b4b9bf43e1446b28278bc6878490e9bf4218d70cfbd80bcc88a94de4912ee83a24cbdea2b65c79124501015bc25c6b2d1ca50e9ba45129043f2126e91e09a765819c24701e022b7b0bc0626a2361ffdf48c2914f7e0e83faa71b3d8781e514686c2405fe1e36824c8361e8d08c23390e4529d07a51b53e1186c3ddc825e0a61b0f4f8bc2c0f110303b03238a4374bba7d631dcf60300282931dcbc072e4f044ec93328720034b2e8741070168211449d8826544a78fec0b0883fc411b8481144818ac0a017dc1)
(k 9 19 0x1a96d4afe97028a67f1ad892c3f9dcea0e050040b6238a59ffc8d1a8243fb5388d8b0d816c40702804050da3a58e8051d1160107002ab588741c2462361fc692882015692e7f1a812158720a0985568d4ffe360fc1c0a3a7a1d9dc6214d9a77258d851c58d07490026a4ca7c03e43a567535498387f6052104b43379380a3a8acffe538fec431334c0fef144a567509f29887e310747a566a1129021394c898d4fe750091ae50da14141c899d40200828d41ab14040a337f410261b2369ca7e5311a9480e01614fec50f14c98856689a346a493f80452234226a3c4d1308626753f04886750b0792b408292e793f331a21e2160a9cca4081ce209cc932667e4e1bd1e1bec536f47b6f144c4eb96040bf50f8a762b0f4613cbd46f918c3fe0f8d4fb6c4d3542620288b4113e5afcc10fc9c1632db23d85336505f932a67067c05728acc54e0fd561e128e3fab53a14c535a01c539b2623d4c5262262214dfd0218ba8acd40c7a8743c771f844311be4de18b18c66f9f130301f8e838143cd629037fa88483fe2189c4322888791c17f9eb8a6213844a2ca060180484f48c1b218940587e054b6f331487a12c7a866f29029387a2240a644312874f44cda9489a8f3a8386f8da13106f3d688ac1f94d23c4c22060fdd47214874ac226a04594271a8ccde1103c14f))))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000040400008004000100000000000000000000001, 0x101101101455d5549011000001000000000000000000) :=
(br 88
(k 7 14 0x841a036997d946aa10d4ca59058539aa7a2806028a9b87f352c87f352c942332ce6f7914168200c8e11455f05a1aa0c128265bd1fc56054f91004030a99624030a9b82b350de450435014ad3d35f404875040b3b8157a110a8744d2993c0a394502a1b438e95c7900c74850595135ecf)
(br 156
(k 8 16 0x202c0fd23c985cb59651368566e90c56011384615ec07f2668105884574e061b882a13d90848d380c4889ccd164282879f0901d3b0a819ed0a539ec9952818daf44d0291a051cb683cba01af42544088117b01868d9b40506a954c8429c78ecac8c0d8e5e68214c9141e52167805808e4ccaaca24c841b0ec8bdac84d872416eb2c6cda020501edd4dd38159614068d0834e473290b3c32c241e469b5163)
(br 144
(k 9 17 0x144f41098574a23f1c493a1188a718c389564a22d1b06c026110c1262171f884a27a0c442ba27008861713a0c427a0a1e509c54a5900456fe24c46b25d0b823592e88414831682e5927d9e5fcf5040fe4e6c5168f2892fed08fe2d351e4f3352f8248c351421e36669ba2564a22a1b4620ff1e944360d439868d46246770c4f4374e5ff30c542d3728210d6241fe7ab29e0584910a9d230e251692653885221e2d41071645a3b0374c2d35030225f00cbfa1e2a2f8b2060023f916998adfc5da14f09e92210a8451b93c3cca31350373e3ba789eba15f31428a2d44c98791a879e69f231a02c5d0518e022b02bfa081619ba834312289e3c4f84514240c75528e68b592e82454770a8be45009940635188160d3a8046246b218aea791e9902a84fe0311b142180d164cab7395c0615438485c3cf4489a8f4a11b2856457d9e5027f234143140d294250a085c542d2cbbf98071ed0af40f0a9180cb207fa44248d1e81fa793f8acef279b66057223b0e9447e264ee4a6381cee960a1e11a1cdebd6898c0c16802c88fcbe5a0e1e2257c0e0c059561a2b03350cca6f32f89d0d009a93a053957c6b062a03dce511899427036d06d8318a48d574032b4f19abe591a83fd3fb14e2039fcac74ab02a1a0533096ab6d21b648a6201f21ae6344149c8b069dc621d2b030e23a364d4c6090327b5956413f84322989cc4e064e80454030087415449049edae306189cc020695b08811d8e90c1d219841c208ebf8122a4f253d4d)
(k 8 16 0x1fda6c04c61d5423fb5f4285a85066156542803f40c633e7be74e2643b562b1f83f915bf803868747fb3422aca2223dca2ea7908868abd89303f45a35511ccbe17c04e64f9a5284510b868ae649b034b5565f1a80c547aba2cc8e6a99073a723a098e7c17f8dd43a7c2a0e03b33d090eeea0dd13af904e60ff3d1fc01a09e97e7c2c3b2a9ca842853206d1753f1853e3995c2c72076370a879a99401139cdd47515c061d9deac2c7266823f9d542734cc4908fe09768e27f2b874c41d41c720255a1284621899443e64617f5d655d30ecf7132163b9b0376854d45fe39aac7b3ad086245530d59))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000001000400008004000100000000000000000000001, 0x101101501455d5549011000001000000000000000000) :=
(br 102
(k 5 9 0x14c96a2dd328769b08f742ff07544090792d4a52c60a76c0ff5398c2d17fe08812f59)
(br 88
(k 7 14 0x2593c0311e4c5e823711442111049c0e80954234e0754a774502cee8223c848a9e152f11c02568e73b85c88bc1d4d4123c3ae71bc3818c6b327afb29a60196ce29a91015338b138457c9e08e0a4f4180cb5b4328474d508441a7606011dc24dc0327a64223b00a282136e393c29c180d1403049b95922a110932831d80cb455b5c5a06ca9f417d)
(br 80
(k 8 20 0x990f0460303fc3c3c8a89824a7025e413114194e834997e7f46fcb103a17e132d3824220bb4482892f14ecb7087847d8791c22651508ea7088799524386ac0f90f32af81e5f0300dac973e2d1b368960456c3a65150ec258a8145e47418257e2482420f68fb32ac43c120546d1a659f16858b288413c20f1311b3e2d32c5a9f112afd0a89c3c4cda06a206d229b00887fe474f7e0e84e3709c6e2fb4d24e9c6e143c5a0a62a1f06344ca1e8d108ca0f108993eda07ac978bfc0b8a8026118413a54185816ae8129d4a093b04c46177420db4a7891b9945405434565a5f4f8185aa2bd7d)
(br 168
(k 7 15 0x1ed023b00dc2f44de5a83448e4852c8fb1056672825120b21030e4f22f028550b598040a093b0cc5ab31087b1190868bd040d4080c5f1217a28d8a61d868e4037a06c12163b04ff033db285e0be47b0183c8cee090b0ec348436c181a131b01bc83b028045e36108f69b0e9785e062a9db29b8010300c01178745fe36bd451e5020b899f)
(br 176
(k 9 20 0x8b4e4b8ec875725e0c3b9bf40db43c121ac2a5f933da9c2089c1fba703e427151142e7b3787f5ae1e360bb1c110ea45ec031685c5fe14e82297b2f857fbba944ff0321ce241150bc5fe53d984c8d20b2c0107ec2e07ed069c3c6d7aca12c3c2a08ff0f4912c544d961384ad717d92c0d0b87422089781fb62b0224b0d158772dec279b92c1626365d13db4790bf0f7b112381d7b2eb885adb0603a14b5925077b1a1265a0c658d0bec121581ff078164b93012349e263606a225d3a28a7cba09bd2f0d8865f2953a992f074961b27104361728b9898299f2880e8e17c8925fdaf47bd9a163cee5e01cef3a2b1d998280b1bcae731ce3d5fe2f1b5ea24761a31d3a5e1ec5f8e570d0349157d9cc122f6ccbf1e3dcbcbeae2622421981d419c534044d2b099121a045243a2103c9a3b3fd83a054e8a4870e8a4dfa29dea2a257c2b068ec1315835bc8e06fa244cb0a16c166f8f06908ae224ca2c244b089b896054102617d9b8240c7320c483f94480ba243f30af6091bdd)
(br 144
(k 9 21 0x12e17448eca7308a42a0283fd10d3ac4b43c186143c240f4d0160d1481423cce2c2201871142fb36a9c4d5396a580a4e1e0421f0e6b0224b0f374484c541292c053b9b83a4b9f4d51021169981ae63452c2ae1538b4044b270f013854ec870a2d1081f2e10f112212da7470989aa28204ff368b53442a70f4f1b021138a93db437a7f49602a191c1a0061c0d4b2389c5c490bec4ea21f1a1041fb3bcb9d697048845403fcb49b12022972889894ee1e47a849a2a4f06861489c534610a9c5b41336a8a24b6360c210849cae8309d060a0454ce22115084769e09c3a4902476712507fa968302878222b0695c8e5226874369e8a5e8549e09891ad6221874531acabe01a36cb6d04d3a20c353a5fa342672671601c4c9c03e16843b4d03c02c1a761e9a5f538d8491a4144812414481fe42b98448d2090396830dd0612661a8e31d3a273989835bc3314c450d4d138442604c169627438268a13a8c6c781a1fe83fe1c97e379c999ce4c0a9c9968d0d4d03512be0dcdf8e5f9341a165bd60260d4a068a46e21392b03)
(br 162
(k 6 9 0x84540352806d64b13a28b1cb0992d0e218902c760496f744e02c2215c2e5886242b1d93c4a6d23562ca09450f)
(k 9 19 0x3b828961a66738949c255980a2a6889c5f68e0ab444ff5885f60213fe020d1581a4fc82c9607a7ece4c2943728f0b282a1e4b9f8503082471789c27e1854685e00b308b895940b208e4c22502b1ea7c2094a7c22fb0f850fcb682e611ba7c27fb4415438ab410fcc98271700dba821f0a122a8172d815dfac058176c55034aa3f915fb9ee154c8afac0b428ad4e3c0150a1b1e0bf58ade4890ad1517298689d159445c1617a7456a69a9981214850b886711bbba04a65e329cd0253551360d2a8fe63c442251e5e0a991278e7ba058e5e1a0342dccf706ff172997844e38a92c342f06c78890bd966028a629550961d013dd563c5602c08a622f6079ca0fe8013b9f79d38ac0c411061420ac43f2251b9091409c6f5682879f09910f69f072023a015041fd790cdbb02268a69110b76142fce41a4d41033b07099c5c29ec1fd510f001aa7c21e21853b01f0a429ee7de40843a4d6ea09143c264e848f374ca9a01a140f930994e73b82b3de8868b817b344b98c29906a0b6a4c69aa91e0a010bc42930da705c0d008ac3c5e0191c2edb3282103416d49a8968120525b2c0fd92282b17b0188265048bc04a080e45424225a7c10c58ad25ed888aac4ca76834228d328bc069e4103b020aa226328761d738aa16058089687208ec161a1e1e45f64485d56dde1168bf4c274f82c4ff09cdc0b27b68820b0cc4e2515f58045f6008ac1a0f3445583c8fc2cb0a1dd081e582a8ac021ea717b6df800ab4a3969a2df3066eb0682c070581a6a9c5f2627a7c4ff1086f927ed3e06262ff))))))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000001400008004000100000000000000000010001, 0x101111501455d5549051010001000000000000000000) :=
(br 188
(k 9 17 0x14dc4331596b143c2b0e9881e15090cc566d83dbc314704e1e120600bac560d14b98389983452053b81d01068a49e565aad0ac05158edb2de03c6e312d470302b069687a7e4c2b3b97a29311cc052b03c58d124fe810a51ea600c52148836c81af636057e621a1e4a605bfe3a5cc20d33014337f0380806290a40d93b89c804394f06c9229052b5f15c2b4090c8dd721ce31ea61f86f6c394682d7e1b00dc738cc8ffa395309ff1266039c405299d81602c521e5147f96d0c299fc081fa9b5eac8901949c93852713080e248592ee2308486f6c711281452ab0076b7e0a4fc29559c816349cc589074522bb092436059c4c2498f533127532291180b294092512077903c2e415302c3f4e87e520ec3d04b406a9918960701a798b98980714858e42d93b098e5f8a75ce6a614d1200d4e04c4030db9868891394c72811bdcc0c0e7f330a4c23703a2953392b0c2fe0701350e43a611841c520a645290f25a0e1e1258a0a29bd0e6293120cb53c330245aa77e1b1391)
(k 9 16 0x9e37ed38a3265a24cb40f093d2b41688d4d5c1ffa0e3c1f8ec3c821f94815bc2342848980d09c591cea0111ce6a7094427a014112e0e8847237998b008280f4180a5a027308bf8723739844a401fb7f0a098216d37df944b53e8405816461e3d28800858347e3b6d1ccee2b1fe5c761e0fe291bb696a7eefc1dc1a0139a9cb5cada9ff30a41681d0c761636afd84730885b7ea62604cfea70843a5a8a9e87b9424d43b15856c22503fc39230058a0dc1f2ab8d04a48260e8fc277e234114c1600fb8d0f491f828a212924151e0e9192231cb4260ff11d091a4b354f2f49e3cd7a4f8d232444707f871f323a10f28637408acd4a4c4008a9242d43066bd132e9e8616d09a155a66a668461149fcd6fc248043d3e108a4723b219e91800c6ac47a24a857e851e83878921d4f11ca514991da743f1d82805009f8ed3c2de68a8b84503ec16bd230144207a0e86fc2409890353f3b12674871faf4146dc6a78ba1316cda6a52028498af8314f1a8090f4f81e624f0e62d0f93a11b))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000001400008004000100000000000000000000001, 0x101111501455d5549051010001000000000000010000) :=
(br 188
(br 170
(k 7 15 0x8d0b08dd7ab03e416294e4169729270ec167494cc33a638ec1c05a196cde526209ca67e0a42d3d62090a8d8309f8740c2a077302c0e2944829052070fd9b34494c36298a604c4408186b0a818db98681fa64344e531c8f3021f85446530eb98181c890dbf9980e20b094a6e0a40d0e8d9ad4ce4ac0d985fc170701)
(k 9 20 0xf209dce615048d8527103a6402be04a29c715feee792c8dc02fe2f8a42fe8a40e620139869198e1fc55c4ee2f86c2f9486cb262010d14c03148527a590d86c08594086b9f5829ac86a5c0d01abea66181006070548c361ae31e0385a07299d8040ec0c92159d27fc0246118712303b1c0ca6e6054b97c3c85fe1fc87fa0a710a6298d9857ce604d3014025a38892024605a5c1fe95f602615f7f331c4cd5314839710ed0e2922a98e212060153a1e3894cb4559c80d713321c76a6064f2252e531a1fcad0da289e2e06d1486171dcca983a890696c02e2615f2b00a01309582c61970681aeb71bf0bf1abf0d8173a1590c7e028fe3daea6318a40b120281c638181c3f0e9240e155ec6ed86c1b06f1e243f056393d035f8243689712647fd1ca9998b2533145a592311a921d1247f7a0a2d48a4b28b44f45b3882c831ee89b2df1a298f5120f63030748bf2591d8e28f379681b940a1e1f9858cf5049d1f9e4b225d7d3fe1fa9a24a4361242ca60fecc5ff8954c1c1e93fe1b44abed6a5203f40d3cc414816340fd0c663b07028a43a028a53cf431658d80981529c40a0646814d5a98536a8f3d390742a290140c1bf6cd419881856358c9c05bd4a44e8ffa66990167ab223d3216f20611e06160706b1c8c030aa15ca7900c535a0701b323fee383656a6e626588f23907e49126f4b4141ca99484b55924c40bcca0506272d4f8d0a31a3600aa6613898b1412135991))
(br 204
(br 115
(k 7 13 0x1dc266a59043352c89834565204cd42239966640d2900b133113968757740a3818ab14827d988520727199e8980456820132c8683b98a40f27008a83301408adfc1304924b2098441a060997e590da7456625203fc022b7f06603b5155f09d0d354896c03b9a3c820d3f808750d1c87e026612c071a2601d7e2601111d45a9119afc02410ddce1d5e95c82291331a1)
(k 9 18 0x249962d628700a7c2b00cf436014fcb85a352f8378988d8a350d8243cbfa0d6054a77159ff340d54281090f3593c5a5fd317072057f3b8151e879ac34232b09c3307ed8e573d1341014c70b51ba6025cc7f2f809a8db5d2307f28f2b8244c541f8043c0715814020a44f1e360c4c86e2c22737702a6a2d3280c152b93f20ff878cd218780dbc13904ae1e659f3db5092b50ce2414522486c7aa51f8a5d431278a4222942206293d00c0489f74a62270bf222f20189f627088a6b44c6b0fcd6250ea089d433a94b986b18819240e330b4168d40e0662850880627d8448c4c3a9984c232e07505cddc750cc52750da39a60639842070ea38a43a999cc0c213aae9a8235f117f0b07f32290cddc3513844522603fd4e9e86d0413290bb992201a348c9d39874526afe2d41624a248202e61a815fc1a9bc3c13999cc351100b3a08bb859e89908751980564ba8d5f8465f7f0d801213f80dcc29018984e099fcf4021b39a08062d2f8e6240383436660145c708cba204140e2959006fc0373007fba88d657c0fda3cae2627a9c061b0d4825f7f0d4230314b9803149a8c52481c795c4c2cc52c2343a1b3575028b20fe423422912c92a5068441dccc539964ea0d4040a66fe2b0626ac516a4c33509dcba0f6d2306f4b0ee1d0b01c45b43cbab10521e588853cd94f818440381452de0fd844293102d5db6344c12e9cb61637974ae998b0091c130191c022221c94d6b531bd37))
(br 162
(k 8 13 0x138c42e4507442431848a1d4b3d06a864b0fc768f1a4e9d4042533ec2e4398d62920691fe7e5a9083f10c6de8280508e68023f03d1a08b7ec020f6a89150771a3d2952c5e82484920a1c4042e891508bf84b050683f238d0c20db544842530503d592dba838083f93087207fdf87f012333046da220a60a1e63421acf4054482b39369ae649c223155a974387807f9ade862ac83fe844b23312906a07ac4040f0fdae83287a0cd51e262192cda37845142e1190826a1893d4f)
(br 166
(k 8 15 0x8d0147a4f12e3401084e27a27c6c1968725f88ccc2d8d235065f965c4040d034bf1e80a5b980162807f96c6dfa3878459743cdb7ea219a3c02ac83fc2e806fe146c20d84a6da09f20200885b54e1c898780684c3c36c20ff04c8cd4bf00a811b0b207fbf809cd3fa04a6f211b472888c2409166c43f0e8e50201ff0a233339804f45f8fc8e01358d9f04cc71187f6028e4ea8e66669651e232d9fc04038fc3ca2e60488c9839129246e26388681ac2069dc6cea258082d591b9c496614117ea6370501a7553638aec2712914c5b53b9a5c2ca5c081a8f008022923714f31)
(k 9 20 0xcd2304cb635023a8122331988424e013d14cee3604cee4607a9c3f31239e806f402c42273d0d89866831891805040b48cb23f329e82b804b5642d096132d238d106091c812512700908c47503e4178b139cc742c96b0a14f40d759dc0a01629d46c3c711dce25a07a5a9f0f0d898430b96a0c8c8f53804637a820e09804130b506e22c9cceaee8507001cd2d04a154c5402bccb4c51680a5384a0c84227a01c0a5a528071402a0c123a46b2fe1f8de1a6283604e60dc861ebd398442ba490cc62cde9884b86c2dcdbc4c79946f499398acc5bd3d23290ea3f1319817737756a0402c9c8446c53c84409b094c22e67286fb72ba8eae6ee4c8ed3a560e088431fcc8444c117304c8c0f068c4e6633095948208ec2c22660e6fcadfcd43722c1f92041a3d46a5b6837db9a64668f5f91e595f9e804208369c7a028fec6c3c14f984603fc0a2314b7a3c4c14e046e773884e9c6696802e200a59eac9880ff0dc287a46a5995ca0fc80a89974843a2904cda7a1b0f0bd0d898ad0252623290c21218748a1e31334290f188dac9a99a4585c86450087813cb115cab50f8d834f)))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000000400008004000000011000000000000000001, 0x100000101455d5549011100000000000000000000000) :=
(br 176
(k 8 16 0x36c4e9f6c817ed3f29f25a1b643f6f6249566221e78db33988039eea03f60d430089c641606abac81d4020a0c8698b3ccab213f61a3f2d26c10f6d1a6203675f0441fb00808c6edabd78999e07e86264fd0ef5593f5240a44a1fb2493f50f6db26d851432b8bec06ca12465362d1784cf61a2fabccacf8d4f1121731249040e56db605158fc831e8627035462d04c655e9c7106708bb8643f2f60b01a9cb2a32ba3818d4b3a7c6da3432626dabaf8865705ac8310b9e80c321d4570fdd6654a47aa4ec324fd0bed9e8c0ec2d72af5e27e8c8e4f8147e86820f4ae114fc86556290f55629a52709)
(br 156
(k 8 17 0x1c66a257048565b2a834e40a1c8e21a069b426392a4cfb389545e1303171c4a6923bb54921387e799212760290a5101872022d3b2b88609012a676570d790d6a525a19247707e78b6b9609393cc11547686358e7511724a395c340350d125b77050762e7709810dc11c3db6a2371397c5cae04f44242cb91b9545e6d8b41c0601fa47169dd445d121b85c06920baf8862797ef3c1217ec2e0304a08c813030bc3213055380b9ad5c4e293085848af936a354e0293f4c2814905c0b1205f68109a8a1817a08245d820b94456860c8bd825b2fc48432f00a49c82e853d97ca92f8c8176b304124e720128e7932195ca2417571ab32b6048081749cd83f65b60aa8ae51038dc96d5130073227e81f27621a04b63777110bf6510182c51db0be1911574f67)
(br 150
(k 7 17 0xb21907f82e0b24c459c4304834563d018018882cea7ac71581f23ca3b059c5501cd9482192407663a8ed9c32b29e166aa010b004722b1db3bf8f6008241a9b00c24e88eecd4a195907f90e370b80209ab16407cc985d5c014118202171cd08b27e6095b38382181cae47c16751)
(k 9 19 0x40839aa985354ec11fd9a6c2b1984cd16d876261940b6435443b0081f6e72a8f4d68902d5c31178eea5cd07ab4649940467470304f3f98e89920f01a6806cef225a1c8e8b0ec16ae178ae0ff750715c574702d3c2b9791c820e32924bbdc4b3abd4b907d90477dd2877715b9f8e2730c8bc17da83f8ce4ec208285b81390067232d630ab807572a89b8203fd3c350c57034161895d0c4e7a324ceb93113966674105d2821e0b38f5dc0715c0e62031909590647e324320e639e9d82c431d82e6c17864265ff04ada7a0cd383c12dc83c254359498961904a4cb21624d242e511352659430700e1251608b61787138e53f8bcc4a2c113c993c4423f40aa15b024ace2193967354ee2928ab40e0921416320241d26ce53ab66edf3c178259e0b02c3d34490c4ea124b15516574301d98664d009d464092b9a249048180f95abf812924c59e16433a82817ab814ea03432483d315280c24752ba59f8fe0501182cf18828c80b492d90c13f48f93f059255c1c02a1b34e431138249273b6c9f92493c2f895709d133d9d664cf07a5a18ab82048c888130ff29b099f97856552747f98f0502c3d4d95cfd4c892b8945707cbf816cf1285eae0e2ece05954012bc280a13695aa07f92cfc22127a262c10bb30c4b2b39b1559202c15340e5319b75f))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000400008004000000010000000000000000001, 0x100000501455d5549011100001000000000000000000) :=
(br 162
(br 156
(k 7 11 0xb0bec7905b78bc5c608bec55cf378c95c16c0e2e121293cd69bcf0cb3936071c8265522402095c978895c1727b04ca16028239e65339bc658c648b95c3e7b26864165298cde0b02c331e67053259e671323)
(k 9 19 0x9f90b0a90c755982e24051f85e07f9b592cd4b98dd4c59e5980ad6cf3a8c8533f0cab88f1f3583f22dc091ed70b064e419698925b6d11335720e432b2871282607ca5c48961949312642f4c8fc0eea0960ab23214a642f4794c0f5222862655a5523e56a5e0054a7eb20b36ab84e4395c4ca3ed724b09c78ae07da1c1f20df9acf3d813133c713ffcde0a294147205fca07f9889974f40e7594c0f37522e18d4a5e0b1bcfe073a8bc7e2d81c441617c098e08110bd480e3f592a6340b32967041889c4a011f87c16b25d0b878182e59358f5b202fa9176d0f91e4b0390d728901ac892435abd80a7f018582e3f3790fdc032cc98aa03eed40f826366088a59e1883861316781c0bd583c293900978272ad5cbc7f27a02c5c979d40eae220bc0e626d3f0b65e7332215727e391482e94a9679742fb1904e220895cc42eb50942f72fe0f45d6a0612ce1c87f0fec4c2c9f6281612174153e0b00e78ca14cf59044162f02c0c0042203fc25521eb50cbd8121663663181727092c8125935a188905d98ea012bac926a92c8041602ea4b25700d28985e15c7f90388a9432970593f424c4b912a3c160900952739ece014b2623f1641e1605ab8ceb3188b80b3389acc1f9119b231545e0102e1e33c5e15176d2bc280a011909402550182c3ca7554073f24d8201f6dac1030b1198d986d26988310bcf9b0542f1545e0ff31118155d9b11b7))
(br 156
(br 102
(k 8 14 0x839072f6080fb5c92c49e3036dc2706add6cc9428b4530d7900f0e5b21ae4acec124ecf21a67028630d338145f60a80fb3190ca21a392f1702e5b1590a2f0f04a68a617330ac5ea51c6dc2b47ca242dddc94522b52854f2a61a16cf22b04a68cc172f398103f903dc94c0553bd45d561c4ce9aab2a85ce44307e412172b42ff2985d9c2333c298c5f609d6ca21ca7dac3b49be61265318b972d94f2f16ef55b0729a63172a45e555bbd4960464219ddeab60716c63c116c4caa09ab0e4e6b91fc86f93b81c4b131711)
(k 9 21 0x5339a1d163e128ac064d2f39c653e07a7c13f5453e3e0c2a2cf0e6e39c6e871c89c3c1c8f8251c8f864cc81069bc97b687028720d2f1057238a1c1a39029d86f8714ee5dc05879c40a0e068df2b919ddce2029c41cbf64770320e1a42aa887390897bd802c78f86f02c7b5ccfb603ed124b552951211069789a88b89360a242485805169a0345d169332c299c52869788924b06146632a2ae094921711e011f1395c372f1307866411c814ae128343312c10144a012ba49b679038144d3544543c864aa3b511c4a628a242e4b2e4a6ef025b8c8e2c75c847853da9bca680abd42e2b2f134642b0f510501a3b0b8f2292487cad44c10c819c8570b4327b1483a880c450c15448926107224ac069e09fe3359b25da2095c23261f90148607cdb38987554a050580fb028ec1626acc163fda6725016b93b270e22f1da6984166707170d50d2501932cea50cc561c81bdb1e3b09d9c5c0d7189c2d04b35096601f655178517e885b4381c0a3917105ad34222a1e1201a1ff8b8ec3d26190e21a2b2d14c76192f09cde0545c161925869220d2b008111737857d8bb1dee1a0b9580765ec09496de2e01448224d068bd5c371536cf60d16a18994e059bcdc0b2ca9c021e25288035bc5d444c0c3b38844cff01c4a37858a5676496c16012a41504010885c0b721e120bc4c9a6501a7919ae0dc141a57058e45cb66f33fc128910ac93382c245c9ec5c22593705c06891b9383b3c904a62e1db59123711150f63))
(br 160
(k 8 19 0x5e150c83fc0b23344342f1254c96711526514c06df903fda2da1a0aaa20fb43994330714858463d40c5e0711a7ec4c378a40e130b178ca680ff07f5a20f54cd886153660ff1f6880c5b039eef21a15c1cfca51241f2403135566e531959311555203ab446492196c53038b8ad1581288a4810b824fc07c808430b9cc3464290b02e4d342d2b4460fda84b31e05aa84a02859bcf0445e0700e5e32038054c6083934aa099367)
(br 102
(k 9 16 0x16c44958bcb65217916288c4861713f70632b27736655a22495de04143d6056cf22205d4489290b1025c8c8bc020a0ac4a86373082c2252a6178e255813945e720f85826841febdd72391242e3fc87fab9193d44c2f1d86e021d812ba2f21c878e01135307c493b0b95812089475c86b90bba83843569e9ae43a51452c7f02bd40e2981c73520594585de4c1f27b5d3ed503e0f7300e3971058482f278c83c7aba5305c010b0ac644d34038982739090240117da9832092e92c2d9c0b2e8173117e44e8903f931530389cd809038159e9c03e4a7a96709544c607dde3d1799544c614486620297b3898720b091dd42132e8ba090b4d930fc5e328323e9a2fd9754e5a4617e40e0096b95362641d5a792db99fc0fdcce20e5b4d9ff2403828259c051b804ba00d4912791396d5416c4b9a11a182b38c876cd218ad0ab587c34793f09c4a3f9b16c76cf025c8f6b9218296dd4890a4dc4ec10b59)
(k 8 16 0xd2b1901c160682dbf2260055232008345fb23b80e6fca889a682f0bfae67915bddeecc1900834960ba70ab92268066c03e794029967035b65500a3f679101c7ea62618f943e3d1ca723f29e4b99423fb3015fc0597099071e8296c769becc7a17f8684a433f1bc54a64ce4a55a6deab300d6828a1b30d07f2993f07fba89727e99a551d9c804cd00bdd6b6610cdcaa633587d342093f40f90086f208280794053587c0e9a104ded67b88c9a3f67c20765e1f19954e7d42aa69ec96630d2240a2f1241c63259546e4f03155bc070dab191e44e95494522da243c2d8a495124347e807560a5984a872d87d35561a1bc0689050b6cd0f2a92c36844931a24ea7f0218c96613f048532a8a4940e1a5b575931)))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000100400008004000010000000000000000000001, 0x100100101455d5549011100010000000000000000000) :=
(br 156
(k 9 18 0xe24f105ac6272581b6c126e02d5a2b2d048031d82a3ff2d375c8f802824518db673a1c8a4f8d0ac07af0629c06cb4096915942489e3a0e5b053b608904241d2f0bd3cdfa009055a2187724ce274bccef6ca44905f4010891c148541c566e41104260e7c459389a6fd0220323a7d141bfe1da4034103637f888741d23bc904ae2acb463b82f6c888182f9f01a342424474445ef62443a060b0bc1c117b075a42f4f0445e4f00cf9bf41114a7c3a019dac594031d825e22d21c12f11db681ff518225a093dec8fca8590be45a1129724bd4e499dd9a0093a22f6cf9e0448627290090407008a852295242a0e2b004f2338443a1b068381a56157b1f003167383fe6d8acb4208380257461c81c3b0eda158b43e888a4db7107478300f16149c852198e8924a771100b0715948449c05bc8d6cf0f83495cc2714a4fda8c1ce6250b06a08487651a3d0227159f441e4d09c8341d9c834fa2d730f53ea871c337a9f605b4440ca50163966e4999cce25691fbee6780e41db2507672561c99c9519c1dc965e5032f51)
(br 150
(k 8 17 0x621e94cf6f14f02e84121f9246606ff3c81c08b42d2b7b8cca424fb8e45633071dc668201fdd020ccea0e6a2a4e81c661481c66960115b48f29d0d65575438e4c473124fd267911334723533a108600c7fe432b53169ec1605998e6331f80e17423e82ddc5300c7f277169ec2b029aa219a867e1b0863fe9e4449a3337b3ca4110fc093b88ca8874523e4c4efd703a222b1fa8818a539089ca665b025124b2d8dc3a3326948040c6246e490e824447e07420c4524d1a8fc03420301c920184a8a093a770a5ca1f8447a77030484911199368545a4224da27953eb3d3e22334f67)
(k 9 18 0x3a8fd0707432350747a433497ae4fc19804c54313c06d2ca097d508f669148691497b4d72cd27d4e78fa01c16e205512facf1b313d8a5060c59ee229bd0164a8a43a3107592f064248c8525eb2c93da782fcf598c59342178b60b43049242f3101980504520f424f7d13c299e4b6229327964a42927a4e7b3cf869870ac6b8e05865346a8c4f5b6cd671ac5e038acd4ce4dd30e5ae0da7b0eb57308a0c1f90acc5b6188bc9a2b42739e55a2b02456ad690ac9844a088ed21531148d22283fe52151f00e2bdb149e43e07fc626a930fd22294dbd0cc19852a6727906e98662908b38180edb41952350ff8122503f58b261a41c4aa9310d406719a552033119b3d0beacd4437a246c5291224dea2670523ecb0d452ce5b690c43e3f43834c5198a4a93b88b38188ec54987c5483b481e92ca262330300522d22949b3d086d26b3a7862c50fa4c31a103a621f0340d263ffa6dec683ecb40ab59a409c4ac1a9c4323ecb0548f0608287bd158fe0c4337804d4c4111f95dee19004af3c3f249bd9e248ecc6841c284e2430b1d8641d02038fc06fa3d8673d3413a660e1fc0bdda40cda41c821663d493a2b7b82e840b55b32d)))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000000400008004000010000000000000000000001, 0x100101101455d5549011100010000000000000000000) :=
(br 144
(br 156
(k 9 18 0x12294d1086e41228e22094c0ce401cfe730b4d9d06c2a238262c5d27053308d03c75ea44ba1a5129aa12f4ba129110e06bd2ec795aae29b948929e3af4ba671612864ba91083ca5dc75eb98ee373c80d12221a6385722a6975729e0641f228653524371992c6c1c11535243a23524d2da09250f2711b0e9156c04073b834008e2a12e91e441e0c4900534ba0a8c80b0a3e004826925134332687fc9fb070902ce60722c340d441d4c9cc915d0febd0cd460c894ebb851094b97cee3ad2008e4764e86c768a34885043b5f53001490d8487c69209743b06458344e2d03372b0ac0220b5c0202c4203419f00c560120a889201690900292292d8282201a289e2901826257d9c1d9ac340a010024f7f1c8020d0a4065653b5c124bd2014b4290c80e362c0302a494d48868c9019c95cfc481227c0d49f116818742b3781f6d2290281d23e41dde5b028a9b916470061ff6b80e039f32868064f9ca9cca4716958140c8241476032716c5602823791c4900a8d49238a5947c99238440306a74563)
(br 164
(k 9 20 0xa51cc4221897dbc3e02c220128838fc24ad0fcd51a108148723a186e8b3e4c88e864e39dbca92282d4e7189c45d58b5583a22eab8d2d1c73b7aacf46f25c0e6a9388a968e378ea9713a39f9a87e1d9242dd21f96d3a49158eed41e874ef8b2ec609f61d050ecea166c924eae32d8ad14028feb65e7cc4713a88e491089c9d5198828fccc03ec3e0a016ca4f83f4c5bc990584946664c95a892e22060ece23a805041c051bc8a1fa08a41cd75b353c46611008f91e710ec9d5199c58440483fe1f8b37a8819523f9d4713ac88a41cb6208a49443da914759f2888e11379c4b6a328d48198d086af54c83fd039c4fc7f2908862331398c9722a39323f19ba88e9731958440c548440693071becb742d255ad5d2431d8fc43751b53e5fb27c06ab2eb187e450dc7816ae4786cba57330debe0300d1a5d6921938e291114f)
(k 9 18 0x332d0025b520a016f43437108ae39389dc1c397f1dda4ac151488431259e81d691b829691be986e5a169095821348dc3e5604bf97eee5481231218340ba6320e6a0f60c12092e61a0500b065a0e93014fe4a0e70b263e02aa4f20481c6a3d0d01dd4c6848d1c42b1d348fc3fbdd30668f04a040d51033f81f246f21856016923c026202a03793734a04e20395856eea25a6a849d71e9687c3331068121932b2c620491419668e8a4090cdee9926189fc7f33478281cfac83a290a4ac19188380a0d3991631638db52733704b3132a28da529b959fce6a603a8f9cd14b18187f15818a45a4311601451690c126e1ccde0607005fc65194b09ce6148741d149c834ac028e9dd3a3f076951116470fa883a62ba6a5a9157a378d4d209310368f068d45615388a4055309683530599c581a015159a193f88699148640ee20639d0687a91b445072256d8c03b19ade86d4b9140ec635835c4acc46f279f5f1a41d41248de351f0a406773f9cc20a246a8bf12fb18030598c028aa601c64bee33e9e0c41227158cc2a15b99a8660c93a5f0caacca62333514c82e3318875f0c989cc3449219146379989ccac31599f0560be593165b19140c036f21f2860720b02c5818c4267c07065d722d701a8e98923100a710707a4a0701c04012b1913a1fe8a414026aa25a0325b04de80d6522032330d03009a952991982c33052625319de82af8065f1246412563fb014920742a438b2088a933e894fa34d)))
(br 84
(k 7 14 0x6d8bc0e19052b8a4638ac7e060c8333f8081a841c91638cc7fd7701cca1f81a0d18561511c0215073b8d695191241cf39accb490a9cd16274d108191a711089547eed82a65b2a4c2167030490700c0e4147ea680ecf10d59280eae006cf533ba6884acbc43149c6028350c1c059cc6e8b4d030018d1b8190da685151faf)
(br 156
(k 9 21 0x1ec01778c97c3b3590512192f0642406038b64482824ae5e1d81806292a85e6d13a788823a2818e2552f0f824059c06554ae860113c6545818a5145700c4ff451ba486e190909e3b228a4060b550e424ae33e40604978a4f755110db450481814059e342f00c24a390c2da3b5b6c6e2702e57c46401a38044771c58d6054300143e581a486b034390cae01865b68e2aca0902fd31dce438bcb00d6d3f61bc1be58195d964c2a8262ce66d2249d7c09224924d19328b667fbc5168a01a445e42018bf6450420772095f639f00cda0480f64412a80d9464884aa2b018fec8e6533b1d184324f88923797843196d81ded941209be209193c69c56c7da0fe8529b9466539ab808575593f4446306c58e73184804144c979542fd01207d95c0e0d8d8b2911417ea2d952a0bc459c6bb398d7d4e9e0244f3ea715cf)
(k 9 20 0x519678c40b008c445049325fa918cd6453119030c59e0a9ac3a6e0c8198c650be43277070747ebe5e0383402093cd081fc042d02062a91d0c120c8bd240702c5a2f192f825b79eba1168a5b028268642d1fa4b0649756210703014aa212f1c82fd4f00a430325cbc52388393c6a7e1f894524e1b607da1cbc264feacaa0503ecd6009576c0fd03a73109c3e0b1dedb2f1382d5c43458bd543689d3c5e2209001f38ed56290bd5492a6074504ae85e04e87030483f5b6d504e4b24d48bdaac665014523f1a62bea105b2f290b65e8b05a789e561c8322b535c8041c0e979ac4e12a2c4e2f428286216278ae0e19115f0112902b34be4c091c8d4021498801d74a8c64e8427b5414960b59cf01c8208802112a9955f21742c6311ab158fc9904f93132c896526038d405521f95bb818956bc589c2b9b65516275515a782745a78073c2b8246b2a4f0010304866932abad7a1a367))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000001400008004000000100000000000000000001, 0x100000101455d5549011110010000000000000000000) :=
(br 156
(br 98
(k 6 11 0x6e7613788220b1d27e0c4fd8cb7ce501a0b5f7980dbf0619692ade21c8eac54a52a49ca42194117202390cce6df2144c44422715)
(k 9 20 0x493b0ef252e228140601c2cf81f1db8aad3a0538c5f190743c3e0780ec21db11a40a450ac1809e2371122e692b9162c1697ccd1c2fa640c52451f00c692b8143fe151486e9e02865160c03228140399064835f0f8085f1514a3cfc683a61249be831590e1b960a434720ba272e64e507fc2e2293de2835f0c8be3a2f94d3ac21f05c3a619f01c90cfb050f20ac9338aca4696137c0c9c06804b43227ec012d1744803494485c3e199f1724b42a260c3e068186725cd34030043c8e2d3ad7a832782a4f209689e1d87c55e24498452ae20cdd26348a3682c02279ff3a70d523835360c42a712427238a9ad06a70f0dc33569e26f5f168780e0d0b83ce37588a910d1580ef1876d833c4762db11081f4f920ef4f01ff0d156a8b8020d0c854dc4b5c82802330a88c9a1945838d5d05cb6070e85a9d2762417249b8882a892f85c5f21271162e977886114b482e2a4590c189e21a70f81f394ba2807d93c198aa2a5d16bf3f1a2becbe14888e40e99bad3a0ef18845ca2938a83a296c8e42910cfc481f23921c8340d349252e4f90803b6b4a1cb62a2246a5cf19f07b9842150543c0a8842f3a89390393818988a00a3a9a32a72485f130ca9c7c45338b432423481e24904b45d5f1504c3f22334225337191251ade2f864872594ad09c4cad2d4985a0991e486f0139ac4521ba349203534a4b47c693542124c699813158683dcc151b9a4422b6f938d249034548d4f10888180523b2b6401328f8e606320b9acadc95d51))
(br 164
(k 9 20 0x2782ee3258f4c5b2d70783f038a58a31eb4b6c59b1eea974450780e9243cec1c0ff44a3a6138925a57c35db5a424ac4020e2903bb27a1f0a348520bb7e6c1e198c527647c228e9a87a2d92c4b1eae98a782892414162e4f11c074dfe79292488707c9c40a493b1596cc4029889cdf640d3469359241acc67c0d622104ab95f0188562bfd13e3a2513e24c2032e81e2501b483e351880c72427ab208b541e019744a08447f81cf91da27ab34e1184d00815141d46b48857c6944c2824cd998f40e4c074822e0cc3dca5f4910cd93246108fc4a0f1244a371083e2524a0cd849d58d050490f9b0dc92b9232907452450c249d504a490f8521c226f5c87e5d4b5f17ee6c995c91b483a3d124525b09296be6215a625f1d1a494922246bc4853c1a40b363d108fccc976285fe594492e4b97d6b3aa53f2744ec69b8cc92d10b310b5e90f4b8ccd107ae4149c0de7fd2613147e24d48667acfd3107e6f311b9c4424ea2189a42eb914d020bf4c3924534b874a26e2206260ccfc7201088c42118f19841993885322d8882c0c0f1180cef516909)
(br 84
(br 98
(k 6 12 0xd234aacd61a84c0997fe1e3aa36f8640d34ef648ab35648e984421aad44e5192846e322dc61705ee43d460613a8c18b79840fbab0728c1ed239aacd203874d3d)
(br 74
(k 7 13 0x6901f65a0a9be8f5dc23bc6507fc63cfaa32c6b8724a32ac8eef0df9f54151bb9c0f653401b566f07c90add1ab37c6817e8682d368b0305c748641f60ff81924446f00e039b64d5bbcfcb91b84907ab610fcd2459340c37135bc92d126d9634944c13044b403ec92658dd7b1)
(k 9 20 0x2b43c62d909e493158c88e605159967a00a2faa5eb6849070bf9988e6311e4ee2adb262734389f7a61a399be0dd3330cc14d946831c70506958181a02c0f90687fd964f030062e252b8a447d93d2d231fd3a0c5967f278181d2e138a447d93d0500c2e3364868030d7307a3a030741e9881ec82e696d30959a80f278c40c3fe85fe3109e0632c0c627a5a64c291879eab641c2e0f910ac37b247a62371dfe2e06068f47e29648a8fe3b648e9ad18029bb2c7a47656c8369a99f2d3232342a2b1e9993e8c27f42e4b096afd0becea93c7a621ac1185fb1ac9ab316593ccb348f5b29b0c4e63d0d0342cb4376c9bc7a26c7baa1a648347a5746063206903b8918466b0ae487ae83d5896842372481e9a07261bd949e6389c720890ee74587fcde07fc6e0ae893ea89d330d21a872488a78182b8f5164f03968885a56854d50ed8a98f4046fd91837d81cb52266779a46e6f2285c9c3c30b4a241e8793a61690ad24ae660cd94718b54c7a1e02055561e0a9aa690b8781938d21501f249203fe5a138793c0c0ff81a0632e69a3492453118f4041f838042ae60aaac9fb4034da24030f7683f0343f2705a69d40c492684e49159d40c460e4482c2a0a1ff00617e107a78060cc0d120c8140e9bc20fb0748d1e80d411f84e9a0b0312416ac42de0ccabe9108187256134ffa3907873113)))
(br 68
(k 9 18 0x834703f58a5ffac4da0a8951624854d232088b73e47a702e256909c6e2a0acfc1ea817194f8348b925b427c5d7f2445160a41745ae449371080b6c197fea74f0540bab378f4b6620e8690119aff434a28926915231680e83ed14d201dc4695f158508c753480fb1535af8b90a2641c3b276d09fd5fea39723749808c403fc66be91178304572a3a71845c929643a088a9920d05c18234e0898838a48b114dcdeb9418c5a44c3c458667e0b0bf46b9019b092290ae4b6415352f8cad2129ac87152384fe9acde0247d91bc7ea3068d7243c290784a451bb8c0a0b8946ed223a7cda2b360468a1ff2fe5e31b07aa0048e1e1911c1713f48e2924cfc1eb8f45fe9b22e6d649895613f4157324c684fea8c5cde4b3296c7a620968d67fe5b45aad71b67c7b066487a78fe4fea0c7a120053c016ab5e0cca09b14d)
(k 8 18 0x314193c53be1c41cfe053300a0f938a5cac75140293c74311594c48411583c2a3f0081474c50fd7d221920b08b8fe0cc620f5f0539c9ec9344de83468089e874687c599129999520f730728c07229ac8d064f314be4f8d2b49014925580bf6adc60fb3852e34e312d0e8f91c60fb258f50646c385ec80ab21c9c54602abeda1a3d0f07e16cd448e724c44e8a81a1902988760cd7c0a1931118be2ebfd00fd0bf4c42b1a8e718fc0e119bda25b4386b9832e92488fd07b64c49e5606448566f29014190650e8346a7f4960e0c8a552530295a488d0714d222ec20de0f17ec871e859b78c24879b416a668aa624c431449244ffa743289170fb9818987e01a0cfe6f055dfae25c8c506a30184e155aa3fcb7563f8f47e614182a830640d838b03c909)))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000004001400008004000001000000000000000000001, 0x400000101010101455d5549015110110000000000000000000) :=
(br 94
(k 8 14 0x5f8dceea921d7a7a0d3b70e1b310c86269529527ac9124628a460881e0b3487ec07839a404b41fd81fa258f5941fd8c9458cc7f66a1e9e3480466b718a846a050d2022710e2ca50701dca2d37f8dc3dbc1ffc3c1123fc668b0096835c3fa5d2d0f6f03f960c011e93c47de8542e011e86cc43210f7a620f07e0e172d832f4724103002372d18837deb865a49e036f0de0a80f1c024792c2a01f33103f30619239b)
(br 234
(k 7 14 0x4915fec93b8d45ff1b0dc154c8fec86219bf1634b41e43fb27add4f54d134af455eaaf454150527c69888a691b83fb0102a692dbf2480117e80e6903f62b16278d0f18a310f09e77348c52d18a5a4862691d1a42217350358b3989c3cda1aba4c456348c17fd3cba07e83f6d107d883634ea97b1a00adc2a1d8d20b37fb8c7415610f3d03907eaf7541bfc2356492319)
(br 86
(k 8 14 0xa895080a894d4d8f21b528c5ca3882e631acb07dcae101c2e6203b9a683117dcda48221724847ea93ec6ff0b4634c41fb8aac3649124de6943874ea83f25a17fd498a68181a310c5251207e49f96901b0193755625a6e008cae1268c5a4310db7c5ff0c5a4ca40aadde92960098e2265709bc68a80b12cb507248ac13b6c1c7bda9b0bc69886e03b89921b3280e6531ed4d8c83365cd8028451f26d8d31031d03fb26b5d365a4d9355611b11a431490c4446e2a64896e209c965a35ed4d84fb46b2437ed4dd888a22f6a6c23173d1d0f)
(br 101
(k 8 16 0xbec82811c924c211072c22b11872111d2e4e60b0bf281c94d350e43108ff0798a4a64391aa04740d21b99028f0950c922306268d41d26924b43e6520c3cdc8fb90fd83a14c8c56078308b1883f9c23b583490342d0789f922dea4839531d370101a7315f693449399040fb1d2d4fc6d0dfe811c85c74f43340ba43a494b20c4b2083525023980c0a1d37256f1bc39611181fb06e220e2b4905d42bd1248c0e2a378dc755c07d9143a0e5c43a1163bad9233061533acdd08d41c439bc66753108a244e08e389d2d0385aa6c74d1a8182708819349107274d6b46ba986639ab4629a06018c40fb15006313da10d4745c2488a6c160121886ad7492c3aef870681e195880c0fb370347e336f25df)
(br 81
(k 7 10 0x743b0d8b80d43a0d8436862de2c11c1aacc5241f10c2ec22ad24861777878a83b450db9c4917219d2430b0537ce2378ec92710d0c41ee9659248a1625ae42703eeac170af787ce43122857e989b41f6458fa1c611d86f0f39279b03)
(k 9 18 0x2292184342200bb4229bad1700d009f90c729af24d8e49a75cd1b61f1e86c373080537aa5a20d843686158e85ae13547d2408b086c316b866d72d1705c741157baa771f498d0dcdf64a0c2286308a7363b0dc31835d087162fb0c4d7ab6f0c48661529fa48ed4da98441a0b1bdc40b90c1724cda9b086137f9246641a19145352b79f9287e3706a113ffa28de754909d5c743cf53a89c0f1846e3e2a4b41e0fb2b8b80fd188012d194312d8d078f95d24b94184436862a0e1e4450ba0d353692205e41a4a0ba6dae364302e312ad74de926b8d90c2c2a36daebd0cca69b4520d1fa6f0ba1e9b174b4076f8b4937050b48649047e8fa4c6892110f556873109c024d2d0ecd43c0b1bc04ab24a6c490b1d1f828c7068edc40f0f81f66e0506a114d8784e57ab1c4961a03ecdd4c548c1c988d50661548b7418c446921c82c74c21e1881f61ca6e6b521c8342e1e07ab88ac22a228540b1694e3c8b37d9bc143086277498d0b708a2c583a7a1891822c21e0f8cc178f1841eae18918a82485c79bc166e849d63a24299861cc43f3302ac5c75293843a99d4e752e28ccc43e52939161fb76f06f490b8580b07d92c3687311156e8718ccb7c23fcdfd0b33138440b128442b8f1e1b8ec7e454393a61058e24b6386c920b5303f8d12661293feb513fee3079b75236af4948d1cb8aac1f66fc39883e0a969159603ec0a014dd1416015bd262c3562aac531bfdbc059c4ec9352636e1d9bd6a8305fd3882ea41e3e37cc49237877300fb40aa4c245530a866e21c4660e31d1496a67205274d03))))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000001400008004000001000000000000000000001, 0x400000101050101455d5549015110110000000000000000000) :=
(br 68
(br 74
(k 8 15 0x438b148549169a6c9f2269a93c1737d08641b5b8d392850ad8a9a0cfd5483dbcd82a4601fa2b350a75269191bc4e0281c5623a9f30df6e255faa433361486e271521da434998af4d34b40dc942ad2ca1bd721b1340a29370dda4946a1391465229ba58b7228a4dc543f543562a6c4f0074d343721b2d8800a2d24521725069db4901ca5ce6e0b80e935614854d2c212984d30f460284408e8cd52d692a6f47f34b08d2073f044a41baac3f6417498455b420a48022b14985a425158b83)
(br 82
(k 9 16 0x13453478a58f158d169cb4d2d12c228ffc960ea13cd187e4ba04326d83edc4d4b9fc1ea323050e57e4d2b1376e27c83c163f7505f2d17180f17c83e4dabd6d8f434c43530afc3379ab45a320f0d5fc1d0ac79192d07a68250b884666c10892d2467f710fc4d050541a43ffae2e658a6cb859b6db70107769308687452125a4fca972a8c540d0e8a47e62008ec9fa0df6d2293c8584612454496901158d71185cb57a310786a6b985a230b4466201cfe46023b11124212691421011880b4910f38565226846660a1e22f19d2823cc6a421da48a97ec95b9924d230c457e855b4220e9b83807153d698b052433f887463b085e7422fb07f40f51db8ea51bcedc323ad683a2928cea050cadc1c7723360deab1beff5c5f65185c0fc3edc5b868ce8c5f7369a0680432f32305442431ff2150a42a42cb348236d34d1eb952851190a219ba13d47)
(k 8 18 0x146e5d50039291057d6531996df8de1eb285f2a3f302e2dc5f2156988cdc8faa08fae5b62168da681b90c1c5f22de8491568bed1c5627008470bf417f8be6dddaa12d18e47ef0b934d43903a8e110089c1ff005bc1cd6074369a02c74d4145f9292c02271482f91486cd51401148234d2d4911c47149b84417d9d22f9e321d2da40e9a41c5a350b84403e41fb1734a38d3720340a1117248d847b72146b5a1a85c364f90fe8aea96e2de2c662700df88c351989c56016d96a6c843cdb5e9024a05025f3bd08d96ac0f1e77f7a159df8cd30e471e7436e5e994230d05fabd0a83dd47991808250fe9b51e6c0037a2a42170840b10aad942513f55647fde93dbc21268943a8e2a52e815193c5ff053a8345f80f6e799187fc1a4f9ba13d31)))
(br 188
(br 160
(k 8 16 0x1cea6430a40bc71a8ece21056286450dce836b1773ac5a920e22c2a86f25299aee0b4ba74530cb37ac1a033361b22c3fac3a350d41b24ec8a83889d965925e40d9263dae03ffaada2e0a1f86f05068570d029bd241c1b054920af23a4b476191885ae31d81f07d36d170de92c9388fda4cc19348a41497f43637478f2e20da996807528a62dea170e8c403e2f2cda31d30d8295849172b86c3d4186c49cb0f2084387865240fb0e86c1424838140cd241c0bb22a0544bd2831b8eb198380a5692d202065ef68b68836d038f76e140384b6d20b49e463a38e03c382d1ba8db41e310d86f5aa2db5960fb3d48f9748ee6e49690c61c1406815b462cd3c8d4081ab77a8c7d064592da5b4621a189a417441262d1e0a816f331163173e886e87052b03)
(br 150
(k 8 13 0x1f9be1903008fe4a068045c560f41a832b034620101a030a009683a014689f6c92b2353034028ff5322beb4d87e0dc98103a0a0b0340a6cb7b7c711d0de5a3f8348b4137cda491998330e82bb83123557a26f056385fd18c38e60d264ff3a6f3300f4a7300932039cd323a563f8823a6f332307a3b0b8ae053200e743a660741456ee5a029cc76010797ec9008ac7ada9e6a038ac7164948744f158bfed78d1a9af060b4cc323506243469695833710cd06d19b17d991)
(k 9 18 0xa4317f52e01b89a503d607fe1a01036f20b1e1e41b163100bd51e6138bac0e56015b2433139bb8059d01bd10d0e984adbe158089277c855fccc379c8045ad30c47e010d5683903168641634864fe021bce606530deb01c3f1480f7c725280c340a188e21a01029ebc846864141a124343e47d93102c1ae6ee34834721d01883808e54c011cb8a481a73758140c348141a6273770e4533b8e8ab3902819e958720e93ec1a3f0bf27f57d82c0b0165a17e5cc0e740d15f69d169f875c43f9cce2022b028350a194933233d4e60d08cac027f34c86f32780d00e2b4d5a4606a95064f2741a2fc9195a99d617158a41a3f034660401a7bcc8600c575a2fc8df3f4ee291bc8233965b1c5603ff309c82d4d03ca4e8ac4fb00c287e73348c40d993f8c99e483112c169ef281014cc45348e261149a74dafb239d023ff7582d5340a79e403a1d023ff06d0cf3b3bf2232c3e0230b64c40049f533aeb3ff28176d3c88d033c93806790d8101c01c088c35cc0ea99fcecd93972cc20294d93024e9e47629e4b981b2fe81b05157f330640e9905446e6204e73ad20f27f0cb681cc4140b3f8ec1a970fc2fe86b9984cddc01a290c43cb0fe2e57358a487ce0e4a427e585c75a4690e801391b3705c911e8ccee1aad612b35)))
(k 8 17 0x1991039dceb246dcff6330fe299169b7c6fb02d47245cbe706310701de847df48adccd27af47fb0ec4a0d1e85da3e6298942fca620ff62e3e0447ed27528c340e8442838a42a1fdbe492d00fb0beda25b623e4d8054b739bd6a2bf42e258707e9d21fd05415e973c6815b56fa1d1c410a8a46922a6d6e05433a69b5b83f43516efd682fb2445adf9bf31fd505cf201f71be66905a850be494d346db15cd212c38142e1f0f48ed117d98d085a195180421509a81eab5aed2291a8d2a34102e9f9152d2b4de0ff98ef8695b83ffae31d11af423d15b54d735f44b6160c4705a855bed91c0fcdebb4435188bec379687e60c2b00a37c928ac7c3216c1ea8bff7a5886f912103a0e2b5aa1c2e6f310329215258f83e1e87d0e1731a14fed)))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000001400008004000000000000000000000000001, 0x100000101455d5549011111110000000000000000000) :=
(br 156
(k 8 18 0x249954e13066059b89c5c0d150985289208344bbeda152826b1b82d367c058340bed0059c5f601b720e0501eb899256c9154e1996db24507d8e34feae4921fb41006d94d33b7c9c25538742adf05c921d0aa9f661c0cc0a4a27104cedf2feb8783f3620dccf56b15381e4101a9f647c01a143e7f74914d712c38d1250a8e5568202d35aedf339387ac51c8b008741fb739568e309cc222adbe2aa707f407160b738761c8f19b7c5617271be0115b5cbf0e07e4be4f6200ac4150cae78d4e3f3e1206412da9f4885a26028db520901b39091234e9c1e2a064437e9109b7cce032feb8248849fa5a19044021f651343c01b283d140f885be5a03898d4f)
(br 86
(k 8 17 0xfdb440f3695c8a033d1bcd66d2244fb248923d1a9bd129a4480c0edb0d4160599a78d3136daa3f2c82dbe05bf80c03219646d4d052705713ec9abeda0309fa6d03a035f37b943f438d3113264df01a29646d46a68433101898b521e884fae1c81ff1ebe66518d406219248a1ab6ef8bead6ba141d638380c4c441bad4847ad53296a372d5363508b399f20fe423b0e928d4e7e3074de968a0899d243c32a77883d6d16e3c039cd2534540281cb62b39a680fd5383f66f65435d)
(k 9 20 0xeb3a8a8a45a910f00c03438df8c92105147f3730d598a5f1a89c0a2adf17c345073417c1c0a660d4b2ac2a4b8712cb6290aa386f073fefe98b2048dfd359071a82b353bb4c14051581d7c115b4bf6d10144f9a0d5d70e414735bf8866f290f0fc81051597c0291457b30e21d4c1619358681837c38434137a1ea40c4e27f899880d8b15ad43a6b186cc6a0546e9fd238333e7591c012f8bec0501456d40e85414030e413587e9ae8b5340f39cd6358591207d9b4276f2c95c869f904c6b72d392fc4131ad08414b81a851cf4471482e05248a43c9b16c0a2b25b7c0e9c0299a2921ed9fc4715804520521e98784b3b1581852028a49b0f1aa3b6a687713a94978a07fa6c2ff08ff37807c52fda85fe0657129cb427a65138d033470b138c4e31e8834211dde4345548fca53b87447d56d1e83aa38fc9492015383f255593316b700b6a084a4722d761c2509474ee3db50f0bf63d310701848012084a6c0091c220061d6aba0e030287e0313ec022e804012b3b82adc226a1e02965940719844722943c04994980d362d9b4066a0abe0ac0cda5497ccff1331216700a0fd974ae1643cd59c2f90e272087cf8d106e129261c25d10f20b683b384d882906878823511dfc5203ecdfbe0f50ee3150be482120dd166a590997c0c0662b073f87e9ae8b53420988a40a53634291c97c139bc034a01f146a294b5d210020f4164fd0becffe0e121e18ae48e234c5326a850a94c8f43c620e134246894420903671f)))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000000400008004000000000100000000000000001, 0x100000111455d5549011110010000000000000000000) :=
(br 150
(k 9 18 0x1083fc07faf83400859a841031d87607eb3d7ccc031e92a108f4b206f16783f48c3310e4a9b494a501aad2c1c04358a5148637110fc06a53f8ec9c0781fa0e290224e06216336c12cc844ee1e3598d420fd0902c0b1fa54064e6b88a3727c888225f17ce4cd3c4a92a9e17d8cda4f904888044f9ece7b8ac0780a3ccd422840d2736ed1aa2132a840c1fa1242e061d80caa198b1b652a505806db3f271aa1fc0c338a07ea28dd9e0235daaa10f0cb3c0fd356736a881e9b0a20089493424b318fc561ea7672c807b388d4e4263194e6de520654e2717017d5148b494d6a2820025aa11aa8864b22a209ac99359dc3c251c018040e960388d0a1132aac54ee284066f070c8a47ece0783267030a8463b8566cceef930de332a99c0c5a01b145a1b420ca022b563f51678a5088a4072a3f0861c529f92801074109b7)
(br 84
(k 5 10 0x3bdb60bf3a4c5a632f2a5263e6da4d9c1f36c3f5293b7)
(br 162
(k 9 20 0x458f41ac0a1e1f0088c677f5b272480a26838a50cc609164aa2a27824861ac2a954f218244f9e05e3fd670940112c52cede42cf2184605088a8259b45ece424d679387da85b2722d0c12150d647e8fc1a8eda9083f25093550c430484f21b3d49344d9f230fb9096b5290a93c3200a5d8a37804fc162c87e5e4604a0ec612a783b3f05874270fe2c0f9e3359166b03259bf41d96cbc56128e84e87a52590b38d50bf4b6b2338012543a34842ae701b3db5943c1d0a4070a1100d64ad31a943192aac1c120228ff4f358199e630482206089cecf04c781f26337ef181d1101a95fc3690cdfa275a81f252ce3280ff0f006ee4b0791874009c89eb50188b39081207095b6090184202ce332a8a0d4aa0e92d9c849a4916c4e86108487e01179ad0e0595446149fc068703a944a013592d9c844c8749492e30a92d3d14478d4b614805148412432a487090f93c2162cd9348ee427b390cb6490481e1d01916ca190010fc919553e1c89eb51167210ced6128b2b661082731b54967e0b03045a52d97838d601536424d3f93a541289c871d21359787e95139ad8c3c2192c3f3c12cc8e416660bc3c0f0301f25b7f110164e111d2431cc5b3ce60793f385eb34fa2c75114901416110866c9acf0a89918b83f09148128a052180a2a2185c650f87455088bc6a150aa8a6f5c874043c841fcf9bb7)
(k 8 16 0x1a84b031b8746a1f1783b11978b46a5c93e8a0647dbb8064507a4c01a283c3a7e3967211ac8a5286445b8c0c6e161ad1441373967091721f07874942f01b3800b289c0c6a1a87a2a781e07a2a9c06398bd3c3e094900c212be4b6720d13c427e539ac9c6b10a3a185e2700a146a3989ccd0381ae63981c2c65260c81f191a8bea4b59222ca486150f93cf5344f13cca1f5b4084e75b981b027f79026710e83a04f2090585e6b92218541f0158d6c290681572f2388743e0b07190bcb68105a2f0e82c1f266d640498cdc86004562f070f064b91129138192f4f172432f1559a631b90c9c020a2984402270285837050590d641787b8c021480e0b1cd4964dc0a16c450c0527936729c12b112c5204f19b852d6152590f1f15b7cf))))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000001000400008004000000000000000000000000001, 0x100100511455d5549051114010100000000000000000) :=
(br 84
(br 158
(k 7 13 0x172d218025e1082e6d730bc96458b48434138b48492220109c6f1387e5140c2945a4249218340ba24774a490ef19780414430f8bc3af61d912732e4e60e72bc85cae221d98c427b0b8bc10819722e222182279f752c086972371085c14541292c922e0d458042a430162e4510a7c0c7090c14060d2f41)
(br 218
(k 8 16 0x12a0a904064b83ef84151b95c0405a94962e572180453157302a412f4aa3b2856818662f8d69b280a998fa1c0a2f1e45e810a816017702d48171fd32d016ee37b54149585196d0521508814b49b1d98f523c8477db60603406ee85768cdf8da291b76d961bca44390c7c173197805059441149684a490b956467a984aa862af61dd96864b3788d03f285cb13a698c0c0b81c0a32c1784cb034d06f0b904021f9cb01afe1464559af841c8154d8e193887e4e70ff90e01e38030b87e4e40219054920ada5fca02904490584542630393)
(k 9 20 0x3a430ac1a4712c3a8a432910caa0138542558b2589c543b4c8047b99ae4024a2a854393321db607da242a63012182a4e1705d12430a9dedb0a80eca68aa2a835cc170399caa2215b7c2a4e0e82a6e02f60589c022185402490558f64b44c9de140a39138d62708bd8521589c525506a680420bb8a5ed146b23f50c016e6110d777699caa420ee3b3313886db2d4d3d8842185d36042321a4c44551c3c0721e52a643a8a570e50c1c9d028bb3867a50e8e5bea6076728a050adb286038a83a3b0a8bbb972a50a8a417219dc160431bb82ea61a088740215895dc771dc3aaff4e805041708b64821a0e45c3a0baa89c8681157b12486298cc34f7265e0d64b011b884df0e6350854df2490e632f05dcc0b010a85ee71bd146e15d94d2adbeda1e4826d17a6844013baac968a3c82998ccc340e76111507d866db0b884da1dc082f33c98893818020508739019c64b19a1d05cc1c92d049c0a111738cda29570369d819c85c0b80f7c443b0885d543b39a2c2246b68174d330d028a8157399caa2b6cbda18f802053dce6111701416012500c2e112b8aa160502a02550b8bc0d050fd8022f13414f20e7db4d3d8445cdb250fdf29fe41b80367450a80872eb2ffdc3406a54821f47e95d0c1242ece014d05070cc4d052a8f7070d00a2e077b97968014d0738b914e4346f014100c4a1980ec22131868a83086844ce8fd4310c6e21057719)))
(br 80
(k 9 19 0xe45d95e22a379242e0e0e994168204c4445038546b172f3440a9b9144fe227f84c280715358151be144c8eca3e0ec16c910457c42e1f03029a24bc545d16384262a09452b82e06be1167303fb0317a080373a21202c240a4900816017319c2e6b0e924bc47e876018711370371152818943a0741472114fb654e6b17271a623d9048370e8081717ec8051e145fc91e47b8921c026e22358741d41273875c546705ebf3d8259f5c1503856072d8769c0115ecb5cd91654faace092144ff3d8240ae14f7c2099fc9230670585cd7b2d7e15f32a287916732382c2f02492058b0088733048ec02226e01406390583a822e4e4d87cd60144d1a4b1202c3a825f14a255c09194a4820f459502c0600888822703b850f796c8e60b08bccf327a7394ca9f13170bc490ea08a512ae1ac0c5b1f328110b91894115b02201e132c39c68913804143c540078400a9787648dae06b0fd9e70e43a113302a926b870997a28bfce319d4a06b98bf40915c7e2c2d0be94968e1184c95126071245f139cf21ee2a031316dec03551100626550b5f11d2af16504fc24732a085e27059f2104246c91146f960856e9c454d0222e45108153c9045c334910e5b288a27f5e203cb3d8857c0702a2c0612049141a210122e370301bce7929009e73b024041a82138049237059519)
(br 70
(k 7 18 0x2f0bf41a0104a1e41df04d17ea9ac1fd5c97217c9016850feb6a553e2e5b52a821fa205c11438e82e058442f1baa09c4a17450fc87b382f26a7f44038782c0b051701781cdfb1a1ee3455f3248214efb4784411f0e1139793e654a8891c224765e1fdba20bc4f4a8909c3f21f0db0fc8788b38890691237a50e979a26727050e627d14121)
(br 62
(k 8 15 0x282c5d12d705dae2501c4a430e6c8ce1f35cce2e12028bc0bff5c0ace0d211143e21166ac2d043392854170459c2a42036f87c9c67058840145c24423e4b003108b8a9161c15029be12a284b5839031085c01b3a2a249e34138a811158340aee3d8c85e3c868e40a2a11b449c2f0183c1200b0fcd59aecfb4190d6f61e037880b260923411ec32f10199659019181fa96428716cafd00a4604882461ef12105496212c9b40cca3f3e38d4e86250bc821f0812f0fbdb2ecde2030cc7b2be466a70549b38196b14816ae4b0bc073e4668a7c448403695048a07fceedb0fb5a9c329f0995)
(k 9 16 0x4642030b6ae0081814528713c48e2571082a02c8c87c5040c9b412426e2b9ac4227170051a4d651143a001b905c3f22fb07f7441d0fed9267059a21707dc68f2010880c03370b8efab1280d9c9e2ca71282522b6556bfd0948a0105c6b3c38e3008741627d10344fcaac3f255b8e7c008cc4f0bda1c88a16ceda8208814296d855146ed6358826b7083b410e854964f3e2087b051542c9fb410c3f2f60902fdb6e1cbcf12711f0e27050b64e770ba246e4b116d670130e138ed169f93ca5c2f04a9dace708fb0547866164e6f10d2c896cb5cf919082e210420505c580634d60cc3b02884962c43b84da2e8911008a842051b46603268ba249c048862c4b270080315138424ada8202e0b0310814cc210e9be16e62ac84061d2702c042133804df2a807d556226e3e1e1b84cda059b62c251b7463c6b551380417aa95c0fd8ae039f33c583e3701d5d0e4f80e2c440791f6418f0447da203abb6908e30583829308bf5c60f05c760b0280401e3a503e07d81815dc030f8c9b8421f29d9622c44060b00c6b39361c088143b56172727c014fa2c1bc60ce5e050ef395c02270cd5a080bf146b6cdb0fc88a8b0887c02ee2f8c872051d6b0995)))))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000040000400008004000000000000000000000000001, 0x100110111455d5549011110010100000000000000000) :=
(br 164
(br 150
(k 6 12 0x1ce07378793d2a4203e51413a784e9fdcf2246227da647e011127a49549b4c52121ebac84281fe527f2645247a6030907a06296580fd0993)
(br 102
(k 8 19 0x12a2906d5a9ad263e62450942486270f15c221394a0fb21878da2521852ae0a4b68f1109e32f1720f0fb5407e8dfa1fbf6d3d8c5e3139b03daa2907c620490cae1f2907d49196aa91b4bc4e138bc07f47cc6b5b93590c141617fb63113898ae270f92db4453c4485c4a9303ae4c4a512a188fd5a938c6129895cb12708ea8621881c94b20747a17311295f8c5744894a4bc0704eda933d964861e2b9480a21ac997260bf44ea66c2d516ef7398c743e4a16d724f5655ba4f417a178462276b06352b54309d52162189d6a6b112a4da720383a6d2d89fbcae0b8f4fd105f0e4fe8c61d82c229e2709e2201451300a274f3d41c5243b6bd99686038631331930761e23148bc2be4561e1894d480b0f6d0905e14b684c11e3450bc268605b1d7)
(br 36
(k 8 15 0x5a80908964bd149e6580663138a42403318864c55a2ae40b3ea57ca2ad427549e5ee13d0bf91480c9c29219ac6b1ae1cbd16341109f27a99084bf9e17b2c4cd6f06b6a1c9541aaa94a2855291e81f2f659213a4b61d3784a739bd145bb52f0913d25b41d0060780e241fe7a216d97f2d10221f948149c2c9980745b51283ec1f816d50c2d93a24920e9bc920a07630921d8741fec5ad0f564319ed4a7898891080a4f07fec83fa028b60b4f1314bd852078a6d4ca8709ca52d9641d8737879081e92da0943c4935852a51a9fbd4bc3d07f231a1c4a0e1e29230931)
(br 44
(k 8 18 0x10894c617804960453c428657950d64b1eec89e261ac2c7601ff8907c8760b18e4cdf5226064a98c4a818987c845fc84deca903802d4a5d3c06268610c3d2ae303d2de99482ea424c41290c24427b81f29128482f09b32c8f13d9731b910cea0b08822091343cbc13ca8c41f0c4862112ca899ec140f062060501606053fc8062f3b00e6ea54c710eacc3195e54f60f97f2543f05929523e570717021259509404846a4fe07c8b82504886541fd37988793db46f0b95c314365015cf43a5e27009f9fc079798c0e220743d2a7206a00bd87b684d2a89052102fb1095cc29507090114f028844c12876a2783a132f0bc142b3bc26572f0909a6b12988240cb913cc419128841406862184c1317828e4130b178f)
(k 9 21 0x4c166d3185212279189e420493c0c0f9024070584e8a2503196c7aa2e07d8c9e29014535203890f4426508fb952909243136cbc4cadbe3021a5258f4bff2a8222105b849352260feacc0c13599b414814060b1317fea53cdb2787d52462d98dec5fe849c64f228a4248e87c2e9a6d98c61032fcae9e37ec7dca2180ca44c1f09d53105db21ad2a64369080c1f207e49e1f2489e9b520b90c3f0580c034a358c43e6d12cc8221ad0e3d45129784a5b0f838c42521c866b0e83f68a3129a9090f094ae4f0170f0184b649f6600a1df70585c06620866b29310b80c26a4036c83e49fe22a244544ca89fe44bd886db3187c31044b61f0280d0cc6038eca9944c1f92c46257e8947ada228c6011d218015583a5a48f636c3c067a0c65401111d0c90da81e7595d8f5a024421e3a1798cae0b98cae1f8ac2e57d5ad05e0f4fd8e82696190444521988f61e9e0e0744cf62f24c9fb1793d527b31078071d0c849180b69f8b2a2f070182f3905a68063f1895c1612218adee6418d16547a95a62212f0f07e2b17844274500ca8640c179883caa0b09c0fe474860331134f53084d609502353117248620f43058f)))))
(k 7 14 0x96681eb14a825147e0b0bc1e0ea102a76450082c0c5513fc3e612ad0e1f6d02c240b03b30ae62318243e06cf193142f198a88acf188041c52098a42c0b188181225c2a4900b1818e943d2a7a121f710ad520bf3523a8f530142e140e84819814f4243e164bb30ae023191f60a1512c16521acc43e09031923))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000000400008004000000000000000000000000001, 0x100510111455d5549011110010100000000000000000) :=
(br 186
(k 8 17 0x54110e864e73307064ac0ef18f40315c7ea14d3da587ced26834546169a0a1db526204a663102198d4d037680b489c4a60d14dee6c9a71998382a5727935fc8d1d9bd12cd019b61f1e8bd0898350cdae35ad0d455431a27a0406d317a6d98ca27a1db4c61ecda3d84c74f56213fc9e816a91e812f4ddb01a0eef1fcf10c52cf0a82a110e82c148576dedb527462758d4a03e4afb52b881a5e128ab7380a1c1c5626aac2bed8e2b0729bddbf21a158344d008acbf65ec009581f257038321a00a37f8eea40f93f85a5c0e0d4d130020a058163a3c81dea9e87c2c4d34d40513c2a028541f23ff0fc02310d13cd467d8fea45e02c6a3132a7a6e780206958fc2b0681a0f47b3a323)
(br 150
(k 9 18 0x2111c3530a78875c2ac0ecd52230c806019961c466b21112491390c43ae4503fd3c18d4e7c68628d6304247f842c6db2189c0e540f64a846a1901becdfaf0a1e190aa2b0f508fc32524205b9cde571160ea12118542a949254e13d454f0c43235cf6d09e323f9a98a0325207cd390586235219febac82d8882cf50a1f82c227ff0026e450952a8e2543f26243876874718e998c1c311e98d0a0af5f8c31290f6548c0fc17321948ca818459280d2a57188dcd6020fc0e633203899e314c29fc0667421482cfe00522356dd707f663654edbafa63581e38c4a3107b30046235d76da11180d0424128487a6246e2843439e8749695e30a11b84b175c3d4daab7ca4091886209d74114a2725c68d107a569d9609229e84e54989658c0e4ced59b2419a9904caa1384936609d168aa11fb381b7c4b318640fd238d4038046a193f85786cc4f0acd862db3dc0731ab004e6563f3341773a10447e1528466390c8a4340c53ce5ae0f1f9582a378380d9ec82a4f6bb644b0b8544924c8e67961e3152cee159b18efbd9b650835d50198b6d22961d9243b03410d61c872580fea7edbd835a14db6c3277992190721c1fd2b4f676d51)
(br 168
(k 9 17 0x18a6797e4ec2be78583e0b8f5984e4122854867f1140a3a5701a52cf3f8142b02015ab2a16b615c528162b941e028356cc4c9324243f9ef2054041a630f5becd229fc26714b85e0505403939e6792c632a76388e58a3f6787d2a3a07f79e160e6a8c4390fa54cfa93705205cf0b00714e78599e3114f58623ee2254dcc230ad954bc03804fe05154bc970a40ae2a92331d31907cca4518c1e473280ad6620606fb4497814927ed508486093287cc6055b01472d57903e1e2f2081f20fc024209132db1eda97b6842c66107224b63c96c72869e04a5e0f8a41e9e6200f663d2b978480e1d5e40e294f04a18051f988d754310577198979ec120e79493180e0381fb1ead4d657093183f5744a3978723d4f21952e4278cb4c1e4ca045ef6530752a6a0f53c0f7201cf50c14179e00e7939211d80e1ead8e8c6496b2e41ed16a8d61d13ce40701074ec5ff3d2d50e210f43db7843b07a21038cb7c76721d8283d2387fc4a3bea076249239108763f9c8141eac0f319be0f319781becc65e2671214087a07fb45d4c51d01c071d7b10cc681353fd767)
(k 9 19 0x10a3501c0a3214ca80e4294854a142878487c26138e274b6c2aee2975978d404f538f0c978d535360ac6fb7305f1bda9b23fc021f97b0320ea11780747bd83f21f188540aa61ed1ec5530f67e1905a78d473a14d03e2a4f9b13511e479390c9d42913048445e508bc2f0902e682f009c4320a1c94a6c05990ea1905a705e17a3cc65115a78a41422263a8721129093d40a4144ceb8a0f27a148fdc1fe4250515a78442d8a4bc1613020d414221905e9c3c8adc60a2f0889824508982475028aa0b13310894a98022b0265e458441fee2e024e4ff20150ee456a6d4226a53d54a561587916523182c729ea60e0524b04988045e721a8645f9a448ac4e170e913a79586b9a0a0b810ef1a8a414acee2f05e054c1c978e21c8ce6856a60e9ace1dc3ae20fd08c603c2a1231c90fef84c1286eea3b2f12c7192828985e111c87c2f089343e53bea21c4262239011071c87e886217b54442195c1d5ba32a53ac4391c46331298387822520980e390f044725353ae0a45f9a08b445f2afe08a88a2ad3b84a27433d8865131056793))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000400008004000000000000000000000000001, 0x100000101455d5549000000000000000000000000000) :=
(br 100
(br 166
(br 96
(k 9 19 0x166237d579be6757bd9be2131c269738be8726b57c28de4711ebdec5927e78f80d133fb04d43506ad61a5a0b41296c0d15b32c8782e7f0684c0e3efa1d4fa1e350f659748f972130087f6ef8cf0b429d27f1f31c166a461ec04c1472144285de87d785737955e502df39730fa1b2387f726230e20a87d7473137d06ebc3c21446ba1e6a19c05ec6f8f97e6a07c040a8091d755e1a5a660aa3c733d6788c3a4d6faaf0123855593e85d0123a04342607c51f244ce0099c8e1e6a095ad02471b83caf40deb7caf2056c4adf0b8596db8289749fa3e0a99d624b88c59ba52ebadf33879a8499758356f15c93f48e3efa07d783e0f04c1b664daccea130543c791adedb80087afc4ebc278787f7cb444c16f84cc11f027a29b306dc2dc444f7c068aae9680fd238ba2a2e87c8e91975bd78b30b579f40103efac8183d590265b6e6719ebcd500123d99fed6f5ecf11816812b99a07b757ac8f8ba233381ee801088bf36e2b0d847110d8e4aa1caccd9ec10cdb04f75e0428eef678a86c8f3ce6d66fa6ed795e53388bf208cee0c2803011586c720d03564017b235f)
(br 168
(k 8 18 0xf750983815bb2a5d85fe0497c8c7573a32550213d2a6e92858b62d57411e2120351a29ca2e9cc3426d321af11e023f9d4d2bb02c881e07814b5262612e02269918a1f236641b14e64f926415398684c72050e21e1a5149ebe02462f81e262291cdbe807953e8097d1a42c73da629e45a9aaf0196a3705a381516cb446bb72be80c3a874163f2a3ecf9ec077cf517e4a6548dfe9917e7ac1a41abe3e17fa8cfa075d8d20705f6abf1c3e81c795e2aaf84082c7bac16552f85f019e4043a3f2a9a0810d3a88654fa5a0901c882ea7f496bb168780c75074141b2a276e6f82a57ca54340a7b006cea6b9a0407b70349e6cef96807b71becb67b7988cff63e5fcf)
(br 162
(k 9 19 0x395985c169a36c10ea2e331d5148b3882e06135b43e3d3a8aa7417a4a6f0fc8f572bbb5578bb269295cd68a121a75bd51e4983ff8f57a6e1576223a9a4060d81c5c1f1ea28597a0b96c1e71071ba5b388390807450bb74f457108224917485823d4569950542145506ba3f9f6e76b04ea2dc02dfb265e40393c056abbd600e0b3a8011527fa9980275eb5d06cd8115b8cc3402452e8060f16a3b00848fee7e4c18e75a9096693d83da0676e16dc4961115278470902a4f5d6d690d132ebb705bada8b14f84956b50027506bbc3c546d695d0eeec068a13cec83bb0d87775071014f4e86c2bd60029e761b13c54cd74062f0afa03a14ba33d3e950b1f01c8407683012ff4af7edad749934d53d115321f0902e022b06ca83f9f6e01e22c182e6f4f3b4b801f10f8aae87501016754533097d23)
(br 102
(k 7 12 0x3472f31b2e8f83c41a696c1e268453c0944c9a3e4f81c4aa22bbe004da2a1b55d7add73878d92e8ab740475c54364a3e6c8bfea283b737412946146a053f822dd4f3d3daed9c135263eba498981f19805ed47be628d6dc0d93d74f61f6723)
(br 186
(k 9 24 0x6f4781b81c436a1ea080a3b4fbf0b34f02aead40709d8817f4ed16ba05e90eeec6938aee5e0c25c826a91b300e16012bf68037600a013537d9ae80ecd20a2d2e1507fb1548d49d2a921309a43b00532b34e86aec0bda1b47ab3d109d0108b6aecd89879ae45b4506b70289a8807eadc8d0be6cc223d26c0d6883c1fa055ba889bc47c015b73bae99a94e7665106e832baeced2e1501c149b511378c99a207d87c8e5d9777eda1bc4e6c0df409c691c3fda448f7612e2685012ba43a026e261eba030ec731348ddb68061f51005d337e1e5133159da6d1e91b72446ebc0b9da5c0366904e6175106c26d70180d15ec9b49e0505fa488ac0a696d0d87edc260351af4d00c0280ebc22753ea8e083481d3544360843f6e0076e79510d0885191130146c1b01af95026fa0991cf604df4056e1a3d85934752398e30a8cdf635335b8030f9f55e3aa3b9a2c3544af950a2e70f0dddab941abd6e260181cea95c111df)
closed0_0)))))
(br 152
closed0_1
(br 76
closed0_2
(br 164
(br 160
(k 8 20 0x21428fa8383e0941348d2c5029766c8f0fd363344caba94261454e6c984d8a3794c3f3654e9c5857fcd8ba1353698d552c5ad1bc162b710718ef5070e30a4ad21e14704070996c440a060243c3205d5da3aa47a63a5c29443c325b3b16c14113a9bcaa0503013163f0295407c8244ab6d3460dcd79a2fc86ea61ab04711f02a381aa98088822078606c1283e43e375aaa6146a1e1906c3e51c3cf)
(br 102
(k 8 16 0x118c6370b879e2d516c3a1712965469e4e1b85d4a9448c6a1f172c637129641dbaa5878087091b1974a21f6084a171ca793838e24f18c9e550f82819571289c63376096c5688c64f60a4b964367b2142e0a1e0227ccd786a0f2f982b52d4140ce0ad4729e4efe2d9140eaf02c5f9158e40e32352f886e95797e640dabe141c83e47a3e352fb04070c0364a6307c80a8c098db0cba93518f8c3af5188d1611808c8070b4580dbcb0c1cfe02be039fc0eb897c567f28c9803c997c9e7f0b02acbd99832b170c07cad43d7d460d93db41b394534b8eefd7c32261c4fe57ce9470e4c2b8dced3b52c111)
closed0_3))
(br 160
(br 102
(k 8 17 0x1b43e0b04a2e4b04a51193701034230b0cc26014b1bab906b5608f43e5f6f02c96c114d0c6661064a26e6a0ed01750e84494851e8220b518fac43f2ac1a3f21bc8741621889d52c6eae06844ae95b541879ea1106f90d9d9e44a3688a0479430d0ecae0f9e434253caec44195913095023f2f864bd2e8899851250d8be7317c357622aa0651a07dd8b04ba3705f352bc5da81e4a5117c2e308081e225d1f0701f5d0bf4ae430d004a21908982be665daad78a90a154be2fd00aeb04ad08d7a5a263b4d45a5d0cac98259afc3)
(br 88
(k 8 18 0x1f0c91c014591db2f116a3e47d52145569807220719048caf11faf9500e052a8b406320c80c7c7580954770d158320e15a14320a09510e20669e2a0c6a34ab40503818c8470ffc14021f2d594d0bafbda10464121f0fe805be95e4d654181826ec6916abcca16844691a81c039a4347e9abb45955f01c2a0acb60c137a12e54fa0fa0c26acc66bcf1033c40323fc2acaaa268335e0336dea284b0b632790d02aaa080d8b259068e6f1f42426974f232aa6e3be51603b884d0f4342205032f49a0e4ea4ca75e3ff00d5e4d068147a074b51a3034ea552364423c147e5a9100cfabaed2f4753f46afa39663d2886b0ab891c4a83f57a7107c8f808337bd6a97edf101d7a01ef59564ab5e9c4b4be6a2febcea2d00d66073511c3)
closed0_4))
(br 168
closed0_5
(br 72
closed0_6
(br 156
closed0_7
closed0_8))))))))
(br 96
(br 160
closed0_9
(br 152
closed0_10
(br 156
(br 88
(k 8 17 0x1f4222719cefd138180217e8064e03444e6be7f910299670aa2b00b2a9c0c1f210022b2fb3ea8362a19c6c565f1080f1f745f0149c0d11044041225807c9c40cfa161518ece21089f41233815e63208a855a5d5f9f47f100c967b088547b048642a1d0507307fa38190a8241ffba010d00a0152b38843a560e16c7c9940b38d61901885643396cba0a23e404095119d1e0d11477717c32210041ca207c842b02804220e208250fe28f7a1642c2124c2c8664a8839e22b8380ea24a02c02062171094274f807c5ac03fc73927b1688806512b8a9626b16412ba2ec38e86b0e8840396eb7b59cbe2d002ce2c4bace4fd00d1c6f21bf27c1fd16bcc06b2ee084bfe8d79842be51bd2f0444e01109ec770e85fa358849c1b012f4f)
(br 86
(k 8 14 0x585cef6b128680e233c9c816391303e0f4b1aa8d9f1d234365f6103af60f8baedacb1469f4ba0eaf9281d7b78d380842aa8041fa1188436f3a72041b1d0c83619857b05cb6bb70a9d9c253096c3ad131d76aa01c1fe2c658874c21702d3a4a0226220954a162c94512391d03aa50b0bb0802c91b05ddc1b2cb2452ab46d92710d036c97b5681fe59e1811763a173b82e160e82d9225691ed4e5b10bd60a9725c2f859c5753b840125dec97634397474010d96ddc440e8bf4d9e1778ba65708b96c0b964341657344bf92e8e86c94172d9948464bc2f3597c8903d4e2205ef1ac952a688f96c2a89694965b294145f0c92cb67217864192886d54448425087a432058adace1516127)
(br 102
(k 8 18 0x2541a02ae270287300d892c1280b5abb17fa648bce02f48726e228e6ac7419290a7741b064f2290d17c56bb0513b580125cbc744368839072f0465e1f1d14b381b649789e0405149541a1b195124c72b90d2263a730cdba5218c5e55ab052f557e921b7467275b06ce921aad5c8d259158dba26d9c9d7c7b6b2fc260bff1be2070c60f2da54031a04a1d44749433abfc262906bc8960d01fe17c6a9c76ec44718649419719c64add6338da4dd25aec0e092714c14c94446e01634a92cb23a1780de73d50c44722b6b067bf6e8ac2bc95d84a8b0805008c90f871d0380440592ef098bc3d4c2f88aaab846551ba88221d1b8f82717a24147215d1362790d190551117a9815122ec444a4e398115)
(br 162
(k 9 20 0x1391dba11658dd3086eb434ab5cc0f1e550e9baf71081c54990852c3a073740e2ac63494ddc21018e6bb2b8a43a4500c9e24dd3095454e44c4d8ea743ff1763a366697f6717a8795fd87fe7f93b888220a80d7f61ff9a41c129adea22574501fea5a5d7e1d11610100cc23b87fe1b392b224b6253099c06045dcae03d28071115131ea220880d7e2eba4398c39132e9ac74bc2a8882242a5055f511888231e791508dd633318c86813888041de65ea220157d9a45547bf044f21f132611114f68f27107f86cce19dd1aa47bf0d80dee9ac3b1e69639e6ccbf47874363e0386c111d6ea94020dc787fd03fda48ece198cd684e4389c54736b052ae19dd0a4308b864ff2c73e868531380615ba2f1ff41317f888e497e07f8eb3b8091caa15444060883ff74331b85004f27d0e84407e9bad50d08c2e483a57420e9f432648ce53131109fe7d01230905e3ba94fa1297610340d359dc2e1f5323426fa038463c540f95444fa09dd822463614c6c526306bc8aaeb1988cba33e6178cc4fafec2e1f1b1491c5d179081d2f14885ac131486c2e2f00ee857d99c0f91b0c6fa7917f6453317864849c14050e9e4028e80936222b09c12dd0b83add0a85c7c360898c1531ee86c0a4226065324e10cb7364cbdc99893c89888421b050753e4530bd4059c0d83f5baf31ee23364d9083dcd2ab3622071581f1d5280b3e4814854cfb3b89888ac0a1c814744219237b)
(br 154
(k 9 18 0x7c0a6711a6b128bf425169542f62088946110a7c5d8cbc6988c1fb25b44aa5a6703bc51c029544a7f9039380b96cbd840e16d540add23c886c1b06c145e1523f3034aabf034aac60e491118683f42a87ede60e88406f3632f17e81782221632a8c20b0283f64f92da70b40de28e1c8445b3cc0e721085978f25b07c84149c2be41ab91281ac54e0190562a72a8bcb41ff08ee2532a8845401b283fe15f3dd5d00c665b34d4a1be40cce722d8b60e153b8465b1d2b9ac0fd96c46070b2f1e4772987ccc5e1d050841056c84ae0b0d978b666ad0726621179187130d6993eee61a17936dd2d9e4bfe1fe4e75a3b9180cb5642d9c8e70fc9b34e039a4dd5b21820a95a61f9539087414690e9842d94bdca028e4b6070ca39210d979380e98594aa1fb3b886232d954e5cc63479544408cb6ee07ec2c0fe45cee5b052f2aa6cb5ec03ee9457a0e86cc34e5502a141ac909)
(br 166
(k 9 17 0xc70b01fe150370a9103fc438e1a5f958c21b06eec3e15c94c21d15cc21d1502c91177709082330aa820ea9f39bcd6160a87c6b19c170fca2e062d81e160faec5dec04770a95c359585415330080206721e502120ff81fe40e33648484d022e570f0d0ac661303c34840f0bfe01671bc4a17528ee07991dccc0c3585c6e4b011dccd847b2d8cc842f743c9c834169721592148764c24130aa013b85d9aec5515a164dec0bf41507d8991cb6074942a43a887f4591fc2c6f42bcae8fb7606e603e02e62aa38aa0dc4dd6550db9ee8aa2a808eee6399fcaa662e3bb34aa8f18496033b85c173c8a80802553eb988f3ce38accc34b44bad9a434c299f2125711e06573092c0915dd11e614ecd8ff20195c895b5db371d54250b9ac0f1930a2e03358a98403049129704c38e80806093b8ee2623d92f3049dc559a610106fb109e454a201826271c340378ac447a700574d1048044c01c9ee8f8393487966bb090bb3fdee9ac04ef576d3338787c1faaa04d266b150e80bd82ac787901131983f40fe4198b96c566c07ba03f42b93fe21155b3c9ba078e11e339b0d264020d13772d11)
closed0_11))))))
(br 144
closed0_12
closed0_13))))
(br 92
(br 152
closed0_14
(br 72
closed0_15
(br 160
closed0_16
(br 164
closed0_17
(br 150
closed0_18
(br 156
closed0_19
(br 102
(k 0 0 0x0)
(br 144
(br 88
(k 8 13 0xc50092ebd0147f9ada0e5a605b1a684b3298cfe9a0a750327c49815340c240ee7f052d48b68360c8107a06ed0ff8b4ca3352e8209019085203052073f9344206ca2d370fe5a096285a8304df83300a28259a2d4d533513a66291393c0193c4f3f2e27806216d32821032780ada650a9985b0327806d727815953e4f6a2acca250308f053a98e028ad34cc0e2d1422be2cd7c6a9100a5a16ac8240b4d5060976b4c7f25fb36da1)
(br 16
closed0_20
closed0_21))
(k 8 15 0x8f0ec3a77d89fea7350bc41279940a2986a6898161ecf96a97448e63552912ea7f0b0ac5e05886271c0b3fa247f050b82eea0e95bdd98211adab2c011ebdcd89a259ecca7f17d9a28ea2d4f8ad163917994c57c01178bf9178e624155bcb6490b0fe163f02954ec293f9a8bc0e82866750a4d40149fd20ff4f9e88421030b890023b2a83fcaf91fa7c5e1db2a2d98aa1b95455b53b3c8ee3b8923a03a84a1029ea5bd80a6e612aba8f65508c6aea2f30af82a8e828ec72fe09fe2da24960a0d01ff42aa448abc755258521af61a9f8aa3f2bb0c0845508942676f71141e27fba82602b88e8a53184cedee31b45d445388eb280a0d0141aad27fd981d1d828e5fc0fcf4e94b6b2b874229d87e39438e879d238b77ac5e7f0fc0acac63894c5e1b022ff3159)))))))))
(br 76
(br 72
closed0_22
(br 150
(k 9 20 0x482c523f018020b5c8dd740b3fa45540b0c8e4cc3d0641d4289075a10c81c1fe2a1a4c844550097d92ea1d4aa2979036671c2968532071e058cd4c83864525a49d0998c747a8432774c818c704bc94e980a8b9ac75410f85b70439f4c838a403e5320e47c82cb2623f3ccb2192e825320601c7a161bcc53e02058bfa85509d99852a55080f5d1881869e64286452125d2b2300c2a572f82cf323caff034c82c1fe03b24be17598435d03fc0edd0a03466f65f54964a707e4be62264deca2185cba7a0103239b264563b0082e310b088220b0910cd60490512370b10d723744888be9b4c9e4090b064e5543f2b959486e2442456972c988250b8183e4111b8e4ca59990c42e2b612e475410445ea41c189040e123744b686212476123724cc41e8400864ee990b02402724485c6e99117f01c92019bc89012a8acc7059c011896466555b80113eb86e270f2a4fe6d50848165f218c564073fe0b3e7867430b8320a80b24562b81a83da02c222b068b81a9f410f091720f171299417570aa2415a4854dd8c00d8e9c8edb448241fd36e08a10d1599c021105c462c9d8bec0708e38226781cfaf0db752a832c50c55647a94895a1704f60f4968f0d3a804011523511120330819f72247ada3b31b36780d8b1bdee4b05989746567b266c8c00f06244281c56e5708bf6339e1d8e4aa62ce0325927ed9b3cce610b574dcb90a9240b23f915d3b07bc4b9f5e224de466d514f)
closed0_23))
(br 88
(br 160
(k 9 20 0xe068acb650f92412179152691509ce0fc87c5a016d8245b178276406148026f030c807012d2a80e56051b6ad4982834065ea29b5e17a9c121d43aa52f53824a4112bc965704838ae78450288aba05e79b5357c0196612ea80ccc8f2b14cbc6a3790c8eaa1f67a69880ec92f832c9030fa841fe17ae416310c85e0b296714206018247e124d60602556757d183487c6a5ad5228091c0ac1a3b455f00c5601854dcd9412d1dc761243a8920968081b83e6ae4bedf7a5e8d21501c582a1d2b456d20201819455d5ea2d1a8e2488406a74111d1abd5765af03f469149940e3501c15650baca3e9304e980e29048143201c64528504de80a829a42b05516020f06348ac523e1a40e0a3f058f464b41f1d9966622c58ac2d328ca1a1f354981a1a4141adade0343e3d8b09034d1e6842e9375c2a01cf20533054650a3e01d228f2d42c180701069580fff98481f328681d780271dd7de0f62c140c022d3340d0387fe061d33a3510ab3d03895460a5b1583412699a66d8f47f6648ac7ff7a1e40e6a6f02c8e9740a963c030380e3d1ab7e4340ec1a0e0681e9a8ccc37e834ac039f84a6a898814b48fa9cd5348d6842882105358b23818a2121bcd2db1eea8d5471bcdfa1f07e0e12a22a71574c59df4045a4960e0315811a11980433070660e2a691482dc71f9921b3b460585406569e4c93c838642b9e0181c17465182c520d434d1722f0707fe56ad49867b42917edb6a7188642f188654453669464c2490c1cb603f90da8a4444af92681807a109a367df)
(br 152
closed0_24
closed0_25))
(br 144
(br 80
closed0_26
(br 84
(br 98
(k 9 18 0x73518c48ca9488d425711b94ac238922a9133b864848583bf06f90df6e903b09284600929082541df84b923a0048d425f88c1d241b8b8378da408de40407499277ec93311c4e0fdf7f0644e3104c32691b826192124e0efc1402c74c28eab074c25488d7ad20cd14d60a41b6ddebdc9a3004727f9309c8661129a4c91a88b21398940246df8710e0fd95ddebd1d30886ac18d08d5ac3cf40783815a6830378e984871630c387a0ca301e3a195192829e81792034811be4fc946b929c472e31d690f2052351864a3350f2071f816ac71029dd4646df0c9922666458e4309cd583f3d71b8872d64e41a1c0d368ac2627c9730303fb6f8780c01a0c1ae67f008466392929a0592442309240202c741d1f9289237ab30df809db7161e3a613d0355480a647e5283f422470f0fc0282420e08cf456058047e309e928468920908012510a4b48816f87c9c165f9b67a5ca1e24162208956f53f3303670fcd318b541e0421d0087974627a838b1061a3f710708546831e97a1e248841f1e0a04a1d8b359e924029883c35eaaac6134a1cd61e933dd34183d10b53263485f60ffc4a1ee7058b36818321701a0e8d340f1b61e318b045c40e92924422b6924d1206cf6e019ad062101f910bcf9461548843c8315c982708879b493078867c0c5f60b8ac4a0106805a7e4ed06df185be0b1d0c818bd1b41fb6f87fe0c32d21184c8724030bed7a210f21a0593b7af)
(br 156
(k 9 18 0x2e3601f64a6b5894a86690be583799c589cc20113092290a8bec2f9006c437ae06c52612b3391e1705c93aa1599cdf2c530567353bf6489d680113838a4b915238735a0e8a76d742b06919be1d86c341583446bf213572e2c438d9a41708c8575968e1d9020a4e1841fd1706eba8711a49b6cbb14686c04108d3964abf111bdbe2102d021d90c2baf36c922c79731393bb63b91a689968ad648540a6d2780992e6b101cdaf309a4c2e360682cce052908237078b90c370046615efab6fc0d13c0e028b4d1b29a1baedb8f277134908d6d2eb89a48e2dd24b71103ec9e6e2a1281c7903868aca4b47c2d45bac3a212386f479689224b7a3c4316473304883984b44279b7007776114a384622109bd12798b0d244462dc0aba872b8789fd128b70737690b98434a14e28929a484454333c8e8096e61085127730868a44b9b94c531d238a4420a392b0f226a4fcc3f224d23e61ff078020581c891d04454cc010d2ddf05a3481f2c1e6634af42a2d44984791d01034490e80b993a79207b41507ffcdb6bf38d529144b2cb4446f729089c180e49128cb32a7a6ccc2329402b73acee698f0048d345296df8f24e9e59a9a91119dccc14b70054a716689443d6330ccee460a535a64585802e221790d1902c6e15088a94d1a4822102a6f22a6b6c58638cd35b492237308868220b55a2a45c70453c9bbe670b5129309dbe72560382c1a34cc8f23cc7888de0d0ab7cc71a63c441f06b7c22dae60a9854a2108a218f11271303)
(br 164
(k 9 19 0x219a44d378362e23a19a49c0282c7425139345c7e43284e2256932d24cc6db4d34521747e9a0e2b05269250164acb0fe926368f6e07534363d44f92695d62920e2e915623d690110c49572c47ad20ffe0a9b0a7aa0e02389a49c4c0148a01db1b2485f234c6f549b5d03c7a0fefd443d091a7a0aad1321c96491145db43d20a6c4dd49bd1e0a46469b63793e774ca1c1e6c4cba4736d5a71408d8d3248da6c1bda42e1b038c71d3086cf66db627aa06c5d549e89d080a172ac9625c78384922ef8142742348a469208a51f4db44b1e9bc3d2485c24a2a7c1c4cba9fca623b892e3209163618837b62290c6e0e266d354a4940782907a53ba4a2409878bd5ac424904311705de414523088217da48a41c18a48a48d2c6103f657250b82e3d41cb717133f1c8ac2486c4d260a26ac51c24a283605719069406c3d247e9603b080c28f81e284621e42056011d294843cca31b75889e65239e8c21b06c29309c8d3424f31108021b3590c0e9dd4a6b328020f9d7210375a962ac5ddeb11f1889e7abb7e0ff4362900a523fb08ff0b994f4ba310fa7a69a813313487a1b858423f0fc42266608c0b02cdff8a2662276f09337051f884691ba4c4c05158050ffadf8a266269b954693278f0f2d113110fd1631350cdb229df03)
(br 198
(k 8 15 0x4d420be436a10140226cb2502769133d31c264686c527f3488c94690a84cf534a13fab66c1d1460a0d009c61b169bec1b2dda4529a4b0a6f8b48eb71fc52234d0d36e1cc8ca1b7ed4db941496ef96e16a84468e111420a298b5d15ceb199a4460273394444c94293483f0e91a851c69238a4ba22768ecea1300c28df3c84e85929be53d830145214a689a750bf4de05008d205009126902807b49a264a3e1482685051c8461e89b7c05b78308d6e119844c7c491c8f2eb29052492d116d2d3b7050e5fd34ac5bd084c08919bda22708711028e54aeea104493a26f334cc4e3c2737892719a5121c939cccce322924d28937bb8982d79868ac493484d86c15dce23b114d2262b6f8bb74d03)
(br 158
closed0_27
closed0_28)))))
closed0_29))
(br 68
closed0_30
(br 160
(k 9 20 0x110580f4208c9c6829188222169a847f2a31c3c62290cc684d182e150085953ec89654ed05b2ab2425582e108ed16b11b8423f66db1044ab14dd1117a2c90848b0e10b440ad61f044de346b0687c2295c34329a03c3ff0f8891821b643ce2190d5188d043ba0744461d0c82ca8480e2900ca6ca8323e0fd886846373ebc02b443edb14c1673170d10d1d8152486218a8380c5080e3c1f01406a1a91574dc4e746979a2056d80c55b534d735526230bec5e9b018e3db02c3e2fa94fda68844c54bc8bc0a8188f56d32b9186e415c90c0a9bc92d121d9a389202248540b5688c43176da3ec82aab0093f6931f36877038ec168e0108e010d2a8ac7c2903455b4b40d0281e0d432b457021d0a7b214ce21e1a2e5e0a83d96454386e550b21c3e020601c02c2550580c77c8bc028b9241f6d8a90a06da5a329b5e36c3e9a6d87ea40fa4d96a94d2906293548684493650f8a861065b617fc53b21a9b5f9e1499c230099c7e4a154de8a1503a351)
(br 156
(br 102
(k 9 18 0x2d4f23454151c8257c4b07dc615791b90ace025e4355ca90a8e82a630b24af267050ae51a78240ac60a93c7c18fc434ce9627a9c124595190afc6291ac6e010241474056cac52a1d85d2aceee15da24a09fde31285c1c0ac6321501db9250787657ab15cee1995438ae370ac582fd079dec6596b4f2f2143217e8573b0c8a4298a8a5e49f164a9ad620742ec6b10485784e6644927854e312e54fe76770dc4ab14a824c64f05d0e4f2998e0414950b9dcb67485c640b928ec8a03ab8a6a74f8f0ecae17793dc8921b1def17021a18c86123c9c4ee0a8e86404e4cc21824649b8780e394f01c54ec1c9da3c5c292788c2aab85c8629950343ea704a7d2ad606833014d4b04a4b35a78a58c64a90c9ec33159c8a5e5cc2d8793c3e4a854647915856042e1d99cb9630ec1d670f87854ca8ea784f0b8ec08c61d2d94e9e320f83f3e2a0a4e1ac7c4e71a2c924b0980107148cc266e272bb18070935634c64f89d8817aba1c25898bca78c13f5143c4f2a688be2b8b81706b6fb6347dde2a1941ec69512c55ab0bc1c0fdbd907e4779947c33916ac924b9512d8c4c19d6c0f8e55408b4334e9e222789c52458221a2b0442a4e33808110d1589eaa010441a0a80ec8fbd82a0385cce6ed971817156ce9807148e9dc27358abd83b265e0f8bd923bc0439bca076c4e9a5a3393c5e0a8b4c62749f4a770dc54bc14f60c6aef281179ec2e1a12ce60e1709e6e2a22260462a292797bac55138059c2f0bbd43412c4a1507012a8eb07148bcee1a22c4ed9e1054d1951)
(br 150
(k 8 16 0xb8021d1581ad937f6cd040b438166ba0a1db59d92111922ad60b9b282871d6c91591cfca8660acdfd414a8d63719bb4474415a0a2c037b887073b11670451e331655ce13b1591908aa853388a096f954213902434ccb9228250944a09ac3a03003873b0e8a80e2d57010d6520278c06172121caa065ec120f45448a9de173d90e126e57112a49f4abd8f6672c87a9d1d8ca705b0e036d11572c60080d04010bfd8d7b318b43c7b6a8b4db2a9e2a8a6951c9b40e663680d260b80d260385f978463ab2b8882a88bd916956d4701c4f3680c2393208ad14033d9560725152b80a88460756c561763164160baa8ac213382276016f8ac24036a9145b15630f00c56174f9054e0b80c12c72a0543af60b2c8b52a9e339b4f62b1ec4416175127)
(br 86
(k 9 20 0x162db0f92c2097814565b1297d9cbf92107f49a1952d4e0959f5d142583a9dae2507534545b3086f21cc985dc25134f22b12c0834bf1270994428b1a208222545b3804e3c445e2f81b38045f0e80c9a2700eca284e0506844269d8462d0c339084b2133aa89c9a73a2c868a01890166707c68740fa680c566e43490dc01162495f8910858bc36cbc2f0fb389888355e54011d896e1588672cf6509bfa1a167162d39802329a7b0f8437b0d03fa088043c5a0d3ac150500a69783808a61016516998456505aa99c05594e4bd340c0e8fe8a6b01d029224a19c89a0a3d86872ce560684402085b6ca2d069782a491f0141a1f2b0021a110547de44d108189a88191da48a2289be43a3b80fac229cd24ec42009ed162715c8aa226161d8f6134bc020ed76d85e0c90f2c4397bdb2a8802ab248742f593dca876672b390025b169799627ecbe2d3287e342d51135388855838ad44499500cca1f6c8017b1780d444d4e590d230c2430acdb12458d01c01088dc3e430340e1f157b134ce063d8ac460300834225e3c8b48b10c1f944d477ce91795c8a227c406028b08406ef511143c074a2021e2a4a821258748a4fd45945c226a71163)
closed0_31)))
(br 162
closed0_32
closed0_33))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, false), (142, true), (172, false), (148, false), (108, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2.result

import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
New certificates for the first agreement at index two. Branch on the
two possible colours, propagate the forced cells and retain unresolved
boards for up to seven further choices. The picker favours a cell in
several short residual windows, then cells near the centre. Only the
one-cell-per-board property matters to soundness.

The 238-cell checker and compaction argument follow #361492 (11311945),
based on Michael Siebert's lane-parallel propagation. As in #358276,
mask only after combining the red-pair deductions. The window scoring
adapts @para1lel's W(3,15) step-six reduction to progressions of length 16.
-/
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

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
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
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
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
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
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hx : x < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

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

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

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
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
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


set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem part0L : ClosedState 0 238 (0x401000c000000000000000000000000000, 0x181e7210400000000000000000000000000) :=
  (br 80
(br 152
(br 156
(k 6 10 0x12f5650525e4949529454c1497ad7426124e99b1a42491d0893a67b55aa0a4ce4a750fe4d85d1568a5152a5664a26d6ad906495661dd5253a84add461ad69a30e0a9d)
(br 150
(k 7 12 0xf71e46887b34d368710b4da8c2a864c948a528613652a49c9b3a9744d8aa4948a49451c249d3a8659672b1dd4f4a94a710ba2ec20e565dadcc32565daac7ba7eca45cab21d4a31cc3136cf3aa143468e4f8a70f74294a5a934619d45ab665699)
(br 174
(k 6 11 0x6798652a14a294a7116a991a26199e52c943a89d2a64a52b243c90b7b854c2d23438af32cc95c65e9f2163c90b4390b9787551a4491a36564f22366b14a799785c94a851c5257b90b48d46bb)
(k 8 14 0x132264c38d10a9289b4c9d4a6a7420d2b2ecc26045d986ca21ca352d2f7685d899c698429b8120bb56a5b438d7b750e37793685e346071a4d14d14f754a946295ee48e0b650c34296a52bb5224145d24a26e344a92382d9552604912a49aa9b7518693a470515e48a553b4512b3093a274aa136154ef26cba26d32244e3753a8abcad67041b0d14518c21c4eb754291b48e4a4a45d0fe308aa59522f70c7b0a92792967ba1d4a3dd4722e3890aa6aed2b09192958a73e84f933270ce46d3fb7ab335132b712aa957947246c927d0e27c3464a9a9545d535388b32ee4a7519627d769515643a152224e85a545ba1ca361899ca464c6c4893e30e8e64977271ee8dcad36d9))))
(br 147
(br 104
(k 7 12 0x12bacb64aca7434d2bacad44cd47928acad34710f2b42933451634acb4ab3476c945426ca10e9bb3ce73253b4d15916b696c93b35069d664a2dc9f2950a4ccb45da8e4fca44a5474d70634ed6a9869d64f234d0e4942ad3a94cd4b551852b8cd34ce5f39)
(br 176
(k 7 14 0x159a2e0494d9c52ccc25381535674cd8652dfc5e92942d336192926b81253672534d4cd77632664cefe42d33b1a7ca6a4a1b2b49d3454d499d35254ea122552554b24718a361a1642ce31b2c33e8c338d0ba68c329667472ca8587d4ce8e0a9b29b373ac87921ca39284956a9d3666a5a4aca96d9a6caca19a671a564ace330c7bb4cfa3dd8d2b6d94a70214af74a6ce5f57357c64abcc32966739)
(br 200
(k 8 12 0x1434fed36512ba5a8f591695acd4255526c9635fc6ccac4da57475a8b510b4e9db5d0b595b66b34d2da9fa8e54f024bccaacb3f2a6abcd4d0aca9a94b47b48b19074f99595cfcb193e95d2cb2a4b47accb4428a3bb49d5a9652761226a9d969072d4951594292b656cd245296a828a4c1cc6ac69b5d8bb1dd074fa8f2916a52a0a424699c6911e4b528e82ab38d109564da2bd1f39d225ae84ea25497ab2b56c8ab2cc9ab8c9a96a5d9932b1573334c4d52a4cd4682b0d3a34e5339)
(br 192
(k 8 16 0x28699d35250f74150aa69d3294d45e94367cb46c952969494b482ca50a2554b217594169a5352d19e5ed2529748b4d35175953592874943519654cd2a82b0efe50d3349491a8699d2442a9a74ca5351d24a8c351cb6c65254514a2e9d32d4971abb29aa4a6a29674d35351173dd6566d8da290ba6a6b5917b495da44b2a5250da612a429d2bb9188f26c9aa5aa78589599a7cb4a922a65a4b5d214b4ab8d33a6b242a6b2d14b2cb4a5d3492cd6d2365434dc6c8e33669642c6ce0ee69bd14429d242e4b2d4d4b489ba756a52d5f4ddb34daccac5993515659d665654da659d5928c58d2b5596ef771873a8657dc759186366562dca5718b769d4c719b34dad8e32573525671d363e34e5245c9f192af13e5ba6c7485ba752a3bd1f51b0c5aa966739)
(k 8 14 0x5752519e5e992bf96b12a4294b53958e353d2ba38b2aed8d5fd2b929531334728ccddd4e914b2f968bb5145dd2d479ada4549b2594ed2a49d33ad9389672fe9f51c43a969bcad0a5fd4742cd32126ccae4a42ca3ac7b525626ad6529f4439564dd9eaf97b9b968bb58c6ccae6b590919292a528a539ec642d3332473d8d3e4944bf36b3a66cf1ee4ac5cbd5d9354ce8f492925a5495d95d52569a38d92a5694fca454d764d98651d1f598a3a3e94b0e8615eba93ac314a4face6665cbb515352d41d57645ccf47a544bd22a571873d157d5d5174d47b9b28f9c759959531775b14ae314b334a5a739)))))
(br 92
(k 8 12 0x147331db3f2744a576a590e2ec9d51cb44cd0a27f695a93f3deba3dc872ca9493a439ee97d065b4f2ba57495ad67e2578d24a5490b42d9442d9e61aca9aa765b592caa498d1cd95d94edac9254bd2b56442d274216a4ecac9194795a5f1b1225a93b330a5b293b2db8897b426116aed12d48c69cad0b6524a428b721dd24b6b29da0d142ecd3282ab95830e564d9ae9634c9b438d348c8fcad4634ca2cae5f09)
(br 97
(br 132
(k 5 7 0x47d2323f2b1438f91f95a46a309d2a89b3a89f2450a872827796e3b5a695)
(br 167
(k 6 10 0x23f334fd1b2523a91f5acb4a28ef96a148da7e6068a47e72912664cd3a48e8a46e7305149998d32de362670b959398f91f10a4ee045ad065a9523e9592b9c848c951f4e52b8d8d924a9d2165a87)
(k 8 14 0xa32442529b252d3b491f48ebab512295b645aabb1b135b4891ae92a518956c8d9254a34eccc578bb5a90a2d4c73669627cc73650e5a44ecccb53652a20ebb4ad472d2da529294cc51c1d1b4d8c0c7e6a47d337793369ce45a9224dd3582925123354ad0e4d53716f2b4a969256b3a0b6130630283caece82d067e51cbb4ac95a14c0a929122e91a574b16e16f71506365c647051c659d751dce38b8779184ec2e569510b95a8e6612ad9266439074aa742554b99a8f174946c93b2b9c864976b4e044c8994a839a3d0e51dc4b39474196d14364b58f945574a2a6ad991891d16561766c9c72b1de2569d9a96f1f9c8859d418a72890a3929d226912b5095a8c9585a14388a342a729d24a5b9369ab665b59)))
(br 132
(k 8 16 0x48d2b256f7246a30d37b92b48edea3cbc871291e8548e269324fa0e2513689132ca334c9b2e93a3dd292249d4689b07f34cfa4d90f89236959a7a52c2712348b2508728d4b949390535b9751211b391c54d1126ca825da28ab13aa913648aec4e91ab3929541a72f47c5ceb2b59932b9c851ce499604a3e465a28c73244c931ca712b4d922bb1a64dabc7b8f251aceaa1365d264949c6ca0a3af9de7f1c495a349b12691b4e4a75073419224f8a1936879592b256cb5784f9cc4bd3e9b245760e395a36cf2568da46d104d3b4894a656d35b8992569b2bc235ee9794673245668528a5145b1fd0a11a5b1fcaa49522154852442a90a48bdc44a525d978c72145e96e5518e9143939169596539105b1fcc794d84f2a516e4e556519961d54d5d8469857a25b6512643984389d5a695)
(k 8 16 0x9c9ef2f3a4859da871664ada62dcb36898e4157685159526a61c485273174949ccad8d308ef34cacc2d1246d174aeca3a52576a444cc5d9562ccab8fcac599c71b678418e699a4695aac9b648bb2369b2722665b356885ba5f1b48da626a33c871de142de0aa58b74a90e19ee32ce5e6728e41992489f44bec2414959c92fa0aa421e372520e326372d0ada0c732ce3626cab2ecb3999a71711a2ed6e4d8e92552f53497aac9921e3639d471a753838a9176b734e2f2b20a4aa5e38d479f8d99692f254a399c8e8aaf))))))
(br 72
(br 156
(br 149
(k 8 15 0x41c6c97a4d55926a52aaad7424cd8f8bd8ddac6c97a578d92f4af8d8af83d4c769c629576ab8f7262e31ae98aed7a57866d0ca98f895495b3171c66c8a934d357b8d98b9352a63f2f0af97a0e15245af4cb2bc92b662e9f09521d7a4fd376595e2f49d143acb64bb83865b8e2e13b3514d2666b6b45e3ec31765992750f06c685298783635da3b49d29cd926261aeea232cbb1762ed0753176c324eb3ad89ab0e3ee7)
(br 153
(k 7 12 0x8d166bd26459976a511a2d53245d4a504d15ecbc3363619b1ba38ef47e5e32ca1accbb08952b4e2e931ae9399a7b9318d92741d1ba985797b1baf866c6d1f978af095a1c744eb34719a24dcc469b5c5e95f278baac8e877ace4e23a66a63433bc66a626bb4d278ba7c5e8a9c9e0e2f45a94ae91766c93a953363614a9315ebb3649d8b98326b7745e3ec3)
(br 113
(k 7 11 0x28e54e871d1262be7f26d871b157b188ee0cbfad347a1967525251ef31a9c5c8d91b5295e3bc9b34e3b2f0a52253134455d457a324a5a48ab12ac3578ababc9c50e2e254a545c93a38871435a94aaaa554b61a5f1f)
(k 8 18 0x324bd2b64149555535a8b6457a924d5262a2831cc935f99a54c935ebdca6a5f1f1262bcc7769ee2bc6399aab6ca6c77a3e2a36756c39d05939de9aaa36311f97dcd0656cef23b35546a618c52a0d1f156d9156bda18d92f4e651443c247ba8ea8c753149aec3b532528a58b85e94e615a48d51ca1c5c5ed4d26126d92f51f55acc2ec83b664e8b88b16aaaa0e5ae3a8ba822929d9aaac2270b5b0ab2f6b28ba834b14b5ea2ebb8f8a52bc8725456d564d55e3349559b64a68bf335639ac7ca78892560e3b91e4daee36c326e51d25838769b28d2a62e5463e09330eda3debe9b28a8d2a4769b335153739534995f54d5636587518d8bb28ed926292bdd17186424c35f9a31fa1b2c8ba862932745ea60c349c6c5e89b5ac5dda45cf72375123697d6d76d3))))
(br 132
(br 66
(k 7 14 0x44a0e9596657af4b917aa934471917659411a75345c9f95bdc5488f9b25ddc5414c57a27da23dc5d52cbc8f88f89f93d0d86699c62ac9f41d1f9585dc1c469531f91a8c2ac538eebb529520ee83a3d7a2eda25ca1c2263a49e92988988e49891351b2891aecf7a295295)
(br 74
(k 6 8 0x4c4c92a427ca35e952146bd2a424a8aa5ce9749885298c6494aab21f3a274a928aa5d89c449ea21524ec6e634d)
(k 8 14 0x8d3448fae4a90d9baaf40e8e2a691a9d2b23e91a5e9520e4712353a1124ed65a21847ba576517a8906946a76e213a875c54d176bd988944c4ba6c4e246e9a344b92a45c51a9d9292b4954daa954a893a1c5a21c5925455249d2b4c4baa9a2ace2c9262d126230d3238a7427ea2a9b28ab27c469364f92f55838d946151b24288d238a9a1dd1f24d1a9d2a64a652b22e4ba1925ca6c5c97662274439731d2eb313885ed649f8f75a686a3e4447cbb3de862f68f714c64a2e32f237311546888fb0cd35cd749da6895d445ccc47b94765555327528229298d44a9b29494c74a54531a291d51457cc4b8abe559415153143e74e25a42a875ae9234ad3b9114357d3a4bebb711ef319284d2635d51461a7532a5)))
(br 147
(br 168
(br 166
(k 7 12 0x2557ae30c74c8a3a8d7b0b1b25e93346e3eaf8bf34495aed1d23e83b5c4c5ee8dd8ea63651f2f616ab1a6838d92f6169f0854d4b509a9d8f8996c91f42d7a2ed4741d1f57b0c6c89d36566564ed4d55651c5da3e4e9b32b618bb2ac5fb0e36e7)
(br 116
(k 5 5 0x5f55915e73cd4738e72beb3451354c94743abf49)
(br 76
(k 7 10 0x739871d1c6b19af232c6959af5316b351576ba570b2baa28c342e0a3358519b454150a4746bd2473a93455290b615455af645a95d29466a145f9d6cac28bf59c5fa86f7a28bf9ae7430ce315f33a38e38e90b69461a1c73a17579588fc2daf75)
(k 8 13 0x1d4c1a1d5f095a2af499aa68595e4f91b15663aed1f73875254859c7315257a1dae72bc4a8e398a92bd2edd42948d558cd575850ab66cd4ea39c61abcd9438b331e0a41482954829594ad157a11a61c7c61abc61b9c3a9b15e52a28d05475592b295a290b38e62bdba8989453363aa51a28ca621a31d466cac29d45e8baaf4a93363a286acaf68a950a35590f35ce9c43a8a9a16f728c9523aa9a4685b3556293431870755d0e28a8edac5963b432b3575e8d330d2342e0a2acbd216d32bca993e46dce85bdc41eb234cd17b953b3a1c5668a5a952952be3dd1f42d5630d0ecdce90530c95a36e71766bc8c828e35ed1c42d7a5f11f668cd8c8af39c71af6637d17a2a8e39fa36c72a6a3d26ea85))))
(br 104
(k 6 11 0x95a3b5913a42d344eb033526b311ce535316cd742144a5ceea17abb1c747988d32ece34cd478c88bcacc92ec71d1ed21766ca8f2b14ae3acd144d94655966cd04e913599289f39cbda690ab5)
(br 152
(k 7 12 0xb929557524324a929576e709b5d9da7194eaf12b859474adc6414a335c9520a8f2cd76bd3424d523268bd3a93555caf4e85eaed2b17b47a2ad4ac92a9a8d293b4d217020ea42d9525c688516da5a6f4d2668ad90b342ca4a9d0a21535515b2cd19a264a513a999a485a4aae264851327551464ab3256c93338d5e2edcf5d)
(br 192
(k 8 15 0x4954d4d45c8c7528a5214951db694647b8895d88576d657a3b459eb30b2a695992e3ab92318691bb4f70bb4ad86e332e2fccd5e09dadaec95bb5ce0d3acaa67bd6c5657a52992e342d33a4d145668a9a85668abd17e257594d5869d929a505e98fa9b4ab3451ce38d926388294da521d869da68c729aaca92bd42b6431cb3294b93a68a57d59928a5a4959186813b47693e73aa476ae48d9c6c9a6d744d6925fd6347463cfd35112cfaaf2bac876d35591793b69b35b483dd3f5e9cebb11276c74224edaccae8a23e73aeca6d8ebab5)
(k 7 12 0x49442d348f9ce76aca1356536cd48c947a48695b5a39db4d0ab8f95eab9cf3523e73aaf59b4ad4ab9cebc91dac84edd692cd2f25a51dac892aca82895d290b69a68a3d958da4b645a97d28e9fa9569287599291b34ce32ff69173791a671a1759a694d35292d94559d24ca94bc979be94752ad4cd2ca42b66935d)))))
(br 153
(br 152
(k 7 14 0x1a2659934514564b6454d57510ef42cf254def4b1767b94e4e9755a8ab536a248d673dd4b6ca542477552e1624cab7ba8c2f4afc691715f23b293a42cbac8ea305053d2bb2a3a828b5414eaab1ee9f14ea5428829923aaaca7a56a53889322e8512624cea711ee4ea7c49b244993ac3ba84aeca8eaaca72a228ca72e6ea75414a52d532cd)
(br 167
(k 7 15 0x3a54d0892e5795e90b50c8f286a5296bbb28af12a82af6e642e9345292a6ad25cd49a2abab529aa4b643668a46692cd1458ca6a4d586334a2d95355361634c8fded0b4d6a6186af364a6af6bf8128aa59ee514a2dc51928b699793566b446145d1c59a26ac326b0bd884a99b2351c82b0eea187053dc91a162d586cd4c824eca57d15494d5d351)
(br 142
(k 7 12 0x14d5a41d4edb4ad49ab34a296a4d59a2cb458c892d155516b4db4e04a294647d9a8cb445a4cd366aa11b5f23743143b2b4c579b2b2ae6efa28d3a6dc41cd538fa4623e91aaced4993e47d860ce5493e49bdc7ba3ecd0cea195295ce825ca731d5661c7c8faa691d5f6246cef48c1cd5348d56498af61c7d3212661c7e9b51)
(k 8 14 0x5756926a5c94b512fea99494d5b2246993a54da8c14a89b29515e4ad1fa89b2a302e71b45eca9355c59636cba098123e47dd3519a91f1571b1a717a4b3492a8210ba5a5e9dae9494d5b24d541668bac643352661c7ea23034d5045c69aa4b6451d742ae925a55da0b3442d0795a3f51b1b5c92a365d54d8b89332cafabcbd8c92b34d1b22e49bded25ad534d69215e97aad0515e5eaca32caf256bd4bd0bb114a4999657895bdd2f5ee743dd965e95e3dca720a4db293a992574da0857ec457dd49953451d2a3bd5e5c89330cc92659a214a1ba49952c6c5d4af34eaa2ea74bbc29512b29d2d3a4c8c5eb02a48f7b9c94a19555ce172bb88aa976ab12a66b0c4f9862f6172b2be335b12668251ecb1915e5192a2e59a32dd323a889ab344be464652664a6aaf33a42a4a4d47f4ca95a345))))
(br 141
(br 152
(k 8 16 0x2f55b17ee33dc719769593485ab67b9d49d0bdcbad65299224ca75949db894b4bdda52d2f3b4b3a975b5d84eafc3bcbdc61564c94abf344a9972c97bd1421cf7ba9756349d13b495364a153a6954b2a4a2e8e24c9968a4ac9b2bca73440e26d5592643aa430cca991865359295a766a2f4d12cc9b136af2ca9a95e4d566991a24d96657a74ea292a2cbc87428715349b29c57966bd15643aa4559869d4ab6455953498b2a4cb8b2e161c499286852cc4ca9c4aaa5b2cd165bfaa6594cbb899258cc9719da52cbf4bd775d1ee6699d388f742895aad5f2f6ea595354752b4c92b2cf634769b51)
(k 8 15 0x9296abb2154910b559a659af464a56192f725eed12a82a5ebb38e8257c97adaafa34d33bee24d5a21573548ea2af20ed19a61a65d4149517669e74e2605672fc85abea3bde4a5c49a9a629c9365d45d23dd2f3a50a5457134532a50872555d4e94d4d5b24ad2329b35a89554ac9ba4a95dc54126e254bf3a6562ee6b51a2b0c97aca495374ad2f5ea9254d4712a82c8ca29a2a0cbd5e47ca8af57238cbb2744ad0e4aad4a4b643b9728fa6e95d45874f12f133715a6aa4bc552169a9a899a48a52f43dd4a5e973713468a549791a3450ea76ae3695a846b8cef53cba933430e74389521d862ed572b0e2ba93335a8c7495a6a32d49978b309b49966a7a3897a6a9326a5165ecb8582cee3451a33526b51167496c92b2936353e3ecd))
(br 159
(br 168
(k 7 12 0x11d055a971d2bcd7658cb11d53d76aad0d862a6ab53ca9ab2a7b0dc71f08373a8e27cab1b2c3838cb55c98af4d98581465f5f6d673aac5d565aca9ec38fcac8285d9af054289ad64cd29e6bdac5da5743ce8e74acd720b571c6aaa57434c8bd2a4b52b2a7ae48fa56a2ab2a7abcbb9ce63a8ec31465caa6cd1ded7ba91f39dd323)
(k 8 14 0x2ecd34acb923a26a5cd651db4ad448d2b264bd8e95952586d91498fa466bada16a97d36b35d20a5aa3a5d66a48e92cd2ea5a9558e90b38e9242e9a3654330cd39b9439288fb0cd342e6a42cacb8caca8ab510a92d7485b342e89d928cd42b664629b690b58e983216872f68a42e9b5995e0497871cbe46172bd2be5653cb925745256b5b492f13323ae9052567125e95a149189d95a659b4104da6b592d63a2d69e48d2ba289aa5e95dd491a56991728566b441a6ef9783dd2f2fe8a6c953564bfaeb8e2e2ac992f4194cd17471ba8e3428bf51c9f4cc5e1651c6597a6cc2e5731))
(k 8 15 0x12f4acb931b815048ea62476d2b529249a568589ba5e98aad96cd1c626eab659354c656d9172c0a824c5695a9174bc4c696a1b2c9aa632b42d9a38c9aa872b42db35728629b69153cb943d8d66569ba6a15369a865ce172b13a6c8d38e852a154d2662f2f28725b8841f3a6750a1349d4c8afa6cad1715e8bcbc17b0b5295e5cc9682334af29495cdc95cd52522e92cbda2217251c6294c9a1c5c1db634bd562bd922bd3e528b5295332b98d1424d379884cd053519651543ab9b25ec2c5e93e28ce343d1c4c8bd2650e0ae83932d72bcb910a6cb353155d4c57972988bf55945133316594553d315db9e562aeb1a6a167577389f21e8ea9cae3a0b395b9ca999671aae3f51)))))))
(br 152
(br 141
(br 149
(k 7 11 0x274b5a648ea5ea6a146ca124ccb5b66ea9531a76a6654eb6a8d144d952bead6264b9768e74084db64a9d449d5bad4adade136d932c5aabea33515b5468a4b4fe166f738c9caed6a14ecd99a94a2aa26c8b929a9aa56ea3648baec65bdc71a1ece1354c9524a93ad95f9455eccf192b5a6ad92bea9ccd9b65)
(k 8 14 0x3dd2f25e5cd6753fae7722e7bacea7dfc689ce2d532529862d57b270d12fece3de9f5317a769ee99ae43dcea10a9b2f45b56a9a94f52eea996c9676d5351ef750995a97ad9a881ed56f71ee26666930b799a9c4cb3d9a0834db646c99f5154c74495351944b5565c95e7b09b6ca5a57a9c92d053a2ac9d29d2a0ea792754a1343dd4a4ad94a2a6a4ab6449a5a189029d54b2473a2e26ccb29e164b573a991d424c32bc8ea2e9b2fa26e5a1374332ee68cd9d2a2d45cd15ee2828eaa6870f747aacb0dc457af493973b38d9b7d369621c93294b0a4aa6aad7e26d0909b4ab6452d74768b9859ef4597aec264a6a76ea3644cccd2a1b2a6a749512a992a68a26c4d9f495274308eaa8843d9d4b7693a790933a93ad11da544c2328f65ea646caa2a95a8f716b1d1ef532b67bcbd4b39))
(br 133
(br 150
(k 8 14 0x14743d9cb3a8c57d71a3aa7592c617347b9973a9afcbcab2aed2c19a754c8cd5650a67db12ee53a644ce552a6c463e246b93329e56990ab42b124ad33a513395528851865cb2a995a8a3aa6a5afe4b7f2ce59e4ebbae2326be0c9add955f10a3652a5ad667e30cd3a1c29eca8ba644c9875f16a28d325cdc45caf68e322bfab7710c7afb2ab8d669651ca3af693750959d4bd4c84ad734cafc4cd9c4c97e71d2e8a0e3892672a1465f865a8cbf6199a334bf5ccfd4b524b6a9228cb9b8d1eea17e31699a8c9d3f0bf1965397f8b4c8bf2ed7b47b2dac4f9922dcb5b899e559734aca3afd8616b2b2ec1b5327512a3653371325360ea9d07520cbb42a4b6516b515c855a744a8995f9ee66d954b43)
(k 8 13 0x2e49332d492bed9136929b22e6934b25232cd995d4463aba264a9294b9a29511e4c331cb966895a6cb0a4aa6a746693627d0ea92a29aa8a4ad6a9908f559465d8bf2d4c32ed36956c84f976a3ad427c993b90a9d132d9a49450a7a29450f6a2a910eb55ec9c2f56aa295f6c8bd32cd929e539977f4f852aa5922925ec9c65c5e8e16b51575453657657c2656a54b2cbab64bd95cfc2e53632d4a2944ed460a274ba8f7a2aa2d71526c96a9b2952a4acb9294659b29b5185aaf426d3b49136d9a58d730cc719e55ae4baa8a5ab646cae69314a4ad864fb2d9b33))
(br 145
(k 7 9 0x132bf5d45d96ea8952e714a55d47a5b8c4e94e2aca36c8acb64ac97ebb8b8bb738a566ca2aeb4713a5494ac971c9c5b95228dce28cab778d953895af57117f175d857dd451eeb4b0bf21d4a55d5f5971cb4196953354951eea2c36b0c9bad6d4b77827c995798613e7952d2dc733)
(br 149
(k 8 13 0x65ccc55ae6b328c5150a2ccb52a4ab659736c9352dc55a6ca957cbc106b9b3c1469996adc6ba7d6633c876592d6cc7b5dd1c2949943857b8cb32ed6e16665dcd7d5059e5b4a52ed4b5cd2727225e96a08cbb9afb6753d2f55d4c4b4d959c6ca5abf564b5aaea1b36ca0d9b2d0d4d24e998afabd1eea49d2d2df395a84c93acd10a4ccb539529575d44a90f671b26793acd2fcb29654ec64a6a5f41a2c5c5a9535d88369d2f10639dcc9a95215f67a8d4d56136b555d66515398b9432b2a5d4c52932c30cd418f72ed7e33d36ab09b6c99e5dace4ee7)
(k 8 13 0x2a74b2a6d30bf9f83ba96ae136bb58c43d5d47ad8b72ad292ba40bb4cf13952a0a21cc35f94555ece4e55dacb8ea6575570bb7bd14b1992595773f0cb30e8f39a1c5cb99191dd66a985dbde8655cabd75450ef4d94a57cfd39718cb2a75752451539a9c5c52eaeef69cbca389b5d9de5952951e2e2ecbfac69cd0c55d774b69855bbcf729645f36b1aed391b2968ee5e95252b2417f7d5cea6a18f7ad8b730e974771c9c2bd5215e9d9c834d4a931a661a759a4e4698fe4cd9c499b24eb3430ccf3649db98c32bec22ec9d4ddd52a2dcb9192e309f172b7a58cf272b745d53ad8cf0c69f2dc4f9ec934d91d1365ca7d3935d56b314a678b34996138d1919e9b55b2dee27cab0b36689b152b34ac5c4d9492f4af619474fbbe4f33)))))
(br 168
(br 104
(k 8 14 0x71256995d5614e44cb3a4adee8d8579569930ab2e756199985555359cd8c9fa724fd2d5cd6442cee4ad1bbf93f4ced228f1b48d5e555350bb42cb4b5275734f0e79aa66a193334c91d8d3e5b44d95f592e5760b95656b4d0d92bce74e96a2659b35958b5057d356b6d166cd0fea529b59a39350e74ea94ac99ab59cc9cc6b0a52eca19b43586aa28ec2a95559c965a6c240c22ae954a586aa2ea996c89ca64f24cd1f2e4919718da659a1037558483a4e8fce48d91b3c91240820722b8d2d59da879206eb4d5ac74465079994d39ccf109295c65997646d1c5790e7399f5328ea9c1e560b5528b55cbdc5dafc8ea8ecd8d95916e679cf5327d1d2ec146b721dc747938bf266cd19a42c1442d664745)
(br 64
(br 92
(k 6 10 0x334b55245487566867a656b1f1526696ae70e20c2a305b39ceab54ccb4a9a165b92b6790b6ba9634cd7518b730cd733d0e2568daacb71571f42c95b3d9a85)
(br 90
(k 7 13 0x6047d1811f50f4f29a536eb4527f590d9a689558c9f4af023ea8a536b251473d656321691a7c61d1c73cad0f27093ab2a361959a2a9426465d352a4fd1b5f9434acd324669a573f4cd4621465a654a48d2b18669a5727256f724e9aa571b439611b2daa8b4d3ec74499ce65823e6a23c898e8f44ae6a8ea5441a562ae3a45077208b2449d53232c4a63a4fa3c77a368facd0acd)
(k 8 13 0x855254d12d4a8c33adb46192e7d1862164f452465b88561875215971d16e4d885848ab34ccb17e871969b8e82fd3238c754511d32cd49aa8a551665ba15aea928a514c232caa3c91f39ccb548871e5592a43deb345428791868596a941f4939d57e1ae8ed1491a37052156e1f44ad965f9d4855582ae3a71514474e24cc142e84999f3538955521842fe167510a389fc4c8c338a254a39c8e94a28d7e5b87355a648e94a5596e33d66710d727d1d55966854ab3434d336b93e35e56515091c74735c558ee8f9ce96cad7e35c9f0cd8d9ce3363f2b598c18f6a0d1c9a90a3648596a3e5147f73cac2550a499338fb5c42a5a49a7d8642421e4f5710e5fab282873d650524d14a292b848e793a5aa314a25505a2ccd769d)))
(br 160
(br 92
(k 7 14 0xb50ab5d8ab21dee8599e852342acbdb28bda2955549655153a19e852759a7109f3a91a51058ecb2d2d5454293a612b2a788dd3d09c28a52c68488230a16ca14b2d10e5e95723a2a6b9d1091850a294a79333dec68496330a16ca5a85ecad23275092a4cd1442e99a61a2ec48da464ea12594424d7b29850a2754a10acdaa830a14a5a289d9a9ad334a7a8a411456a992ca5a8429525acae8b4d)
(k 8 14 0x15f4525691a949aa8aaa91b48d1f52b345295e66a74a793a15f4f35d4a14ab5a289d848cee45192aae91d285145cea725d1ae95aaa16a57ba4821071bbca3261232555454150a2e9442470b529561349d5b92b48d5e7166a64c6aaa5a55723695a4745578a3aaa8327c4ccac4a92b38ce59a23f3342c9ca9a83cacabc8dae6444ad23b2aaaa29c612a9272aa93ac094a0872ff0aaaad49da78b5ac95916aabd3d5e2744fecaaaaa5ae2bc91a56a52746b95ea90415295eb5a28850a391a57652474513254d56120746bdbcd31844115e63a14266569cad48fa168dd948d91b4ca735541491a568dd159a89))
(br 56
(br 78
(k 7 13 0x93194793349512aed4d4a2ab266c144b4594e491a3f713195612657a3ea33a6524e60aa519a2e2cd3292a255da19ecd2e66a2dc3cacca982944216d74ac51ce54a194a59a89ca947d1af4582a6429a468491b5996d5650955883b0ccf578bb748cd42532214579ce748d666d95754d5727514a5ca128d)
(br 92
(k 7 13 0x25aa2aaa8ea953528b091ae2dda62f48d858ab24e91a1d7621d9e14643a9485912bd14a9196b48d5910e61576caaa9d65a5551d2f55252c870eaa384a1421691a64893a8451d50a10b33c8a85a282aceb0b33e6acd)
(br 102
(k 7 10 0x2bc5bcd42dcafa28ab2be6a45126918c75589348d5e75091a4e662263e4acab2de16a511d8284994435d32134a2354166a23a513291f127331ae95c2d4aa91266791247d0b2bcb3216b76b90b16c7f364ce1fd0b33cd92c8ab12323691cd5b244abc6caccea95)
(k 8 15 0x1d4939050915e4aa0a7d1869aa0adeb1a0f2651d6eb1d14323546439278292b4518e0875db5e5a32c55aec5b98e8918e7b8f32d428cb31c6998e8926612a50a59392747dae295758e827e4e6ba95599692b35d2708395a94af08d9ef1d578f73a54a8908952889a287522545accb50a49cd720ab69f5590a3565864adae2f295234991f55f4510e4491a51532215453ec75b2bd25a10a72214bb2dcc7438b34d891af4d333c999b327578f721ca3267554b410cd483a3f3907f529f491db44292a9ad65ae2bca525441c145d8d75b98e87123579ae2ee4f77256aa84daee4f43a2842ca54584848daebb2362be66cf10a4ccb74995ed31324d8fa24cbb5295ecb11f99865296564ce468daf63aa9))))
(br 48
(br 92
(k 7 13 0x4d4a51238e87f7544d4b656b508a2a8992125d52a24154ba74a9a7d10e21c9b2493207785a469966899849d44d4739d50e2d4859d5354c94a9d252968679cef728e56075519d2c30eacf21c6196685af68e0b36797b4719e42d3228d7b6b2e933217290ce3f176aa8ea8ed0cde2ace742c859cef71ee87528ab156cd52c5292d4c97a42cbb55a8c5197655a1e4685)
(br 68
(k 7 12 0x57a5a8510b0908253ca3c9eda3ea8a52ccf31c6798e5110e7ba96bd1265e99e63a663ab50ca8288d5584aabd9e4750973aa42291a3ea129d1d2428ba16a5395e85414954cb3499a568e9451eeb527430d5e73d84924b4cd12933ae23363b9d6c4ba28c42d7a699295dbdc5dc150a19b1d0c63f8c3859372b35d321275351cc339e72a5)
(k 8 13 0x4ac246bcb4cd19e21e4e668aaaf4e7273494663ab52740d749d1ce79c86baaab2a0b4942947082a4c6a56cd742c8d0b24e539eee7b0a944e63a28a958494f14d20c9c95d145793648d0f1d5a94549ca33dc871275aa5a7925a854254a216a50c67791b094e91f32d330ea137338ec6c4993a29cff230c64d8c33fcac519866393524d56555474ad6b0b66a64b68fa35c95abe8a17545133356691d099a663b9d1ae8ece41f63b4d1323e91ae92093342c7b9ce85cac8499b1b17a5791b73c9c5968a2be6b230e79594549d394d6362ac66c6cef9993391c76c229c8d24e84aec26a9966a128326ad724633c4caad2399c76f226ccd14da2abcd709528a9a2e91a2d4954cc7632a9)))
(br 92
(k 5 8 0x468fa22d544ecd444a1239d3a750f62ae8fd34994489f0ee493a8fab5)
(k 8 14 0x2f47513e4e54d5a9f48d0fa9d09f6b909474fa21c27cfa43c756a27c4f99e95668255ae7d17e59b35094e9e4565ae8e8428f29f3ea122b2a2a8caca542564e870ab2dce793a6c5192a3e8ab438934dc756a23aa309e9b1865a97e956694d21c9b35c166564f9056b9f431cc342a0acd12aa2c253a89216699352d5053c93a20d2a23a932568eaac31cb593a7d362565517e6396b5916e5a97e63d144ab345195628cab9588526c932ae3669c744292b09438651d2146ab2349327dee5651d3c90e8505b4cd5676a55aea913a415351e47ba968292bbaaaa8510a4386521536a90fe4d8cb43ad63a4cc8292a9a96b630a3859361f55625587270b58598655d3c6589f6188555c759a10a5496b1d26695b5c4296a4eb0c24cbf31cb54fd55859562ae365951d41586cda28b0a9244b0a4aeea336aa8526e95d1466a561299)))))))
(br 160
(br 132
(k 8 11 0x9919a7109d388894ca9a952722a939548bb27cc9286bd9a7393889f408612045513a4a4cf5c9c451aa50b8516e52d432149996943948a31fc649c45290a4aaa45194a1dca34aadcd391826e7ea5ac77b2962a67eb1a8c389a9ceda657650e3969472fd4b8d82a57a579976d17a579977b1525cb4e5604ad8499b6aa471adc71b4e474525666ab225430cc266a248f9ceab88d9c54a4aaa6724a4bf1234ad9bd94e53219657cac69a8723b0a9b55)
(br 102
(k 8 16 0x1666157f8ba3f3325a9fc8c9592bb7b02ae91ba58a3ba431eca4f9ae2d56995a645198e50ed271968aaba4aead27125aaead2992d3619fdb44ae9648cc0ad32b9f8859de616c4326ae57996a92aa2875574b3b81286d8b02594cb2bd535d257699990b51ccf19ee492482ec467e644acc999e04a3877cbd0664d7636264a521667a544a92b428a5214954cb636509d29ccf4ccd65b6325e6056995aae0e268e6495aa43471a5a98eb5aaf81575699f8254e3952d6abd965b591474acc918f818d8b2aaa82aae5a98f8d5a67e4ad1b96d3c8d8698fc54d5665966699cca7958cb0b38da9e8e24d5732c388b94287329d332d8591b08a9a995595351f94f2b678ef51c91d545799641cac77ad697ac29f25a6595ed72e69695ec999d145493220ac334d121338d274a212a30d327518669a2499a3e9d388992249aa75a339)
(br 162
(k 8 14 0xc314b651722965691b9c5cd5c4d91a25632264b9389a2af1724c87ba5e5192a713a4994ecb45998e5b84aa04996195e13e5ba24991124cb0c449da308e2af5e9a2362b49c42f555249811248213677aecc28916e20acb5d986812644adee99b454a2244d2b27134442eb240ec42689999f2b2eda240e044aeca4eda40fc5929e16778ab30e32615ca149c96b6048917abb29e5a594cb2f453cb6665748da1620f1ba3aec4e5122249d3892f4ac96aecc2e32564be369cbb424eca48cbb38d965ea5b3352867d94a386726dc62f66667a248da46ed0979aced55636778cf4ce2e4be466111ba399e48dc652d054be6671578bd52cbf4bc29e562f6173f28e8599e53cb451ccd72a90c276843af4429332d55d394488974896a24d1206b221649a5a8914481618a3a569c89b464c28912b8ca6a993455e184893b4e956572b5)
(k 8 14 0x11b26b3f23648e7e46d3b5d0bb7493260569d697a12ae914a99caaca11233cbb5c903815a64a1c4999acb415e6065aaaa4a892656a2653b3915d9f82d4a9928bb42c2cc09532313a54885d950a5acae5a2d45c821d730b57d0a17e519a6afc953a0ea28ae4892056b2d08fa256a4ece5875906d8d92b9f93f5c895cfd6a31b7b1b5572ae9d0ef44932209a2b511f449324eb0e722ac2ce8e5dc6c5599eb1b4cb48995acac5a88513240ad50e2d52a38d295fb0c34ce34aed24ac44904d15aaaeaf96d3c59461061b2a4a715c9332669f9c4999461864f96eb922499388a32d22e95a67394e9572573f4cc3dd63999559fd7499892e349d95ce42de83a6539528abd950a4a9795949d9a891de56529c9d92cb552d7))))
(br 104
(br 162
(k 8 17 0x27d391655e845d4a4c93e9d634a986720e2e4fd95672b2f2c6acacb083598834dc6c4e63627e46132b332d6f13a2157b651475b95b64264b58e89d25697946b525e4bd0695a154a4ad39939532568dcbc43a0a97c8d5ee3236136b34bca321e56cf12d49aa62f52d5991b4bd170b7a5c9dc615ee311746c7e4694eb39591b4ad9625ee324ea791d1c3648511a4ec251d4391b45d362748557844abc855caec1b3274d8bd5c90716e9abdc9aa468b9ef2f246a317a4cc155e20c9f4acb51469d529552e2b0c745bcac7ba0e9f4e59b33)
(br 167
(k 7 12 0x870879393557a64a3a5e5563a2cabd10e5fa5ea594a9b0923e48d724cd5e6c8bf1e5594a54d84a7429aaf476364be6610eb92be7e604a6dd44fa8f5d256a3da64eb509add6f2b48d9ac89ade56913595d67622949b2f28cab2b4abd09d09534d7032d1555288726c5aa964e46d1f8e84d96f1b1369acad3334d5f392529991f558930ab95c7d664e52d8d95527d194d616cd)
(br 172
(k 7 14 0x52c08942af4a512ba1a764aa6c24958d938cd347519a18aec9519a3a6e2d4d99a8baad2aead4b487d6c90baea129da6c9c8e8b59a85cad5092769b3f0e24d6ea09dbf8d3adc9c4eae469cdc38e4f47928b91724d274848f28942cb4156a1aa6adc9dc62755b6989a96a52c9c2d4a58fb365739)
(k 8 15 0xb8d1d6528f61161287854294317a4ed2eca2cb2b286a5a7d4752ca4a9885085a1a9653552caaa9251c54a1fd69102b910695a949d42cb4574c6984449549d52ce4aaacabaaba2e50a4ed345282d6d2c6d849fa675d191a1a6765b1909132b0cfeda13348ec69f0a9d8ed2b6cac296c74796884932c4ac329aa9554ad4712d4cac20ea99bad8e6a286a5a576d2aa5554a2256a47e6b639cb3499a96a197650d7f296bb4fa8e2eaae8a3af499b2a14388b2da4a3d750a4ca965a2bab2da499a8f619284fa56a3b34b4947b0a4ab59a857532d90fa84a745a575959334ad3e5b4b95d55da3ad69a335250cd4e9333510e4d99ab5135668e747caf4e8895aa967327252b0a9a0aaa5aa955075aaa6a996c8c0d34a6ac3755a89fa67554d59a49535136438da9d4f23643aed5353e8bb44ad4668895aa96731d))))
(br 64
(br 176
(br 102
(k 7 13 0x13346d275a495e04a399227ed9197339185fd92a39aed955ce7938bf1ceb72cc999cc998f7c18e75559f4395d1464a8e4ce4656cf751ccf4ce4f4924699935295ae2d459a7cd7b18cba3933426aa1dccb214e795ca497a5632c55a4e664cc8924e531d)
(k 8 17 0xd7147271865354593a548d0a32ed1b091ae2364a04192a6ad9574209d3450e793a3a9b1f5093294528aab9cf27474a2c24aa364ed23a9b1ae8e96e8716e65c250aa910aa48752569a4d6da3e8971f49518685a284d8fa6521552990415765b98685a283de8a1347542d64a28aa952ca286cb949e612a508da662a61695b25b24adce2ecbf2dd0e16e5fb64499525993f5b97e24c775dd14698b72ee6691d75ae127a4a4b5d0e75fd154a2144aa4c4ab9c28b275f90e51493d35354a93351b655d6194d2565252591d647388a428ea529e42cb27a6923a2a56129d2468ba56256872563653d4529f6752ca39989aa5425576a3d24e70e75d93ea3a5687939330cb7ba1c8da4e99a8a7d8e91d49d5d112acd154ab5))
(br 166
(k 7 11 0x5f96e8710a51579d4aaad710b0910a32d26ac8875b93f1d34a84909baaba254a9a2b248494542ae42dd0e24f0b4ac5dccdae4ac7b10a49d155d6192746cc384a744fa5627c8bd8d554ad3323ea4c9d8647d492157230c95a1e3ab5)
(br 66
(k 7 12 0x11d14e8e96e8742499a7e9b8eda2b5ccd2564ad6628ad74257661a7429c9b5d94535ccb23e94b35664ac4d4a56e28d86a50d7a299a95079528a52527bc7433d4e4ac9d0e4a4754ad9ab5212a29ae5150946656464968cfa2aeca2a332b26909109b2cae522b35514baccad2525729464eab9)
(k 8 13 0x1552ab2d16b355145913a05b61cb4cb5ac64968f71dd2da2a244a85daaac34756a5292d46d9b4912a112a93668a109335727525466cd42e65b5515266d17125d1594a5496692952555ae849aa493a6695a768a2a6acd145cd5449d3a9596ba44251a424d754826cb509234755c84a954439ae61d153a2548327d2b5551d12b93a3a872e56a2672d13a4ad15d25152d1361550543a12a9112cd1452a8eab92edd4968a523e96aac475066badc4d9236baec8ea12a2b2ccf549091123acb57235c73cac4ac51ccdaeb733c67a8a848936baecaca563db0d3a10f1d10f2712b5f8651ed2b518654ad0ec3112949593aae56b25))))
(br 56
(br 176
(br 102
(k 6 10 0x19e5a6671d21646e5e36646324a5958af594d932e67451b21a895b652a2ca6c914951d5325154a51d2b4ecd4264ea4494f5b4a1a672726b2b6c91b26a52cad3b39)
(k 8 15 0x1f4bd17b2511a4ccd42ac93aed2a4686ba54519f4939ae8d5e97524f052553224ec3166d715e890a3248c2a542d144a91a127a2a548d0a3a29f57a25693d1532049af4aaaea944747d5e8556754b8d3cce49c851b6565a28bb469323dc890cb949e49952c244484aac9460ef97ab33f438894a94b29e52869cbca32568b3314599a4695cfc52a4a8ba57396b93f2573926691a374f11b978e333d0e35d2b4557892a6b6914a25469a1c7e51eeea1d1492d744a94b399391b12a51ccc4cef2c6a53691a665ce63a286aaa731d051b2d4a32d0b291655d99f452aeb2c9612a90bb14599a7e9caddae125abd7539528c72dcbb8484fa73052546c92673a8d860754d6568db3cbb12b51b0d5e9d))
(k 8 14 0x4cc7410ab910aa5948a1ae442a964b091722ec63a2444af4848bb42eca42cc219f0944ae50a2345da5415f7599af418c8a4aeea4aa65b34514a1ae1a79dc68aa24b092bebaa50556ba3abd3c88d2f4a2a64a2a55b3391aea28848dac335d2a0f29f085a2abc44b0d7a22430a12850896b9e54a0dac314b090956cd15321546d05ea8c87b190b2ee8aaca15732d1335663a1122cd2ad92862e6970b2c7339684c94a44cac3666e3665e95c6c448896c8ab28cb985cb4b291260d2b30ad26ccce8a0ea9929452946899cb3442652159ba9d458d9a84d94426ca3aa541850944932334f2a596866c144cd6ea19a635f4a82a9672272d72734f25b594264a1a4652544cbb42ee168da6e918bb9987bb06b39d39739cbb95d943de5e519d24cd9aa5237052563646c93e5e3594682a368a9d))
(br 102
(k 7 12 0x13f27495d94d2ad4a3a9451ca593975978c999d244ae4e60543525478d85aa64a9186952e69d2e7691b2a1a924ae9f81998a524664d8d4735e7f351479f8a3c6e6a48d4342e4e32e5e4d547324a59594735c57c752b1525254ac999d1499836667815a66a949334ae8b55)
(br 156
(k 8 12 0x8d11a8498d3caf4938d23ea12554f2950aa8eaaa6b5294764a4741aabe6a24c5d996ab33d2aa92da2368a1e57a255529931a6b495449324ad1742483a4f8d26651954cea3a9ad155249d4756d33127c68ab293ca948d8afa78a5a28a50958da2446cefbaa6a991e63a4a4949bd6b1874714e94a964eb51926b93326a82d147492a829245d9866d132b51dea357884b3cee494529ae61da494d2d05498c34adce9d)
(k 8 12 0x2ef332573f236254a599c7455e4b4f14aab97a73c9c58e6648d2b9f9334fc9fb5e9e26b3f4cd8663454ea45512a54e042a66b6d12a549f64ed9266555474ac9fb0e9e1323cc6c4c8f3331358da67758e8bb4ad8d2d64ae6a4752b5294d1cf356168f6911da3dd64eb517a3e91a534518d2214a8834ac5e91ad74c8d730ce915e890af5ea64518bb82932a5428738d52515f051274be0a4aa244ad5ee91ae994e828e3a8923a9911d4c8bb4490457a4e19d3251d2344a5451d2b57ba56a2f4e71ce9b0ed3e90f1d13a0d4aa0aa1aa1d2f928bf32d2aaf117559325e8bd93a7ed714642d0e2249f924351292aa554d140a33ca143268a8d0855594e895e87507f2350abd4c8a29545797a46d2725548519e53a52412c67448944294792a3aa49e54a49d2f052a64a995d15555352b09)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem part0RL : ClosedState 0 238 (0x10001000c000000000000000000000000000, 0x1c1e7210400000000000000000000000000) :=
  (br 162
(br 152
(br 107
(k 7 12 0x13328f2b126216ae24d5eaf933a3bdca58b1a8a669e85896663972992f54da393d4cd87031324b5625492b4cc5ed2cb3f04ee29eafaa4b1ca97529ea3dac596ceb1d0e7a14f51d33032caa6cb4489323f94e58af5730b2563f9034b495abd3a4a5334985eaa4b95d8614842f4e22ea9a4caa44ca456317)
(br 93
(k 7 12 0x55cbd4b4e722e2aec94289f22eb133d963bccb16abf2cd26236a9166b17393d27a4292a715357a9116e64899c5d9642d174995f0858bd948ba174d96858c6c58cadce9b064a15224a8911223919e693253a26a9d0e695588a92c4950e2a6a457aaf13a2d49d122b147896a2f2b0839591f434a8912c49d2d536c31ce2c6f728cbf2c53db28e7be8af9a839e3685dd5212c69ab9)
(br 149
(k 8 14 0x29ab925299253470a34c9572325aab9562456665c5cb294d96891242b95e8244b5b2a5ab97b8b2aa38116e4c97a8bdad293fc2c5a85a9929727ca3a8d0a21caf5494b2d4a94c87350d22e318d30891b2947a898d1536529b51128a994874887b3d9529a1b3c2a53251d2314d679564c9871a29a67dd467a8e85d9eca39ccf42cb3d1d23a88f70cd42d9e52a70bf33cd14a85fc5eea2dd615d6ce74851d9f0312aafbe8b2b12ba9332d40c81d5ca3a2eafa685d59ea68cd4cc0c94abe6a9d09966895265615a8af4e8b53349695e9d16a9fcc87126457a74a3ad6a22ea57d346797b4748e4216665b34738ce4f9929b12aaf548bd28e91a2e63206164a7579965edad3f06a748a3e2d752be9a4cb9d22b1)
(br 163
(k 7 11 0x312a6ac35b3dd272b66596b8b82d54f5b32e7f030a722ef61d35714f7f586b629ce365c8c589ee3dce3938cb2f6474b136a59961970345ed632cb1594a5af6c3331966185ea449b30d4619a4d9876b9e82a4915edac5ed35730b)
(k 8 15 0xa6a2f03197331a22ad9a948a79e8cb99c8c54896afccb29d3240d0b4cd174d8e92a55e0614f6167193aa8a6452d6a81618a738c81a5a2a57b0b16e55bdd723dd330cb57933669867728c91cf454a6a2a96ab94f8e34f48bcfc3b9725456271c6c65abe2fcd1918af8b8b948d1b32dcef7126579967397b3348d8c254a32bca72f5220ab2e5ee12a44a9b28c6ac6b2abf0b31ebd9655af1ab1c8c8dd36a2133545d22e91746e9a9110e6695e2179d1a8baa6aa5622043b95f891a99aac2352068dd3491ba44d97228ca226d0268a153a5f5653a491a2f75123899eb243dca75c8b9408b516acf1235c96a28d92e319a5a8715ea4c73a9d2245d1b13d324b78ba365d646e322e9329d522828bb3c8ba4ca74a95724caf1178189b4992357d9457cd53ae5)))))
(br 104
(br 102
(k 7 11 0x11b4cd2326691123b1a7c13333498991c5631d26a4a90a40d1b5469ac491b1de83db57311f4fce89db4ccb46f16276d346ece2dcb159d1c5b8af4c93e4ed432cd4e26a994e89a8ca7126a9928ea8d35632b)
(k 8 14 0x328bb51e4ab117538a548ea569920a60559b38fa2347d254c21555908d2a8cb75175348715357a33cc295bc8992f4e09f5350f75c8d39399438aeaa6a56ca5659d0654151a4a8e3751461f471af48d82a64594bd4ad36a2132928c49c4aabd286598b31a8352aa0a8d17950f12baa567a910b1959469689f2ecc93b895df4324cb650e28d8188db9c4897695ced3626c4ad66e70bb4f9927793864a9b250e22452b4c8ab350e29aa9a9557a745392b5b8b3488bb16f274d859977171061672b4b94e4dadc136f75bd2c91877a472b5ba8c324bbd0aa33d07d9599248976875c85b9a448a565d859a894b949470b391aee7abd2a24f84d5453d488e329c9d95a645d94d4eb255e8512a17648a57651231dbaa4a2e49d2b291189c6aa24ad1d58858da491546b27d093a3b675e4d64791d237771ccfa49e8695a6857add0ab5))
(br 160
(br 89
(k 7 13 0x2445352240ad45ad946b95e0997199ec319eaf5a94b3dca35c85bbdca766984669a65391b51c5791a53cad9e12691186af7186bbdd2748c9d9cf612c66b8e795dd457c6e6615ecf27d769d0c5c0cef99a765bd4f918ef938bb29f2bba85ec8d3b49eae1772ba6874d1cbb8dd44408b54c94b28ccd5c98d3955329)
(br 107
(k 7 13 0x2a44cae4575525e8ab5cc845c9522a4fe2f5264eb9432d925f95e27c246ab42d95572bd720b944a14915ebdc4ad3b859234ad0ba3a9c6196e5496520caf4ecc35c87128ea92457abb17224caf4e88ba64b966893d2d53290ab2dd524e857a74932ec4eba6962bc2bd56b91ca48af5ee32477aa47ba754640c45e06af32c4bced9b33)
(br 179
(k 8 14 0x2ecbaabe99b2434c9daed232722e0978baae564ec4ad7a64ccd762f4ef3ddc62a2bd28ecf0e655b2606af216a5a662ee763256351e0618e85264429525aa24578bb6988526693a44b57bd9438922baab29d30254ca42ecd37b9de85a07513590b40d1eb9276276ab9593b698a3cdc5653ab9a8f2b81b34326ca819654a6764ad2933ce3438a3af53b25299a431726667c0ca3c1f1658d4777929192e3ab8a3a77072972727671c5c8bcad76c3)
(br 116
(k 7 10 0x34ca32564e96a64a4e9b0855e85fc2c932ed215ab0c9999e26899214b5bc8852d5122d467df595536a22d6525f54d1c53acd0bd5d9928191b49e969d8e751d29274cf2ee561cabd2d49d16e5eaa666af)
(br 71
(k 7 14 0x12322f331022a4b926685e34c2b28e724caf4e97517266a66a29485799b7558525bc8af49ccf13b331730b4a716e50cd4c8cdb0a4a16ac32bcb913e48b373a1973315e61b8c8bb3d0bc5d1ca5a36679751ceb2d866630dc68591b4ece342f3a2ac9b30caf336f249ccf4cd0bc5b249d8bd489362d4bd325862153b5c8bd3255ebb)
(k 8 14 0x2fc95b0c9db3492a6cb089b17ac32bd261cf2b56d3b332ae4855952d7a55cc79d93b4d8a5af64e4cc5ac85864ac82d1d5ee30e55fa0a4ad9aa5ca426d5252d32bf881564b79591ba38cd2bd92cf1224ed364ece75c92b41d861bc392dcc957aec4cd9238c5ea449b9393738cbf2ee39a52b52f44890a4eb258632cbf33c5fa7448af44843f29d22b51ee518bb5f91ba5b255e11b6127cb0d1c99a7694d8c99b259a0ba9aa9ab52f4c91862f5232714d5f8a6a456a123255357a2149d64abcb379))))))
(br 168
(br 186
(br 149
(k 7 12 0x2ae9933cc0977651767796e61983679672cdcf1d32a4748d558b7aac589c699be8d753d6fc196f55ecb230bb939de5ad6566d87abcec30ce92cdce0c373997433a4d79f8e92cda74ecd896acfab8b335edf5917fb29ce39d4331ae935e7e17fb919e33e7ecb97673ec4e91ceb335eae42ccf39ecf4d)
(k 8 15 0x4cc186e366c71e364661559186409a69d2a4b92d4afe6d7f99b949188dc9c5c98657c8d33cd86195f232b333159c594dbc9673bc6893ced4346d33bfaec3a6464fd1b48c91a3671c9d33cd92746d33bf8489656195e66c8c55f16bccec67a0a23f16bcace595d333c6b249d93b216422f76b65c7bcfcbb17d5953a6695946e359b918aca357d13b655fc7be6e66d730215fb59965dc8c77a073b286b58739769eacebebba9f33c79731c66594e9ea9e8f206998ab2c4a92d6477920f431522c53366b5e7e3bd3d4ecaf973abc8ef62d65dccecf1d))
(br 166
(br 100
(k 6 8 0x49c5b99ea39ce4fcbb77caca1a764dd43738b690657cad379fc0ca3a4e2b927af89fae45ec9d0659c854155f1b)
(k 8 16 0x40c5e41cacc5ca0e36334c381a1747253631671f5432cd7262c99102836198b20c99668b157caca39726188557aec42a42132cd2756240b5c428bb28e4dc9c4f9065da56af35d5228f272c695929a3b0c95abd6a2565f4a299252a92561f5aeb166884668429453a5a8f7216cd274a38cd959853211a35c8a82b34bd8d73993e9d12b2ed8666ad5620cb5a93ac340964b18e34ed0342c2e5615e63685a068320685a7e8e152852d42c93e334c3419473073f65d293ee2c418fa9399a28e9920d862d74757d9c5aba4cba5273ace5638c9da6caf16240b0c59ae5763bc9fc0ca3c2c8394e859773b6be3441e869d8cf39c62cfa6bbbe56334a981c748d92146e7651cd79b87199f3f19ee71cea388d50d9ef72ae62d675b67e5dc2c679862ce8f1b958e33dca38bd5dc6c59a768d8bba1b9e4e91))
(br 176
(k 8 13 0x16b4ec9ba7693d1c389324ed928d0b591abe084c9214e52d68ebd26e55ce7938a92149396ab15e871204a397651dceb5e3410a7166acec946e845d9de90a66334e94846499b051aeb1ddc2a5ae66e0e4642c16b81c6c8ebe3345af762ecd734c6b213a4939df8319266c1677950715e8bd2242518471205924acd72ec829d258e34414a240962c94e842d927d25438af5ca2169de0c6b95ee92176754874d1d3b28eb15ad944c9276483e895721c47bae44ad337bb250a2fd67548a3a4ef712733276cf32e47ac59a20499ac56b1d)
(br 116
(k 7 14 0x18658d9a3164c9076b50d076bc8c58e4685d7c32e6e938bd33e574708199673dae4642d23af89348c82b0f6b2bec99de543e8a94292a3346497a85274e219a512d6ab8bf2ee86c9488a9274ca97ab558d649585db2499ac458ad5864eca19332b28683ccdae26f1b4aca3ab3334ed5f6510a15e855e8714e8995a84fad56329)
(br 76
(br 206
(k 6 9 0x12339d0b2fc62ca3dad578195785e0c62da5b5aae739478194783d9c2bc3d5e8d72c41f57ae54887d0e2589159a17a66a4481428b315e5950d6af7)
(k 8 15 0x6357d0bd7ba7ab927a8517e439366baa40a9c59ac46b5c7dc6b0a35d43beb343e8937287a9d0b3a388f50cb37294359cb39597d13b0531a8d6b98431cbd1947d5c8e333d0b548c6bdccf42d9a395054e9c4414bf5493a5aa044174a17a72a0b4748f1a28f5741d1bb685e96af72cf050b57b8bd2760ba50f7a3a478db28f755d4346c5f99b4724e8dc16fa3dc0974adae042ced78d0b395df63a9132a96a6642ebe31a5b742cadac939d893b94274e258a7cd71577b9ce8dcae522db9b20f8d2f259d8c8598f5cdee838f7aba86d72aea1cae4641d95316b9b4666ccbc78b730ccf48ce795df43476b7ba46838fa62d1e49d4f55d661ef6b55daf8d0c6dad9739f1e60cf79fde63bb1))
(br 206
(k 8 13 0xfa46ac4b93244ed5f33d626c57264a445189b4756290aa45888d224c20f52b474c954914244815c85f5b9d8af2915e87d23467a169119e816490742d52e511d5893b1271d163651de85d6522184b140ad41aebd175522a4b10ee49a359a3349d162449531d08f66b2446a44ca2fc64972f719ecd4847bdfc5e99e9dd0c818cd858af7bd5dca7113f49d575fdde7396b819292067149ca3a1ece1c7031870b21683a1eb234cb739c50c9ec3844d64e2bd12240ad44f848895595592346d5ec97b8711ee85a44c9668aca1cab16bca91a57cecac88235d0651d3b57af64285)
(k 8 14 0x35cb90bd5c95e6b8af35c421744d1aebdc68af35d9239d0740e3aa908d1f59211e8717a7d35d52174a92167b9f572e505d2357220b5750d1b0ca468c5d56487bd6442cb2a1cf49eb94a19aed1b1eb3c14aca7a44a557a91105588ab48dee8599e3dcb133f2e2c4cf478b173b3494ab22c60a46a746687d5e96a174228bb1d4845e91a1e8bb8e9c57235c2dc8a5e9c46bc85524ed595dc8d31abe93f48d3b49ef36b1ee4ed7671d5cacd0d9241c83a46e329c93ab2af9d561d0541d5750e46f711f0b17a4a8f7ac8c982aec4994e5db9d2285)))))))
(br 144
(br 158
(k 7 10 0x15fbaee491967a3844922e95d6bf7d072a24915e85ea44951767b95e852868d6494335cb358e2451cd75494735cbb58923123578912a4b16b95d61d1d3b5ede463576728b12364a3248d5f454de50a1cabd1aeb1327121aec92e46baa6eba1)
(br 88
(k 8 14 0xcf15e5cb8c7182a5c78b3e8cd1ce57a451e57cafb389fd6d7fa1b24c396e388af27ec22bcc39285918646d5e7d15e8fce9251c665a7c92ac2c9c5835684b71c54d4945793e64d86ce62d5f59d1ca1a9e5d4d34b72e479237b93b25b9723d3fa3b5c91a162f46babe8e25a57d64a68afac9372e28e3ee2cb090b38d47c5aea57d9c91acd43b595915c9697b8b1af752be7e1674773cac25ac326caf4a91a0d6af2e4d7368af35d525644697b4d17a32c952251c9b49d6abb)
(br 68
(k 8 16 0x5c91a51a6c1f48f5cd1c5a9722d536e50a99d8a996b5cc58b94189dae4a92f74253f6b2b0d7958d72f49f236b7a3a9c2ac9f28e1062118d3f35d9c649ca95d0c4f9227d5c8bd938ab041b94774faf42453eb92d58610a6b1227d23c5baa4b917ab557b8c48d1b23d5e1235594ed72468189171abd7a0d63e91e6baac9f15e42add725abdc96a069d857b254707e46cac6044231a7f6713ea3de4d63245ab947badf2ba1947748e516a5cd1cc947b3c21536122956195e29caf1ae6d0e357a1457a457a26c46abcd75489b2b67295b95a8ec35a92d10b33f2aa6cecaf23572bb)
(k 7 11 0xaf334952d4928f72e9951742ee142edd473a0657df50a38cf73eae4388c94acd7baaa42bd22244855c99a0aa42d642f6b22be9b610e242aeba15487d1274d95e8d19ecd2c2d0aa4d0885228a7c2f2abea9ab930e34488bb35c5d99e4d5484093b217594d522e527607e53a44a9678cf9ad1c9aaed6a1c457aa42bd0a10aaf0e90b3e8af4a8cf3dcbb26a457b79))))
(br 176
(br 88
(k 8 13 0x7ad74ac30d26819ce27ed74ac63990e94959224b1b49d766b85d9936523535998c93688f35cbb4ad466115e7387b6913364846e8ebd39c73a6e4e137338e83be771727f0341c93a7f472070b6b8e3237471cf331231acd46b91f252568e9769557aa446aba1848d1b46250c8f26861a4859c8ccf42c32cc2b4d1e0a266a3b5c54b24658cbb59ce9fcac8a084368ee5998495a3b690ee1e8e2a932b3457a4e66ac62ee53cecbd32c66a7e8e5ad3f95830b0d275d87d50c9394331e5c30cbf61cb73eacea1dac7b95e8f2ee3ab5)
(br 56
(k 7 12 0xbd2e4368ca3e85dafc3e97a872686d1f4953084508735c8aacaf46525512a9055234c20bb8eb1a6122442ca1aecc3655c8895e90b1348954a144aa6a829052371a26b7525430ad30572a741565b92a997b831675796359e2766598d6b5e58d858b923a95a649a4748d4484c9cb352353acd)
(br 64
(k 7 10 0xc2892eaacae42ecf7baab23dc8d64a143691a1b47d748871f4b9268652347d44aa44cd92958cf39d7639c286bb73a6e4e24c2ddd2acdad3f2edae4d559035aec73cace5a1a55869d2665d8cf2eeeaac8f733cc393a3a19f7556572b5)
(k 8 13 0x26c43a9caf2968d0fab91b964828e6ac91a9322bd4d22499828d749caf7492a9d1d24c8d70992ddae252465bdd5721acd7414e91461aea35c894828d7ba9d3771465d87ba256e2ca8edd5734315e8d64a1473a462cd6e4ad9e32cb33dccfa384d7029fcecc694d4ecae1668435e76394d7afe545e5324a8229cac94ecd44c92b1d13264a3666cd2863ea4a42895228cf5c8b77494726ae52872b1ef1d4cad428f065f9d2b392b1476692aa590ee53259e123579735b19273d1d762acb332c2bc9b4cba4499d266d2c67996951359fa8e6614693a6cb92bdc64eccb2ca6599a9b2e481b5e16a9))))
(br 88
(br 208
(k 8 13 0x9b9395e6ba3b6923a6b9843087d2e40b4b95da56415ae613897d2fa35caf469846ba57699289f09a5a6d647b5c268c673cad329d1322e89913d6b865a3e241c4ca9ade4c21c732266d733b4725a46c7426575b59cf2bb4b34b4b32336c626525a3881362ccad375081b4c963a49576b511d667720f58d4749a35d7a4d56926b593064d4b5ac9773a2cc2ab5c6bddc4cdae2510e6b99b4309b9399a23d5e277336b8d49399a5786523dae5dba99d13657a4e9f4ac32b5d32a9)
(br 90
(k 6 10 0x4fcf738c66a4eb1a7c85893d6535cb8a750ed648c57d667e94cac9fa5a26e761bcc3d65232de4ebb081a44ac9f4997187d7ba531d)
(br 102
(k 7 10 0x312995347118b2669a38cac38b24dca469da3a0869a5a446e6691252a92e92b11f1d3899435c992f2ccdd4622f247a64712682ae6667dd6924cd2b3248b351494891aa682756399a7d1d4c8c9474e305)
(br 78
(k 6 10 0xc9176959cc5d99295b0c6193e48c9b2548f5d9336489b25656af0acc0efa3251a39cafa6ae440c932be462d647c0d2d858af4fd2d9496b2473f4b67a0e28d4d666d7)
(k 8 17 0x38d0b09b971ef3f2ece72faaca3a5f55947437bb32e235769f9cf870fe5f4cb9771d3685db8c45966b9468e72ba8f3e8d42cce346cb94691d1c65ca34be91a8e9f64a2cc891f4571ceb92771b23a8f2e846dee8593c93a7e8de1cbcb336da6847975d2550faa68ba09946aad1b23c6b350999f5d22f48d1c67d4c90b2369b05091c7473ae5277b8c924c5d48cf723b6f23b79718c94ac4fcd39daeeb645c3beea748c474954269ce4799cf746caf8e79da2fbb1d24cc16664ec575aeb19772320665c767a65135a4b7249d756e4bd2e8bda69b974a5418865254c25649f2ecd712b1db4cb49a8bb266c9578a6aecc99385bccd3d6b93d4ce3a2f4e727a4d666af16399c749ea16d7cc92b256af49cd705e994959ec76d235d2707d4f9ae95abd1d9489e89eab04f9f95ec3a3c93b8eb2a9)))))
(br 72
(br 68
(k 6 12 0x2142d64a429a42a8a32ecca0ca2d1552a2bc95b1b7d1ee5197657c756542b2409e7d1b42fcda3e894b59282bc9f278d2f72550abd1526489f30d7215959d4b719eeaf2a457c94852557a5d)
(k 8 14 0xc92aee535c8d0c9396b6a7e54a5a9f354748597621d9e4d59a19e5d2656a1ef591eedc974995e9345393b4ad9e4ae1635c5d99ee92b6a7c14be992a3d9e7e24ccf2ed05578b32e442a0ac98d8e342cbb3dc5d9ee351320e9acad4852e9024f132749a46696a5ea0c4c99b0526e34175d2256ea1f419d1b3dc51ba6ea6517657a1592175751ee855c84ee16e53dcaf5a8850ca2650ab9186498e93492b4cad44caf49a39457a4f1b20a50f123dd0abd032b8d0b3dd323dd0a266eab91ee50f121947d255d221579bab244b650f61f90557905738e72bd924091a20499b244cd2639d0264d94739024cd93350654d762bca36ea4ac99c146bd95d219eaf24c5798669186812ea35cc733eb28d92874aeb65234a392bb291a6517e7b99abacd4b516661c15329d))
(k 7 11 0x1cebb2531d0e75dc9c7d23a4a4cf93a1c5d6668589994b5c5f96e6385d9cb274d894accbb0eeb76b899dd44cd0a9561a74468e94cc4dc9c99b0c99a7ed74e92d2745d44b244a64a14e7b9745d9ef752167ba65ca62575494999685dd945d1345dca50ab90fa146879390b33cbb274894a5864a572b5)))))))))
(br 90
(br 142
(br 72
(k 8 17 0x169545624ab8ced51c1f656ef0cf7193153549564c72e53761861dd55626b3b33d475dc7c564ea449595a4cd589db170bab8ea29a8e3acc8c53a6e4fd575c8cb172d3a59694ac58e5f511474993f4b718bf2f455b3646f71da918d348d7253559394acb0251d5958da448e7e95b1656547dad45c663a6f270ba929326359a5e44949971ac6d303049a47759884299b50eea50d32e323e57ae448e3ec7a887557ccf214b4c9450dc663ade5cdd449986adac877b1e6b33)
(br 88
(k 8 14 0x5654d26a98ab299a4ec328698a6c99a4e26e96b7a3c4c5325669aab0c399a4f6108f9a88fba8811e4a9171308f254884309659b830b8d1e949769a2ad294ccb4a4ab2b0961ba94d2665acd0932bcc326e9a14b499f64a4d5322ec24f3b52e9a4cd4b92932e3478acd3499495562974d362994966e32ab2a65259488f55d034cc92c9ec3690479e481137751ee47e7e26e4f4d36a619369971815e7e93d3449a46995594b4ad431658fa665248c47af2b3a87274cec351)
(k 8 14 0x59ace47d2c51eaea5c0c2666b332d2bac9ca690a33cab5c85d548428bae323c99b1cf24cce3266ef126a38ab5bc7ca1c1c71a4e999ef234cd443e946498c74d84d9d5294793731c820d481d345ba145394647974c20ba6154867986615c826def510ab23ceaa8dd43a9db2d0c7a88ea411ee998bcdd59a18f1f4fc65bdea24dcb996985333102acc2951e69a5699a1e45593e75ba89511f41e9a7d1757198e79a8b444f87bb4cbf4c8bf52d5924eab31c99cdc5fca481d84ba8ed96cc49185fae4c72ac5fca63e83d45862ec5c903639234b50349d571f29c47996f7196a1a7695ca50e2ac559a6b711249b0c2dcc324e9ab0d44fa81)))
(br 147
(br 146
(k 6 12 0x5953315659986d0a0461941344815599e5898e9b9212c6c35919e26d865c98e5e4b3b08b18dd1c2749b8ba36b7)
(br 166
(k 8 13 0x2ce36ad05bd6dc6a184ab0e3646cb9524a8e3d599d8b2bb56b2dc7696e71d6c55d6569d2c68a82a8ac33bc6830dc663ac33b1c694d0efebb1a659a8619e39a876b3b5722ccb719eafaac988eda8a8258b0e3622f590a728d564cae459cb350d2a4cb0caf71a6e277515a6c32b1767ba3e344d330d022c4596bb3150461a77517683dd56a1e2c61c6d61b595b3dd1f0c34197656c6d6e2c5313455131d61acd8c689625e8e38fa761671b16ee3578cd57431dde31e3f5115f21c283490b3b236af242bd146599762445babdc71fd29695745cd46cb47)
(k 8 14 0x11f525595a495c84959493b9475797b510ba429473953216e4fa14ad688992b2a8b0c9498e8da1d025666227c94a6ee92629958cb4a4ab2b48b969cb3c6d37a8854d05312768fa0421d3256a92ac8bd98a4451d3b8fd45ca173312c4c4a14256a8ae50298962995d468a62ad96d9430e4646c59a462fe378d568e31d32910e619231b2d6afa2e50e477f2ca17248a3d8b2ce9234eae8fe35764bd1725e2c5da30d038f23699a876b25ea09438badc5d5c7590af2f662596f23e8bb59c8ec626c41504265c68fa44817292931c30d0a4cb8c50e831b15e5ed868f5d)))
(br 102
(k 8 14 0x252d10ea484d1ca8a3cef0b510eaa8ab21d6eb312564a53e27d2b4cac4ac8894a45452239122992c72a2c48a282689636312628e469f09348d32912c2d2b0b473ad747b95ab193e48496d8d314ec5c8c38da6e27da5949745693e3dd1fb19bed62acad2069098e9b8cf2b5638da4463a529f498a8a531b2b49f11b9484cd452955a6f2b5b8a8b448191f5467e546429126eb0ac6b218f7f11e9498f6928cb92ba90d6c6196ebf2fe31d29679738f0c79fa428193b33cb98de948d9599b8cf6397385a3d342e53e2e475b19611d68e0729134463a6e9f23663d1c26662a091b688c746d2363bc9694c4d1948912365851f474ad6335)
(br 92
(k 8 14 0x1030faa18915463ebf11f4391f5fd2c5463ea311b4889726d7e59cb347e9626c9790881a05414854652d2128c43a5e51b4c97b455612e4790f4b14744aa3214bd9e50456a5672a044397e97a453224643d2ca34bd214fcec4d67e8da06287234d6961022ee8ecf7b848c7c47a3ea1a657e4b53397895ad69a935a3b3c51d12a8b0ca8a7e434f1a211e43d2c2452e4dafc4ad47a8c8447d0340a8d8623c40a8ef7147a8c84a392e4ecbc69a06876793b2bc40cb463c0d3e5343de9b510bf48d745f94651cc240cb53331122b2891204eaa89516895155d2d24b331ee8ba473f22e91a06c74f88fcfd0313f40d23414c41dd03214ea44a0451f6a5351221651e3f4da8c85864b4a6aba9acfc4091e4894d448aec7ea321133b8a5685a3f2f147819038fa1ca192b51d66b7ac29bbdd9f59)
(br 87
(br 167
(k 7 13 0x40d230c330963611262b93a12691a44d156923b1a5617f1f2a2a0d9525a3c6c24dee818e658c6196ead4acb2a4b478d89b40c67accc34ecdc618e5918b7c0d330c321d223ea4b1b48e8e8f24a47ec64193e7291f95aaca8879266624bda227d6329)
(k 8 15 0x5355116d1f656b150428f6b1e4638da44958a3c7d23718aea6aa0aa29111f4892b58ed49d9b921b0d641571fa6a4a9a96326a2fd67a6d1cad8d94d4d6062b3254d6662b6535358fcfc5693f330d1b18cf3455b1bba89124b41729474fc8dd9456a8e46d071571f9fd36a227d512b245d3e95ac65a26b1f48c8f24a7293e95aac92a6b3715b1b1636190cec94a365593a0fa5d29a9a9d43a9849aaba969a5a22b494a7c5693e5d19e7529aaeacabd3c88f19f1b0aeb3e3633d3a4d556690ba46d21a690a75121a6af52225a754d49f25a9acac23721a6a6aaea45625342c71b40d334888f2455b5d0f7a6abb511568dcb53331))
(br 77
(k 8 14 0x4d48dd4444d0495ac49aa7e2c66681a4432e8e778954cd438392985a074f25627e90a44b18ba0759256ba9ca104559547da88e5546822b438cf244b0cab0f254a7e4238d3726a71a665dc6c4cdda931966998eab1865d9474d58e9f13376a6a994887520699aeaa8a429123683a2ebb2072b22e81a7d624bcad4acb122e9f91799a7da33b23646c61c2c99c5c42e668dd95263b45d6434d24295a37359d89fa4299c2c575da4ecc34bd264ae6b1b0b19085dd7667176588ba36498c75b8c74f9e48d9564fb444faa49593eb12361fd8e999686193f590d131cbf8b986934d490d1e0731)
(br 72
(k 8 16 0x1234ad3540c495c663a6f3f12a58ccc594b2d05da48d479290311f59d3fba93751ea31b18ebac869a2c5214de6b3b2862a3655745d6769591f56d4790d3449a46a3c963652c8fba49197672a8f2163933242b19bd3c40d0e4b9214fe2e1e4e9103210a1d35358fcfd036391f20447d17a6cfd337185469a9acfc92cce6f5915aa891b3dc62c833deae18f7599a36a8b96ca19e30cdeb582c4c33b99f712b4bb49c6c6357695ac633d477bd443df1641abe2ac959771b3a92b5fd47a891b2365595d751975f58c869a45d3f4845ec6d0331a568b1b8e54264ea38d372471b588994e93f46dda1969930d5a48461c6d76595334fc4cc0ec67727e2476f4de4220c994ce065ad4148e377f08dd3499b891b40d5a5db3c56b96ba1caa3a3c9d13ab29ca90963396bb1b4dc76aca4e91b4cb1e6b31)
(br 152
(k 7 13 0x42a5c9513f4b5034f9592fd3a518519d55190863a6e9f28c952089528cc2790a340cb397f1bb29754866a40c2ed47a8c869a0adadd9ca6d2c4ed649ba36bf0ea4edd65a5658d147632069f39447aeeba8126a4fcad27eba31d3746e5a9912a4b68e4b55148656b1)
(k 8 14 0x81cd54d296a18bf56d759fa66819672cd431f6c28129a1547d40d441853216599a078154461448bcacf3f46d0340d049588facf2bb684acacfab126a484b5d469a24a8115196a4a9a907020ad4ad132128e95ac417712b0a9a810bf52d024b5622549727e422d1d248541b39218f96641b694117e5d6c2a0a044992e4fc84d224a81151484ea485cb472429f2069fa432b3ececa88992a289a08819431f6968713749a5aa18fa9525285a3ebf40872a8e95a044f91b4dd2a791474b92a899089fa5b6d0fb2b0fb4758d3c9bac250d6144a8225a49a069d2c2127217191f9b9d4a1a3e494aa3492b3ea25022c29bcac4ae6eb0d1d6359)))))))))
(br 144
(br 92
(k 8 15 0x1934d4f4a6a042e95a9eaba6d09a39d1fdc8af9e8351c6ba911025459d3895a5d4388c344922ad9eb94b48891d481ac97d5a4beec4ad9e9594ec1ee891d551acd749dcb49dcf70a505234ec5d98e6b91f2ece361d343a94f36b5944a7b2d08d1d6a29ed76ea8508f858b122f572bce7938b168485b2485adc59a5a7395f47a78baa7aa69b52c6c2c90cf38d5ba08c9b0a9a8129a29e4fe34b1b0d1e763dd2b56d372168188193c832dda135d9c18cbb9d97a7393356e07431ca2acc342a3c2796ed09f420cd6a18fa478409b471a17421b461992850bbdda476a7506bc0caf319ce50d7639c8f1ce250d4368eb9d0daaeaf522b1acc94548fa1b4a6a44ad0da3e91a56e84ea11f4895375534b68af47e9e98a76ad9e85d1c45d73a969d47d1ae648613a8811c55a6d08b1c55acd05dbaa4a46e9a56a456335)
(br 102
(k 7 13 0x2a423dae35c9f11e8dd1ec223d1ba686d1c55ab11866595a2b636324d716261a7c81ab51e890e2544c723d1ba695a911129683aa467ae511a2dcad4493d2374d48a149b8ad559591d65a46c8f6569a950e9348e24a922d08952a456a46f22b4c4a9a56a444fd8e55a6ea99e8712b47346c1b445a5a712455aab1ae4c54fa3a3d6335)
(br 88
(k 8 13 0x6ba5635d3f3b08f4ddaf4f2566493f2706d1897a255359686bcfc64cec3c8da752545b6d08a1a8aa2046baacda2bc5554871c94929b4ea4a8af152d79ad645d91b38cf2368710f236d843cab54d8292b3725365abb1b4a94a84d8f2309524d1864d85d1d55f9d9acc45b74a3c8da11ed71665ba7ce2a692710247956d717e6496eaf30e4a15ec927c478da2ad52d79a92b2a46d4a9f447a364f5352e90b40c1f4650ca468360a2f52a9aaac8292ae326a4169e193752be771ba68e346c8d88fa7abc415562ac8f15cbf9bb5caca7646d37a7b0c2f5c639cbd55c9e4a4148291e5753d9ba372517e5da8e46c9b9d9ae61cd55a91)
(br 86
(k 8 13 0x5052d2eb5d1533518e9b9563b489c08ed22455ea447abc6050a26c953cb0e9e18f3d29aed0f2752ea96a6b819d8b32ae4e691ca9a95e395864d4af30c82a6a72a6e764ed2b93db4a88793a872a24753485a2cc879393722ee5069448f240a158630c7323d5e276c7186549928f2a23aa0537590a9a8ada5469a5e4ae9d454aba5769b514f6ea728a93b4751573d9acc432d5618f4d46d8646d2a2ad3718e55d05ca16d53683511568982833d373b2bd272768188155a6e4ee36c39289da62ab30c28ecb35cc32a92aed0639cb3130cd755cf66a91)
(br 84
(k 8 12 0x91342baabe23e66c91ce64926bb24a82a6a9f4ac8f905496362ce6e4790346d051769520a65992852468fcd676af151a6a7a8293d4aa6a414a8a7a954d55e324c7414954d537310f7102639570b45dda566f22467a324b729b3b5645989a654919ec942769f3258e3251e3b54d55dd50a18e55c2d2347c76e841f5565bde41b5569bcf66ad7064dd5054282ee2f3b1ae57522bd1c6af928abd348f4dc64aad2b27)
(k 8 16 0x1464fa4e49d3657b94579b4a7a4e5d96e53d2757b021ae93aacc0abcaa2dc9b2bc4d95e55ac8b72bcfa8529e18442cf5ae57d3330c99a7ad79d8ed1d472d443950b3d98867ced1f9393b40d3e10b3149c42a7c42a6d761cb3135d27538b6ab2d71373b0ea48e7b3124b2751849a5e8523e7d14652d573723c92a62536771b57a4428647aecbf2be761c69b28e4e8d1514f5562ecbf10a48cc53627a289028514691618534858faae4e950af448899e85848d2c2aea16a27908234871216b21245d214fa89828890c30e2af4291a69192468c344d643c99230d127d9280e396aed05579e52a5e4bce24a88559c48544c142fa97aace346e9a82a5428e76a7847d3d5e0ea9eaadae1c67baaca393c9522bd))))))
(br 150
(br 168
(k 8 13 0xc96049d9ae7d14d0ea9d4c992cd0eaa396e4ed9253502b91c60f31b38f1a2ac64cdce3518a94dd1b38e66344ad214a9336d21362ed2b57ceca6c9c4994d5b992cdc2a544f97a17a2eae4cd4492a05d308c92dce2b9428810a23a9027113e5d10a3888920485276859c572c910a21c99984894a4baa9ce8892544bd3b55aa5d215663b341ac7f2e8c7328a39fcfab92521871f28e5bc2d72639c44a5524cc5ba8f575c984814c88918e2eb344cae4859064292b594c4949c42ea055ae526e94a364dd29518b123af752e66216f7ab8e5639814c56d4a495cec15264ed50a4ed65d231c28f1a38eae63cc43c8ab4a4c754c74548ea21cc698f4b3dd0ab9a68c70e240a14a91623a9523448142871205cab918e8e89da168539573590c73292a1c4d1194812e50a5490b46d3a72cc55b65)
(br 152
(k 8 14 0x791f45c559c6a7ab9179ac8c21565ca167aa92f22e67aad15a2648dab471a36b13c8d718e9b2e552624639469916251ab463936e94e8ad1969915a28c61534ad26562790e9c08a3308c32ecbf3ca74ea2e4b591e68a7450dee1a499205d38113d5c93a6127a24ec7da93218681568a316e4cb1d3a791577bab27484db1ce3136ab2e67a3a53aa94284f50aa906160712b91725643940ab5cb652b23f959999375189995e9d3025489bb7aaca189b30e073709b42cfe99c6eca152ab46dca951322e5522b4992c4f222eb7136935ad3a46c3091b38cf2b119ab906d559728da6438eae1e4fe42d3b566662acb938d469d3a846d861e536810fe186ca28c2dcf2c7a6a74c08c32dcc2b909b409922e4ba9e8c75353aa90a9558b79857263a369942857acaa6a74664a9ab93d5be6651aac99c6d2b75)
(br 88
(k 8 15 0x992d28eab468449dc63a3e9e43eaa45a5729d1921746f325595c9331fd1e8d8e31746f32481564da29eb93345c99a6f324815653a46cf22d2ad26430adaaca742663aac9e6ca750792a4548f3953e89bda42066e719e41ae451d4f2094750b46b9f6d29d2a6b20eb6918430865b4a7573252b28e929669594e8abb373228cc32bccd474f235ccd548d7474af3b55b47c5fd6366ca51b38f6215e79275a22a44cd9a8f19a9d46cb48d751aaf37186e3d0cd4938a7abd271571db4855c74c23a5594e8af11f1d49d5295)
(k 8 14 0x855c93a610fa791475cda4a1a960f35d28f69b1965b6b5cca828cbf4ed94fa55cc7b68b29844faa4a3da5733b0759e93acd2aea5a871d0b92764b59094b1d3e2157664851aed3a5655a1f48732463936ad8e86393a6495a9b0bb2ded23f94663a1e4e23a72894c750aad07b638fe999469d618551942e95a4c9d52515a5755992aa49295a4cb948591647932439ee2e8c2176525a55d564ea855ca04146b9569323c8b94e85c936578f2ad0afac9729d928116523ca644f937958c92b5724ed3655d3328c5557a766a27a276a3649ce5b8834cae4a78e727c999d8c927c9993a6c28d579389d29cbb9d8b2ccd57a7abc4faeacd4281cd94419766124e66cf45794d93a752ad1))))
(br 168
(br 114
(br 158
(k 8 14 0x3a88f31ce35ea440eaab30cb730885af4c348ae498871af522a927e4798e668754e912262e32753754891b0c4ed5e54af49f216b75c9c44dd522b2752a49d32522e916d48875668859bc93974b725e83a87235c8ab38c157237b94e71ae4c78e84eada9125e3ab345bd0750e4685a5e9dae4b78bd7198f1dec89174a6426572b787198eb7ae4ba192ab38cc75be3a2474f49c6395264c741c50abb891dccc3a7a4eb9bedd413265175721449db3c5053b8fb0c7ba16bd12324ca224cb22ea65222453731c30e3eb393ba1ae4e22e662ad)
(br 174
(k 7 15 0xb91734123e91172812469ba5f6d20647c911c55b5045d87aa0b5cc399d8c132549933331c7f668995c96d18ecd25eb9389234bd2225eb940d3c3a4ad5d4badf4b931ce3998ad9ba5f590fa39d9a26d4b4bccd5cab248ce33f91f38d2248ce363c9c40eb291a5f31)
(br 178
(k 7 11 0x10726f7f0d79da62a326e989fc91a6e38d0b33e7698dec9da629bd5c9da6f6925248c55cad376b937ac8abca537a78a3cad2350e62f713731e9e53d3b3e8a7bdd4b5c87baf4a916b55def9d5d4325ef618e8b0a6e71c0c9bc7c56bde624dcc71d39d2aea7dd43dd722e6fa63a6eadacccc2cce37b9594c52a5f4e31c79f2ea4c95b33488e320a4acccfe2ecb338c5d9c70747eae52d8f27)
(k 8 15 0xcaec430d225259a995844cec61f581099288e2cd26691a7933938ad28691206b37d2624ee063a561246ad246999fa4f6d123a7a4e9db024ed2fb6923246f74cd27488409c663afb3349eb257da10e24899254e54639c75998dd46489b4ed72548bd05595d27488ab40ae47bb24a9428f72ec54ca491a868f13ec8b5a448a330cb727d7227c9b28d92e338891234a90bd48893a457254a1424e915e91e94859bdc28cfa42b8cbb5c9c762172409c6a58bedcd5799bdc5399ea1a7655e670341ec211e63a4440aa413644a15564cd1e63b2419271328ea184ba102ab30c2e902b73250ab9ba849aac8f31c8f9c640d3349d4e246d77bae432ccf24d5647a52a904ba38e3918de498a31fc449263f8f4a93883e8447b90ab923cc748af5331d))))
(br 178
(br 78
(k 7 11 0x4ec575c685122abad2af1c633e569dc7c9da5691b9c29f814890b47e6231d373a575ac89124ce72b298a54ac95998a15da2629347ce72b274a1449d22acc149ba522c57275aeccc95b022c4851d572b68b1127c0c14ba9d2a6a54b694d5c9d522214a69d49598c6c2b461a65225acbf96b5199f7b2fe67e3ca399f6798ab229eaccdcacccd31ae89db0cd718e5bd37abcc69b03)
(br 84
(k 7 12 0x9147532a6aea5d10e46d224dab48e9d2a69f42463a2e41ec774a23cab31d4d1278ea6c46d27a6893aacc78ea44b9ba8b949eba650af2e6462bcb98f847a6ed710ba6cc455a531d2e5ee4ed318d859aacb715e4397248af47ba3ed71058db1c71b264e1571d534a69348981a149d94d98899aae3a2eabf33c4db264e95)
(k 8 14 0x1a5535753242c5d25769a7d2669b98e8daf4134891c5562b333639239b8c34ed278dab4768b159cf7ce8ed569d2a6874932ed4741f56f5c9c69be947a262b13449db2424e3e919679394b7bc7493a374dba858ccc5cd3cd74c48f9cf27ae99453572416361284cae44cd6f4dd565c8974a344c929ab95bca6c6eea2fd4d2377524e99ae9d446c4a1e89ba378da68c92b5d21ee93aace329b1bbaa54688e32e4d1ba94b41532216ab24d4b414672bd5a31cad748a738ca5861ab60a748c4539c6af1c685b4e062bd3113155a3d3738ca6ae5ee247050bd2b5865cd3c82cecb39eeaea9b318d8bd344af34cf71eeb3a1c38d9268dd49928e738be38d1bb190546d8f4d0de4090519d1b3dd564391f3b4f75eab64e85)))
(br 74
(k 8 16 0x3b51d1a23263a850ceb7ab231a30d0aab4de7a23c858eab43ddda648ed204c9dc9b9d291b56441bb4c919215236b1a768eee71a564ed1daac99661ab4d1156c942d34e90aa1c53746c8d8f55a31a324abb9a69d246c9ba36a08e3d8af4d129ac942c14429d224ebd24e649a285a6e144f4569a264c747bdbc7ba662c4c993df5561ee99ee54934493b25c62634d8ddd42b291a44c955897ab66e2ad1b23c5b9924eeebb9a68c924c6892264dd4b7861b096fcaa3e3acd0fa4888f8e89995f3b27acd32a2667153499ba9032c33347c777206147c77022ecb732c8eb250aa92ea2144c50adcdd69a4c54d2de75293859e84cd031c6b239d22c32b248abcc0c9c57a7a15c832bd27a6cc60a9d)
(br 186
(br 58
(k 7 12 0xaca46b112691a64c92b232485a696b48cc99eabab90fe2e45cbdeaf6f1561ee99c8c938eabb612671b102919273dd9a18c8122d9249c4099333688acc7c73af7230ed959a691c9c69a46f72bb335c88fae46497248d1ecf92babbdede1a258aec76caca6a0ac98da44429ce47ce799a4e81957246a31a691c9d3340d7247ce7262a32564fa46abc0ede3b55db09331da2669a82a46369d)
(br 66
(k 8 15 0x42d1f29c648f747db54caac8f192326baa6c6c3de3b61030cc4718ea9ab9159bf8816b992b894f49cb94c67a2e4b8d751a1e4993242ae04324a240d6497b42144c9206b331829da49cb91a240d648dcc69a9d1aec08a6b5eb24f5051af4d98883a3e5790e4daac4d90ec78e972a91ee46a0a5351d23499324ca2b4c9409230cd8f8cd91cfc82a46858cd2a63f331866999a64c9efa48d3fb78ad524669937d1ef6f47864afb3d3b461a630523f1d02a576e78fa1623b7d206473f1ce50e765f58659a4727638c3324989599f8c393d348fd742ed8e26459cad2350efab7c75722475923b3311dacbdc64c9dc624f052764acc998d363691)
(k 8 16 0x65134ad15a79123b09338da2431e3a568ba991818ea342876b24d23324ca4ed0b1ef3348d5a42d234692315b33be8f7b793b1748d718e348d271238f8816d57d499cf336389d95fb92837f15f71091ab676bb32636912ae8d9566395e32498dfd7118f1d48baa18f2717650d933b11e63c77724ec56dfcc95c463c7702a924e326764ec9da4ecd488cd15a91c08a798ec338d2340d2719b5c55b33ac893a679b12726e348fdfe629d)))
(br 194
(k 7 11 0x265815642ecc99daa458d81525b14c88dcec9dc9ec255cc7a6b3424f1ebe96335e464ed9224f7d2c66bec53223631605d21ee9393b8d8c4ac9369a91097e559a25f776b9951f4b910e979d2913364e62ce9ac8cd0cd9dc6c9dc0c1ce9d204d1ac8bd2e4d14894766c9e9a4ec9dab3d918ee91726bab2f72b29dc0c4893e0ab48973635d8bb27efe48d3b6bc9e7a85)
(br 78
(k 7 11 0x48d3153ca1a47592c71b1475666251d599bc0c4296324457d653156931245333327e48d1bc7c9c4cd03b1afe5c4469c481a66a0ab491926c8ad2bea65222344d0e2853a44895e48e7e4de4eadaccf4619ae938991c59ac08752346195e6ba4e993a52239d3f40c8fa0671122e9acd74938c79d88d99118b352218d6b1e48f49e6238d370af9bc0c69c9eb34d)
(br 84
(k 7 13 0x988ba9124e9f24e27f234bd3bb6927aeb241f4653355694c7455e623e90e32536192251768948a1498a4e9dba4419273348daba49efa74d1d2249ccd4f8ab31e3a9926246ce243871578854d93746d22ad055d5c8da4485b1d9aae91dea9270ad3259b3b477724c50b4d)
(br 72
(k 8 16 0x49eba126ab38cc746caabd1c6859ee9387a2ac8f8e825be8d719eaf49ebac90ea469466e566cd18e24f7d2a8b58728f2cc921fc9338898a4f7d574fa096938e2ab38d12688998f7a196b81a4f7d2066b95e93d75922acb366a14215c6639919eaba4dcc73dd272c71bb68c725eab46efa38d1b0df8f0ca9303faf49232c8c1747d6690a24f6335ebb7dd8a64dc9b9c6aba4283e8be9f773a56355d5891b24cb330c53b1c9da37b92159a30d3b15698a6e9dc0d1b64d3499a6e47a3648d3b40d3313b61a4737206c723caec6d92e90e233ca7638993466e30c989cc67b1c38aac505871b26228b02207722fc51564accf49a468371a4dc61a9b1b1e93723c328e2ab0775fec693c6c8189924e376d47468a824c84cc6f734d6682c8e2890b2388389bc8724f2a18c8713471d88e449944810bb558c74dd873d18f1d5350aad)
(k 7 13 0x13447a248d2143c8e22664deae638fe790cac18c74deae71236588e289be852e9268a627922463893189c6daad031b6aba3c8d751cc95f55d3e957134e204d589c4638fe79568beadb57206a31fd121e4851c51b61156639b12b48d2172a14663cfd2746eda4fd2750c4f95b3318f1b28e8fa6703be863d1c9f35eba990ab51aae6388d156993250a4fd0b27f3b46f734d)))))))))
(br 174
(br 84
(k 8 14 0x7d94a6f4b2b2b08bae0502352c0d8cba9ca9ad668222e8faac8f4dd2223f3558ccc6588fb2cbb998cba18e54942ee3f3591cfc15672a6b412c66655ca092258ccd3f9193346d612369124a9aac69eaf129a0891253418289ea454123646f22b0ac66acd28650481a5851aaf239f844aad4b19b63122408e54d6835953e668dae48f9224d9727ba361af5718e2c5231b18e51aaf3f9a8858f27494655dee8dd950a50d4b1c73f0ad5e8f27499a38c49acdee6c5752b6468fccc48c6dcb310d7a09021a741488d323ed7326ea1754ed64c0a442ce46245a68dd04518e39ecc4988d726e824896265b2891322b11a68dd060a5842caaf2f4e747e6647cfe38eaf4109d27c9b998e3abcc4225c69172819f6517a89c0a456115e5eac64b27)
(br 102
(br 154
(k 7 11 0x16daba75790f2388794e97255ca31244e8eb811e5333123651d3f1724ecce9e5beb228e2b6669d11b56aeb79c08830ea992173f13b1b98a444cd5a31d4b46d33b196353e8ed126ecc8713444c86956a453b4111b4896928e791314c9914c55a91268c8a64ab9234d2b2cc9a22474f56722ad1ae56d8462b1)
(k 8 14 0x991c41e5322d264d86924bd27a6ac44c9125896f42c599c485ac853d27c8a74892c69a911b113b814c8890e24ca7523411272fa46912c6d253d10a32d739edc58148899132411c44c8851c49a1a47124e994e8852667a91a088fa52bc8b4215227598b9458a9aaca8260561091c6a7b4172849e8ed124eacd0446d4e8fa450b850714e962bc899a3e911c5312253d5e5ca0a2a6cc471132d109fa451b3d302388b948a2579428b1345991a38113a4ce7e93a444c6069f88fa448f2823c9229d99dbc48a671b30247d22b9199a0d84eb75))
(br 114
(k 8 13 0xd71ae579695cd3c264c93e9294d573611254f499b5ec65f4e335c4295ab9ac91b35caf23eb9a79235648dab4be8eab91c6c99394713a44d2493d6453e3ea3acb35c08206c3b193fa7cf413b336185393b335cd66e29115a5c93a274b93a94340d3f53d5935c56c9c448ea94ae70215ad749cb9b0a0446d66a1838a64124e2b9172810a358e669fa45ae2448113a5e95ac32e6b26c43f9654a58eabe04568ad409939926667a3e7194e9193d0428caf428439ae790f27d103719665794642a457a0bb619ae4d9e4565356792653a444d6f21e439b287994a055a324790873c944595353c9c4619336b9034da0449d1bb28ea9aa453a0e24f463b1019389039908540e04ceaea1d50a8f93a53a457331)
(br 152
(k 7 12 0xb8a449f2468f8ee49aecd70935af32c08f2ad0a3cc91b489c446d225c54d3ca64c08f25054fcc8c0d05593a9991e69a8505dccd2746e3e09b3c90b48ccd1b49858a4474e0479819032369ba9ea1e0430d766b9e50a40c28cb199a062c6369115a50eeb810935f9a25d99e793ad948589b2bdee2be3653483146af13e31ec66ba660735)
(br 147
(k 7 10 0x2cb591d5051cf251753a8e79292346e0a15e73c97029109eab275b2a0a92ac4b68e258d841c57221d2239c2455e73d94ea2ca46cc7baa042e6eb994288da460b411ce123579233b9ce75b2864abe4a2e5591f50ad1)
(k 8 16 0x50c409634b04f4ed48962ab0e258922bb91cfc4883c9b4a324563030fa2eb81302ac8ea9ad0502565621d5251465f5633548ccc1772340d334889fc8d0326b3358847e662ae06496369115992a6ad1092a6b599990346d22b1a7abc2de824cd2240d625d4998b181c948520735ac9431c4912d248ac4aca46564ea42dd481a37654d69eb9171a693238962a0a529b8712c64628cc727b23ba91f42c5198f239a9239289347c5fd22a090742d1f518919e8912e5636320a58d3cc087149575b8a8228d0258d66664cd6d2fe5c8c79ed8c9aa0a584e2409371fc5cccd634f27a999725058e4cd41be9712c5419bd660652d4150cb92ca82933bad3e36c3))))))
(br 102
(br 154
(br 180
(k 6 10 0x9d27abc93b6f23b992f24cd3b8127e4ec77d8d1d9984e8ea4d38d84a5961b19334fe768e94b137aba97032c33f25258ec3332694b2c733a4ac458e6611f659a76351e7ed1)
(k 8 13 0x13109d2e4c24ef72a4d8448a8213a275ef57b0e64504d12c6fa274b1b08c72e44ed844e91e5cac46b993411561fd575c91f63d8e062468f12251a7433f32b931e962837d5845cac3571564e972b0a8c4e8c3bcb1e7e3445c86be6d7f4ad3b6f05893a913469ea4963a0df44a91a2e4ea0ea4c9846ba56714e94f504549c6f2172478d4308f27558d8666286bc9626d276b19051d56210e77c7d3a91163bc91f4eb1ca4a77338ddd499a6252edaac85f5324692b41344999568d8cf4cd7275d08a30d495a514cd0451eae47d8e2173f51cc4d1292166f746eea4fd0346d3250481926991a55a9117515c6a2e4993aa822b5a25d44aab523334e8a093a9130ab6a6499885cfd33639638ddd49f94f9991b98d86f246cab9473f1ae3accc9fa36b6cc65381))
(br 166
(k 7 12 0xc948d048db4448b72a49412450b8509da6f03aba4e4dd3b42e7e244689a485a589da463705047e629da5703ab8ab2e463c0e9663495a748f2e4559735711f55972a3216c79f8d330e4e4ac5c5634aed6216fa1d485499929110ac78ddd497a7693b2a1736b24d712c48fb46eb69)
(br 158
(k 8 15 0x17d47453ed6abaeacc8998e9330cb1db8a442b3335259924f75bed042e2acaf2918ecc448912247123885ca4448d05322b658d5b37dac3dd229329eadc8cc911e40d5655d3f4ccde2ac9d919936f0b33789191992b9ba9d45e6622fa6119399a09336445aeae93b3341166538f729ee298c7429d5659972754891d4ec265722e4ea274b93246393a5c8623ca66fb3123e4fee223f7d98885a473f6391e324995ca4418e99be97d1d572648aba4f7d188c9cc8b948d0431d265bb46ea5a4234c2bab33412deccafab89995d6829113ea3b470a8526247d03489a2372349d6de103a5a7e99dbd1e153414c46551d1d4de648a791a445d67e99a4ed1559330eacab0accd04c2b466e95)
(k 8 12 0x13258d842d2b1b0db413a61346ea19f75b095749c81cfcc0d2edb312c217d3ca74a9989791d48d689756145bd37559d4890c0dd55a38a7523591a2061ccd1bbaab44cf2299225224bc58e673b26697da563492162758e4fd33b784cbdccfb08ad245638d94b46d29585750918da7ea5e06da6c59d58448dd5816670b4118d728cf16f4798e5ccceeab482f23a96333bacc6c220a68a4481a87790679ee8faad225c9d4892deb0ac6b23dcd1112912c6931d))))
(br 180
(k 8 13 0x1736547415b334fd733d27b2515a4e9324d573611479ea926d6b24f55a30d3a474b5a8f3d565355c84ddee9fd644ecd70213b59061ab4aca3abd0c32b6b22b4c3b5ae6665ae962f4aca8eb99fcf6e29111b618d74ed29495595689a87592e049a89a3ad857281081b5d1d9a84523a8d92899a7f1d5649d8c2b293b2523a17b334fd733d093928d74766b613888ea15591961b485276caacc942755a2764b351332e481b5d1d9a8208fad72e51d49e4b614092735c4f85bc95356b9f4818af99a4e4aa6b5920a16f254d465a069b1f4ca4ac75624d492a9a9ad944abb42669faadae5c8e393cf446cda429653b6b2475653b66b8129a309da23b3f1596ba762f57253d4b8ecce7b7113f23c6a11b9d8d66a8288dcec9b91f1d49cca4aac522a9)
(br 152
(k 8 15 0x244a92e452e07611722049154891bc8ead2d64bc99218448d05595853a54855aa4308eab98edd4244ea0eabccfd4b8edb4a7b3ebd91f33c5cb8c9ba9ea1bdeae22f470f7ce8a9748455055b5719da3ab6a7dfc819ef6117f5868e2e4ad40cf7a1e944889b2e55240d1f9d9033de865bcc7a7dd66655cb0d1d4f2c256e04a38f739e87a51c6a7a8775939754ec31f0257eeb43266639234ef1b4f8dd9455c7f5e5654a55246d3f5c8911223959529568e30c3abc0c15b577bd2c8fcfc48c6d3b350e92b6d6c49892b6da2e4e3104639c6a0a46b232456aa6f215b3315b275b4d8b127495b590ad488852b55379d282b6ff332976d0ba5e8c248de7321928f2062a4adc5aac64899aae93d953554b8c56b1c4fee255abe9dae6eb3d)
(br 72
(br 160
(k 8 14 0x2e4214759ea0a992c6566ae93a0bb108f47cd72ceca2b33349e7aad2f2479ae39d67251ee518a58c234a7475e2a0a9a9792a43aae431d1a49efa9aa764a1d43ab8b654150a46d270cfb293449d9e255054d63e28e169d56e0499957267636b95746e9e4944ad9e53ab64f9917e598cf5793f4cd1b61857cec9fa36c314f27648252ca9a9353d548cf47ca594682a6b334f55a49d1b4cd254d430cad99cf57375)
(k 8 14 0x2668196352e3a55cbcafab2d8d6d6b8af55d1f938bcadab2e6467abf75a7cf4b2ada1ae6197375a7a3b3523a206aba167a15b3dbc9653e8496d4b917ada972928d749ef33d061b8d7a5c9d49aa774b5924a8e9334aeca52d631866b9734f49eea1925ccf5652774b490173377bd5c7bd2c2f4a98ecfca391d595c727ac8bd6343491a2b60a9da488da977924a30ccf568c34ca748dd966b8109d23635d4f99d96921aea7cfc4be9ea4ab733326c48e32e6d74b061d3d5b99a979913b30cb956856cce9647e7f759e9335e4cac145cc7492a3b8109d92a3ba50ea4edd6b371))
(br 64
(k 7 11 0x132c493b56c9c4eada52d89264adb2cd42e45cbdeae4d67e31d3738e4f591812a4fa4ed72828a98e933266d713ac347497ae66a0faa9274ad206208891d6eab9928939ae61a74b92b4568b92693aa91ae30c8a92952569e6b3612369992338cab34c4ce7673a6e4e4a42deb29d05aad6b8aca74c0adaacab586055a14eac0864ba87ba64ba612a4c6a52604613ac943acd57341)
(k 8 13 0x474b9abaff3346c4cca95c93352f322962a67eb9bacf44287d928af4689ab02b69f53a0fb2523b355494b2eb4914f5bc94bac745fa5f355c8519e4b92a5052962de9f650b9b2e942a63a324b75c8fb25172ccaeb3538d845f5655486baa7322a58d5d72a27693aa4bac145d5520fea928893aa4c920d9461cd7026046495375b689d88726e4e4ddaea9ac94b2a43a8da3084d1ee614295b810ab208e217f2753ec21c55b9917e0e2852b73231d57c08ab54dd4538a73aa521c53a5692927553250e213333309252b5520a1b0cc238a14a92b732286b7a146198e9905d1d4648650a56e6455aa6eb3d29e29eacaa6ea46d3fc0cd57341))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem part0RR : ClosedState 0 238 (0x1000c000000000000000000000000000, 0x11c1e7210400000000000000000000000000) :=
  (br 133
(br 152
(br 162
(br 149
(br 185
(k 6 10 0xbaa8765505532cab0a86a6d9c264cdc696159d55b7852d8d559ecbc5e9024e897a6466dc54d186bd5c8992f67aa9d1c14a4cd7765ba92d364a11865caf4cbace53b3ed6284d9282a3af6c327)
(br 170
(k 6 10 0x13d1034cd9cc4ba4679b720d9640d7a215b21d36fa49712e3034ccbc8191733d96a48b8a2e67b2d49be887265175293d28ce327aab13d4294ab95edd43650332c8a7697a128cb364bd398cb2f54f61)
(br 160
(k 7 15 0xa31322dab8a66cebf2e267971b3b342a57a65ba4266dab8cbcb5ade38cbb49cf745c364e7c51c63f27e7ba9c519712f57347b389d3648197a2dd996ce2cc693a6cdb6c634c5c4ab5cb2a67c0c2fecabd32cd9a7dd42f6d6364cb2f67e2f5762f45da74e32065eae44a2f485274cd17a5db64e640ca132cbd53d842f4c393afa317674bdda4b4a12f461b656f4d)
(k 8 17 0x17f356546569eb1dc49aaacb5a6acf29ea3acf4d1d22b6b38673994eab45c1f94ecfba8f7a18b3aaccf81d9467956a68adaa72159f022873db2a8481a5ea18912c6ea193514a4b1ce891286a9389211466b9475c92a53dd4b3d0c4a73a81cbd0a1065594652a14b52a5d267503a6af453f6e5ad433692f22f6b5348bd0d0634258acb674f49eacb4313fb2b035bba94d1ef4399b2c5bd4f97881d3d3f49dd22d653d17c4891d4a136522f5bbad245f99a626e21c4b3a42855e8a767927334a39718ba4f3d2a2b698b28702b8d9d3259e8658d7151ca1864dbd63c597132e65f5ec3e04cb92a5aec6ce6c469e5d63add96ea2d7272d6add1cc5ae25c72e13661e2d7767a6cb4b58bdb1843ac6f7b7881b5cb729e9e32ec0977710c332f4e606e253a64718addd5615caf68f23))))
(br 93
(br 167
(k 7 14 0xf72c423692d4ee22fd56a68ab57ccf53543732ce7ba460d7b3a54f72d73d93a5254c5fc8d29498f74f543651de116a92c47324eab4a5ae24ec34248751c21d5258b5d1e2a54ebd2c2a68872c6ea57d55908d726e5e60573a58915fb64a6a5224a7313621cbd52c6d29ca9213dc2fe3767a988767a7acb156425a65f8bf918baa5e5fc9d232ce5b9ee5fc6ee66c59b2febe49cb797eb933e9749)
(k 8 14 0x57d4b186832d699935d18a64d506d72cea728e52d47909754be4e59c91b5c8fa18929951b4d4d750d4e54ccf1795be5e7765dcc529865c8c0af491a4ed924f6515f918a993dcdae2e48f32a5cb5d632cab9dc6860eea12f54e162d70eea565d84969296c8cf244c91b296ac2b9d8c6c96524d8fcbac24bee771a194e127589cc93d9452bddae54d8b28e6391e539172bf1bb3ea499a876125e51e4251e4b7365a6ca1943658cb1676b9976b0a9b8ac7439697151d234a527b28d729ca1edee73d25ea3891a74a52d6ca4a51b59c8ddccb1d0d962a49515658a45b210e58e2ea508738a4ab12caab5365a2945594a4924e5a87724d3ae9093ac522324ed4e90952c9692bf))
(br 107
(k 8 16 0x2c4b92fd2f2a6b08bd9e97e27d5b699336196165d7c2e553b98a99e97f4713a58c30cb14cae29db593d153952e6ea2e6c254cb9848a9586674f0b9dd4bdd86be58575a78528bd4798f3d54c5eac2a6ae68e2bf615369619661d7cca9739b08f9eaa65cdc6862f452aab951dcb997c844f4b9a385b9973d26cb3afc5fd36a65d49b155baac4cd2c2bacf66657cb94f448a6cbfa1c5c4d95b59d435f95b0f7a5a669b2fc7b9235360699d3f2a10ea697b4b53cafa9b333b92f292b3ab6a1afd61206a4d3d7253c5ba6cbfa9c944c9966caca2fcb97b8a1a9b4f0b74ea6e672916e5c952132850fe58a44a95e853a1491274a95095130c5fa6db24bd75a485f916619376b0bdb9987755365b27)
(br 163
(k 8 12 0xbf17e618a530d7ae30bf48b1c7197e2f5223bd3eb915b53d3620c9f172c9718992c4c924cb5aaad9122bd5f95338cc7658fc4952727cbac8cb571861b8c8fa78a6cb4d924e8baf57e294a354d9659161b894f4bd615e8b0dc54d186a78e95357ebd908e315b5cd7abf93865dc45aa9e65af64b7705eae6ea97843abe5ecf4a30a527cc95eae6422852d10a4394abd938bf24ca12a6cb12f59cbfbc9da58af64aa7)
(br 170
(k 8 16 0xa910a24ce3549295a9b2a511721d534f5565f99e9b09933d6a2950555b3491a6677a7e4ce2e3669ec30f71fc9fa9ece17abf26eb64bd3f71903152bda7ae48494e639ee5d4e9172639865ea145eb426849a5cea2123b9b2c26e5e9fd256276ad46798648d7a246cb364bd58a5414e7738f3629ce3498e3548933dca714f512c57ea58d897ad79d3a4295962d57b75908c3294cf14a5e89ba114ad914aed12f48d33658c3498a56c97ab19298925e992678f13292aeb8131a58d262e9109b5853d7792f2433f719335392f45d9648d29a7a7cb8abe53d9e5e891768659b29114e4894aa9335622435f0e3afa9f2319f2fa892d5ce7ac9)
(br 100
(br 184
(k 6 14 0xafa9e31e5c53dacbae04639ee8f085c4ac274aeb210256ca4e96375584e91a8afa7f89a98e332c4899b4367921424915cc6c9eb12baac3171522c454a74c62751f25)
(k 8 15 0x485172f48b8f729ebe45c4d9c665d7c9657d173be545cd334d84ddcd335395f71c9c939565e858c8525afa8c76962526be5262e5457ab915f71927b99435cd33a7b3c9e8b914eb0aeb27b294f2fcc4ba4a7c96a62965e5753f54e8254d2149e0a54d6d29282a45418b897a82e327e97a9ccb0d92d71b496e6a5a834f678a9424b922e4fd1b4291b38a457b8d2125499a2f5222bf5348d2d09b5499b27b28a522eaf99e294cbaf24e678bfaf9ecba88f2964a9112252af5b217a53a45da24f6124e3d94e48dd4bac9448ba53a294748ba65c8f2964a910f6c09229d2664894aa914ecd589654b67ba92d633d5f2f5721ef4f59ea60c652aacbd29e65d7e4629e632964a162b954e2f63))
(k 8 15 0x18d6b25e2fcc3eb9dc6597f530a55f97a61ae456d43b298f6594b6c95f52e932925eaf866a9e9f232be3b4c6948bf54cb928d4b252b6a19de1dc97ae5535fc5c53d5fcbad62fc4c97a7754d4a2d652afc63b2c4c956afa9e46283970bd3baa651a964a162e32929b27e52afe2e911962876532c4cb6549948a54a64a2e62e9f172619973194f4bd17b5965526529f8588cf2edf430ece6394f6b2963e94ba1bb432f2f4fd6a27eb53b9655756bca8ef3dd3fa9a4cc091e6048f4395f4bd8e32cbf57c4ccbd4e2fdef23142215755357a57d964f54d3a6e72129abaa0a163751da99af893a0c5c57e92b997a247495ccc616276d7d6757702274b13b51f25488a199671dbd2f16f4f1b2589461636b6794f4fe7a5cc8477a8665c5c3a53a588a7ac49dc094f47c943df02b2ca53f71)))))))
(br 150
(br 90
(k 8 16 0x4951b256ab31c5f87797f2b4e852d3e4e9e44ea04a12c5c64ac58b8d5613a32a82ad8d856d2d2163b0c30d552b4a094ebb8d91754d1b4792b54d1b4e858b0dc6126cb3455630cb72fe25a4e9f344a913ea12658e9b09d408874ecf254865a04792a492276b5a86e32aa4fa3c26d771b2e95928765554aca82c6aba1ecd3aa9543093a4096250e244193ea992840e25512a50a5544e9572b4ca94aa9655555a4ad470e75511b418b756d96a62caad14f5527c51a4eb7aa72b5584cab54727d8ecd0bb40ad6ac843a74a117e90a6c970815692795a8d8648ced558aaa0c4daed2b5285557e4da0c0ad63b8a922ff12276db2b2b4aa9559595b514c98d59440942909d44cd44ed2753eb9)
(br 170
(k 8 16 0x15aa4ae4e31995c9757192c768eb9d1371b10a9908123ea68d89ec247ba14a95c909214a95596f59dc67f1725097a54c719972b573474fd4bc694bd085cdd67a62c9fa9b752ea56a9b5f58aa3210e6478b75594d48cccadf1f4957229cb751dc624aa6d4cbaa4a8fb8c4ad723dd56719fcbae7455a671a0e75315aab1369e93dcb95ab90875c936e390a8c6b94d14a810ad6b9368fa98f759cef29e363dd2b19aa72a6d75597553429656a73bccb95ab78aba9b5d733329a47d534794d2a38b29b53558afa6c4ca96362b54d71b648fa2eaf8a9c5d6751d5fcc8811c49eaa45489b2a48142ae43aa64f614ad914b6513351b68bf1433d10ac30991689928732a52e57a276546675f47c81a67474fd4ec7)
(br 82
(br 146
(k 6 13 0xb3d1cb3d0c2deb3abec728c9d2a57f532ce7b97e26c56a149d1b2a951d04bc851af2baa1caa31ca3c4d24a5aa64385cd1d538b95662ce3af853e2ce354e77592a69d8aa1e49d389535d)
(br 178
(k 7 13 0xd94cccfa66b924e47d27c5b1c4257225699624adc8933538bd34ebb5335628ea8a6722aedbc8fa4e2b699ae4a3b1f1621c7f28cd97188bacf474fedf7527e938e331c284a9c4aea2d152b95e8bf2dcad15a6bb1c4ad46b95bd3218e99cf45fcfe2f6b0d995d0c2e59231d3327650b655a254f72fd771b)
(k 8 16 0x15d1ae95a6453a56ccab431cab56933a115d4ceb457ea2a4e241b3b956b1227aafc8d325586ccae774319257d3b14e9dee55a5dc6c549ae6493e0f24eaf25ad5fa8ab3890f21e5ae648e34fec4e235d815643caa2acec4ace245492451a747bae50a0927f28c4ad46852d6a1a36d90c893e65dfd436387f50dc61ef512c636795691f49c5593a5ccac31d1b3cab533951b2518a3365334e9591323fa42999476f558995e58d24c9093e7f0999e99a42a9cd92464fa74bf95f45d276b8cba3e64b18cbace2c3b9476f6393d4846667a85103518fe99a749eaa5722fc8715f3c9fc8fa4ea30ba28d5ad97189da82ad282a4b2465aee3775)))
(br 74
(k 7 12 0x9913230cd7478a34cd3b6f2daa4a9a48ccb50c7696f4d5adae9385d9cccb4dd4c196ad196bb4dc6c618c31d54d4e99d2644c9d54d2f4669274de2d5630c2dd7664a6e377519a2b5325d451ab51748d1f19a4caac8fb78cd266a713633d9b6b50cb596f4da984daec4dab63765)
(br 178
(k 8 15 0xd727c3890268ab42a4b92667a2ed7e186ad27d9ac72a62ace354d06275762a55a58c9f2b73e48c4eaec9f63a8c5c93aa693235ca9cad5b3313a2a6d74ad323348726d5ad910230b12a68e2534710e2a69f4815c97a5354217e18a045c924918c3248c3409e421d8e1c4a13f87f51a669d1164392e3f8812e5515195399b3424851284ab27ccf4eb655a14129d2b56b349998f3d18d3f9b251cd763afca3866ae4ab9593ea34c9d421d593dccd634fe09d265562ad72cd998831d4c92ed9758cad15aab1364f5595c8c92b59b5331a99a468fdbc5ca3e93b8d462eaa30569326514e9d3c8922e5533d2eb5914e504a74e9325cb358e851535b9ee49ca3b8d6f0b96895aa9adf673dd461565baa4b9167a094e69a744398627572ad5f9474ec99d4eb325)
(k 8 14 0x651596793e7932410ea3a0ab2668f281246649b2bd19a184cd40ae429cf2364a2309022e4d9a686199e4f9e4648f26c9440c68281568ab27ce29d23651d59a68c9565795755a146d91852138ac424d23558b7b1a7f4cca35c8ad8d8bf1e4a363a642a69a5e854af34d268b9264c214e812f45194e4dae4993a821cc35eb1ce32beb1ab6b99e829cb93aa9b330f7a68ea7f12b91927a6a8d3a850ab1cc875698d548d12b54229d3a15a4fa1e4e163530b1a9ab45596f4eafdae13a58dccbf0ca5ea82ad6186323cbb1766114e509231ccf7519d4ed12e5355990ac4baab258a7471a125493a9f5c8a92b4b910699ae2ae8d93b49d13eb3991464e8ab5089f549727b3224f90e7b97e2dd4741079588855c9334e8b154a9d3725))))))
(br 174
(br 170
(br 90
(k 7 14 0x1a52a59d5d49a9532510ae90f2408ea990e93caa246d179fa66818d390b0ca58991338d3a89da9375292e92653f48533588cf5dd6717ec74fd3310a7495b21a894f45c3590647a64a5ab5da910e9a896b48cea2528327694a9d4a206993a66acd1da819032a2769df563a46197e99ca903bfaa62c53529475928a99d4ed8b951909333de529b)
(k 8 14 0x18e51bb47be34a5ca45ecc78bcf442ada295a65ed3331cbac8c8d9c6bd9752b58f1f48d442eb034fe3e29e97c0cf72a733928f791b645446caa2912c6fa5b4a71a26cd04b590223ea728d2635e46991235594e51a448fac4ea106ad23640cea999a849b1d332bf231b29dca4506de2ad294997f1f1221fc9363a671752b34a898e54452cf61228cd97b84898f17196a7c7e7e2448da529b252d71366ba144dc94a7a7a46d254a536a599aa4654bd48d2fa78d3a58a5296bd2978d3a96d175a7af5b24ccc5a66baabf4f52d622ad9533c97af4569d26c8ad3a57b5fa88ab2eac738e7b21))
(br 90
(k 8 15 0x344cb197a33b48534c769a693a1c204d194aa654e36cd2366591b5f9a29b1c6274ab9fa668db0c5189b938d12534f14f94a6efe33494a6ee29f13626ccb1d2a5acf7f33d5314fc5906a49234cc0c8f97e29dc64dc9c284bd93a2f3f19a26d6274ccec603a8549499247652d6ac94b498a791ac49fa665ac938da469d10aa6932edb8a44664bfae232db44cba4ba9424cada9ad058626b6d3a4b2a6b4129d9a265992bea58cb6d3a454a9c8ba4f414d8932742a535268cfa893a5112624d3a8124e4bd9663bb4a7a5e52e3e274ed8ba4e52d2f91a6522ad14e8f97e14ea1a3f7314e509974f1d246d2149e4abf528a5a5e872fce910e8bac53317f270bf4394e8fa4e8bcfc66ea26994f66d718dc85222b57311f4f50cef61893b1c90a4e8ba3c93a74245622c4a12a54a6196f1b17ea7ca536bb)
(br 146
(k 8 14 0x2b68362d333169993367965284bd18671b664e4ceff4f2661b32733d7fa7869a74d9add245c59e518bf3454fbfd0c6c96249d7eac9d35314d527ae2369131d33679655644e9b34993949534b7d0efe17e589d23a71ac95fc8fa2f7129e93aeea7731ae2fd593b959bf87bdfca3a4a862fd59a9c8c6b9de8f8bbd3d233df5614297ab2ab2674d2f64e58cbb32546524bb13ec913a5496e64e359e34e9499f352477716e99d3559bf927a9d2ca59535197e52cb18d8b1998274756494ad9214a1938b1908d70bf84a423892954a9446d3354c8d7a274509632121290e942c592aca46a9538a529f23565a62a449e929da75d35f)
(br 178
(k 8 18 0xa1ab6a9c5c5ec9c5447363af71f0e22a48fa52a719a5197e912f55a74df4a49b25ed7c669b2534991c52226c9da3ecd35c8fa45534104893a71ba8f73355a244ad27cd74cc8c7b88dd0d5b54e2e40d1b8f8e346d5393859d5acd3dcb394f54d5166917ac89174dfd6b22e53d3f93dd48bd0efa27aab2dcbb23693ab448849244d95694239035cc955a459a71136439aea9a097b31cbeca454d0276c5c719af27af93d5644895acd91a1454e2e4fd33949038f85693b7d4a4c79389eccd3f47c7bc8c47cbdbe9c727ba893ca517b5874a4424d9aad2765eb24b387f31d7e7baee3654d1b48e86a517e7b8912f62e334a9d463e545539385fa74d90c7324bb42a9a124d9568e42fd3a14b1b669c682244a51228117f93b26be54d6f46ca7aa3755ad43919d47ba0659d7b31e365fcbead6d92864f35)
(br 154
(k 7 13 0x20c489d3752779b09d9924fb1ca3668b5a9b276c8a999f1b488245b250c9ca0cfd53631d21b3751b283b189b29a9ddd494a0f36bb043e9ccf4a55a74a9a0d95455647d3b7d23f5317b485571b16d6cca50649c819968fe541b2a524e8fb349b5596327d0fa733d4dba8d928c93a4449e46ad27d337f2fab7aa67b8bfa5eab534992fb1f13a54a864e53c4ec7e06d7)
(br 82
(k 8 14 0x12f123090cb97b642fca33de125b5516cdfc274c719729bfa7c8f8cb6393a3de3632d49948274a9d89c46cab454ba499d871a3623fa4299c6c9d29329cdaec7b8a33655a424a938891275d21432128cc6e8491e2c91ccec2c91273ddb24bd6190894ccd0349d3a4852754b5c8d949978a7a18d314f2f50f62ce8a1286d932d3bb08cd364978d9a9a76276cd2bed9b699493e6466a42a72bea18ab38e5e91569534eca1a937d2534b196a4d7dd230c9124ed724e91ab533a52364e890a479528d3d1c638f2a3b94693e6d920b0a3cc790a468fe544798e774f5276b8366fb2313a9e9b34118ebed7c47f2a8babf59bf97f2ff1b47ca7a7b2349ec775)
(k 7 12 0x90b649d18e99946664916caa37d123485b2316ab31ce39e8cdb5d7fa8af471af246d274e97fa8d34688bb2fd22b9abe505025344ea368fd054b4985ed7d4b24f41214939c592484b1c6c4d986e35bed65bce3ac853a82ad1b248af46ca3e9d143b8ab2b12e2a0a664675)))))))
(br 168
(br 170
(br 148
(k 6 9 0x2ce5bb64b39327495ab51325d95ac716e59f1a5198e6cc24bd8a9518ad6c8ad5abdc6babe5fe9f33)
(br 143
(k 7 10 0x17f2df2f1722463671a926dd49bd94963e24654cf8d88de84ae38c5ec6d06424d92d692ad1996392f7192fb78bf18f8910ead8da645593f1877d63a3633c56a4ca7a76a90c75296abf71835e5e91df6df75)
(k 8 14 0x17b19ebda8d330854893b669522f4b795285bd8a9998855aae44cc6c9cca7b08bed7eea3665eab0bf1f54613f40d7eb7a948548884a7f8d5496a6cb8ca3a9e57d4f8497b2d4d97b95f53e672312f5599e29e8295693b990521ccf0a7b0a3c91a6a97aace308752956c7658a333c3dada8f31ce36c8a90e3bea14af96f2a57232ca7122bf639c6612bece897a15d3950b930d9d429f4ba90a74ad57b212429f921a797597838c9ba7ae72129f7b2e6b2ad45e96d43b66ee5dc3659276d7ca4ae66cdad351b22e509334b53669e99d96ce21d3b16264d7cca972ab136cf7b856a64ab33c5caf56e2ee26ed72f0d13e8e3548e35fd7d8f1b)))
(br 158
(k 7 13 0x2470317fafa573b0a94ed03429534aa0a48cdbb5d7f1c62dcc948d572bbaaf431efe38cab9594f91b2c31d22619925d9ae49ec6276fe15a4e9528313a999a89d2ad2a35c49ab4719044aed6bfa5e8309d5f95299528b9df4bb4acd75feeb1f)
(br 166
(k 7 13 0x3453317a659b251cae46cbd32cd941a66b50cb365073511f606b6acadf7511f5a8b54c92746eea99d2c2a67665865acabf122d18f8a9afcd15964f052fe5ca5616abac851b7b8244d9e99ccbae448dad5658fdcc17eb9c851b658b55d5656c96b51d7b5f)
(br 154
(k 7 15 0xada9ea9b5c29eab41a925e59f3dd33630712c4ad18e996695317e4d95ac74893f49d3a122316055305256b2ad6ad947d09635945ed9a4e96b5b24c67957031225499a5ab2ccc8f648b65065fc32eb79523e65c14bfa56ab33eea5ecc715a9d12256ad456b66937d2924a5ae5d8934ecd940efe1b2831b299526c6a3d2c639b231e0666c9dd1c41aeb7f9097f58c6cc9e3773)
(k 8 17 0x62d5b57d6f2b6b9b365d9aeb1dad4323e93a537f1ae2f59247d222a48fa4ec93449fa4693a471227cd73246ba4693a44e3b1122549274a50a49d3a40d7332d9a47d274a6fe32c835255f9794748d29a1ab44e94f9fa4ee90ad24ec92ef165cd0332d0651ebf612f6a4a067ba6651c38d22539a73b085539a6cb1925496248af43baff73908c72757f18eb7b5c9faec63d1e3e2f64f750cb524f25e92a31cbd4c858af6421c5612c448ed6bf8c754c62c0ab48fa4e99669031095f9c6b9c7d2117b2748db4a7abe81a667b899ab4bb35e525fd7528f032f651d4663cfe3e35ca9c7c6392254af64f652764c93b5a9b15849d52d231612a93a952d72a2acbd2cf732cf5f1035f9ef232ce364b57bc6cc5ad68dc9ecaed)))))
(br 102
(br 158
(k 7 11 0x559727f31c8fc9c8fd2c6594663cfc6597d274c78ba4e91ccca085132495be85ca169a244c4ee49d90b755285cc7c31d973f22e91ccd4baae34949558f91f93a7ea5c245ad1669a7e1cc54aac32557355297347c4fd5663b2eab21)
(br 166
(k 7 12 0x65a9f1f2562fe67aacc754e3f032d69a8a9972b516a6cd5506282d92d461b1d5a554274b1badf4a7abf6b4d5231b0d3c58d9418d9afc84848918d91f4192916b1f4cabf4b1562d54653d866c975b2c9c46d96126b751eca35d294ad1bc08d3908c74ad1b49eeb33)
(br 154
(k 6 10 0x5cd4bb6ab2aaab493a37612568fa969f8a5d8c67a76c98da4f75256505558da962f71b4a67f8136e56555d0855b650721)
(k 8 14 0xcb58432d61c693b5913faca8224f5955849e831f4eac37513b3a93f529224cac250d3b558b5ac38d13379242b1a992794db44c91f81868899b5aeb1f17ea1c5e7e4a523998a72febac7e4f652a69d8cb47d7b3669e2c33b17267d3e0614667aac5a90ab918e658752a7655fc5c5198d3658e5c855ab4d1bfc7e7e634b12f66396b652a6d91922b52232d1fbd8c68eb755a965638f72ddb3410689029123ed0ab5262fc912b54a2fd933b192264ab4eccf48855a4ca519eb76c97f1eec8d4cb933ef6075891b3990ea589b3755ad3e364a56b24761276b9855a45971b06bb1e2e53e460d148906cb8ddd49191748eea48ec214eab8de066616aad8d95f9df1b10346d225cedb1f4a69631a612b253f6a49a3e750b53aafa52b6414acbb0ac64355))))
(br 90
(br 144
(k 7 11 0x5d93ee9256bfab43a89b30d621d4d913e5dac6b32513e56576a3cd446d86236792853620d335cd5f52d223a8c31c655a6db2186b9dd533256a3d7d634d0a52f522294bd5d85fc0c52c7cbd3a8ab1569b2ea92a95b211b38caba7dd469aea61953afa674d2666189129d3652c956355)
(br 108
(k 6 10 0x2fc929275f94d496ce2ab1b4fd33ba933ac95551cbba5b0c28c9f24ebb51e4a2666a4cca5a5e855d499aaa94418ab2dd5a2dc875d91b4ce4a58d4b4fd33949339592514ba6e064e9b)
(k 8 14 0x9f282ad15f9197d48c3bafe5ca0ec61deb3d3d495d8bf56c6c57e8240eb34b1625e8cb61959528a75c865d7d37330b1be94a2fb49b2a3e51d7b2715667a7658e3640d231771ba58b1c6d7d2fb1f939279fcd423f7d2d69a8c32e507632ca244794eab458926b5a6a619365caee3618681c7e9630c77a6c5ccad1b9995959c77634b1505651524e962a0a971f28ebd93d345057d5345ba468329e9daee3653503a58a3df5419f9415366629e9dc6c8d9ef4b4cf42136991367914a919ee2967e99a44b90a7a979959e3699e849a23e8bcfd4b2d691c6c68ccc8da7e2468251e9aace34ea1965cd9d5ea3e9d91fa48ea2449523c9b5dc6c45dc6558a58dcfc8d89b55ccd6355)))
(br 108
(br 170
(k 8 14 0x29f753dca7d9c4bc7bd3d5653dc70317e978bf26ca57b85fd4ece2fc5f93652bdcc6cbc2de9f67b78c0b3252bdc53f2abfd9ef64eca6967a79dca6abe3de9e9deaca7dfc61b3eeb1b2560f65ea3e8e15667e85815ee6a09f9914a7b4ac52af69f2124253e36635817b8e34a45bc6d064ed5947d232ce26cc3b8c6eea294bd1225ea14ad0bdbedd6922462de9f1b425334b17e5d6ee30c7721ece6395330d6e18652dd63e14b995b4bd9097525eab95cfc46ece2ddee49523aca9659c55bdd4bc08d711e55a369b156a59084ca9eab31ca7c6eeb33)
(br 166
(k 7 13 0x5095a5498148e945b89f5e8d14886baf5412455a35cc0a455285173c585d986a12b4a941973a4e34cc8f62de822b2a3afd229d03fa9e5517661a149d7689d1bed64852629f99aca548da422c49db5a8eac9b50915055a54df49d42826cc3bead71b1869d4add4c6ae6afaeb6513aba921b98995d69735)
(k 8 15 0x31f7597a762f6bf4b12fbea465febf4f297530f6cc97b472e6656be28f81296c0e943de978dbe98d074bee96f259d4f177a5d6eeb492a6136bf8d8b1c0cf7a58b1df56117db1ac38d17eafacf8193d0445cbfe54cfcc9212074b28ea7cceeb59071584aa4e8a1e94a5b1a4ed849952db4558ab6596e2e71b49ece2557eac8bb17e2a6bf8d94f81d8d33167c6b032792d94be8f72fd235cec25cd4bb69274fca5a7f9533eb213af727f670da4e85fc9cf7a4adb4bc08adc6c7ba4659e374b23f3fba9592e76d13bb9dd64335)))
(br 144
(br 170
(k 8 14 0x10a48ae4a51862152558702a114b1f0da2e4a742af4558ab50867aacc75486794f251155a215724157a21c5caad0932a84a445eaa54a2dc99aaca9142b914d665226b8855caf4b0999586eaa5308b92b4dca9449dcc5295b1f24a31e9a56a84308fa2a6e9ca8addc947a6af4eb8d0ab8f8cf5498d38a8529f75528559c6295734f52d7a54c569725e9534f52c5d54a5e9849ba1186528ad35cc3236538e69b368a50a525ba94d2a74faf87323c4dc6cab999256dd8b5d5330811ccab36861496ea2ae66cb498c59b4c7ae6c0d7c5289b65ae733509252b4a6a9f758f82ea9a56a4a9135ca389191ae57ab118e5f95f5fd6b053750c738e8e38e9f035e87338c9aa9eab14ac765871edd3553ee65345597263dd63f3d)
(br 154
(k 6 9 0x2c54734ade95936edc5feda5feb3a10c0dce3e18779156ed1533d5088f38cab499968329e48c5da8f73bc96f584a6df45be9ea6dcca7c8d6228ecb48cbfdce7b75)
(k 8 13 0x19d2b40ff47c694762d5f58d84bcd645f45cdceb629f952877daf95f15fa7a777b4cea613e28d97471975329657f2b4fb08a5116295a779172cab3a750479e542b1acc94af96fa78ad19653e76a52769fa86a7ac6c2294ad5e475ac82f5635f13b2f4cba3a9f61147bc8b9e75635992dd41d2b0af4aa15a38b1c610c756a454a29579296daaf275296a9953afac60b6d091569423a8bda0c56e2d33106c5a67732674bc695f58820d33c6a84a92c60a2c43c922509524cd5f58e552a0c24aa0a53ee78d2e699abeb1bad349194db996156ca3a7665d7c65c8cafa9a32eb638e9f734286b90e3faa68f152baa9eab4a8af8311fec2bca14b9abe74a8650eda57d43bc8cbb0e9457d5b638a95c895a7f5f56d4f55dd54b3d)))
(br 165
(k 6 10 0x156bd2dcbb254a529aa4c94829da9ea9a494a5cfa444eade495c6496a655525c8925bb971556537b24aa6a7aaa9555ed9127d232599148c9390e4be7c43decca1071f13aa99c7493f89127d32a3)
(br 159
(k 6 10 0x171524b396f54c93d84a39776b50e0b651654a4dbb3a4ce360b6d2c2b294f12263946a529e6df4b65be8bd32ebf3d27a31e2e2fc59d472bb0a3755)
(k 8 17 0x49475175b289f92aab4f6744f92a3aa64ba975b2894a148b172a9aa97f29ea4ae55392deca9a8e13a835d525296fa53d49aaa8253d47526462fea9c7d23294a6dd48fa5291d94be94991abf25cf91f48ca511f9ea9b7517e9ed948fa47552fe52572a9c96f67f17dd58bf414f7bfa7a3259e4f4308ee9eafdc655430aca3ac957224705294b8acaa4c953a4156b534b3c96a6912a657e76a3ace4951f4a5235f94750d4d978a9aab1f9eb1c9da5ea193b948b2cf55595a462939161ca6df4a4c8c25cab499524ed7f558fa8c488c75daaa122bdd3cb2d0d49534b2d557e9794d17bb3d552b1b28ea98da38d9f3f8c32e5225189958d5b54cb2a7abad3d4d8f8bdd9ca69d44d9565d94661c1427d7661a549ea944bd67a6c95424154f51cafa8e59d73ada9f3d534a9a9b255e860563af85eafee7255369327)))))))))))
(br 148
(br 149
(br 153
(k 6 9 0x595350fe55d54589554d59ac30b15499ad72a22ddae5c8b7618b2996cdbe866d54bed36d25f6bf4f16fc28a32c4cdbe967b4861af549366ab45)
(br 159
(k 7 13 0x504a7b3aa4d44afd843654f6185adb42dd6b4f66d34728cd30d4b3d20ea78a12c6b62c4a12f7162942f642c18b1606cec3ce85e9974d24389b6a7a307815c69263581071df6ce41eb79d18b5fdb68258c870d92f4a1b5a86b7286a7292b6d5e464bd67284a8b036d4f6d345)
(k 8 17 0x16d1b2b6b5caaa6b3b16334c83aaa6b4f0b4ced4a58d4f4ed9a2a6a1da55548daf572ce5184094a4be9e142b7a1da64a1636c96fb48f7abd0cab95752ceeaa1fcb09a250a8c32ec2688a550da45556e5295568955295432a543579ec2455e86286adb6861ded6f1a72f2d232edeabd0e9e2c36928654d5e7a2d45bd3e9b210a322ccf20cbb45d651629d2d57228d361422f6828514150962b52754a352aaa044ca9ab16694f5bcb6d5c56e0eb58b7a6d046b986428d3534619ae69d6d42658d730ca55edf43dd9d428c39675bf2ab8d5dd355908a527461a64509524cb2c4c8b3a1499a0a424949950af44089952ceca1d94928c390aa2b8a4654571aad5e121879d4953d48c5bea258d5497aaf3b34241932cb14d56efaaa8aaa668250d3b604b4e7555a8962bd2aa5f55558d25cb45)))
(br 107
(br 158
(k 7 12 0x15d17254e3493b1c2b65aa192d575535717369141ab8a1d5e122f64f6128a5c8895553556856a244eec2569e54a2c2a55153554c8424eaeb2957aa9915864a55e8a4d4aba7745908b729452a6452ab65a25d4d4e92524b454d552a1292aba76274cd2a64e175612b54d9085297466aaa31e5fdc68a992b65ab1)
(br 143
(k 7 11 0x544cd2d2abd2cbf1432f2d2b6aba728cd52cbfb2855b34bfaad0466838d45415f95519a5fcd4a5588a894258d8e972d16e5d935554a55599617a52d0d060ad45a94976185ee1c72aff6f55d4b12ea5e4c5894ac34993525aa514356a9ac9d554ba9c841cd6e54d7654d562649d0de5ba2d8727)
(k 8 14 0xa2c9c9a8e9a2ccc618ab99cec9a8a9a09274ce776104b70eabac74591834f36d4d164e24e775b145919459d8a54ed4599d549a85ec9e8a9d8aae9cbead37727e6617b4b48d5330c5153a515615fd57a8ccddf4f0823893b5c9652e3454492d2a2abdb5094ed5a5c484a7755b094b5449a8ad3dd09aad5cb8aab4518733a78aac8453eaa4d5557bd5caacccc2aaa2f6426693b45748bd135555167bd5c36643511952e57155516a89ef4532ab4972336ca284b19a84ce55ab32ad5e6cb958d4a27eab2d12e55cce0f432a2a088d589510bba79365fd153a49caaa6a52cb4998a596a760e27452a8b2d77d246cad227453ed2aeaa4d9ab8abd3d4b1572b49b50ae34384897aa4a7936b10bf4ebdcb8c268a28ab12c6d90a59796128696514a558aa438902b88935895d3654550a766725)))
(br 79
(br 158
(k 7 11 0x66a64b925a1a8cd4ed2735aa42b65a2de12511967ba4e2965a26c9d8a996ae6e2126b2a7665c26c27114a5fca2a9ee5ab945969435b54553d961caa59dc84287635550a29493a7685968a54d59a4eb441e64a555252a94a20c991b47f42a8a2949918952a149da12ad968a5276859089b2e552a11725292d4eca2b2d9ab1)
(k 8 15 0x29a28ebe8b955abc24a8962b18b9b89212c6ab4514a5c8aac85874f06fc792652a6b3b22e91a8625b434cc9fa66c3b196719b7117261aec9999a48d434cd8755a28b92ab4317250d9b3f17232d9b33a794f5249197927e7d59d4699855d9d877f0ab47942bb2f2508c7b339bb3d8e4e50cd12c4b926c15b55669554d84b9748dd0a0493143c798f19a58e1c8e284ad5fd552d97f2b499d54de284ad5552ea51872aefe59cf74ceab359dc1c3367e9a955a28939d93b29a9ac9ca8d16922434f4ecb18a732d762e6e2486ab45a1ba418743968bb5c443987558497118755a284ba4ca5177359d9232e4bb30c55687090c3a893b33a7bbc5c93626cc32e666302b4952b926e8a2c2810a524e7655686d10d1a18a59d8bb97a861325))
(br 93
(br 97
(k 7 15 0x294a4e6c418a64ddfc34ae36327eabb1ab8ac6a4a4a4ceaa9ed142be9b52a6b3b18b2a283b1841dad6352e4e9dc7c4cd4ba28a54d676ef0a356ac24da7a4f507b1890962b8ac6aac1c5aa6cabcf68a136a5242a2cd6774316a2d457e82a8a168a1df4b3c93f16f3349c77d15629e91f3648f91f3bddc364ce3bd9c8fc9c778a2b7926a1d5cb79088f1629323e9d16e9aa6d0f4f)
(k 8 15 0x13d26b07083a99471f106a78b7a18b79285d1bcb724e7a11a3ca8ca723ea1a7a92ab45e91f14f4355a849d3985493a830e240c953d43c242863e556869295d585412867a524a797f43292b38b1a1949c68a1b1885624e9aac1c50963254f68a1076725aa15245397f3d083526a620d471f938a72fc499469990729ca7a314e28d7f8b24a9e9a64f58faf88d21c9328d7ecb1568f95f65a0e484cb31d4e21ca318e935fd0e76a50de53d1f50e469a847d3d1f08323e8b436791f50c968852860ed311f3bafd4a48450a7562b90e94950237a6a14549a6b3b49d6220e9e9074f48f552764ee7a92d0c4ed96e92854a1070949d6e9b))
(br 86
(br 157
(k 7 10 0xaaae4cd1969b17232d361575566892a6c992aa8291aab35ac3d0a045e97e47d3d6693652d869319a9693da586697351aacd483a928fa4a3367a2869ecb4d926a9eb36fe2872d266cd23ed9b18589e4588f2cd2be4cc244ca8232d4258b66aa47d434f5caa5)
(k 8 15 0x8faaf2111faaa6b512aaa1943838b19e853642a8962206831f151b18ef415352fcd1bf8abc8463d46ab432ca9acf6da3655709377d0c65c1c9fa96556431f0cb90cf69ecd1418f97f556869e8cd544a5a0e55e869ecb47295728e5a5acfd33b18bd8cdab96b3f1558f8a55e99628755abc84838eeab96f33a7b0c171396b7855b68257579a58e5a68adaa61335b61d06aa5754d554efa796d4b54d146639b245ca7bbeaf55a1855682411ca529574b4cba0ac27120a55caee35635292d55eaad11524e957506aa4285d17a792154aa19e855686d120450eae5ea864b0914d506feb19514fd63ad8c3a78becd468962a8cb54b165b68a316ac3bf9cb418f8a54d4e92fa36682596971fa489099aa519a142a55965b7f25b6324258b967b27))
(br 170
(k 8 13 0x266c32865867b092869ed144092647d4a9acec718b9928998f941484b19ed3c90aa23bd25a08495a668adc4c94abf8495759474d0d3d2831f11f52afc8faac8fad59a50cc492f3d1418fb34a1a7b4527a17e8b2ae3f4f5c9414b53319b6d1435054b0925a5469252eaf4505bb3a855854d90a8a99d3d868315196a6650d1f4f441cbf346876d668b123eb50a6c7ca1a7b5790a66c319a5aae69e4cc99b6450dee99ad452a869e9423bea2b8cb6762644f54a4c89963aac31d4a4f532b91724f48bd0d2552b0e1275)
(k 8 15 0x5fa4a2f4b0a82b79e8b724abda1c2447d6e2957a3a51f5ac9ca18b72d5518f8d19eb3496aa25469e4f525848852d5356685e9437150551a2ae4ad84ea4ca5b3a922857126aa4d463e2fce91262e54b07a189d425339289d3352d5167ac314152eca52ebaa68b1546c622c4eb0e4e2bab2e16760bcd5d6ba0a77651635d2af352fab4d369e53cc2d153b13b449654d54da7c7cb18c3a7985a29359db8e860e3619364491f5cd444c92d5cd0426e9eada862e63eb1a485e98eb9102a0962c31969b92830d4a26ca766a649697d536121ee71b4ae452972a91454ed415c99b710b959c8f7199623eb658d3ba1d842acc3225725f5610893895742ac2c30a75c8f29752c8493a9e9d93b668b93349ddc521a294952ac67ae5)))))))
(br 154
(br 92
(br 80
(k 7 12 0xb121ca32dea1ab3990ea4eb324ecc248e945bd439dab3690e5276d2a915913b27b4ad4266468d9652c49d95d1428cda4cd074891f4eca1e74a7d8525bc833cdb074cd62614a99ec84184a9ce99d389692a458e0521a68979b4b5505332d)
(br 150
(k 7 12 0x514b4aa31b2b32111eb39af5b1465596d6b86bafccd2aeb128e4e546c621c56e0c56aaccf536b31f19ab4979909694856268a834316aa09a2768d14e8e523e9d58989264ada8d240e29d13a9913a54ab682534ad61555526a2275a2604d127c4ca66aad44aad644ed25632b)
(br 157
(k 7 12 0x544cd2d4a8c6c93a3745237330bb61d1b34cda28e5f192ad31eea99c84a494390a4a516568d9494851b49435e4f2b3b866d8521344d22df2b257474fe0654ce346cbac8471cfe3f6927a38e922d64a8d93d53e434b0d15a99a72aa355)
(k 8 13 0xa7a7b21132a69592a67b2714d9394d33e672b1ca5a8a7ac643250a3668b2a2cb52a49db489961cd756c2a99a5496aaba89512a2c333636116a888bb6b5c5f8fa54c9c38d16a8975336a3a2d51b988339551aad3c2c516a8d664215953e82689a4ed14f908a1934696695558d6a54aacb6ab2b1a9f5b9fc7c5456d6b951b1951a78bf53ce3ac8abd64589ca5ad3e4a35c8726421d9a5faac47ec6bfb3e8616aa88d7a2a674f0b1ac955b091f35d55a8d5d47958cd485515b4b0aa3630d7a8d667b0329ec09815a682b08acc0d62504d1244e524f695a84c8e543c9d1b47c2769f03a8895a37811625a5cb611324399e81d468b49))))
(br 97
(br 162
(k 6 10 0x11b4ed612469da66d7243471ca8da474319e3964693d3ca78b0aa2e993a37492b22ed61504b1749592fc4e95621ce6b16b95160561b38b7e0c5ce4eabd6496d9d42396872b)
(br 141
(k 6 9 0x20ea1d554714259d5b51e3e9294b56d47a4c9cad9251d3499394da3d8ca6ac2244a8ad6aa9285fd1cb4d35512a3558f8a3da55552e922d24bb0e5fd1e873b)
(k 8 14 0x257572ae56d638fa472d12e91cfc91ccc6b94faa9cb2120e5d5031ca69cce4a2aa72d3d3b8fa468f29250a0699a461432d0a56bc0e3e55d3392a74a789fdb499d8c4f5239fa674f1b22fc7d8f9432755941296a8d253f2473305fd45418f9b250c9d3b7d181556ae564bed3e664fd3391853d624e9cb33928cd13a95b664e1d4875353b33c51962284b14a8e55694a8f1ae5d9ca19e72d3eaaab90d845663e35cee5dd275651e4d84fe3f5958c96c9d4215bacac69dc7ca1c8c50a062d64325b78a3c94a1c8ec25b56330a3ec9efac70e52a35551e9e51e764ac95d8c95cee5a282b53645569e9dc8441eb29dcb5239f860cea22c7f55a76c9142a8a4a9ed8d472aeb38fa50cae4ee3)))
(br 107
(br 162
(k 7 11 0xa8a4448c9cbca4743276968c750887264d4943dbaae46156a527d5119650ac64307246ef14e20699a44a92c2cd58831b0252aad925348b26cab5b88b26cab5f896a1d4d12d58cec6c871534e950aad772b)
(br 99
(k 6 10 0x55d47056a44a9d096d5660e1b2a508b52992912a6eb21152a0aa24bd432d2869e8a5ced4d2ae4a5dd5791ccc50a3e92a7a295762e6add4c734593d4953727)
(br 169
(k 7 17 0x6599ab12b4a8a9693a42bf1494cd4a5253358aeca6adc47c32cbf4892e36552a56048faec6ca3f559086ccad252c6a8c7e4e49d254ae6655c505524bc7cef96aac968a8a45923244cd2d55b355a25a48b2495b356225a4cd2d56aac48ac5761632d4cd6e731334b5564155a136ad66855c9d2d5f843a9b2d4cd6e23f272af2d25a4accd769d0a8b24bf90a5a55c99d3e464964e8f)
(k 8 13 0x1034cd231425295272c9428552669b3270bb142b183a4a2eddf212ae50e4248c27eab2529f2b99850656d925652a864eab12399a06364a193a749ea0e4ce4a27646162bb2fe4e8f16249e0a43a9a49d1e48d2b2869193db6c84a493d4ad4258e3f270aad9c58dec9f92a869ea573355895d5d030d955a9b2713e95a9b334edf499a4a41e424ac3bd262ff752aa8b39687211638f95795cb427e4a95ccd562a4e5266659765fc852d478b4cb5332062d2b14be672547d3b6f))))
(br 102
(k 8 15 0xaacb490a46aca8acb2a2b3ac228e4f3b058b2e42919df4f0e65598e15555cece913b53526ef8d8b0d654553e474316e538a74199658c53ced261dcbf12a81a0c8b16e93162cb13b49c6c53d3b568b772ac673a989da645294e8b2464ba8cb1ab29da4d8e2da8749d3b1a258979a8d8c3895748d3225b5953d3b568d12c69b55083389d22826d2a28356b25563254728f910e6ac8ada0db53b1f242918939278fdf44ee424fe3f53558a0aa71f4e92727721151566aaa1c8d8f3d2ae2c60653e669388f8fb2d0fa74c9d330b196a6673a996d584e92c3431610cbb0d0d6273a28abc0d2d4ccab9578194f99a4f61041d8e0699a4f7d1579691f938e999d4c529d2a1d15562c2a0c0c96a4f1f17d93a8a366665156f96d9d3b2b)
(br 157
(k 8 15 0xd1156b52ec2d5624c956bf23e9eb1cb19ca1a773958ab2ecd38d87328d8e4ae8a910bbb4979546aab0a860c92edca5a9456cd9d6f51e922848da446ca7441e36818cb99aa4556c2c0b944fad64a3a5a113d5d9b4a7a7b33909535855b142b49d3491732ad4e5fab671c953d93896d4c2765b6f16728702285774595a6c68a8eaaac2344589a36928eaad868659d6f51e9215a4d942d9091c0ac2a91626891b48942b59295b16a6cc94b4d253d9394753c51ce5bad0c63cf6422eb695244a9575115651c9c5d6d2aacfc394ae18f47396eb218f8ab5555106cdcea671c9d032ae2ac9db797571cb4b3a5ab9d1656a5)
(k 8 14 0x34428656679a2b7095a8caba9a36b523e95aec5d85493ae33652d5268e2d656bf0ab8f97ec717e073b9946b1c7d56364b19ca5ce57591627d11e4ad56a9106519b2a4afea62acbb364a1177498d851a842ad42a72fc28d571f63a448fa5a6c851c7cd92860a18e772848fb650e28d074952b1b36146c51b1c5fb8cea4953d17656975526c71f25a2b63e3e9432b5592b2fc8fb1cb54ca947286b23d2b6c92b9685289d2ae9f2529e71cf4639764b593070d9408cf4e9572b50a6c639762ece9a48cf2fc50a44749429b9586598e15767285764b499a3c1c72ac74317664ac68da4f491d2b38bf439433a4a1558bf4ccad4b45))))))
(br 150
(br 158
(br 169
(k 8 15 0xbb11254ab4c912b6d14b5d5542a442b26ea147c5ac77552d04c489d429322955a5264aa119e558bba4b44485422a490a85512c54b45282c4ab2324ed0bb47943173bd362756d1638956456a3c2c55f59e5672d0d5528aa152cec5d50a528c951d555b642509a228650963713722dcb1654a3af6e32111ea1d468a242a8a94b8aa2c93b676162492af992a551acae447851c6aae639599989da94818a2a154a294b71fd5a8915a26d12c913b639565c68aa9282b6ae2aaae64214ac71435596e851762ad1e52c945b98e991363991e5593aad508b915795a3e990c755e76a2ab389242ada89450ba56a24a12e4b69722fe8b71544529575468b492ae2a64a55d5b5958b5c778d1449ee54442aaf212c5ae486aa48c5555a51cd7c4c8686484b6d05511a258d663ecd)
(br 162
(k 8 14 0x13ac30bd4293a54ae4b2b3427ca72ddae6199a5d455a1525296abe254a2144d99a8912544a95922f428d7a85199dca95720d4aa976d71aeaaae3430d744a47770a230a9d53212d2d8895c24a912e65a146194a71c4949213894c9795a64a13292b5c5950a92ae44ca4a50d254293ac3b8842a4b711715b6be32c71216af8990a845292b39762908e32e452b944a9426114aa92e8892946b94aa9ba95917266dc42e4a5bac842292a4f9212757638cb923dcbb1388d750c93e5c4ea3c5493abb2964a2576952472ec454a2e1526525657714cac45e972335621ae5dae50a25e95a4f6b50cb9d5f122e4c32ce5aeaf2b0c36bc9d3351)
(br 113
(k 7 11 0xb951c548a556d042e6d6afa8ed109d1e5494295aa1142a09474ad2561d8ca09a2509362c4a1618a398cd15557216c50962a8d5cc70b195a8d4b3b15a2b542a084952bc5a949b9d863a84b16189d2a2852a573591722b55221495095a1ca34293aa56898914aada895728d62624852b54327)
(br 99
(k 8 13 0x2128face23c54de56738d04b6899b5eee59ca3de6772127693d4427d4aaab4432e12247775b491d8dae197174867693a84594a5a09a250899a464cd2350b5eee17752c855134452a86da5cd8348d51344a1939411cb51157b9b0691a66a1346b399276669274ecb4b0d0919272b342ad522a53292864aa6ea665092a55a41a08e5624294e58fab4614e556d06a25056b51caba137714b6d17faf8d7ab957a3cee425b455d6465acf092ce99b0c4d946b914a8b94790ced275088514a5cc95a38b)
(k 8 16 0x2945ddb434ada52d8cabad3592be508ad5d68268c2452936509a2588a5a8c9c1a56d565ae3453626e124cc54c8495d44a13454b3b14184884b24a59dac6285412c551acb0c90aa2a09414c9525556268b34a39650c238a14a1a9682509a2284d114a50962a8b5eee1475f55cb1282a134551938b2b94a5b6842da571345650d142952a516250b9555ac93b564aca76c8a84565ca5664a5295952569c888fb94b4c9555b8ac4336d2848ad548b1a129da14328ea72ada99146b1a77253092714a42c253b2d6cd1535938925394a23628514a991772550d0452895a8c9b2ed0ad111e23cbb3894a4ec713450a67d691caaad5f123941c4d142a955556d44569412aeaddacbad1e12b686195aa5325479dc8716b9)))))
(br 149
(br 169
(br 102
(k 6 10 0x4ed4551d4d28eab87121458a66d624f6ba69f4ba8cba3a9b1f16222eb8d1533b58ababa9ad7322296762dca326cab32edaa2d0c58ad62e4aba1a9b55)
(k 8 16 0x12115a4ca5428c92a857a4c92128d566cd635b9cc5b921559f45d89958d6e8715724b9f1cd635190e226422842ed97a38b1abe2c51a42589cc2f68e872cf63a28b12045f89751b2458bb67659d1f55492a86b2b929250cc8d0432eb349848a150ca722e59d17cf9cc5d525b3899a39512c521abe2c486ae59e868714258d8e8a62c45eea4cabf6717568d542c6aeb3d0c5d9252654e55a8676a5141baa9a424604b1a2a948714a4391d1fb395129ad114ab13e9672c451963255ad4d50c9c57e76849512c4d193855c24b92ceafceeaa424589a3273e90951e860e64e972a321c9d8ab93ac52150a6c4c87f25d622645694ec92dc535a657d274dac4e625c732ec4bab29097e8b5c839b4c7b97e8b17e9b4e967564a6bdc92a9ad891f2f95b2114a5ba1c45a8691afc225da64a46acac556d7))
(br 162
(br 164
(k 5 7 0x55e2f711724a946265625fdac849b240893e04493656359)
(br 170
(k 6 9 0xd08cfacc84a387bdbd47ac95990ac4b48893b4c5a662ae0ebaac6b3813725af2ac494760d33511325e9512c572559c62ace32648a35ccd2e72f71)
(k 8 14 0x5356355caba9a7d362b5aae5c6ea0cba0ae3972ee9b67132225562ec894e8ab2ed72266ab274b22af6b534e651d2755d4ed731255d321776760e9aa1163b7ace5c6af432c659cd7173211435c9366bdc4a12c72e5cd5b1624eda427454ac6b2a3d9f0235c649811565fe0eb2a3d9d435d8c0d9ca1159b3887509cd43162a752c94c08a1164a71cce3ac871aa26cd9cd7286822c58154712485412c5692ce41d6bade078a59cd72af212b2b4a8581071acac45d967c0d472a0b29d364d7081448e2b39aea1d44a0903812a2c0ac44a90e58a854a2d2b72e7590895b97e58936564e5285866bdae9b9d171546ae59686504a19c73a16f90d5f12242a5162bdba883ad658f165adaf4117a1c46bf654a0bf6b50f03512865c99f7117ab12d6a1a85336d)))
(br 113
(k 7 12 0x6599ead2fcb18e65250eb7147344d35197e43881146c93b5479d9255b4a3a775510b49acae451941162b9ac8d12c4bad9c68963551465f9634328676a5356399162fca6ac4a0d9ec6142979d94d2dcb5a9b6751c2c63e3e942b3d5eb2c316351d578f8a6d44d12c4fa5053f5d5572b34db38ad277575354327)
(br 78
(k 7 12 0x1c4a1266612124cd9a34e777f16d668a56b9b117e762fcf784da421d9a9da8c9da7ea694d4eea2a4c9ca38cd14471a09915b549a89a2509621d4b529493e15251429fa876dccae45c68e49682a49916692552572525ae5254154454586b9266d7266cdb19592e4a3943a0b3450b5eda2fe3b99ed92927f5a557848a1da4b499ed914a4dad42fe8ea355e776f)
(br 85
(k 8 13 0x534b3aaa50cfd332db431a148d0e4b8bf6b941668d72829fb36da55d412af492af3f8495f2bf494fc19b634fd575bd364e117b1abf411868499b3f17e25d1755d863659a395af4d212619af49ac8c49c451c9440a14346b34d26455f42a8ec49f943ab97ca1a0617cbf51ab6778b266a4842933506ce8baaf5961899a8359287636694126763565ae2d2abd0c5fd26121c485176529a325264a8943ab97c285436c9465ad8cac9024959252ab6776f)
(k 8 15 0x27c595925f9a22150928eb2db59a344cd2feb22c6d1a0cbf9385f92e5f27e68ec4b8ab676a3052943595a90a10e6f48cbf518ed1fcb6a3e50ac52ec30851fd465488752951505912829fa776d55458d25325fcb15954214b6d20c5fadd2ed310e28592619624faecaf8de5f92e344928d6aa424afcee860de4192ec350a6c65c4ce45252b68e9f9b52d2abd968627f672ca72c7cd7146a19386bab4b39426bc941a797a695b55ac997206ad1652d63e50cfc668bb6bd0edb990ada399f5a557a1a7ea499f28cb54cec654509282a3b34a3b5eda4fc56d1d331627689349ac9432aeba9325f58cb3a866bab6776f))))))
(br 143
(br 147
(k 7 12 0x7759c47847ab50ec710e58ae4b48c320c735c81434bb9b0c7363a2cb98a5c6cb961aec56ae662ec646cc761aac4fc92e657256cbf176ab63a8c55d5a1cb4b5453fb2a9a2a264d8c5aab6b2534baaf68ee317e16f4b5cc4aafd1617b47324a59065fab5462cea4d2cbf28f735d8ad324a4d8c58b5d5753)
(br 107
(k 7 11 0x1c4acd041c6daacd441336da5ab297a844b9062daace649099a5fdbd165dae4a0aa252c35bf8a0dbcc22df43b48a1c85575caacac8c2a89410ab52d44e22554258a7418e5ca5c4495aab909515059a535492e49d176a6a92ab5899f4856b2837513a55ddd635f858d8e932ec4c99aaba58b89574b32a4955741526b353)
(br 102
(k 7 11 0xbad04b2b25551465caa74709e2f2ad6896254ca755ea3632f2b48a9d2d3f9094b51d6259459533472ca4cd2ea21874b54cb2b24e52a68d97347a0db428c8b56aaaa393a14b536fe58d4667ab55555856aac5ab16835c98b2d6aba0ca3dd6a759)
(k 8 13 0x38d530fa5c88352b245c9922e5075518ea98835cd1c5592617b2312a8910249b2d0e28c95399251a3555c921525555054aad2c628c95398835254a5c9536854920d0ebb05cd1d0652d92224811c44a94b412855a52d762d2655b58328ea5dc43669651a8451dc6b7a36b12ce2f57e5be9751b1b0cb1b6a38f3238cabc58a0e54b1dfd69b78c90a768ae6bb2daaaa92ada98abab4bb0b13a8b5418b556b8c6497623ca529691a8d5ac7051ab4b4aeede16aad71a74a6949649062c43510e63a8ccf568ad5cc9fc1d76ab6185dc9440942589d491979504713455144941546ca8510a5964a52a7456aa44197630cab56ad57359))))
(br 164
(k 8 17 0x2e50930c30ca558de484a3d5507baa94747856562c0ae25650968e0c1cd72849ecacd06b69b11e14669a362c6a727514a3c26ce3168daa72742545ada9c58a1251d86cb15393a8a2ecad17656ac5026892756682bf30a4d95a2acb92dc2fe8a52a744d95a5fd4d62a0b5c2fe362eede2cf5f5054d17ec714b59ebe2b682a6b8e4e2e4125736fac8a5dbdae0f728f021dab9b8a8435eeeb88e5366b24e8922ece52e932b15468b0705fc1e361776f54ce384844936a12c507162e3a29256bd0c204a9a864a295532e6b25468a52d09317592a3456192548d41545aeef)
(br 161
(k 8 13 0x1af6d0cf2f6d6a6d1461849dfd6928d8e2d256b5cb7ced56224d75b53b5c973312bc9465cdc555a2bbc5c90a4a94755eaa26cc32e6762e555324e5a2b8c639c6176ef38d4a3bce35c8bf2c4e30bf83d8d8614ec72d56328f6d18e5bd26ef668c93946194a77aee8b1b2aeafa8e1265c60f6d668ef6b8bb1475539461973712aa6bbbc5c93e30dcae3a2c8c1ef81a0b061627d5389f484539c6b7b177917621cbf28efeb1d054a2ae4bf16c714babb8c55efeb4dbcb3d4e125956928e5ccd12b51e1ef414d858a95475395f5fced7259cef51cc59c656d5cb8943092965fd8d862c42aefe729415caa6ad11e31d3a4bd56a9a6c664bd506dea9afdae294b92ecd73942febea9d54a11ca6be04548b75c876ae4a9274e230c8926d43711caaaad2b885dae4a5978d77b971abac68b25)
(br 146
(br 107
(k 7 12 0x28aa9aa49991e55838a6ea629e8aa5156566a6ad0eab91721734754c5493b4538dc452e423c8b9439213dd2f18e6740cee5654549c4f1ed36564bd13b5756a843991e28491aa58e2a5561c4a14e887194772fc5493aad5c8ad15a4da1cadafea74114d558b92d29db789d12e25ca92770a771524b93b0726c7ba46bfa28a2dc4a2a9a99a4f6917e56d66a6b1)
(br 147
(k 6 11 0xc730c5d95abf28aa71c64d94e5fb1638ca72fd1e514bf11e4386b4d94aa7b3d042fca0a9c35a6ece3254747b44aea9a27d45536d251553acac4529536647b147074d90756d4ea1)
(br 97
(k 7 12 0x529e45156a5699228d4a891093a8a69a4832dd12b914a568bd274acd1d45b89c42e49e42545ab8a52e49d197028130231864cecc88e7594783b50e5197f3b52d47b3d046047d2e4a52767655d8b2aee3ac8bba2ac4b18a39d8a34868a2835b4d85a94663a3c9d2ac439474577851d1596a1)
(br 92
(k 7 14 0xa6a8eada8c319a252aaae3052d06b69b1927689d52a8ea715abf14690962176529dc5d9063e91e8926d07539212c463604a5555c6193412c6b651cc911ebb5fd14aba8e25f47538a725f5b4d92f51d7f0911666545678b1408a123d3614b331a34741d4e2ae5f1dd7f0c6c094b79102589f4409a258d55c6162810b13e9212c6aae32a6a3a9697a6c2c68e97a9eb62d57f59)
(k 8 13 0x1a2bd0fa27d0ea9276a3a96688e221c7340ab49d1474994665864ced4753a842fcf63b4a2b2432cbf8bace83d6706302689776723c56976a1a08bb3455517e679a26b1627d5383591ead1069d0f6a184a6c659692a7599088f316a9d9e8227da228f5d1c6a9d542b5c64eaa759588c72ac5da0542344a152c9dabe5ed1e1217664a8f670895d993211038120ea108941d7664ac44f90716250b2d762c592730bb3264258947c0ddc4094258a9e8aa5)))))
(k 8 12 0xa3b0c71aacabb3271ae4a3aaea5dbc2950e5f85fd04a1c09815896db8d14b68a3ae4cd254a5ac8b9ad74752e8b2113bb68cd0bda3a9ac3b18e5186bba2c6c429ca638c91cb99718a32c6a6d4569c5a362e6bba2c9c72a764ed3646c698c93ee2d7914669d9d9a28eb1d153b296a3a2e5c647595c84867ead2b290a469f1219fb24a29635cd1d86394649cac72b5635a471a8b5919231dcab1d464e296c718eb95bc3dc95509a15356956562a88b990d15af5b18e1ec5febca75b63652821642a8a968a11651b1c48eb2ab162ca8b152d159a3065ec6c9ddb563133559c691d642850624d3e485671a7595dd158631c63d1491aadaf55)))))))
(br 146
(br 147
(br 160
(br 90
(k 7 14 0x184d9395215144ec8547d22294c26c9ca295599089b2fc9f58c50caed24ed573668a3928a2acbd27d225c84e9fcab515862acb74d96723ce947d4a1d31a285ca5f6424ed5715aa3c7eea364a1a29542ad225c93647d4aa9)
(k 8 14 0x2fa8b34cacb1655efaab38c38d16c717353d1669d4c6994628d56639c62f28b34ea61939723ebb13b810b75c92238eb238f02251226b8915c94a8d1366b8cf48a9ed2a9056936bf8d8bcafb67284d718e718a154e043690b690bf6b8a32a5438db18ab28dee1a35917e9129448e345198e5f8a12056e54e0430cbf48ab3694eb643272a23e6313ebb0a28b9528f5c95f1875718f67c08b3e5dad28f812be34ece8f2a52210a30cef574eca9a86b2e51866048f2ed722ecc7548d75298b6485bb4ca330c519873b19e6498e2758773508a738c619934f186d7ab86b46c95dccc32beb0d1d7a5cce346cf704aaca75b345))
(br 104
(k 6 12 0x2fd5651a7aa3c7c8daa76717e3267aa3a3c4ed2f51d4e54e9e4da56a114743840aac9f4894a2848f4db643b90a5096721458a851fae852ac4bf6ca74a58b7b4ab2b5)
(br 176
(k 8 13 0x21c9594eb916e9b20e4d94e51d7f791365f8bd5395f958a74acd7670b72955627c7520d462dcc74d8a2b2547396f21635fd3661b24e528b2bb39f44593e4d88d26c9d294c216e5d9373308b529565bd4c830bf4eb0d0214a5dced6517757388558e62ad3a4fb644e93e772f562d713e649ae3245493e569aea55667a13e2c6bed729c7b9634f998e56368a38c5eafd8b2a6d7a3a3c61b323d852b2563838bdaca4f8e64b31abfac7831164d9fcb1da5ae26cbfac73351547a7864e357f2e76329f47538c30843649d58946bb10279087849b2a2a9656a1)
(br 88
(k 7 12 0x15f1b2aba9636557afae74528a2ff433d1c6a9d7452dc68d933a99572af4b28f73a28aed167a4ce9b790cec29755a91b38c71aa78d6c8ab38d1bae897aa74b25ea9dcc2fd7664d7e8b4911b3e9225296a9e8b52de9a35c4ef0e8db26ba13a54b5c6cb62c92a6a6cae8b693025c9563648f47dc65ccc09dc274b53bd245ccef5713a5aa84c3b668a2e73b47c5aa84b1b66a759)
(br 80
(k 7 12 0xa98c31ee915598e4f572bb0d3a29799eaba4ec61d1d33acad28f0b7639e45aaba1868b34e8a45e7aa5079729b2244d9ae8aedf57352c4f6bb898484da5646ccf9b1f517b48cdb5ce55fd47bc8b4d1553ace84638aca6c28eba6ca42912364ec257630c9f3c8b4b2a912a75928f09478ab31d4b910c32acb94ee5646cb2ae4c7a382a6faab2e4c7998e52e6b4cac69a6661b5ca7d1e8b81)
(k 8 14 0xadcec317575c98f5f17263d1cab9b276a8e5bd34639c617b47a9d74a38c72e7322eb3b51dc64cd47a9d64606b6ae8d3ab9b222cd339696302bd36557af8c92945c98652af45ed5cd9b9d14848fa5291f366b22e4ad2d69a30cd955e8a30ca338d2b0d9529062ddc65194b57d7361d1c5f5565c8d763ccc518b5a484eb0eae6cd1702812121a6ba5a8236c32fd5a5296a69a4852c24b514b4916b573b851aa4b514a54cf46194a5ad1e3e2ac9f28c5597e9d2a4ad0c32b6baa56c8a92e4b519ead28aa51c6424e5428812d4ef5717e28ca5a2a9a324a5aeaf4aca7a53559a3c7e4263d593b48d9c6a54ac5ea566352b5d9af4513a5c98e35e8b3309d28cad6196551549529495ed1f0291))))))
(br 162
(br 82
(br 160
(k 7 11 0x3a48728c24c67ba8e0dd51669c842f4ee276d25c946f72aa439ee74c6c7490e5188b34e422e420596bb2dc2babebd7b8f73a636732368193a2fd22548c91928517e912a6428d12f4ecbd21d0a324bb31c9dafd2263461172895a93aa7)
(br 176
(k 6 10 0x91b246bd8d473065eaaf55155908bd2edee23d0e2052151921275627323628cd39095984a349db424f7135d2122f4874293aa7)
(br 88
(k 7 13 0x4bc818912a4b5659b35f17956549488bb6c9475a84794e5f912912a4b5d88bb2fc9d364b52a7025d45da5f5f52e433b1ae95895a45ee17e69a44bb8d8aadd45dd7ca9c1e42872367b94941e9655d815a549566be244b5486ab17)
(k 8 16 0x4ed475244110ae913a6cd641ddd22d4bb2f5ee51d8d2367b9849d2257e2573351a4446caba2cd311669974f72fe2e1af573650e257534bd5614f475e87f29d8722cf734c74b1a6baec2a91a4ef12acb242f5a661d1ebe634acaa72b312acb24afa765ed1ee659ce9286bb093c39a6d7189566be41b269640ccb08d489025490726c73790c92c8e22f5724bef224ccbc69843035f8195fab8a9b2c93be91b5ccc3ca88130c9328e61b2eb2891023e8a944b66ab212d22aeb29e8ab978a7a0f5551d2b438852d4913a4489aea3a5687c0947554871ae55cd95d99295aacdba96606bf3b0308bb891c5225aaf642a1))))
(br 97
(k 8 17 0x1b2b52f42f692b9a06ab95757d73908e3712ce6bd84449b24ed04b89ca27592205aea3ac4508a15e96a3952b2b2a6b4290a4547589346c8ee2c5962834f81947b990745c6bd3c28d7b47e198c37ab2769579189d34d094f99945c58d2dae2249d1573b926b172851a14589947d275921cb5d29777a3a3c28ced236b12752252d3329775665ae48599207754ce56266a3a385c96a891469d11e4d93a1dc934080144ac5cb8111228d4255d473b442a25722aca32857a2af793424196e893656a174bd34c2f5493653b48c6c699b25accc9d9265eb9563551925c97a5a89116e89748712450e4849124299a867a137434ad4623c69c84489b33346d62bb)
(br 107
(k 8 16 0x192a914155af4bf292b90fe548bd40cd948ac45e979565a1588bd908b72fe8252d5f17a908e3711ee728f740ce5d895740ee290ac42f64634ebeb4d84659b281d046e36448d6303524c7970bd2fd262bea5ac49d69858b96462eb952e45fbdce5a18d324cb932c9f2f606664a5dd4d399e04648ed1233d3657a27aab5c8f73949d589435fa3c5594e5b8b70ef6126c5ec1cbfbc8c72fcb92dcbcb271a768ab2fcb72f5b2143c0ae2913942f5226cccc69c8563551260e950973492bb573655628e91aa491a8e9ea84a75e8931364797e9115da492b50eaee52a6afaaaa5c8419ce5ba9a64ea9733588d9243575256ebb)
(br 132
(k 7 9 0x226b2a92e44ad47cb94747976bd11e276852f57627a4edee51aeca3a3f42a10fa39431b2547cb8acb254747857e76a4a84b9a928f5d995aad8418cbb23d72c68c9286b9242bdbc9431f48f32e5d91ebd28651cc6aa97647ae5122453b71)
(k 8 16 0xa3589525ab2cbf266519425496a4acab6798e5fe0446d924fa3c1226cac59e23651ac4a9658a76386cac4a95f96b551472fcd95885493b59679214cd9224541499334faec5f98e679a60e53bac561a49792427d257673a57a1ca7baf4cf0a753dca95a8ed3ab91725653b3cd331cbf22e679a65ff0d3b1922fc5b1dd62b0d24a09da2c5415864664a8ebd318cf2c4bd09dac97a63a7c589235e98ee5332ba8b1698ed2c57a5fcac5e4a159ce95ed1f022acb12f4e517a63a7ca1a2eaba9ec917b474795b1c7430de558bea44b56796e214e55e85b9747197f7d2f6f233cb7c698448bb4106a9244e581881ab881a48913967615253b3c5ba6d0a5aa246997a34c772f52290ac6aa1434cd1b67dcc53d423bd5c5f88f29cbfa1cecc4961b99028dd2576b9)))))
(br 132
(br 158
(k 8 12 0xd2b3359524639c6a9d74beae6324cbac893a4d5c325c6a9d2c7194363da45495f5355657d4d51d8e2fb5f15347535721922f357576e743312bcaa4bea9693a9c8451e9662d5f57557ac95752e92286c927cc5acea1d8d8d4aed2d1256a3947bc89d2e4ac97e47b38a9485ae32464d2cabd1d1f6116e5754b28f6147853aec8f2955630d3a196539ad3b27c4fd5c4bae6afd74aec84a18a597da58e51cbb29572a1)
(br 149
(k 6 9 0x51cb9d64366875514fa494959555a1d8c9da8e59eca54d3b53d47ac84493b7d2b35f5ce9259eab5730eb3955ab9674be9e54c3deaeb7d94b7d5686204b2df4a52de9369)
(br 151
(k 7 11 0x192ad2ec67adc51ece6bafcabab25a55da189b5645ed868e62d5fa69575a692c7040ab4a931875225a247c53bbca1b1c9f5d94f50d4952aac2869ea3947a698d5e489a4ae42fc611c547b39ae1c6e256569524525777148836a931f2df4359da215ad12ed429d)
(br 161
(k 8 13 0x2e456994a70f7c5b32b7d5c548e35598ea9871d654717fc5adf5f54eba2f4a92e69a2e4549737915a5c8cb52a245654ad9aac845d8bf5594628d7a224ba8a3aed955230d5a525552aaa4dd45517e1096f54f135d528b3b135d5a452d246197e5dd953a5e45c9d4ae8a5aaa9a8990a444194e2a48d478c32dc5d95443aa48d448a6af454e92aad5c449b24ea455a32d6f20a43aacb4d4cb9a78a7e0c4e972914da842a4bd44af25c85cd9475274499792e593032d22fd8e67152569724ea6d222fcbb234ad0c244aa4b2ae45b8bfaeab29d38dc45693e2b56e51d7a2f4b7528a3b674251cc0d754d554a9d6571448638855ce64639738b32abfad25cdbcabd4eca2976517ea5aaca527d3ad1)
(k 8 13 0x5faacc327c2b5564f9862ecab30c51a7f42810ea24722509a2b894f1a247d5ec2285612fca32eb4bb298b57eaac918e2b57e5d8ad2ed7a6194f4f965584abdd4aba4251e2d929316f62d53c3853c7c62d2253d7d8e62d6154ece324ad15ac3abd6437aee5a5554f961564c09a2b0d56ea2b2ad1eea7aaf552b8285935d58464d5455716b0d66be554bb12250ab49fa4a9429d2651846a4ce334ca3142b9528b94f89334ca35e97156d8747)))))
(br 97
(k 8 14 0x2af3d157ba844ae4e345957729479594719c2e4a12a8e28b394d3a0d644145cdccabd04b0da6ea193415346389b5c9c7592d3617296169cec162e52d2aadd48b718e54f5564f4aa95972dd4b79c651cb738a2cd35c8ba9ca69ced47b0d3c2c6c2569365f96f159325aeb3aaf61a78ab8e5a5d3c72d6472d8e8225ca7d9c1cb59a4d5e5653ce52ba9d9ec0cb296553547a48e32fed2b890757d47a085556a83a5c5fd1cb712e5bacf43a78bb282c951c506fe2ed55b499ed91562b536e5122a397133eba72a74408914994a394b9a3ad6771b15928f4f08e64ceeea4ee361574f6994f2b232e7624258d84aba7dd56346db25653b2c69dd7cacd1c4793e5593623d634f72858c6cab2e458d8c5597263d645c98e8dced6a4154b4f4a32c41229b4ad6251b6428d2258b9450a9626d6251ad53b33)
(br 92
(k 8 16 0x5675a6360555159c091eaa8bd7bd5c9dab27bd2ca7c6c5e5692d35958959162630b1aca3cbb556e253ec3332aea5a36999432829e94fabc0c27741585ef4b29f1b2e68d91b27702b0cced2a913d4588f13ea6ac2812c247976c914b5cec3472eac6a7ab08895853d4289f54a96765d452e3452a8e6156f2ff1a7523e47a248f97a2a8e2c6842923b53a8cf26d1247d635528f4d28e4493bc68a52dd4758d84cc9c6325475c54d5a68651d5254ce35fcf69e214c09764794b3b1ee69917031171f1ca40d1f44de427ca59d8d350a3e57d4b40caba07c94488b34ce5bc9d469916285ca0ef3b47d0348ac6b321102a394128250da52152941394b2da472ad250def571ca594f7b4d2c27ca55e4ea295132125631e8733ac9415a5212ac4bd2121d025a444c86b2cf27e9eb5)
(br 107
(k 8 15 0xba91672dbe8649895d3da6ab12623da761276ad96f5dd59a1b1c116729a7414f432f0e1caabb7d0e9e2948f30e7923ea78a5afa2ce511ed39d9412f73bacd4c498ab31e8629eab698a192669cec9dd66a648c8f13b4ad5647b2c2a556478e55753abb7bd5c5f8b117e81a989daf4aeafd1e2ae932be9b63852d74aeb24c74ec0c27d26a19a64ed59a988f1caaeaecaeafdee23c64a745f93753136c781d2c648a52c5765b8bb2bab4aa4d939432cbbba9ca69dbd1e32c72aecb7055ba9ca69a3c2eab16c9ca73a98bd5d4d314258922e52565e89f4aeeab1aa6d91534994a918a55e96220d766496ea9558908d9486eeacdd49ed8ce5638569529b2acc714a24d62bb29a55add3b33)
(k 8 14 0x5fb64b50d1555935d16948863aadca2ec9131d52162916c849aad6b1b0f25d952508471aca15696a2d4ad33cbb1625aafcda31d6f2867340cb7ac2a311e5dd4ebf2114740cf76c89338cf740d525a9ca57e434b0972ae0e27cd133ca3aee9e57c971ee4ba0e6393eab6595f25c64926ab53ccc26e061424daecab8d828d56cb26e661231b40d333653a09b6cc0c6c8b1586bb1b30227ec258ccd522564fc0c509a22d2bba0c6ca497326c1d2a6d254eb3335a8c6aec46f36c6b244694747064e150a5a8a1c6855b36c6aec2f4bfbfb1aad4ac47ace74b26eb4115663aa7590e61a7535585d93e64a8f7522d8f3d146698c927d1e4acfa46cd350d8642a5)))))))
(br 144
(br 158
(br 162
(k 8 13 0x14710a249437296158c8c8ba8e51dae25d475754a51d4f61d5434ce541d2c35f628b8d75494f30d7e2c355167619af71a1d7c5c686a3852986bd2ae466257550efa14a6b98775246a1a8f61156e9aab2cb3852b5ca1d56be286d715da1d569e2bf755868f030c9396d6324d72566b9d39f1ae66e26a630e699d2bda39615ac5ed1eaa54d47a58d73945d561a1a2f551df47afd5c17b797495328f792a799ba85ed1ec25ad554af2a5e55125672ec491a8e49ea375be8afba474dacafd86e20a55ed1d71143af909396afb71cab8b1a69e8f4f2af830e5dbae2a3b3713730c9a19de3254747881edd8d324e551d4a3bd435d9951777136664a8f89b9a973b)
(br 157
(k 8 12 0x74b24639e4a38912e5928f15663972bb0a9ab55611e5da458e71973b08a95c8b919ac5b1ce3c2a14a99c638cf2186e35846bd4d1e5846b937535da54a1926a3863d1c93d6850b1cf2286b95db94388a32a5d224d0a57d5a55d172fca90c35d947435c93311fa8abaa3ab77555cba95ac4e2d8e085558856258e5cb5c17bbfdccbfb1b41baab4ae9172fd5abb2be5c9565497f2b1964d9265e589a1b96a662d3330630d89c5a676928619569335525ed693357f5f52ec2a5)
(br 167
(k 7 14 0x2874110a49d3465ae681c8c2aaab30c61dcca11555e9435747d03a195540d1f5f88faae81d0ca92e681a3ebfc5ae4568cfb5a9aa39479382f686e5214a690347d5b555c8851225cb945cd1c489735561b8c64a8e72aaa2bb431a691a4cb9a0665af629555aea668f123b9933658a55563eab6b8559c77347d034fcaa94aa911f40eaabf5c85cd559b53)
(br 147
(k 6 10 0xd8b94952945c9c65ad473a9ca29cbf528e34a8b931ce350dcca3972639571f08f8b852942c710a50ae4e3c28952955357)
(br 182
(k 7 11 0xc91121bcb724d5a1265bab542e5064923535e94d50a545699258972162932e7232ddca22e498bb55d4c5e9428f4a872d8449a3e50aac0c4f2624a197e8bab52250b1c30ae54ad723e65aae4a838ac2c72ac559a54acd)
(k 8 14 0x51d4b29abac7cba9cabd27ecb093aa95f51c72ecd0e395756c49325785619556bd5c23cab5e9925c88fa3cab152b94292a47c8f23eab28654ae4be97d2e68726ea7a552850d7b8f47c8baceafdcc6f5ada18ab49d5dca31cbed7cabd370b9f0c92e432573854289f3245c9572b5282ed5647d4ce34a8afd84afd36ab952e631c536aae3ab973093729af578f855d7d57959692bab4c7cf757cb9ad2a9abf57a18b4abee5157afa94abd567e2f4a6aeaaad5caf97aa699b73a3e2c2aed247d7a5a54bb98aaa8e97534ad889a1b96ae18f4728ea5d4c55aa66391751d7a5a54373155a9c7c63a66a58c7a38a5296931565dd0ea654cc7a6d5daf77))))))
(br 149
(br 162
(br 170
(k 7 10 0x2858333cbd17a33d02559c45590e6797a17ad91566797a89e2a1443956678ab33e066c97133eae30ca1ae57b7510255b6a2f5996071a2f467aac5eae6a2e90cfb5ae219ed92c6b2334d7294835d65f61)
(k 8 14 0x30ab090331dc4428c3296062d4b1658a550a1c658e950a0636503284be97aac30f3a51c61dc6c2b6af46d702c682f7176b048992bd366ea2a7036756f3a59ce935d3b29ad91d26bb2c769b2a1c29753365fe754d29b8b2eaa6a0ed70e2a6a86db4118dc5907634ba906edad96762d43030ed6bd40f16a1d442edae59d4361ac4c5957a18a3af503b3e873a0c367daca528669aecc5907032ded090683b2f0a33cbd176818bdce9c4508c36597a81d345aeb633ea6a6e26db7d1cada9b760dda60f1a51d6f56ca68c4a6a77b7362a6b3583c29533065ea9b971cada975589b2c6e045edac2a6b12f4baaddae849361a672d5d86bbce94735264b1a72e045edac32b0666a945373a5bd27c1aeec22de1a74d3ee2c296b6a9981294bbabb5ca150edb73))
(k 8 16 0x15b2fb595444eea2294b5acaac4a94a5aab2a8d4c256ea4ed4b6105cd7e8e153579f9b757c449536ce046ce2e8640d8333ca0a86ab0ab6bd4c636eab09428fae461b8eb254c54d416bdd47291a679032f57230dc6a9ab6da2075f33ca19435af16b78cfb094218656d856f5e8ad5be3eabae435e86ab9592f90355e5e47c8d3946496ecf56aac0e95caf4cb3670e6842adae5cdd56bb7a675317e2143e943612068fab57250d4151d86e3a7d54728d7aa8afaaa6a489286fab0d6493bb4b7558e52d5552e658a84bd15558d5d3b5c85fa44aa957ba906b91caa8969556ea49c93d054741b0dc61335bb5ccd4eea74d))
(br 143
(br 170
(k 7 11 0x106870daba906c3106d72a6ad9536695b54daf6d19a5c95b618a9dd5af59156528e32cf6f2ad8654cab668a9aadae0ab2a73a8532f75534649065e551a19c6ad5cd3c2acbfbb86d618e32fc32d86ad418c320ca68c320d0756db59a2eecd29a31cbfbaae432e9abab0eb26dc2aea6cd2b2c315756a9a18759baae69f3f2b2a79591565dd3d722e5af2f)
(k 8 13 0x2b435d27a98ada7dd45be9e24ca55aea6ad8a7dd5db6d051e76a5656ea31d535bcbd2a57dc897753d272deadcef0a35c6c9625edd4669cabc8b7388792457aadb6d44b68b7a94a9ba947938b89776d9f98550c5bd4a54dd676254a52d5db592da30cb9ac8e566a9e2eaad394bb33465cbbb6b5cb59da2ed6f4fa08c72acd7334b99795951caca8f8b1da2e68eacdd6762ecb59da2ed6f414ed4793d3463956669ae674bfb1b851ae294b566db435eea5ad668230a8528e624ad20a94a3ad417bb9a83536ba8f759d8c935cbacec71d1e4f5d))
(br 161
(br 113
(k 7 12 0x27d536596e63d5d470ab2a59629ca96396e5fd0432cc72ff173f1966397e31cb533c5199e6d4dcec13f95b896f55ccad3eaaa39477294d514e529a366b3559f8aad642b6aaa6d3e82324e551e76c305396ea3af69eac955162a8b245ea76e5a2a9ab9)
(k 8 14 0x67d7b416bdb4ab9955a5536b8366aac719f616197359186156bd2ecb0b0ccdaaa9aaed3c6b8c3498d708352aedb21168d946c32e5421b2a5146c31cab8ae57a394bb187559fd14a694d5745555648ea65cb5eda1962a6ab6b8ab618539ae5fde5515cd555d5369e147529535ad74a3d36761cb6d554b88bd72995aaed4bbadeab953a7a7e97a77791aeb8bb4abafa4eee6aad468ae9176638d7a2a1246cc75159a618b0af258d55451926388b4258773508aaab4a128acd2aaa2a94459565db5db22aaaca9f414feae334b92fcc71926397e931ae5154a5caec545ae3257f52972ab0d75c72a586d25cb0e76ef))
(k 8 14 0x3655715159ebaa0b5c35eaa334c3536c25854d3655704f244d332cd9aab0cb99f9552e4366aac3a0d64a08a6b667f272a6ab8bb2f50a748a3a2f57619ae0bd5297261d1d4bb388da8ec32a65cb5eb60a752af4699862f557adac2d72e6396c2bb93861d7c51f02abd9c66972618bd55dcb5b0eeca946365572a661a14acd84e9528d955d9b559fd146b95f5357614a6b8a12debd5c852aed4761d145e8932b5866bd554da08b0adea9d7455aa66695961d54498b9acd36662b34d29aac99b552e25d866d4eab459f8e935d2f4cc618a6b0e7e99955534555932f4cee6a11c6536829fa66d90c3416da46ce3ae8c3a6cec2e54bb99c699855cfd3b61d5ddf4f)))))
(br 158
(br 132
(br 149
(k 8 14 0xb39fca32d72722e5fa864e9435589971da447d4335eaeaca922e4c58cba1b8ed2aa8d74bd672d7272eb69a0a4454a82214e227456b8cb5a7e6bb38bf2a5416b8b3d14baae75719638a8369a193f197455a442a7665a0667d5eab612ae3975a9f8b914a5da7eab2af538f865d7d6928b73b38e32af732b2b5da68613b6b6b4bb6b8aba3eb91579da8255ebee31928fa8232ebeabaad444295f1c7754a91f18bb4d0d67b28baa931f165b4d0d4a2af4354c5bb8c65aaeaad1172719b1388b491bb124eb4a8b890abb4d04d14289fded5728652aab690cb38969429fcaad1430eb2548ab30e86a3b09530a28ba86b916e61b8c52aad322aa52b8c9d2ad5aa1)
(br 147
(k 7 14 0xc5cec52d24595b9c49331f14f2fc6ba3f7d5596517a8f952e507154a14a55c856586d729cbf6398b59c8f11eb3a95c74117ebc8e3b38611c51e14454985af6111e5f4c78f8b92acc75e93b4be92615a75f4e3586af5112a2b54a28cd338efe59d1fb18e362d1fa3b445c98e1af6102a852b76a1a389264ad14e6bd86ce38cb59ccd3729652d7413469aa1)
(k 8 15 0xc9286e5142aea8ad728eaa856b8cab4c8d754856aa5435c9921c4c5aac1c52e5d55753152e3ae8bfdecbfa8f57276a3a58c92865fae6d2296b48bea9693752fa5c95d1345494a4ed94e2294bd24e24aa855a949d2e6d2a4a643251e566d63254aaa85fa9452a6455a1472aaaadae8b938e96294e32ac9d17eb9b4d0522394bb15341969c597d2e4bb892caa4b12990aba955a1cc8f2acb9428a5abb8923533a1132554d7a695556851ab6ba2acb9a5885264b2d36d341508c5ab54d2977517f55547ababaa5e2462e7eaeaaf591b76858bc4b62a6aeb69297496893b0954cb2a678c79d94fa0ab2a697f5053b5374ee30b9ab5755371a282abbf94db1e2c1573f53f1621448a944eb9506a4957baaab7d152ac85cd071a63576634ad648975cd4b729ae2ac4192e55df54bb1d4ea31f)))
(k 7 9 0xb1529af450c79da8b3313a618e517facd467f1f192b1aaa58ac229e7bd444893a6249972d15ae57439533afa7e2c4b5a8751a7d1587231614e88f97b512a5562838512359575512a58e28e4e8a172d84b12e69d959abd468b27))
(br 132
(br 162
(k 8 16 0x2e6a4c6cb3971979552be566af7191d0cb492329369429234c8b3e74acb0a852640d92ca94bbb38d71a1a9d9f0a2cf972eeda4eccb366ab752ce2e4c34c899146732e57a28d9f6ba0899041e0912bd33ca1acf3f1695cece48d73a1a946b973a1aecb39235ce862e7435de14b2afa35ed2b9d245e99e2d2999f9776d3062afb96254910e5599f7dba84c99f6b51ecf55a88b5a7e5d96b35d9cb3ad62554a5da84b58c35db5c5597a2f5ee5ad4f5bf062eeeaacc8c2854a59d47b58a12cf435ddcc277432849dd9d4a9f9414ed762fd8332a5e94af7b58bda3da45bf0658eea2d64ae56ce59d6f51eb355b09175bd3f51c5eb065ad3f5fab27d157cb8bf566d65db5cb7aaeb4ae743176b68bb5cec367172549322e5125f589a88996cd56e32b)
(br 164
(k 8 16 0x2b2a597f5d1655755542951048d460b6d1cb5d2de8daaf555695d554b8adaa8d953231cd160ca09a3671a2bf5669b3f28e57451d9683272baaa955bf947565655748daa7552e6ea51d59a6cec5d98e55ade214adbe899c28edb68c746d6fae9713469b2f0d72ed565ca364ed2fb793ba984895a2acbf9dc7ca396154eaf2371d0ca88d1aa955528912eeca2ed675654b9da36236852965eef32aba9274fd512b2e5b2917545691a2a8ad36b2d34312a7bd5eab2b)
(k 8 15 0x64451aa65be5e9de145feea5d4a5ce8e5635672d75b19a93dff0b5d10653d7151cd74c9274eeea2649da170a1c4a91324294b5d4173b652ce9d8bb97885177652573b4d14727f6b4bf7a2b54735ade5bd2728e5d9d6ea54456aeb5d13b4d728ad264ed5352a67499536cb6d05fa650e56d8655e9e2b45fb06992af7591852a6459ebb759dd54c590e2b586978ad2ed559da9eef1672a695ba99d215755ad61167bfad64fec2e5b298b5f451d5f71e34d919654ce36cd8c28dc654ec76b22ebd94653db228c71956d99fd86ab2b1de1465fb1e3e2df1f979651516cd565659463adea99c75d18eabd564743)))
(k 8 14 0x5ea954759ca3d5452986bb0bb529d34915f3a59230d77431dea7a872f292a18bae0571aa9497782eea2a5176c33a474d0e3733077a94595de99b0e9241cefa78aad84b11cad715521cb745a7e72b0ccda1c8c2f4bf2c5ae14a67564bf1a661a67675dc9c28aa530ecea4a86978244e52a4d953d6152cec3654a61d246cad299d0e363354f17629d9a61cec5e97e5d872a945554a5bd3d59618ad56456db4a9d3d9b3f8f85e97e61d1461b1d531ca4e85fab3636cd8461d3c4185296eacb1d86518e514a5ed1c5d956d7a9c7e4f41)))))))))
(br 129
(br 154
(br 142
(br 152
(k 8 13 0x29f7d2a34b11e28d9231d4b2339c586faa5d1c2b56252d935317258865ac49f48c63b9cc354d0f95063d3e4638e96aacec122cb4aefa15351486aa46ee631ce3a5b3ca8a42366ea395510d6c21b2b52a64a2a455ea2cd10e4d95248b645897252c84e21c4a526c53ea29faae9594ecd0da31ea266a449794b5cd55a7c84b556aac5e4b11234f6f651aae63d44ab9466392352cea4a94b75668518abab98f51548bc963755a8a4aab8107a31db12b59b512c646ee653e4638cc7a5dd5b299)
(br 176
(k 7 12 0x5542d5ee19b5158c8cbc9aeaacec24d7d5cd5fbc9aeaad1c1ce5348c6197357598cf2a4b5aa866952b113ea76bcac4ed9e51ccf4ce565f5393945cad5c743133589729c93954847ac56b250b9a89575a46bd45622aea3ac6422e49972943166a1aacb931d533d)
(br 168
(k 7 11 0x4ef5e8f5e4d714531ef26bd3c5598e71d544c9525cc66e4456d25662deab2e4e3aa9492e5af2b0cb18ea3a5fa74c8a998699ca8b9ded9e2ae99292ad14e63949ab92f31d0e91246ab92f54d0ed92a5571f2a6559c62e4491567197271c483d3645598ea923e47aa65c98ecd27618a92e54c8b91565cdbce331cb9d4eea0e2d917e30ccf4798e912a431db254dd4a98715bd535597263b355b3d)
(k 8 15 0x38d2b47d2507299b5351e3ea1a4b7919a0fe4da65b3490ea6cd6418ea9b3447eca76ad6d29c859644a1a4a5bcc78fde4bc91f6cd2702910cf172e3a18abe246c9525cdd4489521e4a9ba8c33699aad9ec84c2ada9e89ed4cafaa74351496a8b4fbc96d0bfa19c67223ca1d4c5ab8d45ac88fda5394b56f25ae30a1d9579afade97c6c4ca7345a49330d7a5aa76952559236a98ab7295348ce4256d2265ca33cf32d2b215b6f54ed2cd2d24b692ac9439cad72251d592369da8e2ae3f49132568adb4ab32b04ee936f5f556526372515fbc8cd52e92acd0f021d45cb3d3b1ca6c8d467a76566eb9d2869e8d9ac93db49c4ab9595a5b25a56b2519e525696696996ab435e4a2ae3e2ad3ba1ce7420872e5c74315338cab2e6ea54ce32acb956cf642b1))))
(br 143
(br 97
(k 8 12 0x814854129abbb5c525b2ab98ed08c7a8d8c2e4ab28e7bb595365847ad8b995d3c3a525535925556348a725be5759177a0a4225d0e236b12b68da4cada369d828a8d8c95d3c28d3a6ccc5322c448a7295b64296569ca755653c7d24ca9d659e710b91eee63588f2c73765a36263a5122569b53d5594f5ad479598ca78d72b6c7c786b14d2666ecb2acbeaa65ca6f5b46eee2a7370eaa6b5c973791b0bfaad6c2e6af2b438995368e7f)
(br 92
(k 6 9 0x75146458f6991332f116518a72bca331e8e97a1c9b92b589554ad4e56454923631532b5f89148592ab08b56d2ba78a9988add55634aeb2cf)
(k 8 15 0x9ea56ab26424d322a5634ad56bf0a35f95220d4955b2449821d06a4d8d7f2a355559514cb1c9295a2d4ad318ad3889954b3c97a462a5564bc90aad7e15d2755683525922c69132455ab54763a94a0a4219f554ace639456a9b554ad474382b6ab2115abad06ee574a693272a56731563bae62ad7f772a633cabaa992a3a5687988439c4e95355510f2bac9795256d55d2b2929108724d325fd5315da9afd2b4f55654d9f3112b4f556b1312748abaad1b27b530875599ec74186f15691156d931d325bd53a4d46c651c8b32cb7caca98992e69fab54daa8a9cc549546c6234cf95aae9ecd256a0a42b1937ac87b24c5299287256ab28e4bb3c558ab5f99a2ad92324b12459e6315d4889d5753f51a427115148a42a998895a7445a56e30b55ed6baaa7295aae9eaf07b63a6e32c93a9863a4e8ed7)))
(br 146
(k 7 13 0x1614844990e55afc24d224fb1cd30e34f57e4cc9128521649212858ea5242ae95d46db22ad054853618ed952cc49996a908912c52134c99b248da42cf9d92157662af1525aaba19f5532642b90ad276726846d2775f25698a76b1d5d3f2b65555b82a434f6c93b4fd2b6795920a90d3e6658e7ac313e2c231e433b2775313f9b93f4eaa7236c8c32e490a94b0d8d4f5667a2769f27e4eb0e66d7)
(br 141
(k 8 13 0x1471d34928f4328f374ac30e7272ac22bcc3244e52be26d5ec99b93932692a19374bc509d259d1e57452562bc995252b50d4a525435c8a296aa3961545b250cb358cdc9799f2b668a38b3285b276cdc3b6bf2b61d8c72a46af9d36ec7b94e9b38eaa2446495ab11b2c0962a14849097f15b6d588c931d436917e5798651d9a5cd846398658d22366aa57c91abd92242cd31cc32e55b519b8a895fa3c1c53864d4562324ad6ccdce3a48c931cb2a8ecd1b271a94769c667ae6873b0bf286ada999e2b49b38eee15aab2aa56a64719b2554c9156ada8cec9da9a2b4a155b9c6cb0e6e0d933ee671a576f16b959c751979452aab5192aab667f31)
(br 144
(k 8 12 0x2e77f4e461d54d7a7ccc2c561a2845dacafd6c57d62cba7d1cd0af22e5624cced7489dae5c74317257a762a33b56850a87613a4ad648afd3cbfa8630c61abec33ba386cd3d59aa89f0a34fb645293ea72c251cda11f612b6be5855eb16bcdc9d8ab33d5a2eabfdbccdaff5b2ff51648a527c43a9a9db642bea2b16b857d844d95f7514382a1d4d33c56d36569c62bd05b0cee8e684d9546ab3126214ec79d8578cf5cd3d3119a63ced5a1c6638e35ccecaed3e8e172edae6ad53531aa93b0b99da7cc32c22bc73a9a6e5cac5af3d)
(br 158
(k 6 10 0x1631414c4a14e92652d334fd62e52c24c6ead914f4ed596b86cced599593baa8b0b657b31ec751262d49ae4c559bf95b16b4c95a91186d95ec50b1ec614ecd394b0b66ab5d)
(k 8 14 0x3f922ad2569b931548a5568a32449bd155ec911a4c53749851cad4a20c519bc934c93723c95d549ba94af0afbfa6f3155afc559a616395a6eab2c256a7d9ab30bfaa7656697eb509131c45956bf5c82b523514e4bf2577552d864c53757bb428ca52bd3164891294af5f88f2cd9a10e55b0c96ae49babdda256a4a4495a92838d79bdec56586669635c92b53d49293376b8cb4ed051ae992ae635733630ccb26f9b6b931648395d3494c6c628c992df3b60ccbb02ab95d16a2b11329d89db249f19abfaaed7b0aaa58559a793b11a9929eab2a6b0ba693332a2598c927d55618992b54a28d5b2feabb2dae1aecaa1c13b574dd4f6b861a76fe52eaa9917f28d3a63cecb18c3296feaaaae6213eb32c35519a91146d7294a2a6eb7b0e56d9)))))))
(br 77
(br 144
(br 73
(k 7 14 0x13e559941e5514b53e44a14a1065549564e5da20f372ad4e99a9471a8e99ad49c9331233126737bd8ed282d91634715258d6d33a189ba62e33b55bb69074dc7492331a8b2429c5a94ab14ce621b4af4ce6e29d332c67acd13d5895b3dc8d91f475ab4c76a7a1226531c81298e216b1d47afc6c98e4cd1e2c502c3)
(br 83
(k 7 12 0x1225493b6ca8e4eea2c9334b91067387d4c4e92e4c7334d79d9ec204b95ccd320e8e4ac752b483978a3b246c99aad35e76871a64dcc63d9ce4ac9b906631ee5e31ce734c639725ab1636cde769f11b41d334dea6204a597892a0498a675929676ab)
(br 88
(k 8 13 0xd33253b2e438905b0a725686bd14952d4da27282d14b51ae9557a67371ae548c32e6f63293927cd73d89f698892e5232524a4ce9a5654796947474d727c91a2c1c4895a4bd3e4ed2f51eea564e33644fbb547368a8953a3c14a52365594a9528eb58e95912aed38d4728a4ad455e2bd7550d5199cc451d3ba293b514e64bcc38d92510e9dd15023dd6f54533559455ccac2446f5f4aed1e8a18ce74a859a63450e2569966197e8f13e732e54b3d)
(k 8 12 0x2965eab156b31a6b508155ae445d3b5293b55afc27d6a2b5962b4b524a98a958e10aad2a4d6aad922544aaa49ca94b55f892d7c40a629ed1c99a574f24ab0a733761bb45291a2948d14a6f978b32d4f6324bf23647ab4b5438a528450c6c8f14a50a0586071a8aa497a76ad15a5996a8f204734f97f1855313bd58c246aa73726ea1adaa8cc44ccc246cac4ed4b3d55b645087b22e97a76ad0f6b964898cdd33152579665a973471951de625ccbc2b4b56397264ced3e4bcb32d4b9131ba93b84a5aa8b2556e3))))
(br 142
(br 149
(k 7 10 0x51d9a54ac53325e349064ece61cebf276b1132b330d034528e60c631ee5e254d9166b161c6cb389da9c7ba66768d6aa27e864bd472ab3b98966b91b225dda4cc83e0d862fced10252b64a7738a5192d9192b129e5e3b4f729e76ab)
(br 152
(k 7 12 0x11b1965faacb90919ca5a132611d56ae316aa894396bb44bcfe20b515b52214acd2a4e5122549cb39bd89f9ef3b4bd4638ced51d6ab11ce556762a4b527acd4e65e2e57b32c5c98f3ba3a9c538af66853dd4af9c9ca30d53a896151e873328e52e5e276b2a9453dd49dd56a22ad2f51c2aefae71577312297d2e861d44eeeaa51965f986b5556dad9)
(k 8 14 0x28e81544a5a92a7ac43235f5ed62a89452d5222ce6b91eb12469235c8fa791b16b47b0ce42ceb0a9f6928f4b2e2b0d56f6204b12aa91586da35c479af4f297610ab649866397f55a88f738c719eea3db4a3a46bf3b2a631ebea8859c155fa3864ac4b355443d7e7651e5a99863b64a2ad45398f2d9795151c2feaaafced2d83d0ca9a769793bbd8acb4c55a5e91af8c75956fa195f35c97b2c97a76d37b856a44978f6565224bef6a1ac4b7b45b208f22d62913643c844ac4ad48ce49da5ea1aa5da53d2f161604d1c18e548d7d4399c94669b22a4b919a71b08ad2a4b91491e489528c754972610d62e51e599c6a22b4b9126cd0deac9da49dc4ac945769275148899166a514ad914aa70d647966936894717e634fca538c27d7b32d3ba29cc729226693b3991a51d3ba1a3c979da286999bcedac92f45d26ab2e5633d)))
(br 139
(k 8 15 0xe5ac863ce526ab28e49b0c6888398a9417e65d164a28b2d4be7a13eb52cc68d6ccb14a4cafe62f7292a188124ca2a955998830e6f39172ad8d73955315ab95766ea4cb49bac24b6a65c83fa2cc68e334aea5b3b169968c39cd64296722964a9789f96d143faf648a8b319eac42a4ab2ce6e2acb3968b313ea5a2892ad4d10914fb242d9594f66e4bb1e7628a16345576b32528a4ed5baccb57225e588b1aca8eb514355b4421d564c93e24562cb16f5593ec925eaca7ac798b8c9ba5a9797225e43b1c57b2cbf286c9a28a1adac72fc48b4e7656ca2b2ca2b24bf272aea8b6d0b59cabaa2d0c4893ed398bb415e6bcdcaccf672574add356115e4ece438cb1659aeaddd6621af39296ad939accf6be1af390634f9261929d192e555cc68733)
(br 141
(k 8 12 0x15f19aa5d1ca08bfa2ceca3cbc9788730e8f2b08d244e52be57b243268b490ad498ad52a8f419bc1473a5ea3947848ab4244999345578a8afcc718ea4ba4b2aa3439d9511269ba56ed0959ba56d961ce457d563b6a624cd138c69bb4539a229d8e24d7ed99d87f5ec49945af9a6ed61c94a2a7617257d3c64cec64d15da282ed12747538618e52a677691867f2d483a5651dca64d15624bc64cedc72d16d5469a618d12fcb69a6ed38caaa86b6b6455522639556cd467653d512a2a7a7ed9a98cb2dad93b4549a6e32eaa28d9aad465f31)
(k 7 13 0x4fd7c65cbc30c932953a53cf43269e9fabea9b8c4dd4f9da564ae5e2572f54e8627e97e0c914aebed929a26fab3dc5cb8caaccca79d853ced37a98ab324a510e5593f7b12655d4d523dce31c6910f748b06a0cdc58f0648cfc4e93b769376ccaebe30da7071567194e4dd334bc52d7d436c89db8c9db64afcce724e499b2497abec727e9e848d7e66c334d3a127534bc6498e5fced5305)))))
(br 70
(br 146
(br 105
(k 7 12 0x14523cb92464994aab1729d0b1ac8de49859a454ae31c75b048ce4a2a729d2a5215888ec5d2f28aaec8c6ba568eced4a58d2b4e447a8659c75562cd3f3d162176b237926cf2762c4a98e92116248d155eed)
(k 8 13 0xb391af497b2c2cd4ad11124eae42ce8a559722e4c74e95d12345485633d12bb79599e8afadb3c2e4af2968a1f55523e12e313a142cb31cc948852a449d9c863a9642ed0bd3255e344c931d4a5c9af3310a23e99a46722c5ca4ec9990a9cc754a1927518e5ea246498e9d17e63cf6124f48516244a7b2142446e8a84a757245daf4310990a8a475094393b51509475224f5ae20521528a15c91d5145bdc6768bf31e7a326673b276498833951d55d4c5e88faad7e639932323ed691d4272e3c8b352cbef638c52972ed172769c667cf45c94a8908f5794a2cdaeb127284a76be2950913ad72829e9124eae686a9))
(br 144
(br 92
(k 6 14 0x1612b69e08248ab612ac9235849f124e92b4a11c4913ad54a892b50e3a25ea0a46848e38ed46aa1754748e7a8510aa525610af72aae32aa83a86cfa88714496133491588d8a143890b755867b45)
(k 8 15 0xaa3cab4711434dd5b051055e9928529a9ea5483a862fe569ed14568ad29cab638cf34d662ad7f5529655a7699823e8f39838955147312a7d1525697e5594558a1c42a46562a473155569522554558a1caaa467b1d0a19ea3e184894f55127b1d19284a3a75aa92f2674f15a5f99737828b11264195aa91e46d2571d4253b4a81c4915e99351192a9428bf34cbd0e6c926f07112326a21f4a158cac2cd5232cd3509633da2abc4795651c9127d5541d2b16255cf68a41c55cf63a11727e6e14eab9eacda62ab1b4dd456489dd44a898495a2495bb4a7256b12131f2762a49155cf57e3b4a74cd0747c55a12a28a79dcf58ea51524f5561672b4f59e2acaf998cf18f474cc49a8e52cf54e33c42a56ab2963e20e2a2a398ce795a7b4529562cd))
(br 142
(br 143
(k 7 13 0xb1204529ca9117263a8e28cb32bc65d4c43b1cb9978bd9ec7198f4b22d2654cc72e59e15449902aa94a910e64394ad913338932a6b349194a409268555d445894a5196647aa652d8e5c8a510b5122ea9a5f092b24092652b353955d0c21d56d488144972a9)
(br 149
(k 7 13 0x2f46c9dabf09e68ac46c9da58a86699cc7ba8e12e91678f629aa1a450e2453ee315e3d853d1d0e2cd9e73c6c738e3af8b32c458d84e39da9a8112238962555b259dc6334af998e3364b1ac9da29c7d14f552ce462447d071215b258b350217f5550c7d2cd4aab143669892652254aaa3a94a544cf38c598b37ba6671857538ea912050ab9)
(k 8 17 0x8fa3975396a33918db6abe57e8e53c479af6128ab09c755a8cec51e760c7659575151c416a33b296295573371d0c2bd7a568ab5499a5c844d44c2364a1b342e50a24cd966d445c99b61388a5554cd059acea1dacb3a87974fe8a2b60a14e768c2b350d4a5a6aa0cb455cdc42fd56638b33b29928789a289dd0c4cd569dacd4a1d4559c663973890c72a90aadaad4522212a8a444ca73451b284855a8d549c99a5552275254999c653a95a2161668933355248994156a4afcb348c14489d4950e6334a9479c65ca95633d)))
(br 156
(k 7 12 0x9bc6c538ab3b4a79bc8caaa372b18e4a9ca2acc7aac7ca2aaaa48aeaab5b32e6e95857d3751d63459ea3e04ed15633d47c4f967338bb5c4cd5632cab9b854d167a9594928b3d267378b882a4483a57458d91b274ab8fabc9ba5641499aac55c1c589a33d1572ba283da5663414876ba7628f3718e5f962688a2ac5ae84cf62e2b67694783a574542483cee361a26495563c2463b5e3ea5)
(k 8 12 0x52d748fd348d883d456d34e461572346e5755042aeaa5396ba45d1b0999bc8c2acb991a372baa91fa6d249786ca965f92b3750e364ec555495b5ee17b516ccde465554934d6d0b35f992ed10a4a94aa717ad9087a3c6e57451a2978a13455121468a5454aa3550aba1952a58fcf42967a998a51c759287479b8529d34328e6695e2b672a8f451caa395b4152cde364dca3cbc5f9516397a55547668a799b51579af412aa63485569514255e51daf3d8f858961a88b1b69534528a586a2197455783890b4552cf64705)))))
(br 105
(br 144
(br 158
(k 7 11 0x2e49da9f25092ac49ca4abd48848ac4b93351228f7d1223f2774329d522e48f5ad434519e71867aa445a28eb5528a448f26692d5492324cbd4b439e5d6b588af38c499ccab50a54a293b9b9565c84895345272a3cdca3d4dda4ecab53839d1445e8a55e77372e562a5)
(k 8 14 0x5ca2445a56b10a12c4da2249bac5522e47522492ac5238d276495228e9374f9434deab7920e5ed3b9be0c5289fa2853e729127e4a23b79a18a9c9461ce45794bb8a729f9b89b8ea92a8a52e3656ed12f54d3b24aedc692527c54e871d0afacac2bad56f213eaacdf06e32764dd3e13761ce49f4adda4edc6555432733b2d6afa772b67d6ca784794ecfa28af71972585672bf4f9c8aaabecf29e820a74091f610af67aa6e30b1a296a52ae66219e61c6c9d8b127d5ee310e91a5ebe98674ac2b99591d46c6b99b6154c67ae6862d45897a529265cd145e972529395ad7453d566f4708d9c655a5466adab09855b72f45294719755859f559584fa8eb12a4caaea951aea3d145171274aeaa528f5598858a1c335629327c5cb3cb591e52aaaaba185e531c4cb49511e2e54b455566f51))
(br 142
(br 158
(k 7 13 0xa5ac498a9452c245ee87391ca42b1abdad27ba0f511965394a5782457ea52bdc7530bd1947348ac219a5ea44a9a883ba4a9ca44e332e9f94a4899a73588b129da3451226689dbdced29c995295268a3c3dced2c4e2688e34aca1c1d2a3233f4ed43478a925ca5a771714b5759852accb153aac2cc8f558992aca57195951d9e264ab2954e2469922ccd0ca3a94592a4562b9)
(k 8 16 0x14953d3f3166b91e35e92a7ce46695229e72953514e46dbd93925ecd3f9473dc7ba8f653b45f99627d4eb15a8cf51c67a8ecd27e7ba9e4bd1b5371a53ef7512ca529475ace5221da5591f610a7659af532e6af310deac8b1499395154a1527128a5ca449c8b5a2ac5ee1bd5924d9e122b12a5db2528aa4a7e292a6a9eaaaac9fb58752c65e2ae7610e4b94eab27dc61bcb2d659e2d52d515da0e6b1a9e2f4b391aac5997a5ccbd3b1728d8e55597315271345495868ab112f4ed5f5593ee328a58952ed0de76ab2cfa891b166aad142d4af4ed3e43b8c262994ecaf25d0e5559e61ae68f2b2be9f96b54d5fcb93bbba0e2d51b4fc97d152dbc907b7837926acd956f679075ed4520ebda8aabac449957516b2cfa897921c9fa9d57768589665cdecb1a72b555e8f43))
(br 146
(k 8 15 0x5cac42a4a1849595caac4c50959a7c4c5459185fd162e5167620e5ea50af37884a622249d22c9637aac9f2c6b20872fcb1a2c5d531553a859c5d229593f3b4bd4a0911d49f5295f3b163534bd26e30bd2767227331153488b34295345528915155e46d86ed1564f84889daca8ab16b96927684a445e93f58d155e35d0915d48ad2abcec838e2509a22a5634552841eb22ba9191ac491aac6ba9572272514a295739488f2b10fe5c4e551450ce5229d61cf42c68a989da18c9da878123ca2ad355ac8a92123e91e41a44de2bd26cf)
(br 145
(k 8 13 0x52427eb731043956b913e589dd7fa28abaacaca289f9895d9ccdcad853a7e9e56c9fa489f28a61ce66e5154915729e8b311564ece52d95bb4263951dd664b455cc5724e4bdaae2e55329ee5a2cc4a2cb5624e52d2ab3176d4429295cb46594559cc49bce56229fab2637f54dda22ca526435e622e6568727c9353d1c14eb134461d468a284b163429d62a8d14fe45d4f14ea7cbc132b34e973479889d16615652acd3a5894f4514f4fdae7b94f5114954532b0d760a2622c586912b29889d61dec6195e528a732eb594ab148852afc2c54ab330d3a54d16733d)
(k 8 16 0x52d551a254cfe276b9b48b8a846b93eb13468b3d1459ed245cace122e35f8b5599ae17a58a4c971c645afc4e491719da58b2cd7a98b9276b5afcd7162cb9f96b4ecd715e9dacccba389f294b12d455ae4719da58b2c2cf65719da4e5559eafc38cedaaaceae14a48b8cb594b3d33d470b59c8bf4f68aaedf42d6d64f557732bb41a1cc45593e658ab32d3b5997e32cbf19657a76b39e874d56924f6872f159296762449f28b39768509a32d2b25ee8b399e8cb139589db4b09f59cee8f3726e4fd43a2a622babccc65e4dcb2adf439d8a5ce453d5b48cc5434ad9e14baea8b3128ab2ab614b2f24cab30e6ea1ce44bd4b489399ba875515661cadda29b2b10520b8d4893bbdce49d92f7697741d9f55a88b3aaa9ba574508733c41a4d5e669874f2873b061cae8a29e93094142bcc3a2a9ea4849abcc39b93ba1ce68f1b)))))
(br 84
(br 168
(br 141
(k 7 11 0x2ab214fca2a833b28ab498f2d2ab390b996a729dd0c57972485225859256a733729aaa851e42afa7921669731f282a68a2abc87a39ce2e4cd475094e65e424af53d9150d572b10a2c54a4852a968952169a48c6c98f2f4eeaa554a9b268b31)
(br 143
(k 8 14 0x4e463d2d2b18e2f453b24c7a9a4c64852963314f60a31cc92c50e334cb10e49b1d32126c70f6b95ec8ca98af5ed4b9b849d8d4f21d8e4e9732f0b2aaa91988975793a56d4b6397758cafa9972cf25ab291d8291d429312e4b2a0a4ac74be0f72ba6e33afce32242e531719128397eee2943e9234bd5352c7425d2263c2496a569eb34b9b1866cf4b933c5cc8cc291d4e6ea5f6ab2fa7848c44cbd4a4a90a9129ebbcccbbc855e4f4a32e4c723b530e31728352939aacbd0eab)
(br 144
(k 7 13 0x15f311ae5ccf498d358510e9b9c639d1d32556951da6165a4dcc7256ab2e67aa519e458cf65ab653caf4eed6262b1528b173aee2f48733c5c95e9ddac9da3c9db9d4e53d730cb97df537a1d1455a8620e6624c8728b7157c98a8abd1721ab0ecfa38c929c55a4c56b66462bcd7674e919eada094515671d3d430afa7cdc2ad4b67cc65f55091294af0e256af47184a85989892b66f05)
(k 8 13 0x286b0ced391551636140842d54419f4b69aca7a76b327743559732b14e588cba995329d1e2ee4b9cf8b0d995e94a1d5c875595524ccf29d8e5ccc43b55515e9d9ad312cd56294ed33d724ed8e31f565142965ea9a76ab2aaa5b1cb9a195924ced53cf431e5a55672425412aa6bce66e5142c4a7b08abb6c75394b6564ac648992ad7ef70ad1574f498bd4ed4e2ad3b330bf82a762fd562ad7ab10abaa8cadd68ad99885eaacb924ced262d918e5ca7431d3a769624c4d76ceac4be629ca0b9128a4292a82a9e7b23))))
(br 161
(br 142
(k 7 13 0x10e66aac5f9668f46cb927a4f6f22acc719645a3d1b4485f99aab29e43a768f46ce25ca44bcab25e4a5ab28948e045bd339594554c9db1c33a1245aacb99ec845e459997654f59e17f7d237732da99a7b4b6c8d951d334f54f3116f678b929e7a998871f4b976d84598893348f9f45fa1d5614a66d3cd721c82a5b3b47843aac65d4d61408ed51e36b1)
(k 8 15 0x22c76ab6a39559ec24498b110b474ed3ed70cf2c65a84916cd26e4f5b2999da5153758a94679472948996a8a19e4fd1ca59eae484a824be7a29445b34b9162d7909414dcb293a58c1499d340a5c5a76e5ab8b935e6635e7f3d13dbea6f459893d5150927a84a8a9da949ea66d79cc5c639664990e31e5e25cc72829ec5d534bc87558a6c8484a5b414f59a27b176b8cf25aab5cc7c3669a3b51f51e1219e58a0441b248fa4d47669454c53b528ed51ca52ad731b266b291b6c8a7e2c6d4cd622ac55a5f1f3dc90cf61254c58a7b3b27b176b8a2c5c55d4d2f09f4acc9b7ab69eced4a1564fa04ed2d290a3f592564fa957325))
(br 175
(k 8 14 0x1091c65c99b5947484a3aaf212668b38ed8c95a4a8da3a91d3c6c8bf41d567192b59cec8b93ed7242a09219b9219593923b61285410d952aab219e87d2cc90abc67ae47b9c64ec24d79289442457a13398da46414d92c4ed908af35c2cd22b09631d122b0c8c76859a95b258c867a12e41b5c4f956871574f23691cee0e166e33b476a444f956365333b52381192408c91aebd38d8476c845c95e275af410fa598b3528e3579aeb1928bf2e49d28eb11aea7a76d94cce3958fc1db21958a7a77219e9230c952cec7b9624eb5c9e8aca45c70992e444594b4edeead93b2c5b228c8b6b8d94ccacb3d962127d25e9da8355718cf598a7cb4c1ab739504bc9c6adcee0e242d74eced24a8db8c55cce6f77)
(br 182
(br 142
(k 6 10 0x139162b0cec58cfc4e5222e463a5e9fa46e2272ab58c7c4e6ca308bf58562295b3310129c561535564bd4f5353f51e365ccac0a5658b15f8fc8f967ab558a5638a55c94f3d)
(br 141
(k 6 11 0x1555794b391455797252cb45052f90a5a5c8499565ed061266c7c53a8251612908a7abd099c94796cdc579726694784caca2945536f22951f38ccfb293a28a9158891295b331)
(k 8 15 0x2c45f91e5c830de412d95c62cc48b2d9e33d3a2ccd7589b33110982ae621caf35e7e9c97da29714e65e504b16ad9196cf4c595e6ba7641d4d4e7563b6ef37057c167a554a7abc2762ed79c88116a52d04a11aeb1969575d539324bd2c4458e3a3a1c3657a58cbc56a7a930fa4399a54cc74895e5cb3c329554e57e58d399e92f33e56ab98c7c9c8648af2e4cdaa9af414b5398f8a6c7cbc9b258cbd3b988af2aaf747cb1364ed9b8ed0d9aacbc39d126c9db41306add34a294b3b958b12ac9dd14a989f9da967b2117e6b84e6aaab95a0e15a9cd566e16a63a9e9fcb496a7f412ab398f8a998f2d10553d154128b39a3941484a2a7739768bd2fccd1315293955c7ced2729d1ae6689dc8ac421cbd4ee8a82a9e7b23)))
(br 189
(br 83
(k 7 12 0x28b2b28b3109f214ad4e60b3726254e8a9dcf421c9f9da5f2519e4387b49c7c9799e73897a0d0e4dd254c5271b08739d4639d664c51f49897a3e7b4aca3c6d071d2125996335caf21d0647c8d93d9dcdd2723)
(br 187
(k 7 15 0x476ceada9eaace4abaa6ada7659d966b95b5fa46555459094f8ea37312a6a5a36918ed6356f59676979234be672529e9794f998aaaad1b276722cb05494aba728dd56831f2724cced928b38d8ab9190551555909535563f37)
(br 200
(k 7 11 0x23f41a7c847191b6ccc456d1fc6961505da6cce498c149194f9793135d09a98ed15ee34ce7725262909318d8af35e4b4d05fd5d3998a5e58ca15045d54aaacc4b4c145598e4ece63e4cd634146bce646276d74264a51c216aa4a8ab2e54b3128f4f1c65cac2a9cee433d)
(k 8 14 0x23aaace49cc7caaa9a173212c63a48541849099ccac508499da38c7523b0905a085155e53612ab2e4a2b8e433d15ba28ab24ea64cd45506460e250d84b4dc52150676425ad213971e65f252429c89ed4d4d98a3a4cd2f4aeb254c9ba568d97f165355914d90a67314755e47c5fcbca9cdec64dcaaaa70726ee324cb39d9534edae54d3b266498ab9de3c4bb3c9f23ae7137659065fcbe9e48d1d26e97a77252633d5042eb4d98871c2492e06831b24b6912b8e9239893b4be4b3323e9ea4a9d89113aa59888faae3a6bce42bd06499664953d5593d9b93b1069bcc5c64953d5cc844bab))))
(br 200
(k 7 15 0x35e3e47e9e566572d1219d84fd23658493b5293b6bc942c628e7eabc2428c732db28a6dd451cb56252c96b1d574ecc4276126c5694855e4ed31529af392ae82aa652e8e95a5e92a4254d474bd42b08b9334d7ac94754cabc5c9c8c7a5c8c52c86624bd5351d23484849af25a7923494c3b42a9c86773d)
(br 83
(k 6 10 0x4b5395a44aa0a42c8472a3a419934510231d264c53e9111b5e9052559238c835fa1c48c67c7d1b9894590b344fae49d8b12648324e46439234ed3ed7)
(br 187
(k 7 11 0x53d3928a96a733b1d246d22274b9ab8cb678b332e8e514872e52146dc73117e658b36793b0bdbccc4b3718a56c91d53dda4eeb7252624b52fa6a8e2ab254b5319f8cb2aa52aad1b276731f24235db22e5da2731ba389caad1b272cb56e3f37)
(br 213
(k 8 16 0x1cf4b5bd53156a9e2c5c8be11d8c5654d56e4248abc83a6e958ab71cec27e0e27e6e738c927d8f4f13ed723e2c6c597c4b23a8499b4f4ed2253c9731d375298b58d3b53d722d26d1926599e9129ea6c855e27d176b98cb7aa656ca997f164fd374e6c612184a44b93369e27b6925e9127b215795345daf97296b7aa6535374e6c626e232dea997c9b92f1648c9f4bc4de12912e49bb369e54d176b9fc7189d38c46334b9359214f5473b5d262d4f8f91f4dd4f51d662e4c76b898931aa9374aeb2ada8e6b153c58abb1a9f1f121a7ba49ba9e2be8eb30b9a3aa6d7cb8a331c7188c579726b27aa3ba455ac656716a7c7c51906d73189bae41b8978b21c749674f2a68bb5cfe3f2c29093b47448c24b9928a1585219e8b8a448dc74a59c83fc7ccf2c4418914395e5c94ae30da63a766225)
(k 8 15 0x3a44e865cf44e97f16b18cb2fcc9a7cc53b0a3649095f98e870a292b8d98f714863a33ced29f21848f72c4c592bb1a9ecf988c931c95a0ecf9da4467a8e4ee0e19e4ecc4b14863e47e6e52c8762c58a434f1673b9eb349ea3a48b024949dcf6c238ccf27662b91d22c26db48b11c731a28571622cd9f1b2e5223b4a799e76a7aab4dc98966e390abc28d0e275374c93d27e9bb662e56ca32cc8332e8ea98a32ce76d712ba2945909559c81863b6128a52c867a2d290a8aaf10e48c24acae64a236933dc8d972cf2f2b285cc5d219eb8cb19893d4944767a92a7227b1d496c27128a3b64a9e8719c9391722e9da5ec97029109ec25226694a4dce357c8466ac42e5ee31cb9678a5718a5335621c4b14ecc47e25))))))))))
(br 161
(br 56
(br 142
(k 8 14 0xfa5290ea288b33cd924d1e9f11e3e94a344735148f43a8c10e9171946bf13266848a2e43b8d4a1f46f0df592948faaaa5a5a935e83a92691264ed0918b90ee327aa99471f5f89ca5ad110e4ad2eaba0f5119b611b266a5b3164aac5fd3d5f93e67868a1d4622c73a98732949eaa651a1c6586d5fa4467926cd558ab54ccf8d9215fd5323ea340ab45152d485564f896afdda19aab8f9454859eb913e558ac902ab27db22fdda122bd122d1335262ae4baae3e2b4689327d2e4cd67acca28bd32ccf13da292a6d908a2a4a3aa1cd76c86bc1525294f235ca5728a32cc9320aa2aad9ab1)
(k 8 15 0x1af39998adc25399bd154120abe8ab5f561ba9095d466a945cb967a13a529af395d45cc26ca2eaa52a6a0963be8bf294d7334b99bd949bb96ba6953727a5fdf68b310a8a6497955a9aae1210e499554acc955c268221ca9aae5a51c4f62eab28ed79cc7c31d5a2b5222b4b316656a7cb16b8a32ac1da9ea8e7695956bf1457691258b2c99a3ec7528cf12a48aac8fa9452ac59a0ab42dd48f962a50ab8f95967d544ad625559f455cc8459872cc5222acb32c59a22e274e32c6769323e8332c8baccc72ad4a106c733cb319eab5cc6c5595a59855b657e31c6c9538fb26123b484b24849ca42a0427d554ae424ed657245c45cb75b46c31c9f49876a7abf519673b2772b23e99891718c74eaad4a45d531266ccedaf25))
(br 63
(br 107
(k 5 7 0x8b4ac63a3a4990f4713749d4c4196613eb3a589f2cd1717)
(br 92
(k 7 14 0xcf27c8fa4247c365a91746d1f2a871a3ea53b57a2151247c8f99e8127aa53b64a2a31d2a321acaac3997e638bf8b88f678cf3b483aae8bc7d5614e7bc853e8329647466ab28ec7d5627c8795a8c6788129556b320eaf94fa991d4f82048ea7d4d474388fa7a264c643afc9f2ce2e2424ec959e8b)
(br 102
(k 7 13 0x45a4c4b53d97955a9aac23d5627aab599171714e19ea9e2c872977719f4fa8881224b19688123d172109ed554b57cb19167292fa8df4379476f5855633c2955665a973d638599633da29514b48b32ea662c7353d1f1d)
(br 142
(k 8 14 0xad2642055a4c9cc589575596755ce7b8a2e4c9772b297a7b631ca7319e55d3ebe564bf2a33d15b21aa8b1a1272aacb5a2d1b82825e2c8daa3772de8fa7b6315f4bd9f4fa5a4422556539a229ca35e92a4c8cf24cab27d6a242ab23d1b4b5627d0938d872afc989665f9930548464a8d5648531344c945a945294e27d4754d9617f1b498e347c8f962350fa539848babf3d23696d4d5629ca9afc1f4ada9aad162047d1568929d4687)
(k 7 13 0xad8e5558bd2fd1717105a89ee494954148345c842fd375062e53d41a9c6c518a9c152f2aa68a1ca35589f1774b94eaba6eab658a710ea316b23e3e3b55924e7aab5e8afaac4c93a4c53d56c5c55cbd7e32c90a5e47d0e5567aab638ab27d670915651966146ab648ab2429ec5d2f5f897a4243aad8e2729ec5c97aa64f62f2527a5f99263c868a27aab22c559172514e6497e63c84a0941a9c6e62a5)))))
(br 107
(k 5 9 0x539629f13e2b54749a2e8b4ac4f95a58a2e8ea4a27d25364a74588727d1d495473b)
(br 92
(k 7 11 0x19e9711b52d8e5397e8706b9da569f06b23c814b8ed0aa3d15d41488d13356a11ecf42aac45c4bb3c9fa589f95a36244b5215568324a47467c5e8a27ccf488e32c51721c9f28e40b3e428b0b190a3a21e3ea3)
(br 82
(k 7 13 0x29d1b12e63a3a92a433b2765198f4708ea433b49cbc267771be3a90883e2c39a9e5723e6f1c64763f77a98e34cebe364e34f6764f53327a99c948ec7d2197aac13d8eb2d2ba38ad20d4b1c72b978bf38c8b28e7687043ac51e4ed7e19b1f19a5fcf533558cb24c8fa66ab63c5c2b4a72d64231c822f4b5489073349bb2d629f)
(k 8 16 0x5a8cb56c5c193511e47a2f4ae2b5172114e5259e638d955c6c1cc9d242916489f21c7322e4393ecb5684192e45a9ca2a7a92a7ca2a4a8fa8c5dd0715b534be3eab5e8aaa4aad14624e7aab6389d102ad0932055a4e9cc5594e519f45694e875fc245393e2b4e61314f8d951af49912145946b113347e2e6385d2054e3668eb53e85e96a9f29c379da64aac8311e4f8ce6394ecb0a76497a485455896a3d0a35e95a5147558b6414b4cdca848daab6497a24aa78e6c9588935a95c11ecf32d6224d475e95a8b488c7116a708f24d224b92122f4545ac45e94e5148f58a7ca392647d06b528a4098e47a8d0f1d13e65916518a327d2646cc7538a728d7e4ac47a0e95b3d3d2428bccc24d4e8bc7d56237314ad1f5a9314b51747c5394f4ed1f1d13da2c8562cd))))))
(br 168
(br 63
(br 141
(k 7 12 0xab29cb314e83a3e95a44559f495a1c44a829ca9251d2b20cc9a2a942cc559cc7d29455a1e571d0d92c66e5054d0cf59d1e564e49cd8d4f8fb0ca294f5149d96833eab4f14151e574590829d0b2b8eae4296ba58cc9a28bd156cf294b9aa8366ab2f1566199f4f8e8cb56ca28776c9634f918cf515655d69a56ea731)
(br 143
(k 8 14 0x1727b1c651a1c3da4c378a0d5c8eccf16bb977b1866e9d77414b4d6541a79310c948c74b1b345bceb75175b58c685192b18a32e6ba4ad634e67a2df0519b758ea5aa527a2f54a214d94b63a215725dc8753d9b5597aac1936f4e96517aa517a851965edf4bd9b2506af6f558a5424d7156cd9b84c92f63c96308cd9eaac1853d55a4c87638aa94a324bd42aac519ec45946875cc8c558974e9a763d4113b595c856acd5b638b7973574dca5956c791899b2d5b1169d159adae44b90eabbbb0c29d162b4b16589893264962cb978c735c7b56c8b498c5d2c11a2c6496256b2c56d6d8629ac91c63353165ab4b2aea6597721dc71d2c62f8a539a0d57531869b8cba988730d7232d8f47)
(br 145
(k 8 14 0xd72c22fd6babd6c6b8ab308ee3b4aab672a2c57272d3c172992ae9e1ed4b32d5b25b4f74d2432e8a639219995ba08cb31e730718645939162839535391e2e5677b26290a829cead564e4649cb451b355576b6162c314e58b3451562d765cdc21cad2fcbd5189f2f5660bfabd8d5651537099caaaca314648ae5da30d3a12dab1dc619aea36c8cb28e611daa3ae47728d4e4752d17251d148ea5a9cb95632b2c6658bf18f6317263ab66595b32daf451ae63d66be5146bdb5599b89d0cd83997b32c36330ede0ad2c59a2ad7e65a9ca58b355996c72961667b52ed665b5e9f3d)
(k 8 14 0xa524e9e29dc6ab2b2cb063d2dc6296aaaae9e52d5565cc54718bb38aba7aae35c6729e6ba72a6d64599ae939eccc728d1186739cc81a28a28ea910eacd18673b94855c96321cc353c216ea728c95f4cf364edaa96473a0e849559e8b143e441f65e739da5bdb2589ccdf93e73a5ea7558b1a9ea5887b394f2f33dc72b0b971a9e53d5799a7a51e0e2f662e972f2ae83d046bd64a59974732a82d4e6e4b53d1c7550e242d14a2972295555586ca3a5eaceec66abe6199e2e68e2acc37393c438b94f99e738d43990ea799e6187353cc3b59cf6d0ab398aba7a0e5721))))
(br 144
(k 7 12 0x9ea54428ea47d124cd1f4992b4f5da4f4cd588c495b2d4f4a3d770aa5166b39ae83885254a59896d768ad2c4b90f242a967a5fd47aedd4c4ac25b55a29eb6ab63e15a7924466ac663050915f9da13d42a248e9aed933a915e89eaf4e333d7266947474d73646bb35634514f5157a2fca3a5f1f4488eccc56c7d261469eaf4ad6c86395640ab4a2af48fae59f55)
(br 142
(br 158
(k 7 13 0x32c2f9066597e5984497a85ba849c7d312cd4a5bc931b2bfaaaacbe93bb78bfa997d2ea83dbc65d4d61c8865d4d6139a3c5f9964b90e21ece2c5caba8cb2f4d152b8c5ac99c8dca4294aaaae4719965f8cbbcaceaa8bf32d1e5bd592fd6662d67554b392eabacc7e2fccd344b9167719266caf466ac4b345)
(k 8 15 0xbf2f4d91b2b133c59acee32ce3e9671b10e7392e16473b38853e87199f454ed3359aac4a96b46d0a528cdba867b8dcb9114a1c7b1728e5badb4b2965669ca5a68b6123627d725a4b928d56768ab6c8ab67d5435e9eb3af253c96d9eda1af3b4e6c219aab3b4d933eab0719a33666162e512f5899ecd5185cb944999e58b36ae32cbf2aaed166cf24c2fe0a5adcae3489a5334752142f50b7515647d55b33109314687a38b12b4b3678d2a9442dd4b5d9457ace3252e8399e97b8c42a0e4b92f43df4bba5f6f558e35bc48d56b7e44734793f4c5332f6aba67232eaaacbc5ed1c4cd12c310acf5c8b10853352dd2a944b6db65394336ca72e74829ca990cd55a0ab2ab46ca6697dd6a71f))
(k 8 15 0x52864a8dda4e9b32b25eb0c1441d377bd04618cb6b95d1da7b9b355838ab95ce4a298e5bced2c49d28e572d0ab5c8ab5f95d5545fd9442d15da29eed15b33499452af334e88b2bc99aae2ae8acd1e4336669d58828d57552eb456ccc4a29454bd4663a7231c4ea94af8292f53e633d272968c919309504b498f2d187399b92d959551565ec8c489b24dd4f63ced5398c6c5e9d21329d17e56a4ccf488a52f4e90934195eadb68ad51eea132cd19a5e95a910a345a745e99ee5b29652cb8d2b37fae85fa9e56a4c97a8ed90b997b3eaa15667d543353fa78cdb6ab305a0813a75b28c7424449c6912754a72d74a0a5f559c8a5093295570929e84abcb9334678c333e9eb6d045296382d644e58f23083b185cc25ca424bf94a72cc55b539e9534bc35d0a4ee34acccca3aa6acda45299a429654eb1e5b1f))))
(br 149
(k 6 10 0xd725f090d925aed2c5562cced2c57259dc71d2dea3a123b547619475cc6c2e58643a9e4dcab6c90953dda334d728f4f58c849b97224a9ecdcab6c9372ac52ae562187394b53b23)
(k 8 14 0xa2a9276c8c519974714953cfab391e2b4ab2fe121627d23ca1529af390f790d0458a829c858cb452ce692e928a7b9daab8eda98ab295092b6c34b541059e3583769c6add16362b74517a968adaf68af729eed9196753c5cb8e5e2e4a5166c30b1276464fb5e6725296a9a5e99865cbd330cb97a661972f1cb3348dc4668c36125e99b4497a66b18e95951465cbc72a0b33928ed2c4639734729f339089d3649c86ba7465b64edb8a44a11ee6cc84b6ab361172668b5ab66b1ec96ab2a31452e4f6b332dae18659d15598b89d2e68eb191cf44e471c25562ad1622eb630c1ec8b83ae4d708b2adb27b9c7099289ca2c5f8ed47966ab18676962cb161998c39cd6e46186cb2123b65aab1ee58d6c32d5b2adb2588c376a2e422fcab1570925a9097f14a775a5b20e68f1dcb376b0c71ae63737)))))))))
(br 130
(br 141
(br 155
(br 97
(k 7 14 0x9aa451d4e45b9369a9dca1dfc597063fab7270a0d256e5253b2929db949de54b296250a837fa18bbd9c9dd0ca1276a4de4bba86aed955b4d8c1cee6ae31224e64e5dd43bf9951dca1dfdc6193454842b6933558d44534a4a875f37927b589b498ad9ab3ca1941a88569cccb9a8a0ab56f1f14528aa79fea247545a1977574bbabb5f50d514d86560c599367b5056f33)
(br 77
(k 8 16 0x1f5552c4a88ab2decaa3b64f71b27b8cf2dcbf324d633d1e508d90b73e917aab3ec6732aa50a5e8b8a92c4f6474af5bb8c8b8ad678cf558a1192d95bd0c658af2de8e294a92c46598e5b99e3a2ac4eafcaf3a94531d211fca7648d11c5495b5514d42ad9a649622c692389126b0c952489539f5432852206b23d9a6d1fc66a449dc855a9301fbf8ee939474e51d3a8a4d1c814d4b12649aaac6695e8e9564c96293488252149d27649b355a5253b72acc72992244c9578c90b1245519c8b3a0d8d9a544b75dc5bd7e9e0a58ba4cb5aaccf08f2cd9f5f12655d0c57926328f653ade3b33)
(k 8 13 0x18ea929c4cafca78ad39adc568bd2347f5387d5bc742f47b24d4e4ed1f1cc4ea4d7e4756ea512f152935e8935f88d12656aa5356785ec74ad5babc538b1549512a6120e3430bfa28858ea35352128ea9e9daa54a2a4ad126235164751eb166891aa491a353557b2c9a93f59e4e2931f0af31b2ec60af58d44334af45bde46474ad2464e4e23fd442b59a57cd4a92dd2608b4fd9a5291723ca748b645b88b9dc7c6693f93b3e8623aa52a2a1b34a8abe66ab0911cc39907422df165469217a914c85495c9952472951344a4afcbd48d14236a22fe863649d9a9533b528215322c5527d16ea1952a51626796d468d133e8654a463a5fc7733c67d0c3a89da3ea4dcd228d126b1856a4e9e9daa5350858e933b191f39949a7add9a5453b2469daacafb3cb1ade4e24ccf1228d19ea928b3549d5eb3)))
(br 143
(br 97
(k 6 8 0xc756d04999fc52925504e221cff43073177911cacb9d8912843999751b1cd4928729ce6a2d652a6aad14b41a86bba0c9cb29439495b2566a29f5511250ab493aee82b7)
(k 8 13 0x992f456929504fe282a4a451b510bb43947498933255743286bd925484fa33c63906bb2ad0e59489071a0d4522a916655897a86ad2ece62ecab43adc94a7ea084b92673d4c59d1e8651c59d056e5554154874855a455a484e35124248975265b24ecd45f976598c92ed57431519aa522ee422ee82a99da945053f2825b1b491548bb2fc49af51a2ac90a4d6e11b511515d8bb4895a64aa4439262fcd132d57359d90924251e82126cf32d1b51106568bd33cb332e8e64aa4a390655ade9eaf26a4d6c62837510e832bea621ca5246864d45fd4c5baff4326ac909aa46a2ad26b63558bf33cab2dd67271629796350d0e2c5265249a9413896e93ab4b98af5f94356a124d5439d9295069f551739aa936355899a42ad25e831266795b5bd1c33e8290a4566cd))
(br 146
(br 147
(k 5 8 0x2acb31416cde46496e50d9e2ddef652869cd6ca19435d9a653d43294b12f44dadd6747)
(k 8 14 0x14a9b50c50c498fe795888d2e2235634315a9b17ad348ce4b889fda562a903892250ce46196f43af95f2cf2914e5fdbc286865b9536513654d6e7e26cb71c75f34c5e9b343a3c24a18a18f2b1584a1a46725c552287478494341c99a6aa08b7a1d7d8763242a09a25093517e9aabe9b1626494aa928ed317659d0c6497a20f3534caed0d4a69d98a528464581a39ee91169488c3282a59ca74a3c2464c842456252992a9ce8a942436521a1a6a5055251da6a50d14854a648a5324d251cd9126f729a6f0e3dc2c4d93dd222fca72cd3b35107bda6aa934d4355cec488a196eb16c95212250ce53f2caa3d0e1207b24ef69b31224ef6a924626d274314a2f68ed3152698d9a1aae7612655a6c9f8ab9daf648ebea9126918bd2c4cfa3b4cb757856ef69b13ad32cf430feadadd874f))
(br 161
(k 8 16 0xbd0a16795a648e74ec2463a9da4d7e9b1523f936529234883648524ca12f646a5a2a4e24439d6264a6ca2a9676bb28a8ea9e2f64e54676ab089274939496f24d5b588cad156910f275d8429425e9bc934d59e5556353e66c32724c9294e56e4e52914e439394ce2e142bb5bd154a2cb394cc32cbd24c8753c8c9188d5fd0e2cd294e5274733c4292351d2621c72a957ab78e8a92645395a59c7464a6c5488716ed22edb23074154522324bb4a47bacf835468aa59d82facebcab6cd96c9dafcbcaca58e669716f230b637a464bc1c84935b18b15c561a29672ce775f16e848bda2cfc4d92e43ace5bd3d86e30919c84d52363618c3a7969246764a541938556677158448d468ae9)
(br 164
(k 7 12 0xa50a2aed4a4a6da0bba2a9465abccda8a34a8951a2a822c464a44a12ceaa9437b54672214cd27652546669b139a7842933334a539a2b4c58850ccd474eaa2295ca2ad9ab6856d6339122bba2cd44d448b4d4a1a73351d514d8a8d8d864e63a09d69abf3909d9cd469e33c245a7332c35b03eb0c9d294c948d468ae9)
(br 167
(k 6 10 0x578f72315e6493612ebd69939505234ed96871964d8a3abcbd69b3c2a49bb68af698cfa8a4c698934cd364cd295495348e4e18f3ba8aac25d625695633d3324d36594bd69a4ec3)
(k 8 14 0xcd1269b15e3253666de49aa76a2a7e3368e28e7513693b24e5c5872ceef27d0d993891d1e8a3244daee768f28ea8ba49d8a3cd68a30e4ea11519f89fdb59a1c77f51d5f13654e7414d369ae1c57e7263455216a2952524fea2ab9d9514a4a898661d9b39506c64cd47181486f6a9048abd1a4ddb4a3d7c51d33ceae6d313bbd98e9fd468b55147948c39f93f4d6dab1869d1c34ce724e8f2919a61b4a2a6f6a8ccc499ce559873f0bb5798735a291d4a5451376d57c728b14899a2c4912853b3525228ad9225225e5334a56250aa676252a8aac5db0e4f671761768726f2e2eefa1768726c734989b63ac62734558d9a1a6aa977452a3636182c672bd0a95587d61a864f5b)))))))
(br 145
(br 143
(br 159
(k 7 14 0x17a5fabc4a9ae424cd2551635ccda58c79da8c12ab716e8bb59353be76116b7a5b0c9a868d0c68942b784894c25521aeb72e268963434d5b24d4912c4d166899624ad1466557d525b34355c31ca9b6dd4ab9576bedc5ae7a5d69371175b696b9ee34bad56a2ab1466c96d1b343469599a855b649d5b952bb)
(k 8 13 0x474d9574cd15e5ad5b4ed462a4915d96b2ed5b5987f1265797636271215925ea448e9759db6446963a9b35575105fe6f4953d475b8b2d1d4f555595481fc8d55d0cb594355adc9494f98aa6ae284d15c4c0aa4a1adca3952b6ca4b6d26ba2de5b6a7432f73b2cab6ad650d47abca43f9521c7571336b1c775bd87f2a6a7310b72345bec5322ad53ba8209227f234ab98eb756d26a309147a88d745d57a194745c66d5d521672925e98aac9d5b8b32aebb1515e9765b99aab7bd2c4f5495ba6a2dc61cd5b229eaf30eba14eabaea1a2992b63a910b75d557988992b463dd5578ea945baaea993a9b95355abc2ad8e5ba0eabaeac3a885d557a896e54cc4accd59b33))
(br 139
(br 158
(k 7 12 0x1592ca5e94257997310b350c9cac93398a76e51965785ea4e91162d7162c320eafb29595867626485057ce5629da4d14624a1d84d1a29394fd33aca7617ec32865faacb0ace4ed92c215f714892739533152cb508b8949d8ac3450a5b0c9d635d)
(k 8 15 0x5b4c371aaaae947b0d0caa989214afae8b1b0cdc1c7831b36551e8651cd99bce434e66b0ab64cc5b952d916665ac66e2945db0c52e0c61d94bcb64529def72f2d0979589a2b0d6e874515a5093216ead28499618d315250984751539ca8b65488c6d15395289daadee55cb2ce44894a61d144ed56f74cd262acd328a516aee315b334e8b351c2cc994894ae31a256aeab2a8b33588a92dcd75fc5eaae3f8ad548d75bd6c9caae594f756e8b435dcc49ba6238cb0a62bb15b98bdd3f0bb6996f33a285d9fc8d0fe46d7c99bbca2aae99b4c2acbb308ee46ade73492a6b789d619594ed4a2c4579aebba39b22bdee35e7f25))
(br 119
(br 144
(k 6 8 0x7b1668b2ac4a5336183ba66c3b9a845b8f638ca32cd16a585fb8d514a556af166619615ae6e2a4a10cd58d84bf98899a4ca718655ac69f3b)
(br 156
(k 8 18 0x56d4b17a935253b284368d399946af0a32b23eaad7a648ab5f85463a98a929daac8ea6264a7c9da9621d56af276ad26257a85c60c6284faab1425695ee30e663ccd262fc9891d49d31558c32ccab28d1ebd13e47956a2cec4c5c655a4c555317184faae6e262c347abd62156c92fcc753a442ce7657847ac4c334c94a8d26cd2623b9311de76137619ec8b262ab4ed264ed4b1667b0fa6ba62ab578b725299b0cc750a7429e62262912cacd499422ae7634cb30964caad5ea9)
(k 8 15 0x2cc99a7ee31ee99a4c74a9cb8a62b116e598af14257ccd3f718e34a51214abd2bcb32dcadccc4a5569dcfd2631cb753a1442885499421ec9fa4eab578a12c6769d0a52be669faa449e8aa58c328e7e25eb312658b0c49a8e66cd0bd324cd428932bc850e22f50bb126b7514655a64ad488a31fd5228a63cec54af4a2abe4e64c56ebf6b4bca7dd6661af490c3a495e8b52d3b126578812450a4e95554aae7f510649426b95e853368a4f535192a3d164e4ec5eabcd324e5799ab3085a2a8c4e885a2b0e6635c8b0a14e952ab4ec51d2e7f5d)))
(br 113
(br 97
(k 7 12 0x394c94e6af3127f3d2f33717ab69514888513f37ab845ce60e2528b43d0c4a93a4e5424e49d38cd46cacaa4949a8a6a20d8d2f55913f374d4568565ca9f9b90f43ab8265cb4513731c875e87748aaf390c73ba6e566af33af95b26e9a957a1c84a8cce9e7f27eab957ad86ba59574fd760a1b5ab73753cf6b7)
(br 87
(k 7 13 0x546ab451533b28a99d3c47aaa5996d122d3142a916147aaa59d4450ade8a4ce764fe9f3d212ac957235352a6764cd3fa7c9411a54a2cab2a254ced7a0de49a2d3b2ad7e142a90faaad453565cdc97956a297e6594714e978a7a3aafa32bf4f6989f34cbb156bf2429989bd7d519caf5525166a52cbb2ad6f31)
(br 72
(k 8 14 0x13912f4e566aa9433d0a9599433727a68aa258d0c2ab51a29439ccec2ad922cd7a4853f5d9255953b27349698a8a7c64aacad14a56afc50ea2b33881c4895e9b251693771cc8753cfe4ccacd15212aa83a875146c7455966193475d949364935f87f234d32a64a31ca8afe6f0917a2f4bf18e6497f513883bafcc929ebd17a2ece643a9f5f17b433f84ed253b13abb2fc3bac43baf5a62acbd0ee728945e8c749d44287a15457a612673d0995eac55331)
(k 8 14 0x3d926a926eab9a646952ab1a6c58a91b8d3234a99d8ad31cb32a48da7a7c98a642756e274e51dc8d4f9327334236abe32d32192ab2fcb32de8627c9d16ea1266622a64a1b2a8a7cab29c21556538fe5ba248d25442a641b4d9458f2b18e9f41fcb7276a9274a11965f96e9998854956c92bebb116bf2de864eca3955b7d0c1966cd0d3b90a135124284d2c324b142687450fe5b86cd1d5fa1ce63a87143948712867227f4319737a493f4cc38963398e8bb2c432471a8871b0942688a958d0c32f1e2149d2a6e6a4cf456c8b3988b2aeee56e9f37a295717515355abc24aba927b84e9c5cb4528a4e8cb55d5333212127511d53d2c4f24e8cb55d5339988d31e44c6b255d45a1aec50d1a69a143890224d6298a74389024cd3f4e56298aa676a5))))
(br 131
(br 97
(k 7 11 0x163392ae27e9f330fabc9421432944845d6d3358858ce450ca458cf450ccd3a54545272a2d84a8a6658cf577271624ea421b258d6c458a14faee4f4328aa8a7a99891498915d8a88a194ce5334ecd44a4bb27672908bb27666d3)
(k 8 14 0xa92f4852843993aaf02f5227b21e4e5449d2159b5b0fa4394a578c7938af2159a8b2a24a5354f64e3968a19a9d19b2951494b1e7299cec20562998cd31d3b4b0af4d435ea257ca64229c7f142a94d49b98f519c8cd2bd3599b2c27449d1562484a12042a67693ca449db255449d0e4250d522050b452754a1634523c3b97ad713b949024ea947489f4789f22e87274389ee656f08d7b9274593b454887323c9d57aec5257657945292772bc528818e95e935885295f2923d7a2f439abd32d3153579264d4a96493b2bc856682a6919cb4c9cc9ca95e8a9b24335eeb78d665926b1a893b13f4b24e18ed72968a9dd6c4995f515d92709f3890a56c846ba8a2c59a2853a54ce65251422c9f31e76b2c9c65acaa4ce67a2842ecc7a2a76a511eaab3432ea65f5494fabe66ab))
(k 8 13 0xab2ecb0dfd732c2b9acccdab25256613e55b4c7f2a4b753d6c4ecee2cca9aad5e5cd6f51d26bf09dd84d12b4bf5d8a113f3b518a5d2567430af4589f9d9a256d3b29c8f5e893122bd2949f916995f8bf293611a235dac49a2cb2939344cd4fd6d664fc9f545352ba4fa3ca70a9b9935546c256b34245b20ff51277354986322cd38a937d4d5ebf03f11e6f27e4e4e6a254af55737152264a55f8a750d7a5b8b2a77432fd7629cbf698c92f5370c699a9c98922bf5593117b1d09948942d70a1b99b2a517a4993eaf59cf42ad7e5996e2fcb32adb22cc244a34eaec9aaae7228450a76a52bc5fb5ebb25))))))
(br 153
(br 143
(br 97
(k 7 14 0x44d653b2b6cd19a9d2c6a59961928ed647d558e9264ad2752aad89556dde24c3ec7439cc7b5aaea6d8d4f18e5ad77abaea2769b593fd44ac9922ed4a3245093b59cc857aac9dbe82bd562ae96832cd5ba987b52d5b2ae6f2707b2ed4b7187b52d5b9b94b1ecbb4eadc71859d2d5b9b94b2ed3a5446c99a908e33f2829d55d0c5d8915544eaece5398aacecaad67224ed964eccb56e9f35)
(k 8 13 0x33d4617a67a7aaad45560c92f5575198a4498a76a50a8aad7a67abc1533515154c7454cc54a156ab94ea0d4455d0c56cd59a4dce315246d4455cd55ecb0558ab9eaab510d12f4cfa8cc49d99e47557274894b4dc569518eaac25e91a8b4455a76bd11a54b2d4a0ad475577d162678ad55d4cb1dbc93ac73766893a6acf24d5eb3053aa6a239d530ada8aaca8a764e2ea4c69a56d463a2a2a915735159a8cc45d4ada8c7439cb7639515593b275288f27493aad5ebb))
(br 147
(k 7 11 0x48455c94a1a422729d92b9cef13a578ab98945a1c5c738a2bbe7a167173be6226ca5a189d514af2969b4ec9da7c4ed4a4e5254f55eab83aec7793d50e2e2bcbd2a6ab83b4cad8b3a7a862eca2ac49ca75de1673128b438b8484729a9211ee749b8bbb5a762b4c9a9d6c5d9622bc9ca853aab26e53d5ba9a54509629e93e4f5435dd160ec3)
(br 139
(k 8 14 0x57cdd312ece3145b3ab64ee7a28459d564bae6cb156b9d6e6232cc39ba6c5e9312f5662bc6f14a8352d762ec9ba452133426d06a5d14a2a7a98a7586ef14515731529314d898a6d762949bb349b5984ea8b3d28b4915ba6cdd86b719da2945aa8912949b1c7535142c59659aac599369d9889ca949caac9d2ca9dd167a04dcc53b3913aa9b3498a7a4e74a4e5df45a4b4c58ab26c4e75968a38d6b56c6192177966bb32c2ecb330d42578bb2c5969b9896b56c9b0a14db0cadacc2c55ecb9bd7c26ccb7192136458ce5560d33952155a4455a94658a132e7290a6e6226eb319683931bea6eab6695f25c98a745d93a4c6fa2849d718e35295758d1d4c592ab13f396b226cabb1cdd8613ac314948848b06c350dc4556724caea5253dd88a4ce575536e2b114a66b442967a335a224c69d24cb4dcc68b43)
(k 7 12 0x156152a51769b9d82853b3509dbda6a9b34d87070cb2f67634ccb98bdc31e762457aab858922bd2624c5364c6be15331a8b2cafaa257d51678536f6afcdd9a2c4915eacc98931a7854a967ad37bc742be9e9d8528ab4db2cd39895150c9b34ccd0acb3ccb4d4d35455e32d5b26d43544d361d3e0e29ec34ec9dcbddf21))))
(br 105
(br 147
(k 6 10 0x45d070f755a52bd16b2dd479ea4b6522e83d5cb4a8a30eae162475075dd1444962ab5ed0c2ad9e98a52a394f4953118685b29314945899f075e943abd4c2b6bb2732951c92bde8662c8bd167b3b)
(k 8 17 0x27b532a73f27a9fd2c9f858976a5956bd9cd0c2ac29eb14999f47a997314a55af68619f47a5c846194fa3c94272a2a1252cc6ae4c67e2731d27eabcc48ea6240d84b29394fe7aab049ce6629d27a908f733c65aaf3d98d168650c48a7eaba8b3d0f727aa3b968a2af3d59449a8e52ac455c7f245263b89157a767250cb2a8ed79fcc4549314e9695767f2528f21a9855cf5254869613b3150c8e89fa964a51692123394fc84d5d2198b8c5253171a8a4ed1ca2cf677171530a9a9cf63a27731908a92764a4ed570bd55ca8a7349a9a86515394fe771d1319dc8455a425493b257795350c4893952936e333c516762af7d2aea4a94a4aaf6ba9cf62f2f))
(br 157
(br 97
(k 8 10 0x1432c351162556a33f2ca9a9634d9359fc949ca8a90921ada7a5ed6d4f4bb4d9312ed392f2adc849ba4345a1c5c58d4b488576d6ba9c6a2137a8a445dd04a1a18bfdad59324a894ab5ab2ef0ba28cc7398d9a7cd67e1ae5dcd42257656bbc2ad296b9355357572d0e431f25219365545291622953b3dc192550d371426ccf44ead652ca49a94ab1ad894a8b5b494b0a52a2cf44e91ea9a52a2d0d762ec9d14a6485dc846bd06b21cd919ad4ca0942544af6c9624ecdc4ea6a2748952ca63f27)
(br 93
(br 143
(k 7 12 0x505630a1506e631d575d091506d238d6f54ebb43122246baa912231d47778ab2f51a262915496928c47953558ab71a45ef512da4255277d2c5b555526a224dde2628ea4449abca5548d7294af9acfc489ae2a4ef50c7791a54e848224463956a535eea3688f4a449aad5f210ef22e8610e55d0c3ba8cb3949632b655a8c52acd8e14c63d594d6ea2ae4b730e651d6c5f9625e9ceb311d55d0ea727)
(k 8 11 0x2c5cb45145aaacf3f292b0951a1ce49f9351269b142a99cc94adac6156438872953f5b518b194659d8553928ef2c263d8cb31ee83a8e7a28a9f2d254d226b93d52894a8a51a960eab39e8727136ad953a1873d0e4e139a48a94e662a1c7454c9498c85df2f15d5152128f39778b34f64e14ae327b5324cb35482d8dee32cc5167b534d92128eb2ce4adaca9e9c6ab24e90a736113d5293d649214e6b3532c258a4268d168717))
(k 8 16 0x4d9531d0ad498b0ded46a195750ea7211532523a54c4dcc64250ca992cbc4d9532cd5254d453647bac68717153a8a4a544a945d29a291749454ca673072823895d549532a7691ca54a8c3895309a8951212a9a58a7912d732463d1c9a9514d4e22bd1a54ab6431f0af9089b8e94513e55cfc4daa2a1ce42f4c79c89f2ae7f2583921494a2a72928bf90bbe5e32421d3755d0c48941aeaa431d22568afd992a31ccb2553264956365692a63ba8c2ad7a2ad922a48d5fa45ef5109357956326134b1222f55f2118e28e46d45355f829b514894ac92cebf0a5a8af5573f8f884a4490a8a85274d12f46497a9f2cc90a124b93abf234324bf55966515398e93998859d8d5d55d4528f3952d0c9c93d27c4cafccb31e125153f4e49f52aa42a53e28b7b1cd96688b32f6a963a6e2ee3)))
(br 161
(br 97
(br 147
(k 7 10 0x9ca8abb16555d76852845d93a16f6556ec2596a62af3da2c5c4d89ed64a5558b3a5917496b64a49d26d76e72b65d85dd5d0a485412c57a2ecc90bba294b3958d430719a9093a0df6b2eea52de52156891cd659b95b1518eaac6b9ca8eaeea71f)
(k 8 14 0x4fd7b32c9b2ec908a0c85b379109d0931be9615153f36423d559ca8a9fb8cbbac96f6528a4fd41908cf9b93f92d6c489455889d2e26bcfe4a0cbbdce458673572af4598cf494a4a54ca9ca537a88ab2ed5117655ee3252a33748856dfd551265296f292a6ababb37a0957282712dd4255cd91353bed247535aca925a4d91c4efb8a44a11b266ac41564ccf52952546b4aae224712ddb3519f8892d2aea9b8b0e544e7c5d94d44853512ab2ed5b6bddc4a55a5ccbf15694ab5ae2b59b6d1762a6ad2ecc92a6d7555122b5975912965a965d5512973f55d3e431f079aa81c57a8b546522e6aba2d519b9591374fa09454dd172de2eea2adc8455976b58ab4f52138a6b1f2daa2a9eb1ca67e2b7214a4bd9365589b5dc767307))
(k 8 14 0x2ed6e26f6b54d571f1a2aeaae9f93f90a72292bf9bc5c97a4294d146485290e8b27e4fea6ab52d7a4e5472ad76485452925e8bb6cce45d8d92f67ab2cfe2e45e5e52d512f6518ab2ddb33f8fc74484a1272a2d949c8cfa2d242ed2252d5c4e5215152252af62f3102b5476b9369333e4292871a63214965e3345a6529b859cde5e5a52f2a2b4aae93a98a315a4c9427f2825067a712a557091ce4dc278c659aae5e7bd2c4de5e53ea6558a7d4d476b856db55953d9b218f88e9ae66a624c6eab4c844f53784d74262ab2a6135752c2a562849ae27b7b153579899b39306b2a5e52565364b133e6e1635b2daab97b659892f153319ed162ecb))
(br 165
(k 7 13 0x494162a98ea4b3714790a4b0715330d364dd53170c5c25632bc31e5f4f548a3364978ada99fca916397969366a6f731254d5aa6c86a31f0a2d1e3a4951d24af79b82eea6ab2dd4717b549412ad6e505872aea2cf13da89475bc744995355848aa59e51d6f312a25b9214fd9f4f1124a5374fd21a894f1fc9560d6ec38f8ef23aa7c7e5ee3)
(br 173
(k 6 13 0x1873f1ef37072aa74548449acaa4852987454856e54cfcbbac6439de5bd5e62929214fcc09b265acb459bc5c26e432f)
(k 8 16 0x14728e9f9474fe4a4fe530715916e67b06bbd5d4f0a95b5513d9165dd1e122bc5bd1ccf26ac322cbb16eae9b254aae7f1f26e5cdde928a7a63518fcbc5066e11655c26ae15998d9467ad3474bd579c931474bb2ac8d262a916598a6e7e1b2a4acb371ca55d4967cc68b1709b6195648525a38a3abaa9098a8ea0aa6135712a55a522ae624c49ea6aa0a62ab7bd446199e5d898e2d6353c989ef572a254c1c53d9261a5d573f1516189ad3d5e2a55198c863e262ae83f92e4eaac61aee724c68aef0a0cf6122ac991f4872ca2ac992f4cf9e962912d640a9662a924a5f445996c998d7c9e8b2a8f3951451ee6b2cfe6292a429b8b91d18721242f7151485962baa8c253f485571f0a13bca957e729f89b90c5e6e23f512423dea23be733153c779498bd165f53)))))))))
(br 132
(br 141
(br 74
(br 162
(k 7 12 0x3bcbcaca4ecc52b20e25eb79592398d445389bcec244a15d967175293214a59943435449b619655256ee3123a18a598923418ab30e562f41fcbaa54892b06b7f26f692575323592d917a618d99b8d92f65747)
(k 8 15 0x4e891122a10ad48ac2bd2a6eb4115148ce42b4aa4ecc49c9393b93993aa632c4c55b8d0e6636f654d96c929363ca9394849ca436d5e4bc9b3490918f8776ccc6ea2444493ae356d4772d34526f21ac5944842d0d3976883a5775a38a5d0c65cac95a9395a8c7447ce244b22b0969a588f9fc919ca622ed4747c8f8ff394c45da8f497291f23f39524366ea57ecf31a686d0e2a89027f5a422549a8a463b6514959cbf719da51d538f91f3b43268298a938d3688138c71a3e3b2a2769548f9bc68a2476a3f7b14d98a92526ea5fe34fe14ad3344a894a50b0cc91c74b1c68fafc5298664d9c2854a53967768bf344c98fdec529a264839eb6a3aece347d7e526cf8d489374acb2947a8d26d20cbada8ebb38c619cea9971a3889a6c7e424dd4754d4d2a291a56908612059a2357f410491ccab4dcc41688d40d25b355))
(br 151
(k 7 12 0xbb3652b192aecc4a8c7cb0a929b8b74c4a3cde9a56c5bc7ca3cdebae5282a497590ad24dd490b1992d998a93753969a2a32b52472cde3a852922ce569b9293b4a4bbca3cdca5a822edde5b9531faea94b1a72649796c8b3a3947326a226d794a551988d9544b99b3372a254db2efa78af32cd92e6ed1b23655e65d445e9b3479582459e4ad315dd469345)
(br 102
(k 7 12 0xc324c9194aa3a9c448ab49c7c98a3aa6aca4ed49156aa505313a8c1cdd2b42b3c52529154699d6aa24d471571f0e24091fa0b3ef66d126093a7cc537678a0a94a0d94a9a83552ab4d8f852cde8ec712ba88892344696655941569d45989955a14226826894340a62a5aa856956599d455a169ad929a428ad394a695a7511a5691285aa844929b095b5512653d754b21)
(br 165
(br 144
(k 6 10 0xbfd74e513165585aea94b494754eba3669b2512b29f433bf1e9dae7451de14ac0b64e75cec2928a9c7d7319ed95688932e9b55)
(br 162
(k 7 12 0x1c4a14c5410c92f5da9493b390ab5e8ab5c9765256e891672332c83a9259e576524a77a564acef25691b8943196679b2711b2a12ceaa904778d946a8775b0a825e6628713a28f714c541718e738d2951d76324bd275b2bf)
(k 8 16 0x494528f4551b49d0699ce3d99ea12749b9287d26eaa21525b29ac5364a23ea5aaafc528811a7312864a526aa8714d928ab24c6d494369d444a16aa7291f496ca51c61c7ce35f898a743693b39544f224ade93a23d0abb3b4619a649b3c52722b8aa298b8d0e179a4a9b2524b65297629123a526ca2dcadd2450d964a10a4ec969a3bd4314ab7aa9750cba6c942764b651665596f553585693b255557e28e58d47b28bba4c951d10a92d3494a635543b6447525c89734fcbd496ca34d9615b555249bc742dcfeadc94f224ba71da244a1c889bd39745b9dea8925a1af25c551aad94bba774f125a19a6cb4388ea944eb9468c957f69)))
(br 144
(br 82
(k 7 11 0xa3d85512a2ad8ef4def241cef4ac95a1cbfb08a8aecd998d141e4876c94728f1f1433a8f21e48742b66ea2a6a3b6529b08a9a8e2be531f112438f2d956d544c57651d4e948ef50ca98f91f13b48aeca75f8ef47c47d77314393b0ad76cc4f35d23e2ddb2366762bebb1a65ba9c5bb668f25)
(k 8 13 0x11d27647e8298d74b6a634d12928689a6b9454d4f51ec2a885c6829de14e5a693b2f33123f411a964aff85aea1438eba39d7d1775f16e69d868e5855da993b19f3f51ca3b6a75276a1a8e8917aa395ad9a6c944957357996739259d8a1cecaf5c871e0c9ba574715f5b1525c8b9236c35164894aac5d9da94aa49290aaf0855da9c48acd7a584a1aecc90e2b0cac550bb3668f25394648b75d92995a1543451514d92212e53d1d314dc30cb34b9571f0cf42a4aaf5c87d08a2aa34af934a6838a4d23da9d4dcafb79282a6a24a3a4621682286851f48da6b6432d0a50ec2a6ca54233caf5cc6794394943a6867d468e50ea71f136a1aa2cb16e2cc9367846a1c9b55b655a15a8924c73d14bcc947399224cab65a155355))
(br 95
(br 162
(k 7 12 0x9d29c930b3cb94f4994eadb6450ebea7aec4ee6ea7965546bee31b253a0e5c64a95d1cb0aa2c5937526f22e3252e34928f2baa93f2766ccdd5fa1e0c98aa22dcc34edc645d3b6c8e71b294acb3b5d869d8459b449bd468f6713b52952b3a9eaf8a6d6c9dd45764ad3b495b24945ecae8f75)
(k 8 12 0x2822469294d74a089d989234d10238922505492fe3bce4c1acf7b5a6ba1229d23f8359d75a68b9122a9262408e248a75cb6516e7394d61881186c91b234ed29ba4e7629f293655b918b32bab2ac271204af97a2eee29116ed1a3c942ad762b5b24ed478f8b9122a91124ee52ad72846b245baa4a3ae440a62ad92d5457912539260f73b51c5d9572313655d0cb311a5552538a4d8e29c40aec9d12e539265b28649b1ed217749176930bba3c7cfe1265769317272a8955a08aae7d6798cec9d8aad06b62633ba8aec579415d94f4715228755a0925a3c7d22a5))
(k 7 13 0x3249da8ec70a9205223f92ba28ad12240a95b211e915e94363aec53931638b72edb29b081528e2a88c92b4a74d8933fb2c29b27be95b4ec9b32d2541d2b2ba2de8b43af943123254aed226d51256b7aab0c4ad76a9892a9d434ad6e618a2a95293b67614f254ae8ed3)))))))
(br 145
(br 146
(k 8 15 0x142bb14aac861d5c87a5b8cf71295d85eaacbb7b8c7325c68d0ad3995d5154b5c91f3dd4a2f4a7988a534531408874bc157398fa8d4b1665ebdd2229435eca9d2845c8894a55a17655b1d4a594a54edc42957f3114627d7627c93598e355b44e22e291284658c35db9c52a9657d815c6b2e33dcfe2fcbd0a52f63e7baec53976948bf2f5eeb317e51aae4bd8eab12252da2e346d0c52e5222c5c93b4b2524eaec4387f5f88951aae3e2744397f591563fa8a50d5fabd2dc616651b4455af4b1afdeeb718e3f92265966122bf21c98cbd562626117f654a45ba2546296bb252ab23e94a8e0e21ca28fe48a94ab2dc2457e55d974b10248d65c62dcab09155b5c48af5eea9146508b34f88f2fca75286b23c95ae4bb256b3558a3cad435b8bf2e529122bb29e0e2ccaf2ac3c8792fd22a516e21cbf52ae438a6248aa5c6d3)
(br 155
(k 8 16 0x614365634fd2268949b08e5292b0a967238c951c67b8753674aa5396b31d0d72a2c9a0a922c3211af244a75693f31263392b297d247ba5eac9223dce34f8e364e54af96e50c9fbfac66496154673855287f224bf14665cbd292b2e372d747397e97a8e50c28dcf512ddb21536b4fccf97950cb3c1afc30cb34a9432cd7f59718ab1475f1725e8c9559c613e6bd5d6159d442f54659d0ca885e9f6ae2e6929db4def45126539b25c4d18f84c7122a4b756d5c6cdfcc0a8268d0c29652505da71ce42a4b750cd3a0ae22dd434e4e725663c1ea2689450f2a51da6ca56c3835f893099a897e30d122b4d149c7ca3a3ea716e46b659a39c932aee329cb090a56b664215e324932957e27d72a334c52952648d35c87f3659aab1264e53e4754927d56b37b857a76a4b8c73a929dbdd1f28a9fabe5bb66b355)
(br 149
(br 170
(k 8 14 0x2ecb32ae90a830745c9fa0e8b9173dd03450c3b78872655f40d4c8b8a8e54a0a34468b75290b7d54e3e2a4a115a3f96e549a79527ea354c529424e4855495a8d7baac5f8ab30d9a20caf2654628c56b342bd4abf8395714abf3362e28cbb2cc52942548b756aadef292c22ecd32ce8e19a3faacb3aba7e2ccbd9fc55986912eaa1a8c5596661d5e3e3354358476d5e2eb915662cafb7a7e2a52d2df458b8a934d6124343a389da862bf26b7d1d5f4fd4e3667321c566de9fa96c31b34f2bd6e1ef7508d34f3e7b8e5baafc2dd0657c84a795e61d2eaee3)
(br 162
(k 8 14 0xbb1565d9665ccb7d6d495b51a2acff5116b4fd925e97e13e7d4c4a1519761cc216de1f6af6359adc9494a978d79f85fdbc6bcfd762f56f55d67430d116f9b2d66894a7dab99f62d634eede4ee8ed30c31f71652d5751dae508bd30ca8e1c61dbe8707083559762c6d3085b1add43598bb15ef721e962ec5d966f74a9432b77f1eeadd5c59d1d7e366b3170a5285a610657a95a22dd3f648a12a6422dcb348455e8650967754a853f167d1295493a52cc4abd0c296aea3acd7e53d4725357a58d350ca3a7eabd8585526b2e3)
(k 8 15 0x1414e4526ea2a749caa54a18baa54a5395562faab38ca1d4f222de52ea775b68bad46c22a671b0a95394c29caa5a4840d4c448ea5d9ee6caac57e8e53b8eb31d17e546822744ea54a59c87f34e921eebeaa6519b2c6e447b9c7615b458cfe6996f49146c197b598e9531669d14bbdaaee3146bb1575fa962dd472972d94166b938caba1899698a9a8c28d5f3f9a675b2854b177f28c6886a308eee30a35b9529d0b7558ad4093a2b3894e459ab5c7534a8d32a44493ab748469abe5493aaba427f13a54d565948927572a3428484a3388c32aca33fd0c7192154ca3559724eadc6468627662a914e635573fa4251b4d4b2d)))
(br 152
(br 170
(k 7 12 0xe318e5d9b226521738ab2cdee2dead53ce73dc526ae909eea5b8cff511c638ed62cd165455f58d5362c6c9c76b559762af292db51a5adc7b8912845594ab9265c6d30e3308bf3deca21561264ad948f71567ba96e35eca7abf5d486a2a9)
(k 8 15 0x5056db7aa657d2725485ba939524a0a93951b37552cb4b095fa1a5e9c9716349112f5692fceac2bb1c69f2bea8b272a5446caa2a52be93aa275ba863adea9d44bb15b2915a9caeaa5b8dcb5d2e6b095396973346ba0e39cd752d18f5ef129cb9450db138932c48dab8d7d5be72a5254575b13898fc48d7294954ce444c92a5754af75f82054a54972e32df2d0993947baa2a55fd76ea2dea9cb4a997ea79a35d66d9450d215f8bf366ea364bb4a494adca924232e5ebad45ce17ed32dd511662fd77437b8c9286bb1722ad53210c951eae9ca42295ee296eabf252ed94913b57e0d2dc745))
(br 143
(br 91
(k 7 9 0xa128375282ad15739146276963d89d4584ecbd76e50da475556c8c30faabab8c31ec64aacbb3f8365568951a14b29392ee82545413895115a5dd05022ada24bd42a52965d8f6409572ca449b4a3558a35953a95)
(br 84
(k 7 13 0x19757634a331c51ca4c2ce51d0ad96a049ca44394959ca8428ce5b28519cb651cb5dc2957aa8604e5aee149c92956d56f627272d545593a95b6d04b692914b39aea3a18e56d042ad8f391564cca6ab51)
(br 168
(k 7 13 0xc8dcd792c7491c7950e22cd1a3fb94b9a9e5bca9dcd4fc892f4eef22f4b9b6dd44894672939286c8adb1d38851d0c5199ae53fd94171a1ab78b38f3ac2ada94851d945bd2268975c8b0aa5192e59c872a347fa4d74366de13329139bea52ab2e49caea66b1ce2252a32cce3272639c64e6de52e52ab468639c655d0455ce44194b4cca4ff55)
(k 8 13 0x97b1caea72a5a8c28eda538569735d52e82812ba664a7aab44a492f52e82184a39ca449c8c72cb292caaece454d5a529731db893950863dc4ab8c7c2b3b655b418ea5ba8d74e57fc28a5ceadb5d2af55a096557455d55a27118e94a728e8952956d172769cb65132288bb294e35d0d9ae8ababd56822da5198f2d524569925d9daae9ca15757aad050217f5d475492ff394896d555491565ecb52914a7294739509fc3954914b39ae8bb18ee32cca4a829ca52abaa8a4a3ae52544e53fa0d56da8d))))
(br 161
(br 113
(k 8 13 0x64d7432d85aea14e517232553451522dc5baad5b5512249ef65468a324cbab864d152d6c855a7ea72dc96891aaab4aaa84a990a54539725b96616e5292d64d1576f728aa484d96945255b257d4f4fd576586112256a3b953948d49afc4f8a0e54ea5554131e4fe0d0e1b34f2aa9cd5d56949494753922d8faf85cc1cf72535757c57cf72668a3deaa21e0887264ab29f714a55f1d87baecb72e4c30c34fa2c93881abdecafaae93e3d122de7f4b07521cb2aa2c1aac9fdc55f8e885197390f72fd4a72d04b2b1749ae8a132cd92feafce54b1b33faa9074fd572f2f71b24493aca8874eefe72e0d652bf5b2ae9fd468b59)
(k 7 13 0x8e89ca96ba4854123cc7aad84aaca418ef64598f6f14a5e89f2aab8a94bdca8e729ea52f51a5c9cb451725e8a7548d623b612cb2917a5cd16762f4669733b17d2719a8745a9631e4f98f611514e6aab2ca49da525e93b4a70eafd1576a30c931cbd518b2ac2b7b24bda597e1275128ab7d6d7635d390bb5197e66d5652ab252538a4a94bd5db4c4a97e949b21cf21565762ee4e2eda6c3))
(k 8 14 0x34d6d0cea3c7d2854a4e6ea72d74a5abe69d94af94148552504d169963a8d14719da296ba4a68e574a8c7676a08a90bb69d04acaeaa5ce68b612fab0aa64b455c9ca3a8b513f8a2aec63b8c9ca82ab468e328abb102a3a9da7490afa844fa3cd75d8a954596116a9a1c54a54cd558a2aed2951da74f1619c9410ab9da735f4694513256ca44c95b411575598f390c7a08c79c9fc578fa49857afc935bd76719568da8863a52a311e2958ebb1396498ee3065d467294aad5225a94a72bb14b5daac9930da755)))))))
(br 149
(br 143
(br 170
(k 8 12 0x2c71715e324d143d1c5093255d4b77aa26d56fa1b0c5791a54b3c469de54cec21d47287175293234441932b32ed6e67850d1240a947796e9928587291522db755b9de18769a1d4c8ba76649a2679174eccf598c933d7658d6f16e5bea3752a277d5c4489a1fcbb2250a50d0d86b927aa49312433d4e65238eb21c7514e68225225ed743618c3234abadc9eaa43365255dc7438b857a145bd44b1a9e57a3442aa59e2a28d2a47ba0f299d830cd177adb7541cb7d0ea6ab)
(br 178
(k 7 13 0x13a95282396fa7f2faac895215da19e61d2d7d8e9ca5f71a9119ebfa725fd754e56e33d3b548c377a86252ab14b55d4ca9a52c313a71951a9a52cf4ef621d48ea5aa53971aa31da33d47beae650d29a5dec16ea134543a98b3a39171a35351efa27aaca535351e975714919b91a885bf23513bd2229751728d12858596838ae42e68677a8291284d898b4ef12bab467b69)
(br 150
(k 7 11 0x2a6ab156ef1861775355d0c30cb7408c322e43addc630cb74e959475170e256932ba97668d4d56951de5b855d045c546abad353c288138c318a9b5976ab27a44ae6ea85186a3941474c345d565bd3a2eb4745d7228d571577513277b12b72eb272eaa92d2a48ab9ed0ea6a5)
(k 8 14 0x173414e498a9215775a0a542d2e332abaaac4a871245ca2e44c99ee32d65bafaabbae4452eeb6da889515ac29caa5a48c2a94b6dd6b31d0c35c9c61a26f3b5560a95055671a452116e54a844e95671d442ccc35c94b5a5c62a6b9a82b4dacbb55dd50a09933ed664d440e3a8aa76b3254761d0c4caa45d8996193959addca0b7b496b2ee82e32b24e5925ba7e5d96968aac648c95596e9d4a897d45491de4c52154d4d471a3590ef2dca9a9a8f4b17d2a69dd4559559515c93b7305f6d697aace30e2b906cdd55699153559c65cab6a2acd044bf12284e32e55a132c4aac9d4a70a50dca4ed171c6beaacb9bada54b3d))))
(br 139
(br 170
(k 7 12 0xd1285490e35095e9dac628469986af32e977b25ab193b58ef6204d1524ff8d0af55ac6a5a443465a34ca950d965ed632b7415c467b4676a4d14285711892b67ad1b598dba83467ae3196bba1834676b9cf529b0da4598b3558ab2d65599661a265220d495d4b2afc4c9225093b32ca1b09a33d2da21c9f69d9dc62acd32cca1b2dda2e48d166a910aa2902559c659add9f57)
(br 162
(k 8 15 0x552559d1b16267a15692cea14ac96db4dd44a90a728af27a4adaca54a56e38cab3f8e54da645959d526fa9bce4274f73654a197495d85fdaca59b84a97e2f5ef6b1b24ea942f6764bcbf3ded6a3aeed361189264f72fd67b2838ccfcbd96ea5d5672cea12bcbd152cb526fb311575ba8665cbbb68b2aed37b09435256d489755f6637105dadd0a2149cb1242cf4a4dd442b3aa4d66fa2845dd0ca19593597eb3a594314a978a59e90e5f92a6f14bc12f434d0aced66d29bb445fe62c28b2e5da635cadcc5de0cb508c334ece6be75854c6f638cd91ee9797f292c22f6ea9caeedb41)
(br 178
(k 7 14 0x4eb656913a2a49d4193f571524ea44aca82505434a696b195f58c55d2db214268cf6d24a52d2e31d2fab1a7ca5ab27ba0eae5a55752ca5ac6abbdc5da1d22852ae8e97b55ca09422cda3699e9d41dab58835bbdc7696ebb558ab408c316eb32ed3a50c7d186a12cdc6950852845bbd8b0c9db228543b486cc9d5f2d343ab91d54cab166994e522a5172659864ed7e2ace34e866aad9e5a5765a4a1d5e52e5)
(k 8 13 0x175a4a54b493751eb2254a5a4c743255655dc61aea0a444bb4249e82a10bb5595f1563c90f6971dd50a52c68d5c2ed565ad5f505c7750c9a08e327543854a96735d43296b4d04912af311c64e976a1728abd84d12d26c8e25a682282e34897568d0c2364ea18e2a092250ccd2fda2b3272be8abbacc438cb9b399650cd34b84ab8dcaa152cf45bd532ed5671969675891a240ab44e902a087f50e142ac81a98b3285c7754a9755a4c2aeb574289d1678d15a4cb64292e3bad5c38b2a54cabbada54b2d))))
(br 131
(k 8 12 0x544a91533b1062a53b51a7c136b9252af67b4c20cd328ece4a542aa8a328687a38a333c879d89da8d434faec93906565412ec9e99b29698a0aed29a1893bb4a192d526b248682bb1a6a1ca6be142aaa0c57a8d9e554a10faaa93d234a950a8c5395f5dd0e762bcbd28a7693a94b5c48652a119266d5476d0ea6ab071a889d4d9a62fab0aa72734c4ea6dae2a72713a94a6cd3b39293bc55a6cd3aa85c89b92f254e9569b252d325a76aca9ec9d4249c5551329252a9a8ad92529d1565ca52a2aee86c3)
(br 119
(k 8 16 0xbfa3a1c9d9525ca7c949254a6be0b6a592d4f2bc87a3929496a6b7049d294cae4af252bd439374a4af4fb4c545493e9ae2bd49aaa865453d4868249d21ac8bd2fe5238cd927aa716f56db253c85252ca2fe4aaaca6be35d5517b2717b292525b87f5ea8c8ea5493a5287a98f721d212aeaaa633d2c6318e6a1afca28c94295e50ae476a5253af67617f292531d253252873d97aac5953d475599386f242a7af84a94727a98a55cd5314e2864eab9d8d751c509ec4954eab9795550c2da8a51c9497a9635c9b51ca49695e50c856e284afa8f551ee5ba4ea3d0ca34faec42953938a190842d553114b42d0c90a85c62d69daa7272dc40a8a5cd1d7608942d5ca3cecaf2f451a86524c4a128b2912250c953ac3)
(br 146
(k 6 10 0x1590ab2a4b7ace0c40850aaaabac89b49c3eaa54352cec564a56995954869a84aba96a7a7aa4acd6e2de872f17e2e56e286b7718cf29e93936b72966bace9ba7d664849117aa35157747)
(k 8 15 0xb48fe565472d0565472dbaa149da8e3b6a6952b2b493b9ea945c8a134531a99537696b1c7474ee7b6528aaa8a9296b213b29ef75516f452b2a289ddeeaa71b08850c95590f7352d550b92243994f61cd97b5a557b7842ae4fa549842cd56294b0d16d2a58abaa9c6a25543994f6115632c7329ec2a493baad45021259b25c7d1534bd566793eb359c9da8e67d542cd55558aaa1572556a79112f33c9f59ace55eab7148c74968ab9e93d4b585428ab2ae2dea79527697e152a30a98cb455cf54a112b0af42aed69f976a1035ba94342ac2b913b9ea622dd37b0a968a2b4b751c69b3ca1d4eab210b32d33d528ceaf4cb0b7b599ea3d5c6597a6ca77412af4b30adca762873a175854f54b69a28a9cf4a9a7745b295114b9d0a9ce95e852b4bd93ba8d853950c6798b2be76a3d5eab29))))))
(br 105
(br 139
(k 8 17 0x1470bf59e635717f371766b8bb599c638d965544b5725db8c96acad7316579ae4592d4d8a155976b30b3529295e8e355b2e7a2ab298392f25f3141c96cf6922c64d9176b2ad7b32e6f531966b8d1a28bb5c849b5ccb55a0e41d3da494930329292cf9bd2c524855997e658aaae553515ee2f4bdad2a2d94aaaf655893a5d5c2255659b2e522cc5f96ea52a4a29569baf5da2529894249d94b2aa641d565968abd0932baa527e7a5154198b2cb4a8b495dd0c68aceaa94233ca2aed662454516650cf6923dcb2aecaabb45cd1cb4a82aacf6861237314b4115d48961abd5662132bf2aaed28aaab3e6f3b)
(k 8 12 0x13ea5276a1aa72108f5567669c9f33d3b51e9625455926a517355a9c744f99e5645593ea5af89311e59a7ccfa3c942ecb9ad82e59f25a5861c9529a98a3d2caaa429495792d4e6e2ec55987210bb61852cf4a33355729a1c1c4dd43528a9a76b8cde3a294954c6425ec9f13f432c66ba8f4b928a5287452f22ad669d8bba1c742ee76a5c84949665f8ab5dc95df2f1679d969a5a86142a5988952966e52d430bf52cee4a1865ad57431762ed8697a8f4b2d29ea4a5a4c5a46929bcec3da761769528d56122b92bd0e4a4bb61d4dde54ca18af2f6a6ab30e0f27))
(br 157
(br 97
(br 147
(k 7 14 0x8f13aa1159b9c7cb311e4f5422b33d495665cd4152e3e5a54b6049ca852127aa4d07862435d243595452d3025094d90aa36927b4b23e5d4ad5367a294e5a1d076ae32b6928efa49672860e2ed6950687612d672aca4f5432865fc7d4b292ce8f9655369256e4a292bb474e517739a1d4c3b48ee152a7287293f3d4752d5295932471a964b37)
(k 8 13 0x224932ec5855538d445d8e32ecc638cd92c2a2aece3430e2408992b5229b17ea885197e9ea94c2ae2a9d5545a193d17656a8ccd2fd372927a0a350a4537251564c5224e94b5d89d2ec9b95d98ded3614a4298f7b6ac9b8ac9c70eab9cd630e2d9274bba1c5ca08a1506d2283734dcab638954f49ed654b489751134d9092108faf0a5325599eaaab28938ea4419385ae97f9eaab4118e9ba8eefa8890e0c9e963aca4291155569929c9774114a3c9726c94144976bd272566e2246a250a421ca5dd7682710bbb492290bbe871f))
(br 93
(br 147
(k 7 12 0x13f432cca4946254bdafca3a1aac1570747d465952d2cb412ff69a19662e67328c52acf4ec709ea3e929ec9ea4aa1a3e87648a8a454128487293175284aa3c7b11fbd98ca4cfc5067aa4c5d56e31cab294a39c55bbe4a5cd632b252a8e0e294b2d6547a48ab39d69506876128672850cf54a50c59942a5b2ca42b3758fa9262c92dd549475393968753)
(br 151
(k 6 9 0x14345ca594f4c64217eb38e945948f7297294f64aef153468a9dcd4152dde4a42aca7639676f2e753a18a9dcc9ed0451d2d531f)
(k 8 15 0x146b19c7592fc4f926ef2c6519269b09171926224529853d51aa44f71628c6bb381c54a568d463a8b87346aa2b473152a324d1e31cb910e55b8d610a8dd57e9eacf45a1c7428687b38a1a85419e94315a4ea4d7e2a427eaab2a8a52d0d472913d3a92a4753d529ca2ac64956e34a6aa20faf0a55fab231d26912ba2b67aaad04e22f454d4e63aac937785198e90dcc63d5451a434b1592ea83a735db993f4e6aa2a691484a3a58a9dd6837b15338d2221cb951895296422955563d4455bbd5228c2a749529535ea1c21cde4a57e930c961d4e839ce39c8763aae871f166a9b3624d6354d56555415fa964c4a597eef4d8a9c7d3d28331262192acd4cb39ee245ebbd520489bd592f643692a68ed549c95d9096398d068717)))
(br 101
(k 8 14 0x253070ca3d8a323a4caacaf2aa8eab4b3488e354e831f0a717ea312639d0ead2cc4890ae193761d6f39ac651aae3e09348a82ab10e4993e45ab4b38b84f55a4f56556d56365671714655541569836bc90a44aa993415589959c7ce3430a1568ad978afaa3551f45295a50c945694329839214bd071c7374c42b5da7bd0e2e9b12929e3a4965e09171ab69ec94a294729838e31264c53771dec71d0e2e14663d5438d2251d2d371c6a9829d4ce326e932cd229094b505375198f7b2a67192938d3751a425558f510892b4bf38e6e32645a44c7156a3a0d0e3ea9)
(k 8 15 0x15110a51aacaf31c51ae45598e468b94d8a333cb931d5325050b1e7a51ca45597232455556bf9bbdc25d376498e21cab5c864ad29b9ec31d4a8e89ba96bab2a4464d046498eef27aaa9ca2992a55a36a22fc5197e871925c97eaba18b91737b5441b5215588751b24aaa829bb1c4c95643afd531f08527442a7291558a127d7259852a449d5f89f3442149d5598e5cded36242c717b27e7aab2ccb905b529725988d27556bfa187ba7aab27cb32e49eb1c558ad4cafd53170399255193687302479ed92324b9122bf1725fa1c2ce7aa4c5d4a21cb907b5292abf4c815e9152939acafcd117e518624feca4f5377b89d2a4a39cb25561933d52d5915e56566485571f16655c5d9f27))))
(br 161
(br 101
(br 139
(k 7 13 0x4197e61a94529064a53e245164849ba4526ad0936690a216822431f24d22ab09356932a0922b309ccf472d744ac749bd555a24c48afc8fa52c35284c50e49a9449a7d7656456d22ed27a769b294a4c264a53463e9ba249090a4bb8d5626e98ab48eaab3d345667113d56849ab5da29449ab6527b82ab12ae95b3d2bea0cc5769b26e2b63e27aab2aea2ca5127b8a298f3d4c576504ab8977717c55a6dc6a9)
(k 8 15 0xaaa535326e9484d952a592cbc4df06bb8acab49ba4ea64dc49937acb9c216424fd4666d4d5615a931468726434526b587525485acaac43a965e1673721d86143294dcc717626e73906ad2ecb349d4c396524dea663cbc564931228173864c9431966859791d32466d56a6ab1224dd4655966c33f8acb1d370d78ea82475592ab4173aac2ce6e254852955663cbc6ba3a6492134551155559cf415692f39c45a4d665dd4c29652aca82224ad38d3da9b0ce24dc9b94f73d4c9b8897387f1464aa24e3a9aac9b98e55cbd531f))
(br 97
(br 143
(k 8 14 0x972fc48971389de5bdcc546cb69159335125f8a19ccdc23d2a1c50a529397296d546cb4107f2dac64fce64fd46102652a69494d939371aebfb7d044a946536425fa44294a3318febd45dac58d4a5aca358c8e12a42aaaed27a5f9fc9d398bf2c78b0bf4894663daeca2aa35c849ea42950b666ce6b1a1c45afcac90254d374a54a4fd9954caca43372ef29b5a8d1222e91544b294aaad04a19caaca0a2e2e4e32836f2d729c89411712de6e71d6477b7ec796f6b39c5597294c5d12544cfa44a331694adf6922f57b289126ea355e734b0e5494aaa4bbb449419c94b272ad0a0ab4914e5de204bd294ab28cfe504a31da4e932ab294e289c284588927556718388ba8eaca82711168b9667f5fd6c54d4615a719cca09225ea264216ed0a85215445aefea3907aad067a27aab07563e64a0b8c9fd4eb22536b45e96bb)
(k 8 12 0x13117e9bdec50a929b2ad5b050cf6629d24222cab988add166ed908b52c9b4994b5b8aa9e4bf52a8f2927a8ea7252e52365492f4e750662bb0ab1269b272bb8e87126c5c956e30bd318b92b4a53895f39d36bb908a52af55515650bd459562b576630ad266aaa28bb529c4b2aaa334bf28d4aa2a6e53072a62144aa85c62853a596524b4a6a52a12a694af4566a7495d96154ced27a9d2a6b08b9585534daed2973855ad2854a4d913d55936a5a744f6824f6d2a5aee2e10f9b4e45d8bbb1a737723ab1dac4e5c6add4e0f27))
(k 7 12 0x1472aca99572117251cab5dca47bcdc64976a396f270639a3731a365508b722d5b2d2a0aec9e97eab6c8c8a72ab156b7344c71b2b2afd261a25faac2fd575bab86caecc71b249afe931717e5983fa95762ed0e28ebf4996d5054b2daa0aed6e2837b62cbb2eec5937b19212fe9f6b17e4e50f171915954f649a2292875dd4d571f)))
(br 165
(k 8 15 0xa3c9521152a893160d6d2b35715f415b843b24d12ec67c8758d9268aac5596e68a4ea62daa0825dad53abadc5baa7516196d505572da8d14d56712b6959bdaa4c39575167843bbc5ed6d67aa4a0d444ab06256da2ceae59682b7a3c7c152a8b3d5eb196d3bd5161951324b9839537bcdc22cef5f87bb244392ad120f5f5584ad1c6c8feb4bdd6e3b4a697bbae1cab15f0767959504cf25aacd4cc39da4ad1c5defecdac6a3bbd872707bcdd2f11e83a6f174d87bcdd2f083157532ce7a9bc5c4f52235d469091733eae504e31419ea4b9129f291c6c595e6ba9f5dbd95532365b6c7d524dd2f1ce67a5e57565a98baacb533f8ab1ce55d4c3e95ecf2a72f54c7ea2cb)
(br 173
(k 7 12 0xa9c852919b5ce4266d5f94d1c26ca99e95355c51e7b6d27b5f9695559c72aab3d9495754d5f1ee2e6429b27e282b9d5eeeb19214d90ea998c5caaa520ab56d56427b89b2a559166aacf459a54a6afe2f37192688f7af8bcace77d64acddc59eb35f54d8654cb3d659e594c33de8e2ca295b2969732aeaf3d14a4ad262f27)
(br 169
(k 8 14 0x9099668aacc3253472daa8973bd951458cf5459630cb687f254f625682b75d95712a9721c8d1469090e4aadc4193d4c53f505925daa45ce7aa0d45571f13f12b418f93f50490c1eaa2ec48a42b0aa4a28d196a82594e5b9db48faaaa0861c86e77b1a2a0bbc3b6525065b5f9e8c326c7294a79176872be5496ef70f27b90f6716e4dc86625b45dadd5fa4c5c9eab2286421e55948465a562e27a90decaca424aaac536a2cb8f864aadef3719e6188b9877b459213b4909fc954d864aeaa309cd9592f71866c9a2439467bd6492c85561574d53c9ccc4a6a73494957727)
(k 7 12 0xc324a94d1c5567aac95f51def37292a8a9e2acbb16e8d0bb5b956a95465216ec1951bbd5d4fa69371533fac82a6f67b22c5baee8f1f11f4c549a38bf5667e2fc98af67b22c98a92abab855afc5f957599bc5c61a2e30d8b4583d9877b1eeac92b9b4d9172dc57d479e92ac35d8679871f2bef745d5727))))))))))
(br 139
(br 105
(br 152
(br 158
(k 8 15 0x14a99923554bd2bca1bdce471a4e99a7f750bf49942579335e97baf8a3afe912669faa4528af4e99a54ce6fb452a662d4391a835d143558ab90842aae66157395743b52351ebe4e4a9bed16cacb07f5165609db7cace3b589d13b7532eafdae66136619762cf1665dfd392aa10a4caeea9a28fe99a436ba9cb427672969392737b17321a18aadec669cb3f2727bd752d195528e372aab21a987b1268538c48ae26bae426dae2cd2a9d99dcc2592d2ab4549ed614a5c95f2d49d564e5456193920cbb39474b2a72dcc778bf5b8af76d7d41a99532acc3195396a655987735068629471966ab18652a743dd56b999d5c172a99c757968b9284952964213659aac52ae4b9a76673b)
(br 148
(k 6 10 0xaba95674bc43a5e5f962b51629d17ea93026055e28abf28b67b299624e9fafeaee5292b28b5a693355eaa2bd4955ccba2b3472b323a4cd19a728756dc089d334e53c8b3d94cb55d535d)
(br 163
(k 7 13 0x3942eccf2c4ed96a4226ccb72d4c4e5213952254ce549d4a2435349d0e3bcc8a87674db8c4ac7e2c8ef32cbf35c5940872a4ea526dc7450a2afc242934d994a2a056216b2d48545769c667cdc295ee484c35d8cd4854567890a84bd246af58ae44d9335d933b594510acd396564de7625a92a94ed2c85acb4a9ce4a6ccf564cc4952650ce6869d)
(br 153
(k 8 14 0x335212fb752aaa1aaf1d2e2bacb4173552964224d9a514ab2e5ee205673a45aeaaa6c8449b34c38d0b53f8baace9516b4db345cd659e2ad670813cd65760ca409569b3452658553514958b34daac41a3a48ae5ef650651ee9927cab49d365e8f72544dc854a48542ed091a28e54a9759089f33c9366de424e7296921242912a4cdaa87d32ca11263b47f11aea93a6d6a136b524496aa424d37214a8a1102ac9269b7282ed371b122e3137372e54a2aaafce448952992cecd246aa963afdd448bde8ab115e2b3ab5dd43729611af7338c4990a529ca4e56a9bae868a4ca119aaf24749a2857d14e56b4d6ba4f72e7751755a9cb59a685920c91b5c2d52abb12a58a7e5a9d)
(br 103
(k 6 9 0x4e6e7534ec484792c5222e4b14db8c5cd22b1979a99219dcdccb9da5acc8dfcb5c9cbdd9d57b283faaf2d17baace4aaa8345b7cac5147296b734dd41b29415cef343)
(br 123
(k 7 12 0x13f28b572c6516ce5cd55abcac2ee9228b49b18e3163b2ab32babc8c20c58acc41adc97958e328b2b4581fd6650cad56244b921d7610e8114a50962732ad97530b954eba1975f2c69fdf68a524a9a845da4f2e5fd7158ef3431326554a4e89b55955b08a559c48dcd41556a6295733b)
(k 8 16 0x12716aabe44a2a5a27f5d4b72221c93a7ea2a46eabf1024996e52893a5aa514a93adca2df50e4e5274b458d157f6709d5aaae96a4e554bf2c67f59122a2aae4ed494ff2214b394b54521ece2a7394feb25d55d2aa72aa739514cbcfe5f6f27e4feba55e5a58c5fd9cabcbd75a292d49458d164379173a6b6a52a4a0f24bd32b509b5cf563bafea9a46aa5547f55ccaaaab5968aca96422a6da9538da4e9fad42d4918da7f55ae98152557a2849b92b512261d272877b5aaaf672ae4893a5ad6454d554fd595aaaf2d09b7497eb38b5216b35d25a4ad0e5fd16ca55caa94a9129ab2852a6eaab524a9d17a4e8fe2956aabcb459ecaaaa3696a7f5d516de12a52c844ecb45fd16f2ed)))))))
(br 144
(br 155
(k 7 12 0xb4abe126a52d6a62f457b2ec215e65a7e5ee7561aac74589554993d3b6da4f533bbb5c0e5556d79d4e561998cb0812e56267d2e8e35ddb59126679c651f3a09f9e9da67d2e5b450914999e13e8ea6cb9718cf5755312652d867a1e4b0a4ced172e333e8f3b)
(k 8 14 0xa3d15592b2a2d844fd4b54d5919f45a39c635d4594d544cd296ba4ea2ae6516ae12a872e4aac74a2c1d7a17e5b9ae66987731c6bd19b574982c35558b8d963dcb9bb4769ef7951e774314a6195e5555f9f8cf3b6964b557a98f75e68652d53938b91574b28ebcd4eb22c2ed0b93e966e31265497252e345d9ee71de45cd1e772515e52ca3d4d8f6585e9c753166ab2e6e652c39d4c4a966ab2e6ae0b1b9d4c32d73a1973a9db4a5a5ab9dddae5dd6d668af1437355e4e2bccb2d6555765855d554cd65d0c6b97e35d5e194c5e0ccd2ad974b2eaaaa9649575a9cb4bd9565d99619729166ab2e69659c72a84b3a9d5e8a26c3dd965996db09c6ab2c29294ab92c2968b3aee97451da1ca5d9cc59aacb952d4e773d))
(br 146
(br 147
(k 7 12 0x1a272a74a95743450a3455d4ea7246d611c69ed04a154da454f1a5d58d1429db48b938d395489d2a6ba51dca91286bc9437b8a9ab2b3abeb1285da296b1276a1276d19e9755855f2975d54e8f45050a74a1d14ab7b8ab156e333eca1429d2e459d168eb528a558cfb29532e545a39da21c55a4459a863ea95c757)
(br 157
(k 7 16 0x2bb57050aee7a604bb5568e1365c8bf52a4433d7252a74b57bd145a557514e52a4b554cc097652a75626ce8227b6955cb55089f68cb4a28a55f82ed63457699e1a29b2cc71976bfa3c6c2eb452fd5952936274599525297a4ea45da2ac9d7b89b67859b8c52d7348aae5aa768f3903eac5c66b83eb8ca3afee61f4bf35eff3f)
(k 8 14 0x4e4a3cfc9c99e50d4ba3b0c2c67e23769548f72aaa1cfd6a0feabac4a5394abaa458ad4294a9748b52f4a93e9535997b55cb5a1a46731d2ba4dd5316aab28e9eb0c2453ad79c8d7296b4aae5aae65b590a9968a9ab891d5ec20af4491ae512627e5a0b28d1c47d57a7455ccb8e86b35c7d578af4b54aa91865795352ad56211b58abc2953f58b2cb8d5c5c94a38ccf3dd6349049ac68e6789fac444a1dda286a52e5ef81488af29476b3c9fa732909d4e56347172f712357996a49692a65a586af3d508c7aaf4b4bcbf0abaee965fd1ce333c5cbde8213b2904ea149152bdc5caa74715ea4a5aabcf5a345)))
(br 150
(br 155
(k 8 15 0x9d264b9126bbaba94aa45a8b5c4945147b4e74e23b49325e8dadd322dd532769a9c95327a7194d99d64ed256a5a3645adc515ae4fa4c38a72a5d8953564cbac613d1cb71ae4fa4c9ca97022769b16aa29479dabca2a7a9989da3b5c49a8ec3071cea72a5d0ac44f9165f94a3952b27c4f97e1fd1652e0461e8562811596187f6b8a56648da57692a45892b81a28e52545b294ab12a27563452d676a106d2d56251d3927d2627d3ad1)
(br 158
(k 7 14 0x17907323d9c5cd545c9645cacc66953336ee938aaaac9d38d234cc99d4eb2274b938d539d8cbaaba1174598b3d89c45dd7954ad37512a4adca6693a54a668ab10ab38d53bfa5e334a5baaaf411861fd336ba4e13a5cd5d339d8e52e3990852765627677692e2a9a2a84668ba9329ca94954e8316656956495c9c4fced0ad1)
(k 8 18 0x46c2f2c2ac68aa0ccd571769999f4b067d152938d6223a52986b140858d154268d544493a35cc32bc9ddacbb2947294a5ae44b5a0ebaa9b552776d5899932241d4daae044eaa542224b1275a2594529d49d1ee5bce39d8f7a294528a3f914a9e5e8e54ca3aa79757e66b10e33deca254e52d5624ea8419c9f589761c56d4eb46d255cb51fcd1286722e4a933a51eda9d0b9c8ada2e6aa5b4b64ecb6d159613b3351d5eb1155a2947b6ac69da8499a8e4eb46e22acb913652963566669d085a3a66bb1454ed4a5cb8c2cf972eedacfa0cac3eaaaa08d1505024bd3950866ccc9cc8c67d2e0e2045aa85417496b54d8d31aed159679c635ddb6f175634fe5556aabad34719a2668a19a5ce5cefaccce5749)))
(br 148
(k 8 12 0x50c72aa4556d2b5287390b73b926688934091b4fc5556568a8339b6895893a1d94a1d5caed26c6cd0b54e63a334b28aacad43abce4a1cfec6c30a3986a5b494358c9ba86a4dde665a5339fb5c55e7aa4c9c5f569b3850962af16acbc288daa4b5336da2365899a5fd9e0e139c7abccb2e357157b3c1eaa4e4b6d9468962bd2f2b6aab5709b334d795b2e86264851622568550e0692167652ca65a92ab865d9549b8ac44e552a10932853a594aaa8f5742b467b45)
(br 156
(br 155
(k 7 10 0x2b33329b474f42a4cdb29ca15eb15289999e7d2ccb0d0d6b1d166508a5b68afb08af162a5ce8588af4eccc57d1c57b3f0212a52a747699eb51a258b369345055ccd261e495aa65147fa5cf44993e24cbd328cd2247155ccc528cb47588af24ca14eb5ca591b2ad622853a14b5e9435924d9e13b7b46d4ba396128499dcc52d267ac3)
(k 8 14 0x6693b45276ed2ae4894ae30718fdabb2945b7b3c565ca58d59a6aaa0cd2c53aaf32e8b330b1a2945163595595d4ad6155c932853a5149d1458d8932853b67a38b1475c6474cd142b3aab4567c1cb091dacace67555585da24d9e11b26e7626e4e57e3ae3c19457b8ab1ae27586a113a55a4c7199a6ba8acb9993b2749d849ad63ae3a3d0c7194528a68994a3a46952364babaa3a66a5488ab30c95ced1d0a1ac6667699eaed156a0cfa2ac59a1074a96b4d5742970220e932bd62688b750d153b49122bb96555eb2196a4a44112a9112916597aa4aaeb114a2c59a285ca73a2943166244a9a2a943b943277191d2bc930ea2cd2abd2e2a528a2ee4ed10a593a8449d42e5162578d750d26cd28a7b9c64995e5e942a95586bccd23025692b16ba4e7706bac4d1a28b13466629452d1522af0b76b8919394561a853b3d))
(k 8 12 0xb124455ef3272d258ae33f13750d62245734d04dccd621733348d642bd3b32e66a395556448cf455aa7497b8aba76a4a459e1aeab237435246056999cdd26cd2b29e95527f3741c559733db489eac49366aa42c4fa59a0e9ba862cc9fcdd43ac859da692133a1a0f7511b95a6e2e5222c5024dec369aaad43dd0a3b5522aeb927a76aa6e21db61408595499edc5224dd43093328b352b34bc865926654ca9a9115595a86685872de6e28659994ab9eaa43e961aaa86b558851d62b517649a45a345)))))))
(br 77
(br 149
(br 89
(k 7 10 0x49d3323a949271de9257a76cd266b50a15ba86284af8d94399861aa6a1c953193d14948cd398ca4ed5619e7739ca2a4a5aa853b2bd3b390d19e8cf2ecb63dcb6d949f1ce8a2ec6693b6d2a433ea6558e7273f96a13a285625dd7e672d)
(br 93
(k 7 11 0xf733ca4ca47397e73047b394259ca14c6c6832764ec47aa92d49d3927a97d16620e6b14f52f50894ce5270e64ecb5af53236a58d74c53b9c898bdc9dcf498ad2a5d94a48e565ca68b4313a948968cebe4f4a2d6d29738a1b9ca1524a2cb69625b4b1724ecf49513196a1d06c327a5a52d5893d255062bd2d0c93796e272b293d6ebe284cb2bd494b69733)
(k 8 15 0xa9a8699ac4a1a66b926293ab428a851de92968e6524afcb4a199906b710694a9296afc3dd2928f53318e64185ac7464cc464d1666af0b2e459e139c8b34bf7b91a5265249cf73b45f9da94d8ce63b52927296b3c67dcd063b493927c891a41b3c9cca6a61279e9fc52e7a94b3e8613acd35ca1a4f490de47531ac9922756e2c6be93abc94a62a10b1afcb666ab25a46d2d51531418a2d6d472dacfa982d4b17b99f45a18aa9d23e9af1d1da5cd63311590f256cc5635f19e4f8b155d0e66cb1422ae7a286664e5452c6522865cd654726292a8694a059e1ae50a62a1cf4a3902cf0b95250a50a5b331ce50ca53ac3)))
(br 153
(br 147
(k 6 8 0x74a849d8b9ce54257cf455afab9a534910655abe30ee615775504719db73a495f50459987735095f31)
(br 161
(k 8 13 0x2b43debac0d0472ebc7b9ca913a472c74a2ca42b33713a8daac6f5994b5d88ea633761831eca3969b3116e67c748e8cf98acc4ea6ec3b9a4c272b36b8a6d652928b39619736bd412427ba4662a105add435d756694a2ed6b5d26f45988911665d986932867349186565ae4e4b53345296a66cfc71867aa5d3753963a254cd2c4669ef394a68a4e4e52fa9b95db9e645a8ab30ebe3466e24cc3b9a4463abee915d7299a5ad0662cb)
(br 175
(k 7 12 0x17325cc365c7496d645797156d615feca5665b450719877f46d4d96858b0d42334b3578e33b42b63a4e6b24e52da2ac5973719a748c713e6498ee30e3a0acc4eb0c27f5ea0aee5a0c327cb461dcc30c9faf1867b50461a45422ccbb57852932f71564fbb4618913c95ab12ed9731)
(k 8 14 0x1612c5962c5435548529186b99ae7185d9c661d958f5ce725cca9953719af3b90cf425c68aaefe25ece4eccb719652ca83121a6aeaabad858aacbb30dae5945d6cb5b35ca99063dd5659d2ecbbe85095f5b0e9418bfbdce312671ad5564bb2cd7a085b21476a8417c8f59ce63957faeb2c7199661d6c61b5ee731094b0d2630d4256d415955e1ca2bce23953f52c746695d90cc596476e73706ba0c59987732ae62156b39e890c6c66acca4b0e6e35d3d0a161cdef6b7093648c95b864a7dc627c2756ed7598525926f20e8352d7627b7325ab19394ecdc4ed2c4aa8a40a524ea0d86ef))))
(br 113
(br 157
(k 8 12 0x139162accb42ee5a1ccbb90cf4624ad9691b90cdc4dd8e5d52f273593dd6a2d6433113e4e5a24f5214e586ef25a4866e9e82daed1b26662123252aa96cc496a8b3d23737c49dea92725e448dcd415564a29a30ee6a0c867a5755550662514aea82a9c866f7b11da28ab324c730c38959baab7692b737236729ef4190830c47c38a54be0cbdad3479cd0c5ccab478fa5991d4e69214339484928f790da541a1890a5aa0e1cbddcc54aae7b27)
(br 147
(k 5 7 0x4c53d16a30cc93b8b52450b49272a495f50476dce629ea841f458ace4a564b1988a12c67b2d)
(k 8 14 0x499573916b2d21c96a544bd6a24c58ad67e2a62d686cb0cb58a5e3f98e1c522939c826f7ba98b12d686cb90858cdc9bd8c59a935396c74969211ca5acfe862f6cb4853f4b6a656d534fd215c9532a6a1ce44b6a6adc84a9921ad921a1cfd8759272949294945aabea98bb2d6871d2a6ad8bcab694e058fa1b0d9627b1d27b29b28c1cdc116b19bd8c2ee7b530734a6beb69df5b96896a72a11723dadad12c422e3a91a4d14a29210b19f87b24673650c72467290dcd4254c7bd0c58cfc63c6d210e58da42484f7c0a84a98ab4de862c67e8d937a2d952628f214e4afd145a9552d6423de8b5b17b2ec8b9c8bb22e42a2d4c57daf2785298c9ba4cc3b689bac522a0c6d9613a48ce4589ef45a4858d8c58a425d6daaf9df5b10e58a7a90d4e5b31)))
(br 101
(k 8 13 0xa3a4a5b6929bc74496a633d87451da678adac494a4cbfacec4adabb2f6b6b3ea661cc4495378e8d70d79bdb57bc18d75cd064f4b9ded5f514cd12641b5ea651d2933d874b076a929bc6eda49537bd93726e54e257bc18ed33d7b27a9bb06bda4ce62daed121b687324ef6cf096db6629eaeea62f6cf61cec9c9532ae421229356e8a4851ba3848a4c98a775b51c98ad4baa37450b524526a3ce5da102b11635b1525aa363c9ca9351e520ad90a733b27290c7490cc458d159e4eccf93bc4abb4523a16aa5a2891506772513957545be8b525345246bea0cc57624ab0cecb0a533116a52a7a57d7d98d15ef43)
(br 97
(k 7 13 0x24c93a842868e49a925164a16a9398ca452d219b937bda4ecf24e2b74511f6d838b116a9548662bb2424e521498a2d649324292d6c93a434767839e6213f5ad945ad24a2b9e4b5b51d7628a932844e53a52d9f73145589394e89d51576e79e89fa72a2a4c516caa13424e52151526e75265343091499215092125a93a767a63c93286bda4f5928abda4ea1d1d9e24a98a435b51c3be9673cf5773b)
(k 8 14 0x50c4989120e922e659d6d3b9893b09198a7693a1afc928b32734398b4450a769686b28a93579455b82153ba19666b1fd5b27698a4d8eed28a938932be6224d4941d43668286629d262936393168ca42bd27ad849afe0e56d07a493ba18b33b66f470a949d22a4a4a2cc4fd452e8e6935242ce4f25ad8336c67315a5b92f262cdb1ae6930a94895ab39b97b1ccb6a4cb6d4e0e4a449c7490cdc94c1c2c64e484b19da3b2528a9096542a76516922cc90ab4b74994331a1b3c2d46354e86598bf1cea4d0cb3a29438e949779435160e2fcb3a5e779295fd4c24d7eb314931aa61222fefae75052743988ef41d312b67329623d7e2fec693127ad9de56e624b5219ed4c3be4a18f2d4867a2454198acca2a7217f831a25fa45072433db492546d39aa939a0d0e76bb))))))
(br 89
(br 147
(br 149
(k 8 13 0x2a4acad4a4b34344b1a5afb4514a4f95346cab5089f35c912bca54e8cf12252b6552284b28a54edd4b294badda56a18760eb6b3a86f713abf13ec38a9a5ac68b2513d51c3897345147a9a8b59525620b9ac873a4a74996894551d3d2a6a2d64514aa5b8ff495084fa9427cfe5aeac3f9475ae44719ce832d11b30cafba99a294529fc71d5ca3ad65a55cd93367a4f42d49f2c8952fce72d0f759d2a9e99a5fdf541a2cc492a9a50d53a2959334a9a86f733eca2449da95c627466aacbed166614b6116e52aace35167b39)
(k 8 17 0x12d475390a19693b8ea72ef1625d9293dcbb56eba1a25faee8a0cfb2ce4a0a9aad2ee365f54116735d562e74954eb65dd7468d166614aad25b6314b3914d516b74771cc4a397f2ca5ad8e62263652ca99ad67239c5bd05294869a1c739a2822dc77352e3b432b6156ad27d470aeca47331eb655a96d9156a595b3993945a742fc5cd6d435293ebb14a4a947175ada86bba2ac6462ed47052ce5565dd0c5d845b0ca52e68f5b718a55945156229577750cd55bdc569ae5d850aacbb9ca744e68aaf998a3dd4a2e1caf11657c7451dc6a2cb6773d0afac95b1733d52a8e19e812954708b6793a58d0d860f6a9a86bb272a1aa6ab2b2a38a4afc792c54b3b14ab195a1ec8ba3d6dc62dc2fdb271de4408b15296f6515b5b2fea1961add1e3725))
(br 91
(br 97
(k 7 9 0x14550c4f67213b39486462871d516674b1c64f4e350e4258d59516675b2aea287f5a557af957b69450a56c93d4ed7d43998d9334a4a5a8f9429d9ccac56e4a4e449c74ad9b8655b541a187f4cc66d16571b)
(k 8 13 0x9caae3368b2b1723e99a77852cc545476873329655855ab4679193150d378d8955b5439583c9ee256371d3e959156959538dcc471a56216371d2568e9074552883475725f09d9c8bf968bf31e8a12b7b93a54a5b455c8c71164e52d3c90a549f4b98e8ab56c4e66f1b12a51496516daaf939516872b25654c8d9c93f2366d8c27e5a9ca42174b12fe8a275215c84eab49f15a4fc8d1b13eaa93d5291b13b2d4296d5668b2b6694314355ccc2165aa2cac4b9331b8e9cc274fe5949fa296913a7f1164ed167213a7f1293fcb4549294ea8e274930e6b196d1455a9721918a2c8cef57c4f68a2dd6ca2d2c5d56153539afa872b1b250d2657d434eaae66d7))
(br 161
(br 156
(k 8 16 0x9d2d6cb2519e99d75452ca4a8bda2cf42d5479297f54eba3464c9a3755749d9e91b2425f92c909626397e5e97c6897a5d8ba4a9625f9cc5897f63a28274e254d951f237479da94a29c69d8734ecce38cbbb18bb3c8cb458933b53351e3622c5598e3cac73338c2f8e71b4ed4a29455514b53ec7431db258c6722d1b48852b8ccf2c4f22632551458a953a16247d3b4ed6499a3ea551cc6524d928e99a52bd0d74b12227526a49b24a63633d3da5a2c9194aab0b55e93d6ca3f2b3f8ab28f3b52ddec316a5fccf54eca594a52d6ba2949896268d967a2be99d65634eeaa4f46f5668acd1455d8f24ad164acbb4e84f8ab2752b3d57465a7695c949ed5412b5de3e7a94d170e31d451e49d99863dd4792565da2c92a8a9da592b2eec6d7)
(k 8 14 0x66d5c658689625fc9465a4b315284896b254c57266d14aaa8a1afa12b8cbaf9064c44c53b65a94d7196adb0c8e94552961515ae4ed5b6199eea29465947556b6a5b0c2c59648ccba5a765db5cf207f61e44469ccaaa8e5dc8c4ed52474cd46b2d16514b97bc843468abc88dacac23c8bd28aab28ab0cacbbb18cd51652294c335c6b9e4f79084ad34618a952cf4536eab51734f54dba9ef2129a31d219eb341629d558d7ad9965dd74668912f6be9bd166333131528a58e9726695d14a5ac74b2d16c64acc732cbf0b548c74a28bf8ea94498d94a533558935292b58b34b92f84854b452e42fe8b1d19ecd3991d514256d9163499291d5157a7f10a658ba4954aa398d8638ca0b64554ad92a3a5dd946ca3a90d1e771b))
(br 84
(k 8 13 0x74c8d2b6b99a2ad732d08b52cbb9d9c64f647210b1c75225c99a234932655e9dc6c71a568da768e895d155e4dd3d66855c8d3b1572b6bce44e52d9195358caf14a5cb8c8d92d556733b139aaabaa2c8e620d79cd2ce323a5cd2256c6c9cc8e6e2469525a9ca949cd167a52ca28feba87fab8b126756c8cb44b6c62955f1b065cc53b5289d578a52c59a13aa52c4992adaf3995db448c52ced7e4f4b166972ef2362fe467193338d5635d3258cd758858c8ce39b8668ab6b95f33145177315295535d564c9632338e7a12d91a3671a9471aacb1929ab46c4e95666a63390fe5595eb1cce575f)
(br 70
(k 6 10 0x5142c54a35cf24a468cf4aaa8ab166895d149ba768da56a54ece45793b514cd9ea3f210915157a123455f93d13f2346d9aef04eb5e72908d72bc52a4a38cb18ea447ba1521a289d2c59b5f)
(k 8 14 0x4898739272a2d4c2e65a90a8b5b0b97197630cbb908a3b0cbb9ccec2ad6aa585893b5e97e66a44b59c8bf2f52d2fe9eaa739a29311733d90c8c9e972669452e4cd3d91f2734915e4ecf6762c359516962b45d55f9eac331276acc8529ad96147ca5d24a5cf577330795295e4893b1bcaf245762bc185539894554e3a9123a2468a9da957e5c99b1b272a992d486b625a90d6c5caac61a2c669216b9734b918a2d2c6bac75b2ee6628aa517e5ec74b98d93319b2328a8ec6c4ce5646d339b8a2a3a912567d2e46f632563b8c24ae7a2ee8a2f525274f711b52d152231d7238d2b8e9234ad9a732362564625a9ccac255b23bc8d335892d2153a4b5391e49ca673d255c6c315b3d95b52525a58b12f5762749493b399589eaed2b99b5ebe7f))))))
(br 97
(br 91
(br 141
(k 6 9 0x25c9313150ece874844866e95132595264dd319694736529a4afc4c57e4968621c3f9129595a0c1b3315f85fa9499a544aa8656525333666e77)
(br 149
(k 7 13 0x1fc589b2811768e957ac8b153541b1b8c98931b7985204b5a9a742c49d3f89db4aaeb915f5b56250cdc564d951d3dc4957b69cb451b2143655554d94a3e2beb11429d4dcaaca6da23e9d142e3ac8e316a9d9888326557524af13aa1a2ce4259764dcfe5793e17d0657cac906b9cc529ad898a8aa125498a529d3d8e312a834bccc2644b53d41a85c61cc41b8ea62554b2fe8a5c8b98cd4b2fd3b27)
(k 8 13 0x2be41aec2867290a4e2544757c4aa0d775327e93ab2a298757c835d89ec9c4992b213dd6c909374f6729392151527242939ac27ae5a293d9093d939eeb64f49ed6c4ebbc9faf6adcdca3a729fab71f4593d27abf3bcacada9fa731fa59314f4284a52764a9eb5cb6a7e9cc7d77231de9b91f4de9635c98d253d47d765655f2c22d8f65dcc45ce633d2aeaca4f214a6b73324e2fd379fa6616327515332d2aaa6f3f2d9293654523f3f2524fdb37b11f9fa4f5b4589ea8a94ce5331b2498b624cd94587c22e5299a3ec7252999b337a589eb5cef47c399024994a4aa0d7743)))
(br 147
(br 149
(k 7 12 0x17f4359ca114a2feb24b58f19a58a945cea6a2d65b21c7591068167d94a4833ecf7da28bfd64c92965a2842cf45ac99252ac56192d6c584ab2e450b8d45ac8b938d45648b9142e35154b3d162b48b5b08bed353d51662564c913ea59ccccb08b5365459286ba865a1b28357d732fe6347)
(k 8 13 0x1453bc6cafca38b3aecaba98abb193f51d45adb8c5fc6c778bb2adaf3315b9d84ed1ead27627759adaacac9629d162a571c942b64c8c6b1989474cd2977931262d9277474a57e4ed336bd2451e6250ace2ec4e9de5f8a171ed46b97ee50f655976a58e9adac6461625f9af450ab4794750b8e762ecb12744ebbc478bb296ea3c93ae399cf49188e33c8b559232acfe157672baa28a19cdfd0e2b6a5a1c4ea7c4a54242a2c4593aab778ad5cce90cfb2ab6a3c94ef0cf4cd565955723aa3eed76a597f51eb73d418a2abb232728eaac9ca3aef1c62aee65754d56cc4438f24769658c945e8b14c529bf8bb35699976ab9ca3a5ce8f3d4792927a3c92abb27455ac5ae56d491573b24a98b65292fe8ea733d0b15e9b29dd1d7f43))
(br 119
(k 8 12 0x7f514255597197694a04719765167b3125671a525dd04255764ea52a128aac8b1919295cc3cd5cacaea3cc7e861768b23e2ad76af15b71956b0a8b759dc84256eab3a425a553ac89313b59b28b123c55592244b591aaca5cdcb4a763e2868b13aa2ced4b2ee8e262a2cad53155a2d2c5ed0e7a5554594ce42baa6ad6b24e4909599cb8c4ee4223e73612735327298d16ea20c9f24c51506af94da5aee5a162498835da3c98cdd2912658d155e25b5b4ecafaeec62849ecc45155e50927394a53b33)
(br 161
(br 63
(k 8 15 0x104831acbb2ac558ab750bb2ad7a6706bad856a3d2938d76791565892a52926295b25663e8b11f4a55a4e894c85555296255c9e99e94962bd366f623e6cd65534a49d959ab2ab6933c6bcf69633ce34a53d0a54593b1f558ab4ad1f1594492ae3246d716a589568f5dce456d295e93928eb53663a2fcb392ae3b1c6c9097158521243797187199f39476ca4945557aabc86b6484b1949614c45eaaeb115745c84738b15eb967b452c6a29635151223ea524d475e92b47c9ea3cafb8eb252cbb4adaf33)
(br 49
(k 8 15 0xad2e49da8a27ee3bc8b1276e32ee7a4fc4ece63e12aab2c4e747d4999b2447642476662e4a2ad49dbe91f4cd92812f222c798f8cb4ec5896a4ec7c2d4bba0ac29885d58d953d9c9792429cc7d654f67e5e5654f68a58d7b11fab13e4bcac9cd2c4faee67590b565a7620d762c48b2ed3b9096d58d3b8d94999d1cb093d9ca4a334d95250a51ce3658bb9d9254e53308baca77218f8e312a9717699a3e8327a94976565394fe3e71a2c7e515250e73d4eccb1c68510645c7cba27ad927ae327532a5)
(k 8 14 0xbb31c5892e5d98e7908f295c62b59e1e576911292ed16d9162cd27a2eeba245319291f4ed4a9d2baaaa529295d988d98ec6c294e79899a4c4458ab294972c6eb599283add498c94a5ae96d17667d66aa2acad1ca4aac4a58ec8419252cf55d98848aaf39484d98e8baafce923b4bb19395753d1b31dac8ab2949eac59b3f26215b31ae8c9295599e959aa85895a55c84d94e4cd8eccc2767217652cf42ed4b1d4a525b88e514a9d335621cb65476c22fc9597f750e5e0a7e3957b3d988c1b8c5596252cf46baab5b16252ca64345)))
(k 6 10 0x2fd5b6ccdc6ca360abd667ab12b6bb96cac94a7aad8ad9ac4e9ec4a88352aedae1632d958d99bc8c27abb6b87720cd795ccc9ca5a56e8a59d0e4a9459e8adcc5412c691ce5454ceb2e3)))))
(br 93
(br 107
(br 149
(k 6 11 0xb750c949562ace62764657ca2ab298adc398feefa996354c39a53452745f96243aae873906cd955b51ea62ae872713a5ca8a18c56e4e3f96e73a985bd16472d037abc7faf83fade962c439a555733)
(br 157
(k 6 11 0x23d630c7531219ea4c35c8cc1ac6a9a476d306b19a1566a62ae478924a9e939c4ada8d33654d56a5bbc5955ba9a924ce7b272c291a82939539c9235568b43)
(k 8 15 0x60d5293096cf51f54d4c20d4a5888b548e2a58ad2a694cf5619f858d7c94d2e7215258cf68b4309698d5b20d4a68c6b28aa5d6d624e451696ac94558c949ccc4319ca2c4d6294b165ab73d2731f5493f27a4f450c96be47d53394684aa94328feb1083bf83fd9549adcf64e28aacc9456ac33109d35873418a4d16b73d5b961394aaaba79153dd999b595d585ab5af0e332c758553bd9595b69631c914ece4aa855b667ab6ab33f0d99ec9c2a6722cb3949eea2f4cb728932153a9fd16872327a4f6620f29366c5093a2049d52a0d4b7784aaf4ab2c42b4ef1fe5a1fcefb2cf6be2ac9d141b095b31524a2865505564ecf56e163612b44e6cb3d5264e172a52dc9d0b74191f9b1295b8fe47d7c5b8e5275274b242282931cc8f4a89358aae8733)))
(br 92
(k 7 12 0x28a8da66e325b2b06555931528a56393367aa4ae9075b4a9a2a428d096a92abb24d19895b4ed339e88f08f91cf45fe462be37315f96728b3125aa195c9c5654549eb64b6764b6c64b6a652e66ef332c085656b25b48aba369fa6731ae8850bf73aae244b5a488f9dc951d142a49cf31a28a155d1f1ca3968291cee4343)
(br 72
(br 142
(k 7 13 0x13150c21d63a1cfc52e87332ce56581a191f27133989791c6d2a90daba9653a96354ce31264f9565891b54d0e4a344a4d95854a8448e2a4d0c54cc51f52ce44ceaa5b6b24ce624955524f49b48719e53f0e351d33a1c6e72b5155bc955448e35bcf7a493d49422d1ba1a94b5b89792249cd256224f3f46caf68d144ee7a46c792768ba197d5566321)
(k 8 15 0xa4afcb14fca1bdc496be54aaa508d95747be04a12c6873927e3be37212862a4b2a8e8fd0e7247d3d90cec23d524e5217792b2364abbc549df254868aaf0a2d9ca1958efa495d293454f6860734797f431ee479de1cd7f1b02733e8620c73b389d1cd432b059bc8ad2fd7d506862acafac51ee3928e30f245a7f430c79dcf643272668d97e4ce5615a4ab2c43a0c484f2458b11b2bf8d9fc13b65496724964238ccb13a8f2feba196e34acbfa29c6864f4d128291a3c99ab610e56942a52aefa5764651682e30af8d86c95f454f646bf1b24e56a17f7d5068b2b9393949d212a6a1a931b4ad331538da562be675f133a2d041fd1b9c8b5ae91b4ce8a90d55de1c6738cb392472724f632429cbdc47abc38e729092b93a2c50d6349dc69da673f15a3dd791bd254fd7e2bc8795c6d5331))
(br 87
(k 7 13 0x23c4ea364cd1f3b1552848f92a7a554a195d1448d7e8f9292671b276573111e486da23e3a2fc5fcf507129b6cae8a8d04ea3731098c6c735ed6db382f0e7673591b3bd1656b7153a28a2d4e6228b63263539584b556a5d8c95ab7539d823e62a2d7c98a8a832774b99bbc989494ed33778add8c5094598d4c4ecce5727)
(br 67
(k 8 12 0x2da8d20e9da56a9020d576354e56b728a9f95f5554b9084a9848d4f4afd4e73430e316f2bb3883d7d6d2deaa0e258ce42fe0f21a1842952714855527e9ca434347e3a0814192aa923e95adc6593d4197f439885faa49191b71a0e46d7f439da94bc8ad162a92751e23c5493a529573b0d1d7acf5b9e841a949d15346d522a55a4ea3e620b171a3c9da473d2c616b5b9189529637315f8a9274d11524ea2490a3a952924953d9dafc9889d4f6468324a15d49475c6506628fa188358cb2ab620f06b195ba9d9c2fe734328656d47a9cc65727)
(k 8 14 0x15324d3317f432be929559e9de2fc154d946e7237a1ddca49294b6562fe4a496876312b20f5f4683894258ce458c945fa0f21a196e174952fd21779cc2c4e62d521aa8909c48117e3951b1bddc389627316363a1a3f1d2b68d8cb2fe86998a91967197f433beee25449956419c42fe56a19fc54cab4192a5fbbc4095a1e506b73991f3bd2b25e832b477a5476aaabfb1cc4569314f5424a81fcf33115a92a7b434187f2931b07b41a9733779315f8bf162a0d9c4a95a5fcc44f4956c96b2ad92a195c9c9095512b1f4c48fa636d548ad2ac98afd4b778a2a36bf48c90aac919de83a2c9ca7e8609f95d9d432864f3b))))))
(br 101
(br 161
(br 107
(k 7 12 0x2ad124a526ad2c4588f22c6ea4a516a92ba2c6aa7115331eea728a945863c7c63cf547c38ed2ead926eb1bd96939449a346c962a9a5ce49e8870739eaae3e1633d2636126e94ab5262b5614f6b73f15a4fd5658841a24b08ce728f29fa4c9fac5521cb394a51b331620b15491b3d4992927eb1c1ab65d66745)
(br 102
(k 6 9 0x47ad445926ad12947d26ab12624d4a4848dccc9fb65567112b11d4e67a94a4d568d32e569452ae7a3648927a56a4cbe4e5414c6ee9daa41cd3b9ba6295890d4d295167ab1)
(k 8 14 0x2c4d9394b52a495a7a58ca42a4b19ec845891a54c943de8a584bf24aad2fea39cb3d9094538ced0e254d945495663c7d479ccec2556a2d44f672a2a42b12424852645ab52227c33a3648516b12d50e0b148ce472d14364b558cfca38b19ec854a21c55921569394854558a449097e2452f55962a54685694a8522c36521559394855a91388932e258ddc5dee2909625f4ecbb8b12fa767d121949334a5266c85f4ed62a554c742d50e2c49fa7290ab5224fc516ca9ea52933dc63a43475283ca424298ea527a958d9264e34ad56254e5568ab5fa44e227a24c9f7189ca8a63cf4ad2feee18c22c977197e56e2c99ddcbe4e676910f79e8e3364932c4be2149fbb91b9da955331)))
(br 70
(k 7 12 0x2369309366dcc9e9db2315ea299b21123669af2914a4e522556424adcb1d15e5dd3b266afa299a09358ce5ae11e6309f29ccc830b199a769ba4a8fa4e3a0833e91f451271d28a112b19cb5c91b371211b49a473928b2912146ea646d271db6aa44ceee4392b4cce60b19ba5733579532b33348d9a246a9d2c8ea7a95ccdae38d5314b6b949494589b33757c8c35caf9ecce8b5f)
(br 175
(k 6 8 0x15319b2313d99a464c5c77712a92933a28a2a265254d337b92323a98a8b3358abc1073d4ae66256ab91895ca5124853f5145167b4b54c4792b55ccd62d7)
(k 8 14 0x46d4a66cc54535694c744cd1b98a8a8e82ae7ab0cc54546c978b0cda284f666a53366229733262b0aab538eddc46ebabb9778e9615cd3d1ee2993d49d4c29ccc98a72e35293354d9b3b26e94a3646cc64c51d46ca2cdc98ca47b9623399847a533311e8da531d51506af15e4f8b1a989552c89418ab13f55cc51f4dc9e8de9bcec2b64b4b49b5c2768da4c9f8959ca8a4c8e38dcc52213723eb298a8b530b1a2c8d5e23f4b46d5313b9ea6323669372a73b27a9bd2d2b1271f29658537516460f29323ea6b113da2a625169695ca5af892364ad1b2ef454ed4a52d1b15f2b4189b896d75911569b98d7bc99173b28a66a3a4f53747daf4b071a44a598c6d262568d92b46d3b52cc49db348da5223cc641abc46f3ebb831a94c924e764a44798c8357c744f69695b5ea611249c7c989459eac457ca6476d))))
(br 113
(br 147
(br 85
(k 8 15 0x29296a2c8510aa112147499ce686958909fe623249caf6922052317a6f1ec339ee9fa3e7610264c9545255b22f4b93250a12b3948542912862e662263ab2b77313150f5637cb89520c98b249d9254c65abf25a42ae7022fe523947b9ca6497e9112d64a151e1fc9d68a1c8e887989734b4469161fd22bd2164a162acaf499b249da5abf346567d12b5e93d648a9274915f898e9c892d539262f7122bf9789125a6c8b6a92748b12d47592854392aa5)
(k 7 13 0x12b07348a3c398d62d9fc525228b116631624c9314189d3991b1ceb62748f18c5253a739d8910c641aa6562643bd5d4912a4ecb5168711e245524a8b52447f5293d4c5327b07b286a4a7b3b56d0e27b3b14a7b47891264a52749ea8516c712114279254b11f51ecf09d43939528a5928b3a1e864953d0a198c6cf62e4509325490a4ea1c2f4f6399311f4a141a96561ec958f641a1c4f52541a96b6b7))
(br 82
(k 8 13 0xad4944e4f6153558d92d152a1ce65622d432a58e3252f2fc50ca99ca1d561425c9fca925a2a6728b2662a65a2d5432a6732b4f89ea1499274418f655b3e5f2564f9564bd07632363d8bf959cc968ab9ca1d6f311435a855b64a1ad6662ae7e11655d0c8d956b79c84c6be7f2628d9499588555ade5b1d0a95e9722f5162d48d2a445d0e5616a9c9ef2f152a19925ca1c9555895962438fe5a8734bc8742b44428a92150e585315065e2a4859e92abd5b92f638915044dd525a9233112249d94ada575708d48d242a6632d5fd1496891a292d5593316b2d4f9450735fc6c3898e4f95739a186c9cb1d4686331c5f88764aac3da7d533b)
(br 92
(k 8 16 0x1574cd3f266526369fd74b2aaa9290a5093e4e89e9febe778874f5532d24a3beaa5ac849f96a9083f9de9727e5b1d1322aa7b22d522872155921214a0aa73a4a53128721c09216054224494a8485b2831c855092e4eadc4b93e2d556ef2c643a52a99689eaa4b750cf74fca1c844ad6e4a55277cb6ae27a8524a912d6934527e55d494768a2144293a5a8855bd7cef0ab2f92fb190ea9969431de2faee43aac7b10a919432a6a68b0e6bb90f5b90d644b5562753e46890a7c90aae8626e918c63da7cac9da9199e5faad533b)
(k 8 13 0x17b394845ea7c5e9324e521515624e96abf15646d455f8bd27cc7156bf3fd7c11e4c9c47f5e88f1f43faf4d1558bd2c59e2d58e1567111e7f5fd0c508fa1fd7a1f41ec8b2651e3eaf53e4853d2c59e20c90a7eab1ec875f91b63aa44a9324843da56b74f89da569f2556a24c7919e4fa2d621fcb52155622c90ab446b1ca18f612f2d95adc4b91642aac5e98e9f439454845e96a9f242a2afc4f9215597e24299aac99a7c38afee6292ab156bf17eb5be945aad0c5f855b64850e2bda18ad266ab3fd7c4857e56890afd564fa35231d))))
(br 145
(br 147
(k 6 8 0x1daa2a82bf282d71ae4e5df4932e3fab74332e276664a49d25239ac6b61635b778729aca59fc56992589cb5b5f9971b27f16272d6e873d)
(k 8 17 0x4cce51b4844f67296a421da6ca5395126add4c98aab3da28611ee76a3e4b4f676af2422fcc9a292d48676a52425eb5c5aa42b914a17f455657223d9a29496a42b9779fc76a7a908aaa8acd2765233435ab699b5ebe12242af4b977a3423c7d2d69bafcc9579454cc948c49ea564b162a0a4265242c727a958cac91ab35ab64b44190f3f8fafdae27ac931cbf11e8d91b6493718d7eaf12b9ca42b69dea59d96114b3d4ac9ea56bd31c6c96b3a67a4e63e94afe6247c8f9ee3f93d49a3c7d13a95668bf3348fa24ed1fd72a911f13a72a4c6c849b5e7b3113aa2a6247e76a51558f858a4e7a94b367219ad98d8244a5335273d1da4ed626cd6e420b19ca531f17a93514b90939eb367f432621273d13b2b282185534f6631f6686b23e7f225724e48347c4493b2b4dd5e2348923e1ce669d27e9693da2a4227b9799a4daeb7))
(br 149
(br 153
(k 7 12 0x98e448d4a45c95e4e63e095b3abd066b86cb3444ae4398c6af47c5c94a57a0c4eb5f2eb70cdb195e4184aadc8d6bd7c4e9ca17b9f2f8b91cacd398952c4cdb195f59c6f27daf431a25ea723463a0a564bdc57a55061633116266ce5af27)
(k 8 16 0xb555d1b4e4296728da34358b39acbf7b9398fadccbab727067e46ca234ed33ede2bca949c8d3bcb2afdee2fcd79494d5255552c5b952b7cb63e2346c9da2fdee4b5398fadc2fdb27b9398fbbc7bab72739d8c0fec92e5de1ec7f47d7e8391f6b9312527d28b5547d0706cce6de8fb5ca60e9254872fd3d9685e97ef7a2a72ef25b5f17e3f85fcb63eb70b2afdeeadc9ce7531da1fe52073b2a52bf325ee3b529ad84c55eb7282a592b2767a3e1b254cc42fcc97b9651233d67ab727b9833d5f451ee3fa3e67c742d65aaba8a9ccc4324b92cecf7b931adc9ea6831ca366ca19b393967a334e54e435dda6cd944c67293cf72e2e483b35292733d67a3f43))
(k 7 12 0x15e43a76a91732de7b94c8356ea6345311b2add26c61b33b4bd5b23a5267698af4d149bbcb19261cc8324e6224a4aa4692093b391f2510656ce7316c9312636394afc2fec61daef11ea92dd2615e8f99cdc27f314842c52252c95b252cbd0bd4894a66b644e60ecfb28bd21d2719eb90bf3f93149a94cd948b933527ad89092a8316266a3e6743))))))))))
(br 144
(br 172
(br 145
(k 8 14 0x135574634d92c68a9ad846ca829990a56aea6554fb0d545554f56eea49c3dce55ed0d5f4291d55535b0de453eea72b0a2f2b0edccda28bb38d339a86bde6ba60d4f2869aa66ad1eea0a67392de99d86ab731b250d5151dca5450a4a842aac2ecd9ad9a61775ba1af68a5b457bbc99b4eaa284adabccb9a945216bb9d266a8b9ca8a8e50c58d868a266b15466aaed5c3bcd35b472de69e34d6d15b79ad8bcdd471ab6ab2d)
(k 8 13 0xaab0c61c9c60d873f1865cd1c4192625aaba3ecf51dc651cabb3da74b23e53d1d29655c9cb92a29ab0dc62c49bde4b5a6e5599ef724e9bd6d511266195767d1da75327e5acbb8f8cf2f41c6aaa6b651fada8e47547a88cf17b1d12a3c9b24dd0ac31455ea3eb9718c32ae931c6ada8ebd69d0c49cbd5789f5c85cb3c5cb9d475d8a9b5ccd658556a6ab17266b3da62bc9b3bcd3286778ab69d5469cb46994aba95134f0b5d24e31ccd778d932d2d4d9a74d2a6d08ab5a4579a7554b562bcaa33561ccc618bb34ca1b0d021b35339c9f398b7b3c5ad7659d5567d6c54d4d939a6a1ccc50eab1f15ab6b0b515593347ca1b3c67b4cafa8e6793e73aec48b0d732b))
(br 162
(br 113
(k 7 11 0x123532eccf1564d922b515324449a1e86bd1564f96a27cab5d84489348b4c46caa9290aa95e89ad2d371428e9231b67abc578bea82bd559622c4aba999f270a15598e1223e9432327d475e8a150d9eb90b12e6a293a6a8d93926b47556b62f4ab2e22f6529aa9b7733c5ddae8616a5cc74a8a46a6c3)
(br 165
(k 6 12 0xe717a32d2dafd6cb8abe7393e5ed1c329025c94634d2691aa655d2d9e8ab2f55f29a5ed1eb6b123646ca3a4aa6cb4af5d89f65b64a38d332eae2b6d350e5acf)
(br 161
(k 7 13 0x2f45eded5b14e2f562ab19e544cf55c6c5399e4d95333d472b0bd939224b4bf14e5f946c71eeb99b2aeaf54a25aa52c4aeaf5ae5c85e951559cea52e63648e56bb0bb5599e33d4233c95498ab24ccf2557ad32b62f5265bc9356db21acc5ad654e576f136932735b5885e94a1472d46d0b292524b69b5115fa79cf3d2524a57aa6abf5b5d820efa6f204aadac934d59ec3)
(br 169
(k 7 10 0x56cc31ae7b92653962ab1167295ea8b2c7b99ea88af6595161883244e54dc6c555262d5ee2ad4e4fd274a53d544b8a5232d7b475891b2ab4767b4c3dca3ac4a733da635ce94f6a22acc39398b2fb675544db5edb2b)
(br 149
(k 6 9 0x1411625ed1c556aeb58afa3b3ca89cea3dcc51d9ea30bd698b127cbd518a52e4af35d76545372a294d5cb58d7a08d7bed6d572309bc0aae5353d1cf2925347589276c8e748d475d83f4a59ec3)
(k 8 12 0x14eaf15eb1126bd087af8bd0b95ea2ef613f2921c5caf6b6a31464f9266c95f21c9cca4bd58b0c224939494e102872f49c93f2958b2c6b93e1a6468febd2d5ee4993d538b6d844f9c41275b94ce562ab17b69ac232cd94b5552a2b599761af93d5868e5cccee8c6195ea8a7a6cdac6ca8f9b2aa5095e55daecba792d25a6cac4c31a657aa3290c34593e63aac9a9d26baab5f19b11e672a64e4687722d7b69af6b6bb0cd294af2456253c5ed6d7656d515585397a4b55548d6347252a8aac508bb2455e5eb3da60bb55d6c73d46e62f417b5b919ce4a4bda3a9491abd264fd4719e5cd6ca399e4995f5b5769b1625dcd44999e5dd45871b))))))
(br 147
(k 8 12 0xa72bc5797ad315e252a52f4b13d8bd43aec649625757aa31a61a6b4d34a8d0656af87291e2a67ec909aac55e50b4c538b58fcaea62ba9eaf44a4e32c6a645abc9aa7aa191aac2ae86ad935a599b2a543a98915d953284bd698bb14d54e3e5095357aae56cf17a5095e142cf9585ec8d464cc5b539b0a53235da7c1393eb8ea615f351c65dd753d918a12bca9c9457aeaa8d753d2b69eac2b4a834d9993d574a0d3686067df5565cd3433d729bd045d4b5ad69a92d4e56c3)
(br 167
(br 145
(k 7 13 0xbd2c42f6868726e911cf3d1a665d44a8a7ad92aa5bec2a8d1c5393e286bd5584fb1d762c4a155cbd69ae45591b4a4ab6587b2ac930f249a1d4754da6af19669b34949a60eea52e4c72865e963615d8931334faa6b155b5c6695a5897212a8b12abb1c6aba18719a8af2848924cb177845aec99ac440a4da6c3)
(k 8 13 0x14728e2a6cf24d365ad5f23a6695f5355c6c4d59ea9a8e2f4cf51d538e85cd4cb6aa252e6acf57b8c8d857b8ea626d35546665ad5fa5b2ca195152d43af91b52c9accd436796b32ca12bc21d434cd628e95e9333ea6196b12863caf4578f2cf23a6ba4e8ed31564a96d284cb2bed94d8588f249d1d5169864a8eaea9a92a6c9fb4cbcb8eb638c9bcd42c526d3a98cb0ab35eaab9cd49aa8f511475cef69aaa2d30b9a3bbe6638c9ab3c4092d39ca19aac4a8a7e14a85968f27788321c9f3196169aec9697a1b355389a71b1471632d2f4c62c4754d48512695388932c5de51da68b162555129f9ae555351129f9af2d508d792eb6d555f505b22253f73a6e86c3))
(br 107
(k 7 11 0x15f17347139aba8f231b258855d7c5cd1d774328f4b0a3b2caf2f5626c8a3a86d348d27530439625e85ea96c749aec18e939a95b5553d54a86ab918bd8ef23267531625ed1da62b65587114a4ab4d7629ad94b537432a25ed536992d4dccc69a6b2361ddc8f9292b741536ee95836587431564fcaebe1615dd6c65cf461eb6a1955abca4c3aaf519182c4bd49a96cb09ba1b0d2b48ea76d)
(br 102
(k 6 9 0x2bda661b3c4e56a5294daab64a98d3a1a46a7136618ee48cab57871968b52953565ac452943aa8619a74352e6a46ccb34ca1b0e9a26cd34accb143aaa56c3a989ea9c57ac6476d)
(br 165
(k 6 8 0x1571875aeaa9eb8c6c92b678cf71dbc5eabea698b59f4634ed7472ce555b250ccf365ce5b55596961556e751)
(k 8 15 0x364e32a2aacfc4989561a6e34d6b5e6aa63c61d9c8bb0d1c10e67aec67a6cab5cd062f49eabeab33da633d463bc67b4c659b29b61cac4dcbdcf4afaf347aaaa254547abc8c619555368e535c638cbb136a26786484aa6d86bb17ea725661b3dce38ccf53467d442ad9e33d86e71875742995184a333d671874d06128d8667d445d986e72a373157574987d244a51c7770e3489725297c6995571a1ca394a16255d54a527a95389a6c35e83ad545557a54a144dad44a4c75d986a56cd0c32d56678d34989336491aaca1b8ca38bd49aaed30d32aeaa9b8d3a3a46cbc586988771a2c8dae6abaaeee12755147499f4d94d8952aacf24d2326ad5ae68d8874baad5e1b2364e3431c667cd467926d31263e8a56ca6d8753))))))))
(br 146
(br 105
(k 8 15 0x9ecac9ad2ca5aae2751db19294f49eaac48a965f9469ea9494957b88d7afac68a13a72d145295e6bce4abcb533ac93d28a96ac69f231274a49d5193d475274d499d656229e6bcce461062c55f4527e9ea531d35d27531c65d93929f2d1a265d6348d154a53c6592d6751b53d5f45588af15e6b8af28572b10969428758c94abe8a6ba9ea5919292f48dabc9e95f4f162d717a35d631d49d1c96858d1c99a364ad67a3aa6afa293526aafa78b128a9ca463a29aafaa66f2bea9d644e5433593b3c938a528451ac45593d5094a46d62912c62c69eb59c8bb0ee57926b121459d62b5a289ea85412c65a4b49315924cb228c7936916a109ca8c79509c428d422fce34114218d5e49a453ac3)
(br 147
(k 8 14 0x28c5e8bf529331f8ae17ea3afaec359a25c87d5393623e3eaf5460eee3192529ccb0a8aa35da1c9e88b5894623d1b4d851cec419472b163335db3cb1945518a39593b99a7c8fa3657e5627ab98f767cad0628b7327aaf99f2b518584c9346f677a7f3b56dc6142b128c2c4a35dcee663454b272a323eb146cada672ba9aac28ab1a9858de6b654c9be0451702812a69b93da2ac44fd5f5cea62c53da2a6ea12b6a29af6111faca7a2ed465fd06762ecada8a379569bac4bf8d8a2b5c364bb33eca9e8a9ac6b7670b55890e1e53f2ed465167aa1958812856117d4dd433d156516e69ba8c26cafb49452d556516e69bac666c3)
(br 154
(k 8 15 0xfaa79594da3a56d86b1162ad294a7a849991e2949b30d1d8d8a3ac458b3ea6294c363a4438d464ad9d285362ecbf31d4a2ce8fac4a12ce8f93347d4359618bb4cc61cec5dd65ae38cc3a7a7424d625ddae162a1604ad9ae5cd86761633917333ac8bb32d23a7b9431d2251c50ce53a5858172a9e1429d302916b8d7142e53dc1869d509a339acd744ed4f4886b87d4d97252ced594754fb084fd33579ae8eda452871d8959276a5476c3395887194699a6cb92944cd2931e76d74742767299d6499a474fc0a82a90d1284915797214339528ab778b1244a14d858a9552595791524db0e3f89355ac63a0c39ca7eb152e9eb5)
(br 84
(k 8 14 0xb90b9719458da574719627d762ac52b2c52c6d264fd8747d391ae4d94acb2732b519452acacabcb9122a571ceca2a564fd968dd4c051a9702911aeb1286725154f4ee3696c8c718cb4f94532d1b1394f90e55b8ca2a7e27cab9ca8c658cb4f8f74f4a32c557339d8872aea61733b0d79c89f99aec5ca3a6ba8ca293b9c93b99a36ab91deca7a3a26c52d3ebb246ab9dbbc3b5c6a994628cab1568730248ee29107d65a769b8e83e939cea9e8dcec3eaaa46ecf45528519f4a15c93b4ac60d4f559965152d51c8daf5f)
(k 8 14 0x47acf393dcbcaaab3a1c3892248ca32ad627d24671ae48e8e3a2a9491a56d7167488912754a275ae244b135dca35eba162912e459ca148a942c56191b5e8a8d028cbb2ad1f3917a58d14b5488c92d45197e64ac4fa27c24d734de7627e96bd13e24e8ebb28ca5a9e16b231daacb8c939d91b4fea6ab5791d16a24c9f5d9573b13d5e98e5192b5585897f3b5dd154a2469da56912d4589429d13d9da46276572d0a2ac4bf9d93d95cfcb48919e9462d44ed234558ccd86ef2aaa593e7384faed1b1cca326ea587d566aae32aa27e97339d8e30fa5fc6ea61573327e564972ae676909799a365aa8a54d599cd545fa7b376193f56d530e39ca7e2c7391c72d1933fa086b1c67d53cec659c74b10633ec633ea6177672fd871b2aa6ba3a157394b676274ab4b6b32baf854e365da4c5da7c63aac9593799b0dde9b)))))
(br 148
(br 147
(k 8 15 0x5e962bb15a15f396988b106569bc419ae7b518a1a94bd2c45297a14a7722d627b5dc8c14157d46bd718bf5d8d310656a8c3457a52962bb91a1c9e89eabd464d91d4e5a650d335db3c276d69186c99b6b3a8a34f5654296b23a8113a509465523ad32d62a741285da9b5a95111f5887d605433910e9e96251aecd79a9395447117e66a045fd049ca7aa11392eca64e6b66bac54a35d3920541544870bbb3a8c4e6ceb12fccd4f68ac3066ac48fa74a9152a19a8af2a4cda294a28cb15a885146c328a42abc1d9439f91687146a55d9432d652cecb4d4e3a1d53526a9d14acd1464e99a852d55a2862ed239da669d28a4ed339aaa5aeab0b15ecf64586c9635b4ce761a266dfcd716b39558814d44ea94b594b4327a66c8d336196328c55d0ca19d250d469e963234cd769f)
(br 143
(k 7 12 0xa518f2aa52a2cc796aae9f9550f24e99aa52d67343053ce43fe056216229543394fe76334589429d6b8aa9af574fd39a7cd4528bf336aa18e96a9456b648514a9d388a519b5546865956cd35cfe334b5274d753e6b51162578fa8e99a162a8942d72bcb99a8b95a90a224b92baa89c4476a28129e546774127649ac54aa9)
(br 142
(k 8 13 0x25a7916b5e95ad914a5ca5a6ca14516aa4294aa911bb48b59cd844296a5252d5282155367a2969b0a04a29672cf495856a2d4ad16a992a6aa2e4a314b671123628526692b0961aab34c22ed6727e96a8c295525aafc6c912cd4095559c52aaaa315a3c952bf38d443c8936c99a3a9511473acb6aa334b3a7aa91568a272cd27228e5a79272a95289b2a5430931dc9f4d8fe54a648dd8464686b0ce56ab110e5f94529546368d35a8a32ad9ad1)
(br 145
(k 8 13 0x286bd2ece9152bf1633d13e6588d50d352a5762fd56514a1a6a54cb49a91a54ce53351cec1a69aa865a58d459c92d14b91588a33bd631a7455f9399eb0c549474f4b1a7ac62a6ba1537151d4f58ea22149d25abf2562ee86f71633da2ae4234529de46d4430ca14e96b352a676294b50ab2ee5610aef546aaf71633da28bb27d3da7abc2359613f2d4cd46558d1b0846d543deaaa39845547d6592d4cd4655b46a228cf70e7519968925656a75024ed6b4cc99d3c99a73350a34fcb53d13e9c9ee9ed1562cd2ba1769d3368a2a6a2163a31352a562772a2a0942c718632d3b519569f96850d815c56250d1466a8b55066d5ca35156227543352a20bf51aa68231cab98f5158432d46a9274e22aecb30c24d524eaed6250a967219a9d346a9b4cb2a92ad96152555aba8ea7d4666d7)
(k 8 16 0x9cace5897e9b17f4302ed47c0ae2a8a14a8ad4a8a75d21765ead49d3dd622e4a9abc51f3ec35f849d1cab2e44995673955a9abca89514397e272bb58b0ecf4528e4d9721775550d4a28b4328a52d55d2176932aca18936397ae91436197a6597687b385496ac3cd42bcc3b68fa52d549c97745152ab588559cc9330d7f3b14a2ad5e5c8ab13b54d5e5c8ed24c8161a1ece2a22856b2d57456e542d55b65156afa8e9cd14a2d55d253455a8e29673450ab5798625cd352d55634f0cfa88ad5890233da610258a1d960a35115a810fa479a6a1a6ab1618b14ac58d544dab556cd)))))
(br 154
(br 143
(br 97
(k 8 14 0x9d38cb9142c709dac8a124551a7a773346c33702aca824eea33f27647822d46bfac4bb46c2d56250df55671828cb2a4ac49127667946a14ece42d6a6204a15463671a5a2c4a1be953a097307d2fd62409437d10e67d04ab2710e4c9392c5513c8c7545222a68dac59a4e49ca849cac4aea73410d74e64eaca9e9dd453a7113328d62544b13c99a46c46ca558b343eade63ce5225d54d264ac91c4ce4eaca776519a7353c588a0c6d6f48ce53a63)
(k 7 15 0x9cac527126a195a15369648af296ab3b106173599993ba18a90e7b4a826689995f274ed3a4cd53512d6a72b064aa4b5a89572d4c79697d31e7254cc799c8c67a7623abb90ed70b9add649ccee46a327e2773f3997d1512be6616a54cee7f535585794b3b8d855aa2b4a473b63b2c21e3a4ed4a13ad113bb9956cf578a35cb8c4386bccd4338c9ca6723559cea38932ac49a871b156e39d8af2e59ebb))
(br 145
(br 153
(k 7 11 0xd75654f1ae5856faca9f830af4f8b9294d75d8c727d962ae8f24cbdabc9ea7d8617356eee56eaebfd845daeebfd15473b13d53d7f9da964ecbb8deaf286f619a5abdc49996a352ea633449a8d8e584549c46595e50ce4ad4faac579422aa4fd86763949fa28a330c58b2dae554e518665b5e9e99)
(k 8 16 0x4b448abc935f850926912a3576496aab1274ed925aa8c4e9526b97e638baa54bf618bf23a9da4ec9126c724ec351996ed0514b53e92a47abc932855625ac928ad151865d145199661ce5da4e4e51393ee7461ba45a95272de43b835a56ada8d5e49996d71aea7d56a2b125aaea8a584b0d956f9c97d5bd611659d956afd15ee1cb952c26894f49c9692665b5f4e584b9c1a1c2c65a394b15092627d5eab145a49395154265d7cb085f95743956b13468b3bad8e523b793a452945589394e9454894f2736154b5c9d9aea7d56a2bb14a5784e543754a83a9564cad44eeeb45588ada9f792b6a7a8543555a7a595d18f2d142a8962e50fe30e8a63a7457972a9acb8c526a24ec51abcaea864f3d))
(br 147
(br 97
(k 7 11 0x1424e95b4f562143396782c6b6b2aa3455dcec348bb3b8cf27a9d28abb57826ecacf3b53d50cac4a95b588a16782becf512935b4fd771b0a14a8a89e4b513950a76765fcc915950ce6b6566a6e317b4af5ecd949284bc94247abd56524af13aa1698e35142c4cd3e939336b361b984ea8450962afbe85095e9d2d68333)
(k 8 12 0xa151aec28d92e31c6142c9518c91a2e31a2a35da1c718d34cce3a98e3266bb1c6699d8e34ad6b4ee5a4ac9eb4c5dccc4adee76a66345c7531c73b5789c95abb31c72cb456a724ecaf5d9a263a749ea9a3895a9ca4464976638e29caa542ab146559765044c8a930902a09a25b968419465d92b69939475c76717664a3b790834cca3b392b698d38d856ecf39395c67d5792d12d2a47d4d90e48b945d93328d562d7654f5a72b116558a34e90e34d2238d334dce542cf17db39ae508a314b9dccd769f))
(br 141
(k 8 14 0x1636931c1627b9776748ce458b9459ed29c9a24e6c258496a64a1ce562b52c224d62a9179297553063da57675a89315575093b38992b6aab5488d324d53512a65396231c9167848b02b0b3edacd04cd456a5492d24ccb5885fa1c99176ab528bf19eb119e875c933156b151c96b3d9a29a73a1c5f9a25da4c58a3a3b6725daac3e96154541748bb50b3d5e2d4a8a44bf3342ed5650d9eafa9b7513227ebb5589faeebe5469b6761d14554cba9a8654d4330dda28ab152dc616cb52455350c50962bcb02604b19c8b5b0bb42d5622d52aa5b8f06196b128561286a9bdcb08619266f4db3c514b5588a750b8eca33c4d9774328a5aa4c336f6574cd4896aa2b0e8e26cc32e5731471cb53b4d9c24ece59ee74927e156b1336fe25473aaecf55998e916b5f28f690bb74af2afa8f494dc2d4c7499c6334bf61d56a33b)
(k 7 11 0x28a9b98ea3139b08a3a2aeca2b0c28d62544f259dca2c4a2aa25526d6ae30b9589a2ab8ab2e6a227667a8cc3a2cac69aa20ab49b4ce39f951256b13468a30cd32cee39cd4c589a212258b0cd316a68962e39ca7e30ccf38e8b431c67685de05224fc4c95b4914371ce4a999f59588cf51da235c63d56a34b)))))
(br 156
(br 147
(br 97
(k 8 13 0x8edf55948c99a46546364f4b171ac2576a61c6911239f5eca0da4a34cd2b750d9a891d3354922562a0ac2302d0ac4366daa4d44a6adac2d056127aa14a9531c69baa6b0d64a194323142b6a7ab0b24eb652668f8873a450edb411b3512369baa6b17694313358aa34d54cb6d06fa50ca13a4d391ad4aca822836d526ca38cbb47e3a1d25f8e35158541286ba30a71504b12865a2f4ab47455c8e7aa51dab2a660a35add53d14ab297599e05422bcb5334a189d6be8429559adaca99e0562276a514258d66c22ce5854674cce8345)
(br 79
(k 5 10 0x1ec8b4ec1a27d19a689928f50c58b5c99a7aa191aac324a59da6614ae928a4894b4328646bb)
(k 8 13 0x3d90ea717aaf0a9abeb6d31422be7b21eb618ebd45a8c2f68614b5f08f3b91663af4f615b3ba3c5ed0d0ebb07b21d4e10ebd578a716a6b95e3a4d72854a7b292a18afd9d7b71ac22968a875d8874d85157a870bf5294543aecadac22958f2351cec2c48b29d2229d0e4f57d27759578a115f3b56c3f9528b519530b150850d655ee34d92b1473b145578834dccd7654c37df42f6b75969b3c266c9a69434aeb228e825ccd31c75b1432baf9592945e992394a9ac97b4fd4ae32a2958a55d887564b171d0cc1a862a296d0cbd285765ed3f71a8cac973bd8a35dcce7633d513b458949649a228c952c472953595eb8c4cceda28c9a6cac5e8bd528bdacb4ea6176638d33b1de63cb4244a5478d12c4fa3b55b4f6862c5aebd066e2cfa2b6ef22c99d4d1e6babc5889eaf4bb458c92c5de63a8646ab)))
(br 143
(k 8 14 0x46c52a4571063ced4a2adaf410b5559c6638e31227196aab0912d55671a76bb8e868962ab6689daadae4f51d0c73add44a8eb6518ea55541d4a55552251d3b58a826361d0c4ca761cea35599e23c46d4a3a96f8e8b133d9aab1ca1cb3b52b8c4ed5617ea53953267a74678a333ce555676c7388ab35c28d56cd39d473f88f27432c939d99ec714a668a54eaad1b5125a9ea3a33eea38dca0e39da46af336aa1571d5a84e893638c78e99b2323a8d955575c62fccd28d8f3b51d4aa9)
(br 142
(br 104
(k 6 8 0xc1ab216b61c59f4559c65d8bb69a3c71a364ed776709167aa638d4638ccf559476994516aa2a457743)
(br 168
(k 7 10 0xd9675911c7674f448d246c99a4b6da50d6db383d254a5162cda48528eb8d336c3650a21e44aa44a9585da14a9119e6594aa930dd4d88fe1fef62aeae63b94b29ca2c4bf52cfa2a71bb38e5a785494b3092258a4cd939e862ea792644daa4b3a966115e65ac6c2b5)
(k 8 14 0xc26c943b2e14918d9a1cf47286cd0ecb6d08d6493213da19ae3ea94f22ece527b4529552143baa8c77a87672874b5a857b24a509f5e8e3529e4cd0a55d9daa938d84334bb6595f468b09573b0ab8d8529936551e775f0d765ded36177451e4cd165177479da46b57785dcec49c6c9ec8d520f2549f4d769851a8a5aa4c1d4e2294b551692d912aa296a2d586514fa6baf686b113266b02684e9225622a454ac45bd3da49495e95255a285e99a4cd94ea1dcaf32c6161458d9458d152a1c7431c68f18eed051a24a7a191e6128647a654a5b4590fe549365c6da8928f491daa3e456a91)))
(br 145
(k 8 13 0xbf31cbb0cbafa34588bb2c5225a93ad31a6519560e371584a12c57743043d84e248a8258aa42755663ac22fce528c5d946559c68628b43284cb18ea313aab46855d548f147433a5533b2aa468bd16aab77865b8caa942ab548cb15528c4a96aab5e97eef1629e9565f97665aa4aa955acaea9eb4e8aaf0faaa887a194b4edce29cb623c9d5787d2675565857ac457a65a6274a71961f48f57ac556cd11e7496daa9971e4a2a6658ba47d2842ad3ba2a3c499454cd6355779592ab450a39dab219ab1a29c6865453d0ab58ccc9d28abb69b0c668632beabcac9f558576a2a09437d5853a3942c2bb50ce257d433f8a32ad1a2ac3ca8d52a56395d55465d8caad66a62c42c4a15851b5f122668a14eb4c4f53355996698ab1fd76a91865953d5dd0e8ad7)
(k 8 15 0x5ad1c2accfaad4c0ab55c08c72fcb53e95d0952d5da2ac55954b549d55223b5471565fa4eda17b5456d1d5da12254a4d534cd575509b679564cd26952d55e1574318e99a6c3b533aa891aea342eea2a3a66a952cecc6a66a39534ec5d85ea4da7475294d13654cec69d4c548cf69d1d5f4528e50d534ce764cc37a8f5367887659a61336494b3b55b34aeaaa53c52ced452d267aa663a18a0a9aa9d8ca4ac2156ed5768624ca515358bb6ab3b15f2aeeac295f54eab4f0ce24d2224d065dd153625aa6aab4f1415366613a93ad975a3d15a6c3)))))
(br 142
(br 168
(br 159
(k 7 10 0x39cb92e6c18cbaf88330dceab1266c86cae6c3b58b9186ab73d0c439862ed562ae4f1b2bea39cf4b0cb8f8ab2bec39ed4c2fd56658ab514c7518c7514b9b071b4994531d860fa9f2ac51a969371aa73b)
(br 147
(k 7 13 0x57b4c3d90ebb28c344c77188fa56a49ec875dcec214af71976565a6cf0a1cec47c8d769f18e29ccf5a656a98a91365a0cfa1d95572be67a772b54c56a3671d9c2e4c24890349428a4d4d3b38e3e5252b28b5357aac668ea5650a2ed1f38c9da936552866e552a46d5323e67b36ea2f28fcec429b3435a8cf13ba1aee8ac3)
(k 8 13 0x33d5319ea9d25470a4d2ea6152ab31eaf524d991cf491946498a35c95728ec22d4c9365c6196ab0fae3a9cec2ed71535430fe5ad2ca594b91dbd5652cab96b43143ce8b5c8adb8b157a1a976f5c93b1466cd0dc6276a32934b2969da04d163cb4224fa6bacea48cd2d6c2aaa7a2acb1ae6a9b2ce316abb9d8b133c4eeaaa4a86bf292aaa9ef72876725759969430bb33f8233d12b0a932b2c2a4a873b276a1cf5cb450b52a5266c9ce2eea3d0c66b1f4f2aaa2d24499ce61957679696957c3e91f4f50c778bf63a8631d9d5b579a7dc4d88fa54a877b155468934da8749287539d8c59f417f49afd55431475d8bb618bb55d9e571b)))
(br 104
(k 6 14 0x554baad4cd14d5ac9c5d6aa49cd35a99b3f0c71fcd9334b5296caa68b5296aa29469d56921c74334ee2256b32d16756448d956f7195924d9e34e8f45)
(br 176
(k 7 12 0xc7256b526e5ada416ab1b4d3466ad34926e9ea7757169548d36693b5a8b499b4d8dd2c679c62ae7a29cb12b2cf669525ac9c214a533493ad51214b274c8ef26c9194b275c9522bca510e51ae45cb9467b3476aa4e24eced51d022bc9324ea9196cd256a195293ad56345)
(br 88
(k 8 14 0x36451aaee5132b534a72a941d4a56c96aabd940b5a9cee36335919f8ad1d4a52d65b5524ea993f49e862d47f8dd346ca7f3d0cfa7a7a5552d2ebb16774255d671d35517b43c0d1452cbacfdb2668e59e96b1ca93a6955614334e3b12645489348ba54da2852d375f1c667b4c8f8a333db34396dc454ce39f9374fe964ae369389b1c75f0e33a92a5ac9cd39689b34c54a54a59374ae3628e9b2a4d39fad6aa4fe7a53cd0b039d6153d2f6afb94b2adea3a7a952f2aaad68b692aa5294d11b49d3246d3f49e9b695a84cc9c3b9271b28f3f72869c6c779a73f30b2750d9a11b52d2bb6a6d271c743132d396848ba43b762244d92d74a46a668b4926e14acd3964e2a4cd28ee59f8ab52d2338e5a3a4afa94bcb62e51ca54922955368b59)
(k 8 13 0x36472cfcb4d549fd645c8ab669b25e6362e4cd2a4d99f85eb8cbb276cf72d143b5522a54a5c99a556ea2948fae7620ead93b51f4c91f286e356cb4b698563d1b55c559af3faa92d46d5749e9a3b53755567a28c716a52b64cd2df45a48a3cb46cd3469953551b345b4847d52891ca669d4d9aca04a6a92a59555a5495667e2964e2acd319669cfca4d2d1b66893d255972869da4b4d544fd27b49cb495a8e955cb2d0d67127a1a3f4d236334ab3b67e3dce9a2d548f869cfd1baa967a2da42f4a5269125a8a56c99a34257f1af75be8b4928a9f8bd394a928ad993d670257cd3277572aa529525a99a34dcb3f06c93b5add569aa893a6c6c519c65dabe4d93d699651679da47798d8b5aa73d9f8e333d3d72d16e291)))))
(br 147
(br 172
(k 6 9 0x9ed9491a94e519991b1c4ad8669cdc5cd7633da61772b6186cd26474527ea594b2cf5b6793d56ca2d9e762ecad16723d7656d6c6cd8d861434957646e3)
(k 8 14 0x1475d5b45dd14a2afe4f71a55cbeb18a556ac44feca684a5aea7aa10ad71976d11455d9c627f65254b51766bd156228ac3176a319256b8d422eda3690a346d561574318ea2a8d7631d1b51586324e52b5c7510e5a1a9e59451d753d509454f56252d4550d4f688afb4455cc7bb863e04d1afa8457e8a71ac6922ecd72b652e9ea4e3463d8ea32307521d4a14a43aecd328d7a4c8a526c6495ae30a55d9c6a39d8c935c5493a711ae5e992a498e851ae992a29e9c6ad558a32ed3e38d4528ab928a71abc5d9a671a6d9e48cc712a5fc6c2b52ae351587410e3438bb18fb194964b8ca1ac62ed2b58ed6d36793e28c4eccf95d0c9db8c50569546d6d3558a2d05512c4254a3a0aa258e3c254b1515764f97f58ca2caf1e81282a8dac4ab25874d))
(br 145
(k 8 17 0x8551458b947291e3e9ae2c69e9e8c738e3ea529e53f22bc8bcd167aaae2431cb9519b357d8655a64668855cba4358b938cc78faaa6bab45657228aa7aad9a6b838eb2a7ae4d7156cdaf9fc5c8b95794538cad91693275865644fd15462944eb0c5aabd56ef0a310abba284598e31a8d4f12b51977455c9452ad9a3354f2e34528aef618c71578b07f518711fd77456bd0c63851957771515dd0e8a2eea1d14408c738cec4096250e837521499528a313a58aad9a38cba90a4caad5e38c4ed4a4fa8c7490aab5caa42c65650d764ad472ec58d3c5597a58d6572264b1668b931f456b95b28a9998cef1dc5393b2b5789996a66ac49d28a254ee5151695aed86d3)
(k 8 12 0x286c31ce5596b6695e61d145594334d874f073abeb62b4c92bc5c95eaba794f17695d1474a54bf61d04a885ed9e8630cb558d9a30c619a78f19a8b15161d9e9e2a44999ed319f5112624ce7bf9caa51c6b1ae4cd2eec3a2d1caa8bb2ac2b5865d95671a1849aec52aadde1ac8f284479434f2a250ae231ebb550b1b685db0ebf671165a6ce2fd8f434d8cb10e4995e5c94352aecb496a99b949995e6694ac92a250ab5533b29e6b8d7a08b938e8e35d4d51cb692a39d47528ff59a88b953541565531f))))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · have closed : ClosedState 0 238 (0x1000c000000000000000000000000000, 0x181e7210400000000000000000000000000) := (br 134 part0L (br 140 part0RL part0RR))
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, false), (135, false), (136, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1.result

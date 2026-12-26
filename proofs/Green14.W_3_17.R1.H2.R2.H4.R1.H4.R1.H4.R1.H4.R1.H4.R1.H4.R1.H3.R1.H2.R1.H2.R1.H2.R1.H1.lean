import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

-- The bitmask propagation checker adapts the Green14.W_3_15 certificate by Michael Siebert.
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (_M u b d : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d16 := Nat.mul 16 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  match Nat.beq b4 0 with
  | true => 0
  | false =>
    let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
    let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
    let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
    let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
    let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
    let u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight u8 d8))
    let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
    let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
    let m1 := Nat.lor r (Nat.shiftLeft r d)
    let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
    let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
    let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
    Nat.land u (Nat.lor m8 (Nat.shiftLeft r d16))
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
  by
    simp only [two15At] at h
    split at h
    · simp [Bit] at h
    · exact (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
lemma mask_tile (g N r : Nat) (hN : N ≤ 279) (hm : Masked N g r)
    (hbound : r < 2 ^ (560 * 2 ^ g)) :
    r &&& tiles g (low N) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : r.testBit i with
  | false => simp
  | true =>
    have hue : i < 560 * 2 ^ g := by
      by_contra! hb
      have hlt : r < 2 ^ i := lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) hb)
      rw [Nat.testBit_lt_two_pow hlt] at h
      contradiction
    let j := i / 560
    let k := i % 560
    have hi : i = 560 * j + k := by
      dsimp [j, k]
      omega
    have hj : j < 2 ^ g := by
      dsimp [j]
      omega
    have hk : k < 560 := Nat.mod_lt _ (by decide)
    have hkN : k < N := by
      by_contra! hx
      exact hm j k hj hx hk (by change r.testBit (560 * j + k) = true; rwa [← hi])
    rw [Bool.true_and, hi]
    exact (tile_bit g (low_lt_512 hN) hj hk).mpr (bit_low.mpr hkN)

private def Under (M a : Nat) : Prop := ∀ i, Bit a i → Bit M i

private lemma under_left {M a b : Nat} (h : Under M a) : Under M (Nat.land a b) :=
  fun i hi => h i (bit_and.mp hi).1

private lemma under_right (M a : Nat) : Under M (Nat.land a M) :=
  fun _ hi => (bit_and.mp hi).2

private lemma under_or {M a b : Nat} (ha : Under M a) (hb : Under M b) : Under M (Nat.lor a b) :=
  fun i hi => (bit_or.mp hi).elim (ha i) (hb i)

private lemma lean_rshift {M a d b : Nat} (h : Under M a) :
    Nat.land a (shR1 M d b) = Nat.land a (Nat.shiftRight b d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Bit (Nat.land a (shR1 M d b)) i ↔ Bit (Nat.land a (Nat.shiftRight b d)) i
  rw [shR1, bit_and, bit_and, bit_and]
  exact ⟨fun ⟨ha, hb, _⟩ => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => ⟨ha, hb, h i ha⟩⟩

def force15Core (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d16 := Nat.mul 16 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  match Nat.beq b8 0 with
  | true => 0
  | false =>
    let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
    let st17 := shR1 M d16 M
    let f1 := shL1 M d16 (Nat.land st17 b16)
    let st16 := Nat.land st17 (Nat.shiftRight b d16)
    let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (shL1 M d8 (Nat.land st16 b8))
    let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4))
    let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
    Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b)))
lemma force15Core_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {g j d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd17 : d ≤ 17)
    (hmb : Masked N g b) (hbnd : b < 2 ^ (560 * 2 ^ g)) (fb : Fact N c false j b) :
    Fact N c true j (force15Core (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  have hb : Under M b := by
    intro i hi
    have h : Bit (Nat.land b M) i := by
      change Bit (b &&& M) i
      rwa [mask_tile g N b hN hmb hbnd]
    exact (bit_and.mp h).2
  have h2 : Under M (Nat.land b (Nat.shiftRight b d)) := under_left hb
  have h4 : Under M (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))) := under_left h2
  let b4seed := Nat.land (Nat.land b (Nat.shiftRight b d))
    (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))
  have h8 : Under M (Nat.land b4seed (Nat.shiftRight b4seed (4*d))) := under_left h4
  simp only [force15Core]
  split
  · intro i _ hi
    simp [AtBit, Bit] at hi
  · have ht := force15_sound hN hj hn hd hd17 hmb fb
    change Fact N c true j (force15 M d b) at ht
    simp only [force15] at ht
    simp only [b4seed] at h8
    simp only [lean_rshift hb, lean_rshift h2, lean_rshift h4, lean_rshift h8] at ht
    have hst17 : Under M (shR1 M (16*d) M) := under_right _ _
    simp only [lean_rshift hst17] at ht
    let b8 := Nat.land (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d)))
      (Nat.shiftRight (Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))) (4*d))
    let st16 := Nat.land (shR1 M (16*d) M) (Nat.shiftRight b (16*d))
    have hst16 : Under M st16 := under_left hst17
    simp only [st16] at hst16
    simp only [lean_rshift hst16] at ht
    let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8*d)))
      (shL1 M (8*d) (Nat.land st16 b8))
    have hst8 : Under M st8 := under_or (under_left hst16) (under_right _ _)
    simp only [st8, st16, b8] at hst8
    simp only [lean_rshift hst8] at ht
    let b4 := Nat.land (Nat.land b (Nat.shiftRight b d))
      (Nat.shiftRight (Nat.land b (Nat.shiftRight b d)) (2*d))
    let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4*d)))
      (shL1 M (4*d) (Nat.land st8 b4))
    have hst4 : Under M st4 := under_or (under_left hst8) (under_right _ _)
    simp only [st4, st8, st16, b4, b8] at hst4
    simp only [lean_rshift hst4] at ht
    let b2 := Nat.land b (Nat.shiftRight b d)
    let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2*d)))
      (shL1 M (2*d) (Nat.land st4 b2))
    have hst2 : Under M st2 := under_or (under_left hst4) (under_right _ _)
    simp only [st2, st4, st8, st16, b2, b4, b8] at hst2
    simpa only [lean_rshift hst2, Nat.mul_def] using ht

private def force3Lite (_M d r : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let pair := Nat.land r (Nat.shiftRight r d)
  let mid := Nat.land r (Nat.shiftRight r d2)
  Nat.lor (Nat.lor (Nat.shiftRight pair d) (Nat.shiftLeft mid d))
    (Nat.shiftLeft pair d2)

private lemma force3Lite_sound {N g j d r : Nat} (hN : N ≤ 279) (hj : j < 2^g)
    {c : Nat → Bool} (hn : ¬ Goal N c) (hd : 0 < d) (h2d : 2*d ≤ 281)
    (hbound : r < 2^(560*2^g)) (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Lite (tiles g (low N)) d r) := by
  intro y hy hb
  let x := 560*j+y
  let M := tiles g (low N)
  change Bit (force3Lite M d r) x at hb
  have hprove := force3_sound hN hj hn hd h2d hm fr y hy
  apply hprove
  change Bit (force3 M d r) x
  have hmask : Bit M x :=
    (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
  have mbit (z : Nat) (hz : Bit r z) : Bit M z := by
    have h : Bit (Nat.land r M) z := by
      change Bit (r &&& M) z
      rwa [mask_tile g N r hN hm hbound]
    exact (bit_and.mp h).2
  simp only [force3Lite, bit_or, bit_and, bit_down, bit_up] at hb
  have hh := hb
  simp only [force3, shR1, shL1, bit_or, bit_and, bit_down, bit_up]
  rcases hh with (hh | hh) | hh
  · have h2 : Bit r (x+2*d) := by
      rw [show x+2*d = x+d+d by omega]
      exact hh.2
    exact Or.inl (Or.inl ⟨⟨hh.1, hmask⟩, ⟨h2, hmask⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨hh.1, hh.2.1, hh.2.2, mbit _ hh.2.1⟩, hmask⟩)
  · exact Or.inr ⟨⟨hh.1, hh.2.1, hh.2.2, mbit _ hh.2.1⟩, hmask⟩

def step (dm M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Lite M d s.1) dm s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Core M d b) 17 s.1) M
  (r, b)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j dm : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hdm : dm ≤ 139)
    {c : Nat → Bool} (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step dm (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, hrb, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3Lite M d s.1) dm s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact dm s.2
    (fun d hd1 hdd => force3Lite_sound hN hj hn hd1 (by omega) hrb hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15Core M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15Core_sound hN hj hn hd1 hd15 hmb' (land_lt_of_lt hMlt) fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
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
private def laneFlags (g m : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  Nat.sub (Nat.lor m guard) (tiles g 1)

private def present (g m : Nat) : Nat :=
  Nat.land (Nat.shiftRight (laneFlags g m) 279) (tiles g 1)

private def gatherTwo15 (u b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, p1, p2 => (p1, p2)
  | n + 1, p1, p2 =>
    let x := two15At 0 u b (Nat.add n 1)
    gatherTwo15 u b n (Nat.lor p1 x) (Nat.lor p2 (Nat.land p1 x))

private lemma gatherTwo15_sub (u b : Nat) :
    ∀ n p1 p2, (∀ i, Bit p1 i → Bit u i) → (∀ i, Bit p2 i → Bit u i) →
      (∀ i, Bit (gatherTwo15 u b n p1 p2).1 i → Bit u i) ∧
      (∀ i, Bit (gatherTwo15 u b n p1 p2).2 i → Bit u i)
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, p1, p2, h1, h2 =>
    gatherTwo15_sub u b n _ _
      (fun i hi => (bit_or.mp hi).elim (h1 i) two15At_sub)
      (fun i hi => (bit_or.mp hi).elim (h2 i) (fun h' => h1 i (bit_and.mp h').1))

private def choose (g M a b : Nat) : Nat :=
  let has := present g a
  let full := Nat.sub (Nat.shiftLeft has 279) has
  Nat.lor a (Nat.land b (Nat.xor M full))

private lemma choose_sub {g M a b : Nat} (ha : ∀ i, Bit a i → Bit M i)
    (hb : ∀ i, Bit b i → Bit M i) : ∀ i, Bit (choose g M a b) i → Bit M i :=
  fun i hi => (bit_or.mp hi).elim (ha i) (fun h' => hb i (bit_and.mp h').1)

private def pickTier (g M cA cB cC cD x : Nat) : Nat :=
  let t0 := choose g M (Nat.land x cA) (Nat.land x cB)
  let t1 := choose g M t0 (Nat.land x cC)
  let t2 := choose g M t1 (Nat.land x cD)
  choose g M t2 x

private lemma pickTier_sub {g M cA cB cC cD x : Nat} (hx : ∀ i, Bit x i → Bit M i) :
    ∀ i, Bit (pickTier g M cA cB cC cD x) i → Bit M i := by
  have ha : ∀ i, Bit (Nat.land x cA) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hb : ∀ i, Bit (Nat.land x cB) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hc : ∀ i, Bit (Nat.land x cC) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  have hd : ∀ i, Bit (Nat.land x cD) i → Bit M i := fun i h => hx i (bit_and.mp h).1
  exact choose_sub (choose_sub (choose_sub (choose_sub ha hb) hc) hd) hx

private def preferences (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pm := gatherTwo15 u s.2 17 0 0
  let base := choose g M pm.2 (choose g M pm.1 u)
  pickTier g M (tiles g 0x3ffffffe0000000000000000000000000000000) (tiles g 0x3ffffffffffffffffe00000000000000000000000000) (tiles g 0x7fffffffffffffffffffffffffffff00000000000000000000) (tiles g 0xffffffffffffffffffffffffffffffffffffffffff80000000000000) base

private lemma preferences_sub {g M i : Nat} {s : Nat × Nat}
    (h : Bit (preferences g M s) i) : Bit M i := by
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hpm := gatherTwo15_sub u s.2 17 0 0 (fun _ hz => by simp [Bit] at hz) (fun _ hz => by simp [Bit] at hz)
  have hbase : ∀ k, Bit (choose g M (gatherTwo15 u s.2 17 0 0).2 (choose g M (gatherTwo15 u s.2 17 0 0).1 u)) k → Bit M k :=
    choose_sub (fun k hk => hu k (hpm.2 k hk)) (choose_sub (fun k hk => hu k (hpm.1 k hk)) hu)
  exact pickTier_sub hbase i h

def pickMask (g M : Nat) (s : Nat × Nat) : Nat := firstPerLane g M (preferences g M s)

lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i :=
  preferences_sub (firstPerLane_sub h)

lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  have hM := tiles_bound g (low_lt_512 hN)
  have hp : preferences g (tiles g (low N)) s < 2 ^ (560 * 2 ^ g) :=
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => preferences_sub h)) hM
  refine ⟨fun j x hj hx hlt h => masked_M N g hN j x hj hx hlt (pickMask_sub_M s h),
    lt_of_le_of_lt (le_of_sub_bits (fun _ h => pickMask_sub_M s h)) hM, ?_⟩
  exact fun j y z hj hy hz hby hbz => firstPerLane_uniq (by omega) hp hj hy hz hby hbz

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
def collect (table : Nat) : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let idx := Nat.land (Nat.shiftRight code 1) 255
      let p := Nat.land (Nat.shiftRight table (Nat.mul 9 idx)) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect table h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect table h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover (table : Nat) {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect table h code s).size ∧
      ∃ j < (collect table h code s).size, Fact N c true j (collect table h code s).red ∧ Fact N c false j (collect table h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let idx := Nat.land (Nat.shiftRight code 1) 255
      let p := Nat.land (Nat.shiftRight table (Nat.mul 9 idx)) 511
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
      let l := collect table h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect table h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover table hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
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
        rcases collect_cover table hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma b {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


def prescribed (c : Nat → Bool) (l : List (Nat × Bool)) : Prop :=
  ∀ p ∈ l, c p.1 = p.2

def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

theorem mask_fact {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : prescribed c tail := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simpa only [mask, if_pos he] using fact_bit (ih hTail) hp
    · simpa only [mask, if_neg he] using ih hTail

theorem close_prescribed {c : Nat → Bool} {l : List (Nat × Bool)} (hl : prescribed c l)
    (hn : ¬ Goal 279 c) (hc : ClosedState 279 (mask true l, mask false l)) : False :=
  hc c hn (mask_fact hl true) (mask_fact hl false)

theorem opposite {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all


-- Each table entry is a cell number or two child indices.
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
      let off := Nat.shiftLeft 560 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 560 l.count) l.red r.red,
        joinBits (Nat.mul 560 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (560 * j) →
      Fact 279 c true j s.1 → Fact 279 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 279 c true k (compact g a s).red ∧
        Fact 279 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560*l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560*k+x < 560*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560*j' + x + off = 560*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560*l.count ≤ 560*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560*(l.count+k)+x-560*l.count) at hc
          rwa [show 560*(l.count+k)+x-560*l.count = 560*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)


private lemma laneFlags_lt {g m : Nat} (hm : m < 2 ^ (560*2^g)) :
    laneFlags g m < 2 ^ (560*2^g) := by
  apply lt_of_le_of_lt (Nat.sub_le _ _)
  apply Nat.or_lt_two_pow hm (tiles_bound g _)
  rw [shl_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

private lemma laneFlags_split {g m : Nat} (hm : m < 2 ^ (560*2^(g+1))) :
    laneFlags (g+1) m =
      laneFlags g (m % 2 ^ (560*2^g)) +
      laneFlags g (m / 2 ^ (560*2^g)) * 2 ^ (560*2^g) := by
  let S := 560 * 2^g
  let x := m % 2^S
  let y := m / 2^S
  have hx : x < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)
  have hy : y < 2^S := by
    unfold y
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hm
  have he : m = x + y * 2^S := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hg : tiles g (Nat.shiftLeft 1 279) < 2^S := by
    apply tiles_bound
    rw [shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have ho : tiles g 1 < 2^S := tiles_bound g (Nat.one_lt_two_pow (by decide))
  have hle1 : tiles g 1 ≤ Nat.lor x (tiles g (Nat.shiftLeft 1 279)) :=
    (tiles_one_le_guard g).trans (le_lor_right _ _)
  have hle2 : tiles g 1 ≤ Nat.lor y (tiles g (Nat.shiftLeft 1 279)) :=
    (tiles_one_le_guard g).trans (le_lor_right _ _)
  unfold laneFlags
  dsimp only
  conv_lhs =>
    rw [tiles, tiles, tiles_shift_eq, ← eq_testBit_add_pow hg, ← eq_testBit_add_pow ho,
      he, lor_split hx hg, sub_split hle1 hle2]

private lemma laneFlags_absent {g m j : Nat} (hm : m < 2 ^ (560*2^g)) (hj : j < 2^g)
    (hz : ∀ x < 560, ¬ AtBit j m x) : ¬ AtBit j (laneFlags g m) 279 := by
  induction g generalizing m j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    have hm0 : m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 560
      · have h := hz i hi
        cases eq : m.testBit i
        · simp
        · exact (h (by simpa [AtBit, Bit] using eq)).elim
      · have ht : m < 2^i :=
          lt_of_lt_of_le (by simpa using hm) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow ht]
        simp
    subst m
    change ¬ (laneFlags 0 0).testBit (560*0+279) = true
    decide +kernel
  | succ g ih =>
    let S := 560 * 2^g
    let x := m % 2^S
    let y := m / 2^S
    have hx : x < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)
    have hy : y < 2^S := by
      unfold y
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hm
    have he : m = x + y*2^S := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    intro hb
    change Bit (laneFlags (g+1) m) (560*j+279) at hb
    rw [laneFlags_split hm, eq_testBit_add_pow (laneFlags_lt hx)] at hb
    by_cases hleft : j < 2^g
    · have hi : 560*j+279 < S := by dsimp [S]; omega
      have hx0 : ∀ q < 560, ¬ AtBit j x q := by
        intro q hq hbit
        apply hz q hq
        change Bit m (560*j+q)
        rw [he, eq_testBit_add_pow hx]
        exact (bit_or.mpr (Or.inl hbit))
      apply ih hx hleft hx0
      rcases bit_or.mp hb with hl | hr
      · exact hl
      · exact False.elim (by have := (bit_up.mp hr).1; omega)
    · let j' := j-2^g
      have hj' : j' < 2^g := by dsimp [j']; rw [Nat.pow_succ] at hj; omega
      have hjrel (q : Nat) : 560*j+q=S+(560*j'+q) := by dsimp [S,j']; omega
      have hy0 : ∀ q < 560, ¬ AtBit j' y q := by
        intro q hq hbit
        apply hz q hq
        change Bit m (560*j+q)
        rw [he, eq_testBit_add_pow hx, hjrel]
        refine bit_or.mpr (Or.inr (bit_up.mpr ⟨by omega, ?_⟩))
        change Bit y (S + (560*j'+q) - S)
        rwa [Nat.add_sub_cancel_left]
      apply ih hy hj' hy0
      rcases bit_or.mp hb with hl | hr
      · have := bit_lt_bound (laneFlags_lt hx) hl
        rw [hjrel] at this
        omega
      · have h' := (bit_up.mp hr).2
        rw [hjrel] at h'
        change Bit (laneFlags g y) (S+(560*j'+279)-S) at h'
        rwa [Nat.add_sub_cancel_left] at h'


private lemma present_absent {g m j : Nat} (hm : m < 2^(560*2^g)) (hj : j < 2^g)
    (hz : ∀ x < 560, ¬ AtBit j m x) : ¬ Bit (present g m) (560*j) :=
  fun h => laneFlags_absent hm hj hz (bit_down.mp (bit_and.mp h).1)

private def unresolved (g a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (present g (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved g a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  have hbound : Nat.land s.1 s.2 < 2 ^ (560*2^g) :=
    lt_of_le_of_lt Nat.and_le_left hs.2.2.2.2.1
  have hno : ¬ Bit (present g (Nat.land s.1 s.2)) (560*j) := by
    apply present_absent hbound hj
    intro x hx h
    obtain ⟨hr, hb⟩ := bit_and.mp h
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h hx hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))
  unfold Bit at *
  rw [testBit_xor', ha]
  cases hc : (present g (Nat.land s.1 s.2)).testBit (560*j)
  · rfl
  · exact False.elim (hno hc)

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def advanceCheck (dm g M a : Nat) : Nat → (Nat × Nat) → Bool × Nat × (Nat × Nat)
  | 0, s => (false, a, s)
  | n + 1, s =>
    let t := step dm M s
    let a' := unresolved g a t
    match Nat.beq a' 0 with
    | true => (true, 0, t)
    | false =>
      match Nat.beq t.1 s.1 with
      | true =>
        match Nat.beq t.2 s.2 with
        | true => (false, a', t)
        | false => advanceCheck dm g M a' n t
      | false => advanceCheck dm g M a' n t

private lemma advanceCheck_sound {c : Nat → Bool} (hn : ¬ Goal 279 c)
    {dm g j : Nat} (hj : j < 2 ^ g) (hdm : dm ≤ 139) :
    ∀ (n a : Nat) (s : Nat × Nat),
      StateOk 279 g j c s → Bit a (560 * j) →
      let res := advanceCheck dm g (tiles g (low 279)) a n s
      res.1 = false ∧ Bit res.2.1 (560 * j) ∧ StateOk 279 g j c res.2.2
  | 0, a, s, hs, ha => ⟨rfl, ha, hs⟩
  | n + 1, a, s, hs, ha => by
    let M := tiles g (low 279)
    let t := step dm M s
    let a' := unresolved g a t
    have ht : StateOk 279 g j c t := step_sound (by decide) hj hdm hn hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    have hnz : Nat.beq a' 0 = false := nonzero_mask ha'
    simp only [advanceCheck]
    change (let res := match Nat.beq a' 0 with
      | true => (true, 0, t)
      | false =>
        match Nat.beq t.1 s.1 with
        | true =>
          match Nat.beq t.2 s.2 with
          | true => (false, a', t)
          | false => advanceCheck dm g M a' n t
        | false => advanceCheck dm g M a' n t
      res.1 = false ∧ Bit res.2.1 (560 * j) ∧ StateOk 279 g j c res.2.2)
    rw [hnz]
    dsimp only
    cases Nat.beq t.1 s.1 with
    | false => exact advanceCheck_sound hn hj hdm n a' t ht ha'
    | true =>
      cases Nat.beq t.2 s.2 with
      | true => exact ⟨rfl, ha', ht⟩
      | false => exact advanceCheck_sound hn hj hdm n a' t ht ha'

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | [fuel], g, a, s => (advanceCheck 139 g (tiles g (low 279)) a fuel s).1
  | fuel :: f2 :: r2, g, a, s =>
    let M := tiles g (low 279)
    let res := advanceCheck 100 g M a fuel s
    match res.1 with
    | true => true
    | false =>
      let a' := res.2.1
      let t := res.2.2
      match Nat.beq a' a with
      | true =>
        trail (f2 :: r2) (Nat.add g 1) (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g)))
          (splitLanes g M t)
      | false =>
        let z := compact g a' t
        let g' := width z.count
        let u := active g' z.count
        trail (f2 :: r2) (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
          (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False
  | [], _, _, _, _, _, _, _, h => by simp [trail] at h
  | [fuel], g, a, s, j, hj, hs, ha, h => by
    have hdead := (advanceCheck_sound hn hj (by decide : 139 ≤ 139) fuel a s hs ha).1
    simp only [trail] at h
    exact Bool.noConfusion (hdead.symm.trans h)
  | fuel :: f2 :: r2, g, a, s, j, hj, hs, ha, h => by
    have hres := advanceCheck_sound hn hj (by decide : 100 ≤ 139) fuel a s hs ha
    rcases hres with ⟨hdead, ha', ht⟩
    rw [trail] at h
    dsimp only at h
    rw [hdead] at h
    dsimp only at h
    cases hsame : Nat.beq (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.1 a with
    | true =>
      rw [hsame] at h
      obtain ⟨k', hk'', hbound, hst⟩ :=
        splitLanes_sound (by decide) hj ht ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
      have hact := active_step hk'' ha
      rw [← tiles_shift_eq] at hact
      exact trail_sound hn (f2 :: r2) _ _ _ _ hbound hst hact h
    | false =>
      rw [hsame] at h
      let a' := (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.1
      let t := (advanceCheck 100 g (tiles g (low 279)) a fuel s).2.2
      let z := compact g a' t
      let g' := width z.count
      obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
      change k < z.count at hk
      have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
      have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
      obtain ⟨k', hk'', hbound, hst⟩ :=
        splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
          hclip.2.2.2.2.1 hclip.2.2.2.2.2
      have hact := active_step hk'' (active_bit hk' hk)
      rw [← tiles_shift_eq] at hact
      exact trail_sound hn (f2 :: r2) _ _ _ _ hbound hst hact h

private def cellTable : Nat := 0x21b0c85c2611078341609038140600ff7f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558aa5429d4ca55228d44a15027d3c9d4e26d34994c24d2490472351889442190883411fcfc7d3e1e8f2783b9d4e873391c4e06f371acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c1409

private def rejectFast (code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect cellTable 36 code s
  let g := width z.size
  trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {code : Nat} {s : Nat × Nat}
    (hchk : rejectFast code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  let z := collect cellTable 36 code s
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover cellTable (by decide : 279 ≤ 279) 36 code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ width z.size := lt_of_lt_of_le hj (width_ge _)
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) hchk

private theorem k (code : Nat) {s : Nat × Nat}
    (hok : rejectFast code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

private theorem k0 {s : Nat × Nat}
    (hok : rejectFast 0 s = true := by decide +kernel) : ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker0 : (((ClosedState 279 (0x800060000200020080000000000000000000000000, 0x400000000000000000000000080008800a8ca188480000000000000000000000000000) ∧
ClosedState 279 (0x6010020a000000000000000000000000000000, 0x4000000000000000000000000000000402ccb180400000000000000000000000000000)) ∧
(ClosedState 279 (0x6000420a000000000000000000000000000000, 0x4000000000000000000000000000000002dcb180400000000000000000000000000000) ∧
(ClosedState 279 (0x60000208000000002000000000000000000000, 0x40000000000000000000000000000820028ca182480080080000000000000000000000) ∧
ClosedState 279 (0x80000064000280020000000000000000000000000000, 0x40000000000000000000000000000000028cb108400000000000000000000000000000)))) ∧
((ClosedState 279 (0x60400280020000000000000000000000000000, 0x40000000000000000000000000000000078db108400000000000000000000000000000) ∧
(ClosedState 279 (0x80060000608000000000000000000000000000000, 0x40000000000000000000000000000020028ca182490000000000000000000000000000) ∧
ClosedState 279 (0x60100280028000000000000000000000000000, 0x4000000000000000000000000000000007cdb108400000000000000000000000000000))) ∧
(ClosedState 279 (0x260010280020000000000000000000000000000, 0x40000000000000000000000000000000068cb108408000000800000000000000000000) ∧
(ClosedState 279 (0x80060200208010000000000000000000000000000, 0x40000000000000000000000000000020028ca182480000000000000000000000000000) ∧
ClosedState 279 (0x46010020a000000000000000000000000000000, 0x4000000000000000000000000000000002ccb180400000000000000000000000000000))))) :=
⟨⟨⟨(b 107
(b 157
(k 0x5844ae3f452c33928a7d894a1494db442d1456ce75a910dab095b102ada2840e8673112462b4bb9b1a1d149fe053977842e05f735)
(b 181
(k 0x48c4285fa14569b66e342fb13e13efb349534d8bf61a144f986ad0b73495a915990724a83bacb48b3266bf21ea7abbee5262c83e3529385964ce22e70914f89761969578b4c94ad8ade1d3ec3085929250b8ad53abdd70313a3760e186ad5788513e275ce92ca4888daad7db7c418d0954a2969c0a746dc68e722252e4b699489708d41894539b43f89f4188340a75c22cc8f93f4b9a159cccc0883d09378fd146185114e9f0b70313e0b3b141acc6da1da50a4e40f2554191116e9712ccc0b281599fc8f969b8925c09b55a6348182ac952e368fb3626959a14b48aeda6e218743d8ab522ef)
(b 175
(k 0x3b2d245d5f2b46cb493f92bbcb486d7382e9edbefb11a2ec469ccda143b489b13659108ef40dd477cb50a4b42c8ef1c903690e77d9252d2ad779b44193f4948bdf4a2853e981302251ce28eea41e5a8527e0864a495ee37df76934dc4838ef1dfc90d22cdce85ba957b4925e09951610fb59a050a55ed3add08ef069baa149ba324fc8192da6e29121e4dc9b89f53a0369778abb9df711)
(k 0x30c659f6187577a8cb1f22dc3ebad66fb0daf54465ee725646426cdae77a8a712edf7d855d26e788c3c5159e4659632d862fc5f9ec7cacd1f26ecb7a9952ae9bd1c9fa332f88bdc8f93728b43186bbc7e1e4dcae94526f5d59d0c289432e337bec7e462cc59f24e70ad1d7dfb89b470a749b891186f94b8912ba5126f7d1a56688a165eef2223e4df286ef419f65157192c6c758c395a3628aad5a424a516adc442a45de37ca1bbe2303))))
(b 99
(b 157
(k 0x5d477d14b497da49699a8f1a2d5cb6929a4c949a89a97575c68ef70ce4348f72e8ef0a17790375b24b4cd5c34d1adc68b4a166a136f78889126a851d7291499c888ce66ae1779f761081abe56196af3be9227d0724627e0f033be6a40c81a1492ca59381)
(b 181
(k 0x6eabc7cbd4286af878f113f07122d921eaf32dda136bb0f6b308545a7cab8b3c79236eab7070ea789220a4590596e86b599c53eaf75c0c598f1d6aee50cf11b2eda98cb878f18d8a72464cc2fe2f77929ec608b38385d65a7c13e975f8c165c3d531f32f7a9b525cc68bfabca4878594fb04244f60fa934f893a988553acdf6e7056e9b45c889f21e32e3f916071a2349117629c8640cda5844bc9febc8ef15992f65de4e2244f5166690c7818bf4b8eb0b29359de50a11c97a5c4471a2cf223d45fd6688ce6c25911a0b36cd8687690da2cec22fc5d9b4c8accb25a44b50b9134d35c239c23cfc88da47dc7c879673ba47166afc8d3652ef)
(b 193
(k 0x1491d62cd963b60771149d684fe34f10d24a522eb819291d77187c1c94891ca69232cf10d748bdee31b06d16654cdaa170869428d71666344fafe53ad489531ae31b29d6a444f97f9496925fb30fa9f7094742d26c20a58cb8d86523d11223c43ab1c937908285196598ba1fe974ac644b8c72092d429373e897214819f4b2e1b8bbc4e446ca45db84a989359a15d62070f16e2157ec709f94849a1566eb7b84fa3c350a710b61248bb2c2c7509b45f92f5da5c7089142acddec9)
(k 0x2bc51647072862869f83bac81b2c958c95d9439f971073952c2818c8f51d6c991bdc5163e326c24bca587d14eb397a03712939124e5e6ea31c5bd0e5f619f979292c08a1afec2324739516197a06323657f0d2a735ed2ef20e3bc723bce629c5fa6cd206497bbc108b70ca6cab9364bdde69a491712e24d7e5f53eeb13e5fa6c75859cbf5a50ee2ef302496e3073e96924b491f62eafbd6d8477dc52229c8badc4ae4a53d4e2ce2ecb16648eae2ce86bf3bdeae7))))
(b 83
(b 211
(k 0x7fbdc286f928bbc3c686918fb3be6e4665bb1034bde221f488b7df62446ba64446025177a148d9de1a62246c6bbbc96c450b690f62152e50c96e85198196960b249b92365a0635c96c0d5a3ec7bbbd038c903256b91befb0f232c9263522465f2ef9c9472324adeecb35c2d848895a1569078cc0ed23dc23ddf196487d0a31f1f677a5c6e85147ace1446a923b4ed68703014955ded742d341bf952890358511428c91e3811e3391bf692d27122216e06535be85da9dd0f68f89181ed42896b40c455a1ec76b2c6f9398f8ef6594456ad311c690312f2730f4db9c7db7d8335)
(k 0x2075d0fa305befb24a4bc97b5cbac0e9263429ccaa155a510aa99aebbc3de3e6849981982c914e14ea315edd7c9377d91f32e1e145451f61e55a9732c83907398f54db05ce31c5dbe428a5cc6b2dde176af15e41dda65bc495bbe073528a1ae8528ac1a48812da0ced457d1432d5ec19a9690a4a6af96fb05930935a684a1c64c6eb5de5d434bdc7b93f8cc0d9231a8ccbe221d6df4bcf7227030b991a8a40e5ba11d60cb779fcaa35b07b491364a647b881c1c659dd28bbd7254c8fbdc81bbd9319a68851a177d2431a997bc46120ed77a5c27ddb032d20aef96f877da5ce0d2f181e8477824dda5b818f665a64658fb20e365f6732229b73b066b61))
(b 75
(b 211
(b 142
(k 0x1ea6d5842cc44708abb84b219d5a1ebb52d271164eeb04437d12f7c856df4b0dd55d9191151d37b49a55a480937a19ff752875d9f92532b2f8c9449b92dad92f7c853c0e7e26f57494abdf436891dad76466924e2c32f67632144b4e564a166b92d2247c5a186ec6e7e511572af43918a1e567e69ba91f28c2375991d5d0125658c5fcfe8645eaf69be8bed5c37d46b4d0e5b2919237dc21f45fb244d94353bbcda5e45bcac36bbc7cb0e3e46c29df27587f5fc8c2e656b7236930913f85153bbd665ac57d4c64cfc75b0c6ccac359431b6d248bbe062444992b5fae4dab0c26c8217fb548bbdaf4d)
(b 124
(k 0x29c96d840d6eb9191977cdd1f0d61ad7230d4e355df0314e3067e1fe3e54e97233111d6c19791f1ff2f12f1b40e5a14d64bacad28e978ef81ed44cb04b4c466f5911e4dc7ccbc27df3431cf5747d4e3051f3edba50ce129b611cec116953c0dd735175a1943889ba145aa4fc48ecf574bcb48ef1733fba8b9969699ad0dd729)
(b 136
(k 0x6d0921657ea71112189f5fb5487943918d597a4ca589f9f93fbd93fb490380901888ad25f95ae891c7e4a4ac405c32f8c9442a723a19013e65f7d36a405262bb434054e991478c92d232eb18e3fa9ef629cbad4c3fb0d25b48bf2cca78bf9f925a1a4ca18e7a59115fa9c598a2f180867a6c24a9c888c348c53cfeea5116e816aca47595d1e2289fc979b6f650cd0accf1166eb7c8d92069f222c339b25b4cd48785b978a71196a9463e13f69256d50a2a78195333e913e52e54c7ccbc48ab5a16b87f207530fe67d227ccbc3fb0d674d)
(k 0xff1fe2cdd72f1ea17f2f61c8c888bf27ea7408c34cc3c8c96108da9c8c7fcbd2e5f47d83fbe6a7230a77c8b975cbd662a65d65fb546daf4d1d641c97ae43ad362eb3f5c92395108d92fa41e8e5d13e51d4e6f167230b4ae5d680adcd2048d0dd7070a787afd03291ba58529186c1446ee5e529186c14461e0b97ca9c2cd72eb97cd45b91b14f076e8b32bcb4adc24e0ed97692f12229eb79fae423e6e29b536e85385b49a7d66c915e237362bc53acd3e4dc59a9ea614f4d87c1c6e8754d8937696662d4e29c49bb4de55e1e57b0dd703))))
(b 157
(k 0x7c8354fbbc66e9a5b477dd493d175a9112216646789b1246593c702b4a8b4924655cea78857c8ca18c7618356fcfc6b6b6368adb0cdf4b89f15ec359c1ed237c5f92357937adbbe8b352b637e7e47df311)
(b 181
(k 0x1ec519f7233423d45987be4488b3bf8dd768ed888bf1be1d4da59bac3dbe5721f511246b33b4ab8dd99d1df63ec6fb74a72865fcf61ed66eb6187522e50e1ef124c2ceae27dc3a1a9deae70b396876c7cc0ace661ac27d2e9d166eb12e59a9c5389f4bd2e1fca725eeb5991f8624cc1a9c99875488c37ca5c24449a0d861fd3eb35789b1fe4bdd64fa5eb628f4388bbc918b71bb071daaf788dd24a910dd4f97b59b242cebab92ba2f343adb0c3a875b489151abdd61b45feb745143a28af7896975a45df03)
(b 193
(k 0xf926e26ec97c8977dc8c5c83ada5f72906d126b375923166eb61929838772f26b12e7d28e46646b37db9c839ce2cc62d36374b348c1c878a76e89159b245984f4d9b153b0dd7030d9368d981891afc91be53f618af16ef91d628e467cd245fe6f3f64bdcb18b35ec49b55923e5722cc2ce5fd56c52251c4f967230b409163cfe529be3c24d22af18640dee53ea727b496933b4331e2cf3a48e864be43b52c64b8f959b84bf8d5a3de6ba5a4c5d765a43c35cb3d0903bcae481eb4d68c7ce99bbcd768aef)
(k 0x4cc8c8c77a8ff88848acc48d6c96be488c65de5248cbec48bbc59bd47fc45cf2f1de23eef6496d27edc92573eb595465ea716230f12250ca1cfd9235ad5245de4b623033ba2321feebdd3ecbebbe922669fdd4badb4348f73bf037d64c8c1269f839570c3a1cfd4975834dd47d1b26b60f4909310ae487c4453a2e2061e24db2f57391921e61cfc8c8bf9fb248b93f879b2f5445ee1d42fe7ec9123ab975d6a925f572eb3ed112ae55dce8cbd5be1223ae67752872d2da7a8f596bc4ba8b312f759989f6a89348cfcbe8d5bac8ccaaf6223436ac64ca82e64f7d0b364dd511a1da5df29)))))
(b 157
(k 0x3bc092ef818efd6a44ab8efb490338969708759fcf960cd49ca5311)
(b 181
(k 0x15ef91c4c0ca489b843d8968f5c0d5ca1da65229c7d1b35389d4fb0d8225c65bd5c2e712fad92d23f8129b69948970979b66f5b2d31170bbc758ef2d8eb898e9bbd221b52d12277da65230c2b77b36bbdc303)
(k 0x9d09138bbcb8bec99b2a43dee2745f53ae197bd497c446087ddf64647cd6b0497c45ee17528c7dde43cef81b247782dbd6ae4fcabbd44a1df751f7712424fd364fd4eb91ce8c85f5cf57d8bd511369193023026d06df4706463935a55efaf525a3bf1b111959f91940a453a244a19be1b5ee6546bd0ddeb91b22eb43739436f93f77bd4d19adabc46d22dc4fe667a91926626cdb3f75b7cb48bf0b6afab95399bdc998c72e4da40d22ef64ca4879b127ec981969325ee0524fe4aef13f818d88a71095428a75deb925b7111e40dbe1b447a45de59deec98c876c1cd69032bbc92a8bb204da1b4a28551b9053aef246818f97b9dec97083bf1ab49b47d31a40c5c9b6d2c920e879b10da49d938d13e486a76977a46534d))))))),
(b 166
(b 112
(b 98
(k 0x4541b4ff59266a4e24828a5a49414695524a954ed4446925b488a941a387d52ad48aa76932703ca758e26462542fd4a84ca743ea96933522648c8cd549ac4e9222b2382b2493895909632922653a16d236b2ab5799899dac63d8e5e29ab5242556664ce5e37b9905256979331b905de96c689276c9417aa0b892fa5fed62929997d541fd42415236fae84ccccc4837e26fe9529a4ce822666a267a1aab1cab9a199c5c0fa896898d2827134533493c891c545f8c92aed138d244cf129502ee244ca7efe13e9d1fda3172670528a4f96fa0c968f1d)
(k 0xb722644e0ac5089c9592a10539788b0a60b89afc64873b591d4e9b29524e31482afe5e3145094152a6a0f25254b5b9796b2b72f99afe264acd990a6c8e8772d61de3b1307389cbd5622c25f1d4e9cd6e30489a857ec70f227d822645bb1c97ad54225f3513e5465f1d6287b23a242a1d3921b5a2c27a7c459053e955133899f6924cc63c4caaad63b2f5fa4c4854229499c4c99c157e37cbfd4c2c71dbfd045f8b550d34898a5a08c18ec95165547d16ad3182c73153e4749a9178eb1c63aac50ad48a9559ab149191d7a8a0c756a48e26bfab95b1925562705135acbf4628adc4ef3411135f899cd6ab4924e0ff5bab860cd6c65040ed245fd649a8c7499530e2c1add56665755ba8c765ea3))
(b 120
(k 0x9f11d7ee6c305a62045c9ec23b357da7d8a16a7b5fa6c4da262843f5f69726cbf6f92b2bec51f71d0c72331a3166b134fb1c629358e8bf8984ec95fe2549ac741fe56fd1159ac4ca4897a18c5939278ec8d3e47444e6a18250d7b353fbf4899418ea243ee868e92769a74deb329218eb38e92353c9a96f91acd217e8a3c7447c8facd8e12a9d7ecd47eafe26ab17a49d8e50c2f45ae8eb32d6c7a4cd49a8a4c8e8612368d263ebf8992724e9b12ac72866245aaf4ada4afdfe1e459b1c3eb0463af426ad13e9355eafdfa0c159cd482c54a1d058a2474926b5b12a5a97a6ecb1acd7e54d8f4d13e12ad19adac93927ad92782d0c2fede28b47598274f96fa0c963a93)
(b 116
(k 0x2b4d2c95150b9c58ab5fc743ec95a8e923ec519257d8b71561ad6f1f9ad24adc56261fca38fb5aa7c4956f2b8ea7466cfe1fc5c9f68e4d55b0fa5266a4d63abf22a18335a4c7e2656468d2511172305a31d958d1166a12fab982bf4b5b12556b288845c452ba085fc4e2a55489cf60a4bc4f9fc558a38296b7dafc4fcae3ac51699292b16f1316e20d6a9b1324bd0625e7f5c8996387b92ace3a474b5a0c89d243d91344acd7eff)
(k 0xa325e2d2459989f919577d88f9ad56bf2262dda29d1a20febd7a943223492671d898d182845a8c97c145fb4542fd23a2fd6eff20a4588b26b1313d899338ec1556c51157a89d2c69924e2f66af54152b7e86b24cad9bc9292f22c928c597bd6b67f2664bc4cd43052d6f549afc4bdfa1befa35cae3a474a6a2ca493d27f1d62c14b797f518fd7dcae4644437e471d1232af2f8eac69917e2af2f8ebd44f91d97cadfe37cac911a4925a0a549e92524e9249682fb24a4f62ac92662ae5e6256e1bc24ea6794f8ff6fc74b188d3e53e2ae799591d13a7913eb7b5827623498fcd45b91d3a82865f1d23abd7e92f23eab0fb45a7d1213f45dac474ea526e6474adaacbc8a868ab6931f49afe26c7))))
(b 172
(b 167
(b 124
(k 0x2b45fb4c5b85bbfe7e5565e315f6c73725fed65f8ab9cc1fe6753978d9908bf13e4d516c507f45a75f6ab1721b29d558a11eaff15a1a71f0e68f4ca756ecf2724e6ce4e5f656d4351d4b29b392b33fb48a9d7cb5bec6ccfe8a2fca3ae60207fa9aac67ae43fafe669318e1978b458572978b06f4ed6c45afccb9c8c9126bf7a8bf18e52d7e9311560b2e0aa3)
(b 187
(k 0x5dc59bb49992b97b1ca2b3c4c848ad55a6c871133aeab519638994dc2dd325767859b6499b1c95b3da29d0fb639828cb1497899d558e16f552d6ed17f47678cf19fb10cfb5d15b29328a28c59ad6922d45ab066648868a659ecb)
(b 115
(k 0x2cd331b2bd0fe2ce0ac71b22d5a6365662859e2644f9153fbb480cad8e9d10e3993312f3f166994ad8e67bfc9983baad9e514a2dac4abfc16ebb252ab3359895acd8ecb0ad639161fc56c0467cce0a2fcb396759b2e8e2543fda447f46a9d142fd9f337685e8b5da55a1fd42bf149a9acdb25245fdf4a4d356a93)
(k 0x31449afc9f94b95a72c711582b4ca492bacb2c5993f116fb0dea32cd8e2759e18aa10994e8b33fb1d562743fb1c7694567bfd6e4146cb146796b63893acdb257498b313382a8459b1c5a899a8cb7acefa28c99aceb26965d4c6c95d2987918e8b7693f398d310565b6ac751892cd499d54aa967a68adae892b4cc7d09146987da9c54928c7bfa7e99d64bd59839eb5532ef3f499331325660a5ae56c77da7ca485bae8879f98d5b8994e4a9c144feae54e66ed15d7fcad8e2fc63e8c5fa1c7fd4c575fb2b67855ccc5092b63a744f93363bfda663482b1cff18fa48bec16a73317e156a14c89960d75972f))))
(b 155
(k 0x139273bd19e5b18f6f17e9c9d4306723873963d54508fe6c9255f87daac8fa7c7dafd8e2e45ca8c63aacc5afdbe8915f6f8518dfa4b057e08daab058e4056657c4f57f6917f395092b2aa57542bf28e5a6ba21e6651c68d7542b364b2c59ae237c59a36d22345b87d5fa86b23047da8672fd046a86d637eaa122c715f63ea464da41b57e37e87599e96b2da54df693b1cb3855d4c2edf0d2508fd638bf03fab6a6fb6f9671bf5399d646f959a997f2a6b3aec5672c5)
(b 163
(k 0x31c62bd48994162d4c7f9417e9534e8c717f3d62e643e8d12b75d0a3add4e8a59e8292da4448bf274518895f877222cc3f5eabf3e96d31d8b5919632d424956644d8e5658ac928649cada1f4656c6fd0da624fa33d6e218ecf35a9f2db4113db6b7ece65c9bc9cad8bbdac67a4f9e56f1b43a9ce46394b69abe116b3116c7938cf17b6cacc6fb4e8619741172fd0d16fa242e4eea94da4d089928b37f8a36f9f47faf57e44c65acc44b1d9349)
(b 183
(k 0x1b917a28d9257d8f5917ecb17a6fb147dd04a1a6a7d92b1662fdda2759f6b5e95f0c9a4c7c2ac55d4f2a19ca9893ade5433dad3efb6393d4d457eb75319749998d31a4226e29f1c1379124d469beed365929671559f8a334695b3d7ca6856afc4aa8ecf6d0bf9facf431162755619d462bec73e433dad3e27c56a2d7efb0a1986d23bb652daad4e98a3eeab356f8bf2574316592995b6cd46995b6386f679652b6ad5fbee831317e505664fd132263153efb6393516f410639ab7d9f17)
(k 0x5b46996b678895fbecaa8aae66b25b6d33512a346d250d7a0cf2dbed5b0124a2757b171fe27444df77515acfac9a50936c934ad13b611bec55ec644e863b7c598639377a5a4b64cc99e3eaa9317a2e5be2cc56d558e9d302a18cbabd062657cd28cb23e7df056657cacbecb4cd5a657dda28289106871316717928b328a50e269314daab2c639a1bb8c7a98ad6f9272ab43b2867d0e829d8cd246f8df469695e863b149993d6f93d63a56b234ca18c169b7c4e88d59b1e92fd)))))
(b 112
(b 98
(k 0x4760a7720aa118916b1d9985b20aa14d48bc9c2853b25a394b9db4421e6641493a4c92bfe8e3fe769f14a28d3a4cc5ac5c495264962f478ed047f91d2ff5d23b4123aa1388a12ba5764f1d8289f8b893a7467e4e1438599c758f531855091d9282dbfe924760a1331d0ab69a758f2f)
(k 0x3fc6063a2da8c5aaac3a93e24c37d46890df45913519f582226df48838d246fce444e924f9f54a174979f4a35aafc8291d20ac120a892269d6f89f37d362d4559675a89f2744be3ab5b697c5a8c14f93b3711d4f91d97c152618c2d82143cbd46c509224e0a1342f89d1366e92862d4e0ac9558910cf3b9b47aa742d90531a8c82cbd6e28c68a6c48dac9f23a2268e89a0b2f14689a424465e8b5f92f25e87282a35aa844154623b1311d4fa05824f52228d322fc9ab145f8c5518ab09a9197c74416a62feb26d50889314938d189add3ac7))
(b 107
(k 0x4dc9bcbc3fe5e4e572828b5d9e6eb70be2435328313558ab28c8510e4163aa13fe5ed326e2e53ed9067998798989f22693d4d6e28c6cd4c49d049f9d89709b3faaca59da56d1d7a91d82a26870fe1ff4622ea6b72d63d6ba34e3e9f97b1c458b926e4dd17392970597a425bd471727d25f053652609f97cd45b89f5fa4c8fa9617ed626e9fa9aae26df)
(b 152
(k 0x4ccc71726391d0f9a4a6d7e4744dd245f966d31664e94989b1d0f2f14997953292a9bb53b638bf17e9b0bf59cbda69f0cf25f5389937292527464d91da9cbddab716e475262e42dd92c72fe262fc4dae5b2df)
(k 0x2e4598b56998eab19e495a647d8eb716e5cb7c4ddda2dc9bb645bb3e8e29620ab36caaea6414ed1055cb3c3e8a176a0a5aafe5e242bf0fa1f60ab913397b05be932b63b56e2cdb250433eda5266b2f5f8b707f2fedf2f638850faa531c8e9473eae45fa85be51c55b3c55b4c4395355b1c1fd72284a5c95a63e4e1c7d8eb71462f467add421a6b7638cf23e93142c75cb7d3a2cc4cda634e8eab18e525a634d7f2f1a6292ab1f2a35c8a111d49d9c0fac15587d52d257edf44c4c598b91135ca1c25e7f5caac5e8f550add9e23ad12ddbe2acb737da6284899132271fafadc518d99a84d543138eb7c47746c5af2599a388cbd8e48455cec4cd465249bc74a48a3b3ccd4389b7c3e9432933589cbd7efd))))))⟩,
⟨(b 152
(b 160
(k 0x12f0bda9972cf10ec724630491cbca1c4d762944baed9e9f12e48c875db64999335d8b3c8c973996723b4525f114394112f2f12ecf23ae795afc9994521b2b18e4450e5165663979251539bd04a9c3460c7626504a5843d1f4651687252bf2711d3fccd5323a504a0d0edf2b21a2597b438bd95cbd0664c8e9332fe3b2132f2fdec25f1125f37a0cac869458e9332671d4ed4d9eb7)
(b 172
(k 0x2548f95f039b8acb55286b2a76334917b2f737a4a0f410b7a4868aed0e14b9126eb49f4b3a7ebd05293426b46fa5ee83495f8b30b35fa4c59add93152922dc5ee92b3be84fe5e64c94294c34918e2857f41b097b12e41d7e9316697933a0adc287575fa7e6ea9c345d8d12a6935992f12a4cea6d112ad933c2b5a2bb0e655d662835549b1d2e0ea9723e12b7f59a1c59aee516822b65e935f8cf2672f0ad3f83fb46c24fe8a08fbba76a6b31414ab056e09339afc57ca6c717e13f4216abb1fe921c57a48acc959438f92ba2895a9b3d3f1d)
(k 0x4aafc5bc4c16ebf88d245687114a186fb49267255fc345d8814f8b3292928754aa5d7e4cc97444a487fa0b056f1d2224bc31e764dc166d13da74b68b59baf56f27a09278692f122b72b24dd3a2fd7b41929252eca194392b9c9f8b32a35f9394595adc5bd4c5997318f534b87f17e55582b55bcbe3b091375f89b0bf39a5c6882ee158e283432da50edeb3293452e71f27a47693115fa1e5e12f67899c74bd59a5ca0a3a624beacc5cc466615ca294952a1c4754938a5e5e294b1a5cb3cce6ebf7393b21c9ba5c8f8a2cbcb3cdd7e2cd9f4354d3e27f5f026d157f250f63466e3246498e224fd66166cf18a59b26a73328a4444ed276e514a2d24a4949a2a23a34389b9ec2facd11bd92528b435267e10d62d0c4e98ac9a9cbc5987788911126b3a99459295d2bb6f4445752f5397c756f15)))
(b 157
(b 116
(k 0x1212db2b1a21656a314a19518ead6062068ead4a8a763e0715ace4174819c672775289c90c4dc74879399196d83250a3ac888d0488d45254e94512fb6d04389350556ba4448a34692223446a7d8252c81c8c818899191d87dac516472f21e1fe3a1650f1f56891ab44ba7c51b0caf915489158faac87adc23f538ec0d3ac70ad6292e2ed4a26a5a64b8b1ed830d)
(b 144
(k 0x494bd0d156843e729762adc2b6724be82504ac9f448e6f399293725e71246fb23ec55eafc8a87ba087b5e9233064ac3153618349674ece64625d6ec7)
(b 120
(k 0xb706b5bab4928b7282b34e8b724e9326e1866b0d56b444967224d2248c448b79bd055abf24e4de3a21ebf41424da31d9288d47449ab682504495136921e919fc918b7a1c4e1ac115328b279c9898e87b24f51455d244ca28e95ac9c9dc8449c7682274b727ca0de45a860ad51a2253a49d23391a316d3f1d928a1c743696e3055b7b16f1386b148190d112ab60881d4c45c3c27e3a22e7323568932469f2ec81acc54e3aab4eb1c59840a2d5a54c929539a8b5a0c1c2ce2a9ccec8e97e4ed67432ca2b5a223c8eacea72349846924368b348ab442a7d8a3a42eb1432840ef31d38acd3abd)
(k 0x92a4c435662ce4ac3166cf1122f5222b4fec72fe227639d98f0bd4bd1d862f45ea1e5e1167f2562964a4445da950f6313e13f1d16b2f1872b3a96345a5c8f91f928b3dae3a95d0e1e2b4acc145668b1518233da21a35f638d109ec1928b33157b1d12f6092f568a541449b064a638a3186935ece449935be89fc96c263424eaf351833931b599bc36462cc9bc94a8ba44b85ed768e30caeb464651d3587c742f56ab4d060ebf27228c934f892c34bdc749bce65e2cda2619612d32713b250ada0ba49a8a592c344889d26e7fbd8d124a63a76d228343283255ac760e31c62af45a656ad24b512824ad8e4ae4b3926e15b6b9aa722964b0d21a3064a20d7a15a7f28a9763c761eb7))))
(b 172
(b 87
(k 0xd11436cd9469d6458693411f6344819778c9a3592d365a48bd0d1b4d8487d168325282c78a5a98a5958b70c7b2c3df240c47e274349c0e737a990395c3db23eca9c3cac8ac896a68921ea52ca3eeb31f0adee54d87c0da7391534b88fae4b723ec77c9371674911f3c97b59d0c9bc3db22b28931a34497b4ab2a4d14a1c7da71517a2458e494b5df4346d2346bb4d267412a61466e81c3d6e344388b568a8468af4a5895d653e2b6a62a757a0b1db25048fa845dc94a992713f534496b818ab8fb1da71d)
(b 102
(k 0x9bb144ae06c710f4388edac86c3d2e2b4268c756ce54921eb58d144c768a28c23d46c32dd822b7432b6a1c3c928a1b5c760621c508c7aad2414b253b8fb50ce4638ab50c763ed30bd36a1a43847e931326f0d227419a8bdb04b510f45938cf15ad116a17a4fa2d063a57c8fb3d132570387b645187752897a848790f508b386a95ce22c60a3c8fa84a509e15aa1698c11a460b44ee89558ab0b534a5c23e713ba950e2b31f2728685a8b438a94af65226869a18e88756d048f945c78c72aaad43899c9df72f16643438d254a4756a1127323e8756b452618a2d6d32522a1f6d21c6926d1421259f1d17257d828985f51c353ebf)
(b 107
(k 0x13f282fb18ec323e28c82bed3e41443c7c28a858aa5d86f924a475f627c878776190d4fa8c829397dab45055a28dce5052628c42bed3e6d9b87da8c870423ed3e9317a1267d10abd16a5d51b0d2e3ec5190548b9c9b91d7dab566564b8c148a8ad1f75982a163e3ec99d0456a044590d8785f0bf33a0aac829418e85f86a7d82bf1ce505261262834543ab58e2862fe0e554be9359839a2c4aa4c4aacd3ed9116508c718e7315a634b8fb25ca1c0c81a354631c2fd469761845c3c42d474540c2fa5c42c7d5647486a8c56a3b451863194623b457da5caca721963a12531e2e1ac1125ac8c78ec7d3ed308b909071b3534990f5182f95c11d16630878793ea30be474cac34b8970d69f0ee4bcbe9328c4ce72282938ea558216587ce492c76061159e8d982a449c8918ea5566b7)
(k 0x2b45591f63b649c943868ab6393960b4c64925828a124b2b28b8b2e31f9c8ada0a1abf1f62ce2cea7436c92f07d95ce77d32ab30e62d5f74507ab44a4d666a5262a25f559cc7d7e33c928b3b5adc828c7d2c28a5e8a33d8b31e7d9876b9b8b51074f96cb0d543fa3c2b5222b56ac35993531f6b4bc93a7ca4d05823ec93b445996a49d5ac326615b95aecbe3ebf18215ac715abda996b2cc5f92524d5c599fc43895a9d1492ad5a22f4a497b5717ab5a0b663a93))))
(b 162
(k 0x3b983431b2f92a69d9a61495fcbdf21b2c72862ee525a2935fcecb9a667c8e929255ccda72f8fc544d58e4acee47d734391d5b94329250e724963b2b18a15c875d935638b2c9443ccd571f69c0c958a113ec72aea61422ed3e77a19f25149cc7c8f91f3d895a250f6318a21ece296574310e21c8f9eece5de57335f91513b3923a47efa273458aa244d58ac122a4345dce5122ed3aa524a14aa32d2bb9c94f23ec78ec0da62944e606a126ead24a54e3a59c8ed4ca99ee6e2f44957b1d14f287539ace6064744fc3582c528a2a737a093726f538e87b9ca756f0f)
(b 167
(k 0x9516e931269589383b6423d3a2822f6a7376c9372e64ce8e0e2526669397afc1a58630d8ed38fc549ba5662943498bb1772541c5d8a8a764b2b6991f1568fa56d118e29b2b4e87b49d4db3031864344d542fb0a1b5c9421d5a57d3e51b1da63ec56914398c34bdac8fa1d7e49463a5c25d5a0daadb5cdc386c717a4b033056e2fc418c19aa2a9f12a10d9bd7d06b76c8c718a1570363b643ecee4564a23ead1565d25f151470363b4c2f92f19f414a94528a23e731125f0363915928a0dec43286347122869b69454a589f68d4e6eb74e88a88781d8c43afc5e877628a8cdd4240c536d26d29e5ee574563adc9c925069471b4a1a8c9e3299ed315643945223352966f19f15699c30cfd3a5f115bccd770f)
(k 0x27c81b648a8e7999b22749ca8486ab56f0f13a2cca1cd5b2182529d45aa666ca344bda657f42222c7678c8c5463ade669d2664df52296c30d0e229542bd2862ac875f94525f1169897b1c3bcdd6ead87d0485a0e9791f0b58fce45864b0d26a54c4b96940dac4bd1c958bdb8ade726246c9255bcd61b37125af892d144fb0443656971c8bf09fa7c9c9bc650209f60c9ca2af66a494106bd9e851c9cf7370415e93992a5c95b056f41879610e987b649a90f5bd2e062142ce4f5326625c7acccb3aa6b78794316f0f24f536ccde2ac5)))))),
⟨(b 187
(b 130
(k 0xf901b566a1658cb6ba6c35c49bad6635c8ea6d83070a15a9193921c56b1d5999ef523a26a6d26a4d5d71d6c875c74bbbfdae26c4d5ee2861ea706d9a96e43d4f2b45c83bb487bfd9eb93ec598b35493914f1d14eed11a2163ab32c9120eeeb2d5c21b28537c4e97411e97a187759c75722cc2ac3443dfa26ab3759dc4bdfa5cb7d5a11e2169a5ac2ddee51d1847adeef1d58459c35aec3)
(b 124
(k 0x1cc7bbd46586d69aec23af563adc475964342eaa31d2921766243e723ee1a5924640d3695638591a60597ecd58e9d74aa483851a84f9699331b5d2c11763f47ea6d072264d89cc8d22fb272466aa21f2f988eb90ba58e3e47d91b79b1c7faeda65c48cba43ae463a5123ee6e7b2430327243e62fd61ab44d5ee1bc51a4d234492311e3de6246dfe908cca491d4ed852e46de6526061a191c744c58e44ca4bd51e2a71d7fbdc8e9392d644e869d91bec59e3a1fc8eab66a29df6f36790f2871d28628739112ad91beceb40d864741469da9c8c8789d8ebd4147234e976f3698f71d63dcea2bb3f18e950ea851ec749a91d27ed97b9d66d1e69997582b9)
(b 142
(b 106
(k 0x3746bd0ca18ddb593511ecf958772cf9d19f434c61eb722e30449b5e3a30490b5c488973ca0216ed727acd8ef91ae1729723add98827e46c718f2b47891c764211e9711ef1122dd0908dc49a3e3ad7a191d0972ead43bab45ae564ae869cb5dc2d92aa45c23ae68618c56ba4b9908a90eead708b921b3b11d9abe48085be9e3b2b59bac5495523cb5c8531639470bab5598c707a077aeb1cbb1d70859b1cb59dd39435aecb)
(k 0x13c9b35c9789abcd2243c8cbadd23cd72236166a98ebe5eac70b953b3c7f91d4d8d96e90d1729b21ee96b90126c9890fb193124298c7656b916b8b93187ba42ce3a25e59c75fe23b6787bd58e2b46c91d167172d70f9a88dcd447c74d795ae4525722e5aef516b47939a19197f98928739286d787ba59eb723a3ccb1ccc6bade5e1e6022ccb516ad74888de245ad24598b36387fb1cb305f4ee5d63b85520f42fa326d50c746392fa8951b38a9709a1598b39cb5deacb))
(k 0x4750f21edd26644cb5b75ea3a49aa34244bb1d11e464fed778976d326a4d5ead915d6085946871272a94e95d1269b2ce3a48442a7459c757243c50e2f5d1b22cd3e10c8ca6cfe792ec489213f9352922d49cb5a6cf27724d5aeb1ae788dd83931385864cc5f143172727135c2861a8e9aef123a276624c66af9698e10a754b64c887716aa18e85bb1c619ddaed37a8f31e69b14218e878e9af070d7488e175b0c4e89ad86b26a49ad86720da2a522f18e919143350ee5ac745aa748da48349ad3bc75aed32722769221f674e5ae70bd606cb))))
(b 130
(k 0x107047543377b836a84b4c1c50c3dfab91ee40c3763ab38384bc744e89f13f072a6d913af98eacdf65a46f89d1cd2481ce45388f4dcf63ac6f9152e818eb3126946c8524d671d5cb346ea8a2744e86ebad3e374857cc756627c53c3dfa1ec3ddf2b316efd8d87d2e448df67b2461fe36fd6f8eb19a9714e1b2fb5c55afd12b7e8c253ace1ac3236376b23f4acda6625a48d88db65fa7da490f0fa5d9c8b329c870a76e91b126a16c87d6fbec4f8dd13ed97d8d98da6c5988514e7d999bec319a6f8a7126375422dc486ea14932e83ea875d13ea13aae63a37c6c8b61ac10bb2aa917b87bc6c7bc35863348baedc207761ccc4a8c3a4c6dba30c7ac8c9cc5c22f8941d431d1870d1fa4a90d1f227ed71d8bc6d66cb)
(b 124
(b 147
(k 0x29c8d91f54886a9cc360ba48591b2af317d891b0d9ead05a4c5d23133111ee911a0cd3a644ba5911a17536955491f1171b15b8d9ac4a98f1d35b1371f8dd544590f23f1b2ecc55a21c26d566d23542c7)
(b 167
(k 0x6396cbb08b2ab2f2c357639fc40d8e346c97b9d69f0f35cb64a292f60be431dee40da71f18e48da6cb14234d820be23639c6bdd7219eb92547a5351b3353a3dc69aec6794dbeae48db0d5a2ec5b572cf12ecd26e1a723798f78fb1c50b2c7d8c75c8bb69b045b891a631cd3568612d3955c937236fb668c71727b19b3747c34e46f3c6921302746da3ced78d1ee3dcf321dfc98923218ad126b93276b531215ca14195ee63542f5dc8f71721f7234bd14275a623d7255491be592f30b979c0c5395b639a71fd091432df26092a1947cb2da61f2c33ed9a13640da6c75691f18ef31f69319e68746c494347bdc40f2aeb5c9745392314ed37c8a740c64c6c5d863c8eaa31e26d37989728ac721ec17d8a1142d30d391ab447b1deb59)
(b 87
(k 0x22ef71f63d5a640d8e53d6475a26878e0ab45699522fc158772656aa3506954995568455ce4442d2e81ba64633490ab4f50bae97bce4b38569135cd9e2e34c64c5c7bc7e060fac919261ab456b34698325e713c7907adb1c64917d0b12b99191f0c931de7131e6f732e3749056be64644cb4ee4ba1ec5c8fbd894d74c8c89bdc2ecc7798c765c6f1247c46de7234dc66b2eb331)
(k 0x216a72b6c734c53879d9c79cc71f132921ac35bac56aeccbb38f7509a630687170a79ca067bc841fde65d8ab65c6c1ede63e526325763ec60937c7b1d03758b8c0d1b1e6525824e63ec97b8d318e2d2c2328fb368bacd15b63a847d1a63cd9a1b4c7bcc2b62339c8d4e0597bd2446c7b966938f63b243246997582e91763a40f71379b25ee31dd6ad1cd54c4844d5ab4ed4c1ac8a721e2eda43dd8f89236284db5914e7bab66222ef322ef7226197211771711b6191e44468f3226f7648e91a79956d56721b49ba5c2b498a9d9234d72f3192555eec132e1a61))))
(b 142
(b 112
(k 0x1bacd16af53248b88eaa586625927722e1d63a23499c7592a12721742e994b52863a2d35d0d26505d66a742c91fa4a34668a9ae8b39993b1d61b1c31d3a7e82c8da2dd2223586cd1f48b836adf32a13269216e9b256f31161375ba2c5c4ceaa117aada4ea45caaccf136b2d6486672f2562ce6679d5e3b1b0ad9170ac759a3cc61b1c30ace364c5930d)
(b 106
(k 0x1392731f11f5b85d7c8b375c745b91d23f1743c6563af96e9432430322e4ac42be63ab375ccc878751669d2421d22e47d1a4853a6510f46d84599217eab67259c236271f195aa8b34ec5e9247c47e1f879889d0ca2cf426495a451b2752d63645bbe4c7bacaac5ca995deeccd5bd39a1af834adc2bc8ccfdacc896398d769a5d8eb1ca48eb908b31d6f98982fe24a1933909c3391d64ed262e13b312a2c908d7eda43ece61ee91823763e25df248417572dd0ad43a46c76cc6c2398231dfa2dd670d)
(k 0xdb7b12e4ad72f31316492327c90a5c0e71f64a9df21fc8e89798b24b979b1c8f9ea2374914263c744da630d5cb646c9131731d63bac50d0647e4226de24743aae5ba47c48b7446c99bac8fb763a4761ab9668b3142f515a2364ce3e45a488523e774c4999acb32061ccdaa11428f8e859c5c1ced6f386ae49892ba189f2d3038b91707356d242ece63ee96791f262275668fa4459856ace2e4761e3f44ed244ac763ef526245c2563eada4856c0e7286ba44c55a3f4ad25647c5a9da489592b9bd34c491f6b1362a66d3a895c4c7e3a4be1ab963853c7c8e9174ba061644fd9c95cc5e611c989132a72123dbc474da958fb1c8ea8690bad92b7)))
(k 0x41c9f21e4760edd1ba2b456c4dea31ce911b46d25e21fe3ad315a2ec90bf4a97ab64b48d98e90f15b16959ceebb2109b9cc5dd24844e53f1743e66eb1d645c930f578850b4e420d2d30eec38bccc8bd3c50b1e7247cac8f3918f58f8f58bccd4f2ae1f469aca8d78c6e9232478b1c83d3c788f3abc6e3a3746493922f1d69845da71da7a846e9170ee8bc75a73322f1b1867e84e8e161bae7230c4eb4c195a6f58eb1c698c363c361ecb))))),
(b 124
(b 88
(k 0x4e4a58a599b4cc88c6cbc96a16c250f029ccfc4de876928650e5e55c52ec3111539ba97439f88515e650fa9d2f441d0ac52e6d22943ecdc52d0c1f5fb55a6c349f8971a6e3297539794b83951085abe8431592223bd29d0b3f99c744195557f421fcadbb8c515a1a5fa29cbf432761934b3dd5ed252c57a142fd4452d5ed1032add22fd061ab945428b92d633172413f8d32d87b48a969b1717ba4a3a5162e4ce0a4b462d150517fa2c5e862943fb144dd8b099c9712970580c8c7e8971baa507b3ebf57a568a90871115a970613da9491629c61ec4ea94a1c15730b)
(b 158
(k 0xa1a6651c3dcceaec32862e666ab12f50b1c538aba9f26294fe4045c8b953da57b1fc6994353d5ea62ae4663bbc568c70be529fcaba5d862e411ea64f2e24158e5f1053898e7f55849b1448ab4428a9126850fdc46285a54caaa6eea88cbcb953cec1a2a76296d30f3315a4df0e25ca19fee35761955639730f)
(b 172
(k 0x1b45955efd0f70128a4cc45bbc82dae9a5145ed5f4dd79cc9993f20b33579719c842c760265455bbca2c3c8d91b2f9a37eabc87a5e8622c17dba514f6af0919cb0c809453faaed76d0efa694d3b87fb5861d3516c7)
(b 193
(k 0x835b83dd5d862458f171a62462f3320a3ced65ec41c3448a4224441db63647a1852d54abc860e1bb1b2862b6af8b0fe245bab9dae2eaf15a4155e146b920aaf0d8d31bc8b8236d3e0e654a3aabc8e2445c9bd8f4b192b39992873318f4b8da3aef)
(k 0xa2c3c29dc74b1faa28afa5d0c8796d8bce44ed4643d4e2428357d5c9aa4230e3652d17baa229c94b287211c53ec5eaf6913a11d4a2a4735b8a1c846191d55ccdde1fcaba594b237010f6237330f7174c8bb9773da154b572da236fd5b8b5e848b4c8575599352d0c518abb5af622e972f578a3266514636d28a5d16f39286685162bd4612f5f61cbc2955e518430f6a764d875787b4c97847538a7638dd23a1d6ae2d77397ccc52a5f0710197d2c2c8fd48a420ea4788d0d5e2672f779012c32f434b5c86765b4b095fb691d88cbc18aa78ed5c998b9ab9a655c68a6c298854889b55d5a93578af35e9112f335b9a115e91126ad51d0e1f3f)))))
(b 116
(b 96
(k 0x344ab21a296228e9277998705935e6d4b8398752e2e9f14924e475287b2ee2e4f7652fe45c5c9ec3aaaeca50d01bba7c5dd3e40556d1b5c8ca191f55cf660c0c5576d22f5768c6c7988eaae662373352c8d93e2dc9f2cc7efe4cca5a7d0a47cb5c6c998bb8fadc99933a5a7e4f2f05b4f94f3d8830836898cb71327b2c93313efd28a1eeaea5344de53c18e8627e96e319f3351431857a583da64d653d5d0b0f)
(b 166
(k 0x54cb6a9b1725e2745cb0edb33172186b38bd5ccca5e4cc8b9beaf4b1764cd6e22c41aeda2ef28a2db4512f33a1897086c3abc3c8782de2d86514a2b0c62aac599562456e116b7a991f32294aa897d087bbbb0eaf1f)
(b 159
(k 0x45c5991752b0c5acfe54ca9decee2a67f0a530f533fe2d460ff535c8a7cb65e51ca9c9de64bc16d4e19f43c3d1ca185b358fd3fdae0e534b8aa78b0b93fdae2e9f2a67388bd1c83cbd3f4b2960c54fd3e722dc99b0c488a36ea7e862940f77f52b143db0eaf0f)
(b 180
(k 0x534e6b71275989152888d5d3ac32474b2121576b0bbb6cbe3a344aba9622ef16e48cab0ee42addaf39917202efabc7c5c867a1453a8c91842d5d4e97618990df6d5d8855bc3c8f84ed7d5648ca4c159e2a61fed7872d72325f4b938b7a7a1e17265172751921ad521724f3f92724e6b24e7f51a9428c22d452254552c53487d0a95b84162a4462a5c3d832a45667f18ac95083f98c679ecad1ba41d9e1ed46c52164469610ba9b9cd3d1c93cbcfe4bd4eb312e2d8446be43082a7678b5c1e2e37405c8e4ec338d0a9f)
(k 0x34422c459763ec32a63169691aac1b40e657cca463eb71fa60c979cd8abb1de4bc979a4d15b9fc628cf218a90de8a2931f8088b10a572d8a9086b30371864f1dadc428f6c5489c6092a503ab3c76b70f61050ab33fa7c4be967994b8b855b1454ade3e29452d5e1e28c1ed4e9f26aad21e1fe2e4b45dd53458fadd0b4f)))))
(b 136
(b 110
(k 0xb30fe539114faf4ad122878bb8882be9ef10b38ecfc80c8d0b6110b9a97212f5b97d22484b35a480cfd4d42d0b5113e48ece21434a64b91231d88ba5a456663484e64498f34fb2449897cccbf4950848d352390c149385265f1f82a3687bf4a48b3246af4c8195687f217354ea22d1)
(k 0x4bc42c0452c25112670f28627c99cbe3a272910e733889738d91118b875ac80868d5e233312f1b59b9c5b8c5998990e67b5783db15425e92b29c95adc888578dd0c39cce5e4cc4ccbe5144bccc636d17b2b87862c9c3aa5c79871a18b749c9799a4c0f751628c98290f7ea842df16445e6af1fabd4f8b721e8889934ccc939325bc6c4cad24bc8dd0e8a474a1d266648c919ee0288abda2bb29a78a4610993d0ca1ccc99c8d3e15c2f63af12a34d26723a9a1ecf2164dcee5a56e21f4321e55e9a4eed37957893203350e25a487d5d0b610253f9394898780a943cd3e48cfe48d2ec53f57a44455e1ef112e8494312f57888858eb9c97d345b6021763e3155524f674fc8e66c3))
(b 140
(k 0x24c2caafa1a3eb70b9999750ff779d93b8493b88947277572ab4d8b917919178fa7c2de3e48eca2acb7a988b2bda220f4d1e31b4465e29c4bd7c5a485349fc919119da8cb49113aaa245dfa4352382a453ec70de4fe7647d564ec5dd5e54d562ce770d47d3ee31462674d55d4e48d2e45ca3ddc869778d8b5d1e2f4d26e31636f116e2448dd16d6bb171a298b99c8d5e5a4bd96ba696b9b9479599f2a78b99c3499c8c9182943bbf5236ba68ddab9691776b57e67174f89f12e41c1fa5c82d0e1b6921af148e764d4bb09fafa8a46c2452e2bab897236a999d342ec8e3ec3)
(b 100
(k 0xa12d73b2ca14b4d61abc52852d34fe142a5286fd286c548a7ca1c1c628919f87f0a34196148cfd23a1c3caa9450b2914289f5284cd3f5f12e1644fa852353a6880850ec5236b23b3391c7c86848a7e9a1434d2a62869b2b246246caaf2c250c59a94fe294afd45229f8b91b09f52ab4648732b54a4cd3e2e6a52a75f48d345450af114227d8e54e3629667238f9431422867261e872387b3c4f9239593f2d293a7e8658499885a2857d45454ce86f10a550a872387bb452899db5439d848dd54d9589714a62a4452852d56727f4f8732673b29a17ed686a7ca6cae0ee7)
(k 0x43445ea64ac864ed2ee7186ab18a2570b998a6b0e1a4cc62a44a1a8d7acf2ce4addaaaa22c713a889334b8e728625e168fb0dba18a931264fccdc630c61ccd9e30c9f638a1a7c5194355cabceca1c5c9da5e662461ac317a1fab9238a588942dd216cf21667b1e1ea713e46c5ddac9cc8d8646c52b0c4b8852f87f52a7dba7188fab4bb8576189f91b3c49b760e3f429d4a7696d13f7945dc6ad117999da8f827c8e853b4d39774c9774f8a512299a1526e3a1bc4bb84dd2f4371cfc999552d74367c8e1eaf))))))⟩⟩⟩,
⟨⟨(b 124
(b 111
(b 96
(k 0x51d2c3d85185d3b13f339ba6c40d3e4cd4a2665f2953229546dd1335293247cf651a9c4f8a514a8316eae998836ac5c3984c9d4124e7331325b6e957458a16a8a52ae5b13e52b55062943ea7c428bd4a88552a0d46f3)
(k 0x4c4518a3418834dadc2fd6c29d722477b1e6675588510aa326e54e42ab27cec476222433945490cfd220eb151152e933111231b988bd25eab147372aea591898a9d0112352ce498c5632ff18e464a98bd36d5d33404910995cb8d4e4852318e54c909cd4e38cbe750e63cc8ab1cbe9122a13ea61c74d242733b8be832a61cde60373da0e421cdfe675591322a9116763c8c89cc4a9af7195bc7c5b91723a2ae2b3710b293d8858187d1565f0fa737988552917097372769b886a46525f21a898ab51bcca59a92f354456536914b1909948a273128e2229c5393b50cbf290ff9a89ba1c4431d7b031362dd4ea525e2f42157b29868bd8c8a389bce7e3fca712a50e2a2654e50d367faadc69f))
(b 126
(k 0xa505f8e92a41aaca18957f8ad466762443cab63ea70753c91515223d229513f1d5586512295106a5157152869f51ae49991f22a456a2a322b3511f1d9b93b09b98e669b266a720c8ec7e422631b29e4bcc646d064be4335119a88838d931237338aa8de6242ad29b351a224d5a8cc762eaf)
(k 0x3745ba0c8e88b9ce3e5f14e47e425362e7b1324de522af3125e56e6e9f8a95b2e2958bbcc4a61aa52a2544abcc5155189f13e7909f86a2aa3a189f13ea32be3a434ad2423fe3f5111f8ecc448835a689113a9f94c5451a966ab915f5e9198091926e4c5febd518a725eb73544657aa34d93125e9515b97a521766343115978c794c048a9154c56e2b58b354888acd49089f98898d0e5e27e2aa35c91f15b991cc8ba7c6e91990c046ec755f111562556e20d463747f8c53c88323e5d4aadc4688fc056ec712a3fcee5b88f63a8d223fc4a8a8a5522ab2624462a50d4aa35c94b1fb4d27f0127628d8e245ff2f0fe5b99951d0d361ecab84ccd63edd25a47e62374ada0e6a22c9ad5c41cbd46f3135a6c5d5f1b)))
(b 140
(b 126
(k 0xa1172ab22a44499c55869f276294fe4ed3e2cd8a56c499076b083bb9bc20e2a9f578a71564553eb91179984fc561a45636c315a5acee47c527771bad9722ae5e267154fabcf3352762ad1e22d724545c9154fd3449c6c13522ab0ea18d325b5264cd564456d4fcd55e950ffa184fced2d286a6c861a55c9dca457d352f8c93127757107431667f151378ab41abe362bc55a4457cc49bc64c5a7e2aa3157869578c911ad91995a3e2cc59aadfe22b3314e21542c31152e8f12528342acc9d90d99899c55fe50aad3ec9)
(b 106
(k 0x2445e9425689155a3c8891198a2a9f1722148aa3c3b893adabc8aa7e666ce262b43bca5233514a55c598851226fabcec429339c917abcac26ac748c7d4e11f4186548cc486b1437a945e891639178688d99c544367e4b5291083ed24d20fb494369a4cc14a466a854f89d2944e9f46aa2c5089f99a155ec92361bd3b5388dcd45de434311555dec869218d94388ced1e40c42d3460c2e214df570c748c555e4dc42c8c9dcfd1327656e7e95c651107d157359987d91c553ea3)
(k 0x28c989665ac4ac7d6e9114650c5ea8d231113e4a8832229f51ae48a8abcc6a22932314f56c7b4d29b1f939519f91f88883244214e629b692ea4caba944288ba46e22466b94a7c52ac298a2a999aabc5e8b31725ea445ea8d3e252a51744fa64ab96c46cc733096106bd4fa8d5ec92625192923f319a89522a4a9fe3627c7fa8d724542ae3651d442644cab4fe2650a22a9f4884f9fc18e5e9922a913c8ab15646e7e63132dd20d2a4548aaad473557851c64999d44caac258af18c6f4c8450e695558ab46a9c226854c9154c52220d2ab7057d84ea28c5361a2666a4b06aaf4a888af4af428a31765f146af8aa7d92c7)))
(b 100
(b 130
(k 0x4aca6a448aae46b88aaccbac324e9c867a1c449ca944888ba2c9c93522f398aa4622223310a388c5572223432573509cc465ea34054aff)
(b 122
(k 0x8894d8da44a6abc9c8911228aae480abe7e31c4a5233f14b198896d287018dc3c52891c55318d9194c622ff12213323266852a620e465f2955e29aa95258624487c6622524a8d34b8bc4a8891a4c64a2cc6371f)
(k 0x5ea7c4f8d7a192b9ba3c4f9532672ba1a9c8d9359b91d2e29511e3250a4652b513f4a54c6571f166888a6d451b0ee1763e17d2b35233115789aa84916194a47c5913e4a4bf432d3111222f53eb364c5c45e8a17b3188877236264959ac7c28c455e4c53709598c445eacd9254c14f1133cc49cc654aff15e3f511b58fd4f8915989523a4c66b1123a46e0233c568429fd2a519aabc9a92ab912380b0c44411567154888cc551a1b5154c89109ea7246991669f2bd0a444389b52ac98f8b919ec908f0ea955794424cce9b9b44c59e24c64cc65f1135c889722ad92b37f9011864449f6b0591231141911619dc8a9632022467243889397ea7c59ea64c6361233161c7e1ec7)))
(b 96
(b 164
(k 0xb354c2ce9b1b4440fe9fa6cd42466a444f24a89f64a64938a78783fdc63a476922cca88957ed3449cf7158d9151199cc3e225244f88541ca43dcac3d96c42ccd921fcb596b4993e5f0774f9ec3faccada966acf22227488b442c87f5d95756a64a221566c7151568c0ab4a68908cd3211ca6c6527514a87529f2913356c6c5689be2d261274f68d363a4e49cab459e1a133719cc6441bc61ee3)
(k 0x5349992f8888ed36564c6375326a514f65293559c8c8f92b4c9231333552a9c558a7678be1462234453a6566c712791923598c952b748f94f132cf262dd0f155a8cee2431f2a227e6b15476664d48f99e750939a946991273b53b8cb595b8f881a0cba919488a3989e2dd14628d3261b1cee23c95b8c7893edd27e53dfa4ae06c7999392568f0d6ff0a24ae06c727e2966add918ad2b615aa528d5d1f20628c9a87764945324ed86c72224d49fc46fe263118fb754f0f))
(k 0xb90a35e93799b0c519111473f648a326b31147115c90d4ccc961b74529924a495ccd86cf1761b43baed922442d8fd4893c889fc88aaea361b1c9591f4fcc9445ba47c4d62f1167911638b319e2ad734323a26eab8accdc644452cac628a5888c511d48aac3a89152a6592cf0ea26aab489110da4ac4c4da738faac4690ab364b1c8f84f9de2a484475233526214e7f15388cf3869360d5f22e26b3326b178ab9c67aac908818cced8a2b435cd473c748ab2449a8d7227c9dc044289155c7442b244edcea359b8d4eff))))),
⟨(b 141
(b 120
(k 0x186dd0df4e87d2329d348bf67a849b9864448eb3ceab924a286796e8bf2ce467b8b910a698eb342867227c53c463a5a49f93750ce45096e13e912874159c74d229c92bf4b4cdc91a4a52e4eb346b148e94342cbcc5d8a23a731fb237697b0d647496b922e1e6869a8998e9cd4e2749bc745066ec513a5e50a46ecafd5f92323b171f226e9fa191d8bcfc8e87f91b0d66bd)
(k 0x14a9326e27502529375ed9452937166bd62d042e8854e8b54093310a9d528b909ac503aa75eb0c7b8b3292cd6e8b38e9352961229f348495eacd116288ec6ca59456e9339b96e4dd393748ea758669272a513a26e9f62af57f1717a6688eae59e23462c743363a85146889fa52af586126cd0fa16a4cd3ec52863a444a2b0d3a6914e4e9419ca948b82ea74e64de7e68d9e16440a9c3db1586bd5fc3c6e846a747bc756617b4313a4e54a2fc42a9d7b4510e2153a8e923286a75eacc2157a504a09a5bb116188d11a2168250ca1b74a78ec448b8a721e8650c99923223332fdb4bc8beccea317085bcc9448e4b0534979136a324abf282795eacd8af90ce14e8f14f0f6783da745cc759a29cc4a7450d3a09abd7eb0d7edf))
(b 166
(k 0x4cc66e2c938ff6b0d766d2c5bac645c8eadd9aff226df28a1a5ae12ec1187236e860ae5fed914a524a4d6d8648c9db15be1bec52646e91d5bc4c8e94392afdfe4ec5b90e16f254d85ccd5662057f430a1b14d2ff0bfb28ff59c8db2fd19a186d7628668a56baddfe58c668c39192735c4e91d5bb35ee52c3ec758b170cd8ebfd662445ed046c9732e69d61c749398a8bc8c6bc4cb18d916b51929419191397bfd7ef9)
(b 161
(b 132
(k 0x37c60868d1b6962d8c4688d3e8710a0a9666bb102c16b8b327eff22c40a9c6f8df4091a9b62ce447542474475be9b21d8a37d82d91353a89f8e840afd8a2928d5991d5b8691661f4ba5fe3a9f0ba1756edf2765f4fa5f5268d4d8a4ccc9c9d4595af7d0729d52b348b9170eb1d429352828d1036919a26acd3ac745489d52d249a8a99c8c14e42fd8b1d3a97d4e54a56c3071a54b751a7728627d370bf434d8b389db58a4a94a8b15f3175989f11acd2944fa745251aa96e88ee3452ce42f9652a4e29d5f9a666267171698bb344758a52afdbec3)
(k 0xdd26626ec36e8bd8ec3c60c48ade5e29c5cade666c85bae59aff10e58d864bd332f417b0b99b0d4e4fc33d4e5ce732f10e2fc4bd1cfa4fc40a1c5bb5d4e76ccdfe0b2bd28a2a27d998878eb15be4ddb2fd1365dc42afd86988c511ac12f48b84b9a45ea7e66c318227d7229d862866a50e62334275720bab927d0a2fd7ac399da45e89f13ebf272a7152ed99d05ba14ebf4ec6096509b5fa9d8a2dc9f136bf66ccdfe37ca7861ce6870f1da27c4fa6d9a2fc10a435fa744b8bd2153edd2fe2fe855ea9d87331434f93961c9e3af9))
(b 106
(b 181
(k 0x29c8bbdcad9173e941a194170bac5053a5057a3b4988e18bbacf64e54952d14a08dd8e91d7687f22e42be5ee1077d1f25f676dd07cccd454fa8e27c7ccccb7d1ed65f6771704ee35459993b5ed0dd6b317a2f54e2663862e857b96724b432825062ee123a474fa1f48ba9d7add0fa2f532b375b0436459c5dee3148ed043e8a77096b5f8bb6293b59af434b8d3e8a921ebd7098b0d758a514acd2d6c56fcdc3845eb166e0dd5ebac92c9e762dc5996bbf84ed2716dd30a4ecc5a7dbb5b18adf999331babf1bb0b0a797cde1efd)
(b 191
(k 0x294528b512ea56e9414e8a57ebb517282d9112df18247444d142763a5f5ae48cc6bde8a69998d74764a49c50c4cc0566375831d13e539454eafd7a6fbe45289f9b93b2769b2762d7334dcdc4de6627d7b17708a50899997ae108952cc49b89f7e8a58697a7d6e8b51314e8fd10d9bdf4faa510a1f52e2df4152af57e14a9d09f4687d2c6a52fa8d4288d2fa2151aa51124dcfab52a42dc52a7ce227d7e9d34ccc5487d34c9434952071c6df54b0d14e594fa2fc4cb845f9c682091c69c44fa663a07f158761fd7e714eaf566eb)
(k 0x52afc5fc745f9dc9b84bdadda6c8dd26efd878628b98ec8c4744bd0eba68c0ea77c94118b238b89ba6c1fb5b269235066ebf1793e979a1a6ea726e071aeafe2eb375af48e94318abd246d714e3a8b312ed734c75f21a4a28c53aafc263375f88559af42ced28d166d6937b29f5d72528627d6658e6e2cca3e2d5b13f3b8b9171179ba9e1e2345cc7453b0454a3b450a7bbb5df2474245d64e844bac53a063b4514a1678575cdc274d2d710a56d7a3854afd5fccc608eb9b8c58b8c52d6a29ec9c8a73ea9462925b39339bbf57edf0dfad90f9b9ee5eddb0d)))
(k 0x14319a971aea723a335ee76add1719a3f5770f24624d8a09960a9c9f6e8cd3dc9f5bbe44756e1fac53487d23aff23aa14c8fd1f229def271ef1d1373f54f0f5eb6429d9a182cd147377bb7c4b860b6450d263757a59435cbdfed77c8bd30491b65fabf17b678fd5f899113132fd8ed0c879fabd6c8998b94314ea56f8bf0fa37d3a8eb348eb05f335))))),
(b 106
(b 163
(k 0xa31221c54697222a71190ee914b8b726e4c4e22858e971bab308d59a9c9e29c91cccbf3b2464d6265ecaed5c6f974a8b1d22718bd8cc7c9d93b1236d2393b39949818a12921d48291ec23ba8329d3794a469a534ab873b5d4ca685ed86db499193b0e2436521d57a2f53a41543579893b2a70d26219e92bd149a6c6e328f1422329d2d89d0254ec8c4eaee6651abc7187da492911b4922625eb30cea1639238698126f5199f6c8a2f43e869146779997a2cd8e911222cd8e8d20a88a6aa1c68851468d0b6a12f8a1072ab2fb3b15350d344d50abd0d29aca4f29f)
(b 75
(k 0x84d449a9112a31f84929b4a7c95911948838d92b12b31895a9506544ea8f0eaaf0a720f0d94a7eae2931197cfc52884a965a4b4a197bb0aaa6565a14669b6d5c99c7e525c451ca66b2323646e6a36b09a48b38291b2e2b0c8e1a43486c143a92b4890d4f8bdc1d4e526462b122b794d34948a8ca78a287230a4a96af29ca8a4dc453c169b19)
(b 91
(k 0x29c91c7c3aabc48a7c4852213ca8a9e5620d5e16e7323450a2c834f8831e2610c27517a7147d4c4261a8c8970e29111ea313130b54308770ce830c28f6a89f13e8f9981e46167490ce831064651f7323e33aae1422b4894641667234dc349339c9c4ae1c43d85b38d5c46d1ee36e85120a690ea49266712221a51e50a454e6f)
(k 0x2cb0313e034f226ac723e7115ed54e86911721e344fda523291aa14e5b4e92351129478494b8b4a5c24a7c78a8cfa4a45d1337891f38933587566f11e1e357329191c9192a88da3ce3531578d933948add1d392b7433ada53a31a29ed329109889192233329b1b29b0d94995221be910f29f26e5f20ea750cc4998dfa8a1a46c1d67249237190a37893e05b3353ca5224248dd44989742289753ca542c52c2a690d98847d345d9a44f976652d2a6976521e43c84f976fa0924639083ca9444785132c253a25f992c34d0b3ab8958b6ea5b61227f23b285905a652625da6ca52246ca6c648d88fdf6134929a5364684cb51b05))))
(b 124
(k 0x2949795f69ae4988c55287b115249cc9499d722652e22d4e13e732926311e5b17234d4a21a734fccd5edd22a22aa122c9fa9c9891312a9125a7d7a1cca6cfc39cbcb09354fc4d6ec70fa25494c54c64c8670451ba3646416c973fa59bcb3931a9931122859f9158d9158ca3c989158cbfc4283491c7d0c68525a7d7a50c9f9bc4e646699158cbfc13cc23fcd69f5b89d13e95106a50d60d6a5238c68507d5e8b7b9c555ea322a24444e625f0b395091b4ce6465232fdfcab921999377193589c563e46ce7c548a91f9cb4c978674a87553848c558f311579793951c8c4c62b197f91b22a265a64a490c8c8f6d20a0ced31428b8a97411d2228c8986da68dd5c91833d4e2a5ee37194794916c91ccc4a8678aa8d5e14c8326a20dc74f13331e14ea667488a771cbc4dd05229234aa8c84953979498a8999ac4d3eab)
(b 88
(k 0x2845250aaf1658b8b928e1f606afa489d915819cea648e7f3323e54cee45d424291710b294fd7a9126222abb849332f6464ccbd81c4c2f65221484c34ff212af08ebd91a8c898678a9135b91f20a374ea42ca42fc56762448322a17e62455fea32cc4c4971306a43505b0cfe4644494859d252b82d3493a67158193520e4c495ddcf12a335e48cc78cb451889a5e7e4555e83d843585f41f1a20e91998b36a84a98d466797b1c3fd7218c81d5d5e1a42165e25e466315e1a58b0910a9951882c8c8a857e26460fa4920a912147f4d091358b90c6a391ca43e91341a0b09598899337f97d31147053147555b4c8a9159d8c797951454c3ca46e8a78acec19d2231d1a42cbd662cd2f1378ac344d68e22b3184bfc988614aa8556e3)
(b 100
(k 0xaf08d2d87f96d22ab1165591b0e6ff48acc9188557852ce5fea3111a9898c4c256730d9194f4ec9abfcaf8a91397bb44a9294548addcd21065710ab3a9859cac84c7c2fc551a3fc379317fe3459b54959317fc4e5ec7)
(k 0x28c20d4ae32565cb4c59b1c4cabc3c54a2f54e48d5e1a5762bcbd0de8d638bb0deb30d2af69c0c579da47c37841abe4642696a559828e2b2323e8d5d854d7a8f21a2cc53af51e2f63f230bd20ab347c6dba719ec418b34887747905113a5d4cae2ccaf9dc28e96a38a391c344bc6c358c551abc8dc7cf648c82cac33a3c8dc7c8d899d462aff4686f0df1b08a4ce0aa109989aa2123654e448d462a98bfc0cd321eeae31546af979050af31a3e7b11e8d11aed5d850a343b92b1665b146772851e4c48ac25ff530b3a9cec34d1a44c656324512d8ca3447ebe7b47c6c1bc37a85a72f7187304d3a89999c39d4c8a910b68d23e4148d9bc98c548a8911d662ff97a5c99abd8eab)))))⟩⟩,
⟨(b 181
(k 0xc0c3c94ce485885ed63e6d6362f450d86c8a0c5bbc4a7b1ca1a9c85d265247ca493787a2329b0a14b28d8c455a2d3812d2b729e2376995e443c9692d2574890af11be42e9ea72173794b144d96653ca2cac3992395dfd0642ca7cade22234f29e6b5390b2174f6394f18f0b9bb44a9856e8a751a653e569bca61e1da755246f97faac2c63cad378f8d32568329ec71a631dc6315975b18f498dd44599617f8b3a194f2be2ced343237914192913f792876104d97d3d4e39c99d0cc2bb4d78c3afb4d69a488db145789f5dc44699835da5c2bdfecbad95b5a4d7985739619fab76b13fb1ab74f3fe6e27c59cfc5b94f99aed8f15)
(b 163
(b 191
(k 0x174d2a748d23220b774a482cbd3a155522f50a1665d4651a5110a23459a15ce2157a21652692a21a6c32e29f4284145dace5e41667511115b899955668546828966855e8591f22d252c6855829453b7d1764cd662ccc631d962d27955838aacbb2cd3a47c329241eca44a4be6597459a1542274850871113733a5c50b2d7b651c64648ca6e6e26650c4abb04a17d0ab776888aed4e4bc4bcccbbaec65be4bdcfd694656614ebb27d8e13b1b0d65ba15a699)
(b 183
(k 0x244488a44757a469443a88f62871049112228d28e546351a1d6524a4489d494af488a372a690b7a197a2453a7051a4a58b652da19494f052251431cca55b89c11ff910eb1dae98d17b5b4dcb4b1e2299)
(b 175
(k 0x19469a64a92d21a699b686a6cb6b9b9432876d26737d69f4428e7cc995b496d8c969a288294ba1a743e96129e6a66e214294fb4eb4a78c52867d9be66ca910515e81968a992d25fe7e53e0a5e6876548838d0ca7db4fb71286b0961698c714fb198da9cded311)
(k 0x60442971add3c5847aa5983a9cccd789117703ad8b391d0cbe899b0834df792237333f031dbe85b882ac145e8a924771208d388a14429f75a624b09236891b82eb4d256c3e8a934b444ec16fa234c89a188a843282dcb0acdce85073d850a4910a447d16e3445b96146a15ce1f442e457a69b28b0a453b233370b4aecbe4cd8e50e0b5d2477111d12733ad91d9bc44b489d3e8d350caa49c99a47610ab1d23f05ae83ea14a1956e227631e675b5a6226b1818ea0a0ca690ce550aa7dcc905b893715f5b8897533452865fc4cdb45994569d3c5391b132af59d0cbed6e5e214b2a44b69f461523c1166b68758298eadd766653c7f9f41087d34e166f51))))
(b 183
(k 0x5e488888abcd6992232923a4665351246774e0ac36515e99252ad879612b634cd699132ad888b72bc57b7ca4af632a525244494a44090820248d88911529472a48c6f9ec468a5948a55ec3ecac5)
(b 175
(b 91
(k 0x57c81e4c69842ace9ef127e15ef1a1870666f1958a9bb453b9e6f0f1665154969c6ca4b4250cabdcc5bb7b3773c449b9adac895c3eca50e8b230a76a95f6f8dfca8910c20f5aac325e55d96bd2ceca4dcb2b56eb0b22246e56564a5d46866466e6b46f8dfb8d969319)
(k 0xbb216a90ca2dcda548b29b53305143511665d95e2ecafa88e6ad2ad6296d2173728ab6859cccaf78a6ed11239bd875a7d1da30e3ae094f3a9950b34ca16a26545a472b0845a8d958a5848e9b1b4b3269052474d221442da5336d2d34538237c9fd3e1637e476582a442898a3155210abd10aa91a242a64fa414828a8964b6c6482d150a990492650a6c410a160b6548dc4464a886959db53234c30ea31d46cb8c2efa1e264ec31fb28af584ca6c44c9b11eab4595e2698ad85a14597a29d82d24a58bd5393b63a9229c61b4ca19d6c259485a6442d19aca74ad688a58df539819bda58b11))
(k 0x31c9ba5669cbc9d943978a5cbe571b256237434ec63c8eb214b0f063ace573b0fa6253241482a96cb2f0fa2946af1428e570b37a89270a2ceee2991be1aa6fced4b65a4c646991f9d8af93ac25c499e8424d945ba64ad24f1952c447f8995c6562f66e214b0dc4a995d9b95dacb44c5819432e2d31116991163ccc414aedc6ee2a44b9515de55a32b8d9c12fa5f60b71132d117a5f478a676a1458a5f454dc5a35d38a5c4b8955a35523e2676a5f60b493825d442a66e20f27713256d5371167491a21dcea5250a692362a6e27dbed465e2cd450d2e0a441b6c25841eb45320a29928631e6f05ac8851619f8c70daa1156b39b86fe0687050a2c5cad7451d43d88c71675d42dc6471d))))),
⟨(b 103
(k 0x1f451b1ca48fa4d58a1ad8e9126a2cc7643dc163a849b8a15396726aa1638a1598a33bb35122a12824de72796289b24a24b419aa84518593c85948848a1d42c726a49535488d93cb14628a7d066a0f32ba7e3ab3bc924d493518717bc88f0f38d26a30c99d06b61168f92de49a5953723b251bf173e840d044ecd41ae344791dc687306b45a047ea9a49e821ae6a910ee2a51e79bc9342fa79479958e5642884d9ade4928c730ef231eca796297457de629c5049a591f4f25f5415097d62c644d93307db3bcd37146a71533e9539ac5d6643c0e6f9599948ea858e990b626e660bfb5cde465390f152c38b853cdc9bc7c40c4ba9c53a6e6e25c61aa58f330a3998c59cc5dee45c4f91761b1cafa9c61acdb229c25f813e91729ea743a8c8baec45d0eb311d267371da6de6e1)
(b 85
(k 0x9b23a4762eb3136295662622a50b1531770b0c1c56ad302d3f5524eace6623c52acc38b4ce1a09dc5a8f3708c35385ac747d59a4c1e4e128335598b7ac8b32ed1a3f48b8b379aecfa1b434ceabb2de08b2fe24da27cfab30beb58e8f326a612ed92a10ca6c475548aeaa498ad47a34c712d44ce3b392e8890e2654cb1d13531b1d2fa84da2cc32974599e4328935183943ad53ac7)
(b 91
(k 0x2cadf38cc45f86a24a4966ebf3e8a0c64afa8ce198d645f9c213526595be6454238456d7e4d2668ce4683391654e8bf2684d17f31448897084d50b249c85fa766211a8d88d5ab74388f93b84d509336fafeb61f4a0ce444927a0a349d538bf0c39110faca74fd2b6225e7414d64a224185eea69519da6b7d274a58a17ece62f79)
(b 73
(k 0x63974a2c747d136136a36197646cc72ca514e26e63282b7d7e9d1be2dc9a37ed230d3a8d1a620a5f4e91d092194249f5c3451c31313569a8d7641463c744760a28e329d26a28da66d1468d5b851b4d591f31d0e24163a3f42dc75c2146df449f4b29651a9418c8df82a757ea1236272bf8b9332833910fcfa671d639412229d1be4cdbb1d389173525e6822ea5d7ece4ac9f43f4434924e37e6e34e5e6ccc2d74ba953c2f74aee547bdf6671da887d2ba9d37a4bc1fccfba31d33aec760a267510f787d044d58e372c79c994504ee4e4a0e149ce5499df4becd63a5d17e7d1128d70aa41c893468388712ede47d4153a2345f8a138a748cd06921437d2a74526231e6b791f25f62e30c88859be974a99f6662fb539b8d397d463ab5)
(b 79
(k 0xd35b9345d0b328c14504ee1dca48894fccc59c6d86e10ea386d24e90516f3309b5bd3d374983bde45bda64a28c5dbcc9aacc9ac5e3645c9acddbecd2821134db4810c9c2ecd4ee22437546cd2ce36112dd1052cb3526b51a65a452cee9d5987d3c892926b344849e55c2c9169c68799a93912216651bed444dea36514f4112728c94246a2a08bc9e64b353b94f0a39a8a36ed6d250e1be9799ac5e36244288c9a7c1449db2a71236ec945190f73959799b29acdd26c51497e94916779a091914751629c11674928379292c1c14247497e956e11b528379a88a8adc12b869221be94928c62c3c524c2c90c2e1b286e934a4bf450546c526e506925a47ed248bb16a228c51b16f2490a0d266655b866aa1)
(k 0x50a8cdacd4bb133a8a4ac5142062c53ed64288ae97451518c54885d2a27e9511a72518b5d28e54ad86298f51998df5666e4cc99b86837d5497d0422272b515a95110e2d60a2d4e116a27e4e3ce5e1f66f5110df54218ea91224dca0b1d42e19ac745b8a335b051f4896285d043954d4a0d345393563e843172b05548a8967b2935433918e31cc6994ba14451d94e28c8a30a31d82a7430d12c9)))))),
(b 112
(k 0xb7125aba8c3baac268d18e8d14e88e9a492cbd6e28d6aa11a234489cbc8b4e87f1a26311a28d3b2f5588d23a22cc62929b97a8d82c712f25ea11564bd473312faa889cd712c79ca3a6fb1451e4a5265e416564bcb4b45159a8a125f359c93331245e6b3945696534938d19ad24aea5f3991846b1c639278dd249cc16aa24f7d24f8914793a6a2af1592b44ae85b9292b63cbe3ab3)
(k 0x5945aab319069679a62e5be63ce46892f172a12571b6986f256bd6795324a2856ad107134566bd6c8ab1da3fd2c9792fbe899accac5e87f55b658e2b45acdeb92dc5eb65be16edf17a1433fb7d72cf08b438df3792f3f91106f9bd5b55adb1c558a1638389eca39459aa7ed159b65271d08969899dcc5cb3c8eadc9985ca4dbe6fa5887126cf1162a71d97b1c5b843b7d9e1dc54e3a8b2ceb323b2f63d2cfe2cc8eb4c55868c74f2c718e5964a31c69b463a596729d95824ceec71899c9531429d9aacdb3132564e48a91d9c9399d97c9acac8e9392b9512731d3491a4545ec765e7f63863c4c9a84f8ecac8f6988eaf446ab48eb4c11d2bb1d2631d7ab36c821d1644d6f4b26e4767210f1d9ab65bec5))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((ClosedState 279 (0x60010200480000100000000000000000000000, 0x40000000000000000000000000000000028cb100000000000000000000000000000000) ∧
ClosedState 279 (0x64000280020000000000000000000000000000, 0x40000000000000000000000000800000028cb108400000000000000000000000000000)) ∧
(ClosedState 279 (0x60000208000080000000000000000000000000, 0x4000000000000000000000000000082402cca182480000000000000000000000000000) ∧
(ClosedState 279 (0x60010280028000000000000000000000000000, 0x40000000000000000000000000000000068cb108400000000000000000000000000000) ∧
ClosedState 279 (0x60010280020000000000000000000000000000, 0x40000000000000000000000000008102068cb108408000000800000000000000000000)))) ∧
((ClosedState 279 (0x80260000200000080000000000000000000000000, 0x40000000000000000000000000000000028da908420004000000000000000000000000) ∧
(ClosedState 279 (0x80060000208000000000000000000000000000000, 0x40000000000000000000000000000020028ca592490000000000000000000000000000) ∧
ClosedState 279 (0x460000208000080000000000000000000000000, 0x40000000000000000000000000000820028ca182480000000000000000000000000000))) ∧
(ClosedState 279 (0x60010280020000000800000000000000000000, 0x40000000000000000000000000000000068cb108408000000000000000000000000000) ∧
(ClosedState 279 (0xa0060000208010000000000000000000000000000, 0x4000000000000000000000000000002002aca182480000000000000000000000000000) ∧
ClosedState 279 (0x60010200580000000000000000000000000000, 0x40000000000000000000000000000000028cb100000000100000000000000000000000))))) :=
⟨⟨⟨(b 175
(b 194
(k 0x13108ea5126ad0be4741d4b663222931112fa8d523f4d757b1c808e3369464b8ad15a7b1e29757b24668fa2bc1f4c64c4ff1f444a2124549d52d21ec93685b28dae2bc7888c205ae57142e74baf45365e8f8c928aaf2c6a34846c9dd4b90557c7de23271120b0b47e5a2e34b2a76348498cac4c6e31f8e9eeb30d7879b388885296e72024d6873f22b690b33e89764cc4a49934d8e8d31a743135a1c7469c551f23f057e869885a6c744d50b0b96840c2daab52d23f48f9b46487143acc4ca5d7a50c325e3010b3a19fd5e1531d3a5be1530b0c61651a42c8e49d06f16a87bc0474a8c54b561abb)
(b 170
(k 0x41acc8e8c3cc8af2d54a25d9241cb4c766a88dfc4b6f24d63a42e22534bdb261b5524a1e3572d54a21b234b5930527e69882ad4abc9646505e2f50c5c76f2a0a1b2b)
(b 176
(k 0x44455e1e55c9896359dfcbecbe3231d199fbdcb49453535774945113915a64a28cb1947bed5ca3c043dda61a434bfc06832329a508a15e8bd17aa1ca83fb0c5187d4baf4c74093ba3bc4546e22826369ab514dbcc04a4d15695e94b4bca2cfca8d1c5197159d8e4a2fd8f1d1ce18ea314661d7763378e7216c39d90d17af14193f07b21a2d7ed5)
(b 158
(k 0x8928474d0cb18c7508e9a185164d5458676292bdb1963928a2cec51f536328b1f2c727bc8972a6af27ed9508bb2bc51b1c5294d64b56aa2f42caeca314a8cabe86f12623549ada61a2bf9f30f3b8f8d316f74cc5552be2bf71c3d0e8a524a4acca4b4ca3cc555b18b1cc449d54aad0e4f232c23a4b7d355fa195fa49234fcb0cecb496db0969276d7afd0ee231c6f97b93d0c5cdce5cf1e5ce5e39ebf3baa93b2d37917b59c3491efc9dabc41b7e8f2d)
(b 146
(k 0x2872f2d24be1a34e3efd1163663e27e832fe1ef116a1be4460262d6b4b979258fc74b4947c394792874dbc496bf9f418af52d7e4046496c7f232af6fa7723)
(b 188
(k 0x1aa5b2e69d92f3fa8c6d5aac327e30c6a9bc7391f1630d2f39e766f97e18ca59759da0e1be3f5f0e7839bf3f067498df518b72f11e5c5f95e16c238bb44dbcab889938bbb7f1c1fd122bc7fab86fa3ebd866bc57d5c6ac9dce54c5fdbc5fdcc86d8c03efa34d19c5a1a4c6e39708b3693be18d51a72dc59c7af978d3386c914464a24649765aa944569288a0e8febebe5317e2fc3571616c969fb8bbd9c6539785796e7e2f5ce6b24e2fc2ed7fa317edf1faaf2996315ebf738c90deaf08e49ca67f6196315a88a0f2737d477f0a0ad46e0d72aaf4878a5a0ad51617a6d14ab5354ce1be6adc576176f1518df0fabd1aac33f8d50535f8f9b271a0c8393f91a5e176464fe57cbcde2ec2ee5e6fb1925146294ff9f0775197b2dcbd1f41947232f10b4abedebb1115e90522371a0b9e76b3)
(k 0x1ac36cc40be1ef1086cc65f3f142285464ed6723050acd0f78847115a4c9c929457494786a5c32546df919110c72d6971d09797c3c2d8df3f87f146dfb18b34bc8c97c7ee6d3)))))))
(b 167
(b 181
(k 0x52ca190db794db196fa5acc63bf419df71f2c258c10abd2868d10aa9ae841e7ec77d20e31f3f615998d3632d8891109ac77ea8c0c9438894f0c711cc8ff7e8fd41ec6504a7e7ca1e367e54c59d0c5c5674d143b8d865a4c4b1b1e3eb51be8a85ac86c23fd214ad1515e2bd6a5dcb7434949f963918b5a1d856643ca6c8cadcfc4f96b432ab217eda4879218389fb36462f6c64849597fad92b90d742b6979095395de4cfd3e9a20ca7c3e2a2d42d57aa7ace864ac6fc863f4516a284578835ab34ea53c7facd0e2bca794f95acdcee3)
(b 187
(k 0xd2b529acfa02242b5b0a5cb099907b61cf97d2e23d234b8af602292e710248cc4e14d23d292bd5aacc5750a2a29fa925cf32695ab5c569210aa34b856a46441a1c57656e759b8c43961738d9a69052c245712b5c29550aa2245e957534daed14a28b515d98c0656297199094343480856d03b1b8d7495abe2d57a16a87b8d2e5f11)
(b 163
(k 0x59d746f8a1dbc50edf4d19ebb452ff2529e5fe8a27cd722687271325170a8884d19b690bd17b6166a16ba2cd9331086444ccd245dd4433d76be5e90573cbc91a4230c216c75d3251256d4f4f86bb4d8f3f25e21c5f5cf2f16723a4891e1e8a17b3f2bf11988c294fa4c9cbccfe9ab5)
(b 193
(k 0x1b36f2b629f53448a9d3e3f3129f254ac6b8d795cfca7a7e35c53daf43106ff93a3e19b531875d3664251c638976196359dfc16677a9c841dd2f3f2a74f95bdc54866a64aa574ea1675d4a92b5e92b3e841acc6b8692a27d599fc0f482a95195518e891555fbf5aa53c53dceb37194f10a2a47a1957a6492b3eacc575f62e681b8c7ce3808ff30a2f70e525fe5269f8b1ae20d664af262cea64fee6770b35e8b3166bd23ec7bc881153c59bcc9dddfea7dc56b2f25e24f5b166fb1672b11f2cd7b43c396325f277f8c71065268eb32d2d78693f14b3fe349fda442d164a484404a37f05b2b6974c8fb4848f831863557e64a247f87f7da7c61e8b2b1ae4fdbe93b1c5d8a31fd064ad2e2438b2dacebb23)
(b 178
(k 0x5bcb0d244355b113248c888a373e1ff1a46602991ae71a235f1ae0ab118c888c058e35656bd0aa466225746acadc5289014c92b58b9c568b5408b554854ace022a440a8cae999a8c05325246b9514ba8c53e3f011aeb529ee3af87112b11a8caec0463692b55e8bd1733632b59a8c95b8c29eb3a9c045e94fcc8ffa4ad5cf7d0415a8b516a893a8715e842ad42256a2bd9a7510abdbe8bd1a6a913144a8c59b8c5e9552b75154c04548a92f72ad528859db493b1c4386f59ec45eb545ec0459b8c17d5a1bcfa2bc6bbfdce31c6bbfcea2972d5ead5022cc5e8b33ea8c4fd553aad43ec04d538d6251c7ed849581eec41ed762264a8c648af15e55599312b75d88c053371)
(k 0x53ca7d0c88bfc64e9e53ee2928b3a1cad1f0a7a5ee29692b2235912d8892d6bdc6865c45ed3d2d8f8d729ee723f7192c3c8f8bf23e325135fd68ff0a9c2f7454a1c8f9af5f0b342847b499251480a8b7f1ff8d4afbabd3495f1fa47e92bd106e7588d75151f30f6128b014c87fc9c9f93f4b85ea5e8b0147ca29be5fca2b5c1ff8e892cebb43be93127f6f27f531fe3567f611ae2c2d39fc951f16f7e8b56b85b59d0ee323))))))
(b 163
(b 172
(k 0x5ed0c9dc948f93b59cc45fc86dbe874d17a16787d18bd928b3286c374d1448706276a57385dacd7b412620d78cd668630f272630da687aaf4bfb5e823a41f5fabd125b1b5e8b852825166261f4e31ebe059dbe8787a6d4c5992f2c37f699317f8c935eb64bc7e9afaf14a6bdfc9dace865ec0fe834cdfc9d93ba0c16435d29a5eca6d850d083b9d055d90893d746bc96873f2d249459d04d9d48d30c2b31f4b4af50d3246d2d71a31a506aeb4d851f829af1ce516bf7356ec67f8b357ca2966872ae30cfe25d46991aebd16a2cd2e5fb9eff49)
(k 0x73a3459af48884bd1ab5bf8afba5272871fb18a96cb543e98359873cbcc7b9888afeb649d2f0a2ad65ee7a1843c9da62f642fd17a4beb6a78a79dc59963a7cc42f69f3f25f5b4194114b5b8c85a8bda28a55b12f5ed3d76f70bd908e75465e35c9aa359a4c428e4b3bb1bfd05))
(b 159
(b 147
(k 0xbb28ee725f2d0d3aa856af6872714d7f841afca308e53506b3a1c8c2ab57a0c841c54a55d4728e4be87232873bb88850d7b8aa4a1af4ad15aa5a68a3bfc59d0e6b25)
(k 0x34d8690c8c4b8fb6485fd5c97b545065e5065701b7a947b8772328d9185dcacaca922666a5f69b2330854a8c05977192bd2fb3b2d92f2312ef75889dbfc90d34978bbb48e7ab92b80808aa4bb3694b6f29a4edfe8ca422ee577da088d0d33fdec0455225dcf571c24ad42332a1a9a8c9596acc56836afd6249490d5cf729a34eaf2d4b87f12a1a449ab8b33fc8c2c52b2d5786328212e5b57548ff17a525624151b5c6b842cecf72e6535064adcf2d59b8ca9a8649c80cd4518e79acac4aceb2f7f8b8cc44aea2aa8a198cedaa5c4acd1c5ee17350e7ac85492b6db8cbe5a48469cac9dcc41872a52efe1ff7b2cb435cee295cbc839319dd5c7fc068311))
(b 155
(k 0x47c5994590bc4a295b838d78f8d7166c98ccb490874d15e21d250e4b4d23f790da486fa466e2c95265b2f2864c45265b438c95914a7eb5caeab6434123e50f4629b43c3850e9b53748b3292df1ae584c3d36d2e92fa5f69254d9250c598afa1dc452d35af5d968a6b24b4b7e62324fd2864b4a6bf6ae518b1b4b5e4a2a473ac44fe9a73d24a48b39d8a192b9dacdce8d1217eab45f94a548811991b9a4a55ab5e8323)
(b 147
(k 0x15b1673513b4bdfe2fc9dace87250ad9ac84a1c7ca195b16b4356856d0d7a2fc63b4c69d54ab8abdbec24beaaff2f24fc5aa0daf4396c3cbb9a64ec2f677571416bd0e5a5e64e34e3e1f46f971a497abb10255e922b681a08aadde6aad0a9598715eb9e5f11)
(b 179
(b 111
(k 0x13b187612bb4d2464b4aec8ea69725e8792f5c60283a9496a42101becee324952d2772383acc4ee32e30f1808b16a8fb53c6ae749606780bc45357180b565e48e0f1f)
(k 0x12d28b0b2831912385c7c356ea96c445f851598b3348a32f634aed322fc7faed4a0e73facd635911f9d91117e6d23eb5c4a9a928be9344ab54b11e24965a589116ad442658658a14599115f9626dac8518b30bc8c9dc849dc1ca2c3ed27d1116f92134a50efa55e831125f1f7b8b502daea82225d345101c0a9493c7e46404b8c4444ad424abc63a8dfe44436dc44498936852aec38886037d0fa294a22d46d44d35aa58ab43f87d4294f0d5b1cbd71368a31e251aae492162836106da40fa3910647349b4208e1256f1348fa8529eb54b850c648583ec8d4369282b11fe9092f8fbc45c63242e0f2d598d510341282968d54b496d07be6d1aa2ce8296ad622bd))
(k 0x161081318c4ad42ddcdea52cb473c1c348e11a49a0b57a9a7123fc34d268e19fa68754b1925e34dfe2065b1124a49c5296117b452aa554b75991cb456444ebec24b5a725858a51574b8aab1dae5ecb469ac32525a48ec335878a1a932319241e9242eb32d14585cd63e2ccaaab4d723e5146ad842065a26593711ae15a51c38d792d364642cff167439dd24b0840a955a2857a6bd0632256ad1af2d1fe2169507aa92f65b5917635caa836ab6e2871773b0435daf65e17b0195d0622e9)))))))),
(b 181
(b 195
(k 0xd3166838a7adc59ccdf24dddf092130d1da42e6e2cebca5c99f0c85e044eec22bdc75596c3c958b5abd3b1662ceaeef848f980c84968e385869d84a7d14a689fa7a5c49b8ca58b93078799a1ab373c5c6f8b72aed30dfa6a0243ed657e2e7b2fe34eae97a29171a2ef2de52e2ed3599332d75b4ac638a5578d3598af61d5c336d33f8f9afcbde71b0af6986befed3808a12ba2dd5e42d8e4be66a9c05de31c3e6aa4cd5e5554f8316bad8bfccc48b1eaa9926f3b8794d15f5b16ef92aa52c5bebcba11b55abb4e371f)
(b 203
(k 0x11f0ef4998e25c4be063a750af5c98a48d2a6b54a2662558f2314b4938d9491889c8c5ec5c91c7f6a56c27e977c98199cbc97a3f4d1231f2ef3033397ad61f22a69aef8fa2e24c739a567b58ea14918c0c8f6a444aaa4288e144fbc45d92625b0f2032357890d958e750d38790faba96721a76b1a6b3254579d44444237c8fadc5192f488f199abc8f93377acd0a2ec5ba4c8fa144cd2eaf31cebc98ea64469572a76216e579ec87b8c5793377acd0a1e43caa48492347f0230a47f5a59a2a1447e4639e229d13391da692d1)
(b 115
(k 0xa90998fe44a28dfab8998f8e311169d5c57c7c7bb1099638af6f9c10e350d3459d5d1f1ee645486f9ec77acc4bd5ee3cc96d2222a69b91a2a144c8a91669911a41da94a222a114a16623c1237b14e91f1769911aa9123d896d1537135b912c9e2852ae0f3a1967629da28798ad45b1c528ef22edf4cabc5095e3bd8e3cc8fa2ed38d9be9d18e31d865b9be37c51b4e3673a2e85cc945217331e71326642e97112671713391c7f02033231cf1728a55de71bb4d248391142dbe27c8bccc4fa9452c99abe371138d0f698ababca6c25e70d)
(b 107
(k 0xf4abaf38114643c5ec7f621a73355ca9c7f02ad266247818f8b32b7b5aba145e841246691e7622dc64542d313edf04f9ed52645437917b652e848bbc55c2a6be9f69a84245debd23a9d89b84a1eaf2da296ae11b094fb7d5b392d30d)
(b 91
(k 0x91e34ad1be37d325522e5365a46e02852023b434e363dcc86fc6c6f95437e379936a9d4c91b2370142e446f92f22f8523f79429236353222ee730cdf56e049192710f30ab55e2b5be2575324c4eaf448ce633e56992ae5e45e9553e247b595ab70248c95c3cdf15e2bc0c9854245ce6ab8af10f67a8656adc8ce495979c2a9a37c195078531a712ae855e6e30d)
(k 0x38c59cbc5ec7c694a234f6b570a23af2f4448fc04405f29186122ea956d145e90123711618216fda76a47c50ecf45bc859a36cb49137ab869d5d69daaf30d0a227d6e5e9451bf1143488d2437e8b1d2e8df15591c7caa891d170a5569a48c6fbe488923a2d676b390e7888a1c294f5142ac471b4911197c353253413eaf2de93b54291f23f431c72111f0ef1d4bbb4a2873e367239e9311569171bf4348555b289f13e6faf440686b7222a69119c91f21b6723f433b410c44a4c076a991722dcda2bd520db1112728d348891786e15324348dda4e38d1be1e74923f433583bc75da38c578bc6f851ee96d1788ab46fd96e295))))))
(b 160
(b 183
(k 0xc332a9f172c732a7117a3b6da63d944cedaaa96d69a2299222447025845bdc4e230a69133a1d8571b28d71818fe14b0d54a2a842ed9f114c99523e38dda15f5738e237156a54b88e39d95528943193554ca12739330a22bb1db0a5c6388ba6d7157b8c57457e66354fc7c5b97157b5ceb511862854e13ea3578b74cc57cb5ba4fcc6aec97ccd237784fab5c628c96c2c4465aad2cb236f87507550d7d0969bf45e971bca5e2f63e45c698ad5ea1b2d25e43484de65a47ab92d2aa426f27112d84ab458666bcd953e15a516e2cf39c56b8e56a5212426a6ca8af256a10f6bd39c9592b73926ca47c48a946f957af92d849ec84a8c8bb9ea21be3256e579ec698a14fc44ba5c46c503ad0aa45e239514a9fc255ac5)
(b 167
(k 0x17d1799fdc5511a61337db0869d7dc66b8e788ccc53cac75dbf370aea64ea564cfdc50aa894b34ca7b9c565bf3f888575f381303519b8d3172c72a237ee221612af719af2f0c79784ae54a8ab66625c99ebcbed5c77b1c25d860c57616d5e48d8f832a29b8c796dc4ea0bc57cb4b095da88d1be8d3acccd321c49bd74b8cb57b1f)
(k 0x9fcbc37e464fe5f090598889fa8ee24cec229f6a2bcb8d87422bc55e86df236d3568b6dc48589faf6e237eb2176bd1a6adeea04518bb176814e8639c6759fdf49993f34eaf9528685c26f32d185c495945fba5748bdc44ef0a10b55b8f150223f79172fd17999a9434ce2295029d2665c687172be4aca1dc4ea295cf81be93726fc31035545cad881aaa2f571be315c62e5af4315baf839aa9559d95b8dc7f2a34c5787ea54d23e9616494b810aa3b572574fa5f54a9d266a1c5c6494a1f4d7b891fcad553250c3f70a5282ae14a5e1a743166e56e5f8128b1b84d4450955528ba2dca1a94e23f5610d37e943b0e850a1a76113f0a757b893f19f43b0f25330d)))
(b 166
(k 0xcf2662deee52e5eef05a58691a68b35dbcc47d8693a5ed32fa52e5edf1a248d2bb892b25f9929495dc60a4bc9de66a2344b6bf5131a252dbe5b468d16462be57431866f8ef95d5c489f2544adbf5be54ca8d15a72fa4c2457856d2333798688ab7e94ba9ccda62bd2f1fb3b6fc345a68634c2164f711be37d5a4bd764cda6fd1be47ccccbda63bdced1a4c44569792a634e3e5316e22f5752d350a22e52da771868b70a6ab55ef312f5dbbc9195756b7c2cc59b0eaed37e83bb7c6fc84908dfb38f95995b69c5c61cac3cd8666c54d66f9166ef6983b0af69aa4adc85bf57133778c379856a75be3ccadd4da72f29a3cdf22dc59d5da71fa8cb46f8b30b3a9ccda66c4d094582888b4da22fb5da8ccc515a65dddf2719f2b80869d14a2c8ca98bec5ea32d1df2ba689718e5bbbc8887f166f9a9b4ca58d388b7e5f1d)
(b 172
(b 183
(k 0xd309fb292a31a9f529177edac5b52b5b90123a80e1dde5acc3a94a5bf4848f9b2933614faf46794513e294f62956ecf09979b748490956932d3b58c5aeabc4a8d34bc3f5a765399af0322b54b8115ac5212fd227614f8fd2cac5b6ccc469434c98a287177e88b2db651e695153b2b1415f43b5845abe2efd22ea54fb7c266aa3ccd711f5bd85714a8df0e2596930942c2654317485fac7)
(b 167
(k 0x2146b953999adb6d64c6d54689ae5c66e1b4217bb71b0d749fa6e4cc42b26da4ad6120ab7947b0accd7059b3f2a375f337ae8511c93aa66aa624688d1c4eb68b0132a18f2fac84fcdc9be5571ae8afb2b33aa8ab0d368a668b1f30e6c55a37e0a215a236ab31a66c5336127f050b37cb46ba4dc8fa54d8b471a2142ab468b4d)
(k 0xdf2d621523612943549fb7e877128ada8c70dedf27e50e8a85b88a6e054a5145d687b5596c229adf1aa30d8e31dbe3cc4fb7d0a37d33b50916993f6f8b363d95fa2bc58c57aada733266c70f650d5e63b7da265469dacc7286df142858d397cce0b4930e28a991ae8507d2b499a6742a5c094d11342a648b8b38486faa533a1b08df22e29237ed5be7f0cf5e9436fa8c8bd1442e93337e86fbf4ca95e3cdaa605bf432da3f71237ee32f2bb1f2925768657459b56e250e13613124854256c69d866658521638f329254ec29d6fd360b2d)))
(b 178
(b 167
(k 0x54cb32a7372fa246a65b961538b79b8b0af43accd2e6bb9c598d555899acd3e57b8c29dc71f1763b58e2677d266b723e2852ebb1aec7af981099216b3615e8f91f2c32021d57abb2f647e02c7356e20975ed4c42acc25cd5a9adc4b842a5d6e25d7625d6733738aa89159b1c54d6779097cb88559d74346ab4fa6bbc2dd66222d149c4f909618a755d4c62b9c73a16663448510a97266b37784fabc5f5435334e266e21146aace9a858fb4c4289fcccc18c5a5be41feb622c51d2df3531534fcdd2e27cafd6caa9099f88569851568aecfe9b4b0ad5389b18b535595ef9719332b6ad09fa9b4c8489f99cfe22df)
(k 0x54471973778a5abedf7c8ef54da70529615ed33f6120af55b4c999996f8dfc4985a6be60b2d1f3391431a7514e5f234e172729a5e453df24cda77d0a4a866631ef34d2fa57df215377b1e9a485a74582a731f2e631d7641cacb7e7e2b6f32b6ef0b0a667e56b7e5a203651438094cab8df4c86fdddb529f8d15e28ab52a254a5dc483c250b812ca5296542d842136b6f97657c5555edfad9072cadf9fa16fd18e2bf4228451a9406f742844b091de2bc2bd166b2a84a99c08bb28410a94ae88b1be49be94584ab5fa264a2dc46fc24a2d950a2fba51e7094eb46924ec69c243cc5eb7eb61df89212a524de4f186fdc4a23bc99e843beaf71408adb1c246d6df84ab45687ed6d8e38e3e664e72c256dfac77789f2d69fbf456dc5616f9a6999cc44a68ab90a2216e52da72d83882a94a6a0c52b4ca595b2fb3f96c45bf0d))
(k 0xf92ec59a172d18f3918f270b4d3587212868f9fa31c5da648fab673112b650ca3d6de634c82b0df250ca4be4b0cedbe293430ef4c93f6fce62250d392867cc4e561e6415bf451e62a345779bf4314a61e8a4ec6f8a577cb6a234c15e8379b7e1b4d9083f61b4d2d73913b9689f13b5109fa395561bf69b072a253505a28b5bb499b9e72f9176968a1dc52da68a529a1ef3345a88b724c4fabca8911d78fd95ccc14f11a991199b1e72ef9395f14ee71cf072b641e7e2933799b7cb596b778a16f8df9089f1aeef938f93be574d28a27c52d3edf9b91112b51222c59989595ce63b09))))))⟩,
⟨(b 130
(b 181
(b 147
(b 101
(k 0x1d499b74375870725643c42c7586eb21e37499a9c2751f233ad86bf1da594b29b599928c30bf3dc8e1609c50d7f2387a224c45fc8c41adc42a9e262b4598996eda63654ca1c3db50ee2869f3594f53a647589f53ab63ad9)
(k 0xb2b2ced236dd1869392b246c387a3a1f47aab636bf07f31b1d6189d0ea134fe1ff06c3878bf1ba6357f1d18b2b7590f24688b15be4ac2fd8a1dd5a0a566c32861430f8ebd5b33723a1b31d958df256eb3b424886c8ede244eabf1336592b75acc9d91d75b75861e46eb2c9da5659646bf18adf8d86cc2c618c395acc5b8c54fbb461b760f251436292b1369f839371135fb15be4ac95b0c59a57076ca0c569661fc62b744d8476290d2571d59b0dd64448d8bcb5bac4584e96b56d6caba3d86c56f815deb2323612f999fe1e1672b31b1d7595925f0f2670b2d71b91b0d7e434508b0a7e0f2531a9f8eb9b98d18b578795395c74879634b9be2ce871b6cbec918899e58a10ac52ae41e3ad97d8cb23ad908562887c75b2fb196092936cc1cfa37d3632d4a1f4248b33ccf45481d6291d2ca1443dbac1166992b586a7))
(b 107
(k 0xa72731717eed22eeb186146bf17e9b17ea7758758a787b0c8eb65f648c42c75ea23ab71da2154e4351d6cbec918ad8ebd4db371ea1f5f612b8ebd5b252c5f93f1d0fefb8b8a71537d848bee82d914b34a7e0e3ec45b0c23a8f4588b8387f0fa9f22e9d619a4a28a9b0e1a31afb8ea44858858b98d8eae5d6b31665a62e4748e89192a6c9bacc2df1d2ec5d864dcbcc943ca9c85ce470c75177ab2ca097e1f499b0dbe45d4e50487c75b311)
(b 112
(k 0x5049ba6c8b9251231d45d86bf24a5062e5054a474328993cc5d86b318223a7d618a7708a722f1b15b2eb0d7e45c5062ec359be424a725248dde6821f492de63a50450c745fd244764737256256734ea9c9c96f5ae3b17709495045383e9e62e29cdac5c9231a6970c7566f5)
(b 114
(k 0xbb0d64757ef5)
(b 120
(k 0x24c4bbaca0aec89913509761ec43eaefb09f16b538e9f54eed13a29cf623b371d6fb1d6c34b8fb88afc4749cd05f621845df7113d84748e9f54efb60b747d89d03ba4ea6a0c7522244489fc4c8916e9234e9658622eeb22e3ac8beb53e3ac13a9c91a4ea61bb1761c74fab312244c59c75f2504f90f71310a2b49cc3df31d5391d10a4318645d3e1e54e7b23ab36e85fa745b93e6b1314291eab0a0d162e0a7bf9b63a9722e5e492c1e826341dd3e99282858eacdd6b9)
(k 0x7f838476d2fb87a9c899230b2971f7115f8f917f23599110fe1db41ac941a185fc34ea50df3231da2643a3d6863a89727ec10fa1e532b37cc754e50c63f02ed37d7641c52afc839175fbec538a70fb175293310b172aea78894131b1d5984f60be5ba37456c5c878c6c757f3715a13a4d9897d3e829d334170a9443c9a708b5cdc91c34a194370c5d7e9723a27c8ba9dc21f48b86f8ea6dbac12565249ca744f87fb58ad7cd062e3861a62c9b941a3c5c51dba9f0fe2b4f2bf13229f1af914e29cff2b8eacdd6c3))))))
(b 187
(b 166
(k 0x284d70cb3657e40465c75669118a9b18a418bf4d8cb59b0c6f86cc94f28792b93898b2c6bcac92b64ac8b391b0d7efd123618c57c8fd6f87ecc4a3b14acaeca1a4db2fb1f6444315972550d7e3ec8ec946cae566f5)
(k 0x4747683e54f4326313a4b0c528cb19761bae2629c6bae63b2b0e165bd447462c35866f8a77cbec95862bedbe14ed77fc4495853c95d629c61bac6fb15f7070d94f89d152c5618a92229f6e876c442758af51fa6b58afb5f8bf17e911d6b917ef511d88becde30c913d4ae8fb488c57a976b24947d9435f8d953bd4285ea63e229119eb9498ad1f6dd3ac3a8ed2c2e13c8f9388714ca9c768eb6eb044ad7ecf1424ad7e53b2c47b5d4b0f075b2e26878b31d6c51ba3157f6717ee13b45f8a58996b868bf8ecac6e9590398e9478bacdd6475db49618dd11323add21f371671775cfc759258b8bf878b38ecad72474495564788f6ebae0e2cc8c8fdae8b3266a73e6c24e552c32327cb5cbe8b2ce61e35e3a166c38cafdf65b465b8487c941a819d87a962937a4c64599c94c8ca957becde3230c654d2cb70c75eb23))
(b 193
(k 0x3e4958b922ef591923a491b1f63d52b87ce50d1cda438646385131f7194bc618c37dc3e724ac7dc1c95c4c7f9f71b98a74618d77d9375c8eb4ac76d2476c1c599aefb0df9f8b31f6a761ae64629d2b1da3ae9232e56c31f26bbee5e54c30d3a186b365be6371d23a4960e23ac31aefb1f707918d92b21f53f52923365f64adeabf1f6dd1f6d78787d4746fa0c6f90d6cbec2b5b22b4619f63b251b21b3438eb5e36fd)
(b 199
(k 0x31462c944e9eb1313175c645f9ae0b37dbac76be429c3facdd72b61853b2deb1d21a17e812ba918e8fd0a77ec7492bae563745fbb45fbac59a76924fc30dfb2b5295338430e4aeb838a71d66f89eb5c92848b1672c35fc2d1912225f4728e9118daed25871d7d80c5b2afe173906c9f6a66f8a70ceb317d3cafd871d7ac8c2fdfa4dc8ed0d4e1062054efd13d7ea965629c6ebf48ebb60e13b2331a6bb14b289eafe56fd27e4aeba30460eb4fa30d231d7d83914e4dd96c518afd0a16c8bf102a7514f630c53afd2e5e5fa23d971d7ac3ca48d917ec38e92317e4c5b31d7d8fb197257a8912568317efb25ed71436bd14a19437dcc5fb1b)
(k 0x3147d98b2513a97a374923614ec3918ae97323059b0cd2ae64639b49070e2c32af1b21e46df248dd6b94453a30c9187959bec59ae51162cc48c92b879131ea5cc8c95c3f722e461cac1670b91bec6593793a3236449b2e1ef5628a1bd46f8b35fbed132564adf627bc54adeb0fb4ce49e8f59ca624c483c9429ec251d711f779013999e8cb51c5fade6311978ed1feb917e272bf85bec98c1c30d7e2e4a1b161ef59192706cae68650d7f3122627db2939477dc9636fd)))))
(b 124
(b 166
(k 0x17d89b1c63ab244e3a7518630d8e192f30bfa09a98fb1e2615963bcdfe5142653563bce3a9d18e23ec979aeca08718e9130e24d4519c58628d36f926a4d63af56382ca8c9a95b0b325a0bd57ecb176619131f6d926af350941088b0df62821e586fba6862eaec31b3433ce6a7f1f66b5692524a9b13ad926a496f21f6ca3ed0a1642ccd55ac35f9111eb1d2fa535b23a587311f65bc94ad91d1b247dd35bb38c344e6288cd58efd13e24afb45863bf47eaca27e8215afd9abedb20f39ab1c4453e4457efb899351598ebe48e89ad062259456d5b357ebed86c5)
(b 172
(b 146
(k 0x8b17d5297228d7ec313230d2ec70fe1d6261d3315088f0e9a09fd5a44c4287d5196b47afc2e931a091d75ab58623c4771a45d43390ea23ece4d54222e631321e28d1ec363bf45291337899132fd619422644e54a8f226a328223b0d722944794ac35f8fd1fab1a644f84ca45fb130b2c363a74a49659c89d9889f8e8fd121c78c46091ca1d04a1c658622c4d49a8eb04a5a62fd3cd8ea724a596721f429a7c27d56f38988f0a64e4429a51eab08589afd164643eab45ca154e42c47dac29eb21fd1e2b516fd08f2e96521f3542a5d86c5)
(k 0xd9272c7139678cf629f21b29775cd49b8a75c825d32c7758a317231c4ece66b6719653889a844e546a725d4c2383dce54e3fd8e44d773f79b24528a732d8e3144b8adcd66222d3f6283ba5e42c72422928b9b8a36591d4fdfa085a4d0c7d52afdd6c30d9908972b67f18a909dc275fa4854abf61c1c9b941619136388f2ec608486175f4bb1c5690f6397ec37596514e5658e31c628a7aeb0c63cfe730f18622f3963bac9891355854a2d86bf0a79b93f0593fb0d8e31e2614eab31c209593cb0e17357eba47f8c9478c35387f22e8ea8451a9de6274b4d944ed243fe1f411871d5c92113a65a8c4787f0b3677e93d65b0d7ef5))
(k 0x1751439fd94b0cd463853d06232f17e2654e678adcd58f1f45c9c853aac4fd2f355c89fb6423d82c707360a8dd22ae0e31492a2ea7059ac91d0eecb2b6fd9ab1d86eb26e3add24458a1cd3f22244e6ac363be47f8ffac87491163c7dfa13d63c449bc649b9377f99725a0911196bf132b9196204ad63d64619671674ca858f358ebd4479319b8752d2c1539371359ba22a78e88f1861871d9a8d653ab49a89ac752f61afc978a13172f9ab1dfa4d442885b29650bb8d9acdca388b10a98c4e6afd2d22450222cba4beca5a4859ac458afb)))
(k 0x80a3c4389980cc4988a74766ac90fa47d6a1dd871b24e262a7bf89bb0ca7dfca0c9d16122b58fc1c499c22edae55d4e29c9a9cc32b0c3b9934ba4d8ed91422843eafc988e6a79a91d594439358bd062210ea728c54e2624b4139b1dea4d41666abf0599ab1c98a22a761963267671871726a4951d227314891761b1e36f918624d1e24c9892b97a44564ee22cb527227662659ab0d8eeb))),
⟨(b 163
(b 98
(k 0xb08ecb915d228932e84fa3c2c9758e106bd1769338849864713da7416e771267b0ab2ab09091264ccf7291bd948f498974d231e7d5ea4413e91228d32e85d63a8484909b688bbe8719a89b9338291b8ed442ec4b49ca92326b1f12f331277120a4844fcb333a8c244cda71b31f3b1989abfd1bbd838e5463ae2630f9a8ceec28d1221a6ca4dd3e0b323093c78b725f32913e49b84949a7c660eec32dc9f17aa7bd89105e9a5233f17af9053cfe529f34c5e87b4884f4fd36c285)
(b 126
(k 0x8f0ee08a9347a74998772673747933989fe9f10642d2637c98a4c3a9ed7226e8f08d6ac854361932a70676a89986dbe35447a0c418b6ccdf24c632779089f1316187790b7c98c6de60eed57694f13109b2138b7c478989ee42d55385d132750cf311329f2ca98c65feab)
(b 84
(k 0x17a832329314e4dc8087148d3c9355b7ca79539fa0676b4c48899addda4cc2dd2b530abad8b74fcddfe245a6cf1422557a5849a34c8fbb60225e43f0624e06ed09134b4e667caecc38df26333479572b69ba44988afa7ecf337992910a38d742ee921ccadd5e6e4a4e33376894a4616c3)
(b 140
(k 0xd315ec7142c318613ac38c8c74f8b9698a7106b7156d31379889f93b1cb58afa188390b0ed25b17a2dc84b0c4aaaea25a463d6ca1aee6a2145590a4d08a95a691918b3509a4ad34321c5352bab5d3418d422855751b0858642ab262c720627e9ebb17a284a76f93163b0e52910ce0ee7327da62bc7fa7d8e15e23e6755c8c19c2de342dd866e9f6187b137b5a3c468a115d818d4b924a7d7733)
(k 0x296c72a6df142246ab2dd8e4fdbe911be4fd8e0d393cfe9f0117652c3ad844199d562456e21586d531e186da1dd8e2ddda132bb69ccc339da099989dd8e4cd6e20c6aaed4e116ab176996999929ea711eed156d308e0cec36a9238087799b1cbf1f19e2ee9e2adda46453b4c5cd3642142c319e2e45d965a5d3d56d316e3550634e0a23d73211570b2422ee9ea7948af14f4f11e23c42a9d865bb5455c5ba7d9e30e4233cb6adddb3323e2acee30c99aac50abd1e19e1616d4edf9b9ec30c57d0c3145d99e6f334788f12333638af1072111e27d72c76f943286c3038d0e02bb0be50b1d215393307b50aada703)))))
(b 155
(b 175
(k 0x22aac5a48a9313e37cbade61248cbcb1eca4c4196d3b1a6957724d6e6483da4a1c242cd3e46d6f7512363d94d2910e22a6c749822b1d3e14ec72bd8616d013da744182ea3dbe2445da3d3e584629a48099c53b1c47975860daa723d265a49090b4fdec99c74f6a113e04336aadbe0d3b29b49f2e46994d2eadcbb1681b56e6927f1e2ecf61755e990615094d6f90b21861ccc90b7cde2438d4b491dd6a6a525e29d4b4f897498a7628c7578c72674d5a56e27c48d346fa67230a76fc2d8685)
(k 0x50c4ddc6236671f063d5e67232be1bf651bf959d9958d891b1c95c6e923e4818c39da5ec70d8c0c4ee566e2965edf25f1ba6c64be909a18b39784cd7584c7c8d885b8cbe92264214a276533955f6ba30c6d18628556e325e1b4324bec291a6c749d9039094dab8df166c7176535677b2466fda4da3c45db4d1d484b09662ce432399899099538b963c0c5590b90c25c72d0c64653231e9a2ccbcc64a689359c7e760f74d848710c338e8c3894359d74c48a5a6cce4647c5d9ec71b7cbacbe3731))
(b 179
(b 85
(k 0x5ec8fd84639762e5c6511be5c8f95b8a75d9b4a698dbe97b948df16e5f0da951bea731f9a7347356e2d329ded54d2cb447ea37d18929129c6cd4639335d95f7d3497b14d99df48e863cdf926d14dc698387d86ba751be176f98f9e6038cdcbdc7dbeab0c7bdaecda29c8dbfc53ae5c6551222848c91b7fb7d563b55e11ecf20d6ea5)
(b 91
(k 0x23c878b3849a42889fdf4eaa68d38d8971e28f16e951ad441ed4e2377d4250620c6118a4beba6953461c26a248495c3d1fb29248d91bd58830da4323629e1e7bbf90954487e36a630e4f2917a126d5106551266d16e32a46ca6b47999ca31923e37e161bf0b3988fcce563fc499444b9a491d96ae5c47f8bd1ceb4559795e9577fd963271)
(k 0x8f16e27c6d092975e9e428919252511665d618b9252394f88cbcc4cde6715ea7459961212b36181a58f294f86d0a6e36f3295ba44b495d1674d2125ed949231cba26e4bd4e7b166c794a844f847bcc24a5cf231c47adc2a2f1948e2ab1353890725edf94a9d220f6ab18e0b2772f3811575106ca4558a6de6525d073192ba30cbd9a8d5be9c53a1ecbe836a0c28a4ef28cc7c9a8a7ba92f27efa27cdf2f353a6ca44f9532529d638df2367b27d56e35c9d4478754f8f314e8b27c4facc8c8ce975e8591f25d17a2f66a2f44bd877d289c428c653a550921ecca24cda20cba5944f86d5bca522c511f5b90fb08ab18ebd12199adc6a4fc849d434f444ecd3610df3d8c75b946a22af3516e54d578d0ab83d94e238e3295)))
(b 195
(b 91
(k 0x1330998793384ce4698696a95371cb48d9915267e1c6ed78862b7c61b5616a6ca4ce84d23637dfe712761ef2b1bf37c88d5a492a51ca88512a911c6ca04d6faad32254adde69b19)
(k 0x8f0ce0c52e7131cbb0d58fadc8ea9c49871289533d91b465e64bc8d91b9aaac7fa9dc6b929a11f998d487d866a3070f9c851848518ca745d8f98f8bb23b7d23b614b8c71211aaadc69924e47e6a2663a910775593242d722e4a1cfcb4c1ec24ccaf0af34ae4fa31c8d98e918eca42680e1ed5f17884c74ae1ed4323a8f07e12f5715a854e29c3b94e9126447a5d6e25c61be55e4a43e63f091271b0a2a6c6465522848c7a6c75668512f5b8a75d8c71f2b72ee3e15643ddab72ed2e27c8fb7c48adc8caede61fe9f0538a76fcd6424263a46e32ab71a5446cadc266655c1bccc47e16e314e47d3e46d661662942a466a2ec87a128d04dcc87524a46724dc978b342be447e12910b342b8e3a20c8487b508fa1a4ea910b6d0e7e29e1678a1652c5))
(b 107
(k 0x7cabc565f2a70b2b32ba576f2491093490932a296129116e425222127324e8352d949237cbb3906947869418b716eb321678a94a7488c8a449aa0c0dadf3da9d4217c831e6af13eb3099b0e7eb70c312f376fa9d0b29)
(b 91
(k 0xd518142c24429322ca24e9a6511a429445e9c469a66e31926e53493c2414e8f618df41d94925c4b8de42f61f65388ab106cf34d3248ccabfcad9376f92b4ddff718cce4a697f0f11e3b1b2f04ca5348388585856925955529e78f044189128665539e37904a42cca354c218451165108518c8950b49b8939028d5e6f2326f4d1be76c6499bc4a987759b4c11ec36a849c1dbf0bc88d329b03242486470714e40dda69c3ec329)
(k 0x2063fd330f0fa53522206ab0c753de4e240c31e6e9126e4bccc4de47014cc74388ab18e9318e69a7d7241c0df034798f0f4853a2f4b6884538b7ba9a4b4cd48198de2d35222eca7a4c2ac62df24232a6d16887e571e6564ec714d81abd3329101daa1296859af428ed63229c53b0c4663eb72bc809094695d48ace3a24ca7212b70be8853e4055e30cb353af4579495ba665250d0718e81c84539e231e4669c3c4a60691d24368afa3448e52a16187b122a726e9925d6e2655e23fb11237117548ca4aed35671db0a14da88d98185ed66a2161243c368bbc0921b09248f837a3e1e5c6167fa429915623d7647d6e719c93516e33cb7d0a145d93f31a21534da2466d302f98f8bb81a663a2ab1f2d74d3621472a656d631d675e8e37fce40c8c728d263295))))))),
(b 174
(b 55
(b 163
(k 0x9f26626d3e4dc6bd0d333bb0c7687b67abc4cd0b33891bb4eecb05f4f8af023a8596912d7452167f0a1b58a14fcccce156cb13aaf9184ecc476c8ceec715e24caf7688d55937049a453ebd13eab13e27e52af63bcc619434d9690f65f2d31111662d22cb13f4fbf405fc8a46d699cddda1225f0ef4d2973f19731638af1264c441d35da1269f63a45e6b715232d42628d529e1fc50d2efe830e36d071548a950d256e1524eb5572d3)
(k 0x1525b13e2456e578d354ca41a5524dc85e4652c516e4d55257b448d9451e74d18f1f0f60ff0765c2e6a34ca6c1c508b96ac2e529c8ff1feaf29ab98c88515e7b32e13511862b56e2643fab58e25e7534c5b92f5cb2c3487fade5e4453ec7069a6d96c34891b253110915b9ec628835b9b59e0772285f4fb1c27c97b2d26b917a2d335aea66c34e88fbb48f92f5cb2ca691197848c1e3ec757cc431ca4e263618f1f40c98c6e5296a720d2ed13948b1cd384949099a7e735b15aa1da446d8e4e61250ecb3134e22fd))
(b 69
(b 163
(k 0x2bc8590b65857a6e862bc5da6e66670d5658cb85c8c7392310b43618769c59677262266c34845dd0d361dc344c6311f36d14d7ea7d1976adc27d2213397a4c48a2d9627c948754fa4449969a79fd76f31f232ef25447ba6471216ba5a4f9a78711ce856aa9c32d5e42e7622e962ded64444ed24508b7d88a74ed2c65c8c18675949114ead7693f8a98349971a19665b4ca4b2bf453b5d2211c7713a46a9cb4931ae931b2a9ab76a8c30bec998caddad2f11b489dcb3a622cb3788a7e66c7)
(k 0xf91f231e32d11aa5a4579335dec4556373552456dc5a25a58b291115691194ce46a94d8d87f0d1c18cb9bc2c18f0bc6c7e6a4bd4326707091639ab0b94a72122758cd446587b14e959232475363b2c31e9f2985855491a76f75d1e34f34624cc6b1d799a95194c2e3e31c1ce5ef325ecb0d163c7e361aaf725e5a5ee9906d97d94b48a7a1ca6224bcff2871b8ccc450d4d8d8a6c7d031437b89163c6e521fe5a47e7255455692ad2d2852aa9959622fd))
(b 142
k0
(b 115
(k 0xb7116c70ea1fd5a1d53a48d42132c765abc4d89b13632d324d8d93727ef35791b4bc3fc558ebb)
(k 0x115142c714a16ea9bc9c428b397e8bb2b6c78a85b98a644d62a8517632d5e4556e16f1563d445e8c75c8c753853af57632c85196c7578bb2847ca94b3a156f650cf3b88daeda61dd6e48495adc2dd9ed3b592124208329de849d8eab658f8d3859ec528a59c8a1c64a294b091218fcd6a21aa7131453b4c508a76aaec9f8d3188d339a32b714e29d762ed6ec78aa348594326a8a94394e35224a6f64fe8a7c8cb1a6bb2bc799feb739865c2c4cd9691c56da456064c48d95bb8d46321dc56a2cbb12232cad88532af2f2262ad79907a79fea715f7994d7e8ff98add8f2f116355ce25245666e76986aa9c6aadc81ccc53e2a45606f35d8bb2d68b172579454596c2345ca76c2d51067f29e3f6622e49f90c218712f8534be750abf6c21fabb32a458e9f)))))
(b 181
(b 69
(b 163
(k 0x50c998bbbebccbec849995b88b1c948b97193142c38c859627c99aede64e62212333ad865af54e47c98bccc6949a8ea498c455b63d7c978a7a18a7858bb798a121711179c6cc58f4b15b63898b1e224cd9631c5fea2b971bfc1ed3e10b4d4c5c61e69f262e32e25365291c690b29ae3246a33710657e669092e9b813e774e932af2e5c6484146ba5d11a990c7508af4eb45964cc999745f66699266858896d2d7211be31791b5cdc98af3434ce5369)
(k 0xabcc4689770e3c5d34315e357a895d534458d49b6bb5798c8432c9bbfe6229c56d8f510b92bac798863c1ea2cb90937196bd196c71a229d8adf53e530b1e23c6a22a630effa95e66254449d7498af462b7c98898953a89d752c70e361a16171f2d205798e9dc685d94357d36d2d1948e4a64d10c797a3e13ac71eeb9abe34345c694a87699892b17d7fd6c578755c8ad63d5c95931be933798ad71cbc638d3bfc7ea31b1c62b44e6e2644abcded3296292929779097de69646cb2bfeaf8d1298dda66311))
(b 163
(k 0x1291662b74fa2c6c7fcbc97c7c678ff7389b598b329fc53989b4f89163ccc7f8afce55123ec7159390f657d7551718a8c25f22cc7cd84578e365966638aeae3fc7f8c2e06da711117fae54931e67c11662eca4accbe2ec7facc59af4e2484a28afb6d0c79d6d0647c7fcbc6fc854e55c55e62ff19edf9b88d4c45517658e62ada743a9310e95b32a458f8d24297890bcf0653cb5cbec617e86698e70e225d722458f5f99bb4624949d463a766232c50e63451bf572d8a9286b31522352eb9106af718a729a2cd8ef323eada76df26246eb6252a19bd8c2bc57cddc743488c7196216235b27c658ff59b9e66931a64c499d852e172d331d6650d3394897286af28650dfea77187fcc66f3f)
(k 0x27c88ce4da9570a9dad14a2cb6e24247b92342dbf7194a14123115699b1236524646ed22ae16df3de52c5133888aae64abcb456eaf452af698d921095da7822bd8e2b4a7b4eae2ee871b44459c2e52d129e37d3353465a5f071bf0b9092b2435b196525661d58f5718e516923ceb72f8d8831e218f21ca8e318e91bf9d4628f95b93757a163f511668392337c6fd3437c2bf1acbabc1e425746fca6164dc4fc1c9b9817fd5e224acbfd8cbed74add44698d16597f59856b4432a4468abd8f571bf4327e18effa295ba8cbe3618edf2ce4468a4bcc0d7cdfab216bc8b38ddfe3f31)))
(b 161
(k 0x1571ab2910a20ca7b489bca672c50daab692fd1762667218b6994c54479334c86aaec99b0cbe174d52574f2331b41869186a9d957213b651eead4a54f31)
(b 163
(k 0xb91225c6d237e33652d25a6ae2e6336d25235eca3836506a4a4eb7d5c9211724fd5ee3236fd47c60f53371722655ed7c28b6cbcb6ca6e3512e255c5c89957b8eca5e633312da6b42be53651ae24e536d488dfb8835d7b652670b3914235d5e2bd7a35f0a414b4eb4b4bf457b5d2248c9bc7ee24146aca4c0c646f8d56193f51129bcda5734d1fa2ef064a53e2ee0602481e9467f075126769be92f177334a6da4cc81ec499da69a30c4eabceeaf6334920a24303bc89fde461b5ea25b4d79c93331b2f17723a4a624bc4ccc428c7c2ed7238d06f3172a4bf4a5949b4c0ca4b5d5e55c5eb5ca4c0eb75d)
(k 0x2bb0514d2937181c7c79c8c8d91b7e8fd1b1829057ef052217a42b141455a5f50a2bd327d2d242eca416ea91b89a92fb1b236fd2ea46db1a68afb2c15722670548ca892f7e8bb68c6c8290b0ba4ca4baa464157f8f8d125efd3cc55b8e37312424a617391a22670a4a457b7c5dc6e9223731489051866c78237e0b4d5c97b19)))))⟩⟩⟩,
⟨⟨(b 134
(b 121
(k 0x1032d231522f309d618cf4d98a3fd72638b723e35622f912ae7c69746c8ff1fe1aab57ccce225e569099e44eb3906adde6613aff97d24bb9ce9fc771a7127e2fcf9bc87d5047cd26663cc88e864e5263e90a6e852862bc73953a6cde1e37441d35e654c61d7c6eb5462b95f22fc5f9c43753f3775a3f29)
(b 111
(k 0x578bb79b745a54e8f8917f91f26a1ee93297cb942a895288995c887a4cc3388b92fa713a935143492a6b92549ecc44c9422c4b4a6572594e24ad6d2256c8f0e2a11339791187a55761ba77092a723a2b72f2a71d4d93b4d44bcab49539c4476221ee92a112f7fae43966a25ee54ca55f2cb)
(b 161
(k 0x1ab0f26625f7358c6e85557ccdaa16f3343d9e43c6aabdb2e71ba63a3e26c4fb1dfee50a79391f26e5e43ad5e832f13a2849572ad291ad8951aa5a5bb0f1339ed044a8b7578b75ccbc38b0ca08b96e8579c5862faff5065e750720cf0a4bd1630cea6ea7c4f5fe91989a30e143dccf30e26156e1dd43335d8ababc5bcdc97cec9b877b19272e72f53c3c5091d2cb412a8a4e34cacf439d95412653a4bc5f8ee57d4ec326b419cccdce28f530a7116b96ed7c2e5baff099d2586256a71d1c916b651422d43ace4e37999d05f2cb)
(k 0xe71bac51fe23e8372b3c4f8911d75b121b49c5362b61c57673d94b4a652a4bc3ab9d4ecb1ba365ce54c879538f9572fb5b97bfc4ee6313262a6931a9cdccd8f9a984fcc61f6927a4f87598d05969fae46e8a57c8dd87a3e2ec949c3497993d153a0cc4a68f3b4a63371379984cdec91988714f9855d84bafc40a9c8e9ddce4a43da649b0f65ccba1e532a123e4ee5e47c99cbc3a2045399c43afefe17f331d9c4b97cd2596c3))))
(b 140
(b 121
(k 0xbf246cf25e6f9036ea2c2831927dba5cc4eb7c4a96eeb09f91b751617ec53ece4978dfa6881cde3256c5197f67918c718e4b26d3f1313e2c45bb5dbab519e7f849aad7e27d8a2c58ed91722d329246718e9134e92315f4326e48dae8f0bf9b8b9919f56213446686717584ea1c48d624753a8f2463b8a19c506af23a2746a5c91d3ea7dba5045cd4d5d17369252a0be44e66e50c23f0f37b3c658ac3)
(b 161
(k 0x1471b22bb5365c9c6298e24c4ca8c638994dcbd96475b251c93a06d937cbc96a24db22e532cb48d6c6e8dd4c8c53e86fc0cb4b2e720dda3b7d4e32d6a1ef274853b18e9120640c4a48494c0ed2af6c94714981d0ca0ccd3b61aec5d8a77f83ae9d8a6e8a4b746c95f61c7c5398f2f7b8a7276d912f53b0da222c6ea7c2f339a989fa3cccaf99b61cec50a9268d2a27c6b187af26d4e30d8f2f65cc4628c6ccdba7f843d7c932be1419ca666657c4fd4e4edd23a29dbf210e2524b5d5e3a1c6824d62e476429db0d961268726214f338eb0da2f9)
(k 0x2bc5954244d6228c55e468313190c649f53b7c5cb3c9988b988877f845d1c1f55ec308b57a9dbe486064cd1d0ce2e4fa44d16df4fb744884fae46a273232695d1335926f4d8e84cc74389d52a2843a87738a9c28a5662cb0bb1473ea7dba1f42be621a4d189d3edd7b91d2d22ee3a7d28e4bdfea723b3929a8c8b8dee63136f89f11f6726697bfc2446ea649b3113ee1659291bb331bb1f1418ccdc37d19588f98e9f45f9ae4cc81aec5a4e27ba7cf96ed0c8e9694f82d6fb335d9698cb84a088fb75ee4a45fa643cb84c6933be9c5973161d246789f6f8931624f8c5ada44bc8dd90be59633c2b6bbbcb646e879a0b7c62937a3b443fd724c58a3e54ecb5785db2cad8a71762c53f136f8710715da85978d649172436911750a06eb0a4cce9a18ecb98c4c2ed9698cdc4cd7626ecb98d058735)))
(b 132
(k 0x45ccb2fc73b744f93f3b89b1763567f17628a4a5c4862e1e4988f9509c692cb5f87b26ed5539492934527e948bf9bb9ca683ea7e93036e8df2624649dbe692cb63b0c6c9214a89cc64b689f0f6c3b4ca66e8b83dcdc5dc0dba2d452d1458939187414fd498ccdc61a5e4deda2c4589f693295f88f08f9b89b909477faec7f90f4dadc476724a56a2ed62dd2665891997afdaedb)
(b 144
(b 110
(k 0x3dc5fe82266cecb0e24a43989f49b2db250465bdd6b1b132282993dc9cb7e229b24221f1137e720cc659cdb2b91be14e6fd8e22c9222445b2db1ba57c53c8c8ea82c527ef74b8db09b7d272c511e68c75ae2849dc848e97fa0c44afcd41554e5ce668bd2596c3)
(b 122
(k 0x12aff117132ff9c9536c9299fae448e7e5268a4d63e45c51e2e276664ce63496592711f333324756b3f6bb0c98a426369214d3eb7d53524da2bc2fc3da9def494d63e0baa128ca49357f85b50a647f9219a9332caa1a49c596c917e484a1aa6a49b65213f4730e3e54c2be730f0b548d1ec36bb6c38838ce61e2a7694cd862d32724ea745c30c8733738af19215d87432fe0d9aec9e8687165aeae649e1e90a3ea77b91f0ef2723f732822fd862856b331724d5422d6ca1d44e66a4ce83793889ada4b9d05331726647c9ad5d3322e526ff473891f10e654ca9d9632c219415089ba1b0c9097142a9dbf11)
(k 0x25c1b54e4e64261c44888ff4d939908a561929186851373f53b7c8b9171a2a788b2c5b8db6187d2224a5922158aa7246c36f894bdcc36c8991398ec842666a25ea749bfd96b914e68a3623d86354a1a6c44586a70a79994997a72ff738a7223172724be36ff65b5c3de224a6364858629c7fb643a8b58eb5c6cb6dce52c979219ab244d88b5196390c44498a39088ba3848a4d6b1b29246c9cd5e22505230a491788d047671b392390b0d96bf)))
(b 166
(k 0x3746b85ab5f4251450d86d7b6a4256c898959ec8c91d0e3ebf145a18dd2b6c772b7c5d913ad8b5a589199b2c6f891122bf2b6dd919452534b908bb0ea24c8fb3caec852224dcebf11f4fb7686d9196246feb18df246dd1458fb1cd77285dc7c9091fada822468623f5b9ec8db2ff)
(k 0x13718e2fedd6c8b5dcd7ea1c7c4c66f3311d53931658cf5c898ca48c94f988bc53b7c81abc4c8958cb2dba13f330e56e8aed35315fc7c4ce624ce6e4c57ecb04ccf5318fa6e4bd96ffa4b2416add6b8d75c99235cb9192dd192c7879317f91314aa70ea5bd4a14391a9e5281b25bf3f16b8e8374da8709f6e9aec39395b908adc84b1a7213ec5539ca6cd0dbe6142158a4e442b745ab1e7f311aa1cb3f18b396f873a5d964c4adcfd8e67cbdfe2d77317e39dbb3926e3668650d7653c53d0dce35e7f2916938aa1c68c52721c54fc5288d11ba6af14d231cbada4b4b1541408bf504da9dfc6da4c6dc533318793d26e5163a31e924bcc8b3e7b5b19631d4e31d6a33cc79cc6eabc6ed4db24dd531b34361cc63f11)))))),
⟨(b 142
(b 106
(b 120
(k 0x1dca0a5d1f24e5ad57231822df274fc9e94593c6dae21ab99ba6c4191b6288dd0d7248c5bc6daf2121e2f63e11ed7236979184cecc8fc6c4c91b5c91b5a97ad71353a85aa6e365eb0686dd1539b8c526a4d4ef531ba97262b9a1e3e484a9cddd648447b84b1c6c9bd2646c7)
(b 132
(k 0xe11d24d59a27d8a26481cd44e54ae941c5ca982f5d333a18bd8b949334a9a2e5ae6e3042eaf426aae86e9ad96b26a295d35b141a499a207337498b4305b74c5d3e24e50e2e2f642e97ca6c668c1748c19a8c11d2a5a18e162c9a8e93fd6c294abb8452cc5d30f9ba42a71c2306b626a9711d548979ab844fd2ec5113318795722490b05f2c726a2954355838d0c42c5ce95e96b48cb59562d53240c38dace95ed0ca69331475ee2c6be876ba4c5d3e48c528a74c8a987191d257b430879994d2e2bda4c5ca6c85f2b3)
(b 144
(k 0x23cab8c5b588e85913d5ea6972be25ece55d1e2d6b790b5c9a9354796b90b049084cadc6291d988b75229eb71f27a27c267738d8798b9a445d3a53a663a54c2429734ccc33cc4a6cf5924cc2dd3367133179aacc6289f26a970faa73a8971d2a70c74b8c7539d6be48453a145aa3e9a294998b33c9929711f2ea7c528e96b83ea4c3eba592a74c871294a188e5264650cce8f1433a56650d82a75e95317d1af41a1c9c6094592c5ca4949d18c1a0945928edacd7a2dfaf49c8ca18bd3d6faa9ccd0edd)
(k 0xa526a528934090d26ae94ccdc9a90225d32156e952d0c5e9434cc6fc5852cc64e5fc4cdd3438bb74b99564d6c64cd734b886d5e2ec7286167353c91e50c2cdba5d28cc94f8a72021eb5f999d2dd0996493d23b4923ba9168999e5bac705a49dba24edda1c6e3e29c9ba3c4e8a6cd56709e8f314ea4cd32dd23e35c8f92e8f0914bb14ea2e447965314cb1e1eb7))))
(b 120
(k 0x53c98cdc4753343287211421f521798a143686ab10e3354e1bb0f48436a274307560bfd6e26f312f2147465155225e431d1bb2714e26453aadae2ac41a9dfa29d2f435ecfc668a1bcd3648c4d4d6f3639211e680b1c4f9434bae57a4d5131ae93136ff1722e5af2114916a2d64ed7a18ff1825a5fa27e8b4347d72dd5bc6c3e45163b1f638a7143a2b74a1c856e33c5cc84a19439083c9258a26f0f47dc2a714f2a73787b1d7af5)
(b 132
(k 0xbd11e55acc53adca39822644c9d423d32bd5b837a9453af576d713a2cc59af4559be7245c87cdd4e3044caf626c722e798a7368998c54fa6c7ca9d6e1574352c538bda1a2e29e6e9f59859be49911387aac60af58ec9)
(b 114
(k 0x26464cd4266e2e9081bfbd421ae95ca944d5ea3d42cd0e7fa58a728e1ced6f54791d1431b4f8a72671d14e44d8ec928650ec64d6722f68753ba466c6e3e47ca9d0ca1b244788f9c8a1cdca1c7d4ee918e54e86f587adc2dd32294668cd4cadea62944b897528995bce4b890f132e152a9dd24c452b3636ff16b8989d11d899d423d3a47e3a995b8a08b353d254a1331f05f55a94868757fadc7faf592f3)
(b 110
(k 0x6d182e907312f3f70b24ad93f1417adcd2e47d4ef918a23e4c6b7356484fc4e36f31e6192970fef3b18f989847edeff23e58dff531833f26e54e3e43df2e95389b5a8972a71f24228d1f4b8c913342c7566f97aaf46696a44c79ad4cd4888fcd447e6b1311f8eb35722cc4f93322f534d566f9292525ba484afd9cd0967998bdbcd4e3b1f22653e068fc3dea47cb3a7253dea47d4f0f7489d09abd27e1b52224e66486267519522931368818ffe78cd3a35cea9923e2459a45c99c7dea4fd4e0cca9c75325ac9f12654e431f0a74eacc8fc30ff488715e91a4e49cb5cbe921a6c7533a90b353dd592b7)
(k 0xf90faa70a31fe7f8d94ecd0ea21d66c9139116877c94723a9cb253e5a4b4c3c5cb5c3049bcfc1fd4e1e4e5f2c953af46286f146a5668a70ba175324d4eacd5c9492f437ce447d7a305aea77487f2924ce3b1f28a23a758fb15eab7))))))
(b 106
(b 132
(b 103
(k 0xfea90ee990ea4d63a9f06e506861c4ccc95173787d10b3504d282a5a1a42e914ae13f89926651e6ee14fa6c8b8ed26ca3a7dd23842ec943bcdc4bc5e6ac50713ba6e272712d27d3a419cf6504e33b3f83fcdc5ce6f3b27f176c9433465289d3ccdc3f949498c599d3a7107d3f8c59ac5d3eb3)
(b 184
(k 0x49451c84889256297d49686076634ee4653ee99b93309e504eee990a6c748549dd361bcb4d7525669250bb2fa4ae924b3562bb42254a548a9a08b54995792a661f499d24b70fea94298d2673510a749f499a4d3edd0e9a18e24bd412e61ddbb33a48a1afb27828c9264a4a95419b87f2ae9f5062e524a4a74b4b24b4941a49379aa364ab3)
(k 0x28b191698bcd48bd745a67e4fcfa64c945288d668cd125669a4708e1a0a950652452b7427d4ad344885286b5a7cd9598e9136dd384a091d5493952b4c43d0acd3ad346e8ed92aa62cca4e566618a7f13f9299597a664fb4c5c552ddad94116ba3c94698a9708c913e9dcacce2e870ee1f53e1dc74a7e8650c4d93562d6c4487762c3c92a7dda43cadccc99935050751b26954c95a636452ccc4fd0d66ab21e26b1d5268214ad326a0fad3a4d6c19c59cd69a9f43e66286a52d27d0fe5254a9d325d299)))
(k 0x18b1d12528733768fd8fb744e8a96e9210dd3fd044e9251128d87c4dea5ac134a4d34ab99a1ef57e90f8eb4c8b937a09696e85ecd5fad9))
(k 0x4744d50ec53744390f5c91f74859cd54122f3722ebb21efd7ab644c859c6db22dcc713ed9498872671b135679b29d898492149b96e25e7f639376cbd463c44a0c6d8a36462a1d113246cc6d760ccd90f29f08da3a72306824f9276cc443f93e5041e566b96cc6ca98bb4384e63a7d4fb25baf32665b91d6e8768718ea3d6626490a3ced13e3151e76aec50d1e3b56e2653edd07d628996bacc9289f9b89f8b8b7909da2435359b65d2eb))),
(b 187
(b 120
(k 0x95c746ebac9a87192bb4958cac4c3155b2b13995cd5e71115d8e979166fd2bb1d2f335838ad88a449ba9254c91a3e564e6422b4908538b84cd24e2b375b0c4ac90bce3a9a8549ac8ea748a4041b5431d2728088bbae3ba14c91d156eb5694d4d44b901e495bc5203a924a1d6b39adc444de675ce6f224e9d166a48b39fbacf78cae487831c4c92c8d217684fc6447c9470cdc226d78cacc1c64aed2b659892acd872114212c1be8b7b11f3f5d87761c5dd6e9125878c733ea2a73270a192cd6f24e5323cd0f8c8516571148dc2f5)
(b 112
(k 0x24ef338416532314b3758e11d6b3a48c71ae8f22e9b2c6b395b0c929fa2844d6f2912ae4d64a9b79c6c8c9672322463b634c850a9492acd6a49c59bad8616992bce57070de4cc59cbd474ac1c747390e2b5439224e4934dc449c8494d6f306b66af392926f24ec92c9c63c3e324444de3288bcdc2f5)
(k 0x16911d91b0ce722e46517639350c12329974c3cb18b54cc1dba465ce23ac50e91761b526871e2b9639352e58b0f76adc1fd82305665d93e315da3d4314f23144daec9f2b2d6789ba6f12b23b392572f88821d16695c8692f2a37a9fc1d6264e463c49391731d446ba0e3115da7d8e4d42291937ce447a64a5887ad88fb5bd46286fbc8bb4c86f56cad9ef31da9f89b132b31ba2d57611f1359b5c598bb0feb3459dac57488f1ae991aeb51baed8385926ae109fbfb149a9359cc849089f6289f5cbb427d322e58add2920ee41eb71d13ba1c5d213f943125a19438bcecde08cae46b4316b174fa6c24cee1e319484a19078ea4a5de2f6b3f853232710bc1c5373f893d0ed6466767709da489a83cff174facd86eb22e0feeb121758bbb5a6c8f74847ce4b90def3678bb3cc3a66afd3dd8e114246228b1163bb0d8adf)))
(b 181
(b 147
(k 0x4d1da26dd224aeb6e8d9599062758e691361f56663a4443dba166d91d890ba46eb0d06166eb166cb788f547443cadc8db223dbee96390f21e43b6487859c75b2eb5ca64738ed5b8b9186c5758c32d241925dab147ab1cadae5b26fa148e90710ec36e875b0d666392347c4fc94b70d990bacdf74b045b8c76f8b32b6ed13761b15d647495ce447d062ce4a1068d18a9f242c323f0c9b98f8f0e9638c39089f76d6db2ad)
(b 167
(k 0xc113e46d32cb28e3748bacdb26344c8b7132516e89f59b657223c55ae421626dd13eb3648568ad62c5c45d5a659174fa6c2baa93e8854d8aea153edd1ba0ec42c5db265acd86eb18a1ec9f10f0f5b90f167071bac3758912d22ccf626eb7878c54fc1db2ed1ba4e58e28c83a659633c4e6f3893d8911b3572be364ff0713241f2a3250a132cb4d8fc648b35cdb464b0456e7e336c94d97795ce53e4e41f6c244e737928e375b233c6eb6572375935da9895b3c4e6b6c718faeb2e5e2b465b24428994eae5bef3)
(k 0x1371761258aed2dc4ee42485e292bacdf1e63cd766e9963cc7ab2c838adeb62eeb1ba45dd630d963adbe4db48b911e4512f6794311fa122bccf5089b1dea2cc61bad729912f658f3246d97a91775b853a2dc8389965b74256cf898cb8dbcc91a0eeb78d24758eb227792e874a84c7608f51e7132265e5eacb1e6dd116485177487d1d2ad116b361baed256c1ee26295d7791d264432bad72994e8b91721e5ea172f322e44d72eb24de48b8d9769177991775ab58a45c658cb8ba26f30b4aed8609d61da62e89bade339)))
(b 199
(k 0x50c31e7e9da74388dd202cb232eb7883cbac90e84c174c9448dd631c62bb61e242eb4fd8630e56364abc65ea2ccb49d48c8cb38a74908eb8cbc5933912b799372ae2cdd69fb646389f15d11f8d6ca466eed2bb471ce31eee3b61f2b8389320e25c95d25eecb27e122c518ac795b649b89f286f130e26c65acebb37838ed0fadd13227e86b3a4bacdf618df1e24ddba44d66eb24a58d322cca9cde26f329623d6eed0cf7992f166f765cad931d)
(k 0x3acadc9c9fcdca198d2e8d7287695696d19f4349cebbc98d10a3ad5b6908233d0af1a4c9432de61ba65bcd2232c3664e32e56871663759e3c5967d1b26395a9183943166575c24ae92375e2cb045b8656d92424855a2447959bacdf618d90fe5e4ea358d95bcacf119e9588b25675375b2f31662ce7e3743facd86eb5c8df24e23d323762611ecb95bcc4c98663626eb0b375bb5931d1723c5963a5d61eac71ba2dcd22e4f39116efd0b964bc51d17248495c5ed245dfa32c8bbade2256f32e63a49bc8d721e325729d0fa4ad8d74bf475bc418f2b7b8dd5c8a164c753230c6f8e975bf430dd6f11871d568eb1d6e915364c763339))))⟩⟩,
⟨(b 102
(k 0x2229b0d581a7c289daaf137b49ce8f0fe575421fd7a40d5e23e8f40daa6726e0a60650cae3f48e47cadb2c4cabdda32c133114f90c91639390af1f50d690ae40e3e4dd3ea1c551f330f611ec78f88f13ec77e95f0ff2f65c8c4be222f63e1a434cad1e1a43491997b2c97bf44ad1980c45da4bc4565eed4dc237698093336c4448bf53610c2bcb49a623010c67f08e26c8d90cd26d10632cb2c44c69163adc5e8b716ea11f2bd22a4565e11f0645607337690f05b2f17a9b95a169722a2ac9248d321ec27d23052669e1370125c34c0d7a1444cc0d5e1b41ce5f1125efd17380c0d8e2ac56c0c97bf5116aa9ca48919c91b22333222d52a246d11999436ae54864e49ac6c9cc442be8719b49312631f2731111ba8c664e13f5f53c418b298e9e81a446889f0c74e98e9e1a49f16da1d3d262cb3981cce2af3)
(b 110
(b 96
(k 0x18c418c68115d348e39aa227510f888572a901222d10def72064044ceab2f8895d5a2ae692631106b350eee33aa648492f25ef33183f9459e4848094506b70d24be624063248c918bc9aa74ea1d4211a522cb1fa79aac8383fa654d0ce277e92f1032dc9c4565f35798773cc31ccdc69f)
(k 0x1fc34a7c2e8794284f954e2526329d0b620cfe48e028b0e23f434b2d3610a40c92434fa44444fe4d53e1fd4e3cc8888da743224d167705a22e22a7399312624c6ba2d243351be1454e9988b3f9aa80c45361fc41a649aa343389daca0a9f2a8df48ab42a91a7b8659ccf21be7327d9e4cc88bdc4d4dadf1029f4e8a70e2cb1aef712133b7c1058199c869f48aac4c6ca534fe1d43b8df3390f3fa4c5e8353aa7d3a196ab1393190581a7d22084658672f1a43ba3516b90b64fc1d65e6d0b67f4051621456ce49087f4193f53486fd09f4bcc6f309ac3cc6464ea4c4d26d0d21a43397b2d22b7))
(b 100
(k 0x40516ff1223e516bd0974db2c938458f64ce5e91768911567b1223b5968b05e08ecb48a6c67212424fcf63fc7cabc9bb7d3622a7b6248ab450f1f223897b6a572f0d21fd229f465da6312e25e6b5788515f010ba915e888a6c50e36f30917bc85be832663cc99bb43fb2d5e202ed45a4c8a91d10a9cc4455a94cb488691f21ad36245ff2f2229f4b91d14b4311a2225d97bfd16e729a176da086914fa321a452ccc34c04a887b3ba449c91ba891146ed246e0283958691dc8f87b17b2f4187b3ba464243c3687b48cdc84a948a87f4fc44fd465da2948acdc9a91da6ab444423a5e5ee70da50c8e454ba7249999e57313c48791d4b9fa43d4a1333988a7c5294d48c65fecf)
(b 112
(k 0x19515226c45a4ed62f0935483dbfd2e4508a116ff266933da745592f22ae7a892d82893688a94891b25eff0f6a14bb14388e625c47838b554e7314e4bdfe13a5576a2dce22d262449907f379c536bd2a63b65e404d24bde629c53a4c9090178a6da2af)
(b 114
(k 0xa8bfc7fb9c444be3e8e72aa3c47aa4478e7a8a0aa51fe24c4890a331a43b9fc9887f56b7d36558ff1154d89988bf410cd3032953e1044cc4418c7ba64219455a10d3e551fa7d20e3de226ba446920e3f922a547848ab4851361910a9d2324d55b014baf41a45e4cd264f8931015e8cc5e8a57fc3c90b7c848a57fa7cf7568f721e531fa909dc2b65e4f92d6fa6c8793eed4c849bc52326241e3291c3c3bbdc8185d0bb579bb7d1eaf)
(k 0xff24219daa8f1fe1e5aa39d52770f6970ce1d43d90b4f23a42e42ff53b144b8ad45891122344eae324d8a27c48572670ff0ef21a8897629ec8289123836ae4ba4fa3c7e9c44b9314889aa4572ad26556df23a2b4419335694490a952620c4195190bcd5627c5115afd25d363cca50d615d369908e55cfc8c9194dd3646499bfe7e630ce27ca199dfe0bc19ca7434d8a9cbdda2368fd3c5ccd68ccbde64ed1f0ce53ceb2f53a4c8c9194994b15a937691f08eab4ea4bd334353c0c6f849cde86799358da0c9c883a894d8e88ec6c6f23a0d66a756893918b8cd454a2ab2f40c26c77a198d324dc20ea2f755c85c6af)))))),
⟨(b 132
(k 0x11723a27673211661f2e72ce721174db9c52acd9a3043a9f44885f40e144688952b25873314a30c619c464d257e1c56626c4bd7e176ba5f5259a5050b2724e666a0c85ae9319a4de3a65460cd67232a5066b395287126f1d15166a745f9f5025a4b4b04a098da88b4b35821f4e33946a8461890b0c51c5d9a5248592f90ce45494ac35fb7c5a84397672122b58e8b53353a13426b146cdf31d0be9d6197f1339cd7c5aa732109a1176316a879c91d66cbc4495f54868eff5316a2a64f6b0e32f8e85fb353ac33a8a91521c5428b11228c97c85a64cd22b509acd1214d58a2053a646722fb5126741bc8710e2f9a4b0d1ac7)
(b 144
(k 0x54c5ed1ca9d24c6951a3ccc1471b390bb312ae4e6a645e8f3516a1c461d2461a9d26272812354221ca709d38b0d395e8bf22ea763d7c8790b2668d136bd21e235a6c746c63b7d4657c26d8f4f499392a64e6669313a4e4ea46a8426a5d26765438a74daf4c76e8a517a19b6b46e6c4e51b53267655995f27b6590d2ca38bf9c98917b0128ec9988a8ce443d7cb49674fd1c2af69a3d943267221d6b5399bfc879655e8a31a77f2ff631465fd66b5346549265957ec3998b54c45ed2458d6b9b1422f54f479a88ddfe42544144e218b6d146a33312228492a8cd673411ae2fb310a33929243e738d3893560861ad44eb342d63628f1466d7460d14389790c3ade56d6a9ce45397fbed04548c704db1c9b792e8d360cd4ea2d461dfd2716b412da5ac2ed77bb3916a710e218ec3bfb05031d)
(b 140
(b 167
(k 0xa11424bce28713ac92624bd4e1532fa49f49128a2d66651e8254c51ccca0c86725741c72b3997863ce497a9e6a750e21433307e8b1c27d9c89990197a6d4e21c2e8fd6a81)
(k 0x1332ff45183350b5ca8a0d466a1f4488e1a5b145b87d6089162942fd16a26d050264445ef21f4ba26bf426d054b390c2305fa2697d2aefd1354b4911218eb2a83511a8bf17e81389470b540de56912740a6b392ea749e8a5df53d14e29ebf3516b41bc899ad4a5d7c97bfcfd16b41a48b519ae12832129652e8b272e230453a868e34d9b35b48812435f5444bd26e12d253dfb27133c88ddaf94f2a3337e899ad6c1b48c5a0cd6728d2be4e68e5056a538979d46e893b7438acd1609edd53d1c8db647fad4938e12d2c19ace50e22f3d0bac728e0e72a714896924e5265e8b26a4d4de49d17390a36e89f45a9d36bd2fe37e962f497bfc5a57b4ba38bd133a98896fd2ca99959d8c597bfe72c9))
(k 0x5389ca9dff2f29f270b3a48c78dfb3afc43eae56d3e26eda7d9c8b313a9b13e87538bf9dc62c2c52afc5eacd8733)))),
(b 102
(b 159
(k 0x292990fd52ad27f0a9889114c84ae0b4152c04828fd14388a6506a3)
(k 0x28c8eaa4a526220e0a26489a485a68b310b551bf4fa22b234691f648b320221d6699222a324648d66978e84be2ca7cfc4586b21cbc8f97f9488ac4446bf48e97f91ca56a4748eca602b4a0c7c941203952c8f9bf962b4bec4b87ea9512086333e94714a29487290871141a8c9b1b14a252a915a10d4b554589194197a960a7a9290e620e532310647c41c8ebe9f90197c7532474222598ea644a61ef52822528391c1546df1622532752905549434bc4ad4a625331b12f3fc7de24a48d1168c90188ab68229456a5c5496956924b49155292f12eb34c9b464887568ad528b34bc0497852c1494a650615329618a9599fe46e923a1671d438b3469490533fcbcb8a0cc1171988838eacd320fa7f115a4ad54a2b453cbe33132df11a3fc9c4388d889277ea0d46ff))
(b 97
(k 0xa5304508f91fe86b0532b31323fd0116d9231d5228420e365b5a8828c136a1b494747d3fa7c91a3a37895afc978fd8d9aca38e7368b380c8c48c30d9dce609fe0a325ea202b30daf106b36cb42ccdb231fd3220ca0a149084d076391fd071b0fea15aa5c4186b9b4c714a895a8b34c87d1061dc63a0e0a0be891156ba0d6a3f4fb1b20a46c599b73a4743ecc42cd06ea8087d92b9c1e98936945808ff8aa64725544156646452c6e926d052ace0b0d1671d10559a3a7d0372094a74b5cfea3)
(b 137
(k 0x1fc4a6328b08994932a325248d164ba844a64a185321f5421f430a9499519290d70564acc52894b343fa852e10b252625d3247f9053b9b53e46c216529f0faa125299598a10a53b9b450d844491b3ec9546c110a22d3225d4221c36a5d4abf)
(k 0x1fc4756a21a7f60a7c5289960afc5491d5a86ba951d22ac122a21e3aa93facc548ad6b90d60841accc11470c7638ea62b5448a90d74cb049888324f118e941455aeb53fa8c4087f46892974454ca8d4f9451574b95735b054a1ac44a7c3a88d3f8834fb1c8287f66acc46893e5491d048ec950d3fb0d5231c30d7e492426d116a909a975694f2cc928774590f7a95782b04919232d8c793b0d4623a7511a22a7f31244c3cef410a3d2d461ae814b89f0c69714ba1a8cea2344694d94a947d842b35069f14f1c566295069720a52d0620e4ea33fc6c4491b23a754595a1a4939fc94a2546c71460eb35a09359394d223492371d96bfd6afd))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : (((ClosedState 279 (0x68000200020080000000000000000000000000, 0x40000000000000000000000000000800028ca188480000000000000000000000000000) ∧
ClosedState 279 (0x6000020a000000000000000000000000000000, 0x4000000000000000000000000000000003dcf180400000000000000000000000000000)) ∧
(ClosedState 279 (0x80060000208010000000000000000000000000000, 0x4000000000000000000000000000022002aca182480000000000000000000000000000) ∧
(ClosedState 279 (0x61000280020000000000000000000000000000, 0x40000000000000000000000000004000068db108400000000000000000000000000000) ∧
ClosedState 279 (0x800060010280020000000000000000000000000000, 0x40000000000000000000000000000102068cb108408000000800000000000000000000)))) ∧
((ClosedState 279 (0x60000200020080000000000000000000000000, 0x400000000000000000000000080088800a8ca188480000000000000000000000000000) ∧
(ClosedState 279 (0x6040020a000000000000000000000000000000, 0x40000000000000000000000000000000028ca180400000000000000000000000000000) ∧
ClosedState 279 (0x80260010200000080000000000000000000000000, 0x40000000000000000000000000000000028ca908420004000000000000000000000000))) ∧
(ClosedState 279 (0x60400208000080000000000000000000000000, 0x40000000000000000000000000000824028ca182480000000000000000000000000000) ∧
(ClosedState 279 (0x60000208000000000000000000000000000000, 0x40000000000000000000000000000820028ca182480080082000000000000000000000) ∧
ClosedState 279 (0x6100020a000000000000000000000000000000, 0x4000000000000000000000000000000002dcf180400000000000000000000000000000))))) :=
⟨⟨⟨(b 157
(b 161
(k 0x13f2af592b656ec255ef237ed285d14939592669fada161b23edbf5bbc804a844a9542e976811f65e493d8487eb58563412751f58231a2ec4b612d650e57694c99f1467f44c8792d7dde493da54556ce4638835197950cad8a7a1bbe1e21456dee8327242b1d375f8659436fbdcb28f7b4965ab9279cbbd2b31)
(b 91
(k 0xf320ec312b7bb2c42842c94cb7693f7bafc6195995c3ca18cb29a4de8acf30e4e4c4a6caca2b3e1e1dc9f885619d4514e2832b64c4a1ca449f0b39b2939ac9ada28c3a6a4450891248094289295bbca7459a44e29f5fbbc48e7217eef28a2fc77ace637f3889f2667b92177cc4ad539594e52aeb0adbce722cc41a6848ddb394a5defb)
(b 81
(b 146
(k 0xdf0ba4cd4bbf85d4d8ef428ef93a1a52c99ef6ca2ecb2d353fb093b28630cd4d94ee30ddaef09f9f543e0b7ed32524653499c9c2cf0f232d23669f2decb25779236fce4b499103377a87c103577de559c683eb7c6467fad13f7794391a17c1b294727f4327f5742edb29)
(b 166
(k 0xad2ae37ed24bc9feb6ca1745fb1c86a569b3135aa68b681924e492169abfbc86f93f798efa1afcde82157eefa1e16d32516e37ed345)
(k 0x7996d1db8591afc15b6917f2992bac519235f84d25325758b70e25364aeb3b55f2b31a918adafe8629ebcc9e9a1c495a54262c73bc3cb48f71c163de4cad871a2625d38379a687693f3bcdc9f93fc2d6ecb279c898965a1c9c95a424aca7d345fd0e4fc1a295913787a87652634527e27ebfa1db6524e49f8ede0da5432b64eec20bb8da6865d2cb2d0ed22ce726849c9bdb4d94b6ca67ebf25629b99ab8adcc6662b74b2b7431ef2bb49659fbac3dcba2b7922fc692569f30ef226e2f69f24ccd4313f4aadecb2792bbcc6961b293f2778d2462433fb2943c6e16d2247575e424a71c6d84b496992927a1d96625e42e9c12fe3be4f8dbc9430837913e852ca5db4c94495d70da692729ab4921bcf068a50c9893f50e4b6531b4513fa1a8ab4eb65307)))
(k 0x3ac4adeeaf059429394c86f87b0c928999c92d273236fbec6f93113195a0402a6476a155e2ecacc3c98bad862533f29b310a69dcff2712598badde48c428c30422577b65b494d1de85bcc943bec2175611762ea86f32d132619237d8751332d6ca95083129334aa65df391be43d5e3ad8632d0f10aeb2ae5a71a32cce90a55df31c29a4658bb758a3c947989f09b5b75cfd862bc4c50237eb2f78d8d704ada687312f250ca1cce4f3927f292f21d6c250c9dbac99c9e62a6c94bc83b57e65a5662354534937914be889f049a1e36cb699292b16592d0c618bb998bf5ac9c56eaf0f9ce14ad867939310e29f5f93909fabc95d79977850e4a9f12577cc492d349f8692978db4923968a1bbc5a6872598981a6e160e12f4d4342ed2577ce44cdde37ed32909f695e6495d6494b493985ca5be0ef2524b4d16b3977e65f67d))))
(b 154
(b 175
(k 0x50ca68df59c78cfc37ed371a18f18f94d0a5a6cdd43878f190bbc6589fbdc3dca691d22ef2e63a3dcb7a196d04777d361f2b27e5165a27ccac9492d0ed2634cc9a48789f8eb823aef2911f69b0712250cdf77c6c658cf1bea3a19219393735b450fa1f716704c3e46ce31ef2a1d361ef5)
(k 0x21f57186484655770f778a37ace497848da43565f712d2265e29fd75de8dc74a1b6a257594c8eee255a0faa1c3ef241ca1b42850f2245d63d543b4ab46f895b1e4e5194375de64a2865152e6fbbc6c84fbac5aabc7d8386abb5868d8bb36b6910a3ead4d577dc47784913625025348b4899547d143b4a14b89712a8faadda8751de3bd3a5d06d77836bbcd241c57cacaa991f71a1aaef27e96c1c7b8d577caef35d1b236450e4a5c44fe366eeb839272b72f2a65bcad432d2514e4da75aae92729693eb4add771b377789f8da463a45c8b8996c8a187cac9587d19195de61e5e4aeda4c6ad42dd16918ebbc9584acd70f56bd6734d))
(b 142
(b 193
(b 141
(k 0x6845f867cae1f7934250d5a37c2de871bbcc9449eca4ac358ad47e761f39123928bfa19914de1e37c3eb2c3eafe2f29)
(b 136
(k 0x49498a5479c9cc6965b48850932ea46f2968c79488598afc4c820e7f2bbc87d06397657799c8c714f9cd14a797faed6e6226e9194c3c49d9e4dea66f97f17ed7286516572531ec725649dd64dea649c61e4ebfa1eb52249ca1847b3cdb7b24f690fab511e30d066382ec9d795f96691b88d750c489234795ba1a1449ab4cf92b45885286915fde463895d14279a426e8a554c95a20d3731cbc8c720d32bf48e36bb1d)
(k 0xbf1d71d26f0f24e2cdd62dc67b644cb2c5af1aeb8e8cb11ecf8792515b3917f2944c5099e12299658ad17e855c40babfbfa45d71d0ba19f7219d7e3ec3d872b0b76588117eb76f92916e2ce2f2709f6ec3c9192b8bc7420d9ebf578b8c5c1d5e60fe551f646bf6185be654324e2157e376876931e50ed649d6f79256a19278b94331f17d6ca45f9298b8b7a1c34af883a18b787a4f311675b8a2b2e2e91c75231b)))
(b 175
(k 0x24b0d2da50ca1c8e3a87ae4ab88b758b8d5c53e4aaf2a62de8e55e46b98e9231875787cac9b8bf9f943989710915c91cb8dd52f27f2547e3aef27e1731d098d150abfab9232474b92a3e37c17f2549cfaef22e5164ab6a4e24b3f6ea44bf8bf92a94878b76c96d5fae6871b24a24abfa19252d26c9756fd0c9b959a1c8e3a4e45fd5c5f9a915b756fd0e2e4fc45eef572465e6eb4387a3ef5)
(k 0xdf25e5d28e5dab647e5e4cca1cbe7e244a18efc69835d26e1d5a14287d60bd6471d22243d2f9f9764ae472d222081cec3ca1c4583392ba574eedd4476ea29eba0d3490f2fe5fd062458f1b2af11bc8aec3cae9438ebbc87871a1c6c8ea1e2568711c6cc4918a1d1c5b8a36fc8e2e9f84cf3b37779434fc9390f8faae136df10abfa1c6e624fc9d89fafe8656d4f2473b3333fb892124f3b0b76e93656c5fdc5de1cd7343b49271374398c6e4a1839fad3431275f937878d8a448dea4d18df4ce2569a1cc62365)))
(b 136
(b 175
(k 0x30c98c84ab9374fc9490cbcbd937c493791d342ce6e4de46514b2c9642eb29b271665d53f24b6923f4d3c823a7d7e93d0cb48b3bf891b69721074326216b7f17247a1a7ca1b7ca1891a695f2c74398cbd7e59450eda50ecaf10dfa5da4a18959dd3e50dbe50c57d3e5f4d7d82ddf66796d5fd0e4f1b147d6a6233c67dd41f4b9b4878bd4b9a29713d4b9baa7c5a536dfa1857f5b3f27f6d0dfe2da64a5c65e13e6fd0c7dd4c1253e6bd061a553638a2a7e4a5fc7d8e6b6a7caccbcbcd4f5a91a6c74ab9659b85150787a197f2af394bc5d8935fd0e7e0bf17f8f9bd5cb5d15437894f14f432962e687752563c68745988f126eb684cd5f3707523bef5a7d11e419437d88e9f48329ec7238c3cde4e912fe2bde24ad4e41d8908f57eb66e2bdf6a52562fe6ea1bd69b0f)
(b 193
(b 167
(k 0x46c2b92b8793f97d0c9cd4c3ee36df31a495864ac95bec23b1e1e2f7792562cef78d979432869f2de4ae8a9f9539cc3c31ef29c8b9adc93baf1b2fd6a443e8c34bd221f497a443e92f48926f227d2f1aa5a523a109197de50a0db8d0924acda365aa7d2a697986915687f91ba791c93decb49f443f6229f0f1e359cbf1a914cdc4f18496a8551869109f5992f25f43bd99da2ad2991364bd6685da847a7ca1a6c97acc9788bada843f84548a543f8c7488b29d12ba287f1766d3495b1b45389b579fcaa43ca182d59cbc2ab0d22992563664663e5eadc6883a869f2fe9694f9c89d958d59fc3ca18c7c6891286b3bd93f6acbef35d)
(k 0x2cc5695fb48b324ec39d85d15b8918ea18c77595f93de65f252f31f17124f79ad86bd9493ab42147aab53e4ec83d0ecb692d21742e95742cbca1a7d7e5c455de69f37cbfcbdf64fcb6a7c4ecbe4f799299919e31c4fa14e64bcb24bd66bf05b4f9972cc9e631b2b6cc8792e3c94c93f16b430c7b5d6c619f72bbc8d91869f8c31ab3a8f18e5dc6c9f657790320d53a9fbfe72664c6d14c6927979272b75f2f32fd696c176f38119e1dc48d958e42883313654ca74a2b66630f))
(k 0x4be86bf47c6a9431372faec3c7d95b0999b8bf78d5e1e8fcb4574e260898d753250cbacc63f3925e4bd3e2557625f8d25ebf2b616e5f0f98c44a789163976195aecde462669f2e2266bb2331a6b4724fcd2575330fa18911222471a244246bb8d63974be84e9230d3ad48d771a71069ba9ad6d6babea14576624c46dbda66484989435fe3414c45229997c74938bf13e49e5f2347c5657e53e4e2fe77112ae5144868b575f97f09f166835f9ad789cc4db06871b236684c1246a79793729ec78fc3e624fc48d6c7f8c7038ff389b250e7f230bba1c7e724fcb8a7e9889ba1cbcabb365a517232e225646ff28e0fabb24757a19999f8f124f3f14733743788bf9fdeca1d5ef212f39af2c4d0d279892719e2edb220d6743121a184fded7f3fb4c6e4b65)))
(b 124
(b 175
(k 0x2944955e3cd0c91883a1afc6e90d61cfc4d892d7d4649452c2dba4dc87cfd86eb0a250c4db14d252c51d0c27ed25b45090b4f977336b27e434d6c753e5b425eb57185d649f96d8596d4fc45d344de1a22e2e9f2db0bd6d1cb494351c8cfa434b2c3c51ddc43e872315a1d5422bcbf904fb4d0fe33a7bab90799c2d4a13fa198785eb41f6db252369f8259f61642d4391d94578bc90425a597e8695951cb6c8cfb4d48bec9d94d4dc47c5d7e08f0703eab6cf177d8a508fa6c5ca694d91cde1e29aa3136a724a52df71b0fe2bf8227f520faa356c5e861e4a1ab46393a2dd4f3f2865f6aeac917a2c8e3af5)
(k 0x4e4978a77a93912f7dc74ea4fd22446175920e4bcb3cb44187d56c75f65e48bce5eb4d4c48691718659e4a26ea3a6c1dd6287692cb4d2ca596263143ed362f392b32d10a4beb31d7d8c355d1f0bf7f8a33e826d969b174b4b6c94429831d7ac8c5c491da4fb9286a54a959887acbd4527f2d28731ac9792f2fb1f6196f52f3652483edb55b252860fb337dc34a3c7451cc69b1b))
(k 0x2ec9192f14a4be52a314d4db0e56eb23e28c94c7e36dd)))))),
(b 146
(b 116
(b 172
(b 167
(k 0x43c8784cd14a9ab7768b15a585329f33f2f0c3b1a8a4e456d14ba08b5ce84bb4c8a32d74568a24ac89d68bf4928dfd3ad6978564db694fb048d96b282689be962b57e2b4fd1a231eb25ae369d4facc5d8bb25ec32ae6630e4a49c55c14a9b0d8f1f)
(k 0x18ac342485ab684d64608bb568c5287699288d9e8df143597ec14b09192d79113b61232c5ac8993462cedf1330d5b4123244d5a13e61d647e8e2585323160a699989d18a4f5134513a52d5ab318a2255b1f13a15abb3ba9444b064a29455a744bb1438bf54228c26a345d10f5195605d3ec50de52cfe3153e3163ead1162cc4bc7d8647d561d489d648b4fa758e13a231725958a52c426b745568c55fa2451a946188f62bf40fe815688d4f91307dcbbf546c16fce49994534b1f92844a8423672c17e8a515ac7077439bc47e1647d1eab0ee1de3ec35d88f08f5db1c8591b4facc285a2be961a0ad44e5fa46c63a7d662b32526b1b8fb0d3b49))
(b 157
(k 0x1472831b2d62fc1fe3a9fa384e9a65e5aca1d1d05283138d85b44d7b25f5b0ad89afd873310da3c1c89935619395f89d22244ea6ad628bf266a320a9f60b7c9c933287358d8b4b064a3642d4ba1131156983390c34ed1e3b0f)
(k 0x30c59ccca1b642ee2e1b341a5b14a396b28f2528b358b8bf20a9f15b13e16d676b3f947a5a7458ed6bb99c74a189f9a87f0df4b089c5a7c59afe67131571b3439a8adc348ea8e2fd875713f431663e84fa75876b99bf427e6a829430c34ed2489c45fb1f24a4d6723d65e24b65267354349c9254ce8e514d0c466b41629254348cce452c7e264e4a1913c4943b491399c6c2ee664cf131f7e8a58c5a9ce454c88ab6734106f9c83b9bb629455d9fb39c48f528a2ed3a6fa0dac5adea2065f7d14bb58a1182fd5344ed06725064a97d1c5c8a33a913226c707755ad4c34e8c718f4b44d8a28499ad24fcdf3923ef523f135dcd63b0f)))
(b 120
(b 160
(k 0x4d4ad222c70c3b38cfa18c34ec4c26ac1619796387d5fc244d53a285d23131d23a6f09fa987f4ba87355c88ecd4975fbf450888a1c4389b92cf6a14593720425e6e8b4f88b05e91cfe2149bcd5069d22e9f13e1756a97619395ac44d0e45d3e1ac8bd2d2f3563b14408a2ab44e8fd509dec621ca0ab6863162ebb)
(k 0x11712528717a0b14b4bf45f86fe1e0e2ccbb8bc74204a2cd62e50c92ba50d09ad162e406a612753a1d058a4ec40cac5e8bd4f98653d2647c2ed9ec319eb333d0cdf899412ae8f9491262463f634b8bf17f3b6f8689f45dba449b144fae687357e860cd49294d9ac5c5062e566a72b8ec6c7389b4392e26ac3272b3a992546c5e97992a4c499213bd4c1032b61a1c958b3908a3b0cb1a4e4a979d88f1fa3050e27d2ec513e13f3b037a244ac33b892b050e24d2ead1ce15b354f83f9bd862826d183250de2833b3b9414bc6c5a8c348c9d26b3a18b523a5a849acd3a2234356b0c86893d052649586e728e86a564dcb5c9e3a92a7e0e4944eaf4a183153741909378e8c31876f4de4aad08b9d842c85265eafdbf09))
(b 124
(b 107
(k 0x5ae469f2268d85d87827d5b3991a2c9c89f18339919399dc141391b4f85b12f3321e2665f919fe7246c8ec8c27e4639c833f88ec8d1f4724652c925a4b643c17cb3233fce5164749ccbc99c6c52caccde3a65427da4ae95daccce73234ee0a26b0110b0910a1fd83230b226b1db5863928c1a1c3e26ab25e4f860aac9b9c89b07f608fd3993949c8e0a2469f246938983063b4b23a4e5022f48e9ec89a055a4dc92c4d570f12589c6c10a2155a899b8852728123a5a672ab11db4a7d832345afc7e89199cc91133d88f44a2c8c840c7447a15fa236813d87d2725f63a5d449fd5617443d567b2721ed56fd4e91d04ec761f372a619d7e4795323a5d05fa9c8cfe890ce43d1645c2f9842ea24ff11568bd12f84ceca29235cc3d2ec3)
(k 0x2fc5c945639331b444d157e23cb911ec715545afd832327246d86112c35690f63939146c9186e90a1a3d3261ae461aa615a994bb1e469d0bf80a762964a31d3a2fc618ab638c35c850ce4a4a957e8920a5667231c639fc9f03ea2f16bf49b06461873726e50e725063a8987c4c5290f6084f957a5cd4379672866b0f11d608bdb390550c8d8e2849a89cc754252c3c3f91d978286ab579ac6c24c9caacfa6891d1d57a4e47aa3d4a2b3051473950c8d7efd0de414c3186bd11221e431168f5188ec153ec163892c344b97a126a3649111f583391924753960c148d88f9b87f283532424751f454488f24ca19fd824e49ca4e22c356925192d11392424d1167db4882840c8cb0a4cfb69519134fb0426d863aaf49c921224b39fe6e4868a30c498b5cce3b3988ab57f09))
(k 0x26ac5126305fa9792b84accb5939b1911999120df1d2672b7e84aec6772c7335d93510e2eed619d0333628b50b568925828c39cc245a88f5694a2945aa4d661dcb350aec6191b272bd59cfa282bd4783faf5661a33541542fd16630d457e8bd1832f8e8bd09161ace7215ab3a0b164628450cd42cd6b411a32311b28b358e923a0b162ebf12b599237e8b38485dccc4fc5d0910e84852a3c89a85fa2944fa85770f28a286722ce822cc3463a898489ca946189f147133aaf4689134fa85fa1a21b5429f5dc8d7ecf))))
(b 141
(b 116
(b 154
(k 0x13526b1f24f192b21bf1926735a48a326aa115a37d8628d764cd669d2664d64ac59cc8ca190f929699a92b25e10f33132bb8f8a3146a165cd69228e0b1316e0bb799c9499a949688a326a8508fa7672c76284924f0521f154d542fd)
(b 163
(k 0x1b448d7e3f51228cab146bf0fa133898eacd9628a7523b0f2fc3aa8d76a12822843e8a350c7596b52b65da9632c92c3c99c7e260a35bccc2674dbc933a4c9c42cd5fa2dc43946bb0a4a8d12c32ce4616a4d03761de431d56998ea745055151891a8d2e1f44497485a291713e2dd3b332844ea15fa4cc8bc9448b1c36a849d6591d4e63ec5)
(k 0x16924a49c68945145a3b2ef3254ed048f89716ecb232c5a08c70c52e8b738a74c4a85fb390da2b48fad74599862de45dab6725ac33e2e5458f334befa31c4ede450a648fab66a2d49292f190c750a66831d0be3322feb28ca845d89165c960a24a35a08bf10f1f24a2ac27576df14341898df8bcd45d92765c6505a488793551aec7eafc3890b5d84d61892c2d669d1bead20a5164a41666c59c8bb142990be1776b8b95d82957343b9a4df45696f2b72f2f827cdaa182919166ad92d64a48894cd063b23)))
(b 124
(k 0x28b3517afd2aa4d6ae32e4b1d2c259c44d149acdc9ac7e3a176a1659fe4748e8b750cd5fb0f27223f358988fcd5fb0311e4764217522225922048ea74bcbf57a4744163aab2ecbd50c542866e4dcaac7ca520a294a4b262a4563a898991d7f91d22a890f6c91124e68a24e3ead07d8aa95764d438c54828938a9b4554db1d4e4d122a48e72a523e8d917918a3136205465911b2c9f4a13faf5fa0ba27e2aa3136d12de0bf678988b0718ab248a9f546a10a38aa9596bf)
(b 120
(k 0x2ec48c8c2f5fa65cd43e8cf509234d53a3fc9abf57a7924646c8b8a9c5e3650646a16584f619232b3195ec74a0a5454e3a07eaf5862f5268f126ff2825066a24c56af63ab39189512b4112a4ae0a5064a26b438bc7636504a0b0c8b88bd2cf33506b48c9c59891a8a0b1d21e2a30d2145c2f672b3819170f63713e7f39c4bb0e1ec513e2a6b38f8bb9d8c51ac952832726a61907a0915a9c763649c55d4cc3818a10913fd3a40d42bd26ead87b1c43ca091d87bf48ea4c878febb5091506d48a4c61a6c414da4291b4aadc3d8a09b526a1628b31564f5422aca13fbf45992350a4c9e879498b74b91950b157a0b348b148ec3d5abf)
(k 0x8bb148e941a7923958568795e9234eace2eb716a898b323b350b3a8c558a15c3f66ed10ad122fd23a8962b0c628c55e9a18ed06464745691d50aec8a9173d9174cc3faf66ec51693e923286835ebf61ebf))))
(b 131
(k 0x1392164f57f131362ceb76397f1f18681c5c97a1a8291350c4e91faab1e6b1b18a23c62b1e6a2ac47b0c55b1e1e4a88b11752c4c49c14c35fc8c9a85eafe425663e23f358194114190afc9523e47c8fa5677b192b5b8c76f89d17f5b52687358d8cf1659ca7a79282afa54598a16f986a0afc9593717fd36288f13ac72fc61acece23cbf282b3a18c6d5c5e91b694e6429ecd64625c9cadc2857abf216ab08ba5d8ac309f6289d88b1e1ed924619e9f1fd7e4356e28c8691b1b48d76524a4c4c38ce4b32564acc245adc4490d4e4e2bb5291b1473511a7d1564d6135911a9ec3428cfa5c61e91ce58a14b0d1354fc8ca188fce66b030ea55e1a085d94faa39cc3d824acbcc6c5e4baa892ba0c249e91f1471b10663c4eb254713351659098d8f859d0e4631444d46c387ce53ad3)
(b 104
(k 0x284439f50f2ce50e7e4fca187d50b7e93131bec31138693f2f60d6444db49a1a6f1330d056f84f9020fa735287f5bd25ff2f1be9c8b3b7e66286c1286d99a98d105a5b7e5e4fc50e7f1326ad926ec387c745268637c5bbfe3a2933b56c8e9496f8bb1674b1371324db3439a91d13edf99c6d2727e286ce37d3f147673e84391d141368ee8634616a114221686ab2822f5a2b36c94117b7f27a346cf0b172ac9679cd0ca1852d06cf5b34637f1646cbdb7e86634a0cf452b454349898a111b8e8ab62b7c9bb460a172134febd0fa17b3751b1587231a24d6822b31d13f1b7f8a5142176a53bd8ca08bb9a8bb0fe83b5ccc9a9358e8bd9cd0e1e26b0d23abd2725357a4e61b0f14a343350ff1d50b4446d46c314986d06472b)
(k 0x27c26a8326b4195a16d917a4be3aff1230fe30e1f0b5593e09f5ecac95a6db250c8f25e255b32b5b91d364a892b8eaddfec525625ec54f91522b5107d99aaa95c75fe2542ee6b2b17a4a83e85f3cb466b230d1a182dcdcc391c75b2b3)))))⟩,
⟨(b 166
(b 144
(b 110
(k 0x5523b3509354b6447642cd26b1317a4d51a474919538ea4c9a88d5eacdb211a9d669352631d89927313351d45e9af410770ee4d4e6b37b8b34fc753291146234a35a93589b4ca089faf89ec8e0252541938d7262bd5f8991024c46989f59955335d29a40865262714ca44b3d263a56c2c757adc766ac3)
(b 98
(k 0x30c324e37d1ae05b66a7ca4b0ce29d24a1869d38a241b69244daf411a63fc76324b1cd64a266a0d446ccf4a0cd62e122c5505ae5f466c9c44b24e28d23a3cef2504b1cd6ca12692475ae30e2e32432662636929d203411225171b1d38af45e89b31a918e8871e7354046997f58d731d92f38c769228323297272d2a0cd4b7861dae6653e6b1d8b94131a2a6ba31b5d48c75ae99)
(k 0x4dc4c5a8b592a4ca3132c913a489173053648586cd1929089b12228d36ff2a2f3ad93d28ca8b0e2ec50d616a9125ea37f8b57983ea2e42314a0c853648586d70f628cfa1ec6ba4c49946a55a9332a2812a235cea9125ea56683fa6cb39dcb7052d5e4a55ca4999a0d6e5ef3091a0c8e265056725c35ece514a89c63b332ae14938d9452cf6cf230c52f2718ea431761afc4c97f8984d19b2126a15d2f6492f8ec4d365048e89a51d1226a8d5a91311354e4c2fd22a4dfe828b29656ec652cbf9759a26a4d14b25297495acbd464d438838a953a136922941c54a4d6bd04304f6545024cc7586d3)))
(b 140
(b 111
(k 0x284399ba234469f567472b227e924ce5e48c59f5f339e8596c6a514a2fce35b9883b9a8b32ca7d27a1d69abf2d73592c4c3e969227a30bb89e351b05)
(b 91
(k 0xa4acca30dd7e93240d1613efd1174159d1c9389f13e935f8abd24a489b7d1669d51b34224929f6ae5046ba1ea2774525ef7d1af41938ff13e52567415fad455da6504a087dbdc945995babcc5332924c4add27132f5f8448b3a0d2499b5dc25aca0ccca4c966b13)
(k 0x2a482d744586755897ad5467d19b3511382845c4d762d5ba1165d55854d246096a37d3a7d51a04a48a3a88a9939c22c7139aa343e8a118f498e9139aa641b29f5087d23b35548fd22c9ab648e9499994998a6b132be515338ec15025c451d24898fd2931360cd51a2ec6f9fc8b19f979315f892dae6b135e897a4ca3aa454c9ca092f8ed245e8a912616d535d153498e9543f64e176715263a7d17a1e58e2831d8bcd5329b16a3353a2aca0ad5ae8695d654a3d363a2a48eb14cd9a8cd29b5135a506caa6c9ce1152628b4d459b354694919a9d1058eaa45f90554b14a88d75f9798ead5022631d2acb70fa2759ab32d53209eb32a68b2ca31ebe1c63a1f66b13050cd5264d4a9c7566d90939396559ad48e9410e31d5991d6ba657a91)))
(k 0x12ec32673b29eb3246506b648c68459adccd86bf1519293b5fbfc6693156c4c52256e6ac78f89719b5b1872124228c3bc859a56e262cc3bb34b1c4d2228c5ccaeab2e69761b1e6640459a445b91d48b644c56ecd0998ea83637f8475673314b352661ddae55c15333449ddc22f58a28c3bcd58e1fd66c311d99859d8e4e1bb8d9aad4a58b3a4a4a2931d2a34d998629253eda43cd2456d331d29a47692e19ab362ef7)))
(b 116
(b 144
(k 0x49c318a559ccc54885ccc4e49b2f518a0a6566ff1462ccfa4e54a156415668d64a84618c351b7c988c3998758e859c164ec7192304fa2caa314ec9489391f55220b1d50925296485d644e44518c7a5b14a68c13e90564da57d27b41468c723aa12a451b05023fc26df438a249cd054a2dc35d663f156505667723a64a84a0846aa4aac74cd7492933a9986274a1979be35c6b9c6825a499a8c5187759a4a97bac998a19794792b245492fa5c9d1a37c8fcc42fdba08b5351ccc50c9c16aff51cbd0228c51acca996b99927a09dc64897acdd6a128249ebea9b1d3349113468b3272dd29341494ee5044946a752ca8116644d828d0be1678b8b94e99508a56f8a10c12ec749d1828110f16a6459826d8c26d25d658e8289a358f35)
(b 132
(b 110
(k 0x44c3aa848ead497898a24ab7127a58c4ca3e664164e1365e27662911524cc48a360a08d48aa58635c46955335d18644e829291330e66116b3938ab297279784cc5a8d16391d04c333e52e4f2f4cd24508c5146a94591d0ea8d5a86f2a76389826aa4135528d0ca2fa05862744ed2416c753335)
(k 0x61a4451cd451eca2cb8da48cd186c19aa349a860cd51a40c81a6c89aacb38ab3d8714151ab30be56d7f1324758305ae844a3692c399939139adcd42f8b524699bf95b89d26827716a2aeb611bad5ae0a2043e9212ca7dad890a2e2f3914acd14628cea28c4eacd2146c14648ab166a33ea66ba4bc908ab979349090b5196b59c5c8e8c146c966a1669f1132f1674126624e3381935519765589a9fc3e94b829ec828faa320a3e9c5668d166226ca28ea64765e00b35a0a6692a11355194226ae1548b6849928c3adcd42a48bb0dc349468b30895fa8c2262ec3528b345c1fb5d330d))
(k 0x12f1ae5964a7d1124852f0ae979bc486ca7d3a8912468b12fad9f5033912f9196d2686fafce21d64acd24649e3a37c6eccc51d3f273ac1459923b29274f91da08c797a642d94229482add3635c5a93482a84938a7dfe665b37d4633499d6c31b5c99c1556415661336d2664121c8995d97c745994b97c9d8f530afe2d4644e4a152a317622566c99986fa8e5e52c66c364e37d2511a51d3e81913a0ccc598ff518a36fc8c2d8b53bc9c518a37fcbd4a2ec89d046e8b55188b5fbfc51855b357e47582df026c155228d6ac74091d1670d0b399941939dca5849e5e658eb1d33490df899320a399ce4818ab9797eb628f3305597e667714152b7e921f43a88d5094f60c4c5a4bacd9292f06e46c4c8ea658f35)))
(b 111
(b 181
(k 0x9d11e7d21a3ab145e85d3e8bf5387d5990d1d67562a44538bd2c8f70f786a358ac11133a92645c759d61a3cd7ae124a3cd1653a721d64d3e861293912923057d309f44594ec5468c114f7d52a845e8bd1175e9f5ba434eb186f77087d14e6111779c754299)
(b 196
(k 0x1dc28c9b5e89b136bd7fb8429d225f51ac518a16c51c5d7a7f8abce4aba9e66dd14272c26529695eacc559662ac3ab15be29c5391ac5326b72cdfe2ac596722673d3ab141f97d52ace1a0c2b314e2ce0a14f6562a35422ac98bfc185570d14e22c3ea8d82a14c88b09a28dc28f11e46516a10e21c4fa5a5329b0714eacc4587d13e8b6e88d10ea108b1c9f54627566a75ebcc1fe715e9ae2ac4c982dd508a322e2860a8d628ff0e2a12942771abd59be489a424851e1aeab85921116bd798a109d9995d4985f86a340e2c39baf566eb)
(k 0x1372664ddfef31fef92269f1663fc89acdf2225e72f13adf0e1538715997d50bdc24c91c94e2c31ba146a11ba93126ff598b313359a84bebfdee304a583b1f54249a1ab3758b337c59bfc7fc945999130c35e68d1e630c3cdd7651d6e10e629de626f65599653cc5f666f7708e6d24cc79cbcc10a11f5eee18e8a12323744da9c598591cb0f1a144618d672714eaf44757a45dd61feb76b844b043fe2e30e66f76e8bb0fa5b266771ef0d0a78eaf5e699)))
(b 181
(k 0x37c3a9858585b275ba2f5673318e4e42dc945998b0d0779b9661e53ec78b91709fb188d53d6e3e2ce770ef5b0b62a4a4a64b3ce4eedd0dd9cc84cd985a08752f2154bf8d1524089d4ce14abe6eb62a4c6b3481ce5bac799bdc8e8a570a4225c0927554c5d8a2f4928a32f58a70cdc1d4fa2f58b174d85ecdd3312259c4dcea7b26ee1b58bd0bd2ea8d3b5b1be315ce0ee753d87770c5d7e11aa91529d17f6faf400d525eb845195d5e95b8e8811169b152654ec843280caa4ea1e51a1248b17d02c50f24f5221950331638c713b63d9c5e9899dcdc6393e5283c9dd3228faf5ec5d66eb262474fa4c54e6682c85d1aaf57e0ca1d17e9d05d2c6bdb48bc9344c9953a2663b2105913a655ecc58e4cc4eb1c638c72a7174caf566f9)
(k 0xb309f6e967331ba4758e17ab321aacb1c19e063852edd9988eaf41de3499c362ef717e2fea36385eb745eafcfa2f448e4ec717906b655eafe6229485a4c54b1c4e9235f9238e9410fa1e4cf1d4caf566f921a1f5c23862e434bd1520fa99116715ecdd661f444a8ce10934e9c45f4f2274be8734592f7c8e4e2bd5f8599e4b28829d14538a44be8bd2a5c22749da4c10aa5668d11d0be9359a658eeb))))),
⟨(b 181
(b 163
(b 126
(k 0x2342cd3eb90a7afb0c4f921658c955873a7d667714353853b0d4f59a14538992633b13ef7132e7242ab0f622c4b9ec9f6e87b9089f73b2d724cc4fbdc29d3ee714eab59bfca1a420f6cb242ab5c890a9d86df21213eb93a91709f32909a49753a2ad2a1e4419492c8f29d13e29e429568891276d12929f428650bf6d0629509584d24485ef1729d32af)
(b 106
(k 0x972128d0baa92129112e29de65356685146544b5d6c6a55d172ae8329da23cc8ba7ca493353d5d0a22eb33cc6662ecb2ea849993376933598dda19e65ae2e2154e48abc5c8b313333b2c3cbccba29c4ea2e26d4ecb0f20ca79c6bcce21ce97146f342af4898be17e8a424abd0d0b4b8c913a53da4b6c4de60d44853a28d7a14f57469c49098d8e97596df)
(k 0x1675316ebb2a23dd66dd1365b98d039e34e2f355b7c4ec59b9d3e1ec59b9c3ea421ad66cb3b8e728a9d897738b37bb74bc92f3589d4a9692d37904fa2c6b513cb2dfe2cc2eb9c9fb74b28794f8ed87b2d7a2444b969659c44697a26d97651465589b65d45beb913e20d6e25c45de74743c9989f2f95359bddba1ba9724237612f36f9170b93dbfc8b83a9edfe2448ba54435113a3ce921e6b35c98116f8d4a9658b974998909ccf62cc8bd3d3e2cc29d66ff2035b97a1e991fe1f54645c97a9d66d165abc4cd7228c85146f31431f132b35b851addbe57c3ceb647d724bd66ff06a56cbaa105f7fabcc68c9128711a8f32e9a2df558bb25eb31724bd6651bfc4c8b32ea845184e994ba484ae2647f9947597a1eaf37c458a1468bb4c88d5490f0faa34eb4596d3)))
(b 195
(k 0x7fb2c133a6b2d5e2cc78b2c65a95a7092123dcad8dda48add56f3095782b6c364c266610b096f8f71be31e53698d3458af76cbc34e5eb3172dd7fc7c2bcafa9dc6166e3808df0bcb2d37010a3af9be2e480abd96ff97c84267678f927988bb1a6af37caba9eb630c96b7e1637e6e15ecba7c3c60da642d9630c5290aaf2e22be9ae37b8e32033353c65bfdcf17)
(b 179
(k 0xd32a638dce8989f87a175d2f232cc0d4e3a14f2f87abc6190b50d1f1cf571ce978c987d743265f4fc686e63e48ebb0fb28b71e6c30badd0b92eb2c8eb9ef2bd22615ef7718b96e9091815ca12ab6996524f0913234cda5e53a0e2b9c0cbd964bc8ec8c60d6f1373bfc64969146ff8985ccbcabd14eb89fa9cde3a60e1e858c30dfab54c2f6b997bfe3edf)
(k 0x42ca7c5c6192f1874352c9b92359d5c37dba56d871fda97d28637e5ee328634e5b1fbcc74718cb23eaf15ee32e851051a4ae4e30cb28b8d9cabd322bd0a1fe1ff2f6fae55a5ac91b7c47d7250c5cbfd3238d5b391be15edd8f8af65857e35c71db8a547f8b915e954c9175655a2e6f226453d73c115e43f6a37c71c6a545791f6fab457e3f79b89171ef4f24e8fd6c739332b24e2570938de72248c5ae471345c37e5e44e4625f798fa2f812128bdc692a517a2f49ca7cea48c2457a712662e6f255c64bfce27527349b29130c9898e78bed4a18dd78861c7eb6152b30ea46922c307561af76b1d42d842ce5e234ad718a70a7aea8586132cb1522cd32553821f4991ee641edc685579332948bb8c3c88d13aa12128599b0cdf1a648e128babe92d1))))
(b 176
(k 0x1664cd462cc59c7c59bb56e5fdc7531924ce3ac3099b8d66e723250e26226297538eaddda474425928e898b2482c770ed511d50d748ca3b4f11d5995147556ff698c3156a6a021571dbcabc55632546625345660aab8eb54475674f718a32a62cd4e5bc75cf2f1278ca3a4041922bf074f53c64538852a6afa6c748ec5dc6f71aa518d5a19194748ebfdda28c59c75cf23)
(b 126
(b 160
(k 0x232a52b428dba6a8a36fae4508ed376664ce2e27f39233316fb0c4c8c34bdda4bc8ecfc5732da64fc96a63530994fd0c529434c8854fccdba23b5d136df147339b89bdae2eaf)
(b 157
(k 0x76cbc55b1430d1e2cc6fb0e92c91fe2ad8a4c4b69731676da4ccd465b459d2455c7ca7cbc618956fcc5931515e4e67e57c9f8c364d4c6fd266613999d4c9fb7e6e14959d3c59cdca7bb65f1d)
(b 163
(k 0xa6b7c909431572114d7b8aba9c75fe32c4ad351f27f1d6fce4598cb2da2ad724fd4edf90cec7f8b3146ab156df30e8627c23d56d51212cb3f55b7d920d3795f44ad363b311662169f1925463aa76a8ab1934b0389d54f1d6f8ab2a6cb3dd5f2f13e2e556535865444b8dd4f890d4556b915627c31bdc90aaea2af4a8df157831569f0fa54d2213f3f5c859dfc41557afae8cb15f83a4d4430c9f5cd7ca695112339b38810b3a2a66ba2862ad3bb49eeaf2ce936d5197d071bed4cbed24a88a9d45564bd9629dce39c53b0cbeae6bf5d8e8133516e88559a7c5193b53b0caf87718390e3c4ca56ba29cb2bfe7e37ceda4aad9333)
(k 0xdf23eff1fe53d496f864d36a71915e4e68f1729e26f535788fabdbf1d12a8084c71337196770c96fbcc5c89b55b4c57acc5e55e5542aef2c90a7bca8dbe13e4c54ec96adc6324dc98c2e426b4768ab698e759d4c68d74a1864aaea6a4858ebe60666a1f76bb5914e34c9bd4c4fd0d5e32c3baccd30d232edea76a8a3046d31a232ca240a9dbf712922154e32e9e2aca9b2d5e1a7490c93894657d0aa76f885085738c9a8d7442d26677d10a37ca1dc459d4ef22bc4face9e54459b4429d6685aed363b2f))))
(b 116
(b 160
(k 0x47c99d149799993a3f3922a19783998cb97c74be95165cb45290b22a4dcbd973129e32e723565a3566223b6d99d4c8a89b2d699b0d2e55d4b3f)
(b 157
(k 0x4bc56ea29f94fa4a622b7511673f09fd16a34999c5459a622bf539793189855ce44bd57498fb249c91597915151adadb2f306326db33a992f263452ce7f1d1fe52d6e5b4b6adc1ce5e4c5664bcb38e845abd46cb30ea727)
(b 163
(k 0x144979d44bd46f30eb1f10ab313328ad59795f0f656d578f822b25e6355672fae859a8b2f9f92f24e56cf75d2bc8989d59b5456c85db6a29c8c998bfc599837f95bafccea6ab1279f859999a6c7455c9eba0eb1d176ab9991d6ab0c998a30ab51ccc1c5572f4b8aecbc4c4a4ccd56a37994d113aeaae3edf099aea622b7212cf491bb5f16669cbb53998b32bb492da5b6a65b6925d978c1a845c8655989d3b89118749508195667b579749795f4beba6b93897a444892f4cd74508619ed3b49809270a12fcbcb6ccc48dc44ceda7d28e42c4cdb666196721c6622035b1336d97d7457e4e2be5e25eaf99d2546cb)
(k 0x65cc41cdff1f25b211be292dfafa865847fcc593131fe37c4daaea65c4a9aae3e10b4d30c68aad665f5611333114ec524e29dfed115ba88ade65a282d4c68d25971d09951913558a3658cba7865c755e17459b25ab19))))
(b 111
(b 124
(k 0x9bc8c97cc443d3621f519bc74a692fa8c543fe3e4dcabc1497c7e624e44bd44c692f7bcc63214c4fb74998ff9189b97a5c1ed3e53633378e8c3055a55fe27dba9725e3766612b8598bce2b531579192312f858c36ed4c4d905918dd25f438ad852e42c578a161b763e4c4ab931899a38fc243e97b246af2c2c3a1851af6ce27663157988cc8d4b49)
(k 0x1192625263323149828858987d8fc24989239987d0f28525eaf2462cd4f33a4c54978bb11e4bd334bc545b62a2f52f23619492932f2da215e62768559c556e20e1eed157538f123f471332c349798599f6771510a0c8af52885b0899acc3a8a584932af1665acf6bda991d17b619fc8d3e2f480ccca6885578ae8fd424c43dc7ca4acd7b1511f998bd11e26d3f33a991d9fc25862945e8a122a85598a117ab353852c64a305f3ea655f4913323a858fd4dee2949ba3c4fabc52cfe1edd))
(k 0x25429c51a7e2a1672f12a49d67155bb9c28d7a1ce9722a48cd2ff0a343cf6bd4f90f57b744e6464c61e29a958e8a8bfca8d162adf12e2cc8ea5eba4748eaf28f29c8e95d73a5d7a43c8ed748a8bd8ea14ed579231661054ee76a93109f73c546e897a2884b75662bcabb9daf1d99923798dd20224757a1a169721ea53cdbe37d531bb1f22ad72324ec4bd7e2af31156582dddab3115338ed91b2cbb2720a2e3435350a39dee20bb126751142d128a4cc9197566858a8df2731f1bb33848cb1965d97c745092f4d919287092472f2869996d97c55e614399c55da4ce16a323a464998855e9a45764e2f4f799d94468554e8970e799acd0b7d8ac0692c3)))))),
(b 69
(b 183
(k 0x5348895d2478d12275b8891a6cc4999894c89113699c6899b69799a8d7a6c54bc85d0a2add6a6ac5)
(b 193
(k 0x7d1d43e8af71b442e95d688bcae60a576622644cc550515ed1d89542e4ba57532122b71beb9829b46b8d89d43a9aa62ef3c15c8f723f79356e227f2f23e31dae2bdc6f7aed4435d86574a112961ab5c61f5aa85)
(k 0x17105d5e4aa716eb3109931662132d115a57533312af24a4894d2c0eb71c6d76620db7b62e044b6e25c6926044ddf371ae9719aa14ba9025c8d710b71123294c8c7256f9256629a44cda3490511fcbcb8cab7111a3e463b8ceab9bed448293598899206d1206c513571a0655d89291325d653312e305369492fb5d0da576224ce53310b7368c356b17025d4bed64b8cb482905acae35d05157cd50a30c9792fbeb8c17c5cb8efb29a8d0c68b8a214c0d75325548cd44d895d42873ad1818185b42a04a890a99b88828b8d750a57c63b2c42dc6a32fbe8d11b45260b81149bed44bea1652344578af68ec43a98dae98b811f2859ac7cbc8b6cd49ad271a2f2754c4989350e2635ee99322d11eec4bc93f4c8992f663811d97c91127ee33aa16ba5745267e3f89f718ae9a4b97cdf6a315)))
(b 55
(b 75
(k 0x96c0c96e54515e3090f1a892db8ca468cd4ae90982935c08baca6a252448ef75d1ab2d12959cd6e343149a8869acca49445752299b884891168dc66b2f2da0c79fcd7324a6a22646a8b371e644cc46ba223a16442bcf634d2359db468d768b151aa1dd5218f2314241522d35987f0c36ba44f927ee3578f95144a6f616d3dc568a915b95d15d28dc57b4d)
(b 183
(k 0x424578aea2c599b5324455a3122f6126d17b4d489112ba992e42e4da2f612913acc4bc8af4c845a657a2dd1a514888944c859b2c34adc4a8d31a6368a75488b9196b328a7554c5456a6e2059e23d52c5)
(k 0xa6a2c2bb439a95da6cc44c8d1091c6e443ade6bb1515d488a2a346a574ae87f2442aad828b326aad18653566a129a2855aaf0b30287c9c6ba46cd2a9688831f2a96288d1f2a902b88d65be55250cd3489331515a488df4cc14a2b14ab9929a50975948ab1561bf714ce34aa2e448a64ae97275e48cf6289114d81d744a68b99829b4bf8afbc945918259491933c3aabe862644c8ad3aa2c288c73aabe5e40ca4ca44ceba156931f2e32f828569fc598ad9b95d82abc47aa58a4c434ef335054944eb5d17a13ecf4c8ae9d553458ae048485c9d6522e27551c3ac263e31429e9bba8af4098d4cdc65e13746e64698917ca676d2da3a22671a59ccd146b933de943167d119599b5d235d8a8991527d0af3aae463855cc8af152676ba469b51)))
(b 48
(b 183
(k 0x10914d7baf448ab4a691184888c24848c7bc9c448f2a246e2485c99aa66c23dea2750e21c427c92b91a67f91163a64ea2443e4aa995e9792135109a9946c54419792488313784a4448cd55ac5)
(b 163
(k 0x624a6e3431cea488d1625335d2e217a99a689932ea9a4875246ba18ef71a54cb44a4c168a0eb4d0993ed24ad899b691bd695b8888da4d14469031428d4c9898285526a8d11a48d32dee25a35d1eec4a695da2899939459b8d12a6999a8a9152550bb4c845489f4228554c81de8b3568a3468b147b9913211eb918e99172415421a532253a8c7152711f231cea992a8990e228ba14c894fb811f24d6525349ad2c7cc9cb8afa31e9b3fcc8c52b67d4d4d0877a1d2421a9b91111ec911ade044cc9bdaf5a9a8dacd69b6117a4d70234ed648e5246d3348d676da2869aa48fa42b727eaf27ec729a26666242d391aceba850c7489212874d4fe524846bd0c948c365b4e4e54c234639d573c12e631ec256f2a5df1a3aeedb6d24be8813ba706fa8d0284bb4c9fb1cea2642ccbbdaec39548d766656c99cfc6fd366f51)
(b 193
(k 0x810fb511be6d2a23dc63d7532550f7a298d9485ca64da4a426ef74c89194ec6621be37e52b91ee94a46a27515e05548ec55a24463cfd513a8a10f75337cdb051026c4fa28a554c8555487550b440b6c22dc579355b9876b26b290c341bdc5e8f64caccee2bb6119eb391854b5427d7a5b18f3f3dc5eacee22dc7b26e2cd8e9f18ef70a1958d5909a61156663b0d2285)
(k 0x14549ca2cac54e567bd1ca2905999492ef45959599bc242169227c99d4f26524bec24a4cb4d0d15e209163a16322e3ad2a6b998ca47c8990d376a16c264d8a5fc78c85a24dcaed7c726bb5398cd467947525866987693359b0e6f230ada166a30e520e224da2ad8d393aa459a146fabc909294d81fe66c32156647c18bb16628b05bba34355a753166f7094aee624ce0a2e3093dc30c8d0ac30c31a6b354b4656244a78cf2fec38f8bb354a8a449fa16525f15e2be52e311a2f4fe415221372da450ab34f86fd46322ecaf842d260a2cc8de95a22bcadc458b4515ee3186216e24dd8a5d4d6d1490d760a913560743))))
(b 75
(k 0x14337c49840e8697b8d4ec50df4597ac70da4b8a2d3454cd482355198892b3e4d2b726e2dcdf3d92e34449cbc68d0dc6af2367392313273a347bbb87729cb77b873ccd3f1c7431534d688d329b5117b5d0a7488ff69dec8dbe453b8ca88d3948ff73cce5eb3)
(b 115
(k 0x31c598df56a2c40863d3542af14334aa48d8b328435e86ad4583eab55e2346991b7c9a553990e229b453a8b31064cd8ebb18e48d66af4c897177b1468af1a6f9177331661d55ee3549543f857dee5e16cfa133156fb2f536ba2ccaf93394cbc2ed1a4cd5315a4857b7c3ed0c56d36e351)
(b 107
(k 0x36a9c2a4d23e93713e4948d44547324dcdb2907d7691e37cbe1fc5515e7d2450637c9153ab454ae2456ba5448ad148fd752305)
(b 155
(k 0x690aa5098954ae227cbb126a913e8b5c94d25f51489d4998554f91f6f9590ab511534997ab44263e2bb15a285dd0d2d36b491778ad14aa1772eeb399c542e6fa18eb3b8cbea28d12648caed0d1a2e5be534a6ae65e6d)
(k 0x284bd12e2ed427d1426d0f61b52237c6f96c2d92f639b447c88a471a57666143c0e368abd4c85e9f46f89cc471247eaa9956954888da242df48cbccd63e4a42ba992a86d94ec69a26f5d0dbc997848dc4bcd367225eb925e9101a42463cd6722a484a471a710924cc97e344a68454ccc5789f4bd8e919c8bb2e4da9926637cda50f0329b081cefb2f15b7113e5d88d94397b8d1632c53b8d52b918e31dee2ba9997a46a2750f93a8b99c8154eb5d123390fa1d52266463ce51b8d3885b18f451226868a2a46b390f73a91109abd31a8d9c8943fd7232d5e29d8e27d7a554c8750ea251721f44b81948b318e550bb10d2420dc412855d0ae55d0e29116e1a88d2ab5c2085b5c859a65527d2da4993fe086fbe6e24bc60ec3331969115ee3ae9d6a315))))))))⟩⟩⟩,
⟨⟨(b 175
(b 107
(b 161
(k 0x4aca5dfcb8880b54bfb49cea713e4cc9ad5dce5bc87d66162ae91091cc9579cc2c5f8da8a68769b8cdc958ef2870fbf94f6466e1b38750d4e24449ed3398bbdc4587561a2ef30adb889b129999c9194b50a2670b2b49aa441750a9fb486926a9130e122ca852666466e27e9769778b4a7cab93928769d08a1e1ee213e69b0cb4998a3b8cddcefb)
(b 181
(b 207
(k 0x146eb28650ca1dc5f71715359c1c78c6c27dd64960e46ccd9179d99645d3eeb61c0c5c67e61925839072166d2027b7d91779b7c92971a1a0e2a72b50e16207212871b1534b8df96835a1c2d5e42e4eef)
(b 75
(k 0x9fe44a314377dec84925ac9ad59495db72252c48cdc77bc6e3570da1f6df10b3fbbc5f616e73c6ae3c4773b507998af206c30697db9d4781146656663ec76b236d2877121f61ab8c31ce414087dd5cf23b443ec229ee357286a334cb49197128c041be6b23e406168377887afc77b9de345)
(k 0x244495238d23e24eef8590ba290b9694580e4477d84759950e7a1917b689192dc4c488fd9eb2b6e45619187dc3c53e1f91a590b969250b22b522a295fbce4561849271021cd1a36875212b748bbc77a2ee778ce4645de6469624ba1848811649ba4446878c3d5a39d4a37c85bbd1b48e44db992fe3bea63c53650c3dc2dce3839920239de37915f7d0af2c957a2db46a1397db9c7396442e6e3bd0fc68299ca8a910eb3be16f1c89091cef11472db0a74618c3849950fa275865926e0626c919643cab5be1b467c8c87a4654e17c308fa915aaf77851bec9bcac95ccc51847778a36189d52c3c529397dc5c43e8692c1dcf81)))
(b 91
(k 0x8128a176ca5f9657d945809d4084b8ef6ca594ba3acbaa8cba9fc78abcd21cc61a5c56abd02251e26b467bbd073ecea66496c2c410d53a8e2974d284d1443dce39df633291779458dd97224fc77849209d6c243c53b9c87c1c8b9e71b1236785fa0d22ef12e7787f73beee26d1d64046590fa1b9c8bbae5633c57c2c3fb9cb899141a45de2dc77c2442c860e63248b7cc69195196148b9df7390ce3ecf639ccc8291cf99a2bc4a246d610724d205229d)
(b 81
(k 0x46440f0492d645fa13452e61c94384925ac91ba2e6473881ca999348c384884e6441ac878a068a852ea4ad863c5de213797dce478a3622e45e876d11722f43d6f14d24948deb50245f2b691ee4048089d1df3922f69b6eb47248c42d145b67246ed3ad1df993492b24655dcefb27e0e6025155985bbca5969d6c6eca6b485e64c49997dce613911f65971a1def19cad277c9fa148490f1cf0736e3487ce48bda75b6117e3dc42bac45deeaf9585fd0c49c941b687173cc42bc6361b4a190b6110331b2575da60e202b32ca6d2da126173708512a721e6d221603251029c89742bc5df71)
(k 0x391f65125a55ed23be8a0af788d44a39c779ccda810da594927920e42c96c1c762bc96943b29d70b28b07539078b92327e85bbc4db9df612e4055eef78a144d86b468ef102499c8813693f27eaf1e31b28b072da2fd3e5b54eef4290b21e2155f2b12310a9b7bc6c45d2575c1c3cd0a48c4685fa8d0ab30b75388dadd466d73beee26908101bd1b4851428a30496589ca055f2b0eb8590b80bbc6f84977bed07c090f16965851b2f022b256702f716976c0d5f2b232848c0c2c51c5dcefb21e43da1788c0ab61673ad2ef3323c6d31bd68acbdc8c8f187a7ec308babdef1b0b5b9dd62064b0712785836a044b9e5014196921639169b2944b4a064a2bc4b89b808948578bbc3f8a35f87f4f82bcaf432d25950a977786d1e69f0a2976fbeee27d)))))
(b 111
(b 99
(k 0x2fa29ed227daaf321e13eb383a7ea4bac858b39192d5f885a9dd642c1c72275087a3cb223ce32d5d85386d47aedaaef18e222c70b3913a8af1115fb1c2858eef3ae5a3ac3387d57b74bf6abdcc0bb23bc3edde35c888fbbe9309)
(b 91
(k 0x2fb092caf125aa68c3858ed071618d5e37929a4d61213e853c42b491ee28c1242ef242efa3acdd3dc42a0248bbde211edf293796adc455e224b61e3cc61c961226edf2120c377a76ce8f12296a12b3284ed918759d46e9d6df1d63b5aaefa68eb17eef8585c606f30776187759bbc5bbb5e39120e123230ed919d7221d4518f73acfc3ad3519968a711979b7c2be32f708ca3d86ef6a8dd26aeb23ef70b776a3e06b658cbbde361)
(k 0x24b6910f9fad2286df0a710bdcda22ea1bdd472d13e5e4a228c5fa6c9f1a919232df3be92d519e5b90f232f326aeb818cf07d4f94959f74b28a7202b310e3c80abddef11ee28e4637c88bded28c8fb4fc28e9a9f0a734c8ce28a3a6c665a27c29d3e9fbac22253632a379b7c5b9114fbdc8c9194fbbdaa45c8bc0cca91f81bbc478ef76c3de22dcdd08cc45ba27daa78bcc5358643e7e30c8ba7c96c3e6aeb2225f5f63ee464fc48ed2fb6e9072a62be0f695f5d641cf36ab7c8f89f4fc4ec8e0e5346394dc6bc4a1cb61e084d511e65687c50da6ad3632ef29e3562e43e86909571bed588bdceb61)))
(b 99
(k 0x32c590e246d228f2cb110a57b8eb7d1f61eee2818391d75377832d231b445ef6907d20ea5739497b9212921f526bf77a22d510b779023bcfa6547b9f69254c40bbcf752971888bf7acb4658cba490b2925d52a2309)
(k 0x1090d577a448c8ef9cae443deef5246349096b4fa3c477b55225f4839ded529b2d5c8c77a8dd0efb4bac56bdc42dde1f5d61325d7bcb44897243e06187237b8bf2b439a22a777b542fdee2fdf64bcfb25aeb1370f77bc6e28514643dde838e77d86b0d547901459a44592b479d428af1478b377a4511c88811d67529247f1a2068af1102207132db88abbdd7d10f77887dd5d6d50b2d157ef108235475e544c976e32d0efa2ac309429092324b4969c1789f53242450ddef1349091cc3bca2af1f6973a8947bafa1065a2163de56eb0faef6a812bbde2684879d4f184a1702534879ac1ac44d88cbabcb485965918a39fc2672a5))))
(k 0x4641a7222078178a543aa94c8878e052a5ad341c9232325abbde3650fa4fcfb14977e052a07db28d2ef5a981146858f3b2924ee9c13e8494aa647c8b53a9c4ad52a2309)),
⟨(b 110
(b 120
(k 0x12515b1927247d1b1398fc0ebe95246848439e72b13f23898c1246fd16715b553589750d26362544a9134e913c5848c0eab4912212aad8192b89ce63e46e1b3517647c4e66b2b4392526b2b47d2e43495ce6470f2365566a2e4ada08cb86c04a28b0d164a3cca68a1a9c7e7240cacc7e6e25c90d8c5370a242adac974b58ac9defe273a3a9c0e5612e9b2570f2b71f0c55c8ad50d4c2852adf13223699aa8ad508ad62bce6a40c2baac40d0f7f0ad4992155dac4b887678a149957570c3a28caa466b1f2fe11e6d2467e086a167a7e471d)
(b 140
(k 0x2b72327f192ceb7c5c598adb3c7c8e88eacc2e9399ae7cc6464559671d3c8b323b2f8f9691671d169598fd1bd59c74c7b50b3267418ed7467c7cdf2b2024048fcd52b0a0c6e6b55a49497e87f96c9a93559d8c115420daa15989f05d3fd6c99d055b558e96902ccd55b5523aa11425be3ab39ca645a51a4d456d9c1bead9ad549aace924d44f65f892f232c49dae6adfa095912b5f13e48e96c90f245f1215b4b6f8b38fcd67255c54e5e7f142264a0955999e566cb1269a89fdadbe9f26a58e9ada88112b351373f2b2ce3142cece959ac7e3b13)
(b 124
(k 0xa12ae4fb0460877818f9243338fab48e82cc6c8ec7ece475fe23f1d9084a9518d91f8ba0248e334926a47d3311f50c8d760fea15583fc7d5b1daa8c9242ab12a27ece90b044b899c0c6a47512ad9ca643b89312b354f9353e4b5ccc5193f2304ecd6924d67254e3b1fb393b3e6e621c9c8a19a9355dc7cb3a7e2e2a67723b1f90c4c8e8a34e890a74c91431d55848667031038b8aacd63f491218fc755a40ca0c757af5)
(k 0x48c59d8c48e3b2b11f99bd48c93312359d063a464506471db19411321bcce40c7656133a093397c75ea9721e4e62e30e3e4e5371179ab0448e271f4f8b8c951f22e9924b2b3d41be2e4961f394bbe4818879aa2627c818799ab15864ac62dcc4c89ab14ba2850237d4c4a9556883ba7481a244ba058a1bd4333559350874cb443686f8ea848bab20ba67133179aa069d5989ad2486c74809354c9ea45e269d2562386f0f29919e661b52ea15d881a1c4ca6c409179aa7c44aac99913ab9354f89797a8d82cb))))
(b 98
(b 132
(k 0x11710e21c9f3b17a22c5ec0cfa5aa3c1dd23143a3919ac8e4fa9f09f8988f1194796b3f9f49089f8ead454ed7134987f23a5fe127d0ff135eb04868872f939293134fb2445838c76862b62e48d1924e4364b434843b90d2f4ff179d923127a389791d0ca18a09c6462b66b174fb0c45e8e324a4c0e661931722f4116b253b8a5868992326862f471e6234e223533030faa550b2c1a44baf63a2862e234e90ab264ee399a91d494a12321c63a3262ebd3a64622f39117a39a465c94629fa12ec18eaf489ba4ba13c38b2d4b2b)
(k 0x14110f25113998ab28299959dc95af49592b3fa84378b510f47237432aa1f68e46d6ad14b92305d4bd549191b4fbd4a08fe1a26f4b9234fcad9eff1a21925053a6f0bab50ce4aca3933a494792bcd17378fdfe49464c5c849397e94d22f6b267598ea1a5d0e22d50e504952b3253fcacc86662571d2273312b1b08facc95e65f49cd448dd046890da391bbe8b5a0c762e6f23a192326b33999c0cd247c81c5c5291ba0c0486b244ce36ac84494138a7427a64de81c744848ec96661744eb4427a662f353b8818a5c4ce4929419c86f86c9c438aacae6646de6133418bcd422e7b6889b31287a38a9bfca392b4abccaaccc9991b3f8a3dfd7717378873131781c7542cb))
(b 140
(k 0xd66f226475130fa52cdf3956b048d932314a9c667227c3f97cbd13ec92848eae42f94f4fb1626ab141389422aca49f44d85d55c7447caac6e6a22735a08939c8df21c6fa7ca0a4e3aad6084b2368b2369328224c41a463a24c43a0d4217572ab5e8932360bb3f26e938ea269b62b64959378e8959aca35a91d095a563a54c45cd6268daac999578da8d8acb2261140713a9fe3a7d0ab2a6938eb657a2a67f5a4b791425c93a4e3ad90dec9569351fb1f28224e93134644b8931428f153479f68e157370aba194343c8c54d1f356c88fa4e260fabd177929ff4d2ef411433595c7572cf)
(b 101
(k 0x12b182e713245e2644d8adf246206bd17a8395923908c17f87fa1c2e94786b1536d91434b85ec742e90d12ebd919433bcdd1e23686d0d3626c3c9de4239df21f44f89721a7d13ec53bc5c3666e182a998b1d1130da1a6c8190d26b2b3bc85d6c307d47897050d4e3a1bf3514254e87239ba3db24752b23adf08f91b65fecf)
(k 0x12108fa0c5c11f1751b7c449214191313e18335a1c5c37c8536c31fecf11e17d362b44d67228d3e7d8b8c1958eb7393514351c5c95a0ca1a5627a6c44a7c75be58626b212728b44c44cee405febb6f8b51d6256469f08ec958640c4bb0c7e9414ba7d072b0be40d0623a9d61c8460bfc8f8a17e8fd0871be935dd6cbe3fc24ea625ed72111d4b9fb2b4185d4a8a1a5ca1c7e4a2329f1427707b5aa5c8eb7e6e9b6c9171feb530c8f87b4d8970cf2147aac5089f9990d12f2b4d8a10fa9b40c5fe4b358ba8d96c5))))),
(b 110
(b 112
(k 0x2362766f4917226f6b47e922c447e3ac32bb2f918a30a7bf8d13cb0c618a12b2b14598d0e3394e98d5acbe6267050cceb624d6a0d9a088b49d6d1a28c50ad5ee25423ec703588bcce4759e4a08a39cdcd5d4644cc8cb18339ccc65e5cc9dbcc50ccc2fd1e535432361a44b988d0d1b9d7d2629d465cca09678ec8d86f925e01438c4672126ed26224e922d27335267114384be733b3b4e61526b2827106ba588b28a5522bb)
(b 140
(k 0x27d312622665e187318fa66f72f24de9a24f5b4dc50cbd3e4bca6e8497ce4a798c749b9399993197bfc5aace5c5fe14ed913b3998c8c6c850b653e126d948b14768491da2a5426910e53d3e916c96abb)
(k 0x384b1a9c3166e4de3ad9176ed14d4796791b945ce7e59e6252c93d363aa48a7142e510f6ce3ca58bb72c9e9e4ccd3a2c9fdac9ccbc4fd6e4e447a0c9cb3d3e5265fbb17e4bdd62d49fb956e464bb53dfc768b76289f47939989de6e2473d292a6c74a698591cdc9b92372937769dc5d93a5898a285ca4c498d3d4f7f8f9b447887b188b6f893d3cb1cdc999bf5b4f93316ef716aff314475a24fa9e6250410da31d23ef77c94b14f932965396925f5b7292f9cb7c5098513e8f72ccd77113765ad1e396e63b8d9142e5a68f72da0e35bbc94d4ab944e50f1d0eec54895b1b4b727edf09b8d5cb331da9b897e4eb6a74f96716f378c8c50d40a14f91dca21ddb3323e5cc99d6dcadf2dc4d845b646d116433488f64a9d7703)))
(b 104
(k 0x139292539491bea723d0ced1da24c7e58c99bb4e61dad5538db11ecf9ccdc679da1daff2475b36cd1a28751ce39c97a4ec64cd86d1133618ff4cb3cdb9ba5c6784eb3dfe264b1b45ee26f1d538c31a2a7628432b21c43c8a73890efa5c453bb4a331286f96ac44a08ff6493104d4ebfc9cbdd9e33ce162a946d8df458f75bd06272df518d1498df10627d4ed1618f74cc7bcbc0fd86b69679ccdc9b957283431332f9cc8d9ef31da55c45dfd461229967899bfc37853d5caf41345ce4c47983a9c438a55162c53339171708c9518ce64df258dcea70e649ad44595b488b995799bfc4bd05ce505f2ed979631db3b292758f30ef678eccc9897fb3c8c919314ec9cc8e82466d64c4e72ff2399cdd86cb)
(b 134
(b 112
(k 0x30c716833116256c98a4ebe506062544a9574d8953bd05ce11f491dd873329272949263538e8bfcc6832718650433b0e624cc99a55764cc94a3499d0499b0dcf372ce5fe66b99319bc7c6294126a712c6357325a93da099cbca466225c4b86b5ba544bae4d1ab64cd6e56ec69b0a57f8ffd195bb988b111a0efec6a7739332ca52666955d9492f3412a654ca7a4c75f32f)
(k 0x8e98d9bcfcbb1ca1344ba844ba54db0ea4be3ae15d93339586c92b2819430e6a75288f0ee0cee19ba94348a521a9d8647cad95e47ccc3150e47d2b4323e255928889523ee152a9d76d5133479491334a9334bd7dca14a50c6abb1cf792633da08a9bcd2f107338e96f2ae54d4a0b141d34bb798a188ccc4b8b92556e4c5e72f7f8bb8f899244e727cbb262092bb12ee7b28b14ca5458ae45db166ecf2a65768229b270936acc498b9c5b8a7a199b27d4179aee6e3cc29f775314f432c6614c29b686a9cdc27d4e5d8b11275398c7e3ad9))
(b 140
(k 0x7d2e29c9a2c917648c26cbcd125ec553b7cb18a74d8b525e8c8c991a9d462644be32a72d5265db2c5092923a464de4cae672cf1761d5921d49ba3d9632c0952e48f2283083c683ae3597375091913b23246cb5c93b15798c8cc3cdd4e34465ae431b2367cdd8ac3127818cb13e9323a1a66ebb47833126615713abdcb48693a9278e949a0aed061271d12650c46aee6e4d24e0d59e1f526952a61343ae4498a6f1d505ee075a1da436c757683508792465364e9b9d45591961ac491b2d7213ebb176630f7ada3e27e6e22e46833264763e1553e935384b93747c8c5394391898cdd3e93246c312627d2a539359baed8ad9)
(k 0x3245db548fb6433a922956a689272be5123a30dab0314f6c9690a3316ac4430e625c69235592a553d0c68a72738a534464a3c635aaa7618bb1331d899b188b9ca3c18723338b1b55cea76594325ceb48c418bb8189f49a9db33727268911176a76a941396a765bfca18a191d9bb3d1e26dc210adf09767996ff1b65a448c8d9f37728988a591b3c21662296869b618ad8c3a9a7cc6cc46dc8db236427dbe13f716c904c28d11035db669e54dfe2ee6e7d1be43db22a53e3546a8eae13457634494d3df3111864a49cb85bea532d4ec5024d4ad561899196c324648f521aa19d96c3b1862b3ca0b2e728f9b88509f4d9a9287717388561b5453d0620dee2343ca7ca7c3dced90ce73b2d4e354479192d2999cb3c979394c92f53b2dfeb9)))))⟩⟩,
⟨(b 187
(b 141
(k 0x4dca78cb7fc9cb28cf339532b1962bf278d8ff1aec504bb65fe2dd8f791695b943a6cf61f250b21b478df5422cc87d85721734528a7b2fa29dfe6797d485b2d71f2b30ff6b92b2ae55f4affbe849acc1ab5e8a99d08d92c231c9cd14ba97102256c72eb2c48acef214e5f56b4ba1e514b5b5dfec72fa4dcf62baa74ba8ad926e144aeaa4ba23c4792b3bb1c9b2baac957bea9d02cb70c748e8c7878a716a4dd274ed46ff658cb1977b6c9bf19)
(b 131
(k 0x33c519baf9232ff18edf28e246c70fec39c852a6c47b1c9d8a7495f249656b3898a727289b1c242b33fb0e32eb26230cb714a50d826ba9dba22725246ac93149bac989319189749a9c4c532b76392b1439cadd9f0f)
(k 0x42a9cd731ca29278696124757233458e8b790a26d91ba26f0f7589190f4bb1c91b75b24744bb1c4bc85f244c4d8cb638c7598a7226b3a1bac8c9236eb642cefe50e26f9166294fe2cd967cc5e92c31ae44d6e35dce40479a659e475136391d1e713227216c8c1346d718e2d6c74b92359bac57646f9033c289ba38c7408e2a06b2cb15d6bc846b9f25f5d620475d65971316630a1764e2cdd62a5c36b659f317196102cb3b9062051e5654ea1c3d8630cbcc9c3e5aee1494a197575c4c6b8d765c3ca994965a1f0152cac489014d8a559852b2dce2bb1d0b380b2c658d75b82d498c79c4d7488b7add7233c2ce02cb52d8d32166f91364ad66cb0b963bce2635c5bb1c3b88759859a9522cb5a92b18a26757ac8b352b2d86484a1b746584d6e871639ae911436e8dd286f391ae5b31b)))
(b 199
(b 141
(k 0x644658ff918c718ad73f6570f13987c944e96155e731916e35cb76793327e47d6f2f1fe5867e24481a28811c2f99bc3d8e51ca38cf6bcac7f93f53c8cae95a14f0f70cddb2494638ff11ec7c6974a38a79b957137332aea797b843fe8f19659bf1d)
(k 0x1310facf1436e937758474eec7227216c8306471d7c925263190e119657502c59cc3c53a665164a1a54d0a24ce8e4969a5d2d681c28816b456d35222cc38b8459ab48f97dd68cb408d71aee1a6ea435e9b75aec76564c44ad0a4ac95bae8e31add18eeb18ed991c7692c30b38e8cb738a29231d3e8b31661c59629b1cf389827e3add24a2474d8eb1db21664fb1c1de424cdba2629b0974d9758e2671d59b2c3b8ad1527763b65871b2363233d3a91921a48e32f1a4850c4c2ce27911e2646a7612327d9c91b18e1c516618290cb799c54e9d0a76390f1431965bc6624dcc152487d4c65879b749bb2cfa37c7f94fa9b2d4f471964cd6647d8f131d6182dd7c93765b0c5994d538c7918a75bcae3ac916114f1f16e14edd18ac7918c795ce423c4bb1df25ec38b754f258793121ef924a13ab363bac63b7e26e9))
(b 193
(b 167
(k 0x25cd7256cb19e2658e2659631c3bb5db29118e2ddb23e4558ab29c0ca5c37d3361918ffa39431aeff12f215bb667e2428f2cc53b9c9086b8cd6e29e83a3b6411f6b6c86b0f147a656ecf05e4ba51b5b1e56b927e23c47b5c24e92b37c890a3c9bb841dd2eb912623e46c723edd6c8b912b63b84fd10a2e47cc8e56b37589b22e8f2cc6ba8b1b08b95a048b89b95d1d96c31ba3cd9652479accab98ba4b2c7237495bcc4cb1c61acc798c34ca9e464fc53b1d0f166eb4988b10aa72656ec9)
(k 0x2d31323e50c93c6ed2095e32514223c93bfc4cacd6e47c6ccdd262850226ea11d6b391c647a979248e92e8c918ef52263246ba91862cf434919e4852e5990f8fba4324ba265d232ca99138fb25c3914e8c7242c31d635dd2385ea2cc5bde4a38f391b859317153919239f8b795c3ed20a3b2e4f1778ce4618f38991f172c310fa9afac918ee924e31c65e3d23c88b3166c71b2b9bec6d3a48c65b0c5b96550b25e3310da3cc63b2e3635ca1c6cea142c9292c378c34a19434c522166cb3ad8628c6bc3c50daf257a8b70cf5b8c798c3dd2fd))
(k 0x13f0b96cc6ca3895ade364ac97c4cb49a1938a51e2b780c6e4a46d2310234b9950e845ad84e9095a9596325e628e46f18cd24b3859b0e924ee7e0ebbccbe568f92725eeb0f1abb2632584a1aa6e9266bca873f4ae1e1b3532de5aa26959b38f0f3b18e195945226c98f8ff37cd9a1df4a28ffa1c8e373125e26448bc59230c7a8e975a8c50923cf99f7889dabb26322cc61cac4ac3db15d6e91e6256b313ef3166cb4e8f978b262650c53cdc183693f5ba63c7cc8c7eadd8ee918edc8c71bb37b4b2453a8648dfe63bd47493716ed7b4811d869762cae1f3918e3f5b250d8613ef3292cb27a75648d928731526370d)))),
⟨(b 124
(b 107
(k 0x11f1fa30e4a14ec38bbac8b888c5d4e5a556fb192618ab798ab14e2ae1e31e262ae1afd7487b2765394389bf5410ba156ad07d55b042f397dc8c568eb438ebaf9970314e31e2623e02ec189ce41376b8bc3592f71ee55c4fc4df644c61bee82748fb2b34f09f7dd6c89cbcadc7c6cc9428eab7d8fb4dd0dfb1b)
(k 0x2dc8d89e90b1355976c71b21a6f55db2c5d8f3659231760fe857e996d36198d21a9caa212d544b9974110a194ba9d2ae4f62653853b4d1161a72fd63aa43c942244a4964a4a8495638ab1e6bb698a11429d74b2448d863dd5630d9686aa229c538a94ed250acd0fd9196e1b2f7206e934d1111b2366b7d848c6eaa10f1b5088fc4da688bf58e2ec88bac2ac7dd9e4629da6888d315b43bee36fd61875c8cf766ab4918c9798d90fd8da1c0c2957bb243295ac36387d14281a72eb14230bdd9a27c459fc268a3639f2cb0a365aeda6c1))
(b 142
(b 112
(k 0x22d46c52d64f6a2c708b6296a66acc5d8d95b9133658a0a35bd459a44c9594979cbca4c951f60a6c3154631c4792551b1459891272a3628c754de4922cc51aa48b8bcb1d179cb34999174ce7249451d45fac52e90d21a22f0d3cb167a1a451b1d1b22e45c8bc6e92cd161a0aa5c2484869f48f0ca45d1ec760b0c9b94e43e3e3854f898b38d8cd166e10e199ce62ef50b3798b73b8b3146491178191745b054245c8ba84708a159c6e92374b322e9e91760b161ac9)
(k 0x44c4b94e44dd633455692c979b1c5244fa6de6d921e315ba19b49143608956eb643763e2cd1f48b1e361a48788f9a56ac7748e926f0d14e668a8ce4c24aca7166cdc792ac764adca491f8b843b144fa3ca7878c17c91f11e25c43ace2e26eb3236c5292dd8fadc4f860a3e3e2a37d63c3cd0566f96394d26c9dc844d937538a09dd8e970c595a063161afd1365ad8ec10cd9593b9089dcde1a2147ca1c4ecee2eb37589b2424d15a5f0a2833c41525fa0b84236c55b8b760b741c30f958c18d863918dd2075b8fb1db2c3))
(b 112
(k 0x12155464e1d251ea34dd65a8b31e6a33ad4208c9995d93790f5e0a4a314771e293494c7bcb1a5d296286aa7a95575d44699251e86992f4dcccb4c95e65552124b1778b04ad8b38b917a7969928951c25b2a448b3426c9a5a64ac1798508a1bcaa222e47d42b370ccdea47c8f91f50d9491a3621e4ac178d2445e223156628da630dc224448924e12be44e6651d2270b1488849c4536135a6c17984926624de46191769b05e23149cde4e17ad047a89cc958a3d542285c24e4dd20eeb6098efd24634ed230c928a38bb4c13a8b69b1dd67a89591b7cc44c518e8707775b0c4e9398b85924a9d2f3177585a975e2d305d69bd68237449dd7d91e3970c363a7450b65fa0c38bde61b0f)
(k 0x15afd03cc7dea878fd13f232830f76adca08876e949246dd22f1318b417a8bfd34a69498fba4cfb1c569498fc95fa4aca4c7e364e5791fa4912b8db05e2d303cc6cfe169569e58a1415bb148dab5ead907787862d04e9b88ed16987d6c5264b170fd87e0d0e4e490ba525a6841a7c9292576c3d56484fd151908778bba4909698bccc2ce0e19b219cc9676eb)))),
(b 112
(k 0xb7182ab15615d2f5ba6cc327285a8cbf9599193516b33187252ce295253ed64519267a9258993d82844c8d86c98a845d9e824cc4dbfca3d0424d6a899871b04fd9d461f58723a49091dc61923848c387c943892f84a469310f5187d4da8672bf1131432f5b850cbd7e2645b93489c9484c15562c3092726911a5fe7252c7d09a9d8aa841f62adf0fa5fc92d049ad25164944d6ab4997c6d464245a9a421f7f4e8c555b7c9a9132267d8a85fd3aa3a4c6d86d326a2fe2a1564cd834146851b0489c8c4c93510555c554222aa3609b69243c8d146116a3918b787b167248c3ca1e242891c5138a8718488b91b0c9092321ed3898352222ea2586455ea34d32ab27243dea4d459e2b0f89add3ac7)
(b 107
(k 0x192c726e30c9bb7eb24bdce4dd691696fd664725246446a2e92c21751250e5624c6389356c464e37c2dd92c78fa5e31c47d8e2ac4bb1cbb6b1a64ddbf47222b78789baac28eca559094fb1c415f645c61c3d8e972266fc7e473916584851d146d069945569d26e425024e526ad448b745c31e1f2315a24aada2c6c4de4b094b880c6e2256420440e2612ad60d044d8835588f6f891a8c9cc9d8e44c4ed6539a28b9187b51749ccf55104287d51ccda632451c8d8f534b885127b4d453d26741133a8ce6224e4a890f9e9139cb1e3e494518fb593258315)
(k 0x1b2b917a406b2a49179c8c38a87122a998fb1c7d8895c860c8ca4ba445642b96f9ce48c91a4c4962a48e8248d26e75f94916e6d22a526469314114259e3f3991864b7e2a8913aa0c458e47c4e5721f57e1f5831523e0e98fcd6362e45ca9443c7e2a9d69c4c919131239cb0dbe30488b0db21f44de82ad12e4dd26bd0fa07b9b91244527415687716a27d4a939cb9d7e20b5523e2f4fe2566b4ea5c4e91f2a65956a248a86ba0b045e8cbc7d5a4ad3a2be9d5ba8217ac38ac458e244978a39cab451b04a08b75a892b0d1b5694a7f1568d94146d25619394956e4e423f359caac8fadd8e9d69c245b91524b1b16e9b0ad9292fa491124b13182b58ab9d7e274c1292b7292bf699232029192b84d0489c558eff)))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : (((ClosedState 279 (0x6000120a000000000000000000000000000000, 0x4000000000000000000000000000080002cca180400000000000000000000000000000) ∧
ClosedState 279 (0x60010200480000000000000000000000000000, 0x40000000000000000000000000000000028cb100100000100000000000000000000000)) ∧
(ClosedState 279 (0x60000280020000000000000000000000000000, 0x4000000000000000000000000000000007ddb108400000000000000000000000000000) ∧
(ClosedState 279 (0x60100280020000000000000000000000000000, 0x4000000000000000000000000000000007cdb108408000000000000000000000000000) ∧
ClosedState 279 (0x60000208000000080000000000000000000000, 0x40000000000000000000000000000820028ca182480080000000000000000000000000)))) ∧
((ClosedState 279 (0x800000060000200020080000000000000000000000000, 0x400000000000000000000000000008800a8ca188480000000000000000000000000000) ∧
(ClosedState 279 (0x80060000218000000000000000000000000000000, 0x40000000000000000000000000000020028ca582490000000000000000000000000000) ∧
ClosedState 279 (0x10060010280020000000000000000000000000000, 0x40000000000000000000000000000002068cb108408000000800000000000000000000))) ∧
(ClosedState 279 (0x8006000120a000000000000000000000000000000, 0x4000000000000000000000000000000002cca180400000000000000000000000000000) ∧
(ClosedState 279 (0x400061000280020000000000000000000000000000, 0x40000000000000000000000000000000068db108400000000000000000000000000000) ∧
ClosedState 279 (0x8060000200020080000000000000000000000000, 0x400000000000000000000000000008000a8ca188480000000000000000000000000000))))) :=
⟨⟨⟨(b 160
(b 116
(k 0x40c88a4ab518a2255a4d5094eb0c496c2232c509ab5bc8bcbb45ab1451ae4b592b3ba5ebb1724196138b0d3a44c92b0c528a5dc99c51d2c45c55dfcf645e673556d044d65613b3361bf4958b91729d13abb222b50a5c29de665ac28e465c6075d09d618b4c0c46b04ef35928ad112a31062255ac32225be0645d4ab513e4bc81e6c3ee1546c17484d0f6ad13ab912e106813130351ad497a0609412d74b4cd68a4ac97cd43dcfd6a16546bb50ce4ca89aa0c5454632d326999837ae42ead481ab4519692db064a18aa315b8193f37aec51ae5424adff1d1865057228c27d72c312362a5ea62ec28d56b915628d72c37e89128596161a08a37eae54b0d)
(k 0xa32dc294eebb0ab60b648689f1358ea22778bb0c5196a2ad3f9c8e7196a315a6c9355d8b5ccd6e839584fb644fad4508d94fb9c9ea8c5693e27c64ab4a0a8ceec38b91d2d73f28f2f39dfe36491923183355dce616c511e4e56e11f0b55842b1427d5a28cb918a50622ad3bc5d86e929e1d5822e55640c928bd13d9ac3499d042589f4192f2f9ee6e20c95cbd2e49606c513a1ed5a4ab249588fa08c58eb056e282c10bea115a435122dd2e2ad8281b14b95d8a317a2756e5050a9723a8940c5e941a889d1132513b332f672282b72de8986ae44de6a09f5bba67230426c46828e8b786ab586ed))
(b 154
(b 112
(k 0x1373923a4be9e12a9d21345525350d31199844d94b29869d13a365864151ab5929590d3651325253a45dfa8d11d2ccbd42b31561a6661674741d3592b1490911348c523a59692b50e29d928a329abb59448d462ff395da34165472f50b4cdf)
(b 120
(k 0x11ee90eda9af422d7a24e42b72469b85fe8a739081cefe778baecb28911ec92a35d24841ec3dd4e6ee916f25609070f77724a8d2921ec4eae63b535eacc568ad13b569de424e492cec9d8772335348dd2153459fd7b3745d66c317248ed6177394d445e6b2117659c9dd2a78ab1722d55649d67651564252e0fe4f2455a5bd594eb0e4ad3)
(b 184
(k 0x12f18af32869b2922667d9c93382889d244daa73911b053f91126ee90febd4958a126b717a999699293d92b32421dc6f469210d29b0beb3b2a5ebb10a2b72a28c56b1442ae642494628c51dc5c9c8e9378e927c85364e51110982c8c51c6455d37257692313ae913b330ad84c9490a0a1de6e2d30512e9d9293c979699189b213699289b8b9fd66c3)
(k 0x2b45e8ed49b04c69472a739249538287d62aac9287d9b9052462e63a4764b4359899c14a3c95da15b2320ab38bb0c9187b10e7d0f705599392233320a5c6872561b4c458b76f882b15764cc9196592d5c5d87737957436993318abd495663a43d89b46a4c92b14348ed49b246488b62af48e846b064631462a364aab0c5a187b8baec91892ad5562d492b05364cc929dd76d3b5a3c136c5137435d95716a518e95d95c3b8b546aac3b8bbb59ed5369862c8c929358b9259ba6c426464264aed0ee22ead4d946df0ee4e65e7687b4d9331472f13c28e467761b4cff5b11e4e42fe4c316cb4322d2f5b9430df60c5c47bb5215d93316ec513309b46b0526485d222ec55ea3d674b))))
(b 157
(b 116
(k 0x5d24abb28e1c46ac320a4151a5053a1ed111dc3494765c96721f4a8975058ead491838ce61aa524a1365e1dd3e4450d49586ad0c39993f918cb24b233b9fec1)
(b 104
(k 0x82a442c9124aafab323b1120a4bc8292f3e8ef3320a1f54697b7c2e8b34a85d3ec96722547389fa39ec4ce72df4be3a0ed9ca5682c125e4cd269a899d55351be4941f646df9ce2d823822d1dc89b7c3fd3e2b2896fc74a8ba44a8b723a933892b2432f4895b23a909ed0341a292f2f33915fa1ad62bf9997d0622ad1864450525f4156947494c4989aa92fa8989a2ccc568ada8d063a47460869a287d126ad88ccc6087db0c9672b525e13f27574779c92b12b7ece61a24ead2c30da0a948e8c37e86901aacef3611864ae72fd7d8fb247612564868230e3b4512f9cbf4e22ce4abd)
(k 0x11e475be4edb2c10b20927d609352434188b0c5689f1419da6db24744be3a955b89b12ed95e85ea7c5e87192cec86caca2882a4d824be22ad61bb41f45a4ac869dc27c919fdf64ef16485436ca4d5a5049294138a4d3a474771265adb4388a09c53b2516a494d2952664ae4b056596d2ca2b6df2528e2a6adacc741f6665964b3912349a3a5964b0564844b0cb4a349dd842e925919dc9392799b2248d2a1f5fa2d499c8e0a27d4f13f338e8648b54ad94dfc164a646829311a24b478ebfd8216f1d1864ad6e1fca1a7e477f24230c1c5832b9c8a3b044fb0c95cbe3a36682fb1868e8ad071b2ce44edb341b78713bac1b0c957ab311e495661f456e429d0e2bd17a4eacca185466a615992b88ab586e9)))
(b 172
(b 187
(b 167
(k 0x166cb12ba117a17b81e48bf2f52e2ac5fa8c5aa4de62bb0d13e245867717ea1122931862dce29caf566ad16b9f93f808bf14dbda8e9228a9718623db2b35ec64598b3bf849ab449a54a3ad6922fc69a6490ad4ed9997ac1)
(k 0x2e4a1bec2ced22ceaf491f63ede66868b2503cea462b2eca54c5fbcc69a955a54c126bf26dd4bd60ce4ac8b35e8d3156f314a2fdf6b356c04809432262cdb24d587995e961a482868aad113cdb0673172d62f6c24f46196159af45eab4acb064b0727e54d459c8612aba5127012c3592cea9ce6ea31422d7f1317e6947959b646287117efb2c27959b0cd491312ce57a32db12c236459b0ece51e8609f5fcddda2feab7b1665ede650ea713a4c64a497a5945fbb542295a659438a8438a94995996126671464b28c330a1452986995c8852f7196295312630c76df69230e2eb31b24bd7e39c62add6661cdd5b0d))
(b 167
(b 199
(k 0x4349fccc4cd7434d464156618ab70c9868ed9997ab32bd4c9b9670b96721943a98a2eb45ed4ca3bf95d2d7339f89924a54e67053b5f69f0b35f95d45856c345faf65634c65acd3263460af45fccddb2f1823042caf5663257e46428e1b056289f126574ee8920a30b86b356b0c61845bed8a4dca3937a2ab46cb057edf)
(k 0x2f4cf89dae8b35cb0c5cb7c618f3978a1a9897e345565e6ff44ba186b3d08912b66d1b2f30c348acd7aad1722e61a685426fa643a8759983ab0e4a2fc5fe85be1f57ac11f662cba1c44f8b3a995d979053a84fd17436b5095d1261fd67530a35f90505ba159a7c16699b5856a7c65a64ee166fb49b0c50cbe6655c7ed7456d261a264aa95b61bec2e8755095a60afdbe51430d66b91e627c4fb0d4552566711be22d3e6065e61ab51913e56b057b7d20a3a8b308a2fdf69f575424bc54cbab918609f2dacc8aad869053439b4bc448b356b0e4a0add0afdbe30c6c8c359c64798c359ab57b4d))
(b 159
(k 0xb724228c92a25dac30a34f8bd618892862dddb2f17228c4f9392eab512c39b859edf7d5285cd952f172c37eafc5192f50b2c5592f25eab0fd51a7d7214acb5d84d2921752e7eae586d30716495356871049d268ead22e32471a4a96fa6e4326fa5c464db44ad937da984cee65e32438a96cb490c382830d5b372e3052a749dc8b9186adb4d342b586326cb254487114a525736519699415fab310a4dd6526ead21459c66b2574e71c1bad4c18d82d4cf3659c8fd1c54bed47e8496592559d94a989159ab66ac5)
(b 183
(k 0x744598bfc3af459ccc59ba43053e2fda634c998c174a25863042f56b2b1252d80baaed69f32b3b13e61afd66fb1f6495e6524b3c95665a6874719624cbf9679eace665e8bf74a949f8cbb3877908ad294a4b05f6df25e30492cad664bda60aeab6c9331f693266691ce555272f5f8b32caa117e5956733143256584cdf6ab1ce17f1e2ace622460a4c56a2df6bf6fc2c52e661d499a37225546a234c31f6df19353449fa2e45c99228da459d549b88d508976fb14fdb28c312a8d2a62cb69928a9aadbec518a2ec3493ebf3ea84a99534b8bf798509376fb1512185c12d29560ab6b30514228c5de6ab34f8891fae90c5b8af5865c4b8a8dbf171be29461ba4dcaf4fe594bd182e91e72515560b7e264ac95a742cea6c55568b19)
(k 0x1372b70121627430edead5990b28b1360c94b28bf182df2d2665962244ada5e765899458b8b31668d28a3b6672f12b59d4cdf2c64cc65a749991f861bead1e6343551cafcd3c7897cccc3131bf179a95316b3fd94b5ac3b90299296530e44a197b516d7558cd24b08b3142c5ac8b9166bdb492f1bed985bf4314dfac96ba48df1d275286287436510b62dc4be99bb4ab41bf7db48c51bf5db8b2444ae34918a306a6314b59f462ab53e15b3361850afc5d1f6ad6fd667a0c5b8a24ccab43cd5a11b6f0bf60b7ee2196c516a1877b9b89dd75967d09a23566c9b2da427d7e30d5a112ad1668d609475bca38bf9eb2c235873762d664b05)))))
(b 181
(k 0xd92f4a19692671d50622c313e13e9b13f171be1d53f1d6094112e7d085a0c4586b924a8b9418e899126ad17a15d267d6089923b175042dc9415c48ab63abd1222457b0d61acc4ac569766e26d828392b256fd8686366f1d1bf2f27220e1b2b8899f2569b898d985943182df2822d53ebb21ac38b9172573323b2511651cad13c344961a1f4ad8e9398baf566c5256929794ae2249452a4a2965741899b9134bb984226dfaace4268a116b89a9442a7d5a50d7915ab35ed062e2cc7e9418887d59b14a0a5ea12824bc3db0d419b8df88ab489a56a58682466ebd12eb9222245677926650489b7c971ee6e1645a9b49587761a443ea8566177331474388ab492941499131029f6fb063abf)
(k 0x4448eb047f986b923a45a165d89d9ec40c44aca56836190d21a2fbfd6ec5232256c38e817b2b3fc745ec34ba17b2b1166130486b0d6e52acc2849cbf452ace5617d9ea4b2b8590d8c93713f7d4e49f97d7dad4ad897a1b0c175662f5fb2b8e889294a08b581fbfef67352d24a2cfe264e49ca04a18b961adc27b0d2fb4989a9622bf)))))),
(b 152
(b 113
(k 0x4bc49567690ea2eeb2214b35e8a556cc416b239696992bf49789f6389f598935f92f1c659d0d0716723579771d)
(b 99
(k 0xa558c1dd424485da0e231d15a1c44313e7314ae712f2c8fd26a4e923f48aa9506bf0890cabb438b1b9e0e4543fc744389f5d8873fd24be11b839fc8a9638ea46bb3887f1b39794625697aec6e2ee864aec6871264c5124acfe7723a1fec72341acc2e683918b3448bd8894d2920de6b237eb1c7394991a2210f231cea51ea52c6511a0911093132ada1dc4889525c5274111249c49dc4825c4aa2a4d34d8e92358e2ad7)
(k 0x10f25b511ae25f111472559bf4749115f92f08991c1d673117e246872c70759c743f87f176875185eb5d5e4f8af246e720d7e2c483896aee5e8e88391a1d664c4989018ecbc88cecab8b38891974935868bf8ed0c609692770d598cf531c25f98edf0fa0db31748b4ace3a16955c57dbc6eb314ad786c8cc9aa91546c2ce333b03fbf637352322ce2a29443ace623f443ace6b230e93f97f27b1a643f89f518cf0c15192d23661599fc23afe462f4c127c4186b95341a8d624751220cfeb3166bf3b8f72d248e02bb1527f21ac10fe2767f59dbc54821af4b351b5c51841acc9894186aeee71143cac24e322bd662bc59a5421e8ec1518bf5295248d0731c5eafc31d4659cb46b851af42a646d78dc95117e8872376920e264ee439b48db2459b1cb4afe62f5)))
(b 98
(b 156
(k 0x13f1865c563a48d7ca60b4348425dce21a99364908a38589773c164658c8fc143fd1e3ab118e33e4227e4d647210af35927435699f12624e0a2c64b4d4f82d9ac8e86f92a4dcefd)
(b 172
(b 97
(k 0x951cea32564377ea524c7c8bed90f914acf8da7cab8cf2890510616e0b4329b2b3f8435766d5f92b6c95c8e8a5868fa28c2796f3fc6c3eb9e0a1f4bd7a82d4c9dc4c8a321b47858ad1328390892c748ed04404c20b532bf2ae46e9a5e95e5697)
(b 102
(k 0x4348690da49845ac74578fd11a2348f1d6685fd053f11b3b8290523f1b5abec51e8a4170e5a64a28e1b0b12633d3e1263719f4b3e50e46c5bed25a63a931b2e94343e91d4aaf4fe21c4995d43be42baf9828cf7a9fd5f431ce4945a6030d3488ea1c476fe975e90113e4c9d346da5d32b)
(k 0x58c9fad4b79f2c70fe08f6957880d056afb1b25568b2100dcb25b20af9578471b2832baf93fd0caa92b74a0224abd186574b289087c1d062a31c8c92ba2d04a699a1f26b4cd75258e890a875530e1af708d9b6922d4578833fd9d8e2d45796b1d0b59fc15f627c8f9cc46deacf3640fb692d8d6af28c2959e11c5a60b3b2c84697f52ca4bd419fe8669c86ca4a597fa1c6c8294128b297aa6a23482a66ba592fe5060a416baad90bf44c9351b2334d7b8c95fa35e8228efb2af2131aaba8b439494328ca1d166246e0250c929612af490f725b38f52aa1fe8e565eaafa1ca47d8697ad063258c5ee52e985887129a0c842be524b6ba564abca68274d0d0b829471868117f01126f9143579cc6c947a2a14469055092a7f28ea325e3af1)))
(b 84
(k 0x7ccac4966282e0c3d637730d9a78992e6f91329f0eead9594d14bb9c6cb9c7c58e376719ba997356c85271d2c65ce9a0ae58d274f5693b25e5cc23cbec649492dce774f738474fbf44667658c2f931cd8c5d2f064a4991f2f5b9c6c1fe5e2531bb993ba9c7e9e5148f91f1af0e042c317a4315ee7298587ad2c4c957a5d4c94a3b7390bc4c988f838d4e3b2b7c81df274f1f2495425ecad5a5148ad8d1f2222645ebd6a72117a2f45ef64ba2f6e2184ee0c277808a18883ba86332b41bdc88a1a16b4b8d8a3cec949254be962d5479d894bd63f7321a1fa4a6d27f51497ad6362d63f63a786f2524a6e72d858c5dbc20e3abd14596ba4a0c3656bb)
(b 76
(k 0x13b23e2ee16f10fe53d76fd3dc7c95d8e8171fabb8d8bb1e2f98f94fb392985eec358935d90d7b94fb391b23bbb7d9298597c4989daedf685afc868b7c6e820c7b8c75ef2b08e2d55e3f86b106931fdfa3d46b08e9311b829fde2504a0c6c515265057ba52528585ad06222bc57bc494d063617af92d63b71111a0bec9687f51c35762ecbfcc4a0be4a0893b88b53bc746565f151770d7bd0c569294348d9155ad0451880c3656286935ac757624c51a244365e33e3f4d0af35ab44365e95aedee28c5ad343fb9ca39437a8bd5aaec5dab5fa42c9dc6c4491d80a643fbd5e373)
(k 0x33c4aaec52dfa46d265da7c718815a8e71adfa25430a3433c4696e37570938dd14a37891b5dabc10d41c847eb892b3c4bb5e8a3c7e525fc94a7c49c749292ba094f8eaec6be5251cfa1659a50452ca5eaf18d9fc90880caca5a4e3a1b31d2530b789191f32f0a3c983fad5072120253cad12f51be63a3a451b1e332b7b8d707f51882cbc82d065ab11b24741fd6b1ba697f26a2c64b694fc5aa7f2f4f8af276d92d55a1b26b73bf4948f5a091982857ca6164be3a16c93093a28cfab9fc4c87f66866d3db34b8dbc48e92b2427f419e24ed152fe5765f1d7cbde8677)))))
(b 110
(b 147
(k 0x5aad135568af91856ca494c9c93cfc21e0a30c94a6494c16922d66b232cd9c8e8df8784d4459b55a878d8df8fd54568ad21ee64d60e5dc5aa0c66e6caec16472124e4bd5b11)
(k 0xa917598ab26d16a8d22b1d1d2ad23248e0a28c64ac464ad4535aaad98861bde2a484c3146ad0aaa929a3fad63b5317a2428b56816526b5262a37b94d15b2b08756ad5aa65c2d5937327e91d9c5ad3d2115214687958a9619234c443a8498dc450b256ad517e1bd5356bc4648df54bdcbe1dcbf1aa21d46ad1421aa59319f6126c998ad43faa4df44ca4589162a4474beb116a48c91ad44cac4be9320e24d6ac33f850b2428562ad08ea9246c34f9051268b2f43f8ad0fe936a9217bad50e1ee871872357c7c5488748c2ad55215a87c9fc992a48a90ea37b887132af7885f1213f95c3f99c418b26142ca2e46772430758b5c54eaa41d6a1fc4492b15b3b15a833e54625499579dcdf7b8979fc5f4499a56a7741dab11))
(b 104
(b 84
(k 0x4c4a2aec978a2cc636f125e5565a1242d9f64a4be22fd28e494b7a0c98dfe365cd079f90127f7397c74aa91da28a3ac4b617f98d14da3c452aecb1808831071b5a9257ec8c9f892d8d4720e555ef3f878332c66b20c7ab3cad86bb1a4e36012f1046bb25a1fb2dc18f1b1b9c78b0e7624cb09b44fec661d5c738f161be48691db08a0cc653010ea35d26058e141b0e24e36b591d9c8086b679062c42ba844759e6b7897f0ea4055acf12550b0c98a22837b93f06980b3c86cbd772b21a48d7619a6b415e30b0b60fb555a85b08396d1441ad5622d45a9d492ab5fa03391a0c5ada4259192ff2341d15ef21)
(b 156
(k 0x414a2da4504beb525a20b452d94513f60c8cda4848ea4d6ab11262945ad9c3ac86462bc9090536a2c49ad55a1ac9315fa1d6d3efd2521ed8628444a4d6ad5)
(b 124
(k 0x27c82ac456899145aaab5fa15491b0436bf5628b2428e8992956216dfaaf04cbf4fa50d5a2529920a20d32ad24888ab4ad8fb471269923624e4697c14da4a482a9602bb0ad94895889290a194a2e8ed5)
(b 172
(k 0xa4c6c574db1502d69b1b3e899aec74988add262a2d4928cdaed34e715e998e9ec6a86d2243db56fe9390508e354da1eb4144ad5262fed5067dfdaaad4f886ab40be4d8daecaf4c8931aab528a24cee8b0ea22d260c3b3d25aa7b0d54588b5a9253ea25432920a46c8a97692455253e86d496522c61ac106d236f9458990aa8b5885b132f10ae93578f704745847a0a4d6ad727e2646aa7c4cabeb621c5aab4454da2d6ae99b38b110d36a6436ab43555a49ad42d532afa18aea645aabe42fd0937891b7c8fd162499b5016786b186f10769320ab15787d0fa50653010d249915749b50d5d85dbf46b88194d056aa5)
(b 188
(k 0xcf0e652d9e33d769f16a2d7162c6c139852bd59e10b9497c829b5769312a242d711b6be2d26af16a2d4be29449ab4a2abc49ad5fa16c49a2c49abcb8b3de224d470e72b0e620d26b56a8b515a17d268b33dee46c7ec74455fa5163ba50955789574a162d4a59b6362d63b7115b0d5da1c7c90b498c113eb52d895d74498dd7b1eb4b678b10e66b0589116a89d5a0f883a59f2f72421e26d1b890d56967ca4d162549f8cfc59ad5e7714a51452abde227caf1628b14ab57e81cd16ad6a8af1b4b51fa2768bb8b546ac35762225325467a645aa95ee67)
(k 0x1cc7d8d523abb11d7b96f5deae56370835a80ab2f29926ad4592b28a9921aa5236b55d8a567d2c7d92dad85d9ec35d2e5e24c88bee7624e42af19e24c49aee3647455e2b2f23a456764764e93157a28cf7e9771bad8f11357ec6c2868b1d7d8cf35451452ca65ebb19ef795a1763))))))
(b 146
(k 0x12919afd0e978867ab646b119a19b1d5aa4c5a84668e264a566ca4d51252372966bf6860fe56bf5be3049516aad0f95e8935ab5c0fedf7eb3646af1e235c3655b53338a0c64d50fe3c526485fa6ad4cee2b45ab5c4a5422bdaef115afd142d591b0c4a82fced5a09337ab6e6354e927615d5e1acb4ced0ead15e47dfacda190528ae927657ab424cb24f82d57b3646bb)
(k 0x6ab243a45eb5cee35d0ea31422857a35c5eab45ead5ee4c562970ad0eaa19183bc8c80a5dee48daac312e44486a4648d2ead7484bc869766aec3a8754a8bd1eec37087babd9a2d45f1c49549505568bd1d31904ba05871d29a2bd030514a952365163a28d4582ab456852d0c25e375757b35e22b44ac1fe57455e8bfc748a8bda08fd8d8a591b5c91b356a9715a35cf55e91b0ee1dd621ddaae15aa8c252d55087f5a87f15e86514529fe460f150d145ead52ec341c84748e99190d12ae90af94b348690106d4188370d15d24959b235d861c543b89f0ee8338586e96a8a312ebb13550b0c6192b1b2bb1d2c312ebd2bd5a2f451b04af04ba4cee05ad591b0d4215a5ea5caf66ca4516523a69e32494b054257c15e30b))))))⟩,
⟨(b 137
(b 116
(b 152
(k 0x5845161e42455a131f2031711780c3e6b5125e55c73c4c68c6c598b73cc7e6a46c84a7d1f2372f9382456f2f6494587cc4848af16e65b086499662246a34d58b39)
(b 96
(k 0x4ac95c7c558c98fd4c14699a6b2c8f95645c93c7c51cad3e61c28eff4b3748f8913d94ab719233e96aba98791323e93368c744ae43012a6a365ca4529013486e9d452adc41966854f852acc3e89942c74948a559c04c93d91d68852c34688b32953f270794fa154723085808476ba99a986f24e4a60229e3a993484e9d42163a216029924e52602a53d8a52562036b919ec8e87582a644a6924770e267054a646854f879286a340451c75a30314a2953214b03428a5146cb14528b29808858e9035195ea65b4b5cac2163a2166b5716b829492ef2952c04948b3a9c7cf64d42966a6b14a5160b012df1d1014c903428ab4ea8da31b1961ec7198e7e2dee341898a6438d3e8513e46686a56e8852562ee7f298184e95152c048e89f14b570c74394a15470f)
(b 159
(k 0x12d404a9d0c99d34a6cc46592d0c982d36664c48ed64475335195cbc5289cb2e6695c24135862ad8a23ac3156c9b08990d3591332d13f4d13f3129627e9a855992713f4d343195284165f2740597232ae27d9227e864fe0211eb714ac329ecb14ab3a7e6649c4fb262e4bc8295997db425eababb2462aa2546fb0150e57292a210a2c23948ca58a4bc586faaaca52d5284cdfca883fba96faecbe630f)
(b 166
(k 0x2348eadc9a885b8864d4cabc3c809578784125701cc8b7428ab64dc652a518650cb34c84ad86a328b01528cb1e45dc9c4a65609596a3a48cb0556187f32d668d8eb4428c52e4732245922dd0a50ed2c525647d924ac9fa4e34657498c99910b7d26640e875d393598e97524655e571da68b5cac4be66a309d95834df78b010c34e94684c9e8a5a48fd248096995db45c854e64a5348b90d2a5be8a340d1455f1b4d94c1428e468c933ad9355352f25343959452a7438795749c64d4e3f31)
(k 0x8fadc94cd42de3f2f23b0326a1ba1ed47295bc3c939498e95f64852adc8eb9e6a39c48b0d091671f9494923b6120e2663a5fe3f512423269305978a309f51ae467946b714a4052e51b0c4c61252490d4e0ab3918bb13ea310584c9d01818586ab35286a98a31875795ca45cc7495cc61e23b5932b1f2730325a57425ceb7d8e9519ccbc3456e9694398c3c26672689212570fa8cd4a4951a289aace865244fd463e19448b16730926a5c8a9152c32e6a242662524c9829a20a9b5a458a30c549ac59c0455d2b87a8c59b254b29349511472921e4154a1a48fb74511ec51a9652b723a5466a4743253f1f94acd0b33)))))
(b 112
(k 0x21f2923a27e468b91f87abc9894a47692c32a64763e2f461b1caf4364681848cc61f0721e4a6e228c4a44a75a692529948c060a4a54d2a71f98c6c5189110f52af425e1623e2eb99a899c3c4d58a7fa4461aec4a61a2670b52a8e5614659c8c5b95747cac8ec5c87bfe365548697a476aedd10dabcac28e62ff26b172469ac2e0ee723e55e1e0a9a66531f5789748c52a3b332674961887cc4253314890f4bb0c404e6548b74ba9490a06af95bb482851a9d22266755484140449a8d4a544949ac8da2e9525245e371d2628b898cce530f5c87521e2642ecd52243d2eb9639350ff4890f73a94ab2024a61ea912948929268a749933349017fa8d8a43c80994949218090387a642a31d94a1e7b06f99a8d5ee3)
(b 100
(k 0x2371d04fcd54b0f23a4ee1e2bd724c6371f14a25e9a23b0913163c3e3f0713564895c3646544b694380ca4578a564d4cb894f94953262a529f29a19454a65f2b879231198e8bd9892b84d0ca1a960eed151528255733523b1b8b89f50c8c92f51a94a1b5e0ee7)
(k 0x9591c51af49fc3461aeca1898af5920d79fd0d86dd20618e28d869721aa576823e1ac325e43d5ac7718a521a9733c40ca1c3d7a11f2343d86dd23a486124760629f192570d97b8d4f070ab6499e2cdce48473cd51b43dc6ff23e31c948a9a96ae2b686c38791b26a4a6368514647cd247c9dc252624606325870729e24437a64a9a7c518f88dd0dae27ca88a9a1706516324d53f4352a070f6e92146c318954ed264748e9ee362a32961c5c6192926e2eb374bd5c499033bc7ea64b48e9d498cec98c6cbf8a56dcca14a8f13e49a1523292a2f0865dba66862773f3750399919135b88dd4cd4461c74498b8a4e87298bc3dc6af))))
(b 147
(k 0x50c47d9e43485c9d43948afb0e469f2624ac9f9496b2530d24f23a6adc9f8b913e93c465e2630791bfc718e3a89232b71116f2b93b2c5ba061732b42495c0c61c544a5722dc5589f94db61a5b667235191f16b95c2457c54b590d4fc8e4ed3)
(b 116
(b 101
(k 0x294988c98aa5c40c87ca54a2662aa324e584ea4bd0f21ea5a8865c2ca1a7d2f14642e532311e4a49d4fc3e6227c47aaca38ab54878519a494d34949291fa64ca32c94c8caec3e2a27c919ac9a97594c3d4b0d153989319792d1bb511961d65331878cb1970f5a62aaf)
(b 191
(k 0x8523b234549a88510ad18e929809936b25e32e3e2f90b4f14a1bd76306bb115b59fcad9358fc8d864a497d2cb6a3d2b5b91d23ac3256b765ccc328a32ec2ab262a0bf292b50a4a497b254ad525247d3e2aea61cd9626515212a5819332a642c7c94c74659738fc565eaf)
(k 0x4a4688a39485dca4b787a0f0d1864d5762a56e45557333548191510a32e2b2f99899252851014fb1494c561eaf2d65acea3254a25f01998ab122cb57919212c529a6466ad18688cc7ce723f090afcc88fd566b0fa88a129a4515626597014fe2a246a10a3528a32670d55b14658d155aec8790f518a399b0c818cb978751469932e1eaf2fd6c659465b84b9d55240d4a2a71520626aa59495d287358a95398dfcee16e13587b0eff291934f4287510b2923e32eff310c3a9c55aa30c5d885b6ca451a9497b8e1a710a59c90f1571f8a8992145dd4464a94848e79c9350f77f94b14d115b87c543a8c342c76d630c314326d79194a5f2b2a655cabdad2b94c8c628bb2dc80a965271c3e1a0f7150f6a50f652b0c46aedaa1ec8189a9d50a1acf69f1223d90952adc97aad5e83)))
(b 112
(b 172
(k 0x10f1313890d9489595ae49ca3a4a51da48d10f2371527f05d98a466ac3)
(b 100
(k 0x11521f3122aaf09197898b1e6625f1987c444b8a588887cbd724bd5f2b)
(k 0x2544d96643d77112922ee6a476562ee1ec3152e312a2a463abc4c8e263a46622f6c31223723e73039cc532af4f92b7384d6232f25e2be6a4c55b938914c63a80c7c39e6a2ae1629439abc578d555e5e5e59cac37485a4d7228485a4c31f37489316aa7d8657c3ccf5326e4c66a2e65e45498c74c318605c979af0656c4acc6a7358f9532b6404f2c32b6af0b94d893578c726e4f61c445c92fad9158ca16e3879310eb352b70f0c697a066b21e0e75397a069595a5c49cc2c062a5445c83be0e630f2531d718afc544d97225d8647566e72526bc4cc0c57b1e2a68aec93c2caf8998ea522e45797461b1e1f31889571ce39e170f9592911597d6c618c30b32e99d222e495b0d2f0b0ee26cb348896ae52ee718ea883a9cc57b1e2a2bd2a68aee6b33)))
(b 100
(k 0x86c24a8cdc4fe2a95abc518a544e6a13e9709f4bcd62ab912226f13988b38a89725f0d12f1591a32c90ad989612b42e672e71275286d5c86d488b964cc65e4749f1458ecfc2657225f971153f4a8c948cc62b1112e1b457ddc4e5872312f21b434fcc66a544bb877b787b14a9f2e36ba29199b8c5246a594ce4899725b52e94d0caa939a2a6e26e532f9593911563b0abb2526567319302324bde065e15b1d31b97213819ccc6230f1a24d4988955c993234b8436469f528972573134428d3ea5949372948ecd49bc3c4894a2942fa44a1b589f5e89f13eb95b61a99ca68707)
(k 0x2945189528d4abd38c9b92921f311729321f0d285c621442c3c4a4e2791261c50aa34b9432af372a223337a1a8d4ac30b921e51b0d2e40c9d8abc3e6ec371b1c48933425c62e5ce39c64898b2556c7978b91662665ec9918b915f62885cad7acf878c5167371671116643d2e37646b918f0705caaea684a1ee34fbfc476a64fca193fa9aac4fcee2a4cc56850e63534fb3e5e33c419ec23a4c98976c31373c861cc6221dc80d6e6a27ca2cbe578318e47cbfa3e67ad937302475c7391bb1f98d4cad929988ada98b6b3e564dc8199c4d59e9dae2429d42152b8cca42b89fdb85767a65c74318e24c4ce157614349e0cc798cce1e23f47146c3137a38850854198a51106a561ca4a1943a48c38ec0ca89775693b14a31eaf298c8a30de54d2631d871f98c3e0eaf)))))),
⟨(b 174
(b 116
(k 0xdd15f1b1fe3131b579035d9ec6e8af459035d87b1169920a8d2361c4b4c162a455059797566cb24626424506795d894abc8da35ba534354ff918cb23ed58d97566122b397adc4bd5e1aca61fd064cc22cba9128e7f6e85b20a9125ed51aa3549a8fe524c83fb75965d59a7c4cce6416061d53397826a342da742d9427fa448d9fe8b2062765e41abcba27c4fc0c244b6b313357cbcd6ab22a8194d8d8af9792f13aaf55850e97231ff1b0fe2ae972f5b846c548aa2c1c62ab318aa8a622862a236b382cbd9650c9793391e2c2bcca2cd0a9909d57aac8287d5790562b2d3ea3)
(k 0x2bc9da4c9792f13f155c8a5ca54a66c41cbd5eb70535fb3197840d171523252c83bfe624a67f2f888bbc7c1a63e35eab35eb7102b3979fe3624c56e232f12f4a8d559adc28cbe83a7d724bcd10df1b12a4fcd222c9198c8fa0c19a465eb723e2849527419a465eab11581856e227f27eff97a7d5ec71430c77715e1a5267f8d8912a74352cff47c46eeeaf5b90d22a2cca9ca486c8d5f352062477252c453edd2522bc5dca6222bc68c352b051a7e1b071464c7122cea62951a14a9368c6e9a2ec45a7c4f859a7ea6af1222eca9a7ed227c4fabe63111462456622ca8899a28915ce251a22c2cacea6255a31b8a955272af33631d5b57cc494c6488cd4948c6cd6b60e6556a6c70ba75989152b7312ab518c93178c6c05ba4d8f318dc1e5ecb))
(b 90
(b 163
(b 116
(k 0xc3142cb16eff2669f1665753a17d4d0df5793e245974999999303459795b15f499c91b247492933394db46f85caad4b47840b7d5e15f2315f2f25f334fd0ca18ab15edf0b3b6949abb2caf8ab29309a9a7e6656c56d97092bb4b17253cbeff97d44228cb89855d4ccb998adc2465d2cb6ab6ff978adbfc389332fb2e3735)
(k 0xa1cc4b32d3292760957a63899d4c62d5c5ba2ca9acc546b72f65c6c6e95b6f89f888bb083bdb7e36b925e4a49986fc8e536d253518d88da5f3125e4a66e9f9aabca18c7988a719738a5229cdf3b24622e36536768f0a748e52af2222d93a4c48dd365256ce2cb488812534d17a4c59650e77498c91b0be1c51e3bceccb5d933276ed13799a3c7d143949c39d88f99cd4afc453ec323630ca5ca5221beaf0afbd89d33b0e621fedf48494c6ca5cbc37d72535873b8c8ff0aba9ccc558a1c358631d673b4bd3ee3))
(b 178
(k 0xdf17c6a9be9f0be4458654450b15a6cb1a62e4c72b625ab98cb8c5bb4cfe42431e525ec64618df69c4c606bf114f8df0aba8c651b2920fa932aa7fa1a6a26f19a88055e252c51198885b3c636415a75f18a44663352f2466422ccaf93184a46375165d4c818cb8390591943256e31723295152de63261cad95b7e8c798d7d35888e4c14fd15f63d4435935639e2cb8d9bc63919618d33f9192b7114f8af13ee310594b4c889379492982b0e860918cd14b8ca42e31b40d26da41c526124ee5b1b12246e9b19a89612b7519aa148d8a709348abd865558e41c82c6cf165b5ccf8d31a723848d38995b26b0913563cc63656c5393563cc622ff)
(b 188
(k 0x2bc57b744fb4c90a56c3242df15e2bd6e20edd9d97b2bd5f2d2316333b61861cdcb921b0926f1917311415bf2913e27d5e4adda4348cae5be3b415f2918e1a9f2a6ab0fe23d7219431a155edf699192761bf0ed55744fcbd9dd3e2eaa51ae852e30595ab70d105bdb7c4286bca61a316324fe0aaf61c8c6295e5d9330df2917a853148cc15862948cd2442ca469c15bf0306f6e8af15eb738c55b4ea62ccd34686f2ab3b262ff11e20eaa484d614a836e8296537191abdbe15e8b2564af2e48efe232765794c6bc85871b)
(b 183
(k 0x12b1930c62ca44ac0c9186fc4c91c25a629529889c75f2564ae3284d44528b892962cae122543fd4b0914b1391a4335)
(b 193
(k 0x414b891b868b34cc86c8e0a9120a37c7ec6e1349082644839494ae36fd48ca4b913e4c43f4cbc16a6d310d5ccfe4612dbfbf5318d9532365fd4acb10786a7e535f18622c9591446921a9acd3f8d90714b0d2571b94d44aa88546e92236991beff21b53988ff2aedf095a372f1ba893112b52c6e5335)
(k 0x10913282a065c6123f6372d2b3191864163215f058dd2440842b14788fd69dc4d230c32dfb1b13f86c15224148dbf69246d73292621bc6f93f61cec446769f22283b2e524fc659fed3918ff26631e6252463cc476cb8dd7c618aaccc6fcfcb8cec86c8433b539b8851aea59dc66522bc71aaca9b4c7f95b57b7c23caec312a525a6cb8dd44316663149dcfcb4cc61a4ec4a71acb12913194a7e1ac3226df849310df9494a4c499a1587092b231b852ab815298a2d32998c364618729292c8a9494b14659fe32ed33108dcd9897f89165d463735))))))
(b 83
(k 0xdd2d61ce5ea18ad9a89792fa8b1c55b2e0e47c25f355bb1c6587363aac5b9353daee369111b4884d646ed5b89f13e9308a54552ab26a8b65891116cb26a9f6e95122b352364548dd466aff11bb588acbe6b11638ab2364d48da362acb26a5462a9f5dae44ae123fe2646dbe24c8b6589146dbaa521241d3f978cb18ed11972f0916eb7e364bc4c44c67f778db7427e9227d562e67e27edd8db7e861271b32c5589365b446e8dd488b69f1262378b13e9113f336384fa75972f1064892327c2ea45ba14f454cd26df9aabc6f893236ad63915464a18d21ae5e37c6ca89318a9114565e8db7d5e3b515172ad1323761253e5eaf4f88b12f1925e1ed1e455be2453eb924227e2a8d89197abd56e3)
(b 181
(b 62
(k 0x9cd7c63da44fc1c6993726f4d658c79d9bf0d47c7f859b4d3e2bd6e11163a4462b8e7615e48523576589095b8fabc8fb4dbf091fe56e1a3fd4a1ec2ea7cd11badf2df1f085489a30d57c8c56ea25acf615eab292cb31da26f84195b6fabc38cdeb31ba56566cb13148b1eae2cca53146fb44b4cc6861ecbba3456dba4c58edf8fc6c9c979988c748981525c652463cc43f8c7ab951998c70a784abdc7c137891b4469e048d8dfebd450a34c658c7ae848b1e8ac0cc463a4256e37517fcbcad8b36395b1be4bd96c78d89f1224fb2c2766227d22df13b2f578912373108d59a7dc60bf333fc584e34364447d338489f89d24578cb5dd6da715)
(k 0x44c83a7231c63c1c99c5ed32915783929a4a148b8c0d0c88ce4a18a7abda4aba1652c52460663632c65861b4c6c4cf0245ed307948af252c309f61d5c18f3394d361ad11965342bd8eff8f91f2674d2676915f0718b0d948bb1fc998d365964999bc23ebe85256236af693fc918dd44948ff8d8c722d4f187230f632c4a5236961c6eae56c61c6e861871b8f8c72a24471a911116395f8dd5c8db8c61c4e5f311295c87f266af15e57e9a89b0c468755c95fb4b8d3e0bb110ca0eacb0a69b29488c725e5b12957a44b4929488cb89b0c30e6e63b8e620ee50edac30e3132367f09f4ca457715))
(k 0xb9123072ec8a931262af8db745588b5795b888535571b5cb7c57929458c516f1b6e91b0c7035d8af13b1311190ca42bd0647e271b1a24a60b0315e5fe672f55b4c8892f8d88aa044565e93132d36f841ca44bd5eb94f9112a31920a98c6c978b913eafbf88dabed2126afa9ca420c41ae69a292b98cc5556e32b24ae0a4644fc4e5e46462ce5310bd9fc36461234d29b512fa275e251e9254eb7318d8c526e8518a35c34bc4b4c17829123659486d34a6dd60ab9232689818288ca475742d245cc465243446573672635d2a2247b517329a6c6c4652e2f53e5ad5e2cb611037d4e8c6c6653490b9b4c462ac3))))),
(b 142
(b 181
(b 112
(k 0x59c4c70c5ca0859a56724ac6ec7c2456717a493914e8fc4c95a82374b3282e19cc5c45e73213bccc6682cf233999866ce62e52459c4de7251179c8c12b3791c2384aaa65663c63e5ae2f4922e525fa13682c8ce6562274964a848bb7c66979469251ba3f56695282f1ac9922dd170c166bcc1dd865ab74709174c85bcacbe86f89bcd173485bcad1750ace931b1d6285e63045562ec36e879c6ca0c5d670d)
(k 0x2d48da8c86a9c8b89522ef95b87513a45e56b3758518b33f972f308fd2636b76e90d16f551848da75becd21a435762671313f0d598bb0dead0a139a9c5b93b2654e48556cd6f81469f79acdbac92862cd6e236cd7c89f13f3b21ae70f246e1eb72465054e1f442ace2ef96e9392724e5d25ae822832ba1c4cad83bd6e77212861ded69c949748b9272e1132ada0c5c5be2e1fb3b59c35d6c32ae50e8250db9558e9273412870db89ce4acbfa9c8db745c90f9ba561072b8dc7c29d3a6e90d668cd568952864e63e6b10e50d328f748a09b54246d67175b8b92265ba3cad95b8b8998fa9dbe0a18f97c14ba9d262629e1ab92728f939b8cade6cf))
(k 0x10f9cba45390d75b5c809014c8d709180acd6a89887917a8c9414499d45664ce062862687ce45fd660eeb389c06565446fc646bc3ce17ab2c16eff6b917232b71464e62eff1ae4cd6f0f7491720235deaff8d901202ff143132a2386731727211eb7286a71fe67d18d754c3e56cf15770889ba6861e44788f6ec3d6e4e449daee77c92b292dd034ce656e10ce4cc80caceeb3659211339ca6c9c890ab536e112b98ae4a19174adc290a9c8c93326717a491795acdd6c3))
(b 130
(b 181
(b 112
(k 0x3d4fd14170cc48dde48590f958a0a9e2637c5fa563692d64a08fa1671b4e92b22e36a845fb7d41758a71111bf1b3eafcdd2364944fa84fab37ed24958c32832b8792724f9124f5f1fb55506222832b898fd928eb27437d867ad54708a175d062f3909a554fa1359a132669173edf56630c53955619a112a5d05b97b0656bf099a487d508a727b2b4aacdfb0d)
(b 114
(k 0x13917221c5fc8d76ed1862861a50e3626f232734308aa7878b7839befd)
(k 0x1848dd55535648b8a0a9e1f3914f0d0bf106eb3b9be1344cb8475b7470bf4ba286376ab331bf3901a37e9237e72fd3e9232f24d2f2222eba487e87d5ca14d3330b391c6c506863e8899f572df4e8b7222df0fe283234284f6fa9c89888d24ee1bc4d0b32f98422c4fd0e2e2fe46879de82226bf287176fbac37dd6bb56891876a45fabf07f29d7e20efb6e8610c37d152fd1527524e1fe2edd116aa8617eacdd67d08dbecb63f54e4443f8a73c91148afc9c87930acdd6ad86b0c6e8428853e88ba855aeb293311790b304ab5d70d0da1a450ab69245c56c8c56c4e7391308dd2b22233317e446660e5be7da48ad1bf0b25713099c45bf179c827c72c318699059984138d24f7986baeaa3045d554ea45c5f848f02eb1de933312359a4ca4c6ca1939758bf91b7d3acd)))
(b 187
(k 0x10746c928ddbc8dda4897c44445d637559878bf0834991a144c6471b11e46d7edf4e92317e43e467737e72176fb0eeeb1f68dddc87923448f953888a0dd6bf568a487956afc2ce5efb056bf57eed0ad17f11978772467159bae1ac323621b0f52486c444e89513a717ec6c2f33987bd57e29c4ea3559132405f2445d7494e4979fb0d5992b091cc5ea95a747ed2461850de65688ce5c2cb196176b2053c45feb92365ec86cad1b7f91114f2b87886caca1c6e46bf7e8a72f77d106b72872b21b23113958677f8f553c3d0776b3c4ac7fc6e4a2fc878a786cac89899bfc29f4629e56bf97c45077583ae3288afdf6d7)
(k 0xdf7dc8c8ccf4c8c949292b24b238992b1befb878f91be7c8df7dc8cff1f7558dcc4899333fca187a063ec7fc5c70c4d192324fc6fbed2b87a07914e9232071725713aace44dd861ba2cdd6c3be8a9bad1baac344e492c4cf52471b5f8509ea1c3318dafc86870d2636b3659252570f04ec3c4ec8d7e3ed6692c6c5f9079783ec6ced1d6b39193187c3586fd)))
(b 124
(b 187
(k 0x14ee9236bb2d648c4ec3e2644c88c0de648deab919e4e5e62ac5f9397dae45f9495ca762644dfe28d39226b7116c17e84ebed4e46c918bf89bcd76d328645dfa0d49dc84a1a3e468d921276fb1d69b08e2631387a9c4647ea2c9ec3df68f749392725fd3a48c47885a1c3e26fb24687bad7227b0f2b68d8ad09db0c4e1efb286f96990f26f232d65ae26fb23623691292897d8817485b3a55afd26e5fe6253642eb5fb0c1c53a3061e46de61460e2a38dbcc8c838a764656c929c5598dbd57ecb)
(b 181
(k 0x48ca4a9cbb21acb1f6545d23cc91bae1a48c79923ac8c6c8d5b3122656ca6c84a9d864739c89845f8649cd4e3a448d92f35d8c940ca4c6cf5658cd0cb5f8c366c8dd7550ab11e9961aa23eccb0d37cc3c5387a974855f8c6d659a46d73239892511f799971b172335321a71317f55302cd428eb9ec8e9244c2fc9aaa84d2e8cd322b94cc8e729d2065ac9190f5391ee92621f64627636bf618f365855c4ccb1d30f1f61f68e304a4a145dab62611f3fba5871b14961c0da6fd)
(k 0x1253a4b29328cce4429233993e75cc4494a4cc4649177dce50d9185fce5fe14961c8dd6892b240c69c8c495f69da49010b664a245fa750f15a448cd1f7134ec6e624c51f1a6324eb9e8eb22689568f51e6a2bee332317675c0e739120e2fefb878fb1e7231e6ff8d91f13a8dc4e7a4f415ac979c8e1a8cdf4a4879b2e6246c5fbec79d647d8e4a153a5969214f3d4cc7dc6d923cd5b312a645dea45dd62d7137dce43a57e19654d4ec979c36464e60755117618fb2e2ad13244e9230c61ba55b310f55f9997dce42fd86215a70d91869ce6063ec5fab45f8fb3e8fba4874b4d3a30c61afd5b3117e2fdd24c44bd86bf7dc3636fd)))
(b 154
(b 112
(k 0xb1c9c599e27ec949593314349759eb390a175955266a18b92a6e489e464a56c59c5d4f12a247334e96529b1baabcc9292f8f880d9636f1a484ad648dd25fb35186709391864dd6c4dc5c2d54349699351432524ec4a7483a57591663849aaccde0e2b3265361a71993d242566a4d5a64d657397989ac9495880a64db590998d893c651b4978892c1ce11255b925598b370bcdea49c8cbc41a56a52447bd6329c9c2f312130b3999badaf41)
(k 0x1432929f0f21ae8f878f183b7495941919496e91f24e4e4999598dd6d2511f70d266ae97e90f0ba1fc87c95af4110f2344ca7446de5d226495c6e933578b4cb984ecde922cc99d7456a42e99c9793f456e43590fdadce5491391673b90a2e27256e772149d749192322f559c917a49fb339a93b1325995b4d9729d1324667656c8cced1b4922e4ee427693b6e9215c94d0ee9969967392723a476a4d212421ddda519d87f116775584184f4d9265ac90a6cee7f4cab682eb))
(k 0x6bb4c29d92107a388da8d86d386bc48da72f93d47892509a285e2c924a9d9888bd4e7286cd428c3bb0da6494958a736d6425f472c240662c369c3430c61a8da6d77887117e1c5a653b129d1258dd64a9ce488b5df21adeb41)))))⟩⟩⟩,
⟨⟨(b 111
(b 142
(b 193
(k 0x11d1df0f1ec8791d0eb0f36ca417f1b9183a91d36b1d6e4748e9b5df1f16e2122de3b2b7591b16b1d77acc428951d45abc63646e12f3)
(k 0x11115478a94d291d222d5615c23543ceaf758c89d222752546aa971a47c5763654e33a5073692663ce329d23e8cc74f1d69448f870c6d6926f1dba91d26ed523e47e3badae88fb865a691664bd61bc89d05fc6d3a715284765f5d08fa7daa2cc8f9463ae142df42154a2d478ce49cd1c79959a9cbe3250ca9a94a1bce364dc4dddf438792f6443ada43ceae9d889532562dea7a5172565f20e52289a745a92687bc46fabad58fd94645e655c77da4b48a5289338d8c8690ea50f8b6927e1b48d8a777eb6871d2362e4215be51e2b56ea55d9113647e32d51578cbc45aa8769b291d27e2fe363ce2343256445be5a5df0112b2b34980c7efb2927e596a65966e16e5d889e637c5fa2237e6e6d1fe5397ea51feb322678bce863cc799112ed64930bf79a94efab8c7256a9bac79b7e5f09))
(b 124
(k 0x48c3893587a9c878718d9d4be890c6eca46e9a18f1b0ae9721f1f246a54de6a9d236d53021f460cd5ba52c60cd54e6a8c70399ab053b090af3fe3674cb4c4c9abfcbe851c6eca2d3139ac8c8dca53a274a31ba596af2318628d4a5f50b296a89ab749ac4dad26b811864d5ba4bcea53cfc42ca4496f62af539191355e6a9d84bcc3895b242c12b6678f363c8d1d202ff4e86d10a431824763e7310620d4a4aaac7c8a5418ea4b51d42b0d4e4244291941a943692152aadaaef21e29c9fa6cda1dc87b1c9b4b8a710a26a9d478754bb1c4e8a74bb0d821370f528a70a73db7460b1c369699a95917d9b97d5ccfd073aa6c488a76aa9652eb)
(b 136
(b 106
(k 0x23f01202245e30f1c31d2d21c48c9d4aba95e229c42a5c538aab38e89155e1296de4759234e907b48b31e6a5092c12332978a5a5a45a492c12d32984c944f9252b97323b370e641d07234e92913b23182634ef091671d4991d7591d5dccc1c53a2bc8c92584a7c19d0aa77987712934a3c92851418830b66953a154ad5)
(k 0x29f072dc8ca16c723e2ce3a84b3c928bb1feb310b298c839acc67c8cd5182ff8d8d58f8f320f2318f254a4b384d946791b0b709799358f87710b1d0ef095991d0949b4b353b1c94b3ea63fc52c6c8dda48fb545d93f7994a55e522447759c26ca691c25b8c114f3f1e68318293638f310979cfc60a4d7620f331fe97212a5678bb20e9d14a24d0af14b4d9894c960f090c729d0b1d59a7c759fed28f92fb232caff4e92111b59afcb70d24f8b54993a2cd22c713a4f92ecf23e4de32bb788c714e6d085aca5c7096a4d4aed350ab3127be97fbaca63a29dab2f1061c42da942da5d2610649bb56e22c4bd4e47d266d1f2c16392714e3fe6e29e526d13297126c15d9091fe7512ebb08352a759f0f))
(k 0xd50fa6f26a4e994348a737a949cb5631a5b4e4acca6a6496d2750b217e41a7daa55c16ef65553a1420d5e10685246674f852bcde2dd16629d8254c489bc2a9f4249d44fa15e62646ea14609d58ef913f2487b9489d1367d60853df492a5c49acc6384992ca449b050a2443e52e42a9d4aeb))))
(b 167
(b 181
(k 0x5e42ce344ed74768ddaec7c75981aecbc8d91baba5e10f0e2ebc3d1475885abda5870913e0b3a6c1d3643c1c5663a8369c4aa25c97acd0aeb31a12e9fa198dab8b331acb97be57232c604aaf110f9ba8655e565a45fa74aecfeb6eb2a648eae71e86f961b9c63838a745fa15861ed5e50d7255c36838b9d3a6850ab913a13787a6caa66d0aaf25e4846ea16ae37686c37cb7ca7979a5885363892f7911534291b7091b94df437ece53eb78d10f54eceadde68a514a2ec4ada74a99b415586cb3522748a6a50ab3ae8c4d1414f8d87a6e5a6226d20e46ca9d74b916fa29a9ae9c4368c33f96aa7bf8bcc1de26a66eb3a1981171888c5b798dc0d2cd486d48981167797c98126e6dc6d765e30cc0921a2e8ca597fef94b1f353c08909262bd8767a2de4a99377c89fa285128b810a29d25e4bf526dc6d763eef)
(b 157
(k 0x61d1cc69752ce864de9aef28a20f23c68c7a6883907a6d1ca2c6cba937175bface8658463d169aefd6a44beab22d3472875912650d6e5a6b3752f3455f5ee41c97b2dda684b4e34998ad17ee12ff8d19e26efe432cd0635453f1a6d2cd4e4ad0ddf11)
(b 193
(k 0xc319620c91d755e10ab722d72f71661b4bca7494a1572e71d64a5ce253236fc1c6391f166ad12e4bd962763e59e349cb84938b9a2ca69e5147bb2c97acdfe2cc7d2c2166493429d2a97b3ab4542ae4ad9df9cdc6f22b42da5c70b2c91acc6384dcff8d7b89792f93e3443cb61f28b7b957be6d31a16f5a634757b84c92fe0e35673928a1166d03a45242147c63dc65c8e8a5dc682aacc2cefea731b37102c770a743c6f22f2f94b8f977448de56685aebbc6c8f96f84fbbd2e3e45cb9c3e6ba3c6de50c5cd8e8aef599232742a9b4a2e847b96a5d385962dc5cbbc42bc6531b)
(k 0x14725f0f23e4bd0f196f761cac8c92f7687fcbd5d0abeb68f8d5f5ef112a62bae7446ae446871b11f0919785528eb4979a6ea7747dbe92f21f1f28f0128719042d2f5b754b5698893731b11143c69ad0a2c787c7ca19a99bc042671a14470df4bfa653a154bc9a4348c7bcdf47ca650b2faebbc37dee3dc4289762bbd065d477b0e6e5a5e23c441f4668c8d905df751863bc714dcf13edf6e23bc77d148d883296c74dddeb8dd5221442760250f5b450da7b86977dd43c897778f74edf4d686d13a6b4d6a778a51a28145ee6dba8f114f8fbbefa752023bc8d89777dd4d24ac6cbdc7bb7c978daefbea157228e2034f1b35795bdcb0959808752d37f4dc52e9ea7a18b4a6519ce95924e4dca7a1da6fa52c6a8afcce6e37d4f43babbe2329))))
(k 0x11f2470b10177bb48fbdc619272fca5cd4a5c05de3bc5fc6c6cc45ef7f266b89719f9331bf7d8385fb54b4ccca7bde2255c85d3e6b3710a41cba969b28d285b8875101959b49d528df2d2f32fe0f2d52fb01d1bbe2213a0837942bbe6aa7145859450fbad202a5b390fb89099f9892d34321eed0d2eb8390f13743242ef8d8ef405992e38d20f699ac94739014fd8649cc6999a2c3c8fc05de199a29b4a1da63624a5161e2aebf8dbbe6af1))),
⟨(b 103
(b 107
(k 0x50cf92264e4f3350d91762ee6e7b14e9740dd6e918e33c8eb1db31b27a4585cbcdb221d4e9cc44a0941888bf1362457f3740c6c840ba58e97758bf0a79bcd5fac3)
(b 101
(k 0xd90fa3fbcc648d9246c37c9192065194361c4c42c75ea9d23a4748e9e6a326d924744450af561a9c6392129ac97a8971213cc7d4e4fc9baf31d405b2f7)
(k 0x33c4eb241fe71142474e2871562635951d4c1ca6d92a711d9c9f28d84f94c9d117390f214443bcce260a9d92474489352c95390921609faeb618f70b2fd11eb6b249b9375d80d50f337ec3c5e490e3e273509a13b39126f24d50b1d7ab1c9791b3fc4da9d92474c794991a3a9d11d2e9b22044793586fd7a93f11622c909d66e244b38a0c867e715289d2ce7d7eb0dd6bf1ee29c13626cf6eb9b8814bd943ae6e2858239b483d97ec311e368d94bb1c4daec63bdcff29e30cfabc8c31875ba19fea7285113a8bb2861c53628d7e30db24dc9b9b44c54629d1ec163bacff3de8214a28e32eb0a330dd61c53d26b795a41bc50a718ed97592317e0f6694dbad878d18e13663bacba31cf78ca7b3912214163c4cba4dd438cbd53ae9)))
(b 91
(k 0x2ec5062651dee7aae44d8b7898ff10e2ac5dc6d7e27553809411569d9ac4de628c9e949a19499ac4dfad30e64e5ea525723d54e24c558ab799729d8989d7f85f5471b7b91b05d4e8ab0a225e738da8de6bf13b0f7e94975b3490869c3e263131b17ea72ec9b89bd657f137a9fa1211fcec9b8779d89dcc4506774353ba4a1838a749b877908fe761f450e9ae9444ea1dc566633726e4dd474355afdd6c31121c44893438a254e29cbb0e2535131326e48d4e1134913aa308aab89bcc1b6de9c855cdd862ae26eb5f88b0714e889a4c4cf9698f714e53722612fa3dc6a751d61e7135f86109a5d55a759ac9)
(b 79
(k 0xa30ab88b1c558a35d8a31d2a7618f343c4e622eb63aa49d89d558a11c4895385dc4da619c9c9691c8bb44d24a4c158e40c48925389d429d6e6112e30e3e81a749b9195da25d2c919244488bcd423fc5d88d8bb9ac4d46f369b04324f628c7cb0d3a2744ebe48284d5b87b61bd626305fe1e4c9292c17b8c9286242972fb119da9ac375b34a2a6a116879c87b13ec119a9dadc3de6e26de64ee22a722622644e7f3775863c7dee2269f44489cd5e6ab648bb26eab0ae445161576526af79ba9dd25c45da1c3e65e89aada60b4759d44daec32a1ee775175a9c91840a9dd67eaad8626d133650530e36c5)
(b 73
(k 0x14eab33c5591d79aec8285dbd5b2bf0bb6986d26a9d086275571d7ab1c8e8a767951146f35d88509d475ead361883176275ea2ac89bcdfad313a445d67eb0d7e5045e4ea4d3430d27269986223512ad1b7ac7422889de5ea9d63aa4a88b74291d9c8fa1f41945f976722acfafd4891d12644cbe534d323b1b7e8ab24644d231b31ed379afc8e8bf17f13475ea759fac34eb348e8872acb89179d8c755cfdd64751f272576b663a0af369897bcc83186c745c34e3b058d8ab19ad0853be6a31d0ba175f339888610ba7d0fb592630d464819719baf28cce5d2c52726c8f3638a36183ea8c8991d0ea7d51bcda6224519b50d1860a762bad56519f5d2c1)
(b 67
(b 111
(k 0x146891397f85d7bae427d126997e2759a2731326ef55ce44b294d1e621b48a3222a7449652273d2cf4d4e5725a4449b95cd343fea688cf49e93d5cce7224d14e1c461c0d1f4e89cc7d722ec53b0d12312b94953960a22e906a1a4714e851aed124dc44c4cff1213dbdd721565ed4f65609f44383514e88ae45f8f55c99553a26a22e4445735126f4d4293934a512bb7d60c7445842b353624c2fd1691176893053e5c88b272b9558972a31f0735cbccb29399ec444f50acab054ec5)
(k 0x3d4c51a6668d3508d3608910c1a2ba443c6d8a2fca292579a229bae482911a8a4ac504228a4ac1b49f46193d223511f45d548d33a4a8c458a2fc69935423d462d4488c3cbf5c8510398897583392364ddd23dc9cd4cf36287d609371138dbcd730d20a2dc8d8a9c2850ce49caa6baf3698c511f62be5862ac90905aebcca698240ca6d1463b05ef3f226364a2c4de71b5c951224a88a2576faa92723895142a8461977909799c92f4e5e6b9272c1888d309ec746c5baac63aec60d6e5448fc84176671163aa4514ba4cd692bb392d624ca224efb458285d26f7d1269be56a2b97ac7463866aa6ab0835fc6cf9698f96191b3dcae889afc6cc7636f35c8d305c8d7230f20b430d2b394590986306b917285698ab66c75ea286a31870f404eb2fdd29d))
(k 0x26bac44c829f5564791b0e22d08779aec79aacc3638731762264d5589f51bcd7e9d146146f35fa248f91d324c7a329d638c90d379aad763d455b4d6e32464c4d1d09336889c153af3222eb5fa84648c91ee4d2d261146fd48b348687d1a617586cd0bac77e8c716ecd18ec30fed38e8711b2475ea3f47161b1c2f91379afd3aa91921fdfe28c61a4e3a20ac722646e3ac34e88718f1d15621dfe891b2236c94f854c4d0ebb23a33e6a9320a327069d891c14a2c4e369d7989d13ec923ec70fb4723a67b642aed210b4d8eb35eeb90da3cd9226c215e74717e8b24ad90b91535379c4c7eb0d0543864d4c7cc4427488aa5d6c39d889ae4a8aa4548bb8e88b6497e9f11d4d8c9489134eadcc38d937049ae5e67d2221f2b9464493ece44751b7986366af3648b96993774c4c44889759fac33349b9536991d8dc1556c5)))))),
(b 55
(k 0x16c4787eab4930de55d1e3fa6c0ce439ba7d7acf12226b154e93726e146be13b953a8c594b7d5a1fc6fa6c3bbb491b4d521fb951c75f26ee72eaa890729508c513f81c5428cc49484a64698a3e6efd5eb0c22dbe22c88a749123a8513e41d22fd1360fe9b459351459a9553a1b523315e8d510633d3e9d12f718474f8d50b2e33ba2c4da6a2f731889fc98951126fd3fa455a4d43689cde53b310334ec5572c71262142797c428a13a9ec639b41fd8e26d06fd489523c53706d4da0c30c36a46629fb1d1624448a0cb6ddc88c643686d4c86d48cc59eb7206654b24a50a545ae246cf1be838a8adb7c989316f898a649bca5c7434d899d449bc54a1ca49495d71cc5da0b7372dc4cd9ee37f89cbf55b0ff99cfc9791f7e9c7311317ec8d8eaf)
(b 69
(b 163
(k 0x287712222e6336526644702b8cc44c899b68b9062236f235d7b7113218ed75ee16cb3912235c3eca6ca5e6fa5f5721f49b963afcbca7a6f33c2d4497862924c8a667244463ccc4cce53f8e84cc4583132c798d74538bb1889baec4e5232915ee34f929b684bb0ca7ab98d27f2938d8f35)
(k 0x71de4539815690ac515d8f91f9ab445e9aa2bdc62bd712e22771a2b703356886d10a888429d66b8162ca42489122335569330bdb8a46533923e4bcb9be84d8854ccbee226f7d0aa99132d79683ea16321d6721a42e4ea42dc65255c8592f95b8c46eab1f1b595991a7850b16ab299ad4455efa5c5322662224c2b58f57111c4cce7250c29c47b1ee33f34e52fd1a65794e30c61ce51f17b0b238fd5c4248c3569d42b622e70fd5ba645c853aecc6d0e9e50e67292527eaf53e4d529252d51e333172e3958812871b19eff8c84dd4e6d1361326dbdbf4e329e156aa378b726a2450259bf9359394f538cf1877f1274fa9c7c4454f0b2ca0ef8399ce58f31))
(b 41
(b 110
(k 0x29c7e89f57929222431b4fd5ba4447891ca440b449f578998dd769d0d2246c3244be37dc636a843898d9484a51ee3a88af252910be9d8a89f24494a75fab922a4a494bf4a2c553a1c494bf52214e8b26c4fa450abd)
(b 100
(k 0x4fc9c9ecd71a6fd14a3f6be10cd6a944466b713a8a12347e99448b141c64ea5216125e853cc478bb46a8cf42b4e529f0cf998bb22233e67dda18bb136d597cac428394887106fcbe521ab29d69446a8d531d954b19)
(k 0x8b0ed5c8d5498b92869b9987f1275326f0717b231ab0b0e29b20d3e3544c5724aeba4ae66a514a10b290f9529c53a2073745af4206679ba851e40c5e9076aa6647cdc1fd372b07f528f154bb4ee232852329b14a2325f3d85f428b6ca51f0b6f88517a0f69d206856a99c98891216865b23e2168619c54d0daa7f53b0c91871529420f62a50ad55389f14e91628ff29c1ed3ac31294fa2d72d311e24d5237c4d85f478d5ae88f999be10da6a511e41a8586247372875b136df10a13948a94e29f5eb3c9195d2aedf5392911c4558623d5c94c0c4094b1947861d4429d873f3dc8c93650d4e76ca50a38caeb0da2af2564acae26c4d9c457b444db9c39d1e1fc7eb553667a190b1fa8f918d5285a62bc38af45eb554ebb)))
(b 48
(b 110
(k 0x6944f9e23fe7e4725224c5ca3c35abe3f0717242d42244c313f2fa2d5adf1321b449a757a0eac313123a4d5a30d5e770da33cfe3b51647d0a30c2fa4d22b7)
(k 0x8b066ff2362627b7f9da973143f89f54856ce49bca54a27491bfc13f2314b1906391d5e6e8f256832ae1ae8fa1a6d7acf2be3e4fe0bd819dc9712e33c50a5eae33c8ab7e3233d3e22b5b23b714a6068f9b933107430fe2469747d5e5626647e469d1236aa7c48d22771264a6667f0a1999372157a97769332ae22daa27e6723698a88b998b5498929b69155c91922a8f9bb7e16c319e38c67842b0cadb3eae6bd3f2aecf8c88cb0e068f9b89714367b8cab95b9bb0dda50caba46cf7fabc3b62a26e9b2068f20e864ac368716ad0cce13eed1ab2b9188f29e466e640e66ed4ad0b4b85cccc4db55a6bb17633c544a31926e6e4645b5273950dda26c5db0cb6b3da624467d0e56b7))
(k 0x2e462a6c14e974d90311599a5ced5cb4c4b88f4987f23e5b55ba1871aba3c4a68a466ae1d522975eb3c8c8a7a9d2626f2f13381bb4ff719032231925e9b2b64de86ed143ad9438cbfd9eaf11614f4dbb4c64a55f3dd064648cbb5262632b28b1967adc768af106a7a18d5858d51f234e66973f6da2bc46b563242c7ed0c46d372f958a70f95398c3e54ee74f8a711e2654ebd28aaf22ad52524de724dc9bd0e2b3381aec7e9422453e1dc718913ba2c99a7c459fd5a0b69f22a9d0ee8b123419fd725d8751032a8fead12797aed4e132bb27e23576690eab95b8d71a2122996bcdc6bc0c81b8d5ec7)))))⟩⟩,
⟨(b 107
(b 155
(k 0x16f5323b5d1961a6a62a75dac8c3167532fa2d28934953429f4a982dea669488c342b26a26267a27c79d7444d4e733317626e9ba98c1aeb7ccd85995d3ea449fa258630dbf25)
(b 173
(k 0xbd16b4124651c06c316a1f48695dcccf4664b7514887d1476744942cb2d25c5592b30d9ea3251d352bf3fa8cdc546ce5e464d466b030fab49b94fe3b4516a37c87aacfac1)
(b 164
(k 0x9f21a4cd3ea315134acc598e74f8b389faeccd473917a2857627d362f49f59b645e434ce6661831da0ad45f8b52f5362f52e2f53a12412566e74f94317b3d13b5123a48c44a7e867751881af50ac3)
(k 0x79cd49994528a9dc69742acfa850cb9cc64508cb518cb14339558cb61cf49c86da08ae9f440a76a20cb8985bddd669113a899e8811f58212130adc3ea8d0a13ebf07b81aec4bc9a5d8d33d897b4d3e4cd96a304cc6e8951842a8d3a2ed3ec3ad97ca08df9a8c10693e8c19cad46f8b3a9c4c3d8b787bb440dda1ed7e27d66c3998ed13d76bfc618c342d0c428bb698bf858d330e8616eb37fdfc618a35d9bf5b97876ccc8592fa1dfc87956215864fd6e4e2264756a57c86d4db2b70b35f8b3a9b0e42832e22d5590ac9b5894e9134523b35c69450ab3ece5416097118dbace49c97b86d063244c50e24c4a74b887d0a12c8ef32bd2fa2fb2fcca82c4c34cab12626da2f6e33918d9993326739a99539fd667a4bc275862edb2df139888b3a385aacea733122273214ed06a337))))
(b 116
(k 0x9d0e2898714593254e0aa11320fb39338750cbc4a1e7da290f10f3e9d5461bc40cf6d90e299414da156a122c9e903998cb51ce447bb48c87136b643892f40dd2994e8ff146cb21b0f52aec979052272f658769d4854f9230ab89cbd4abf1322cce228ca4c64598b341a64717487d14938c0c1c4cf459289f106ab42b0c2cd3a265058e9450fa287120343b9c6f29d2d256e23392d20e2694ed249c95b2e80fe8a43e2269a88419dd322a6f382c766628434a744cc7434936822f367274416cf1d283499283892f43acdfeb507d5a85dc3c4fb0c61c95413b8296866d34a1d6d27d7490f7f90ac1)
(b 104
(b 106
(k 0x850fab32662a9333d93e89122244e222c27a6e6e51c48d152e28c3ecdc42c5dfa1fc2e9e424d227159af42c9392e909494fa24c9a25c38acd7ab5)
(b 99
(k 0x23aa4ccc5985f166e73dddc7f925369795e91d5086927f0524a4754251d7a713ea7c5e9492f88edfcbed267f2f13f59a221667a51ea21c41c9b58341)
(k 0x2cc5990a9f1da24d6e2253e0d2711267d24b0559a4438897cde1a2734505b518e84508b4931a211458e88a71283193695112671648c9428fd13e2f8d41e6733d09e44c8ea453e27cde0be390fd0aeb31cd2525499027113e85464fa166c909b59c741ee3b7b177599bf494fe0aa12b25043f947171134909f3893d4490d849f67232497b228309fb3d6c269593ecdc42b220fb2f448cc9150da0d26262dc1c4db410b73d87349cbc5f61a504a08e6929f76a946491d136851753694174a944f8459f8dfa4a262606d44a7e0a6c85f1278910a24b3f49cbc20e7e5287520a7751b7cfac11463b459e8c8ba6e16725bd85c5067a52934508ed5289f599397e9c4e61bea32be9f16e1c53e28dbe73b38d4a8c59dbc9bce4519669bc4c7e966d90b3978b34fbb67e21428e9138e6c27f47d4d045288ba3b7d36bd)))
(b 98
(k 0x8bddc8b94345d3e1c6833f2322749e8ee6e286b72869f23a9338d4c8e89f8985d28217dd26d4c94113e715a89f0e2899e57a26c45e067b12e3fcfe5ecbf2f3eb045b849c149987b89899e260a4f9d9052eea39ec4497a2261a5ad27534791d2a69da4c544c2b77f839183131261f543054fb245a89d2764cf5a9f22f413b949112c9868992427116b49495054994520b6b13b3b072415e6113398ba7c4762f4113b90cbc5048697e6e5a4aec760b5350b2c3e871448891567d6085d0d24264a7d5a89f0fa17c3ea7e666924a27c3cd0e9227cca27cfa931b29e87f2e89f13e5f4cba53a1c413b43388459c6d67f0979b88ba44fe50d2619445cce714eb648b8434f34338a7d7ac3)
(k 0x24c54d26cb20a97adc8792513e716c87b0aebd2b617b457c911222779d93ec34dbb481917508d91567d1416ca6d8225c3eb042783b378bd3f921445f26ca7586e9))))),
⟨(b 163
(b 116
(k 0x534525662ce0254419749bfdb54656c5cd44546fb490b3d7d163b332da47490dfcb1d6c5c8c548db6a2a2899474ad94bb6a8c4db26932f2d69787d618afaade6292c38f94f2a654f324bf074935e53e96574a4d46e65d2e719598bb22e5a4bfdce92b32fe22cadcbe92a30a6934fac365c9c51459e0e4e46593311964058653c22d256657cb1d240d6cb5dd6c688b3a48ab2bec3ad977325ac55b8c3786b3d917524bab3c19491875b2a2b9ab94b1235d5a4d3d143e82b4c8cb4ee36db35)
(k 0x45d2f5f135ad89ad9e9246662c92b608eb790a8c4789711e2456f4f26a1764f1759b9c59895988b3a78ab7f8c32e6af9093526ac30334cabe2ee315b8e92f5b9350f257e672f344ee4c5350ee26d6f2f7f9211724c6a6770b948adc3bccd6612b21172ab15eb313ac31665465e578a12627161a8de630c4d95159ccc634b7d24a4d45672715190986404d159cd62ecb15e1dd562e68a1dd961ec2465e90aac3dadc2f52e38d72a37f8af11355cd4508834e9c64c4bfc8556c9292516da6366a4cd2fa8a8de6df))
(b 179
(k 0x153256970da3fd96b728a28ca2a5cd7b2dfedf23aa8859dfc52a6f0654e3254d96d30326bf9230d021475b65bcc5b8d3be9594a830de63364a1e2b66f2beff4ae6b1f17a634ba6895b1677fa88a28937913ad138609f7fcb9ee2e5675195d34478a4abea21ac37dc6af172cb1365a5e6c3196b39a98d166ad196712a62a6ab71955658550fab959f25518e838bccd31be59b8c6f91912e7179b0d9357)
(b 167
(k 0x332ff07d1ae1af3291598a4dbd2f166976988bb0dc6851362aed3a28b76b86992aab10a45d1ec3718b9267212ae1dc5bbfc5cb4e5e75658b738c8b92fa4b4d6751196132b337d5e22eaf2a6b3718a928bb12ae5b65e1ee6a25c46aa45da64ab9929a1f732266e2a4d445244c9ed668569b4465845e5699b8c4ab2eae37c7f8d32fb2e5ec5)
(k 0x15f127cac64b592b8f86b1e78dabcd495880c6434cb3359548494d8cb254a3cc5b85371acc5192d8c8b330e6ad342dc4a6885af8b30a369cb64e2d632d67990b335d5c95cbc3cc7e6ad112a2569e56f32166345a72fa491f1a6654cab8e0230c6bace9b2b186ca92ba6c9c909ee34cc4c86be346ab2f8c8add7ca9d24b3133ad95fa4bcc99c848b8df1e6cb4ad5c5de4f1f1ae35c6fa564234c51c86b62562f4d9692b1964af22952ae32c7fcbe9e3227595ae47f8ff8f869b8d4a3fc8fa94528b9658d361f852247c61bcc8f98397b4ebe47c909cd2b1975799d6c57f325ac39b2c48ace03171934295b4ae5e10ad38f842b4c32da6b3abd266b51)))),
(b 157
(k 0x11329a832529141c4994d798f341833bac3fe16463cc9492359bad22c3196182cb578c16489f7d860a7c65c1ec2950d0b7de64d8f34acb49696fcd55e4a44f8917589178b2e0e3acbe97d1e6933ee6460afa256eb9192549e14949adb08a3c1eea41e9a910c15197d70d24606ae635432b725b48ccbce9b356186f21442b7494bac5f54d79b7c79bdd933125a3ef42272c30d3317095a2c3252daad4882095927f6d48b0c489befb948911239bbccad894cfdbefb9ab14a48a6bb46e92b76c3c498a39194d67afcb088f12357d5c62cac3490a24ce29f518850de2750b316498307178d5cb089d42a7d7ef31e248c94bc6c22c271077499893556bad864a44fcd4c514d7893260a533158596a5)
(b 142
(k 0x44459a231d1e6097576492d88d8479a365c622952763ae4643e7e1c475d25924b6224b636a511d88b14262a5578652fa5c65a851e65f5bea53167e286c52eb318d9431bea51e663687310a76f9698bb1623292a637cc99f8d73ce360d99bdc4b8a7ec32a652561598af79b24918b396c6d0a48cc6aa6c919679c6e634d)
(b 124
(k 0x4dc26e854c60e2765e4de1f4d23a1941ee6e9d15391c766215ac36289f26f3131456cb54b352d25c696a389ba969a26e9b326a659c61a9a1ccc42ae7b61b166b2903ec75ce44408a9cb8e04536536126b1d2529d4292125259f0221f3fb0cb487919a6b554a29452c3cd08a5569c3350698894b4896934311a3834c456e25ca592cbea35079a9591236152ca58afb1699a8a513e50cc6d5e633526369186a6b5461919acb1646585692c298b549b9192d29f7db1652f3)
(k 0x11b2524c66a31462ca656eb14a3166aed10f18b2f758bf196ed0a7628a5a4bad86122b32944757f0f7d92b3ee36888ed262eb24675cbd3f2463c475c8c53c3d4b0714a2fe631b1ae21f7142897c1d4afba687d186450fb0d2ebb88810fb7146de2851d641c51dd7ad3e92b08145d66fb1971b35b074891788b142fd8a5352b7886ec1c8bb15f645c2cc96bc6e25658afb2eb2b75a965213183c7456586c52d24752a528a72fcb72d2d962bec9497d8e871071c6a748ec1e6230cb78c310291569c2b332c9c8b3c3a0e5a4acc95872962967256a4e04a498d98a7448a52c552bae6ae7))))⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x60000280020000000000000000000000000000, 0x40000000000000000000000000000000028cb108400000000000000000000000000000) ∧
    ClosedState 279 (0x60000208000000000000000000000000000000, 0x40000000000000000000000000000020028ca182480000000000000000000000000000) ∧
    ClosedState 279 (0x6000020a000000000000000000000000000000, 0x40000000000000000000000000000000028ca180400000000000000000000000000000) ∧
    ClosedState 279 (0x60000200020080000000000000000000000000, 0x40000000000000000000000000000800028ca188480000000000000000000000000000) ∧
    ClosedState 279 (0x60010200480000000000000000000000000000, 0x40000000000000000000000000000000028cb100000000000000000000000000000000) ∧
    ClosedState 279 (0x80260000200000080000000000000000000000000, 0x40000000000000000000000000000000028ca908420004000000000000000000000000) :=
⟨(b 146
(b 175
worker0.1.2.2.2
worker1.1.1.2)
(b 136
(b 111
worker1.1.2.2.1
(b 83
worker1.2.2.1
(b 153
worker0.2.2.1
(b 160
worker3.2.1.2.2
(b 167
worker2.1.2.2.2
worker1.1.2.2.2)))))
(b 144
(b 166
worker3.2.2.2.1
worker2.1.2.2.1)
(b 142
worker0.2.1.1
(b 140
(b 111
worker0.2.1.2.2
worker3.1.2.2.1)
worker3.1.2.1))))),
(b 163
(b 112
(b 141
worker0.2.2.2.1
(b 161
worker1.2.2.2.1
worker2.1.2.1))
(b 130
worker0.2.1.2.1
(b 124
worker3.2.1.2.1
worker1.2.1.2.1)))
(b 103
(b 154
worker1.2.1.2.2
(b 142
worker2.2.2.1
worker1.1.2.1))
(b 91
worker3.1.2.2.2
(b 85
worker0.1.2.2.1
worker2.2.2.2.1)))),
(b 142
worker2.2.1.2.1
(b 132
(b 163
worker3.2.2.1
worker3.1.1.1)
(b 140
(b 154
worker0.2.2.2.2
worker0.1.1.2)
(b 134
worker0.1.2.1
(b 144
worker2.2.2.2.2
worker2.1.1.2))))),
(b 147
worker2.1.1.1
(b 159
worker3.2.2.2.2
(b 179
worker3.2.1.1
(b 167
worker0.1.1.1
worker2.2.1.1)))),
(b 92
worker1.1.1.1
(b 116
worker1.2.2.2.2
worker3.1.1.2)),
(b 136
worker2.2.1.2.2
worker1.2.1.1)⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.result

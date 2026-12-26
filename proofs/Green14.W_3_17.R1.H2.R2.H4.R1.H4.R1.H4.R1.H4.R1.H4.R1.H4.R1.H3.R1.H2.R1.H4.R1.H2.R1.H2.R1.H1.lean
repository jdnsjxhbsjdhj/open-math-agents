import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1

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

private def cellTable : Nat := 0x854220f02803f9f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d566b258ac15eae56aad54a953a9548a3512853e9d4e26d32954a2411e8e44a210e8542204fe7d3e1ecf4783b9d8ea73391c4e06f371b4d86b349a0ce653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1c0d86832180b0502410078381808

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
private theorem worker0 : ((((ClosedState 279 (0x20440100100008000000000000000000000000000, 0x40000000000000000000100401084010800d0802000001004000000000000000000000) ∧
ClosedState 279 (0x2000000440100100008000000000000000000000000000, 0x40000000000000000000100401084210800d0802000000000000000000000000000000)) ∧
(ClosedState 279 (0x100000440100100000000080000000000000000000000, 0x40000000000000000000000000084290800d0802008000000000000000000000000000) ∧
ClosedState 279 (0x20440100100000001000000000000000000000000, 0x40000000000000000000000000004010800d0882008000000000000000000000000000))) ∧
((ClosedState 279 (0x1440100180000000000000000000000000000000, 0x40000000000000000000000000004000800d0802004000000000000000000000000000) ∧
ClosedState 279 (0x8000440100100008000000000000000000000000000, 0x40000000000000000000100401004010800d0802000000000000000000000000000000)) ∧
(ClosedState 279 (0x440110100000000000000000000000000000000, 0x40000000000000000000000000004000800e8a8a000000000000000000000000000000) ∧
ClosedState 279 (0x20440100108000000004000000000000000000000, 0x40000000000000000000000000004010800d0802008001000000000000000000000000)))) ∧
(((ClosedState 279 (0x440100100000000000000000000000000000000, 0x40000000000000000000000021084210800d0802008000000000000000000000000000) ∧
ClosedState 279 (0x20440100180000001000000000000000000000000, 0x40000000000000000000000000004010800d0802008000000000000000000000000000)) ∧
(ClosedState 279 (0x1440100100000000000000000000000000000000, 0x40000000000000000000000000004000800d2882082080000000000000000000000000) ∧
ClosedState 279 (0x1440102100000000000000000000000000000000, 0x40000000000000000000000000004000800d0882000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000020440100100000000080000000000000000000000, 0x40000000000000000000000000004010800d0802008001004010000000000000000000) ∧
ClosedState 279 (0x2000000440100100000000000000000000000000000000, 0x40000000000000000000000001084210800d0802008001000000000000000000000000)) ∧
(ClosedState 279 (0x40000020440100100000000000200000000000000000000, 0x40000000000000000000000001004010800d0802008001084010000000000000000000) ∧
(ClosedState 279 (0x10000000020440100100000000000200000000000000000000, 0x40000000000000000000000401004010800d0802008001084010000000000000000000) ∧
ClosedState 279 (0x800440120102000000000000000000000000000000, 0x40000000000000000000000000004808808c0800000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 76
(b 216
(b 190
(k 0x10923c0af4b4799ecb44c55a4232d9eaf9425dafca70df838d3284bb0fd074885dc4c5742cff6182862683bdd090e184a566595d56a3)
(b 162
(b 188
(k 0x1fb212d455a4279c554b3c52d4e466a5aa299e78a72509b30712151b3e2592624d9ea7825b4cd90a11fd3d6f13)
(k 0x3f50743c25a5151927131da7f9b6798cd4a55312dbab06c7d1d410e16f9a6679765fd7e1630c752acb70b7c18965fb642456e49b3c96926678e6658f64b56e5fa86272b))
(b 148
(k 0x1272132c1a6b7658b6a599e25927234ec1a713b396e23d961b2b724ccb23cea069d9e26b728c93509f31b16e90926678a3b7cd3284cf858d929ca324e262ceb729c933350b3e6372b)
(b 155
(k 0x242d32268aa5a156df85cac34e167c9fa3ea5a8a99b2341c9ea6e90a5a7082d61f2134d2d3a9217c89ec4d0743cc33f5431b4ec27b0b8da769fa2a1bf0b19f1519f452dd1b95a0f09)
(b 127
(k 0x1294dd0b44c2172144d472b2dd3b4b46796e899134fcf942d415152d95c2433c8681946a9996708a2c252142ce15b91f2308f899f2849b2709421430f3e5094a4489f36d5184fe26b6d55414b56f1b)
(k 0x12195c0cfb4b425ae151652879f285c2423d1b719134253b40db26899ac9))))))
(b 236
(b 192
(b 127
(k 0x3f6125db142431981a5ca119e899223989fb3e12930f940c753f519a69e66ba1609355986e184a8c4fd55899fe509f2af849cfe12b7)
(b 162
(k 0x29a9fb0eb1c4cf10a6aadfe66849bad3f33627215142dd9a6d867b3642619e61c387364a144627150b7aecab21a2a9f82ad9ad5286b237d0b0b)
(b 190
(k 0x242bb3844b29c2d4a15194ec313b2fd1388a9250996ab02dc457ecf)
(k 0x1296cc2511484f942c3e5b28494266b242ae968d86daac7557e229f8752ace96c9112bce951d3f67c649f9f289a8a85850cfe36216cf8483c5be50d34cf2d622ed))))
(b 184
(b 198
(k 0x10f3f487a7e30cd37094313334cb39412eab8996a5099a5d9969f9cb21)
(k 0x34c2cf139f9930f4ed275841561fbf8ae226c3649db3d39452e224ecd93e4e54867e939213e4d3326cf19070d55a693a7e5096e2773f384ed49d0e6193b649cb09))
(b 200
(k 0x28e6f13464ff13773a4e484973fc570aee12de32439ae226f1464b0a329ea9e6bc85ef1105bcfda616e6c8e73f25cd745632888ad28e4f09)
(k 0x55a7f1d4a5070cd839faaf9ce7685db4ce789a332121624ccb2ee96b1c0d151461ef374a53d2de96a7ac711089c1d0b5243dd49386e71953d3d7d973a59932739509))))
(b 206
(b 174
(k 0x2ed6704eaf9af3f54c5d5972332459d0ea99ae6c9567298664c6c4b5b2b699e4fd4542dda8d8ab30c9315f32adc1275d32b3da72b)
(b 184
(k 0x1674dda6fd1c32b4549ba570b1fa1c2d389a7290c3c1e6b6c4da681a5a72a1693c75192d2909b2f90fd9089ebb556a5a4e8793944ced61895b9d6ea1)
(b 170
(k 0x65c64bb3ec4665a324d390ada78a8a85cace7)
(b 188
(k 0xf3028da7214552d958b69f99670a3293828a8c7d484cd34c9317e49b3c366e6c5942a2a42958fa66addef13095cb5be74895a8c932dda667c2c365be8999e5a82ba8cb74ac3dd0e95a4da70f)
(b 192
(k 0x6f8ab2dcc335acf8abec2af313adbe6d85b99ef7669d269c2d1d04b9099e5b926ba81a57396d5c1272dd6dbcb74853f049bad3196a7e8a8eb13e43877bacf13)
(k 0x89c86e696a961efad939aefb39ce54753f4553b))))))
(b 184
(k 0x5b5211e69e9fa2570390a6ed3444256df8998688a16659e27cb9c1e2db559868aa627e9e68392b4c53d4de42ed)
(b 192
(b 178
(k 0x3dd5f244c33b43fdce76a8cc53247ba9e619b64494a849dab7)
(k 0x63dfef71213ccc352cb77b9da69c2cf94ed1d0d933dce196cf244f330ce1365214ec6c9f6c7addef130b569830da627e256d90a7285c0ca09da67a5a6496e1c30b2dccf4b53f456bf09))
(k 0x43b2ca357d0327aa5992afa9e9bac657c0fc875ba5a64bdca33b4972eccf9d9af114c509))))))
(b 206
(b 46
(b 90
(b 184
(k 0x1b2c3484a143ca1942bb0ed7ea26e10965981c30bcbc4d6ed3)
(k 0x1c30b364a14fd2d4540b787b84ab284be1c31367a972325c1c34b8c9a62ed2b386870327e4797634d0f54d9f09038626b79189130d76a582a67f4851595a731342d9ef7))
(b 110
(k 0x48c91254fb047699c2559e31b2a4259c22ba8665869cf4ed12c34b245f3948739d1950e368f)
(b 114
(k 0x2ae36df488ed33d428711b246425a8963e86fc6cf7225e616b2b4259e97)
(b 104
k0
(b 118
(k 0x7f256798d3489be7da0607c5b1e4e155a1ca930c0ae2f12ccf91a067d8f316d3f4856735c284d6c3424cb466365da3c55a06618fd204a53acdb21e7ea12c38d99e97)
(b 122
(b 92
(k 0x8ea5a7e9ee8ca4f4310b67a7e969cf2b484295e6728ea6d85994d56286ab4b5871b)
(k 0x123212cc7491b285095d9e6449fca90a4c651530cf748527a1a960f6cf2acf352e4621343394ab0d352986c935e368f))
k0))))))
(b 66
(b 124
(k 0xc3a167da4c5cd26969965496a66c8c573944b68649a2a908cb7299b034ec1db3f4b65685843cac9769a1f09)
(b 117
(k 0x2b4970d33652a5a8899458224295194d330576a31fa8996a72a9c42d15a19f687a2690896c4d0f42d3f918812146b25d4321e4ba871d4fd2d1daa1c26368f)
(b 159
(k 0x42c1b2f789a1e9fa172334d1d25a95a7e53c0d3b113b399a49a3a9d9cb1b052b7d6a6c92662847a8d2d6994f09)
(k 0x3f4a73051325489ad4d934c525ce6994a729270308e628e2708faa5823a8d6a5692e4484bad4c51ecad0df2899aa34ed8246d3d3854b40d093dc9ca4669a42cb25d1e91))))
(b 56
(b 90
(k 0x6cb7cc32842dcbe3591ed30c592cbea1a067d869c4e36a5a56e11864492a5091e69a7eb1a96f7095bde428d94244d3740d1b61a12bb)
(b 110
(k 0x919f50911d4b0fa6995266c6c4acfa9199a7b9ec27e33918738cc4b1ec84d0e368f)
(k 0x67d0d1b2da3cb312c538699864b2451e678a65db1433c8e5a896298be54976bf2b45491e3a986509225995a6b0a96299e8994a439665699a7b)))
(b 90
(b 184
(k 0xae76adb13465434ec6187d17da68c9dafd1a6cd)
(k 0x256c5384f71092d86fadd4b919f616f137b97cc3a120fadf9199a81a9c22aa1a1a967091340e42bb0971ec6140e5691a1e85866c553f3c50bb6a72cf))
(b 98
(b 184
(k 0xf13f4d934cb50d350a9678982878fa1a6793f4b590a441f5be6c94e7098a608952d47d69a1ef30d6549025da267e96a9db0c2db0b6f99a40a5a9d9ca0a169c4dfa8c8b3c64bb34e12ab)
(b 112
(k 0x95a427b9ec5f40c57424424be2baac1edbe2b902c3)
(k 0xf7284e111c25de661a9d4b24681bc42447d52cf36f8f35a9fa244a1669870b0918593b49d2b8998681b9c0cd91b06adbdd2b05f7bced678983f90e2fa4edf15cb505f7bb361617d2b32e12ab)))
(b 78
(k 0x3cd2e4899e7d32c3dca11f4a7918ad224a12543e99aa795adcb318290902a58ea6199ebb)
(b 70
(k 0x1caab0df5596a62a1d4b30ccf18628952a72cc315678da1297)
(k 0x1764b33ca69716c7f1565d94e12c548fa55c6cbb4b99ec50a1679225485dc84c511cd93f825c6d09212cf4bafcad08ea190b11e5673834cbe5b29cf72a4cb38646a59f6b7))))))))
(b 66
(b 226
(b 124
(k 0x34ccb96a2a2529384a0e7ba43433ec0a72dbdd26af85dd7e1265849c76072b4ec24e869d98a1da2da4c9740d5f959ef11)
(b 117
(k 0xc932c9746ca52ec47a9cad18a5d94e9312d48606a9a967da6e9d842d6a9dd0ca5325133b45aa82a9a269dcace78885ac451d2233b3652d44ce542490ace69a3e36a3)
(b 89
(k 0x46dbe88b145f946b540c243116fa0665a267bb0440d2e888a9c454649a12d3)
(k 0x1bf0b3c5134c4ed3dc44d2b7d84ee6ea35254b8885ab4e0614ad534cd924e37214244752d4868628d0b44cf724e5672a6e8a8fd40cc13952d4550744cd98da76f3))))
(b 236
(b 184
(b 117
(k 0x7ec85394ed132869fa2614713505219ba77750979ba7695a7e4fe871d2864b9a709)
(b 159
(k 0x107b39d466a76899cb3f21e6f9c2909a69d8d38ea2b3708f69982669b309)
(k 0x12f0f2eccb0f137eb2216dfa195e43ceb3252b464e534c6fa767ea2737909d46296a73a864b93d384cb43cf942582226c509540a6ea324da691)))
(b 192
(k 0x1fadf224d93c5131465a98a90a44484ea8e9ee4fd5f85a2a4fe12f30652d54656832a8c975d9135ccb53954ec318781a1285869a267b92fa540ccd4ee22287034eccd44e7e1e2bf314bb29ebecf)
(b 178
(k 0x484cd39c33e3a11d7ea8e43434a5130876292673a867b850cf190cdd154251939d473b)
(k 0x4e5070bb6993f859ce2ed3f89c8452da68596a8e9826cac6a29e21774b37ce59fa2a0cf8aca4b534cd9514f13e43e4bb5aa1678c7687034ec4a616286cf314b5364d329e7f09))))
(b 124
(k 0x5498a5f94f232b4934ec38686959da6992334e5b09)
(b 117
(k 0xbb0e72b9a65aa3646d7684a8c7ba865a9ca0c9d2a707fbc52d42e4689a769fa12125091ad3f40e368f)
(b 89
(k 0xe714670a062cf1b42523659ee9fa3c732fc7f24cad)
(b 159
(k 0x15f5d94653cac23c9685a5a1968fafc8c6f87a4a9826c9a61a6b5224a74b4c1364eb1b11b5aa168aa5a5e91b4b5a709)
(k 0xa33dccb2ec5d9be7b9e26c844d0b9bbec39d465f95a49c8d674ed3f2ec87a267ec6c3f5ce6c96a78c0e4275)))))))
(b 98
k0
(b 216
(b 46
(b 88
(k 0x42e6efb4c4e74b53b055b853f94c24b744d273dc8399e2d855c250b3c503708fe15c7b34ca5224e72dd9612daf2307eb25c22d839b0c9162890974a559cc3394d76589fa84752accb3856f1b)
(k 0x2baec6b112509564a99e488fe733148d95a57c246568db2d03225763998a7b2fc2adce62942699662570967846cb6fd1cd03709ee39ca1424cf3dd7693))
(b 90
(k 0x959d50b3cd0950d3f52d0708f5dc972324429cb65d9c21cda71b13f34e4291a36959c3031ee8da12b7)
(b 88
(k 0x40c46cfa819525da12c541c7533d270758da0679a129399ecb073d9d3f8d825bde46b7)
(k 0xb546d0b3c46b364535f9125994e629a6509fcad2dc34cb75999e044bfdc26192d4e7309688f2346d6e40d1b4dcf757d275d8d67b))))
(b 184
(k 0x2450e5b1ac7b23c50d76488fd61a4c4391e3d96661b2c27edf43ace499e2958f6b7)
(b 192
(k 0x39d223fafc24303425135d9ec6b29c187132457653a12888d381a4c3fd1329d1d4250eb7)
(k 0x4850709323d29454cfa198b032dd53126948d64794e5b99e5f9cb0944c286bb49887385835ed635b8d711)))))))),
(b 96
(b 192
(b 137
(k 0xab39e268594e8cbf43b5c2558d9284a773becc11da7e8a129ce7254ab2d6161f49508b3ea9c7739cb52ac695241cd263ea8626f71ee4a94e509234658290876a8545485ceff)
(b 165
(k 0x4a4f92ad1d3fcb5284544f958a42428ca55b64ed)
(b 109
(k 0x973dc4bb6c7338cc312e7b87b9aec6738c325ced3ba8c186ff3a64e739c68c861bfdda3fce9365ee8b)
(k 0xcf1fe5e9c6759ce5792707599582f729cbd749e60fa34bdc573edb278c4c1a5b2b19820f6d953a16769127f9e273844ba4ed22cf3424f13e59e9d))))
(b 188
(b 162
(b 137
(k 0x27aff0fcbf29c293593e89347966ab09355a841f5faa4a0ed9146019c9cf54953ca65391e9f9e2c1)
(k 0x14975c4c3a61e72828582eb30e265e850bfced44d6adb3ccfd0e54fdf279a5a7e8c353d3d524309fa75a8626d9))
(k 0xed93d6d571b2fd4ed1324e9b9cea3b7c7f9e26f9da839863996e499e73f1e287889bf57a9b8f63fcf34ddcf170d647956459123d97a7694ed727a819f2839e61d9fa3b87f9f2d538ce93f59ecb))
(b 200
(k 0xe141cfd067c65276a9926b9d2ff36c7e97a7c8e93e59293c5ced1c27e855b0ceb365e693a32769bf09)
(b 144
k0
(b 178
k0
(b 164
(k 0xe310b709fa1bedb3b5ee9f9f271cbcff0cb7fa6270a3274959a49d60c1cf5beff3b52d364eb525ef271d67f9c67cb16899fa3acbd3647b224cf326b717)
(k 0xf727e7ba0e7fb7cfd3ccf93b4c33550938cd9)))))))
(b 86
(b 124
(b 164
(k 0x16b3d526e727044a76925a9d69692d769fa899cf2b)
(b 188
(k 0x688f22dbc4939f276a8476b0cad9f2769e279b843fcf96a9d67e9d2cb)
(b 192
(k 0x4b9a294be51d464e73aced42cf143c45da276bf42ee4e0e56ae0d2e739da1ce4ba74fd394cd12e2eff)
(k 0x3fcbb3f4e11d2344bb63ce17f9da7ed0c50e52839fa76c2421d2e12ef3364db38ce93343c5a2719b666be468bf68717))))
(b 110
(k 0x84b7cff3ed111b644c5ce3364c3246609da95a2e4a94273b2c8c9c6369dae1012d4e47d0c918bad6a7a7e8983bc5d290df36a9cd9474ff0a1384ee2e639b7d4f1395890b64f336cf13b4c133646f7)
(b 159
(b 162
(k 0x14306ca76272b23d2d394479a289982384796689d4b4a9345b323)
(k 0x4a64270a7f4312f3b56d1339c475c28ca0e789ce39e26879db1b3fc7fa8673a8e879866ba7e76c8c9d847b44e13c4c35a4c1366862eceb365cf17))
(b 117
(b 155
(k 0x2465dbfd133ece324428df6558da48a26a3a129da36df)
(k 0x12b42cf1095c4e224452130495a1bfd0948cfb20e5ad23345134b450d6a96b8c15685304dadf7fa1327143609d65aa4672a5a98a42789fa36ceb176969be7e9b275cae26f7))
(b 103
(b 173
(k 0x1ff2739cd1262e34647fbb4d937c45ec298a268c9daf13ec1494895ee9668cd3a52d395593c5aa688585ff436f9b2f7)
(b 187
(k 0x4f4f93dcf144c6a9e226ee7465be769eeff4243b5094ad133edbe919ee8b9b2fd)
(b 201
(k 0x1113a4fb36cf11be78bb4e30e98b9427188150cb33953748e2276bfcd91d2273112848f2cdbe68a466c874b051136626f7)
(k 0x1b713959f685bdc44d17445befd424749aa256fd465beff0ffb69826d96a78895bdd1b425beed38cd9))))
(b 89
(k 0x16ae938cdf3b4fd3dc3b5bea13c43ddd26f9da78b0417673c4dd66f85d9aaf9788fb769c721089bdcf95a9c676878a7ef737d374ed193b582242f73c513464df39ce33b57707)
(k 0x37c78a2e659ce76853c8dee47ad445df2d91ae8b9be37d3b7895b48d77445174ddeec10ade0e4e9b8889da75b34e3344155e2dfa1888bc4cd3b676bb)))))))
(b 76
(b 216
(b 162
(b 188
(k 0xbf2aca730cd92b43b4f33e546568f72f3845a91e539264b0a1899e27999a76adc11ae55f8f644ce93b4f93f4cd499965691ecf)
(k 0x67d040cf7eb35f689cbd073e4d1364e54dc94866924df89a2e799fe226eb3fe9219afd3febe769b24b5133f4d93accd3b54209d89b3cff4a53d3cdf32b))
(b 155
(k 0xab6f9d25abecf941d3b4dc509fa7c9c32349c7ea427095e9fa1e74a0f09)
(k 0x33d7eff121558f61ed9e25be4719e67ca765f95a38d6ec93ec4996e67851bf4f33e4ff2fc143137e9e27fade563fce33cceb354cd3e596e7)))
(b 192
(b 236
(b 162
(k 0x1d2fb3f437e32ed0cfacbfcf31d67ec74345fa7fa5ef90679e6d136cc3364a19b96e6f870a44b7284cf75875ac2b6d1d3d5254d53df313)
(k 0x15f7f9f3110e944df2789ff270cd67a42978fb7cc64f31d66c9fec91be84a3a50a6e7c9c6ed))
(b 206
(b 163
(k 0x74c649795679bdd6d39d273b4709da73adc1d36d4eda366ed22fcfe76a9ecf)
(k 0xb575b7ca49da4b4ab5a5d2c38b733dd71316e749b6a4a166f9c6156df76bed0f42424250b9dbe6c9124b9928c89330ddafd175689fa8e833d86e336612f3))
(b 226
(k 0x7c9fecf425214bc3e5b2719fec93ec19efd3ce52718c333dfe142b7244cf4bcf389b9c4bdf27eabe61a3a84bb40ffad32c2f55868bfd293b45271e4ec4d9e173366b2655b9e6f7)
(b 194
(k 0xfd55da33e54f46d3f1137b9e67c9c676dcd11)
(k 0x76d7c36cf7af87bd7ca33eeb249aac6da26919da71b0c3debef345c1fef758d3f32aae7da121f75944e9e8dadc3de2e9fa12acb163f83b4f789e3d594a523ab8ed3ee9e1fb293a4e325cff3b6becf)))))
(b 200
(k 0x4ddceff0b6a33837f9f25bc452f46d4748c4be268b889b659244abe739da8ca46fd49c20ecb30cd7c19fa6fa2f09)
(b 184
(k 0x1c25bd3c89a32769f23e51942537524d9558e33f4ed61870e5d6e1b2f9425e74713da3a0e79a6e979b28b96e9fdbc4f51943d09394bba38fd9ba4e1136ccf519424f94de7f83)
(b 188
(b 206
(k 0x119659c2f93b416f4f898a8c4cadc59da7999a316cf18b899beb732ca31f8fd2a249c4ced3cd0e37dcaf7)
(k 0xc523ca1292cf2dca4aae93b84afc5ced1da2dd493b716465cb3f087dde7eb2ab2c38d68fc87526be24ccf2acb532ca7394a3b1889ade9ef7))
(k 0x66bdd2745d494fc485ee186ed0a3ba59af73acf997a9e21d9751cad52448549c1a8e4f73))))))
(b 206
(b 159
(k 0x1e2d1162669b268c8d0f0d14b83e5b2fd3357a73c5ce33b433da2ad824d1ad143d2d33646769aaa1bdc65a2e4ba42599266b89746ced44d2d09d4b94e27cace761a1f09)
(b 124
(b 163
(k 0x10f40cfb45d0939d3b19a1d2812447f1e4b525cb1b687b2d4d221c931fc974ecaccb3941fd7e3d9262fc7b24d0b959caf7)
(k 0x12d43ced0cb285d2769e20eb49b34f1276566c9cf13394475e271c0c24dee5d9c617697c651749c7b285d2126cd30ca176bed09))
(b 110
(k 0x142bd385173c414373c8ccb424e16f853a1cd924e561c3138bbf4508a1958a18b9d23f4bd3b5c2fb1be3d889b7cd936ced3a54e7299a1787649844db3233ecbe45ce704f49c8ce53247b3ed1ef7)
(b 117
(k 0xa1c2cf74bd1744d234850f424fb05ecdceb3251789a7a689aa78a6290bf447a2684b8c28df649a16849faed)
(b 103
(b 46
(k 0x2fcb6df1fc7ea5cf92b4b33dc8f1be3b4db4b9d23586d9a51e71b2c3b5ee74a2e9092e3f5e2719f293)
(k 0x1193b444d2f74a16f732d17484e3424f1146ab996498fa60a42f90d1789da6c8a33dcad29c932ec971eeb345dbefd))
(b 194
(k 0x38c3b56671a3275becf144c3b4e76f96afd0cb89a1676926226e95dbdc709464998af9)
(k 0x1d27cad4df3b4f122471a267c9dabb07b769d64aa626a9e27c9c6a1206719da748cd7c8f978b0489a7e739c607b71becfd37d033b5761fa81b45e321)))))))
(b 216
(b 66
(b 124
(k 0x16d7a8f12370a7ea739cad2ec26e939189329c8f0ccf9978fe9fabef7)
(b 117
(k 0x7b9fea30cce10edafa9c932ec53926569465da2f490a75e9da5697709)
(k 0x32df2a4cf5372ec3e546a4bdd1742411f2f16d466ba2e659093dd764b07ba8cd791a2e182d546d1738eea1feb52eebe0d9a6c8d13344bb46ce37c825aece145e12f30a33048939cc5478fe4995a91)))
(b 98
k0
(b 56
(b 90
(k 0x186d9224ed0f35e96ee104b53bdc0fa5b53942e724440f068b8a12465ebb)
(b 78
(k 0x4895a23b84c522e9195acf050bee5e93a1281a4654a2e5687bc8d1b284ff4256e8f1174be868da06619e6bb)
(k 0x4b5d8f12ed9ebf224c517a3fa9ca1324b32b4b70cf70942628224852f5c24b2cd4e649cce70c56b96e0d6c333c386368badd272b9ee3b4b73dd17224f9425271ace72ec968f)))
(b 88
(b 110
(k 0x38e92fb42cf13b44b41cf33fc48c962da7ef7)
(k 0x912b4cf1cc40e36979da78a4684976c52ac5598a5d9ce7b83c5ef23424fb2ece767a4c19b3ec190267850e0cf330ccf39c214d63c8da3fa12ab2b8595ad291ac55204b13cc24edb50b3cf6cb))
(k 0x7f8dacce12dc5b1acc50374888e568a10f765a450312cad2a5767398a7b2fc257832b8384aed93b636156df738967b8fe1daa13c47f1e2858f2f739d9e25e6150d0946d173b4e112d7693)))))
(b 188
k0
(b 66
(b 236
(b 192
(k 0xf746cfb31453a126ca36f32ec1775f7da123acbb38cd98eb0c2da5e06a937ba7284abe4b996cf)
(b 184
(k 0xc178a8707424fd3e49f9e2f343c9fa6e84a86799dac3)
(k 0x8799a7b9be7ecbc1776b29dee7ca6e1daf73f4ff88894bce12a490730cbb334ff3e432e7e7f9f278b3e074320e4b9466b9c212ecf7c8c357612a4a7f3b)))
(b 124
(k 0x1c25d9e2659ff434dd2f3dcfb0fb769feafa127b9972b)
(k 0x287034dd17424f72127b9f681a2e1e27bad60e0bcf190a441ef173fd1d95a76f3081c2ced3fcfba1a2e4755f3eca745e569db0c1d6b5315229b91b799767e8fb3f4f33b5872f)))
(b 192
(k 0x5d8b6fb1acbf57cf7475171764998a56bcca70ad4994ec30f7239267387bb7d1353942b7)
(k 0xb9cbc8ba7f1b58ccf40d4f444b7424f71fe8ea0e689c694aee0bb79d7d7763e127d87cdf65e30c9341ccb196cf3fe0743)))))))))⟩,
⟨(b 167
(b 117
(b 137
(b 93
(k 0x151b3cb53d16e9ca16a2c8c4f48b55976a2c4cd1)
(k 0x4552d5153b13e5496e2dc8c45b4444626283139eaca749d683a1e8aa8a16eb53141faac83919a2310835992e3b98a53891b2dce295035d80eb515acf4e929539559a34f))
(b 153
(k 0x4b5518996a85a95232742a2a32a58252b4442c9aa2a6a39cbb80a5acd064c0d6a9aa46589a2459265f9427394ec7)
(b 149
(b 193
(k 0x26b552ceacada63cac28db663cf53105ab6ea24f50152d3398ace87ae299)
(k 0x262b544c4ad7678956af47c556429a84caed139895544d394c55f95c044cd6b0f091d456a789a660857a74cd15eb50b79a946815d8a78fc3148cc7265573d))
(b 135
(k 0x5acf44d58d5b6c27b8552d67a4cc5429f512a3351e56a8fc3cc716a9ab12cea7a2858e4ccb430755959555a67aaca62848732d51f4c98e31cd1969574ed4947c4c94e87d549594ecd2572d32e6b01)
(k 0x2833d1c4af68a9e409424ca5af1)))))
(b 153
(b 187
(b 125
(k 0x95abccec52eccd24c8b28cbf2d41675aafccd2c4c664a0c669765a99275)
(k 0x29e830bb578419956a91b6ce544cc937c1bf2344ca71893b47e6a09d749025f37cb5a79cac117644d35295123c97e5484d612bb7483cd3ce15f56acd))
(b 173
(k 0xd128a9198eb52850b14f42d6a212bb4c53d45e02cd37cf126a98a82a5a86a7a2e87a920895a99b453c50b91a32c1)
(b 110
(k 0xbb48d3537c47eea74a269ea466fb052d041c06cecd)
(k 0x1925897e8316ce137c4053a54889acc669669b3c4c72058273942649c22029b36c99149808c199942bf31c1d58e6d9821a936369124092eb313a63a9e6099ac95a8648f2b528c9b29ce137d3f3d))))
(b 137
(b 201
(k 0x8126465a06899a2226cb21c933a5613449b55abc16f232a96adb041c8d66579562ad6e5d9a2cd)
(k 0x2634b3342ab2d454e9669a2263036d96b2143c3454a2ccbb6693287c1c3373aba887dd507b4883b350f32811d4acb3369e3353226295a5b6743e26b7))
(b 149
(b 123
(k 0x5baec4d56e5d95695c0441a9655ab29594e599760abaee3284a8698a064283cb42056a4d97e55952639335994eb69b66095e2ac6319caf2dd773d)
(k 0x20e46c72fc4fa62c12dcab044e5a80adda65d96a7198e55a94d116a87a32af17e549825196623e71c043057e548b2598ce57cf41dab541cb6420969aca15fad53e464795651f4b44b5025aa8d6edb))
(b 157
(k 0x9d395a6a4a32af31c16aa14b56e4b5015f64216b218c84eabcc7394d12045d8de53d06689424b95e8bad67adb)
(b 135
(k 0x50a66a5a5a3aafc7322cc528c5917e5dadc18c755a98e5895e6998a2c8ced113e2dcbb27e6a0c29d57657c85a24ad3d28c7521e90a5612da8afcb33367a4ca0c90a7aaca5a8b8f25dadd6b01)
(k 0xcd1212bcbb66a930127cab4650f4b5150c9305216692d2a2669662e902469333d4860e4fa2a8cad44055e9694240932136bb2d4a12042a2bb83a429699a89abc8d9e8c187b44ed)))))))
(b 157
(b 135
(b 162
(b 125
(k 0x3aad4a34bc5919c9130cab)
(k 0xbf6caaa9ac8529585391466196214190d1d2f5a9826f890aee6b151215f9765b9194866a6fa52eb0bf27cab485ca17f219694b4849f5a9be4b5214e5494d52937d6f23))
(b 183
k0
(b 169
(k 0x12d4a5352643b5ce9aa532b129264c7245359e894c45555251d31d354b656c5056e572d90ac22fcbb2d67ad109ea7652eb)
(k 0x37d0b4a51d4b4eb1294e96b0f45415f214553a1534196848b14bb6f8abc7455cde96c856b3d))))
(b 153
(k 0x10f89a0e9ea6a13a48d24f7365138cb0529186b2a0e8ea462d6329aa7696a521415465696a3ac34662672b1cd1)
(b 183
(k 0x693ddaac12c4c724c85314e9)
(b 177
(k 0x344a4a2691b1cb53a4d52c441e92919d263bb46198a688a7c8e269cb4d15)
(k 0x83c8d132269e98ad33449694925a62a9291c4e56a7a867682474983bb50b9eb0d151ee20e50b0523858aca47072152b4a50b24d01769a2d5)))))
(b 169
(b 153
(b 143
(k 0x8358cbc6298250a1f2141d3d1366294a4f9aa63962e11518fa96292834a5519ea1e9585acf52b1d43ab5642bb)
(b 135
(k 0x16aa117e639225aac4d1040adcd143dd263962bb)
(k 0x12130c5d824612bb3864212b5da7b13a484d6cab7194a120e9085eadc7d2766abb94b3498a421225eb0d2941ca145d9a6a9630b176186b2a454941d0385a1e16b2f0a8aee5698a1e64b0c9f89962c7)))
(b 135
(b 174
(b 193
(k 0xa49a66faac5d9be65add0f13d37d5998b0c4756a639b230cbb37dd22fcbb2ac676895750e6b21)
(k 0x7734c9db2c484b16c96a4ba2e50a1ee337d352ec589766f92b4e53d4d58630c8f37d35335172faa3c7e42e7))
(b 195
(b 192
(k 0x5fad45d96a58a0c9924c6729c6397e9f0996f9b2ab0b56f9a694942748df4c8b7c45679aadc4bd5f51c7e8e9766895f4752d51ce9344ca16aed2c4e9345322ecb5638a4b9d63364d32ed4329e6ac3)
(b 197
(k 0x187510b19958711043a0cee4ca174b292b9a3e9da965bb9c1d2c3318a31b4b119cb750d32bb)
(k 0x58a64b530c633449135452dbe6ad253d1be9e84bad4c3969770f1d2454e93450e28832ba4d19e98e2c4c7345ab21)))
(b 125
(k 0x186ab0ea2c4c3959329e91ec508387986bf0a4b0e7230b394a67a1467531431d9aa8a4c8b2fe56878ada563398c4f57e63ac2949d5431ecaf0938fb5642bb)
(b 181
(k 0x90ad50f524b130cdf50d3504ca8cbb7684856aed1265bb7d6274a6a176b532d2f285c72b)
(b 118
(k 0x1495cc96a5e9aa5299a3f0f031909965d8e39a9429498f3d26437e162d5c6949394ca5a10eb730e6a484b138c37e17354a6b66389aadcab2d42d5625d9bf21058c76424890b9ab0ed32b)
(k 0xbb58430d769ab552926438d76969da94cf430cee53890ac5ce9c8b730c675da532b))))))
(b 143
(b 177
(k 0x27c396126297f672cd7d20c579625999c932a46597e529672d0933a9aabb)
(b 201
(k 0x9f65c24a109347aed350e569ae21c25d81ca1909261225da0e0732e922a3095266aaf2cc7085254650a42d119caf24576409ca59a12659a6cd)
(k 0x1dca795b14486a2baa6a4d9ce968cf0924cbb29295a2a849960eabb284cb909a6cd0754ac672ad768a99603bd9d56cb047d9d3955b8535284196815594258b222e8ea66c8612d5)))
(b 155
(b 177
(k 0x30daa6d3a55925ac74a430d76a5a6296b4d15)
(b 195
(k 0x65a94d55252131ce934c559be36a726aab27498e6989ed8d512ed1339e561ce9d194d32ed4531e92c3)
(k 0x23eab90c246fa2b2b42d130a3424b1909bed5242454e944d864c98e509ab3d1866a9be9581b6a2c34a4c7384d337cbb41e1349)))
(b 137
(k 0x89892b7989a2609ca59b4c14f2b85b0cab354256bb509565b98659856e0ebb155a3a6a68c85418484db04d32ac4ca0e349866883dcad22bb074c868e2cf854ad099aade62cd)
(k 0x205134b5a6a5098b4d4a89c3c2632d47d39345a65a9566092b555594d6162573143cc189b0caf2aa9aa6295a2659a2e24331425c213a89aecab619550b74093660967314e5a6cd))))))
(b 155
(b 174
k0
(b 162
(b 181
(k 0x12f5ac64c110f6fa62c3055cef214bd6a969bedb)
(b 188
(k 0x30d1141d4b1aa83a7b2158d0f0b53b9aa3e927450d990ada4ca8a6f8b587a0e6ad444f5b26a97b2d)
(k 0x2ee0e9ec8457a1e9ecb52b44d29087ad5b64850f61962558c36fa0e2431d4f4df44d1905ac64a53bcb5b331)))
(k 0x13d514c33a448586659768fa3216a61c852d87b142d5766991d619322ab214b4ab6fa2731095986db5aa26256c343dbe969c315)))
(b 153
(b 162
(b 175
(k 0x655db5455626c71869087e146d5949925fb34db22671a0e58b04df071c852f419868389ea5e8328ccd41cb1b288eafcb1324cd4896eb5)
(b 187
(k 0x2ec9484e9f4a55d9926a9225a97ecd365192c416a835f99a53a529a96e28cd11d4b15db6c224e9245822fd7b48d4f5a94e19cb31d4334f6d524435522bf24d76e3)
(k 0x13d83ad4db032afdc65d9631937d31335290bb608c12ddb6619631531c44d665da622fdb66881957f192edc653a525b99b2d)))
(b 170
(k 0x10f42c9f085b6dbe2169144d1927dc33d04bb7e1687a5a6ca328a86cc4d1919b0b70cbc2d6a28a86fcad3d5052d47616c3)
(b 187
(k 0x41cd144cd52457661b3448a6a749525ba3a949425f99a688df3449d2c576db0515882fd6a514ac750d16696ad55d992e3)
(k 0x11916a509c70f4ad514a4c74b4cd44c96b0c4c582df0e34667a5b98683a52bb))))
(b 149
(b 174
k0
(b 162
(k 0x12d44c4b58683866d16326da1e16abf3364260c8c27aa34b626639a66d9568eb4434e326198e6684656e619a2d32fcb5246c796a0e60cc490aae969426f9822ae94cbd3136d1317657c859b15)
(k 0x66b8d0747c555b696a569c9c694c3c26b6d66a1e62c6430d6a243196698a6f982689428592d43da731)))
(b 173
(k 0x25e9eb451f335154641263d8de2b8cebb6a9b29e8d5444cd32cc791ad2608a8ad4cd3056143c142cd5d99287c85a2f7)
(k 0x2fd9aa148c1d58a6a85d97f2120cc1295a24e52d364e53551552c2fcdb204e5689b2609626396654c849f8185fb443657f2d305397bc3cb5)))))))),
(b 115
(b 137
(b 183
(b 196
(k 0xb50fd234fd155649b4243661a84a6a929fe8a96cf110684b5c9ca025493f8a9e285)
(b 174
(k 0x13f6ca2b3b)
(b 108
(k 0x4d9069090b2347d273ec1adc24d8ad418a74b)
(k 0x42c8c3b1646f1026b2069b1fea514ea5bec4fd0b7590a8ad7d2713f42dd6449564d87e41889429e28393f26d4b6b95a7507fd2d3b0fdee9b885a2b59959ae2ace120c8929d0b39e3e51cff4561a8b))))
(b 135
(k 0x4e66a7b94a6ac3cab0a8a150161a8a92c4cf10a5bde569aa3e91c2c566569d9f691c544f4de7585457f3d42a970d)
(b 167
(b 153
(k 0x546272b4f53340d25484d525690a3e98a8a92c350909b868ea87a1327)
(k 0xe74342d4ea9ec3d2b4c50955427a8b86a128aa1eaf212878e2aa95244a94123a8d8ca67388a44a12101929153155a2ac3296137550fe1a84a466b90d4548930d0ad5))
(b 175
(k 0x5496a7512b9f9ae8fa628aa46c3284d509ec861a43e469f835916c325d2795bad09)
(k 0x1213ed0f2950135494a4a91ad21872555c2461a6243d3930ceb39cba3a884a53250959cf5945bad333e8b4c953d45426d4a73c1c9ca2a84b0c893c51a22a578ea8494b2511649e123ea6652b0d5713)))))
(b 186
(b 82
(b 103
(k 0xe6c33dc5b0e1249eead07361a84295d2619c6ff)
(b 175
(k 0xb10ea459423a4a1b1cad23175c79166b9434b)
(k 0x2a45521c732d458b54ed2f44ee0e8a952879fe30d015150708b6c8ea99ced1543c15b196ca526dc4471a32a90e35a9d66d9528abfec6651ae17a7a748852b4d72869622d9e3fce92166689)))
(b 142
(k 0x650de2da1ab72ad0b18c2995699a763a512868938ed3314d6b33ca74346cd8cca85a2c4edb27f9193654b14ce39fa168684e55eff19509284a73b456b655673)
(b 86
(k 0x13cfcab294891fe2ac6522586909bc0cb2b6789fb0d3b99a1a9739c508a147a2a1d912214a1b19cef714e2192e529aa76912d7)
(k 0x163619423a54e67cac202c3218c33b4a129cfc6196e50bdc9739cd7))))
(b 144
(b 188
(k 0xd5789433f30ca308f42942f72bcd7132579120a10de14af6db2c2a4f7c29b26a90d464f742a0c4f5fe909e22db4611990b54a11ff3d3ce7e232db354a53b5ae9b)
(k 0x20c26dfe12565b8cff464d799c24f14853749cf722a84820c9b71bfd09a79e250871bfd213dc839d850b6ceb9382dc84830c371bfcf12b2cb286670d))
(b 179
(b 135
(b 192
(k 0x22c832ad111ac75106a126c4598650a9cf91564c91232839bdc6550b3c75a2b331d6116c3264bd216a13e4d739936448bac8c8aa9b115cd33464cb63)
(k 0xb3ccd3749cd709965cfcab455110e9329368aa6e9fa16ff1328ca7688a1a30d3f19475264892ad3928646f7))
(b 149
(k 0xc39da1e7fc24f758d4f4dd154c54756c30dfe2a2c384a1e2c73975a2a98cac4e5094c6aa2c6ff42dd70d1218689cb0d217b942879e29397b23)
(k 0x32a2af743cad48485099a961295a428790ae13c48c845bcd213c646849f695899204f329536d72c425665ac845bdd334dd0d799e2212429cc8b2fca51f556c3)))
(b 109
(b 143
(k 0x1254c8818ca229ba629e95eff16650a16f74243ae4284a5652a2226c5325d3f22632e12229084f5172b48e164c62a929120ca812253f42e12c3)
(b 129
(k 0x6d45c642363261c247d42c4da16ac9f290bac3e50646a42589e64db5c22286a5691a666f1a91626c8b279334454b49d3b48c6f26d06ff)
(k 0x3861286bcd0f27e06da8b84ca46854b5d3658c64e7109619f20caeb42d112561328393c3d09455fee9)))
(b 88
(k 0x76a2a429d650b0c3548b5593650a7e43506ff21a9e86f8c94298a6e82a4eb3a7ef10d58891684b5c50a226ba027fa0ef7)
(b 82
(k 0x1070ff6d9430d35501414256d52da7a6b94a619ee8294311)
(k 0x399fe86a0e8488b1cd091ec5e67b84bf0ac9cdc2719ac21b2b6da7e22dee83890abcd9709ae5306f7f86cc25113fdc250901424ed355ae9b))))))))
(b 135
(b 124
(b 107
(k 0x28423ed9444ca50a1672a06832acf10fb47a567295e82a06cb)
(k 0xa17ba4f1352cfb4cd030ab899529184d4eaa94cdca6aa76bf47cad0429947d25489319425593520c973dd32202ab3b5aa12b2d42cab098c7e0265224ed202509326c9da21556195124bc4e56c3))
(b 103
(b 122
(k 0x80b0cd94cc44e1a8c9aa8091e79933152265ea32528fb2327aa58a5c35061cc691d4ee4794aa1)
(k 0x1b2f74ac8d20d132c496a0650a46788ed8aa16df0a1455064991e58af54b09c9cdee4ca2a80880a073f434976a9154b5313ec769ab0140d0b26680b7cabac646893999b250a46bd94e4cc4e56c3))
(b 117
(k 0x272a4a6296a2a95c7c8fc3d230658fc44456a2449e24c65a8fa570d056a665b051065093210b2b3e9621072b2cc63224cb13)
(k 0x2dcb10a97b91350a6665962bf47c0ea8f6b90a4b8f220a89a7e29bdd0f5091a226f735d1258888a3ed744d1532d232dca132936bd))))
(b 143
(b 109
(b 117
(b 99
(k 0x10684cb57f1dc7d28551077a8a165592ecf)
(k 0x2932d42c95a7e4b9fe9a9ee64a17311925592e3ea1a67c8455a2a92a4285bb4444ee478d647506858fa7b8a8c95414d4ff4850b2c884cd52142c9739cdeb1))
(b 142
(k 0x84906a51cc4cd0d58d1f7f9d61791296a1214b094c4835582b6233b4241ce1275a07334dd36c9)
(b 162
(k 0x4f4ee96c350b13f90a5a85c651129412b4586a0285a225bb24af)
(b 167
(k 0x1aa366673a22bf33c212a539d7e6f0c939ca55fcac42c773957e9747c7394a8ca22465232168ca951167853d4a75c351d14940c4499c7d9283)
(k 0x25cf3435193ac24ac91bcf3ca8fe52839e2a84b55192959e75cac9b)))))
(b 117
(b 103
(b 144
(k 0x84a630d4fd213b4f7)
(b 186
(k 0x1dc8323ce114c32a8c56a2d21084b859273a7e8292e52899325ee272d948515769cccf)
(k 0x19634b24e7294849927ba0a86886b85213dd1f3b42c4c6122892e52898cf54f415ee4491e0cb2a8ca429cd932d)))
(k 0x9739ca72248fa2a90a161954f485614153d969caa10b14ed1e0ef0d3ddca95a22112ad1f4b12948f33d058f884a94f7434c94f52b1b65ad9))
(k 0x519967292eab26ca929ccf2fc659011ec814ed1f679ce5f94e4dac4b708f9ccad44556879ee10555906179cef75f966424a548d9667872b3d314153b47d62d9)))
(b 133
(b 159
(b 103
(k 0xdf32d1f4ac4ad969090a4dc34e106f4acc36f9665a99e5e99225a89cad961927330d2b28d5f32dc309414a4a0e9da729ba3e9696680a0af7)
(b 99
(k 0xeb4644c60230c9322cb79f9d71f4dd333f5052567bc34cb35c8ca1a619fa106bf30ccb8987e9bc8526e1f23133619be65a8a25723575354a65a13b8fb0c9b32e7f09)
(k 0x24709187154a5194850508d2f4937b9c26ba126f96e659664052b48d1544d3312b39e92998cb0d43c892cc3b63e89a4698a5b0961a54a9)))
(b 155
(b 103
(k 0x19652c35092ccb533d2141d3d1027ba265a94a599265e9631912b849626fa4226e64c551148dee59bf444e1a9da3e84c144ed1a84a02828accc5058989ea3513484a57e96ac3)
(b 87
(k 0xfd839369e9aa82996bd2fcdf2c42434d40882ce515485fa47b0c4d84aaca7ea88fab5)
(b 99
(k 0x65cc435e5a73a7e91a12449374948430e6247a126a9be48d097ece48fa0a88a132912335ec64da5a849234267f19)
(k 0x272c3414b3464ad2fca1264b51f44a5fa829868f96a4d9be4c88abf49941632b1))))
(k 0x6191f494ed0919ee511f909eefd1928f9fa9995a1871f18652a0289c36621facb57d4f51d5b4ee12ab03b93632b5519a4a267283bafcfb4443ae26a4cad3b4153126695c254af9)))
(b 137
(b 103
(b 117
(k 0x86a16b4a0e1ef2b8990d84bccfd096c36624494a8a9fa858a8ccd0b4b569425018993d0fcd54c4e7294fd90bfc1fb3989a6280899bf62a4ca16455394fd2b48e12ed)
(b 114
(k 0x35cad2148d9310d9da02908a5919dc4e61a918eae727aac8e7404a5988a57ecccb1044c8e320ef2142d2b44e1a52895c350940666f3050bed7b4053b899312849986a2a0df3b4ae12ed)
(k 0x1de42899da50abca5)))
(k 0x284aca62a2a42b5109254891948d1f4755abcd0b04cad52a859965f942ed216424c33b4246f35fc2d6a789ce53942b1))
(b 129
(b 103
(b 167
(k 0x106409fabf25c0b66512c6b709465883f6224b41b24e513186883529924492e74839a8c81394833f50ac30fd99a462670d72a96cb)
(k 0x247851bd0926c2f4e15891a4ba4264890cad962131d4550d48cb4c8447e3a7ea1586f33c48aa421495ec45e28481cd7b3b7092e7290923d96f9))
(b 109
(b 107
(k 0x1330b484f3067cae16eb12b67be4bd095c26168c9e6544b71dd3f42ca37f9ae591197c88359d2128cb75d5fe738cf858eb48d0d39de66f0997697a9b)
(k 0x3acf2c335cbd036a5586919063ebb4ff10b6b91a08e96d5167a0cb728c9b7f9daa5))
(k 0x1fe61a9447cf94aa32859da659ae7891abd2dcbf08f799fa738f947c809f29da3e8f3c4425f2e53f441a3e7e8df0b67936b1)))
(k 0x42c83485510977e99208a4bbf461094c9216264a88f3f54a11f7fb2452e3e99bf51d4260aab)))))))⟩⟩,
⟨⟨(b 94
(b 159
(b 188
(k 0x242c77eabcc1364152c1669fa6cbd454b7c35d8e6c837b1e1e968ee0e6558d69fb35ea6fad487a5a2125b20c205664993e47c5e6627d0f9fa16bd)
(b 182
(k 0x1093fd2d2a4bd0ff5aa2649bc49d98ed933489889ccc817fa9a6c9625ebf426abb2d6122cdfe58a623b926df)
(b 170
(k 0x11986bfd2544d4153c8c9272f3142ee4296a4a89a164bcdd090fd9bccc0ecfd1cdfe102af62cac42eca9aa6ea0a4a789b22d4a94d50f3c4d9166bd9688f2f4b5335bf3f)
(k 0x2aa96aa29cbd676a1c65210b537d4f90a4a4867689a563665f0d))))
(b 103
(b 133
(k 0x38cf52f5012d4c709ec5d236397a7abf4df)
(b 169
(k 0x36ad4f136caf40cbd2a4fd37cf5098bfd92669bea4a0a579b67e9943d5924999a91)
(k 0x96a65fec9066cf5fee936ce33e4a12f432502579422851e549255a83bad4a94245b2859af537c3fe2e8194235e226f874c4521284a927c771acdf23e46fd)))
(b 96
(b 109
(k 0xf509eb05fe6923d214bd4b4ac0344f418de458fe358e6a1106772027e9f2789fe899117a9b6d7)
(k 0x7a9117ea1e6ca0259abce937c8ba1a848f189a1ea49d220285116ff235096fb040d31791a029f9025091e84880b6d2344d093f54b2da0abd))
(b 89
(k 0xbb109749ea404f544daeb537cc7284c524d0536cbd2c410974ad4a98081dcde40a32b52edea5eb3444cf18084e5831924c62c85ea48d091eb1324d174bdf219a96bd4d93c60aaf)
(b 82
(b 194
(k 0x3656a6fc3cf144d05081919925dbf42cd0a5e9b62f5266485dba5af01)
(k 0x205825daa47e895429fe45932398fd20542b335c324da4291610242bd59a4c9b61eac93b840c45aeb5142669fa10ab324ca12c4fd6f82859ac12ed526c8c9204cd36c39b5c45d03649dd6b21))
(k 0xf54059aa90dab336493234669b27e9beaf31c3655e7499a5d9627e859a14af1dca124cb16f86d3d52340ca13fc8b1dcdf1e56a3c437d76639830148ca12c41aebb36bf4e33e5052be5e75))))))
(b 118
(b 88
(b 117
(k 0xd22b12c1cdfe909c68292279abcc126497284b912d799d2609fa809e27fa4a09734cb60a90aa41272d42d521eb0b3ccd21e6a94a85ca5e26a5)
(k 0xa53d4a12a4e90a52a4b9749c68295e7c8a4a54db4853d2a5ea21b2d4ed1348de291052b44fd265626c9e205b8fac5030b69119d0d1cd5e26a919ea5ecb4f13fd1f43552f3))
(b 92
(b 117
(k 0xff404813f50f1724093a958b3ced473d61a7e8b927481284472ee072d0ff399e67e82554a7351deb1f11139976879225e9025094a13790a6696bd50f3c57313)
(k 0x12d4893a399b7213c5133f41de02818b2928da54a3e5c8226268fae53d49505235ea2e5037eaac242a97ea2653e1a84829552f53fd131ce3ef3))
(b 90
(b 74
(k 0x48ae417d22379e2c18774fcceaf14b8faae9faf6a98deab)
(k 0xa5c45334fcbb43444d21889e69ba129f976432441eaf34b4ab3294b48d09435023381771f6dc04f94e85735cab19c6f2edfb47156257013ce2654833bc54b4fcd938cbb4e8589dcd72a46f19dfb03))
(b 117
k0
(b 84
(k 0x274284b93c6961eadb3c4f94147ac4d5e913f452887c7cff3f50d57bcc4086da74bd2c4b91b42a1ad771587ec454b404fb101409fb1f434b605cc2e467da0a86d2c7aa02579dce6ab)
(k 0x294a94052110357a3e91))))))
(b 122
(b 96
(b 76
(k 0x813f47336c36de2b137c285fa4887fb6dbe87ae4399027a8f53e50943ca14062614313485057e87fc94f343d09364f13f5beaf)
(b 82
(k 0x1dcce469f8e686accc116c0e699305be4093a7e95664962ff0ab4b5fea6a169fa46a1)
(k 0x51cdf4b5213650145d3f3f437d4f4ecf186a2e95a067e9213ccf14fd0b204fd91dec1f55e549824297250d8c3c50291848dff0d405be879d34b)))
(b 108
(b 103
(k 0x1fc532846f1ea3f9be509acd94046703d61a91a12b590a0299a2c1be6b4050a202693a5173f445cd3337f9b21b4a950a0c213674be66a5a6e9f8b9434a152d0942e4673)
(b 159
(k 0x16a97a0c7b25c3d8d6b910a5cc3437ee6bd9fa6cc5c8597696c241577891ca55a81acd2835481acd2df44d0b3652b23)
(k 0x40cf9414286668ba128181b5fa5aa849d254bb0897f9fa5db7ceb211524048b1b4954290245c951fa90aa5fe2268942d1722e91aaea7a0648e165ee7f2125a7ecbd4283)))
(b 112
(k 0x6f99a6da143a59a25c8b484ab578106a981bcc751fcab52bfc969be6d82966a4cb7cb543cf5799d3090f3259e297a1e3f9d27e8b61faab1f5163fcf53a5213f4f6b9)
(k 0x733b9fa608f3424a920481a1a90a12435e6979dd6a05eb55297a6d83bbcca11015588e99a430945d2f578f54bc7e86b7a9d2ab43c1dd0252a1a82bcd7297))))
(b 90
(b 112
(b 89
(k 0xf511178a5a7ca04a53a441586809c674a742be2652a02df)
(b 117
(k 0x116f523cff31ce918e52bf4e31fe78a16829fa87a4243dc69d28a96a8eb1a1a95aae80a12242f54063e1fa8f9ea4b40e6e22d654e4b988888c0cfd4065f13)
(k 0x80accdf295210b358a7a4c9ae908df52a0cb92bc47c8f5892a5c93210158c7d135798e528952c4b312cb90973ea02a56fbcc11eaf3d4bd3498e40a426f94a1a2771b48131ce937ca580972ab)))
(b 108
(k 0x23e651ac3b4bec6999bf1752d5325c40d2f37d0d47c814b84cd5654bf52147c8137c414fdb1cbc678b8e69fa965f133194a9688809a26910a4397aa96f92a618d121c3f19c9717d0283)
(b 113
(k 0x3f432a593a5337d331cc09e5bbd885bcd0344cab3d50534a3c91)
(k 0x20a7d78a02af364810aa488ca6393a478529dc8f414fd5481fe89cccd2f10e280a12e9364e30e64bbd556c337ca58489d27ea2e1f358399e41f07a9ccaa748da974fcb12a4913b8b60e68b87d1eb9))))
(b 82
(b 108
(b 125
(b 81
(k 0xa8bf4c33c4f9294304b59e93250952588e3529f30f25e7ea27051338ba3e919134353254a0af3)
(k 0x45cfd40d114347330c041879cceaa123427a7337d325a880c4d0d44556444f348d4a8b080a1e6932a5a1fa6911734a3ef36f9f214a7cbccfd4452d5aa0aa9))
(b 97
(k 0x1eb0343c1fb217a9d2719f289a6225f934fd1717d2329cb4409be669f239a241cd866faac49c8691a3e8b8e70b)
(b 167
(b 137
(k 0xda8511f8994a8b2a47f0c189c5c7311943697030694a98323)
(k 0x66902e925422cd27ea068b97640aa50f1ea66a028784cd568b27ce6c3043e2e6d4b93e53c9f29517194ab07e4c902a588f23458799a552b5))
(k 0x17a6fbccd94a51338ce911361a7e85844af4ab29495a5bd4f1101549e21524aaedbe061d25eb0b465293c4e94bd1725a93a2e8f8ca39c3e7e4849f3f49943cdf19a5aaa4a52564685))))
(b 112
(b 132
(k 0x101489d27f8da7e9a245aac939e2819b67ca74f50db479fa80a0a242f5415027996aa9111749e6254a9205ea979f2a5)
(k 0x3fcf33451142d053c47d234f504cad5fe4e90acd10b749c679888c4d0f2a4f33f5a22050143cab0854b93a3aad5fec30297493f5bf31164ee7c8df2a4c31be8fa7e8b97c404ee753e5fea5))
(b 96
(b 117
(b 167
(k 0x4ead4733f444d6a7e8e73343cc1156304695aa2c6090a548e6a1)
(k 0x81885c7d0f7aa5e9a9e28bcfce93f50544c771277d9e67ea0a414a9294b57a888ba626d71527997a819c62f4a9294554cc89305eb23))
(b 113
(k 0x9fc047aa1e1d4f32e8853d4c113389bcc44d1af992816b237ca0697c3c78c4d022f71112d899f281c050b3cdb64453349e0ad7)
(k 0x7fba4a13d4b1098a95d222690b5dea799f2588f54954f47d554c53d3ccfd43dfe71ad5051be5a92e369627891f204df285524e90ac1)))
(k 0x7abcc618911a4ee7e8da508509ea69244619e2489b2950b68147aacc11fe4e9424090f30c4c87f9eb33529f27701fbd4779994268a052eb5))))
(b 112
(b 117
(k 0x80bed05245353f4f338cb2880d0d219695e879fa4063e60bfc4850f4b5fe79a56889fa8f91180c4ca3a6e84a56404cd23cc193890ae622172ab254c12a5412463ef5)
(b 159
(k 0x1216fc3425ab9478af9096660c5d013d52b06f9530143dfe86a264882e556b536c334d2af245ea10d59d2da31f)
(k 0x2d43d55e4ca0a1ea814857268a44db2cc52d724c9665783abd49137caf90868accaf20602ab)))
(b 76
k0
(b 64
k0
(b 108
(k 0x1094fc2f0cc17c5c9554d731cc5ce126f9a29752c27eb18bc338b8b55cd2e39a3ea594c225fe5c844d321dd4d1f0899cd1f5ca5c95618a5c7c16b0f426a65792b234dc974345aa666fc5de647)
(b 88
(k 0xab4fc8545c5b09fc24062690a5083d512a52d8a96bb04298551a53f294b691a5211f60bd50f3ccd93f4e96b956b9)
(k 0x246b525c5b35c226fd4b5866d9beb952c52ca96096a12edb3f4b55c93b45c17313bd8bc1cc334b2d58653))))))))))),
(b 184
(b 86
(b 127
(k 0x4b50f475e6914a4fd13d48a3a7e96e7994287bb42ede290b441c32da591e66a269d8cd35ce11cc8f44d0f4ecf19e8a1abb2d4ede62dd2d334a3bf642f5)
(b 133
(k 0x18753285213f47ea271708f529fa49e26e139472a3293889c9d5661b5c6185e909e63948f258a3a6f1350ce5c1a7697)
(b 103
(k 0x61a5cd13c49d9c278866a926d2953b93a32e9050c1d9a78bb4e7)
(k 0x24ea139ccd3441073eb3522719421e2e961a4279aeca7149295d2789da3c53b524cd3b60e9093b2a29da26e9276ed3d5865b9e6c1))))
(b 76
(b 127
(b 161
(k 0x15f4524cab344c30a996b84d928419a91a3a6e9da421e291484c3c18898e67e95c3f1fa9da1ccdb38ab244c344eb6a31fa9695b3f6ce5499aa0a76b7)
(k 0x2856efd384a943c15e769636952522619563ca5254bc52123a89b6411d90ced494b4e53f546d1))
(b 133
(k 0x83b5ce130d212acb712f2ddc24ba0e90963190f544de25898616cb73f6a64ba2ee704bb0d4a157134b4a97097e8b94244ca154ca92556ec9)
(b 97
(k 0x2ba8ccb061b8567518c324576ed3948729cbf29497324b71b6719864ba2e6599ae7)
(k 0xc9334a71e28c92e6ba4273992c50e948986789473c632122e97692e68aec3852735c9774986529e67aa32909ce6d9da1da96b6de2ab))))
(b 206
(b 46
(b 133
(k 0x509a66b9c28705b43a8672a2e56a4c7f0c540a425095661a5c30c9716d8a17d4339d6e8f)
(b 97
(k 0x5d9c269a45210fd7a9e274aac12e7b1ad8a1dabb49b0c3f5a6b7)
(k 0x3c5b6709c690b14245d674aec7d334d107b4a8c33c4fd498f13f4c34b861aa4bd3f4ed0b7549e6f1479a2d30fa7886b9e2cb24d1e2a64268869a4c6b2b48725dc2ab)))
(b 66
(b 117
(k 0x5760976a334c97364fd2b4a71493b4525e9921474940a3a3652e8f)
(k 0x192909cad92f4e92a4c1089b4d8a226d92f4e34794e60854bc5ca4ea7666bcc7881daa347bc47d25c9369a428a9c6749c2669d67ea44bb))
(b 56
(k 0x1b2a52758a2397e87284532ccad1aca7061b5ce12ec96438d665819b9ce112d175b8a68f0cb4793a96a264095a599766b8ae669ec11ec334db25098a1ead3465c2186ed34d2123d7693)
(b 144
(k 0xcb314a70ab4b9966082fbc5a6a3)
(b 123
(k 0x1ec2ec5f488d6a32b47f29cf338493)
(b 165
(k 0x69a8cc5244bb1264b946c30a324c6b6c9e2769a2748aeab)
(b 179
(k 0xf32acbd28449b0c6c9c23e98250a76365565d8a31aca724d8681182559a678869ab6931e2559a6a3618b3a8c7b24d4257)
(k 0x1f4a13c4d11aca72ac69b844b94670926b6b64142f1365465f99660cece9))))))))
(b 216
(b 46
(k 0x2ed426292a899ec9d2fcad1ccb70b65298a708e12ccbb699ce931225595a2ad264bce116cd33cc9140cbb628325b31739d6e1f2a930cbd2943b4d2529a664a85968f)
(b 103
k0
(b 66
(k 0x1b2609923e8fea32b4499a651aec2f4e6a712f28dae5d87565a2e708f128cc53852244c754bc6b425171469799681a2e35d25868f)
(k 0x5faec334ad7098a7b29c17ad7629a6659c2733942f453315b2698d32857670a4c1024b10ced6285dcbd8363ce11e661b2cad45cf62ed17498c7d9d2f45d6e359a28f))))
(b 103
k0
(b 66
(b 236
(k 0x25f136cc3ca731425d4662992a1bc429289bc50f364fd51926d31d2669fa72b2c30f46a1a423aaec619264392e1873750d1e5d99ae1)
(k 0x182f123d211d2bb29d1739c479fa899ca8bb642432d7aa265e889a44f3789fad3))
(k 0x8f6bb64a150ccb2ec78bb43c50ee70914399621cf55b966113a9adcbb499a2d3)))))))
(b 200
(b 182
(b 86
(k 0xa13c433e8e3c49154582226c152d56e920ea8952749568e8a8b0e2673b64d30f125d2750cd35d8e93c59e759b2d1)
(b 96
(k 0xbf1136c9a67ed4438e3ab1942773ac226d333ca1aa8bd3592ef105ec4cbf6c9b63ddc6ab)
(b 76
(k 0x55a2a68b8cf33f419f475d84bb3d11204a155ba4d322674956639a2f13ac34cbf56d2611350a048f5b95ad9)
(k 0x1ee689964baec485ee559962396e2dc7b18d1e35a4e6495b5b2fc4b8f6258c6438eb21d7e6c85f39c872ad6e569391b278d2d2118ceb4552747))))
(b 178
(b 96
(k 0x8cbc4a13652112d285fe1cc8b78a5c78956d704a696d378aa23ba5a5087ebd445ba5560eefd395b2f7)
(b 86
(k 0xf15bc4b5a6739db530cf749b2699ea971e269b0673868bc53d34d4d30cfd4b5566cbdc4852d3f4e9455073b716122e95bc13b44a33d686bb)
(k 0x19e9712e51aecd73dc0eaa378aa69099e7387a9d5767be0c529da64aa67383656eab4b4f12edee12f213c4ed314d918ad72dc286427c96e6cbdf0677)))
(b 174
(k 0x1d2ff13ed91dd5333c8eb4c34e4e6b9f28ca3a1af278aaac3fcd3ada8e8aaec79893d6dff2d)
(b 190
(k 0x2b4a30ed5b17650a0e789965f9d2147693c5567736474a3a689b2485e29681438344d76e928cf53660e8b083a85d296a3a58cf14b5b29f)
(k 0x1a71d06cc1e427744d6316e41e4256ac651a735b30489a8a909426092d28d21475b29f)))))
(b 204
(b 86
(b 182
(k 0x60ba5070cf52dd2759a28f122559d6799c668b34f11b2559e269bf46c9fa41cd1245e2859d6e5)
(b 178
(k 0x2a72d3b4c7a427892e96aa65dc1c579fa789ea0ab719865aff)
(k 0x42c969fb2102ee0ee9669d6909b2618c39699f2712774a2a1d6ff485153859a8e9a66c89cca5217e8e1474f552507097b7b1eb5bfe5b093c4e5)))
(b 206
(k 0x454eb4844e5d27a9d685a4e8f127749ea909420af5599e70ba4eb285218ab34f10f16ca0675a4ee50e985a7222ed98a8559ced990bf44be92658d97baa61678e9b3034553749dc23cd2f909e32d)
(b 66
(b 182
(k 0xbb24ca7394bf)
(k 0x4b5b32142c6ca2a859a612d90b65833c4bb42d1d7bcbc83a2a8ca3a6c9ce34d5b3665b090bb94a168a86cb84ff32e5a33de3030cd51abe206f53b50738e5a728fd2ec939792f484f13670711))
(b 216
(b 56
(k 0x4b4365817ba532f1217397670a2b091cb2740c2edfa3d99e728e132c934794f17)
(k 0x142fd3d9c24a93a2d98abb1acb70fe8485dba4d93c62e709f659a06932fc7308aa16f73865e62855b2cbb456124bd093864e5b82adc6e93acd93c62e8f))
(k 0x1769b9965f9268abec2de5296aeec7a2b090e15ba42afa5e62c44e50cb3865a88a1678a2b03)))))
(b 208
(b 182
(b 165
(k 0xbd67bc4a12ac2857aa891e142a5324ee2f556d904a4fa93789a2d3)
(k 0x284eb0af558b23e8ca409a2e90c93bb64bd39cd31763043b916ab255d2719e6509ce6997acd3c427ae36c8d12ac272bdaca4ed93244f916d3305e28ea16e5))
(b 178
(k 0xc138c8f34ced0ab305d2699425e9a2cd3647b813ea322def294852778a0697b94a0a429e87fbc4ed988d93c65efd)
(b 190
(k 0xe9559b2fb274f114756dee70cb43fe0e7a94290a5a5e9a275b3422dea689b2e5)
(k 0x3f529073bd4eb7e9c668c850f4747b9a6769ce659772d12d3f4f190a1e8ec0c1b319a4919908ed2ee1e4650f2ee0678874bc507534969c66da8aa692d78c850b176479b20d971d6d2996c3def2f))))
(b 164
(b 190
(k 0x2a6e941c32cf5b9a0e6ba27833acbf4b44552d4f5465fa4275d1c0c19e99ee93ad9a619b2186f53ad0789a5a8b0f74b5eaa49d67493a9f)
(b 194
(k 0x17b4e5452750b0157197bc55d2cd3ac153909dd396c9d25da16fd0509fb5b35cd354db2759db2d)
(k 0x89ce545484455d290a266c9217ed1c55aa285d6c3663287a0e8b9d6ad8b1a32d939d07a28fd85a3a3ac1a75b7a98e669a275aa25dbf6421eee334c9f3842955338cc790a2667a0ed93b65b37)))
(k 0x1fa84c0c051ca5a6f541def270d996a168ea12909ce20f13274cd10742516e51ce4e9b9453353d43d072746ca7a159469a30734cc929de28e9fa75a16e58b81fe0c116d3d6b4e573262353))))))⟩,
⟨(b 133
(b 117
(b 159
(b 179
(k 0x10f3d4fd12b46d26973ac95933514af849d660a3735212959564e9664b9730d1721272d20c9729c3ad3a4997e4295e8b95966f7)
(k 0x33d0d0a5969fa26a52cb4fd8190f86b1d1541448d2a98a0a60896a769fcd51f50e1243cf75c9fb072468da1247a1e8aa1a2430d405070db094556a425faf5))
(b 171
(k 0x6da4c4d3541caca3e1067d3c51e9cac52d02165b312b509525ea5897aab2b278a0e58ae4c71135ba0e2b26d2142f62f130978dbd55648855c5d114751b44d0940d8efd)
(k 0x45dee9ea3a5ca0281bf50d4250f2543de5686a122575543d314253d585ea8182853b7bd8527435011067b92680bf5314258e04491ee15e92efd12b7e99e53966f749d0d41d7313)))
(b 111
(b 142
(b 159
(k 0x126c781cb53b47cfd414f714a49966368c2829d64e8a34edef13)
(k 0x12b4f9e255865484b72aca17ea1a849d31340c25e6d749fa8198e5896e1d70d464f754c9f49e27050f789a428e87bc4d174f97a4488f4452308f5ec4d6ef9))
(b 157
(k 0x12986a06879faf3465312c428dee91a3281be411b3cc1d4611e68a8e76819fa8b963050af284b148d03498819e69741c4be7679a1af727d465b97b13)
(b 162
(k 0x1a25899f130519e4a18398e256ab54ccf58c28e56a145e26fd2428e84b93e90a7b2b89a2ef9242a080f32d52d471f4ed0d2d49d8398e24c4e94690cac734350f8997ef3)
(k 0x41c9333ceb40c16ad1a8a2699844e0e89498f6f33e44156e8992651a0655a42a10eb4f93a67a06b1))))
(b 114
(b 107
(k 0x8ca1ef9414466b2eb2ac232f776a1eb5)
(b 157
(k 0x232ed0f73b505285561d58e5ec4ceb3e48d13182a464688cc8ca13dd05639d6fd)
(k 0xbd4851343ce90bd31dfa87be5033acf52d4ed1114550541d274fdda759f28b8455da8d3aca15a851de72b285052bc87464eb8993b14a13b98c45474847954d4b55bb4f911150926c73adfaf7)))
(b 108
(b 119
(k 0x1e655a0cb5274892648d1ec1fa9183a1e81a269326d232b444d0f3a95a4693282841c8cf724d1b40dfaf14244047b84a32829360514d917194247b4149956883a06f34143392e418a31349b84b1)
(b 115
(k 0x46e2658c3d17113798d22270d759569fbdd092b447d0979a0a759ea14b234fd314550911b7aa127bbae26e1)
(k 0xe12950920cad254b1046a0c9b709627bbb411736bf5ee899620f14da75f287825cea46a6cab20c1956a89bdde6d1)))
(b 99
(b 107
(k 0x9d2f4c74149b2d4a324cb7)
(b 142
(k 0x21e7ebe5013d509344849ea3cd0f20d034155a5b83d512a8a428dc4d0d415d6c10ab5381ee5aad24c9b405e6c7)
(k 0x415565bbf5133a4eb026e1a60ad5e68295a7c99e5e83ce56ad639430f034626a36097a7694e4999e0a14faad8ef7)))
(k 0x44cf90f14d99eed414275f251926b1109409168791e7b962156f7226eb48cad38546c1))))))
(b 125
(b 159
(b 117
(b 90
(k 0x11f4545933ca523c71224b10fa67ac2449627791e7ebc444e2a789fa47e3a478653f5eaab)
(k 0xfa9d2acfd44ccf226a7886829fa77ab4b1132b323c8da1a809567ea467b94a0f75694ac13c47baae268b))
(b 108
(b 162
(k 0x2ed4380a2a5a95690c7c3051390a2a52ca32e56b0d)
(b 157
(k 0x7e9df3550d0148c2d67a43aae89906409730d)
(b 112
(k 0x50e3e84a5c42582908fa818f7351168fa9681a5f0123e87a26485729a88b849330d)
(k 0x40d451f4848da1ab53f5153e49b40460a4280ac4ab04ba6e128996750e1aa9a964189e9bcb120e4612e41b047d484b52ae3eff))))
(b 111
(k 0x44d12e711d7ba2a87b3c388b2558f74351f3f4fa4eaec8688e9596223f5123cf146cab4b8499d70d414c13e50f17ce75d88993b3b2acf923ec128a87a3a8aad5eea3)
(b 99
(k 0x404ab20a458459952e11f75bfc9d51b049b2bc43c8722d3f2ad1b1cd2e48418e1a7fa0284a5c794dad444832c0490a028490e9b33d6a9c8fa7c926b1)
(k 0xab01be429d4d99e117151b56a40bc48f43cb11211bd3a20286a75161f465404f92043f264ef424fd498f6bb)))))
(b 157
(b 111
(b 98
(k 0xa1c850523d0d2d4a191a1a49d5d96b071ee8996a739fa81a1a47a447ba0a869fe7c9ceab)
(k 0x39bdd2f1ae267fa0aad40d0d1f24a859205763e9fa224f7679562570d12f5d95686bdc0b7374b5eecf8991e93))
(b 117
(k 0x93893a2c934360aab080a87177ea1a27b017f8e683a1e46d171cc80bf527828b32acad49d013f49589b1c8f)
(k 0x11ab51433e642fd205313acb13fc4b4a13f53a49cf7435570513a25c9d24cf703aa6e5a55bf43f652678b3131074d957056391e5d92a58819f3563bf4b12047e9562ae0a3aa0e67a748f7c946af)))
(b 153
(b 163
(k 0x45ceabb90a748333c93094cbe26849fa4e9fea50a346e2691a122129367a2eb9)
(b 167
(k 0x20506459324e85f2ccad61b049b24ccf089b059e478e6a592651966588c161a944b96a33cc144ca52d64296986b9)
(k 0x7bb3cb32ed01046c9d015693a4ab0c5192a5a8a33047d25cb590966b92c4275291c49558852c4cb32c49d45c18d3a5caed8296c14fd)))
(b 167
(k 0x55cf4fd2741572d9098e6096aa533c13d96aad2eb91426089390649aa25c8e69729556c3)
(k 0x234ab61bd452a025d966c72e42ed42236a52cca3186bb6093617661ce52715ea8a1a93c85152f4a555c145d9564982ad3717528cf2ed72f9)))))
(b 149
(b 117
(b 167
(b 99
(k 0xb54851143c7128545202bb142ab30523095d4626879faa296a9a847eab138090123cfd2d5eb0b0da5a8759cc494a91e508aabd4fd1c4a144d572d)
(b 169
(k 0x25422c852a6a24a93a5d932c14b4f5)
(b 176
(k 0x12d4d4b942cf12d41d6b282a7a4b8aa9d52d4f626ab08b4e8e63d96a4b91ec1)
(k 0x12b5131c1d6569424ea2d2d3692a5d98f272e460896a136b47d273691131e6a8b93d544832acb98984994f11304b557dea97))))
(b 171
(k 0x7ec049d254f10da78942b93d5132163291e8490a5c890a0285a445d933354e9ea4050d46c428fa4ed4626c108b25e4e52a1aa6a265c97aab)
(b 175
(k 0x2571f2d4ef156fd075c7e5687a928ba6a54932849de12e8b0544e6eb214ab95c4d377ab0483ae4f1)
(k 0x11f4ae8e77898d1d3d526130148c2868e5a95691bf425e72559093ae1a5286d8093a838bd5c9e313))))
(b 115
(b 167
(k 0x112eb234991d6b51d64ea4a878ea50a0a2ae2642d6ab314289a9209f39c9c892dd0d75ae43acb543cca44d124c94244cf555976a5)
(b 142
(k 0x122b98f966579469ac15574ecf517a3aca13e52f4854a349129e8ae9431b3e57283c4cb5)
(k 0x10523cb547ceb4041960a4796a859ea58c9746d3f2e6270f13a44c915f8f61095bc4c6328ca15293257972bb)))
(b 165
(k 0x48448483528f6a4a62879da82a84b32e444852c8d425992e8596aff242559422848352972bb)
(k 0x5cbfca10af8094241c7cf94148290f48517425058095615f3d4b4b9415f2233214f45b2ecb91fcab7fa04203192e57620eaf7894225b19404b9285fe20c7f2860a9d090c1d5e3c63298a167f972b5))))
k0))),
(b 112
(b 186
(b 89
(b 127
(k 0x10944d2541519484a32d4ab)
(b 169
(k 0x10b465495153121655bb4af212164ed2bd268a8def314290b8d05)
(b 187
(k 0xfae74fcf71b460a04b52843f5ce369ee28aad0d)
(k 0x3ccb55248d38d5d46495284ab0a1769c695a1279cb44ad69768ab8c9ce67a865a4c1515e671c54264aab5a7e1d6e74349930d6b958791553f2ad6b285ef0b))))
(b 155
(k 0x20299060a158638852db7014c91a578ab50ab455ab2a5a0e609aa509f4d310740842503457995661883cd60269942b5)
(b 100
(k 0x404ab2051921490a2a80956af284349422f88ab6d013cd0d3eb0c2162a24d564692a1fe812bcab404f342c51254b234b54b5)
(b 78
(k 0x6ab0430cd268a54791c481182679430f371a966898683994c180a64d30a29f52a699fe30d4b0e23ea9669bcd078080fd26689f642af33e3ea96908265c701135211f59ea1)
(b 221
(b 109
(k 0x5ac35718eaf73450d2ac71b9c26602269a28c95632a426d156d3)
(k 0x1d5564099ed52840fd32265566b99e619025097c3dd2a509560b26d284d10de54d4b79a0e55a6602ad34c6d8e20af71c05112dccf4a942409a2619a669))
(b 105
k0
(k 0x4c9ee73ab437a84d3242485ce7f895c2d2d515217b8ab69888ced47485071c688a0f530a6cad2149a0a7fa6259d2e02142f739cab0ad619422534b38d053453142cff4c9570134c405c669ad72265)))))))
(b 176
(b 192
(k 0x24f35444b72ad4513260abef340451e8a3fc8130cdb24e02858ff88cf42056a489565fadf21)
(b 204
(k 0x1332d4c5494652525aa2a2a88bfc85a8a41e2a4460296a973517340956689aa404d14a8afa1493345779e94321)
(b 216
(k 0x997b9ff2d4d50742d13454f346c83a122926129caf9e8eb2706368a024095e48a4e5095620f271edab21)
(k 0x27ab3135b99ad2ce424ca4a50d1c09659cf549416e72744509090b55565798213d88b46ff3dd072c32137a1250ced1b))))
(b 174
(b 200
(k 0x1af1950c4f556679e68398648c0419d5e32b4c49eb67999e50e0e95bb4518fa0bca326582679f24a9a62b29ecd4ff54d074ad5e3b49141d427b)
(b 192
(k 0xc1619363a956498a1678ec4052d6196e142ed679d773)
(k 0x14579a1613daced5deb7351a7534653f49c49e8296a32558c7c9d35ac9a69491b4a51908f8da0288e3d539e83da84ab6789abb51937e0e26b2946d53465e743)))
(b 178
(k 0x7f8de8f11948716080995ff3d484f737a2a12d49bfd21456863dd434acd13b515b7ced97)
(b 184
(k 0x12b13585a563e9ed3b17c60c641563ba3861a3e7ea9a76ed48430daed3)
(b 190
(k 0xfd868aa272b46456e566aa8721264a1a7707143d69aa0fd472b6565985095b0b465074fc4863295c54b33aee6fb)
(k 0x8cc2c227737ba332134c76a0257e1669a322274701fade8f153aee69b93f15f7fa02a3a431503eadee61d95679a430b4ec15f212873a3fa024cc4def2b)))))))
(b 127
(b 110
(b 174
(k 0x2d447254ab23c11e2b9a4875494a5587ecb26cb3)
(b 167
(k 0x14f2867ba9626e57112bd3f0559be869f83baa6564453f9da6657c7ccb0ab4b5ee99a7a10ea92bd96809111954f95c3439cab23c9b4fd5e2668ca95253cd521d4810fd6b23)
(k 0x1eeab0878fa567b9f64ae2692a9e8ccfd0d4449ea56a7a321ef4f4fd2130e268fa361069acf52b11d213de222943ce7e95aa61723)))
(b 108
(k 0xf326c3f4950fd06799825794a4dbfd092a6329369f8a90bc952949b41a144ccd25295e4db5c9324699926ab)
(b 109
(k 0xd2a518c6f0d6379424090e246c33cc811940aa752b8833790eab7f82b91e12a3055d4d0e4183abfc83284de9fa6ccf)
(k 0x9ea84438de5192265aa4e933c54dfa8482ac8d09244a1519aec306b9e4a14d9963b98655926af))))
(b 103
(b 162
(b 187
(k 0x8c9d47f9068fbf515304af3cc511697f97e37a0e499a2d5)
(b 169
(k 0x13307354132b76f9871f34458de60c38595e96898fe53caca1)
(b 181
(k 0x1113f4d546424f197da9ea1a22304771fe57591db0726430d82f3)
(k 0x1a313093c1d5a49622499fa86a0b514c4ff28430e2650a0a839594ed5348d07889e72d09188a0e3c9524c98223e95ab531618fd5096b0b))))
(b 122
(k 0xa3a9f0d4fd3748c769ce80a4e4ad2186886a42d5919dc90a4e289ce52a02ff1da529327ea844050dc394a83aa60c36fd0d2346d3f09733203532f96709)
(b 137
(b 82
(k 0xe74cced50ca54042b56e93a86259010fd6673c7c9ea2a509a23a9330d)
(b 72
(k 0xef2b0b72fc7d3327a839665bc3490b1e958ee56aa64994311)
(k 0x83c254b2cc3ba1673893ab50139e2284d4d0d136568db394a53b94ea5a3f2b14388a7a90a1aa5a0e495372fd0e2fe7e8f861afc9b29d4b06d6d47e565b)))
(k 0x4861a98a96d52463694a0df1f266022d501294b39383f3461a8339ca12427f890ba46f17e1a304f35290936ce5809094950146d1f067c557e80926859011bd1142d5a53caddac3))))
(b 109
(b 162
(b 159
(k 0x418cb0d40448e8a90a027701bccb1f41cfc95cb4e715395a1b0b)
(k 0x1354952d5251546486a2261966132c3294b385d2c28a99405c69682b6964328617071c68c94b20cb3299fa46856c64a73ac75344fd329aa1d5193f4d52bc8ca94ee63d5f2961721))
(b 122
(k 0x11b5bc253f3cc772847f86a5b84e48b9d2122a84a967f8c1425014fd1346e7a14fa2c35094b51b79829d030d46e426d216194c33ce12305fe47a0290942a5)
(b 117
(k 0x9fc25c686a3679a2a90a026d03bafdc60cf95afe1632a927fa4280a948d90948d3144d15a8ad28088dc1d099f909085318d25093246cac754de16ed)
(k 0x40adce70e51be3e5984b6031f49d3f12b86a329b3ccda4fdce4452b4fd0b49c3ba5a85c7d4a83))))
(b 115
(b 162
(k 0xb329d3f11953966464a72ccb79f9324452b265193550da899429cad619522a63252853badaa52d3250817b0ca92849929e570b0759096ee7)
(b 132
(k 0x3b586ad29ca5216529e63cca1244af7693d8cc6c48a024c9425496614f5352994424835394c425be809074254a5653d3cdda9b)
(b 122
(k 0x4cc8ca929414ee7869462570b52bacaf1465494a9f95e83c251b10743922529cea1)
(b 137
(b 82
(k 0x1191158cc451342ced0c68c94b0d25285a331b)
(b 72
(k 0x2b50b2dce713d86a329596e9b)
(k 0x111485192170712d0914e739424da0e52a4e84841e371f4253d39c8f532dc5294e579865988cace96212ad2949b5bcfc19ce7296424da7a15a5926d6e14f0b14d872b)))
(k 0x1430b1bc9b15a4d8264de654fcbea79aa918da21a9b4fd0b52a0c2b46b4ad213295d20cf348636808ed455134067e7f854e47094f46f20d2113284a033f05698dda0bd4b2b85b0ce7)))))
(k 0x8a92254b2c65234831fa33922439327ba5657a845094a09a19c7d6e5395a4447d0db4a8fa8aa9cbf12d5f9b6809da8a9fe90a84a961b3cb3))))))⟩⟩⟩,
⟨⟨⟨(b 167
(b 169
(b 143
(b 123
(k 0xb322506b5304d304ccdec1419620ef831ed35195a6b71260cc832568ca7a6f21d6ecf)
(k 0x2ec8c95e409329ea42d32ac48576589426895e55992d51aa0ca96b3cbb42d2552a429e90264966b5042d3283325ca1768b578bb4fd3511941d454ac1))
(b 153
(k 0x7b58946bb2149d30c7998a6199e4991670b44e90a77083d995765096a62b1c51986539ca5793e6b97658b042cd065b9c2588ad678e128d6b30c67ac54ecd)
(b 137
(k 0x6098a3f9a6559ab59334306aa9899a556424753179a768c8a54c4814ed513ceb214ac12acb530c1dd4a6aaecc5a5a8c28d6a5da5a619828898ad1)
(b 149
(k 0x30d593146324c7b45c6696a6299eac9fcb7131529862d6832ad9aa3)
(k 0x162ab1745599a58bdc9330c4ce329fa4a9ea4298a6a54d6b5653596b4cc10e55a98261976166b52c4d3324cf08b32aecc1a598ad1)))))
(b 127
(b 137
(k 0x14a43a0c5f28cb51e690aecc127c40aaa0be3ba9546334a591adcc5)
(b 149
(k 0x126435dccd45c4599e7f083669866798b232dc25a815b99e2132d4fc7742d0f2858655b8c0cab72acc348d4b9689097d339e982508a530e1ea3)
(k 0x28c4b4f35d9c6709266294655b44b719e42d4158586c0a5a14ab522ca32ddb60a55ab3c8f384c14b5e70f156908a8a94cd3852196a1e589a2fd)))
(b 187
(b 125
(k 0x22ef710d3549d4324ce13142956a55acaa30df5596a6d99a63982678b533d4a8b0d55d9827b)
(b 143
(k 0x49453cfac350d1913f669866299e50956e90896098a6797632bac33eca5d85bd3d56498f6d5)
(k 0x86558fe5aba4d51552acda3d92edf25a5db6c45cb7334c1384c524c7b75ac427ac136dd212ec1314a72acb56f87d2acc3334c9285aaa3081334d575a76839fa6398735)))
(b 175
(b 143
(k 0x4f420d9e509c24b98a5dbad0f1315353d6097692a5a87b0cab10732849d0d9e7094266b54c9)
(k 0xcf2eca3314b705b906b5a1b34c330419546638fe6a99ee913d6097661875ac52367b6c156a36198a30ca36096e66a46df))
(b 193
(b 103
(k 0xeadf494fd4c5193cce3051b0cc724cb749cea64a321269732662d5143419ee5b9193dd4668992cd)
(k 0xdb119989e6106c728cd13a90a2dc3ddd2759b6833459a1c659a0c9f384a308371adcc552992b509ea0ca32dd6a1b683344c738cb75d94e116b530c63a4cc52dd9e95))
(b 211
(b 115
(k 0x102af43c6d98652ba4d11868795e52b7c464e121868a246548d165398a2956e0cb3323cbb17d46eb)
(k 0x4198eeb37cab33ce32dc9f3f4e90ea7996e6792e519024fb6cc906dc3d1a459024394e4f8832ed4614ae35b992d5))
(k 0x19a813450f36c4494a64956e931e9994628d765b89f22ca72ecc514ab721e7eeb)))))))
(b 159
(b 169
(b 182
(b 90
(k 0xb153bac296cd6faace312163b64d10c3689b27199acf1196f98e8ea129a9a2d3)
(b 82
(k 0x30cad364cd354e30c7528e16697a599b261bac242c35d90e0879fd2d6666a66d1)
(k 0x143b1bad3b2b54b0e32ecc38495a334c32edd633c04e636194b598de57aece7335a28b09accd53969c658a0e335d6b7)))
(b 173
(k 0x325b2a5b84c1344cd0ca6694a608f20eb5158531254cd3566af726a116c1274ab6899ac3)
(b 191
(k 0xbb0bbb296290afaeb43cd937c3ad3f95c655312137e8666cb470a5e62890acd765185da8cc54fd622acbb315bf4b)
(k 0x2d4c11e4b1384c51a2bb1866a976709ee0a35dd2cc56f9312d298d4cf74253f69a6b1d))))
(b 175
(b 188
(k 0xab2c4df3154543c8f0a2cfd867e9bed30d52a9a69f98a55b84c1)
(k 0x30cfd2c53d12690b7c4fe8660a327396aeb06aa55d66193f699460fb41385be1d6e133d4d515693154b58c743dd7663982669c307))
(b 173
(b 133
(k 0x24c07559b1ca549bdd092b4c1314628a5314c9a88ee1271b304651dcc59a9eee1)
(k 0x2ddeeeb46c21ea568d15172ac3856a126956198a5d98f2d03acc345906e39f861cfda2518849c6c3334af3868ac1))
(b 174
(b 193
(k 0x286bb34ccf56d333658f43d3f38469a1e9a98a5196e6f97a73c8ca8a8ec5a7e5dd354fd6f5666626b33546b717)
(k 0x2835169c3c29f1d365a73f3acfd55d290a9ad5ce12b49aa67ea3ad337ce191a7e8ca534546c54e1e176e750d53759c66c85dbacfd325475455339e2e69a3321))
(k 0x68a6691b4cb50ab91cb489022db25b982708d92d4c1a2c8dee99812b616055191a52f796ad252ce390c3d1b)))))
(b 169
(b 143
(b 187
(k 0x4a6967dc3c709a623d765898eaf19e5d9d65a9266cb54678eb24dc2739ee21693699a2608b15095acd)
(b 211
(k 0x1668327cb7364ab0c75296657aec354a5329b25790a106b566b84426329298a75895bae5eb1)
(b 191
(k 0x19561214bb34c1c2eb639a66296ea51ca8795e758eab1087ab54a4c95e5db0441884adda67396224d9e72a0ecd)
(k 0xeb43cd33853d4ac24e96a19d6958cd9ec5c4298a304bb75a0e8482dc836996a60977179fc6535))))
(b 175
(k 0x9eb36cac719e6a96e629772930433696619830729669a5e9498252cb70e55594253ca4c32b59a98b7c63a1e6798a5e94270956608c152c91619bee9)
(b 183
(k 0x15941bdc94c3c33d06b141d8eeb028ad59a6297a6ca2e87ba40d759a623ba12ab2b53f6697a6c96a5d98adf0775b95697a42629fa22f0912bb1a43311213fb5c5bcfdd2d3)
(b 187
(k 0x4d5690fd48a8e35dd2519a2ab41c2c54e559aa74ca45568e55a9662a0ec7364335d2ba986559fa0fdaba569e986e996976d3)
(k 0xa53ec644d93b99a8893f4ad5396ba5351315b9fa96a7a679568885899e162a7285c2eb34cd741cab0b7a58ee569ce53b7d9b29)))))
(b 165
(b 127
(k 0x16e91b34d125ca3484af2eca51f4c527c20e5e5ba7a6199e2dcc34bd4b33e622847f28d0931642e9)
(k 0x4b5ee8cc84908c29be849ab2155942cd294eb2c443ceb2c5213558e5287ba84b545ce76698655870a2e91b34c56fc2cd1))
(b 174
k0
(b 173
(b 143
(k 0x13f61c85512acb53649694266abaa89c2a2866c64a53acd52856a345b20ebb99d5190a15db54c9909614f4990b79fa42eb21cc928582f7)
(k 0x24cc790bdd2925ce130ca13050b0a533616216c760bacd1))
(b 164
(k 0x1833f4643deb2649828cc842de7e8c81d275b9b6e4296a52eb06cd067e8d91ea2a329994213f40b4c1aaa168a5240b9c60976f746642e3)
(k 0x5bcec54646464db364c125f2158dd213f6cd042973fa0b04a1081a5c85c70f0bb6a820d829099a619265bc5ce133c67a866a9be61c7433d9a6a9765bca5d70b)))))))),
(b 174
(b 196
(b 193
(k 0x166f34141953f4ad6e6599e59a9447d92679962aaa544d053cd1934966af077408caac8d68989a1e665449057e91ec3)
(b 202
(k 0x89bcc8fa270f16ab4aaa6fa3e89c946c9825a99e5e966a392665c643b5418fa26c3)
(b 211
(k 0x3cd6735ccb2da61cecb3112929d259832a24c161c4c59e26aa99efd040b874261a561f8ee4b9ae43d132ac7735d234ad25b6966b5)
(b 229
(k 0xe161c4d2343d5538cfd495290c15aa26a4c64b38c324c8b28dc24788f65aac2ad86659be1e4cb3b56e5a9dc89a92378dfb3a822ef19709fa6ba569b)
(k 0xaac94f344d1935c9e97ae14ac1cd6a1be89a94af23d6e589665e9fb670c3bd8825746d70aae3f596819be799673249b1bd2b25cb52f4cf0b5579868985de73117e912e11be7eb2f32ab)))))
(b 192
(b 124
(k 0x25afd65abc194862ad1685b0cb5)
(k 0x7eb2cbd3cc2765345946c307332cd2649821aef95a8892acfd1acb5618bc15b96b2d5e589525296a14aa1205012033f0f9929e69e9c64aa03575ba4e0cb3d3b4fd2d43652670c4d8677))
(b 200
(b 117
(k 0x38527225751dc33c8f55ce5350e193d45012265558392a3a79cfc27b51abac28291379a832d)
(k 0x182af0b5a896e0b65e9822f3853655decc90a8adcbd4b4ab294b6126bd9f8ab708b5305ae8f0434d8c99bd0106cc652521cfd6e5592e770aa5e8f658982cf))
(k 0x52501515351c247c7c17830e82ab47861d04ee4dc9c384cb478a3b0ccb3bcb4187474d55747830de68f1dc60926cf26c28f1355d864d99f7b3781de26679fa9aabcb323d960d6c36bc8d3f))))
(b 188
(b 165
(k 0x99954af12122465579395595296a16cb1212961e0da8939e2696a16b735c296ed4ccf34191e4d99ebd10a25a5533c852ae4232a16528774cc484774ccaaab42e26c3)
(b 183
(k 0x11258b2c4d8b237cfa43db244d1e85a42b7049d2cf34799e3ce26bd1137f97a48885549b2c123e3b902418d25987e1d5aeb5)
(b 201
(b 179
(k 0x112bd28cb53cc952ac365333296a6099e478eec30da9299e5a9826197aaf)
(k 0x12d2ccbd304b523e90a5a95abd330c39091e6fc0c256af5b9826ba4a5991f23d862a2af4856b1109fa3d7a6f966548a0b05215a9870f))
(b 192
(k 0x284364a16d9dc1dd972139c5796acf2f443d6e5a95e5ea0692d2c4b55e549565898244d7a52c2d5abcc1ce1640a2245a429d91133d6a3053f55d115ed21284329de26c3)
(b 84
(k 0x5261ab747c609fe89c953742d2105a9262690a7e8ea166bbcc60847bdd4b5ba426787723d96419ae16d6b0f)
(k 0x60b0d0d2bd034452114b5b9829099f0f0f75b9866097a81a5af324a8895e7fa0685a42434ff42d55495e6284bd2bcb7182df48452e4a7fae67b9066bad61e75))))))
(b 132
(b 186
(k 0x464cb3b28c4f4862d8e6179465491659a0cfb0c3969828f12b20c93619dc1076b39b4abb92651916909554fd2d61ccc2d8e616a47a02c3519821951617ad290c7f1cca322ca5325074b)
(b 178
(b 208
(k 0xf147af4af2cd0b324b13049b2a25191e08d8caf4a31fd0614b6d20d4130536b5)
(k 0x186b526c5e98649936af889b06bd399476315e7e820506bd26ca99e92651a425452d58d873b0c18ca92075b2ad52d44e7a519fa2569dc4c9ecb4fd2258733))
(k 0x12152d2d40c53e5aa4a1f333f45e9fa42c4b64285a325e9f30326d6a89cad3b)))
(b 167
(b 176
(b 117
(k 0x11f585334150f0734a8aa4296a6095640cf42d4c11ccab41d3c3056a55af64cd2d3b9cf2b)
(k 0xa1294b103a9cd425484d8eea515552a5aa140adc2951274952c108f9bf6339c32cb56e47d825992d1dd512acf165abc21e753cd9210733505354852d47d2b43d2752966b5))
(b 186
(b 196
(k 0x65093d29172b28cb74b42d6c65b8ee2d55696b845a61e9dcfd77)
(k 0x31f6338d19505114b46196a39b3c8cb4e4667e609195553fb1a233b03a87d8f16c8f5b91605750adc8b14cb37b99e19260e3c751828b28d1d2cd06116b52a4ab2c450add1d2cdc34b))
(b 178
(b 200
(k 0x4e55ec13f4b10afbd9fa7b91e95adccf041d8cab5295e7ea7ab512da7a7a9ba56c3)
(k 0x40c650f55c7ba3afd23c44e0a5a80f36552ad6326da1e2ceb720ccf52dfb3308561a2658992608a54f4fd43d6b2b))
(k 0xb50b58c9873b32c295fa2dcc133e320eeaf28cb12dcb589cacb312d9f9ce294c34144f59261bf50f37e668c858986fd37c19ea541ad65703))))
(b 202
(b 170
(k 0xbd30c30e432d2d4df1865acad19)
(b 186
(k 0x1872b0755e9666096a30cbd878fa54a168346444d869ea16429668b086428878e689a84ee3e90e1791e85a32b70bd2dd199588c9dc8f52cb12cccf226768cac38083badc7323ca533e1e93)
(k 0x90cecb595c040693badd4720c8b304cf2d6571343c959251256d8772848b61cac6321e26858a114f216571352d7337e1efb)))
(b 97
(b 216
(b 192
(k 0xdb0e7909b70d4a5033f41ce425ac3cf916e6196b0b03bb2d92609163997a22d865a96f13)
(k 0x485964dbec41a0a7092581a5b3351c64c9d3b082d2cc99390b39e42898a52bcdb2f4c396c342969691eb739c5316c737b916105a3d2d0d42dc216ac933cc31cea5bf47d4cd071f))
(b 192
(k 0x25a80a1a92bb52902ad258692c84f91867ec3c3b96e6199e609627396b13)
(k 0x43d973352d273dd3b1219d96a969cea5c4490a1e6d9134864a61873c85252d67b0d0c1addee234c3415c273882b24c341c7c99a9696a161873315ce788a06fd)))
(k 0x4ae667ba3eaf2cccf1fa558af2acfd214839991e59b0c75)))))))⟩,
⟨(b 112
(b 137
(b 159
(b 169
(b 186
(k 0x30c9d0f649a32b10995b922589663fd46cd25a2a5fe9fa62a520e849fea5a6295)
(k 0x2ab63475214b451a5a8ccac83a334310a5197e3d9666883bac4a5255274b09d7f96297824d634b2a5a24ac340a34ac74db4c436ca56695240927294668709))
(k 0x23e7d43c8f0abca6869fc2417b4b8e84e5a2b12561aa2a26f10c384a067889ad0cfd3fd2d4fd2f40d3747d4b4652b43d1226b093c5692e42256254973554661b21))
(b 135
(b 169
(k 0x5947b0695893a4c94a263114351547d2a8314266a32aa89b1656321032a4d623d97a4e91f1b5090f69522d32284931f4969dd192554ab70ca7faa29092a15a651f423a6951966952de72c3)
(k 0x4365a952854b4f4e904292a66aa251b0e2a5b94224f1544d032070d46642ff1277fa224850d2249716606f1))
(b 123
(b 169
(b 183
(k 0xdab72444553a4c9fa7d1d4b316690a969794a89)
(k 0x12b4bc6d14997a3f394b5274c44d92a59986529420b277254892853b212923a9425994a44531265155b91150c07d256ee51d2687090fab28f71f83ca4426429fa969896e1464ac1cb78fa4eff))
(k 0x3fe525b98650cb4113072c9229bad297986524814dcc347a221378cc1cc33e9431512952a1a748a57fa327e894bf51544c1fd3a52bfca12551321))
(k 0x21b213abc4a130c2327d285073a92a6181b49561c05452840fe89495076a92a9ba627ea3250c854aff))))
(b 123
(b 169
(b 135
(b 117
(k 0x11e654e4631dc4ae267d98e68a1a7f86d1f4a12b4659aa2c4d45f4a91240942a3)
(k 0x11f96bcd3d11f3da5242a2a8996297936af48489059425152266a6590a6baf4a5a2295a1a08156cacff1478cc256e97ba425e954191657b44a1))
(b 97
k0
(b 149
(k 0x112a5254bd26427502a4a5e4854952966832bc4ad5a90a92103498495f7fadc899f686a5688a125252b4fe329112193a2695a22c3)
(k 0x1071fe9ea0e85a42f52bc893444d5325790d1639aa971f4ad2f40da24abccfd))))
(b 97
(k 0x7a8ea6192f4347517c91224c38394ae33f4db)
(b 163
(k 0x1f57ab73ccff22445e0ed1484913f48a97a213073fd4ad5)
(b 187
(k 0x2b48a9127fa0ed5294db0814889ba450d111434be2de1263a052a20cb7294af24512e9)
(b 181
(k 0x3d44bd07489fe1227b5bba44d5aaf330d0b08f41d45749b626b455ed5779a227ea244352f74986859a26a88ba92e94d60e1638fcd53f4dc9ac5d5f4bd2b14938e6a95c3519799fa7d)
(k 0xf32bd07344912f4c30b730dea10940d15fee935407d3da64a57a97a61c2cfd))))))
(b 135
(b 179
(b 169
(k 0xad4f4752228fa9226aaf2f6567fadc89345210969de568fa4e4594627b534e410a932748328ccb2b88a5ec3)
(k 0x1357991e2c9eabd0fa419f2d13a474a852126a8592e93a229084e90232c55123fcaac34f52f542c3))
(b 186
(k 0x4550b22a2a315619e61425894a32b5642ff2f43298650a729e9e6282c33ce16f512a5796250a425289ace53a126b10e42bdfe7b30d021154d55eb7045bce96d12f5211394290651aa290b0ccb01)
(b 193
(b 81
(k 0x3c6074110d544956196eff46531078c35865b97a90c14a522ef926a619ea5ebcc212b79a9e2509fe61a424e9d301)
(k 0x54bcc2546d2a4d23eb0ca54844058690a5f4b56cb70976195e5c9aaa48692ddfe9094b0d090c35e28a861c360a4494a8c97a88a127c9e610561cd52b3fd2132e029d))
(k 0x1e67caf4ff484e93c4b92844752a568ca3ea4250b0c143157f8f3504972252745de28c97a829f22929cda485265192f49aa3290d94f932e029d))))
(b 143
(b 88
(k 0x3dabce9224a92c48d24c9929445df68aa164b90f20e4e8883da84ff24c4b454f386b5444e2a82a4252844a8c3312d2ec3)
(k 0xa50979b883a850b45526d52cc90a16c313d5f9d21c47d2941de1a4ba4e45a858657c4c499d220a592447d6896244887a2441e268a88b2fca324e42a16194a9d))
(b 129
(b 165
(k 0x3e4286623d4a390986b9545014d4bd0a1c862e9a9428888fbce02b11177ca424094263a6a5ea02a5)
(k 0x83c84c33c4e94b48fa5a9090152942ff10752a5e8b9365096e22e84a952796be409558d251e212954344992b012f4898fbccc7))
(b 125
(k 0x8b35cbf4e96257825e0a3dcbc4460a44a1b073f57211f0531c5694663c4cfd61906f1089d54fa4e8a5a751345de23f5097c824e9697a74116c759c7d2b3e602f3)
(k 0xa12547892a939167e85561aa1254a589ae45093a80902c72bcbd)))))))
(b 135
(b 117
(b 169
(k 0x8ea9690a3d2b4449d2429ca7ea8c7c2251195a729da67130e64e9025b97a4850544cda24d2b2d)
(k 0x1bdfe57a8658c550b0b73992a4e8be448789bcb147c3425aad2e5ea40af447d5a21af144c7d5c92a97))
(b 157
(k 0x9d1d4486068c9052c61a9110d4ebcc8886d23cb91dc3dac61ab7)
(k 0xb71e623cd744c79284ff3ccb70774e91289946cb57c044d65a7f97a26562569725090d294bd14a89942cb5bbd4406425b9426393a5692e5eba4d1)))
(b 143
(k 0x44b2cf525d1531c1427fcb4af83b44b1097b48a9295052c46544e16049a948f969b513205154854215a5192f215451523c379925791e4b97286a171329512c3)
(k 0x12d1f49523ca1095bc61a5ea825291147d2b0a18fa569748d0d85ae5051216b996509e2c70af6384792e7d454f90fa80ad232a727cac4405625791ef1799d2d1)))),
(b 159
(b 137
(b 111
(k 0x206952f52345d09206919467aa8a8f9512d61e14681a2f5183a948391e8ba062067f41c972f55678c650d)
(b 99
(b 113
(k 0x15696c8d012b50907ecce469b)
(k 0x2cd1f40ca92bcad2ad0945c3b95a4993e3692ac316a84956cb4349b1129f936246831095a9b4ab206d20ee4d90723406a62528bc250352d334ac1090795cee4d9067ec8cfebf))
(k 0x2d4b32f41177e96d84afe3212984afd1f8084c64278afcd18690d4257aab1092ccad5057a5aa42989ae484f541d1748d0d2bd8695)))
(b 157
(k 0xfd464304f94493f4ec9b4b4cb5ec1c9ba461615ec3d3541d2396a0a92863c85412ad313452548dfb0305ed455f46535969f2829a2173294b521544d17ec5c1674b20d5123e4668a770d)
(b 122
(b 76
(k 0x9d8498a81a467eabc277018492e22a9d4a50786a467aaac0da98a5521868956490a63857e2b0d3e48540d2eb5)
(b 103
(k 0x13142c34d7107bda1b232f7091158ba1a1469d849ae5f)
(k 0x10d424304c5298a92bcca9d18a38cf541c21ae34294ea2a58bf2cc8322c979fad4fd0da4f96654862a12a52156a3150948c2f0b381a12b51cd2b2d)))
(b 132
(b 182
(k 0x23d7a9f22cb930497324b510755a3252a6a0c948a1ec72956a9b)
(b 170
(k 0xbd4390683a1e568f551ad4930b987a42fd052ccd7243ca9484db30d352558a419265595a2a49524d7b2d)
(k 0x13f4d4b6c650f48411ea35c95663982a495a5eca44da6a8c97a2f42f5124dd24296a32d839fa17b2d2d4a326cc1464fd87c8d2b)))
(b 117
(b 113
(k 0x11ea52fc9508baad0f4285b4aa0a9312d529fa4ea0a83)
(b 161
(k 0x9dc350926b2d4acfd21e83a2a8692d306031f)
(b 173
(k 0x9743d171950d4d523455054b40ee3da889fb14da34a0a5ca9445d5e86a1e97a02126b3314a38f85ae6aa1c7d2345e5a95)
(k 0x295011015aa5447e1e7ea02c74142962e8282e5932d87a2a4851543e1ae3))))
(k 0x4cc97a66a4ad48f4ac545338ba5efd04ce7f6b4ae072d15186aa6d3852b165a8aa6616b8cbd67f1f))))))
(b 171
(b 165
(k 0x54daf2132d334dc529ae6397258c0cf118e12f28cc355b260e529627ac4417a8326d6226d8e8c848a94b131cd14641232183a3a99a5268a2ac913d8a9025caf55717)
(b 193
(k 0x19694a04bd344d730c08f64a32a36b883c44a9345272f5e2b90b97890d2f51d61a0697a42db15e4b9721570d3248aa5d532958615709294c540d3145596e3)
(b 200
(k 0xeecb0ab84a42d70e920d56459264b95a4dc5c5ca2e7497a93a6a689ea80bc4618ab4249b41d214bdae868c926e2e45cb93d4b12f5293452f49c8335de28f)
(k 0x87ae4c30c33b936b12844b982f108120cf12f5ae5ca1a38d8660962ab))))
(b 163
(b 165
(k 0x589af1d4849d344bd4ac78a865894a8c9968aa43234a44bd074e94248a420bd4da7c77485624bd214a458e3252a7d8e41d7317)
(b 109
(k 0x11d454a32c4cb4bd234244da2a80a132111590ab317041c654a2953a48c4fcd436962f534692639730f026d929d304c72e5ae0ef096592e2a30f4945454b492e62f07)
(k 0x48d256ba6a5ea7a4b9e30703064ad783a42589e209f6baf4146d783ae42957a5cac4f1a4a3c0d79ebee2a27cd74f52188a76486124962e1179dc95312e41a5029294b498384faf440a948bae61e9d)))
(b 143
(b 173
(b 117
(k 0x699fd250f4d4558c52e4ad1dd156489786a6b214f41b56a2293a40912204b5525823293f0f54b51)
(k 0x9894abf18a6489f942a51d52120e5b0f46551304434a131d5128daa5993a4b4b52ac75579820a184cb4b53154acb))
(k 0xef315aa46cb445091354465a8f8a4c752b869514fd598aa0607786aa34947d3f2252d5850390b0ce90894fd8614ac32c51e27e93b0d214650d4263e4da0621b213eca514a81a829ab0e5b0f))
(b 135
(b 169
(k 0xa596a60a569793ab1344c72f4ab027d7b4947894926bd31cc52c4a38f88ea6ca34d5032ac835ab5c2755e5593e60966cb0855692a4898e4e9621631d31e42c3)
(k 0xc59ac849aa8268cb5313a51f42425abd2e5ae4b9425998a2ad9658847a1b41055c250d2048fa0aa32d61bd4b5))
(b 183
(k 0x27c48e7f072ad21172f140cb11624da424094a6291778972fd0da3a9029fa1281847d4a4db5ccb084a964e9e9066b8a6df2c5ea1025248137e4707405e2c1)
(k 0x20ed7284f140c40a625097e568ab25cb1296860a5a0c0d1f80972fd)))))))⟩⟩,
⟨⟨(b 110
(b 112
(b 90
(k 0x23cc337ca52ac61b4ce32c4bd0f61f9322649ecd)
(k 0x1949141b3418669295b6719a62f95a5729caf09c6994a5787e76932759c6204a51a413a52b5a03090fdb61d6750fd1524485027e3e8686a768dc259a7b))
(b 162
(b 202
(k 0x2644c9865084cb347e2654b59a0c270d359a1c23da670854994c32f82bb6d9e1f93266a4ca7)
(k 0x7fc0545021e8ad3919fe80a252145433d4a66932579be6196a53a9650cb433d9a529425897a5a986499a70b083a591e6786537cd92f94eab))
(b 142
(k 0x285871b0fc6c94a479a661b2427047ad87e2fa3656accaf29c7194a759d2579be2cca569a1c3cd865e9d27183aacc572947306557a1c8f0fda693)
(b 192
(k 0x31586699ec618a667a4cc928c295a68707fb0ccd538ae4996c0f6df52962648859ed86579b6470db334b5325fe6c857619560c3509fe5721da683)
(b 202
(k 0x3f05f699826c9628714cc319c8f0139d43f23c5721da6932cc1d8c10ead33b4bd395192b99a3347e3350e28680a32c10862f87e5090ad32ad6683)
(k 0x1434d57343c99394931a6874641831b9aa8680a5a8590b285a68c992558a1cb48930cdb3050b325ff8f))))))
(b 98
(b 117
(b 112
(k 0x15cd237cad092d45f1ec6f99a689d6769a675264405e660a4276b54297014b5b66a9e65a94a909da6998263)
(b 82
(k 0x7b60acc1b35c42cab39c2a6f0c9558c12adfe4b9aa2895257)
(b 208
(k 0x5f9191e50992f74acc507f9cd82472cc3fd6ad7)
(b 236
(k 0x3996c7b334d72cc1931b2985e62a5c6ba3c16e3657064b04579da161ae6315e2247)
(b 40
(k 0x5f16c7b324470e62b88eb19932b0ae972cca185fa9aae95ac66f1da6d9fe859a6d7)
(k 0x571922b91c891d42310c7b1bc44423426a64b97c1265b1ce6b92e635389747831926f72f8a99fe99ac6ad98cb31ecc93348f9f))))))
(b 112
(k 0x79ad4a5484913ad072ac264a979b6cd73441ee754d5218396a404df204b57987b1d46f2052255b3442e0e8a885a2af743553424df79a1e6ba9619a40bacd135e42d5)
(k 0x33475a1e50b04db344ff35cd3314294df6099a5aa44b11d6628de499fe4c95a5896a599be66bcc1032d42cc9668570b3a98f62b9927f92e95c2d331be599a664c6c6f609ce830d3649b66a99aab)))
(b 82
(b 108
(b 206
(k 0x57338fe0938419d124b9ae348ea3f9923b0145bec1be8fa5e95248c5f46d9a498ac112d934d025a9524851b669564f57615)
(b 50
(k 0x14256a224ccab7f9265d82430d569f9c2238b52acc127a86ab69fb4ce1b183ad129fdf4cd445190c144956ffa5819dd656b06361be690fd778f)
(k 0x247a72169ea1a839866cd8d2119a5ac6cab0ff1dccc15)))
(b 112
(b 62
(k 0x6a8fc6195cd71aa5595a931ec4c8f63183cbfc492ba3aa5)
(k 0x1d66b9aa429a26695a4c861aa4ad294cd31840b54cd1f9263dd1c234a50fe921aa3b498f62d4932b4ea2ac7b2942b8f69316a3f2b74a43))
(k 0x186cd25c1fad41fac47330435cb54b9a258868bfc9755942c9040b5c8760839c7ef73946f21cd7669620d955b84b12f4c1344cd64926ad)))
(b 90
(b 124
(k 0x8e9cd5e5eb4cd5334a1085af4ce548760de7915cab158572146f06531aa47919c862bca72ac571bce6c32b40c656b6cd1354e334c0a1947b1243dd01669866897a69e9486bb)
(b 117
(k 0x5d86eb329c8f166670d7628ac15d7a598be3390c6f013a9f065095e42962558ce2f96c3554e738be5095673)
(k 0x364e12c4d379af4ab0d3295c2339525096237a0e6bb144659a202d537c5897a6a8b12bcb6bb965e6699a241cad2f4eaa3821b54ad0d26aa964c96d56bb)))
(b 118
(b 74
(k 0x19d4ad93cc8d284e937cd134cdb264719fe798ca468de6d9ae4d4f369abc0ded3579b6ab064e3d094b95e0279faee6353942c3)
(b 62
(k 0xe334cbb4ad1935c245b269a949936c4d50d579b25e96a4cbcc57aac1e48f2ecc66b8ae3783d9452ec3)
(k 0x8f186a58ce378fe5d94e0a54b92243854f667858b3c8f30c6f19cd71ec7f12b619aea72b461aecc747)))
(k 0x324c30d215acccf0c36f99e1f842d62d53b4e32d9a2bb0ab23da66a9e66097a61a963390e67885b04ab2bcbd53875324d12f46caaccf569cd47)))))),
(b 123
(b 159
(b 167
(k 0xcf1336a870b8e027ba6e73c5d2d09fb3e027095696c7c33d2d4f5127395f23)
(b 182
(k 0x73a16b12f4f741c1870775b04fd33c113435652d5353f57d5130e12859fa2667f48d7ae1059c85717099661a0e949a2999614d54d554cf5a56301)
(k 0x2adfb2930d0720ecb11b839fa80a12d702bd364abae120adc267735838892f50b91b84538b8ad4cf919ce55a16f7)))
(b 167
(b 124
(k 0x44e465692a7b0130c50b6cf90f796a02e93f4af106449ee50926d5)
(b 103
(k 0x3dc894f46489a44a7a8093a60ba4c3344fd1fa6a899c96328098639d274667adf)
(k 0x516d902b509b71a3274b04b30bf739d26a8c136ce91b6b53550721182919aa27ab571c1c5f982c31be919d223f014ac8939d19719b6b7)))
(b 163
(k 0x12b94aad0b58b5535034aadaa609429ea4283a6acb0b16a93a85884ca53b4ad2342dd6e1464db12f75a2e91a0e12b8bd652346446912508cb48d57296a9b6f7)
(b 143
(k 0x1c2eb1869fa2e355c2fb3a4678678de8958a0e60a7a9a895add752cd074f429e568496664a769ec85c301)
(b 149
(k 0x196ab4fd1735ce10a394c04cf1b631a56256ab33c45c8e521217dad451d1f7daae32f7)
(k 0x48e3294a2e7baace130d3d2f40fda0c85564e855bee3261c04db0386029d36e4281a0e41d3f3dd593f4df48d2b859211fa83a0290b845897e90b3e52eb))))))
(b 135
(b 163
(b 109
(k 0x3fc8d5db54630f2679fe46942870ee798b290843bdcbb2068ba5d9e55afcb3081bc50f3dd17288814850f1ee7fa35aa1124ba2ebf2f4f73188bbc4f73fd0e83)
(k 0x834b4972b4af26cf32dca7364ab304bd0d55d9968f028afd9e5b9565e9e631a7432d7a789fee5))
(b 159
(k 0x1b335058ad63a60c2d294c52127673a3a58858aecb5364c19a97b0912a5d8aa429127396243d2d4856a3c582ff)
(b 167
(b 124
(k 0x1171f2dc618e27891250a74c11ee4a982e52c4439165845121d213551924a87a568cac57eb5)
(k 0x10ed15a9d2951be5ab043c582739768fadc544c6539334f48b26582589aa50b0c4ec954651f23e468aad52c576146df47d8209fcaf06ada66a1a0d6b21))
(b 157
(k 0xa0cf55b14e67cad234845048741986908c612e832ad6a4cc0d19)
(k 0x147a1a3667bac0a0a05355dbace98f88bd050b43ce92f56a6584d682eb119448ce3da6a73c850b2adbefb19e8b8c14bcb716e5ab3c8fc85f691a522ecb52acdf2dc2ad46c1051bed6b2174bdcc3)))))
(b 143
(b 117
(k 0xc9479ce42c84b142d2d28447e4296a0679994e509ea5d0f7fa0e849923fcc979a06c1)
(b 129
(k 0x32b84a12ac32942bf25c951f25092e6491a10a872048d3e5c2b519e8f85b9dc9b25c6328c8339d6a3d926b10f612a32933013fc578f9f25fa5a3787f20c8b25c419168d3ad6abb)
(k 0x9b2dc5d8992041e69b7fb95829691a6c9621e65dc041e6eb8b9fe9739d6abf0eb3cd6a6cacc79a1e1175bad5626c879c04c147c81264d12c48d43dc2c9)))
(b 159
(b 125
(k 0x404d90af38c85230b380a1e7bbe47b986789fe1fb1748d1f909f2ab19e329021ce7f33d23325fa43cf735cc90f7aa99eb49f2d55aac44d845d02893dd7e4053284a3e20e9740586c1)
(b 129
(b 107
(k 0x11f090ab7fc7d0f42cf909baeccf3e864d6d56fd0fd7f8f7554eb48d3747e3ab5)
(k 0x2d52116e5ab3cc32f494a42919861ef237f97a98a0eab07b5d81be6aaca527baecbd24c8ea46424da9991642b0d1e20f3522d293dd2143d3a0f78e9fc6d28d2343d6a95))
(k 0x12308fbdcf94aa624258272cd415f3b4b613290325c335234b34aa62609af07)))
(b 163
(b 129
(k 0x33dc3293fd191595d8235ef2967a428cbf4175fe9887bb3d1a8cad458890ad4fd45e4a658bf2c483234bd24cfd1064591abb0decbad83fe5691ad4ada4645bf5ee0eec92f5caab)
(k 0xb33a4af13a4693b57902879eed92ace5))
(k 0xcabf4b533d1f3c43ec17edf7dbad093950b325073c6324c986c1344e918655a3e5a91a4293a4a98208a46afcb0b0c267193dd7e9e96a5b9868f91ad521c95045cad868c9563d90ec12bdbeff))))))⟩,
⟨(b 110
(b 112
(b 127
(k 0x5194aff4248494a549fe519ec3c9fa3498693)
(b 135
(k 0x294ad1eca120a84a1f454b4ab07b3ea265087d7687d8cc5452dfe9aa7eb19f6132ff52535a1ab61326f24e5701)
(k 0x2c44262a37ca526582109a1b7c9980b341ee2a80a629488aa0343215e628701304ab295fe28b0976b54c3)))
(b 202
(b 127
(k 0x2cca51d4af2ad192a491405090ae8f0835999e44d19334752fa4c0ed52478195265f1e68f578cf17d4a87)
(b 115
(k 0xa15990a2b87e7304c95d866aa3c2b9422f8991f95a1425359a0c295be589fe870272f8a66791e6f)
(k 0x6698b01384ed225210ed61856a0c8f16c5330d9ab5080bb513618e120d4a90b64106498b637923013b4a5669b2107012f4d933dee509c2ab)))
(b 162
(k 0x7fb4cd91494194e98c04a114f15091d15a68ca0271a2a89041b356a6d94212650d352369cb45756980a9a98a466c95b50d239686ada4cf90819b4953cad414c5438a849d34ad3b5073fc7fc8e96ab)
(b 142
(k 0x79b647694a8aa0258a42e30835690e6a94ec1089a84ff48512314ff48e5a8d91b414652c51944d26d314a71a025e9d26f8a148da66a8a5a66d3404a748dfeab)
(b 192
(k 0x46c6713cad58c3b21c6f055d2e028aa8a90a5a15667998c134e36831265890650b3c278f613a5aa7)
(b 82
(k 0x55b7d1b43d454b42f846dfaa12b99e1791e3790ed31fea2a2a6c890a84c13fd1224650b4e5a22adf101749a6ff2855626aa12d5212ad158de3d33)
(k 0x13bd3a8e90ade7dad65f23c25ad3d3a434356c2852d2acbf63)))))))
(b 98
(b 112
(k 0x55a027694ad535cb3284c334484a5a8a8f650956122f71ee421f4ed2d4a12ac7580b342ae2a30ca12ae02a294adb0f30e50f35d6a909da3e8f6212c31d522d3)
(b 103
(k 0x61a9c5b324179bc8f12161a66509b66c9be69a0ca581d4960909d860a1a5a0d92f7)
(k 0x24cea76a9c8f215b2c30c36d962c51f4cd1212c58689a323e9fe30ca53b495a32b1bdd9ab519211ec9489661fa5ab9c893348f2cde611b90acc7f9aeb52a50611caf24490a26669feb519586d3)))
(b 82
(b 112
(k 0x405156d9a66b9668c9566a9db471aa619325a98235556699ae1832b15d4a5b)
(b 108
(b 46
(k 0x3259ab512e44942c146c529524ba7e1a27356c9351d3f5de36d3232619b2649a6ab)
(b 26
(k 0xd33453f3ed1b50c97182968f63047b34e369f95639e3c52982588fa2b5565499a19260a330f414ab8dd1d33)
(k 0x8db04b54b4d90657194213d5094c2f194a56984394a4ba1f1b194ff26582538ad284c124d562b)))
(b 104
(k 0x234ca3e8eac32c44059ecd294c9076d24a13fd9a71ad40ed013b5861f9626f90e5eaac1f8ea37a56438db4f4878d86dcf48744a326483f1bc8732556c1)
(k 0x1feab294b124260962679aa6d97a52a5ca924c1feb5484a1669b655815b6c8d2c4ab1cd8611b15ddc732ad82a7))))
(b 90
(b 103
(k 0x30dbf012f414e736183e589a667cfc43073538a6678772b0c3a596c34ced6197ae10a62180a598a7398562d876f7065259213b4d32d9866d94ebb)
(b 127
(k 0xf3314c317c9101fa445f57a4259aec8f284a9186212bb21c8f17c3f57942cf)
(k 0x751cd4edb38d8659b64b1050b0db66ca42c533410196912db38d86cf0af285b6909227696237c3b55e7d3544d1c52d48489284b6bb)))
(b 118
(b 74
(k 0x14253b0caf039d2ec35694e6b932c134c2331b6c9b67fa4269a9432586709a6ab)
(b 62
(k 0x10580b6d86ad2bc2ed22d315e508c3324e72855a4cb046da02909a6649ce50ac412f196c942809a636642449ce5da942950eab)
(k 0x33a1c8f63c14a8f29cbe55976738295e690c6cbb39d2e2448729cbb1fca664812ea517ca1c794e151a6bb3d861a9cdf46521324a51c653b84d713f47b4ce72ecc747)))
(k 0xbc5f609426791ead34c60acc8c9e661aeca716a112c302f52986c1192ab33d5a3054e699cd47)))))),
⟨(b 103
(b 36
(k 0x65d5c0c33596f0948cdea30fe0f884b4c7f2da567082dc2451b1469334425be349e250a7e919c2959f6b737a6c9f8ce959f6a98fe70a4c88a129f98a5b8849a596a71111996e1fa849cd96b3)
(b 46
(k 0x3f542672447f05b64864b4cb7379069b0889bd6eb39369f8b38df09454a10cd2746d2352cfb65a3c3f1532f9c29313f5b926192a13fd060fd34a0dc2848fb42596b3)
(b 82
(k 0x111065b54c334a431507daa4de339965186764a840d323379666487e539caff)
(k 0xcb55cb6539fc6b2cc732dc6f0b62f992598508d2b71fc9140c5b37a6c6582dcc3849344acff2593669284de5398aa3))))
(b 127
(b 108
(b 82
(k 0xbea1294b726c3f28c25e060fe468c87cb3a7e5292e919467321e91a32939f6177cbcf6223b)
(k 0xbe731aca303b499465a8e6f30359cd462f876c3050a4cbeb710f91a0648c28c5f0924de6226a13848524d6e9b))
(b 110
(k 0x9fa4c26c932f89ce120c338fc3dcac3491e889fe95a1227b24968279fe34a6c835362295a7e21f5b4653f446460691aa6c8f13e126f)
(b 98
(k 0x1bd8a5496a9123cb10c66698a588def31ae8308491c8f5a906c3)
(b 94
(k 0x12124a3aa1ea4a3266ad4c52f4af066b5e7a5498a5e9214250348c82a42d744d5e49a44489526899a2b695abd7a48d0944d6af3)
(k 0x324ca1d9aec51ec4f20c1a59610967a94db30c61b243f6282d642c941a5c2255e16265284218ceaf6299a4790693)))))
(b 115
(b 82
(k 0x2a497354c9464549110fd4e4b99259994529425492e892069ea2688a8679a3282c6c445fe879b68c8b66894282bc43fd92379ca5987fc9cf368871a273d50839855ae9b)
(b 108
(k 0x1cc465be509ae25cd179a6c6730c7b142b7)
(b 94
(k 0x719ff53111af9c68c8b69140c54e1289a567fabe8189ef3037c25be509c2b7)
(k 0x1626f9ae63152b696250b2c799867fa1e6fa263d99618b471cccb344d73ceda2d52144c95b3cf3a9a5c35d221864b46c676599e708f6799e2a705f09d6d13cf69f9c2b7))))
(b 109
(b 143
(k 0x5392ecf022612a56796ecb19e8aa12e10c981c84f311598a22a0aa212e449db1504bda64a96d461290b0c57a3aaca629ea422126f23d6e1e69ec0d194c4a549d06ff)
(k 0x2c59ed53442de024b94a68bfce915946bb4709ae7fa42354bf30d21589daf327a909863b52135cc3a48cb8c91579864a0d01294f339dfecd))
(b 133
(k 0x5387d28cbf25cb371a26c32a4bd1e26296e6584165a89a9ca12fc9761b6c0e6b325ca320de6679961134db7d7e64844d42cb3152137d6ea5)
(k 0x30c9b0b13e94a2f4893cc656d9f2c533420d9a6d8414fb2d3b4cd619f2a13c40a565cb50f6d99a0cb53b6ca12a4bf25d865e86abe4e3404db1b6a10dba4a42893c562cf)))))),
(b 99
(b 117
(k 0x7327c49dde4fa3a9994e4c9fa4aa068308fc452345d5a368b681a664aa4c7a95a60a023e9264fa2c0c6bb8885f558eea284b61f33495075451d2969cc7e02a3)
(b 173
(k 0x4948d071f08316ca78faa64aa2ccb4349d07a4a966939de86b4427e7688a46318a1c25de0fd41c455d5a52d13b8ca4a98977018fa8c54e228ba464fa4eada021f5432cca146452d6653c063e7f)
(b 103
(b 165
(k 0x465175d51d4e47d133a0851c747fa8a6311)
(k 0x659fc8c85752dc2b851d5d511032a8c5556485c2c0662b5040bbd2d5b632e93040c2a324c831fc9b1013f8e456a645198b44425a286a6651845d66d148d1928e9606d1cad481146b325))
(k 0x1467d051b8632b347426cb6418ca3b8fab52841dae4386663ebf410719219d24db04384295a902929fa0e62540ca31247f6e8b54c41949319214a727602202693a58359))))
(b 123
(b 110
(k 0x23ef74cc848d26d08ca2666959ee4054b3dc5f4ed594ce3ea34344661286a222132510f1f455114652b80bd44e5251dcef1a7029e9258ca3e17cb31be6723)
(b 117
(k 0x21a809123dacc1ea6945a9c992744590a4ea024cab48890929c5f1ac773be4e56911454697b92d3d5334e4ef45602a3)
(b 103
(k 0x43b04202a94183f492439b516b338417c8774a8c6088b20c6b1dc997b88b738a241e02ad0809be32848ba469269e9fa6990e4ca1a9b)
(k 0x28cdec12b4e74345d24c444da81a4640d0b48da60d2c18c844e261ab324e4d942538809fd19599727b88fbdd5a0f7a2ba5114942e4964096692c9c12b852063e939330151a1b07))))
(b 111
(b 117
(k 0x4448b35c9913e458da3d93a5681de22f712c7b1a45f39d46850cb91a4e475111a45f1f5ee73a54398f6539155ac493d5163dce92ad46c1)
(b 110
(k 0xf72323e8d27a89ea64f13d55941ce9989946d0e91a5ee3e902c1132408f62647d1a5ee699d295)
(b 96
(k 0x1511668caa2608fa869ec26e6b4592a60b9c35a6e4992ad3051b84a148c559881cc69519ad2a3e81f547071a582f7)
(k 0x117111554124c7d1642327d1648751b04ad2849510a5390e709823b95a0da873441962260acc7f4582e90f37204305d2438faf75187bce47d07d7e9d2850e988a5526ab))))
(b 117
(b 115
(k 0x8b274b72a4ab1235b90a458fa81a7c368be288f641a9c5a5eaad12b99a3e319691ad5139c46aac899e9de266731a602a3)
(k 0xd68322c2a8da5a9ce28828a7cfa2c2ef80a1422d665186b404e62f94e95))
(b 108
(k 0x103428fe519a299095215322aa7d592dc24a858c826cda3846d1fcaa69a4a3c50747d7580cc5194c8444ab317eaac1371992a02988d29ea066890d14b8696e83c942ac9b1a49f92c651ac1)
(k 0x6946a9c2d66246a7a40aacfd))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x20440100100000000000010000000000000000000, 0x40000000000000000000000000004010800d088a008001004000000000000000000000) ∧
ClosedState 279 (0x10000000000440100100008000000000000000000000000000, 0x40000000000000000000000401004010800d0802000001000000000000000000000000)) ∧
(ClosedState 279 (0x20440100100000000004000000000000000000000, 0x40000000000000000000000000004010800d080a088001000000000000000000000000) ∧
ClosedState 279 (0x440100100008000000000000000000000000000, 0x40000000000000000000100421084210800d0802000000000000000000000000000000))) ∧
((ClosedState 279 (0x800440100102000000000000000000000000000000, 0x40000000000000000000000000004808808e0800000000000000000000000000000000) ∧
ClosedState 279 (0x40000000440100100008000004000000000000000000000, 0x40000000000000000000000001004010800d0802004000000000000000000000000000)) ∧
(ClosedState 279 (0x20440100100000000000000000000000000000000, 0x40000000000000000000000000004010800d0802008001084210000000000000000000) ∧
ClosedState 279 (0x8000440100100000000004000000000000000000000, 0x40000000000000000000000000004210800d0802008001000000000000000000000000)))) ∧
(((ClosedState 279 (0x440110180000000000000000000000000000000, 0x40000000000000000000000000004000800e880a000000000000000000000000000000) ∧
ClosedState 279 (0x80440100102000000000000000000000000000000, 0x40000000000000000000000000004008808c0800000000000000000000000000000000)) ∧
(ClosedState 279 (0x20440100100080000004000000000000000000000, 0x40000000000000000000000000004010800d080a008001000000000000000000000000) ∧
ClosedState 279 (0x440110300000000000000000000000000000000, 0x40000000000000000000000000004000800e888a000000000000000000000000000000))) ∧
((ClosedState 279 (0x100020440100100000000080000000000000000000000, 0x40000000000000000000000400004010800d0802008001004010000000000000000000) ∧
ClosedState 279 (0x20440100180000000000010000000000000000000, 0x40000000000000000000000000004010800d080a008001004000000000000000000000)) ∧
(ClosedState 279 (0x100002440100100008000000000000000000000000000, 0x40000000000000000000000000004010800d0802000000000000000000000000000000) ∧
(ClosedState 279 (0x1440100180004000000000000000000000000000, 0x40000000000000000000000000004000800d0802000000000000000000000000000000) ∧
ClosedState 279 (0x10000000020440100100000000080000000000000000000000, 0x40000000000000000000000401004010800d0802008001004010000000000000000000)))))) :=
⟨⟨⟨⟨(b 135
(b 103
(b 162
(b 114
(k 0x306a130ccb48c86a228a8cb30c8d89a044561aada4e9fa6291942df28e8aa7e9ba3293a46e5)
(k 0x196567295c5f1cca9355462584554b95a8ca92c49749b0c106d147d153291e1032b294d51bd46bb04ccc61a11361cc412d2e5dc565623e46cb23e8aa7e88a7624d2d2953b37e5643a46b7))
(b 137
(b 169
(k 0x47c752652d444871337da3f1913b8ca1aa9c24112bfa6a7e5b889a458a84a628a9a2658a324c9719699215872b)
(k 0x88d7c9710b95a7a8a861a8ca584a632708acad1f4262299a4698a7a7dbb43eeae52e2291a56197099994b19052c96728ca62858834e519525e28a888c2d154b430d2e4397e5bce6570d))
(b 157
(k 0x2ed2b76a4e8148d031416296ea489ec14834652b96c349719625d054ac9320cb14661ae5)
(b 192
(b 117
(k 0x10b424258e69711542dca222a31cc97898971965b0d11f4e62a151c2c455589a4aed065254aa12665589024288176819486a3214994b49732e2701)
(k 0xbf2051f1943b54253849b44d52dccf284e93b4a532aec7308aa5ca9729322b8ca39886a45011548d2c626cb))
(k 0x9325d270938fa13012b65f8ae2fdca4b9333948f25c0a23ab9457619aa3791a57c3692cb)))))
(b 124
(b 107
(k 0x9947cb72848725c7ba5687aa20cb2b4d4f780911789968113f9996e439968f2464798a788f68590e4b906e5)
(b 105
(k 0x65032c7d1395bdd0f3e4c50ca479caf104bcb52642b0c24dda16e4ba327ca4cca3d91ebb12b89a12918e6cb)
(k 0x2029925c833443f8975fabe9a9da4790e398f656a84b704fcb795a4688bddb27f95a62976a532cd516e105969d4553e4854094a2fcf720dcaa9)))
(b 112
(b 117
(k 0x11e752651523420622951941ed6e4b9264c9f48295a3e8f7264858997e76a8415f554a832a84155469596815ccaad2547d4c828caead2fcd54241955a5fcad0b01)
(k 0xa90a98591e25715434fa52847a5640ac4af4b602f328420562223193dcfb52c40c351b0fa40cad5e102af3554ab7))
(b 118
(b 117
(b 169
(k 0x53c7d1123e4295a89cf41bd5a990852565aa9c240c6ad4294e9893236555265632b)
(k 0x6cc6c5041d448ca1f4971cd2b3511f6ca6688bb4f1051cb6ce07ea723d961630928c994b8d929c7d2bd111cc652de570d))
(k 0xf12546552d2b32d134650f37c809e2b125cd9264a50df1124cc046558a5a3e9a26cbcc2028729481588434de95bc48d3e4cb1f55eb7))
(k 0x14af32850221ef372afcb110d729620da571ed0d20485226ed2c56e256e504ad2ae55f9451f19440a4c8f1cc4a8ca399af1151932284890b5091ec63264975692d0ea899da4aa0486b954ec3)))))
(b 143
(b 109
(b 117
(b 99
(k 0x2ac9729c990aebf324b7)
(b 155
(k 0x22a1d957093dd213ecbb41d0b0c1cae4aa4a426a93311)
(b 107
(k 0x2644550b95b9c6309c4adb298a1653a5d090eb8ea4aa49328a86f4550b84a244792ec9)
(k 0x1f4891b4c901f9f4c52fc634b90644992552dca326436932519926525a7b9fe8a84b8fd49584d52246316ec99083255a57a341964e7ba8c41a5ea285))))
(b 99
(k 0x4290d6e4bb3ca320cf305bb3e564c9566aaeca59e683942f710184a1a8e91d49531559f288895a55094cd3f48d6ea2a1617f0948d1f2acc525d9eff)
(b 120
(k 0x12580bcc8d444b70e5468ba409d72110d25de68f92b5baa6435335fd1154d272671f41bfc4050d4195683a223fd115bbdc11e4ccc5564a812d2eab41cb7849d61334baacf32ddfecb)
(b 114
(b 162
(k 0x1ff1d1e70d3b523444a124698c1c236327595e4394291ab721)
(k 0x20c7983b50246cad0d21ac4a10b18686aac4992bd2573b2cbb0b7469322ac99234a1659b407f0d90a128d9fe484ff72879a044d1fc4b1a48d2be5697))
(k 0x8ebcccf042a65065189507d4b956539fe811b4890bb2192e838de7fa6405925aacf34b91e379065ba35964db541da3f18d764042a27d95a5b0946d0d464a13fc436da83a324bc8596af)))))
(b 117
(b 144
(k 0x95c2ccf28410d4ba84a55fa123255a53b6442475235213fca126483659035f98a538f7212958a279a626ac34a546d46ab)
(b 186
(k 0x31485976891941dab79f90241946738f64ba841d5424c92e5291e5196249b6413247b84e6628a94985ccea571cd0909cd51bd46ab)
(b 193
(k 0xfb311ccaf2248f1b429d2247a4e868ca3ea16449d485a94c921a28a121f9264492e0d30d9594a25d92ab)
(k 0x679f4ed284559fe8399f21414215424c92e51834a8c9355b641d54264864c354b4cd23558a14fcd93249e8de64aac979da3d0b))))
(b 129
(k 0x8158adcc923ce52bccb2fc3dd7e13b47b84f7262a4a3e119caff64811f0948531729025bb24b12bcbf65aaca70a93d9564c8b72ac994989daac6f2770d3ed1b4795ebb)
(k 0xab4791a4a95a4cb84cb394142a94b5ee234ab2850572afc9190d424ad292c520a88addc2509626782dd8b1f19ee54c61ea5))))
(b 103
(b 129
(b 167
(b 144
(k 0x1013dd86a34342430d4b906c924ccf2324ba4281a7e419469ba969195ecb)
(b 122
(k 0x4e50321280a332b4dd4b0de7bc8c988ea204b5909630d)
(b 67
(k 0x8f90c9b40c5b1aca71cc47d0612eb516c733f5034dd36a5b24cf095c459249ab625675475ee9893d3c61a9194ab7)
(k 0x2dcbf0fd5196e6497e58ce430d464996e23e1a648a324cb752d9406f42b0d464999e3dd6e4dc8c4b9768f8e65b96aa7))))
(b 163
(k 0x5d902589e33b32c918ca4191a9092e5d93324e92c251b48d964094ab504ba3596e5)
(b 159
(b 187
(k 0x2971f48d15325374cc4ae030346c1bf3db6a769ca3f0d)
(k 0x2930110964a3691b8439e468da1a8ab2c4556a8fbdc368aa28d0a91b0c91a1a8fa128da6632b2b47e02df095b9e16869ee19f2b3de2a435094ec526571f3de02b1))
(k 0x9333c2fdbe4796a9b9ee8cdd53139430d265a9fb2152c9b))))
(b 137
(b 117
(b 155
(k 0xa7c4d21455254444e6d24e626b3a62fd42c5fa1689cf43a94699996afcac1bd5a6591e1bc6546d461cd2709)
(b 159
(k 0x3dd0d47d011018fa1a4b53389abf2b46c86c24fd)
(k 0x12b4253104544e7a7b91a8fa6212e449148d2548595844cb244ce5157e92d406124052d25532404fd2654a0839ead46594641cb481a1a92a3e93c8451c04eaff)))
(b 99
(k 0x109264406123a932f33f4424ae25a9949906ed13186a227e89ca4b6746612266fd2d489464997fa0e54d334851b123425b299c4d0d79afcd1)
(b 105
(k 0x2928cd447ba1a88a6693a331352c789fa92a4e8ca3f2120691a0e89a5a7b9a299a12f30a17b97546459d8b25554f38696a7e88cb1622658bac955b84862e432556d093de2aed)
(k 0x16737b144ca3288a1a4290280a4258826e0246d9d214f4f722286895c555d484f144d031911595a468da42fd7693944d1942d2140d332a70104cc4e5af7119909b280a7299a564cc35e6bf))))
(b 133
(b 171
(k 0x2054265a12729fabf12d4861a81a228fa12a984dccd5b54c99a3ea7a8e89c6dc22273116f1f4651d54d37345117bb24b107ec850dada364993b13d90a2664c353754d031431b98a221273352612c3)
(b 159
(k 0x4251b9da5699b851512186afccf3443b4755aa267e886d250964932cb24c52662449da4c93143513456561db2346dfa0dea324e12c3)
(b 117
(k 0x27b0d4244f50649a731f44432e9e9583aa8c859e93264c4c88a2a8d80aaa39bc4d1b4464205551997134f4cf24e56fd)
(k 0x46a04115b7bde5691a36fd56cf11fa3f55b4ddc29087ecc48d445ee78b242127998a228c844d7f31445eea5))))
(b 155
k0
(b 125
(b 159
(k 0x4dc35928f94691bfc5abdc932ec0cb2133d3995873cadfaa7992c3)
(k 0x324899fa529ee3a932929764982a9ccfd234952948f61a62ff2c4e50519d4fd6194a12e628e6a9994e53dc0caf1899ca836493305))
(k 0x518fca714a9953cc932d21123519264b94e44d96750f788a3e91bf4419461f91f4c91f6499626ef77ea1305))))))
(b 107
(b 137
(b 159
(k 0x23e91c2d3346d03384f74251918a86a428fc0444d4a3a9ae619aa84886a56bf30e164c92b4650947e02b5)
(k 0x3c4eabb8c8e2628ba6cc845f94a388ba6aadc8d1216c92a4684258a319336f384a79cb0c232bf3f642a5895a1280ad24cb144ae223a932b529d870b))
(b 133
(k 0x5257e6aadce511a6b9267e9da8990e11972afd4a6ac8412eb55f889bb52120b290ed4af0b1952b3c9091e23e72b48ca524fd829cac3)
(b 129
(b 109
(b 159
(k 0x26486bf17e9723ca71d6408ba3e90ea32dd19146419765b9324792e6f076c3cf7a294147e028c9013b50d32642850769d9a29b)
(k 0x25d7e5b9474902948d41be50b1926c14a4ba02c3519962fc9767a1aa599220264aa4a55b936ff1115197e1d4a320c5d90932a58431bca55b9370b))
(k 0x8f29c202ff3b48d40a167e91e10b8f9949523cfd79aece5072cad2e48cb71ec874797e7eb3c9b))
(k 0x2ecf14151f394b5090a95d682b3cfd095a2b0d57cc962a025d88ab9c97404d7051bde424da02a51215295247b256af3))))
(b 99
(b 133
(b 159
(b 117
(k 0x1135f96e5126289a6480a1a87a272b15356b2448d7efd2aa5f96e49a0309)
(k 0x95b7cc938446dae70a3e89a4686b14cf3dc236c948dc23c9beb712148c991d52d7ba0646a36849fa237671fd3f4cd094ac4263691d4c48ea2849ee48d3186c4dbebf))
(k 0x48d6ee12fcb535c3f58a25690c4d075f889b853f4852b4648cb7d6e20f3f2351144c7ea2688a1247a0b39619aeed))
(b 125
(k 0x24289254e1414f90837f891c3d1b41c5061e83a2643d1495a3f010bf26d0a518eb2179ad4a1)
(b 129
(k 0xff30c83a165b8225bf212dd0b3f5fe2133b7caec9b3245d96e3e91a61a164d82159e519f283106b72047326dfeb5)
(k 0x2845190b4b932b5404a723c12d79a257609579c84212894c4ed5dc05861195fc84242bf4049961a128ca8aff41c48c7d265095f92b47d194260247bcd6adf33cf9))))
(b 125
k0
(b 149
k0
(b 155
(b 117
(k 0x24684a8db3490995a9ab0b4c505174af29c364995a91e498e65b95e53bcc1fad9538c55a95e5b9768d)
(k 0x79afc79a42469e28aabc41d1a4cb64d712a12b48cdef3394f712e909926597641a34cf5a9225b94ed5))
(b 129
(k 0x80b7d46bb32cc92fc283091bd2e4190a21e972a4bb106851e4c35f865976bf30d46b526ca7)
(k 0x12e86abcf740486831a5caf2256a539c24b5212dca780b0c48dee11a5f9029721ca31d49b2656a709be4994e5b83252eb5224809ee84a0aa76195ad9)))))))))),
(b 110
(b 76
(b 120
(k 0x1fe7aaaca943cfd284f130c3a612829e623ca9295fa2930959c5b1cd2b7ab4c415027e93a254a13c4c327626d9)
(b 192
(k 0x21ee157cdf2fc7b0b1899c6669be7f9b7192361096faac96618f6ed07aac626769b67899a1fb133b4f13d5bee707ab7e121f825aa4a32948ba4dfa0f6691ccdb30ca511a4892c3a5f284a4e26d3)
(b 48
(k 0x1a650834e0a7ed6ea66fa7e470d37894271986489d26fc5c0ca5f204dfc58815cdda61ab62470f4151b45da6e1)
(b 216
(k 0x43cd93fce14543fd9670c8d3f07eb2da6b39ce9fc240df49bf5a66d99a749c717)
(b 240
(k 0x1d2b3a226fa7e5b11d233ec8ca124a9427da1e82b2c27649c662287a0a7db8437db2749e27e878cecfd6999b17)
(k 0x10f32cfd4fc34d967face619b30941420ad93a67644dbe8799a1a76d204913a469415fb17))))))
(b 88
(k 0x32c0ab7992da7174fc425968889605b7e92cff38c7b8b9f69fd0c414ff424bd1987eb7d058bb94525f661a0a365053cce38ba22c9)
(b 86
(b 64
(k 0x3f4fce51a61566d6f9f62394271c5c549a66781abf4ff415564a9427d87ac24ff3ee863b4bf72b2c2253f49a468d850a04c34151b1f9e2e1)
(k 0xfdc2530e5658a634ccf7093c609a6470618cc96238f61fa9ce7))
(b 78
(k 0x1091094496653d4c424b344b2d2b10965a572d39cf10652f94e05b449e25f409ce66c5c1fb53849e28d869a251b658d39589d33c53304473362e4f)
(b 90
(b 192
k0
(b 64
(b 142
(k 0x11988a1e2745c34dfb73414fb46c464ca8da23430a1749a6b3)
(k 0x364b6a9aac952253f3c43b5be5e9e273889bf4e750e2ea1039cdf13c457350cb60abbda7ea989e1259a363f58b37c3f50c912ce2ed3))
(k 0x559425334ccf)))
(k 0xdf11c95214e1013b854e2386611d9272876089699e28daf6470a1239a73f0df34ca52fb2d6673))))))
(b 124
(b 92
(b 192
(b 165
(k 0x226399f2a09db1132ceb57ca8a22b5ae6a7adea1abe75c0c7b0960ef535b48d1949d499965a97f17)
(k 0x3fcf10f3819f2789d2768e72d3d4eb55c88a1e76a3a17f5322ccb7f8eb32cbf18e06ab8e6b50f5a3a22076652d516658545d2ff3ccf18b8e63656d2f53934e0713))
(b 204
(k 0x45ad43feee8a9da4ec25274bc3c56a7093aa4a2249c0d1712d94a328aa3a78a5e1d6ff4b4f18181ddeccb1ecbf22e2efd)
(b 228
(b 182
(k 0x2127b1f27f9127ea2cb5069bf4ff3e5265f8fc71a2678a0a749fe25ad3465511b2a89a678db5fa27)
(k 0x25aeb3b4fd51c34c4e9fa5af513b13a8e4ec4c34626969a68ea7e7f8d24e8d13f4f111e139fa8987e71db41fa764234c9312c3cea249a7e3489c3f2761f03))
(k 0x44d263b0e15a9cc466761cdfe97a2687ace272a289a8e96a7e25ae144e77090bf18ea23b8a6359263987f03))))
(b 90
(b 142
(k 0x1033f46a9c89cf11f29f868be54334d532765a345e24497c48d1939a26a38868b884bd5a668a0677)
(b 182
(k 0x2f4a13a4ff464e73e47ca32a19ca3b9ce89bc47ea863ccfd729d2156fd02c5dc8b55b94e73f99a2c23539d1e03b3fbf48123ccd2443f5527fb94eed3)
(k 0xff56cf10ab8994e7889ce50f5699fe7d9ce889e3670d318c7e72d4c771ea918699e27fcb606a99f6899ca4ecfc1b3031383f5a6a9a8e2d8ecfe7d88ea26d33b4fb3fd1939cef2b)))
(b 100
(k 0x102631cca1063b9896359431fec5ab688a06274ace61fb84e545c1ff3f4ace5619427887eb0ce58b871a470944d173f456e4e7da22733c5c28b)
(k 0xbea139d534ace53c43a6e62796a7e8ee72b2ca19173fccb729fcc50fb9f87fc8d17414849d275a867e9e23b9ecfb40c71a1e354b57fa267e9da749a678a0a0b569846067d98d9625a3ce1))))
(b 103
(b 86
(b 108
(k 0xfd29e13131ad1705e4ba468b94c3b5966b87e538538b9a6e519635a2e0a2b50fdc26b8b54b94a3b084c4cff3d52e73)
(b 54
(b 92
(k 0x7fb8cdf3f54745c2bdd26fc4c5ce12f5)
(k 0x5f8b9f67a9467685e1f91edf3c47f34c3a8fed730c6f890a468bdcce52f9e21db2ce1052b7c898b9da788a246aa60f593a277350ced7086fc64ed3fca528daea7))
(k 0x2126b97c9325c29ce64b8ee330ed5cd4e3f1ae37c33394ee709961f9f6146d7478e535d4e1be934be0c05f88afdfe0feff3f62f4b)))
(b 76
(b 90
(k 0x1bf1934c3b4d30fd46e139ce5076db706a9a0640c91699ce8bcac3fdbeb9839e0d4795a5e81a2e97)
(b 98
(k 0xdfb389c11d52a1486488d2768a534cf93b46f9d30913a4ed72ce3b4d370a4e465ae819fe20a39c452e3f)
(k 0x206d93a5929756c7687a9d2c336c5124450586df4bb14e523c16af53c4e9649be6b9226a861c25033f43a626819fa425be4b4bb2c45dca64864d5d96bf)))
(b 46
(b 90
(k 0xda3f8d717699dab34ace11a674a26819b62227ea266f9cd171f491385669716c8f)
(b 114
k0
(b 92
(k 0x1d30912d030e952a261137e975be5a9b6c52cc0bb0964a067e909599133f50337c74a5a3fced6f8df7ec2496cb)
(k 0x285d2732d4c33c4fd1ac0cdfe82a06849f6424f147515414fd3b41c661d26127da2ee964a3c4b384c5))))
(b 92
(b 74
(k 0xc59bbf54f4fd774bcb3177258fd29ced3e5053c5260d78b415c23a4f54b4ed2d4f9414e362c44355e66887eb4d3b4b5ea5987eb14f32cdbe5255132496b0d052cdd309)
(k 0x16cc510c2f1093e8ca1a4a346d115aa5e37cd130dfa8294c1fed53a4f13ccfd6f87ac24f93f4cb2cd6a8ba0a6b))
(b 80
(k 0x6f8be2dafc7329c204a76b9bea30d76fb143f59a51a0a1fab3414d66286fc24c51adfecb)
(b 100
(k 0xdf0d7409bea3294bd2251738437d7a7094a51a4c37cb6198ca17b11224ed46505708f273)
(k 0xe950922719e261830da6733a4af244a13c4cd08d5cd6d25b7c690fd4690a1fe8492dbecb519ae8b97c0364fd699cc84af6df3c5465b1a66fc5d3f2fa4ce1)))))))
(b 117
(b 92
(b 170
(k 0x183719be78a42b539c53982151a094c2f2cd6a739a65080f8224b4786989c3f3ba8c50d4e69a4c226fd454ff4170696a8290a1e21ef3979be44c8936d0f34c6c9a72d226719b6759dcdf39c96c5)
(b 174
(k 0xeb7fb050f485150e9a89a69fc4cdf3f4e70fd519d671913455ea739214fc2270fa091375aab5139dfeb51a6b5a767a95189a8e8b9cf2d)
(b 167
(k 0x6ba891245ad4b3912d33041ead325b06f139c44d6a739a717)
(k 0x27ad33b5494e4db454e33cd314852d49c505da8e8d38ba728a86cb14a7284eb45cf11372ce36d322626fd18389a5e2cef5524183676b8c159b0678c4c9d4ee3673a4e22e2f05))))
(b 100
(b 155
(k 0x3fd152d4f11ec87982a2a423ba2a78a8c21f5146d6a9f9e282a2c93)
(k 0x8ab8d213fc0ffa892d1645cf6449f727089ac526318f6089994aae1399fe3cce325aff0aa74a7e93c4d16a510f6c9b61ead93f4fb3ae260fda8b660abd))
(b 108
(k 0xd340ad4c1084a069d1f4fd709ec20ad95e9da9303b5a98229912731127091b225174fd6a969e23e9b207fa27533991ce10eda68b)
(b 98
(b 76
(k 0xaad91119598a709426bbb49349c7b0d94acc6e708988e8113a1e7e9fe2d889a4cff9590344cff6b9cad3)
(k 0x2043d4ed3fd2a73274fd2841945b3993a6faf6789ca5092d3c5c2659ce37cff2ceb9c4c7fb95825f2d41931b3c4812228d9027883f67034bfd8240b2c6b081cb51b69b5cc68f))
(k 0xb9b84774ad030fc8b087a94c6238ee3585ecb4d3224ed0d697c6dae1930f3fd034be7e4588da841b0cc6309d719be76a0ac13c4e7089a94c66493a909ae78ad596689268f)))))
(b 159
(b 127
(b 98
(k 0x232f143c7712d43dae6fa468e8d744cb378c0ce74ac1eab53b9fa14afd739666f92b59e5b090b3cb4b57a9a2878204c7096f859b5d2b59d537e9ca1e2d756d0f4dc970b32392e3bd4ce14ae271b)
(k 0x3d54a9f9ca152df364fd4987aa9449b7d2ec515212e7d385264a96a238fe08f0f46c70c253f0d123c5d16b3))
(b 142
(b 100
(k 0x75c4c9d3fca92bd17334fd3c4d537c1eab53f612969e34310f969e26f9038999a8aa2ebd11312e12669fa6face97c64ed)
(k 0x3bc65b23d9da78982a3224b513cc901cd92eb2044b849b29b92682a5e2dab510f96a4282a26d93c4d537c9381a2e9722c4e99a609264b9465a83fdc6b54b4fd334df46d16b3))
(b 118
(k 0x2262d61e48a0a8da3a8a97a973d4e53f42952142505969fa295ea728408c25ed4626d72264992e5a92a76b7cb1)
(b 133
(k 0x22e7ed05293d451927130bf8ba1e28e0628c9389bc509052c254e89887a951948d131ecf15197a64b5c42503519664997a5f80eea551c0d2edf)
(k 0x87b8e266aa5cd729c22dbe59a1e538e6649e21d6ff46d170968d9668ba2d034b91e6b8df464473b4e73c43c55112e06598d13ac4b2ce129751ad493)))))
(b 89
(b 127
(k 0x28c1470974a1ef94450341432d92258f632d212d52ea594b499160cd2fcf48f11b9ea0a7751bd410523c454665a2681926f1)
(b 109
(k 0x37ce3314bf0cb739128b1cced1da479cea30473b516b30eb899e27e874a436d4bcb37c9da97)
(k 0x1471525cf522cdf3c40fd465992622ca324dcea123c285ea4552144d053e5d63e4db749fa3b5213f5196fb1448546629965f99235c749ea82b2d1e3d5133b4e94152e40d0544de2c1)))
(b 187
(b 157
(k 0x82b24e748d1949cff37c6f9ce7ca0a7ec5c25d7e709825a91e5396703)
(b 165
(k 0x2fcb529ce13148931c3d632a8a266f9ced9334d12723e851b7d4a4496a146b51f566d3)
(k 0x609aaff44d0f3b5053d4d30eb3d4f951887bd5a682912d10fb769d625adf224db474d134cc93b5fe34d133fdeab5167879d643d134f565535f26f93b43cfb44d2746496c0dead9)))
(k 0x1c6969da81c3cf144c4662688a2e13a8f2cca325d112a61ef919a768629463d9ce8bb64b589888b84cb45df21471145da6fd142609a613d89b855509389c3cd3475b209789b64c132de305))))))))⟩,
⟨(b 127
(b 117
(b 165
(b 103
(k 0x273112950b27a67c141276d4ae2282c842a7334ed4f5a62290a365995328c832cc9cbdd7b4ae4713)
(k 0x28ca12a4b52949192e549425282a25551ad4a595851c8de6850a15a94ad933c446421f60a3294b2d))
(b 109
(k 0xa1226958ee7f82ae4295c8d465d92e3f10a9f98ca5059a8d0b42a7e2d2a32ad214b54f7f9d412d9ec4ced1d4da7186f2ec97958ab1d4852cc69234a52de820c2a32bca525de709)
(b 179
(k 0x2374f4fd2d246ab35c2ae7ab325cbb28ca52bc6309ca6775918bb2bcb336867aaca32968227e55ccd2d79c243b95e08e572bca51956e0deab5d92f2b)
(b 186
(b 174
(k 0x25b0b216a5214e316e5da56ed4144ad054d65ab49da6cbcc3cc5f559023e8ee5194a5b854aed1e4b8e741)
(k 0x15665295212ec3fd0a809017694a5053d3b4a58582169b3d53e425141414147aa5766301bd26cf5595e5294675))
(k 0x49aa4ed25ca128c2856e51956528bb2bca515c63a49ae8f2cc730bb5495e509663a94619eab2dca128caf1d51e020eb74155acd2b3994b2d)))))
(b 108
(b 159
(k 0xb55dbfc934cc8f96a899fb230a5c356a99a369f89ec84ff404a5415138f91b20cbb7eb44d712d47d7691aa62ece154e369fa6709)
(b 110
(k 0x837eaa4ab24c0bcd215abc14b529a5fedf)
(k 0x102b534442843d4a9ea0caf0832961e7ea3e8d9764692e579d5a249c84950df92882c863e5aa2616b2144d1f195059ea1229705247130838da9652c85fa65976ab)))
(b 105
(b 110
(b 174
(k 0x13b0d27e96a0eecb2d4472ee7a6d5d48f25296a668da7e8cb7c4fd1e8da4699bcc4f5f2529b64aa268da3f2b)
(b 167
(k 0x2334f485bf0d276438de86a67113cd3f0e77e96a156a57991eb6c8c097116f9fa8983bc3511398a55acac8994a82a4244e571f)
(k 0x5f1cd2b21cfd37c3681a4ee3f959134adfa4796aa103f5aa3e28b1f1d4874ae1e06936cf52b889217e81f9dc6f23cb53f43bcae2723)))
(k 0x2aca30eaf325c1dde6558e650b2c6724413d36be54b44d1941522244fd37cb5908899c52d464fd20a89a33092d5e6bb))
(b 109
(k 0x43c8332c3f4fe65aac9711e9190f44c874050925da29fbcc408ee21c778994287877349fab71fe87a327da220ee873f4cb9185d683194ac9da568ca46f349612cf)
(b 110
(b 99
(b 174
(k 0xf30d926f1e9f942238ee2771f5ed5b48d33679bc3e942cb0473b99e8995640a372b)
(k 0x44c39e0a89bf4df040a25132861a549fa103194cd2b8887ecb42f4ac96c64ab4ce3eff0a11a4e61a4a140867aa4ab205fb2311f878ea6f913194ff4050b46e562a50e03bc05b27fc7d1b37e333f))
(k 0x40a4c7937c2150ea912b24ce69691e419bea1))
(k 0x3f50947d02d733cdf25475))))))
(b 135
(b 112
(b 88
(k 0x2b69684a4e7db0ccf03eabe1a6aa7e9ba4f5b2ad3b28e7da3ead85798655c2527444f747e766f07d4f63ed706f1a47b618379a44b5783da54ab4c8eb43)
(b 137
(k 0x142ed3cc994f483214651d5010969f52a1334b445091094aec26aa547d80b0c2232b464fa4c9aa2972b4c5114251926602ab)
(b 81
(k 0x4ad870151511042aa686579567b89aa850144656a9cb54b032b0cab86a3219ea1404f33b4ab848ed4ac3988cec455565782660a7690ac32ae02689526aa8b1f)
(k 0x4ac4ae2293932c3425192dcf333c0ab80b3cf368a2a6a8456571133d3f14b2ae564caba9fa6a2b4954165a6ac05871f))))
(b 124
(b 117
(k 0x42a044b646899f62033f455394b50b1f4838f92e47c0df114c92631c047d25d353b656ad2a4950e69191ea18404ea731953f8f8a9c25caa7131425133b67e4b9e21bc4c63f01424e542c8fa5e56ab)
(k 0x54bc44254a5592d2a56e939f64794ecb47c97))
(b 103
(b 117
(b 162
(k 0x14193c2d01435234c53b4750510d3aa222626595a9f2d042c2d15a0a0a80a631f14f564ea3652d405119e87d2b57b2fe5713)
(k 0x151425153cd2509713095cb53384a5c4ee227da7e78bb4285966fa2a8f906988a7afc93126a725e570d11f989329e9ca9da2696a224fe120cb31223133b54b95c0505))
(k 0x21a833c495a469689197d130a186a268ca2ae57ba7e232fb2628ac344ae5b0913baca9ea9c45bebf25c9991a3955e1f9aa3a902529326c82fabc848a2bf52ca52654247966cb))
(k 0x4b5e6f72cc5494232a1eb735d4b2b4226a172882a26768caa15b884a24835991e1073f544f123e88a128925680a6aa8889a2532319955a25b1f4142547596a7e735444a8da8f095c365a84b954ec3))))
(b 143
(b 109
(b 117
(b 99
(k 0x28693c24d9435070ff88a0e066a754cbf18c41cc2cf84d444b91e50a230b)
(b 155
(k 0x12195c350715192c44d5156262ab4fc6514e8d266a29ac250b)
(b 83
(k 0x95c34ad264a895e7bb022cb3d859b51524285aa28da1a6ca5c436c27984b9bc5712593a66a289)
(k 0x4caad1b5a52d3dc448fa6a86a318af03f538d629a5d0b46888a1b2b18cdb211313dea25d9328891265))))
(b 99
(k 0x1094d465234973aca1085c1dd63cd490654b4b6cf4fd352dca184b2c405e6a5a8a859562b285c253f4951d47c974459eff)
(b 105
(k 0x2246d3ce12cb214a10f341e3e88a3275a1abb059b2ea2429f288a3eff0ff3b9da2186a449c24b90a5095a21af3244ab12d7721)
(b 129
(k 0x4ba04f720c12e813e932cb10a318debb2427c8bb1b48942bfc12d2e2196e368ae8f9ca8d)
(k 0x12e81254bb12e5da34ab2147f88cbddd6509761e6952ac9b39cbb25d1abf12a42a2276a62928515e695224ab4c5fe99)))))
(b 117
(b 144
(k 0x849f450a2a90a1e42853cae12d9093cb50b7ba3e8da2a24b3d49d154ae1a2433d42d1f295157f8970972b3b612ab)
(b 186
(k 0x1530b23c33e621954a76a425da8497032bb55a5291e4b966d91c29092e8281d6728f194b310b9fa568a9fea995e4e2ee1a10b9ea626548cd97b890a56a9ab5daab)
(k 0xa70cf378ea56aacbb284484753e90a5286553d2b585054f43f50882a84539d484a95b25d888bdd0d21b2b224a50e18694a4ba7e95c2420aad7b92e52a1a479d5572d)))
(k 0x2ae464094287afccf23cad47c0ab8fb3d6e24255a2a8091e57c7d765fb54b3)))
(b 103
(b 129
(b 167
(b 186
(k 0x14ab709353a0242a2a15349a9ce515e42c32bc198962a88a1fa624850d50d013a93242902bb)
(b 109
(k 0x85a0292a2a8c9b449cea41a2432a5c4f62290a2a8cbdd0d24e7ea629195390a4a8c906a5)
(k 0x756194a0cabb9da3c88a1698a9699a468ca2a4656f53d5b4dd2b4ce42fd065809ee27abf195214654b2de22528194debb14f908cb6d0963294b3986b7c4250d6584867b0d42ca561a32e5)))
(k 0x2932b25c8d101409fa5ab8491a3ef71398490a8692a7bb7c84a168da468aa1a4050d42b0c619ee91a2a12b6d47e1a8dc844796e429266897e12f251bccb23465a94813956af9))
(b 137
(b 159
(k 0x54d1302eda331809da8ca271f41d3315183861ab6171b1199ca562fd4f30cd190a668dc3450d1942e3695a661db1b4ad0d4cd192ee72899192955f9691947d3f54d334ae0309)
(b 155
(k 0x2424994284abca521244cfd424a115392c450b406b210d8cabd312955b909324650d4850b9eafc223554fe2686a024850144e62242fd5562a4e5254c5532733d84a16c3)
(b 117
(k 0x1271339ea4a98c352b4551f14eaa9fa528295fb759c81d56aa715389ce67b1110ba4a63012868f853ceb3d86a0252a6321)
(k 0x1312d4cb2dcbb1117ea6686a6280afd212229cab278a2aa590a4a865c351f3f642af1195aa4abaa42142bf7e932a5))))
(b 125
(k 0x12e5791aff2ec8993d44d21435ee7e8973dd1f52c6f090bdd013a8a252932837f9f25dacc133394ad09485d2a79fa528a1ce4f1434a53de0a72865425134354f3f5e6c3)
(b 133
(b 117
(b 155
(k 0x212f323c849e6b52653d41482a5679a7290a7a4cc7c3cd0928a623a9322667a5985bcee42d553195c4c2471354e7288a2a44d1152d3d9584e6d31541d1b44642fd)
(k 0x4ac86933312b485202898c3092a2fd27a3a94a369ee1ef217e93305))
(k 0xcb262898813f47ec14a5659ca2228abf49912186a2696bcc98c15eebf384b3))
(k 0x5251f44ca4c244ad5e52a0a4c8aac4d0b525254f4b53c4a894a7ba1b2d0a7bde7b21226a4a83013a8afc44a512388a3e9694a82bddfaff)))))
(b 99
(b 133
(b 159
(b 117
(k 0x19c8fa1a8d9443ba1b2b4050f12d89a028da1e990651cd125396a47c2491a12fd)
(k 0x20d13484f732ca72547d23665a129f9eeb533c2366939c6565adcad09fc4d0d2552d7b99611ba9c253f20cf7435bebf))
(k 0x2925bb2cbf1fa5a848dee65afd3f5b9c26ba965699e0776fa76499128891f392d46561966ed))
(b 117
(k 0x42dd679b3c424c676a16214894047d264848ee4c9d275cb43b9ab0b7fad4a1)
(k 0x284484ed5fa96838237095fd152d4052179ad44494e08fc049767bfced5a9364a95ed53a41fa3a9aa67bfc8492e9fa56808a8c3d0d405fe7b8ff44e42f35a942d1)))
(b 125
k0
(b 155
(b 117
(k 0x5994ed9091a1349414996c9aa6d33cbb0bb6f8ba4cc2c09742b556a5994e46cbf2dcb36c95ef3111256a208153bf47337c951942b6a2b56c9e2859768d)
(k 0x16e7991aaf26479966d904b254832dc90a15235ab54cf))
(b 129
(k 0x1bea70759ec8f4ed52a4875c7d096faecd932cbf0c33b8f71bcbb30e2a848bf2ec9775857aec4861a80b0d0ab5)
(k 0x48497404f74349932c40566659ee46844bad094053161ad403a932775abdd7e5983de5aa72646546c53a24b36195ad9))))))))),
(b 96
(b 137
(b 188
(k 0x39d270743d0b050c4d2152dfa8c92a6c98253a1e58e0679cac76b5c34dfe7e96e539826c9e717055a951e508ee142ff1dd0969b2c23e26559fe4aa1e96a0e03fd64ef135094e514f14650f2a582f7)
(b 192
(k 0x1e27ec4cff1ce26eb4bc54511355942fd3adef0b365213cd0f14a859d6899da9f9e7090d3909e28598303)
(k 0x1133ad033fd093f41572d304a189852bccd3514c184ced1758c3fcd393a5aa29e25090f49d314f47d859c203eac4a569bf50f3ccff8b8f116ccb384c1286074b)))
(b 165
(b 127
(k 0x2173744ccf2927bcece711390a728792173a2ea29e285ac72b40c5ea72509f273a5a87a1632d394b50b67a43231234ae1e8ca0624ce98b94b4b)
(k 0xa13dce73c47c92342c8940c4ae4681bc59e1c2f925d213c55639ced50b5490a1e425c2469ae8c9e20eef9485630655e94a589434b8b92ed9))
(b 144
(k 0x20683b541f3236a92e78a2e7bb3c4469a8e95e5ea26d329cc106bc45f2d9)
(b 179
(k 0xe6bd43ce30f7789ce71bacdb246959e24b5234f4af4accf7b9d685a0e87ba41d6e17c9a650a4e73a1e83850badf6d9)
(b 88
(b 200
(k 0x74b4ce37b9ff113ac6ba227bc1c0e970be5aa6c9a709)
(k 0x3dc0f774c3e5a839b275becf10132e987b4cd53665a1f6e9354f941ceb36503a4d2c1d2ff0ff8ca0683bc4e33acd9a48789fed3354f938d073acf33665b23))
(k 0x83cbd09365635ac385aa6cbec6a9ee6b9426cc8d030e9255aa292d540cf74ede27c9d617af941db29d))))))
(b 86
(b 124
(b 165
(k 0x42d967db54d353d6f44cd93453b16f9585d9c2d5286866c9a7092466894a50a2717)
(k 0x1436acb4fb44cd13b4e942d07081749a21530975a3a6c9ca83be41132d274e56aa1e4c9234b4cd7495269875a5c73274e568bfc89a2e96a869ba7687a1683883ced4b54d2344e22f1))
(b 103
(b 165
(b 187
(k 0x2dedf958a3e9cd1a1a9e919b3090e76f9a676c6d4b3ec296df528d137e8689c5cf7)
(k 0x226f1344d51237f9eeb48a192d4b8ba3c769a6529ee8b87bc2d17a5a8437e3689a7285a76a59a27bb842268cc6dbed9))
(b 173
(k 0x14349d2d7fa42d5364d12326a9a2889cef138c799d2669231cc8f0f1369a33b6abdc90a3673a6e88a4e276a3564d144deedf)
(b 157
(k 0x60d2e7a7fb7d134653b16b4b53b524e57f8e944c4f5311aaa6df355ef1146cf3)
(k 0x2a4f3475fed538ced36513143908aaa22a3264a5a5a9eb45fe6ca26df0102e184cf5f2959426fa3a8ba964ec4b612a5c8d17284df345fe7da16e9))))
(b 110
(k 0x12b254e7044e16fd6f9eea10445bef7789d271a1ec11be70889b84df8ba2284b64899426f9521bea524ca93dd237e9fed3)
(b 97
k0
(b 159
(k 0x84a2f213c4f729c4b5aa789fa6fa36e109db460ec114348e0e37d138ba5670a1e25aa543c7914a4ab7c8d849ced9)
(k 0x84bad76d138d0b43ced07d5d8a569bf4a930411ebb43da27698e6fbc437e22859127c86abe4f137c967194e0afa4a3c8144c3dd1357ba425a4e276f112dee84b7d821e32725db307))))))
(b 76
(b 110
(b 162
(k 0x8886fb4d0e50d2cc922e7e94283a266fd6ca4a9ed1878b2edf3acd5438f141d453f444c3f40a848fadc8c22250b7e26709a68ccec899e26a9d685889a22f1515be8e86fc2c6f95e50b4cd5485fb2b)
(b 192
(k 0x1d6669a66abe4ff226f13ed0b4750f0a128dfedf0ed67878b9ca55450b6f9f2093131e4a16c9d20faa32c4a912c849525096293089a1dbe50a95a6fd)
(b 182
(k 0x3a4fd3acf12c4a9334e31fe1528148c933c4ff699cedf)
(k 0x222e134d4b16ccb0d339dfa9f9967fc246f9a62da7e879fe102f1285961beff70889bf507424e1adc8c6c815dfa5b6f9920d9a9a42fd4fcf169869a1cc965814adf7ec4dc31b))))
(b 124
(b 90
(b 92
(k 0xee26818b7c5dfa51dca71aae39cad3b)
(k 0xed91a2ef121e8183e8ba841e29d8cb843f94a8c98e6893abb0f143c6d8ba16898a981a12d314b36afaa3a264bd4744e561d317284432747351e4606578a747f394d32a4899cda2f7))
(k 0xa12b49d23c971cc1d66aa1c5756ce94798e718425aa719d32b4bb2c3acaf34d0e3652e54b1410d027ea068b9961ef2b394993f94a0d97e9ca7f9da6d9c674cad2ebf))
(b 103
(b 137
(b 173
(k 0x1fa8cd452732c4994665b9c51a76979a256e46f7)
(k 0x7bcb4ed3a51142c91aaa8e92d689d2ff131739da222ed7ba2679a32f136448e26a5851d2d0948e168ca2e1b2a525d19524a1334ed8d90344c9712b73a470945e42fd))
(b 165
(k 0xa10a35090a3c9e28e8e2d32a51748451b4450b648c9ee90a927f9e2d5)
(k 0x4edee68abcf304ddeee33ce0e8ca2268a0685b5471b64d336ced0cd83a328da2e7da1684a3a89851b34d344c7fcb4d9408f73b51350ba41b6a3356228da2e85a0615ed336626f1)))
(b 159
(k 0x1532d2bd45334fd41cd137c44dee8da2e8199273bc4899be91a2e70a1e5451b35ce558d5b37d2352e06276969aea537e12d9)
(b 173
(k 0x216639c6c51aa7494a7589dbe4e33edee6fa32bb0817ca267598e5d9c66694a64a8435cdf39ca1899f2d9)
(k 0x1eee940cdf07bb7e167cbf4d106fc2d137b9f234e0662bc511068c4dd6819b6859c676a1e1ee9ec451b45d0b43cdf40de269852a84f72bceb2a489384c531ccd34452b4dfb21))))))
(b 206
(b 165
(b 103
(b 46
(k 0x5497c16e2e8f2ecb332c7f1acc525c569c26fa62a5869adcbb52cf725e2e93)
(k 0x13991c4d4b3ed1d46521070dfea6a486fd56ce95a9690c6c54e7285aae959f2a8a929682954649b7cad90c24296935f9665696e4b94f17))
(b 110
(k 0xe7859c28baa21db7c2371939e26324931f4a129c7b8bb640ae933e88e549461465497ce711d0e22f4321ce715d1ed3)
(k 0x859f2bb29d5131485b4c37dce7699a29c3ddf2789da44aece16a98e176a569c846290f0934eb8425d8adf08bd457a64a32f16c9cef3)))
(b 159
(k 0x67b45e26fa8a8ea328bbdcd925a54a8a689be049c6dc32d39429d4a4b966df6c95155d1378c0c294c5515be6a94e7599e449a28798309)
(b 157
(k 0x9696e4aceb54d5b5153b4b50f899caf746c4ad2f50dbf0b0df6da26a1873c2d13559a62432d44d9f03)
(b 163
(k 0x212509568eb549090b2a4d144d9e62912eb34cb70cf75b64ab96e2db2b464eb4bc709ef3d89a16e9)
(k 0x33ce94b4a138cb72640eda5b3e5aa4c3d1d5150b05c5d276cb61e3ae265599afb087a56cf75c0d09)))))
(b 216
(b 46
(b 88
(b 110
(k 0xf748d0759ce14ed3f44c37e26659c31b10b5e9126999317)
(k 0x22ecf5d9ecab045cea55b55766c9a625ef73845d942789a71767a4c41e36919f68499e5db145087ea952141c294f639a84ea799520b1284f6d53ace92a4fb6783c942e93c483a120db54df1cd56cb))
(b 90
(k 0x206df28517166d30ab56a1687a06e11fcf70a15e9e26992f2167ba5a32a971741d093ecfe56b3c42e06058bc5fad51177bb4489908ab7083dcead55087bc5d0742d9ebb)
(k 0x96a51aa6f95e589520a53f96236b2d03509ec9d142284bb11265bccf62ace683acc275e6ad2fcb7)))
(b 103
k0
(b 66
(b 124
(k 0x25afb29d2b44cad41c2d996479ee70c8cbb0709a65b49abe11ed5659b309)
(k 0x3c5033f41faf785a06789f2e11ee7f9d6859da7c851b4c897e86fc8d1340de3210d9629467f8a77b9963e4e33ad033c51b37d77070cd399ce4a896a24f14ed135d98a6f98214e47b84d737db2f3))
(b 110
(k 0x11cb30f791a2e33ca613a89264a1239ec62a4ca71137ea463662e42d2345d13285ee8f)
(b 124
(k 0x4e9fcfd425131ace5314a702c5eecb3da1262a468f)
(b 159
(k 0xf139c950d5499d670aecc537cc1109969268b9ca899bed9)
(b 173
(k 0x24ca73146b22465b042ecfe5391e39a84314fe538e64792cd90f74998a6b88f6581edd7033dd7659)
(k 0x7ebc51b45d0f3b4e93e4e30fd6f9d3131a2759c6819be43d0337de2898162936a9be50aeca7315fb21))))))))
(b 103
k0
(b 66
(b 226
(b 124
(k 0x12b7ea2669a4265c0cf73953b081bc5267f9c27bc443865a7eaa6739b2729a709)
(b 159
(k 0x225034ad1729d1b294e509381a126fb64c14dcf7)
(k 0xe73f53742442d7660a426c9e3433dc3c5f2859d67d9177e9821f2d53c4f744ce337d0334c1eea1b557669bf64239c719be759e29b8f6bb2f48929cc53de0e75)))
(b 124
(k 0x4ae267da4d7723ce54ec959e27f9ef1157d4332c57e561d6ff32e86699b30912e78a968c9a6529ce5d99703)
(b 159
(k 0x30543364f74ec242fda1a770952ce51fa849be8394a959cb1b)
(k 0xeb7cc0cc143cfb4443de267ea1e88bc4345d66f852b4c897e889bdd0378c84255be3dcfb40cf946c909e26fa07435d8f93c50f2043dde2df60878d24fd37db307))))
(b 110
(k 0x1c68b9fa97d2d0927e719ef430d9588f6538a7899c72b1d6aca16839e242ceb899c71b)
(b 124
(k 0x8f658f74341cfb0875fc5cf744d11)
(k 0x46d4b0cb81d0cbd3dc759e289a06549be1daa1aedfa22efd44c385d6789aa69c0d11978df50c24de2e72f4f7839d4296fd8ba868985d98b4384a0e286bb314c18d9eef3))))))))))⟩⟩,
⟨⟨(b 153
(b 124
(b 123
(k 0xb740d070bb4995a5b9629f8a724d292dcb195c253313d5395a7ab029496e0c6a58595e81a67231165d8f6569265b89322cb74fe6a285077b841a9cad2dc5bac6031f)
(b 186
(k 0x162a127c8b24c8d254c724e7ba320dab72b49f344bb1fea282962b90ad20c9f21c86049c7ab47f498c620c4a5c241995014fcc32d516a5)
(k 0x8ca0ab92168ca068291a639ee32d2b42d3740c32d2b22e5292a6658c24197294f9166ea672352bf41128b2557258841a9c9fa2d6b404d13754a5bad4c1)))
(b 117
(b 123
(k 0x4f51699c5d353d5074140fe66828d66e8183732dc25174ad0b45c9c49e1696a7a7b9399ac7c418a28aa8b539765b94685c3428e66858459472b4c5032c61a31a0e0daa70a995a7335214b18fa2f01)
(b 95
(k 0x49c7d4151f28449e128b828ed32786a0a107273750b8fb040f6c12954e0fab12953e13584a3ec12952d4354733051d5d4999a1698a5a87895a954945d0f4f5314b61a524b14c5392963f01)
(b 109
(k 0x569468503b95546405163e93ea51e4809065292a56880a0d3eb1)
(k 0x13321e99a1aa54f531414147511f4a1405314d54a4a8539eaa5a7e4fa2c9fa02b71532f88e9982fa148380a8d831f2168f92d4e52342d175291afd))))
(b 110
(b 123
(k 0x1299ac2505183173844fd8270c7caca169e92ab4982204a728caf2553da29630d24a4253d4c52b86a5a14f352c63e85a2f01)
(k 0x246813f49547c7d414a13d426a91a75aa4c9464f96620e519cc6d4d50111991a063e7ab04b52162128f9a4793c4fd40878d2d754053a2630142d455d56ab1))
(b 173
(b 186
(b 169
(k 0x22d665195ec11599da86a5aca4c535594a7a8a94305463f95e56976cd)
(k 0x27ea5604c71169f98e859727d14a98a6a9fad2a10a8a7f594d4d15299a91a16e11667095a4fa162ed591b50b52d2327cd14594313b259072734546c1))
(b 123
(k 0x9aa86a2ca49cc5d0b4dd4b3ecf705b849c2419460a156964831b41b67a9db04e145c9c4e66a56d3d20e4e7bc8c55e0291a9e8b8516b259385012b6b38962cd0650a8e4f0d)
(k 0x28cc70a2d4652a54c40c30d9a9a291b042a7095154a8ca16fd13186972504d14c551529bab50e1529f68ba464aa6249e0a6e9254a52315752982c0a0b274c61a9d)))
(b 96
(b 201
(k 0x8f9fab348ca10e94ea8a449fa5a942b90894d63e3c4c94d5252253a74952c1)
(b 208
(b 107
(k 0x45d0665a3e811e29d22eb526c3c63285a3efd)
(k 0x47d327eaccaf10574a8a4a9fa7896ab90fd1ccb50459fc738fa06868edc23f4b54d8ee4148b2d5330e18cacca131d06a509196e764fcf55ac814063e65a06c1))
(b 107
(k 0x30428a7d349e2808838fa04809e292a7420ce729666fd07f528d641992b5)
(k 0x1fb052d41fd6a56902578655490a1f4a15a447dc2509fdfa10733124a7374354ea94116e92a63e4953514c20dd254c9c4ce1af14eb0479))))
(k 0x4042d61a80acc7b24d053542750380a46206b3404c9246ad2ee2e095a2912b329ca942cbb86b34a484c9ccd7354bb2b53b8f99214f1748c808d22a95274c359ac1))))))
(b 149
(b 123
(b 110
(b 182
k0
(b 161
(k 0x1193dc4660296a671f07bc7e7695a671108355a6260a8b0d)
(k 0x2331f424205364a94f0d4441cc614cd2a46899a3f194053d4ea9626719434814054b444b7352224d5434053949515425114ae1a20d115055b55d2b8f8a0c25154449ec3666a3)))
(b 124
(k 0x13346a9cbb2a4e1095c452324a922fa2e2bcb92245f404a72a4ab8f88cabe66930c3809765c837a555a4496a549568b)
(b 117
(b 98
(k 0x93c242067b114dc4b623333bc29e029c9a660a6b1f20295a7a0a2a71ed030d)
(k 0x18d4aad2cc77c353345c4b612809231dd0d88a2e99a4c47d4a869074cca2a668fd64da06d88a9cb5274ad2966a111accb5ea26639a9c5711c7717cad47e468b))
(b 103
(b 98
(k 0x246f7445014dd0905295e228482e6325756c874246f93a6e8b02f9ae4eef08d609068c9a635e0284c7c27b2352dc22f90664a030d0833f9a6528be1fc836492623f194450d21b6748cdf33)
(b 86
(k 0x23eb314ea59fcc116cad3d459a0e9ea665395b230e1529068691f69a2a2f9ee3dd5b59)
(k 0x3054a52d3348cef5993a3ba1a53a0c2668359a4c49dde8894a69ad608bccc72c9385113f9ea3261a266d734e469b)))
(b 173
(b 98
(k 0x4dd1147d0143482a7a60c9c4063e84a2277893aee1a4b111458a5c04c18f8ab94c9549e1a83)
(k 0x29cad2950d23e8aa228c87098257a2e4e4a880c7d1149c93a329ea3e56a2cefb59b493a8aa5af6ab9c2889fc232ad29cc141a4e49936869c323))
(k 0x1495a982a327505324932a435a0295a2e60a2264ab44054b8fa3207ea386a2e11b19444c143646b3))))))
(b 99
(b 173
(k 0x49c202408f4954fd5a608aa53c7d0d1498fa4a96a6224c8b4649549ed66d21a8f91947d49a8983231437ea3e2052d4a9094b4b593a8c91a3280a2e88a4e2a29f29d0155c9328e3e7f)
(b 117
(k 0x12392a830b26a14645c9e62b5091cd6d29d2468f85a66b2b4c6228bbf422c83a4886d250b202a9cc4e6222dd22d171f51f20dfa203514e92b2d)
(b 103
(k 0xa59ea94a031f2a25b4073278fa675980ad31949422da25c632c89aa85a4b2d05a62359506328ba469483ed061692859e23514cd1752e5afd)
(k 0x24c46627126b691ba7e90341404999028f96a5493a4ed3380c640fd26acd0695847ed683569732d11f16ca31fc631ed0d45dc24d9823b825a7e93492ad31c852a4c1274b51c27f419974b))))
(b 115
(b 95
(k 0x9707214ab519426796ed51497b90ab94140b945c1cda3da6a2d30d47d014153551b0cd1)
(k 0x17d56af0ab27d1609e97d56f751ae45bb54830839568d519425393e0beab48ca733d5e20b2722a42a0e9ebdcc95c8f540420d56a34fd234d58673))
(b 171
(k 0x2671945d1524e869ee7aa6b3b14b64a2a8caa2638565ee94aad155051922307274d15c9871f1197ba6663a529293a84a2e4953345d1146556fd)
(b 91
(k 0x80d841966d1955e46c65314b441dee5b92d2d439aacb3274b79e9020e69f2dcab13e8fa5a4ebdcb320632b9051a751f9ea169a96a21ab90c4d74d662c3)
(b 83
(b 117
(k 0x8b15134e228f95625b3186a1680a8c859faf521a4f93a27a7324cb5275a66795b23)
(k 0x4f91a4655e98b1c81354b71c23996e7e95a539265a93a9e87b91b1f2759e40ae49eb02405294e5234555e7a8d246a8292a1611988d454142d1748dfaab))
(k 0x4f8ba86946648a315c9d2855783a825bae43f56a6a91a08d28e32c95593a1269d1193d9ee9f234a12040f2539b4965095a4fc1c2dd4667844cdd071753e1468127c8d24d57415c95e65)))))))
(b 157
(b 165
(k 0x65099c0da2c92e5514147b39cc7055cce321174fccca16498673ac42acb152e469ba56828a5a7cb1544c32ac4c5669b98627b0382cce2e85842accc31547d0fb0531cb12de22d3)
(b 109
(k 0x4c9b453916699665c9a2579948d098a8cda5c8262b951b0c8126cb76999e8531c5ca5416ec946525234a726daab1)
(b 95
(b 207
(k 0xb908555a626195e29c9f22c9a86eb73242590a4f90d48c9f1ecde3ca8d82d5)
(k 0xc3344588b13049f5195e183192c52b4456ed518621aa34c5230baa08f6b16a95e5c8247255bb04b124cd32bcb931d378c9a2222d34d60b3b))
(k 0x131414d52e4d1050c1d19aca6a919324f9a2c108cb247b435aa8ea8257a0a5c986b1))))
(b 127
(b 117
(k 0x169504ab0af82cb4b700d733406c28551ad42ad4a1423ed84b52950afd1524994252852ccd1142d014dd46cd)
(b 110
(k 0xb908cac4d23ea2257bf4b509588e4acce1286a3e536224451949602cd)
(k 0x52accaf0e12c45552ad43f90a294af2e48cac46b2d696fd0732d5191246952972b6892a8cb324d9a4e5672c45656a92b348554411711a884cea3113f8d250a95faab)))
(b 123
(k 0x20c9b29c8b22a4652988a7e06554d2c8526602b7080abca92ad264394e58916cf)
(b 109
(k 0x32b8525174cb234f730c10eab5b93e3f99e53936b12e4891018c880c447d61a163848b29ccb26d562148b27d9ea5)
(k 0x98b0caf2dc30d565b9326794e8c95e52b0424d525c98252932126a955994232653dcc342a622a9722ac6527cc333d6219f41444c3222678fe8fa46ab4654afd))))))),
(b 124
(b 92
(b 161
(b 204
(k 0x42ce151d3b61cff0398645f559428aa165d854aac89284d932a4c5acc73f)
(k 0x11913e8c89fc64873f505445a63b9773b39cb18849cf5942ea6c39d296a7ea7adea3ad627e652ecff4ed478c90924c7353c771114252da9ad64b0a55a9526569cace5))
(b 167
(b 143
(k 0xca113944b6d61d28adad2da8caca105dd6b51759429ca3a4fe2a243774165b43)
(k 0x5ad2d224a115160a2a969152d507b5a16d534c22ac36d9a67e85aea250cac759433b74c4c25aeb958749cb3b28296896d4dd72b14ea216aeb4b495475152ae86d1))
(k 0xa1a8f2b54d334ec45e87073650b08bb8e8674a77051218b9a68e9d6749534ace93ae26fd)))
(b 112
(k 0x1fa43225511ed271ce3d9d631d6c930f53da32498c6799fa126f53f5ce1eaab69cac839fa859a66da0a718478fe49a24d31edfe152d3264b51b67b1d661932631aa50a4deb43)
(b 142
(k 0xd50a57a9c614ad538dfe68a0b430eb7f9c642ce944d0538dea849a327044bd5aa4c9d285a0a7e9565ac647f9e60eea91945595c0e623938f69f465ead3)
(k 0x1b49594e8b88ea113fa1a2e239c6959123fc333944b3ed051ee4e4fb0c6893e6ca1e829221ea530711d8a64c9427f0a17a9d2549226895c7e95268a1e82a7e771988ed3))))
(b 96
(b 88
(k 0xf510ca507496da68cc5c1ead32195634dda7eb5c4ecf629ab6e139c0bd561b2bfcfcab4dd6b919ceb7894b9d515ac2dcfc2daac53ad8ab9d8c11ea96a0a799da859fad3364828326baae96f7)
(b 100
(k 0x11965cd7224ed030d6b2b7f9b28882370a0e6ba0a39c9c6fb9d231136c9be9f837e26e72acdb1feb62982d9be3fdbd634fd4709fb0d156f9d2b1a2230ca16cc4e56186c14441cde689b6646f7)
(b 58
(b 148
(k 0x9745c1e7237aa0e949122d4df5092ef7)
(b 196
(k 0xab224e11ec2d66d709af2727e55bb41ea7d609422a2ff3f4ed4155644cf51829380c9d66da8a5a76bfd6a97)
(b 208
(k 0x6fc843de42b55142adee93a851107fc9dc28b9ae30ce9224b541deec1074b04a17f98688a3a798e13050b445ea828f735ca116d2b45dfad3)
(k 0x3dcf53cced0f789a16a1414ff41d1111948dfe889c679a0e3d4e941dee82b0483a568ba461eb2341cfd38cf3415eed9))))
(b 46
(k 0x8cba4ed354f337d2d38c4153b7a869e5d3f2262671ccc1ea652adee194d9224ed93d2c6c92e87860bdc976f9120f5329bef725ced45da6e7)
(k 0x44d3b3fc16b277f9fa88a0a55d2c5adfe20ad37a855dac894fe26719db33)))))
(b 103
(b 112
(b 54
(b 137
(k 0x7fad4353f5153ed1341c7fa26859da8a8ee8392e7e8bf110f51f92ee110248b044859a85a26619132332752dfe39c73c4dfa798fd455da7d)
(k 0xff41cd14751530c7b922e336c4780135369ad6223dd8214b185a671ad47d909c2f50e73dde683a226698222af739d11464af2eea3a96a9c85ead5))
(b 48
(k 0xf569c8507284e30ff40a0e719fad536c4cab276a428583ee0cb57f9e639ced16d49ab72134cb37e83ed0d2739e0edf)
(k 0x1be33354086e725cfa2989110d4b3b83ea9621876032fa4c2f03b696535a8fa7b92eb3)))
(b 92
(b 161
(k 0x3307d6f95a5a8e63f11e57044872cc12bb5a42df3dd633a4e13fd4e99861a9c7d2d4c1a9a764b)
(k 0x44d15474e9364d138d09159749a3051d2689c707354185d2133131b453345be579426abf4309aa1272587ea70c353c4dbe23da2699c6ff))
(b 162
(b 100
(b 54
(k 0x1056ca35211945135c4e52d74a426c8dac3060c9cd9a1a56a99c22babfaa7434ae22df)
(k 0x3640fadf2d8a632a1c732cc930642f05a96dbe6a9866c8a239e260bdea918cc3d5b27496a709fa0f25f1b46ca223e96c6c945be3f))
(k 0x4a1c1e45b194968f58c930fc36402498320aaa1144b51f85e7739c219261f8321585e222e93f4d541d152a6a1a5a8aa96df0f26fa2630b64965f037cca873b9112fab402f889829094e96b3))
(b 142
(k 0xa595d4a430f56fbb452cff37cae43c9c3d45321c3f3a6369187a90cffa5a663f547244e344d2349c49dc68c913295a676bd45eb30872d87a9ff273f53d3ccd53648944c96a7)
(b 132
(k 0x41d4aa728cfd364529b2569126996650ba4db061c84c16f9d250a0eed)
(k 0x53a947a8f512c7f1953f538a636b7c8f284d304acee47c9c5f50d86256ad2163b4a539e5683a9c5f6f87ea1cb56996c17d4e5291a61942739a717))))))
(b 117
(b 112
(b 155
(k 0x40b049534c4b89e204751c4963b8a192f2111d1131ad4a1)
(b 127
(k 0x445029091ef5514c136cfd)
(b 162
(k 0x505ead543d0544cff1438aa0a96a9687a1668b6cfd0658598e899a260bac1a58241d135a942e3)
(k 0xc1444b57fcac41dc67a87ac84953cc8f38c25b04a14ba0b4320a37d1112e6a9d6c138c894b4a17f8066a76f9f46525489284b50c16facd057a9af27))))
(b 100
(b 155
(k 0x256e929a7e85ad440a3685a7ec128489)
(b 162
(k 0x1d713414ff445211056ccb43aa269098232a048942c44db272885bd68697089caeb33f)
(k 0x44cf304b6094aff4b51d2252341d051fe449ea82a1602594d82ff3f5054bd0c82825e164b415ea111959824b7f9af27)))
(b 92
(k 0x44636998e91ead3364fab3017b0454d1b5a91cd959a24952845f23c77)
(b 108
(k 0x3b48934c255c27b8fa6c94c1eeb570a7e198fa2f0449cd82032c1dee76d2d1b4cd6a2049922495698fa47)
(k 0x25a8da4e5091c302f7609425f35c306d6a1a166b8ae8f076c456a6b9b27b92677023dda3e8ca575a912529ee24e2fa948923c44bb411e962fbdd82ad)))))
(b 159
(b 112
(b 54
(k 0x15e548cad550c73912d131ced38cdf1077ba32b58da73a267683ae56653b5434bad4243537a9da7fa264c9beb583fce34b505a2d31076a9a2878d28aa26719d6c1)
(b 108
(k 0x41d83122608fb431c248982698f6348fb4b)
(b 48
(k 0x16af7254d30b585a2a689a67d0f75aa2a71b843f583499ee758ff44d173b56a82c8420ed57ba0a8793ac1)
(k 0x485ce769a608d6c2f04fe26f739dd72b1ee7592e47a0a23cc11e86abdd3738cdf414d12045f43083b34d3195ee38521304d123dd67e8345822d95a2f409be7b121448fa8a9a693))))
(b 127
(k 0x5f11b40ab69ba0a470a97a9a2f7054ad61e25d4b7a8e24a9be12ef558c1f5534b2983d5024b8a689ad4d9296d137c9523acc8f)
(b 142
(k 0x60b8cf50ff8ab54a942ced3f4df1fe369ee6a9be7ea1e899da5294312d1b4bad444e124b90941686226fd48d3b8c84b44cb3415eed9)
(b 92
(k 0x4cc25a569d91d433dc770df539f4e71a27f9c6c123c2ce3695a2e73a860bd6350cb37ba76d9)
(k 0x121234d11f4b323d6a14cd517c455fe839e58220a53bd51714e32a5b074fd136cbdc8994a90853d454314b59bddb2859dadf)))))
(b 89
(b 112
(k 0x1130305eecd838739132149e26eb4650521e7b92139cc11ed192ce0e82b8cd31ee908e744d21183196f9aa334c1485c6829193dd4b414932a5a6f51be2970b485ea25acd83a0a8a9faed)
(k 0x12102f7b9ce51a16448eeb535c8f0473ed5a708a5c2ce723c5f7b9ae82b0411dcea11214acf77a9d26b9a2d3))
(b 173
(b 97
k0
(b 112
(k 0x16a7ab54df1a4ad3acc73441be493e96a76c84e31d66a8d2c1113354eb224a9344ed3e8e34854337d13102ed5a82bdaaf51b4d144ced25ce31a5824b)
(b 133
(k 0x97065478a693b5c77224e74fd1708e3b94e4b88f29c9725a7ef7)
(k 0x85bdc29dbe0df598ee539d5ee8b91e226df4bad4d70b597ca72cdee2244b3fd2e6b89746ce742cb314ca31468596a4e95e52a36598f54b92dbec1))))
(b 161
(k 0x549f4895943dd7673a2644b44959aa758da8c94a769c26fa7eb50a749a22d9)
(k 0xd14f4fb224a93dce344d0b414d905cebaadb44fb89a5271a128283dd76d114a7bad5feeb06fa8da675a2644873c4db2fd)))))))))⟩,
⟨(b 186
(b 110
(b 202
(k 0x5d8be479bc1a54a729b66683fe66cd34c85234c3378d9599428329c335aa60891b34856994e6ca1c48d56679b22326f3345721ccf23da693)
(b 103
(k 0x126d3669938f162379a72b2b659b84db0ae67869284934795a538cd2b49348c992fbdcbb)
(b 169
(k 0xcfa1ac6296ff56d078f0ca52b8452dfe4991e6094e5694244bdc2b5066992662824d066542d9e53cac529aabb)
(k 0x182f3414bb4c4f712b395ee879930b10b3e92b42cf72ed827091211243bfd0928493699b3554840de43b4cc1959426fa5a14ad33248f7091114b6791f0b484a77b83db4cdb3557729))))
(b 98
(b 103
(k 0x7bb24831bca11a4b536c9331417d263790647a4232b0cbb)
(k 0x20d622aa168092e71ad4d936ca1324c30a5629625999a3350617c6520d865ab4c096857b8f61944b3791e3ccc32845f1d52e11b2b8546f41b04424df529aa719826d86530586bb))
(b 82
(b 206
(k 0x294f334cd7186db1828095669a0acd069b3d865d96a6bc7404d37b355a4990ea10ab6f833542d329cb52ecd90a8cd2d4bb404d921c76b3)
(b 50
(k 0xa13d9ae4790e4f24c8d976b34ed6b25d330a530cab33cb521cbd3655a1d5a51ecd55d926194a12ec86a0290aac3ccd28c8a243b4d678f)
(k 0x16acd36c3194e43932c12c4ab34c3f4b52ac871da426cacc15)))
(b 90
(k 0xd39fb14f72acad2cca735c63d9e19e91b0d56449b25890c052bccca7eb4ce36294e66850acc97384d32c4bd315562ac095c254ac532b4cdb2f59f47)
(k 0xe330576509a64790c23cc63fb1e1bf0b2c414a9768bcc30d824695ee312221231b0cc92951e678fed32ae8ec5)))))
(b 176
(b 123
(b 103
(k 0xd2cb47bfc1a5eea3424d1284bf0a137a6cb30c32f8ae4391e53966932223aa66268d27ba560be871454283)
(k 0x186ff9ea0aa105b9bd626591e1d4b328506b50a7269464790a4d8cb26d426887fa6d0b404bf0ce8d936a134506c108f8084f4ad3626d2659830666ff21c932dd06d3))
(b 137
(b 159
(k 0xb52acd93ac6910b0b24cc5257010c32cd566994b21)
(k 0x2fc30ca2438ea57b04b3294ab020cc375afca56096a469314f5253052146556ff0a59091ad3042afcb7418f64994e61849c653152cc332d56db))
(b 144
(k 0x689fef10ff60956959ee6cbccd54650b085609565898a2ac833dc9761b8ccb0832fc4d285829692b304b125af732d054c556db)
(b 109
(k 0x21d825d20c692347517e7590e5b936c90d341a5ab303abfd5646a6290842afdc6d511e839464d9069096ea5)
(k 0x156c33ccd12c4d9294122a371906c12dc18c696199252926d31865bb6c5281a67ad32acc9344f161a325e9b275932186854d4ff295b72d)))))
(b 196
(b 123
(b 82
(k 0x4fdff1934d0105bdecdea19af114ad271be6b9a67fa222f75b35e424865703)
(k 0x9354ccf2dc8f30cd329c63324b31eca303fc0d365188199ca749cac59d464999e1566924d6e0b788bfcd124d21285366f1198892651b5c3a8de53831b04692ad1e598f6cb))
(b 144
(k 0x16a60c64136f36b8de418464de47ade7e65c3cab3f4182a538e1e6d98655c6d010cf5b91a509be2a2c561831a3d966bc2527)
(b 137
(k 0x294c3424d7464af60865afc932cc9955bfc2bc935b8c67e91a59a7ad30934d9829e942232bf5594e61b6c12368c3d4a62a327f9fa55a02202c52953130e12f3)
(b 165
(k 0x121068b2556f33aca54b4bd3a5194144b4b179a528c8465265bb3d4b56483109a8bcd4a619561cecf2ac3eb0cd7828c9294b348c9335c6194a59c6e42d3)
(k 0x30cf1484ff4fc692dc830a5325a66583cd21414c6d336cab61cb406375a5c12ed53cd62609bd7e10979a5c7f23ccb2dd926b9a634d663cc8f13c7f26cd32dc879c68c9fe6aa0d4ab5)))))
(b 206
(b 123
(b 103
(k 0x2f942a329cad0f7a599e53a4c20d5a5b891b4d2b40526849963b)
(b 127
(k 0x2cc85946a10b765c24d710667a4693)
(k 0x1c410b41afdce5e992989b680a8505465093e421ca35894210b47bad966b90b35d213dd1941ad47b95a4396e3d94e479ae40ca14259646d0b284f74052748cf946506c1)))
(b 137
(b 159
(k 0x62b4cb54ad0b2acfd40452e16a1a43031566994a3ac6c465566994b09)
(k 0x30d7f212ad1952c418ea6b88dcf52b42497619569495ec12944254a9090680a16d3085ac5094c5565b94e50852d0f0b4c46346425d7647c2582db))
(b 165
(k 0x12334509284eb3a51929505094a956e216a554525475195a52d799560d2a14260a2cd0330ca548e42d3)
(b 144
(k 0x8cac4d52acd105454ad187a02f303062ac384860cfc89454a13e61e82b8c425966c94e32d565b847b2c933c59edb)
(b 109
(k 0x192b13e47535cb334c8191a849a6599aef317e5191e5b90f464eb38d0b41a9410ecf58a4208543ac48d7990142d213e509719aed5)
(k 0x38c20b3d619e66488db154ad32ac50e067ba12db0bd8773584a4241a4e7bced23))))))
(b 66
(b 226
(b 184
(k 0x256f330cbb1767292703047aede64892e2ed8683a8c11edb6b98acb)
(b 174
(k 0x30d2d2ed0733ccd3947294e7ea5a5d9bf2b)
(k 0x30c4059a7ecace541c335966f9ca42d1d0c36999b2d37e867e84db34fd394cf47657034ec304cd6191e5a847b0e5a8399e33424d86d37e89eb155f24432a8695a8e7711)))
(b 216
(b 174
(k 0x6fbccd329d0730c70996405868f080cadbe7ea76bb09321996cf)
(b 170
(k 0xa320c47ae6609ce4da0253b34bb10b799826983ada53d90b7c69bf44790644a2a809f2539b2e5)
(k 0x217211f2518455eea329ebf2b41d3b18253865a3ce729e6e679f21968f20ca726e9e1830f5152d52cf908fcfa9667c2ebf231376fa9e7e9ca395f29f9a71b)))
(b 200
(k 0x11b5dcc520cbb3dc314d788ace1868f849eea3)
(b 144
(k 0x42dfe29ccf9fd0c9b42429cc126e7e7b8cf3de167c89fb3e128acad530c19f92662a131b)
(b 165
(k 0xa567b551b21285b34316229ba128d926d3)
(k 0x12b75c0d0f34cf742435d4388a2a90aa67da1227ed38d848a6c59194b520ccf29e5614f2b4548f39d09b9b342233d48686a98cd304c342cd336e563cc752b4c38d89ec6e12df))))))
(b 216
(b 56
(b 123
(k 0xc14dc8f29c9b04dcae161cf379094f03424cf106609365a94e6796e839a6849ae7bc8c26dce659664996e5e847a6cb36994f1b)
(b 165
(k 0x1096ac2cf3345051665299e6192b46e42d3)
(k 0x30c9924cd706aa0d4a719a66493659ad4183034198a106b130cd732e3635cf732d1e4259ee50756194a849666a9324681ed86c1425b60eaa542d010699ee3680a5b093dde6df)))
(b 88
(k 0xaf2acc116e65956cd14255bf4a50ab91a36d523665a7693b2432cf625992498df09)
(b 90
(k 0x7bc8c424ae918de4339437a36b70e76f9fb03)
(k 0x294c52b4bf1acc92cccb2dc5f8de6a8b73554a3d85da94e5334371fcea7e82aca31b59a0c0867b334e520cd73f83f606bb33483394d73396e568df0755f99a5a94a9fc0cc949d092dcde9b))))
(b 184
(k 0x2fd6b0979a0e7290c49ddc1ee5649c0c84b1e9f9ca5dadc335426b98acb)
(k 0x2172141c24e9642d1d1ac7b24e8662c0cb754c5d9fa5a9be669cb090a1bdd6e4d9766b8d6a998a5fc442ecf321879a6cc5af887659ca066bcc7672a6cc530c9329e061b6ff3dd0929d6f2b)))))))),
(b 117
(b 165
(b 127
(k 0x89a4cd7424d13fd1d28d2d)
(b 103
(k 0x10144c808a5404c78e87bd660e40626d93fccd09dc862285a668da2e52a3a12132d2e0289ba48daba88946898a6c45ee44de28a9feed)
(k 0x45ce95dc052d485152950b3448bbc42ee7238aa28da2a78bb428636788ca528a129d1b3c58ed9)))
(b 174
(b 200
(k 0xf39a9b676b051b0ed32a36d934c32d9f2d0ad6ba026d9d27fa5aab26a9ca02639b696a2a559a623e80a5b87798c15753946d15445dabb)
(b 193
(k 0x4d51b0d38e9a27589aa54d37f9b270d0c385b2699325da430d)
(b 186
(k 0x1760bb75cd5392ad41ada370d60c76d4d475ac546266ba2e80ccc539c2679b269a6641e36242e93651540556344ed404d336d7743)
(b 179
(k 0x3654524a749d7334e515)
(b 123
(k 0x53e42bb40460aa255c9d3910790a4e242e9455569a880ba4ff3cd1141d273b44d5db155dd0c2add2a0a2a75ccc2ee0e74a2e79956719a71b)
(k 0x80bad0745449eb699af6b59ae1d30d3b6360eb8db04e334c48aeccf1c674aae868f))))))
(b 93
(b 186
(k 0x6d9b2652cd1b25c8f2b4d31dc1dd5a4ba5a85b3c404e9679ee599b27f84bb3dc676aac809da8692e478ad24c6334c4b244ebad8933fcc716ceb2468638cf33acd326b0137966bb)
(b 179
(k 0x2ed372ad014b474a2a6ca0245622789d696cec58e2e3baa2969e333093dcd3b5d9a6969b23b8f7559e30d0d9a8a1a599e2385da2cda71b)
(k 0x88a2abb33c95284345d2ab42d1b38cd310d6d9b32d093cd52d8682ee6b3188a2a8d86dc041573d80ba49134ceb3662e296b5ba4a3245e33b)))
(b 201
(b 179
(k 0xd33ecd90d3889c7333aced2029ca9e88a670d068d6da676a2a6b9d71b)
(b 123
(k 0x74c5c285762ed8285c9cab074aed8253a5a8594255c349a9b6a694b49c36c5d33749570123650a0285bb4d3)
(k 0x36aaceb3b4e334c156d13ae1a8ba6a2adc6699da9d080a14c73b57631db28d9d6234eb3a4ff4d501364ed36d8222e51bc4d9699013a4651cc9d1d2d128d573b1b663a0e6c9f61570d3ed15719d72d)))
(b 210
(b 57
(k 0x1b4cf2540fae35dc55511313ae26479028ab64474eed30bb9d9d6869a6f111f50a9a78a1a7f88ac4d1f8eaac89a0e9a9fe3854b3fd2134dc72d)
(k 0x11d55ba4d3292e344d5d3b42ada2f13641ccc7a89e24e94aeb07bb44f1559b66c9d72d19e12e56d45824a9e27b9c23ad1b3c54e698af2752d46c8f21a759da69c7ce35d98ca1))
(b 123
k0
(b 75
(b 228
(b 193
(k 0x1b6bb34cd910da095ae3)
(k 0x5593a67ba4e336433dd28e9a6759b33b1566c893bed3380c4c69a3a859a20eda6aac651dce1255d283886c2dd63adb223a76a26db13952d5660ba4a8b65352165dbae031f))
(k 0xab3ac9d1d26993a759b33b14180a6e759831338c2add26c9c67f9a22ad11554d33b4d980c7c1c5a2719d64e9a72d))
(k 0xc14ec5d1146c951cc405a2699e33b1f686cb44ccca789b28aa36969513dcd39bc4c38da6609b28aa5a1b2853a4ed276031f))))))))
(b 125
(b 112
(b 123
(k 0x2551f15a3695e559332713290bdd2d2841d7096095650c344d4512ae7a4ed1f425e67e82cc35274251f4ecfd9094301)
(b 88
(k 0xcf4acd4d71223a815686f36990a4a9566b95aaf)
(b 95
(b 200
(k 0x13567c04a14840fd820cb3d8094267afc913c42f922888ab8094269abc245eed7)
(k 0x434bf46d1736c990fd27067368461994f49d1b56c8e3f87eb335c489265f890c34c13f5666b87e3b2969391a1f9fa6ba268aa5a6ddcc202cf6d9226b95f1f))
(k 0x2cc3ce7693a1288a360992b602878d2db35ceb8f9fa652bc4ede22ccf160857bcc99699fa81))))
(b 115
(k 0x2adee669c250ba4d30978da52909fe86880b35134ee2e8f88facd0d7bbcc23ea57f9ae425175250f44d3654d0f525218dbac2cd13c78e6479026ba76f1)
(b 108
(b 103
(b 162
(k 0x22ee5086b668680d8c45da646a629ba4a86a4e8fa5a6c8513f4f14b5074b)
(k 0x133051a5a368fa4e8494ad7434445274cd2e13d28b961a52c3f696a1a27174b602f111d7e91744c732367a7988da673d48445e67013f52d72a3e45c6535c6b1ce96d3))
(k 0x46a5ca5046bc58e0a30f52a0c1d53a0e54cc5de688a027e844536992951b41a3e78a5ad3))
(k 0x384509064da36ad33425dca909fe709ee579e26b90166aac5084f61af11d499295ca9d9fa0a19eb94fd7b845ceea13c59ebf))))
(b 133
(b 115
(k 0xd7204a54244c841e12d734cf73acf12a4839e276a450251cec3dd3576a02879d71f21e7594a57931789ee849a622f3d3ec9ea331b3dd1f49daf13)
(b 119
(b 81
(k 0x14a48acca91f4a105156942659067b9a6499334251f13380a36fd6baaccf)
(k 0x142a52b4d70b34892e4c95a6782854b3135c611d5565495c24556264ab2367b9e29159942730a725dd67b878a0cad2ad426988fa2e41956b36ba12e5))
(b 114
(k 0x4254ae31ee50a12ab1568b9ef3b1065095e32c28662f7262f14255713142212cb3b489a2e8abdd56fd0fd989c65292e8a9d6e5)
(k 0x6baac953f4d3084a9ee69d9421d844d2283a6a71a9d0d49d3b39abc8f2a4cf091254b302baac6584a94db2a5961d42be3e4ce2647c24fd6981b5a68aabc99057849faa53954275adcad))))
(b 127
(k 0x2457655d3438e4a9a9da79c24d719a7192659a62509ae72aa423e7f2dd1357bf4227172049359a625d99e6b982222ab35d5ef1)
(b 123
(b 149
(b 103
(k 0x14d0f78a9c28132cd7182569ee1db3d6b83b67abb8a94a91149848f28b9267b836b0471265fe243193de2aaf1175d9c26b89dc55093f64301)
(b 112
(k 0x49e0eaf03f36917036d155b3b3ed1b7c89ad3c49df69dc64f78a9da9143499135485221ff0d4c9ee31b0415acf4c81462f3d424a4c647d488a3a45194ecfd4364301)
(k 0x245364543b8cb013e4995b98ee1051b86364da6a7b9fec1)))
(b 153
(k 0x48d0d1b1094dabd0d39c46e0e579353fcd754b04cf113849fa09d4ae054f0a2b05159aa0290c241ee2efd48aec1825dcd5227f906898213271f5767b8387fc7d213859ea1)
(k 0x2ac1ae59454f22adfec14b455a5a8aa6aa138d213e49a96e48956909421774d285c62dd530108abfd5619ebb2bc92a3ea9a528da2a89aad42fd)))
(b 135
(k 0x142c132d0935c4d53a71a264caec4e98e0ca996092285952115899233b47d56e921a7f84f45b57aeccf09ec45fec131e761dabf33dcaf1)
(b 119
(k 0x50a032d2a4509c22bc57149486028138cff1cc9d5594e4a98267ba4e53c42029d5d95a5294e57a0e17e915084c9228127446ce7839e6a8c4d827299eeb)
(k 0x2ac912842ad964e9767b9e33b21cb31425595e4b9671f0a555a0e2e8d29e8ea599d62ccab3fccf41d321ef073fd5f13))))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 165
(b 110
(k 0x3e542e922e949fe7696ca52a47f9da6d11b70a56a31117690a7f9528b94b23088a86a61671b709464fa12102e98b8509dc9f30caf2f65713)
(b 98
(k 0x4463b214ed234a4a93fd133a418481398bb27c8f5a94a475133a4ff056118972b43aac90a4676899a570346e3a57847666b51378da6695b4626f3)
(k 0x81aa43b4e625e26a3a069f3441e67d1134b9cd66528b63f8389cc791fd3e548acc447f47447556d11114bc4c95c8c25e5654c0d9e93)))
(b 157
(b 98
(k 0x3dd05488fa3c9b24c9ccaf076c14f9475227f81ef53979dcbb2ccab2de26810f74392293a2681a464fa3c2163a7ba1a7691d859fe10af324626b5)
(k 0x79a1e47c0d0546d0b4ed0d11d5593e3f8da4095e588bb1cd231321a8288bbfd054789f1dc9346cff4362685adcb5))
(b 149
(k 0x1294451742c4256e10293244a39ec4c4f5265ba760b744c3cab28e2613348d9e51a4cb72cca19696a09e96e26b71d4b330d02ff)
(b 133
(k 0x23c24d3d5b99f13087b461a96849c3cd12a642a8caf2ce26f3)
(b 113
k0
(b 177
(k 0x8727d214bc733fc7f9524884aa14918992e204cf2ccbb23da25783ddda999337f952177698e8ed2a4bb59a8d6af3)
(k 0x1432d823e2549a14794f95223e9f44d6e5a9665d92e0e659c4c812ec8da3e2428da56771f4ab89a8c8f68c74ed)))))))
(b 117
(b 161
(b 110
(b 174
(k 0x217234fc5acad33495052ed1b06d7f9e69f8f3959772d21696a669f849d44bb42c774b65713)
(k 0x8590a271110aada5aa112b96a2644d2d1432b1d4b5295052ed0f889deff4fc5262286a5a799de2572d8587d295fa3f5574851b3853d4453f13d9f9fa4865670d3e2723))
(b 90
(k 0x121204af2a4bb1ccb30ab424a96797659888a16819e682a12ab3994b2d0a5579b20ab21294650e7052a5565d87d2950afd084a14973f56614a851dc811b4692224ba66ab9cd565792313)
(b 86
(k 0x68abccf2a4651cc572948f2841cd565a8b63495e276c12bc89cacab42d2384a7c222ff415095588d1a4851f6261d43f1a56a5492ab3)
(k 0x113214b32847723c5599e20685444fd0fd4297a8794b233053e1429e8ea7320450a26fd59a0cb5))))
(b 159
(b 179
(k 0x3f49529484a5a40a5c8f1fe23aab42a7caf24443dde5da5a2046d344ef3f55625ac7579229310f4f90529522579fab7)
(b 167
(k 0x2470f4741ccb787c7d0311d81a46fd05bc7cda5494a126ab2a60620cab294b79196b2d)
(k 0xfd49cd50b2150d40427d56206fd59a0a52a02579765aa1ac70b78298e5494a206c7245054992b47d0f42d234342471f498e70924681bf4b542c741fb1d548e63d92e57916242fd1cd66d1)))
(b 157
(k 0x40d26a92ccb72d49d3a440e930b43486a2f0527a2acb38b96e5a87ec5d238ea4a85a0aff13e59a462d4b33f4af48d164acfd5b84cddf032026793f2b46cb748d2713)
(b 149
(b 167
(k 0x63aeca12a44ba265092ab32942ad669d97609520e46b32ee5a13d91a66b32d4a589a2c1d55680a468792a4093e5095252a4c4b53d206262d942b7)
(k 0x1575bc865b0947cd144d390a93ba12888952a46d4f51396888a75135dcc41764b942d10b34199f232de42528a12d4bb06d49aa420d665ba14a598855cf48128424d572329626fd))
(k 0x2069348556c74e5512946d414bd25622c4ea4c8325cb354e22b48ee09363cf4b791a3713)))))
(b 108
(b 165
(b 125
(k 0x284992a444cb24193611388bd41467ad93c516ab3e440d36338fa498b214c9326d565d84da5aa12ac2051ba9956a541c844866e8f8833c49b52d3991903475530bb9bc4d238da02f3)
(b 188
(k 0x1bcab26c851ecbd04d9566f2f4a934853e266f50adca324c1137a9cca51a5421ea695482053e4c9a4932158e29650a7c812a57a83)
(k 0x2271b40c57a6263952932f5171063b51744c1b5c2399113d54741a2f1b26d6e81a8451852bd51354c41a846d8898e5a9ee8b93279a06ff22e6392e5e976499c309)))
(b 109
(k 0x4dc3da27590bd50b3c4ed3fc22dfe50a7c097459b30963a023c9da7a94610987a2d231ccf1429521d47321c0ea812167a2ca8ca914786a467fa262470f84a028b3bda2f3)
(b 179
(b 159
(k 0x1270963b64b121cef3fc8509355962469361ea875294657849c243f47c732349b28d02d1)
(k 0x16e24a9eadd595095657a42f515ef14047c942529fe232ff2ed092852f2f52340ba43d64682a62528f93d61243b6452878a04a5419465789ebd556d1))
(b 186
(k 0x2127fa1e404811ec7313d86a028348d0968bcca11061033d485fe8495685ba4bd)
(b 193
(k 0x264ab27cb71a305068aadea4ea1e449e60f555b44a152885364e92f4d14c9cc425b2769fe5e891bfd093e4a3749424350948d3f2ecbd7a87fba4f53e5a281)
(k 0x16f0945cf73fc992bd03344ed1770142c3fe1a80bc505))))))
(b 105
(b 90
(b 165
(k 0x12113e91a06339e24b8819dc5b2847d2259ec728cf5076c7e9a84895c45ea54a3a5ec33226769bca523e46b7)
(k 0x13d4ec4d052aa6cc04f740cc743cd110f40a02969b27696247bcc19e4eb1cb72062647a1af11a20ee2f87eb70913ea5a8895690aecef21cd1408799c29fadd1ef5))
(b 125
(k 0x89bcc40e4221aa50fa32c4de688a02a3414829b27a86cc85fa80844db23a8dab5424c72c4f94050579a6ccf)
(b 174
(k 0x9b2265e8296529d3f4206eaa8c4df28ea0ab70fd4d9765b9b24b4fd89962f302da7d365d9e65a99e15725be4811b4b508fbda7f133f50508f4b6469fa32f31f2196265acad6ef5)
(k 0x6f0464ee9eade2688be50304fd1f134452b095c4cde775b946f51361369f22c8f45c3e5213794a2da2e775b98efd0de679623e505095c4d5b4151b5bbf4f7768378f65296a4f91eb725ca326deaa1))))
(b 161
(b 110
(b 174
(k 0x1fa6f4ed3f15940896d9d2b7e9e612d7fdc56142d595a9a45a91623a7e49b3c950bdc8d3337a7623976096492d65713)
(k 0x226a113b2ba568996a37a8629f1308bbfad4a986bfcef037bbccf5a8364a30f49519898833fd0b485132e289cadfb23))
(k 0x4fc9f2c4bb24cfd28c7312d445236783ac848718d094d9760ee7548c485fa21d2b48de6d127d46b5))
(b 149
(k 0x12950aaca34049107ea14ff4195684aec4b5138483ba5254cc4a1808a9a26a3565357f84d542494c4ff28dfab7)
(b 133
(k 0x244c1028e1a81689826385143c8531cc189bccb10d179c04a14744d9051451d595132058e51848c93135b93afd)
(k 0x4050f24c8f33cb131cc1113878f258a022a487a8c63164737f936b524489895c3d1b06f87a6d6a5598e6792648a02d1)))))))),
(b 123
(b 149
(b 127
(k 0x266ab1564d8815bab65290e4597649967092522462e9aa6297c043fd167aa523188328c9b2de6711)
(b 167
(k 0xcf07bb3e2251a4e919433dd2783ca5171438885d91b2b4ed9e92a0f150b78499e80844e3d4b54d3b48e233d11941a225ba1252a0264a2f33)
(b 132
(k 0xb399c4482a02a493a147094ecfb48c5ec45019e972910da51a2249a0241916ab0a99de228ba4707)
(k 0x4244ad175bc051952d2f16e1228b4be6a31a96a9a2f1141c3b9f628e9322c918b91a93b3c119a5d1e0248e0e16f3b88812317a5ab4934bc28d1ab982893c1c9592691b3cb78abdd33))))
(b 153
(k 0x45c45cbd4ea162031758976549ee3dd3d42d574ccbb94a0cff052e53175897a919feb73d48591a508b1455237b85da2d0b4a53340dfecf)
(b 129
(b 167
(k 0x15236ad418546549ee648c93dd3d8aaac20d4ecf1ea80952919127b87bb3d334f62ab70f788a4692a7a64a2e50d3d4964f07)
(k 0x7924517284d7098c04a149c796b849b3c94a2a91a8ca72ddef071927b85bc54d745cf742c7933c405568b99efd948932dccf35deab1))
(k 0x23311405054945193654a0a2be4a49aac80a463bd2b88a36829234264ab7))))
(b 144
(b 127
(k 0x9ecccfd46d051561071d4f53e6495e5c98b11)
(b 157
(k 0x2e60ed9304f74ad330f78399299c44eb0bd3561e5c9d68aa4a7ea869aa162b2d942e3323)
(b 129
(k 0x12b4dac455a0e14b2341d3e81b5ccf2dc52a025bb2cc90daa39625ba46f7)
(k 0xa59795e49ac5073249f2e44889ea7e468da127aa0621ea52748d2e4af40e0ed710f9198e4196e18f3d2e60e58bdc16e679072387a0614ab31299989ab04c72949ab3e469f6584ce1e81a7daeeb))))
(b 165
(b 127
(b 149
(k 0x10a4194a5ccbc4a6128da5680a2e88852c24b924d172468baccc999aac4ce125997288adc4ae6a88a3a41a96979ee51d4b8b90b4453345d2b466469f)
(k 0x25281d5c45d666b9034f96f331ae979265b845c755613577c8d314fc44b9))
(b 157
(k 0x2aef7465aa64ca4bd3453525264a6a9795e8ba751d067bdd6268a3ab9142489669e891a4d9e266eb3dd1d39d3ec70a181a2e4a5ee9199e8c97aab)
(b 149
(b 162
(k 0x2970115b50c8c13f471ecbb2de96a899f172969893131cab9ea5711)
(k 0x1332accf056a7d4a5b992599734b41c4454a5c99ebb202598ab5c88bcbd2341d4acb1114f89127cc94653a80a2e52d115c9332f51b41d1d48d174651113b84c0556d7))
(b 129
(b 107
(k 0x9f4bd391014566691a1e88993413dc4651799972919ee192ab8ac744ae46b3a365d996a9a5e5b80f6eba5c062e2b6a9cbd3b48dee10eb727d9f29)
(k 0x129064b5cf748d5687891bdccb35d731d0da9494a8bc1c32d5e499364191a879297b87ba4576c7))
(b 103
k0
(b 133
(b 107
(k 0x46af503464f728267a968c852b1d19236b25bc5c8c9ae959ee8ac746793e6b88327c0bdada7e968d99e3b2362f29)
(k 0x246a509f9497263c5c24697af50752b2c8b8c751e4695a2a68bdc234b92bcad4e9a24284fa24ad08b91a934f966bd2e58ed7))
(b 182
(k 0x52c057b32c106a54ed63332e4508cb17aa16391a5c93a08394a0aa0d2d151ac8098f3358a7c40562b7)
(k 0x135196cf4f48a852c2caf95a76f746cd70cf95a668aa3646daf03033e6acb4f906285ae5b9ef23))))))))
(b 109
(b 129
(k 0xab2a4222f155c1c1b5565da1e6bbd41014cd466d27cc9235560ee88aac5914ecf41d4a44bfc404835193652852a0c8767992404ff26ca5234e728d3e11743c049f3dd6eb1)
(b 153
(k 0x41a94b3324ff1925298e5882756263a0e029f2e42168352b3cb7)
(b 149
(k 0x2133d444999928aa04f551c2323c8cb015596e4fabc88841c0434d56a4a5f338ca0ea50f7519164f9093fe665d828d033d2cca588ae4cf)
(k 0xb905993f23879fe57846a6c8b28caf2e40e73328dae5ca7e225b8a494b190d188a1280c94223494fc3cb97ab4ccf))))
(b 95
(b 153
(k 0x13b57a6c93055e53472955a5e96227a9dab5925da0c8aa524a4ff2c602534e95c81ed4258cd592b713d4246bab86494a8323582589096c841a94733c4b19988b962835250f1e6029f)
(b 149
(b 111
(k 0x9350a47494fc95a2e9397a64bc42329136aec4153d6293ed72944fa229184f5272345d2783a8ef7)
(k 0x3fc1474935e4a8d2767b8832b5ae5dc14414bb419ae699fe83a94232f74996e4f8b0c5d094acf7036c45e25dc64445e27ba033d9d8d710955a0ea1404bb095c5d26cf27e92af))
(b 193
k0
(b 133
(b 207
(k 0x4faf491324b72b4b107bc1d2916a2eb940480894c950127d159a9a21ef254550183abc94a1e80996849093bccb839eea5)
(k 0x1ef110f72e676809e33d45d1514a659ae9ea2e789ef19065abe5240dae7ba0e1076b996af294833c4b19dc950f))
(k 0x1928134d1923483aaea4abd0f1074899eb9)))))
(b 81
(b 200
(b 129
(k 0x13ec72dc9128cf11825d97209b36b05e3070649b5564f94a5c85caad4663bfc24b177fa028e84f9acc14749124d2f8a99eb1)
(b 111
(k 0xc76cc1d2934d1d3acff0916295a3dd6e7f9a2e9)
(k 0x3c4b13fcd134c91364304bd34cd12460a5d94658b5c285562dd6283a466792a6091a699a26cabc1d6c74f856a7c8b244c574a5e519a2699762127bca4ef45cbb3fe0e5899ea5)))
(k 0x13557b1c31d425c8f2d53442ad17849ee80a325d8aca7cb74f4b941dfe9a99ee9157406329e942d3))
(k 0x99b1c2860e638f28785cc54a531dfed53d442d0135d07529ee14a4fb2c7f9eea137572e93442855e74850c15012e4e9a5ab297a7ad3)))))))⟩,
⟨(b 137
(b 117
(b 175
(k 0x8fd0c25e3e9390798a6a879d47592e6b956d52866b95a8d88da4f43435d62d4972b4ed17cab42cf425ca9c9d15a1a7e98a6b0915a4292e214ad559526b8fa53853a5cb72eca32a5d72b)
(b 167
(k 0x24e534250d1018fa1a6aaec4ad11a8a72909217595a52a246aa428f93984844c450d9ea2aab)
(k 0x84c05114550f5a44add68dac284885224a5544529f4bb9c9591f5074253d495114685da7a468b5310a7569d493c24a555c4c15b2b7ba028894184a1a256ad3555942442912acd05318aa96db)))
(b 173
(k 0x8dcf5372953149c9b8f749cbf435d6569ae50c2d254244fd4a26a2a2d2fb4ed095684fdab434ed0d0a1a24da46acd4b1515aa9450e2aa8a1a9da26af7582bd1246c6d3b494f73ed37295af19)
(b 187
(k 0x5b50f055a150f409a2b356cd710d2e9ae598ea7fbad2b115559fe3aad275ac28787fc953505333a4f1521af18cabc4ae1a98a1e8da3288a943c62a4dd19494eb295fe5ba16d5)
(b 201
(b 135
(k 0x1114351942d3507541922a925686bc5130835f92284a26579aa89)
(k 0x8d09156a4a6890a508549231942dd6bf0b52061e429222e8ab2d4d12451a10da8c650b75acc7f92289abc1e2ab465fe859225b9dad5))
(b 208
(k 0x4a5b675a62859d4af0ff52a16879d657a1c5283dc8355acd5a2d90a57c6411f25bfd1955b54d7)
(k 0x11a52c94ed1d6d542c1ff0d92a2a9aa5299824a9656db12b3fd133c4753564a80911405096d8790be428f236a0281364a922aaf296328581fc7c7ba3659ab4eb28417d7e11d1b529665dc256f59))))))
(b 186
(b 112
(k 0x2b5091ecd50633e9aa6b8deaf0a16d92299031bcc7536cab404d361850b6d320f6a76a9946984adeead33d012aca126a996da32769220597fa0e3f09cd7214992adaa81)
(b 132
(k 0x732949119430ec64188ccfe9690a36ad42c41d25769fe549b2a7)
(b 117
(b 202
(k 0x11e970657b90667ab442852e564723c5f569da699aa4b95c19e492091e4c9065585e328ce6f0475693233a12b3)
(b 175
(k 0x2849716c7d3acad3dd0115647a024baa43553d556862ab5954d4195a6eb493226501a5a46ff)
(k 0x8aa14ad4e4d124269a82ae9a280a2a768732b5013449723e7214656cede615a4b9ccb523d01205fe891da9a8b3709a6212b34b8a9446571b067cacde10174ab49736cea539b23fdaa76932ab)))
(b 108
(k 0xcf1b14b4495632bdc0faeb425023290a74b844190ad3091bccb72acd1b1841ad4652acd19982645e8334c532ace1a594eff)
(b 129
(k 0x42e2a90a7e7d53bdc3ad4e42b84a30ca5292e07b42994b52054e29c975591257946ff)
(b 99
(k 0x2dc9741cf34848342c8d055ba4835689a2d942909b268bdc242e93654b5699e0cae34fd0b758cf68b845b9a2d3296798cf52d015d51932837add1290869b3e1628556ff)
(k 0x3fce6f74d52b234a329cad43c8125cd302f56956469c2509a6af)))))))
(b 179
(b 117
(b 192
(k 0x217474fc2ed6329def373b4d32a2689566ca72859756d9a7410a5ba99eae9028d87e5d94e2b4a75844b384e75503b3794e4b8b656a46688b7decaf110ad29c97a8912bea365da2aeb)
(b 174
(k 0x2b73bbac9d3d4953f4c435ce154ea255a7f334550b)
(b 93
(k 0xf74343ddb655a173d49d07)
(k 0xab7bc8d33434fb2ec698e640c6d0b2d486a9e52a6e3ae36539ae56a7e2a2e9434af2953f3b6466349c49e1e7da22b0a7a808a7bfceb4861a445274dc27aab4e5d2b1c8dee75))))
(b 135
(k 0xe936474956409b3592bc89264257154fdee99a1269bcc4895e6990250850bdca2a16ff35d333d)
(b 127
(k 0x8143b44d705aa1de65090648a325ba94909e6af)
(b 125
(k 0x5a91a972eca3284ab264879ee469337f97678a42b333c0cad73dde67095624ae19099e27ea2bcccf7f942a5)
(k 0x1e69092eb332c14f87922eb7995aa50f77990f529d68c932d73c41d6755b95e2343869e95bad5b58642849320ff86accab385019e99ee9)))))
(b 109
(b 200
(k 0x45612709eef33c412f076ac645095e52a32d30c39ea62929d68c852c8d5325cf7435aaff)
(b 228
(b 167
(k 0xa0cad354cd314552146420d666a94a49d865bc342ccc3a89754667e8aa421e6b330ca5464af44a1723)
(k 0x7593161a427b95e9eb8c5461ed30854250791a6680a423dd214ac538695273bcc3acd93550f20ea214a65484fa4695269c64759231f4a53dc976191a87942699530b))
(b 167
(k 0x264bf4843dd5e40a124c97ef32dccf1e687a4a90a32a511e3699e5394a4bb54528da69a2244a428a9e23c61ac3)
(b 178
(k 0x38c2571b1bc56a2465295c66c9a6c32cc7535519)
(k 0x6aafcaf294c3186528a513185a2ac37190e3a9669095e769aa246853ac455867ba42e3345e669921364d543cf134e3351044ab5867b9a65097e689d63a932529ab25)))))
(b 81
(k 0x30d52f32eca13c42b5865290e4c9e2d90c38494a5bb4d19095ade1a9187fd3c6530cd9245238893f34d2b35c619e6bb2ae12db1761fe61385567b906759a24294a6b92ed5)
(k 0x7899e509e67ba9683a643a9566d9e669a9683abc19e977fa945d9aa4c868aec9731a7e0eaa32b4ae444bb4fc5b99f0937b0c30e125694ad7)))))),
(b 167
(b 109
(b 155
(k 0x23459494a528cf7067c4507379ee8fa329293652a5a6d1114056e79a0e8c93678a5a8104bc1cf35193eb9)
(b 99
(k 0x5bc8ccf2c4a33447f26c30d53459464d95328cb726e42f5)
(b 107
(k 0x5d92ef32accf27c434f7798873dd9e2570145d3ebf30c27c818087723c9f26cdab7)
(k 0xa8a1531484752622a28949cc33dcea4b89730cf74284fb3cb72fccaab1ee2427525cab519864fae422d4e5f8da30cb72753e50879bdd4613eeb22cf54948130d2ec1))))
(b 165
(b 103
(k 0x222f50b947d262129361946af98e9740d230f191a22a8a3f191212fe22f718e7a8fe5c9a26796ea5)
(k 0x3cc50b1d5142ca930c3d5860fe3ec84a15d9a263a95151217694a3291223f414c5211c48948e162431778a2ab9))
(b 95
(b 115
(k 0x5ba04a53dd192144666a80837c8e0ef32ac30d7e4b96e5194ae914eb19125b9464f616eb)
(k 0x9355a0250912c33b4a528c28de26193e44ae49b1e23c4ed28c6d50a2a8585f4646d3dd5633cf32acc344afc9a86e51844bcca1115429da9aa2ef19194a3c4ed4951529562b7))
(b 186
(b 110
(k 0x89294ed0f65391e508da1424496d3e5288351b04ab060bb4a12ad154091eb1)
(b 98
(k 0x972ed012248f28425e0e2c9564f82ca1c9f41942096f747976c1)
(k 0x4fae4bb294c70ab4b94a639ccb109f3cd6255942689da09f40ac499284a52ad8214a43205175da0c31cbb5585396cd11fc25ce63291250b3ced5c8455765b2ad6293)))
(b 193
(b 111
(k 0x24c851c2ab2945ba243b51d49a8424c6d70946529867b92e688fe8f0a38387cc1ced509e644836a4cb75598681)
(k 0x51a94c33cc6d3b4852dc458e6639064d946329a25d96e5f8a79b4852a4c331c2857f2329d02ab))
(b 200
(b 81
(k 0x28c8d1f2c7345153c42dc833c4ed5d97e4fac4c31534f5f212747a8de2b906d8ca1a589ee939e2518a35c87ca24a591aac22d562229196d1720d3e4caa69394a4b833a848325d76c1)
(k 0x1e29f084b3d2658ae49713e67906c111255926619e258adc9b))
(k 0x9355b0cb7284f13443e49f91a16559073c5464b8fe68962b9123539a2369620a176c8cb15b90b2ac8949d46c1)))))))
(b 163
(b 165
(b 111
(k 0x1da53c8d1711b76a84a525ca31214452641d1b518f681a2ebb09f8ba1213ebd81946e110788a2ef7)
(b 119
(k 0x9b8babcbf0a5909561028b509a22532b48526bb14b3462ef7)
(k 0x848fe8e9174894636a063857a7695e91a94cf2fd07344f317e212e14842851641a22709a3175da069199e788f1524bb3dcd148d7aab)))
(b 193
(k 0x5eb84bb020612e15e976ab142206bb24dc2879e27bb1c1474397a1687a1281a2e24709233033ddc2b9)
(b 200
(k 0x26d111095ec5d2341d21284c14fcf13dc13f1948dc28088acad192ac98a428ca9255b85533de228d88ad65232e4d1106b126e2e78876bc4c7384bd2ac51bde0e81)
(k 0xc151c1d09444d13d5474fcef4cc2dd33589d2a5ab6839a25cc5c42d0f45d726084faf4a539d6323))))
(b 155
(b 162
(k 0xb12142ed0f3f6968899e21a51afc47d2651aee0ea142c2d50f435115199e4490b43de24b5fa33cbf0b4ced5b909828585a6171f49d1d284f1a184356b7756d69254a196a8e0eb9)
(b 157
(k 0x90a46b931cf516b0b33d2f49c525425a8812753d31cbd26e9eab6b991c1c48d727a97692c3501)
(k 0x10b48501445252751f24647a3e4b9724982a72d49ae4c7405430f1075a88116a8fcc52931cf380a7e8597208dd6e425ba84b516e90c45fabb)))
(b 159
(b 107
(b 109
(k 0x1b45961a8aa1687a46a327ce11ac42602919d68aa3a7bafc90a1e85a0680a129b)
(k 0x80a2a5596f1d43521101848953c52186a46811016192e7b99e9d9e21a2f186a3d0321624cb726d158692e818eb4a515346029d))
(b 162
(k 0x2e68294c7d2f4651543c305725d8545465dae4c32d4176b94ed46c131e3f07054afc9d30dd610b83976a3274f15c98e28245ad5a216aa32ee2b0d)
(b 117
(k 0x12b1d454c1183074850f40c09d5bc1c9760853a252a3695335053c8e1647d313052f46e0e504bf47612e713a41ca927612609d68a9a27ac0429d824a9e22dd1f5d92f0d)
(b 112
(k 0x1071ed3520cb712a6095678a0503054ce149a5d5644a6a78a02fd0a9849d6559726890140d0d3450ab5)
(k 0x68a8cb92a49504d64680a069d5f851956d15a890c351b4651543d0b3f5035c824d3aab29c53ae58ef112e5b98e42d51464c75ca6a26a4bc1c8942d0360a02e1)))))
(b 175
(k 0x3dcf13d50922d232dc9b0b99797a58a02091a3c9d83ae5e29aa3a818b723ccf484937ad24e915274cb4090d0d47075c832a0d624ea0274c7c549413a433dc278a43292ec485ee8bc1d729a9eafd)
(k 0x2c490884a7cb73dd6a3ca1e4796242bd49d1071724650d3dd012e53a68c850f788ab05cb0db24d9762ad232e5e254c85fac7))))))⟩⟩,
⟨⟨(b 110
(b 123
(k 0x41b0d2b2d5491017fa42126ab3ae568aa1223b7c55a12cb15585a5af710596a3290a022bc65204b321ce72ad0b26dfed3099478ea27aeb3fd01096bad0280c25213d88097c571f52152526bb)
(b 135
(k 0x833c52b3dc3daec465e215d76239ee559963da3c8095621cf720ce6958d330ca120d032d13d78906b395625ad97b823a1ca795b94176614b6aa262c140a164ad2d80843b1556df)
(b 127
(k 0x1052bcc90d9528439a55e468b324d871310e498ab5291adf15e32469619e68c9568f02da1c67578ae4790620d9212dada0d6681)
(k 0x4aeaa5fb04296321ee52c6495b0dda1573131509829d616acb4ac833dc853ade6d9186a495646982859d62bcc110280956a57f83f554ab405e6df))))
(b 82
(b 108
(b 46
(k 0x176add9d230ff5aa2a91b2c66ddc4b5428aa32988912ecdf7592e4292747)
(b 144
(k 0xf391d8cf749c9982a8d92693d9c266b57f9b2bb9974f)
(b 60
(k 0xa92f41e372449703f5a8b55492e430bb75a8c176cd489fe5097a4b8d215)
(b 228
(k 0xad4b1ac30412674ccbb10c1a412998d649902428dc9712dbb8699190a4997c285a66f860bfccd5a8a3b7ccd53d272f875d9e663f)
(k 0x48c2319c932265a99a7b9963f0d934ca1304434081fb8c375a81b9d43f2645a956699833d21dbe0fc470559b8f)))))
(b 120
(k 0x28cb106f4b5d64d9b266ad5312f4ab30cd32141cb055596ad11a6a1)
(b 114
(k 0x3645092e2f8de43a04196a9609a258956e50a1549ce55976cd0572d9d27199a5084cde68cb8cc37f9a20ffa798cf743c9921dd6b5)
(b 112
(k 0xa5ad80c994acb533452a4c4ad86529a24c8ea499bc559465a8a3668bba42eb16d5b525315292657)
(k 0x6352932b510b235465a90e529127892e19a6f2647b4ad5b21d36c12f43792e1f8991d47b0a9054ea28a925095c558e67fa5a4099a3fd6a3f51b0c93)))))
(b 117
(b 98
(b 66
(b 222
(k 0x242cd46c34e433b3fc69c4c2edb72d)
(b 208
(k 0x47aeccd4b45f32ce1)
(k 0x8f5b4456f0cd2f88e5dd1c91a5690a5a62d7c12172d468ea1a5a3de7661d7b5be568d8bc48e7a9ca66b9a5a7b8cd5252da1a3615d2d196579f28684a92afab6426761775f4465783)))
(b 36
(k 0x472ec3b5aa969228106b79ad4a717c3dd672f94e4b8dee51012acbe958f6cd1567088e628ff355092f94e73)
(b 26
(k 0x709ec6b2ccbb11c1cac13347e8497e5997c1e6ebb385e7fa565d92e571e22ec3f2843297709b39ca6f)
(k 0x558ca7297c8123c25d92499666b0be64926730b67082de0d761426d25cd62f8ed36cab3ccff34ece57))))
(b 90
(k 0x12d19d2b29c23da66fb845717cf716cbf334b30fa2f89e2ccf221a96354af2cd0abb)
(b 78
(k 0x6362a3ca138442dbe72a9d2d3243cdbebb334b3)
(k 0x2ace637b24bb16c122af2d4a51ccc93858a21301658d663053d8adf3852d334c63591e72a9c572fc3fcc61d8de5f8ae2d90a509a2759923592d1441bdbe40942538fc39b24bf62a5cb3))))
(b 103
(b 90
(k 0xde6fb145b3dcbd1aa479023a93237aece1)
(k 0x47b861268b24cd2ec668971bd925287e5aa8ca72cc849461a46f478be5d94e2d966cb1ee379fe659764dafc385925797e3c52b25cb13fd211bce143932c5))
(b 159
(b 112
(k 0x27acd484485d698d2d39093a499a6f875b7cb524e4343056ebe63242afa126f4d86aad4cd454ff5186ac85273b1094d9d690a2a5f96aab92e6598a5386aa04a53d866d9d272b)
(b 122
(k 0xb52cc3fe429594e47a6291967511fe8a98ae71093161e90c6d0b)
(k 0x28c15edf2db14a72f4cd324b324cbf09b589a66f91e499666f1be699925f8d351866b4cb54d872ac54f2b044b04d342d46f703fca6bf5a90f454ff6097a849b6698a49c6b5629be97)))
(b 173
(k 0x1c319525053c5213ad0b344df08cb55095db341eea1669b28798a70890c649110965977492856ae3)
(b 89
(k 0xa3324f732c232af36d8a872ec65acc136c5305a65497a5a9665d9be15ec52fdb6142cb26cdf66cf460825dd659976b5719da6f94a295a63acbf2edaa102bb32d9b21)
(k 0x1aa57a6cc91496f99225d4ac524ccd2cc5799a5496a6c9aa1d6c12ecbf6892675)))))))),
(b 117
(b 98
(b 165
(k 0x9696e113c1a4d56731d48512390a66969b2b503d5586189a5aa5)
(b 174
(k 0x96a82812ec47a02a517c1c36760c7e319cc8997696aa26b9feb5)
(k 0x52a3c15d4a3fd6b6120432828c4c3b4a24a90a3aa052210d579ee93a363f35c63399133fd235acf4155024a90a318ea0a313529fe2029db5d253fd235a82aa04a503f55a66931012a8ca5a98ce72b)))
(b 110
(k 0x809b479224e32344b4ca40a444052d3292aa93f4b5202b883aad47390a127e81f9ccb576aaa1c6815560a123c08fc3690b5540626a10d26486518485898ea5a9faa5)
(k 0x9180821ced2d54a7ec51ecab0fd5495e55aecb52845a9426b87eaa58a3da5c2447312239a94951d65aa09c66c9424ac9755815642812948f14afd2555293)))
(b 105
(b 110
(b 192
(b 179
(k 0x6591a6650aac4fe671916d409e2f90a55aa4b2d04b9ca7e8dd5501)
(k 0x67bf449c7ce325aaa876a869a2af394b6470d1358f96a32c04f9096a04ab4061a8e9fa232cf8f9f2ff19e4fc817ca027192a6d8f92965b09))
(b 174
(k 0x973346d5b0963f12d99a365b24cdf1579195b8d91399b2cbb12d48e8e8f9674b5939d8b537d2d1b4f3999bc233831bc3f57d5b24e773f)
(b 188
(k 0x21edf47d133f456dfa8ca963abdd3f24287a327ea26aba7e3f16953d21465ee709fe28af753d57869fa871213cd57868a2bccdf4861e2327ed1d1f4fd3d036e3e8a9fa6690d3e266f)
(b 186
(k 0x3dce34b51952cbb11943dc27ea2680b1452e7690a5a99bfc80a967da273f)
(k 0x56c21e7e7ea5b1b5cd4b464c91bd3b24d013fcf7073d6d428c896a273d48539414c93cc526ae6fc658a2769cc948ca7b2d485ff0d)))))
(b 124
(k 0x1fb334bb2c47d4a3991eada667da06c51058fa4684a2640d0223f5b3991e93)
(b 159
(k 0x7525c52e06bb465091ec73096c0d1b4ed36c92c416aff164fd51b2c52d26478870a45d44cfd40d23426d24485195281194734fc8f3898144d3f8c821d46489655680905254a523ca919452bf65ac5)
(b 103
(k 0x244d123ce11cc9b0f99ea4a8ca0a76a2690942c92ea90839a4c39922871fcb2076cb64a738097621c933f4a51a47f70b140e65ac252ecb)
(k 0x89cad365292ac532c3fd464d9d4205034052b43c8f6290138c8f0d51925b132d423d3611332a048f6299628d6af99e8cb25a9fa0223e96c94a940b15132d64291)))))
(b 99
(b 110
(b 174
(k 0xdf56cb9a768d8d3cecae6489dca48e435010ab9da5a32cccdf6702bcee0267ae68daec8d8465026f90c651cc931738fb06579dcfc7e9024a85a8ca43678df4b473195b64cd83204654fe272b)
(b 188
(k 0xff4951b25643c4d294fc47e563a90f0f42c6fa2699830aad6b1911b40a52559b28ca66fd)
(b 202
(k 0x379d452c2762c6f8fc644661ea5a9e7b9f6872327fa1647e1e306f71949346e272b)
(k 0x7e95cc946d674cc8f9fa89cac86a267d8ae37ab60bee18f87cc4d0d2ad0195b148c8a14044ce3292a5687a428186a52297014852b474a14e4aacce3eff))))
(b 112
(k 0x16a7505abfcd78fa3686c6462bf447d0335d0631a7e3d8df4998a48cac21b672ad4709)
(b 118
(k 0x8f3f4d911e43b3c9111e27f1f3f503435234ac9579849bf48f2045767aa47311348889bf473145a2ab)
(k 0xc6f323cab1fa18c87799f2a312125d0a3ca12508b23a91e3f440da284a6d5654962c9244cf1ec93))))
(b 120
(b 110
(k 0x3f66695a1a8f922829eeab46c1bc6979a0a4691f424cb3dd2b40aa48982490a818791b425137ea0aa1)
(k 0x13b3f58aa90ba24a7520536589965092246952b508cc24f365a0a4388d6290611368bcc731746c9068120684bf536ab))
(b 135
(b 110
(k 0x2121fa84a90a14661a9fa6627eab4f4752863e8d837d42549bcbb84844db2ab1be89a8440aa656931296c848a04e937c711e5564350937d5287)
(k 0x19e2266537c51922872358a4191e4d9b2ab034bcdbe4797667ac4cb284a9))
(k 0x41522811a58aa9344a108dbcc873f45d4951924546b5))))))⟩,
⟨(b 179
(b 159
(k 0x1a6a7bdd2915124e8eadac6b3adea7cad1b28a6f966b69ce63a3275cbc28da26f9a673a333b16787a5611dbfb4e32a7a4733)
(b 117
(k 0x2072f96a4e99a470f12775ab2a8a9ea294599a72a6ab6a38b49d7554465e1a2d396c14176d188a5a16e5198a7097653bd503aaa1e126c7275d72b)
(b 194
(k 0x11143cb356c28b4991a5ab3a56a7ab6b08a8b84d975bdc2465a4c95e609425eab612ed975adb05)
(b 187
(k 0x4ec559beb0ada6c8689ecd97598f2b14781a9f0f)
(k 0x1224ab4ca1384b52f4eb31c5b5a27ba9e8c9a6c39664152b51d274cece9caac708a7d54ff9599675a1e13b88d25194b5ee8289da670543cf737d2b1056c9bf2d3aeceb7)))))
(b 171
(b 144
(k 0x3d65aab1b4a72a529304ff2c449982d12f4f31623a95625aed489e6d33acc706d2bca12a4c72c4ebac8b3cb527485397a9a225af74a52f12a689e6974cd46d9)
(b 193
(k 0x9d2eca92ac659769ebd450a443e9da5e8a92ad4b7a8c4d9d3d3254b48b4ceb31ce11673ea5263b642454614348aecab81adad1)
(b 200
(b 88
(k 0xc51397aa4e97a9a90a52db324b12f49e9da5897a8ca52d312e7487bce5ea5497a8ba5258b6450c8751b44eb)
(k 0x22e7724cc532c315a6973048b13d699e6a6a8cd1146499d245aec4a5b64b9a260a749f))
(k 0x4892a90b44a131d2925e69a4e7f97a7aa428ca0e9483a8aeb6982e94e4bd6c9d60573490e64a8da28f))))
(b 159
(b 137
(k 0x2475105ad96a25597648afaa2c64d93fd074a49ca8aa39228ea5423259628d638a664a8fa53ac4479262da93559b24b94e8c96a2d523728b52ec9329d66176912d46d0a7aed16d148cb129dd721)
(b 144
(k 0xb4ab31931d513fcd94a5213045a8ab305466991e49b4507)
(k 0x126d13ac8923c95364c5182758932acc1364f734d1d479622a290b44ab364c134d1d40cec8790a8aa3283a3a4a859b450760850d4645b4642b5)))
(b 187
(b 137
(k 0xeaff1feb0aaa5a9caa49d72b06aabc2d1648524556b48919696a216a2215028b9d68e9b33d15e7a902a3a5a2c90a16685205228b96319)
(b 109
(k 0x4644592e51bfc2924b83aaa4fbb41472d464972adda11675274977f952db31c7f9464b97ed1)
(b 144
(k 0x53562db232559b2d5244c741ceb)
(k 0x2acd929a489a220eed2c4a12aca76a9b281162549a26192202ba5d47073fca727d29214ab102f5344b16a9b28f071689426c9d68ca1ea4a0e48848986c14b4a1365aa9d))))
(b 155
(b 173
(k 0xa4cbd234ed2d2369d8a196aa28894e93a4649d2f48d82d5)
(b 162
(k 0xab43d492471d4ec48dbea49ab2942c4bd6a6a94b4f4c16fc6416cf528d56488912ac99699c25b855cf49152dbe6a98f2d)
(k 0x4acb748cab30c74ab2919be55a5b3d2c44b50faca3a16adf27cb73563225ad3394c32ecc135448a32df9ebd52f)))
(b 183
(k 0x2b2d93fd231a64f9566fa4685244f541c27dd27f98e5b95983823d56db585ea36d229517527e76979be48976b107fb556e3a9564edea4f96a7592227cf52dd0748c7aa45bec1)
(b 167
(b 201
(k 0xab0cf3f6148cd1324810d34a9be5d96a68896a8d7b4ccd148c56656919a31145cea70d44a4b4219a76729d25a838646d5344e926507a8992c1)
(k 0x4ece537d6e9ca5a15996d4561515392c5872b52d07))
(k 0x91c750f246b0a068792b2acbb0a369956b0942539a258976f76d98f2941c4a523a184a5d65bb7cf5564e595aaa1eb61055a15ab54582df4a49d31e7b0b)))))))),
⟨(b 169
(b 174
(k 0x4b53b4349151d53504f925a2b32d4965279a327fb7c52a8e9497687aa64ed228f896c850b4a66ae909b8c8ee6596a88a6a8593b8f89dd64cb4cc99a766fd9cf3968aba8f2d4944d6d6a3c7d76f5)
(b 186
(k 0x4b4775ad2f51d3b2c6a6a169aa5a0cb4b4edfe99a0c74942499be629561d331555355a4b13b9e7531262988e5093e629473d513555692c5353bcac2bcee669864886930d26bb)
(b 178
(k 0x4fa6c20cbb4095293081285d23c9fa5a9e254cc4968da619fa89837a6c9340952c5)
(b 176
(k 0x277254c5131432f1625095e4d59b2b0a96f9e22272b61a5f412429da0a5aa624a531a4859cef313fdbe66d2c3d5fea390697a0a988a1bfd494146fcc50fb3866bfd3544d5f1357fd9d3151e572d)
(k 0x7fc652d44c14b0b74a26619eb2b1432f)))))
(b 161
(b 174
(b 112
(k 0x47cb5254e44b632529269cd0c24c8fa1a8eb5a231f)
(b 122
(k 0x96a84475ed4f17b11e8a50aae143753b9572350c284912acee399664593f33)
(b 222
(k 0x27288ca53508fbaa26a89664f88cb7d414d50f4dccc21aa13b82da05294796611f474ec8f2d)
(k 0x4d442eaea2c8c1dd422ad4347cb51f444136a8a162991a321694dc8d1905b91a4a9ad450216d37ccd1142d3955ded29))))
(b 188
(b 192
(k 0x8311ca524cab26ca14849f055c4d45a7a3e3f4db43490c4cf1466ae77)
(b 122
(k 0x11d0f2d4cd4b4fd11659aae4393f1317250c2c55d454861a242af5262685a1e77)
(k 0x875595e8f15747a7c9b2949092d514a2a4255d3d1f8983bd5cc13cd2185a2227cc50d255a3ca142c4726ef66f0ab348a7d2d7b47d663ba161fe81619260d23ba0440c4d3342d4a83)))
(b 178
(k 0x1028359d2d4ac41a4c96af699a56b92ec11c9b23e9e999762054d47cfd15e56c5)
(b 186
(k 0x90a9696e3c86a16509214b54b7fcac8f14a49847abcc324dfea4aed33)
(k 0x55ae4fd20d4753d574b4858c3286272b50c2f73b516969ca2650a162af5542d5f466565d54b2ec3f27a92aacb544e422052b4848308fb4a929095644d0550d9c5097695921524a140d5e5b0d)))))
(b 157
(b 188
(k 0x42d1343c1e6af246265aa16889b6f927a8ba625c9e68ca1e85986172bd204478eeaf2d626fd0b36f9861beb92d4c38ba16a7a26232953e51353d5eff)
(k 0x4c50f44c8542c44d7a58922969beb90df2bd2dac96a61899abd3130d2541626ff18a79a3294a166093d2c4af16d1337dff0d11362a5242a62267134b5314ad7311))
(b 149
(b 167
(k 0x15681294206122d94a50cd52b45c9e92a4e94a5c85cd55425053b4852d4352b47d0313050d55865284dcccc32950f2855140956e3)
(k 0x13b0d2d48136d294951f0915ca4228f2d5096a60c3ccd266859298ba42aca2214aa124e6a284b93155b89bf509))
(b 137
(b 167
(k 0x1562dd54812547d294b50fd8ba668f8a55a97292c4c9e85290345baa1e92929205332a5552d54b4da3214b19a88a92d55596899a269cbf52d494a92d55723)
(k 0x1454c4a524c692e411344d14a94d6ea5da728c9562a5554d65b090a2ae4a14462e1731f4c4a556d338985a65317444ab3cc61d438bc8539102449425597228533204ef1346646fd))
(k 0x4891f1313347af4aa9fe40a46b50c17fa0a48840bfd058994ae3049973175e962096ccd3d91aa258c5d357f8f91335ea1655c8d5589bf4db)))))),
(b 66
(b 117
(b 98
(k 0xbedf2d43b54e2f9cccd3946f0853148e348b61e30139cd734cc90d88496ccb35c5e8f)
(k 0xdeaf2fcb12d4cb1ec10562549965a94a49a3cc9212479be7fa76888e69712d65a261e635399f6759c2669caa7))
(b 124
(k 0xbf36cd529cc52bccd4acd3384295c25fa5c93)
(b 159
(k 0x2270f1fe5aa27233352b075b256a66c0cdf0bf5a9b66ca2669a5a6f99b09)
(k 0xe35f92eb52f45a95e2a4cd29cd30d784aa69c90a34abe7a5894a91075a8d2329d0320d821cad520562236c132cbf3148f5783acde83334a51fca325d6b21))))
(b 36
(b 110
(k 0x1c2931cc7b53ccb15733becc941459ace39a5664c440be935ecb61354999cc99585f6596709)
(b 124
(k 0x698ab1bca929d8670a4cb532cbf)
(b 117
(k 0x1cc0d2df629962d4d63385a8fccb39a5c7b3842266f628b666966930df539661ad6a669ca59ccd11ce12f911379920de5597c6b11ccd29ce6a3)
(b 103
(k 0x1a6a537b1414ad13996a6a9cac929c37afccd2cc1bd4653966cb)
(b 159
(k 0x3161e70b64e336d2b35515404ff37ccd2429699a8d9be87c0c3256a699665e9aa5897e669bf09)
(k 0x19a9b2cccb039a6ca35295e6499a5487f5a85ab2c9b59926752fc2fd2e398f6598335aec12fcb152c69b24b32d53636cdf34cb53354691))))))
(b 46
(b 108
(k 0x10f41c8d054445ea1e919a6afa4e809fe16ebbbfe233d0836992e659c2759ae1ff235a9f71911b509d6c90f64993709)
(b 120
(k 0xc32acc503fdc6b5398d63d9969ca5c2ace6909e66696a6ba6cbf068a3d565f96240ce3344ff5a942830bbbfd06b7)
(b 114
(k 0xcd027ad42b32cde1f9ca8306f3cc835aa5cb7)
(k 0x4f4c52d475354af2ac16b0932c81618f6197091ed4a3a9aa579069718a6b9213348335cb1314de5ea6c61adc1a6cf384d76286f3152b6199a3a9060068f5b9aa93))))
(b 56
(k 0x60b0c9b1bcc529c3f1ae4d94e9333c3c4cb5a9ca4982d5fea4a5a40ae664a260b55ce541936bf14e499ca4dacc4187e49a563d996599c264896af67b2cd674ac9b24e12b7)
(b 108
(k 0x69b2cbd304c31963fc2f0fd064dad42d45f418f635936cd06b6f8f63399a16b0f334485be66c0d6741dcc4fd066ba12e5)
(b 72
(k 0x1964092e66afc730cd304d72ace62d97e58a6ce51560ca6b2d52d26cc18492349d574ada965d4759d06a3)
(b 48
(k 0x5b0b5a9a8eaf8f6819562d4e657a5cb7084bccfe2f86198273204b52fd2ea30bfa3866b04b551a06679ca4fd6e83)
(b 78
(k 0x6ba6c973253b08314d2e53a04b70a7959966bb34538b641996e5)
(k 0x7f081394b13f9464d92e95afc6b1cc67047488fe51956618866598a2997e338338d60b04779956618ce299cd2e5b81cc8e8182ce517c6741b24a7)))))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x440118100000000000000000000000000000000, 0x40000000000000000000000000004000800e080a000000000000000000000000000000) ∧
ClosedState 279 (0xc40100102000000000000000000000000000000, 0x40000000000000000000000000204000800c0810204000000000000000000000000000)) ∧
(ClosedState 279 (0x440130100000000000000000000000000000000, 0x40000000000000000000000000004080800c0802000000000000000000000000000000) ∧
ClosedState 279 (0x440900102000000000000000000000000000000, 0x40000000000000000000000000004008800c0808000000000000000000000000000000))) ∧
((ClosedState 279 (0x20440100100000000080000000000000000000000, 0x40000000000000000000100401004010800d0802008001004010000000000000000000) ∧
ClosedState 279 (0x100000440100100000000000000000000000000000000, 0x40000000000000000000000000084210800d0802008020080000000000000000000000)) ∧
(ClosedState 279 (0x440110108000000000000000000000000000000, 0x40000000000000000000000000004000800e0802000000000000000000000000000000) ∧
ClosedState 279 (0x1440100100080000000000000000000000000000, 0x40000000000000000000000000004000800d2882000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20440100100008000004000000000000000000000, 0x40000000000000000000100401084010800d0802000001000000000000000000000000) ∧
ClosedState 279 (0x1440100100002000000000000000000000000000, 0x40000000000000000000000000004000800d2882080080000000000000000000000000)) ∧
(ClosedState 279 (0x20000c40100102000000000000000000000000000000, 0x40000000000000000000000000004000800c0800200000000000000000000000000000) ∧
ClosedState 279 (0x20440100108000000000010000000000000000000, 0x40000000000000000000000000004010800d0802008001004000000000000000000000))) ∧
((ClosedState 279 (0xc40100102004000000000000000000000000000, 0x40000000000000000000000000204000800c0810200000000000000000000000000000) ∧
ClosedState 279 (0x100020440100100000000000200000000000000000000, 0x40000000000000000000000000004010800d0802008001084010000000000000000000)) ∧
(ClosedState 279 (0x10000000000440100100008001000000000000000000000000, 0x40000000000000000000000401004010800d0802000000000000000000000000000000) ∧
(ClosedState 279 (0x100008440100100008000000000000000000000000000, 0x40000000000000000000000000004030800d0802000000000000000000000000000000) ∧
ClosedState 279 (0x20440100100008001000000000000000000000000, 0x40000000000000000000100401084010800d0802000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 109
(b 167
(b 110
(b 188
(k 0xc33694a8b08d2948e8b9dca334c9f26c8f09561a3247a86869da4d9a64c96c3b5e240a32529d64c95213335515254552d3c4da6f)
(b 107
(k 0x1114ece74f96c435171f895234a527e56779dc8c946529324351e4d91a6f)
(k 0x9f234812547692b35294285864f93a5291b132a49908faed024f91e4ca8c6aa26879d624a71454d53c459502509532d3ad19ac93222284c04d51751943e6a6d)))
(b 98
(k 0x1e4812e4eb1ee5c8b637b5443cf74565614f2b4cd4b50e1a1be4696825a755dc04b38fbcc1ab2358ace222b195a3e7b88fced034ad2e9f)
(b 94
(k 0x404ed10190a5a69a8292a262871d4cd134fe129d887d152d486468abcd1709196d2b31d0149c6a31d012862e599a69f)
(b 86
(b 124
(k 0x3ac43a5d0157cd34646f09e9950f95c442032b898fea193268c5c5293e3791269a329e93323)
(b 96
(k 0x14b445330c1c05eec7a9eafcad3f3bc44e7699ac6ad8fea5c5c39d428b94a619a723)
(k 0x8c9d67916b5da869da7e9993348501869ee8a837afe46f304ccd4952d92e25c314f49d20515898710a8b046a4a8eb0f26453e264a9332d354dac3)))
(k 0xa91da4e95221e951b5154ed1758b3c33d2a46952529ee7f2ecb330c11a6f21a064e9ee888fe246e749ced224f71fcb64654b4052d4553d3dc545633b4ce2e9f)))))
(b 169
(b 110
(k 0x2570d04acb5d23692d899cec315e4fb4c848535032b424ee8c9d64c936b1111459465292a4daecf1058c6612489d65ea2a3695b4562717)
(b 94
(k 0xbb44c25e66ada9644d31544bb2b50995c0d3b058ab53e1b64284a2b17)
(b 98
(k 0x22668c84e93b53d0769dcd15da1e789d67bbccd31da4b9ee69a447b9829f)
(b 114
(k 0x48b0cbb274445174fa124497652ac467922162f1908489de265e9daa1)
(k 0x4d509074c24c7618f3689230d3dc51dee88891848f768a2b1d1d28c848cf5092ed4331d1990c5c45d3e67896cc54d545868ac4ced)))))
(b 149
k0
(b 159
(b 174
(k 0x12ba8c3d1d2dd0d08eade1a4bb0c2c63a89a5a25d134d642bb089a6c976896e58a5ad3)
(b 176
(k 0x11d4c586879dcf10bf58a2676c542434f5d9431dc3f4acb3242879e23e9bcbb5191e35b442c546459e25996e274a92fcb12dd76eb)
(k 0x1a28acad0f069c8e3a8aa3e9798e89c2c21ea5688545a297256258de59b4cbb4da5a5fc0ced)))
(k 0x11d51c350f27d2f17e3a93e97c4ccf11d5f85193f4b4be1e4595a4be2aed40c2fd0f8ea2a25a911765f92245c861a0918ecc4345564f923411224bc84cf81bc4c32dd09)))))
(b 179
(b 117
(b 169
(b 193
(k 0x13d56cef4d45d44b7a90216132cc67a9aaa32b)
(k 0x5450d4ccef42c4f69a53477284c1ba96e538456c28529d7610ad9a8a172b23e3aac69a8ff77a16a9ab615a9aa24a71262baec579423a94e589dc56c2e5755))
(b 161
(b 175
(k 0x46d230f7559265392e6997b2b)
(b 219
(k 0x10d3dc1952d95a7eaea844fdeec1256d90355095ed3)
(k 0x2aa39b068691524e232b46d0948c14315366564b90d2228a83290b15508bf6ccadee2dcaf69a4e7712b4e5ee8697a44942918d1285090b7bac8da60acaf6232b3de2a8d)))
(k 0x13510da7a36918a8a3b2d4cd0f305214350b23aaaa5b159593534d0d84bccb93bc42e1a87a4e9a8fa90a3a2049d698aa90a91c54d34753550935035c8a429ea850b96bfcbd)))
(b 133
(b 127
(k 0x59bd443af5092bcf3304a31231fa029890a508a279850cad3f465ea8281bd3aaf3cca53a44fd4a95902f545d0584adc519d2b9)
(k 0x294bd27caf2e4cf0bd7aa2e95a0690a8413ea37598e4eca75e9a24995e28d7267828a14912f4a508aa7b2b769eaa128caf3acb95fbdc2eaa8a2a657b8e715190a225b99e8c9949d2249b809eab1))
(b 125
(k 0x20d4aad2f48923467ac4d328cab069b3d0f7c9fe58ae41f32f879fe799561ccab234a128c8b15d21274b969acc12f4ec05062029d236425783ebe4d3799720fa8307abdcca69a4cb32e556bb)
(b 149
(k 0x84b0480a2e609eaa12ad21080abcc15b8814155690aec14a50ade1291a02d32e427d825c8c133cb948542ff)
(b 113
(k 0x8d7bc54eb40445c9b2ac751cc7b50827e2a7595af743cbb34d073d13e80809f7bbe65676c550f4950b202539664faa29293685bad03415072f2567a9153d5015d83d68a6969a0ab7)
(b 153
(k 0x202bb16248b04cf295252e4182599a8b18a99e7a972a105fb3d62404cf3dcff0ad7f9233d2ec455ee7faa2f36097289)
(k 0x1032b26b4d0ef5d99e9a9ef15464256b75da1e5899e0f744b04b32c4bb11595a1e9fadd42f5)))))))
(b 186
(b 167
(b 110
(k 0x142d32a50b194bb09f60926529465493a96a16479012c52d294ed50b543c8da1b5213066a58a46c3)
(b 98
(k 0x13e89264d12e4a9284132d1809426aa7abb)
(b 82
(k 0x4cb3d63012b4b3099758b650840ac4bb294736ab04162655d99e5284c99566d1151608ee4497669844a9cad2ee028586d2ecb32b65ac3)
(k 0x296bb27cd3284730b94b9a653952cf0f74788929d0b1dce629cb65d962c3))))
(b 169
(b 110
(k 0x6ca4d3a5292a4292b50b4cc12f44ae3a8697a8b93a13a95304bd9a8dac303b9bc9f24e56c7aa68ba16b11354c9628a8bd2c4ed4084d526af30d3abb)
(b 98
(k 0x1324ebcda244906529026a942bb304af2449f)
(b 90
(k 0x4b4ad2cc20db268ac4d302565b354edd258a5e244d14d4950cab18eb0c5885b52da24093a7683ab44c32049918640cb49d5f5554665ebb)
(k 0x142bd0e998b0cd30cf4f9d6449225298e5e942b13440fd625088b98d8668ab461a2e399a650acc4c962539667592a5295abb))))
(k 0x5db542e50f5185ea3cc185a2aeb30c09fa3e168ac758668976182eb34cd13661a186d3255213ac41b04ed3661ef33a46ca6a8a97a879a22370f5451742cab7497705)))
(b 193
(b 95
(b 167
(k 0x4fb1de279aa4b933cb734d154042857e5d9725bba416f21509464b98ed5176569465c99ed106d4c54282a2aa88e969a029a8a5944774d5014a912c3)
(b 157
(k 0x9ec85190bb90922419566196f0d49d3146c12950dae36688a386a6b053cd233e4639298694669a02167012ed0d1ec5da8da23e5214166b03)
(k 0x18f0150a2a5b9b3173a4ed3cd051d616eaf3ac69494893a4992f60255aec206b37c874c24a1344bb20c992f60267b4c09190ba503534b0a0686a62d11094a9e6a4cd60282a2ac3)))
(b 88
(b 117
(k 0x4256e9180952859a31d15b0348c9aa4278ba45b9e24b90621367504972b66a16f099f93b435eef50ea539525c8ad2850a448b720d2aff)
(k 0xf11672a5269f922d32647f867bfda628dee48881aac634bae4ad08741841a7da62032f7b92ebd))
(b 74
(b 117
(b 161
(k 0x216a28910b3aa9cb734c4050d98832c450346d274260aa107ba162284a1a8591182aac59c835b93e7b92e95)
(k 0x11d43cf34250d42ce921a81a6a9e9354ac044761281c14215126993e5b9032154227ca12e52aff))
(k 0x78aac1b5e2419fea1264508832b4a1789aac70490f5529dad90ab84a1ae93fcf169adcf71a67f9aa2acd333de2759b27496e10d489fe63a06f13acd93a542b910d4452b27d0627e9f2dcb925da6bd))
(b 112
(k 0x61d05153c4ab414470f574a0a55a2a879da97c44f910d7a9f2829fe528b77698ea11355b9e2509d2769fe6383da14552f5054d4c761c042858e285522c946759da30ca52a4ab74850a4ca320da321)
(b 117
(k 0x1313c5212551543d513a448a9a1eaa129c6d31e629ac0412b1d84a1e90952f305fc85425c95a53bfc7f90a369013c4d32adea5e9a305)
(b 127
(k 0x2f4ab33caf084c4523435ea80942829fe142ff424913b4b97497ab7)
(k 0x852a4b710d559fe5298e688f95e94e5199e5ba0cb91126397a80a424a9fe971da749521f2a93a4a54145190a36bb57e3e50143d05639a2a1)))))))
(b 95
(b 200
(b 169
(k 0x2848330cbd0a18b9fe4dafc45d423ba52789fe84adc22ebf2b506319264d87724c9f5b9dab128c346427f89315c3926c8bbd868a2cbf26c4c9a283b289598c751dc9352ceb5cd094667276946bb)
(b 167
(k 0x45ce9344d3534d5186509f31516e93a0a126bb868b12dcbb2e62ef1)
(k 0x4857661bcced464d3284d94450926a88a2af93a4142bb30dd27c9ee698b12ecb928cb70d149a2a9a946af21a8b9de43a85e305)))
(b 171
k0
(b 207
(b 169
(b 153
(k 0x4acd61abb3dc5096290c5d2f3c4ff)
(k 0x2f4d91257c9b2619b42f62a6c986789d27f8d4285aa749866c886a4c7b2cda25ed2c8ba2292a4e94895c5d0d6c858cae327c9dc3fd7e5da8c988b130db27697a444bb455f335))
(k 0xc38a9b2f311169a2a0a159c95a27bbe4ed2528aa464898e9a890aacf9505352460676bc4e905bbc5aa689d6509f2ff))
(b 169
(k 0x73afcbd1dcd329a7fa0626295484d99ab0c256bf2de1af10ea30d4b1fc3f1dc3b17ceb49a32338989fe94c45154850346506bb)
(k 0x4d6424d62af313584be5193b44657e63850e969349523455e64941773d86a6eadc8523819f2f13a468884a853d494d140e428c9f216ea12ecc38a881cfd434ac41a56519728c8a14f56f0d49de2ff)))))
(b 88
(b 200
(k 0x4fcd93cce95bc25054850110198a92909e68492e9fb0c1736786bc41aa51d453f6085b5c9a21115696c9720d864d8446f67896d3f1aa9fc8d6eff10d3fd46119789b2a35c8836197af7)
(b 117
(k 0x212852c5014450d2f4e91de9391588a1e92a62284a786885a7eb72b46f2acb191bd4256aa58873c8d1d49d0aff)
(k 0xd357c250d7aa028aa16559e27fa2241adcf72b4142b77fa02419a67b9b257922c13447c9da6c9a27488ea8d1543d0b40de2b913e5b82069b2dbd50b3b4e94048369880a172f7b92ebd)))
(b 167
(k 0x54afca31e233895aecc1419d32126c22a90aee1a91bcc22552589a64d9d278a7c20d5a4fa465f9625cb0c3acf128eb23ad013c56274830532d53ad211ecf99a895c541de57111ed1d7a8f10ce46b7)
(b 169
(k 0x84adcc1284c7484f10da7a9b24897a4b8654d4c14855ac33b426d7a98a3a2130531cf39a884be531465ea9092b76aeca3095c35174442ddeb19424eb28cca2fddab1)
(b 171
(k 0x22269a36f53e4a13b5174549a986e91175d9627699e48824636ed3a572f1)
(k 0x11d3b42ee6a8a9eef530d213a4176eb909da9885dbc4ab34cc1365e67482c4ed95c55313dcd37ac34187414645ba3ad37a9d6034d666a8baddf309)))))))))),
(b 103
(b 165
(b 178
(b 167
(b 215
(k 0x4982cc53b4dd234652d14b4989f2cd0653a56296f742546a981fdc241d2ca754d171f0de419262ce5b20d3e45aa61fc8b59a5733)
(k 0xa31cebf3354d2b2668ca3ea9a5658a46a8859c8d339caca2468b28e3b4b))
(b 157
(k 0x98d044ae77155951d0acb26625ca4733)
(k 0x91b4d4b4754160d754bd671679ca32959ba7aaa28f87f59e628ab7c4c6964c55399a0a8fa56257414652daca5ee12ea7aa0aa8a7296aa61758fce53191a3af7)))
(b 174
(k 0x2a66f0a726ea6d7404cb454e12d28aaaea89c28dcac46eba709429186b384a195a0248d337fcf40a39daa6a39cea1ce45dd36659c2163555054653cce524c63767)
(b 184
(k 0x28eba56b5ccb07721c7fb3a5e9e95aac96226f59476bae126e97a32245194e68e2977d94bc4a39be979965ed69093a3a6ea11f5e315)
(b 186
(k 0x25aa1070ace62116b34b5af0114235d315a53d8094a8ccac25aa1a58aca84b155e2af71338a851b1f05a5a46a9a7aff)
(k 0x1674b5014acf705a6ce58996ff99a8e9da57190588fa50bdcff7d851cbd3d1ee9e92245a8efb2d65680a77150f14f52f15b519264fcac4cd46d70a3509b228516a3bde2b23)))))
(b 171
(b 157
(k 0x8aabc282d7326363262293a028112f8ca2a1928332d198da02999311bc913de22e5)
(b 181
(k 0x12d11f56a7aff4bccb051b665a58a7aacbdce5)
(k 0xb9205672c4cb35d3b3dce53348fa3a2972d475c29e9ea659ee9921aad95b2628fcb51d70a7665820e8f2d6ba1258b64ff0f25095d2751f204a16b8a5d4c4a6bacd275c213d70a22cd7f996e9)))
(b 201
(b 123
(k 0x2575b7dc54455af010a18a859c65234550143486a3284a8dd2ff)
(b 111
(k 0xa14b4cb34c47dfe8a99650a04f11ee78b94126f78a878922f7859c2099ba4c3153c4997fa12df)
(k 0x3fcf1385675753f32c93364f94241a679809ee859fe7890b3fdbe993944b5157ba120a186b84d728d3f32d153c602232e945480a2b1f4b5feaf)))
(b 183
(b 157
(k 0x1728a93f1127685bd40e69dbfcf53962333375471592e5025998a8aa464993a2e5cb0d)
(b 167
(k 0x206671d04350234acb592b3334a65a57ba466aca6092a99c5499)
(k 0xd7384a3a168ab7d1f2c567052994792cdc22e56d55451334938fe996fa2a58bd4f92aa9d8b4ad4e948e1a859b2256cd2b4954c5234fc2cd066c96951982659632f4462af7)))
(b 195
(b 93
(k 0x37ecef51ee96c451b3652f424f14544a51db3a222574786862b84d75d53f3fe3e8a9e301)
(k 0x10d424e147456602ff574f932cf53dc0df32e1602d928423eff80864bdcd75d5018aa12cd3c43fcdf4b6227aa1237cf73c62ab9))
(k 0x88ca4f2f527e97c551d3e422d0b2656d7a84b622ff7496a212994a52f15a499471f8093f083ad96d49936409ca97cad37424145165092264a5e49bde2acd))))))
(b 96
(b 201
(b 111
(b 142
(k 0xf2df51c265be389fa4aa8ce30fb87a1286a1691)
(k 0x394d6d30b21323c8d2a3244d6df0e637d334ec9d3f4d672982d70859de8a60b2c3b926359be3d8e50ecfd24457459153f45b245051fce3264e6a1))
(b 105
(k 0x3050138c7092b1f196e54b4fd11f6b9821f2814b41f33587a3efd50b1c8f9c2425fa2772b43602d31c228c931bccb3b9ae9d)
(b 115
(k 0x1ff1f106e54ec43d06709e24d5fe65a04df)
(k 0x1226b6ba74879028093272b1c246fd2661ed31ae7f9c60fd91932d7639e26f9c242841b853aad1354b4ea8ca3e43ce5404a147d02709be1ee83284f132ce137c6fa3eff4c899a46c7284857eaccd5))))
(b 208
(b 165
(b 178
(k 0x7f96cb148d6726291bdc23ab9b496228c5b2c5fee1123598fe569e226b0548d627a97a83)
(k 0x465ff333dc9785c9fee14ae66385377bc3c99835d1cff4ce1e6c8fa95a3b232d2b88e12c4d335e028c849a02d787a462573363dff1f))
(b 171
(b 186
(k 0x8c9928334d0f041ba4b9a29326cbdc22e927495e8793a4c972294b9264e939b84ff)
(k 0x1357bbc43249d88a32939af3b4743861a7b9066b88cbecaf9a8bac3cff4d5326ccb497a32262949eef14d62280a3ae5))
(b 177
(b 109
(k 0x1be6b518a61dae4ad0b97ac45010f75196214b334191f34c9d2e5c2ff)
(k 0x10d4d43de1a43529205422f4b93fcad708bd4cd274ae032d16640932808c15284c9ac591dcc1544935cb7c20e227aa8a609f297a6680b9488888a254520d51305ee112932b4d780841a65ff1f))
(b 183
(k 0x3d46b594dd47c3dd7240a924199678a470d3e426b297b9627ac443c4dd4085963a813a45fe23355d52d998a52ccb9246df304b194a3eff)
(k 0x4ad113fd0d1ea86897bdd1f4fd5535ccb85ae4163018fa229aa6e7899686b54a4a7e7da56938e12ccf72c4385ea7bae61a788e9525354acd33e4f139478bde2331)))))
(b 194
(b 165
(k 0xa14ad334746ba670f2e519080ac5f650a763fa67153c42e65711088a0e1e7b9af23)
(b 171
(k 0x4d4f7284cb20ca74cdf62e61b2d1267ba1a5088a9cd0d70c7cf10cb86b9478a4e889b296a0274a2b3b)
(k 0x9fa4e1f234ac8aa569fa6a8ea3e37d3324d152751f2d61efb23285864e33153c61a8ea4628a70e4d235ecc159e1e6ea76f711f6a9c24e96a699e24c9be15b7dcb52b37cb54461f01)))
(b 165
(b 188
(k 0x43e3f454e4ff4cd191623e95a5a97a57902429431526641a2b11)
(k 0x1338abec17adf99a2a1ce99ca55195c2441a767b9fe8a9ce5156f58d3995858cd4b9284d399c7c124852c5fe162ff137b4b844c726f79d857bfcad31cd32e4f12f65711))
(b 109
(k 0x2941f2c4589ca4094a5b1e2879be698e6459bc43cd57f95a8aa0c2bdfe8aa1e16c731e572e1)
(b 137
(k 0x10f464c134c751f50b1d28483edef19555092862a1e61eb9)
(b 144
(k 0x82d14f724e91c3c488b23c96287cd43dd7282a1f1505860b3b889194552386a6a80a16f1)
(b 186
(b 74
(k 0x284d351479365154150107fccd0695a1e3b94ed703654a832bec65ca76b58ee6ebdc4edea86a0287a0ae1)
(k 0x115295013fc7fb548a9ae7f9c3052d28aa02a2a230f1c21d895ac4a1304a6256a32b4ee5382c60ac94acbd0c17ba2b193550681))
(k 0x4253143493a6a78c1515070abdd25887ca669578a13190ff2be32444e93fc7bc54a15c9aa22aff3ec93c361e8087dab533434bd3e4d5405032d)))))))))
(b 89
(b 201
(b 111
(b 112
(k 0x5b2842760a40a2c5312cb31fcc510570a2a2861684a1a699f29305f669824e9163b8ae8e80ae35239dd02a3)
(k 0x6fb34e13c4f734c771fc731ecc92cc3f5ae2770578a92879a66f882a85491e4d366a8c1acf237c7717d466293a59870c15093dd0b1acd33e54293))
(b 123
(k 0x13b152cd01084ccd3660b84bd42c2ce2a7eb7cd30286dafb8a9fa26b15828a4c7d0d454e342e02bb)
(k 0x15a5da046d31cd3464414fd56b242129d6b9829910f33926509c25d8933c4e12ed022edfa6faccd5)))
(b 194
(b 171
(b 132
(k 0x40bec8db35194cce512d8da32fd4ec3355a629761a546202fd465271f)
(k 0x818c9323991531dfa72acc3dd5ac90a17b98a1faad70a94d3126568f2589421465dc55c269a92cd08aa8a69bdd4658815d42a32b5c209d78a4cfd0ae7e9ec7f31576b9))
(b 165
(k 0xe148d5b3e5010aace5592cd0f4b6025ca331f4441f5024e9320fab1384d737d5d66849aece115a51943594b57315)
(b 169
(k 0x265bea508acae7271a8669a922ab69524c93863e85b349694a4e9bea496b0f)
(k 0x4b511059c64136b1959c2cd47df60599f4bb40c64aa8f69895acd7ba2278c54d54741e2669ab49455ee10d35bde330b1f6868ceada2a99a3e264b91ecb31d4d55d9ca1ca6b514df3751f49a230f))))
(b 171
(b 132
(k 0x13b749ca969b254dfb1b3dd330d97aa021734574822ea6a17ea1f1f)
(k 0x15d5a50bdcb1384e509d5689aa65768ca94f111f569467bb241e27d3852623ee13c55a334691d50f50acc06b3cbde8a7e9622aa793a4cd23288a3efd7089dc653149de2b9))
(b 177
(b 90
(k 0x6fcccf526e88bf4e54fc3f4bb519624e96672d1c70a8a809a67a9431f)
(k 0x1426299241d1cb326d330d75999d1f22cad17299992729666e87ba8c8b3163f1107ec6e8e45a224b4b3868fd3dc8b205012ce3ebb))
(b 165
(k 0x8ca7237cb14ace199851bdd538fc454756cd7)
(k 0x464534b98cbd41724cd16622cc6b205492c6326aa3a78c3447d193dd555c992395aa528d32ec992c4d537c4652b56d5a91a8f352859b0b13f5363e26511436626ba3b01))))))
(b 82
(b 201
(b 108
(k 0x405051ccdf0794a82265b0f63916698da518e382a0485085459be7f891c3c6bc050b18e42bfe3e9907fa258e508da42bf4285237f9f2829facd)
(k 0x334e52046d066c7dfea309d6baf49331c6693a49aec26a82a058e4e8da8c89d649c6304ff2859aad))
(b 171
(k 0xfd454a7284c12f4e53244a9626690a5291f334fd4988ab94fd444f14d438e2a4c9fb2d50acc519ee9aa1e276b16499a78ab44d54a5d9fa4d9425195ad7)
(b 165
(k 0x256ad9ae9aa5b1f12da3a3e919f2166a199c3c59c45190498ed6607d7bac4bb2b4b5669027893315)
(b 177
(k 0x69404752d4933948f90263a02649ca5aacc1270d47d665da64445625d926d523eb4a82aa8bb2b65a8c9f27296a88a46a5)
(k 0x2663e5aa2264963014542cca142e1a2daa4a2b2b264c950d0b1625d9265699259c7d2780b34176d742e3e889e27bb540b32661af73e62a6a94a569ae889e319)))))
(b 90
(k 0x50ae43c942b3294ad40414305598a5ace0291b5c6f1353ea227ea1e7187e9b47f334ad274e380aec3e66a2aacd3560282842d0f7bae5e26c82b2d74c63f0146d19445fab1)
(b 94
(k 0x162d54050d324cd0b1809426f9faa52b4d70d799acd37135969fb05)
(k 0x3f501435051cc15f018f8d682ab40fea51cc778da1a43850c3d0535d4ecb04050e56d255e6b9724c81be1eaf7e90f7282755e50a1cb129c3fa660a1fabb3847335d052b54ac5)))))))⟩,
⟨(b 167
(b 117
(b 115
(b 86
(b 179
(k 0x29e84c34f745c4f61688976aa9121d48d5594a42d5175cacef)
(k 0xa717c7b40441e4e8a84b94cbb2ac9512b85976a7c9eb26d1275693a52956d14344365642d3d48622b49114350f4842cceb4b93a2af5))
(k 0x14329d1740d0d4cc42acd2327cad1128fa46a19ef4f09d2a5062466f4fd032031720cf716d3ebf11e889ea80a1a5290d899122868ba66e729646b7))
(b 103
(b 86
(k 0x1eb3945453a3d0912b86a2f33143848a7ace1a53c844c66629e9caa26d29e8668aa689a1a0771bdeb535a4d114c9521aa894f139589ccad2d5641d56b133467b11)
(b 90
(k 0x4b9b52312b88a128f836c451f4371e096d2a1646431538894e9fa668484b91a1a731212ca26998a73e92a47a465b21aa5a469694b03)
(k 0x7d379ee298b69f444868a19d4b3336228a8979091e4a94a3e8a7c353348e2683)))
(k 0x2268a9f45395acd21485a9e399725ba54b50564dabb3d48f089d55ea898081dd6f514847d2ec9723cb95a83ac849329c7b1cc9f03ad3e428ea6680932b73452aa5)))
(b 110
(b 111
(b 179
(k 0x1a650a4c691faa53ad1908f28da65098290a2a81)
(k 0x142a51f4694acf11d6499025096c9504997f1e9daa659a561de3ea343434d61104e678850a4e7212a5d34a3240847c34c1285aa4e5215155345d15242f134cfa1424a9e4fd2654b23))
(b 99
(k 0x1faab284c12a4951a4136fd225a6a8896aad21369025492b2313b8c8919bc778888e3492ab3a8c8ca46a2a227ea5a4c8226327eb4cd22470f4aa42f5112408893f47d465ea116b53692b13)
(b 129
(k 0x9d0ca868a236912ab4045a9427a95613b192245594e810de9f91837d4546c1)
(k 0x48d568991234bf43ad12469423c9d2464eb28cd2c12a49913207746a224cb9c98bb4892464c90290c65562742262e9f284ab28d82bf))))
(b 103
(b 111
(b 98
(b 54
(k 0x28711205032ed1f0a74990f2b54ca52a69da6652a0693a5c23b272c8a8bf5070a9dd50f3d4a62260a2af7)
(k 0x298b69317c512948111d7b94a0ea5b0fc4314d26408c417c974652610c5f5289cbf45acf51541dee652869392eb5ab65da0691a667f))
(k 0x25aa52b421dee4094a3b4a53dcfe50afcb312e3f83f4e2852a456b445d9fc861b4ad344f725c7f3992b425134551941d3f52c2655b234cd0d0e64b8be3e8ff1f2d92b39c972951934e0693))
(b 114
(b 99
(k 0x14294bf4c13d4b51328ca4b2d2043d64a2867f28513184f52263fa04797e9de8c96b21)
(b 155
(k 0x131b2c451543449652ac9029ea4323)
(b 162
(k 0xaca263e94265304669fa4c9ea8991339)
(b 183
(k 0x274fd3544b4f154a2a65264b522478a7aa892659a0e2064323)
(k 0x27b1148c3f8da09cd267a895b5aa599329894b92c9c494a2988da0df8f20e4689c3424b23425032259a89a622431122a90c8d397e932e7)))))
(b 108
(k 0x1429b1cc9746481264b5294bb304e111a0aaa91cd13669d2226c13f54a4ca0c113136691a4c9765a94a1333944d254844964ea52d5a28b)
(b 123
(k 0x2055a8b2946f1ee4690e52a8c528de096811bd162945b1b47f22d094350349aec9b)
(k 0x9b96a4aa5086a8697498de409064494607f498ef111f4a13842d49a49896a352aecad2349f12e4194e3988abdc9f49546102458db2528d4ac1)))))
(b 96
(b 111
(k 0x5b1cd1340c3043e7b8fe2d85b50afc47d13398fe27e73286460f139b4e06930c12d92a819a6d1b1eb387594ab5484909329505375b065670832ad6a8d2d2b1831f44d15475eea3)
(k 0x26cda7aaa2a50692156622e41acc6f3dd1a928892fd452a5074950224ebf45c4f57f234add61d7513b4974fc9ea24816a8759d2654841a4a9acb9c8322e8ca254ac1))
(b 173
(b 111
(k 0x1427892a931fc7b87bd44e72ee8659a961828aa434352d2d8fa3239e4656c1a5825a92af7204a1474b348e4ea3)
(k 0xa31435092a869091464ac7d0d49d17496028caed230653993a404694aa16b3091a8d1a4e887a4675205253bc4fd2336c650959834a9cad2840df01b5a8d9a12ebb10b8fa7691a8daac1))
(b 187
(b 111
(k 0x4b4b33855b2053d3c4bf086bc5431f722699668ca4c0f153b864668a2642d468ea2eeb)
(b 123
(k 0x295fa548ea808caa142c9d4540a55499e5a0cea125536b30fd5293a2ca020ea9b50aec4e94a5395256946c1)
(k 0x92acd025094654b04d1254b5048dd6e12cc674d93f6095a5f8ee739fa26cb52a4672fc930a99c5a66a8f28325576a5)))
(k 0x103b4a844e4a91950b4659a4c9dab329cad3544492e669765697e549a6869ee508469a49515a8c9468928566c1)))))))
(b 155
(b 162
(b 103
(k 0x22acd2cd0d2d4bd3f422ca14ee264b53d4561a8583f55a8ad6622bf21678a267e849cf62ab9)
(k 0x5cc3ca697e59c2cfd095a8d72599266c9065ecf4519aa8999a929668ea328aa1e868b32f4ad41cbc5ca7a1825cc4d2f4665687847d6a78ae4bf46493285253f6969f))
(b 165
(b 188
(k 0x22a9f33450a42107154442f26189a2b2155a96bf1e250a2223a9669aa6b9050a96b290a1e88a2a4e824de313455724cd114851b26da6b7)
(k 0x2b42ae42a5aec558ab44d334ee42a5ae45097255adc16e8cd1e268a99a599212fe6e5dacea5c6c172a19085d97aa1224d95b99a1ea9ca42bf294cd0db3126695c54bd1223f9a689a2a59ae55711))
(b 111
k0
(b 169
(k 0x14d05bb56b610656a572f66c7d0d1aa5f94a5a93a6992f4946966cc515)
(b 178
(k 0x2bd56c1059e9aab8c942bf15aa5b3523294d512b5f9669194a4c9aab7)
(k 0x464499828593295a4e5aa428ac3ca5334ab1239e857c564252a625a89eafc8ab34871d4992944857f3155824e32bf12b91a2aaf354a51b25acc56f0d))))))
(b 127
(b 165
(b 110
(k 0x15723898ea98a84931948b8fa27a695546d4447d89a528caa2af25291a6234825a3c9f133388fa9389966b91214d5425194522f211a5114e519919ea236a139c949eb2346511126b954626a5)
(b 111
(k 0x2ed46a514b39843c44a51ee988c31348d465daac90921296068f83894293899ee8ba169f)
(k 0x8352927212f49f042cc51327d0624cbb3448510b135594a136a1424ab24c3a906428e250855295565db4642b3)))
(b 169
(k 0x4c5a249a332f2dc48926849a25a81de1a89cad1956c489ea4a8775dc256e60a945d898a6d0b2ed1997a121529b2ee42cd)
(b 149
k0
(b 161
(b 123
(k 0x27f3d48d1328a6095e5d81d5674d92c8509)
(k 0x5ab4469234ab2844fe2688a4636509344b52ecc1878424d29fa26b78ca944444d9765aa27214250f6885162686c8d2d4a52528490c451b12a177454fd2d89963095b982af))
(k 0x13e899ee85a4e8da468ba32b92bd0d494b7)))))
(b 123
(b 169
(b 117
(k 0x13b27a49f49515a36c4d31115898da4e92a84ce4286a74997e848a8c5cf54255b0b)
(b 173
(k 0xbf4a53142c9d2f43de5285ab51929c4a4a18f95a9c93a85a2a09949a549d286628c8a4ca54324e12bb13a9889a36a168c849aee12b3)
(b 187
(k 0x4ec25350813e94260c5445d3a528e750bf4126bf4d9665095a60aa4a4a4a1269d285764a94a549466095a9684ea6d66d1)
(k 0x8bab4176d194a3259a4a8991542d31489311aa98ca498c2c992628ac65072f))))
(b 165
(b 103
(k 0x11395d6484848bdc6d294a12251989a073945c24e4644dee44a128ca2e479c30b0b99b826e7abf246818fea9a4c8b1225f95e4d8df1373894c24a12b4d15296721)
(k 0x24684cd6527bc1d1530c57844d7e7d2bca52cc9d508da61973211135c8f6a59ee1137ba9d869ea0e5e89ec5c9348d35425154a4a944c2d19))
(b 161
(b 175
(k 0x5697e914f4568f24f5528ab04b1093549eebaa128aaac584ea7ba4e3067a15a8b95a12c3)
(k 0x94986af109aea7ab4a628a95d8cb052d1a28aa6691a3696a0684a6283a1a11556b04a31dc938caac81a1a495034a5070bb50d24fa2b6324f52549d19454b32951324f0715292a2a27ab368c355721))
(k 0x139454c3435454b45652f2c54e5497e51966a59722fcad2ce0f0b))))
(b 115
(b 175
(b 111
(k 0x7da1a56a345ca930d03)
(b 117
(k 0x10a56a0f0113d425438da568aa469888aa47614253117e4896b3d42bd48da62b0a7e49e7a879438483ea9cad95a6e2a4ad27cb3053cad13a8a1a8b9528b2fdeeeb)
(k 0x26a5fab509455313a501494690739f9437ba2e918d228a1222cf721d0920c9f5fbac091a1a8e0e56c246a38396e4fbacab7a9d281a02d5)))
(b 183
(k 0x4ee4f074bd2b4342431527ca34c5232d94a4240bf5920d1ab33dca50459660eaf56890c54892d50a0835fc349f44d0916a5f93e49c46e4e8b57c1ca575bd42ee2a5694a39e1301)
(b 169
(k 0x7795a52d250f)
(k 0x1594bd3d4544be5683a7b3908aa7d4661a7a9fae475893c1cf72dd1a5587ba7cab24f07578ab4854a09fd65ee88cad334252346d0d075cae4e88a4652a12869128d039b855a42a6284aad86f53a503))))
(b 111
(b 175
(b 157
(k 0x1d4952ecab0979d5eea59fa8c913839f4b728649a4681a1a8ba3c13f2b2adeee1095c8d3773a2e93a1b21)
(k 0x11f0730d1324447ad41871d958a0d0e0e8ba1aa59f444c8f738242a383d0c3de272b4251b52d233e88bcc5292147baf647a224bd0439daabaa2f212f4e10909c4b77397a61a2f1355bf503))
(b 165
(b 103
(k 0x21c7f2947329cb32ec9725652a069985696d0373888cadee70a4d1908d9597a2fa3252adc2952e16c9721c5f295ce9b931455377ba32a3)
(k 0x2dd1ef1484973dc8c91e5e9ce7b94ad92ec788bf4849f29459245cea1))
(k 0x55af416b2f96a0e5084fa862a0a397cacbf6cbdd214350940c436569882857e518ea48cac5254698a32adcbd0d7b96e0a39dcbd274c4ef40d1746e0ef1)))
(k 0x992f43c501499d6d52340eef543e42a5a4a46932759ee44afc49a1a5fa2e13755a4ceb18c6f214992cd092fdea1eb0929cad2fe02c3))))))),
(b 144
(b 162
(b 171
(k 0xb9244a71d50732c573249f2dc345662f992658ee4f94e9913b50897d154b59a229394e64a0c4ed068f83265e831dc6b49e96ad)
(b 173
(k 0x265728794295050d34ad2aeb99ea4af934449aae61972284b90659ea3ec356a1b31)
(b 177
(k 0xd920e5e4891686accc129caf2624594ec30a29dd3f30511918930b18b95a97a0e9653a7c4bd4214249d2d638f84cd2ca99194eb7)
(k 0x2ad1148d294954b4bcb747d19099429429e95a8ca621617aa15314d50d61c2d1702de3f3f94a3a8b9a301))))
(b 127
(k 0x1333a95f0f424ab42c99464509625a9225495627d5e62c043a9920699e95292932830a14f4a941b456657a124898a04dc5da26593f0124c52d5380c94c555c14c3)
(b 122
(b 169
(k 0x45a64871514ad169d8e643c24254ab41e128aa7e75acc162eb2853b4562e869331dd352c4c143ccf84a7cc5)
(k 0x8ca65272bcab27c0fa9f3d94255a4f09083abe6a5cbe51708ac5e6693a362fc15031315087d264912ae0a818a2c147b2c483224c14f98b0d))
(b 117
(k 0x9ecac93a468f9928385467e629173584a0620d2b3161af5)
(b 107
(k 0x5bb250345c2669f33cf7050f93165e414893256e4f99f0f054e3e95ca56e81a1a296999063da7c27dd66aa564199257a0ab729659a32579aa53a4e2f01)
(k 0xeb0afa4cf5094ac0a2832acaf8696e8a82faccab4549f2be03053550313e46a0a32a626087b22e4e818b3953054e4c18696703aa0d66415615bc5d094452b33d0380c3cb9))))))
(b 109
(b 163
(k 0x15709da498a4db245b9967f9768e9ee8381e612d340480b2cbb9eabccf16e8b9961255bb25017f846bfdee5db54445ee4893e5d99eb9)
(b 107
(b 117
(k 0x834f9464494e37bd422a8953831a246f5199228c8333d3eff0ad649123794f0b)
(k 0x4ccf513e46c64ad42d3108bd65065493a5698aeb08729d5608f9a602872356e455012dd1d424f542ca3434e74f936d5))
(b 91
(b 167
(k 0x5467ae12eccb27c26659cf506eb1d6324812656eac84ea0c5b1bc792353f1933c3dea26793eb9)
(k 0xb716680b2d0b4d4833ac2bd157aa7a9a9f62a2b3524c9838eb3553509f758de6797659d2602e10a8abe0213eaf4b51d325613560e266160a2acd06eb2dcb948e32f7))
(b 83
(b 117
(k 0x115084a8c8b40d0d4b6a21470d45662f5036a2d324e956519970b05989e994199655869accad434894551621acb1ceb95a4f734d46ff)
(k 0xaf2ee928cc050b234f50ab4c5ea324af464b326602e10b77a8835860285bdc26616d30c94c9aa24acb324b32348eae5561018ea3298a6644a2ad507765abd6e225012e59eff))
(b 195
(b 67
(k 0x464fb15624f671f5865d99ef545cf74441cf3f619967085cb0c8d3ac997bc1cd308d839326a8d55b88d264d55589ebdc831fce734d3e2e59eff)
(k 0x10714446b250b39c41d7285bdc235726493639d4f4f96e67855cf47f1f4b733d32ff05cc74eb7ba2a41c7d434f7325ea13a4fd444464e8b28a9933dfec3))
(k 0x30cfb11d61932649a655bd53d055ae6922e9025b93227dd65983d6ba9ea7ccf8cbfc274996a90e4096701))))))
(b 95
(b 117
(b 171
(k 0x87c450d2a3274d51539cd333c4f622928e94964e49e2a67cec3262299a6a8a837ab4bb22e4e67c7c92841dd54d1ecaa106c949cf734d220b7a9c1d672eccb2acfa2b59f2d)
(b 167
(b 115
(k 0x20e92a1e532b4ef4351503dba5465399645c9c15ac941916154f64c882288f240cf43d916cf)
(k 0x96ccd3d55ca1264cf0b4c264a87a228585f5a4d342e7a67896cf51f4350b33e628a8a5cb44351174cf4cfa8a154107b9a9d687a2a5699eb1))
(k 0x8aa5b0b47d354450d4246799269a06a496260a169aa1a47d3d7ba4f0f3a43dd1f43542142f7524ef435276099f07)))
(b 129
(k 0x752ac833dccb28c3fd3e65ae4a12a4a70652860245531324891541bd124ca7a85285fe405517badc1ee2a7da066c93f454ff3ae02859eeb1)
(b 111
(b 173
(k 0xa89548ba1aa11e49111649a1a31aec8ba3293a1acb14e2f90e5b9423a93e569053e5394b522f7)
(k 0x19f2d464f9364525b268849b45230f0b79c9393ec8bc150940d9e7c8a1be4325c25dc15231512b7da1a4f5178283292ae10e18cb3ca12edfee9))
(b 124
k0
(b 105
(b 171
(k 0x284aa3ec1cb695ae95d49995725065a84e1839a69acb42b65a8ba6a65a9301)
(b 163
(k 0xa49a30f36497a665bc94e941c3dd42698f2749966ca1e5d89aa84cb43e033d)
(k 0x2c6730f0b742a7aff2ac384cb2ed0f2850a1d2b72ac9f3ad0f4652a0a69f26d6301080aa2ff3ad0f05180943494652b07)))
(b 110
(k 0xe11f28c962811743fe4a83a2a8d26420c7d4cd028088ad252d4d5c24cc1443dc27b9feeb)
(k 0x75a0c194ea41932ab10543d1f13e9dbfd061d48da3e9da0c912ac9f3147b2649b70ab443d5a3a98a48840a0e4a13e8375ac48d)))))))
(b 186
(b 67
(b 171
(b 117
(k 0x3dc5a63a8aa5aaca8a3dcc9a6954931698ea2a87a6a4d4e13dccfa69d2810f7a69d2ab)
(k 0xff869f54d132a58ea8cbdcd31a2535329a9d68aa3284c0420d62549325987328d1531556234912a4951c2995bb24cf05db9cf7a6870a7cf728cad33dd2b9))
(b 169
(k 0x9fa54c12ecb10ea296ff24cbb59c3c132c14cd063a9425d962eb1524a9560f6498eb59324bb52d62d5)
(b 167
(k 0x9ec654b2ac83a1e75a7a9cacce933c4e6968aab255a0e27aab41c4cd4b70a7c8cb3dd268ae42c59e55a0e262992a4ab284893dd6ed5)
(b 173
(k 0x2ec9517351284c30c39aa32a89ce2a6b1a96b315a63ae5ef31)
(k 0xeb0b1a29826193e54a230f22a465394cd4533cc313361976679274187aa274bed31424444f75c9096a9d68a8a0d353933ca098254d661e5acb14fc43e7e8ad04ab4b45a61a8acc586f5)))))
(b 112
k0
(b 81
(b 171
(b 142
(k 0x1629f2bc97a968da0eb333c4c9224aa327b9a69aa02b72022555349d925c8f68ca6aad)
(k 0xff43d2f33c1ee6a202b387956830b369956569320b73e9ecad3649161d4c2de6697a0e67926a5c5cb90569f5922cdb2578f60ad83c4572f7))
(b 167
(k 0x186b942a0f512b49f20d411f4a14046aa4a55a9687864c758680912b112a619564595e648404d2831ecb74f972c1)
(k 0x2d2b13dceb08d30d810c74a93e51d44a14b5ee87c1d0914224ceb3551549491588af3647920ea301)))
(b 162
(b 91
(k 0x9f324833ac8d414a11fe4688e2b49f3c89f50ae4d5)
(b 115
(k 0x15a4cadcc90c32e4992fa8c58e1a5bad6c1a8608eada5acc41986179ce9f)
(k 0x17307b49fe4ca16132a13249f2e4eb3110f49d0b5a6b25a65e808ff42d0113e61c3e9642d0f444ab143012bcd99ea142e72a28b6328b3b50ce72b6d2186a32ce4e2bcc91454c95ab92ce9705)))
(b 142
(k 0x156c9284af3048399e1332761ab44aa32b715e4f90a469aa678c1264952ad72ff0ea0875b93e952152f57c041569f2359221cad324b727d5e48830ed2c949ccf4bd7305)
(b 117
(k 0x534af0bcc539c891f4ab33c5b9465693e0c164942557f860c354955a0c192c115acf7a82ae7ab09428533c5093e55b05ff2b1f684a1e85856a2cc92dc9f7f9273f)
(k 0x4056e3aabcb33044fd6e5585ba54c12e5055099e14b60956b3234952b49f35506ff075598b71d55e98a0ad3)))))))
(b 81
(b 193
(b 171
(b 117
(k 0x1464294269954ab11d1a956699a47533c2bc7550992499f4268ca5c8ea539a691)
(k 0x15a7baaca33fcb743cd319683a4a7fa2a68a6a879a61a47d5350134542b30f2709227bae439d073fd42698929d47b2dcb92adc214ee727d96af))
(k 0x2924ac042e5d242bfcc31fe419a661d050709133ce15c8913dd07454a13a47d619a65584cd868541c7d7fcc434d5e6a97213580d253d4c45ba0eb95099ef9))
(b 171
(k 0x1114544bea661b4d67284b9092a8e4eaeaa288a2aff1465790e4fb2c0eeb1284832649f5b937171695754d4d62293a4a56e02f7)
(b 163
(k 0x2c41eea15b82dd931558936d5304ad34c3c94269a0258a2eaf0b77f9626495ab9)
(k 0x50827e62a4c45ef0713db4a1a163254f5194c6664f53527b1d464eb18307436a2186b14950d2552746507186a0cf62aff16e589226095603da7c938eac5aa212b7214753055f01))))
(b 117
(b 171
(k 0x15a51a147122c6b20c751ee3d8ea69972a68d2a129c869ce7b9a6911ee3e926459a6ab)
(k 0x931546d50864bd47d20e8b24d57312249120ed3a82998ab5061a779d4213675850b435ea8aa7a878ff39cf550cd33dd2742c27e0659c366285))
(b 111
(k 0x8921a8393ef7077a1ab35092a3dd3ecb33c3253e489425584fcc5ee13e8724493364d12ae0ae1)
(k 0x364ad3aca32dc659ee489d616740e1ea12ac86a46f73aacc284f75b93e6392ad5055b850a3accb3dcff4a84ae02cb16683a7a49a84f77c82b5ee73a84d313e3a956e132e0aaf))))))))⟩⟩,
⟨⟨(b 66
(b 206
(b 174
(k 0xc137cd33342928f65a568792e58862ad5be28da6f32ec1caa36098a499b23354e5a8a32ce9f92e96c6d2347b0c2bd2653a165a8f64795a5f92e2d4e523d96335534ed76cf)
(b 184
(k 0x4857679a5265b351543c859b62570b3cd866694a69b7c4860669cb44f5b2669a6828a53b4c961c4c3cea276a0690a0ae50b4c3da65a9ca6da171d4ec3963287a2696a76f9)
(b 188
(k 0x79a8cf933d395251919e3964289a961e6e5525139f8cf36c225b25abcea30f0d5479be668a1a8c9329d870b)
(b 170
(k 0x107214b5194dc20d5a49d2ce510b9a986729be78d0c2b56a67a5a66a16a5926216cd36cdf5d94f2b)
(k 0x19a5f9a32113f8c98698a7abaa9615acf2d4df858f3524d3344c34762613f66a630b19a69c4d191c6669866dc55f72b)))))
(b 216
(b 174
(k 0xe10bb669c2919be899db074b52b34c5195a62936538df2d4b1386365f8405bf29455132d4d319a6fa5a47c6d76f310b5da2a4792b9689aa3ce54b63691b0c42ce12ed265fabe2468f29d96cf)
(b 184
(k 0x20ecd43d053b4d336c899be85a06969caf3089bce1e82a16c30c35395a304c92f5ae1ab2123d76499c2699d44f5ca6697683a5af9)
(b 188
(k 0x4dce753d5f04db04f36f99aa710f244cd90865b8cf93360eafa1629ce742d2d32c9b7992115c8f4b50b61e7c23d9673a5aa19ee4da0c83a1e7cabe4da5a669fe85d2c1c70742d964990670a26cf)
(k 0x3361689c847da42799867ca1e12651a7ea4bdca594e5d99f5f3e6169d8cd29cbb304d33e6272b41c50e2a9b8e52d42ed9a6f9870b3e6565cc336965694e52abf3f324e50df7999a69cae4303))))
(b 188
k0
(b 236
(b 184
(k 0xdf1134753b9ba0a7cb14cd3949bc547527689a0610670b04b510b6faecea59e3a7cbac33656a1a3a21e268c9f21d6c12d4c530ccb72a773f1354f56a838e19d9ca0e54ed469729d8709)
(b 192
(b 174
(k 0x545d6f342cc319aa7385111626992e85996cf)
(b 178
(k 0x1bec33fc751ae4d92656a2acd0c315f4a51c4cf90c37f9466d9f267a2b3b)
(b 170
(k 0x121c2b5c5f9a65d8bb5a94eff28a67a969aa52879f28ca72eb1be4b97e2b99e498e6b994e25c9b29dcb3f)
(k 0x75c4c61c554b42cafa3a87a273f1d68091d9f9e2afac6a2a963353f2d55f8582ede6cd30e2af7))))
(b 174
(k 0xcb085b2d1e66a52539bf4308f709ae4b8cf9f9373b)
(b 178
(k 0xe34f41af199aa9e9baa6cd286df44ca7861c851db09aaaa89b1cda528d8753d779ea2a35cad314bb33e333b)
(k 0x10b4651319a6fa26619739fc845aa6e1264dcfcbba5ac60bb85b34f330cb50e33ccff5ac74dfa1c0d3b)))))
(b 184
(k 0x6b9a666cf4cb2628299a6a90b75c8437d9a4b9e265c1c2ed9a5a9be4799632dca89a76f31ae3d92e4986bcf53b4152b455315194e728bb39612c3)
(b 192
(k 0x66c2d1319a6b94a989d7213951542466a1294a427fa3a7ba2a89bcc14a7b5d87fc45213ed1d455134254619b0353b0c29626afa765a99a7299633606cf)
(k 0x12144d3f52d074a4335267d82d5e71d41e8703395534ec90896cf549a19eea7a6e1473753d490ff5da42bdaa66dcf4f79dc44176cd9aa7e9ca226f8df94847b0c619e6bb969cb09)))))))
(b 206
(b 46
(b 174
(k 0xaf2fcb30bb4991e5faac2acc54792e5a97e5696649bcc25c8f629965a9925997ec3095b0d26256cd34cbf5d96223d96cf)
(b 184
(b 108
(k 0x6fc2d8541475b24142cd85a0a728c93b6273d242699c319)
(b 97
(k 0x2eceb212dcdb1d6619b65bcac30d6e6d95e4997e6696b3d)
(k 0x579263f2fccd1eca50d725d8a5fa1c4150f6c98666b24669865f90e2b4d76497c49a164b9926597e829d43ad6a829a69da1610e64b4e271d46433506559b22d4cd35642f9)))
(b 188
(k 0x66a7af7464126b36cbcc10eb769a32a59c6489b62d59e37cd94545b5b25796b5179c3c3cda66696a6797e32dab0b)
(b 170
(k 0x4f6428aa32fb0bb4990e419934b3944b4eb8e870bae32196cf30e2b430439964197eb5336f6969260b5a89950b67842d9a9332cb50c38596a832fd772b)
(b 164
(k 0xbf0bb3aa32931ec1195f95b732ccdf44d07272dc0cf49b34c5858cd30d313ae261d72130ce7464db186668fe3db3e2b2b)
(k 0xa5c14eb0cd75c2d194544559e5b9a250926a58932d4bf2dcdf858bb2151524ceb1fcd189cad0f))))))
(b 56
(b 82
(b 184
(k 0x1434b5132d421dbe89a0a7c99a4f50f415438f0cd609766a96a8f0b533576509be6992657)
(k 0x7efb2b487324ad8cf2fcb5a19930352c34e2650885a06bb2859a2b56b2b061b66265a99a30ccd859a723))
(b 90
(k 0xbd2cc752fcbb0a74099aa58be478cd2f4855db0c11ef791a36080a9656cd23d76b7)
(b 78
(k 0x23ca5284cf2a4b311e6f99abb3248799a72ab67b8f791a0a80850af7434ac19b759a932bb39612b7)
(k 0x1e6bf29d4b19c8f2dc5294e5895a4899a5d8b521ca11bccd2ecad5f986424529b666852decd384a1d6e5b14e6296a3f992568a133d7e379666b))))
(b 90
(k 0x84b4d230c369c6ca705f6199e7098a599ae2acd130d135d94e8135414f2b4258662861add2140d76df042d872b67a1229a365381ed9e5b8ea90a3281cad4b4dd3b0eb1b16e67c2576cd)
(b 98
(b 123
(k 0x6ba58a637b052d29c1967b60c6c538be90aacb70753d87b619a25596e8a93559e12bb)
(b 109
(k 0x1fafce937cd12ec37976c30c33597637b54e3)
(k 0x95ba4529b669891619c63e942589a28135414c5f4b5b262884b0d5678861a5ca717cc52ae36e5079a1648cad86529825996e46d1342cc33a8db3ccab6a8c5304bb34d0b4b4b72ce12df)))
(b 78
(k 0x3155ef330ccf29cb3122bb3347b8455eecd2965665a762570b4b46f99abb3961259adcd5)
(b 70
(k 0xc35a956970d262a9c2acd2b319d4b33c659625098667966bf)
(k 0x8d99cbf2acb329c316365fa7633a5c6f2dc0ae81a5ca7256919b68d9ca33a1d8a66869c24af36ccd29d6e0e58da125da5cab33433d6a5599a872dd7e5b)))))))
(b 216
(b 56
(b 174
(k 0x6797681cd4478bbcb4b723ccf5daa670ca5270bf678de9696f233945696e53865a06afbcc9319aafadd772b20e6f83db2cc52fde6729c21ec8f24d8625ac1b1f354fd2b2d4e548d6f1b)
(b 184
(b 75
(k 0x1968f24c65afc4a4f65a91e96a26bb29c859b64999a69a46b7)
(k 0x2443f2fcc329434e068996f2b0cd909aa5aa0ef9264878c320c932de5681a0a83869b0c8d2fc739a6cd9e87b24c6720c85add32a10d63d92672936b3))
(b 188
(k 0x9b2cce729c1e6a530d8a5997f9f093629674b19a4d85ab9d0b40d7e49a9647a0c39c7f5f8e63db3c96a167b9a687936af9c2b7)
(b 170
(k 0x37e174352d0f3cc0eacd3cca59f9ca5a87e649ab2116a37c5696a61b355f396169494e192b537cd329e432b)
(k 0x4b44994e479926ac847982dd7656942cd29e16908bb2dcad39ca7899ca26d4b24d1530ca77dcac44d7f27)))))
(b 174
(k 0xb34acbf4fd2730d930f395996709871b06711d922b9863795649a3c0df034d8839c367499866581f8ae61854f64789b09aabde67b30cb323ccebb0bb3d866aecc31bce14995acf)
(b 192
(b 184
(k 0x32cb73ed1563cf94b4859a66c9f31319250a6a699f303)
(k 0x39cff43d211fcbb40426daa6d926619be5d8bb2dc9b2b59b0b19e568e64d9965b9926b8fe5dc4c1929b314bf238334f69ba58a4a0c9b24c7b37d294d53943d7703))
(b 184
(k 0x81b64d3334b51267c8f65f98630ced1ed42186ed49cbd34c7b5981a566cb2dc7324c9b2fceb3d0df5d996d516741a065f95a4d96e70966c9)
(k 0x39e7a64c852d2cd5f1aa879ca649078a83557647cfcbf294b5324e590c0cf70a15dc9d3b1365b97e59890b7cb541cbf3345797e66c0ccf44e7a19e6f23dab23)))))
(b 184
(k 0xbf06690d264d8f6bb16a61a86479be5b394d71354b5266f9ae5a9cb031424394e16c7b47a0acb0cd9f83d926bb32e868996672a0a14a75a1c7b24e56b7)
(b 192
(k 0xdb6293691334cb29c9319a7ba2a37e125a9ca8ea26f320653996c30876f94a649d62b9863d856aec9b29d9a5a9cab7)
(k 0x65aef2103ac85315ce960c347c7507a1ac70354c2ecf333e6a2de3a0cd5baeccf948669bebb34cd7969cb090936698a599927389b19a8494249a2ab735d03a1c4513)))))),
(b 115
(b 153
(b 211
(b 137
(k 0x9ec550313d5fa570b3552125e81a7a89c65072564f4c3899aaff)
(b 179
(k 0x2c70f07522506579024c96246bfd154bc97bc4c9ac63991a5794e4c90247bdc1655e38d124c91ecb266e102f71a92999fe7991a4794ec3)
(b 109
(k 0x31dee8325cbd06f6dac4c338507032d94a77b9c2e317d4198ea48ea469aa709021bd622635941d23485194f490a0e9e8c4daff)
(k 0x8394cff20cb106f7f9c638d96429ee4197a8f3a42c6ff4191e4f5ee738a770c7c30dfe9098e7897ae5))))
(b 181
(k 0x90b6cf34ed190e171a6ca70f789a3279949113a4a327d4f46712b6da333b328df4dd8c979e70b27a79a76a0a426da26f1)
(b 201
(k 0xac9d2ff41c67365191fe42a2e8c9e6891be8b9e6e718e8c9be6d893d650348d177fa42f11ca709be649e689c2c38d4218eb544ce57f885c0c81bfdbe9b)
(b 81
(k 0x56507013cd1941c31e327fd14909e67f9b66fa322bae358e265ea24215fe7198e79a6c28b196fa068092e7985ab6d2744dfee71e64ed494adfe6d9be83a1e2aeff37d075254744e32f1)
(b 71
(k 0x40521464ff1337f9b22b31941d1f49531a29134c52b80d8c589be81959485fe61a0ee714b7f92b8998d515338cbc4a2aca78a0274aaaaca422932b4c5fe8392f52cc926e4b0b)
(k 0x4ed6287a32f3504739e2ff4953138c8ca62bea56262e97fa4b0b2128c9b2464ffa291390a4e37d13788f33fd138591944c58ccaff11363bc525149959928cc2eca59))))))
(b 167
(b 137
(k 0x10b2139c465974b4ac55a7a428b330cab4cd091d4a5a09458cc4d070535b8b615e6152d963d8d6419252dd3723)
(b 129
(b 157
(k 0xa311995a0ea0830a04db9e88192ad4495c24d91e232b75888f51ceca7a468ca66e50492af232cea3214de618a34ba0626b1970a9609730ad49aa4693a528f4acb749)
(k 0x125204e51a4c30de80a164ba66a8a2f7f3848fa929296291a6b2712e61aa24d9ca40cf45d51216a5330c97a8836ad616db))
(b 149
(k 0xdb0a8b0e56a58ea64a9284c05250c3899924d96a2266723db6a105345936af0a5996c61334ba8a0e8ac3c15144b6d324d9921575161830cb75126d5f3d)
(b 157
(k 0x40c95192bc2667a57a568c9014f5192bd6adb44cc7)
(k 0x49ddab50a12bd6a0a69eabc69284a52660289a1e4f51543d1361b8c9ea16959510b134ec68a858d941f9853531ea2b5878c3284e70a71c6561033d71ad44553d5aa6602db)))))
(b 181
(b 157
(k 0x2052942d253944be32df284e944d331417ba5274b6cc3)
(k 0x61c44df95a629ea1e8ba6adb0a8c4deee926d1913d6c85467adf1a4e9465ee50a12ed41d0b12580a0e879d2e30f721465af5172749b6ca6a87922588b16a82ad96d92d5c6f3))
(b 174
(k 0xb14851f49d5976a6294a0e2932543d1f4ad5171c042d61e5ea0e3b444d02c315147a76cb6cbcce1)
(b 97
(k 0x10f3b4e341c814f52542cdb37cd540c9ea56949a6749be21ee936cd50836d94f2b0676dcf6b6102db34d3d98c0444cda85a7a63a52257015353d48db6f1)
(k 0x256d96d9aa639330138c30e02e927a6fa1e1bf511a50f74a0e8ca0630c43e8a42986d92d53541cd579a16464f343d254ac76cf4a599695ca50b113a2a96818e544de685a15e323))))))
(b 127
(b 167
(b 117
(k 0x1ae5a47ba4af0775a9423591e96c3c7695678a5a89c048790a78a6215151c3cf176a042a9c6788a376880aac8f429433d)
(k 0x12d76add4b49ce14f424acb3ba5a4793636cf326d2d4f50b2ace35ac0452e32809e6266ed2c4b331d5ef114a05b52a056e55d0f2952b20ced1b56a4cba444cee59a961f4a12945094b132756edf))
(b 157
(k 0x44e56c31d4b331cb11861874753cdb4a5194442ddbe96d2dee2c4df544bd0c3a2c4d2b4f5e723)
(b 169
(b 174
(k 0x61a8ccb14c3b58665a3c5566693a569b27a5b95e719626f96a770af90a7a61a532d)
(k 0x899dd872b18cb331c752c425b0f76a52899be0ef4d1d56121c996d9c61da89b6e7aa107493a50cacdf2c4911b53d5b9320ee95a056a2d4510ee9918cc90b53ba5a55cf58731))
(b 159
(k 0x212ab39cbd42c44e1210989ccd7a2126b4856b0f4c45798e8790a4257ad907565a623490a5aa12589265995608999a4d0b4257adf)
(b 174
k0
(b 170
k0
(b 162
(k 0x30c3ba465aa3e44d1d12d50c9455a5aa8cc5b24f531495be17a5ad14a14861eed1da90a26498968eec391a320814acdf3b942b731cb31ad2998ba50b)
(k 0x9298687a84e3096c3d423b9b68cba5132f4df))))))))
(b 133
(b 159
(b 181
(k 0x2fc0ee9d44cbd29d5647b2d0f13b5588a3290a9897a29aab3ae26c3)
(b 153
(k 0x136df30cb32d40ea42d451341936c7)
(k 0xc337c3b5866f98e811bf3d44d2913d5598e8510a5e9067898e106852432b6181cb6357d7e7731cbd7b842d252144ca565c8c1dd564052144c3bd44ab61895a7aab485135159709)))
(b 155
(b 162
(k 0x36d4956d134b4032ab5091e5384b626814f4b70859e902c32c4ef3114589aa28ea0e90a3296861df4c79ec8c1b7554f52f8993a9891ab2a32132ab2be5b15)
(k 0x37e97254b4e147d6912b6f9968c9b670c5455962186db44ca531d3d3b82ad8697cad3d8a8a8a42c30ab61b7ca4b2ce34f45596271b861301142f1))
(b 143
(k 0x1135fa842fe1e83aa214b0743cc3544ab98bdcb142414acb55a2a5897e5a98f01)
(k 0x89bc50114a1ee83284cb2c4f189a524dbad09089d5d96748286263bafc31d6a6595e5bbadee32de26181965687a42c33ac2ae627594acb45c9594e5590a47890ad48f43e2ab13c602db))))
(b 109
(b 143
(b 167
(k 0x52a0c9d23c771ac9b53c5594a106a5969ce85b0cb107975885baca13541dd4a6dcb4da2673148501408652c62a2ac16ea26526d0b39c772867abf)
(b 117
(k 0x20e79c746942c40a7aa12d30922685a7aa2a0e79a4212d89a7af7a8bac29ef389a7a0fb1d3b4fb42d315453d95a2f15)
(k 0x2426a84ae2a84afca326e02b14f420c9175b8411d284ef313a57e42ca52c5130658c9932129dd6f7)))
(b 135
(b 167
(b 114
(k 0xd62f4051120c8bd2ca14b444a2e408763781f8f3514b507330fa88846caca11d4a640c5b41b9c589424b90677)
(k 0x1130b1809d696a2687a0ced1211aa6226aa228c99768808e283204993548f1ad62c3))
(b 153
(k 0x405171195fa56b127a798b25ea2e399165bb7c5898ef1226a2a163e9e28aa42f7)
(b 181
(k 0x1eee944cf32f5410a73c5865ba1e8597a4ede6b121e11380b0cfb959422232b4b52f53dee8c9e2ed)
(k 0x485e6242e93ccdf4b50b0dfb390663c0662789dc1b5e2a29f687a7a81a1643c73acb2b49436cc489cf602a1))))
(b 119
(k 0x50c04ff3dd191e237a2e1bd367f96206d789d47f902228da3acc4859feb10abc2cd6939423c6664c47580c4d06eb)
(b 137
(k 0x1eeeb12336a1255aa21eec38abb430d167686d48d4a4ebfc2968a90a16809e28497a9e8d2216bf51521165d6f3)
(k 0xb241a1655a949d20e4e95684bb40f136a428a936ff5883fd3a650ff5f97ab17994a1630143d21544690b17fbc4bd769c2d5)))))
(b 103
(b 137
(b 117
(k 0x95c553142c84a624cbb4f74f4e948d070cb3b901144d54991641bcc10a5391ecb1ac839189ed452d45626ff)
(b 114
(k 0x58cae0274a2691b6c486628a850d2d157b86dcae0284bb50709b50a06909e2808d60eecb89bfc10b3d448594064a859324acff29690a672378a0ef3)
(k 0xf33fca10ff3984b1ccee458b683abc8a9423cd133b5692947549a12bd)))
(b 129
(b 167
(k 0x92b84bf09ecb52164aa28a9e6cb49c9094a4293ac331cb10af6583cd3a2ac858663823d9663ced62f1)
(k 0x30c1498ab2e0261b8cbd31d0708f2c69295a4213b154ed1f41d86f33a42153a8aa3283942f1))
(b 135
(k 0x4ac126f732d0145e2abd484454a15fa2ee9264476268581117bbb6272b8aa5a1627695560ca1214652652d899d32b80b0c1da73619665fa8228562f1)
(k 0x12303fde3599093d485da859322227fa023f324a142626c3196242f341d51494ff42c295fe89cb415d8ebccff898d296c54485fe85a0e76cf586e3))))
(k 0xe3080b7ce15e98e78885a2a7d3b48107f924b16d98e70c04f161a9c11eff37d6274896c4ce7355c63fd8e5e82270f45e02bd2bcc72c440895c84f16f9fe41afdb6a1))))))⟩,
⟨(b 153
(b 167
(b 117
(k 0x1015d91296a171f48c29cd30d0adb4c5c45d2353d0693a12bf084aa52a2d8e650a4c8b8a644a468698218327435012257613a59952952d4a52865a29cad294b52a6168b)
(b 124
(k 0x2a4c108b509eebf091b8516b52b422506b1)
(b 159
(k 0x8909599562163298492a7b84d57654a263f012e52313580a4a90a2684a4654b0490a7a99a128f9c296a4683a26b5)
(b 173
(k 0x2468947c47e429ca7e9dbdc91a430d06aa8c9d2a58228a6d28c9b5a81ec92592249b50c9c47d06939ee84a2e1130947d17354b52057701)
(k 0x4d58299a570148c274a980a170d39c272952c4c1688c126d5250826e1ae128cf747d6a0a980ac4c10a7c35175fa5660966a1254ce1a2c12c43c9ce7ea849511f80a2e52a9e91a566aaa50721)))))
(b 162
(b 176
(b 187
(k 0x8b28caf23cb54b48324cb1095546e696a9e5caccbf284584c659942126459f65644d726a85ca8c8b53c8335522bb)
(k 0x25e4d457d772b4bde698a0f154b54b049d0e3e92a52162539d4b997844d86a720cb112f89a8e570b))
(b 173
(k 0x11f4bd172e53924eba96a50ac644a7e255132e4f34e5295dcec2ed46949292e4a31aa3e8a35ca52bb909129c849d7660a8ca720c8b2fcb33d61743)
(b 179
(b 192
(k 0x59908d28b2c4b5294a10b54592a3b8d63d942ad33d2f1cc18e5e3d942b7a5a42b1e8b818361dbc7f734595ea70915d9421ea8a9f4af224a161a4c8a9a25c9125a96257942a3)
(k 0x12f097dccb530cea799fb3b33d4f))
(k 0x95cbd627ead6a9a4e9da9667c0420cbb90a5e5f987173d45355295a42162834bcb9948d51465d94e4990667cad2d4a5eb0b))))
(b 142
(b 169
(k 0x5dbcd071e69aa531f4bc89a7294a164ad2152d761439ea452f4a52b4da0f170d190861c853d4c5054ea0e0eab12be524bd212a4a341e170d)
(k 0x58a1689304b50918da470703ea17134a5395ea869aa42fd49d0d1828994a949a2588bb244af2c4c386973051595e891d0c488892bcbb79cd4cf2f61282842523352f62ef9))
(b 117
(b 175
(k 0x7ea0f174acb15955927a799fa5ec4d0524686a5693a7e49a12f5)
(b 159
(k 0x41c17713a7a8629d13959670d47d051134fe2a44e4280a5a918f544e5709)
(k 0x49d3d3f50705dcd5074e963010a4c35ea9c9124ea0e0a78acacfd4f53980c4c04ea2d773584a3e8d9067eaa6106a12fc953062f05)))
(b 112
(b 187
(k 0x89a0e7acd47e9ea82a9451df28fa168ba0a7ab9c2462684a6a13b29689625a84eb449144cb18bc042d5623c946839064e84aa527a9e67d354b92d5a2415070fa3abd49ea9a68a829aa8af32e5230d)
(b 173
(k 0x113094349507b45946c12128fa2693c0460c5d0b)
(k 0x4ea6e2e86c04f51054053544e2e8fa1a7aa4458a26859ea27ad12d51544cc142e1a46c225623c8f64592260c240c184a462a09384ddd2b22e026a8f24ac366af3)))
(b 107
(k 0x22a8389cad4b41426e1a48814f2936d0b41cbe2f01424f510d42d4e8987d42c85c053656bcccf045d37097ca4e859ea5a8454fa9b28c832861a14f132a53522b1707168ca60321)
(k 0x89afc751054f57a549fa3fa0c1054d9f29d3f66a4f4fd899729104daf60b07)))))))
(b 161
(b 127
(b 98
(k 0x48c3a9532948118cb31ee9ea4a757f90eb524caf24448e3648956a1)
(b 94
(k 0x91942b1424912ecfd21241af4284de49a125eaa4378559bc751adfe3b90a80922226f384942b5)
(k 0x1e655c24a503aad5fe548859869f97a559a43988291a7e55a84a541a12b333c1de4657821d52833dc7359922119425e6af445212cc752acfd5da4c8f)))
(b 162
(b 192
(k 0xa128e5f9421423f56976831ed4b4843cd764a90b558c350842ceac367a429357c55829e228597edb6195e5aa42216c14350144513485768b0838aa22a592289a42a3)
(k 0xad264a308b83b54a153d192cc285669da427fa9ea99ce96a2a4b5153442ae4296bfe87111358aa628588caaca1968bb356430d))
(b 117
(k 0x2b4152ff86aa282a3688a26ae83ecd4a18a97a559234ad272f6162cf2d52d0b54c217115688b53a965fcae02db)
(b 112
(b 187
(k 0xfb0d09b58916469564a94e48842a8cf62154a09173a97034450d49b54a1)
(k 0x9124daa50c1d3d424db2168696a8098281bcc869aa81a225296a50a4eff10b489b63b48b1bc8322293345565151542cc10d186c05e72b))
(k 0x406168abcc85aacf92845fb3c4da2a8694a8096a404ab6895a5994321047c84f92ad0b39ca5264a7588404a368bcd6a4a95a599826d99e50886bccc12ac992025f982d528506ff)))))
(b 155
(b 173
(b 162
(k 0x18253ae49d2f4ad224ab26460a2aaf0ff455160bb5c9ff2d354af45546b5127b2a62978a38fa268691147d275ca2aa1)
(k 0x50d1f46c8b4f52f49c102b58fa22919064351f1fcb94553d48d42ff2f4494817fa3211591bcd0552477579fa5e91b5e5652053d4351548d42e1))
(b 165
(k 0x22711559a69aaed2333c83049c7cab57a2222a91445425e99ee107f88a465a93279a7a6abfc14b82a851555888a9d2d4dd4b2b59ef7)
(k 0x4ad4ef726ca12ed3d10b4b50d7ba6a42d257fb54af4144c4a16988ac7d31709aa23e5abcdfe22abb34ccf2b4833fc7997e4193649ac488a7a67a865701)))
(b 159
(b 125
(b 112
(b 169
(k 0x1169dca52110945525a184f4eb4b90c355340d2f0c6498ee41a2a51cacf70a5ac52f499321947b41c911f4b351ad31f)
(k 0x4d9656b452acf91077c83dd099ac4ca7a56aec362a7ea067d11286966568f61230751b047ba527f8afa4b4d3553d86a0721))
(k 0x11f80accab2b4136e78a96a25659a244264292a2a97a6e0255ac460a02c30892ad4649966f7))
(b 129
(k 0x1270121a126b122ca331e6abb1e46f2e52313584a028a85d9ed0183962e105cc7d154d60e58bdc2d632909827ba1a246e13dd0d8a962176b5302b15b49d30602ff)
(k 0x48c38bfc16703549726195e89bf49105dc0e9a21a84a4cad4566a709ee12b86a2a8fb6c28e1a84a3eb5119a2aa5fe94c0507)))
(b 135
(b 169
(b 117
(b 167
(k 0xbb4edec7b1cc6d2643b982ad2d4b127a36a5a4e962a7)
(k 0xad09eb1e0658a128fa168aa0a116d1264a7244b18bd3415aa14546d3bcd12c4992cd06256c7455092b51613abb29cb32b4b149cd43a844a853145656778b5aed7542d518889acad054f65b13))
(k 0x14289a9a86a9681a0d210878a8ea9095eb134c0a141c5d7a69a1290a44cf3fc166a18b9ee5a895a6ca35892b0ad9e8c6589de28932831ec2c8de499663d9465894b5096a57c8576d1))
(k 0x2ec25b212ad76d131c912a4d3028576c7494a52c64224c53982226a6a75431525525619a6ff42cb5))
(b 167
(k 0x3042c62a54a5a2c97260c8496b3c928da455ee5894aab0a78ba0307)
(b 173
(k 0x22ebd494934fc56e428a851aed152bca797a7ef7)
(k 0x67af4a69a214953af50170c0cf704dc84ab29d8e5e83aaec832848f6899f1707ec84795d972369525e99e4691733d2f7b893484cf2ad451ee55a4267c556329)))))))),
(b 137
(b 167
(b 183
(b 103
(k 0x2e5e27aa2a7d0f132d03014f41b55e469af252caa5)
(b 96
(k 0x1454550704b94c835ad444123c0da8bac9073f14b29a2614d13a894a9091e89081a4a663491a52a962972745d03236c69b08b418b658e2eb5946868bdd24b323d3352e46f1)
(k 0x69494db2d44092e5aacc3a99a2cd5e5f89d2a4ad4089fc9545529732108b578bf22eb5a6cda5c9e220c9b91852c7d0951c1c4e9465497645d3628a9b404895454ab7)))
(b 173
(k 0xa31a29192a7da3ea54f4890c348e9257ada9e90230d2e928f62a31747d250954d96e51aa32352d0c5ae5214aa3204ad494b725c9f30c958fc042fd16919965b9370d)
(b 103
(k 0x8322ca30c3a1a6e974c56d4949e92e8aa4a369361871349546a5c9c555aa61a928a845afc9b3a67a9898348440d2e4b0d1254f9022a46d6696608b55524cb20587011a2748a59b48144d2992972a5)
(b 117
(k 0xa325ca7510598c67f01434a511f295274192e23e9752d2745a6e47d3749d4b51aec5696e459461b7155051343ce222c3693e3a8879b5466dd450a274a528d9a89)
(b 110
(k 0x33413681a099a3689b919770d11faaa830126686a2e89a46a5)
(b 96
(k 0x2632743d154055549421b5548db69b94a4dc8448e1a3d92f3d11f8084da0e1b4b)
(k 0x8ac9c9744d0304dacd9a6dc341d55e5f96640881a0ca36da824349b28c15303aac0537668a0d14e9283255297321)))))))
(b 169
(b 183
(k 0x9b22c7521447cfb56a046d2a4cd295070fb524bd40834a7d2f214b76dc542960e5993e819ea6da4309044bec6d22db666952252692450344cf55454ad7)
(b 135
(k 0x47d0d04dc0d426bc8447e2a95a631325255a5e48a72619af112222630d4fd2b49511509af4b)
(k 0x1391b4852754121a83a07490ab84a9668a2a8fa4212aa10a3369a481a060f2920e0db3941d2915a8a96e4a9a297d259a8791f11faaa2248903495850f61c4d25)))
(b 161
(b 183
(k 0x84aa49b2ac59545254e521594426ce90a9a8914a90aa2b527e91a1307137908a66d96e83c545ca2a8395a939aef1)
(k 0x2430749d154349192e2ceacd55254850f93855b0d25484cd29478ae61b1312984a0649e2a146c35462616e45cae1adb))
(k 0x10d485132e5313a4bd335094645297a90866af4a5486268682e4af2344cd7436329cc1d0f))))
(b 157
(b 179
(k 0x43d05262992f42ae0aaf48c28e4e62a0288a46c315648861c9dea5ba5e57a1e83ae41e6832fd0293851c35275ca023d451a5e91c35071470161b4519)
(b 109
(b 135
(k 0x9ec34f33e5032c428d124ba0624699869218084f53e809b4b12be32ff)
(k 0x4c4bd3e4b1484f52dcf31468ba0680925869214f50d91a0e27b553e4b72470736bfc8798690a7aa481d4c33d2bcb94c5fee917245d0d48d0f2f5e680b4519))
(b 95
(k 0x246ff234b920e48c1499094c35e680893c35012fe0ad12f4435077985254307859025c891afc5b94691cecb911581855c2e465ca0f497fb5519)
(b 88
(b 207
(k 0x10134b0c8697a94893a8c851e52941dfed5061bfe1a8297297828e4eff91ba45c8b95195a919e6d1)
(k 0xc351a0a8c9439199268864a86d58bbfc6ac1cbd40414b92b55fe5c9e694a3216d1920d292e4976d9a30d))
(k 0x20e7fa6cb125c48d197fa0218ab13d49186b6c56b44c9)))))
(b 149
(b 167
(b 123
(k 0x64c5d074ad1347d2345420b3d419766195f2708b55a9a455217a9aa57c344fc6d41a0e4a893aed865499701)
(b 109
(k 0x25d3eb32e4a52bd212dc25e7a5ba02db025caf3694d07534f5a8a0206d51c05233d616c3)
(b 95
(k 0x264712842c942918a2a6b0cb929461a46a5aa283c3c48d065096e52972d518701)
(b 88
(k 0x82a5c83355490975c92c559924f9065b9bc28d065bb6c42d064b88b28d565da9412f1f859465d94a1ea8344c52a2d3d5592747e02c3)
(k 0x27b3710fa5a0ea8a0290a944f96edb10161aa2448235eac32e4a54055624f4128d375d93d264ab2bccb13)))))
(b 117
(b 175
(k 0x4dd2b7da2e91d2449df67aa2e91ad422e7e4b972a0a2e86a1291c7c93a0313)
(k 0x22efb54511435093d4db3344799a426024e9b687c842757655a029d880ab51766c144ba1a55992838a4c256948cd12e6a256e0313))
(b 122
(k 0x6497b1748d011725299280ad445df6147072dcab19c8784972cd)
(k 0xa4b8d13494db09b4793abaa4285c1452d6a97a528391e8f9c641e26227074150b4bc3ccd20a5297284a02ab880cf52f4848bc1cb78988b434fb4fd4941d091168495a5295f212e59abb))))
(b 143
(b 161
(b 109
(k 0x974ad211325f9925c95e6694a5bbfcb112b85a2a1165ca5c9f285159094ac3)
(k 0x1254244961a93a32435274648340bfd074ac27e812961e2bc99295257f8a52e57632423d5a51c9c90c34a561c7ccb052a6656454a9295fe83890c3586cd))
(b 177
(k 0x4bc7d1349ca912252a1a939022253f49e3e173453252789a16c3)
(b 173
(b 117
(k 0x2453d2bca332d171398ba4a85a430d13d4788951a2e6597e5d96e1968947cbb25d174313e4b916a49725694b51)
(k 0xff08b20c8926d0213f40a5d96b52a4a510d66972a119619acb4664292a7a23ebb204b532dfeaf))
(k 0xbb10d7994d4ac89a1af3051c9ca1a6a1a6485aa5c5f2647923c69324819ebfd87153e4af))))
(b 135
(b 161
(b 167
(k 0x127424c34648310d41a328a986cd10b86a827ca6e80a331314b93a1a8c94a594c3466031f)
(k 0x2031f0c3454a12c63e2b4a16698a4d996176a1454b108ac455a8692ec326e272b13679a766189930e2620c9f3163ed7))
(b 169
(b 167
(k 0x57a048928499194cd44c44e06a5b0d1909b36a3245a26186c527c8b2796e40cb114326d065196e6db284d9b4a325d5f22ccab5)
(k 0x9f8198e48b5c102b5a6a529dac4cb30c5a92f4852b2ecbd32eaa0ad61cad532452f889f313))
(k 0x13d484f9055aeccb10989a4686bcd7a6184bc9cb50b53895e40a8266a245b9465d9064d88328d2ed5465ff15)))
(b 129
(b 161
(k 0x26d3d479129faa632906ff4acd741c146c3859025b855a2c9f0a55dadc52e4ea37fc7c48586859f24d820d3e6d264c91929b11697295feb508acad37295760dea32ac99295fecd)
(b 163
(k 0x4593eff25c8ba469b1257fa0e3fe2e0bd58c550143cd1034d662a449a2ff17a519a291c1e928f093c55fe48a4250a2e3c97acd0da28c9729493a2a83a4a49d239e9b5fe5e9a2b5)
(k 0x102bd08191bfc12a8fa4c3d1f40c47c817fa5268c05370a3435fe8797a6b9928088bc34c94058707)))
(k 0x10692a9420effa8a5c91a7a959868bc3447cc3839524b962959af012f42c6b386a7e20ea52268fa5cbda8a030f08fa5e0e8aa1e3d90743e1a27b1f2a6028997abb)))))))⟩⟩⟩,
⟨⟨⟨(b 124
(b 178
(k 0x1192ed230f1a7ade525215bd76618ae4656f70ced6349d6b12d7ea12c5abe93d4c9085abfd49464f142d2e11e4b24d53335764752d3f51970d0c39a26668932b8ff2265ab4cdb39ccd3b6df2b)
(b 174
(b 204
(k 0x42d154ec810d37fa8a8abf5274fc709767fa1642d862329769ad45a9fe759425d9a2505a66ccb4cd)
(k 0x12d32cd35ed5327e939c2afa333b3b497394859da9f84b6779165e4e1735a8ae9dd74cd4a432bf5a72b))
(k 0x570ae9699a7e92734e272b1e295a7e90a1e286a7618a1a4eff44dc206347d0ce311ee944d9644d0f3f48f69c8c97)))
(b 110
(b 162
(b 178
(k 0x969cc43d2d6b5bc1a6b7bf4df1ccbf430772b050b46a19a6270ca872f929364ee56a3223a573b29c8f)
(k 0x69cf4c14647d3c4a1474d94845bcee2394e4fca76ca4250c4c25ad93360e879a64b48536c5995e50b4c8f3362723))
(b 142
(k 0x899f27da16d350c8c8ed7ea9e093a3a9ed389a5b1b57cff4ec0af2f8ae59cf5a69594a76a3311)
(k 0x69c650f4254337c83a2623a1e789869dc6c23d8250a5a4647e99a89b4ca5254c1918adc847d394c123e36cb3ec1425332cae284ee1185e6c91b53a122fad3254c11ccff3953b334a723cad11)))
(b 208
(b 178
(k 0x475ec43855c64d3244a52bb8415749bfb16a1b2ef74ac10f1970a56156877bab469827b8f559acc35bdee15690a52df524fd70acc24632a1a565991ebb)
(b 184
(k 0x69942cd30c93a6eb79cea19a661b7ce50bb465be166df2eda673a4f0f0c165a426b9426caa624f975d9cf07)
(b 188
(k 0xd365d5687bfcfd0ab65aa69f99a79a566b9830b0cd65a1e789ae19b21514f1284c1365ef07)
(k 0x46451e172154d1d1fa2de5dbdcd34fd4357e168ea332b1667f8c369d970c159b4eab85a428e86fdad5363ce54b60eadc9d3b))))
(b 54
(b 206
(b 187
(k 0xbb49cf70fd29dbe7bcac44db255a86578a342da696c8d3b15b4dd196f98637cfd879372b73d334d95e4eb43d6153e271b)
(b 159
(k 0xc3899a64ae169cc8c4ae1696c242d6166c98287912097708fab350d2b699ce5391f1b)
(k 0x2ec89a16c139cf11dc891be7b895c251360a5a4790b709a6789b242cd93dc85b867aab0c16d9b2969a612d5397660a2af7146d389846d768f1f616c3)))
(b 216
(b 190
(k 0x14ec334cab4ac3360e89aa660b36b5a7685bdc6196690b8444dee41e7670abea9a42bb)
(b 184
(k 0x65aacf130d4335ce12eca0a5a9ba26489865591e90a9ed3)
(k 0x1dca723c29ebe226a74854f7b9a65dcad434ec0b587d14d979a7296a1644cab29d2d39cff3c50b9082ad9a6c98247bde0f230d342e461de569d8e196a2b09)))
(b 190
(k 0x7fcc43fd1e216df608b3709b33d43d532624550b609a66ca5a878f789b0c42dbe37d2e479115d898d4d3d4ed4f365ef07070d3e467d943a992eafa7721)
(b 178
(k 0x27b6309759a72969ef532ec4f4e72928cc84a541f16438486938b21dee618af3b0c13367a6fa928aa5a83870accbb23e4343)
(k 0xbb25a8aa5283d0d531a62daa66589cb64c17b879a9dc229d5f4645b50cd754cd332ce790c8c54ce1a1921464cd3869e73ad69dc6cfb)))))
(b 250
(b 103
(b 192
(k 0xe11ac2f066d6d5351c6677444bb1fc5f90e3b1130c6e60eebf2ec761ee77728e63f0d346cd673873d6cd33b92e57)
(b 184
(k 0x27b0b44c889a679d4c2ce7aa3a86adb84bb137ada9e2a71141ccda1a3321)
(b 188
(k 0x2bb0cd31dc8f28434d1e7497e1f8ee72966cb2329692789a16e127aa4a9ead889cb5213fcfd4e6e60bf07728e117c771d91ef7)
(k 0x7ec852d41d1925a94c251507b97c57384a71cc8f25cbba1c447baa6ad8ff63cf73ed4754e8727))))
(b 117
(b 184
(k 0x1435da5e16df455391e72d257133f459a5a2ee2695b4ce5)
(k 0x25a14ed3cb4bb889e27da6f430a0ad5215268696a2672ab72704756ac63b8d93ed0948511539a61ef133f4b5445772b1215aa269ca161dc8f2cda67285abdd43484d342e5b23))
(b 159
(k 0x96d0d5b3dd0b53d394855351d370f734d13a29ae7090f44e429c8e134e5a85c8c6fa1e9097648686738a32cd3724da71b)
(b 89
(k 0x1cea12d4af3a4f12245aa26c111146d4649b4c305be19ac14b5ee6b8a1c9d1b5dc1c44ccd60a5a709115a89bbed1b5d85aa8da721)
(k 0x1e31b2bd394dc84a3691a226cd0c669b32d0dfada4e18fa0aa74388a9e44cf7444f1958d956cb53c5474b51342e4629f1954d375bd7739c69d6c5aa227ed0e3721)))))
(b 40
(b 159
(k 0x4b5fe95aa7434ecf7485371137ba2a559969c8a2acda6738a9b0cd396c8c59a5673a86256a3698b354dc31b)
(b 117
(k 0x1c32d41d0f1f69da47151c71b1fe7e9660f7a0dbe5b1112346d114ada65d53725b2b257117b895bec0faf7acd4d234ed374464f1314f51e46a99f653e3644d5f9587ea76a9c450746e8721)
(b 103
(k 0xf74552b0816f9c3093c4ff0e12b9ee59c44465be4c53750def070b384a262b9f69d9b69ba5672895a04e18d96f36cf72ce233d2329ba5698a7a57d4f5bd373ed66a39ca57d6f4ad3b51def21)
(k 0x89b04b5102d3224f12268da22236a52d54359859c8d434adee7288db04e134cb52cd232106ca5e36889435da4665a6e25b234dd3b50def07))))
(b 103
(b 178
(k 0x17ca7438eef72cce12ec518ee16af720576598e6538fc54d4a1d8d6738be57)
(b 184
(k 0x30c4b5da56632a19e6df226f134c51e2721166e1)
(k 0x25af704c515aca7b6f475217ba332b50c25b074f5ee7f9c28c9a629d4753c5f57e43232ea2327da635989889a32a1bde0e9ec9c54cbe959c25997709)))
(b 117
(k 0xb37b8ca449a64702bbc5464497c0fb2d91a5632a22a724e699b29ba7684a22770975a94e608444aea325da71b2568d942608fa88850c7f114247b46e76bb)
(b 159
(k 0x89a9c3855e69a5b232ec4acee5da870912a5397660a1e73a421faa525d134dda71b)
(k 0x236df3e5434e52d12789a32d915a1d9c24b88dad4d9224d3238a9ad4ee37d1b4454e28ef756d7721121709ce2f91205f78abd1b6088115d21698473ac5f204b31437ba568d8fd7691)))))))))),
(b 135
(b 169
(b 89
(k 0xa1484ad4fcb126c832228c9f28995ad70d762a24df0a34a9624dabe89a327ca5c5550b46513749f2639a26f9b4bd)
(b 67
(b 110
(k 0x1090ee4093a36aec79222b1089cb5768aa32df3c406d8cc7d095dbfcbd)
(b 82
(k 0x1355d9dcdf17661ab4f1040c75463fa065e9f225ebd4b626d703ba8e7a8188abe54b40cf3435764fbfc52966d1)
(k 0x9d2b4a144cb33449727c11f7faede69793e3a52d4251561a8c31cea8e9fe899e69b)))
(b 221
(b 187
(k 0x2947514252936b125cdf1e49d22cc715a5898a5b8a52049b2bd767892e6f942639b49f)
(k 0x9aa9495c4d193e425ebd419e67c9a2d714a79b7c1e6bb36a261e6bb528b7544a544cea7c93eff3c421ac520d15799361dc871bc815b93eb1))
(b 56
(k 0x16261a3c61a2d2f2849f06d529fe589426889fbed1f54d034bd5aa1a0c26a6d8fa22958bb89a5eb71065d96e979be9b0bb30d1e4593e12785a22ad418a3c34b13fd135b92127d1320d377b)
(k 0x19a61ba503061b152a20cc35196e4fbfcbd1371337cd109b66a167898e5e9a2899be0dea326c4b25c9aa4e88a1a8322d766d)))))
(b 167
(b 92
(k 0x1dc8b31c832ec9b31444e5aa8a428aa1af3113a296222d374d56590a16968474ab215caa2c3)
(b 99
(k 0x96a04f3345253549f)
(b 85
(k 0x1e6753349f1464aaa23a84b46b1589b0cb13e428d86419027493e0cd45b0c83464f98a8a96a97321)
(k 0x3142058641a8c4b502b7057e053f2058612d35902c351840b0d4b419a24d915355514954537c830d1a88ca4197666a173d051a05864f9072d8692d37d21314bb2de326d))))
(b 163
(k 0x12d046a0e2abb0839eb5c91bc521)
(k 0x1d24494a8192f0b090ac52e548da639a2f1464bd37d0923a0df4b97b2d35612689e24b4d5474bd26cc50c59abc4d181861a6b1542cdf246f145c71a46aac861af3))))
(b 143
(b 117
(b 175
(k 0x26a0977aa3642329141c6a225dea489428512b495353bac4cd2a2969ea6a942a5)
(b 187
(k 0x2fd7689c34f54b53f0ee4893a478774f972c91ea64a868697293a2a1031d89a24a9a2693aa2196ff31485454a63fc4d2b4854487a9b57612c4f61a8490acb49cee2a6ff49d0d44c1dea6a1c1d7297)
(b 211
(k 0x2966a86a2a224658892ef544c25a899a92e27e7723d4b0706a4b8da448612242e52f1d2bd0a4d51d515132e54aff)
(k 0x32a9545454b123a81a0e86bcc51489669628eac29ebfc23b0d3262ab4a22999769389ac55274365b13))))
(b 167
(b 173
(k 0xaf0af66a5a894c4f913b50d72a79962e4cb5ee2e9724265825ceecb2e62e9b9f6c91452854966ad2bf859cf52d205214aa4b0d28a8e9f292a162aecb20d252865aa5)
(b 159
(k 0x4852f2d344435376a96696a3b1551525294908ca4492a6599a4cd45484cb6496221b214b5514b884cb54af5)
(k 0x12546bd464b54354cd434da4b893b34d52651f45c9d64cf4a5092a95929ea3a8a92d5c94257864cc4b1295aa9f040b351292841b548123ccb648a13d54ab7)))
(b 122
(b 173
(k 0x98a84992750b172894fd212bc5c8eec91495ca12aba6ea1942242a4ced5750e1a81a5c1a4b9238fa50906a5)
(k 0x25e931586a5af33a425e4241a1625af34ce1250890a5d31514914b54b4f483284a586bd513))
(k 0x2c6bf20e1aa1c1cb7045506c96a99a8c9128594ab11193e5f6858234af90a44b77a94a0a4afcb38ac34f979886d246f225192cca123216d2ea5d72579aa92c843369e5994257cd42858a5ca960ebb))))
(b 137
(b 159
(b 169
(k 0x4c551354991255fac4d727cc3034aed664c88eb5d0d47c4b547092dd869511f7fa3a8683bc7e0e6ba120eebb4249b35c692f63235d4347d3f2d69da87094be5aa5)
(b 99
(b 187
(k 0x71a8c0d090a89fe0684afd0d)
(k 0x17f0722c17b0387ccd0d12e9fa121ff5125d093e89b47cb4a4a3e0db5147e1e95a4a8ea3209691ed30f4651d819194c52354d7184a1a41d093fd2a4b5513d4d14362745))
(k 0x35b2d66b92bcbf2c49093a589fe83a268ca242560e90a26172c32cd254d54346606588c32e521274b184a5c2cd2abd24698909254b312e5fa14b9909a30d)))
(b 107
k0
(b 167
(b 99
(k 0x1134ab0d192628cc1c1dcbb26e97010a361a86406628cb228986d44d6f2d2022471d266a2c3d86405314dd0d03b91e8b2383d4447579619729b97d41e622ca9b92820cff7d1e63321)
(k 0x5452127d0d166095a8d5428d0a4acb5868ca5cbf))
(k 0x90bd44b54b07))))
(b 149
(b 123
(b 167
(k 0x1129192a86cf4af20f153d486a0e4494a2056e3aa66295872d04f4ca838fa1a9598689a2a939970113640a1a64a0254a2a9b9016193120cfd2bd4b21)
(k 0xa5a4c1d69404b912256a12839723ed074250165935107404db49295af1914a3ba024d90656915424ad080a169259a126d31d7614b591017d9eb4931daf21))
(k 0x2449d2146d54441d2e8691693c4c0eb2da892a2029a9dcfd5254521e9ac2d130f51e8da8992b2d52bfca89fe83a624d837a7c8b2ecc532e321fad72bc8b2ecc532c9715a4bb0e42c72f4d1))
(b 129
(b 159
(b 107
(k 0x9ac2d1d0815ea1a7fa6e9ac540ef5564a1b2125690840aee3a8fa168a9f301)
(k 0x25c4b4ea9b9a2808ba61a744dc9d4b99280a14bd3e45199642972919a228c9b6ba421931543490a93014ddfecd24285a1e80a1a0a390d24c32a4bd8e8da30d2148dea435173c50f30cb948e0e95))
(b 163
(k 0x80add07284d12f4525213fd0622ec91b4bd4fa1607750b256eb111783ae42163a7aa425c8919b477284b9839a223ab11b5233d50b43c5461307345fea5)
(k 0xa521a14a58b5d0948c4f986b97a97b0b121619ea988c32fccb28c80adcbb26c97588b766849e034b27cb752a0eff)))
(k 0x29212f074bdf258906167332948f40425ccd328ea2a27741d013354aff0977c88bbe4975f946b12a23ba026495ad705ca5e2a44ccda29f22cccd2bcf98097abb21e5ca46869625e91d80bc5e6d1))))))⟩,
⟨(b 186
(b 142
(b 99
(k 0x15a3d97a3187f4990cb4a472f4d41fcbd5d90662854e96b5e95494d523314935696c27d7a438524db4b4b5234653f43d2f4d55a3f9cc609669187e9b51b3d535232a4cecff2a723568fe8b)
(b 105
(k 0x31ec52ecb327c56a4c1f5264a9324f8931b50eb71764e92a509560ed3e4ed233f55a8b04b2ad8a2649512a932856e2741d4ca1ea54c131d5a276ad1dd3e73)
(k 0x13b05284ab236fd2d5190c75693e5589aadcff3f50f2d59218f0f464fd3fd668102555a4f9cc7b20cb51bd92639260868324c21a968b3f5669908b4e992132931d5491bd6e4388b24d66cd)))
(b 132
(b 98
(k 0xff1f407a7da4a4e8ca16a5284b48faa49b29d149a2a1e7fae41dd4280ae2ab)
(b 86
(b 188
(k 0x13e2988e7b95e438df63106d697c2fe5f56a874b106a2a7ea7)
(b 197
(k 0x40576ad29cb30bb9da02c746c9d13a5793252a36c1)
(k 0x292b35057127ca14ec7b8fe28df50f3fc9f9665da020ab36accada5893a7ead526768d880aac6092280a9c6094a5594280ab6a75927e9d901304b94fea6f5)))
(k 0x142b92ac9d105334a55e9423e8488fea52757612250b3431cb6811195e8e6a55681f59aa127c3a932a5245668305158e7d40a7e2ed3f50850bdcff558cd3953b1496395a559ff4b29e0293)))
(b 162
(b 97
(b 98
(k 0x3ed15575353d5ac144be539aa5dd0c3a5026a93257a7a2accd2e69b4b15e5c9573b)
(k 0x52e0aad43d3d3f4a7264b1aa6a1a96b3354539665ea4cbb0c16a93266972558a594d3e8b21e82ac27e9d2488a9a2c775c817d163ba7a1309daab7))
(b 82
(k 0xa7264a527cc9454b3088ace969d9fa123a5d14a4a1e9a9359dda54a52c88a8b5349d9aad354324fd354fa25acd254d509abf6d2a58893b464d54f582ff)
(k 0x86a8c5c932499024ad15150a37fa625596e11cb7568871cc55a2c9f24d728ac442657256a7a439026a94e57b04d9122205451f4c12b5165286f1dcd53354324cb303d1e68ab4982b95196ebb)))
(b 112
(k 0xf549d514b53f304586024a9826a9c65250507da1a02932059a202935998e202934bc50e12a352cd441ab23695a628b9335164e96e20493354cd2966a1aa931aa811bd052cd3b26a96a029da9546ff)
(k 0x4146f236a2d4d3f0b7cf94b1cca72cc7b24c4b6469aadea63393e19c8b27c9aa46b71fe7e132ab354c11325594260b34931326396a809012859a60acc5596651a162d60256a9506ff)))))
(b 176
(b 162
(b 188
(k 0x2d4e520c9344441b3452e1e9885ccbe7b2d)
(k 0x28dfe78a3b3b4e5150cd9da2a5a57252a7a4ccc428e0a13d4cab2ff4c4b9a58dab7a228a84ca0ab9294af33549584d54f68656561526af2d17213aa121e59a922f90550ae5467299a285c72f))
(b 157
(k 0x173055249135482aae0b98dcf481a4a74b343c9da1eb511941a3a939275ca4697996e5)
(b 167
(k 0x13d4b427d0252973270b393a326a972529b44f6761054ca553d96aae9ca2a43c2cec6b9ab73155cadcf53b13966a76b0c164ea313d93a9e96aaf23)
(k 0x2bcb9295013d438d427ac3ccd066d9e7a7a8a1051c26b697b34c582a3287b8523))))
(b 188
(b 216
(b 142
(k 0x13b57cf4b327acd424a5)
(k 0x15e9320d425696e51bfca4a765a9caf10b92d53b394a2b34f21733d264d53f53b334a3508fd354932649f29506f70ad1ad164998a5385995b3d28d060836397260cf53ed7))
(b 136
(k 0x2e6765abc4a143c2cd02e13f4cd)
(b 96
(k 0x3f4834549dbc4f5099729fa5c9198a841b953b264b93f67af71822b4ab284af2e4c19ea2ad7)
(k 0x16ecd55cb53f4a539419a79284b90de41a97977b885b34b96b9c22aaf78a9fe20ce50a5ab54929ca3409cad72cce1040b5d5a5196e59bdc499094fce1668f72b55372e5e7a8b))))
(b 184
(b 132
(k 0x8aa938f4d49fa2a828a4cecb365ccd414e59ea6e8b055ae60a7e84e9b4e5334992b49db067b6f051ae53a8a8b9524e5829326a9567a82ad233d668639425c9573d28cf54d5fb5b)
(b 142
(k 0x84bf5492cd1504ec2706a0a96a7a5e93a6e96c142ce0aa49fadd0ad578c9a4a1259926b289ec243ea84e36684be929d2ac4e94a4c8cd294f52bc9950ce5357e96b5b)
(b 122
(k 0x10552443ae4b5354a5394b30b9a4850acdca4d5fa5a9ab5b)
(k 0x25ab931d35564e34fd65394f515b7ea925990227afd8794a82a7ebb1764e95e8c9926a96a05cc15429d4fcc920cb5a49660b750d6cab1dcc5455caf1))))
(b 178
(b 200
(k 0x8b82b3482a6251ac2ff4dd491316154f584c982bc47eb8425a8324cbb28d83828b9585494c5baf7)
(k 0x87a627bd2c0b7a95fa5c9933143ce53c53749e97054b4f5454212818288b78906c1aa625b6f0cd2e71ea9b7583455fe1274c71edd20c53b1e519768b2ddef43))
(b 174
(k 0x1395751949d3f284ff669faa4d0c8c850cd53d077c1b5d534fce1939767a85dc14e18aced0f)
(b 190
(k 0x15b09f979660ae439ae772cc9f518c19465d966cd2d52d45d2c17d724399628d834596641d0c2b68b569ae5c996102b9294cd355193fc3d9324395e25b75461614197251c1413b056b9733d3753f3b)
(k 0x1394753d50d0f5442d28cced46dd4d55b0b96ea6b15)))))))),
(b 127
(b 110
(b 174
(b 192
(k 0x9aa8a591f51b4fc649263da3eb9ccc24d5e48b3c618a2d6c9ed7d5732a76b398f5bd9b57e6a2ab0b4cf0701)
(k 0x96cec648b73346c8d83495c3f9dae6bb48c5164680a3604b34b2666cb47c8ca3e8da673f))
(b 188
(k 0x145a3a66619454cdfb13095d1f02a4aaa8ca7f0b047bcd969584f6bf8790a670d)
(k 0x2ecf752c8756d3346c1531f80a272b043d2d0b8fa26a79f699a373f0bac04bb56d2b42d5753d3f257338f8a7c851f4ac74986579d40d3919590665cce1aff)))
(b 98
(b 117
(k 0x11f809d42454291cf448d56fd10b48a661ae91809fe52a372b12285a3696a46498f709)
(k 0x79245211d4832aca1059405e655abc409229e890c05193fcea7ea1216740c246b42cd746d137988121c919bcf720d56b5))
(k 0x5734aac4854abb33c7330c7b2bc87095995522bc91424ab30d76508e693055cae128d923245093f5210ab21aa56221b3d1ad0142435a02f312b84aad6a9b)))
(b 103
(b 122
(b 120
(k 0x4ccb748449d211a4ed86a3c952651b20ca1)
(b 169
(k 0x17398b07271cb3351d533dd3f0d24a96e538fe509224c9072b)
(k 0x11f0945422a359991e90c6423e2ae7284426662fd4247bb448646508286b32b48e2a8ca9682a0ef727a7fa128ca468da4a9596a99855e56a4d65073ce2a2db3d4c54f4ae430d)))
(b 162
(b 110
(k 0x24e9b1f4554f0a7bfe233b4c53f22a8092a488fa9089167cac1bd1e88a4323)
(b 98
(k 0x10b0755ac65012849112648942fd3944864648b542ca22a5b060cac380875908ed52d432b)
(k 0x111d2aeca13949148ca71cc2567f2457639a4c8f16c6b0a1446562572d42d19485315255f4887f72a1a132ad1fe46bf)))
(b 137
(b 169
(k 0x1338598c351944446576438de419864cc7c136ed9d977091324987f244a95f94e8a9a2618a930c651fd463996f2b)
(b 187
(k 0x115a4a671948c4357c3f4a95f95b1bd368f95ee7394c312541d6e419a26195e495193553d4dc344ad193f4f2a5)
(k 0x4352b525534fca149d0730ced0ff52a26a891f8ca1683854adc9941cc386cb44450684abea8a4e4963283a1a23e8cd646d4365715)))
(b 167
(k 0x95a4f1147d235b4888da99a3e91c645b906c92829eade84a6620c2328ca73963f0139c49a562d97e5b8655d8809d4d1419430d)
(b 117
(k 0x8324ddb3f434fd424404835694e4982a9944050250a16ed2546d295472b)
(k 0x3f49373b550d05b5f9261da51a04832dc80a4c8624ca32dcde22286b545abb4db4dcad05091435016a8da528a525410e02932048d264a10da912fca71465a96e5793241bb656bb))))))
(b 109
(b 120
(k 0x912fcff3dc2961a8fa22489ae50a0d070834cdfe22281485017ba3684adc2c9529096e8095e4a942cb)
(b 99
(k 0x2567f58bcd071cc429762a902679365f9a28330c7b9fe839ae90876afd86a312b5d9867f9ee3790e99a424c5098082bc650921e7eb7)
(b 71
(k 0x21cbb099244834854e0d69947b2ccf2b4438dec0a026192a57adc3ce567fa422a9867b8d62ecd73fcb130e02a3344419fe4c9766196248861a646f1d4b71a50751afc10e831d5fe465ae9b)
(b 50
(b 155
(k 0x7ba648d20c5fa8479976658f34550b445ee508429330b61a8c9b)
(k 0x832dcc316ecb4442fd524c9424195a1c6c342d8352d192dc85a468fbcd46f7106146bb2dc51ac4d726eca508a4a0c9b328b120dca2570d49d096598701))
(k 0x40596a72b4bf26c0b1959ee915b942122a4aec52d7661cac799223a942f751936ed)))))
(b 112
(b 97
(k 0x436185b48afc838d23e8be76922a333c7b9da9087f67a1a6188aa563328d2258a4c2175548986679ec67)
(b 169
(b 192
(k 0x2ddaa67a4c832b4a7214c31d261a942927d30dbe74a3271a44849264897e6590667a6432d5e3fcaf33c91749be0a33aabef34c9a2122a329d8695)
(k 0x13b8ca4aa9a7a7da7f8356c1e6df3b6b66195e48c245cd460faa32448530cd12b4af06513922b79d87b28c91266971f0c31f5465895e2c4af294de2b8ff4c9230d))
(b 163
(k 0x95a94a32c4256b712d26af256849da88a44d1)
(b 91
(k 0x1eeba8a433cf34c8f248d15191c44650d33cbe222f74650d3a86fadcf330d2b444cf84cb44884acf6515b8be33906256b767c546a95e3c840bdd27294d5435d23a8958fcbf6183da8da321)
(k 0x61a4c8d1969928c2bd6e499da5f9469107b4894a9097e14b58a4c28d2637a7e5fa4441d465fa64fb0b)))))
(k 0x80b2c83095405be54adc4acfa49906c33e432e7a2fc751649132caf344c990871afc9361a84404a53dcbf4195a48895bdd424c95e12354a4cad61841a844ad0152a2a7badc9923d62cf)))))⟩⟩,
⟨⟨(b 123
(b 167
(b 188
(k 0x1353f51f11f23a67154352d1336f9c33d)
(k 0x74a04932bc455565a9b48529c59e66849114052b4ce3e454792b29ea3e95a66e986a8c47e0282a128ca1ab123284a567b899a57294148b889154b5114063f35))
(b 162
(k 0x12d42d4d4652b4fd2f4d4385f66097abac55231455ca0a7aa169187d4bce12f62b0d03b9a52b94a86456465eaa650d2354d292474b8f92d3d5234561b11)
(b 142
(k 0x9327aad8ee5c90e8c89b599271511b5ca228f91f46e2a4cc14df22215d99bed2f8aa6a55a52fd2965252b4561a85a7e04cd369693454778fc0523)
(b 137
(k 0x792650d1199aa2a859a44cc7d2ce124e53145622fd09998849d2c998f9fa089a49fa9aca61285a2b01)
(b 127
(k 0x15f35095a6e6a829a4b53a5314f44a5334ad3d516121273588bf49889aa4e3e82a7a9fa1606999ca51f4361301)
(k 0x1f5f7153d424e3e86a128ac0420b6f888935263ead813d0c7727a9384848c049d2bc23ead48a92ada1a6f26c9922a85a1aa49f284a4e56bb))))))
(b 111
(b 137
(k 0x1113c9e285a1e59c7d444d2f507d1a46d88834dd646ff11bb39269182da049388aa2425154bd1d3ebf42171fa5a2a3fd1591840a528cd150b45455a8b2d868959dcb321d2350e22f7)
(b 165
(k 0x8ec454943d511f4ff11b70a66cb48c204fa4f91255926d307f9ec876a922498498ee8127cfab10f96a9fe888e93fcd21ba93414ab48895c551d3fd494c4acacea9a567fcb4faa1)
(b 144
(k 0x12b126238f23e94e65962f7060c163695a3a8a94299a46f1)
(b 95
(k 0x88aaef11d27d9fe78b84415d29e9aa7fa1ea132cb1)
(b 157
k0
(b 81
(k 0x74a2ae13fd2b10f4468a4462af708cbde1a888348f4551b5237f9f282a1f2d)
(k 0x3f1e68a8a9d2f74fc7a9d27bb4c2f5267f8a5d150b27f157b9d214b4fd14994560ae107495da6435969fa560a1a2a2a2ac14fb1f4ff524e97084cc3cad4bd2b3a51127e508fa88c55ef2d)))))))
(b 129
(b 95
(k 0x91bf50910929b2d3d0a187a7af709ed9546222ba94d3d2851f9a9d2ff048e93197fa1e21aff88a1680a36f1)
(k 0x10f50c7ccb11f50b94810997f94240976c13f4b515995a1e7f88ea0243a04a720cf726d6a24cf94350923f0121a80bc5ca23f1156c4a6569a93f0911140bfdfab1))
(b 105
(b 165
(k 0xf13dc88946ff3d50948c36946a388aa8dc2659767f9113fd1f46d234266a9d22236a528ea568d836ca52b4f51d8489ac2499c453d3de46d309cc2523455193fcd24e90229680a2b29204fab1)
(b 144
(k 0x99a57093c5233dd1f0a171a029490aa892b0f)
(b 109
(k 0x13b354351d3fc7f9f29692a429330f0ff5592a444ff78c6515)
(b 95
(k 0x12d264d93a51955cf120a7f8a5c7e0284a1f491158690d47d237f9b284a0a4351f4b6033d)
(b 186
(k 0x385153fcb134cbb43c24da67f93d21c5f1ddc25dc0443e967d9ee7a9fe74a2a26b114560a06958da4bb8c994369c63e95621e80a0a8a93d7f90e23a547d2adc23c84061e82cd5a673)
(k 0x2030f434814f4ab4147d464993fd15))))))
(b 93
(b 144
(k 0x3e942f73f4df48c1eb1b82a567ea46f112960a3226a8fa85c686a470f)
(k 0x792842552d829ea7e8de2793e7fb8420e3e869fe50bdc8c92a26aff07311d42538a14454b3fc7d41bdc0be952060a879fee18f9967e9e210d4acc51b43d194f50b425beb3))
(b 108
(b 165
(k 0xaa75998a274849135999b4d22465d204faa10933e93647d2342511464ff27c27cde499067fcccd2b11427b86d7f8923e9621e283384f73a850c051b4550948cff4088da85114550948c91bfcd2ab)
(b 81
(k 0x609a49ea66979f688c0523424912368aa1a729ee888284bef71224995ae134e3e78a13050869f5ee659c26fa4622b1f7fa1319)
(k 0x12d9aaaa709a4913c45a63e88a130108a9ee9aa1e698e67fc7ca1349d27888dbc47528535454cb72a1305)))
(b 120
(b 165
(k 0x3da74d326c8527c7b93e4d9220eea124556429a4445e26990a2d9fe5183e94c831dd620b70128d352c54281)
(k 0x4345aa3eff4244e8dead9ee7294216aff44483454f13dc8f9fee11354ea85030f056b863e78906509ca404f12847d365153a42b5152463e74b850305))
(k 0x21b0547d233f4f7)))))))),
(b 103
(b 167
(b 129
(k 0x26295a7672c0523464214c1a0962f12a2a4ab2a0c551f05fb682fdb67a49a6321)
(k 0x4954e8cb0282a7ab691257ba49ea4a98a9282a2a969214b4a72d46961b8c1bd365396626d06a58b67097649501454f12bc992956e11f4b65b7c5299a829592bcca61834a3cb329596d3))
(b 187
(k 0x1253cd193543996e5f9368534ccd2cc19b4f9298682a6264a8422b194f5be549d2719aa14e76cf58678a4c24d8643a32649d2c5)
(b 157
(k 0x232852c5255242be928cc4d3d09ea85b692a468cbb4505196da4a93a6705)
(b 192
(b 181
(k 0x111554c1bac4ced0cd76a2629c1bc965da8c876dd6429d86659065e976f3)
(k 0x1093b4aa98a91c4cf306cad66650cc51d4649313d76a926d85d69b55506262cf133ce63011c661a627699a8c830d4e5da8d1f285b72d))
(b 162
(k 0x227234949e92676a3298a0a21cc94f5424ccb492a5a5666315)
(b 207
(k 0xc94d832c252347cde5d9262850682b4c6c9867195e5a97a6f962989aae1454348a61f9765994e2f82ba84c9418193274ccb629a2a968670948c832851ecb)
(k 0x465154c53d314233098da6693913364a198d9c71a0a8998a296320c942b64df989aa4982269b6cc2434b0cc537cd524ebae1)))))))
(b 127
(b 110
(b 174
(k 0x6f0899be66a8a569b14ccb1678cc6c17e82aba572d06f519264d94abb)
(b 167
(k 0xb50ea8cb124c89324b330c20d0e3290a5a8faa9304648ea9589e2f98259a6c4b55e879b6a10a2c4e6680a56a888cc4d054ae5aa0a42a5)
(b 118
(k 0x37b0d2b26ca5136c90fc48926519365e98287)
(k 0x5f43abc752c4b324a90a5a26d2d5360a9594a6d92d53d2b89a8479a4a8f99a9aa5a95878a1d5d525115ed5b55d334ae2628eafcf52b53e421c3334863323))))
(b 117
(k 0x4b324971528316c73212509663aa4cb51224197614976a2709285213fd6aa3)
(b 159
(k 0x10eb110a6f9525e982cd0d189962425766d91362982a50cb5191e2d8d23992e5d88caed264651b4cd4552cbd404874dabc236a326da2429265d849c863226d3324e12b3)
(b 187
(k 0x14252ad4b131426d425298a51952c924cbb0166d296a458a5099668abc28e36359365d92e498ce1258da5a56d2d2267aa116987a0ad146506b3)
(k 0x1828757b143356a629260bb34a5b0920ac55783059aff1a24151b50a3246952b336c932ecbd41cf4a5)))))
(b 115
(b 110
(k 0x90bad690eb6f8bb26cf16a9665299b193149a98687a427bbcca10df4d842bc442a6cb116daa899665094aff10e539065892242942298b3b2c838d8a51eca15d88ca8299285e2db)
(b 82
(k 0xa96d936669beff032acd2e5394a6d8b3449625da363fd36eb3c454ab2132b32a4b12ede67891ad11c66da628999a76a0aa1)
(b 94
(k 0x464e30669d7877fa322d9d41e259c65be66a0a71a451312b89889a5dfea5a6af3)
(b 118
(k 0x15ee34f50f4c4a52f4f1414db44cff0b16d94e2571347d2ef30b59e9b6539e2c3)
(k 0x277072eca70ea1cd4e358f62d9764791542522508a129d86cb2cc17d525082bed129bccc317d070be8396a5d96d2ebf)))))
(b 135
(b 112
(k 0x619f430cf3264fa6aaeb1552d454f4828ea50962f126230e7a849e60fac320d3d3ce5701)
(k 0xb179c54212894b62658a02c3244a0a0a4c94e50bc4a50a75e81954acb5b9e20654ca3cbd07d969e2a8a9cbf20d86d9))
(b 143
(b 109
(k 0xa4a959698c1cf72152b284b13fc4b9354ad968d9eef30519951b989da06542a8cbf2cc8329ea2c318a96966519429384bbac85284c5324a64493721)
(k 0x25ae745542448d2a8b0c509665190a6498a54b64d5404b1))
(b 123
(k 0xcb07b5792624642619464c8a4bb5210b774bfe02bb1065d986a126261841deeed30e929a891d253546d694cd0179832cdaeb28c852349b2864225a5ba0ce726cbb09b68bcc75142969772130dfeb5)
(k 0xa7454f1484df2bcbd284a49a28996e6fa326a9765e81a32189b654529cc51a4bb2f50179a9429daa6fa8ab4aa21868990919788485a275bcc832dcc33b5195a942b1)))))))⟩,
⟨(b 182
(b 165
(b 127
(k 0x449a42f5263db3ce9284b537c6f82db3cb51a51312de255a3c1a596b68551a56e3f8e915435498b6770bd499d26f88b898fe5a9626b)
(k 0xab1564b94a5aa427f855bfcb129cb58cb5444d4adf324c715179878c658e828829f2932fc7f2ad7a544a525d623acbd17a4bd44c92ae26d9))
(b 137
(k 0xe740cf10d95296a819e2a8bcce92a22aaab053196b25fad6320b6e12ac7f1dd4a1267713c4316c7f22c6b6985aae647a2dceff)
(b 109
(k 0x1d60ca5c772846b075bcd4b485f214d5925cd303b4bc4c25e3273b8c7f7f9f68b)
(b 144
(k 0x116ff69a268cbc4d53ad09)
(b 88
(k 0x10f354ff38c44d267da0a7c962d932c6cbac38df6828cb22d56e91b215eff414498fa3492225c4da6759aaf1)
(k 0x1e6719f6d92f48797af10bf6cbacff0d9879425e9d6969e27cba43cdaa539e27c9d614ce31ad15354f1608f924c973c5b29d))))))
(b 142
(b 137
(k 0x1a696c3d151dd1d2ac7e9da8cc4c34e5289a7e8c88cbce5b093c42ad7a7fa2624da703)
(b 109
(k 0x5e971e46316c75294ed0f54ecf93fe222a3595ac74c4d3f1d33b4b6128b09d4b9b28988ca5d1544d11294ab719da19309294972add21fb11475033fc32956a5bd5a673)
(b 165
(k 0x127037ca428cb5444d7a58a3a7a9f6d93b440cee67aa2559125288caea96bd4e9474bd328889e4972143d5163ccaca92f4b155cf325b031d8f52850944d5140cbd212888a130e264caace6d3)
(b 95
(k 0x464e33cceb44d053e4ed10960a5a78ba44a5f23992ed9)
(k 0x74aac7d364a7284619d2879fed33b425a857a9d6749567c8e28a9425e8459a47b24db27884b622799dac338c30f06e94542cef588aae9ba7ed93c4e713)))))
(b 122
(b 124
(k 0x897a9d28a9e29d90940e5a8f1c678a74232d5455fe82b943d4f1699f61ecc37593b130898c94a76871224a12a4e9265a663986fd)
(b 103
(k 0x1ea74c24fb0d39cb7c3b612899f2829fa5340c8490537d15354f139946459fa8187ab8cd336cfd3c4bd37cb68f)
(k 0x6da126fbfcf13e4fb40d050f5349d23e9227290f40d096f822626f53fced414fd40c87a0682bc51ed3)))
(b 132
(b 98
(k 0xa523c7d14c2a327295fe789f236c771ace93c52eb53b41eac3398f51e4ff2456a0c3818872d3a5750b581922f14e51e1c56d44cb5245274e4eed3212749aa7ca3a819b67691940dbeab)
(k 0x34e32ff44c44db26f9ea7e9d309))
(b 92
(b 170
(k 0x544e6a343ceb3c49d3f49325a52b7c3c4775a9262f6cf28dfa3d9bed3)
(b 174
(k 0x29b04ab3f4a11ea879512fca3354697fad47492d2d5ea51c7328d137eb4c0c129bfced1ced63b896c65e6df)
(k 0xf95ab4c25f0f699aa6cbf4e31135a9fa9da0a9793abbbc41ac8b5aa264993a4b4b53047733ce6ff)))
(b 192
(b 170
(k 0x37c3e835bf4c34b526d357cc92fc7b)
(b 164
(k 0x6f96d573f41f474b134d2d1be7e83f0f1ce6184b56a61454d9254c36f832adda713)
(k 0xff5acb53c4f92755f0e67aa827fabefd1fe89a7e5a9da6f8c32d4769cedf274d3b5873bf4f50c3a89d649c4e8f09)))
(b 202
(k 0x1ccfb11369a32769e27f844de2d381a2a7da4c1f2932d4df3ce1e17edf2d4af30ceb7f86fa1ee74b51d3b4eb24d157d8eb30c30dea7fb4c3cda6609b273b7e121ead3126df38cff2d6065b)
(b 222
(k 0xfd90c14b511e739125ac3c529a693992768fd2d4a134dce44c4c3d6ee8ea267e87eddcf14b5837fc44879d2126fd3a4ff156f569855bf4774b5bf09)
(b 157
(k 0x44d27373e4a4a6e69aeeff07fa8da68aa4287c0d05069698e6559fa146d33a56a2dac38997f11)
(k 0x1cf133f4d93a4126fd91a07210caa4a06076d37ea223997e39d6b0f1a6479ce1ced37e9ca0ca73a2d6a187133f4b51a556ff15639d277f9e63cce734e1224cd35450f2f606df)))))))))),
⟨(b 133
(b 137
(k 0x9531427a5125e4294a62146262dd670bf99cac9f45ec677054a2e4283a26ab08fb398a4b94e5f91659a2f1b242a2895d161e9ca7a83a524ea62256b79189768875a8ab722c972ce2751)
(b 162
(b 211
(k 0x11aaf14691a3f072754d504eb43c2d4eb90a2a87b44c711fa2c4cb7)
(k 0xb32fc9711f45a2a9ca261137a9441eaa31464289cec27ab590aa6ea7709ecee4289a1ea5a72891029cb322625493d5a4979dc85ea5ea32839078aa26ab))
(k 0x2833348462afaa8ac69cc7c8da6659a3e95a5f1311343d465b8c2458da3c9c66393a5e890bd4c72754543cbd95a0e41e2ec3045b46420a35ab44735f54d2f61e05b51ced0f47c90a272b2cdead3)))
(b 127
(b 161
(k 0x5acf5690c18fce52b0a0c4c977fad29ca57332264491e1023ea8da23c9526f99a15640a8c2ad96b327ca530c975ac845f4cd9e9be8fa823492a37ed21a4d12cd3339c8989aab45)
(b 177
(k 0x5497769304bd2a2aa9768d85daa299a8da25e95f13152599265d9a2df11e5d8ee5051b141b19a276d1516998bb5453d46d7f4cca296699c4d46b5)
(b 137
(k 0x85dd479484692a445b4422e42b508f8d966999269ca167bc7459835acc7724c919e976b494a58859a652a1ee5997699899a345)
(k 0x2aa950933b97648a37692f4baa164b97ab49568da6713093908d63dc72a7a89c8546d1))))
(b 115
(b 125
(k 0x90ad51729a5c4b88e2fa2c6b23cc305ac3d2e738f29590f4ad860bf452adee122cd44d1523c47c3d76a3)
(k 0x3d45155e1ff4532c5496b217aa2a8787aa450f61b8c909fe1fe909ef5130d0f22451522bb71bac7588cbd497a7aa8a5291a2b077b89523c9d3fd86d5))
(b 109
(b 187
(b 137
(k 0x25cc523cbb1ac730d6479563b85950d2e5db2ca1a2e28922899a20a74344d2e2cd768b)
(b 153
(k 0x2ec973fd1308b448d651a363c9960633c8ee25a5d76e31514b946276972cc8f065258eab4a268b5db44c3)
(k 0x2ae771d09eaadfe2cd7665986f53345191a43c471ad2e47859a8c52d6625a868b23d76d131c2828b7b82bc851d5ea8ebde7ad5)))
(b 205
(b 137
(k 0x17ef7394b30a52192e578b22fc9742da459a633d1414b9165da5425d0a5292a3e9762c95f13)
(k 0x4599661baced33412e953d5c6ff345130166d2a3235a30f08fbd55f3b51d6a9074753d3fd3171a260855da8c6b475132cda2f7))
(k 0x10743c4ba569e94659a2f3355c32d2b759864bd2b255134c423dee8bcf5bf0b0d66aa2e6899a9989eb8dfe27ad57ba1f15)))
(b 103
(k 0x3343960e61a3ab499b394cc619ca899fe2ed9b1508ec4cd56195e5499a28d1547c8f0c35197713335a3210b23c986688fa2be0e27aa957495b0c506bb0785868d54a93d51d0e64ab0e42df)
(k 0x19b0b2424a9454847d41ca9165be63a1ec53446a99a17f456fa2e113689f4e32556930e2a09389b44af31ce330cdf19aaaa2a25d865f95e44a5642bb)))))),
(b 192
(b 109
(k 0x25b3f444f12ac39ca56f9ee7483bcb4533a52ebf06525ce730ca609c6d3b497296d3358446326949ce73b4d33ba8c30e4e769be445a6a59ce19ec34252e1b3135b5110d521455ee8b)
(b 137
(b 127
(k 0x7b465032547e95234c2d0f424425522472144ca17e9e244db277)
(k 0x44c25af7899b676a9690a84ff43d03465091379ca322723ebde168aa4281a126c8465eee128521226d940ceeab01f6168ab0dee76a32226f778885aa5ce849b2c110a398f33ed165ba06a7))
(b 165
(b 127
(k 0x1f4296ab2871a499865307344f1a6b19442e26909ce49986528ec2ace6329963d8afc2c711ec6b1f46544476cf10b58854c2d0390a12768509278758d0b30e2677)
(k 0x44d86ab2847729c8951515484e708588a72559e6d94b4ed))
(b 179
(k 0x4cb3c1f55650a5ac31a48910b50939559f28a9e24484f57532bdd82e939c42d423b8a4c45e219f651dc7b4484a942731f445b3d2d073709467722586d3078c46f6738e71dc5b946738ee6933ccad9)
(k 0x1b71156c3fe1688b4d15)))))
(b 188
(b 162
(b 127
(k 0x2d43f6425aac678a7e1adbf0f4ec4f51e90c45394b42233d4853f39ca1298fa186b528ce73587367961594a32547b478909434753d3f474ef13)
(k 0x37ca12d545484f10c183845cfd111f53b53e267eb645598207761a929cc4db2850a189a8a7896a71a42af09eb0cd98996a78a2ae920e5aa2a88a3a67861c4d31455b32d))
(b 122
(k 0xc123c891dca12f45e9b644dd296b3c3f54290982448ca549be3e8225fe5d1f4a92951ed3)
(b 132
(k 0x2261f4d64a8f61db4c21f4b4f4f3699b23da3ca7)
(k 0x43cb10ab4451ef111e8c94a73bfc7695e73b7c7e96a678b51d82aa8c652ad1e2d232b0d5b4dcd6d30f12350a8796261942359165a8e637e5a5796e08f81a1e89a4c8b2d5a73f))))
(b 200
(b 174
(k 0x61aceab1dd2d16a6f9426099e970df5a9866c8c324da667cfc69916d70a134e529388b45527448d94e511574f94c519559594a51924e7e38cd349e5ae1)
(b 178
(k 0x55b4d212253726e8ca9278890b0c9369a5c232f169b5cb69faa7896a955f24d7f8c80e727b1ebd779bb8478a5a44889b4d566088cb4d214b56a25ae3284db3b93d1ad291139ea32ab5251ef7)
(k 0x1598c987134f52147507)))
(b 174
k0
(b 164
(b 190
(k 0x13759d2106daad1e69b2c9ea2698a2ae10b5cf5494553141dbe968b1cc51952626f7)
(k 0xe723a8ca5a4b4db34cd732d3f386160b19dc8fb392673ce5452c670cb41b2f7d79cf3f8984aa3ce71be3bd6c859ee73d2c156f74feb71390cdd15))
(k 0x13f08bac9fe6c9a7273f52d087ad5a68383e9a65a942df4b549858cf28c2ad3f4b51ecb39ce12d6067e878ca41a7219e9eeb54dc1b33d90bf6234b))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x8000440100100000000000000000000000000000000, 0x40000000000000000000000000004210800d0802008001004000000000000000000000) ∧
ClosedState 279 (0x1440100100000080000000000000000000000000, 0x40000000000000000000000000004000800d2882080000000000000000000000000000)) ∧
(ClosedState 279 (0x100000440100100008000000000000000000000000000, 0x400000000000000000000000000040b0800d0802000000000000000000000000000000) ∧
ClosedState 279 (0x440100102000000000000000000000000000000, 0x4000000000000000000000000008c808808c0800000000000000000000000000000000))) ∧
((ClosedState 279 (0x20440100100000000000200000000000000000000, 0x40000000000000000000100401004010800d0802008001084010000000000000000000) ∧
ClosedState 279 (0x2000000440100100000001000000000000000000000000, 0x40000000000000000000000001084210800d0802008000000000000000000000000000)) ∧
(ClosedState 279 (0x40000000440100100008000000000000000000000000000, 0x40000000000000000000000001004010800d0802004004004000000000000000000000) ∧
ClosedState 279 (0xc40100102200000000000000000000000000000, 0x40000000000000000000000000004000800c0800000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x100000440100100000020000000000000000000000000, 0x40000000000000000000000000084210800d0802008000080000000000000000000000) ∧
ClosedState 279 (0x40000000440100100008004000000000000000000000000, 0x40000000000000000000000001004010800d0802004000004000000000000000000000)) ∧
(ClosedState 279 (0x8000440100100000001000000000000000000000000, 0x40000000000000000000000000004210800d0802008000000000000000000000000000) ∧
ClosedState 279 (0x8000440100102000000000000000000000000000000, 0x4000000000000000000000000000c808808c0800000000000000000000000000000000))) ∧
((ClosedState 279 (0x100008440100100000000080000000000000000000000, 0x40000000000000000000000000084210800d0802008000000000000000000000000000) ∧
ClosedState 279 (0x4000000044010010000c000000000000000000000000000, 0x40000000000000000000000001004010800d0802000000000000000000000000000000)) ∧
(ClosedState 279 (0x8440130100000000000000000000000000000000, 0x40000000000000000000000000004000800c0802000000000000000000000000000000) ∧
(ClosedState 279 (0x44090010a000000000000000000000000000000, 0x40000000000000000000000000004008800c0800000000000000000000000000000000) ∧
ClosedState 279 (0xc40100112000000000000000000000000000000, 0x40000000000000000000000000204000800c0800200000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 101
(b 123
(b 153
(b 115
(k 0x1219aa6d0b216cb0c68493ac328421ae1909ceff)
(k 0x18667a9c953fcd732c9b08b937013299e20253c5d0d4252746d15324cf38838e43554d5293e44d56661c04c74ab84809868699e245214a4ff73992a1))
(b 149
(k 0xc3304cb1014aa2a60b84d73fc205927ba32454d74892130c6546602ab)
(k 0x22ae308ab05e6d12550b2bcf92f4d31093454120ccb30ce1325298b9ee14284ac42662e97a3e64a1286b84f70679074d5896ed371c04fd)))
(b 165
(k 0x80c84a342c5d8fe30c7f484ff28556176679f50b13561a02789f285a85d6c7294242b180833d7f17384c54551b0938ba06489eeab78b444ce52207334be22a3a169aa321569326ccb2de2ed3)
(b 144
(b 133
(b 157
(k 0x11b41d434ed3556d474ccf749c3b831ab475266b69989ab1d194a4b175824e66b32fc6326c3bb25a3170f331dd694a0e29eb3324c52fc31d066498a51cf5a30d)
(k 0x68a0cf312da9a367984b9064db44eb314b786a070f2ac418ee50a12759923d83455ed32c5365bc5c22ef34d9665e98ad717e6494220cab31d013cccf6896e8a9aef7))
(b 127
(k 0x40532835998e62b44cf21a8e90f8d9561371780a5af32f4f936c4199e4d9926594662868a0cc53261af1)
(k 0x1e2bf41996c133c774b4a103062e86c0515799fe1066bb040ec514986f649ae4394646aacc578b445594263b8c5581271767bdd154b5274cd1b464ff2230d7897adb)))
(b 186
(b 133
(k 0x3849535ccf2f4c128cb72ac629465b956c915334d2e8b906509b6193317b8193474bdc6c531cb3304ab70864ba5ae81049b84cf28cb7529a68b9ee4195a5981dd6e56b84a3649ae65)
(b 135
(k 0x7fa3a8f284d32ad0f09367956d12f4c10a35596ee9)
(b 143
(k 0x96a95a2c52dcb331ca12acbb1764b4e71d4655150b509920eec94b5a6106ad284c5454c928d56c3)
(k 0x1534d50f11da5c04ff23aa2956166832ee0260b451541c3298e106652ecc7609663e9ae8aa1650bac628da558ca4196e4894628cc323c99324a131d2946c9d2ad82e9))))
(b 193
(b 95
(b 143
(k 0x2ee42678ca50906d12acb32dc1047d1dd0d5090d559a631992c3)
(k 0x23686b84a120661a969799ed31421473fa6b2928699a6a86c0de25eb6d07142759f269808386d958f3d53cb31ec8707563b25e2d1))
(b 88
(k 0x9a992839ee57bccd114a4b986559fe509065b9ee5db8c14ac5719e25b9ee419966b9765e90940cf1344ff04917d3331a12e361b4c6c9e25d9fe869a246d4342484ccd5b2ac34c3586db)
(b 127
(k 0xc526257986e3284d73e4db3fc989037f992f10654899e52932439466396641976d1)
(k 0x94a6a26b033ad8e7bb64bb284f93fcc33446c89726cad21c932cdc2419ee5399e7f9422847561b8c21a7d5da2a0eb4d509f2639565e8e34d5b2db))))
(b 95
(k 0x8bcd4305866798a5d97ae9090abcda5097a7c956db0cf9aa02d308aa8586579d6809a6e30bf389427582ede717809923d9a630c7b31487325e2d1)
(b 81
(b 133
(k 0xdeadadc84b2cc528c9b25cd720c1bda626c932fe2e41837c5daf331ae88a127b87bafcc70e355b24a535e2e771175f9465b884bcd967898b0d)
(k 0x15d60a42c73c4ff2c4f93cc1155f8f678bcd8250b442ad868099ee3084b0ccb8a88ad3ca11629a922c133d1978b6c405e61fec3122c921d1924cf935de271a12d3))
(b 176
(k 0x34da2f33fce3284ab36c2de4279956839ee41b6431586469264c95ef1)
(k 0x6dabcc3304ab0a56c9b7191a65298649c245ba1c295964d956c9055b8d866894a5799275a0222ec940509698af35c849967bb25b277117689d25ea0271864c5d1146d09699d663)))))))))
(b 186
(b 133
(b 110
(k 0x3ce6ac307721c93769c6d318669a0c3baa255c5c5292660986698a655966052ccceec52b4a12ad92e11563b92650a76f7)
(b 90
(k 0xeac7314b120c20566ab33c3b4f25590a5e962c3)
(b 98
(k 0x106d1304c52c4b31e676a229d956c3)
(k 0xcab30972b5927300e52eab31d926798660942588eb0bc652b4ab59a0ca715e379426196212256c6c53284c32c4a770847cbd212c4c36b83ad82a52b4532c52ec5))))
(b 149
(k 0x1dcc53451b42ca72ccbd18a318ca28a124ca363150985b0c4047361839a42e18d9213850f859eec109cb0e028a86698701909feab)
(b 153
(k 0x2ecb341c93083509669935ce301ee12b718d762ec9129cb7709aecd0e1629766b93251b4424d8ea78d14c8a2668405c2cd345213fc6f25e12c3)
(b 125
(k 0x61aacff2bc476967f94263a12bb0e14895a08348602c93fd1531c9355942678195267533576e3)
(k 0x1da31485275153b4916da262dcc5719825ec0425b093fe3a44c914d54528ca2a1ea4a6b017699a1629a943154b49143c9a98e126e784ac3016db0d07)))))
(b 123
(b 153
(b 142
(k 0x11309b649771713394a268aa2e93c24b7064acd228998663a52749a31b16e619821769130cb790a170d)
(b 112
(k 0x90c351b0a228e8339c7b2862e2f6063b9454d5218685ea74d128d1b31cf450e3673a027fa4e8693b515155452d49c96c34cf9a8ff51d293451b39e4309)
(k 0x17a7fa84d11e411e6a868de8bb0c44e7ad7)))
(b 149
(b 169
(k 0x8bd2ce108cbdd095d8af7099f7121a70a2a8b9eead9966ba13350a3dcdf6a59a2a9ab62ee1299a7686c8443662b99ae8b94184a26c3)
(b 201
(k 0x5ce2afb4ed4b065abceead855c5e67274451b1ae88a128d9968b956485ff191159aaf41fe68c853531d760ab849a257c85c30d)
(k 0x1199aa2f1535c55a6a2326d2b54f135a1a670990850df7210fb8ccd5173de2aaf1353e53946576bd)))
(k 0x22a61c04e341c9934c91071c04c728491424f95db44bd)))
(b 144
(b 133
(b 157
(k 0xd146cbd4bd073dd270a356e5e839e67596f1309159a6289a0e5796e49942192bf2bda25ec5c63825e5f134a5d6559425e89b2fca368a0f0d)
(k 0x47427ad171aa68eb4c8d3aca11074be361a2e32dcf386a070f1e68ea2284a06d7101559923da361dcb15f96e156e33ccb72f537171518ba0e8ea4e96a229d89dafcee12d5fb461af7))
(b 125
(k 0x2ac27a916992e5194a08bcf602c93fd567b95ae32f4b1304296426299eeb0c19ea4283992080cecaf4db24c524d56f1)
(k 0x8bb04bd404db04bca291418ab504c74a486bfdb65e84b61ac535cb34c4a369bc51541ce3)))
(b 179
(b 133
(b 196
(b 74
(k 0xaf32cb724c789d6848de55b0c579865b9c255b24b39e69ba22d7)
(b 88
(k 0x16c6f25d1720ccb08348b24589e641956d7)
(b 81
(k 0x233173c50f35c35d364b94e5196e0ecb764d4c325565f9ae5ea0c20ee63f9963396e50946498eb284d72dc931d97ab3)
(k 0xb726c1dd6e5f986690bf1d9ae84a2216e3b25ca344593530c955962529ae831463d93641926b3))))
(b 176
(k 0x3aca52fecf3b0c99698a759e7472cd090f79ea3a78a6a75d3d270cb294e162942758eb20ca1648f1285672f08db05d69ca8a98a3a9aa7a96a12c3)
(b 216
(k 0x659ef2d4bd0139d0f3c47bc9cd70f38a9d6559e293c5d030b76996230d4f59d3d2d8a134e2e07757adca7294bf28cb365815ea6c93b52759daf1b)
(b 206
(k 0xc375a7afb42426abd4f62f3b17e50962619a630cc9709961d7614dd671db3d465af1b)
(k 0x75becd19aeb185753d1d35c64cbea63250f18cd33c70659878cc4cb45d153aedf1b424192bf2dd3d8b996c19ee84ced27)))))
(b 125
(k 0x30cff1867b9feab09e95f2d5d94a7fa2a709566982a71d4f5a67faad92e30c39c94a9690d45e0264bac202ab2f4ea5784cd7a8095eab6497ef1)
(b 149
(k 0xd73b5312755b434eb424ff14a5091a4c95e4d9e25f8ff4351b5a48dbad0961b04e3)
(k 0x404f364a7a6ba5ac34d4ff12d7f8c5619ae9797af1424e30a15daa280a5a25aa140532202bb61848accc9264a130de271bad15))))
(b 193
(b 125
(k 0x648ea438ce47b4c932b4a533cf725c8331cd730c325c64e99e619febf2f420d927b9f21013ab25e24c9b67faac1019e9e2bf3a98621b01284af424a36d9d6126692bd1e3d89ea12db40932bb)
(b 133
(b 81
(k 0x252f321275b1cf734cdb434455ee489e26b9469abb45785fc24b7324b345596419eee3)
(k 0x5bb24c535ccb30c24d565794abd196619ae649ee7da6a93a120cb769c6af24c992acc72f4c317ad799871b2cc931cbd30e1a73))
(k 0x79bfcab789c648a3aaf09a93abb3c5d6c70913fcd731cb378b4c315e2bd2827f9469a91d4252f5050310399a1286bfdb675b0d07)))
(b 200
(b 81
(b 176
(k 0x75b1cd134c177356d9da719d70103bcf5356593655992519867bb64146ff2c5b6489b26897a75992f1)
(b 196
(k 0x4266ad946ceb454ff2b28dbc51d48424c4e379064d87e6b871b659317)
(b 206
(k 0x1a31d3a4eb455094d50109ac05b6699a27897aa59c6305d66483badc972b464a0db317)
(b 76
(k 0x78aacbb2c4a14242edd2c734c7f9d29a9a68ea12c30f75d99e69b443c4d788864b2cf135e36ad8c75645bb8cd12b62ed9)
(k 0x3244f64e64c5d29514eb4544da2a8bc2446dd28b9a65ea3a839d6809ee28a90c5d07456b60bb74a2a76c45073ad1d46f0663)))))
(b 95
(k 0x3ace92f41015dcf4876d922405926b84852ebf7597ad11d2629a655a2a6797e659925897a75a0e13649aecc907518d7664c045dc54cf68abc74a0e51890c351780a2a849929a831b05d6c3)
(b 176
(k 0x16eb13a4bb2aca52f4d1058922f14858aaf0f16289ab6e027fa12759563c4a368b0c1ddb27895e509d6c9)
(k 0xdb294d12ecb13ac24d765babc80848b6e7a8e935849d6c30d9559625796ec906b9931b45ca53ddb274976315a222275424c91cd86771d22bce961a0e719d65e8a1e0d0945da263))))
(b 88
(b 133
(k 0x405da8eb0cbd21ca12b4ab0219dd8a5b8f609158b14f341ce3344c6af062997078d8ee559c668a943ccb7579061967755946c9)
(k 0x24c3d1d284bd76b0c2dddaf14a4b138c709d6a8a3661976324ab21cad305e2d1))
(k 0x80b0caf4d5091a4a117e5da162850161bad1538c5783aaee0255a2a0eabb35c872fc4860686a0e61906c978864c84c11ec6d0c35d993012f5d6d1))))))))),
(b 137
(b 167
(b 169
(b 122
(k 0x4caccd54949f13184a3a90a1a95a2692a042563a90a4a95a26c3103a1a6686a269592aa5)
(b 67
(k 0x2b2d5294d114acd2dcb30f5598da4aaea4095278cc44c97e54a2a7896a5b99b19)
(b 199
(k 0xa5044a952659916bb27c2654a6a912bf254b70b32946f44932cd11fa8a268a851a952ac3)
(k 0x81c85194952b435275051322693c546a87540c6d5245d464815f9a24c85f9e499224b327cb53448b2054a5b8892fcb3045aecfe518e4b73459b65))))
(b 99
(b 187
(k 0x2332d47575113a89eac33a450e6251a461fd2345c89b68c6c8e3286c1c466ca7aa7265a27250cb4087f5ca527aa068983fc5c6d40d130e23fae6a2fd)
(b 193
(k 0x186f3465252e4544ee36ada0c36d474d15cad2949f44c6da92a8420d764253348d27519368f)
(k 0x1194cc466662bc746f1867ea4a29307494fd44cd13e92a2e444dea8eb0caf4951e495072e4f53f54339)))
(b 92
(k 0x32966934ccaf48457b2d1914193aa21974144e5a49d135467229f0d28d0349e42c304b868d64b46b2851647835cdc8f14c479419992d4607d25942bb4cc6b1dd26b9)
(b 85
(b 187
(k 0xbf0aaaec75408ded524c5fbccfd4dcb307fb2a4640c6432cfe5b9469b96689b3448e86aa8a1c8d1340e7a7e9e6c3)
(k 0x475193cc1e7233aa2b414b4950e9298fe6aa4e32ca32fcb3968479b52743672cd12d9da9e93a668cc4c44eae9192a93a32226c34788cad66751))
(b 176
(b 71
(k 0x1393344f6a32d3c4a127296c4cd14c4aaa322dd9a4f9265b5722848b2cc9b578b53cd25585555b58721)
(k 0xabaa32344cb691f2d4c43cd7e66a4a8996a1dc9f6196721344459664d8832e4a92268b45d7e10283659a25f))
(b 183
(k 0x57aec22e6b549211950296916bf045a057e59b2c2c33790a5a2ca269991e59ae415f51b4a2a2dcbf2cccbab8a8ad466c552549d133c666594bf32c9f2052333463e46b31612d66e59ae6426d)
(k 0x455374b42fe2e66a6f3d4954b)))))))
(b 159
(b 169
(b 174
(k 0x83a77194b5034850d13f818ca65a62a99b69cca4d125aa0962908cb40e7e0becb5957ba39a31d)
(k 0x1e3214652517e95a66a1cc55b23295a3a23abba1a66d734424d766d92968c34117315d986518a1aed076896f1f))
(b 176
(k 0x32e83230b9a099a5894a4aa62177092e4f147ce461aca988a7c8d69294898e8215136524d31246b59e82ae5f5fc8d5b78a4b21)
(b 174
(k 0x83a945957c83c64aaa7b212f53308f4ce26af852cce32908a4aecb930ccb4fc91c86872d)
(b 170
(k 0x14b071075287d164b98cce4f12f44feae9882fc64a525c5cd0d5fb4cb49694a92a4689ccc2e666aa912a5a46172538cab721)
(k 0x8faeeb92b55b48c8935e2f212f54b4e424d1796a72295191ac1fd4a5ead235d464707)))))
(b 135
(b 169
(b 122
(k 0x2b3152152d4a51912a8c8ef0944cd7)
(k 0x4651327c252235288b669665b9a242963652553110996ac2a8a3e8985db44811e4b53c6628a881334bd2d6326516e91045a65061174b4bd26589660bea31ccb32b42f9ea89a2d864d96f39))
(k 0xa3196a197298c0d2345ca54451342423252cb6129fa568fa6644a46899f6a88d129622287414662a7892d5256946531544f104bb0cb9a496f3986bd4bd))
(b 123
(b 169
(k 0x8aa0f49555952076d206fd20e8a9fb31089a4ada6ba568f899988ea116bb689fb290c35b6568fa921467768996081a4c1d75454fd3452d98c4c1beda52a62549667ea2b19)
(k 0x464456ae50d194250d90973074451320e8a88aa463294931529a2f507f4a4a5a1889ae4a545632fd))
(k 0x149435315b4a53a5192da869ea93bc40e2bbb4888cad374ed2f4b91e999334e6322dd7afd)))))
(b 157
(b 135
(k 0x11e952d51149d0b3e50520b1907aa76c32e51e90865ca53a589215a842d056934468c14a14865b0d24294a3a408ca48a0a988c57a99658882b0cb32d5a301)
(b 129
(b 163
(k 0x23cfd42d252240daff5069296a429da5291c9d2f08f9da5a266bd7ea4b1717a92893bd50712310af69311)
(b 167
(k 0x22c5da5c8f2e499a4296847ac4654845908358a062ec925b010c9a0a4224aa4d05238aa032717b55c8f2ecc7194d1a08a0a75625a83d6833b48d554b6430d)
(k 0x2027ec0c3258e8ba2a91898c5e0e2532341d1586bcd110956391e5ca6258898bd56a4a5fb0b)))
(b 125
(b 171
(k 0xa1a2e5ec5425aa347c3444d2d6191a579665cc9c50e5a97a6294a1a938a9c9d0d53c8b89c4424f1361966998a4c4d295952f2bcfd4c62301)
(k 0x41b2412b49584b1479fac325ab922e4996657be422e4e63825deb49324bd5ca62579fa80c4c45d925c97a57a26458a0c3602f3))
(k 0x1050f586a4663a925c8a110b93bd55d4752d2f5074450189927524202d793a671345e0ac3))))
(b 149
(b 167
(b 169
(k 0x25644d594b63e99af684a4e65b0d1916d40986459665f96e27327425760c92cecb1f4ac28e92529872741996cd)
(b 187
(k 0x15d166389ea528566332d48cf540a0a28c8f57b34a138c2bd9289a1a4aa4693886c95ea1133093b953f4815452748caf9eb0c17e7f294cb25e868f91747c8fa2e811dd922be1a2751f22c813364ed5)
(b 193
(b 123
(k 0xc932d5708364a1a6194a91a3c890c9c485fd02cb8c98733)
(k 0x524756496e5db54409929392a093d5e829743495204a13ab0c40a8293aaa4aada7ea26b92d2249020936191f5720569a49425664a7ea6689a9519))
(b 181
(k 0xc9344af464f52e4e323e44a4e5daa28690a4bb54a1)
(k 0x12f3d2bc2273d334af8ba0e829421aa9ec5d07648c3584952e4a14144f657133361b390296eb2747ca161829523a4a3c1eaa5a0bf555275aa92c2d19)))))
(b 187
(b 117
(k 0x2a2e3414954f5233d50b0669b60b2736d132467a92e82a130d212829f686a167e9ea89b241b539a3a5eaca7696a0ea09ea8999701)
(k 0x2ecb50a5415ae658a1b5ca1325fac709d2950d5d8be4b9665ba2665a0adb0898a94a80a1a404a3224a52de1242523295016582057d64a33070af4d94665c15133f45051289c05aecd))
(b 117
(k 0x952a27ab8d2531cfd335410c9969fa222d780c4c1471380a66a89138ba1286a4a65c1425a7544d2e6494282a1a0a0bf4c289a3a50ae48f4950552845dfa931cccb23c835e8d74ae030b)
(b 132
(k 0x19a94c1c0a35db6cca9ca8263c04fd1113291a509a25ca127ec4c7e9b65ea4689c2c36a2a6894222aaeb35925297a858c531ccd344bd3f60305)
(k 0x226b92328994288a160cb1331ccd809fa23d07415133f62ebb20e7dad28ba126da268287db35134150b3e88c9f67eb350544d23998fd44d422828142d053ee02cb)))))
(b 143
(b 117
(b 193
(k 0x7fc9d0d44485475153cc6542d0705cc1e8679a7a3fcc52e4a323d923282e6c307869b7210757fa0e93c4c4ce1286ad25095183a1624eff22d1e88a26a521a24f6940d0d7faba99a22a99434364305)
(b 181
(k 0x42cf35047a9124b91eb109730a3a475595b5253fe4e435b64ea7b2124ea4c142861a648ff4ae3b13)
(b 161
(k 0x84c941d4a54fd1f3941d1114a5ac2c4451f64a16292b51948f868b2bfd1148d0b93c8505)
(k 0x4cd3d5d56942cd113f3ce06899164085949cb950d692950b13b9094a2e4972956b51205fe4860b1d08fa88a1abc579036935425d6a8fd4e4250a269ea0b07))))
(b 161
(k 0x11ebb2e4529924b9025896e5f8a1204a541572ff36c86b2c8aa128697688a16588a8bcd250975c9933112d84a950b7f8c909764b547fabcb696640ae642b5)
(b 129
(b 167
(b 193
(k 0x112bb32d21083d2572970811b5064cd174359654b242d576659a2a5)
(k 0x11f0a5bfa92b5052ad62e91a3e436430709747a4e998b2b250d4f64285c943267646a4a93972177378f8469023490ac95450d2269315))
(k 0x8eb24242cb2ee2b0d22496c2d253eca10c98aa1688a3af92925aa5a648a4d5ca5285961dc975b4a14364307))
(k 0x4845c8a5195232e5217f890a5c908d6c929596b531ca10fa959420b94b9931d4945295f2d285fed1))))
(b 135
(b 169
(k 0xca5792a459aa4096abb244bd4844e6e266962555154b62682a42c3040b0cd109151906b58e8d1949160a368994b14e4911868b89b5c3c97a5893f7a895c553135e26cb)
(b 161
(k 0xa1194b1334bd047af61684881039d5e1a88a4699c4ccd95b0cab88ac34a189a66226a1224814cccda4a7ecb)
(k 0x30d2b1d54489091a2b1d619a30d0c340a0a85af4a508332d2b45ca13557a0a551b5ca168a42f9)))
(b 129
(b 163
(b 167
(k 0x2fe468bd0c2ed5183a3a449ea68a4aa515390a667d90685a3a25a7f23cd14962ec92925252d484b584a3a95c042a65a66a9227b094756a27b6d2d406d5a8e4d1206b3492e62a4f54f4e64b27)
(b 182
(k 0xbd2d6b3154ec4251f2d334508da4b97a91c1c24da248a0e5498e5886d4c5152855b3459208f25c54d72e57afd)
(k 0x8ac9d1142449e4288a12499fabb48c83a527da4295a3a919facb1235e88ab44812f4fd9496a6389096b1149d254ad3b8e82a66d51c448b4ed3f48cbd32e0ed7)))
(b 159
(b 169
(k 0x8ecfcf541d153444868283962d701474394d94654ee1295894aee1a8a849a93654e63eff1098ea5696a3e23e853f49d9cb0c5250a9092b86a1683a2a16b314849dcb612cb)
(b 187
(k 0x10b225093fd03212ada926192a859eac94552317661a2b0d)
(k 0x40eaebb2dc85a2e8ea662c62a20f2d45ccb30cf5a8a5c1af154ce1285a3e1ff2d41d158bb2410361d065a1d61658823e46b1255078aaf441eae276abb2d2b45e2b0d)))
(b 167
(k 0xa547c4363e93a3cb519635ad22d4fa9e852aecc31bd3d25d1f0b0a4c9e8266c548fa2a81a4e47d4b86c845daaa98a824099a525414f5313284cd059701)
(k 0xa565c8491a7e2e55795a0288a3e47814b435dae6430b))))
(k 0x4f5253d51d11d8499292a0a9588b8ba3e23d174f52b86ce4bd07a9f5765798645d92998c35ec5461a568f8a1aae9dca5254ac5d90683c7dff01)))))))⟩,
⟨(b 161
(b 103
(b 187
(b 201
(k 0x912a575124e337c7929a89a72449c67283ad0c81224856aa5ac333445946d10af614811b5c64499259996688f72cda6669beb51a66aa229c96a54a0a898a2d9)
(b 179
(k 0x1b26130d6d)
(k 0xb6ad4df2a4d322440b64cd414d1050edaf75a9b24c586498fa549a266a0b693547f99abc85dcace1a4996b3a9e3124b10d4d53c854e6623660b27040ad5c69c9223dd0b6a9be989a266a3295)))
(b 142
(b 193
(k 0x2b2e35050b15534987133b444cca4990276cf438d6aaa9023495259ca56c9a3310516ca069e9524c9a305)
(b 199
(k 0x61a2cb70e9719b28294e7318698a0a6ca329ea3c18586688aacedb24cc4c4c986df)
(k 0x1134142963282a92237555253d4ce26d34c45766257632baa9249e0a4ed670e7332b31189b648993d3554352491ba63e27ac36fa630b)))
(b 162
(b 193
(k 0x11341437e765093274976668fb6952c52a9271a7a89a327699b5727aacace4ca3282c44505b68990261a7a196625f93230c6d2660ad9)
(k 0x82a26d946438d19415b33d20e61a7a8ea570b4c42275995a6283c545b6ea8a9be9e9a64c84f5fe8cc7d234551d525d2838a5c7c7d4151144d3d37db339))
(b 192
(b 199
(k 0xe33a4d136cbb37cd91113b9163583bb249329ce63e9b2c3)
(k 0x938aab4ebab6c4d194c4556265b861c4ced464cd3feb31518604b89b0e92a3982223859ea630b226ac942baa7a59d3d52432b0e220eed36c8e530d3136e672d))
(b 167
(k 0x113464c15654d5b5555251f27b0b4153120a9e88fa26c323ee919a62688cb64ce459e668ca629ea0a287115d8b52855765cb515)
(k 0x1194b51f4e444e22509b25a91e9708b5a926bb0d5859c699a269c96a5d8b56988f66a0acb14144e7a14b4b504ed44e324b4d998889b0d2d4651541d31366921da98a272d366cedf))))))
(b 110
(b 81
(b 142
(k 0x61c4d05464c108cced3d4ad318998244b64296265498644c844acd389a327f9da74cb515)
(k 0x24273a3c5f22437db22368f4852d1a5a660d9c5391296869c845b36c954b4ef2b07750982669122a487484732242ba3da6cb0c14491e5388f284a796a2a0a96ca8ad3284df454eef7))
(b 114
(k 0x2562fb7ccd3645322495)
(b 213
(b 142
(k 0x236d31f52d3040fd0b1432d225a647d2d1f4896c9ccd508d95da66ca5a8f0a5899da6092adf)
(k 0x10f3fd0b0776f98208f2d4cd1b37da7670ee5394285962669122ae772250b699832b0a16f91e4a9ca668df60912cb))
(k 0x4aabcc112a8929c990771e4896993274a84699be12a472849929c897b8284ca44c4dc2d9))))
(b 117
(b 193
(b 92
(k 0x89a84df22498a26b5414585b68996782b4c4c5ee528fa69a0aa4b6450ed282a2721)
(k 0x1b69534c519c27bac3131c25acc4489b24a8fb050d944db6909c62d4e3366621a6a32860a8103ec4e564aa626fa0a65869c4c71a0aa11f4bb29c8970d5411ea3699c2d1))
(b 175
(k 0xa3cf5433dc2d546459272b095b4ca12ee263065dc7c6b3fd1e609cb551498fa6290a8e829ee8d8a0ad4df24e86182df1cc1f5d688ad65697)
(b 187
(k 0x1a65096a5da8c9524cb329c51976d10ed5aab242a0a509a6282d338ceb448b3cf4eb415318d89537dce0c6b544d2b2cc773147b24d7697)
(b 181
(k 0xb5304ff131959fe7bb6c4abb4111ac97763959128da6313)
(b 199
(k 0xbb194df1f4ff22482849dd51b2ee26d3077899125d8ca72a8421f1b89a62829ced9)
(k 0x3a4e35050f3b5052821c32746e0a7f96a5a51b51d234ad3d4cc28eaa59d2b48e665d9277589b4c385c6ba9b68783ba2363225270a370c6e26d9))))))
(b 96
(b 76
(k 0x284b537d0b3a4d536ccb0b649952658d216aa3358732d52e0e6e923ca937eaad329c16cb528c737ba1e0d64b9cdc2589bed9)
(k 0x58ccb5939c14db2739be479a65399642dc295089b8489b19ca479be44c8f7399610570a56d332cff37e5b33))
(b 89
(b 127
(k 0x2931f5549da669ca5b19034d268a5494705112578ee5a9525d88f458c54b8a9498cd504ed44d1b4153951cf4386963c92644a921465dd256b21)
(b 187
(k 0x2d4bb11250976669528a9ca40812f697bcb48946c15d2ebb5ab8c23d76d516a254b55791e4294a4996650962df)
(k 0x9598a70c2c5d9be669453360a899b674a84525ee6fa7a95a3270a1e74a26b545442dee8793d41dbe74a0ac1)))
(b 173
(k 0x1aa87aecd9284cd090b556a50982cb21666a5a242bb4b5c668921415414c5196cbdc2ae97859b24a87adf)
(k 0x354a908f658811dcbb2ccd53b4eb335465397e6fad412db2b4c9551912116eb23c97525052cc935d97ed114e54992478d30b596b852b44d3947ce75196647d1164d672a52ed9)))))))
(b 167
(b 173
(b 143
(k 0x4b44b672a1090abe721955796902ab45498888cc4145659667a75a56a26683ae86aba9e4ae552790942b51d250aba5455e648e25292175a1e2d502c1)
(b 125
(k 0x9092eb530c0fa4aa2d7659982df)
(k 0xda81acad425aed5a9429095160a728a8ca55a46d50ab96aa285a2a4a9276085456af79184aad42ed9aab1f50b16a8f992c128546e931c558a1304ab0aba7982ab9cd96df)))
(b 117
(b 193
(k 0x3e94a9931cd536ce3344d31425d931559a66898e828cc315d275b2408273699764498e44c6b1d289a5cdb254c75a898a64d555a0b5109671834d0b5144c89a55d25598e829a26aa4281)
(b 153
(k 0x14514189a7b0b39d332242d53d4b9a321)
(b 137
(k 0x12342c25d9685ad450616c134489847b2c8b07389a15179e9d2ab)
(k 0x1513ca156a89cf416a89a065610513214552ee7adb182d52a29ca2a266ed5156a8fc3cd1051956b530499c3d6d534d5a88609ab3d2ed4d43e7212b5dad68a35616e9))))
(b 103
(b 149
(k 0x20b4b44c416babaa966fce519102bac542a2a5b39595b54940966159d0a05815c59144d51329332d060c46ba1ef1f49cdf4cea21ab1f34460abc8937e721848137e2a2a27544d333b65b3d)
(k 0xa532a8da254a2b2d284813b49192352d3268a2a132b7384cb2a4d50cb8ac0cb52cc85a2a5ac4c2d516d12067adf))
(b 110
(k 0x99224c135428b213ca5a2562a4c896a5465304aab4c81ba896a847d304d389b7c12b40b4d468a9128598212d40b4cc15451542e26e9)
(b 96
(b 107
k0
(b 137
(k 0x32e46d34851527b0b304299c24a8bf5a9ce3ba265391751)
(k 0x5451676871a5daa649c2b508960885b5447d2e468f35131d6aeb1c260a165091e44a5a05aa3ec1298ee9723c71a263b91e3e92a699126ab86a2e9)))
(k 0xb5a8b7cd3224ed38c1e48944eaaba8919e4a35a8c12ec8924da2eb))))))
(b 171
(b 133
(b 142
(k 0x8d956e90b7509d6589c6559a28ec7c575d2878b9ccd1b51e7a49d2f4cdd71307d548ab15513156a52a5c6639a32d)
(k 0xb1051b0cb71dc8d2c6ce0c3b3b8ca927ca8c4d2f0f16e4b98658c5c879560b7a2c7c8144dd290a3a14ab69b425d574196bdcd3))
(b 149
(k 0x9942d86a10c3524f79caad0f23e8ba924899a8987327457556cd30c28622aec4dc22ab1347d3941e1ec1)
(k 0x9da451361b4c25a9d688a2a4297474af509c241c2bdee709872d284a544d56e3304034687215da44c343d2a3e92d30d21474992a52944d075083daecc344d82eb)))
(b 162
(b 153
(b 187
(k 0x5893a68b647d334a10d189a0e71922c142c2a682688651b72d5a53d13e4b8b261d45c62a296b8e26b5097489aa3a9b68998656cbf18cc14acb312a7b24da2bb)
(b 175
(k 0x12adf564c34f447e0ebb089c55be83b044ac6b6191328e5e8f97ea5a0eb5)
(k 0x5456ac136cd90e3609b3193345058228f2b2a32f53e265d99b154a46ca82719760e197ad4a8a469daaeada5661b647d2ee269499b2d)))
(b 149
(b 193
(b 179
(k 0xb3a068f6948d594acab4e5115454555c58dc288aceabcf487aaeb38d9ad9432f)
(k 0x2ac95abb8cdb43ca1474d30b5709426ca3a8acc46ca5e489c2132a3245a6539765b832a8c5b1e4df265571909f698fa4b8ee4494e4a9425d93d46556ed))
(b 181
(k 0x6faacc13b4912dd0714f8396e989bea4b3427aab9196f13)
(k 0x1314746ca3aa6c655d0bab667ab4aa3132628f9da8e8df41c912dcbb8c99a94891a7d2f0775ab0cb789d150f09eb050f7181952b1f4c49d224cd2ee3294858e5ea8a7cc32ec4467aab2de2739)))
(b 155
(b 181
(k 0x40a8d56c33352d096add3d7092d48c2f8d6b355b7cbb)
(b 173
(k 0x40a8d76d530cab066cb545484c3304995a5462d3214c42a34948495286db2d71ad4bd)
(k 0x90dd4ee1315ac855644b0c176c32f5a6282b544e42091a0ad65b0f42c122b5a2a26918297195aa7a3caad4527e5adf)))
(b 173
(b 115
(k 0x29240d452951539284bb58531149a89769ccf50f)
(k 0xe528428b1f476a28caaeaead427a95a8b64194ab25561336da0b505d2b495b53d584c3334a1abcb4149a1ad6eea7adeab84b502b530d0f366d2159a4d5d5b5851d53d1943d2b21))
(k 0x182bb5148f5d4153416c9772d)))))
(b 170
(k 0xc32ec205866ccb43865a8c8df386162933d10fa0a272d37d2b3042d65e70c2d2237ccb4ac8a98289a1694b853e4ace34b5414549543c4ae16609126c9761c2b1cad0f55d2f96a371361bacab)
(b 153
(b 187
(k 0x6fc3d432d51f11cc3053b7dcea896a61cad2d334244e35098658c5c226b566b2c14748a4c8f22d27b9b462ae3a9ec8b24e561264f17cd12fc8f18c4ba1986bb)
(k 0x454cd38cbb41c4ad626597696c646fa5a6597713))
(b 149
(k 0x10f6996cc342c147196998685cad150b56d9a6859871741c24e2e558ab24e5659a1e47896c3d8683aec52e5a8aa7a8e896c3dda66a16156a52dc9f19a930a35b93e48a168ad2632e1)
(k 0x9512d5098a8982c51f4944db26084853a96dcd770f1154856a89a16a2a7a2d51d6a95e5e8894b4c30b330d764893e96ad4934561e668aaa8f212c52f22a96aaa5a932910bbaab0c96a2a59aadbeed)))))))),
(b 175
(b 137
(b 123
(b 169
(b 174
k0
(b 173
(k 0x40e87292a6a1a7ea4c7d1743519)
(k 0x12ba4a4a8ccbcfd47c92a7e619fa4c85d9ec7eacc9950851aadae26b1749cc308b7b9872b5252508372a2e4890f1f568a94d52524a549d4c3434245765b97a50a64286527dbf5274b)))
(b 161
(k 0x55bf469534349567e8c2a567b18554c64d32e44c5eefd525234b5848aa9a48a5a91a2286b0c54d193eec28da4693a1a525194fd5349d2307)
(k 0x3dd42b4a6b4b2b297a2a9ebed090fa97a7a5b8d25095652d3d48c5d111175e9228c91f7bc1c55a0e97aa64bcab699860fab741d7b23)))
(b 111
(k 0x11912b49d869896a55a1a8c9a6f540d3d262a59ee4896eacac21270d8c845d1c93444a3245039ebc45ea622a2ab1f53d30c914294b4e4bd58bf498a1a9e8609f6327e849bd4c11f559544a37b97b07)
(b 117
(k 0x4050a98bd4e94bd03435232c295a96505fa55a1a15a28a62b0d2c633f50980ac49941d3d)
(b 173
k0
(b 93
(k 0x10f42956789fa84a46b3)
(k 0x89599ea27d824892a4e96a69d2d25060c64ab425666ba353d12f98a4672880a4c9b1ec8d28e8f92948d1735e96c18adc049123498a2a8f9a65eb31ae7da562468bacca1a5a7d62fd))))))
(b 149
(b 165
(k 0x5ea7e829aa0ed72e4a12ece12acc35442cd312e4c33a854ea295cbcf545d2342b4c32e5ea5a0e4697610b5361a6a54ca14c52b10697aa661c8d09315a6a5)
(b 109
(k 0x4c602a531cf1554295966b91a6993e9799eb905ca8d0a4e95677aa24ab0ceb)
(b 95
(k 0x5caaefb3c43060e52b54d3405253ac28d0a3ed0160a469a94ac3)
(k 0x284d741c3d54ac33850d0b730dde91a1a97b4d3531c14ac78082aca170a969faa6a491a6bae4256a51f485aaa029f982c37ac7cf1))))
(b 153
(b 123
(b 173
(k 0x14381a3ed73850149ca1a031743449dea8688fa4f4351a2ef7)
(b 161
(k 0xcf14e4a91a54942f72c4a5052e0c9346e5686b0cd7)
(k 0x14109ea832b45d7a86c0d233dc61a82c1ab22568310d3ac04b73f65e67ac419e8d5e88ba0695a0ccf50aba5b85b28dee52cfd4055740c1edeecf3956329)))
(b 107
(b 144
(k 0x11f2062c2acc5d094ae0227d9f2918667a3294a1af5)
(b 109
(k 0x833ac347d234d71ac1ae2e3ea469f3d41f53e5194ec303aa9506cf)
(k 0x1172a65654b959ae78a128da468bca4c308ba0e527a96e67852d4aa1ca5410bd4fc8eb26191517a8ba867099ea99e28d99729978ec585417e83ebf5253c6b252a9a52493295869d)))
(b 119
(k 0x10145d0d3943f8f745c757e852d14753c6072f48ca3a068685ebf6460a58ba46fd40cb5436969f0f77eb3c3f6367ba46868d73de3f07)
(k 0x94a95410f25099610a7d29586f53c4bb5443c4ea8b9ee3dd4a50c1c1867d7a97a869469180a59fb0d0665bd4f17283de9250a07072f54748d3ac1))))
(b 157
(k 0x10d3be0eab9ae5cb05412c4d307ab5e2280a626a87534d628392a67ad44e93e6392624d624d858ca5a6e51234298e25f2913e6ac8cc3455625e972fd)
(b 127
(k 0x27c792250f095215725b8ea59b0d190a548d064282e54685619365896eb5091a7d51428552ad4a58bf44ad6eaba8a5a94229295c8cb906b5ca6a50923286aa9fa44d7a5849accb7212a328586cd)
(k 0xe53f4b530c08b5598586a5061ae4e58fb044d99e1264dd2dca2dcab33d6ab1052a466a589729f89aa34796b8235231507951ae4d72c5eecd))))))
(b 183
(b 123
(b 149
(b 162
(b 176
(k 0x1268314555522a322d2929c88a8aa697a9c92f8aa96b708b9692691a2aab)
(k 0x67ca451a5e41a965b84d62283a7e494bd3b1d7067714b88a2a2472983a2c19f2f28c8b7d841ab4b33f6969da474714583a22979f6146d74fd232ce965d4ad524a74d54b48d9f1f))
(b 169
(k 0x5c54924c1b55eb894ae12cc45eda1df41a48a259b5c1fe2e51a561273f29522a4b4c2b522598246d2bb2f65e3f88faf52783b7cf5)
(k 0x84dfdbe9bd15571354356ea5a22959aef533ce1049b3e2a83a66b39a68b89ea4d071475ba4a5193359c54ab70bec7093351e2e9aa464bcab41daefd)))
(b 161
(b 127
(k 0x88a8c9b5d5674048314999a7e598acc26227ba02b6adcfd)
(k 0xcf22a9faed0705bcae2a91a7e80bdcd7101599726095a7e854d34fd45456a972529501265564054b305115644364aa5ab254a7e80da5153f56e0a5aec9c609564cc060edf))
(k 0x2065bd2c14b338b9f691aacbd4a5150bd8aa5255cbc4a4bda2c1c4ce2e7d9de9da060b74fe2f474954128eb2ca503a5a2a17ad74fd25167153f53122a92da65e4fd2f4253b2128ac9d1783c053d)))
(b 115
(b 137
(k 0x9127c27d073e922b90ab84906a505cc34917b8d72cc7d27d612b45d1d48183bc41f68490a815992f6ba0e564bd1a4830acaf46941936d7529e301)
(b 153
(b 95
(k 0x1274f4bd2dcf11175e9ae879c2589e29f11f91a1a7d886a2c9f1f4c778a06809bb07)
(k 0x41d0131d3508aaf5ee4298e5488bb1cb180a125ad3f7a85295a5393e7aa0c35cda879c25da2cb72a4a383c7d0302a4bd81b2cc74353e5b9e2e5))
(k 0xad039a7d7ad72acb928cb71157b94a6bb54b10d76ab948390d41c9f4053a7a8435235bb5501445caf1)))
(b 127
(b 161
(k 0xb92942c56a86a22246b17ea021731f234a90a5a08d25cad4af3f6b29f075a09fa0b593ba469184fd5296257aac57909445698fa1e2e5be2c5fa5aa02b7)
(b 157
(k 0x13eb943d47272aba22acc3494a2e9aa46247334a562fd058b96529da82b29ba9ea8e7798b01)
(b 149
(k 0x13b059a066210aa32dc915cc342dca35c96662bec9d424989660fe97ad4a3072ab3145da454b011174287f529065b8b752d2f98a46fd)
(k 0x4c4a51a52f2dc1c2ab528fa5bae4c513e0b13a9329313255a15664c41a4fd5896a9f10aab2454a62c053d))))
(b 157
(k 0x91c35015051110d729aa5c96a57c1cb10a5a52b18b9225582ce2f419999e6e9defd)
(b 153
(b 173
(k 0x1ca7ea94954f427e77510e152a024aa8298c7d0d)
(k 0x81accc52b449c049b3f45283668f3d43606a28a5accb540c9d2c6027ea0c2b31f8092b81a468491a86841c050d48dee1527ec04811ace52d5629f1015295e5a9ca84895ca5facf))
(k 0x474ca46ae283b5ca513e3f9965698a4dafe67ac48b9f61c2af09f384ca65976a580a469a8bb525234d5fa2470760c3855a53c7c52d1d350b996c343590646a6a5464667a7deee9))))))
(b 127
(b 161
(k 0x11f0a4d2d7292c4414b2da4c25032966fb0252a930f2a2589562970352bf4749fa1eeb940449493b3977093f56ecd)
(b 157
(b 195
(k 0x5ca2e529dc44247172c52999a96aba8a3ea5e0ab8bb44df0accced2559631d88bf492972166832acb11f4a97e93a48986106b3244bb32458a7cc35ac0c879867b83bd664fc0d2988a4f01)
(k 0x495034f561133010b14fa930f099ac62e87a02fd))
(b 165
(b 195
(b 149
(k 0xc35494a32a7296c7c30e569ea6aa9acf0946c1ad339e96f171862996e9a8d23f8bb97851b0c9f2ce7b11)
(k 0xd2b10938091744503404a541acca3314b9085348fe10a715c8d64ea7a548aa9fc6b1c5629f1116697250a02b702094a70da63607f8bd653d99a96167234947f21ca58888ed2e02ab))
(k 0xab5cd450111740556a510955a46cd0b927d0124cab588b92ad014252f5293212359c6cb747c9ca66a2a7b094059adf))
(b 169
(b 105
k0
(b 137
(k 0x1332f1255b8eacd5849f13e4080eab186cbcab28d0923e0912a4d36786a5eb766841c351f564888b124e1a6896a8fcbd1d4252908b59aad4a106a523a86a4e94a128faccc52d53331)
(k 0xb7275092aca516a8f92226b1112b8885f5232b5265b0d0a932891195474293a9ac7d8617684a3e912cc28e1a8fb0c86a229aa8299a8e94add9b31)))
k0))))
(b 161
(b 173
(k 0x294c16b8f2d528448cb93e94a2bc8b2dcb9305aaf71fabaac20fabb3054a928ab2654530602df)
(k 0x404256b73d972bb4fcab284a59567ea4633d4b276b788bdc24b5988899425334ad2346d155ba067eb7cd7))
(b 153
(b 173
(k 0x13b011e5451458186d47e0291b5ccf02067b7ecd6362ee02939928696e91b841b5167da769796e8687ea0cb7384af91886a474549ca151a02f7)
(b 169
(k 0x45d6e9ea0c3a99e095b2cd56e51b841e97a428fa3a99ebb17d5a506b287e924891a42249e7d5b8b767ac4d7)
(k 0x7ba5f0d1eecf275092d267a0617b03709ae7b8e10b167a86a3a6e91bdcbb35e2a0bd50cf52d4bd154ce2efd)))
(b 149
(b 169
(k 0x2ad46c2a8e84a2e652d6709767ba8f4929283956b69fa978fedf11156a1a8fa2a849af35)
(k 0xbac448692747c1b5729fa628ad6488a1a4aa4ea315a458b951967237bc1d174245151b59d0983870add2333e2efd))
(b 165
(k 0x55d1b4cd4326cab40d4b47c5157aa8a67174bc3dd7a55a57150bd50a467baa217b393dc54eb6a52e68b071665bacea19ee9da6681a2e97a2b01)
(k 0x131615614254b26410f1f4995a4c4ad4ca2a5a5314d4ad494b4c56560d2b3d94654e47b39612b709998898c7ec28185bced354c50d494e540e1307))))))))⟩⟩,
⟨⟨(b 206
(b 46
(b 174
(k 0x18aaf2d4c10b1629da38d825da0226ac569b0c14b1b3ad8a44d8259846d86972948f35cd35abcc16a654b996478cb969432fd3b54c7b32d76cf030cb661499921bd96ab)
(b 184
(b 97
(k 0x1033e50f27a87c8426efd4f487699b67c99a75c4c324b7699da58986669a2719b705)
(k 0x1f2f1484e1079b154a7c966d93347d121455c67699a7ca32b50b54b94a489766584898658a3cb725c5ba958a1fa43abc89acd26d31f2b4a42629966c9c2828d938526ab))
(b 170
(k 0xb9c867e8cbec8c976659074b34c8a9966f9a6509ae78d0ca894a7c862cb5b6669a655867a96c52b4938c869aa4ab2b438d6a97284a5326432b)
(b 188
(k 0xf316e679e64999a14ae1698b5385571352c3cd4a679625096a15a6f2bca12cd824848f24c4391eb733da70f)
(b 164
(k 0x20a89976559fa8cc84186ad2a543295063dc9cb74fc14ac58c9a6559421c69124c5da845f92641aae2a15693314832dcc334c1fd76559a696a86272b)
(k 0x5ba149352d2728450c15370c99d86da5caf2acb71d69395967133f50f))))))
(b 66
(b 174
(b 124
(k 0x1150cb30e56879a751032b2cd32d097959969a9a73f196a9a76bb)
(k 0x1a65a9831b08f6598a236a535db2236cb60a026f8a9a5aa325c9369bccbb0db8aa7647a46b49a65d8d922ac134ccd416361b7354065ac3))
(b 184
(k 0x96b8d0f44d052c4cd2a2909068aa0ac1017e26af2a58a41926d312144da65894a769e66d9e28ac74305217297669a7696a26f9)
(b 188
(k 0x6cb6cc1464e33e4ed3f4365b65896a1b7756099b13)
(b 170
(k 0x2d67f2b0b19598679a864ada71d335050eb5a9b2609a67cc64525aa7d987150bbad96a529826984bb3ca73c4d32ee5721)
(k 0x46424e42a8af6b78f333e2a2b49329e7f133f54b1139093f544f915a5d94649c4d2d0cd679c6419f31529e56fb)))))
(b 56
(b 82
(k 0x56a42829768cbec304bb8992d3eca78a9ce69a332b52c6099a5296269858c74a1a1c0c79a1e719f2669a723052c4d825a9a62d4d38e852aecb129cd37c844d9a5934cdb455431b)
(b 90
(k 0x23db656b0cb7384b10b16db1446d6295a068491e7bb4ccd16222a849f4a1668b72851b1d5b652da6bb)
(b 110
(k 0x87a7e959c237c8ca706597d0e5085f256bb3d8a150c87479c31b0a596811ed39ab2e3691853b165637a7e1b6669ec8f34d7709)
(k 0x1ed764388ad0d271ed1b25a8dc24d7478871acd72364b0cd4ecb0d35483255ae334d86439320a89ed86ad2ec7da9db60cb79a1cad29cbb34c479ed4ac51823e9424399e5a9323f91a5d94abf))))
(b 174
(b 184
(k 0x5fb04d31196faac932cc1b6c1a09a691ab2aaa5a82b0c628d644a5a539564ecdf4b5b24ed82f3)
(b 112
(k 0x1753e5510a0b6e6b2d0b79a833602b6adccf49af64d56751cec529f2609566d86d99ef94a4a355d1334cad53)
(k 0x16aa3a896e30d3f628d650dec14a895b9266297c4fe566ba5a4fd2d61a9c34e6a44ada16a891972d95a1e2dc939fb3c1bd469fa56679266594eab)))
(b 184
(b 108
(k 0x284bf07b5d8a635a8cc1384ab1c25d95693)
(b 97
(k 0x93334e309369a2a82aac556260d33d3260ac3)
(k 0x5392ec11d4a5224bb3342458a49946d32d429d4a5a852b15a65899a82872c3d828abcc3f62649aac9082bb14b52eda66d9e28a9571d182a59564ad534f4d546642f9)))
(b 170
(k 0x22acb679866b9e34323b4b56c33d516295a5194e5d9f23152d2ee332b02eda65295c7b394a79586b599cf21)
(b 188
(k 0xed16a43b3e6292612666bdd9f5395a598a717ce15b87b5b59f1352c49890aa4934494e6796a36de2305210b569982f3126cf30ea30f)
(b 164
(k 0x5db0e89aa655c8460d461f95a3da972733cb74fc28d6a669825095610ec51512acbbbda8c6b33c66a4e261767b3146b4844739c930cd49b3e2b2b)
(k 0x1e68ca432b52c56e430554d370ab9d8a71ec5b324cf21c974fcad1b6679a69395967133f50f)))))))))
(b 216
(b 46
(b 174
(b 124
(k 0x15621a4c7b57ccb49cbf)
(k 0x11d07244c32acb32fc93112499422b4935599a4d865acda67cc6c3dabe9fa860b69b3863693852957073cd2d30d9691a3c5aa92619b633a0e4a4b534d014b493798cb24d56bb))
(b 184
(k 0x55a948926cbb2d4b138ccd17647a266596e64b4c5b9265f992698b536536751568994a669fab309b699065d956f91b66999a5aa261a71340e56155b3b4dfa1fb134a4ab3b4cd40d92a1)
(b 188
(k 0x449faf324211f5f4dd2738e7a5289bb4dfb0f1fa5ba6e93c4c19b3520e42479f28aa9652c0c2accd9e849aadaa529fb07)
(k 0x27f131fa838ab89c84b31ee50a1e7e9f28098f33ce73dcbb32cb789abf2b50c16d1f27034e7f2b8783fdaaab8aa0a7c94b2ec335ce4494a69cfcfd13da59a72b3c64303))))
(b 103
k0
(b 66
(b 174
(k 0x69c6c1b2e330596182e370866d0ced5dc1d2d0c191a024ae7e4ae2a3865a13566c552d5d9a616b654b496b4cdf8dbcc4064a47a5a2a2e336d0534d2d8da2691b0c25a8f659765f95a69926cf)
(b 184
(k 0x32db2a5334484f381a0a89b042951e4d926d316a6c853b5cad609c640da6754542d67a7896282a1e5da0ef9)
(b 188
(k 0x39c60a427c9e2364e52d4c137ea30f4b44854f799864199f1319a71852b8ccd1f24db04eda7a6f07182669ce7c9da6d851ad49b304a720de62beb1d3d9f15)
(k 0x4842becf43cf934df67f8cf3dccb28cf989cad0541c2925acfd1587a867c866b9c7f4aca5304214afa59ce5395b3d3c64303))))
(b 174
(b 112
(k 0xed4b4d35450318f79a0a76c6d533e496a82899da7ccad27)
(k 0x196cf11cc529d013e4d314e4991e5313f478fe35926650735388e479268908f659c25398a50a0a6d85ba4cb3699f31b02d5e751245a66f9c29b))
(b 184
(b 97
(k 0x89cf4a52dcc320e82a1ee30ed44d86db3f45991e41936d3)
(k 0x1b2a533433513289aa52b04fd19a529b67e87ea9493698cc539765a99a29cad2dd82719a67504db0466699c265976b30d390a0e304db34e7af9))
(b 188
(k 0x19a9b39c3fe4e26e4278a4a37cc134d491e6b5266a30f4b44869e93986679a653d6f13242969f26099a4d9e3070d97996e679866d859bcd321634933cb76a9fb15)
(k 0x10711e6294f21224db26ca897e499365396e5dabe0b1a4a425098641bde2b2b50c56c9c494f15161e36e2a7c873cf54f4dcfd354c91a63fcaca53c64303)))))))
(b 188
k0
(b 190
k0
(b 226
(b 103
k0
(b 66
(b 184
(k 0x60b5c81946d332c35d9a7c9c7071ae6596a35db2969be25b0969bcc09784ad5c66d90960a0a899e228da6c30b571962668cd4150344d8220ac53f57732d13535034fda721)
(b 178
(k 0xff0e1719a6769fe54d5f9099f4353d3716592a42242d37e851b5cc523e934b19e4998a4da065185aa8c972eca761cac14b4f4795a5f92e489214dd434ad3676926414245a73d36d4b525473b)
(b 200
k0
(b 192
(k 0x2be7bb3cf34755328c62b5e6594e51c4c799c66d8d32d49b29cf133e43030bb9f98653a0248a5a1635f2ecd340d9f09)
(k 0x2272109b90a627d8e330ccf41c67c54c1a1c0d530f35262a51a7aa894933e5238ccf969cb09)))))
(b 184
(k 0x10f5324c4326c486a6a19ae95888cad0926c4dd0cb78f0bb499ae69937770c136e6a5287eb14b369c0c2958a539663b4e3414db509a6cb29e1430916d2132e861a7099f826f070944c7b66e56b7)
(b 192
(k 0xc55697636d3669a446732c9329c5295a4994e4d89b2ecd329e12f30d63d8c52ed2653abe65b0c5da260935dbfcc544d5f8894e8e84b66a5aaee12b7)
(b 178
(k 0x5d97e4d5254b51d4255f5b9af431367096e7f9ee5d8fd335274b)
(k 0xc182c851d29e9890e949f606db0e2acb26c9696b1da1c0cb754c524e33ce6a33d032de3a9e85baeccf38652284c334ce1969cb09))))))
(b 184
(b 174
(k 0x3cdc68cad476b64db24a669196f8e19d9cac13e466a765a986d3)
(k 0x1765698a8ec44eb3e426d8249a3a6293b7cd9d1510f6098ab496990a2a789a61a6c58ecdc68e327ca7a95a3a69a861cabf2ecd329c93819973f))
(b 192
(b 124
(k 0x15e93314cb2b4bb57c36e225899b1519a889a67ca2b09109719da6d883669a69da273f)
(b 112
(k 0x222a320d03465151019fbccf90cd3a986609e6529d721)
(k 0x21351518fe43ad4c12b481a0c4454643b141a71190903799b69b0ad889368ca2b6316a4d95a6098b4b0e381a268aa126dabe88890b8cff4551344586a7)))
(b 178
(k 0x1254644972ea7b348ebf53739cdf08cad6ca7fa4228d193fdfb4344c30d467ea0a27af7426ee30ca9a87219b86ba6cbf2b69f3b)
(k 0x82a272141c90860c64499f72134d734967e7ca2a075d467f193e427eb15456b1d0e3679f3153c687034ec8a870c54c33e4d333e7630ca8a6a9499b4313667cee7f09))))))))),
(b 115
(b 196
(b 157
(k 0x72a92d540c135a4b54af30d57394e99ea56aa9be76a4a2b36536caf37e32ff3ad0f44cf3)
(b 202
(k 0x7db251343ced1b2f33551910f494f33acd55e9124b9da8c9c6f91f245d1347db26f85ec4d294d4df6d884a7a87c5d2b212cb71a330113261a1e8c81b4af9ea330130db6768c3465016f901465aaff)
(b 220
(b 167
(k 0x9ec0444841c051926d6adb0975a992e93b48ca4a6da0261a56df1175b916518a34b9ae564b148d3524ea340d06d5)
(k 0x35d36f937cfb38d193a4ed3cc4b9139593665879ad49d44cdf8b889c5cdf47daf01))
(k 0x79c5ccb3a4d737d030d5a49d2929e661bfc81a1e79a326f9da74865bacb135cd530cdf808c337c2d50137d12db3cc44a029ab54ed465ff75))))
(b 200
(b 174
(k 0x354e93ace130ccf26a6aa5289ab676962719d60a73523ccf61bccdf)
(b 163
(k 0x11916548dfe839cad556c27a88bc5fedb3b4e34c4e9494f33ac6aa925653533d7b95a6317)
(b 167
(k 0x1494044ba4ae93b51927a8fb7ca11324b9374ad1f939be37e32257115cd5f46602db292369b6ac9d2588326df594de2e5188f33e3e232891ee46d5)
(k 0x1176a9168fbcc36d1f30e26799c6658bd44ce32845099e45b6e2e6fa3301))))
(b 192
(b 124
(k 0xf338c30dc674a171f3e425d012a5b68c9f2246db749017197a75ad4ed044c05b675a164c9e67c9da5597a579e313)
(b 100
(k 0x8ca02d5026b3d565fe74b6cda2883ce2e835ead4ed0e93fc8b6d9e676c7c459c6748a895e7ca166d11141902bd6d93678c4c08b57c4dee8c97a3d889d560248c919368c9b47b7f9e2df)
(b 220
(b 167
(k 0x13d324e9524ed3c4f312e8f8ca44807e5345cf4f32dd5926d6adb07cd256a9185acdadb8fb54518afc65754f4c329936df)
(k 0x11303add2db2bca13b4c33c626f738d0f071bce2e0a1979868bb6cdf38e268c9da94c044d622b9aae978f71eedb3c626f9))
(b 179
(k 0x12e4595b399ae531fea8a1679a12759f2789ac5f5b67c9d28322e458e69b17537ceb7b98671a1630cdf524e33a5fe789e684875ba4db205f22f)
(k 0xe91f28090171a1230dda1b723354e345dfeb515948dfe78a12df)))))
(b 174
k0
(b 188
(b 162
(k 0xeb3ea9313464ab09fbae26f30af898c37f9427c97adb3c45aa3e4c89eb6d25524af3c54f89ba4a7828a34db3ac878985d4c73d2ac877f9075255f3fe32df)
(b 167
(k 0x1d33d1ecc33cc22cc24e8dad52d657a6e87c9c4f51a619d2ed01be7a6d35c7b6a95e1373d5647b6f9c719)
(k 0x5653d8ca6adf5043ae32f117a6dbccd944ce938d273b487844d96db106d55e90f8c9daf9)))
(b 186
(k 0xb1224545fecf29c38d1eab35c325c65399f3f03feb2db8c9866ca26509d220cc3719db63)
(b 190
(k 0x1af9729ccf44d3f14f6d9d24ea261d797465496fd8c6dac66fa927f99e0df6da3cff8c98773)
(k 0x67b6c9aa7a75a62929eec5871a3cf933cdfadc5d1953c1c701325193dced5a9d20dbafd8ca12cd5b42dbf2f))))))))
(b 135
(b 124
(b 107
(k 0x274466467da2e4b9ee3b5173dd01446569dad44ae0276a167fa7678b2c14e3e819ee7f840c7dce89a167888bbfced25c8bbdcf140d0b10f7fa028590c1bdf68f8b1cae2e81b9d6a83)
(b 109
(b 82
(k 0x1f280c5d03474e944c3a5f68ea26f706d7c9ee449ce1cf013e52d2851d4abfc1b65688a76ed)
(k 0x37bc4c3284232957f93a7182dbecf7769e43e4ff95a7681a5c3fc8d378f250861a2e6d2acb61ff133e52e8b))
(k 0x3ea74852551d204e906d3993b133b43e5574ece5549427692a89afcad10a789e6808852429d394997f844942ff13b01264ab38e26039aae567dc4ddac3)))
(b 109
(b 113
(k 0xd740cf73cd411598b9ee819f65fa16b12dc3ddf6ed12b50a2e6b89eab32b4cd3b41936f9)
(b 114
(b 162
(k 0x45c1dd0f234443fc87bdac6919d27686920cef2b)
(b 192
(k 0x6fbb5132c4e345cf33e5234448887c9b4ed20cee565117392eff)
(k 0x10cfb24640d114fdce9da027da4e7696c3fd3331a06ada4e9d9f62c4ff3ed014edaa6f0e79994f93a228c9da9da0c3ba5c58c899392e13390cf57b58e0317)))
(b 155
(k 0xbdccc8ea027d9ee990a39996e7babe318e635a2250913445013ed172b)
(k 0x219be738da4e86d89c050b3c4e313d3692e4ea0225a8ea4f13404aa7385b20c31154792652a3dc972dce70e78e9aa80a0d62ff))))
(b 103
(b 113
(k 0x749f7132c51748cf342c8f4cd1140c37daa76a262768fac429d8673c4e568cc0432e924f5423c9f6469aaf9)
(b 117
(k 0x11147cfb4cca12753b3ce56ed42c9737cd53c5030a37da2e819ca9d93a47dda0ed8eac653a672b2662701)
(k 0xe989abd033544ed1357c0413b2b7ba027da666a9ce095c85f6ed4cc0e795c85f70142dbebf)))
(b 133
(k 0x65af4879965f95e13b17276ed2571361c04142c38996273889cfce75e952f707744d9647a3e24aed44cb12fc44df2bd9f899a92c373bec9b)
(k 0x9261c04f33c4ff2a4af3e47da0689839c4ced3e57a4095a5796e47a3e47d86a1)))))
(b 143
(b 117
(b 155
(k 0x55ab699855b3cb5386768f923091338f9225399e70bed234450b2850f)
(k 0x55bfc0fb2d899fe7d8ca13b79c4d12859433540c89895a66ff0ff9da6713559f6708ff45d2b40cfb5ab24879e68f9627f8fb3fd6ae7))
(b 109
(k 0x40479824b3b8b9f6bf80a322567db54eb10275c5d0b649dab104abce0246832b242928164a3267ac4a12346d225aaff1122672d4ad9281936769f6e1)
(k 0x55bccb1010b4941899a748f65b24cf39d565b9c250847dfec919e47a3f0140d233ec9739c192cb559ce5392a379b29d589cad5)))
(b 133
(b 159
(b 155
(k 0x3f646c3055b2e7644caaa6a57cece747d3361c2445a56f7)
(k 0x1fabd276679ce7ba4683887be57a9d0cb5798691865abd593dd235e92226aa4b0cbd39c5ea2e65c8e0e950af488c35e92e214fd55a667387730c97186c9186bd2ad23116958927c966f739d3b13))
(b 155
(b 117
(b 103
(k 0x959bf55495315653d44c4fe7a898b544e56fb4452306f9192eae9062268b2fe5639946658da6bbf5071135f8e68f96a3487ed34a322c732be46f7)
(k 0x9dcfd2a5d39c1fb5f7da229196a9da0e84a35692227d9ce39dfa839665a6129d))
(b 165
(k 0x194b526c7d2852125619eafa8936b139c47cbd32dae5fa6e5996267851d7e8ecaca12b3232cd3122deeab)
(k 0xf75596319265134450941d0113a8082272555b2cb147df6256ab4fd2d47d5b48ccf7ba0eaf)))
(k 0xeb23d254c51926d132bc9495b4452b48cf7aca4297a32fd012cee32abd960cae120c8d64865234692057a9d)))
(b 129
(b 107
(b 159
(k 0x15667a669596a9a9cf093fc24e66a496a7f8ab4046526d359dc5c126bd7ea328796a9a9ff23)
(b 163
(k 0x41b24e133c9997a424cf3c6768f39c5e84ce9298d65215591a8c9ce919512ad0b39d9efd2f2b4a1675841b3e928c9497f817a8db6a028142c6f1b4ff4645349daf4e78b9f691d26b2b5)
(k 0x5ed66467dbf42671764a4e8ca46ff42501)))
(b 103
(k 0xbd1074ab0c65484d73c42257e648aa3292e818da49caf30d594050333cc942bfc45cda1499ea4aff64a464b99e659fa72891a4c05b47a4e9272a7692b5c9712372b2d7af9)
(k 0xb598851ad529474246c367a667c96abd4a9fef3)))
(b 137
(b 155
(k 0x9ea35214057e84966ab2d42adf684a1e14299aadfa80af4b716a3852a5890a809fa8481ce7afb48d0b40427aff91a56fd1019da57093dd56c3)
(k 0x2332111a92919235fabf255012d43de26a4a424a83f215139e941544e77ea02c30fd559ce8c9f6b1))
k0))))))⟩,
⟨(b 90
(b 124
(b 127
(b 161
(b 74
(k 0x256d13850b4fc8925c56e163ba0aa11111c4f7688f76c9424b8970ad0561912ab)
(b 206
(k 0x4fd0f384bb054996570b4144147687a16a5bdc4265697)
(k 0x4fc0c68fa1bdc572a699a76ad91e4f8aea597656c6321cbb27c7725c44ebaba90996a8a85854d74ee659583c8ec57214611dc256333b8bea90659da5f1e43)))
(k 0x11d43cc30c34295e8b8775492e3c8fe369fe425173650568bcc3f97a8e9b20daab3fe26226ab41521295a2fd24450a320a13fc4c75344cd7e81fe66a9226a1345fee9))
(b 162
(b 133
(k 0xf5879a26192edb0f530e1e63a8268a8e4692e8aa2ef33f4243074bd2d36873284977ac141cd563b8ca9f93a1513ba2f8f4bd4754d3f5ad2f13)
(b 149
(k 0xee951445330c9719498a2696a84226f54b5867091a50a2aab)
(b 153
(k 0x1faa141c895140e6a189a8ea0a0e8ea871502ae3e960a1668e78f51d2f21656285470c352bd473246870b)
(k 0xeeab010cc2ab254738595e42a328a99a19b15255210ab7aa3b0b79b54c7284112738aa1e8ea16222c35145068642a5b0b3441cd864b8f250c55eadb))))
(b 92
(k 0x30d171177e9e67accc875ace50fa55871aad197f97650cec44dfa8588cc3dea454749128ad450b7f9432b085e3dea8ba0e45d217e87aa2ec3194e18283b5dc63225ff43)
(b 112
(k 0xeb3eca3a86f5414f33f4d1156899c68394297a2ee7)
(k 0x3d5ce39e2ea102ba947719848de75103f431ec1ea7732b9e56055d457a6a8ab68bcc21ef373b8cdb3a50b3fe2ec34641fad53a4e3a89ea216a3bd4ff45c73a183fdaa731eb473f4ab45e32e1)))))
(b 103
(b 96
(k 0x4334cff1fa399fe1da7716ce76f9a72b1be5e9ce509a7170fd5e8b63a5da719a6e107d58ca61be7f30cd935547276f538cee2b8b69707d25cee5391e1427723ce6f7)
(b 76
(k 0x2444acfe7e9a2bb30ce145c37e7699922399ca0a3c4dbefd3b511424f73fe5697)
(b 46
(b 112
(k 0xfd6aa14812250723ca13446f9fa9103f5cf216a9a62f9425291e7f)
(k 0x1ce2fab439d5a8b97a958fedf2568b8fe2db4c1bf4b3a4d92fbdc1192b90d5aa19ee258e6e106fcbcd92fa769587e986734bcd90f543a8ee18d8734bd17414f5999ce97))
(b 74
(k 0x14299a5cbd30c1c2373d57a30d2ea714b6fa427fa7e2d97c8f02daf54ef7)
(k 0x1be972baec5f29c8f21c2b2f452e2e7b897d4c8b92d764798a7f2b41bf5b3e8e2438f717d5a689223f8a639c3d5ce958245be6138cc33468669e0d765b)))))
(b 127
(b 96
(k 0xdf739f4951c4892447307f7e8da619d237d226c87aa94914b87a9e4c3364e67707d619fa748e68f)
(k 0x284793648934425d125da44e91d27f8b3254bb1dc6523c812a5ea689da48b0c0eea99545f4fe8e264e6978a93d4d94b889b0cdf245766887e9f425d125f37cd14cc732ed66f3))
(b 133
(b 96
(k 0x895e92ef341414adf538ca4792f192266a8fa5692ee707394c778991e638e6f7)
(b 117
(k 0x20ebd79a568e9be63a426d9d62960a71d4441d055398e9f9626d9c7431dc1eaf353b9c2047353912478eef7)
(k 0x25c4b37c226973d6425e887ac4df8c897c4dce14e8914ce723c7736ce352dee751075390f12339c2459c4c5b415c2236c529c7745d434b82d89691a9c657b9cef3)))
(b 97
(k 0x7b94abb06faee0e669b6718df1beed3dcdb44ce390a72749d425dbe598fd3ad0537cf538d7691097719d25e9b67a839b15da73b0c16dbe4ba2e719c23997a9f)
(b 112
(k 0x1c70730cf515a4a90730cdb37d2f3ec542c4f5245aa639da4c8839f4916f9126d8f73b49761c2c48883b7cd53f4c3344db3e8689d468b0d2a1d4d5244c30f756b451321)
(k 0x2795af327c5b1cc8f1dc112cd58a0e41dbe6d816de6d56193e4b885a7c2561676b0c4551245c9544e1696a46f370a9c1d6160fb3f6192130cdf4b92a0fadf38dc2c5)))))))
(b 118
(b 92
(b 74
(b 167
(k 0x6f8fcc3324e933c3a502509ea679d73b0acba622bbd0d2b)
(k 0x15350d0930d0b385214acd307f6f9da30cdf43d214ce26489d6fd2c699ae690b1ea7874b5e860c1749b31ba98e99dc144451b53d3fc7ad6998698fa88e3ea667861aad214150733e76f5))
(b 62
(b 173
(k 0x295b250986a4a426fb069fc6c38dfe6c9d276a0b3b071855fe3fdbf43)
(k 0x7a9d27eaace3414db3ac285be5a9b6829d721364222e941547899da3253b1f5117a82b9f4b513d25a2b434b52b7fb0c51cc33663695aa694a3a7585accdfef3))
(b 194
(k 0xeb41c226d9529be619d62f491151759d269c4d332581f5bec33aca63fbf40aa1e1c31b3d850ba4d329a4305)
(k 0x67a1c4b37d0b43cfd3cd8f0ed6fa2a87a263acd94860a1a6df364c33adfa1e66199e1511c5720a559862b99e53156609866d823709958ec892eda66c92deb47))))
(b 84
(b 127
(k 0xfe817faacf32c50f364bd3ec91414489052959e2d896222e91cd053f556f5)
(k 0x28593051155882d632f53a50570a0ee32f53f35c2f47554ce1829ea79b64848c12acbe978f63cd7a3ccab52d2f525da3f5cedf))
(b 88
(k 0x4bd430d30ad1544d0b31b1e21ec342d05245432d850e0a6342e5e7f86cb252939b842a4db7a9fa6ca0e096bd1b4751fcff1cc9174b5c0dacf15922278fe3fd072d8ff52ccf35ce73f)
(b 100
(b 74
(k 0xc395af4ff1ed193b4a107b799fe7ab84839ea769fed7)
(k 0x12f0ab6f8ee979b27392c330738fdbe3b9d26c9865b030ddadf2d9b67499e3ccfd3a5052eccfa3870ba4df11d2b39ca92ee5e63256799c21e72b414bb979fe8399e7b))
(k 0x9b902df38d2f3ac30da650a5e15e76a44a16f9ecdb)))))
(b 74
(b 96
(b 200
(k 0xd37ec4c0eed788a7e849daf5484d53cd153ace30c1749a69fa3a7ea2aff)
(k 0x3f4fb13354e934d09444ed38cb5aaa8ca5a88b4af50f5445569681d35955e3d6b7fa529fd2c2a3137e889b64e382a2216b82a12adaac774b5ea9f844dfad33b4eb264e3454d53a5ff33))
(b 100
(k 0x3fc3b5be36882cbdd23a5fe6cd64096f71ee5713089b0d333e956a19b209743889fef50ab3ae267a9da858f72adfe9787b3dd4321ccd12d5abfde723)
(b 104
(k 0x897596b210d9a89da7a97a639bef3112799ee7ea0a858ee47b0c2a675bdc7e2b9e67ea1682b3c7e91938d057aa165e9ee7f9da1ddbe0c389a32f53dca5c1496bfdd2ab)
(k 0x2268797aa52bc910a6e3dea6ca267ea5e8ea76ab0f548a5e44ce33fc998ee7ba0af555887a95e61437a9d2718fd9e97))))
(b 194
(k 0x14375dac3ae16a29b2969d28aa1e5dbdcd1113245d271a3a969a21835175977051426c9a6364d342d623b522678465b2eb2ecd3899a2fd)
(b 182
(k 0xe309727dd26f9d6ff42c226d94f9866892267bf434dfa8aaa2a59c66f98650d3352db2f3)
(b 62
(k 0x89aedfb213dd0552c7e97676a0a6890247a867ba469d992c308cbad764786ac54fd30cdf3654e649a6f30779d91250a665391e9f)
(k 0x719ea7ea261a30544d3b4252342d86112b334c9511c7723c639aa6faede63fcbb3dd0b414e93f48725d9e43))))))),
(b 186
(b 169
(b 208
(b 167
(k 0x1265b2dc9f1cc9922c8391686a56a3)
(b 202
(k 0x5dbd54727c73106a6a0ea9a3ab709f248c6a6922a1ab28b)
(k 0xa6c3d3129a1429d22cb327c9ca7aadb88c52b53da4b843b836aed262d906599160e6572cc8b98d4c4bd47989315a539a6cac2b49f418569b4734992262953245163351d43d46d7)))
(b 173
(k 0x459c2ab093a1ad24ecfca3161b4cd49da7a286a34e9aa6094a4abfc369464884ee126a9b54a26b534f4e14fd3a54d3f384bb3552b49)
(b 213
(k 0x24ec1c24958cd9a9c241976869359789f9ceb3394f429acdc1a7b0b10a5a922499325db4c4c6a664a7a27cc94f4c51ce7e518a322d3d51d2f1ce56ab)
(k 0x4e5752ad2f4f55919a2ed3d564da15b3f558a4cbd7d1265698a50cd53b690585773538686a48771feaca92bb314c927e769989aa8b61959595145253ac1ad2accd6a711))))
(b 103
(b 86
(k 0xa6a8298a72f522a7d9eb2b0ad82a1629af5838df534f45f0833f5630bd3e568ee5393912b29d353b4755388bdc29c8354e2250982475074553d4ce46ff)
(b 98
(k 0x1438f1114f8ae276c924cbe53bdd334248883ba862a419b274a167a90b4ce3b2b)
(k 0x56a0a859fa62b843fc855993b444ff284fd4f89ec1cfb414ff1bcfd56a0c568ae528de62896298ce3b8be9993a2a7114fca14cd2b384e693)))
(b 81
(b 167
(k 0x27b3341c87a3a9a84aa8e0ea9c44504d315284304d22a93ac48b15256a509fa41dab69)
(k 0x2b3334fd41474f7151a5a7aaa9f6a09c688c3d35169989c64e9b26692a60a2b07424093a8d4d724ea2a1a7110f73856ab9b4a7afd5242230f5ca9274aa29aa2a718d209994e1f694569b05))
(b 202
(b 173
(k 0x20c932ecc52b45c9824c99a4a93ab716e0a69f608ee5d94ea29b28d8932ee868b)
(k 0x38d5516eacc24f708b2dc83b4aa23994e4f8ac8b36934d33515270f12608b60b34e17aa470b13d41a96133232c5355b829d3f2352d16ff))
(b 59
(b 167
(k 0x2b441d2a528f242d645395a09fa5a87116044fccd164cd6e62c8c276a295aae50982a5a0e0954cd45154ad4b888832151526460c1c95476d2a3)
(b 177
(k 0xa15155920a8aaea48d3308399a836b4aed3110fd51a46838db51)
(k 0xa4c44f74e5311ee8488eda5099c9a6a9bf4fb0a171a227a9c2247114f5ee4aa13151c24e9eea29a68e9c62eaf5a4a73051c24553d5345cd4428d7345555817ba9307)))
(b 213
(b 26
(k 0x92771b546991a4751157da1683a24369323a97242cb948d095296a8b27285972589ca5aa5439a0a85a86128a32b59a30576538256a9d64e6f53de2291)
(k 0x13998a22f51117ac3d0741419ac17aa3a9ea0e295c30b))
(b 82
(k 0x71c3cfd28305050c153b07149b4a46a0a7a83c2c4558250a662c48588a0e1a49552d3d4cd46ff)
(b 90
(k 0x29c6f4ad5752d0719a4e892a115a538e6338df1111548a72858e64eb84d9)
(k 0x16e4894e7319c632542ddea82a0e53a1e244fd41d767f9ec4ae220a1a59cc4ed224297deea4895224d717c6f14b888da2fa15fea3)))))))))
(b 176
(b 169
(b 192
(k 0x28373394ff4ed574bd0b524122cd51cf41dd6e538d62d8f649916222b722c9329d223989ed7d7355ca10a784942cd307494754769)
(k 0x293094cd154f46689da8c1b68349849068aa0a87c9c106b55593a28d117f9ca8783994f274469331))
(b 103
(k 0xb0c551d0b55562a8ecacf542466c142ceb57aa2a669ca83a0a7fcc4454e9409be729160f751c5463e4695bfce146d1d42ce3414e73d)
(b 213
(k 0x22ac12c4a52570b34c81216b50f78aa0ecd414df107789c2a49be87a0ab9)
(b 81
(k 0x914555948d2b47541544e322a4e9c73134d09524292b948a9a66c1427b23748d22d3495a9aaff)
(b 70
(k 0x87ae50b0a77aa0e919224fb953b3fca310b9e9e27fa7448e1e7b9e295a168a871ac4ff0b4bdd7295274d398ad505)
(k 0x70aaeb53fc28dfe27aff8a9eacd3c420cf7919eadf2467aa5687b94106913360a2e5314e5ea91895da495515ff49))))))
(b 181
(b 165
(b 103
(k 0x1ee851ee91a568b24c11723bda573d20c1856a42a724c90249942f140456516cf)
(k 0x15b2b489325096b6933cb1035a1575519322b3995040ab053888b24cb72cca12046a27c1d42da522b940499b0648888cc53978a5e918a0a4523678614e44ed23b4a72914067a9d))
(b 123
(b 201
(k 0x1354045995a538c6257331dd462ace35053545becb0a4e99a6e9aa56ff)
(k 0x155415311c27b9f67f88b60d3b48d5f4bcf742cff426576914653a1259856a650938d592c32b45c9c7b82031116a2d339588b84a0acf))
(b 109
(k 0x264ff1614ca0e9d565090959adee99a12ab38c4bd074e8fb4050955cc4399115550f2cd0951895bed234cd111ee5d89e2b99f434ed16b9)
(b 144
(k 0xb79fc25234ad0b43d111438393a9ca1695bdc88a5701)
(k 0x14701051a36d782ae46d38cff1472fa8684a6691850aba9ac152b3fe769d1f69c93a7ba16878ab4049d849fe43d594c56116987bed0b222f73fd722c27bbfc910b960aaa6c93a36556fb4267adf)))))
(b 171
(b 165
(k 0x2ac788999ccb12949da4662a9a6b1112256aa298870b02a2ab2aea4531545495c9ae69827b5b56b85571b)
(k 0xa6cbcf14d50742427b414894abe9d25ace316b9ca5e9183c6c27c809eea32ee4e176a320c8b4cd354062209178a8cbb2b6373b2121470914384a2c83939f6978e9426367aa16cd))
(b 196
(b 177
(k 0x10948c6724c2168213557bf6d29d0a0bf42524d4948cfb42aa2b916a7e8a3524b327d653962233926d30b3c4546d3a8258b022d32b7ea92b983f6976991bfce3)
(b 174
(k 0x15912374a722d2df9ebfc3076954d3b8889cded351a75328e4667bf555027ec36ba0a92a9895ded5388a7b01)
(k 0x3f4ff0406eab3a57314d5fe8e9ea13562da4b0ab2a4a8278aa2a2aeaff1415196295855da6b29da47317ec453d)))
(b 206
(b 175
(k 0x10995a5e93a36b512b7da7a84b7d23033e6b09284d75a65691a7acd)
(k 0x2a68d895a773f4e4df13955bf63b0923637c13d7ea16971b544f74252748d7207e9250b4b5053a3ddc68085193e3b976b5395a70f))
(b 161
(b 178
(k 0x9da8c932b52b10195a3a9baaaa49dd2748c4ed2b48d465b92641a7c4af2eb295612395c2d9a49dbe48d354adfa2d2fd524d32e6768b)
(b 184
(k 0x3360e95a6f614c4a89c65a9a70f2ac22d5698a6afd)
(k 0x27e33553525573ed3f859e2a6cad373dd394ed074c498a1e5c99a9da3a7d84fb84a328698a7683a2d0f84c9cfd0a8b960e3350752e168eaea9c9fb23)))
(b 184
(k 0x182e94ed25592acfb42d1d4242b60e6999a20f095597229307335394890afd)
(b 188
(k 0x1390ab7ea8a93946b5902ff4d4e1575511ff0f52d3f3c4669ca3f4cd52d27ad8a4a74e53053e9f8b95249d4fd393f49cb351707)
(k 0x139245be72cac28b593f5f70f404cd41d314ec52dbe15a4f9ca4ecee0e80a1f273064f9cea194142cff959be72aa687a627ea3b09))))))))))⟩⟩⟩,
⟨⟨⟨(b 159
(b 157
(b 137
(k 0x2153b512ac65464085a3afd564882ee7a752d5a275a6a62d042d5666283a8a2b6afd560bb22b4523155b7210895f96e49890abd8ab1)
(b 144
(k 0x364855842ae4662881404553fc9369880992ab2d4bf315a3410c530e82639b68c9d6b1035906d34d4d1919194d525545d68aa52c1)
(k 0xeabb2acd93ac651a2c10c1409566c98e6998611ec3325a249cec6484f58290a82bf087a0ceab36897a4f9a614190b44ff30428da25f8bf60badb6b5)))
(b 187
(b 135
(b 125
(k 0x830ee4b916518a51d4b341ad51f3348f1626f92eab39c20d123a83aad516558e240946478f6bb)
(k 0xb537cff10948dbe8f99a8a887afd155a863955b277091b7d5653a4cc111f5d89aa05826f88325cff2ec5f976e34756aeb))
(b 201
(k 0x1d6c12ac3ad575f9aa9d2ccd30b3689aa75c7c559aa7590a0855dafcb37198e69982b50852ed7e22e2cd0abf5595e6998adf068b7d5669a4a75982cd)
(b 129
k0
(b 223
(k 0x1b275a0443da6809571f17d2cd2568a027fa6a8a9c608ad175ad42d602619a6cd0b7344bf529624998a6199a335252fd1d30d56df)
(k 0x34ca266c0515474af43c2cd7e66b7c16ae35fa3e6c95e112ff669beeb)))))
(b 169
(b 192
(k 0x32d9aeb2ecd337c93141699766f96a608c134cb52ad9a6918266a1e305965d9a73d26a75a0669af4395a21cb63699c6295435a97a538a52ecd32adbe26ce72acc334d9b69)
(b 182
(k 0xa1c552947d254d43366a94a8287a4aeb16a8fa5e9da8220c9b24d51a1a4a50d1f494c9b4b4413ba0ccefed3a865ea3a94a3eb4c241d56a729b2505a61d6e360868bfd9b3d)
(k 0x1414c5250b1699be418ca6099a182eb425961d6d138cc7274d3304a5315773509ed0d3352cbb9285d9cad1354df336522c6974f4545d6bb52e3eff05ada4c197a4a72a7a2c7515154b4f63f0f)))
(b 133
(k 0x8a9dd5726ad327a8abdcc53ac5454a2c69752e3e4293a18299a36d1315ca8ac3c5fa46849d65796624abf4f5296890a5e98adf)
(b 115
(k 0x109699c70f5353d13d8a9a67f821c99a2da53d4561e66b44bd1fe959967ba1e8da6a6189ab0cdb25cbb43e2aeb)
(b 127
(k 0x1452d28da62a59863468aabc75193fd51035b02b599a3e11ea52d46b2168b0f42ccd2f4476d2349063e88ba3c832ce66858d618ab1214a53368adf)
(b 175
(k 0xc72c56aeb058bad6a66b54c32465d98a98898cf5235599adf)
(k 0x3ad19496669a8529fe4b8ca42cce1e838595a30f475072153131ce33568a66ad47185ab54db3950a1a26aad4ab588cb3fcb130d9b15))))))))
(b 167
(b 135
(b 115
(k 0xa116f0f2bd1f3a4cd13d4856a669965dbac286bf41a46539766192e4596edf)
(b 109
(k 0x1623a8eebf2eca725c590b3a899a4f9621d74f29d152c642830773a88f20d624399ab7)
(k 0x106cd5fc84a72c4c723c25ac32c5e2859423ac8f2841f4a19a8da8196268a3e41a041f5a2508da52b7e42bb0bb42a42529964f8555b962d3)))
(b 157
(k 0x183214ad610b530cab3a875914752648160a426f95f3d246a0a4258c9452cd36096a6396319)
(b 143
(b 201
(k 0x17e650e9618a3324bb2fdaaab0c342b4c469d642ad434d065393670b3430ccd3964a20d2508350b34972ed0f324af808478cb3b335d206f66a0d6ac1)
(b 117
(k 0x14ed523e6ac2cd35151543c9099a529572d)
(b 173
(k 0xd51d4c52945453152ad4af041a6d0b4b56acd10192a622a3094c54f759928ca1ec1)
(k 0x2c5aabf10b52dd687b0424ac96a902469d28aaaccd0928ea41a4eb6c04e9668334bec13151f4b47d2ec21d9ab575a322fdab21))))
(b 137
(b 125
(k 0x9b29406f45e7a835f8f652b04b3314d3041b3566619aaab)
(b 170
(k 0x18255d2c55982c329e8ca63214ac0d596a42bf49556709a6629765a8af334c33ad833d)
(k 0x17b41afcc5037afc8355841a6d826290c27b6155982a28ab30ca8cf4da17ec1314b534c9f1bb2c4c5569294ab7)))
(b 153
(b 115
(k 0x8097e9b2650b5443364ea1a2e8ca62a5a1691c1c40e02749c285a7c80b0cb7276748345c22fa6d0b39d9a8f98721)
(k 0x10b27ce1294bb484202b583962d13a53d30c41d76629420d141acd6a52962c716e73a5a8590b28cd110668c1d4b48d595a4b72c429d46919a3215a986cd))
(k 0x182c32d496956cd354334b34198a30c4db34c521c8d1722cb716a69a5a619566a896b4c8930501090cf54d4cd0280aad9aa3))))))
(b 157
(b 135
(b 162
(k 0x94d2d154b458a2ab09271934429d6a4ea7672a5a479263062a1831552d2d91d04969566c94e479820eebf1d4875a92721)
(k 0x60cf49eca50f4ad2d13d4e96a87a5660d04b9a5a05acb5a28325ccb24e7a2d65721))
(k 0x7534d252bcc33ac0eab537dd67491a699870b2465898e8398a559d26c9a719))
(b 169
(b 143
(b 201
(k 0xeb5d9a741214a117687a4a599d65ac842456a6094ecd)
(k 0x70a430912195a0e8fb34a52ec13eb5315c2509760b566b84bb90bacd316a5da6a2d4bb315c214ad1698af334d53250934e432505dc7e4252962609cb0f))
(b 175
(k 0x12b23e929aa256a5ac4c198b7ca54f4305865896a242b130ca340c2c4c3a0cad9aeb)
(k 0x30c58509559d670986589aa9e9d2638a7194e72841a2ab5894284a429ab7ce994b34d919a25ac337ccd90a826888fa8ccd0c33365691093244cb2cd9a484b72c4933454adf39662d3)))
(b 153
(b 162
(b 175
(k 0x11ebb3340d6832feae38d422fccd9091eb537c5f9beb9aae8fa7a6499ac1)
(k 0x20cc117e5aa2a60b6cbb2c4cd4a4e3059ad4a12ec3056b3d718bf304a129c1dc83a894e96ad4142815b8ea4e9065faedb721))
(b 170
(k 0x3061e50b6cc72ed2b38ce130ccd0c36fa7a16ab2cbc9f30cc52ee570b)
(k 0x87d456adb0b15ab8ccd1c687841b7d1732cbb8c98683b049a99a4e9a25884f542b547ccd719b2948773051b284e729cd932c2c5be8f8a75a91e3daedb721)))
(b 149
(k 0x4868f0f42d19040cc5a666a445a99aa310f4ae5a8ca3e8a99ae32328a85aa5a3e9b319284c1456624f48524d15284bb304c790bdd09)
(k 0x2627bb54a29ca7b9b28a93a1b269d04102d3619b3310f73a95e6a9b72196c3ccd2d44d67a61a428f98a87860b442856a559b260cc493485ef07))))))),
(b 162
(b 103
(b 64
(b 54
(k 0x23d071e4912a444686a5a5ae94543c82a2c87f9db434ed4b88843a2a1560b7c329e67e9d26f8878990ad9)
(k 0x3659f3252f1dc1514337d2e499d21cc7d23542428f2488fc20eaf4bce91587e1ea650a88687))
(b 76
(b 48
(k 0x54ce921683a2a7d34c7dc8454e569dc44195be3ca0a408f3414a269b6441dc66f9da669a66d9aa415d2a1)
(k 0x1d4551a49128452cfa7280a488e69300f90cf234cdf2d942871b20fb5b58d4b218e60fa3a3fcd92da229f))
(b 58
(k 0x1f4b528412539fc3f2ec52d5e7aa3a50a768f1b26f9a27491e0e93a9a209284fda5a3a53a1c37d0e4786f924e9a5a3a9f)
(k 0x4b03f4b8fe3987f39c6d14497484db30446b64c325a9ca127c178b530d4b2bcd5284b60f56c9a67e9aa490d9248f2754541879f61e86ab93e9dc74968f))))
(b 112
(b 54
(k 0xf341daa7d03f2f92e47b047ab4c2427525d0235cfe2394335d1eb5)
(k 0x2d4d111cc32049723c110bc152cc5f16a2f85a9d52f3eca141cee3f00d3b8d534cc1194a11f88e7b141305aa1a2b51f4c1799b6698b50d13556a759532123cc13a8492d51d23cc117d8663))
(b 76
(b 133
(k 0x4146b8adbed2b52e426f9a67509731926c30f5828be3aa7610f4589bcc9587e3aa3a9f)
(k 0x21ca7061b5d0752c75257213ccc63450e50825b1d79964a13a4911f8a3a76974fad43ccc3879be94a0a13eb5244c37a894a3a9f30dfa28b13748f343d051f5a2d3))
(b 148
(k 0x29c9724c7f23c94a7c6c9e6909a66093e1a6f527d1f75252409a349037e166c98c87539a65a8792046341c974a51e4f9d450d4e2a91e619924b86530c976c97c4382a4b94e4788ea1)
(b 175
(k 0x4bb0d074a425d8683b7c6185e53896a588e6d9e6b527c43d6a7e986d3)
(b 193
(k 0x20e79a5416c4b18d028f27c7998618681479fa949a24fb4c21d02b192e17843c1d6325c8e7993e0db6b90e8125d1eb520e619b66f8f34ba52a7)
(b 211
(b 58
(k 0xfae93f43ce2674a3a90879d0d3b1f60e4fb6430cc64b87e4387497cdf43c8f3a9664fb0425ec647a9625d867988f484a70fcea5994b21d3eb5)
(k 0x166a5986c13ccd3074c1d1543d8279a425f27c25db2619a640a3a54a3c41d82a7))
(k 0x1eb11514eb3f505454ff1f4a111ca705f25d820bef538d19515b24f94f07))))))))
(b 112
(b 159
(b 127
(k 0x4750f3fcd1414217215a9a216a973468a60bd41d5ea3ea122fa3afd)
(k 0x85cad5323d0f45483885d0d516f9ce7699a68a2a7d050d6adf43d2e739da68d14a5a567fb043d6325289da96df56dda68a123f50973a0a2a6a0c2cff3452f4a68721))
(b 173
(b 137
(k 0xadb0a96c9c5918d0b15baca16949022ca5a60b9c24582a596ac2aaea2c64485ea55b1eb599a6094a12eb53043f8f6319f469285ff43)
(k 0x50dea6bc2cff34513334242ff2052d6abb50505ac46a260a1e354a125cb52ce42e3))
(b 117
(b 155
(k 0x8ac3c526226094289a2af54251d10f5abf450e228aa42a5bfd05)
(k 0x20ae33f424297a18909d5057390a408ee3d8572d45a95640c845f305a650bd42d53b3052e12c7b938b52945f1ee86a591d204db69942ff))
(b 103
(k 0x14ab512c936fa2aff36d05069d4cae9e902a598249825ad64250bd49094a768298fa3ba4c7f6f8befd)
(k 0xa10759e4d17f8a1b45ea719da0f2d33b43b542d544dfb2141422690bedbe719a284a16829a60598970b6fa5ccd52c8141425d6ad3305ea91)))))
(b 132
(b 127
(k 0x11e4f9da1113a94c7712d40a3c7d74a42ff365050ee3fd1336586439da9093e3ebf43b8479e477488cab1a160b5219dc954f88e1112ba54971028f2844b9dd86f5)
(b 103
(k 0x119133298ee4754a7eb7cc923c2a28f574a182a3209751464a5204c97fba44847d4cca16fbb4db)
(k 0xc390bb55141c6d42d19294c90c37a8939bf5150d0748458ca63b91e90a0e977fad4619ea6d825ca7073f5213d52711e9f30e0ad9)))
(b 92
(b 167
(b 212
(k 0x2870b1947d49d3334cf31dca11335a9432d0839aac1a8875a0f515a942186d396c8421696854beb1a423ba66ab)
(k 0xb63f18c8f2236b1514f9e6a6ccc0964fccd6a85aae888fa629a609733559432b266b198a26683d4582479420bf631dc25ccd1123d573b))
(b 177
(k 0xbbc666f07535411e6899eb470a149cbd331136192130d117aa5e1d7474cde72b042e22c37a9fa5aa5e0d982c6e0e2a2e734d2d4cc9342de753)
(b 187
(k 0xc376a2a82bcc51d2f4ed536fa0e0a173aa2df1be50b4e26fd18f8dae6b7a229baae29b1b0bd8f23d47a1855c151339d2744676284c12acb5315051dc30e2273a163bb4ea6f5)
(b 192
(k 0x444c50bc4729c771d49f0a9c2d1388a666cb0c37f227588ed1616609b2f34bc07d3b94aab285be13e775b5a6216ab364a13b586fd)
(b 137
(k 0x1269eaac2f1d44b42442e226cb0c9daa6a1a928cc1c9f055ced534cc7d89a16a1a3276bf45a6368585a6370734d09a9a66f3)
(k 0x55cec4a5131ddfa8282faac858a68288e73a5ac31f4770bacce8296bcdeb53))))))
(b 192
(b 167
(k 0x16ac3061d8d3ec13152128461a9c27da688a66509dc0a67f0790e2d94a0ff1949c90b4ca13b992ab)
(b 165
(k 0x294ed3b8a6ab2c444d5653a1662b0c10e49b7dce64a843f8a62a2812393e226f327c9981e50a4c49b0ceed3)
(b 161
(k 0x3644f876ccc24ceee72955679a12df0ed55a84471114f96a62863539420c6e72ac7b24ceec329627c1f30ca6179112444b1f48e2429342c473347d424eed3)
(k 0x1cf213b40eeed39dbe509c658c54d3093739a676aa30f11d6996a6aa2a68982759b2f3))))
(b 127
(k 0x43bd4f33f43f0c34995e1f932489ca5f06c9447d7a9d2772427482b8c6408f63bbd442d2d2bbfcb361a5e6f8a8c4c87b9d0528289c6c7fcb51d42de647)
(k 0xe73b8be53992c3284156c92f94e3bbfc3fca593a0e7987f92ac3285923d850b0cf33147d2d5ce47)))))))⟩,
⟨(b 133
(b 200
(b 157
(k 0x4bc2f6268c992519525799661b5c77495214c46082060e39b04c724ca33f4c36b9165b963113ac2bdd66491e6196e5ec3449d56226c956a6a4896249848cf66280863b04c92c5d717)
(b 162
(b 132
(k 0x1135e994b11dcc331cfd0a3a0d7b2d0da2496261916519e623cfd659821da74a3ac923449cb646af48b2a4c131d06ab)
(k 0x4b65f134d52145d1f152a896e69a5a6396260896bb496a4ae32c51d4044f62296c4d5731))
(b 182
(b 103
(k 0xe931c6d22a8098f592a45057a8e9b6b141c1fabd326a2589a68c82c62afd56e0293943130c79ea2a50a128095ee3)
(k 0x32542810eb89a023a9fa8c99420d0a4995a6b838d8709162d729880ac4af34ca531cad3bd4431d9218e8144cd36097e7197a202753f4c72f5091ad629b))
(b 132
(k 0x4dcd4e53f5132acb128c7e916b191e3985ed74ad2a4c331cc1485069a9471f4b423e7a838d613583a26c12c536b38ee96865c1d3d59d4708f205daa4a8cbd2c55709)
(k 0x8a9dd2743493284eb4b41bd02b3c24869627594296c849b063aacc12dd7b59e620de9b3cd2d84b4c47b32c3a5a509154752949c44e5a47a72bda4e99cd612cb)))))
(b 176
(b 174
(k 0x156c3060a3e926f47c2c51f1702ade68f44e9293b2c44e668f96260b84e5)
(b 153
(k 0x24e48a669e9528ca3e74b042327d6097e94a3eb14b415997bc5ca409961072f32cc351e26c7)
(k 0x12744d1f495214f5393940c740bb68e9a9c72d10170a7a87a5a22663aacb739cbf2c4e5508e344cbf294c734cb72668e98ea4a5ac32a4b1394ef31)))
(b 196
(b 186
(k 0x1da5acab89a6a454eb97b85212b2c19d276a6abb96146439b24fd97982d739cb1a6a8cafa35d5b5dea220c93738acbf5153a55717)
(b 179
(b 182
(k 0x2c2b4d1c2adfa98ab36f1494dc3f635444d5e680afa97a7a15749ae85f5d70149cc92f4e7acaa3732829e97a2c74180aea9aa4ea8d6c369961d8b6319365b97e6090619663c04972fdd65e9cf67)
(k 0x167097b1cbd28eced753d353ed153ac659416ba5a196ab1cdc273c250f))
(b 144
(k 0x1af09075c04994a519425622f6a22f55618eeb2f5e317)
(k 0x4a4fb2ad2f1865e99274923170e1446527dcb51d1965e9da7da2aafa5eaca228e959474a50a15f54755b1c913c55134c18f012f682123412f6b269aa294ac62efd))))
(b 208
(b 186
(k 0x30d8f0e698986609425b926e10ab98a0e71a82b5a02f73ac3bad2509d673c5c20d925e98211651a3c7697a1ba3a63a0d56d7)
(k 0x12d3dc7e85ebf5ae80a5256a4a989d68ea1f2f39455a5aad9d672c9caf9ee7ea8297c441629b6b95631cbd284b108cb1de252bace372820d7aab34c4a6b22ae8ec724426d7a7897e67ac5fb17))
(b 144
k0
(b 178
k0
(b 164
(b 186
(k 0x2dc9aac6a79a626ac334cc9adad68304a68a65b1aa273c5c38e5a9c90723d514b4a733ce78a8eef7051c9d56ad8c73b85e1faab304731dec6d7)
(k 0x3f573202479fa90d6d391194e6260c790d6dfa1c676d6e5b37121ad855c552131c5898e5ed8dfa35cf738cd33865b2f0ab6b87591ed74555189915969cf27))
(k 0x5b44d47425294dd27))))))))
(b 127
(b 157
(k 0x16f17040d86fd1d4b1a692257a4c2f65e18b99cbd2952e2230d1381b5c2dc5154a06898c111196b0cb740852e765940c4d6cea5c4537304cf1037ea269dc5d5eff)
(b 165
(k 0xa6aad431147d2d2dd091698fa22738e7849aeaf0f749a12bd)
(b 169
(k 0xc30795e98654a629338c992267695e5596e4898e5895261a62649f271a8447d7a57a5a72a264f4c93cd86d723e9da6a7c9c672a5b09)
(k 0x35cdb3cca92648fa62509aea79924c89d4b4a123c81265fe077999266ba12f314b2463e89bb4999fe7393284b8e3ac3))))
(b 135
(b 157
(k 0x26b3318f0d4bc608a133d192ae2e639fe4cca12ae1a76b94142b14459e404a12450d0819e942ff3a5827698f3b)
(b 117
(k 0x1017ba5aab39c60a9e96a7a4ea26630cf3b90145d3b4b54219f173de2a4b5fe99)
(k 0x58b0455b2d0f196d71173049b24c9732d0f35e022acd732d3543cf78aa5abd3fca90af6794e5093647865b5c32cbd9dbdc97485568593ae9)))
(b 143
(k 0x32dd2814b4e726ca733d0f3aca894e85873c253d2650b5088eb253d0cb64a7b1543447676afa1286cb50b3b556c3)
(b 149
(b 115
(b 179
(k 0x1090ab50aa31732c3fd56f708b57bc4445fe75a1278c34a094229f117f8ab8482cf0db1995d733)
(k 0x117a59d6c32127f865aad0b509ee78a3c1d763619e232cff3dd3526c50bc49147cec3fce630caf26469244cf2f5293294252e161435928d571f))
(b 119
(k 0xa10acc26028f850cbd1f57533425111476bc85fa4e9feab4d4f1)
(k 0x404f142cff1da4ea924793284a3a51816d06c92663e0f32147d472f4ed12150a2e849fe6d1339ea96a37e9694e4a14ccf13fd0d42626ab)))
(k 0x25aff29c196a196a0285a1e78b3cd745c859968393250a1e7f889a84734d9ce49d674f5192754b4ec2a49d418762bac71751d3740de2c1)))))),
(b 149
(b 123
(b 142
(k 0x9aadc9b03bb24375ba748d2a4ab294464b3839567f1525c96e558b32dd9252a448da0e4196e99a226195624f078482bae4912acc320e1aa3)
(b 132
(k 0x93a8caf2f4a5275110bd97a228fa0c2b4fa4ea2a99a6a2f622293192e4b32f4a54d68a2931980a44445ee80b0c648fa2f92652848b266624602888c9404a54cd46ab)
(k 0x11a52a029133c4f62e759118aa32129a2a22b784cd493a2e52a029cb0cab276989fa6488cc451749c419464e98655d2d5a11b198a856a452f2acb74449333c519228396e67a3572f7)))
(b 165
(b 111
(k 0x3e9425693ec92368eaa25c632e12ed112f43d97a528fe68c5c8fa329c89dc653188942f7)
(k 0x2966acb2b4af3dc29d7a9e835af53e50a0ed733c4899652885a3699a3294a944bd478da3e8b906c97084451fa9a2f0123699a5e8fa2ec9041c6e9246af5ae139a5c7d17575515a4d122e9dc45eeab))
(b 186
(b 162
(k 0x1933131c81274d1455190a5ab4b651ab668841ce47364a2a2764eb5d398caac4668a147078aa769c95950e221469f17c772dc812cc11cf270ab696b9)
(b 142
(k 0x2969f274c733cc524ca930cb32dc2826552a3229a65244731fd093459249aac14b86a7d5339aa25998a979265655150d195b99eb9)
(k 0x3ac5c94a648b961a6b170834f888995434cc5f297012028bc64296d94cd0662b255614239af48b2b49f32455a92a9a0e8ca8d72d7)))
(b 200
(k 0x4d55ad72ec3c6923dc419ee5699759455412d84db24f748a2eab1264595a21c8b2b4933dcb63c4ab4554529522b93443c69a80a52aea4e8a850ae4f72eca535d2233cab20cbb3dda222ec331e6a9d)
(k 0x3dc12319305c29ac353741c232e12ed726b8a3b84d720d925e94b1b45430535248fe8a860d2c834552233c832ada317)))))
(b 153
(b 123
(b 182
(k 0x5ea74a9564e110e52a0264ac4bb10158a72b71353e95252b0c528fa4e8a11e4bd9cc1cb9)
(k 0xb72c4f51e42947d5ec1c4e60e9d0b1274fa52a029cb0c9e851c6d1f83a0261b5c9aa1a9496e1394ec6e0ee1))
(b 119
(b 173
(k 0x5166a4eced1b17a94a329ca36fd43cf113b52e2e869a287a066ba36e5384103351e48d5268a879aea89a31f)
(b 96
(k 0x93a1f0d35cfd40c9da060b13bb953b4b503869f67eb2c9d93a2029e97b331015897a9ad2d3b7e9ce28b595750b4e41dd963590658ccc52a6a3586b5ed2dcb17)
(k 0x45dfaf10404ff414998256b5c3f54ecb0ad4eb84365353f54a4093223f17435033456646ce51357ea1ab39ea0c23f355d95e399cacf)))
(b 107
(b 144
(k 0x86acc934d4cb314c9094ac2849fa7d3d8a2ca5355297a4242827d99a7649d35106a4ca69685aeb1747e029f0c93e834d061a04fd06971780adc4a612cf)
(b 165
(k 0xa5067ca54b453c51b25252c2d15544515291951f4ed338ba6b0104be026196e5497b418b84f8f7179aa367a86cc5d1b42ccf4ce527d)
(k 0x1ee2ec334445d3e5ca2a4181ee2f014a4d14ececa533c45cf68797220c948a2c5e329f2e480b0ccf32880b0d3b1f)))
(b 111
(k 0x50bc56e8199e87af4e1344bb30c12d869cccf3f5192ddc287bd45d9ca788e6409033053a689fb07)
(k 0xa15ec7c852a5493449a865a7d7a6b9357a9a2e5083ce606529865249f2951f2dc405498ba2a8fb0e6a9d)))))
(b 157
(b 144
(b 176
(k 0xab2c416db2b93048310626c145566991a64a0d6662a0e57972d1)
(k 0x22d2f08341da2a1a7699972589924fc45473d42ae0e6988397ace65a8e5bc6c2c5316995a5095e6093217b595ca2a2acad1063d83aaad16b3204872bcb908b5999e80a4da317))
(k 0x88b4d2943d154d51949c9f4348399eb930c2ad225e9a658972146b96884f5925c8a1444c18399ed12649f30d3a7acec46d7a928aab4e529aa168aa327b8b931cd34d440506282b33255667b462efd))
(b 95
k0
(b 133
(b 165
(b 107
(k 0x47e520559a5264d9234120d158bc0445d3e688ea489966199ea509f558fa4694a5ca72bd39c45e2a9ca22f7)
(b 119
(k 0x13665a84839a28ebdcad14e8c841a7ca75ea064d97256a02d7)
(b 103
(k 0x48a92808935ea068cabad730c057a9bd4fb4bd035047f2450752848bd485345074a5928cb8420d9294841b250168a0e115aca52a15ea331715988a2aa3a5e7d9464289dcb63a13b9cc7deaf7)
(k 0x10a73a32f52952941c7baf4d1))))
(b 144
(k 0x1454e52d8fbdd354750f4a5194cd034251b)
(b 186
(k 0x2944a6025298264b84325568cbdd3543c2b2ab7b9c228c936199e5bae429c9f295ae193315250955a5250a1e5c4ab2955335d07284a59824cbdccf43d7273)
(k 0x2b54ae13dc990a561855c349f295c25094b7bae535))))
(b 165
(k 0x3990e4d93e8190688d9c2a8fac30bd155424d9465794a549a2589560f74fc7d1b40e534b)
(k 0x2de8a69172d14d5252bc4757273a0641b0ca08474af8339c83619a247545314ab10670b444f98a929ae15771505866890673a5c7c28d7255a4a84906514b95b9ae42586cd)))))))⟩⟩,
⟨⟨(b 153
(b 112
(b 187
(k 0x514ff2751d2a5290c66aac4489be61c4c2e6631bc8d5a99a448ea4995e59b8c949626d9826182fd3b0940555668912c5ab35)
(b 169
(k 0xf147c33652a098e28ab5719232b43d310a2e45619da62a58b1ca5458f855ec29d4a4e331ca2a459b35)
(k 0x1672369da52a8bc5314ad6914195a626fc2ca8a7a8ea6294884b355150c8f5a45b97f579ac5437e528e94648a0e669fe6382fdeeb571847b04df3366b45)))
(b 133
(k 0x2fde341515154c549484f730c638c13c5214e97e40aa294cd42d333544f78784baaac178a2a4d521555154ac44d45871315161a2698a5254966df)
(b 115
(k 0x48b950778b1ce30b5419c690afab1234c30a8cccb163987130b2a0d01a89559091336de28384492ee331cf12c68a61bfc152ff448894b9ce405868d91a20c8f275621633b44de335)
(b 109
(b 187
(k 0x23abf3fccd1e4c944cd50ca3b912588974da36e330c5b98adf)
(b 169
(k 0x3c683173fc122c7a09c658cad31)
(k 0x46c7d55d5107d9591e8b9e20d6c737eaf0b3fd0f16283a2671c54958b2bfcc3554e3a8847506c73fde33316287acea49ee71a0e12ec52ddbe6684db353154533464bf25dff45)))
(k 0x186d523e24287394c32a43c53590a8aaf6f98e7197ac5454cd)))))
(b 137
(b 118
(b 117
(k 0x1ec6348cb724c5da3e9ca6655a3691c250b039d54ee9c94e9185ad568a476172b)
(k 0xb3ac4a92f4a72acb744c11278a1c932ed6247521405561564ba1c8d5ab6ca8a3687a66959130fc814a68a5d837aac91902d92ed694d642af))
(b 188
(k 0x1525597a8329c4999a9b15e2569336caf27c8111e9cbdcb36996ab7094a7db25999a5394a549865e91e0de8f1ad6a0ee9f2cc6b1bc8f55a16cb)
(b 174
(k 0x1671baaa8ab72f423d96b50aaa956e65966d941c486be8e92157d4180a6683aaca2aaaab8a0cd5034c51f80a26948a2c7cc350cb50a59a986599275557e42bb)
(k 0x2a4cb2cc932c42dc855a9b2c341c30e42498d52652b2960259aec2eccba5a5689a8aff))))
(b 133
(b 118
(k 0x37b95132265ea6a80b4c22647b397a2f656c308fa951336e1e2d52b61a5c21eb5619b65280fd86772da87a7b1b1bc653c692cb)
(b 181
(k 0x41d1343cc12f44d55b5a95b40aae2d5ee899b617e40b8c9144cbd46cdba4a1e59b2c26b5183884df4f776a1e5ea26c3)
(b 174
(k 0x44d0143d352f417d90a3eed8089dc05454c51b485139ab0c292ab2a53590a1e89a769c8a4a429ac050743d1309d2d4de949a68ba1e8985ba7513579dea216750e93075550f51d5b48636cb)
(k 0xc33b9a69ebb52945d073dc3dd6a6198f3544c252af34e925997e46817e77a2cf5ee6184856acb9a97a15e9d2a4c744cbd788b1c4d7d4841dd47899cabbabe4ed44a947e1f23))))
(b 129
(b 181
(k 0x12258aac5894e6198228c934d5767ba3c38cb1559829aa7413548c1ce35db3442ab29a835c7519588da4e8459973545cf18392b12e5dc8517335c6b5)
(b 174
(k 0x2d61e65c6c879573920e4d50f30c852c56a66d142aee72d562a88a8c7d41475316199a2773530cb143d1747d770105dcd63ea4aaaa2a7a8e996282cb4d4b110abb27c9b5a99b21)
(k 0x12108f5d95283c054512b4d602a2a0eb53041826fa4861a8cbf5aa3e6688f06f47a42b527d9723)))
(b 157
(k 0x47682e51454750b7293351627234d50113d72bfc2c5158ea52162b5275299198e4a501555215044ed32286612bd175acf5fedb)
(b 169
(b 127
(k 0x13566aa4c5425312f466a967f9568588ed253142e82c3)
(b 113
k0
(b 117
(k 0x16a8482c56b2b8eab2176317fa9663884b34991577fd54c752e6adb)
(k 0x4d59a5496245517484a4a129098acb26a90a865d9960bd331dce72ee56ff5aa1ee30bb5a4cd9a9328a895a6284932b112b7196276a1ebb045ca75552d063289acadce2af2b45d1f5dbfd6adb))))
(b 177
(k 0x31415351486d2484ff48d15aaa12061b2953512ca5492345a0ad5393048509362840aab0948c91b94ff18a84a671361b4ce3)
(k 0x2834512328a13212147296b15084ce52147a8a72a26858a2cacf791b4e3a7f99ac31514d5175a9767b99b07)))))))),
(b 162
(b 103
(b 76
(k 0x3e8aa65244731fa89a4285a3a8a92ca114b7a9d271b2507089ba4af699c66a844e22f5365be871426a870c651174a42839c63a5051e4f341c89b7db23f)
(b 64
(k 0x1156dbd5073ccff3b4fd0a1d054b7a9fa96a3a488da79b4caf38c20a6d6c9b68a9114b54b74a84d51166ca22519133651142d26538fa277133050edf)
(k 0x19a9c0cacf354e31e4df1d85b53a1ca103a507a5aeeb58cc24d423c8ec2f398191f4c91b21da1cfb2d9161137ab64d5474a1a96e941d1525a3cb3)))
(b 76
(b 133
(k 0x89a8479144d53acf341421e46a5871c3d054742867695aa313c095479a62a0a424ee0a12d750fca132626811264fa0e6490e8ea328a8b9ced2b1499da1c10c3f54cca58a4e273f)
(k 0x1125092b2b58d5b54d3b0939583d61650cadaacf0f38e94b30c21e7ea2a16a97a9be37d4b42d194b5fa4652d515d2d3))
(b 85
(b 133
(k 0x20ef3505214649fa1e8cbd4b1474eb3a4fd15b40a229c89f21c9323e7f13)
(k 0x39a9c7187e439aa3d84b4793ec109e3990e218be47926cf0fd878328e65f27c8733c94b3a408ca9fa3dea2825f23d1311ccf4b5d2d3))
(b 67
(b 133
(k 0xc099e871ec93107829e64462671889c450748ce3a8a4220aa11f65a5f27c20b4b96ad6a1a768f03b4392624c874793f3f)
(k 0x71a850b3f4f323ce9334d510b355ea74b3c6a850acabab6d07455ea5488b1ec9f21dbe226df43cf5285d2c11be0fac31528f11dea7f99e7e88ec45453d53f44dd2d3))
(b 175
(k 0xfb296fa9c66b3cdb23d4b0f67094ea130c3c98650a52116b312c7b21c9f6fb041cd4247986d3)
(k 0x1431504397d825099e6c8735388752d1f0f0c16f942749a60df3ea9c1cd868f33db3130a710479255b23fcfd17d05698e26f8ed674ff265432d))))))
(b 142
(b 171
(k 0x55b8c89a867a851deb1b4cd438c89523c7d21d534751364b64cd0a133582ed14b768bad1d4f53521226a0ccc23cd24a8e6678be439ff4313e4990e47a8296d2dead3)
(b 167
(k 0x126d53f4e90fd559d271a94eb1be8a912719d674c6448d151b5beed102c909548dbe2ad0f5d50b4b5197aa263d48152d5b2cd334b5d2d3)
(b 165
(k 0xf544b5437e325eaacc91ea14a61d44c92ae2658a86d92842ae42ed0558eedf8b9525ea3a76a22368a6c44a57a8934cc8930ca142d530a1498ee43966a6c6e26d3)
(b 161
(b 175
(k 0x246ed4644fe36b1ab691a22d31be49986126d34794f43)
(k 0x565b2bec64ed284c1324a912b48e2615289cfe8294a42a59da8cb4c449294f549504ab4e48dc852d6986cd2d4f8c94563d6b48dda0ab90d35234568711))
(k 0x15261b7ccd3545ebad15)))))
(b 127
(b 165
(k 0x74a4c5310e773cc5728c22d424291a5790e5191ccf11399aa296a967482968a7742dbf17033d428b19e9328cae19ea54393e2a4a144c4b07a67a2650a4c47099c4dbe3c9d2549eaa530cef2b)
(b 161
(b 202
(k 0x54a2d9e5727c27ca67307362a1c5b2665090e1f4a5256126cf1a47dc19f69d87cc316c14aa90fa1c867706d95c6639ab62d93e61a3c479660ee19aa5262d9161f8792a4b32950e5f)
(k 0x46cf6679161d95c14a8b2b91c5289367a3640a1c9f052b3ca144cc3364862aaa12a47d3641e0a52b897550fc8e77))
(k 0x9f9cd2d7f8553fc8179b0c25aa991b6454a5a79a1ea29da85b7c544b6266a34fca11be40943137f922e9)))
(b 182
(k 0xa533ca11827e91a509125eaacc902f647073f50f7996271992508bd2c60ad9)
(b 192
(k 0x1b2fd3d49529d433250b284ed0a7a89e66090f76a16c308abb47b50ca57a85eb148c94aab485433b4a17eb7c30dc65083b94adf354a155874bb5431ed194548960843d0d9eff)
(b 202
(k 0x719db0f3cd070206a3073ecf56c8508cc9376a16c31135592a859da4552d364a750c3e956ed285eadf0df3a54a5884558290b7c898c986156df3a4a12c5da3a592ff)
(k 0x3b482a4276a16c3234b13f4509da96992ff1da19a865e9fadf)))))))⟩,
⟨(b 111
(b 127
(b 90
(k 0x52e3a89c7d2b1d4b34cc4ce2687a1659c8c3c666959762f9670307d5dc34218e6708b65ba7e5d96709)
(k 0x4f90247922b74dcf725cbb2cc266a542e2687a3a5997625b337f91d3fd0f7b89f384974acbb12d318962fa945dace06a3))
(b 162
(k 0x12ad996a7678c1cff4ac49a7656c2d546559e32b23c9596a3ea2c4c1f54b8f94544c2552654c765647c2c5a616a292a479b30d)
(b 176
(k 0x1452ae56b70972c8ab3c6565ba9cb30912da068fa169797ebb23cb5)
(b 155
(k 0x11f2d42d6ea2cd234dd2b46e8a9eacb0b)
(b 183
(k 0x70926f129d1b2ed2b47d03424b32952d2468191e84b6428e6e3fd0740d134ad233c5264b54aab085bacb35184ae0687a8cbf52a12b5)
(k 0x83aad1b2d52b42c95a670306cc7e0f4357d09103a8a3a4a828e1f514756a095a8e07516c9293fc959c30344e5aa5))))))
(b 114
(b 103
(b 133
(k 0x27e91a371313f52c0c37c244acee42906789170d)
(k 0x4250d21a2ca26a8a073342ced21a83a1224719436161238990b0d3dde27d0fd8c84fc862f9fe062ca1224a4994cc342451d4f48cde42cf42574d49bc61b21))
(b 109
(k 0x86d44435d68090a76a74f744c48dda81837bae1a8090d4047f849eeb1065458c62b8a5cfd094cd1b3f93e2151b435013dd53242a9c8c48cfe95c24eea5)
(k 0x3e9e30d294133313fe1a14b2b84c041dd0d10d40e46848fe9b46d4ad93dc48d527688ec8cf74a53f46d0f40d0958a664e8f74260252889a129d9de7ea028da56a99ee86a95b289)))
(b 117
(b 91
(b 174
(k 0xf6af11c5310c771bc932946b23c9f1cc2be569f81de573596a16a18a1a943f4ed0d5dadc97)
(k 0x286a70a590a024fa0cb304ae1aa72cdd67fa2c85890a16eb3fe1a96a1e839de80adc4d6168192b47e0289889cadee2d32b355232ce1a93))
(b 103
(k 0xf548cff40d092950d07acb5ee2172b3bcfd34523a8a1313)
(k 0x32cc5232d52114e56a4208b4eaec7fa9e02cd44c1f4f725e1615544a4e02b1034a9c775a87ac25513f44fdee849fb1340db25d9093fcf540d1d22602a5)))
(b 123
(b 112
(k 0x10910949a5aab4342727d499fed314d8fa0650e12869d70b12586a1614b453c9097e9a3210a4b452b86a321a2932b47b1fe9da0e68a5ea34d4918f896a87294652147e1301)
(b 108
(k 0x136419c4a50d24993657a12d30d27fa2610948964a98591f4350980a244191684843b8526569a2ab0a2c35d67b95a77a061d4ef9192311e1295)
(k 0x93224b254c2c4651301424d324a9090d2a61694903436029b)))
(b 112
(b 99
(k 0x9528c465fe899567e96a7d0ff5aa12e10ff24e0684a1a89886bac7f1dd095ac8497a1a4988cc7dfe5684ca4c7b26e1301)
(b 105
(k 0x2c4473c4b52ac24d628992a769363d9f441d2a589dae103dbae1a699564d4eb43519849fb21)
(k 0x3b9eca3204930f14984ca3e93809dab1090c34e142d0349aac0ea935893a4a96a0e14da1636558498eb0122c9b4661a14369a2c932c4ab1ee12b3)))
(b 110
(k 0x773f4934345164658a5a4ac2434a124a952b311324dea48c7524e1a28af506f999455a633234b5fe808772046944cb3a7e89a56f50ee23a5612a5)
(b 108
(b 103
(k 0x20c8b08c59424f724c26e1a899167ba12d9)
(b 127
(k 0x2129728c7523a89a3686a46891ec898ef3f54a21e6546d3278a02831024c8d684849502a51d46d6ca029b)
(k 0x1944861a808fd425134054a9b2a499214b11514da527793a78834a660242a2480a422268b5291ab5)))
(k 0x12eaf3dc4860643a028da941b55e809a646886a1c3523d014244065691a126f52a6cad)))))))),
⟨(b 173
(b 162
(b 190
(k 0xad28caf2e4c929cb30ee5c942539ca2b8b959a460af4b56d734158347d5a8b)
(b 91
(k 0xb794a5b23415194bd17096d6d4275a470d1c2969422b4b93aca1a2949284ff4d6031f)
(k 0x47cbe50a8cb329c5c94e568ad91a7e8b1160a35cca5314961a8ca7e8b85ca8c932863e9794cb71454e55191a4a9ba5e8b86f17c8332449accc128422cee3293250ab63f53)))
(b 142
(k 0x2cdfe829428fc9c9326cb71157da0a8f8fb59c645796ec905b943172cd2f4467a848a92cca12be3f0104264e7b2d491519526498261845bfca13ac931d5770d)
(b 167
(b 169
(k 0x3ac2d61a50a867da773d465091463d9265b9660ca36913651ed771f)
(k 0x4d413260d0d131f4153d3ed094448b91ac922a9f9de8f983190a38fa0a848d633cc1424b51ad5b4550545c9c41859a6ca318250e04aa20d030d))
(k 0x609669b21ccf29c8b14293a1a56d1f4351554602264ad535314fceb224b31aa3ea848fa52869668ac066abb1168ba1a2d4a324ca12b45996e569f5399ab0cc9))))
(b 169
(b 110
(b 167
(k 0xa19f684cf445a2eb7a132b4ec20e329ea4b3309d3d932232654969615f911967b1f)
(b 127
(k 0x2442569ed34778ba2207534d363e934cc4ce2e8fa5295a1709)
(b 107
(k 0x12b24a95c5d05465112929f9671f4cc2eb1795a32a4a668fc5413c778b94f09)
(k 0x7a97c7d1146447d3215a6f232931dd253ae5612b75c5d2f44515a4895927174443dc7e6abb0ca88a929d9154e5353ae2e52d3b4bd358fb8509))))
(b 124
(k 0x959bd5aff2c4e10ff4e95a256a13d8c61426f1ecad1d516284195324893b1f4650345d26bb)
(b 194
(k 0x699429b13a59885cd5255895a931174fd268a87521d4256a4425775588eaa49d6649466096a0f7c2cad4946487569669991f4acb34f4c12b54283)
(k 0x1c2959a69352443a84709426980a986a862e8facc2d4ca9f9a63ae6abb2b42cd2a4c9425495a47d3a99853952eb2cca12648150582ff4195f3d))))
(b 167
(b 124
(k 0x23ebb9388faee32439ce8322a56a2253a4613273aecaa232bb9f8d68b09527455267020df1939e7eb7054c7d121527747e3227e771adce93)
(b 110
(k 0x45d1f465092328aa2f3309eccc994562e96a1634e3e7ba465522e8c9eaad859916e18fa1245525464a72549930e673f444232d349666609c29193d3a62282844dd4e12553d3062a81)
(b 117
(k 0x3dab4bb06d1fa9c9900d32bb98fc8118c895393a549325990b1b55a69a2c4f4d688a2a8fa1a50a4c95a2a88a0a42666155398f9de07ea720d3917e1aa3)
(k 0x35a7430a16b5284464c28588186a3e50acc1934d349d63250d92a6a24e7b435d2c1))))
(b 171
(k 0x22ab14f4eb324f7284ad03dae5c2509622e52f265194b5ee69a441ce8b46576cf0cf8a97622ac94d5c223ead2e5ee122933d5a6b70fa45c4ca128acd4f648884adcbb73859c25a67b95ac3)
(b 161
(k 0x162ad2ecb326c9317609bb3a570948da68a9f64452b4b53149523465eeb71f688962cf2d62a32b34e12989f626295d561a9fa067b83ecd53f2c298932f733e16c3)
(k 0x464b770a2e9a9d65096261a0686c54f74450911544a6a50a1a49586649a64f4c324a679872b818959f68ba6ab721ac312b61a8a5a9aa2a659d1d1f5a50d929429acbdef0b)))))),
(b 90
(b 162
(k 0x4f96d470e587a3a7e88cabd433f5358acbc50e6a949caa9c442e5aa88a6a7f9fa8e8b90f250b349f2ac813f51d3962b2b1727f8fd3961e66a2323)
(b 112
(k 0x11631c559a7ea3b2b4150f252a5902abad69788b95a871156c4553a454f54c5053fd196694a27645ca515475fb09)
(b 142
(k 0x5c9f69d42cf52050142505294a09f65284ce82b92873b4753588a6efd050cad238a83f4b6af2dcab88a162be12cd)
(k 0x31ed2af09148dfab9088ae4e65b95644491aadfa8487f668b741bfc55972408465fe9d43c88a2afd91906f1))))
(b 96
(b 122
(k 0x7e9ea4e962fb205493953b16287a927e935526567f83f6b25b0fdaaac51938e7709)
(k 0x2e44ac8b3ddfa7da229696a2232b454415f65aa929d8a2b939b84e5091b54814156211156a46fd274b516aff2154a83))
(b 99
(k 0x2563db2c771faad29c870b57f8b55d9fa829426586f56d0556a0c222f57094e6596a8b)
(b 111
(k 0x246ad1cccb0509c2fd2e878c44e14250221cfb4260a04b3bcad2343d117badcb53941f681709e22569d5d9fe9194e659ca8b)
(b 105
(k 0x2467b1cc84a9c870874a81be227b89a92c8743c7b9587bbf50943e46773753ab7)
(k 0x394879fe858fd84a74b50425029d5b96a72a9c952ec4552321448cdeff4253a0c6f72dcff22d4e12b445ee7fa0c8b5692b20c75424a11ec284de8b18d76cd))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x440100100000000000000000000000000000000, 0x40000000000000000000000000004000800c0800000000000000000000000000000000) :=
(b 121
(b 155
(b 117
worker3.1.2.2.2
(b 173
worker2.2.1.2.1
(b 124
worker3.2.2.2.2.2
(b 110
worker2.2.2.1.1
worker2.1.1.1.2))))
(b 143
(b 123
worker3.2.2.2.2.1
worker2.1.1.2.2)
(b 163
worker1.2.1.1.2
(b 167
(b 137
worker0.2.2.2.2.2
worker1.1.2.1.1)
(b 171
worker3.2.1.2.2
worker3.1.1.2.2)))))
(b 136
(b 137
(b 159
worker3.2.2.2.1
worker2.1.1.2.1)
(b 123
worker2.1.2.2.1
(b 135
worker2.1.1.1.1
(b 127
worker1.2.1.1.1
(b 129
worker1.2.1.2.2
worker0.1.2.2.1)))))
(b 156
(b 127
(b 110
worker1.2.2.2.2.1
worker0.1.2.1.1)
(b 133
worker0.2.1.2.2
(b 115
worker2.1.2.2.2
(b 103
worker3.1.1.1.2
(b 109
worker2.2.1.1.2
worker0.2.1.2.1)))))
(b 111
(b 176
(b 157
worker1.2.2.2.1
(b 159
worker2.2.2.2.2.1
worker3.1.1.2.1))
(b 186
(b 110
worker3.2.2.1.2
(b 86
worker1.1.2.1.2
(b 98
worker3.2.1.1.2
worker3.1.2.2.1)))
(b 196
(b 96
worker2.2.2.2.1
worker1.1.1.1.2)
(b 171
worker0.1.2.1.2
(b 161
(b 96
worker2.2.2.2.2.2
(b 86
worker2.2.1.1.1
worker0.1.1.1.1))
(b 181
worker0.1.1.1.2
worker1.1.1.2.2))))))
(b 161
(b 96
(b 127
worker0.2.1.1.2
worker0.1.1.2.2)
(b 86
(b 123
worker0.1.2.2.2
(b 115
worker1.2.1.2.1
worker1.1.1.2.1))
(b 76
(b 123
worker2.2.1.2.2
(b 127
worker1.2.2.1.2
worker1.1.1.1.1))
(b 91
(b 186
worker0.2.2.1.1
(b 176
worker1.2.2.1.1
(b 196
worker1.2.2.2.2.2
worker2.1.2.1.1)))
(b 81
(b 176
worker2.2.2.1.2
(b 186
worker0.2.2.2.1
(b 196
worker0.2.2.2.2.1
worker3.1.2.1.1)))
worker1.1.2.2.1)))))
(b 171
(b 96
worker3.2.1.2.1
(b 86
worker1.1.2.2.2
worker3.1.1.1.1))
(b 176
(b 91
(b 159
worker3.2.2.1.1
worker0.1.1.2.1)
(b 101
worker3.2.1.1.1
worker2.1.2.1.2))
(b 181
(b 96
worker3.1.2.1.2
worker0.2.2.1.2)
worker0.2.1.1.1))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closed0

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1.result
